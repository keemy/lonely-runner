//! Fast in-process CDCL SAT solver and exact `×c` prime-step lift encoder (`LR_SAT_LIFT`).
//!
//! Encodes the lifted grid-covering conditions at `Q_new = c * Q_old` (`c` prime, `c ∤ Q_old`),
//! `few_except` (`<= n - eff_max_e - 1` coordinates `≡ 0 mod c`), and `first_nz` mod-`c` unit
//! symmetry breaking (`u[fnz] ≡ 1 mod c`), matching `dom_dfs_prime_lift` and
//! `ideas/oddlift_proto/sat2.py`. Handles both `N > 2c` and `N <= 2c` (multiple `kalign` values)
//! soundly via a `k_mask` bitmask per `(i, j)`.

use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use crate::math::{LevelTables, MAX_N, few_except_max_e};

type Lit = u32;
const INVALID_LIT: Lit = u32::MAX;
const BIN_WATCH_BIT: u32 = 1u32 << 31;
const NO_REASON: u32 = u32::MAX;

#[inline(always)]
fn mk_lit(var: usize, neg: bool) -> Lit {
    ((var as u32) << 1) | (neg as u32)
}

#[inline(always)]
fn lit_var(l: Lit) -> usize {
    (l >> 1) as usize
}

#[inline(always)]
fn lit_sign(l: Lit) -> bool {
    (l & 1) != 0
}

#[inline(always)]
fn lit_neg(l: Lit) -> Lit {
    l ^ 1
}

#[derive(Clone, Copy)]
struct Watch {
    cref: u32,
    blocker: Lit,
}

struct Clause {
    lits: Vec<Lit>,
    learnt: bool,
    deleted: bool,
    lbd: u32,
    activity: f32,
}

/// Binary max-heap of variables ordered by VSIDS activity.
struct VarHeap {
    heap: Vec<usize>,
    pos: Vec<usize>,
}

impl VarHeap {
    fn new_prefix(nvars: usize, n_dec: usize) -> Self {
        let lim = n_dec.min(nvars);
        let mut heap = Vec::with_capacity(lim);
        let mut pos = vec![usize::MAX; nvars];
        for v in 0..lim {
            pos[v] = v;
            heap.push(v);
        }
        Self { heap, pos }
    }

    #[inline(always)]
    fn in_heap(&self, v: usize) -> bool {
        self.pos[v] != usize::MAX
    }

    fn sift_up(&mut self, mut i: usize, act: &[f64]) {
        let v = self.heap[i];
        let av = act[v];
        while i > 0 {
            let p = (i - 1) >> 1;
            let pv = self.heap[p];
            if av <= act[pv] {
                break;
            }
            self.heap[i] = pv;
            self.pos[pv] = i;
            i = p;
        }
        self.heap[i] = v;
        self.pos[v] = i;
    }

    fn sift_down(&mut self, mut i: usize, act: &[f64]) {
        let v = self.heap[i];
        let av = act[v];
        let n = self.heap.len();
        loop {
            let l = (i << 1) + 1;
            if l >= n {
                break;
            }
            let r = l + 1;
            let best = if r < n && act[self.heap[r]] > act[self.heap[l]] {
                r
            } else {
                l
            };
            let bv = self.heap[best];
            if act[bv] <= av {
                break;
            }
            self.heap[i] = bv;
            self.pos[bv] = i;
            i = best;
        }
        self.heap[i] = v;
        self.pos[v] = i;
    }

    #[inline(always)]
    fn insert(&mut self, v: usize, act: &[f64]) {
        if !self.in_heap(v) {
            let i = self.heap.len();
            self.heap.push(v);
            self.pos[v] = i;
            self.sift_up(i, act);
        }
    }

    #[inline(always)]
    fn increase(&mut self, v: usize, act: &[f64]) {
        let i = self.pos[v];
        if i != usize::MAX {
            self.sift_up(i, act);
        }
    }

    fn pop_max(&mut self, act: &[f64]) -> Option<usize> {
        if self.heap.is_empty() {
            return None;
        }
        let top = self.heap[0];
        self.pos[top] = usize::MAX;
        let last = self.heap.pop().unwrap();
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[last] = 0;
            self.sift_down(0, act);
        }
        Some(top)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CdclResult {
    Sat,
    Unsat,
    Budget,
    Stopped,
}

/// Compact, zero-dependency CDCL SAT solver tuned for 50–500 variable covering formulas.
pub struct CdclSolver {
    clauses: Vec<Clause>,
    watches: Vec<Vec<Watch>>,
    /// `0` = unassigned, `1` = true, `-1` = false.
    val: Vec<i8>,
    saved_phase: Vec<bool>,
    level: Vec<u32>,
    reason: Vec<u32>,
    trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    unsat: bool,

    // VSIDS & clause activity
    dec_limit: usize,
    var_act: Vec<f64>,
    var_inc: f64,
    heap: VarHeap,
    cla_inc: f32,

    // Scratch for 1-UIP conflict analysis & recursive clause minimization
    seen: Vec<bool>,
    seen_list: Vec<usize>,
    min_stack: Vec<usize>,
    min_failed: Vec<bool>,
    min_failed_list: Vec<usize>,
    lbd_mark: Vec<u32>,
    lbd_stamp: u32,
    learnt_buf: Vec<Lit>,
    num_learnts: usize,
    max_learnts: usize,
    // Glucose LBD-EMA restart state
    lbd_fast_ema: f64,
    lbd_slow_ema: f64,
    pub conflicts: u64,
}

impl CdclSolver {
    pub fn new(nvars: usize) -> Self {
        Self::new_with_dec(nvars, nvars)
    }

    pub fn new_with_dec(nvars: usize, dec_limit: usize) -> Self {
        let dl = dec_limit.min(nvars);
        let mut saved_phase = vec![false; nvars];
        // For 1-hot decision variables (0..dl), branching TRUE immediately propagates
        // all (d-1) competing residues to FALSE via binary AMO clauses.
        for p in &mut saved_phase[..dl] {
            *p = true;
        }
        Self {
            clauses: Vec::with_capacity(2048),
            watches: vec![Vec::new(); nvars * 2],
            val: vec![0; nvars],
            saved_phase,
            level: vec![0; nvars],
            reason: vec![NO_REASON; nvars],
            trail: Vec::with_capacity(nvars),
            trail_lim: Vec::with_capacity(nvars),
            qhead: 0,
            unsat: false,
            dec_limit: dl,
            var_act: vec![0.0; nvars],
            var_inc: 1.0,
            heap: VarHeap::new_prefix(nvars, dl),
            cla_inc: 1.0,
            seen: vec![false; nvars],
            seen_list: Vec::with_capacity(64),
            min_stack: Vec::with_capacity(64),
            min_failed: vec![false; nvars],
            min_failed_list: Vec::with_capacity(64),
            lbd_mark: vec![0; nvars + 2],
            lbd_stamp: 0,
            learnt_buf: Vec::with_capacity(64),
            num_learnts: 0,
            max_learnts: 2000,
            lbd_fast_ema: 0.0,
            lbd_slow_ema: 0.0,
            conflicts: 0,
        }
    }

    #[inline(always)]
    fn decision_level(&self) -> u32 {
        self.trail_lim.len() as u32
    }

    #[inline(always)]
    fn lit_val(&self, l: Lit) -> i8 {
        let v = self.val[lit_var(l)];
        if v == 0 {
            0
        } else if (v > 0) != lit_sign(l) {
            1
        } else {
            -1
        }
    }

    #[inline(always)]
    fn enqueue(&mut self, l: Lit, reason: u32) -> bool {
        let cur = self.lit_val(l);
        if cur != 0 {
            return cur > 0;
        }
        let v = lit_var(l);
        self.val[v] = if lit_sign(l) { -1 } else { 1 };
        self.level[v] = self.decision_level();
        self.reason[v] = reason;
        self.trail.push(l);
        true
    }

    fn backtrack(&mut self, target_lvl: u32) {
        if self.decision_level() <= target_lvl {
            return;
        }
        let lim = self.trail_lim[target_lvl as usize];
        while self.trail.len() > lim {
            let l = self.trail.pop().unwrap();
            let v = lit_var(l);
            self.saved_phase[v] = !lit_sign(l);
            self.val[v] = 0;
            self.reason[v] = NO_REASON;
            if v < self.dec_limit {
                self.heap.insert(v, &self.var_act);
            }
        }
        self.trail_lim.truncate(target_lvl as usize);
        self.qhead = self.trail.len();
    }

    /// Add an original (or incremental blocking) clause at decision level 0.
    pub fn add_clause(&mut self, mut lits: Vec<Lit>) {
        if self.unsat {
            return;
        }
        if self.decision_level() > 0 {
            self.backtrack(0);
        }
        lits.sort_unstable();
        let mut out = Vec::with_capacity(lits.len());
        let mut prev = INVALID_LIT;
        for l in lits {
            if l == prev {
                continue;
            }
            if prev != INVALID_LIT && l == lit_neg(prev) {
                return; // tautology
            }
            prev = l;
            match self.lit_val(l) {
                1 => return,  // already satisfied at level 0
                -1 => continue, // falsified at level 0
                _ => out.push(l),
            }
        }
        if out.is_empty() {
            self.unsat = true;
            return;
        }
        if out.len() == 1 {
            if !self.enqueue(out[0], NO_REASON) {
                self.unsat = true;
            }
            return;
        }
        let cref = self.clauses.len() as u32;
        let w0 = out[0];
        let w1 = out[1];
        let wtag = if out.len() == 2 { cref | BIN_WATCH_BIT } else { cref };
        self.clauses.push(Clause {
            lits: out,
            learnt: false,
            deleted: false,
            lbd: 0,
            activity: 0.0,
        });
        self.watches[w0 as usize].push(Watch { cref: wtag, blocker: w1 });
        self.watches[w1 as usize].push(Watch { cref: wtag, blocker: w0 });
    }

    fn propagate(&mut self) -> u32 {
        while self.qhead < self.trail.len() {
            let p = self.trail[self.qhead];
            self.qhead += 1;
            let false_lit = lit_neg(p);
            let mut ws = std::mem::take(&mut self.watches[false_lit as usize]);
            let mut i = 0usize;
            let mut j = 0usize;
            let mut confl = NO_REASON;
            while i < ws.len() {
                let w = ws[i];
                i += 1;
                let bval = self.lit_val(w.blocker);
                if bval == 1 {
                    ws[j] = w;
                    j += 1;
                    continue;
                }
                if (w.cref & BIN_WATCH_BIT) != 0 {
                    ws[j] = w;
                    j += 1;
                    let cref = w.cref & !BIN_WATCH_BIT;
                    if bval == -1 {
                        confl = cref;
                        while i < ws.len() {
                            ws[j] = ws[i];
                            i += 1;
                            j += 1;
                        }
                        break;
                    } else {
                        self.enqueue(w.blocker, cref);
                        continue;
                    }
                }
                let cref = w.cref;
                let c = &mut self.clauses[cref as usize];
                if c.deleted {
                    continue;
                }
                if c.lits[0] == false_lit {
                    c.lits[0] = c.lits[1];
                    c.lits[1] = false_lit;
                }
                let first = c.lits[0];
                let first_val = {
                    let v = self.val[lit_var(first)];
                    if v == 0 {
                        0
                    } else if (v > 0) != lit_sign(first) {
                        1
                    } else {
                        -1
                    }
                };
                if first_val == 1 {
                    ws[j] = Watch { cref, blocker: first };
                    j += 1;
                    continue;
                }
                let mut found = false;
                for k in 2..c.lits.len() {
                    let lk = c.lits[k];
                    let vk = self.val[lit_var(lk)];
                    let lkv = if vk == 0 {
                        0
                    } else if (vk > 0) != lit_sign(lk) {
                        1
                    } else {
                        -1
                    };
                    if lkv != -1 {
                        c.lits[1] = lk;
                        c.lits[k] = false_lit;
                        self.watches[lk as usize].push(Watch { cref, blocker: first });
                        found = true;
                        break;
                    }
                }
                if found {
                    continue;
                }
                ws[j] = Watch { cref, blocker: first };
                j += 1;
                if first_val == -1 {
                    confl = cref;
                    while i < ws.len() {
                        ws[j] = ws[i];
                        i += 1;
                        j += 1;
                    }
                    break;
                } else {
                    self.enqueue(first, cref);
                }
            }
            ws.truncate(j);
            self.watches[false_lit as usize] = ws;
            if confl != NO_REASON {
                return confl;
            }
        }
        NO_REASON
    }

    #[inline(always)]
    fn bump_var(&mut self, v: usize) {
        self.var_act[v] += self.var_inc;
        if self.var_act[v] > 1e100 {
            for a in &mut self.var_act {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
        if v < self.dec_limit {
            self.heap.increase(v, &self.var_act);
        }
    }

    #[inline(always)]
    fn bump_clause(&mut self, cref: u32) {
        let c = &mut self.clauses[cref as usize];
        c.activity += self.cla_inc;
        if c.activity > 1e20 {
            for cl in &mut self.clauses {
                if cl.learnt {
                    cl.activity *= 1e-20;
                }
            }
            self.cla_inc *= 1e-20;
        }
    }

    #[inline]
    fn compute_lbd(&mut self, lits: &[Lit]) -> u32 {
        self.lbd_stamp = self.lbd_stamp.wrapping_add(1);
        if self.lbd_stamp == 0 {
            self.lbd_mark.fill(0);
            self.lbd_stamp = 1;
        }
        let mut lbd = 0u32;
        for &l in lits {
            let lv = self.level[lit_var(l)] as usize;
            if lv < self.lbd_mark.len() && self.lbd_mark[lv] != self.lbd_stamp {
                self.lbd_mark[lv] = self.lbd_stamp;
                lbd += 1;
            }
        }
        lbd
    }

    /// Recursive MiniSat/Glucose clause minimization (`litRedundant`).
    /// Returns `true` iff variable `qv` is implied by the current `seen` set and level-0 units.
    fn lit_redundant(&mut self, qv: usize, abstract_levels: u64) -> bool {
        self.min_stack.clear();
        self.min_stack.push(qv);
        let top_seen = self.seen_list.len();
        while let Some(v) = self.min_stack.pop() {
            let r = self.reason[v];
            if r == NO_REASON {
                for &u in &self.seen_list[top_seen..] {
                    self.seen[u] = false;
                    if !self.min_failed[u] {
                        self.min_failed[u] = true;
                        self.min_failed_list.push(u);
                    }
                }
                self.seen_list.truncate(top_seen);
                if !self.min_failed[qv] {
                    self.min_failed[qv] = true;
                    self.min_failed_list.push(qv);
                }
                return false;
            }
            let len = self.clauses[r as usize].lits.len();
            let start = if len == 2 { 0 } else { 1 };
            for k in start..len {
                let l = self.clauses[r as usize].lits[k];
                let u = lit_var(l);
                if u == v || self.level[u] == 0 || self.seen[u] {
                    continue;
                }
                let lv = self.level[u];
                if self.reason[u] == NO_REASON
                    || self.min_failed[u]
                    || ((abstract_levels & (1u64 << (lv & 63))) == 0)
                {
                    for &w in &self.seen_list[top_seen..] {
                        self.seen[w] = false;
                        if !self.min_failed[w] {
                            self.min_failed[w] = true;
                            self.min_failed_list.push(w);
                        }
                    }
                    self.seen_list.truncate(top_seen);
                    if !self.min_failed[qv] {
                        self.min_failed[qv] = true;
                        self.min_failed_list.push(qv);
                    }
                    return false;
                }
                self.seen[u] = true;
                self.seen_list.push(u);
                self.min_stack.push(u);
            }
        }
        true
    }

    fn analyze(&mut self, mut confl: u32) -> (u32, u32) {
        let dl = self.decision_level();
        self.learnt_buf.clear();
        self.learnt_buf.push(0); // slot 0 for 1-UIP
        self.seen_list.clear();
        let mut path_c = 0u32;
        let mut p = INVALID_LIT;
        let mut idx = self.trail.len();

        loop {
            if self.clauses[confl as usize].learnt {
                self.bump_clause(confl);
                if self.clauses[confl as usize].lbd > 2 {
                    // On-the-fly LBD recomputation (Glucose glue promotion)
                    self.lbd_stamp = self.lbd_stamp.wrapping_add(1);
                    if self.lbd_stamp == 0 {
                        self.lbd_mark.fill(0);
                        self.lbd_stamp = 1;
                    }
                    let mut new_lbd = 0u32;
                    for &l in &self.clauses[confl as usize].lits {
                        let lv = self.level[lit_var(l)] as usize;
                        if lv < self.lbd_mark.len() && self.lbd_mark[lv] != self.lbd_stamp {
                            self.lbd_mark[lv] = self.lbd_stamp;
                            new_lbd += 1;
                        }
                    }
                    if new_lbd < self.clauses[confl as usize].lbd {
                        self.clauses[confl as usize].lbd = new_lbd;
                    }
                }
            }
            let len = self.clauses[confl as usize].lits.len();
            let start = if p == INVALID_LIT || len == 2 { 0 } else { 1 };
            let p_var = if p == INVALID_LIT { usize::MAX } else { lit_var(p) };
            for k in start..len {
                let q = self.clauses[confl as usize].lits[k];
                let v = lit_var(q);
                if v == p_var {
                    continue;
                }
                if !self.seen[v] && self.level[v] > 0 {
                    self.seen[v] = true;
                    self.seen_list.push(v);
                    self.bump_var(v);
                    if self.level[v] == dl {
                        path_c += 1;
                    } else {
                        self.learnt_buf.push(q);
                    }
                }
            }
            loop {
                idx -= 1;
                if self.seen[lit_var(self.trail[idx])] {
                    break;
                }
            }
            p = self.trail[idx];
            let vp = lit_var(p);
            confl = self.reason[vp];
            self.seen[vp] = false;
            path_c -= 1;
            if path_c == 0 {
                break;
            }
        }
        self.learnt_buf[0] = lit_neg(p);

        // Recursive clause minimization (MiniSat/Glucose litRedundant)
        let mut abstract_levels = 0u64;
        for i in 1..self.learnt_buf.len() {
            abstract_levels |= 1u64 << (self.level[lit_var(self.learnt_buf[i])] & 63);
        }
        let mut j = 1usize;
        for i in 1..self.learnt_buf.len() {
            let q = self.learnt_buf[i];
            let qv = lit_var(q);
            if self.reason[qv] == NO_REASON || !self.lit_redundant(qv, abstract_levels) {
                self.learnt_buf[j] = q;
                j += 1;
            }
        }
        self.learnt_buf.truncate(j);

        for &v in &self.seen_list {
            self.seen[v] = false;
        }
        self.seen_list.clear();
        for &v in &self.min_failed_list {
            self.min_failed[v] = false;
        }
        self.min_failed_list.clear();

        // Find backtrack level and move its literal to slot 1
        let bt_level = if self.learnt_buf.len() == 1 {
            0
        } else {
            let mut max_i = 1usize;
            let mut max_l = self.level[lit_var(self.learnt_buf[1])];
            for i in 2..self.learnt_buf.len() {
                let lv = self.level[lit_var(self.learnt_buf[i])];
                if lv > max_l {
                    max_l = lv;
                    max_i = i;
                }
            }
            self.learnt_buf.swap(1, max_i);
            max_l
        };

        // Compute LBD
        let lbd = {
            let lits_copy = self.learnt_buf.as_ptr();
            let lits_len = self.learnt_buf.len();
            // SAFETY: compute_lbd only touches lbd_stamp/lbd_mark/level, not learnt_buf
            let slice = unsafe { std::slice::from_raw_parts(lits_copy, lits_len) };
            self.compute_lbd(slice)
        };

        self.var_inc *= 1.0 / 0.95;
        self.cla_inc *= 1.0 / 0.999;
        (bt_level, lbd)
    }

    fn reduce_db(&mut self) {
        let mut cands: Vec<u32> = Vec::with_capacity(self.num_learnts);
        for (i, c) in self.clauses.iter().enumerate() {
            if c.learnt && !c.deleted && c.lbd > 2 && c.lits.len() > 2 {
                let v0 = lit_var(c.lits[0]);
                if self.reason[v0] != i as u32 {
                    cands.push(i as u32);
                }
            }
        }
        cands.sort_unstable_by(|&a, &b| {
            let ca = &self.clauses[a as usize];
            let cb = &self.clauses[b as usize];
            cb.lbd
                .cmp(&ca.lbd)
                .then_with(|| ca.activity.partial_cmp(&cb.activity).unwrap_or(std::cmp::Ordering::Equal))
        });
        let kill = cands.len() / 2;
        for &cref in &cands[..kill] {
            let cl = &mut self.clauses[cref as usize];
            cl.deleted = true;
            cl.lits = Vec::new();
            self.num_learnts = self.num_learnts.saturating_sub(1);
        }
        self.max_learnts = (self.max_learnts + 300).min(12_000);
    }

    fn pick_branch_var(&mut self) -> Option<usize> {
        while let Some(v) = self.heap.pop_max(&self.var_act) {
            if self.val[v] == 0 {
                return Some(v);
            }
        }
        None
    }

    pub fn solve(
        &mut self,
        conflict_budget: u64,
        stop: &AtomicBool,
        deadline: Option<Instant>,
    ) -> CdclResult {
        if self.unsat {
            return CdclResult::Unsat;
        }
        let start_conflicts = self.conflicts;
        let mut confl_since_restart = 0u64;
        let mut next_rephase = start_conflicts + 1000;
        let mut rephase_cnt = 0u32;

        loop {
            let confl = self.propagate();
            if confl != NO_REASON {
                self.conflicts += 1;
                confl_since_restart += 1;
                if self.decision_level() == 0 {
                    self.unsat = true;
                    return CdclResult::Unsat;
                }
                if self.conflicts - start_conflicts >= conflict_budget {
                    self.backtrack(0);
                    return CdclResult::Budget;
                }
                if (self.conflicts & 0x3FF) == 0 {
                    if stop.load(Ordering::Relaxed) {
                        self.backtrack(0);
                        return CdclResult::Stopped;
                    }
                    if let Some(dl) = deadline {
                        if Instant::now() >= dl {
                            stop.store(true, Ordering::Relaxed);
                            self.backtrack(0);
                            return CdclResult::Stopped;
                        }
                    }
                }
                let (bt_lvl, lbd) = self.analyze(confl);
                // Update Glucose fast/slow LBD EMAs
                let lbd_f = lbd as f64;
                if self.conflicts == 1 {
                    self.lbd_fast_ema = lbd_f;
                    self.lbd_slow_ema = lbd_f;
                } else {
                    self.lbd_fast_ema += (lbd_f - self.lbd_fast_ema) * (1.0 / 32.0);
                    self.lbd_slow_ema += (lbd_f - self.lbd_slow_ema) * (1.0 / 10000.0);
                }
                self.backtrack(bt_lvl);
                if self.learnt_buf.len() == 1 {
                    let u = self.learnt_buf[0];
                    if !self.enqueue(u, NO_REASON) {
                        self.unsat = true;
                        return CdclResult::Unsat;
                    }
                } else {
                    let lits = self.learnt_buf.clone();
                    let w0 = lits[0];
                    let w1 = lits[1];
                    let cref = self.clauses.len() as u32;
                    let wtag = if lits.len() == 2 { cref | BIN_WATCH_BIT } else { cref };
                    self.clauses.push(Clause {
                        lits,
                        learnt: true,
                        deleted: false,
                        lbd,
                        activity: self.cla_inc,
                    });
                    self.watches[w0 as usize].push(Watch { cref: wtag, blocker: w1 });
                    self.watches[w1 as usize].push(Watch { cref: wtag, blocker: w0 });
                    self.num_learnts += 1;
                    self.enqueue(w0, cref);
                }
                // Glucose LBD-EMA dynamic restart (min 50 conflicts between restarts)
                if confl_since_restart >= 50 && self.lbd_fast_ema * 0.80 > self.lbd_slow_ema {
                    confl_since_restart = 0;
                    self.backtrack(0);
                    if self.num_learnts > self.max_learnts {
                        self.reduce_db();
                    }
                    if self.conflicts >= next_rephase {
                        rephase_cnt = rephase_cnt.wrapping_add(1);
                        next_rephase = self.conflicts + 1000 + (rephase_cnt as u64) * 500;
                        // Alternate positive (1-hot friendly) and inverted rephasing on decision vars
                        let set_true = (rephase_cnt & 1) == 1;
                        for p in &mut self.saved_phase[..self.dec_limit] {
                            *p = set_true;
                        }
                    }
                }
            } else {
                match self.pick_branch_var() {
                    None => return CdclResult::Sat,
                    Some(v) => {
                        self.trail_lim.push(self.trail.len());
                        let lit = mk_lit(v, !self.saved_phase[v]);
                        self.enqueue(lit, NO_REASON);
                    }
                }
            }
        }
    }

    #[inline(always)]
    pub fn model_val(&self, var: usize) -> bool {
        self.val[var] > 0
    }
}

/// Bitmask of all `k in 0..c` satisfying `||(c * t - k * Q) / (c * Q)|| < 1 / N`.
/// Handles both `N > 2c` (at most 1 bit) and `N <= 2c` (possibly 2 bits) soundly.
#[inline(always)]
fn kalign_mask(t: u64, q: u64, c: u64, big_n: u64) -> u8 {
    let cq = c * q;
    let ct = c * t;
    let mut mask = 0u8;
    for k in 0..c {
        let mut d = (ct + cq - k * q) % cq;
        if cq - d < d {
            d = cq - d;
        }
        if d * big_n < cq {
            mask |= 1u8 << (k as u32);
        }
    }
    mask
}

fn mod_inv_small(a: u32, p: u32) -> u32 {
    let a = a % p;
    for x in 1..p {
        if (a * x) % p == 1 {
            return x;
        }
    }
    unreachable!("mod_inv_small: {a} not invertible mod {p}")
}

/// Result of `sat_prime_lift`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SatLiftOutcome {
    /// All canonical lifts of `v_parent` closed (or `max_surv > 1` finished enumerating without hitting `max_surv`).
    Continue,
    /// Stopped because `max_surv` reached (or `max_surv == 1` found a survivor).
    FoundStop,
    /// Conflict budget exceeded; caller should fall back to unbudgeted `dom_dfs_prime_lift`.
    BudgetExceeded,
    /// External `stop` or `deadline` triggered.
    Stopped,
}

/// Per-coordinate weighted-shift cost `cost(k, d, v)`:
/// `0` if `d | v`, else `g * ceil(2 * (d / g) / k)` where `g = gcd(v, d)`.
#[inline(always)]
fn wshift_coord_cost(k: u32, d: u32, v: u32) -> u32 {
    let g = crate::math::gcd(v, d);
    if g == d { 0 } else { g * (2 * (d / g)).div_ceil(k) }
}

/// Build the sound weighted-shift cost-box blocking clause
/// `OR { x[i, a] : cost(i, a) > b_i }` for a `check_div_obstruction` rejection at divisor `d_obs`.
///
/// Returns:
/// - `Some(cl)` when `k >= 4 && d_obs >= 2 && total_cost < d_obs` (`cl.is_empty()` means the
///   entire domain is ruled out and the caller should return `SatLiftOutcome::Continue`).
/// - `None` when the guard fails (caller should fall back to exact model blocking).
#[inline]
fn build_cost_box_clause<Fu, Fx>(
    n: usize,
    dom_len: usize,
    d_obs: u32,
    u: &[u32],
    mut ui_at: Fu,
    mut x_var_at: Fx,
) -> Option<Vec<Lit>>
where
    Fu: FnMut(usize, usize) -> u32,
    Fx: FnMut(usize, usize) -> usize,
{
    let k = (n + 1) as u32;
    if k < 4 || d_obs < 2 {
        return None;
    }
    let mut b_cost = [0u32; MAX_N];
    let mut total_cost = 0u32;
    for i in 0..n {
        let ci = wshift_coord_cost(k, d_obs, u[i]);
        b_cost[i] = ci;
        total_cost = total_cost.saturating_add(ci);
    }
    if total_cost >= d_obs {
        return None;
    }
    let mut cl = Vec::with_capacity(n * dom_len);
    for i in 0..n {
        let bi = b_cost[i];
        for a in 0..dom_len {
            if wshift_coord_cost(k, d_obs, ui_at(i, a)) > bi {
                cl.push(mk_lit(x_var_at(i, a), false));
            }
        }
    }
    Some(cl)
}

/// Build the exact SAT model for a final prime lift `×c` (`c` prime, `c ∤ q_old`, `!fix0`)
/// and solve/enumerate canonical survivors, verifying every candidate against `good4`,
/// `check_div_obstruction` (gcd / few_except / W), `find_witness_from_chunk`, and optional `u19_lift5`.
#[allow(clippy::too_many_arguments)]
pub fn sat_prime_lift<F>(
    n: usize,
    lvl: &LevelTables,
    c: u32,
    q_old: u32,
    v_parent: &[u32],
    use_ext: bool,
    use_wshift: bool,
    conflict_budget: u64,
    stop: &AtomicBool,
    deadline: Option<Instant>,
    mut on_candidate: F,
) -> (SatLiftOutcome, u64, u64)
where
    // Callback returns: Ok(true) = candidate killed (continue); Ok(false) = candidate survived & accepted
    // (keep going if max_surv > 1 and not yet full, else stop); Err(()) = stopped/timed out.
    F: FnMut(&[u32; MAX_N], &mut u64) -> Result<bool, ()>,
{
    debug_assert_eq!(v_parent.len(), n);
    debug_assert!(c >= 3 && c <= 7 && crate::math::is_prime(c) && !q_old.is_multiple_of(c));

    let cu = c as usize;
    let eff_max_e: usize = if use_ext {
        few_except_max_e(n as u32, c).max(1) as usize
    } else {
        1
    };
    if eff_max_e >= n {
        return (SatLiftOutcome::Continue, 0, 0);
    }
    let max_zeros = n - eff_max_e - 1;

    // Variable layout:
    //   x[i][a] = i * c + a                              (0 .. n*c)
    //   z[i]    = n*c + i                                (first_nz symmetry breaking, n vars)
    //   s[i][j] = seqcounter vars for AtMost(max_zeros)  (if 0 < max_zeros < n)
    let x_var = |i: usize, a: usize| -> usize { i * cu + a };
    let z_base = n * cu;
    let s_base = z_base + n;
    let sc_vars = if max_zeros > 0 && max_zeros < n {
        (n - 1) * max_zeros
    } else {
        0
    };
    let nvars = s_base + sc_vars;

    let mut solver = CdclSolver::new(nvars);

    // 1. Exactly-one x[i][a] for each coordinate i
    for i in 0..n {
        let mut alo = Vec::with_capacity(cu);
        for a in 0..cu {
            alo.push(mk_lit(x_var(i, a), false));
        }
        solver.add_clause(alo);
        for a in 0..cu {
            for b in (a + 1)..cu {
                solver.add_clause(vec![mk_lit(x_var(i, a), true), mk_lit(x_var(i, b), true)]);
            }
        }
    }

    // 2. Grid clauses for j = 0..=Q/2, s = 1..c, deduped
    let q64 = q_old as u64;
    let c64 = c as u64;
    let big_n = (n + 1) as u64;
    let half_q = q_old / 2;
    let mut s_inv = [0u32; 8];
    for s in 1..c {
        s_inv[s as usize] = mod_inv_small(s, c);
    }
    let mut vp = [0u32; MAX_N];
    for i in 0..n {
        vp[i] = v_parent[i] % q_old;
    }

    let mut seen_clauses: HashSet<Vec<Lit>> = HashSet::with_capacity((half_q as usize).min(4096) * 2);
    let mut k_masks = [0u8; MAX_N];
    let mut lits_buf: Vec<Lit> = Vec::with_capacity(n * 2);

    for j in 0..=half_q {
        if (j & 0x3FF) == 0 {
            if stop.load(Ordering::Relaxed) {
                return (SatLiftOutcome::Stopped, 0, 0);
            }
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    stop.store(true, Ordering::Relaxed);
                    return (SatLiftOutcome::Stopped, 0, 0);
                }
            }
        }
        let j64 = j as u64;
        let mut any_hit = false;
        for i in 0..n {
            let t = ((vp[i] as u64) * j64) % q64;
            let km = kalign_mask(t, q64, c64, big_n);
            k_masks[i] = km;
            if km != 0 {
                any_hit = true;
            }
        }
        if !any_hit {
            // Empty clause => grid point (j, s) is an unconditional witness for all lifts!
            return (SatLiftOutcome::Continue, 0, 0);
        }
        for s in 1..c {
            let si = s_inv[s as usize];
            lits_buf.clear();
            for i in 0..n {
                let mut km = k_masks[i];
                while km != 0 {
                    let k = km.trailing_zeros();
                    km &= km - 1;
                    let a = (c - ((k * si) % c)) % c;
                    lits_buf.push(mk_lit(x_var(i, a as usize), false));
                }
            }
            if lits_buf.is_empty() {
                return (SatLiftOutcome::Continue, 0, 0);
            }
            lits_buf.sort_unstable();
            lits_buf.dedup();
            if seen_clauses.insert(lits_buf.clone()) {
                solver.add_clause(lits_buf.clone());
                if solver.unsat {
                    return (SatLiftOutcome::Continue, 0, 0);
                }
            }
        }
    }

    // 3. few_except: AtMost(x[0][0], ..., x[n-1][0], max_zeros) via Sinz sequential counter
    if max_zeros == 0 {
        for i in 0..n {
            solver.add_clause(vec![mk_lit(x_var(i, 0), true)]);
        }
    } else if max_zeros < n {
        let s_var = |i: usize, j: usize| -> usize { s_base + i * max_zeros + j };
        // i = 0: x_0 -> s[0][0]; and !s[0][j] for j = 1..max_zeros
        solver.add_clause(vec![mk_lit(x_var(0, 0), true), mk_lit(s_var(0, 0), false)]);
        for j in 1..max_zeros {
            solver.add_clause(vec![mk_lit(s_var(0, j), true)]);
        }
        for i in 1..(n - 1) {
            let xi = mk_lit(x_var(i, 0), true);
            solver.add_clause(vec![xi, mk_lit(s_var(i, 0), false)]);
            solver.add_clause(vec![mk_lit(s_var(i - 1, 0), true), mk_lit(s_var(i, 0), false)]);
            for j in 1..max_zeros {
                solver.add_clause(vec![
                    xi,
                    mk_lit(s_var(i - 1, j - 1), true),
                    mk_lit(s_var(i, j), false),
                ]);
                solver.add_clause(vec![mk_lit(s_var(i - 1, j), true), mk_lit(s_var(i, j), false)]);
            }
            solver.add_clause(vec![xi, mk_lit(s_var(i - 1, max_zeros - 1), true)]);
        }
        // i = n - 1: !(x_{n-1} & s[n-2][max_zeros - 1])
        solver.add_clause(vec![
            mk_lit(x_var(n - 1, 0), true),
            mk_lit(s_var(n - 2, max_zeros - 1), true),
        ]);
    }

    // 4. Canonical first_nz mod-c symmetry breaking: first nonzero a_i takes value 1
    solver.add_clause(vec![mk_lit(z_base, false)]);
    for i in 0..n {
        let zi = z_base + i;
        for a in 2..cu {
            solver.add_clause(vec![mk_lit(zi, true), mk_lit(x_var(i, a), true)]);
        }
        if i + 1 < n {
            solver.add_clause(vec![
                mk_lit(zi, true),
                mk_lit(x_var(i, 0), true),
                mk_lit(z_base + i + 1, false),
            ]);
        }
    }

    let q_inv_c = mod_inv_small(q_old % c, c);
    let mut u = [0u32; MAX_N];
    let mut models_checked = 0u64;
    let mut remaining_budget = conflict_budget;

    loop {
        if solver.unsat {
            return (SatLiftOutcome::Continue, models_checked, solver.conflicts);
        }
        if stop.load(Ordering::Relaxed) {
            return (SatLiftOutcome::Stopped, models_checked, solver.conflicts);
        }
        if (models_checked & 0xF) == 0 {
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    stop.store(true, Ordering::Relaxed);
                    return (SatLiftOutcome::Stopped, models_checked, solver.conflicts);
                }
            }
        }
        if remaining_budget == 0 {
            return (SatLiftOutcome::BudgetExceeded, models_checked, solver.conflicts);
        }
        let before = solver.conflicts;
        let res = solver.solve(remaining_budget, stop, deadline);
        let used = solver.conflicts - before;

        match res {
            CdclResult::Unsat => return (SatLiftOutcome::Continue, models_checked, solver.conflicts),
            CdclResult::Budget => return (SatLiftOutcome::BudgetExceeded, models_checked, solver.conflicts),
            CdclResult::Stopped => return (SatLiftOutcome::Stopped, models_checked, solver.conflicts),
            CdclResult::Sat => {
                models_checked += 1;
                remaining_budget = remaining_budget.saturating_sub(used.max(1));
                let mut block = Vec::with_capacity(n);
                let mut g4 = [u64::MAX; 4];
                for i in 0..n {
                    let mut ai = 0u32;
                    for a in 0..cu {
                        if solver.model_val(x_var(i, a)) {
                            ai = a as u32;
                            block.push(mk_lit(x_var(i, a), true));
                            break;
                        }
                    }
                    let b = (((ai + c - (vp[i] % c)) % c) * q_inv_c) % c;
                    let ui = vp[i] + b * q_old;
                    u[i] = ui;
                    let g = unsafe { *lvl.good4.get_unchecked(ui as usize) };
                    g4[0] &= g[0];
                    g4[1] &= g[1];
                    g4[2] &= g[2];
                    g4[3] &= g[3];
                }
                let has_g4 = (g4[0] | g4[1] | g4[2] | g4[3]) != 0;
                let div_obs = if !has_g4 {
                    lvl.check_div_obstruction(&u[..n], use_ext, use_wshift)
                } else {
                    None
                };
                let killed = has_g4
                    || div_obs.is_some()
                    || (lvl.n_chunks > 4 && lvl.find_witness_from_chunk(&u[..n], 4).is_some());
                if !killed {
                    match on_candidate(&u, &mut models_checked) {
                        Ok(true) => {} // killed by extra check (e.g. u19_lift5) or max_surv > 1 keep going
                        Ok(false) => return (SatLiftOutcome::FoundStop, models_checked, solver.conflicts),
                        Err(()) => return (SatLiftOutcome::Stopped, models_checked, solver.conflicts),
                    }
                }
                if let Some((_, _, d_obs)) = div_obs {
                    if let Some(cl) = build_cost_box_clause(
                        n,
                        cu,
                        d_obs,
                        &u,
                        |i, a| {
                            let b = (((a as u32 + c - (vp[i] % c)) % c) * q_inv_c) % c;
                            vp[i] + b * q_old
                        },
                        |i, a| x_var(i, a),
                    ) {
                        if cl.is_empty() {
                            return (SatLiftOutcome::Continue, models_checked, solver.conflicts);
                        }
                        solver.add_clause(cl);
                        continue;
                    }
                }
                // Block this exact assignment `a` and search for another canonical lift
                solver.add_clause(block);
            }
        }
    }
}

/// Fast in-process CDCL + CEGAR SAT lifter for a prime step `c | q_old` (`c ∈ {3, 5, 7}`),
/// such as the `×5` step on `M = 625` (`q_old = 18*625 = 11250`) or repeated-prime steps
/// (`3 | 6*p`, `3 | 729`, `7 | 343`).
///
/// Uses:
/// 1. Exact Hensel stabilizer symmetry breaking (`s_m = 1 + m * q_old ∈ (ℤ/(c*q_old)ℤ)^×`,
///    `s_m ≡ 1 mod q_old`), fixing `a[i0] = 0` at the first coordinate `i0` with `c ∤ vp[i0]`
///    (or `a[0] = 0` when `fix0` is active).
/// 2. Zero-division additive-stepping sweep over `t ∈ 1..=q_new/2` (`c ∤ t`), bucketing clauses
///    by literal width in O(q_new).
/// 3. Lazy CEGAR loop seeding all unit/binary clauses plus the tightest `512` clauses and adding
///    up to `64` narrowest violated clauses per model, with a full completeness fallback after
///    `16` CEGAR rounds so UNSAT and surviving-model enumeration are 100% exact.
#[allow(clippy::too_many_arguments)]
pub fn sat_prime_lift_divisible<F>(
    n: usize,
    lvl: &LevelTables,
    c: u32,
    q_old: u32,
    v_parent: &[u32],
    fix0: bool,
    use_ext: bool,
    use_wshift: bool,
    conflict_budget: u64,
    stop: &AtomicBool,
    deadline: Option<Instant>,
    mut on_candidate: F,
) -> (SatLiftOutcome, u64, u64)
where
    F: FnMut(&[u32; MAX_N], &mut u64) -> Result<bool, ()>,
{
    debug_assert_eq!(v_parent.len(), n);
    debug_assert!((3..=7).contains(&c) && crate::math::is_prime(c) && q_old.is_multiple_of(c));

    let q_new = q_old * c;
    debug_assert_eq!(lvl.q, q_new);
    let cu = c as usize;
    let k = (n + 1) as u32;

    let mut vp = [0u32; MAX_N];
    let mut non_div = 0usize;
    let mut first_non_div: Option<usize> = None;
    for i in 0..n {
        let v = v_parent[i] % q_old;
        vp[i] = v;
        if v % c != 0 {
            non_div += 1;
            if first_non_div.is_none() {
                first_non_div = Some(i);
            }
        }
    }

    // Since c | q_old, u_i % c == vp[i] % c is invariant across all lifts.
    let eff_max_e: usize = if use_ext {
        few_except_max_e(n as u32, c).max(1) as usize
    } else {
        1
    };
    if non_div <= eff_max_e {
        return (SatLiftOutcome::Continue, 0, 0);
    }

    // Exact anchor coordinate with a[fixed_coord] = 0:
    // - If `fix0`: coordinate 0 is fixed (`u[0] = vp[0]`).
    // - Else: Hensel unit `s_m = 1 + m*q_old` fixes `a[i0] = 0` at `i0 = first_non_div`.
    let fixed_coord: usize = if fix0 { 0 } else { first_non_div.unwrap() };

    let mut s_inv = [0u32; 8];
    for s in 1..c {
        s_inv[s as usize] = mod_inv_small(s, c);
    }

    let half_q_new = q_new / 2;
    let thresh = (q_new - 1) / k;
    let fast_thresh = thresh < q_old;
    let hi_thresh = if fast_thresh { q_old - thresh } else { 0 };

    let x_var = |i: usize, a: usize| -> usize { i * cu + a };
    let nvars = n * cu;

    // Flat clause pool + counting-sort width buckets (width <= 2*n <= 64)
    const MAX_W_BUCKET: usize = 64;
    let mut lit_pool: Vec<Lit> = Vec::with_capacity((half_q_new as usize).min(32_768) * 4);
    let mut cl_off: Vec<u32> = Vec::with_capacity((half_q_new as usize).min(32_768));
    let mut cl_len: Vec<u16> = Vec::with_capacity((half_q_new as usize).min(32_768));
    let mut buckets: Vec<Vec<u32>> = (0..=MAX_W_BUCKET).map(|_| Vec::new()).collect();

    let mut rem = [0u32; MAX_N];
    let mut b0 = [0u32; MAX_N];
    let mut t_mod_c = 0u32;
    let mut lits_buf: Vec<Lit> = Vec::with_capacity(n * 2);

    for t in 1..=half_q_new {
        if (t & 0x7FF) == 0 {
            if stop.load(Ordering::Relaxed) {
                return (SatLiftOutcome::Stopped, 0, 0);
            }
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    stop.store(true, Ordering::Relaxed);
                    return (SatLiftOutcome::Stopped, 0, 0);
                }
            }
        }
        for i in 0..n {
            let mut r = rem[i] + vp[i];
            if r >= q_old {
                r -= q_old;
                let mut b = b0[i] + 1;
                if b == c {
                    b = 0;
                }
                b0[i] = b;
            }
            rem[i] = r;
        }
        t_mod_c += 1;
        if t_mod_c == c {
            t_mod_c = 0;
            continue;
        }

        if fast_thresh {
            // Check fixed_coord first (a = 0 => b = b0[fixed_coord]): if it covers t, skip t!
            let rf = rem[fixed_coord];
            let bf = b0[fixed_coord];
            if (bf == 0 && rf <= thresh) || (bf == c - 1 && rf >= hi_thresh) {
                continue;
            }
            let t_inv = s_inv[t_mod_c as usize];
            lits_buf.clear();
            for i in 0..n {
                if i == fixed_coord {
                    continue;
                }
                let ri = rem[i];
                if ri > thresh && ri < hi_thresh {
                    continue;
                }
                let bi = b0[i];
                if ri <= thresh {
                    let a = ((c - bi) * t_inv) % c;
                    lits_buf.push(mk_lit(x_var(i, a as usize), false));
                }
                if ri >= hi_thresh {
                    let a = ((2 * c - 1 - bi) * t_inv) % c;
                    lits_buf.push(mk_lit(x_var(i, a as usize), false));
                }
            }
        } else {
            // General exact fallback when thresh >= q_old (tiny k < c)
            let rf = b0[fixed_coord] * q_old + rem[fixed_coord];
            let df = rf.min(q_new - rf);
            if df <= thresh {
                continue;
            }
            let mut taut = false;
            lits_buf.clear();
            for i in 0..n {
                if i == fixed_coord {
                    continue;
                }
                let bi = b0[i];
                let ri = rem[i];
                let mut hit_cnt = 0u32;
                let before = lits_buf.len();
                for a in 0..c {
                    let b = (bi + t_mod_c * a) % c;
                    let r = b * q_old + ri;
                    if r.min(q_new - r) <= thresh {
                        lits_buf.push(mk_lit(x_var(i, a as usize), false));
                        hit_cnt += 1;
                    }
                }
                if hit_cnt == c {
                    taut = true;
                    break;
                }
                let _ = before;
            }
            if taut {
                continue;
            }
        }

        if lits_buf.is_empty() {
            // Unconditional witness at time t for all lifts!
            return (SatLiftOutcome::Continue, 0, 0);
        }
        let cl_id = cl_off.len() as u32;
        let off = lit_pool.len() as u32;
        let len = lits_buf.len() as u16;
        lit_pool.extend_from_slice(&lits_buf);
        cl_off.push(off);
        cl_len.push(len);
        buckets[(len as usize).min(MAX_W_BUCKET)].push(cl_id);
    }

    let n_clauses = cl_off.len();
    let mut solver = CdclSolver::new(nvars);

    // 1. Exactly-one x[i][a] for each runner i (and fix x[fixed_coord][0] = true)
    for i in 0..n {
        if i == fixed_coord {
            solver.add_clause(vec![mk_lit(x_var(i, 0), false)]);
            for a in 1..cu {
                solver.add_clause(vec![mk_lit(x_var(i, a), true)]);
            }
        } else {
            let mut alo = Vec::with_capacity(cu);
            for a in 0..cu {
                alo.push(mk_lit(x_var(i, a), false));
            }
            solver.add_clause(alo);
            for a in 0..cu {
                for b in (a + 1)..cu {
                    solver.add_clause(vec![mk_lit(x_var(i, a), true), mk_lit(x_var(i, b), true)]);
                }
            }
        }
    }

    let mut added = vec![false; n_clauses];
    let mut seen_clauses: HashSet<Vec<Lit>> = HashSet::with_capacity(1024);

    #[inline]
    fn add_cl(
        cid: u32,
        added: &mut [bool],
        cl_off: &[u32],
        cl_len: &[u16],
        lit_pool: &[Lit],
        seen_clauses: &mut HashSet<Vec<Lit>>,
        solver: &mut CdclSolver,
    ) -> bool {
        let idx = cid as usize;
        if added[idx] {
            return !solver.unsat;
        }
        added[idx] = true;
        let off = cl_off[idx] as usize;
        let len = cl_len[idx] as usize;
        let cl_vec = lit_pool[off..off + len].to_vec();
        if seen_clauses.insert(cl_vec.clone()) {
            solver.add_clause(cl_vec);
        }
        !solver.unsat
    }

    // 2. Seed all unit/binary clauses plus up to 512 narrowest clauses
    let mut seeded = 0usize;
    for w in 1..=MAX_W_BUCKET {
        for &cid in &buckets[w] {
            if w > 2 && seeded >= 512 {
                break;
            }
            if !add_cl(cid, &mut added, &cl_off, &cl_len, &lit_pool, &mut seen_clauses, &mut solver) {
                return (SatLiftOutcome::Continue, 0, solver.conflicts);
            }
            if w > 2 {
                seeded += 1;
            }
        }
        if w > 2 && seeded >= 512 {
            break;
        }
    }

    // Flat ordered list of clause IDs by width (for fast narrowest-first CEGAR violation scan)
    let mut width_order: Vec<u32> = Vec::with_capacity(n_clauses);
    for w in 1..=MAX_W_BUCKET {
        width_order.extend_from_slice(&buckets[w]);
    }

    let mut all_added = seeded + buckets[1].len() + buckets[2].len() >= n_clauses;
    let mut cegar_rounds = 0usize;
    const MAX_CEGAR_ROUNDS: usize = 16;
    const CEGAR_BATCH: usize = 64;

    let mut models_checked = 0u64;
    let mut remaining_budget = conflict_budget;
    let mut u = [0u32; MAX_N];
    let mut sat_var = [false; MAX_N * 8];
    let mut block_buf: Vec<Lit> = Vec::with_capacity(n);

    loop {
        if solver.unsat {
            return (SatLiftOutcome::Continue, models_checked, solver.conflicts);
        }
        if stop.load(Ordering::Relaxed) {
            return (SatLiftOutcome::Stopped, models_checked, solver.conflicts);
        }
        if (models_checked & 0xF) == 0 {
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    stop.store(true, Ordering::Relaxed);
                    return (SatLiftOutcome::Stopped, models_checked, solver.conflicts);
                }
            }
        }
        if remaining_budget == 0 {
            return (SatLiftOutcome::BudgetExceeded, models_checked, solver.conflicts);
        }
        let before = solver.conflicts;
        let res = solver.solve(remaining_budget, stop, deadline);
        let used = solver.conflicts - before;

        match res {
            CdclResult::Unsat => return (SatLiftOutcome::Continue, models_checked, solver.conflicts),
            CdclResult::Budget => return (SatLiftOutcome::BudgetExceeded, models_checked, solver.conflicts),
            CdclResult::Stopped => return (SatLiftOutcome::Stopped, models_checked, solver.conflicts),
            CdclResult::Sat => {
                remaining_budget = remaining_budget.saturating_sub(used.max(1));
                for v in &mut sat_var[..nvars] {
                    *v = false;
                }
                block_buf.clear();
                for i in 0..n {
                    let mut ai = 0usize;
                    for a in 0..cu {
                        let vid = x_var(i, a);
                        if solver.model_val(vid) {
                            ai = a;
                            sat_var[vid] = true;
                            if i != fixed_coord {
                                block_buf.push(mk_lit(vid, true));
                            }
                            break;
                        }
                    }
                    u[i] = vp[i] + (ai as u32) * q_old;
                }

                if !all_added {
                    // Scan unadded clauses in narrowest-first order and collect up to CEGAR_BATCH violations
                    let mut violated: Vec<u32> = Vec::with_capacity(CEGAR_BATCH);
                    for &cid in &width_order {
                        let idx = cid as usize;
                        if added[idx] {
                            continue;
                        }
                        let off = cl_off[idx] as usize;
                        let len = cl_len[idx] as usize;
                        let mut covered = false;
                        for &lit in &lit_pool[off..off + len] {
                            if sat_var[lit_var(lit)] {
                                covered = true;
                                break;
                            }
                        }
                        if !covered {
                            violated.push(cid);
                            if violated.len() >= CEGAR_BATCH {
                                break;
                            }
                        }
                    }
                    if !violated.is_empty() {
                        for cid in violated {
                            if !add_cl(cid, &mut added, &cl_off, &cl_len, &lit_pool, &mut seen_clauses, &mut solver) {
                                return (SatLiftOutcome::Continue, models_checked, solver.conflicts);
                            }
                        }
                        cegar_rounds += 1;
                        if cegar_rounds >= MAX_CEGAR_ROUNDS {
                            // Completeness fallback: add every remaining clause
                            for &cid in &width_order {
                                if !add_cl(cid, &mut added, &cl_off, &cl_len, &lit_pool, &mut seen_clauses, &mut solver) {
                                    return (SatLiftOutcome::Continue, models_checked, solver.conflicts);
                                }
                            }
                            all_added = true;
                        }
                        continue;
                    }
                }

                // Every time in 1..=q_new/2 is covered! Verify against exact level tables.
                models_checked += 1;
                let mut g4 = [u64::MAX; 4];
                for i in 0..n {
                    let g = unsafe { *lvl.good4.get_unchecked(u[i] as usize) };
                    g4[0] &= g[0];
                    g4[1] &= g[1];
                    g4[2] &= g[2];
                    g4[3] &= g[3];
                }
                let has_g4 = (g4[0] | g4[1] | g4[2] | g4[3]) != 0;
                let div_obs = if !has_g4 {
                    lvl.check_div_obstruction(&u[..n], use_ext, use_wshift)
                } else {
                    None
                };
                let killed = has_g4
                    || div_obs.is_some()
                    || (lvl.n_chunks > 4 && lvl.find_witness_from_chunk(&u[..n], 4).is_some());
                if !killed {
                    match on_candidate(&u, &mut models_checked) {
                        Ok(true) => {}
                        Ok(false) => return (SatLiftOutcome::FoundStop, models_checked, solver.conflicts),
                        Err(()) => return (SatLiftOutcome::Stopped, models_checked, solver.conflicts),
                    }
                }
                if let Some((_, _, d_obs)) = div_obs {
                    if let Some(cl) = build_cost_box_clause(
                        n,
                        cu,
                        d_obs,
                        &u,
                        |i, a| vp[i] + (a as u32) * q_old,
                        |i, a| x_var(i, a),
                    ) {
                        if cl.is_empty() {
                            return (SatLiftOutcome::Continue, models_checked, solver.conflicts);
                        }
                        solver.add_clause(cl);
                        continue;
                    }
                }
                if block_buf.is_empty() {
                    return (SatLiftOutcome::Continue, models_checked, solver.conflicts);
                }
                solver.add_clause(block_buf.clone());
            }
        }
    }
}

fn mod_inv_u32(a: u32, m: u32) -> u32 {
    let (mut t, mut new_t) = (0i64, 1i64);
    let (mut r, mut new_r) = (m as i64, (a % m) as i64);
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    debug_assert_eq!(r, 1, "mod_inv_u32: {a} not invertible mod {m}");
    if t < 0 {
        t += m as i64;
    }
    t as u32
}

/// Factor `x > 0` into pairwise coprime prime powers `(p_r, e_r, p_r^e_r)` in ascending prime order.
fn factor_prime_powers(mut x: u32) -> Vec<(u32, u32, u32)> {
    let mut out = Vec::new();
    let mut d = 2u32;
    while (d as u64) * (d as u64) <= x as u64 {
        if x % d == 0 {
            let mut e = 0u32;
            let mut m = 1u32;
            while x % d == 0 {
                x /= d;
                e += 1;
                m *= d;
            }
            out.push((d, e, m));
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if x > 1 {
        out.push((x, 1, x));
    }
    out
}

/// Add Sinz sequential-counter `AtMost(vars, max_true)` using `aux_base..(aux_base + (vars.len()-1)*max_true)`.
fn add_at_most_k(solver: &mut CdclSolver, vars: &[usize], max_true: usize, aux_base: usize) {
    let n = vars.len();
    if max_true >= n {
        return;
    }
    if max_true == 0 {
        for &v in vars {
            solver.add_clause(vec![mk_lit(v, true)]);
        }
        return;
    }
    let s_var = |i: usize, j: usize| -> usize { aux_base + i * max_true + j };
    solver.add_clause(vec![mk_lit(vars[0], true), mk_lit(s_var(0, 0), false)]);
    for j in 1..max_true {
        solver.add_clause(vec![mk_lit(s_var(0, j), true)]);
    }
    for i in 1..(n - 1) {
        let xi = mk_lit(vars[i], true);
        solver.add_clause(vec![xi, mk_lit(s_var(i, 0), false)]);
        solver.add_clause(vec![mk_lit(s_var(i - 1, 0), true), mk_lit(s_var(i, 0), false)]);
        for j in 1..max_true {
            solver.add_clause(vec![
                xi,
                mk_lit(s_var(i - 1, j - 1), true),
                mk_lit(s_var(i, j), false),
            ]);
            solver.add_clause(vec![mk_lit(s_var(i - 1, j), true), mk_lit(s_var(i, j), false)]);
        }
        solver.add_clause(vec![xi, mk_lit(s_var(i - 1, max_true - 1), true)]);
    }
    solver.add_clause(vec![
        mk_lit(vars[n - 1], true),
        mk_lit(s_var(n - 2, max_true - 1), true),
    ]);
}

/// Fast witness search at an intermediate modulus `q = d * q_start` without a precomputed `LevelTables`.
fn find_witness_mod_q(n: usize, q: u32, q_start: u32, u: &[u32]) -> Option<u32> {
    let half_q = q / 2;
    let d = q / q_start;
    // 1. Check pure divisor multiples `t = k * q_start` first (strongest cross-factor witnesses)
    for k in 1..=(d / 2) {
        let t = k * q_start;
        let mut ok = true;
        for &ui in &u[..n] {
            if !crate::math::gap_holds(n as u32, t, q, ui) {
                ok = false;
                break;
            }
        }
        if ok {
            return Some(t);
        }
    }
    // 2. Strided probes across 1..=half_q
    let stride = (half_q / 64).max(1);
    let mut t = stride;
    while t <= half_q {
        let mut ok = true;
        for &ui in &u[..n] {
            if !crate::math::gap_holds(n as u32, t, q, ui) {
                ok = false;
                break;
            }
        }
        if ok {
            return Some(t);
        }
        t += stride;
    }
    // 3. Exhaustive scan 1..=half_q
    for t in 1..=half_q {
        let mut ok = true;
        for &ui in &u[..n] {
            if !crate::math::gap_holds(n as u32, t, q, ui) {
                ok = false;
                break;
            }
        }
        if ok {
            return Some(t);
        }
    }
    None
}

/// Check composite weighted-shift obstruction across all divisors `d_obs | d_mod` (`d_obs > 1`).
fn check_wshift_divisors(n: usize, d_mod: u32, u: &[u32]) -> Option<u32> {
    for d in 2..=d_mod {
        if d_mod % d == 0 && !crate::math::is_prime(d) && crate::math::has_weighted_shift(n as u32, d, &u[..n]) {
            return Some(d);
        }
    }
    None
}

/// Emit the exact grid-witness clause at time `t` (`1 <= t <= (d_mod * q_start) / 2`) over
/// per-coordinate residue variables mapped by `lit_for_res(i, a_mod)`.
#[inline]
fn build_exact_grid_clause<F>(
    n: usize,
    vp: &[u32; MAX_N],
    q_start: u32,
    d_mod: u32,
    t: u32,
    lits_buf: &mut Vec<Lit>,
    mut lit_for_res: F,
) where
    F: FnMut(usize, usize) -> Lit,
{
    let q64 = q_start as u64;
    let big_n = (n + 1) as u64;
    let g_t = crate::math::gcd(t, d_mod);
    let d_eff = d_mod / g_t;
    let t_eff = t / g_t;
    let q_eff = d_eff * q_start;
    let q_eff64 = q_eff as u64;
    let t_eff64 = t_eff as u64;
    let ti_inv = mod_inv_u32(t_eff % d_eff, d_eff);
    let thresh = (q_eff64 + big_n - 1) / big_n;
    let max_m = ((thresh.saturating_sub(1)) / q64 + 1) as u32;
    let full_scan = (2 * max_m + 2) >= d_eff;
    lits_buf.clear();
    for i in 0..n {
        let base_rem = (t_eff64 * (vp[i] as u64)) % q_eff64;
        let q_quot = (base_rem / q64) as u32;
        let rem_p = (base_rem % q64) as u32;
        let mut emit_m = |m: u32| {
            let rem_val = m * q_start + rem_p;
            if !crate::math::gap_holds(n as u32, 1, q_eff, rem_val) {
                let k = (m + d_eff - q_quot) % d_eff;
                let b = (k * ti_inv) % d_eff;
                let a_eff = (vp[i] + b * q_start) % d_eff;
                let mut a_p = a_eff;
                while a_p < d_mod {
                    lits_buf.push(lit_for_res(i, a_p as usize));
                    a_p += d_eff;
                }
            }
        };
        if full_scan {
            for m in 0..d_eff {
                emit_m(m);
            }
        } else {
            for m in 0..=max_m {
                emit_m(m);
            }
            for m in (d_eff - max_m - 1)..d_eff {
                emit_m(m);
            }
        }
    }
    lits_buf.sort_unstable();
    lits_buf.dedup();
}

/// Fast single-prime SAT feasibility prefilter (`mod p_r * q_start`).
/// Returns `Ok(false)` if proven UNSAT (kills `v_parent` immediately in ~50-200 us!).
#[allow(clippy::too_many_arguments)]
fn prefilter_single_prime(
    n: usize,
    vp: &[u32; MAX_N],
    q_start: u32,
    p_r: u32,
    max_zeros: usize,
    fix0_mod_p: bool,
    budget: u64,
    stop: &AtomicBool,
    deadline: Option<Instant>,
) -> (CdclResult, u64) {
    let pu = p_r as usize;
    let n_dec = n * pu;
    let mut next_var = n_dec;
    let sc_base = if max_zeros > 0 && max_zeros < n {
        let b = next_var;
        next_var += (n - 1) * max_zeros;
        b
    } else {
        0
    };
    let z_base = if !fix0_mod_p {
        let b = next_var;
        next_var += n;
        b
    } else {
        usize::MAX
    };
    let mut solver = CdclSolver::new_with_dec(next_var, n_dec);
    let xv = |i: usize, a: usize| -> usize { i * pu + a };
    for i in 0..n {
        let mut alo = Vec::with_capacity(pu);
        for a in 0..pu {
            alo.push(mk_lit(xv(i, a), false));
        }
        solver.add_clause(alo);
        for a in 0..pu {
            for b in (a + 1)..pu {
                solver.add_clause(vec![mk_lit(xv(i, a), true), mk_lit(xv(i, b), true)]);
            }
        }
    }
    let zero_vars: Vec<usize> = (0..n).map(|i| xv(i, 0)).collect();
    add_at_most_k(&mut solver, &zero_vars, max_zeros, sc_base);
    if fix0_mod_p {
        solver.add_clause(vec![mk_lit(xv(0, (vp[0] % p_r) as usize), false)]);
    } else {
        solver.add_clause(vec![mk_lit(z_base, false)]);
        for i in 0..n {
            let zi = z_base + i;
            for a in 2..pu {
                solver.add_clause(vec![mk_lit(zi, true), mk_lit(xv(i, a), true)]);
            }
            if i + 1 < n {
                solver.add_clause(vec![
                    mk_lit(zi, true),
                    mk_lit(xv(i, 0), true),
                    mk_lit(z_base + i + 1, false),
                ]);
            }
        }
    }
    if solver.unsat {
        return (CdclResult::Unsat, 0);
    }

    let q64 = q_start as u64;
    let c64 = p_r as u64;
    let big_n = (n + 1) as u64;
    let half_q = q_start / 2;
    let mut s_inv = [0u32; 16];
    for s in 1..p_r {
        s_inv[s as usize] = mod_inv_u32(s, p_r);
    }
    let mut k_masks = [0u8; MAX_N];
    let mut lits_buf: Vec<Lit> = Vec::with_capacity(n * 2);
    for j in 0..=half_q {
        if (j & 0x3FF) == 0 {
            if stop.load(Ordering::Relaxed) {
                return (CdclResult::Stopped, 0);
            }
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    stop.store(true, Ordering::Relaxed);
                    return (CdclResult::Stopped, 0);
                }
            }
        }
        let j64 = j as u64;
        let mut any_hit = false;
        for i in 0..n {
            let t = ((vp[i] as u64) * j64) % q64;
            let km = kalign_mask(t, q64, c64, big_n);
            k_masks[i] = km;
            if km != 0 {
                any_hit = true;
            }
        }
        if !any_hit {
            return (CdclResult::Unsat, 0);
        }
        for s in 1..p_r {
            let si = s_inv[s as usize];
            lits_buf.clear();
            for i in 0..n {
                let mut km = k_masks[i];
                while km != 0 {
                    let k = km.trailing_zeros();
                    km &= km - 1;
                    let a = (p_r - ((k * si) % p_r)) % p_r;
                    lits_buf.push(mk_lit(xv(i, a as usize), false));
                }
            }
            if lits_buf.is_empty() {
                return (CdclResult::Unsat, 0);
            }
            lits_buf.sort_unstable();
            lits_buf.dedup();
            solver.add_clause(lits_buf.clone());
            if solver.unsat {
                return (CdclResult::Unsat, 0);
            }
        }
    }
    let res = solver.solve(budget, stop, deadline);
    (res, solver.conflicts)
}

/// Lift a surviving vector `u_base mod q_base` by one prime factor `c` where `c | q_base`
/// (e.g. `21*p -> 147*p`, `c = 7`) with canonical symmetry breaking `u[fnz] == 1 (mod m_target)`
/// (where `fnz` is the first index with `u_base[i] % c != 0`).
#[allow(clippy::too_many_arguments)]
fn lift_divisible_prime_step_sat<F>(
    n: usize,
    lvl_fin: &LevelTables,
    c: u32,
    m_target: u32,
    q_base: u32,
    u_base: &[u32; MAX_N],
    use_ext: bool,
    use_wshift: bool,
    fix_fnz_to_one: bool,
    conflict_budget: u64,
    stop: &AtomicBool,
    deadline: Option<Instant>,
    on_candidate: &mut F,
) -> (SatLiftOutcome, u64, u64)
where
    F: FnMut(&[u32; MAX_N], &mut u64) -> Result<bool, ()>,
{
    let cu = c as usize;
    let q_fin = q_base * c;
    debug_assert_eq!(lvl_fin.q, q_fin);
    let n_dec = n * cu;
    let mut solver = CdclSolver::new_with_dec(n_dec, n_dec);
    let xv = |i: usize, b: usize| -> usize { i * cu + b };
    for i in 0..n {
        let mut alo = Vec::with_capacity(cu);
        for b in 0..cu {
            alo.push(mk_lit(xv(i, b), false));
        }
        solver.add_clause(alo);
        for b1 in 0..cu {
            for b2 in (b1 + 1)..cu {
                solver.add_clause(vec![mk_lit(xv(i, b1), true), mk_lit(xv(i, b2), true)]);
            }
        }
    }
    // Canonical kernel symmetry breaking for `(Z/m_target Z)*`: fix `u[fnz] == 1 (mod m_target)`
    if fix_fnz_to_one {
        if let Some(fnz) = (0..n).find(|&i| u_base[i] % c != 0) {
            let mut found_b = None;
            for b in 0..c {
                if (u_base[fnz] + b * q_base) % m_target == 1 {
                    found_b = Some(b as usize);
                    break;
                }
            }
            if let Some(bf) = found_b {
                solver.add_clause(vec![mk_lit(xv(fnz, bf), false)]);
            } else {
                return (SatLiftOutcome::Continue, 0, 0);
            }
        }
    }
    // Seed up to 64 witness clauses from `lvl_fin.witness_times`
    let mut lits_buf = Vec::with_capacity(n * 2);
    let n_wt = lvl_fin.witness_times.len().min(64);
    for wi in 0..n_wt {
        let wt = lvl_fin.witness_times[wi];
        lits_buf.clear();
        for i in 0..n {
            for b in 0..cu {
                let ui = u_base[i] + (b as u32) * q_base;
                if !crate::math::gap_holds(n as u32, wt, q_fin, ui) {
                    lits_buf.push(mk_lit(xv(i, b), false));
                }
            }
        }
        if lits_buf.is_empty() {
            return (SatLiftOutcome::Continue, 0, 0);
        }
        solver.add_clause(lits_buf.clone());
        if solver.unsat {
            return (SatLiftOutcome::Continue, 0, 0);
        }
    }
    let mut u = [0u32; MAX_N];
    let mut b_val = [0usize; MAX_N];
    let mut models_checked = 0u64;
    let mut rem_budget = conflict_budget;
    loop {
        if solver.unsat {
            return (SatLiftOutcome::Continue, models_checked, solver.conflicts);
        }
        if stop.load(Ordering::Relaxed) {
            return (SatLiftOutcome::Stopped, models_checked, solver.conflicts);
        }
        if rem_budget == 0 {
            return (SatLiftOutcome::BudgetExceeded, models_checked, solver.conflicts);
        }
        let before = solver.conflicts;
        let res = solver.solve(rem_budget, stop, deadline);
        let used = solver.conflicts - before;
        match res {
            CdclResult::Unsat => return (SatLiftOutcome::Continue, models_checked, solver.conflicts),
            CdclResult::Budget => return (SatLiftOutcome::BudgetExceeded, models_checked, solver.conflicts),
            CdclResult::Stopped => return (SatLiftOutcome::Stopped, models_checked, solver.conflicts),
            CdclResult::Sat => {
                models_checked += 1;
                rem_budget = rem_budget.saturating_sub(used.max(1));
                let mut g4 = [u64::MAX; 4];
                for i in 0..n {
                    let mut bi = 0usize;
                    for b in 0..cu {
                        if solver.model_val(xv(i, b)) {
                            bi = b;
                            break;
                        }
                    }
                    b_val[i] = bi;
                    let ui = u_base[i] + (bi as u32) * q_base;
                    u[i] = ui;
                    let g = unsafe { *lvl_fin.good4.get_unchecked(ui as usize) };
                    g4[0] &= g[0];
                    g4[1] &= g[1];
                    g4[2] &= g[2];
                    g4[3] &= g[3];
                }
                let mut witness_t: Option<u32> = None;
                if (g4[0] | g4[1] | g4[2] | g4[3]) != 0 {
                    for (w, &word) in g4.iter().enumerate() {
                        if word != 0 {
                            let idx = (w << 6) + (word.trailing_zeros() as usize);
                            if idx < lvl_fin.witness_times.len() {
                                witness_t = Some(lvl_fin.witness_times[idx]);
                                break;
                            }
                        }
                    }
                }
                let div_obs = if witness_t.is_none() {
                    lvl_fin.check_div_obstruction(&u[..n], use_ext, use_wshift)
                } else {
                    None
                };
                if witness_t.is_none() && div_obs.is_none() && lvl_fin.n_chunks > 4 {
                    witness_t = lvl_fin.find_witness_from_chunk(&u[..n], 4);
                }
                if let Some(wt) = witness_t {
                    lits_buf.clear();
                    for i in 0..n {
                        for b in 0..cu {
                            let ui = u_base[i] + (b as u32) * q_base;
                            if !crate::math::gap_holds(n as u32, wt, q_fin, ui) {
                                lits_buf.push(mk_lit(xv(i, b), false));
                            }
                        }
                    }
                    if lits_buf.is_empty() {
                        return (SatLiftOutcome::Continue, models_checked, solver.conflicts);
                    }
                    solver.add_clause(lits_buf.clone());
                } else if let Some((_, _, d_obs)) = div_obs {
                    if let Some(cl) = build_cost_box_clause(
                        n,
                        cu,
                        d_obs,
                        &u,
                        |i, b| u_base[i] + (b as u32) * q_base,
                        |i, b| xv(i, b),
                    ) {
                        if cl.is_empty() {
                            return (SatLiftOutcome::Continue, models_checked, solver.conflicts);
                        }
                        solver.add_clause(cl);
                    } else {
                        let block: Vec<Lit> = (0..n).map(|i| mk_lit(xv(i, b_val[i]), true)).collect();
                        solver.add_clause(block);
                    }
                } else {
                    match on_candidate(&u, &mut models_checked) {
                        Ok(true) => {}
                        Ok(false) => return (SatLiftOutcome::FoundStop, models_checked, solver.conflicts),
                        Err(()) => return (SatLiftOutcome::Stopped, models_checked, solver.conflicts),
                    }
                    let block: Vec<Lit> = (0..n).map(|i| mk_lit(xv(i, b_val[i]), true)).collect();
                    solver.add_clause(block);
                }
            }
        }
    }
}

/// Factored joint `mod-ell_rem` CDCL SAT lift encoder (`LR_SAT_JOINT`).
///
/// Uses a 3-stage architecture over the prime-power CRT factorization `ell_rem = prod_r p_r^{e_r}`:
/// 1. Single-prime feasibility prefilter (largest prime first, ~50-200 us): kills UNSAT factors immediately.
/// 2. Stand-alone lazy exact `z_pair` CEGAR on the smallest factor pair `d_pair = d1 * d2 <= 49`
///    (e.g. `20 = 4*5` for `140`, `21 = 3*7` for `147`), seeding only <= 96 initial grid clauses
///    and adding exact `z_pair` grid clauses lazily on witness hits; if `<= 16` survivors exist at
///    `d_pair < ell_rem`, lifts each directly by the remaining prime factor `ell_rem / d_pair`.
/// 3. Fallback full joint lazy `z_pair` CDCL + CEGAR with sharp witness & `p_r`-adic `wshift` clauses.
#[allow(clippy::too_many_arguments)]
pub fn sat_joint_lift<F>(
    n: usize,
    lvl_fin: &LevelTables,
    q_start: u32,
    ell_rem: u32,
    ell_fix_factor: u32,
    v_parent: &[u32],
    use_ext: bool,
    use_wshift: bool,
    conflict_budget: u64,
    stop: &AtomicBool,
    deadline: Option<Instant>,
    mut on_candidate: F,
) -> (SatLiftOutcome, u64, u64)
where
    F: FnMut(&[u32; MAX_N], &mut u64) -> Result<bool, ()>,
{
    debug_assert_eq!(v_parent.len(), n);
    debug_assert!(ell_rem > 1 && crate::math::gcd(ell_rem, q_start) == 1);
    let q_fin = q_start * ell_rem;
    debug_assert_eq!(lvl_fin.q, q_fin);

    let factors = factor_prime_powers(ell_rem);
    let n_fac = factors.len();
    if n_fac == 0 {
        return (SatLiftOutcome::Continue, 0, 0);
    }

    let mut vp = [0u32; MAX_N];
    for i in 0..n {
        vp[i] = v_parent[i] % q_start;
    }

    // Check feasibility of few_except at every prime divisor upfront, plus prime-power wshift bounds
    let mut max_zeros_fac = Vec::with_capacity(n_fac);
    let mut max_zeros_pp = Vec::with_capacity(n_fac);
    for &(p_r, e_r, m_r) in &factors {
        let eff_max_e: usize = if use_ext {
            few_except_max_e(n as u32, p_r).max(1) as usize
        } else {
            1
        };
        if eff_max_e >= n {
            return (SatLiftOutcome::Continue, 0, 0);
        }
        max_zeros_fac.push(n - eff_max_e - 1);
        let mut pp_mz = n;
        if use_wshift && e_r >= 2 {
            let k = (n + 1) as u32;
            let e_min = (eff_max_e + 1) as u32;
            let c1 = (2 * m_r - 1) / k + 1;
            let mut max_c_other = 0u32;
            let mut g = p_r;
            while g < m_r {
                let dg = m_r / g;
                let cg = g * ((2 * dg - 1) / k + 1);
                if cg > max_c_other {
                    max_c_other = cg;
                }
                g *= p_r;
            }
            let mut min_m = n as u32;
            for e in e_min..=(n as u32) {
                let base_c = e.saturating_mul(c1);
                let extra = if base_c >= m_r {
                    0
                } else if max_c_other == 0 {
                    u32::MAX / 2
                } else {
                    (m_r - base_c + max_c_other - 1) / max_c_other
                };
                let tot = e.saturating_add(extra);
                if tot < min_m {
                    min_m = tot;
                }
            }
            pp_mz = n.saturating_sub(min_m as usize);
        }
        max_zeros_pp.push(pp_mz);
    }

    let mut total_conflicts = 0u64;
    let mut total_checked = 0u64;
    let mut remaining_budget = conflict_budget;
    let dbg_joint = std::env::var("LR_SAT_JOINT_DEBUG").is_ok_and(|v| v != "0" && !v.is_empty());
    let t_dbg = if dbg_joint { Some(Instant::now()) } else { None };

    // Stage 1: Single-prime feasibility prefilter (smallest odd prime first: 3, 5, 7!)
    // Small primes have far fewer variables (n*3 vs n*7) and prove UNSAT in ~0.3ms (~150 conflicts),
    // avoiding 100ms+ stalls on p_r=7 before checking p_r=3 on odd chains like ell=147 (3,7,7).
    let mut fac_order: Vec<usize> = (0..n_fac).collect();
    fac_order.sort_unstable_by(|&a, &b| factors[a].0.cmp(&factors[b].0));
    for &r in &fac_order {
        let (p_r, _, m_r) = factors[r];
        if p_r < 3 {
            continue;
        }
        let fix0_p = ell_fix_factor == m_r || (ell_fix_factor > 1 && ell_fix_factor % p_r == 0);
        let stg1_budget = if p_r <= 3 {
            4_000
        } else if p_r <= 5 {
            6_000
        } else {
            4_000
        };
        let (res, confl) = prefilter_single_prime(
            n,
            &vp,
            q_start,
            p_r,
            max_zeros_fac[r],
            fix0_p,
            remaining_budget.min(stg1_budget),
            stop,
            deadline,
        );
        total_conflicts += confl;
        remaining_budget = remaining_budget.saturating_sub(confl);
        if dbg_joint {
            eprintln!("SJ_DBG stg1 ell={ell_rem} p_r={p_r} res={res:?} confl={confl} ms={:.2}", t_dbg.unwrap().elapsed().as_secs_f64()*1e3);
        }
        match res {
            CdclResult::Unsat => return (SatLiftOutcome::Continue, total_checked, total_conflicts),
            CdclResult::Stopped => return (SatLiftOutcome::Stopped, total_checked, total_conflicts),
            CdclResult::Sat | CdclResult::Budget => {}
        }
    }

    // Helper closure for adding single-factor constraints (1-hot, channeling, few_except, pp_wshift, symbreak, 2a grid)
    let q64 = q_start as u64;
    let big_n = (n + 1) as u64;
    let half_q_start = q_start / 2;

    // Stage 2: Stand-alone lazy exact `z_pair` CEGAR on the smallest pair `(r1, r2)` with `d_pair <= 49`
    if n_fac >= 2 {
        let mut best_pair: Option<(usize, usize, u32, u32, u32)> = None;
        for r1 in 0..n_fac {
            let d1 = if factors[r1].2 <= 7 { factors[r1].2 } else { factors[r1].0 };
            for r2 in (r1 + 1)..n_fac {
                let d2 = if factors[r2].2 <= 7 { factors[r2].2 } else { factors[r2].0 };
                let dp = d1 * d2;
                if dp <= 49 && best_pair.is_none_or(|bp| dp < bp.4) {
                    best_pair = Some((r1, r2, d1, d2, dp));
                }
            }
        }
        if let Some((r1, r2, d1, d2, d_pair)) = best_pair {
            let (p1, e1, m1) = factors[r1];
            let (p2, e2, m2) = factors[r2];
            let d1u = d1 as usize;
            let d2u = d2 as usize;
            let p1u = p1 as usize;
            let p2u = p2 as usize;
            // Effective prime-power exponents at the pair level (e.g. for 147 = 3*49, d2 = 7 so e2_eff = 1)
            let e1_eff = if d1 == m1 { e1 } else { 1 };
            let e2_eff = if d2 == m2 { e2 } else { 1 };
            let fix0_1 = ell_fix_factor == m1 || (ell_fix_factor > 1 && ell_fix_factor % d1 == 0);
            let fix0_2 = ell_fix_factor == m2 || (ell_fix_factor > 1 && ell_fix_factor % d2 == 0);

            // Decision variables FIRST: x1[n][d1], x2[n][d2]
            let x1_base = 0usize;
            let x2_base = n * d1u;
            let n_dec = x2_base + n * d2u;
            let mut nv = n_dec;
            let y1_base = if e1_eff == 1 { x1_base } else { let b = nv; nv += n * p1u; b };
            let y2_base = if e2_eff == 1 { x2_base } else { let b = nv; nv += n * p2u; b };
            let sc1_base = if max_zeros_fac[r1] > 0 && max_zeros_fac[r1] < n { let b = nv; nv += (n - 1) * max_zeros_fac[r1]; b } else { 0 };
            let sc2_base = if max_zeros_fac[r2] > 0 && max_zeros_fac[r2] < n { let b = nv; nv += (n - 1) * max_zeros_fac[r2]; b } else { 0 };
            let sc_pp1 = if e1_eff >= 2 && max_zeros_pp[r1] > 0 && max_zeros_pp[r1] < n { let b = nv; nv += (n - 1) * max_zeros_pp[r1]; b } else { 0 };
            let sc_pp2 = if e2_eff >= 2 && max_zeros_pp[r2] > 0 && max_zeros_pp[r2] < n { let b = nv; nv += (n - 1) * max_zeros_pp[r2]; b } else { 0 };
            let z1_base = if !fix0_1 { let b = nv; nv += n; b } else { usize::MAX };
            let z2_base = if !fix0_2 { let b = nv; nv += n; b } else { usize::MAX };
            let zp_base = nv;
            nv += n * (d_pair as usize);

            let x1v = |i: usize, a: usize| -> usize { x1_base + i * d1u + a };
            let x2v = |i: usize, a: usize| -> usize { x2_base + i * d2u + a };
            let y1v = |i: usize, b: usize| -> usize { y1_base + i * p1u + b };
            let y2v = |i: usize, b: usize| -> usize { y2_base + i * p2u + b };
            let zpv = |i: usize, a1: usize, a2: usize| -> usize { zp_base + i * (d_pair as usize) + a1 * d2u + a2 };

            let mut ps_solver = CdclSolver::new_with_dec(nv, n_dec);
            // Encode both factors
            for &(is_first, d_f, p_f, e_f, mz, pp_mz, sc_b, sc_ppb, zb, fix0_f) in &[
                (true, d1, p1, e1_eff, max_zeros_fac[r1], max_zeros_pp[r1], sc1_base, sc_pp1, z1_base, fix0_1),
                (false, d2, p2, e2_eff, max_zeros_fac[r2], max_zeros_pp[r2], sc2_base, sc_pp2, z2_base, fix0_2),
            ] {
                let du = d_f as usize;
                let pu = p_f as usize;
                let get_x = |i: usize, a: usize| if is_first { x1v(i, a) } else { x2v(i, a) };
                let get_y = |i: usize, b: usize| if is_first { y1v(i, b) } else { y2v(i, b) };
                for i in 0..n {
                    let mut alo = Vec::with_capacity(du);
                    for a in 0..du {
                        alo.push(mk_lit(get_x(i, a), false));
                    }
                    ps_solver.add_clause(alo);
                    for a in 0..du {
                        for b in (a + 1)..du {
                            ps_solver.add_clause(vec![mk_lit(get_x(i, a), true), mk_lit(get_x(i, b), true)]);
                        }
                    }
                    if e_f >= 2 {
                        let mut alo_y = Vec::with_capacity(pu);
                        for b in 0..pu {
                            alo_y.push(mk_lit(get_y(i, b), false));
                        }
                        ps_solver.add_clause(alo_y);
                        for b1 in 0..pu {
                            for b2 in (b1 + 1)..pu {
                                ps_solver.add_clause(vec![mk_lit(get_y(i, b1), true), mk_lit(get_y(i, b2), true)]);
                            }
                        }
                        for a in 0..du {
                            ps_solver.add_clause(vec![mk_lit(get_x(i, a), true), mk_lit(get_y(i, a % pu), false)]);
                        }
                        for b in 0..pu {
                            let mut cl = Vec::with_capacity(du / pu + 1);
                            cl.push(mk_lit(get_y(i, b), true));
                            let mut a = b;
                            while a < du {
                                cl.push(mk_lit(get_x(i, a), false));
                                a += pu;
                            }
                            ps_solver.add_clause(cl);
                        }
                    }
                }
                let zv: Vec<usize> = (0..n).map(|i| get_y(i, 0)).collect();
                add_at_most_k(&mut ps_solver, &zv, mz, sc_b);
                if e_f >= 2 && pp_mz < n {
                    let ppv: Vec<usize> = (0..n).map(|i| get_x(i, 0)).collect();
                    add_at_most_k(&mut ps_solver, &ppv, pp_mz, sc_ppb);
                }
                if fix0_f {
                    ps_solver.add_clause(vec![mk_lit(get_x(0, (vp[0] % d_f) as usize), false)]);
                } else {
                    ps_solver.add_clause(vec![mk_lit(zb, false)]);
                    for i in 0..n {
                        let zi = zb + i;
                        for a in 0..du {
                            if a % pu != 0 && a != 1 {
                                ps_solver.add_clause(vec![mk_lit(zi, true), mk_lit(get_x(i, a), true)]);
                            }
                        }
                        if e_f >= 2 {
                            for b in 2..pu {
                                ps_solver.add_clause(vec![mk_lit(zi, true), mk_lit(get_y(i, b), true)]);
                            }
                        }
                        if i + 1 < n {
                            ps_solver.add_clause(vec![
                                mk_lit(zi, true),
                                mk_lit(get_y(i, 0), true),
                                mk_lit(zb + i + 1, false),
                            ]);
                        }
                    }
                }
                // Prime-level 2a grid clauses (fast & compact)
                let c64 = p_f as u64;
                let mut s_inv = [0u32; 16];
                for s in 1..p_f {
                    s_inv[s as usize] = mod_inv_u32(s, p_f);
                }
                let mut k_masks = [0u8; MAX_N];
                let mut lits_buf: Vec<Lit> = Vec::with_capacity(n * 2);
                for j in 0..=half_q_start {
                    let j64 = j as u64;
                    let mut any_hit = false;
                    for i in 0..n {
                        let t = ((vp[i] as u64) * j64) % q64;
                        let km = kalign_mask(t, q64, c64, big_n);
                        k_masks[i] = km;
                        if km != 0 {
                            any_hit = true;
                        }
                    }
                    if !any_hit {
                        return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                    }
                    for s in 1..p_f {
                        let si = s_inv[s as usize];
                        lits_buf.clear();
                        for i in 0..n {
                            let mut km = k_masks[i];
                            while km != 0 {
                                let k = km.trailing_zeros();
                                km &= km - 1;
                                let a = (p_f - ((k * si) % p_f)) % p_f;
                                lits_buf.push(mk_lit(get_y(i, a as usize), false));
                            }
                        }
                        if lits_buf.is_empty() {
                            return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                        }
                        lits_buf.sort_unstable();
                        lits_buf.dedup();
                        ps_solver.add_clause(lits_buf.clone());
                        if ps_solver.unsat {
                            return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                        }
                    }
                }
                // Seed up to 48 prime-power clauses if e_f >= 2 (e.g. d=4)
                if e_f >= 2 {
                    let half_df = (d_f * q_start) / 2;
                    let step = (half_df / 48).max(1);
                    let mut t = 1u32;
                    while t <= half_df {
                        if t % p_f != 0 {
                            build_exact_grid_clause(n, &vp, q_start, d_f, t, &mut lits_buf, |i, a| {
                                mk_lit(get_x(i, a), false)
                            });
                            if lits_buf.is_empty() {
                                return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                            }
                            ps_solver.add_clause(lits_buf.clone());
                            if ps_solver.unsat {
                                return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                            }
                        }
                        t += step;
                    }
                }
            }

            // Channel z_pair -> (x1 & x2) with pure binary clauses (equisatisfiable since z_pair
            // appears ONLY positively in Stage 2 grid clauses and is excluded from decision_vars!)
            for i in 0..n {
                for a1 in 0..d1u {
                    let v1 = x1v(i, a1);
                    for a2 in 0..d2u {
                        let v2 = x2v(i, a2);
                        let zv = zpv(i, a1, a2);
                        ps_solver.add_clause(vec![mk_lit(zv, true), mk_lit(v1, false)]);
                        ps_solver.add_clause(vec![mk_lit(zv, true), mk_lit(v2, false)]);
                    }
                }
            }
            if ps_solver.unsat {
                return (SatLiftOutcome::Continue, total_checked, total_conflicts);
            }

            // Seed initial `d_pair` grid clauses (all pure `k * q_start` + strided probes)
            let q_pair = d_pair * q_start;
            let q_pair64 = q_pair as u64;
            let half_qp = q_pair / 2;
            let mut lits_buf: Vec<Lit> = Vec::with_capacity(n * 4);
            for k in 1..=(d_pair / 2) {
                let t = k * q_start;
                if t % d1 != 0 && t % d2 != 0 {
                    build_exact_grid_clause(n, &vp, q_start, d_pair, t, &mut lits_buf, |i, a_p| {
                        mk_lit(zpv(i, a_p % d1u, a_p % d2u), false)
                    });
                    if lits_buf.is_empty() {
                        return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                    }
                    ps_solver.add_clause(lits_buf.clone());
                    if ps_solver.unsat {
                        return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                    }
                }
            }
            let stride = (half_qp / 96).max(1);
            let mut t_seed = stride;
            while t_seed <= half_qp {
                if t_seed % d1 != 0 && t_seed % d2 != 0 {
                    build_exact_grid_clause(n, &vp, q_start, d_pair, t_seed, &mut lits_buf, |i, a_p| {
                        mk_lit(zpv(i, a_p % d1u, a_p % d2u), false)
                    });
                    if lits_buf.is_empty() {
                        return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                    }
                    ps_solver.add_clause(lits_buf.clone());
                    if ps_solver.unsat {
                        return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                    }
                }
                t_seed += stride;
            }

            // CRT weights modulo q_pair = q_start * d1 * d2
            let crt_ps = {
                let mo = d_pair;
                let inv = mod_inv_u32(mo % q_start, q_start) as u64;
                ((mo as u64) * inv) % q_pair64
            };
            let crt_p1 = {
                let mo = q_pair / d1;
                let inv = mod_inv_u32(mo % d1, d1) as u64;
                ((mo as u64) * inv) % q_pair64
            };
            let crt_p2 = {
                let mo = q_pair / d2;
                let inv = mod_inv_u32(mo % d2, d2) as u64;
                ((mo as u64) * inv) % q_pair64
            };

            let mut u_pair = [0u32; MAX_N];
            let mut a1_val = [0usize; MAX_N];
            let mut a2_val = [0usize; MAX_N];
            let mut pair_survs: Vec<[u32; MAX_N]> = Vec::new();
            let mut pair_done = false;
            let mut pair_overflow = false;

            loop {
                if ps_solver.unsat {
                    pair_done = true;
                    break;
                }
                if stop.load(Ordering::Relaxed) {
                    return (SatLiftOutcome::Stopped, total_checked, total_conflicts);
                }
                if (total_checked & 0xF) == 0 {
                    if let Some(dl) = deadline {
                        if Instant::now() >= dl {
                            stop.store(true, Ordering::Relaxed);
                            return (SatLiftOutcome::Stopped, total_checked, total_conflicts);
                        }
                    }
                }
                if remaining_budget == 0 {
                    return (SatLiftOutcome::BudgetExceeded, total_checked, total_conflicts);
                }
                let before = ps_solver.conflicts;
                let res = ps_solver.solve(remaining_budget, stop, deadline);
                let used = ps_solver.conflicts - before;
                total_conflicts += used;
                match res {
                    CdclResult::Unsat => {
                        if dbg_joint {
                            eprintln!("SJ_DBG stg2 d={d_pair} UNSAT chk={total_checked} confl={total_conflicts} surv={} ms={:.2}", pair_survs.len(), t_dbg.unwrap().elapsed().as_secs_f64()*1e3);
                        }
                        pair_done = true;
                        break;
                    }
                    CdclResult::Budget => {
                        if dbg_joint {
                            eprintln!("SJ_DBG stg2 d={d_pair} BUDGET chk={total_checked} confl={total_conflicts} surv={} ms={:.2}", pair_survs.len(), t_dbg.unwrap().elapsed().as_secs_f64()*1e3);
                        }
                        return (SatLiftOutcome::BudgetExceeded, total_checked, total_conflicts);
                    }
                    CdclResult::Stopped => {
                        if dbg_joint {
                            eprintln!("SJ_DBG stg2 d={d_pair} STOPPED chk={total_checked} confl={total_conflicts} surv={} ms={:.2}", pair_survs.len(), t_dbg.unwrap().elapsed().as_secs_f64()*1e3);
                        }
                        return (SatLiftOutcome::Stopped, total_checked, total_conflicts);
                    }
                    CdclResult::Sat => {
                        total_checked += 1;
                        remaining_budget = remaining_budget.saturating_sub(used.max(1));
                        for i in 0..n {
                            let mut a1 = 0usize;
                            for a in 0..d1u {
                                if ps_solver.model_val(x1v(i, a)) {
                                    a1 = a;
                                    break;
                                }
                            }
                            let mut a2 = 0usize;
                            for a in 0..d2u {
                                if ps_solver.model_val(x2v(i, a)) {
                                    a2 = a;
                                    break;
                                }
                            }
                            a1_val[i] = a1;
                            a2_val[i] = a2;
                            u_pair[i] = (((vp[i] as u64) * crt_ps
                                + (a1 as u64) * crt_p1
                                + (a2 as u64) * crt_p2)
                                % q_pair64) as u32;
                        }
                        // Fast witness check at q_pair (uses lvl_fin.good4 directly if d_pair == ell_rem!)
                        let witness_t = if d_pair == ell_rem {
                            let mut g4 = [u64::MAX; 4];
                            for i in 0..n {
                                let g = unsafe { *lvl_fin.good4.get_unchecked(u_pair[i] as usize) };
                                g4[0] &= g[0];
                                g4[1] &= g[1];
                                g4[2] &= g[2];
                                g4[3] &= g[3];
                            }
                            let mut wt_opt = None;
                            if (g4[0] | g4[1] | g4[2] | g4[3]) != 0 {
                                for (w, &word) in g4.iter().enumerate() {
                                    if word != 0 {
                                        let idx = (w << 6) + (word.trailing_zeros() as usize);
                                        if idx < lvl_fin.witness_times.len() {
                                            wt_opt = Some(lvl_fin.witness_times[idx]);
                                            break;
                                        }
                                    }
                                }
                            }
                            if wt_opt.is_none() && lvl_fin.n_chunks > 4 {
                                wt_opt = lvl_fin.find_witness_from_chunk(&u_pair[..n], 4);
                            }
                            wt_opt
                        } else {
                            find_witness_mod_q(n, q_pair, q_start, &u_pair)
                        };

                        if let Some(wt) = witness_t {
                            // Add EXACT grid clause at `wt` (single-factor if wt divides d1 or d2, else z_pair)!
                            if wt % d2 == 0 {
                                build_exact_grid_clause(n, &vp, q_start, d1, wt / d2, &mut lits_buf, |i, a| {
                                    mk_lit(x1v(i, a), false)
                                });
                            } else if wt % d1 == 0 {
                                build_exact_grid_clause(n, &vp, q_start, d2, wt / d1, &mut lits_buf, |i, a| {
                                    mk_lit(x2v(i, a), false)
                                });
                            } else {
                                build_exact_grid_clause(n, &vp, q_start, d_pair, wt, &mut lits_buf, |i, a_p| {
                                    mk_lit(zpv(i, a_p % d1u, a_p % d2u), false)
                                });
                            }
                            if lits_buf.is_empty() {
                                pair_done = true;
                                break;
                            }
                            ps_solver.add_clause(lits_buf.clone());
                            continue;
                        }

                        // Check composite wshift obstruction at divisors of d_pair
                        let div_obs = if use_wshift {
                            if d_pair == ell_rem {
                                lvl_fin.check_div_obstruction(&u_pair[..n], use_ext, use_wshift).map(|x| x.2)
                            } else {
                                check_wshift_divisors(n, d_pair, &u_pair)
                            }
                        } else {
                            None
                        };
                        if let Some(d_obs) = div_obs {
                            let d_r1 = crate::math::gcd(d1, d_obs);
                            let d_r2 = crate::math::gcd(d2, d_obs);
                            if d_r1 == 1 && d_r2 == 1 {
                                pair_done = true;
                                break;
                            }
                            if (d_r1 > 1) ^ (d_r2 > 1) {
                                let cost_cl = if d_r1 > 1 {
                                    build_cost_box_clause(
                                        n,
                                        d1u,
                                        d_obs,
                                        &u_pair,
                                        |i, a| (((vp[i] as u64) * crt_ps + (a as u64) * crt_p1) % q_pair64) as u32,
                                        |i, a| x1v(i, a),
                                    )
                                } else {
                                    build_cost_box_clause(
                                        n,
                                        d2u,
                                        d_obs,
                                        &u_pair,
                                        |i, a| (((vp[i] as u64) * crt_ps + (a as u64) * crt_p2) % q_pair64) as u32,
                                        |i, a| x2v(i, a),
                                    )
                                };
                                if let Some(cl) = cost_cl {
                                    if cl.is_empty() {
                                        pair_done = true;
                                        break;
                                    }
                                    ps_solver.add_clause(cl);
                                    continue;
                                }
                            }
                            let mut cl = Vec::with_capacity(n * 4);
                            for &(is_first, d_f, p_f, e_f) in &[(true, d1, p1, e1_eff), (false, d2, p2, e2_eff)] {
                                let d_r = crate::math::gcd(d_f, d_obs);
                                if d_r <= 1 {
                                    continue;
                                }
                                let du = d_f as usize;
                                for i in 0..n {
                                    let ai = if is_first { a1_val[i] as u32 } else { a2_val[i] as u32 };
                                    let xv_fn = |a: usize| if is_first { x1v(i, a) } else { x2v(i, a) };
                                    let yv_fn = |b: usize| if is_first { y1v(i, b) } else { y2v(i, b) };
                                    let g_ir = crate::math::gcd(ai, d_r);
                                    if g_ir == 1 {
                                        cl.push(mk_lit(yv_fn(0), false));
                                    } else if g_ir == d_r {
                                        if d_r == d_f {
                                            cl.push(mk_lit(xv_fn(0), true));
                                        } else if d_r == p_f {
                                            cl.push(mk_lit(yv_fn(0), true));
                                        } else {
                                            for a in 0..du {
                                                if crate::math::gcd(a as u32, d_r) != g_ir {
                                                    cl.push(mk_lit(xv_fn(a), false));
                                                }
                                            }
                                        }
                                    } else if e_f == 2 && d_r == d_f {
                                        cl.push(mk_lit(yv_fn(0), true));
                                        cl.push(mk_lit(xv_fn(0), false));
                                    } else {
                                        for a in 0..du {
                                            if crate::math::gcd(a as u32, d_r) != g_ir {
                                                cl.push(mk_lit(xv_fn(a), false));
                                            }
                                        }
                                    }
                                }
                            }
                            if cl.is_empty() {
                                for i in 0..n {
                                    cl.push(mk_lit(x1v(i, a1_val[i]), true));
                                    cl.push(mk_lit(x2v(i, a2_val[i]), true));
                                }
                            }
                            ps_solver.add_clause(cl);
                            continue;
                        }

                        // Model survived `d_pair`!
                        if d_pair == ell_rem {
                            match on_candidate(&u_pair, &mut total_checked) {
                                Ok(true) => {}
                                Ok(false) => return (SatLiftOutcome::FoundStop, total_checked, total_conflicts),
                                Err(()) => return (SatLiftOutcome::Stopped, total_checked, total_conflicts),
                            }
                        } else {
                            pair_survs.push(u_pair);
                            if pair_survs.len() > 16 {
                                pair_overflow = true;
                                break;
                            }
                        }
                        let mut block = Vec::with_capacity(n * 2);
                        for i in 0..n {
                            block.push(mk_lit(x1v(i, a1_val[i]), true));
                            block.push(mk_lit(x2v(i, a2_val[i]), true));
                        }
                        ps_solver.add_clause(block);
                    }
                }
            }

            if pair_done {
                if d_pair == ell_rem || pair_survs.is_empty() {
                    return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                }
                // `1..=16` surviving `u_pair`s at `d_pair < ell_rem`: lift each directly by `c_rem = ell_rem / d_pair`!
                let c_rem = ell_rem / d_pair;
                if crate::math::is_prime(c_rem) && ell_fix_factor % c_rem != 0 {
                    if !q_pair.is_multiple_of(c_rem) {
                        // Coprime remaining prime (e.g. `140 / 20 = 7`)!
                        for u_p in &pair_survs {
                            let (out, chk, conf) = sat_prime_lift(
                                n,
                                lvl_fin,
                                c_rem,
                                q_pair,
                                &u_p[..n],
                                use_ext,
                                use_wshift,
                                remaining_budget,
                                stop,
                                deadline,
                                &mut on_candidate,
                            );
                            total_checked += chk;
                            total_conflicts += conf;
                            remaining_budget = remaining_budget.saturating_sub(conf);
                            match out {
                                SatLiftOutcome::Continue => {}
                                SatLiftOutcome::FoundStop | SatLiftOutcome::Stopped => {
                                    return (out, total_checked, total_conflicts);
                                }
                                SatLiftOutcome::BudgetExceeded => {
                                    return (SatLiftOutcome::BudgetExceeded, total_checked, total_conflicts);
                                }
                            }
                        }
                        return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                    } else if d_pair * c_rem == ell_rem {
                        // Divisible remaining prime power step (e.g. `147 / 21 = 7`, `m_target = 49`)!
                        let m_target = factors.iter().find(|f| f.0 == c_rem).map(|f| f.2).unwrap_or(c_rem * c_rem);
                        if m_target == c_rem * c_rem {
                            for u_p in &pair_survs {
                                let (out, chk, conf) = lift_divisible_prime_step_sat(
                                    n,
                                    lvl_fin,
                                    c_rem,
                                    m_target,
                                    q_pair,
                                    u_p,
                                    use_ext,
                                    use_wshift,
                                    true,
                                    remaining_budget,
                                    stop,
                                    deadline,
                                    &mut on_candidate,
                                );
                                total_checked += chk;
                                total_conflicts += conf;
                                remaining_budget = remaining_budget.saturating_sub(conf);
                                match out {
                                    SatLiftOutcome::Continue => {}
                                    SatLiftOutcome::FoundStop | SatLiftOutcome::Stopped => {
                                        return (out, total_checked, total_conflicts);
                                    }
                                    SatLiftOutcome::BudgetExceeded => {
                                        return (SatLiftOutcome::BudgetExceeded, total_checked, total_conflicts);
                                    }
                                }
                            }
                            return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                        }
                    }
                }
            }
            let _ = pair_overflow;
        }
    }

    // Stage 3: Full joint lazy CDCL solver (fallback when `d_pair < ell_rem` had > 16 survivors or single prime power)
    let mut next_var = 0usize;
    let mut x_base = vec![0usize; n_fac];
    let mut y_base = vec![0usize; n_fac];
    let mut amo_base = vec![0usize; n_fac];
    let mut sc_base = vec![0usize; n_fac];
    let mut sc_pp_base = vec![0usize; n_fac];
    let mut z_base = vec![usize::MAX; n_fac];

    // Allocate decision variables `x_r` FIRST so VSIDS branches ONLY on `x_r`!
    for (r, &(_, _, m_r)) in factors.iter().enumerate() {
        x_base[r] = next_var;
        next_var += n * (m_r as usize);
    }
    let n_dec = next_var;
    for (r, &(p_r, e_r, m_r)) in factors.iter().enumerate() {
        let mu = m_r as usize;
        let pu = p_r as usize;
        if e_r == 1 {
            y_base[r] = x_base[r];
        } else {
            y_base[r] = next_var;
            next_var += n * pu;
        }
        if mu > 8 {
            amo_base[r] = next_var;
            next_var += n * (mu - 1);
        }
        let mz = max_zeros_fac[r];
        if mz > 0 && mz < n {
            sc_base[r] = next_var;
            next_var += (n - 1) * mz;
        }
        let pp_mz = max_zeros_pp[r];
        if pp_mz > 0 && pp_mz < n {
            sc_pp_base[r] = next_var;
            next_var += (n - 1) * pp_mz;
        }
        if ell_fix_factor != m_r {
            z_base[r] = next_var;
            next_var += n;
        }
    }

    struct PairSpec {
        r1: usize,
        r2: usize,
        d1: u32,
        d2: u32,
        d_pair: u32,
        base: usize,
    }
    let mut pair_specs: Vec<PairSpec> = Vec::new();
    for r1 in 0..n_fac {
        let d1 = if factors[r1].2 <= 7 { factors[r1].2 } else { factors[r1].0 };
        for r2 in (r1 + 1)..n_fac {
            let d2 = if factors[r2].2 <= 7 { factors[r2].2 } else { factors[r2].0 };
            let d_pair = d1 * d2;
            if d_pair <= 49 {
                let base = next_var;
                next_var += n * (d_pair as usize);
                pair_specs.push(PairSpec { r1, r2, d1, d2, d_pair, base });
            }
        }
    }

    let x_var = |r: usize, i: usize, a: usize| -> usize { x_base[r] + i * (factors[r].2 as usize) + a };
    let y_var = |r: usize, i: usize, b: usize| -> usize { y_base[r] + i * (factors[r].0 as usize) + b };
    let z_pair_var = |ps: &PairSpec, i: usize, a1: usize, a2: usize| -> usize {
        ps.base + i * (ps.d_pair as usize) + a1 * (ps.d2 as usize) + a2
    };

    let mut solver = CdclSolver::new_with_dec(next_var, n_dec);
    let mut lits_buf: Vec<Lit> = Vec::with_capacity(n * 6);

    for (r, &(p_r, e_r, m_r)) in factors.iter().enumerate() {
        let mu = m_r as usize;
        let pu = p_r as usize;
        for i in 0..n {
            let mut alo = Vec::with_capacity(mu);
            for a in 0..mu {
                alo.push(mk_lit(x_var(r, i, a), false));
            }
            solver.add_clause(alo);
            if mu <= 8 {
                for a in 0..mu {
                    for b in (a + 1)..mu {
                        solver.add_clause(vec![mk_lit(x_var(r, i, a), true), mk_lit(x_var(r, i, b), true)]);
                    }
                }
            } else {
                let vars_i: Vec<usize> = (0..mu).map(|a| x_var(r, i, a)).collect();
                add_at_most_k(&mut solver, &vars_i, 1, amo_base[r] + i * (mu - 1));
            }
            if e_r >= 2 {
                let mut alo_y = Vec::with_capacity(pu);
                for b in 0..pu {
                    alo_y.push(mk_lit(y_var(r, i, b), false));
                }
                solver.add_clause(alo_y);
                for b1 in 0..pu {
                    for b2 in (b1 + 1)..pu {
                        solver.add_clause(vec![mk_lit(y_var(r, i, b1), true), mk_lit(y_var(r, i, b2), true)]);
                    }
                }
                for a in 0..mu {
                    solver.add_clause(vec![mk_lit(x_var(r, i, a), true), mk_lit(y_var(r, i, a % pu), false)]);
                }
                for b in 0..pu {
                    let mut cl = Vec::with_capacity(mu / pu + 1);
                    cl.push(mk_lit(y_var(r, i, b), true));
                    let mut a = b;
                    while a < mu {
                        cl.push(mk_lit(x_var(r, i, a), false));
                        a += pu;
                    }
                    solver.add_clause(cl);
                }
            }
        }
        let zero_vars: Vec<usize> = (0..n).map(|i| y_var(r, i, 0)).collect();
        add_at_most_k(&mut solver, &zero_vars, max_zeros_fac[r], sc_base[r]);
        if max_zeros_pp[r] < n {
            let pp_zero_vars: Vec<usize> = (0..n).map(|i| x_var(r, i, 0)).collect();
            add_at_most_k(&mut solver, &pp_zero_vars, max_zeros_pp[r], sc_pp_base[r]);
        }
        if ell_fix_factor == m_r {
            solver.add_clause(vec![mk_lit(x_var(r, 0, (vp[0] % m_r) as usize), false)]);
        } else {
            let zb = z_base[r];
            solver.add_clause(vec![mk_lit(zb, false)]);
            for i in 0..n {
                let zi = zb + i;
                for a in 0..mu {
                    if a % pu != 0 && a != 1 {
                        solver.add_clause(vec![mk_lit(zi, true), mk_lit(x_var(r, i, a), true)]);
                    }
                }
                if e_r >= 2 {
                    for b in 2..pu {
                        solver.add_clause(vec![mk_lit(zi, true), mk_lit(y_var(r, i, b), true)]);
                    }
                }
                if i + 1 < n {
                    solver.add_clause(vec![
                        mk_lit(zi, true),
                        mk_lit(y_var(r, i, 0), true),
                        mk_lit(zb + i + 1, false),
                    ]);
                }
            }
        }
        if solver.unsat {
            return (SatLiftOutcome::Continue, total_checked, total_conflicts);
        }

        // Prime-level 2a clauses
        let c64 = p_r as u64;
        let mut s_inv = [0u32; 16];
        for s in 1..p_r {
            s_inv[s as usize] = mod_inv_u32(s, p_r);
        }
        let mut k_masks = [0u8; MAX_N];
        for j in 0..=half_q_start {
            let j64 = j as u64;
            let mut any_hit = false;
            for i in 0..n {
                let t = ((vp[i] as u64) * j64) % q64;
                let km = kalign_mask(t, q64, c64, big_n);
                k_masks[i] = km;
                if km != 0 {
                    any_hit = true;
                }
            }
            if !any_hit {
                return (SatLiftOutcome::Continue, total_checked, total_conflicts);
            }
            for s in 1..p_r {
                let si = s_inv[s as usize];
                lits_buf.clear();
                for i in 0..n {
                    let mut km = k_masks[i];
                    while km != 0 {
                        let k = km.trailing_zeros();
                        km &= km - 1;
                        let a = (p_r - ((k * si) % p_r)) % p_r;
                        lits_buf.push(mk_lit(y_var(r, i, a as usize), false));
                    }
                }
                if lits_buf.is_empty() {
                    return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                }
                lits_buf.sort_unstable();
                lits_buf.dedup();
                solver.add_clause(lits_buf.clone());
                if solver.unsat {
                    return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                }
            }
        }
        // Seed up to 48 higher prime-power clauses (rest learned lazily)
        if e_r >= 2 {
            let half_mr = (m_r * q_start) / 2;
            let step = (half_mr / 48).max(1);
            let mut t = 1u32;
            while t <= half_mr {
                if t % p_r != 0 {
                    build_exact_grid_clause(n, &vp, q_start, m_r, t, &mut lits_buf, |i, a| {
                        mk_lit(x_var(r, i, a), false)
                    });
                    if lits_buf.is_empty() {
                        return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                    }
                    solver.add_clause(lits_buf.clone());
                    if solver.unsat {
                        return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                    }
                }
                t += step;
            }
        }
    }

    // Channel z_pair & seed <= 32 initial clauses per pair (rest added lazily on witness hit!)
    for ps in &pair_specs {
        let d1u = ps.d1 as usize;
        let d2u = ps.d2 as usize;
        let use_x1 = ps.d1 == factors[ps.r1].2;
        let use_x2 = ps.d2 == factors[ps.r2].2;
        for i in 0..n {
            for a1 in 0..d1u {
                let v1 = if use_x1 { x_var(ps.r1, i, a1) } else { y_var(ps.r1, i, a1) };
                for a2 in 0..d2u {
                    let v2 = if use_x2 { x_var(ps.r2, i, a2) } else { y_var(ps.r2, i, a2) };
                    let zv = z_pair_var(ps, i, a1, a2);
                    solver.add_clause(vec![mk_lit(zv, true), mk_lit(v1, false)]);
                    solver.add_clause(vec![mk_lit(zv, true), mk_lit(v2, false)]);
                    solver.add_clause(vec![mk_lit(v1, true), mk_lit(v2, true), mk_lit(zv, false)]);
                }
            }
        }
        let half_qp = (ps.d_pair * q_start) / 2;
        let step = (half_qp / 32).max(1);
        let mut t = step;
        while t <= half_qp {
            if t % ps.d1 != 0 && t % ps.d2 != 0 {
                build_exact_grid_clause(n, &vp, q_start, ps.d_pair, t, &mut lits_buf, |i, a_p| {
                    mk_lit(z_pair_var(ps, i, a_p % d1u, a_p % d2u), false)
                });
                if lits_buf.is_empty() {
                    return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                }
                solver.add_clause(lits_buf.clone());
                if solver.unsat {
                    return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                }
            }
            t += step;
        }
    }

    let q_fin64 = q_fin as u64;
    let crt_w_start: u64 = {
        let m_other = ell_rem;
        let inv = mod_inv_u32(m_other % q_start, q_start) as u64;
        ((m_other as u64) * inv) % q_fin64
    };
    let mut crt_w = vec![0u64; n_fac];
    for (r, &(_, _, m_r)) in factors.iter().enumerate() {
        let m_other = q_fin / m_r;
        let inv = mod_inv_u32(m_other % m_r, m_r) as u64;
        crt_w[r] = ((m_other as u64) * inv) % q_fin64;
    }

    let mut a_val = vec![vec![0u32; n_fac]; n];
    let mut u = [0u32; MAX_N];

    loop {
        if solver.unsat {
            return (SatLiftOutcome::Continue, total_checked, total_conflicts);
        }
        if stop.load(Ordering::Relaxed) {
            return (SatLiftOutcome::Stopped, total_checked, total_conflicts);
        }
        if (total_checked & 0xF) == 0 {
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    stop.store(true, Ordering::Relaxed);
                    return (SatLiftOutcome::Stopped, total_checked, total_conflicts);
                }
            }
        }
        if remaining_budget == 0 {
            return (SatLiftOutcome::BudgetExceeded, total_checked, total_conflicts);
        }
        let before = solver.conflicts;
        let res = solver.solve(remaining_budget, stop, deadline);
        let used = solver.conflicts - before;
        total_conflicts += used;

        match res {
            CdclResult::Unsat => return (SatLiftOutcome::Continue, total_checked, total_conflicts),
            CdclResult::Budget => return (SatLiftOutcome::BudgetExceeded, total_checked, total_conflicts),
            CdclResult::Stopped => return (SatLiftOutcome::Stopped, total_checked, total_conflicts),
            CdclResult::Sat => {
                total_checked += 1;
                remaining_budget = remaining_budget.saturating_sub(used.max(1));

                let mut g4 = [u64::MAX; 4];
                for i in 0..n {
                    let mut ui = ((vp[i] as u64) * crt_w_start) % q_fin64;
                    for (r, &(_, _, m_r)) in factors.iter().enumerate() {
                        let mu = m_r as usize;
                        let mut ai = 0u32;
                        for a in 0..mu {
                            if solver.model_val(x_var(r, i, a)) {
                                ai = a as u32;
                                break;
                            }
                        }
                        a_val[i][r] = ai;
                        ui = (ui + (ai as u64) * crt_w[r]) % q_fin64;
                    }
                    let ui32 = ui as u32;
                    u[i] = ui32;
                    let g = unsafe { *lvl_fin.good4.get_unchecked(ui32 as usize) };
                    g4[0] &= g[0];
                    g4[1] &= g[1];
                    g4[2] &= g[2];
                    g4[3] &= g[3];
                }

                let mut witness_t: Option<u32> = None;
                if (g4[0] | g4[1] | g4[2] | g4[3]) != 0 {
                    let mut best_d = u32::MAX;
                    let mut best_wt = 0u32;
                    for (w, &word_init) in g4.iter().enumerate() {
                        let mut word = word_init;
                        while word != 0 {
                            let b = word.trailing_zeros() as usize;
                            word &= word - 1;
                            let idx = (w << 6) + b;
                            if idx < lvl_fin.witness_times.len() {
                                let wt = lvl_fin.witness_times[idx];
                                let d_wt = ell_rem / crate::math::gcd(wt, ell_rem);
                                if d_wt < best_d {
                                    best_d = d_wt;
                                    best_wt = wt;
                                }
                            }
                        }
                    }
                    if best_wt != 0 {
                        witness_t = Some(best_wt);
                    }
                }

                let div_obs = if witness_t.is_none() {
                    lvl_fin.check_div_obstruction(&u[..n], use_ext, use_wshift)
                } else {
                    None
                };

                if witness_t.is_none() && div_obs.is_none() && lvl_fin.n_chunks > 4 {
                    witness_t = lvl_fin.find_witness_from_chunk(&u[..n], 4);
                }

                if let Some(wt) = witness_t {
                    let d_wt = ell_rem / crate::math::gcd(wt, ell_rem);
                    // If `d_wt` divides a single factor `m_r`, emit the EXACT single-factor grid clause!
                    if let Some((r_one, &(_, _, m_r))) = factors.iter().enumerate().find(|(_, f)| f.2 % d_wt == 0) {
                        let t_sub = wt / (ell_rem / m_r);
                        build_exact_grid_clause(n, &vp, q_start, m_r, t_sub, &mut lits_buf, |i, a| {
                            mk_lit(x_var(r_one, i, a), false)
                        });
                        if lits_buf.is_empty() {
                            return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                        }
                        solver.add_clause(lits_buf.clone());
                        continue;
                    }
                    // If `d_wt` divides a `PairSpec` `d_pair`, emit the EXACT `z_pair` grid clause!
                    if let Some(ps) = pair_specs.iter().find(|ps| ps.d_pair % d_wt == 0) {
                        let t_sub = wt / (ell_rem / ps.d_pair);
                        let d1u = ps.d1 as usize;
                        let d2u = ps.d2 as usize;
                        build_exact_grid_clause(n, &vp, q_start, ps.d_pair, t_sub, &mut lits_buf, |i, a_p| {
                            mk_lit(z_pair_var(ps, i, a_p % d1u, a_p % d2u), false)
                        });
                        if lits_buf.is_empty() {
                            return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                        }
                        solver.add_clause(lits_buf.clone());
                        continue;
                    }

                    // Otherwise emit sharp generalized witness conflict clause!
                    let mut active: Vec<usize> = Vec::with_capacity(n_fac);
                    for (r, &(_, _, m_r)) in factors.iter().enumerate() {
                        if crate::math::gcd(m_r, d_wt) > 1 {
                            active.push(r);
                        }
                    }
                    if active.is_empty() {
                        return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                    }
                    let r_piv = *active.iter().max_by_key(|&&r| factors[r].2).unwrap();
                    let m_piv = factors[r_piv].2 as usize;
                    let w_piv = crt_w[r_piv];
                    let mut cl = Vec::with_capacity(n * (active.len() + 3));
                    let mut bad_a_buf = Vec::with_capacity(m_piv);
                    for i in 0..n {
                        let mut u_base = ((vp[i] as u64) * crt_w_start) % q_fin64;
                        for (r, _) in factors.iter().enumerate() {
                            if r != r_piv {
                                u_base = (u_base + (a_val[i][r] as u64) * crt_w[r]) % q_fin64;
                            }
                        }
                        bad_a_buf.clear();
                        for a in 0..m_piv {
                            let u_cand = ((u_base + (a as u64) * w_piv) % q_fin64) as u32;
                            if !crate::math::gap_holds(n as u32, wt, q_fin, u_cand) {
                                bad_a_buf.push(a);
                            }
                        }
                        for &r in &active {
                            if r != r_piv {
                                cl.push(mk_lit(x_var(r, i, a_val[i][r] as usize), true));
                            }
                        }
                        if bad_a_buf.is_empty() {
                        } else if bad_a_buf.len() + 1 >= m_piv {
                            cl.push(mk_lit(x_var(r_piv, i, a_val[i][r_piv] as usize), true));
                        } else {
                            for &a in &bad_a_buf {
                                cl.push(mk_lit(x_var(r_piv, i, a), false));
                            }
                        }
                    }
                    if cl.is_empty() {
                        return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                    }
                    solver.add_clause(cl);
                } else if let Some((_, _, d_obs)) = div_obs {
                    let mut single_r: Option<usize> = None;
                    let mut active_cnt = 0usize;
                    for (r, &(_, _, m_r)) in factors.iter().enumerate() {
                        if crate::math::gcd(m_r, d_obs) > 1 {
                            single_r = Some(r);
                            active_cnt += 1;
                        }
                    }
                    if active_cnt == 0 {
                        return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                    }
                    if active_cnt == 1 {
                        let r_one = single_r.unwrap();
                        let m_r = factors[r_one].2 as usize;
                        let w_r = crt_w[r_one];
                        if let Some(cl) = build_cost_box_clause(
                            n,
                            m_r,
                            d_obs,
                            &u,
                            |i, a| (((vp[i] as u64) * crt_w_start + (a as u64) * w_r) % q_fin64) as u32,
                            |i, a| x_var(r_one, i, a),
                        ) {
                            if cl.is_empty() {
                                return (SatLiftOutcome::Continue, total_checked, total_conflicts);
                            }
                            solver.add_clause(cl);
                            continue;
                        }
                    }
                    let mut cl = Vec::with_capacity(n * n_fac * 2);
                    for (r, &(p_r, e_r, m_r)) in factors.iter().enumerate() {
                        let d_r = crate::math::gcd(m_r, d_obs);
                        if d_r <= 1 {
                            continue;
                        }
                        let mu = m_r as usize;
                        for i in 0..n {
                            let ai = a_val[i][r];
                            let g_ir = crate::math::gcd(ai, d_r);
                            if g_ir == 1 {
                                cl.push(mk_lit(y_var(r, i, 0), false));
                            } else if g_ir == d_r {
                                if d_r == m_r {
                                    cl.push(mk_lit(x_var(r, i, 0), true));
                                } else if d_r == p_r {
                                    cl.push(mk_lit(y_var(r, i, 0), true));
                                } else {
                                    for a in 0..mu {
                                        if crate::math::gcd(a as u32, d_r) != g_ir {
                                            cl.push(mk_lit(x_var(r, i, a), false));
                                        }
                                    }
                                }
                            } else if e_r == 2 && d_r == m_r {
                                cl.push(mk_lit(y_var(r, i, 0), true));
                                cl.push(mk_lit(x_var(r, i, 0), false));
                            } else {
                                for a in 0..mu {
                                    if crate::math::gcd(a as u32, d_r) != g_ir {
                                        cl.push(mk_lit(x_var(r, i, a), false));
                                    }
                                }
                            }
                        }
                    }
                    if cl.is_empty() {
                        for i in 0..n {
                            for r in 0..n_fac {
                                cl.push(mk_lit(x_var(r, i, a_val[i][r] as usize), true));
                            }
                        }
                    }
                    solver.add_clause(cl);
                } else {
                    match on_candidate(&u, &mut total_checked) {
                        Ok(true) => {}
                        Ok(false) => return (SatLiftOutcome::FoundStop, total_checked, total_conflicts),
                        Err(()) => return (SatLiftOutcome::Stopped, total_checked, total_conflicts),
                    }
                    let mut block = Vec::with_capacity(n * n_fac);
                    for i in 0..n {
                        for r in 0..n_fac {
                            block.push(mk_lit(x_var(r, i, a_val[i][r] as usize), true));
                        }
                    }
                    solver.add_clause(block);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn test_wshift_cost_box_p37_p41_collapse() {
        let stop = AtomicBool::new(false);

        // Fixture 1: k=18 (n=17), p=37, e=5 (M=37*32=1184), x3 -> q_new=3552 (ell=96)
        let v37_raw: [u32; 17] = [
            1, 3, 4, 13, 25, 28, 45, 59, 128, 320, 384, 512, 832, 896, 960, 1088, 1152,
        ];
        let q37_old = 37u32 << 5;
        let v37: Vec<u32> = v37_raw.iter().map(|&x| x % q37_old).collect();
        let lvl37 = LevelTables::new(17, 96, 37);
        let mut surv37 = 0u64;
        let t37 = Instant::now();
        let (out37, checked37, confl37) = sat_prime_lift(
            17,
            &lvl37,
            3,
            q37_old,
            &v37,
            true,
            true,
            1_000_000,
            &stop,
            None,
            |_, _| {
                surv37 += 1;
                Ok(true)
            },
        );
        eprintln!(
            "cost-box p=37 e=5 x3: out={out37:?} checked={checked37} conflicts={confl37} wall={:.2}ms",
            t37.elapsed().as_secs_f64() * 1e3
        );
        assert_eq!(out37, SatLiftOutcome::Continue);
        assert_eq!(surv37, 0);
        assert!(
            checked37 <= 60,
            "p=37 x3 cost-box should collapse models (got {checked37}, expected <= 60 vs 6561)"
        );

        // Fixture 2: k=18 (n=17), p=41, e=6 (M=41*64=2624), x3 -> q_new=7872 (ell=192)
        let v41_raw: [u32; 17] = [
            1, 28, 128, 211, 269, 298, 312, 320, 384, 496, 512, 576, 896, 960, 1088, 1216, 1280,
        ];
        let q41_old = 41u32 << 6;
        let v41: Vec<u32> = v41_raw.iter().map(|&x| x % q41_old).collect();
        let lvl41 = LevelTables::new(17, 192, 41);
        let mut surv41 = 0u64;
        let t41 = Instant::now();
        let (out41, checked41, confl41) = sat_prime_lift(
            17,
            &lvl41,
            3,
            q41_old,
            &v41,
            true,
            true,
            1_000_000,
            &stop,
            None,
            |_, _| {
                surv41 += 1;
                Ok(true)
            },
        );
        eprintln!(
            "cost-box p=41 e=6 x3: out={out41:?} checked={checked41} conflicts={confl41} wall={:.2}ms",
            t41.elapsed().as_secs_f64() * 1e3
        );
        assert_eq!(out41, SatLiftOutcome::Continue);
        assert_eq!(surv41, 0);
        assert!(
            checked41 <= 60,
            "p=41 x3 cost-box should collapse models (got {checked41}, expected <= 60 vs 2187)"
        );
    }

    #[test]
    fn test_cost_box_edge_cases_and_guards() {
        // 1. k < 4 guard: n=2 (k=3) must return None (fallback to exact block)
        let u_small = [0u32, 0u32];
        assert!(
            build_cost_box_clause(2, 3, 6, &u_small, |_, a| a as u32, |i, a| i * 3 + a).is_none()
        );

        // 2. d_obs < 2 guard
        let u4 = [0u32, 0, 0, 1];
        assert!(
            build_cost_box_clause(4, 3, 1, &u4, |_, a| a as u32, |i, a| i * 3 + a).is_none()
        );

        // 3. total_cost >= d_obs guard (k=4, d=3, all 3 coords non-divisible => cost 2+2+2=6 >= 3)
        let u_high = [1u32, 2, 1];
        assert!(
            build_cost_box_clause(3, 3, 3, &u_high, |_, a| a as u32, |i, a| i * 3 + a).is_none()
        );

        // 4. gcdFail (not_dvd == 1, prime d = 5, k = 6 -> n = 5):
        //    cost(0) = 0, cost(non-0) = ceil(10/6) = 2. total_cost = 2 < 5.
        let u_gcd1 = [0u32, 0, 0, 0, 1];
        let cl = build_cost_box_clause(5, 5, 5, &u_gcd1, |_, a| a as u32, |i, a| i * 5 + a)
            .expect("gcdFail should emit cost-box");
        // For i in 0..4 (b_i = 0): a in 1..5 have cost 2 > 0 (4 lits each = 16 lits).
        // For i == 4 (b_4 = 2): no a has cost > 2 (0 lits).
        assert_eq!(cl.len(), 16);
        for &lit in &cl {
            let v = lit_var(lit);
            assert!(!lit_sign(lit));
            assert!(v / 5 < 4 && v % 5 != 0);
        }

        // 5. fewExcept (prime d = 5, k = 18 -> n = 17, cost(non-0) = ceil(10/18) = 1):
        //    4 non-divisible coords => total_cost = 4 < 5.
        let mut u_few = [0u32; 17];
        u_few[0] = 1;
        u_few[1] = 2;
        u_few[2] = 3;
        u_few[3] = 4;
        let cl_few = build_cost_box_clause(17, 5, 5, &u_few, |_, a| a as u32, |i, a| i * 5 + a)
            .expect("fewExcept should emit cost-box");
        // 13 zero-coords x 4 non-zero values = 52 literals
        assert_eq!(cl_few.len(), 13 * 4);

        // 6. Composite weightedShift (d = 12, k = 6 -> n = 5):
        //    Verify every excluded point in the cost-box genuinely has has_weighted_shift == true!
        //    Domain per coord: {0, 2, 3, 4, 6} (size 5).
        let dom = [0u32, 2, 3, 4, 6];
        // For k=6, d=12: [0, 0, 0, 6, 4] has costs 0 + 0 + 0 + 6 + 4 = 10 < 12.
        let u_ws = [0u32, 0, 0, 6, 4];
        assert!(crate::math::has_weighted_shift(5, 12, &u_ws));
        let cl_ws = build_cost_box_clause(5, dom.len(), 12, &u_ws, |_, a| dom[a], |i, a| i * 5 + a)
            .expect("weightedShift should emit cost-box");
        // Exhaustively check all 5^5 = 3125 assignments: any assignment falsifying cl_ws MUST have has_weighted_shift!
        let mut excluded_count = 0usize;
        for a0 in 0..5 {
            for a1 in 0..5 {
                for a2 in 0..5 {
                    for a3 in 0..5 {
                        for a4 in 0..5 {
                            let choice = [a0, a1, a2, a3, a4];
                            let sat = cl_ws.iter().any(|&lit| {
                                let v = lit_var(lit);
                                choice[v / 5] == v % 5
                            });
                            if !sat {
                                excluded_count += 1;
                                let vec_u = [
                                    dom[a0], dom[a1], dom[a2], dom[a3], dom[a4],
                                ];
                                assert!(
                                    crate::math::has_weighted_shift(5, 12, &vec_u),
                                    "Cost-box unsoundly excluded {vec_u:?}!"
                                );
                            }
                        }
                    }
                }
            }
        }
        assert!(excluded_count > 1, "Cost-box should exclude multiple points, got {excluded_count}");

        // 7. Empty clause when entire domain has cost <= b_i
        let u_all_zero = [0u32, 0, 0, 0];
        let cl_empty = build_cost_box_clause(4, 3, 6, &u_all_zero, |_, _| 0u32, |i, a| i * 3 + a)
            .expect("empty cost-box should return Some(vec![])");
        assert!(cl_empty.is_empty());
    }

    #[test]
    fn test_sat_prime_lift_and_divisible_exact_parity() {
        let stop = AtomicBool::new(false);

        // 1. sat_prime_lift parity vs exhaustive brute force (n=5, p=7, ell_old=4, c=3 -> ell_new=12)
        //    Tests both use_ext/use_wshift = true and false.
        let n = 5usize;
        let p = 7u32;
        let ell_old = 4u32;
        let c = 3u32;
        let q_old = p * ell_old; // 28
        let lvl = LevelTables::new(n, ell_old * c, p); // q = 84, wshift_d includes 4, 6, 12
        let vp = [1u32, 3, 5, 9, 13];
        let q_inv_c = mod_inv_small(q_old % c, c);

        for &(use_ext, use_wshift) in &[(false, false), (true, true)] {
            // Exhaustive canonical enumeration (first nonzero a_i == 1)
            let mut expected: BTreeSet<[u32; 5]> = BTreeSet::new();
            let total = (c as usize).pow(n as u32);
            for mut code in 0..total {
                let mut a = [0u32; 5];
                for i in 0..n {
                    a[i] = (code % (c as usize)) as u32;
                    code /= c as usize;
                }
                // Canonical first_nz == 1
                if let Some(&first_nz) = a.iter().find(|&&x| x != 0) {
                    if first_nz != 1 {
                        continue;
                    }
                }
                let mut u = [0u32; 5];
                for i in 0..n {
                    let b = (((a[i] + c - (vp[i] % c)) % c) * q_inv_c) % c;
                    u[i] = vp[i] + b * q_old;
                }
                if lvl.find_witness(&u).is_none()
                    && lvl.check_div_obstruction(&u, use_ext, use_wshift).is_none()
                {
                    expected.insert(u);
                }
            }

            let mut got: BTreeSet<[u32; 5]> = BTreeSet::new();
            let (out, _chk, _confl) = sat_prime_lift(
                n,
                &lvl,
                c,
                q_old,
                &vp,
                use_ext,
                use_wshift,
                100_000,
                &stop,
                None,
                |u, _| {
                    got.insert([u[0], u[1], u[2], u[3], u[4]]);
                    Ok(true)
                },
            );
            assert_eq!(out, SatLiftOutcome::Continue);
            assert_eq!(
                got, expected,
                "sat_prime_lift parity mismatch for use_ext={use_ext}, use_wshift={use_wshift}"
            );
        }

        // 2. sat_prime_lift_divisible parity vs exhaustive brute force (n=5, p=7, ell_old=6, c=3 -> ell_new=18)
        let ell_old_d = 6u32;
        let q_old_d = p * ell_old_d; // 42
        let lvl_d = LevelTables::new(n, ell_old_d * c, p); // q = 126, wshift_d includes 6, 9, 18
        let vp_d = [1u32, 3, 6, 9, 11]; // fixed_coord = 0 (first_non_div = 0)

        for &(use_ext, use_wshift) in &[(false, false), (true, true)] {
            let mut expected: BTreeSet<[u32; 5]> = BTreeSet::new();
            let total = (c as usize).pow((n - 1) as u32);
            for mut code in 0..total {
                let mut u = [0u32; 5];
                u[0] = vp_d[0]; // a[0] = 0
                for i in 1..n {
                    let ai = (code % (c as usize)) as u32;
                    code /= c as usize;
                    u[i] = vp_d[i] + ai * q_old_d;
                }
                if lvl_d.find_witness(&u).is_none()
                    && lvl_d.check_div_obstruction(&u, use_ext, use_wshift).is_none()
                {
                    expected.insert(u);
                }
            }

            let mut got: BTreeSet<[u32; 5]> = BTreeSet::new();
            let (out, _chk, _confl) = sat_prime_lift_divisible(
                n,
                &lvl_d,
                c,
                q_old_d,
                &vp_d,
                false,
                use_ext,
                use_wshift,
                100_000,
                &stop,
                None,
                |u, _| {
                    got.insert([u[0], u[1], u[2], u[3], u[4]]);
                    Ok(true)
                },
            );
            assert_eq!(out, SatLiftOutcome::Continue);
            assert_eq!(
                got, expected,
                "sat_prime_lift_divisible parity mismatch for use_ext={use_ext}, use_wshift={use_wshift}"
            );
        }
    }
}
