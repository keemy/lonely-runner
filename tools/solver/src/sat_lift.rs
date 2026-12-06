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
    fn new(nvars: usize) -> Self {
        let mut heap = Vec::with_capacity(nvars);
        let mut pos = vec![usize::MAX; nvars];
        for v in 0..nvars {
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
    var_act: Vec<f64>,
    var_inc: f64,
    heap: VarHeap,
    cla_inc: f32,

    // Scratch for 1-UIP conflict analysis
    seen: Vec<bool>,
    seen_list: Vec<usize>,
    lbd_mark: Vec<u32>,
    lbd_stamp: u32,
    learnt_buf: Vec<Lit>,
    num_learnts: usize,
    max_learnts: usize,
    pub conflicts: u64,
}

impl CdclSolver {
    pub fn new(nvars: usize) -> Self {
        Self {
            clauses: Vec::with_capacity(4096),
            watches: vec![Vec::new(); nvars * 2],
            val: vec![0; nvars],
            saved_phase: vec![false; nvars],
            level: vec![0; nvars],
            reason: vec![NO_REASON; nvars],
            trail: Vec::with_capacity(nvars),
            trail_lim: Vec::with_capacity(nvars),
            qhead: 0,
            unsat: false,
            var_act: vec![0.0; nvars],
            var_inc: 1.0,
            heap: VarHeap::new(nvars),
            cla_inc: 1.0,
            seen: vec![false; nvars],
            seen_list: Vec::with_capacity(64),
            lbd_mark: vec![0; nvars + 2],
            lbd_stamp: 0,
            learnt_buf: Vec::with_capacity(64),
            num_learnts: 0,
            max_learnts: 2000,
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
            self.heap.insert(v, &self.var_act);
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
        self.clauses.push(Clause {
            lits: out,
            learnt: false,
            deleted: false,
            lbd: 0,
            activity: 0.0,
        });
        self.watches[w0 as usize].push(Watch { cref, blocker: w1 });
        self.watches[w1 as usize].push(Watch { cref, blocker: w0 });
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
                if self.lit_val(w.blocker) == 1 {
                    ws[j] = w;
                    j += 1;
                    continue;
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
        self.heap.increase(v, &self.var_act);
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
            }
            let start = if p == INVALID_LIT { 0 } else { 1 };
            let len = self.clauses[confl as usize].lits.len();
            for k in start..len {
                let q = self.clauses[confl as usize].lits[k];
                let v = lit_var(q);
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

        // Local 1-step clause minimization (self-subsumption against immediate reason)
        let mut j = 1usize;
        for i in 1..self.learnt_buf.len() {
            let q = self.learnt_buf[i];
            let r = self.reason[lit_var(q)];
            let redundant = if r == NO_REASON {
                false
            } else {
                let rl = &self.clauses[r as usize].lits;
                rl[1..].iter().all(|&l| {
                    let v = lit_var(l);
                    self.level[v] == 0 || self.seen[v]
                })
            };
            if !redundant {
                self.learnt_buf[j] = q;
                j += 1;
            }
        }
        self.learnt_buf.truncate(j);

        for &v in &self.seen_list {
            self.seen[v] = false;
        }
        self.seen_list.clear();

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
        self.lbd_stamp = self.lbd_stamp.wrapping_add(1);
        if self.lbd_stamp == 0 {
            self.lbd_mark.fill(0);
            self.lbd_stamp = 1;
        }
        let mut lbd = 0u32;
        for &l in &self.learnt_buf {
            let lv = self.level[lit_var(l)] as usize;
            if lv < self.lbd_mark.len() && self.lbd_mark[lv] != self.lbd_stamp {
                self.lbd_mark[lv] = self.lbd_stamp;
                lbd += 1;
            }
        }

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
        let mut luby_i = 1u64;
        let mut next_restart = start_conflicts + luby(luby_i) * 100;

        loop {
            let confl = self.propagate();
            if confl != NO_REASON {
                self.conflicts += 1;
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
                    self.clauses.push(Clause {
                        lits,
                        learnt: true,
                        deleted: false,
                        lbd,
                        activity: self.cla_inc,
                    });
                    self.watches[w0 as usize].push(Watch { cref, blocker: w1 });
                    self.watches[w1 as usize].push(Watch { cref, blocker: w0 });
                    self.num_learnts += 1;
                    self.enqueue(w0, cref);
                }
                if self.conflicts >= next_restart {
                    luby_i += 1;
                    next_restart = self.conflicts + luby(luby_i) * 100;
                    self.backtrack(0);
                    if self.num_learnts > self.max_learnts {
                        self.reduce_db();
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

/// Luby restart sequence (1-indexed): 1, 1, 2, 1, 1, 2, 4, ...
fn luby(mut i: u64) -> u64 {
    let mut size = 1u64;
    let mut seq = 0u32;
    while size < i + 1 {
        seq += 1;
        size = 2 * size + 1;
    }
    while size - 1 != i {
        size = (size - 1) >> 1;
        seq -= 1;
        if i >= size {
            i -= size;
        }
    }
    1u64 << seq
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
                let killed = (g4[0] | g4[1] | g4[2] | g4[3]) != 0
                    || lvl.check_div_obstruction(&u[..n], use_ext, use_wshift).is_some()
                    || (lvl.n_chunks > 4 && lvl.find_witness_from_chunk(&u[..n], 4).is_some());
                if !killed {
                    match on_candidate(&u, &mut models_checked) {
                        Ok(true) => {} // killed by extra check (e.g. u19_lift5) or max_surv > 1 keep going
                        Ok(false) => return (SatLiftOutcome::FoundStop, models_checked, solver.conflicts),
                        Err(()) => return (SatLiftOutcome::Stopped, models_checked, solver.conflicts),
                    }
                }
                // Block this exact assignment `a` and search for another canonical lift
                solver.add_clause(block);
            }
        }
    }
}
