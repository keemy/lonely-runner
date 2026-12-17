//! Standalone Rust bytecode emitter for `LonelyRunner.Sieve.LaneFarkasVM`.
//!
//! Solves prime-gate elimination for `(K, q)` (`K = n` moving runners, `N = K + 1`
//! total runners, `q` odd prime with `nt = (q - 1) / 2 < 255`), emits the 64-bit
//! `LaneFarkasVM` bytecode stream (8 records per 512-bit chunk), and writes either:
//! - a single `Init`-only Lean 4 file (`verifyPrimeGate`), or
//! - parallel `Init`-only segment files (`verifySegment` + `SegmentedPrimeGate`).
//!
//! Usage:
//!   emit_lane_farkas <K> <q> [--out <file.lean>] [--module <ModName>]
//!                            [--seg-size <N>] [--seg-dir <dir>] [--max-segs <M>]

use std::env;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::time::Instant;

// ---------------------------------------------------------------------------
// Basic modular arithmetic matching `LaneFarkasVM.lean`
// ---------------------------------------------------------------------------

#[inline]
fn folded_mod(q: usize, a: usize) -> usize {
    let r = a % q;
    let c = q - r;
    if r <= c { r } else { c }
}

fn pow_mod(base: usize, mut exp: usize, q: usize) -> usize {
    let mut b = base % q;
    let mut acc = 1usize;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (acc * b) % q;
        }
        b = (b * b) % q;
        exp >>= 1;
    }
    acc
}

// ---------------------------------------------------------------------------
// 256-bit mask for `nt < 255` (covers all primes q <= 509)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
struct Mask256([u64; 4]);

impl Mask256 {
    #[inline]
    fn zero() -> Self {
        Self([0; 4])
    }
    #[inline]
    fn full(nt: usize) -> Self {
        let mut w = [0u64; 4];
        for i in 0..nt {
            w[i >> 6] |= 1u64 << (i & 63);
        }
        Self(w)
    }
    #[inline]
    fn is_zero(&self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }
    #[inline]
    fn get(&self, idx0: usize) -> bool {
        ((self.0[idx0 >> 6] >> (idx0 & 63)) & 1) != 0
    }
    #[inline]
    fn set(&mut self, idx0: usize) {
        self.0[idx0 >> 6] |= 1u64 << (idx0 & 63);
    }
    #[inline]
    fn clear(&mut self, idx0: usize) {
        self.0[idx0 >> 6] &= !(1u64 << (idx0 & 63));
    }
    #[inline]
    fn and(&self, o: &Self) -> Self {
        Self([
            self.0[0] & o.0[0],
            self.0[1] & o.0[1],
            self.0[2] & o.0[2],
            self.0[3] & o.0[3],
        ])
    }
    #[inline]
    fn and_not(&self, o: &Self) -> Self {
        Self([
            self.0[0] & !o.0[0],
            self.0[1] & !o.0[1],
            self.0[2] & !o.0[2],
            self.0[3] & !o.0[3],
        ])
    }
    #[inline]
    fn or(&self, o: &Self) -> Self {
        Self([
            self.0[0] | o.0[0],
            self.0[1] | o.0[1],
            self.0[2] | o.0[2],
            self.0[3] | o.0[3],
        ])
    }
    #[inline]
    fn count_ones(&self) -> usize {
        (self.0[0].count_ones()
            + self.0[1].count_ones()
            + self.0[2].count_ones()
            + self.0[3].count_ones()) as usize
    }
    #[inline]
    fn iter_ones(&self) -> impl Iterator<Item = usize> + '_ {
        (0..4).flat_map(move |wi| {
            let mut v = self.0[wi];
            let base = wi * 64;
            std::iter::from_fn(move || {
                if v == 0 {
                    None
                } else {
                    let tz = v.trailing_zeros() as usize;
                    v &= v - 1;
                    Some(base + tz)
                }
            })
        })
    }
    fn to_hex_1bit(&self) -> String {
        bits_to_hex_u64(&self.0)
    }
    fn to_hex_spread8(&self, nt: usize) -> String {
        let mut bytes = vec![0u8; nt];
        for j in 0..nt {
            if self.get(j) {
                bytes[j] = 1;
            }
        }
        bytes_le_to_hex(&bytes)
    }
}

fn bits_to_hex_u64(words: &[u64]) -> String {
    let mut bytes = Vec::with_capacity(words.len() * 8);
    for &w in words {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    bytes_le_to_hex(&bytes)
}

fn bytes_le_to_hex(bytes: &[u8]) -> String {
    let mut hi = bytes.len();
    while hi > 0 && bytes[hi - 1] == 0 {
        hi -= 1;
    }
    if hi == 0 {
        return "0x0".to_string();
    }
    let mut s = String::with_capacity(2 + hi * 2);
    s.push_str("0x");
    s.push_str(&format!("{:x}", bytes[hi - 1]));
    for i in (0..hi - 1).rev() {
        s.push_str(&format!("{:02x}", bytes[i]));
    }
    s
}

// ---------------------------------------------------------------------------
// Precomputed tables for `(K, q)`
// ---------------------------------------------------------------------------

struct Tables {
    k: usize,
    q: usize,
    nt: usize,
    sp: Vec<Mask256>,
    cov: Vec<Mask256>,
    inv: Vec<usize>,
    sym_prod: Vec<Vec<usize>>,
}

impl Tables {
    fn new(k: usize, q: usize) -> Self {
        let nt = (q - 1) / 2;
        assert!(nt >= 2 && nt < 255, "nt must be in [2, 254]");
        let n_tot = k + 1;
        let mut sp = vec![Mask256::zero(); nt + 1];
        let mut cov = vec![Mask256::zero(); nt + 1];
        let mut inv = vec![0usize; nt + 1];
        for t in 1..=nt {
            for x in 1..=nt {
                if n_tot * folded_mod(q, t * x) < q {
                    sp[t].set(x - 1);
                    cov[x].set(t - 1);
                }
            }
        }
        for x in 1..=nt {
            inv[x] = folded_mod(q, pow_mod(x, q - 2, q));
        }
        let mut sym_prod = vec![vec![0usize; nt + 1]; nt + 1];
        for x in 1..=nt {
            for b in 1..=nt {
                sym_prod[x][b] = folded_mod(q, x * inv[b]);
            }
        }
        Self {
            k,
            q,
            nt,
            sp,
            cov,
            inv,
            sym_prod,
        }
    }

    fn check_tight_orbit(&self, sel: Mask256) -> Option<usize> {
        if sel.count_ones() != self.k {
            return None;
        }
        let target: u64 = (1u64 << self.k) - 1;
        for u in 1..=self.nt {
            let mut m = 0u64;
            let mut ok = true;
            for b in sel.iter_ones() {
                let z = folded_mod(self.q, u * (b + 1));
                if z > self.k {
                    ok = false;
                    break;
                }
                m |= 1u64 << (z - 1);
            }
            if ok && m == target {
                return Some(u);
            }
        }
        None
    }

    fn sym_kill_mask(&self, x: usize, root_excl: Mask256) -> Mask256 {
        let mut m = Mask256::zero();
        for b in root_excl.iter_ones() {
            let z = self.sym_prod[x][b + 1];
            m.set(z - 1);
        }
        m
    }
}

// ---------------------------------------------------------------------------
// Search frame & segment representation
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct Frame {
    slots: usize,
    active: Mask256,
    uncov: Mask256,
    sel: Mask256,
    root_excl: Mask256,
    on_spine: bool,
}

impl Frame {
    fn to_lean(&self, nt: usize) -> String {
        format!(
            "⟨{}, {}, {}, {}, {}, {}⟩",
            self.slots,
            self.active.to_hex_spread8(nt),
            self.uncov.to_hex_1bit(),
            self.sel.to_hex_1bit(),
            self.root_excl.to_hex_1bit(),
            if self.on_spine { "true" } else { "false" }
        )
    }
}

struct Segment {
    in_stack: Vec<Frame>,  // top-first (matching Lean `List Frame`)
    out_stack: Vec<Frame>, // top-first
    recs: Vec<u64>,
}

#[derive(Default, Debug)]
struct Stats {
    op0_tight: usize,
    op1_witness: usize,
    op2_farkas_prune: usize,
    op3_branch: usize,
    op4_planes: usize,
    op5_farkas_del: usize,
    op6_dyadic_rec: usize,
    op7_slots1: usize,
    dyadic_calls: usize,
    dyadic_max_e: usize,
    pad_nops: usize,
    slots_ge2_uncov0: usize,
}

#[inline]
fn encode_plane(w: usize, t: usize) -> u64 {
    debug_assert!(w <= 15 && t <= 511);
    ((w as u64) << 9) | (t as u64)
}

fn emit_plane_prefix(planes: &[(usize, usize)], out: &mut Vec<u64>, stats: &mut Stats) -> (u64, u64, u64) {
    let mut idx = 0;
    while planes.len() - idx > 3 {
        let p1 = encode_plane(planes[idx].0, planes[idx].1);
        let p2 = encode_plane(planes[idx + 1].0, planes[idx + 1].1);
        let p3 = encode_plane(planes[idx + 2].0, planes[idx + 2].1);
        let p4 = encode_plane(planes[idx + 3].0, planes[idx + 3].1);
        let rec = 4u64 | (p1 << 3) | (p2 << 16) | (p3 << 29) | (p4 << 42);
        out.push(rec);
        stats.op4_planes += 1;
        idx += 4;
    }
    let mut rem = [0u64; 3];
    for (j, &(w, t)) in planes[idx..].iter().enumerate() {
        rem[j] = encode_plane(w, t);
    }
    (rem[0], rem[1], rem[2])
}

fn top_s_stats(g: &[u8], act_list: &[usize], s: usize) -> (usize, usize, usize, usize) {
    let mut hist = [0usize; 65];
    let mut max_v = 0usize;
    for &x0 in act_list {
        let v = g[x0] as usize;
        hist[v] += 1;
        if v > max_v {
            max_v = v;
        }
    }
    let mut rem_s = s;
    let mut sum_s = 0usize;
    let mut tau = 0usize;
    let mut rem_s1 = s.saturating_sub(1);
    let mut sum_s1 = 0usize;
    let mut tau1 = 0usize;

    for v in (0..=max_v).rev() {
        let c = hist[v];
        if c == 0 {
            continue;
        }
        if rem_s > 0 {
            let take = c.min(rem_s);
            sum_s += take * v;
            rem_s -= take;
            if rem_s == 0 {
                tau = v;
            }
        }
        if rem_s1 > 0 {
            let take = c.min(rem_s1);
            sum_s1 += take * v;
            rem_s1 -= take;
            if rem_s1 == 0 {
                tau1 = v;
            }
        }
        if rem_s == 0 && rem_s1 == 0 {
            break;
        }
    }
    if s <= 1 {
        tau1 = 64;
    }
    (sum_s, tau, sum_s1, tau1)
}

enum FarkasOutcome {
    Prune {
        planes: Vec<(usize, usize)>,
        tau: usize,
    },
    Delete {
        planes: Vec<(usize, usize)>,
        tau1: usize,
        req: usize,
        new_active: Mask256,
    },
    None,
}

fn try_farkas(tbl: &Tables, f: &Frame) -> FarkasOutcome {
    if f.slots == 0 || f.uncov.is_zero() {
        return FarkasOutcome::None;
    }
    let act_list: Vec<usize> = f.active.iter_ones().collect();
    let n_act = act_list.len();
    if n_act == 0 {
        return FarkasOutcome::None;
    }

    let mut unc_list: Vec<(usize, usize)> = Vec::new();
    for t0 in f.uncov.iter_ones() {
        let t = t0 + 1;
        let deg = tbl.sp[t].and(&f.active).count_ones();
        if deg == 0 {
            return FarkasOutcome::None;
        }
        unc_list.push((deg, t));
    }
    unc_list.sort_unstable();

    let mut w = vec![0u8; tbl.nt + 1];
    let mut g = vec![0u8; tbl.nt];

    let t_seed = unc_list[0].1;
    w[t_seed] = 1;
    let mut w_tot = 1usize;
    for x0 in tbl.sp[t_seed].and(&f.active).iter_ones() {
        g[x0] += 1;
    }

    let mut best_del: Option<(usize, Vec<u8>, usize, usize, Mask256)> = None;

    while w_tot <= 63 {
        let (sum_s, tau, sum_s1, tau1) = top_s_stats(&g, &act_list, f.slots);
        if sum_s < w_tot {
            let planes: Vec<(usize, usize)> = (1..=tbl.nt)
                .filter(|&t| w[t] > 0)
                .map(|t| (w[t] as usize, t))
                .collect();
            return FarkasOutcome::Prune { planes, tau };
        }
        if w_tot > sum_s1 {
            let req = w_tot - sum_s1;
            if req >= 1 && req <= 64 {
                let mut new_act = Mask256::zero();
                let mut kept = 0usize;
                for &x0 in &act_list {
                    if (g[x0] as usize) >= req {
                        new_act.set(x0);
                        kept += 1;
                    }
                }
                let deleted = n_act - kept;
                if deleted > 0 {
                    let take_it = match &best_del {
                        None => true,
                        Some((best_d, _, _, _, _)) => deleted > *best_d,
                    };
                    if take_it {
                        best_del = Some((deleted, w.clone(), tau1, req, new_act));
                    }
                }
            }
        }

        if w_tot == 63 {
            break;
        }

        let mut top_mask = Mask256::zero();
        let mut rem = f.slots;
        for &x0 in &act_list {
            if (g[x0] as usize) > tau && rem > 0 {
                top_mask.set(x0);
                rem -= 1;
            }
        }
        if rem > 0 {
            for &x0 in &act_list {
                if (g[x0] as usize) == tau && rem > 0 {
                    top_mask.set(x0);
                    rem -= 1;
                }
            }
        }

        let mut best_t = 0usize;
        let mut best_key = (usize::MAX, usize::MAX);
        for &(deg, t) in &unc_list {
            if w[t] >= 15 {
                continue;
            }
            let hit_top = tbl.sp[t].and(&top_mask).count_ones();
            let key = (hit_top, deg);
            if key < best_key {
                best_key = key;
                best_t = t;
                if hit_top == 0 {
                    break;
                }
            }
        }
        if best_t == 0 {
            break;
        }
        w[best_t] += 1;
        w_tot += 1;
        for x0 in tbl.sp[best_t].and(&f.active).iter_ones() {
            g[x0] += 1;
        }
    }

    if let Some((deleted, bw, tau1, req, new_active)) = best_del {
        if deleted * 4 >= n_act || deleted >= 8 || (n_act - deleted <= f.slots) {
            let planes: Vec<(usize, usize)> = (1..=tbl.nt)
                .filter(|&t| bw[t] > 0)
                .map(|t| (bw[t] as usize, t))
                .collect();
            return FarkasOutcome::Delete {
                planes,
                tau1,
                req,
                new_active,
            };
        }
    }
    FarkasOutcome::None
}

// ---------------------------------------------------------------------------
// Bit-parallel 2^K dyadic lifting (supports K <= 12)
// ---------------------------------------------------------------------------

struct DyadicCtx {
    k: usize,
    q: usize,
    n_words: usize,
    last_word_mask: u64,
    pat_o: Vec<Vec<u64>>,
}

impl DyadicCtx {
    fn new(k: usize, q: usize) -> Self {
        assert!(k <= 12, "DyadicCtx supports K <= 12");
        let n_bits = 1usize << k;
        let n_words = (n_bits + 63) / 64;
        let last_word_mask = if n_bits % 64 == 0 {
            u64::MAX
        } else {
            (1u64 << (n_bits % 64)) - 1
        };
        let mut pat_o = vec![vec![0u64; n_words]; k];
        for delta in 0..n_bits {
            for j in 0..k {
                if ((delta >> j) & 1) == 1 {
                    pat_o[j][delta >> 6] |= 1u64 << (delta & 63);
                }
            }
        }
        Self {
            k,
            q,
            n_words,
            last_word_mask,
            pat_o,
        }
    }

    fn kill_mask(&self, w: &[usize], m2: usize, n_mod: usize, t: usize, out: &mut [u64]) -> bool {
        let n_tot = self.k + 1;
        for wi in 0..self.n_words {
            out[wi] = if wi + 1 == self.n_words {
                self.last_word_mask
            } else {
                u64::MAX
            };
        }
        for j in 0..self.k {
            let a = w[j];
            let b0 = n_tot * folded_mod(m2, t * a) < m2;
            let b1 = n_tot * folded_mod(m2, t * (a + n_mod)) < m2;
            if b0 && b1 {
                return false;
            }
            if !b0 && !b1 {
                continue;
            }
            let p = &self.pat_o[j];
            let mut any = 0u64;
            if b0 {
                for wi in 0..self.n_words {
                    out[wi] &= p[wi];
                    any |= out[wi];
                }
            } else {
                for wi in 0..self.n_words {
                    out[wi] &= !p[wi];
                    any |= out[wi];
                }
            }
            if any == 0 {
                return false;
            }
        }
        true
    }

    fn solve_dyadic(&self, e: usize, w: &[usize], out: &mut Vec<u64>, stats: &mut Stats) -> bool {
        stats.dyadic_calls += 1;
        if e > stats.dyadic_max_e {
            stats.dyadic_max_e = e;
        }
        let n_mod = (1usize << e) * self.q;
        let m2 = 2 * n_mod;
        let t_max = n_mod.min(16383);

        let mut rem = vec![u64::MAX; self.n_words];
        rem[self.n_words - 1] = self.last_word_mask;
        if e == 0 {
            let mut d_ev = 0usize;
            for j in 0..self.k {
                if (w[j] & 1) == 1 {
                    d_ev |= 1 << j;
                }
            }
            rem[d_ev >> 6] &= !(1u64 << (d_ev & 63));
            for j in 0..self.k {
                let nb = d_ev ^ (1 << j);
                rem[nb >> 6] &= !(1u64 << (nb & 63));
            }
        }

        let mut cands: Vec<(usize, Vec<u64>)> = Vec::new();
        let mut tmp = vec![0u64; self.n_words];
        let mut t = 1usize;
        while t <= t_max {
            if self.kill_mask(w, m2, n_mod, t, &mut tmp) {
                let mut hits = 0u32;
                for wi in 0..self.n_words {
                    hits += (tmp[wi] & rem[wi]).count_ones();
                }
                if hits > 0 {
                    cands.push((t, tmp.clone()));
                }
            }
            t += 2;
        }

        let mut chosen_ts: Vec<usize> = Vec::new();
        loop {
            let mut rem_ones = 0u32;
            for wi in 0..self.n_words {
                rem_ones += rem[wi].count_ones();
            }
            if rem_ones == 0 {
                break;
            }
            let mut best_idx = None;
            let mut best_hits = 0u32;
            for (idx, &(_, ref km)) in cands.iter().enumerate() {
                let mut h = 0u32;
                for wi in 0..self.n_words {
                    h += (km[wi] & rem[wi]).count_ones();
                }
                if h > best_hits {
                    best_hits = h;
                    best_idx = Some(idx);
                    if h == rem_ones {
                        break;
                    }
                }
            }
            let Some(bi) = best_idx else { break };
            chosen_ts.push(cands[bi].0);
            for wi in 0..self.n_words {
                rem[wi] &= !cands[bi].1[wi];
            }
        }

        if chosen_ts.is_empty() {
            out.push(6u64);
            stats.op6_dyadic_rec += 1;
        } else {
            let n_recs = (chosen_ts.len() + 3) / 4;
            for ri in 0..n_recs {
                let has_more = if ri + 1 < n_recs { 1u64 } else { 0u64 };
                let base = ri * 4;
                let t1 = *chosen_ts.get(base).unwrap_or(&0) as u64;
                let t2 = *chosen_ts.get(base + 1).unwrap_or(&0) as u64;
                let t3 = *chosen_ts.get(base + 2).unwrap_or(&0) as u64;
                let t4 = *chosen_ts.get(base + 3).unwrap_or(&0) as u64;
                let rec = 6u64
                    | (has_more << 3)
                    | (t1 << 4)
                    | (t2 << 18)
                    | (t3 << 32)
                    | (t4 << 46);
                out.push(rec);
                stats.op6_dyadic_rec += 1;
            }
        }

        let mut rem_deltas: Vec<usize> = Vec::new();
        for wi in 0..self.n_words {
            let mut v = rem[wi];
            while v != 0 {
                let tz = v.trailing_zeros() as usize;
                v &= v - 1;
                rem_deltas.push(wi * 64 + tz);
            }
        }
        if rem_deltas.is_empty() {
            return true;
        }
        if e >= 13 || rem_deltas.len() > 32 {
            eprintln!(
                "ERROR: dyadic failed at e={e}, rem_deltas.len()={} for w={:?}",
                rem_deltas.len(),
                w
            );
            return false;
        }
        for delta in rem_deltas {
            let mut cw = Vec::with_capacity(self.k);
            for j in 0..self.k {
                let add = if ((delta >> j) & 1) == 1 { n_mod } else { 0 };
                cw.push(w[j] + add);
            }
            if !self.solve_dyadic(e + 1, &cw, out, stats) {
                return false;
            }
        }
        true
    }
}

// ---------------------------------------------------------------------------
// Explicit-stack solver with exact chunk-boundary segmentation
// ---------------------------------------------------------------------------

fn solve_segmented(
    tbl: &Tables,
    dctx: &DyadicCtx,
    root: Frame,
    seg_size: Option<usize>,
    stats: &mut Stats,
) -> Option<Vec<Segment>> {
    // `stack` stores frames bottom-to-top (Vec::last() is top of stack)
    let mut stack: Vec<Frame> = vec![root.clone()];
    let mut segments: Vec<Segment> = Vec::new();
    let mut cur_in_stack: Vec<Frame> = vec![root];
    let mut cur_recs: Vec<u64> = Vec::new();

    while let Some(f) = stack.pop() {
        // Check if we should cut a segment BEFORE processing this frame
        if let Some(target) = seg_size {
            if cur_recs.len() >= target {
                // Push `f` back onto `stack` so `out_stack` includes `f`
                stack.push(f);
                // Pad to a multiple of 8 records using `op == 4` (all-zero planes = valid no-op on non-empty stack!)
                let rem8 = cur_recs.len() % 8;
                if rem8 != 0 {
                    let pad = 8 - rem8;
                    for _ in 0..pad {
                        cur_recs.push(4u64);
                    }
                    stats.pad_nops += pad;
                }
                let mut out_top_first = stack.clone();
                out_top_first.reverse();
                segments.push(Segment {
                    in_stack: cur_in_stack,
                    out_stack: out_top_first.clone(),
                    recs: std::mem::take(&mut cur_recs),
                });
                cur_in_stack = out_top_first;
                continue;
            }
        }

        // Process frame `f`
        if !f.uncov.is_zero() {
            if f.slots == 0 {
                let t = f.uncov.iter_ones().next().unwrap() + 1;
                cur_recs.push(1u64 | ((t as u64) << 3));
                stats.op1_witness += 1;
                continue;
            }
            let mut best_t = 0usize;
            let mut best_deg = usize::MAX;
            let mut found_zero = 0usize;
            for t0 in f.uncov.iter_ones() {
                let t = t0 + 1;
                let deg = tbl.sp[t].and(&f.active).count_ones();
                if deg == 0 {
                    found_zero = t;
                    break;
                }
                if deg < best_deg {
                    best_deg = deg;
                    best_t = t;
                }
            }
            if found_zero != 0 {
                cur_recs.push(1u64 | ((found_zero as u64) << 3));
                stats.op1_witness += 1;
                continue;
            }

            match try_farkas(tbl, &f) {
                FarkasOutcome::Prune { planes, tau } => {
                    let (p1, p2, p3) = emit_plane_prefix(&planes, &mut cur_recs, stats);
                    let rec = 2u64 | ((tau as u64) << 3) | (p1 << 10) | (p2 << 23) | (p3 << 36);
                    cur_recs.push(rec);
                    stats.op2_farkas_prune += 1;
                    continue;
                }
                FarkasOutcome::Delete {
                    planes,
                    tau1,
                    req,
                    new_active,
                } => {
                    let (p1, p2, p3) = emit_plane_prefix(&planes, &mut cur_recs, stats);
                    let rec = 5u64
                        | ((tau1 as u64) << 3)
                        | ((req as u64) << 10)
                        | (p1 << 17)
                        | (p2 << 30)
                        | (p3 << 43);
                    cur_recs.push(rec);
                    stats.op5_farkas_del += 1;
                    let mut f2 = f;
                    f2.active = new_active;
                    stack.push(f2);
                    continue;
                }
                FarkasOutcome::None => {}
            }

            // Branch (`op == 3`)
            let mut best_x = 0usize;
            let mut best_cov = 0usize;
            for x0 in tbl.sp[best_t].and(&f.active).iter_ones() {
                let x = x0 + 1;
                if x < 2 {
                    continue;
                }
                let c = tbl.cov[x].and(&f.uncov).count_ones();
                if c > best_cov {
                    best_cov = c;
                    best_x = x;
                }
            }
            assert!(best_x >= 2, "must have branchable active class >= 2");
            cur_recs.push(3u64 | ((best_x as u64) << 3));
            stats.op3_branch += 1;

            let mut act_base = f.active;
            act_base.clear(best_x - 1);

            let kill_inc = if f.root_excl.is_zero() {
                Mask256::zero()
            } else {
                tbl.sym_kill_mask(best_x, f.root_excl)
            };
            let inc_f = Frame {
                slots: f.slots - 1,
                active: act_base.and_not(&kill_inc),
                uncov: f.uncov.and_not(&tbl.cov[best_x]),
                sel: {
                    let mut s = f.sel;
                    s.set(best_x - 1);
                    s
                },
                root_excl: f.root_excl,
                on_spine: false,
            };

            let (act_exc, rexcl_exc) = if f.on_spine {
                let mut a = act_base;
                a.clear(tbl.inv[best_x] - 1);
                let mut re = f.root_excl;
                re.set(best_x - 1);
                (a, re)
            } else {
                (act_base, f.root_excl)
            };
            let exc_f = Frame {
                slots: f.slots,
                active: act_exc,
                uncov: f.uncov,
                sel: f.sel,
                root_excl: rexcl_exc,
                on_spine: f.on_spine,
            };

            // Push exc first, then inc on top (matching Lean `inc :: exc :: restStack`)
            stack.push(exc_f);
            stack.push(inc_f);
        } else {
            // uncov == 0
            if f.slots == 0 {
                if let Some(u) = tbl.check_tight_orbit(f.sel) {
                    cur_recs.push(0u64 | ((u as u64) << 3));
                    stats.op0_tight += 1;
                    continue;
                }
                let w: Vec<usize> = f.sel.iter_ones().map(|i| i + 1).collect();
                assert_eq!(w.len(), tbl.k);
                if !dctx.solve_dyadic(0, &w, &mut cur_recs, stats) {
                    return None;
                }
            } else if f.slots == 1 {
                cur_recs.push(7u64);
                stats.op7_slots1 += 1;
                let base_w: Vec<usize> = f.sel.iter_ones().map(|i| i + 1).collect();
                assert_eq!(base_w.len(), tbl.k - 1);
                let union = f.sel.or(&f.active);
                let mut xs: Vec<usize> = union.iter_ones().map(|i| i + 1).collect();
                xs.reverse();
                for x in xs {
                    let mut wx = base_w.clone();
                    wx.push(x);
                    if !dctx.solve_dyadic(0, &wx, &mut cur_recs, stats) {
                        return None;
                    }
                }
            } else {
                stats.slots_ge2_uncov0 += 1;
                eprintln!(
                    "UNEXPECTED: uncov == 0 with slots = {}, |active| = {}, |sel| = {}",
                    f.slots,
                    f.active.count_ones(),
                    f.sel.count_ones()
                );
                return None;
            }
        }
    }

    // Final segment (out_stack = [])
    segments.push(Segment {
        in_stack: cur_in_stack,
        out_stack: Vec::new(),
        recs: cur_recs,
    });
    Some(segments)
}

// ---------------------------------------------------------------------------
// Lean header & file writers
// ---------------------------------------------------------------------------

struct LeanHeader {
    sp_t: String,
    cov_t: String,
    inv_t: String,
    row_mask: String,
    mask_even: String,
    full_time: String,
    full_spread: String,
    full_2k: String,
    init_uncov: String,
    init_act: String,
    pat_o: Vec<String>,
}

fn build_lean_header(tbl: &Tables, dctx: &DyadicCtx) -> LeanHeader {
    let nt = tbl.nt;
    let mut sp_bytes = vec![0u8; nt * nt];
    for t in 1..=nt {
        let row_off = (t - 1) * nt;
        for x0 in tbl.sp[t].iter_ones() {
            sp_bytes[row_off + x0] = 1;
        }
    }
    let sp_t = bytes_le_to_hex(&sp_bytes);

    let cov_total_bits = nt * nt;
    let mut cov_bytes = vec![0u8; (cov_total_bits + 7) / 8];
    for x in 1..=nt {
        let bit_base = (x - 1) * nt;
        for t0 in tbl.cov[x].iter_ones() {
            let pos = bit_base + t0;
            cov_bytes[pos >> 3] |= 1u8 << (pos & 7);
        }
    }
    let cov_t = bytes_le_to_hex(&cov_bytes);

    let mut inv_bytes = vec![0u8; nt * 2];
    for x in 1..=nt {
        let v = tbl.inv[x] as u16;
        inv_bytes[(x - 1) * 2] = (v & 0xFF) as u8;
        inv_bytes[(x - 1) * 2 + 1] = (v >> 8) as u8;
    }
    let inv_t = bytes_le_to_hex(&inv_bytes);

    let row_mask = bytes_le_to_hex(&vec![0xFFu8; nt]);
    let m_even = (nt + 1) / 2;
    let mut even_bytes = vec![0u8; m_even * 2];
    for i in 0..m_even {
        even_bytes[i * 2] = 0xFF;
    }
    let mask_even = bytes_le_to_hex(&even_bytes);
    let full_time = Mask256::full(nt).to_hex_1bit();
    let full_spread = bytes_le_to_hex(&vec![1u8; nt]);
    let n_bits_2k = 1usize << tbl.k;
    let full_2k = bytes_le_to_hex(&vec![0xFFu8; n_bits_2k / 8]);
    let init_uncov = Mask256::full(nt).and_not(&tbl.cov[1]).to_hex_1bit();
    let mut init_act_bytes = vec![1u8; nt];
    init_act_bytes[0] = 0;
    let init_act = bytes_le_to_hex(&init_act_bytes);

    let mut pat_o = Vec::with_capacity(tbl.k);
    for j in 0..tbl.k {
        pat_o.push(bits_to_hex_u64(&dctx.pat_o[j]));
    }

    LeanHeader {
        sp_t,
        cov_t,
        inv_t,
        row_mask,
        mask_even,
        full_time,
        full_spread,
        full_2k,
        init_uncov,
        init_act,
        pat_o,
    }
}

fn pack_chunks_hex(recs: &[u64]) -> Vec<String> {
    let mut chunks = Vec::with_capacity((recs.len() + 7) / 8);
    for slice in recs.chunks(8) {
        let mut bytes = [0u8; 64];
        for (i, &r) in slice.iter().enumerate() {
            bytes[i * 8..(i + 1) * 8].copy_from_slice(&r.to_le_bytes());
        }
        chunks.push(bytes_le_to_hex(&bytes));
    }
    chunks
}

fn format_frame_list(frames: &[Frame], nt: usize) -> String {
    let inner: Vec<String> = frames.iter().map(|fr| fr.to_lean(nt)).collect();
    format!("[{}]", inner.join(", "))
}

fn write_single_lean(path: &str, mod_name: &str, tbl: &Tables, hdr: &LeanHeader, recs: &[u64]) {
    let chunks = pack_chunks_hex(recs);
    if let Some(parent) = Path::new(path).parent() {
        fs::create_dir_all(parent).unwrap();
    }
    let mut f = fs::File::create(path).unwrap();
    writeln!(f, "module").unwrap();
    writeln!(f).unwrap();
    writeln!(f, "public import LonelyRunner.Sieve.LaneFarkasVM").unwrap();
    writeln!(f).unwrap();
    writeln!(f, "@[expose] public section").unwrap();
    writeln!(f).unwrap();
    writeln!(f, "set_option maxRecDepth 262144").unwrap();
    writeln!(f, "set_option maxHeartbeats 0").unwrap();
    writeln!(f).unwrap();
    writeln!(f, "namespace LonelyRunner.{mod_name}").unwrap();
    writeln!(f).unwrap();
    writeln!(f, "def patO_K{}_P{} : List Nat := [{}]", tbl.k, tbl.q, hdr.pat_o.join(", ")).unwrap();
    writeln!(f, "def chunks_K{}_P{} : List Nat := [", tbl.k, tbl.q).unwrap();
    for (i, c) in chunks.iter().enumerate() {
        let sep = if i + 1 < chunks.len() { "," } else { "" };
        writeln!(f, "  {c}{sep}").unwrap();
    }
    writeln!(f, "]").unwrap();
    writeln!(f).unwrap();
    writeln!(f, "theorem gate_K{}_P{} :", tbl.k, tbl.q).unwrap();
    writeln!(f, "    LaneFarkasVM.verifyPrimeGate {} {} {}", tbl.k, tbl.q, tbl.nt).unwrap();
    writeln!(f, "      {}", hdr.sp_t).unwrap();
    writeln!(f, "      {}", hdr.cov_t).unwrap();
    writeln!(f, "      {}", hdr.inv_t).unwrap();
    writeln!(f, "      {}", hdr.row_mask).unwrap();
    writeln!(f, "      {}", hdr.mask_even).unwrap();
    writeln!(f, "      {}", hdr.full_time).unwrap();
    writeln!(f, "      {}", hdr.full_spread).unwrap();
    writeln!(f, "      {}", hdr.full_2k).unwrap();
    writeln!(f, "      {}", hdr.init_uncov).unwrap();
    writeln!(f, "      {}", hdr.init_act).unwrap();
    writeln!(f, "      patO_K{}_P{} {} chunks_K{}_P{} = true := by", tbl.k, tbl.q, recs.len(), tbl.k, tbl.q).unwrap();
    writeln!(f, "  decide +kernel").unwrap();
    writeln!(f).unwrap();
    writeln!(f, "#print axioms gate_K{}_P{}", tbl.k, tbl.q).unwrap();
    writeln!(f).unwrap();
    writeln!(f, "end LonelyRunner.{mod_name}").unwrap();
}

fn write_segments_lean(
    seg_dir: &str,
    mod_prefix: &str,
    tbl: &Tables,
    hdr: &LeanHeader,
    segs: &[Segment],
    max_segs: Option<usize>,
) {
    fs::create_dir_all(seg_dir).unwrap();
    let n_write = max_segs.map(|m| m.min(segs.len())).unwrap_or(segs.len());
    let pat_o_lit = format!("[{}]", hdr.pat_o.join(", "));

    // Also write a header-only file `P{q}_hdr.lean` so we can benchmark `verifyGateHeader` separately
    let hdr_path = format!("{seg_dir}/P{}_hdr.lean", tbl.q);
    {
        let mut f = fs::File::create(&hdr_path).unwrap();
        writeln!(f, "module").unwrap();
        writeln!(f, "public import LonelyRunner.Sieve.LaneFarkasVM").unwrap();
        writeln!(f, "@[expose] public section").unwrap();
        writeln!(f, "set_option maxRecDepth 262144").unwrap();
        writeln!(f, "set_option maxHeartbeats 0").unwrap();
        writeln!(f, "namespace LonelyRunner.{mod_prefix}").unwrap();
        writeln!(f, "theorem hdr_K{}_P{} :", tbl.k, tbl.q).unwrap();
        writeln!(f, "    LaneFarkasVM.verifyGateHeader {} {} {}", tbl.k, tbl.q, tbl.nt).unwrap();
        writeln!(f, "      {}", hdr.sp_t).unwrap();
        writeln!(f, "      {}", hdr.cov_t).unwrap();
        writeln!(f, "      {}", hdr.inv_t).unwrap();
        writeln!(f, "      {}", hdr.row_mask).unwrap();
        writeln!(f, "      {}", hdr.mask_even).unwrap();
        writeln!(f, "      {}", hdr.full_time).unwrap();
        writeln!(f, "      {}", hdr.full_spread).unwrap();
        writeln!(f, "      {}", hdr.full_2k).unwrap();
        writeln!(f, "      {}", hdr.init_uncov).unwrap();
        writeln!(f, "      {}", hdr.init_act).unwrap();
        writeln!(f, "      {pat_o_lit} = true := by").unwrap();
        writeln!(f, "  decide +kernel").unwrap();
        writeln!(f, "#print axioms hdr_K{}_P{}", tbl.k, tbl.q).unwrap();
        writeln!(f, "end LonelyRunner.{mod_prefix}").unwrap();
    }

    for (idx, seg) in segs.iter().take(n_write).enumerate() {
        let chunks = pack_chunks_hex(&seg.recs);
        let seg_path = format!("{seg_dir}/P{}_{idx:03}.lean", tbl.q);
        let mut f = fs::File::create(&seg_path).unwrap();
        writeln!(f, "module").unwrap();
        writeln!(f, "public import LonelyRunner.Sieve.LaneFarkasVM").unwrap();
        writeln!(f, "@[expose] public section").unwrap();
        writeln!(f, "set_option maxRecDepth 262144").unwrap();
        writeln!(f, "set_option maxHeartbeats 0").unwrap();
        writeln!(f, "namespace LonelyRunner.{mod_prefix}").unwrap();
        writeln!(f, "def chunks_P{}_{idx} : List Nat := [", tbl.q).unwrap();
        for (i, c) in chunks.iter().enumerate() {
            let sep = if i + 1 < chunks.len() { "," } else { "" };
            writeln!(f, "  {c}{sep}").unwrap();
        }
        writeln!(f, "]").unwrap();
        writeln!(f, "theorem seg_P{}_{idx} :", tbl.q).unwrap();
        writeln!(f, "    LaneFarkasVM.verifySegment {} {} {}", tbl.k, tbl.q, tbl.nt).unwrap();
        writeln!(f, "      {}", hdr.sp_t).unwrap();
        writeln!(f, "      {}", hdr.cov_t).unwrap();
        writeln!(f, "      {}", hdr.inv_t).unwrap();
        writeln!(f, "      {}", hdr.row_mask).unwrap();
        writeln!(f, "      {}", hdr.mask_even).unwrap();
        writeln!(f, "      {}", hdr.full_time).unwrap();
        writeln!(f, "      {}", hdr.full_spread).unwrap();
        writeln!(f, "      {}", hdr.full_2k).unwrap();
        writeln!(f, "      {pat_o_lit}").unwrap();
        writeln!(f, "      {}", format_frame_list(&seg.in_stack, tbl.nt)).unwrap();
        writeln!(f, "      {}", format_frame_list(&seg.out_stack, tbl.nt)).unwrap();
        writeln!(f, "      {} chunks_P{}_{idx} = true := by", seg.recs.len(), tbl.q).unwrap();
        writeln!(f, "  decide +kernel").unwrap();
        writeln!(f, "#print axioms seg_P{}_{idx}", tbl.q).unwrap();
        writeln!(f, "end LonelyRunner.{mod_prefix}").unwrap();
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage: emit_lane_farkas <K> <q> [--out <file.lean>] [--module <ModName>] [--seg-size <N>] [--seg-dir <dir>] [--max-segs <M>]");
        std::process::exit(1);
    }
    let k: usize = args[1].parse().expect("invalid K");
    let q: usize = args[2].parse().expect("invalid q");
    let mut out_path: Option<String> = None;
    let mut mod_name = format!("LaneFarkasProto_K{k}_P{q}");
    let mut seg_size: Option<usize> = None;
    let mut seg_dir: Option<String> = None;
    let mut max_segs: Option<usize> = None;

    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => { i += 1; out_path = Some(args[i].clone()); }
            "--module" => { i += 1; mod_name = args[i].clone(); }
            "--seg-size" => { i += 1; seg_size = Some(args[i].parse().unwrap()); }
            "--seg-dir" => { i += 1; seg_dir = Some(args[i].clone()); }
            "--max-segs" => { i += 1; max_segs = Some(args[i].parse().unwrap()); }
            other => { eprintln!("Unknown arg: {other}"); std::process::exit(1); }
        }
        i += 1;
    }

    let t0 = Instant::now();
    let tbl = Tables::new(k, q);
    let dctx = DyadicCtx::new(k, q);

    let mut init_act = Mask256::full(tbl.nt);
    init_act.clear(0);
    let mut init_sel = Mask256::zero();
    init_sel.set(0);
    let root = Frame {
        slots: k - 1,
        active: init_act,
        uncov: Mask256::full(tbl.nt).and_not(&tbl.cov[1]),
        sel: init_sel,
        root_excl: Mask256::zero(),
        on_spine: true,
    };

    let mut stats = Stats::default();
    let Some(segs) = solve_segmented(&tbl, &dctx, root, seg_size, &mut stats) else {
        eprintln!("FAILED for K={k}, q={q}");
        std::process::exit(2);
    };
    let elapsed = t0.elapsed();
    let total_recs: usize = segs.iter().map(|s| s.recs.len()).sum();
    let total_chunks: usize = segs.iter().map(|s| (s.recs.len() + 7) / 8).sum();

    println!(
        "K={k} (k={}), q={q} (nt={}): ok=true, segs={}, records={total_recs}, chunks={total_chunks}, time={:.3}s",
        k + 1,
        tbl.nt,
        segs.len(),
        elapsed.as_secs_f64()
    );
    println!("  stats: {:?}", stats);

    if let Some(dir) = seg_dir {
        let hdr = build_lean_header(&tbl, &dctx);
        write_segments_lean(&dir, &mod_name, &tbl, &hdr, &segs, max_segs);
        println!("  wrote {} segment files (+ header) to {dir}", max_segs.map(|m| m.min(segs.len())).unwrap_or(segs.len()));
    } else if let Some(path) = out_path {
        let hdr = build_lean_header(&tbl, &dctx);
        write_single_lean(&path, &mod_name, &tbl, &hdr, &segs[0].recs);
        println!("  wrote single Lean shard: {path}");
    }
}
