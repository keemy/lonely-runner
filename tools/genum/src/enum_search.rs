//! Parallel branch-and-bound enumerator for canonical greedy odd-ternary relation lattices.
//! Zero-allocation DFS hot path using precomputed descending-lex candidate tables,
//! incremental Gram-Schmidt orthonormal basis (`q_rows`), forward-checked `avail` pools
//! with dynamic top-k Hadamard pruning for equal-weight tails, and stack-allocated matrices.

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;

use crate::lattice::{
    check_ternary_span, check_ternary_span_fast, gram_det_fast, orbit_signature, saturate_basis,
    SaturatedLattice,
};
use crate::riesz::{riesz_delta_thresh, subspace_odd_wt_cap, surviving_profiles};

pub const MAX_R: usize = 12;
pub const MAX_A: usize = 24;
const MAX_PAIRS: usize = 256;
const MAX_F2_RANK: usize = 7;
const MAX_F2_HALF: usize = 1 << (MAX_F2_RANK - 1); // 64
const D_EPS: f64 = 1e-9;

#[derive(Clone, Debug)]
pub struct EnumConfig {
    pub n: usize,
    pub r: usize,
    pub a: usize,
    pub g_min: u64,
    pub threads: usize,
    pub use_g_rowsym: bool,
    pub use_b0_sym: bool,
    /// Optional explicit profile list (overrides surviving_profiles if Some)
    pub explicit_profiles: Option<Vec<Vec<usize>>>,
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub struct AdmittedLattice {
    pub sat: SaturatedLattice,
    pub sample_basis: Vec<Vec<i8>>,
    pub profile: Vec<usize>,
    pub odd_vecs: Vec<Vec<i8>>,
    pub even_vecs: Vec<Vec<i8>>,
    pub orbit_sig: Vec<i128>,
}

#[derive(Debug)]
pub struct EnumResult {
    pub n: usize,
    pub r: usize,
    pub a: usize,
    pub g_min: u64,
    pub profiles_count: usize,
    pub leaves_explored: u64,
    pub admitted_bases: u64,
    pub distinct_lattices: Vec<AdmittedLattice>,
    pub num_orbits: usize,
    pub max_g_found: i128,
}

#[derive(Clone, Copy, Default)]
struct BitRow {
    pos: u32,
    neg: u32,
    wt: usize,
}

impl BitRow {
    #[inline]
    fn from_slice(v: &[i8], a: usize) -> Self {
        let mut pos = 0u32;
        let mut neg = 0u32;
        let mut wt = 0usize;
        for i in 0..a {
            let x = v[i];
            if x > 0 {
                pos |= 1u32 << i;
                wt += 1;
            } else if x < 0 {
                neg |= 1u32 << i;
                wt += 1;
            }
        }
        BitRow { pos, neg, wt }
    }

    /// Fast sparse dot product of a ternary BitRow against an `f64` vector.
    #[inline(always)]
    fn dot_f64(&self, q: &[f64; MAX_A]) -> f64 {
        let mut s = 0.0f64;
        let mut p = self.pos;
        while p != 0 {
            let idx = p.trailing_zeros() as usize;
            s += q[idx];
            p &= p - 1;
        }
        let mut n = self.neg;
        while n != 0 {
            let idx = n.trailing_zeros() as usize;
            s -= q[idx];
            n &= n - 1;
        }
        s
    }

    /// Fast pairwise check between two odd-weight basis rows `h_i`, `h_ell`:
    /// 1. Rejects identical support (`(h_i ± h_ell)/2` produces an odd ternary vector of weight `< w`).
    /// 2. Rejects ternary `self ± other` of weight `<= 2`.
    #[inline(always)]
    fn pair_ok(&self, other: &BitRow) -> bool {
        if (self.pos | self.neg) == (other.pos | other.neg) {
            return false;
        }
        let opp = (self.pos & other.neg) | (self.neg & other.pos);
        if opp == 0 {
            let same = ((self.pos & other.pos) | (self.neg & other.neg)).count_ones() as usize;
            if self.wt + other.wt <= 2 + 2 * same {
                return false;
            }
        }
        let same = (self.pos & other.pos) | (self.neg & other.neg);
        if same == 0 {
            let opp_cnt = ((self.pos & other.neg) | (self.neg & other.pos)).count_ones() as usize;
            if self.wt + other.wt <= 2 + 2 * opp_cnt {
                return false;
            }
        }
        true
    }

    /// If `self + sign * other` is ternary, returns its `BitRow`.
    #[inline(always)]
    fn ternary_sum_signed(&self, other: &BitRow, neg_other: bool) -> Option<BitRow> {
        let (op, on) = if neg_other {
            (other.neg, other.pos)
        } else {
            (other.pos, other.neg)
        };
        if ((self.pos & op) | (self.neg & on)) != 0 {
            return None;
        }
        let pos = (self.pos & !on) | (op & !self.neg);
        let neg = (self.neg & !op) | (on & !self.pos);
        let wt = (pos | neg).count_ones() as usize;
        Some(BitRow { pos, neg, wt })
    }

    /// Checks `self` (candidate `h_ell` of odd weight `w_min`) against a nonzero ternary
    /// vector `other` in `span_Q(h_0..h_{ell-1})`:
    /// - Rejects identical support (forces `(self ± other)/2` odd of weight `< w_min`).
    /// - Rejects ternary `self ± other` with weight `<= 2` or odd weight `< w_min`.
    #[inline(always)]
    fn pair_ok_odd_min(&self, other: &BitRow, w_min: usize) -> bool {
        if (self.pos | self.neg) == (other.pos | other.neg) {
            return false;
        }
        // Check self + other: ternary iff (self.pos & other.pos) | (self.neg & other.neg) == 0
        if ((self.pos & other.pos) | (self.neg & other.neg)) == 0 {
            let cancel = ((self.pos & other.neg) | (self.neg & other.pos)).count_ones() as usize;
            let wt = self.wt + other.wt - 2 * cancel;
            if wt <= 2 || (wt & 1 == 1 && wt < w_min) {
                return false;
            }
        }
        // Check self - other: ternary iff (self.pos & other.neg) | (self.neg & other.pos) == 0
        if ((self.pos & other.neg) | (self.neg & other.pos)) == 0 {
            let cancel = ((self.pos & other.pos) | (self.neg & other.neg)).count_ones() as usize;
            let wt = self.wt + other.wt - 2 * cancel;
            if wt <= 2 || (wt & 1 == 1 && wt < w_min) {
                return false;
            }
        }
        true
    }

    /// Checks whether on coordinates in `mask`, entries are nonincreasing (`+1 >= 0 >= -1`).
    #[inline(always)]
    fn sorted_desc_on_mask(&self, mask: u32) -> bool {
        let p = self.pos & mask;
        let zn = mask & !p;
        if p != 0 && zn != 0 && (31 - p.leading_zeros()) > zn.trailing_zeros() {
            return false;
        }
        let n = self.neg & mask;
        let z = zn & !n;
        if z != 0 && n != 0 && (31 - z.leading_zeros()) > n.trailing_zeros() {
            return false;
        }
        true
    }
}

#[derive(Clone, Copy)]
struct CandRow {
    row: [i8; MAX_A],
    br: BitRow,
}

#[derive(Clone, Copy)]
struct AvailCand {
    cand_idx: u32,
    br: BitRow,
    d_rem: f64,
}

/// Precomputed candidates for a single weight profile, indexed by `(ell, u, k_new)`,
/// each bucket sorted strictly descending lexicographically.
struct CandTable {
    a_plus_1: usize,
    buckets: Vec<Vec<CandRow>>,
}

impl CandTable {
    fn build(profile: &[usize], a: usize, use_b0_sym: bool) -> Self {
        let r = profile.len();
        let ap1 = a + 1;
        let mut buckets = vec![Vec::new(); r * ap1 * ap1];
        for ell in 1..r {
            let w = profile[ell];
            let min_u: usize = profile[0];
            let max_u: usize = profile[0..ell].iter().sum::<usize>().min(a);
            let rem_max_sum: usize = profile[(ell + 1)..].iter().sum();
            for u in min_u..=max_u {
                let min_knew = (a - u).saturating_sub(rem_max_sum);
                let max_knew = w.min(a - u);
                for k_new in min_knew..=max_knew {
                    let idx = (ell * ap1 + u) * ap1 + k_new;
                    buckets[idx] = generate_rows(ell, u, w, k_new, a, use_b0_sym);
                }
            }
        }
        CandTable {
            a_plus_1: ap1,
            buckets,
        }
    }

    #[inline]
    fn get(&self, ell: usize, u: usize, k_new: usize) -> &[CandRow] {
        let idx = (ell * self.a_plus_1 + u) * self.a_plus_1 + k_new;
        &self.buckets[idx]
    }
}

/// Generate all canonical rows of weight `w` introducing `k_new` coordinates in `{u..u+k_new}`,
/// and `k_old = w - k_new` nonzeros in `{0..u}`, sorted strictly descending-lex.
fn generate_rows(
    ell: usize,
    u: usize,
    w: usize,
    k_new: usize,
    a: usize,
    use_b0_sym: bool,
) -> Vec<CandRow> {
    let k_old = w - k_new;
    let mut out = Vec::new();
    if k_old == 0 {
        let mut row = [0i8; MAX_A];
        for c in u..(u + k_new) {
            row[c] = 1;
        }
        let br = BitRow::from_slice(&row, a);
        out.push(CandRow { row, br });
        return out;
    }

    if ell == 1 && use_b0_sym {
        for m in 0..=(k_old / 2) {
            let p = k_old - m;
            let mut row = [0i8; MAX_A];
            for c in 0..p {
                row[c] = 1;
            }
            for c in p..(p + m) {
                row[c] = -1;
            }
            for c in u..(u + k_new) {
                row[c] = 1;
            }
            let br = BitRow::from_slice(&row, a);
            out.push(CandRow { row, br });
        }
        out.sort_unstable_by(|x, y| {
            for c in 0..a {
                if x.row[c] != y.row[c] {
                    return y.row[c].cmp(&x.row[c]);
                }
            }
            std::cmp::Ordering::Equal
        });
        return out;
    }

    let mut row = [0i8; MAX_A];
    for c in u..(u + k_new) {
        row[c] = 1;
    }
    fn rec(
        pos: usize,
        rem: usize,
        first_nz: bool,
        u: usize,
        a: usize,
        row: &mut [i8; MAX_A],
        out: &mut Vec<CandRow>,
    ) {
        if rem == 0 {
            let br = BitRow::from_slice(row, a);
            out.push(CandRow { row: *row, br });
            return;
        }
        if u - pos < rem {
            return;
        }
        if !first_nz {
            row[pos] = 1;
            rec(pos + 1, rem - 1, true, u, a, row, out);
            row[pos] = 0;
        } else {
            row[pos] = 1;
            rec(pos + 1, rem - 1, true, u, a, row, out);
            row[pos] = 0;
        }
        if u - pos > rem {
            rec(pos + 1, rem, first_nz, u, a, row, out);
        }
        if first_nz {
            row[pos] = -1;
            rec(pos + 1, rem - 1, true, u, a, row, out);
            row[pos] = 0;
        }
    }
    rec(0, k_old, false, u, a, &mut row, &mut out);
    // Ensure strict descending lexicographic order.
    out.sort_unstable_by(|x, y| {
        for c in 0..a {
            if x.row[c] != y.row[c] {
                return y.row[c].cmp(&x.row[c]);
            }
        }
        std::cmp::Ordering::Equal
    });
    out
}

/// Strict descending lexicographic comparison (`r1 > r2`) of two rows of length `a`.
#[inline(always)]
fn row_gt(r1: &[i8], r2: &[i8], a: usize) -> bool {
    for c in 0..a {
        if r1[c] != r2[c] {
            return r1[c] > r2[c];
        }
    }
    false
}

/// Two-pass Modified Gram-Schmidt: orthogonalizes `row` against `q_rows[0..ell]`,
/// writes the normalized vector into `q_rows[ell]`, and returns `||v_perp||^2`.
#[inline]
fn push_orth_row(
    row: &[i8; MAX_A],
    a: usize,
    ell: usize,
    q_rows: &mut [[f64; MAX_A]; MAX_R],
) -> f64 {
    let mut v = [0.0f64; MAX_A];
    for c in 0..a {
        v[c] = row[c] as f64;
    }
    for _pass in 0..2 {
        for i in 0..ell {
            let mut dot = 0.0f64;
            for c in 0..a {
                dot += v[c] * q_rows[i][c];
            }
            for c in 0..a {
                v[c] -= dot * q_rows[i][c];
            }
        }
    }
    let mut norm2 = 0.0f64;
    for c in 0..a {
        norm2 += v[c] * v[c];
    }
    if norm2 > 1e-12 {
        let inv_n = 1.0 / norm2.sqrt();
        for c in 0..a {
            q_rows[ell][c] = v[c] * inv_n;
        }
        for c in a..MAX_A {
            q_rows[ell][c] = 0.0;
        }
    }
    norm2
}

/// Insert `val` into descending top-`k` buffer `top[0..k]`.
#[inline(always)]
fn insert_top_k(top: &mut [f64; MAX_R], k: usize, val: f64) {
    if k == 0 || val <= top[k - 1] {
        return;
    }
    let mut pos = k - 1;
    while pos > 0 && val > top[pos - 1] {
        top[pos] = top[pos - 1];
        pos -= 1;
    }
    top[pos] = val;
}

/// Build all nonzero 2-row and 3-row ternary sums of `brows[0..ell]`.
#[inline]
fn build_pairs_23(brows: &[BitRow; MAX_R], ell: usize, out: &mut [BitRow; MAX_PAIRS]) -> usize {
    let mut n = 0usize;
    if ell >= 2 {
        for i in 0..ell {
            for j in (i + 1)..ell {
                if let Some(s) = brows[i].ternary_sum_signed(&brows[j], false) {
                    if s.wt > 0 && n < MAX_PAIRS {
                        out[n] = s;
                        n += 1;
                    }
                }
                if let Some(s) = brows[i].ternary_sum_signed(&brows[j], true) {
                    if s.wt > 0 && n < MAX_PAIRS {
                        out[n] = s;
                        n += 1;
                    }
                }
            }
        }
    }
    if ell >= 3 {
        for i in 0..ell {
            for j in (i + 1)..ell {
                let s01p = brows[i].ternary_sum_signed(&brows[j], false);
                let s01m = brows[i].ternary_sum_signed(&brows[j], true);
                for s01_opt in [s01p, s01m] {
                    if let Some(s01) = s01_opt {
                        for k in (j + 1)..ell {
                            if let Some(s3) = s01.ternary_sum_signed(&brows[k], false) {
                                if s3.wt > 0 && n < MAX_PAIRS {
                                    out[n] = s3;
                                    n += 1;
                                }
                            }
                            if let Some(s3) = s01.ternary_sum_signed(&brows[k], true) {
                                if s3.wt > 0 && n < MAX_PAIRS {
                                    out[n] = s3;
                                    n += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    n
}

/// Build only the NEW nonzero 2-row (`h_ell ± h_j`) and optionally 3-row
/// (`h_ell ± h_j ± h_k`) ternary sums involving `br = h_ell` and `brows[0..ell]`.
#[inline]
fn build_new_pairs_23(
    brows: &[BitRow; MAX_R],
    ell: usize,
    br: &BitRow,
    include_3row: bool,
    out: &mut [BitRow; MAX_PAIRS],
) -> usize {
    let mut n = 0usize;
    for j in 0..ell {
        if let Some(s) = br.ternary_sum_signed(&brows[j], false) {
            if s.wt > 0 && n < MAX_PAIRS {
                out[n] = s;
                n += 1;
            }
        }
        if let Some(s) = br.ternary_sum_signed(&brows[j], true) {
            if s.wt > 0 && n < MAX_PAIRS {
                out[n] = s;
                n += 1;
            }
        }
    }
    if include_3row && ell >= 2 {
        for j in 0..ell {
            for k in (j + 1)..ell {
                let sjkp = brows[j].ternary_sum_signed(&brows[k], false);
                let sjkm = brows[j].ternary_sum_signed(&brows[k], true);
                for sjk_opt in [sjkp, sjkm] {
                    if let Some(sjk) = sjk_opt {
                        if let Some(s3) = br.ternary_sum_signed(&sjk, false) {
                            if s3.wt > 0 && n < MAX_PAIRS {
                                out[n] = s3;
                                n += 1;
                            }
                        }
                        if let Some(s3) = br.ternary_sum_signed(&sjk, true) {
                            if s3.wt > 0 && n < MAX_PAIRS {
                                out[n] = s3;
                                n += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    n
}

#[inline]
fn refine_blocks(old_blocks: &[u32; 12], old_n_blocks: usize, br: &BitRow, u: usize, k_new: usize, out: &mut [u32; 12]) -> usize {
    let mut nb = 0usize;
    for b in 0..old_n_blocks {
        let m = old_blocks[b];
        let bp = m & br.pos;
        if bp.count_ones() >= 2 {
            out[nb] = bp;
            nb += 1;
        }
        let bn = m & br.neg;
        if bn.count_ones() >= 2 {
            out[nb] = bn;
            nb += 1;
        }
        let bz = m & !(br.pos | br.neg);
        if bz.count_ones() >= 2 {
            out[nb] = bz;
            nb += 1;
        }
    }
    if k_new >= 2 {
        out[nb] = ((1u32 << k_new) - 1) << u;
        nb += 1;
    }
    nb
}

#[inline(always)]
fn f2_reduce(mut m: u32, ech: &[u32; MAX_R], piv: &[u32; MAX_R], rank: usize) -> u32 {
    for i in 0..rank {
        if (m & piv[i]) != 0 {
            m ^= ech[i];
        }
    }
    m
}

/// Exact upper bound on the remaining Riesz sum for layers `start_ell..r`
/// given `used_wt[u]` already-occupied binary vectors of weight `u` in `S_{start_ell}`.
#[inline]
fn max_rem_riesz(
    start_ell: usize,
    r: usize,
    a: usize,
    profile: &[usize],
    used_wt: &[usize; MAX_A + 1],
    binom_a: &[usize; MAX_A + 1],
    f_int: &[i64; MAX_A + 1],
) -> i64 {
    if start_ell >= r {
        return 0;
    }
    let mut avail = [0usize; MAX_A + 1];
    let mut u = 3usize;
    while u <= a {
        avail[u] = binom_a[u].saturating_sub(used_wt[u]);
        u += 2;
    }
    let mut cap = 0i64;
    for m in start_ell..r {
        let mut rem = 1usize << (m - 1);
        let mut w = profile[m];
        while w <= a && rem > 0 {
            let take = rem.min(avail[w]);
            cap += (take as i64) * f_int[w];
            avail[w] -= take;
            rem -= take;
            w += 2;
        }
    }
    cap
}

/// Test whether adding support `sc` (not in `S_ell`) to `S_ell` can still satisfy
/// the exact support-deduplicated Riesz inequality (`universal_support_dedup_riesz_le`).
/// Works both for immediate placement at `ell` and as a monotone `avail` invariant in `search_eq_tail`.
#[inline]
fn f2_cand_riesz_ok(
    sc: u32,
    ell: usize,
    w_min: usize,
    st: &DfsState,
    shared: &ProfileShared,
    r: usize,
    a: usize,
) -> bool {
    if !st.f2_exact || ell >= MAX_F2_RANK {
        return true;
    }
    if f2_reduce(sc, &st.f2_ech, &st.f2_piv, ell) == 0 {
        return true;
    }
    let n_even = 1usize << (ell - 1);
    let mut delta = 0i64;
    let mut used = st.f2_used_wt;
    for k in 0..n_even {
        let wt = (sc ^ st.f2_even[k]).count_ones() as usize;
        used[wt] += 1;
        if wt >= w_min {
            delta += shared.f_int[wt];
        }
    }
    let rem_cap = max_rem_riesz(
        ell + 1,
        r,
        a,
        &shared.profile,
        &used,
        &shared.binom_a,
        &shared.f_int,
    );
    st.f2_cur_riesz + delta + rem_cap > shared.riesz_rhs
}

/// Update `st.f2_*` state upon pushing `h_ell` with support `sc`.
/// Returns `false` iff the resulting subspace is provably killed by Riesz.
#[inline]
fn f2_push_and_check(
    sc: u32,
    ell: usize,
    w_ell: usize,
    st: &mut DfsState,
    shared: &ProfileShared,
    r: usize,
    a: usize,
) -> bool {
    if !st.f2_exact || ell >= MAX_F2_RANK {
        st.f2_exact = false;
        return true;
    }
    let red = f2_reduce(sc, &st.f2_ech, &st.f2_piv, ell);
    if red == 0 {
        st.f2_exact = false;
        return true;
    }
    let n_even = 1usize << (ell - 1);
    let mut delta = 0i64;
    for k in 0..n_even {
        let new_odd = sc ^ st.f2_even[k];
        let new_even = sc ^ st.f2_odd[k];
        st.f2_odd[n_even + k] = new_odd;
        st.f2_even[n_even + k] = new_even;
        let wt = new_odd.count_ones() as usize;
        st.f2_used_wt[wt] += 1;
        if wt >= w_ell {
            delta += shared.f_int[wt];
        }
    }
    st.f2_ech[ell] = red;
    st.f2_piv[ell] = 1u32 << (31 - red.leading_zeros());
    st.f2_cur_riesz += delta;
    let rem_cap = max_rem_riesz(
        ell + 1,
        r,
        a,
        &shared.profile,
        &st.f2_used_wt,
        &shared.binom_a,
        &shared.f_int,
    );
    st.f2_cur_riesz + rem_cap > shared.riesz_rhs
}

#[derive(Clone)]
struct DfsState {
    rows: [[i8; MAX_A]; MAX_R],
    brows: [BitRow; MAX_R],
    k_news: [usize; MAX_R],
    u_curr: usize,
    q_rows: [[f64; MAX_A]; MAX_R],
    det_f64: f64,
    blocks: [u32; 12],
    n_blocks: usize,
    f2_exact: bool,
    f2_ech: [u32; MAX_R],
    f2_piv: [u32; MAX_R],
    f2_odd: [u32; MAX_F2_HALF],
    f2_even: [u32; MAX_F2_HALF],
    f2_used_wt: [usize; MAX_A + 1],
    f2_cur_riesz: i64,
}

struct ProfileShared {
    profile: Vec<usize>,
    rem_prods: Vec<f64>,
    eq_start: usize,
    cands: CandTable,
    f_int: [i64; MAX_A + 1],
    binom_a: [usize; MAX_A + 1],
    riesz_rhs: i64,
}

struct WorkTask {
    shared: Arc<ProfileShared>,
    state: DfsState,
    start_ell: usize,
}

struct ThreadScratch {
    avail_bufs: [Vec<AvailCand>; MAX_R],
    suf_bufs: [Vec<(f64, f64)>; MAX_R],
}

impl ThreadScratch {
    fn new() -> Self {
        ThreadScratch {
            avail_bufs: std::array::from_fn(|_| Vec::with_capacity(512)),
            suf_bufs: std::array::from_fn(|_| Vec::with_capacity(512)),
        }
    }
}

#[inline]
fn eval_leaf(
    cfg: &EnumConfig,
    shared: &ProfileShared,
    st: &DfsState,
    det_est: f64,
    leaves: &mut u64,
    admitted_cnt: &mut u64,
    found: &mut HashMap<Vec<Vec<i128>>, AdmittedLattice>,
) {
    let r = cfg.r;
    let a = cfg.a;
    let profile = &shared.profile;
    *leaves += 1;
    if st.u_curr != a {
        return;
    }
    if det_est < (cfg.g_min as f64) + 1.0 {
        let det_exact = gram_det_fast(&st.rows, r, a);
        if det_exact < cfg.g_min as i128 {
            return;
        }
    }
    if !check_ternary_span_fast(&st.rows, profile, r, a, Some(cfg.n)) {
        return;
    }
    let rows_vec: Vec<Vec<i8>> = (0..r).map(|i| st.rows[i][0..a].to_vec()).collect();
    let Some(tc) = check_ternary_span(&rows_vec, profile, a, Some(cfg.n)) else {
        return;
    };
    let sat = saturate_basis(&rows_vec, a);
    if sat.g_sat < cfg.g_min as i128 {
        return;
    }
    *admitted_cnt += 1;
    found.entry(sat.hnf_rows.clone()).or_insert_with(|| {
        let sig = orbit_signature(&sat, &tc.odd_vecs);
        AdmittedLattice {
            sat,
            sample_basis: rows_vec,
            profile: profile.clone(),
            odd_vecs: tc.odd_vecs,
            even_vecs: tc.even_vecs,
            orbit_sig: sig,
        }
    });
}

/// Forward-checked equal-weight suffix search when `st.u_curr == a` and
/// `profile[ell] == profile[ell + 1] == ... == profile[r - 1]`.
/// `avail_bufs[0]` holds the current level's candidate pool (strictly descending-lex),
/// and `avail_bufs[1..]` / `suf_bufs[1..]` are scratch buffers for deeper levels.
#[allow(clippy::too_many_arguments)]
fn search_eq_tail(
    ell: usize,
    cands: &[CandRow],
    cfg: &EnumConfig,
    shared: &ProfileShared,
    st: &mut DfsState,
    avail_bufs: &mut [Vec<AvailCand>],
    suf_bufs: &mut [Vec<(f64, f64)>],
    leaves: &mut u64,
    admitted_cnt: &mut u64,
    found: &mut HashMap<Vec<Vec<i128>>, AdmittedLattice>,
) {
    let r = cfg.r;
    let a = cfg.a;
    let rem = r - ell;
    let (cur_avail_vec, rest_avail) = avail_bufs.split_first_mut().unwrap();
    let avail = cur_avail_vec.as_slice();
    let m = avail.len();
    if m < rem {
        return;
    }

    let g_min_f = (cfg.g_min as f64) - 0.5;

    // Fast path for the final row (rem == 1): every item in `avail` already satisfies
    // d_rem >= d_thresh, pair_ok against h_0..h_{r-2}, and 2-row/3-row pair_ok_odd_min.
    if rem == 1 {
        let check_blocks = cfg.use_b0_sym && ell >= 2 && st.n_blocks > 0;
        let w = shared.profile[ell];
        'leaf_cands: for item in avail {
            if check_blocks {
                for b in 0..st.n_blocks {
                    if !item.br.sorted_desc_on_mask(st.blocks[b]) {
                        continue 'leaf_cands;
                    }
                }
            }
            let det_est = st.det_f64 * item.d_rem;
            if st.det_f64 * (item.d_rem + D_EPS) < g_min_f {
                continue;
            }
            if !f2_cand_riesz_ok(item.br.pos | item.br.neg, ell, w, st, shared, r, a) {
                continue;
            }
            st.rows[ell] = cands[item.cand_idx as usize].row;
            eval_leaf(cfg, shared, st, det_est, leaves, admitted_cnt, found);
        }
        return;
    }

    let w = shared.profile[ell];
    let need = rem - 1; // >= 1
    let slice_lex = cfg.use_g_rowsym && ell >= 2;
    let (cur_suf_vec, rest_suf) = suf_bufs.split_first_mut().unwrap();

    // Compute dynamic Hadamard upper bounds from `avail`'s `d_rem` values.
    let (global_p_need, global_p_m1) = if slice_lex {
        cur_suf_vec.resize(m, (0.0, 1.0));
        let mut top = [0.0f64; MAX_R];
        for i in (0..m).rev() {
            let mut p_m1 = 1.0f64;
            for t in 0..(need - 1) {
                p_m1 *= top[t];
            }
            let p_need = p_m1 * top[need - 1];
            cur_suf_vec[i] = (p_need, p_m1);
            insert_top_k(&mut top, need, avail[i].d_rem + D_EPS);
        }
        (0.0, 1.0)
    } else {
        let mut top = [0.0f64; MAX_R];
        for item in avail {
            insert_top_k(&mut top, rem, item.d_rem + D_EPS);
        }
        let mut p_m1 = 1.0f64;
        for t in 0..(need - 1) {
            p_m1 *= top[t];
        }
        let p_need = p_m1 * top[need - 1];
        let p_rem = p_need * top[rem - 1];
        if st.det_f64 * p_rem < g_min_f {
            return;
        }
        (p_need, p_m1)
    };

    let max_i = if slice_lex { m - need } else { m };
    let do_prefix = ell >= 1 && ell < r - 1;
    let old_det = st.det_f64;
    let old_blocks = st.blocks;
    let old_n_blocks = st.n_blocks;
    let old_f2_exact = st.f2_exact;
    let old_f2_used = st.f2_used_wt;
    let old_f2_riesz = st.f2_cur_riesz;
    let mut new_pairs = [BitRow::default(); MAX_PAIRS];

    'outer: for i in 0..max_i {
        let item = avail[i];
        let (sp_need, sp_need_m1) = if slice_lex {
            cur_suf_vec[i]
        } else {
            (global_p_need, global_p_m1)
        };
        if old_det * (item.d_rem + D_EPS) * sp_need < g_min_f {
            continue;
        }
        if cfg.use_b0_sym && ell >= 2 && old_n_blocks > 0 {
            for b in 0..old_n_blocks {
                if !item.br.sorted_desc_on_mask(old_blocks[b]) {
                    continue 'outer;
                }
            }
        }

        let cand_row = cands[item.cand_idx as usize].row;
        let d_new = push_orth_row(&cand_row, a, ell, &mut st.q_rows);
        if d_new <= D_EPS {
            continue;
        }
        let det_new = old_det * d_new;
        if det_new * sp_need < g_min_f {
            continue;
        }

        if !f2_push_and_check(item.br.pos | item.br.neg, ell, w, st, shared, r, a) {
            st.f2_exact = old_f2_exact;
            st.f2_used_wt = old_f2_used;
            st.f2_cur_riesz = old_f2_riesz;
            continue;
        }

        st.rows[ell] = cand_row;
        st.brows[ell] = item.br;
        st.k_news[ell] = 0;
        st.det_f64 = det_new;

        let rem_cands = if slice_lex { m - 1 - i } else { m - 1 };
        if do_prefix && rem_cands > 192 {
            if !check_ternary_span_fast(&st.rows, &shared.profile[0..=ell], ell + 1, a, None) {
                st.det_f64 = old_det;
                st.f2_exact = old_f2_exact;
                st.f2_used_wt = old_f2_used;
                st.f2_cur_riesz = old_f2_riesz;
                continue;
            }
        }

        // Filter `avail` into `rest_avail[0]` using incremental dot product against `q_rows[ell]`,
        // `pair_ok`, new 2-row (+ 3-row) ternary sums, AND monotone F2-coset Riesz pruning!
        let include_3row = need == 1 || rem_cands <= 128;
        let n_np = build_new_pairs_23(&st.brows, ell, &item.br, include_3row, &mut new_pairs);
        let next_d_thresh = (g_min_f / (det_new * sp_need_m1.max(1e-30))).max(D_EPS);
        let q_ell = &st.q_rows[ell];
        let next_avail = &mut rest_avail[0];
        next_avail.clear();
        let mut next_top = [0.0f64; MAX_R];
        let check_f2_next = st.f2_exact && (ell + 1) < MAX_F2_RANK;

        if slice_lex {
            'f_lex: for c in &avail[(i + 1)..] {
                let proj = c.br.dot_f64(q_ell);
                let d_rem_new = (c.d_rem - proj * proj).max(0.0);
                if d_rem_new + D_EPS < next_d_thresh {
                    continue;
                }
                if !c.br.pair_ok(&item.br) {
                    continue;
                }
                for p in 0..n_np {
                    if !c.br.pair_ok_odd_min(&new_pairs[p], w) {
                        continue 'f_lex;
                    }
                }
                if check_f2_next && !f2_cand_riesz_ok(c.br.pos | c.br.neg, ell + 1, w, st, shared, r, a) {
                    continue;
                }
                insert_top_k(&mut next_top, need, d_rem_new + D_EPS);
                next_avail.push(AvailCand {
                    cand_idx: c.cand_idx,
                    br: c.br,
                    d_rem: d_rem_new,
                });
            }
        } else {
            'f_all: for (j, c) in avail.iter().enumerate() {
                if j == i {
                    continue;
                }
                let proj = c.br.dot_f64(q_ell);
                let d_rem_new = (c.d_rem - proj * proj).max(0.0);
                if d_rem_new + D_EPS < next_d_thresh {
                    continue;
                }
                if !c.br.pair_ok(&item.br) {
                    continue;
                }
                for p in 0..n_np {
                    if !c.br.pair_ok_odd_min(&new_pairs[p], w) {
                        continue 'f_all;
                    }
                }
                if check_f2_next && !f2_cand_riesz_ok(c.br.pos | c.br.neg, ell + 1, w, st, shared, r, a) {
                    continue;
                }
                insert_top_k(&mut next_top, need, d_rem_new + D_EPS);
                next_avail.push(AvailCand {
                    cand_idx: c.cand_idx,
                    br: c.br,
                    d_rem: d_rem_new,
                });
            }
        }

        if next_avail.len() < need {
            st.det_f64 = old_det;
            st.f2_exact = old_f2_exact;
            st.f2_used_wt = old_f2_used;
            st.f2_cur_riesz = old_f2_riesz;
            continue;
        }
        let mut next_top_prod = 1.0f64;
        for t in 0..need {
            next_top_prod *= next_top[t];
        }
        if det_new * next_top_prod < g_min_f {
            st.det_f64 = old_det;
            st.f2_exact = old_f2_exact;
            st.f2_used_wt = old_f2_used;
            st.f2_cur_riesz = old_f2_riesz;
            continue;
        }

        if do_prefix && rem_cands <= 192 {
            if !check_ternary_span_fast(&st.rows, &shared.profile[0..=ell], ell + 1, a, None) {
                st.det_f64 = old_det;
                st.f2_exact = old_f2_exact;
                st.f2_used_wt = old_f2_used;
                st.f2_cur_riesz = old_f2_riesz;
                continue;
            }
        }

        if cfg.use_b0_sym && old_n_blocks > 0 {
            st.n_blocks = refine_blocks(&old_blocks, old_n_blocks, &item.br, a, 0, &mut st.blocks);
        }

        search_eq_tail(
            ell + 1,
            cands,
            cfg,
            shared,
            st,
            rest_avail,
            rest_suf,
            leaves,
            admitted_cnt,
            found,
        );

        st.det_f64 = old_det;
        st.blocks = old_blocks;
        st.n_blocks = old_n_blocks;
        st.f2_exact = old_f2_exact;
        st.f2_used_wt = old_f2_used;
        st.f2_cur_riesz = old_f2_riesz;
    }
}

#[allow(clippy::too_many_arguments)]
fn search_rec(
    ell: usize,
    cfg: &EnumConfig,
    shared: &ProfileShared,
    st: &mut DfsState,
    scratch: &mut ThreadScratch,
    leaves: &mut u64,
    admitted_cnt: &mut u64,
    found: &mut HashMap<Vec<Vec<i128>>, AdmittedLattice>,
) {
    let r = cfg.r;
    let a = cfg.a;
    let profile = &shared.profile;
    if ell == r {
        eval_leaf(cfg, shared, st, st.det_f64, leaves, admitted_cnt, found);
        return;
    }

    let w = profile[ell];
    let u = st.u_curr;
    let g_min_f = (cfg.g_min as f64) - 0.5;
    let rem_prod = shared.rem_prods[ell];
    let d_thresh = (g_min_f / (st.det_f64 * rem_prod)).max(D_EPS);

    let mut pairs_2 = [BitRow::default(); MAX_PAIRS];
    let n_p2 = build_pairs_23(&st.brows, ell, &mut pairs_2);

    // Transition into forward-checked equal-weight suffix search as soon as u == a
    // and all remaining rows share the same weight (`rem >= 2`).
    if u == a && ell >= shared.eq_start && ell + 2 <= r {
        let cands = shared.cands.get(ell, a, 0);
        let enforce_lex = cfg.use_g_rowsym
            && ell >= 3
            && profile[ell] == profile[ell - 1]
            && st.k_news[ell - 1] == 0;
        let start_idx = if enforce_lex {
            cands.partition_point(|c| !row_gt(&st.rows[ell - 1], &c.row, a))
        } else {
            0
        };
        let avail0 = &mut scratch.avail_bufs[0];
        avail0.clear();
        let rem = r - ell;
        let mut top = [0.0f64; MAX_R];
        'init_avail: for (ci, cand) in cands.iter().enumerate().skip(start_idx) {
            let br = cand.br;
            let mut d_rem = w as f64;
            for i in 0..ell {
                let p = br.dot_f64(&st.q_rows[i]);
                d_rem -= p * p;
                if d_rem + D_EPS < d_thresh {
                    continue 'init_avail;
                }
            }
            for j in 0..ell {
                if !br.pair_ok(&st.brows[j]) {
                    continue 'init_avail;
                }
            }
            for p in 0..n_p2 {
                if !br.pair_ok_odd_min(&pairs_2[p], w) {
                    continue 'init_avail;
                }
            }
            if !f2_cand_riesz_ok(br.pos | br.neg, ell, w, st, shared, r, a) {
                continue;
            }
            let d_clamped = d_rem.max(0.0);
            insert_top_k(&mut top, rem, d_clamped + D_EPS);
            avail0.push(AvailCand {
                cand_idx: ci as u32,
                br,
                d_rem: d_clamped,
            });
        }
        if avail0.len() < rem {
            return;
        }
        let mut top_prod = 1.0f64;
        for t in 0..rem {
            top_prod *= top[t];
        }
        if st.det_f64 * top_prod < g_min_f {
            return;
        }
        search_eq_tail(
            ell,
            cands,
            cfg,
            shared,
            st,
            &mut scratch.avail_bufs[..],
            &mut scratch.suf_bufs[..],
            leaves,
            admitted_cnt,
            found,
        );
        return;
    }

    let rem_max_sum: usize = profile[(ell + 1)..].iter().sum();
    let min_knew = (a - u).saturating_sub(rem_max_sum);
    let max_knew = w.min(a - u);
    let do_prefix_check = ell >= 1 && ell < r - 1;

    for k_new in min_knew..=max_knew {
        let enforce_lex = cfg.use_g_rowsym
            && ell >= 3
            && profile[ell] == profile[ell - 1]
            && k_new == 0
            && st.k_news[ell - 1] == 0;

        let cands = shared.cands.get(ell, u, k_new);
        let start_idx = if enforce_lex {
            cands.partition_point(|c| !row_gt(&st.rows[ell - 1], &c.row, a))
        } else {
            0
        };

        'cands: for cand in &cands[start_idx..] {
            let br = cand.br;
            if cfg.use_b0_sym && ell >= 2 && st.n_blocks > 0 {
                for b in 0..st.n_blocks {
                    if !br.sorted_desc_on_mask(st.blocks[b]) {
                        continue 'cands;
                    }
                }
            }
            let mut d_new = w as f64;
            for i in 0..ell {
                let p = br.dot_f64(&st.q_rows[i]);
                d_new -= p * p;
                if d_new + D_EPS < d_thresh {
                    continue 'cands;
                }
            }
            for j in 0..ell {
                if !br.pair_ok(&st.brows[j]) {
                    continue 'cands;
                }
            }
            for p in 0..n_p2 {
                if !br.pair_ok_odd_min(&pairs_2[p], w) {
                    continue 'cands;
                }
            }
            if !f2_cand_riesz_ok(br.pos | br.neg, ell, w, st, shared, r, a) {
                continue;
            }

            let u_next = u + k_new;
            st.rows[ell] = cand.row;
            st.brows[ell] = br;
            st.k_news[ell] = k_new;

            if ell + 1 == r {
                let old_u = st.u_curr;
                st.u_curr = u_next;
                eval_leaf(cfg, shared, st, st.det_f64 * d_new, leaves, admitted_cnt, found);
                st.u_curr = old_u;
                continue;
            }

            let d_exact = push_orth_row(&cand.row, a, ell, &mut st.q_rows);
            if d_exact + D_EPS < d_thresh {
                continue;
            }
            let det_new = st.det_f64 * d_exact;
            let old_det = st.det_f64;
            let old_blocks = st.blocks;
            let old_n_blocks = st.n_blocks;
            let old_f2_exact = st.f2_exact;
            let old_f2_used = st.f2_used_wt;
            let old_f2_riesz = st.f2_cur_riesz;
            if !f2_push_and_check(br.pos | br.neg, ell, w, st, shared, r, a) {
                st.f2_exact = old_f2_exact;
                st.f2_used_wt = old_f2_used;
                st.f2_cur_riesz = old_f2_riesz;
                continue;
            }
            st.det_f64 = det_new;
            st.u_curr = u_next;

            if cfg.use_b0_sym && ell + 1 < r {
                st.n_blocks = refine_blocks(&old_blocks, old_n_blocks, &br, u, k_new, &mut st.blocks);
            }

            let prefix_valid = if do_prefix_check {
                check_ternary_span_fast(&st.rows, &profile[0..=ell], ell + 1, u_next, None)
            } else {
                true
            };

            if prefix_valid {
                search_rec(ell + 1, cfg, shared, st, scratch, leaves, admitted_cnt, found);
            }

            st.u_curr = u;
            st.det_f64 = old_det;
            st.blocks = old_blocks;
            st.n_blocks = old_n_blocks;
            st.f2_exact = old_f2_exact;
            st.f2_used_wt = old_f2_used;
            st.f2_cur_riesz = old_f2_riesz;
        }
    }
}

fn expand_tasks(
    ell: usize,
    split_ell: usize,
    cfg: &EnumConfig,
    shared: &Arc<ProfileShared>,
    st: &mut DfsState,
    tasks: &mut Vec<WorkTask>,
) {
    if ell == split_ell || ell == cfg.r {
        tasks.push(WorkTask {
            shared: Arc::clone(shared),
            state: st.clone(),
            start_ell: ell,
        });
        return;
    }
    let profile = &shared.profile;
    let a = cfg.a;
    let w = profile[ell];
    let u = st.u_curr;
    let rem_max_sum: usize = profile[(ell + 1)..].iter().sum();
    let min_knew = (a - u).saturating_sub(rem_max_sum);
    let max_knew = w.min(a - u);
    let g_min_f = (cfg.g_min as f64) - 0.5;
    let rem_prod = shared.rem_prods[ell];
    let d_thresh = (g_min_f / (st.det_f64 * rem_prod)).max(D_EPS);

    let mut pairs_2 = [BitRow::default(); MAX_PAIRS];
    let n_p2 = build_pairs_23(&st.brows, ell, &mut pairs_2);

    for k_new in min_knew..=max_knew {
        let enforce_lex = cfg.use_g_rowsym
            && ell >= 3
            && profile[ell] == profile[ell - 1]
            && k_new == 0
            && st.k_news[ell - 1] == 0;
        let cands = shared.cands.get(ell, u, k_new);
        let start_idx = if enforce_lex {
            cands.partition_point(|c| !row_gt(&st.rows[ell - 1], &c.row, a))
        } else {
            0
        };

        'exp_cands: for cand in &cands[start_idx..] {
            let br = cand.br;
            if cfg.use_b0_sym && ell >= 2 && st.n_blocks > 0 {
                for b in 0..st.n_blocks {
                    if !br.sorted_desc_on_mask(st.blocks[b]) {
                        continue 'exp_cands;
                    }
                }
            }
            let mut d_est = w as f64;
            for i in 0..ell {
                let p = br.dot_f64(&st.q_rows[i]);
                d_est -= p * p;
                if d_est + D_EPS < d_thresh {
                    continue 'exp_cands;
                }
            }
            for j in 0..ell {
                if !br.pair_ok(&st.brows[j]) {
                    continue 'exp_cands;
                }
            }
            for p in 0..n_p2 {
                if !br.pair_ok_odd_min(&pairs_2[p], w) {
                    continue 'exp_cands;
                }
            }
            if !f2_cand_riesz_ok(br.pos | br.neg, ell, w, st, shared, cfg.r, a) {
                continue;
            }
            let d_new = push_orth_row(&cand.row, a, ell, &mut st.q_rows);
            if d_new + D_EPS < d_thresh {
                continue;
            }
            let det_new = st.det_f64 * d_new;
            let u_next = u + k_new;
            st.rows[ell] = cand.row;
            st.brows[ell] = br;
            st.k_news[ell] = k_new;
            let old_det = st.det_f64;
            let old_blocks = st.blocks;
            let old_n_blocks = st.n_blocks;
            let old_f2_exact = st.f2_exact;
            let old_f2_used = st.f2_used_wt;
            let old_f2_riesz = st.f2_cur_riesz;
            if !f2_push_and_check(br.pos | br.neg, ell, w, st, shared, cfg.r, a) {
                st.f2_exact = old_f2_exact;
                st.f2_used_wt = old_f2_used;
                st.f2_cur_riesz = old_f2_riesz;
                continue;
            }
            st.det_f64 = det_new;
            st.u_curr = u_next;

            if cfg.use_b0_sym && ell + 1 < cfg.r {
                st.n_blocks = refine_blocks(&old_blocks, old_n_blocks, &br, u, k_new, &mut st.blocks);
            }

            let prefix_valid =
                check_ternary_span_fast(&st.rows, &profile[0..=ell], ell + 1, u_next, None);
            if prefix_valid {
                expand_tasks(ell + 1, split_ell, cfg, shared, st, tasks);
            }

            st.u_curr = u;
            st.det_f64 = old_det;
            st.blocks = old_blocks;
            st.n_blocks = old_n_blocks;
            st.f2_exact = old_f2_exact;
            st.f2_used_wt = old_f2_used;
            st.f2_cur_riesz = old_f2_riesz;
        }
    }
}

pub fn run_cell(cfg: &EnumConfig) -> EnumResult {
    assert!(cfg.r <= MAX_R && cfg.a <= MAX_A, "exceeded MAX_R/MAX_A");
    let profiles = match &cfg.explicit_profiles {
        Some(p) => p.clone(),
        None => surviving_profiles(cfg.n, cfg.r, cfg.a, cfg.g_min),
    };
    let profiles_count = profiles.len();
    if profiles.is_empty() {
        return EnumResult {
            n: cfg.n,
            r: cfg.r,
            a: cfg.a,
            g_min: cfg.g_min,
            profiles_count: 0,
            leaves_explored: 0,
            admitted_bases: 0,
            distinct_lattices: Vec::new(),
            num_orbits: 0,
            max_g_found: 0,
        };
    }

    let split_ell = if cfg.r >= 5 { 3 } else { 2 };
    let log_prof = std::env::var("LR_PROFILE_LOG").is_ok();
    let leaves_pre = AtomicU64::new(0);
    let total_admitted = AtomicU64::new(0);
    let admitted_pre = Mutex::new(HashMap::<Vec<Vec<i128>>, AdmittedLattice>::new());

    for profile in profiles {
        let p_t0 = std::time::Instant::now();
        let mut tasks: Vec<WorkTask> = Vec::new();
        let r = cfg.r;
        let a = cfg.a;
        let mut rem_prods = vec![1.0f64; r];
        for ell in 0..r {
            let mut p = 1.0f64;
            for &w in &profile[(ell + 1)..] {
                p *= w as f64;
            }
            rem_prods[ell] = p;
        }
        let mut eq_start = r - 1;
        while eq_start > 0 && profile[eq_start - 1] == profile[r - 1] {
            eq_start -= 1;
        }
        let (d_num, d_den) = riesz_delta_thresh(cfg.n).expect("unsupported n");
        let mut f_int = [0i64; MAX_A + 1];
        let mut binom_a = [0usize; MAX_A + 1];
        let codim_r = a.saturating_sub(r);
        for u in 0..=a {
            if u >= 3 && u % 2 == 1 {
                binom_a[u] = subspace_odd_wt_cap(a, codim_r, u) as usize;
                f_int[u] = (2 * (d_num + (u as i128) * d_den) * (1i128 << ((a - u) as u32))) as i64;
            }
        }
        let riesz_rhs = (d_num * (1i128 << (a as u32))) as i64;

        let cands = CandTable::build(&profile, a, cfg.use_b0_sym);
        let shared = Arc::new(ProfileShared {
            profile: profile.clone(),
            rem_prods,
            eq_start,
            cands,
            f_int,
            binom_a,
            riesz_rhs,
        });

        let w0 = profile[0];
        let mut h0 = [0i8; MAX_A];
        for c in 0..w0 {
            h0[c] = 1;
        }
        let br0 = BitRow::from_slice(&h0, a);
        let s0_mask = br0.pos | br0.neg;
        let mut st0 = DfsState {
            rows: [[0i8; MAX_A]; MAX_R],
            brows: [BitRow::default(); MAX_R],
            k_news: [0usize; MAX_R],
            u_curr: w0,
            q_rows: [[0.0; MAX_A]; MAX_R],
            det_f64: w0 as f64,
            blocks: [0u32; 12],
            n_blocks: if cfg.use_b0_sym && w0 >= 2 { 1 } else { 0 },
            f2_exact: true,
            f2_ech: [0u32; MAX_R],
            f2_piv: [0u32; MAX_R],
            f2_odd: [0u32; MAX_F2_HALF],
            f2_even: [0u32; MAX_F2_HALF],
            f2_used_wt: [0usize; MAX_A + 1],
            f2_cur_riesz: shared.f_int[w0],
        };
        st0.f2_ech[0] = s0_mask;
        st0.f2_piv[0] = 1u32 << (31 - s0_mask.leading_zeros());
        st0.f2_odd[0] = s0_mask;
        st0.f2_even[0] = 0;
        st0.f2_used_wt[w0] = 1;
        if cfg.use_b0_sym && w0 >= 2 {
            st0.blocks[0] = (1u32 << w0) - 1;
        }
        st0.rows[0] = h0;
        st0.brows[0] = br0;
        st0.k_news[0] = w0;
        let inv_sqrt_w0 = 1.0 / (w0 as f64).sqrt();
        for c in 0..w0 {
            st0.q_rows[0][c] = inv_sqrt_w0;
        }

        expand_tasks(1, split_ell, cfg, &shared, &mut st0, &mut tasks);
        // If r >= 6 and too few tasks at ell=3, split one level deeper for 18-core balance.
        if cfg.r >= 6 && !tasks.is_empty() && tasks.len() < 144 {
            let mut deeper: Vec<WorkTask> = Vec::new();
            for mut t in tasks {
                expand_tasks(t.start_ell, split_ell + 1, cfg, &shared, &mut t.state, &mut deeper);
            }
            tasks = deeper;
        }

        let p_leaves_before = leaves_pre.load(Ordering::Relaxed);
        let p_adm_before = total_admitted.load(Ordering::Relaxed);
        if log_prof {
            eprintln!("  starting profile {:?}: tasks={}", profile, tasks.len());
        }
        let n_threads = cfg.threads.max(1).min(tasks.len().max(1));
        let next_idx = AtomicUsize::new(0);
        let next_report = AtomicUsize::new(500);
        let total_tasks = tasks.len();

        thread::scope(|s| {
            for _ in 0..n_threads {
                s.spawn(|| {
                    let mut local_leaves = 0u64;
                    let mut local_admitted = 0u64;
                    let mut local_found: HashMap<Vec<Vec<i128>>, AdmittedLattice> = HashMap::new();
                    let mut scratch = ThreadScratch::new();
                    loop {
                        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                        if idx >= total_tasks {
                            break;
                        }
                        if log_prof && idx >= next_report.load(Ordering::Relaxed) {
                            let prev = next_report.fetch_add(1000, Ordering::Relaxed);
                            if idx >= prev && idx < prev + 1000 {
                                let cur_leaves = leaves_pre.load(Ordering::Relaxed)
                                    + local_leaves * (n_threads as u64);
                                eprintln!(
                                    "    progress {}/{} ({:.1}%), est_leaves~{}, elapsed={:.1}s",
                                    idx,
                                    total_tasks,
                                    100.0 * idx as f64 / total_tasks as f64,
                                    cur_leaves,
                                    p_t0.elapsed().as_secs_f64()
                                );
                            }
                        }
                        let t = &tasks[idx];
                        let mut st = t.state.clone();
                        search_rec(
                            t.start_ell,
                            cfg,
                            &t.shared,
                            &mut st,
                            &mut scratch,
                            &mut local_leaves,
                            &mut local_admitted,
                            &mut local_found,
                        );
                    }
                    leaves_pre.fetch_add(local_leaves, Ordering::Relaxed);
                    total_admitted.fetch_add(local_admitted, Ordering::Relaxed);
                    if !local_found.is_empty() {
                        let mut guard = admitted_pre.lock().unwrap();
                        for (k, v) in local_found {
                            guard.entry(k).or_insert(v);
                        }
                    }
                });
            }
        });
        if log_prof {
            let dl = leaves_pre.load(Ordering::Relaxed) - p_leaves_before;
            let da = total_admitted.load(Ordering::Relaxed) - p_adm_before;
            eprintln!(
                "  profile {:?}: tasks={}, leaves={}, adm={}, {:.3}s",
                profile,
                tasks.len(),
                dl,
                da,
                p_t0.elapsed().as_secs_f64()
            );
        }
    }

    let map = admitted_pre.into_inner().unwrap();
    let mut distinct_lattices: Vec<AdmittedLattice> = map.into_values().collect();
    distinct_lattices.sort_by(|x, y| {
        x.sat
            .g_sat
            .cmp(&y.sat.g_sat)
            .then_with(|| x.orbit_sig.cmp(&y.orbit_sig))
            .then_with(|| x.sat.hnf_rows.cmp(&y.sat.hnf_rows))
    });
    let max_g_found = distinct_lattices
        .iter()
        .map(|l| l.sat.g_sat)
        .max()
        .unwrap_or(0);
    let orbits: HashSet<&Vec<i128>> = distinct_lattices.iter().map(|l| &l.orbit_sig).collect();
    let num_orbits = orbits.len();

    EnumResult {
        n: cfg.n,
        r: cfg.r,
        a: cfg.a,
        g_min: cfg.g_min,
        profiles_count,
        leaves_explored: leaves_pre.into_inner(),
        admitted_bases: total_admitted.into_inner(),
        distinct_lattices,
        num_orbits,
        max_g_found,
    }
}
