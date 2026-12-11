//! Parallel branch-and-bound enumerator for canonical greedy odd-ternary relation lattices.
//! Zero-allocation DFS hot path using precomputed descending-lex candidate tables,
//! incremental Gram-Schmidt orthonormal basis (`q_rows`) with 4-bit nibble LUT dot products,
//! forward-checked `avail` pools across ALL equal-weight runs (terminal and non-terminal)
//! with dynamic top-k Hadamard pruning + post-filter threshold tightening,
//! branchless F2-coset Riesz pruning, and precomputed prefix-basis incremental leaf verification.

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
const MAX_PREFIX_CACHE_R: usize = 8; // (3^7 - 1) / 2 = 1093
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

    #[inline(always)]
    fn to_row_i8(self) -> [i8; MAX_A] {
        let mut row = [0i8; MAX_A];
        let mut p = self.pos;
        while p != 0 {
            let idx = p.trailing_zeros() as usize;
            row[idx] = 1;
            p &= p - 1;
        }
        let mut n = self.neg;
        while n != 0 {
            let idx = n.trailing_zeros() as usize;
            row[idx] = -1;
            n &= n - 1;
        }
        row
    }

    /// Fast sparse dot product of a ternary BitRow against an `f64` vector.
    #[inline(always)]
    fn dot_f64(&self, q: &[f64; MAX_A]) -> f64 {
        let mut sp = 0.0f64;
        let mut p = self.pos;
        while p != 0 {
            let idx = p.trailing_zeros() as usize;
            sp += q[idx];
            p &= p - 1;
        }
        let mut sn = 0.0f64;
        let mut n = self.neg;
        while n != 0 {
            let idx = n.trailing_zeros() as usize;
            sn += q[idx];
            n &= n - 1;
        }
        sp - sn
    }

    /// Fast pairwise check between two odd-weight basis rows `h_i`, `h_ell`:
    /// 1. Rejects identical support (`(h_i ± h_ell)/2` produces an odd ternary vector of weight `< w`).
    /// 2. Rejects ternary `self ± other` of weight `<= 2`.
    #[inline(always)]
    fn pair_ok(&self, other: &BitRow) -> bool {
        let s1 = self.pos | self.neg;
        let s2 = other.pos | other.neg;
        if s1 == s2 {
            return false;
        }
        let opp = (self.pos & other.neg) | (self.neg & other.pos);
        let same = (self.pos & other.pos) | (self.neg & other.neg);
        if opp == 0 && self.wt + other.wt <= 2 + 2 * (same.count_ones() as usize) {
            return false;
        }
        if same == 0 && self.wt + other.wt <= 2 + 2 * (opp.count_ones() as usize) {
            return false;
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
        let same = (self.pos & other.pos) | (self.neg & other.neg);
        let opp = (self.pos & other.neg) | (self.neg & other.pos);
        // Check self + other: ternary iff same == 0
        if same == 0 {
            let wt = self.wt + other.wt - 2 * (opp.count_ones() as usize);
            if wt <= 2 || ((wt & 1) == 1 && wt < w_min) {
                return false;
            }
        }
        // Check self - other: ternary iff opp == 0
        if opp == 0 {
            let wt = self.wt + other.wt - 2 * (same.count_ones() as usize);
            if wt <= 2 || ((wt & 1) == 1 && wt < w_min) {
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

/// 4-bit nibble lookup table for branchless ternary dot products against `q_rows[ell]`.
struct QDotLut {
    a: usize,
    lut: [[f64; 16]; 4],
}

impl QDotLut {
    #[inline]
    fn build(q: &[f64; MAX_A], a: usize) -> Self {
        let mut lut = [[0.0f64; 16]; 4];
        let n_blk = ((a + 3) >> 2).min(4);
        for blk in 0..n_blk {
            let base = blk << 2;
            let q0 = q[base];
            let q1 = q[base + 1];
            let q2 = q[base + 2];
            let q3 = q[base + 3];
            let t = &mut lut[blk];
            t[0] = 0.0;
            t[1] = q0;
            t[2] = q1;
            t[3] = q0 + q1;
            t[4] = q2;
            t[5] = q0 + q2;
            t[6] = q1 + q2;
            t[7] = t[3] + q2;
            t[8] = q3;
            t[9] = q0 + q3;
            t[10] = q1 + q3;
            t[11] = t[3] + q3;
            t[12] = q2 + q3;
            t[13] = t[5] + q3;
            t[14] = t[6] + q3;
            t[15] = t[7] + q3;
        }
        QDotLut { a, lut }
    }

    #[inline(always)]
    fn dot(&self, pos: u32, neg: u32, q: &[f64; MAX_A]) -> f64 {
        if self.a <= 8 {
            let sp =
                self.lut[0][(pos & 0xF) as usize] + self.lut[1][((pos >> 4) & 0xF) as usize];
            let sn =
                self.lut[0][(neg & 0xF) as usize] + self.lut[1][((neg >> 4) & 0xF) as usize];
            sp - sn
        } else if self.a <= 12 {
            let sp = self.lut[0][(pos & 0xF) as usize]
                + self.lut[1][((pos >> 4) & 0xF) as usize]
                + self.lut[2][((pos >> 8) & 0xF) as usize];
            let sn = self.lut[0][(neg & 0xF) as usize]
                + self.lut[1][((neg >> 4) & 0xF) as usize]
                + self.lut[2][((neg >> 8) & 0xF) as usize];
            sp - sn
        } else if self.a <= 16 {
            let sp = self.lut[0][(pos & 0xF) as usize]
                + self.lut[1][((pos >> 4) & 0xF) as usize]
                + self.lut[2][((pos >> 8) & 0xF) as usize]
                + self.lut[3][((pos >> 12) & 0xF) as usize];
            let sn = self.lut[0][(neg & 0xF) as usize]
                + self.lut[1][((neg >> 4) & 0xF) as usize]
                + self.lut[2][((neg >> 8) & 0xF) as usize]
                + self.lut[3][((neg >> 12) & 0xF) as usize];
            sp - sn
        } else {
            BitRow { pos, neg, wt: 0 }.dot_f64(q)
        }
    }
}

#[derive(Clone, Copy)]
struct CandRow {
    row: [i8; MAX_A],
    br: BitRow,
}

/// Compact 16-byte candidate for equal-weight forward-checked pools (`4` per 64B cache line).
#[derive(Clone, Copy)]
struct AvailCand {
    d_rem: f64,
    pos: u32,
    neg: u32,
}

impl AvailCand {
    #[inline(always)]
    fn br(self, wt: usize) -> BitRow {
        BitRow {
            pos: self.pos,
            neg: self.neg,
            wt,
        }
    }
}

#[inline(always)]
fn cmp_avail_drem_desc(x: &AvailCand, y: &AvailCand) -> std::cmp::Ordering {
    y.d_rem
        .total_cmp(&x.d_rem)
        .then_with(|| y.pos.cmp(&x.pos))
        .then_with(|| y.neg.cmp(&x.neg))
}

#[inline(always)]
fn cmp_avail_lex_desc(x: &AvailCand, y: &AvailCand) -> std::cmp::Ordering {
    let diff = (x.pos ^ y.pos) | (x.neg ^ y.neg);
    if diff == 0 {
        return std::cmp::Ordering::Equal;
    }
    let bit = 1u32 << diff.trailing_zeros();
    let vx: i8 = if (x.pos & bit) != 0 {
        1
    } else if (x.neg & bit) != 0 {
        -1
    } else {
        0
    };
    let vy: i8 = if (y.pos & bit) != 0 {
        1
    } else if (y.neg & bit) != 0 {
        -1
    } else {
        0
    };
    vy.cmp(&vx)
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
        row[pos] = 1;
        rec(pos + 1, rem - 1, true, u, a, row, out);
        row[pos] = 0;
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

/// Modified Gram-Schmidt with Kahan-Parlett conditional re-orthogonalization:
/// orthogonalizes `br` against `q_rows[0..ell]`, writes the normalized vector into
/// `q_rows[ell]`, and returns `||v_perp||^2`.
#[inline]
fn push_orth_bitrow(
    br: BitRow,
    a: usize,
    ell: usize,
    q_rows: &mut [[f64; MAX_A]; MAX_R],
) -> f64 {
    let mut v = [0.0f64; MAX_A];
    let mut p = br.pos;
    while p != 0 {
        let idx = p.trailing_zeros() as usize;
        v[idx] = 1.0;
        p &= p - 1;
    }
    let mut n = br.neg;
    while n != 0 {
        let idx = n.trailing_zeros() as usize;
        v[idx] = -1.0;
        n &= n - 1;
    }
    for i in 0..ell {
        let qi = &q_rows[i];
        let mut dot = 0.0f64;
        for c in 0..a {
            dot += v[c] * qi[c];
        }
        for c in 0..a {
            v[c] -= dot * qi[c];
        }
    }
    let mut norm2 = 0.0f64;
    for c in 0..a {
        norm2 += v[c] * v[c];
    }
    if norm2 > 1e-12 && norm2 < 0.25 * (br.wt as f64) {
        for i in 0..ell {
            let qi = &q_rows[i];
            let mut dot = 0.0f64;
            for c in 0..a {
                dot += v[c] * qi[c];
            }
            for c in 0..a {
                v[c] -= dot * qi[c];
            }
        }
        norm2 = 0.0;
        for c in 0..a {
            norm2 += v[c] * v[c];
        }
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
fn refine_blocks(
    old_blocks: &[u32; 12],
    old_n_blocks: usize,
    br: &BitRow,
    u: usize,
    k_new: usize,
    out: &mut [u32; 12],
) -> usize {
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
        let take = (((m & piv[i]) != 0) as u32).wrapping_neg();
        m ^= ech[i] & take;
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

/// Precomputed loop-invariant context for zero-copy, branchless F2-coset Riesz filtering.
struct F2FastCtx {
    active: bool,
    ell: usize,
    n_even: usize,
    delta_thresh: i64,
    need_exact_used: bool,
    f_ge: [i64; MAX_A + 1],
}

impl F2FastCtx {
    #[inline]
    fn build(ell: usize, w_min: usize, st: &DfsState, shared: &ProfileShared, r: usize, a: usize) -> Self {
        if !st.f2_exact || ell >= MAX_F2_RANK {
            return F2FastCtx {
                active: false,
                ell,
                n_even: 0,
                delta_thresh: i64::MIN,
                need_exact_used: false,
                f_ge: [0; MAX_A + 1],
            };
        }
        let n_even = 1usize << (ell - 1);
        let mut f_ge = [0i64; MAX_A + 1];
        for u in w_min..=a {
            f_ge[u] = shared.f_int[u];
        }
        let rem_cap_upper = max_rem_riesz(
            ell + 1,
            r,
            a,
            &shared.profile,
            &st.f2_used_wt,
            &shared.binom_a,
            &shared.f_int,
        );
        let delta_thresh = shared.riesz_rhs - st.f2_cur_riesz - rem_cap_upper;
        let mut need_exact_used = false;
        if ell + 1 < r {
            let total_future: usize = n_even + ((1usize << (r - 1)) - (1usize << ell));
            let mut u = shared.profile[ell + 1];
            while u <= a {
                if shared.binom_a[u].saturating_sub(st.f2_used_wt[u]) < total_future {
                    need_exact_used = true;
                    break;
                }
                u += 2;
            }
        }
        F2FastCtx {
            active: true,
            ell,
            n_even,
            delta_thresh,
            need_exact_used,
            f_ge,
        }
    }

    #[inline(always)]
    fn ok(&self, sc: u32, st: &DfsState, shared: &ProfileShared, r: usize, a: usize) -> bool {
        if !self.active {
            return true;
        }
        if f2_reduce(sc, &st.f2_ech, &st.f2_piv, self.ell) == 0 {
            return true;
        }
        let mut delta = 0i64;
        if self.n_even >= 4 {
            let mut k = 0usize;
            while k < self.n_even {
                let d0 = self.f_ge[(sc ^ st.f2_even[k]).count_ones() as usize];
                let d1 = self.f_ge[(sc ^ st.f2_even[k + 1]).count_ones() as usize];
                let d2 = self.f_ge[(sc ^ st.f2_even[k + 2]).count_ones() as usize];
                let d3 = self.f_ge[(sc ^ st.f2_even[k + 3]).count_ones() as usize];
                delta += (d0 + d1) + (d2 + d3);
                k += 4;
            }
        } else {
            for k in 0..self.n_even {
                let wt = (sc ^ st.f2_even[k]).count_ones() as usize;
                delta += self.f_ge[wt];
            }
        }
        if delta <= self.delta_thresh {
            return false;
        }
        if !self.need_exact_used {
            return true;
        }
        let mut used = st.f2_used_wt;
        for k in 0..self.n_even {
            let wt = (sc ^ st.f2_even[k]).count_ones() as usize;
            used[wt] += 1;
        }
        let rem_cap = max_rem_riesz(
            self.ell + 1,
            r,
            a,
            &shared.profile,
            &used,
            &shared.binom_a,
            &shared.f_int,
        );
        st.f2_cur_riesz + delta + rem_cap > shared.riesz_rhs
    }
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
    check_rem: bool,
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
    if !check_rem {
        return true;
    }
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

/// Precomputed exact prefix span of `H_{r-1} = st.rows[0..r-1]`, enabling O(3^{r-1})
/// division-free incremental leaf verification (`~10x` faster than `check_ternary_span_fast`).
struct PrefixSpanCache {
    r_prev: usize,
    a: usize,
    d_plus_1: usize,
    d_prev: i64,
    piv_cols: [usize; MAX_R],
    np_cols: [usize; MAX_A],
    m_prev: [[i64; MAX_A]; MAX_R],
    riesz_prefix: i64,
    max_abs_a: i64,
    n_xp: usize,
    xp_a: Vec<i64>,
    xp_wt: Vec<u8>,
    prefix_tern: Vec<BitRow>,
}

impl PrefixSpanCache {
    fn new() -> Self {
        PrefixSpanCache {
            r_prev: 0,
            a: 0,
            d_plus_1: 0,
            d_prev: 0,
            piv_cols: [0; MAX_R],
            np_cols: [0; MAX_A],
            m_prev: [[0; MAX_A]; MAX_R],
            riesz_prefix: 0,
            max_abs_a: 0,
            n_xp: 0,
            xp_a: Vec::with_capacity(1096 * 12),
            xp_wt: Vec::with_capacity(1096),
            prefix_tern: Vec::with_capacity(128),
        }
    }

    /// Build exact prefix cache for `rows[0..r_prev]` and validate full rank, no `wt <= 2`,
    /// and greediness at all levels `0..r_prev`. Returns `false` iff the prefix is invalid.
    fn build(
        &mut self,
        rows: &[[i8; MAX_A]; MAX_R],
        profile: &[usize],
        r_prev: usize,
        a: usize,
        f_int: &[i64; MAX_A + 1],
    ) -> bool {
        // 1. Bareiss Gaussian elimination on rows[0..r_prev] to find r_prev pivot columns
        let mut ge = [[0i64; MAX_A]; MAX_R];
        for i in 0..r_prev {
            for c in 0..a {
                ge[i][c] = rows[i][c] as i64;
            }
        }
        let mut piv_cols = [0usize; MAX_R];
        let mut is_piv = [false; MAX_A];
        let mut npiv = 0usize;
        let mut row_idx = 0usize;
        let mut ge_prev = 1i64;
        for col in 0..a {
            if row_idx == r_prev {
                break;
            }
            let mut piv = None;
            for rr in row_idx..r_prev {
                if ge[rr][col] != 0 {
                    piv = Some(rr);
                    break;
                }
            }
            let Some(p) = piv else { continue };
            ge.swap(row_idx, p);
            piv_cols[npiv] = col;
            is_piv[col] = true;
            npiv += 1;
            let pv = ge[row_idx][col];
            if ge_prev == 1 {
                for rr in (row_idx + 1)..r_prev {
                    let f = ge[rr][col];
                    if f != 0 {
                        for c in (col + 1)..a {
                            ge[rr][c] = ge[rr][c] * pv - f * ge[row_idx][c];
                        }
                    }
                }
            } else {
                for rr in (row_idx + 1)..r_prev {
                    let f = ge[rr][col];
                    for c in (col + 1)..a {
                        ge[rr][c] = (ge[rr][c] * pv - f * ge[row_idx][c]) / ge_prev;
                    }
                }
            }
            ge_prev = pv;
            row_idx += 1;
        }
        if npiv < r_prev {
            return false;
        }

        let mut np_cols = [0usize; MAX_A];
        let mut d_plus_1 = 0usize;
        for c in 0..a {
            if !is_piv[c] {
                np_cols[d_plus_1] = c;
                d_plus_1 += 1;
            }
        }

        // 2. Bareiss fraction-free Gauss-Jordan on [H_P | I]
        let mut hi = [[0i64; MAX_R]; MAX_R];
        let mut inv = [[0i64; MAX_R]; MAX_R];
        for i in 0..r_prev {
            for j in 0..r_prev {
                hi[i][j] = rows[i][piv_cols[j]] as i64;
            }
            inv[i][i] = 1;
        }
        let mut prev = 1i64;
        for k in 0..r_prev {
            if hi[k][k] == 0 {
                let mut swap_r = None;
                for rr in (k + 1)..r_prev {
                    if hi[rr][k] != 0 {
                        swap_r = Some(rr);
                        break;
                    }
                }
                let Some(rr) = swap_r else { return false };
                hi.swap(k, rr);
                inv.swap(k, rr);
            }
            let piv = hi[k][k];
            if prev == 1 {
                for i in 0..r_prev {
                    if i == k {
                        continue;
                    }
                    let mik = hi[i][k];
                    if mik == 0 {
                        if piv != 1 {
                            for j in (k + 1)..r_prev {
                                hi[i][j] *= piv;
                            }
                            for j in 0..r_prev {
                                inv[i][j] *= piv;
                            }
                        }
                    } else {
                        for j in (k + 1)..r_prev {
                            hi[i][j] = hi[i][j] * piv - mik * hi[k][j];
                        }
                        for j in 0..r_prev {
                            inv[i][j] = inv[i][j] * piv - mik * inv[k][j];
                        }
                    }
                }
            } else {
                for i in 0..r_prev {
                    if i == k {
                        continue;
                    }
                    let mik = hi[i][k];
                    for j in (k + 1)..r_prev {
                        hi[i][j] = (hi[i][j] * piv - mik * hi[k][j]) / prev;
                    }
                    for j in 0..r_prev {
                        inv[i][j] = (inv[i][j] * piv - mik * inv[k][j]) / prev;
                    }
                }
            }
            prev = piv;
        }
        if prev == 0 {
            return false;
        }
        let d_prev = prev.abs();
        if prev < 0 {
            for i in 0..r_prev {
                for j in 0..r_prev {
                    inv[i][j] = -inv[i][j];
                }
            }
        }

        // 3. M_prev[i][j] = sum_k inv[i][k] * rows[k][np_cols[j]]
        let mut m_prev = [[0i64; MAX_A]; MAX_R];
        for i in 0..r_prev {
            for j in 0..d_plus_1 {
                let col = np_cols[j];
                let mut s = 0i64;
                for k in 0..r_prev {
                    s += inv[i][k] * (rows[k][col] as i64);
                }
                m_prev[i][j] = s;
            }
        }

        self.r_prev = r_prev;
        self.a = a;
        self.d_plus_1 = d_plus_1;
        self.d_prev = d_prev;
        self.piv_cols = piv_cols;
        self.np_cols = np_cols;
        self.m_prev = m_prev;
        self.riesz_prefix = 0;
        self.max_abs_a = d_prev;
        self.xp_a.clear();
        self.xp_wt.clear();
        self.prefix_tern.clear();

        // 4. Enumerate all (3^{r_prev} - 1)/2 nonzero x_P (first nonzero = +1)
        let mut xi = [0i8; MAX_R];
        let mut acc = [0i64; MAX_A];
        #[allow(clippy::too_many_arguments)]
        fn enum_xp(
            pos: usize,
            first_nz: bool,
            wt_p: usize,
            r_prev: usize,
            d_plus_1: usize,
            d_prev: i64,
            piv_cols: &[usize; MAX_R],
            np_cols: &[usize; MAX_A],
            inv: &[[i64; MAX_R]; MAX_R],
            m_prev: &[[i64; MAX_A]; MAX_R],
            profile: &[usize],
            f_int: &[i64; MAX_A + 1],
            xi: &mut [i8; MAX_R],
            acc: &mut [i64; MAX_A],
            xp_a: &mut Vec<i64>,
            xp_wt: &mut Vec<u8>,
            prefix_tern: &mut Vec<BitRow>,
            riesz_prefix: &mut i64,
            max_abs_a: &mut i64,
        ) -> bool {
            if pos == r_prev {
                if !first_nz {
                    return true;
                }
                let mut is_tern = true;
                let mut wt = wt_p;
                for j in 0..d_plus_1 {
                    let v = acc[j];
                    let av = v.abs();
                    if av > *max_abs_a {
                        *max_abs_a = av;
                    }
                    xp_a.push(v);
                    if v == 0 {
                    } else if av == d_prev {
                        wt += 1;
                    } else {
                        is_tern = false;
                    }
                }
                xp_wt.push(wt_p as u8);
                if is_tern {
                    if wt <= 2 {
                        return false;
                    }
                    if (wt & 1) == 1 {
                        let mut max_row = 0usize;
                        for k in (0..r_prev).rev() {
                            let mut c_k = 0i64;
                            for i in 0..r_prev {
                                if xi[i] != 0 {
                                    c_k += (xi[i] as i64) * inv[i][k];
                                }
                            }
                            if c_k != 0 {
                                max_row = k;
                                break;
                            }
                        }
                        if wt < profile[max_row] {
                            return false;
                        }
                        *riesz_prefix += f_int[wt];
                    } else {
                        *riesz_prefix -= f_int[wt];
                    }
                    let mut p_mask = 0u32;
                    let mut n_mask = 0u32;
                    for i in 0..r_prev {
                        if xi[i] > 0 {
                            p_mask |= 1u32 << piv_cols[i];
                        } else if xi[i] < 0 {
                            n_mask |= 1u32 << piv_cols[i];
                        }
                    }
                    for j in 0..d_plus_1 {
                        if acc[j] == d_prev {
                            p_mask |= 1u32 << np_cols[j];
                        } else if acc[j] == -d_prev {
                            n_mask |= 1u32 << np_cols[j];
                        }
                    }
                    prefix_tern.push(BitRow {
                        pos: p_mask,
                        neg: n_mask,
                        wt,
                    });
                }
                return true;
            }
            // v = 0
            xi[pos] = 0;
            if !enum_xp(
                pos + 1,
                first_nz,
                wt_p,
                r_prev,
                d_plus_1,
                d_prev,
                piv_cols,
                np_cols,
                inv,
                m_prev,
                profile,
                f_int,
                xi,
                acc,
                xp_a,
                xp_wt,
                prefix_tern,
                riesz_prefix,
                max_abs_a,
            ) {
                return false;
            }
            // v = +1
            xi[pos] = 1;
            for j in 0..d_plus_1 {
                acc[j] += m_prev[pos][j];
            }
            let ok_pos = enum_xp(
                pos + 1,
                true,
                wt_p + 1,
                r_prev,
                d_plus_1,
                d_prev,
                piv_cols,
                np_cols,
                inv,
                m_prev,
                profile,
                f_int,
                xi,
                acc,
                xp_a,
                xp_wt,
                prefix_tern,
                riesz_prefix,
                max_abs_a,
            );
            if !ok_pos {
                return false;
            }
            if first_nz {
                // v = -1
                xi[pos] = -1;
                for j in 0..d_plus_1 {
                    acc[j] -= 2 * m_prev[pos][j];
                }
                let ok_neg = enum_xp(
                    pos + 1,
                    true,
                    wt_p + 1,
                    r_prev,
                    d_plus_1,
                    d_prev,
                    piv_cols,
                    np_cols,
                    inv,
                    m_prev,
                    profile,
                    f_int,
                    xi,
                    acc,
                    xp_a,
                    xp_wt,
                    prefix_tern,
                    riesz_prefix,
                    max_abs_a,
                );
                for j in 0..d_plus_1 {
                    acc[j] += m_prev[pos][j];
                }
                return ok_neg;
            } else {
                for j in 0..d_plus_1 {
                    acc[j] -= m_prev[pos][j];
                }
            }
            true
        }

        if !enum_xp(
            0,
            false,
            0,
            r_prev,
            d_plus_1,
            d_prev,
            &self.piv_cols,
            &self.np_cols,
            &inv,
            &self.m_prev,
            profile,
            f_int,
            &mut xi,
            &mut acc,
            &mut self.xp_a,
            &mut self.xp_wt,
            &mut self.prefix_tern,
            &mut self.riesz_prefix,
            &mut self.max_abs_a,
        ) {
            return false;
        }
        self.n_xp = self.xp_wt.len();
        true
    }

    /// Exact bit-equivalent replacement for `check_ternary_span_fast(&st.rows, profile, r, a, Some(n))`
    /// given the precomputed `(r-1)`-row prefix cache.
    #[inline]
    fn check_leaf(
        &self,
        br: &BitRow,
        w_last: usize,
        f_int: &[i64; MAX_A + 1],
        riesz_rhs: i64,
        fallback_rows: &[[i8; MAX_A]; MAX_R],
        profile: &[usize],
        n: usize,
    ) -> bool {
        // 1. Ultra-fast filter against EVERY ternary vector in span_Q(H_{r-1})
        for t in &self.prefix_tern {
            if !br.pair_ok_odd_min(t, w_last) {
                return false;
            }
        }

        let r_prev = self.r_prev;
        let d_plus_1 = self.d_plus_1;
        let d_prev = self.d_prev;

        // 2. Compute u[j] = d_prev * h[np_cols[j]] - sum_i h[piv_cols[i]] * M_prev[i][j]
        let mut u = [0i64; MAX_A];
        for j in 0..d_plus_1 {
            let bit = 1u32 << self.np_cols[j];
            u[j] = if (br.pos & bit) != 0 {
                d_prev
            } else if (br.neg & bit) != 0 {
                -d_prev
            } else {
                0
            };
        }
        for i in 0..r_prev {
            let bit = 1u32 << self.piv_cols[i];
            if (br.pos & bit) != 0 {
                for j in 0..d_plus_1 {
                    u[j] -= self.m_prev[i][j];
                }
            } else if (br.neg & bit) != 0 {
                for j in 0..d_plus_1 {
                    u[j] += self.m_prev[i][j];
                }
            }
        }

        // 3. Pick pivot non-pivot column q with smallest nonzero |u[q]| (and track max |u[j]|)
        let mut q = usize::MAX;
        let mut best_abs = i64::MAX;
        let mut max_abs_u = 0i64;
        for j in 0..d_plus_1 {
            let au = u[j].abs();
            if au > max_abs_u {
                max_abs_u = au;
            }
            if au > 0 && au < best_abs {
                best_abs = au;
                q = j;
            }
        }
        if q == usize::MAX {
            return false; // rank < r
        }

        let uq = u[q];
        let uq_abs = best_abs;
        let Some(den) = d_prev.checked_mul(uq_abs) else {
            let mut tmp = *fallback_rows;
            tmp[r_prev] = br.to_row_i8();
            return check_ternary_span_fast(&tmp, profile, r_prev + 1, self.a, Some(n));
        };
        if self.max_abs_a.checked_mul(max_abs_u).map_or(true, |p| p > i64::MAX / 8)
            || den > i64::MAX / 8
        {
            let mut tmp = *fallback_rows;
            tmp[r_prev] = br.to_row_i8();
            return check_ternary_span_fast(&tmp, profile, r_prev + 1, self.a, Some(n));
        }

        let mut other_j = [0usize; MAX_A];
        let mut d = 0usize;
        for j in 0..d_plus_1 {
            if j != q {
                other_j[d] = j;
                d += 1;
            }
        }

        let mut riesz_lhs = self.riesz_prefix;

        // 4. Check (x_P = 0, x_q = +1): t = d_prev != 0
        {
            let mut ok = true;
            let mut wt = 1usize;
            for oi in 0..d {
                let uj = u[other_j[oi]];
                if uj == 0 {
                } else if uj == uq_abs || uj == -uq_abs {
                    wt += 1;
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                if wt <= 2 || ((wt & 1) == 1 && wt < w_last) {
                    return false;
                }
                if (wt & 1) == 1 {
                    riesz_lhs += f_int[wt];
                } else {
                    riesz_lhs -= f_int[wt];
                }
            }
        }

        // 5. Enumerate all precomputed x_P != 0 with x_q in {-1, 0, +1}
        let xp_a = self.xp_a.as_slice();
        let xp_wt = self.xp_wt.as_slice();
        let n_xp = self.n_xp;

        if d == 0 {
            // a == r: every (x_P, x_q) with t != 0 is ternary!
            for idx in 0..n_xp {
                let aq = xp_a[idx * d_plus_1 + q];
                let wtp = xp_wt[idx] as usize;
                // xq = 0
                if aq != 0 {
                    if wtp <= 2 || ((wtp & 1) == 1 && wtp < w_last) {
                        return false;
                    }
                    riesz_lhs += if (wtp & 1) == 1 { f_int[wtp] } else { -f_int[wtp] };
                }
                // xq = +1
                if d_prev != aq {
                    let wt = wtp + 1;
                    if wt <= 2 || ((wt & 1) == 1 && wt < w_last) {
                        return false;
                    }
                    riesz_lhs += if (wt & 1) == 1 { f_int[wt] } else { -f_int[wt] };
                }
                // xq = -1
                if -d_prev != aq {
                    let wt = wtp + 1;
                    if wt <= 2 || ((wt & 1) == 1 && wt < w_last) {
                        return false;
                    }
                    riesz_lhs += if (wt & 1) == 1 { f_int[wt] } else { -f_int[wt] };
                }
            }
            return riesz_lhs > riesz_rhs;
        }

        let j0 = other_j[0];
        let uj0 = u[j0];
        let step0 = d_prev * uj0;
        let limit0 = den + step0.abs();

        for idx in 0..n_xp {
            let off = idx * d_plus_1;
            let aq = xp_a[off + q];
            let base0 = xp_a[off + j0] * uq - aq * uj0;
            if base0.abs() > limit0 {
                continue;
            }
            let wtp = xp_wt[idx] as usize;

            // xq = 0: t = -aq
            if aq != 0 {
                let a0 = base0.abs();
                if a0 == 0 || a0 == den {
                    let mut wt = wtp + usize::from(a0 != 0);
                    let mut ok = true;
                    let t = -aq;
                    for oi in 1..d {
                        let jj = other_j[oi];
                        let av = (xp_a[off + jj] * uq + t * u[jj]).abs();
                        if av == 0 {
                        } else if av == den {
                            wt += 1;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        if wt <= 2 || ((wt & 1) == 1 && wt < w_last) {
                            return false;
                        }
                        riesz_lhs += if (wt & 1) == 1 { f_int[wt] } else { -f_int[wt] };
                    }
                }
            }

            // xq = +1: t = d_prev - aq
            let t_pos = d_prev - aq;
            if t_pos != 0 {
                let a0 = (base0 + step0).abs();
                if a0 == 0 || a0 == den {
                    let mut wt = wtp + 1 + usize::from(a0 != 0);
                    let mut ok = true;
                    for oi in 1..d {
                        let jj = other_j[oi];
                        let av = (xp_a[off + jj] * uq + t_pos * u[jj]).abs();
                        if av == 0 {
                        } else if av == den {
                            wt += 1;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        if wt <= 2 || ((wt & 1) == 1 && wt < w_last) {
                            return false;
                        }
                        riesz_lhs += if (wt & 1) == 1 { f_int[wt] } else { -f_int[wt] };
                    }
                }
            }

            // xq = -1: t = -d_prev - aq
            let t_neg = -d_prev - aq;
            if t_neg != 0 {
                let a0 = (base0 - step0).abs();
                if a0 == 0 || a0 == den {
                    let mut wt = wtp + 1 + usize::from(a0 != 0);
                    let mut ok = true;
                    for oi in 1..d {
                        let jj = other_j[oi];
                        let av = (xp_a[off + jj] * uq + t_neg * u[jj]).abs();
                        if av == 0 {
                        } else if av == den {
                            wt += 1;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        if wt <= 2 || ((wt & 1) == 1 && wt < w_last) {
                            return false;
                        }
                        riesz_lhs += if (wt & 1) == 1 { f_int[wt] } else { -f_int[wt] };
                    }
                }
            }
        }

        riesz_lhs > riesz_rhs
    }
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
    run_ends: Vec<usize>,
    run_tail_prods: Vec<f64>,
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
    next_pools: [Vec<AvailCand>; MAX_R],
    suf_bufs: [Vec<(f64, f64)>; MAX_R],
    leaf_buf: Vec<AvailCand>,
    m2_pools: Vec<Vec<AvailCand>>,
    m1_pools: Vec<Vec<AvailCand>>,
    avail_m2: Vec<AvailCand>,
    avail_m1: Vec<AvailCand>,
    prefix_cache: PrefixSpanCache,
}

impl ThreadScratch {
    fn new() -> Self {
        ThreadScratch {
            avail_bufs: std::array::from_fn(|_| Vec::with_capacity(512)),
            next_pools: std::array::from_fn(|_| Vec::with_capacity(512)),
            suf_bufs: std::array::from_fn(|_| Vec::with_capacity(512)),
            leaf_buf: Vec::with_capacity(256),
            m2_pools: (0..=MAX_A).map(|_| Vec::with_capacity(256)).collect(),
            m1_pools: (0..=MAX_A).map(|_| Vec::with_capacity(256)).collect(),
            avail_m2: Vec::with_capacity(256),
            avail_m1: Vec::with_capacity(256),
            prefix_cache: PrefixSpanCache::new(),
        }
    }
}

/// Final exact verification and orbit registration for a leaf that passed incremental screening.
#[inline]
fn admit_leaf_exact(
    cfg: &EnumConfig,
    shared: &ProfileShared,
    st: &DfsState,
    det_est: f64,
    admitted_cnt: &mut u64,
    found: &mut HashMap<Vec<Vec<i128>>, AdmittedLattice>,
) {
    let r = cfg.r;
    let a = cfg.a;
    if det_est < (cfg.g_min as f64) + 1.0 {
        let det_exact = gram_det_fast(&st.rows, r, a);
        if det_exact < cfg.g_min as i128 {
            return;
        }
    }
    let rows_vec: Vec<Vec<i8>> = (0..r).map(|i| st.rows[i][0..a].to_vec()).collect();
    let Some(tc) = check_ternary_span(&rows_vec, &shared.profile, a, Some(cfg.n)) else {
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
            profile: shared.profile.clone(),
            odd_vecs: tc.odd_vecs,
            even_vecs: tc.even_vecs,
            orbit_sig: sig,
        }
    });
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
    admit_leaf_exact(cfg, shared, st, det_est, admitted_cnt, found);
}

/// Forward-checked equal-weight run search when `st.u_curr == a` and
/// `profile[ell] == profile[ell + 1] == ... == profile[run_end - 1]` (`run_end <= r`).
/// When `run_end == r`, this handles the full equal-weight suffix with a fused `rem == 2`
/// incremental-leaf fast path; when `run_end < r`, it hands off to `search_rec(run_end)`
/// while maintaining dynamic Hadamard bounds scaled by `tail_prod`.
#[allow(clippy::too_many_arguments)]
fn search_run_tail(
    ell: usize,
    run_end: usize,
    tail_prod: f64,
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
    let rem = run_end - ell;
    let m = scratch.avail_bufs[ell].len();
    if m < rem {
        return;
    }

    let g_min_f = (cfg.g_min as f64) - 0.5;
    let eff_g_min = g_min_f / tail_prod;
    let w = shared.profile[ell];

    // Special fused fast path for the final 2 rows of a terminal equal-weight suffix (run_end == r, rem == 2).
    if run_end == r && rem == 2 {
        let slice_lex = cfg.use_g_rowsym && ell >= 2;
        let max_i = if slice_lex { m - 1 } else { m };
        let old_det = st.det_f64;
        let old_blocks = st.blocks;
        let old_n_blocks = st.n_blocks;
        let old_f2_exact = st.f2_exact;
        let old_f2_used = st.f2_used_wt;
        let old_f2_riesz = st.f2_cur_riesz;
        let use_cache = r <= MAX_PREFIX_CACHE_R;
        let d_sorted = slice_lex && old_n_blocks == 0;

        let global_max_d = if d_sorted {
            scratch.avail_bufs[ell].sort_unstable_by(cmp_avail_drem_desc);
            0.0
        } else if slice_lex {
            let suf = &mut scratch.suf_bufs[ell];
            suf.resize(m, (0.0, 1.0));
            let avail = scratch.avail_bufs[ell].as_slice();
            let mut best = 0.0f64;
            for i in (0..m).rev() {
                suf[i] = (best, 1.0);
                let v = avail[i].d_rem + D_EPS;
                if v > best {
                    best = v;
                }
            }
            0.0
        } else {
            let avail = scratch.avail_bufs[ell].as_slice();
            let mut best1 = 0.0f64;
            let mut best2 = 0.0f64;
            for item in avail {
                let v = item.d_rem + D_EPS;
                if v > best1 {
                    best2 = best1;
                    best1 = v;
                } else if v > best2 {
                    best2 = v;
                }
            }
            if old_det * best1 * best2 < g_min_f {
                return;
            }
            best1
        };

        let mut new_blocks = [0u32; 12];
        for i in 0..max_i {
            let item = scratch.avail_bufs[ell][i];
            let sp_max = if d_sorted {
                scratch.avail_bufs[ell][i + 1].d_rem + D_EPS
            } else if slice_lex {
                scratch.suf_bufs[ell][i].0
            } else {
                global_max_d
            };
            if old_det * (item.d_rem + D_EPS) * sp_max < g_min_f {
                if d_sorted {
                    break;
                }
                continue;
            }
            let item_br = item.br(w);
            if cfg.use_b0_sym && ell >= 2 && old_n_blocks > 0 {
                let mut ok = true;
                for b in 0..old_n_blocks {
                    if !item_br.sorted_desc_on_mask(old_blocks[b]) {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    continue;
                }
            }

            let d_new = push_orth_bitrow(item_br, a, ell, &mut st.q_rows);
            if d_new <= D_EPS {
                continue;
            }
            let det_new = old_det * d_new;
            if det_new * sp_max < g_min_f {
                continue;
            }

            let next_d_thresh = (g_min_f / det_new).max(D_EPS);
            let new_nb = if cfg.use_b0_sym && old_n_blocks > 0 {
                refine_blocks(&old_blocks, old_n_blocks, &item_br, a, 0, &mut new_blocks)
            } else {
                0
            };
            let check_new_blocks = cfg.use_b0_sym && new_nb > 0;
            let q_ell = &st.q_rows[ell];
            let qlut = QDotLut::build(q_ell, a);

            // Cheap pre-filter into scratch.leaf_buf BEFORE f2_push or PrefixSpanCache::build!
            let avail = scratch.avail_bufs[ell].as_slice();
            let leaf_buf = &mut scratch.leaf_buf;
            leaf_buf.clear();

            if d_sorted {
                for c in &avail[(i + 1)..] {
                    if c.d_rem + D_EPS < next_d_thresh {
                        break;
                    }
                    let cbr = c.br(w);
                    if !cbr.pair_ok(&item_br) {
                        continue;
                    }
                    let proj = qlut.dot(c.pos, c.neg, q_ell);
                    let d_rem_new = (c.d_rem - proj * proj).max(0.0);
                    if d_rem_new + D_EPS < next_d_thresh {
                        continue;
                    }
                    leaf_buf.push(AvailCand {
                        d_rem: d_rem_new,
                        pos: c.pos,
                        neg: c.neg,
                    });
                }
            } else if slice_lex {
                'scan_lex: for c in &avail[(i + 1)..] {
                    if c.d_rem + D_EPS < next_d_thresh {
                        continue;
                    }
                    let cbr = c.br(w);
                    if !cbr.pair_ok(&item_br) {
                        continue;
                    }
                    if check_new_blocks {
                        for b in 0..new_nb {
                            if !cbr.sorted_desc_on_mask(new_blocks[b]) {
                                continue 'scan_lex;
                            }
                        }
                    }
                    let proj = qlut.dot(c.pos, c.neg, q_ell);
                    let d_rem_new = (c.d_rem - proj * proj).max(0.0);
                    if d_rem_new + D_EPS < next_d_thresh {
                        continue;
                    }
                    leaf_buf.push(AvailCand {
                        d_rem: d_rem_new,
                        pos: c.pos,
                        neg: c.neg,
                    });
                }
            } else {
                'scan_all: for (j, c) in avail.iter().enumerate() {
                    if j == i || c.d_rem + D_EPS < next_d_thresh {
                        continue;
                    }
                    let cbr = c.br(w);
                    if !cbr.pair_ok(&item_br) {
                        continue;
                    }
                    if check_new_blocks {
                        for b in 0..new_nb {
                            if !cbr.sorted_desc_on_mask(new_blocks[b]) {
                                continue 'scan_all;
                            }
                        }
                    }
                    let proj = qlut.dot(c.pos, c.neg, q_ell);
                    let d_rem_new = (c.d_rem - proj * proj).max(0.0);
                    if d_rem_new + D_EPS < next_d_thresh {
                        continue;
                    }
                    leaf_buf.push(AvailCand {
                        d_rem: d_rem_new,
                        pos: c.pos,
                        neg: c.neg,
                    });
                }
            }

            if leaf_buf.is_empty() {
                continue;
            }

            // Update F2 state (rem == 0 after leaf, so no rem_cap needed) and filter leaf_buf
            if !f2_push_and_check(
                item_br.pos | item_br.neg,
                ell,
                w,
                st,
                shared,
                r,
                a,
                false,
            ) {
                st.f2_exact = old_f2_exact;
                st.f2_used_wt = old_f2_used;
                st.f2_cur_riesz = old_f2_riesz;
                continue;
            }

            let f2_ctx = F2FastCtx::build(ell + 1, w, st, shared, r, a);
            if f2_ctx.active {
                leaf_buf.retain(|c| f2_ctx.ok(c.pos | c.neg, st, shared, r, a));
                if leaf_buf.is_empty() {
                    st.f2_exact = old_f2_exact;
                    st.f2_used_wt = old_f2_used;
                    st.f2_cur_riesz = old_f2_riesz;
                    continue;
                }
            }

            st.rows[ell] = item_br.to_row_i8();
            st.brows[ell] = item_br;
            st.k_news[ell] = 0;
            st.det_f64 = det_new;

            if use_cache {
                // PrefixSpanCache simultaneously validates H_{r-1} AND builds incremental leaf checker
                if scratch
                    .prefix_cache
                    .build(&st.rows, &shared.profile, r - 1, a, &shared.f_int)
                {
                    let n_leaves = scratch.leaf_buf.len();
                    for li in 0..n_leaves {
                        let lc = scratch.leaf_buf[li];
                        let lbr = lc.br(w);
                        *leaves += 1;
                        if scratch.prefix_cache.check_leaf(
                            &lbr,
                            w,
                            &shared.f_int,
                            shared.riesz_rhs,
                            &st.rows,
                            &shared.profile,
                            cfg.n,
                        ) {
                            st.rows[ell + 1] = lbr.to_row_i8();
                            admit_leaf_exact(
                                cfg,
                                shared,
                                st,
                                det_new * lc.d_rem,
                                admitted_cnt,
                                found,
                            );
                        }
                    }
                }
            } else if check_ternary_span_fast(&st.rows, &shared.profile[0..=ell], ell + 1, a, None) {
                let n_leaves = scratch.leaf_buf.len();
                for li in 0..n_leaves {
                    let lc = scratch.leaf_buf[li];
                    st.rows[ell + 1] = lc.br(w).to_row_i8();
                    eval_leaf(
                        cfg,
                        shared,
                        st,
                        det_new * lc.d_rem,
                        leaves,
                        admitted_cnt,
                        found,
                    );
                }
            }

            st.det_f64 = old_det;
            st.f2_exact = old_f2_exact;
            st.f2_used_wt = old_f2_used;
            st.f2_cur_riesz = old_f2_riesz;
        }
        return;
    }

    // Fast path for the final row of a non-terminal run (rem == 1, run_end < r)
    if rem == 1 {
        let check_blocks = cfg.use_b0_sym && ell >= 2 && st.n_blocks > 0;
        let old_det = st.det_f64;
        let old_blocks = st.blocks;
        let old_n_blocks = st.n_blocks;
        let old_f2_exact = st.f2_exact;
        let old_f2_used = st.f2_used_wt;
        let old_f2_riesz = st.f2_cur_riesz;
        let f2_ctx = F2FastCtx::build(ell, w, st, shared, r, a);

        for i in 0..m {
            let item = scratch.avail_bufs[ell][i];
            if old_det * (item.d_rem + D_EPS) < eff_g_min {
                continue;
            }
            let item_br = item.br(w);
            if check_blocks {
                let mut ok = true;
                for b in 0..old_n_blocks {
                    if !item_br.sorted_desc_on_mask(old_blocks[b]) {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    continue;
                }
            }
            if f2_ctx.active && !f2_ctx.ok(item_br.pos | item_br.neg, st, shared, r, a) {
                continue;
            }
            let d_new = push_orth_bitrow(item_br, a, ell, &mut st.q_rows);
            if d_new <= D_EPS {
                continue;
            }
            let det_new = old_det * d_new;
            if det_new < eff_g_min {
                continue;
            }
            if !f2_push_and_check(
                item_br.pos | item_br.neg,
                ell,
                w,
                st,
                shared,
                r,
                a,
                true,
            ) {
                st.f2_exact = old_f2_exact;
                st.f2_used_wt = old_f2_used;
                st.f2_cur_riesz = old_f2_riesz;
                continue;
            }
            st.rows[ell] = item_br.to_row_i8();
            st.brows[ell] = item_br;
            st.k_news[ell] = 0;
            st.det_f64 = det_new;
            if cfg.use_b0_sym && old_n_blocks > 0 {
                st.n_blocks = refine_blocks(&old_blocks, old_n_blocks, &item_br, a, 0, &mut st.blocks);
            }
            if check_ternary_span_fast(&st.rows, &shared.profile[0..=ell], ell + 1, a, None) {
                search_rec(
                    ell + 1,
                    cfg,
                    shared,
                    st,
                    scratch,
                    leaves,
                    admitted_cnt,
                    found,
                );
            }
            st.det_f64 = old_det;
            st.blocks = old_blocks;
            st.n_blocks = old_n_blocks;
            st.f2_exact = old_f2_exact;
            st.f2_used_wt = old_f2_used;
            st.f2_cur_riesz = old_f2_riesz;
        }
        return;
    }

    // General recursive case: rem >= 3 (if run_end == r) or rem >= 2 (if run_end < r)
    let need = rem - 1;
    let slice_lex = cfg.use_g_rowsym && ell >= 2;
    let old_det = st.det_f64;
    let old_blocks = st.blocks;
    let old_n_blocks = st.n_blocks;
    let d_sorted = slice_lex && old_n_blocks == 0;

    let (global_p_need, global_p_m1) = if d_sorted {
        scratch.avail_bufs[ell].sort_unstable_by(cmp_avail_drem_desc);
        (0.0, 1.0)
    } else if slice_lex {
        let suf = &mut scratch.suf_bufs[ell];
        suf.resize(m, (0.0, 1.0));
        let avail = scratch.avail_bufs[ell].as_slice();
        let mut top = [0.0f64; MAX_R];
        for i in (0..m).rev() {
            let mut p_m1 = 1.0f64;
            for t in 0..(need - 1) {
                p_m1 *= top[t];
            }
            let p_need = p_m1 * top[need - 1];
            suf[i] = (p_need, p_m1);
            insert_top_k(&mut top, need, avail[i].d_rem + D_EPS);
        }
        (0.0, 1.0)
    } else {
        let avail = scratch.avail_bufs[ell].as_slice();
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
        if st.det_f64 * p_rem < eff_g_min {
            return;
        }
        (p_need, p_m1)
    };

    let max_i = if slice_lex { m - need } else { m };
    let do_prefix = ell >= 1 && ell < r - 1;
    let old_f2_exact = st.f2_exact;
    let old_f2_used = st.f2_used_wt;
    let old_f2_riesz = st.f2_cur_riesz;
    let mut new_pairs = [BitRow::default(); MAX_PAIRS];

    for i in 0..max_i {
        let item = scratch.avail_bufs[ell][i];
        let (sp_need, sp_need_m1) = if d_sorted {
            let avail = scratch.avail_bufs[ell].as_slice();
            let mut p_m1 = 1.0f64;
            for t in 1..need {
                p_m1 *= avail[i + t].d_rem + D_EPS;
            }
            let p_need = p_m1 * (avail[i + need].d_rem + D_EPS);
            (p_need, p_m1)
        } else if slice_lex {
            scratch.suf_bufs[ell][i]
        } else {
            (global_p_need, global_p_m1)
        };
        if old_det * (item.d_rem + D_EPS) * sp_need < eff_g_min {
            if d_sorted {
                break;
            }
            continue;
        }
        let item_br = item.br(w);
        if cfg.use_b0_sym && ell >= 2 && old_n_blocks > 0 {
            let mut ok = true;
            for b in 0..old_n_blocks {
                if !item_br.sorted_desc_on_mask(old_blocks[b]) {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
        }

        let d_new = push_orth_bitrow(item_br, a, ell, &mut st.q_rows);
        if d_new <= D_EPS {
            continue;
        }
        let det_new = old_det * d_new;
        if det_new * sp_need < eff_g_min {
            continue;
        }

        if !f2_push_and_check(
            item_br.pos | item_br.neg,
            ell,
            w,
            st,
            shared,
            r,
            a,
            true,
        ) {
            st.f2_exact = old_f2_exact;
            st.f2_used_wt = old_f2_used;
            st.f2_cur_riesz = old_f2_riesz;
            continue;
        }

        st.rows[ell] = item_br.to_row_i8();
        st.brows[ell] = item_br;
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

        let include_3row = need == 1 || rem_cands <= 128;
        let n_np = build_new_pairs_23(&st.brows, ell, &item_br, include_3row, &mut new_pairs);
        let next_d_thresh = (eff_g_min / (det_new * sp_need_m1.max(1e-30))).max(D_EPS);
        let q_ell = &st.q_rows[ell];
        let qlut = QDotLut::build(q_ell, a);
        let f2_ctx = F2FastCtx::build(ell + 1, w, st, shared, r, a);

        let mut next_top = [0.0f64; MAX_R];
        let (left_bufs, right_bufs) = scratch.avail_bufs.split_at_mut(ell + 1);
        let avail = left_bufs[ell].as_slice();
        let next_avail = &mut right_bufs[0];
        next_avail.clear();

        if slice_lex {
            'f_lex: for c in &avail[(i + 1)..] {
                if c.d_rem + D_EPS < next_d_thresh {
                    if d_sorted {
                        break;
                    }
                    continue;
                }
                let cbr = c.br(w);
                if !cbr.pair_ok(&item_br) {
                    continue;
                }
                let proj = qlut.dot(c.pos, c.neg, q_ell);
                let d_rem_new = (c.d_rem - proj * proj).max(0.0);
                if d_rem_new + D_EPS < next_d_thresh {
                    continue;
                }
                for p in 0..n_np {
                    if !cbr.pair_ok_odd_min(&new_pairs[p], w) {
                        continue 'f_lex;
                    }
                }
                if f2_ctx.active && !f2_ctx.ok(c.pos | c.neg, st, shared, r, a) {
                    continue;
                }
                insert_top_k(&mut next_top, need, d_rem_new + D_EPS);
                next_avail.push(AvailCand {
                    d_rem: d_rem_new,
                    pos: c.pos,
                    neg: c.neg,
                });
            }
        } else {
            'f_all: for (j, c) in avail.iter().enumerate() {
                if j == i || c.d_rem + D_EPS < next_d_thresh {
                    continue;
                }
                let cbr = c.br(w);
                if !cbr.pair_ok(&item_br) {
                    continue;
                }
                let proj = qlut.dot(c.pos, c.neg, q_ell);
                let d_rem_new = (c.d_rem - proj * proj).max(0.0);
                if d_rem_new + D_EPS < next_d_thresh {
                    continue;
                }
                for p in 0..n_np {
                    if !cbr.pair_ok_odd_min(&new_pairs[p], w) {
                        continue 'f_all;
                    }
                }
                if f2_ctx.active && !f2_ctx.ok(c.pos | c.neg, st, shared, r, a) {
                    continue;
                }
                insert_top_k(&mut next_top, need, d_rem_new + D_EPS);
                next_avail.push(AvailCand {
                    d_rem: d_rem_new,
                    pos: c.pos,
                    neg: c.neg,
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
        let mut tight_p_m1 = 1.0f64;
        for t in 0..(need - 1) {
            tight_p_m1 *= next_top[t];
        }
        let next_top_prod = tight_p_m1 * next_top[need - 1];
        if det_new * next_top_prod < eff_g_min {
            st.det_f64 = old_det;
            st.f2_exact = old_f2_exact;
            st.f2_used_wt = old_f2_used;
            st.f2_cur_riesz = old_f2_riesz;
            continue;
        }

        // Exact post-filter tightening: drop candidates below the tighter Hadamard threshold
        // computed from the post-projection `next_top[0..need-1]`.
        if need >= 2 {
            let tight_d_thresh = (eff_g_min / (det_new * tight_p_m1.max(1e-30))).max(D_EPS);
            if tight_d_thresh > next_d_thresh * 1.0001 {
                next_avail.retain(|c| c.d_rem + D_EPS >= tight_d_thresh);
                if next_avail.len() < need {
                    st.det_f64 = old_det;
                    st.f2_exact = old_f2_exact;
                    st.f2_used_wt = old_f2_used;
                    st.f2_cur_riesz = old_f2_riesz;
                    continue;
                }
            }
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
            st.n_blocks = refine_blocks(&old_blocks, old_n_blocks, &item_br, a, 0, &mut st.blocks);
        }

        search_run_tail(
            ell + 1,
            run_end,
            tail_prod,
            cfg,
            shared,
            st,
            scratch,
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
    let f2_ctx = F2FastCtx::build(ell, w, st, shared, r, a);

    // Transition into forward-checked equal-weight run search whenever u == a
    // and at least 2 consecutive rows share weight `w` (`run_end >= ell + 2`).
    let run_end = shared.run_ends[ell];
    if u == a && run_end >= ell + 2 {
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
        let tail_prod = shared.run_tail_prods[ell];
        let eff_g_min = g_min_f / tail_prod;
        let rem = run_end - ell;

        let mut qluts: [Option<QDotLut>; MAX_R] = std::array::from_fn(|_| None);
        for i in 0..ell {
            qluts[i] = Some(QDotLut::build(&st.q_rows[i], a));
        }

        let avail0 = &mut scratch.avail_bufs[ell];
        avail0.clear();
        let mut top = [0.0f64; MAX_R];
        'init_avail: for cand in &cands[start_idx..] {
            let br = cand.br;
            for j in 0..ell {
                if !br.pair_ok(&st.brows[j]) {
                    continue 'init_avail;
                }
            }
            let mut d_rem = w as f64;
            for i in 0..ell {
                let p = qluts[i].as_ref().unwrap().dot(br.pos, br.neg, &st.q_rows[i]);
                d_rem -= p * p;
                if d_rem + D_EPS < d_thresh {
                    continue 'init_avail;
                }
            }
            for p in 0..n_p2 {
                if !br.pair_ok_odd_min(&pairs_2[p], w) {
                    continue 'init_avail;
                }
            }
            if f2_ctx.active && !f2_ctx.ok(br.pos | br.neg, st, shared, r, a) {
                continue;
            }
            let d_clamped = d_rem.max(0.0);
            insert_top_k(&mut top, rem, d_clamped + D_EPS);
            avail0.push(AvailCand {
                d_rem: d_clamped,
                pos: br.pos,
                neg: br.neg,
            });
        }
        if avail0.len() < rem {
            return;
        }
        let mut top_m1 = 1.0f64;
        for t in 0..(rem - 1) {
            top_m1 *= top[t];
        }
        let top_prod = top_m1 * top[rem - 1];
        if st.det_f64 * top_prod < eff_g_min {
            return;
        }
        // Tighten avail0 using actual top_{rem-1}
        let tight_d_thresh = (eff_g_min / (st.det_f64 * top_m1.max(1e-30))).max(D_EPS);
        if tight_d_thresh > d_thresh * 1.0001 {
            avail0.retain(|c| c.d_rem + D_EPS >= tight_d_thresh);
            if avail0.len() < rem {
                return;
            }
        }
        search_run_tail(
            ell,
            run_end,
            tail_prod,
            cfg,
            shared,
            st,
            scratch,
            leaves,
            admitted_cnt,
            found,
        );
        return;
    }

    // Fast path for the final row (ell + 1 == r) with lazy PrefixSpanCache!
    if ell + 1 == r {
        let k_new = a - u;
        if k_new > w {
            return;
        }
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
        let check_blocks = cfg.use_b0_sym && ell >= 2 && st.n_blocks > 0;
        let use_cache = r <= MAX_PREFIX_CACHE_R;
        let mut cache_built = false;

        let mut qluts: [Option<QDotLut>; MAX_R] = std::array::from_fn(|_| None);
        for i in 0..ell {
            qluts[i] = Some(QDotLut::build(&st.q_rows[i], a));
        }

        let old_u = st.u_curr;
        st.u_curr = a;
        'leaf_rec: for cand in &cands[start_idx..] {
            let br = cand.br;
            if check_blocks {
                for b in 0..st.n_blocks {
                    if !br.sorted_desc_on_mask(st.blocks[b]) {
                        continue 'leaf_rec;
                    }
                }
            }
            for j in 0..ell {
                if !br.pair_ok(&st.brows[j]) {
                    continue 'leaf_rec;
                }
            }
            let mut d_new = w as f64;
            for i in 0..ell {
                let p = qluts[i].as_ref().unwrap().dot(br.pos, br.neg, &st.q_rows[i]);
                d_new -= p * p;
                if d_new + D_EPS < d_thresh {
                    continue 'leaf_rec;
                }
            }
            for p in 0..n_p2 {
                if !br.pair_ok_odd_min(&pairs_2[p], w) {
                    continue 'leaf_rec;
                }
            }
            if f2_ctx.active && !f2_ctx.ok(br.pos | br.neg, st, shared, r, a) {
                continue;
            }
            if use_cache {
                if !cache_built {
                    cache_built = true;
                    if !scratch
                        .prefix_cache
                        .build(&st.rows, profile, r - 1, a, &shared.f_int)
                    {
                        break;
                    }
                }
                *leaves += 1;
                if scratch.prefix_cache.check_leaf(
                    &br,
                    w,
                    &shared.f_int,
                    shared.riesz_rhs,
                    &st.rows,
                    profile,
                    cfg.n,
                ) {
                    st.rows[ell] = cand.row;
                    admit_leaf_exact(cfg, shared, st, st.det_f64 * d_new, admitted_cnt, found);
                }
            } else {
                st.rows[ell] = cand.row;
                eval_leaf(cfg, shared, st, st.det_f64 * d_new, leaves, admitted_cnt, found);
            }
        }
        st.u_curr = old_u;
        return;
    }

    let rem_max_sum: usize = profile[(ell + 1)..].iter().sum();
    let min_knew = (a - u).saturating_sub(rem_max_sum);
    let max_knew = w.min(a - u);
    let do_prefix_check = ell >= 1 && ell < r - 1;

    let mut qluts: [Option<QDotLut>; MAX_R] = std::array::from_fn(|_| None);
    for i in 0..ell {
        qluts[i] = Some(QDotLut::build(&st.q_rows[i], a));
    }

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

        // When (u + k_new == a && ell + 1 < r) OR (ell + 2 == r), lazily pre-filter the single
        // bucket at `ell + 1` ONCE (on the first surviving h_ell), sorted by d_rem descending!
        if (u + k_new == a && ell + 1 < r) || ell + 2 == r {
            let u_next = u + k_new;
            let next_ell = ell + 1;
            let w_next = profile[next_ell];
            let k_new_next = a - u_next;
            if k_new_next > w_next {
                continue;
            }
            let next_run_end = if u_next == a {
                shared.run_ends[next_ell]
            } else {
                next_ell + 1
            };
            let next_rem = next_run_end - next_ell;
            let next_tail_prod = if u_next == a {
                shared.run_tail_prods[next_ell]
            } else {
                1.0
            };
            let next_cands = shared.cands.get(next_ell, u_next, k_new_next);
            let next_pre_thresh =
                (g_min_f / (st.det_f64 * (w as f64) * shared.rem_prods[next_ell])).max(D_EPS);

            let mut npool_built = false;
            let mut pre_top_m1 = 1.0f64;
            let mut d_thresh_k = d_thresh;
            let mut new_pairs = [BitRow::default(); MAX_PAIRS];
            let use_cache = r <= MAX_PREFIX_CACHE_R;

            'cands_pre: for cand in &cands[start_idx..] {
                let br = cand.br;
                if cfg.use_b0_sym && ell >= 2 && st.n_blocks > 0 {
                    for b in 0..st.n_blocks {
                        if !br.sorted_desc_on_mask(st.blocks[b]) {
                            continue 'cands_pre;
                        }
                    }
                }
                for j in 0..ell {
                    if !br.pair_ok(&st.brows[j]) {
                        continue 'cands_pre;
                    }
                }
                let mut d_new = w as f64;
                for i in 0..ell {
                    let p = qluts[i].as_ref().unwrap().dot(br.pos, br.neg, &st.q_rows[i]);
                    d_new -= p * p;
                    if d_new + D_EPS < d_thresh_k {
                        continue 'cands_pre;
                    }
                }
                for p in 0..n_p2 {
                    if !br.pair_ok_odd_min(&pairs_2[p], w) {
                        continue 'cands_pre;
                    }
                }
                if f2_ctx.active && !f2_ctx.ok(br.pos | br.neg, st, shared, r, a) {
                    continue;
                }

                let d_exact = push_orth_bitrow(br, a, ell, &mut st.q_rows);
                if d_exact + D_EPS < d_thresh_k {
                    continue;
                }

                // Lazily build & sort next_pools[ell] on the first surviving h_ell
                if !npool_built {
                    npool_built = true;
                    let npool = &mut scratch.next_pools[ell];
                    npool.clear();
                    'pre_next: for nc in next_cands {
                        let nbr = nc.br;
                        for j in 0..ell {
                            if !nbr.pair_ok(&st.brows[j]) {
                                continue 'pre_next;
                            }
                        }
                        let mut d_rem = w_next as f64;
                        for i in 0..ell {
                            let p =
                                qluts[i].as_ref().unwrap().dot(nbr.pos, nbr.neg, &st.q_rows[i]);
                            d_rem -= p * p;
                            if d_rem + D_EPS < next_pre_thresh {
                                continue 'pre_next;
                            }
                        }
                        for p in 0..n_p2 {
                            if !nbr.pair_ok_odd_min(&pairs_2[p], w_next) {
                                continue 'pre_next;
                            }
                        }
                        npool.push(AvailCand {
                            d_rem: d_rem.max(0.0),
                            pos: nbr.pos,
                            neg: nbr.neg,
                        });
                    }
                    if npool.len() < next_rem {
                        break 'cands_pre;
                    }
                    npool.sort_unstable_by(cmp_avail_drem_desc);
                    pre_top_m1 = 1.0;
                    for t in 0..(next_rem - 1) {
                        pre_top_m1 *= npool[t].d_rem + D_EPS;
                    }
                    let pre_top_prod = pre_top_m1 * (npool[next_rem - 1].d_rem + D_EPS);
                    let dyn_rem_prod = pre_top_prod * next_tail_prod;
                    d_thresh_k =
                        (g_min_f / (st.det_f64 * dyn_rem_prod.max(1e-30))).max(d_thresh);
                    if d_thresh_k > (w as f64) + D_EPS {
                        break 'cands_pre;
                    }
                    if next_rem >= 2 {
                        let pre_tight = (g_min_f
                            / (st.det_f64 * (w as f64) * pre_top_m1.max(1e-30) * next_tail_prod))
                            .max(D_EPS);
                        if pre_tight > next_pre_thresh * 1.0001 {
                            let cut = npool.partition_point(|c| c.d_rem + D_EPS >= pre_tight);
                            npool.truncate(cut);
                            if npool.len() < next_rem {
                                break 'cands_pre;
                            }
                        }
                    }
                    if d_exact + D_EPS < d_thresh_k {
                        continue 'cands_pre;
                    }
                }

                let det_new = st.det_f64 * d_exact;
                let old_det = st.det_f64;
                let old_blocks = st.blocks;
                let old_n_blocks = st.n_blocks;
                let old_f2_exact = st.f2_exact;
                let old_f2_used = st.f2_used_wt;
                let old_f2_riesz = st.f2_cur_riesz;

                if !f2_push_and_check(br.pos | br.neg, ell, w, st, shared, r, a, true) {
                    st.f2_exact = old_f2_exact;
                    st.f2_used_wt = old_f2_used;
                    st.f2_cur_riesz = old_f2_riesz;
                    continue;
                }

                st.rows[ell] = cand.row;
                st.brows[ell] = br;
                st.k_news[ell] = k_new;
                st.det_f64 = det_new;
                st.u_curr = a;

                if cfg.use_b0_sym {
                    st.n_blocks =
                        refine_blocks(&old_blocks, old_n_blocks, &br, u, k_new, &mut st.blocks);
                }

                // Filter sorted `next_pools[ell]` -> `avail_bufs[next_ell]` with instant break!
                let n_np = build_new_pairs_23(&st.brows, ell, &br, true, &mut new_pairs);
                let q_ell = st.q_rows[ell];
                let qlut_ell = QDotLut::build(&q_ell, a);
                let f2_ctx_next = F2FastCtx::build(next_ell, w_next, st, shared, r, a);
                let next_d_thresh =
                    (g_min_f / (det_new * pre_top_m1.max(1e-30) * next_tail_prod)).max(D_EPS);
                let filter_blocks_leaf = next_ell + 1 == r && cfg.use_b0_sym && st.n_blocks > 0;

                let mut next_top = [0.0f64; MAX_R];
                {
                    let npool = scratch.next_pools[ell].as_slice();
                    let avail_next = &mut scratch.avail_bufs[next_ell];
                    avail_next.clear();
                    'filt_np: for c in npool {
                        if c.d_rem + D_EPS < next_d_thresh {
                            break;
                        }
                        let cbr = c.br(w_next);
                        if !cbr.pair_ok(&br) {
                            continue;
                        }
                        if filter_blocks_leaf {
                            for b in 0..st.n_blocks {
                                if !cbr.sorted_desc_on_mask(st.blocks[b]) {
                                    continue 'filt_np;
                                }
                            }
                        }
                        let proj = qlut_ell.dot(c.pos, c.neg, &q_ell);
                        let d_rem_new = (c.d_rem - proj * proj).max(0.0);
                        if d_rem_new + D_EPS < next_d_thresh {
                            continue;
                        }
                        for p in 0..n_np {
                            if !cbr.pair_ok_odd_min(&new_pairs[p], w_next) {
                                continue 'filt_np;
                            }
                        }
                        if f2_ctx_next.active && !f2_ctx_next.ok(c.pos | c.neg, st, shared, r, a) {
                            continue;
                        }
                        insert_top_k(&mut next_top, next_rem, d_rem_new + D_EPS);
                        avail_next.push(AvailCand {
                            d_rem: d_rem_new,
                            pos: c.pos,
                            neg: c.neg,
                        });
                    }
                }

                let ok_next = if scratch.avail_bufs[next_ell].len() < next_rem {
                    false
                } else {
                    let mut nt_m1 = 1.0f64;
                    for t in 0..(next_rem - 1) {
                        nt_m1 *= next_top[t];
                    }
                    let nt_prod = nt_m1 * next_top[next_rem - 1];
                    if det_new * nt_prod * next_tail_prod < g_min_f {
                        false
                    } else {
                        if next_rem >= 2 {
                            let tight_nt =
                                (g_min_f / (det_new * nt_m1.max(1e-30) * next_tail_prod))
                                    .max(D_EPS);
                            if tight_nt > next_d_thresh * 1.0001 {
                                scratch.avail_bufs[next_ell]
                                    .retain(|c| c.d_rem + D_EPS >= tight_nt);
                            }
                        }
                        scratch.avail_bufs[next_ell].len() >= next_rem
                    }
                };

                if ok_next {
                    if next_ell + 1 == r {
                        if use_cache {
                            if scratch
                                .prefix_cache
                                .build(&st.rows, profile, r - 1, a, &shared.f_int)
                            {
                                let n_leaves = scratch.avail_bufs[next_ell].len();
                                for li in 0..n_leaves {
                                    let lc = scratch.avail_bufs[next_ell][li];
                                    let lbr = lc.br(w_next);
                                    *leaves += 1;
                                    if scratch.prefix_cache.check_leaf(
                                        &lbr,
                                        w_next,
                                        &shared.f_int,
                                        shared.riesz_rhs,
                                        &st.rows,
                                        profile,
                                        cfg.n,
                                    ) {
                                        st.rows[next_ell] = lbr.to_row_i8();
                                        admit_leaf_exact(
                                            cfg,
                                            shared,
                                            st,
                                            det_new * lc.d_rem,
                                            admitted_cnt,
                                            found,
                                        );
                                    }
                                }
                            }
                        } else if !do_prefix_check
                            || check_ternary_span_fast(&st.rows, &profile[0..=ell], ell + 1, a, None)
                        {
                            let n_leaves = scratch.avail_bufs[next_ell].len();
                            for li in 0..n_leaves {
                                let lc = scratch.avail_bufs[next_ell][li];
                                st.rows[next_ell] = lc.br(w_next).to_row_i8();
                                eval_leaf(
                                    cfg,
                                    shared,
                                    st,
                                    det_new * lc.d_rem,
                                    leaves,
                                    admitted_cnt,
                                    found,
                                );
                            }
                        }
                    } else {
                        let prefix_valid = if do_prefix_check {
                            check_ternary_span_fast(&st.rows, &profile[0..=ell], ell + 1, a, None)
                        } else {
                            true
                        };
                        if prefix_valid {
                            // Restore descending-lex order only in the rare case blocks are non-empty
                            if cfg.use_g_rowsym && next_rem >= 2 && next_ell >= 2 && st.n_blocks > 0 {
                                scratch.avail_bufs[next_ell].sort_unstable_by(cmp_avail_lex_desc);
                            }
                            search_run_tail(
                                next_ell,
                                next_run_end,
                                next_tail_prod,
                                cfg,
                                shared,
                                st,
                                scratch,
                                leaves,
                                admitted_cnt,
                                found,
                            );
                        }
                    }
                }

                st.u_curr = u;
                st.det_f64 = old_det;
                st.blocks = old_blocks;
                st.n_blocks = old_n_blocks;
                st.f2_exact = old_f2_exact;
                st.f2_used_wt = old_f2_used;
                st.f2_cur_riesz = old_f2_riesz;
            }
            continue;
        }

        // When ell + 3 == r and u + k_new < a, lazily pre-filter BOTH ell+1 and ell+2 buckets
        // ONCE against h_0..h_{ell-1} (sorted by d_rem descending) for instant early-break!
        if ell + 3 == r && u + k_new < a {
            let u_next = u + k_new;
            let ell_m2 = ell + 1;
            let ell_m1 = ell + 2;
            let w_m2 = profile[ell_m2];
            let w_m1 = profile[ell_m1];
            let min_k2 = (a - u_next).saturating_sub(w_m1);
            let max_k2 = w_m2.min(a - u_next);
            if min_k2 > max_k2 {
                continue;
            }

            let mut pools_built = false;
            let mut d_thresh_k = d_thresh;
            let mut new_pairs = [BitRow::default(); MAX_PAIRS];
            let use_cache = r <= MAX_PREFIX_CACHE_R;

            'cands_m3: for cand in &cands[start_idx..] {
                let br = cand.br;
                if cfg.use_b0_sym && ell >= 2 && st.n_blocks > 0 {
                    for b in 0..st.n_blocks {
                        if !br.sorted_desc_on_mask(st.blocks[b]) {
                            continue 'cands_m3;
                        }
                    }
                }
                for j in 0..ell {
                    if !br.pair_ok(&st.brows[j]) {
                        continue 'cands_m3;
                    }
                }
                let mut d_new = w as f64;
                for i in 0..ell {
                    let p = qluts[i].as_ref().unwrap().dot(br.pos, br.neg, &st.q_rows[i]);
                    d_new -= p * p;
                    if d_new + D_EPS < d_thresh_k {
                        continue 'cands_m3;
                    }
                }
                for p in 0..n_p2 {
                    if !br.pair_ok_odd_min(&pairs_2[p], w) {
                        continue 'cands_m3;
                    }
                }
                if f2_ctx.active && !f2_ctx.ok(br.pos | br.neg, st, shared, r, a) {
                    continue;
                }

                let d_exact = push_orth_bitrow(br, a, ell, &mut st.q_rows);
                if d_exact + D_EPS < d_thresh_k {
                    continue;
                }

                if !pools_built {
                    pools_built = true;
                    let pre_thresh_m2 =
                        (g_min_f / (st.det_f64 * (w as f64) * (w_m1 as f64))).max(D_EPS);
                    let pre_thresh_m1 =
                        (g_min_f / (st.det_f64 * (w as f64) * (w_m2 as f64))).max(D_EPS);
                    let mut best_prod_2 = 0.0f64;
                    for k2 in min_k2..=max_k2 {
                        let k3 = a - u_next - k2;
                        let p2 = &mut scratch.m2_pools[k2];
                        p2.clear();
                        'pre_m2: for nc in shared.cands.get(ell_m2, u_next, k2) {
                            let nbr = nc.br;
                            for j in 0..ell {
                                if !nbr.pair_ok(&st.brows[j]) {
                                    continue 'pre_m2;
                                }
                            }
                            let mut d_rem = w_m2 as f64;
                            for i in 0..ell {
                                let p =
                                    qluts[i].as_ref().unwrap().dot(nbr.pos, nbr.neg, &st.q_rows[i]);
                                d_rem -= p * p;
                                if d_rem + D_EPS < pre_thresh_m2 {
                                    continue 'pre_m2;
                                }
                            }
                            for p in 0..n_p2 {
                                if !nbr.pair_ok_odd_min(&pairs_2[p], w_m2) {
                                    continue 'pre_m2;
                                }
                            }
                            p2.push(AvailCand {
                                d_rem: d_rem.max(0.0),
                                pos: nbr.pos,
                                neg: nbr.neg,
                            });
                        }
                        let p1 = &mut scratch.m1_pools[k2];
                        p1.clear();
                        if p2.is_empty() {
                            continue;
                        }
                        p2.sort_unstable_by(cmp_avail_drem_desc);
                        'pre_m1: for nc in shared.cands.get(ell_m1, u_next + k2, k3) {
                            let nbr = nc.br;
                            for j in 0..ell {
                                if !nbr.pair_ok(&st.brows[j]) {
                                    continue 'pre_m1;
                                }
                            }
                            let mut d_rem = w_m1 as f64;
                            for i in 0..ell {
                                let p =
                                    qluts[i].as_ref().unwrap().dot(nbr.pos, nbr.neg, &st.q_rows[i]);
                                d_rem -= p * p;
                                if d_rem + D_EPS < pre_thresh_m1 {
                                    continue 'pre_m1;
                                }
                            }
                            for p in 0..n_p2 {
                                if !nbr.pair_ok_odd_min(&pairs_2[p], w_m1) {
                                    continue 'pre_m1;
                                }
                            }
                            p1.push(AvailCand {
                                d_rem: d_rem.max(0.0),
                                pos: nbr.pos,
                                neg: nbr.neg,
                            });
                        }
                        if p1.is_empty() {
                            p2.clear();
                            continue;
                        }
                        p1.sort_unstable_by(cmp_avail_drem_desc);
                        let prod = (p2[0].d_rem + D_EPS) * (p1[0].d_rem + D_EPS);
                        if prod > best_prod_2 {
                            best_prod_2 = prod;
                        }
                    }
                    if best_prod_2 <= 0.0 {
                        break 'cands_m3;
                    }
                    d_thresh_k = (g_min_f / (st.det_f64 * best_prod_2)).max(d_thresh);
                    if d_thresh_k > (w as f64) + D_EPS {
                        break 'cands_m3;
                    }
                    if d_exact + D_EPS < d_thresh_k {
                        continue 'cands_m3;
                    }
                }

                let det_new = st.det_f64 * d_exact;
                let old_det = st.det_f64;
                let old_blocks = st.blocks;
                let old_n_blocks = st.n_blocks;
                let old_f2_exact = st.f2_exact;
                let old_f2_used = st.f2_used_wt;
                let old_f2_riesz = st.f2_cur_riesz;

                if !f2_push_and_check(br.pos | br.neg, ell, w, st, shared, r, a, true) {
                    st.f2_exact = old_f2_exact;
                    st.f2_used_wt = old_f2_used;
                    st.f2_cur_riesz = old_f2_riesz;
                    continue;
                }

                st.rows[ell] = cand.row;
                st.brows[ell] = br;
                st.k_news[ell] = k_new;
                st.det_f64 = det_new;
                st.u_curr = u_next;

                if cfg.use_b0_sym {
                    st.n_blocks =
                        refine_blocks(&old_blocks, old_n_blocks, &br, u, k_new, &mut st.blocks);
                }

                let blocks_m2 = st.blocks;
                let nb_m2 = st.n_blocks;
                let check_blocks_m2 = cfg.use_b0_sym && ell_m2 >= 2 && nb_m2 > 0;
                let f2_m2_exact = st.f2_exact;
                let f2_m2_used = st.f2_used_wt;
                let f2_m2_riesz = st.f2_cur_riesz;

                let n_np = build_new_pairs_23(&st.brows, ell, &br, true, &mut new_pairs);
                let q_ell = st.q_rows[ell];
                let qlut_ell = QDotLut::build(&q_ell, a);
                let f2_ctx_m2 = F2FastCtx::build(ell_m2, w_m2, st, shared, r, a);
                let br_avail = AvailCand {
                    d_rem: 0.0,
                    pos: br.pos,
                    neg: br.neg,
                };
                let mut prefix_m3_checked = !do_prefix_check;
                let mut prefix_m3_ok = true;
                let mut blocks_m1 = [0u32; 12];

                for k2 in min_k2..=max_k2 {
                    if !prefix_m3_ok {
                        break;
                    }
                    if scratch.m2_pools[k2].is_empty() || scratch.m1_pools[k2].is_empty() {
                        continue;
                    }
                    let max_m2_pre = scratch.m2_pools[k2][0].d_rem + D_EPS;
                    let max_m1_pre = scratch.m1_pools[k2][0].d_rem + D_EPS;
                    if det_new * max_m2_pre * max_m1_pre < g_min_f {
                        continue;
                    }
                    let thresh_m2 = (g_min_f / (det_new * max_m1_pre)).max(D_EPS);
                    let enforce_lex_m2 = cfg.use_g_rowsym
                        && ell_m2 >= 3
                        && profile[ell_m2] == profile[ell]
                        && k2 == 0
                        && k_new == 0;

                    {
                        let p2 = scratch.m2_pools[k2].as_slice();
                        let am2 = &mut scratch.avail_m2;
                        am2.clear();
                        'fm2: for c in p2 {
                            if c.d_rem + D_EPS < thresh_m2 {
                                break;
                            }
                            if enforce_lex_m2
                                && cmp_avail_lex_desc(&br_avail, c) != std::cmp::Ordering::Less
                            {
                                continue;
                            }
                            let cbr = c.br(w_m2);
                            if check_blocks_m2 {
                                for b in 0..nb_m2 {
                                    if !cbr.sorted_desc_on_mask(blocks_m2[b]) {
                                        continue 'fm2;
                                    }
                                }
                            }
                            if !cbr.pair_ok(&br) {
                                continue;
                            }
                            let proj = qlut_ell.dot(c.pos, c.neg, &q_ell);
                            let d_rem_new = (c.d_rem - proj * proj).max(0.0);
                            if d_rem_new + D_EPS < thresh_m2 {
                                continue;
                            }
                            for p in 0..n_np {
                                if !cbr.pair_ok_odd_min(&new_pairs[p], w_m2) {
                                    continue 'fm2;
                                }
                            }
                            if f2_ctx_m2.active && !f2_ctx_m2.ok(c.pos | c.neg, st, shared, r, a) {
                                continue;
                            }
                            am2.push(AvailCand {
                                d_rem: d_rem_new,
                                pos: c.pos,
                                neg: c.neg,
                            });
                        }
                    }
                    if scratch.avail_m2.is_empty() {
                        continue;
                    }
                    scratch.avail_m2.sort_unstable_by(cmp_avail_drem_desc);
                    let max_m2 = scratch.avail_m2[0].d_rem + D_EPS;
                    if det_new * max_m2 * max_m1_pre < g_min_f {
                        continue;
                    }
                    let thresh_m1 = (g_min_f / (det_new * max_m2)).max(D_EPS);

                    {
                        let p1 = scratch.m1_pools[k2].as_slice();
                        let am1 = &mut scratch.avail_m1;
                        am1.clear();
                        'fm1: for c in p1 {
                            if c.d_rem + D_EPS < thresh_m1 {
                                break;
                            }
                            let cbr = c.br(w_m1);
                            if !cbr.pair_ok(&br) {
                                continue;
                            }
                            let proj = qlut_ell.dot(c.pos, c.neg, &q_ell);
                            let d_rem_new = (c.d_rem - proj * proj).max(0.0);
                            if d_rem_new + D_EPS < thresh_m1 {
                                continue;
                            }
                            for p in 0..n_np {
                                if !cbr.pair_ok_odd_min(&new_pairs[p], w_m1) {
                                    continue 'fm1;
                                }
                            }
                            am1.push(AvailCand {
                                d_rem: d_rem_new,
                                pos: c.pos,
                                neg: c.neg,
                            });
                        }
                    }
                    if scratch.avail_m1.is_empty() {
                        continue;
                    }
                    scratch.avail_m1.sort_unstable_by(cmp_avail_drem_desc);
                    let max_m1 = scratch.avail_m1[0].d_rem + D_EPS;
                    if det_new * max_m2 * max_m1 < g_min_f {
                        continue;
                    }

                    if !prefix_m3_checked {
                        prefix_m3_checked = true;
                        prefix_m3_ok = check_ternary_span_fast(
                            &st.rows,
                            &profile[0..=ell],
                            ell + 1,
                            u_next,
                            None,
                        );
                        if !prefix_m3_ok {
                            break;
                        }
                    }

                    let n_m2 = scratch.avail_m2.len();
                    for i2 in 0..n_m2 {
                        let item2 = scratch.avail_m2[i2];
                        if det_new * (item2.d_rem + D_EPS) * max_m1 < g_min_f {
                            break;
                        }
                        let br2 = item2.br(w_m2);
                        let d2 = push_orth_bitrow(br2, a, ell_m2, &mut st.q_rows);
                        if d2 <= D_EPS {
                            continue;
                        }
                        let det2 = det_new * d2;
                        if det2 * max_m1 < g_min_f {
                            continue;
                        }
                        let thresh_leaf = (g_min_f / det2).max(D_EPS);
                        let nb_m1 = if cfg.use_b0_sym {
                            refine_blocks(&blocks_m2, nb_m2, &br2, u_next, k2, &mut blocks_m1)
                        } else {
                            0
                        };
                        let check_blocks_m1 = cfg.use_b0_sym && nb_m1 > 0;
                        let q_m2 = &st.q_rows[ell_m2];
                        let qlut_m2 = QDotLut::build(q_m2, a);

                        {
                            let am1 = scratch.avail_m1.as_slice();
                            let leaf_buf = &mut scratch.leaf_buf;
                            leaf_buf.clear();
                            'fleaf: for c in am1 {
                                if c.d_rem + D_EPS < thresh_leaf {
                                    break;
                                }
                                let cbr = c.br(w_m1);
                                if !cbr.pair_ok(&br2) {
                                    continue;
                                }
                                if check_blocks_m1 {
                                    for b in 0..nb_m1 {
                                        if !cbr.sorted_desc_on_mask(blocks_m1[b]) {
                                            continue 'fleaf;
                                        }
                                    }
                                }
                                let proj = qlut_m2.dot(c.pos, c.neg, q_m2);
                                let d_rem_new = (c.d_rem - proj * proj).max(0.0);
                                if d_rem_new + D_EPS < thresh_leaf {
                                    continue;
                                }
                                leaf_buf.push(AvailCand {
                                    d_rem: d_rem_new,
                                    pos: c.pos,
                                    neg: c.neg,
                                });
                            }
                        }
                        if scratch.leaf_buf.is_empty() {
                            continue;
                        }

                        if !f2_push_and_check(
                            br2.pos | br2.neg,
                            ell_m2,
                            w_m2,
                            st,
                            shared,
                            r,
                            a,
                            false,
                        ) {
                            st.f2_exact = f2_m2_exact;
                            st.f2_used_wt = f2_m2_used;
                            st.f2_cur_riesz = f2_m2_riesz;
                            continue;
                        }
                        let f2_ctx_leaf = F2FastCtx::build(ell_m1, w_m1, st, shared, r, a);
                        if f2_ctx_leaf.active {
                            scratch
                                .leaf_buf
                                .retain(|c| f2_ctx_leaf.ok(c.pos | c.neg, st, shared, r, a));
                            if scratch.leaf_buf.is_empty() {
                                st.f2_exact = f2_m2_exact;
                                st.f2_used_wt = f2_m2_used;
                                st.f2_cur_riesz = f2_m2_riesz;
                                continue;
                            }
                        }

                        st.rows[ell_m2] = br2.to_row_i8();
                        st.brows[ell_m2] = br2;
                        st.k_news[ell_m2] = k2;
                        st.det_f64 = det2;
                        st.u_curr = a;

                        if use_cache {
                            if scratch
                                .prefix_cache
                                .build(&st.rows, profile, r - 1, a, &shared.f_int)
                            {
                                let n_leaves = scratch.leaf_buf.len();
                                for li in 0..n_leaves {
                                    let lc = scratch.leaf_buf[li];
                                    let lbr = lc.br(w_m1);
                                    *leaves += 1;
                                    if scratch.prefix_cache.check_leaf(
                                        &lbr,
                                        w_m1,
                                        &shared.f_int,
                                        shared.riesz_rhs,
                                        &st.rows,
                                        profile,
                                        cfg.n,
                                    ) {
                                        st.rows[ell_m1] = lbr.to_row_i8();
                                        admit_leaf_exact(
                                            cfg,
                                            shared,
                                            st,
                                            det2 * lc.d_rem,
                                            admitted_cnt,
                                            found,
                                        );
                                    }
                                }
                            }
                        } else if check_ternary_span_fast(
                            &st.rows,
                            &profile[0..=ell_m2],
                            ell_m2 + 1,
                            u_next + k2,
                            None,
                        ) {
                            let n_leaves = scratch.leaf_buf.len();
                            for li in 0..n_leaves {
                                let lc = scratch.leaf_buf[li];
                                st.rows[ell_m1] = lc.br(w_m1).to_row_i8();
                                eval_leaf(
                                    cfg,
                                    shared,
                                    st,
                                    det2 * lc.d_rem,
                                    leaves,
                                    admitted_cnt,
                                    found,
                                );
                            }
                        }

                        st.det_f64 = det_new;
                        st.u_curr = u_next;
                        st.f2_exact = f2_m2_exact;
                        st.f2_used_wt = f2_m2_used;
                        st.f2_cur_riesz = f2_m2_riesz;
                    }
                }

                st.u_curr = u;
                st.det_f64 = old_det;
                st.blocks = old_blocks;
                st.n_blocks = old_n_blocks;
                st.f2_exact = old_f2_exact;
                st.f2_used_wt = old_f2_used;
                st.f2_cur_riesz = old_f2_riesz;
            }
            continue;
        }

        'cands: for cand in &cands[start_idx..] {
            let br = cand.br;
            if cfg.use_b0_sym && ell >= 2 && st.n_blocks > 0 {
                for b in 0..st.n_blocks {
                    if !br.sorted_desc_on_mask(st.blocks[b]) {
                        continue 'cands;
                    }
                }
            }
            for j in 0..ell {
                if !br.pair_ok(&st.brows[j]) {
                    continue 'cands;
                }
            }
            let mut d_new = w as f64;
            for i in 0..ell {
                let p = qluts[i].as_ref().unwrap().dot(br.pos, br.neg, &st.q_rows[i]);
                d_new -= p * p;
                if d_new + D_EPS < d_thresh {
                    continue 'cands;
                }
            }
            for p in 0..n_p2 {
                if !br.pair_ok_odd_min(&pairs_2[p], w) {
                    continue 'cands;
                }
            }
            if f2_ctx.active && !f2_ctx.ok(br.pos | br.neg, st, shared, r, a) {
                continue;
            }

            let d_exact = push_orth_bitrow(br, a, ell, &mut st.q_rows);
            if d_exact + D_EPS < d_thresh {
                continue;
            }
            let u_next = u + k_new;
            st.rows[ell] = cand.row;
            st.brows[ell] = br;
            st.k_news[ell] = k_new;

            let det_new = st.det_f64 * d_exact;
            let old_det = st.det_f64;
            let old_blocks = st.blocks;
            let old_n_blocks = st.n_blocks;
            let old_f2_exact = st.f2_exact;
            let old_f2_used = st.f2_used_wt;
            let old_f2_riesz = st.f2_cur_riesz;
            if !f2_push_and_check(br.pos | br.neg, ell, w, st, shared, r, a, true) {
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
    let f2_ctx = F2FastCtx::build(ell, w, st, shared, cfg.r, a);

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
            for j in 0..ell {
                if !br.pair_ok(&st.brows[j]) {
                    continue 'exp_cands;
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
            for p in 0..n_p2 {
                if !br.pair_ok_odd_min(&pairs_2[p], w) {
                    continue 'exp_cands;
                }
            }
            if f2_ctx.active && !f2_ctx.ok(br.pos | br.neg, st, shared, cfg.r, a) {
                continue;
            }
            let d_new = push_orth_bitrow(br, a, ell, &mut st.q_rows);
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
            if !f2_push_and_check(br.pos | br.neg, ell, w, st, shared, cfg.r, a, true) {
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
        let mut run_ends = vec![0usize; r];
        let mut run_tail_prods = vec![1.0f64; r];
        for ell in 0..r {
            let mut re = ell + 1;
            while re < r && profile[re] == profile[ell] {
                re += 1;
            }
            run_ends[ell] = re;
            let mut tp = 1.0f64;
            for &w in &profile[re..r] {
                tp *= w as f64;
            }
            run_tail_prods[ell] = tp;
        }
        let (d_num, d_den) = riesz_delta_thresh(cfg.n).expect("unsupported n");
        let mut f_int = [0i64; MAX_A + 1];
        let mut binom_a = [0usize; MAX_A + 1];
        let codim_r = a.saturating_sub(r);
        for u in 3..=a {
            f_int[u] = (2 * (d_num + (u as i128) * d_den) * (1i128 << ((a - u) as u32))) as i64;
            if u % 2 == 1 {
                binom_a[u] = subspace_odd_wt_cap(a, codim_r, u) as usize;
            }
        }
        let riesz_rhs = (d_num * (1i128 << (a as u32))) as i64;

        let cands = CandTable::build(&profile, a, cfg.use_b0_sym);
        let shared = Arc::new(ProfileShared {
            profile: profile.clone(),
            rem_prods,
            run_ends,
            run_tail_prods,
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
        // If r >= 6 and too few tasks at ell=3, split one level deeper for multi-core balance.
        if cfg.r >= 6 && !tasks.is_empty() && tasks.len() < 144 {
            let mut deeper: Vec<WorkTask> = Vec::new();
            for mut t in tasks {
                expand_tasks(t.start_ell, split_ell + 1, cfg, &shared, &mut t.state, &mut deeper);
            }
            tasks = deeper;
        }
        // LPT scheduling: run highest-det subtrees first to minimize tail stragglers.
        tasks.sort_by(|a, b| {
            b.state
                .det_f64
                .partial_cmp(&a.state.det_f64)
                .unwrap_or(std::cmp::Ordering::Equal)
        });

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
