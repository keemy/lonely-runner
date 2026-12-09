//! Silver's Theorem H (`s0 = n - 1`) Hybrid Partition Route for Lonely Runner prime gates.
//!
//! Standalone Cargo binary (`tools/solver/src/bin/lr_hybrid.rs`) — zero external crates.
//!
//! Architecture:
//! 1. Orderly canonical inclusion-minimal level-1 cover enumeration over folded classes
//!    `X_p = {1, ..., (p-1)/2}` with incremental irredundance, top-`rem` capacity pruning,
//!    unit propagation, MRV branching, and `ratio[x][y] >= c1` symmetry breaking.
//! 2. Partition at `s0 = n - 1` (configurable via `--s0`):
//!    - **Census half (`|C| > s0`, i.e. `|C| = n`, `F = ∅`):** streams each minimal `n`-cover
//!      directly through fast bit-parallel SAT dyadic lifting (`all-even`, weighted shift `W`,
//!      and tight orbit `mod 2^{e'} p >= Q0`) with zero `O(|X_p|)` multiset expansion.
//!    - **Tree half (`|C| <= s0`):** closes all `(n - |C|)` multiset completions via
//!      level-by-level canonical-orbit dyadic lift trees with lazy minimal free-coordinate
//!      completion (`2^6` chain for `p <= 256`, `2^5` chain for `p >= 257`).

use std::collections::HashSet;
use std::env;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::{Duration, Instant};

const MAX_N: usize = 24;

// ============================================================================
// Modular arithmetic & bitmask abstraction
// ============================================================================

#[inline(always)]
fn splitmix64_mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Order-independent 128-bit fingerprint of a sorted canonical level-1 cover.
/// Matches `lr-solver`'s additive `l1_hash` convention (`wrapping_add` mod `2^128`).
#[inline]
fn l1_tuple_hash128(p: u32, sorted_cover: &[u32]) -> u128 {
    let len = sorted_cover.len();
    let mut h0: u64 = 0x243f_6a88_85a3_08d3 ^ ((len as u64) << 32) ^ (p as u64);
    let mut h1: u64 = 0x1319_8a2e_0370_7344 ^ ((p as u64) << 32) ^ (len as u64);
    for &x in sorted_cover {
        let v = x as u64;
        h0 = splitmix64_mix(h0 ^ v.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        h1 = splitmix64_mix(
            h1 ^ v
                .wrapping_mul(0xd1b5_4a32_d192_ed03)
                .wrapping_add(0x517c_c1b7_2722_0a95),
        );
    }
    ((splitmix64_mix(h1 ^ 0xa076_1d64_78bd_642f) as u128) << 64)
        | (splitmix64_mix(h0 ^ 0xe703_7ed1_a0b4_28db) as u128)
}

fn parse_shard_spec(spec: &str) -> (usize, usize) {
    let (i_s, n_s) = spec
        .split_once('/')
        .unwrap_or_else(|| panic!("invalid --shard spec '{spec}' (expected i/N)"));
    let si: usize = i_s.parse().expect("invalid shard index");
    let sn: usize = n_s.parse().expect("invalid shard total");
    assert!(sn >= 1 && si < sn, "invalid shard {si}/{sn}");
    (si, sn)
}

#[inline(always)]
fn dist_mod(a: u64, q: u64) -> u64 {
    let r = a % q;
    r.min(q - r)
}

#[inline(always)]
fn fold_mod(a: u64, q: u64) -> u32 {
    dist_mod(a, q) as u32
}

#[inline(always)]
fn covers_time(n: u32, t: u32, q: u32, v: u32) -> bool {
    let tv = (t as u64) * (v as u64);
    let q64 = q as u64;
    ((n as u64) + 1) * dist_mod(tv, q64) < q64
}

#[cfg(test)]
fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = b;
        b = a % b;
        a = t;
    }
    a
}

fn mod_inv(a: u32, m: u32) -> Option<u32> {
    if m <= 1 {
        return None;
    }
    let mut t: i64 = 0;
    let mut new_t: i64 = 1;
    let mut r: i64 = m as i64;
    let mut new_r: i64 = (a % m) as i64;
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    if r != 1 {
        return None;
    }
    if t < 0 {
        t += m as i64;
    }
    Some(t as u32)
}

fn is_prime(d: u32) -> bool {
    if d < 2 {
        return false;
    }
    if d % 2 == 0 {
        return d == 2;
    }
    let mut k = 3u32;
    while (k as u64) * (k as u64) <= d as u64 {
        if d % k == 0 {
            return false;
        }
        k += 2;
    }
    true
}

/// Compact fixed-width bitmask trait, monomorphized to `u128` for `h <= 128` (`p <= 257`)
/// and `[u64; 4]` for `128 < h <= 256` (`p <= 513`).
trait BitMask: Copy + Eq + Default + Send + Sync {
    const CAP: usize;
    fn zero() -> Self;
    fn all_bits(len: usize) -> Self;
    fn is_zero(self) -> bool;
    fn or(self, other: Self) -> Self;
    fn and(self, other: Self) -> Self;
    fn and_not(self, other: Self) -> Self;
    fn count_ones(self) -> u32;
    fn trailing_zeros(self) -> usize;
    fn is_single_bit(self) -> bool;
    fn clear_bit(&mut self, idx: usize);
    fn set_bit(&mut self, idx: usize);
    fn get_bit(self, idx: usize) -> bool;
    fn for_each_bit(self, f: impl FnMut(usize));
}

impl BitMask for u128 {
    const CAP: usize = 128;
    #[inline(always)]
    fn zero() -> Self {
        0
    }
    #[inline(always)]
    fn all_bits(len: usize) -> Self {
        if len >= 128 {
            u128::MAX
        } else {
            (1u128 << len) - 1
        }
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        self == 0
    }
    #[inline(always)]
    fn or(self, other: Self) -> Self {
        self | other
    }
    #[inline(always)]
    fn and(self, other: Self) -> Self {
        self & other
    }
    #[inline(always)]
    fn and_not(self, other: Self) -> Self {
        self & !other
    }
    #[inline(always)]
    fn count_ones(self) -> u32 {
        self.count_ones()
    }
    #[inline(always)]
    fn trailing_zeros(self) -> usize {
        self.trailing_zeros() as usize
    }
    #[inline(always)]
    fn is_single_bit(self) -> bool {
        self != 0 && (self & (self - 1)) == 0
    }
    #[inline(always)]
    fn clear_bit(&mut self, idx: usize) {
        *self &= !(1u128 << idx);
    }
    #[inline(always)]
    fn set_bit(&mut self, idx: usize) {
        *self |= 1u128 << idx;
    }
    #[inline(always)]
    fn get_bit(self, idx: usize) -> bool {
        ((self >> idx) & 1) != 0
    }
    #[inline(always)]
    fn for_each_bit(mut self, mut f: impl FnMut(usize)) {
        while self != 0 {
            let b = self.trailing_zeros() as usize;
            f(b);
            self &= self - 1;
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct Mask256([u64; 4]);

impl BitMask for Mask256 {
    const CAP: usize = 256;
    #[inline(always)]
    fn zero() -> Self {
        Mask256([0; 4])
    }
    #[inline(always)]
    fn all_bits(len: usize) -> Self {
        let mut w = [0u64; 4];
        for i in 0..4 {
            let lo = i * 64;
            if len > lo {
                let rem = len - lo;
                w[i] = if rem >= 64 { u64::MAX } else { (1u64 << rem) - 1 };
            }
        }
        Mask256(w)
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }
    #[inline(always)]
    fn or(self, o: Self) -> Self {
        Mask256([
            self.0[0] | o.0[0],
            self.0[1] | o.0[1],
            self.0[2] | o.0[2],
            self.0[3] | o.0[3],
        ])
    }
    #[inline(always)]
    fn and(self, o: Self) -> Self {
        Mask256([
            self.0[0] & o.0[0],
            self.0[1] & o.0[1],
            self.0[2] & o.0[2],
            self.0[3] & o.0[3],
        ])
    }
    #[inline(always)]
    fn and_not(self, o: Self) -> Self {
        Mask256([
            self.0[0] & !o.0[0],
            self.0[1] & !o.0[1],
            self.0[2] & !o.0[2],
            self.0[3] & !o.0[3],
        ])
    }
    #[inline(always)]
    fn count_ones(self) -> u32 {
        self.0[0].count_ones()
            + self.0[1].count_ones()
            + self.0[2].count_ones()
            + self.0[3].count_ones()
    }
    #[inline(always)]
    fn trailing_zeros(self) -> usize {
        for i in 0..4 {
            if self.0[i] != 0 {
                return i * 64 + self.0[i].trailing_zeros() as usize;
            }
        }
        256
    }
    #[inline(always)]
    fn is_single_bit(self) -> bool {
        self.count_ones() == 1
    }
    #[inline(always)]
    fn clear_bit(&mut self, idx: usize) {
        self.0[idx >> 6] &= !(1u64 << (idx & 63));
    }
    #[inline(always)]
    fn set_bit(&mut self, idx: usize) {
        self.0[idx >> 6] |= 1u64 << (idx & 63);
    }
    #[inline(always)]
    fn get_bit(self, idx: usize) -> bool {
        ((self.0[idx >> 6] >> (idx & 63)) & 1) != 0
    }
    #[inline(always)]
    fn for_each_bit(self, mut f: impl FnMut(usize)) {
        for i in 0..4 {
            let mut w = self.0[i];
            let base = i * 64;
            while w != 0 {
                let b = w.trailing_zeros() as usize;
                f(base + b);
                w &= w - 1;
            }
        }
    }
}

// ============================================================================
// Closing criteria: all-even, weighted shift (W), tight orbit mod 2^{e'} p
// ============================================================================

/// Precomputed weighted-shift cost table for dyadic divisors `d = 2^a` (`1 <= a <= 10`).
struct WShiftTable {
    /// `cost[a][tz]` = cost of a residue with `trailing_zeros == tz` modulo `d = 2^a`
    /// (`0` if `tz >= a`, else `g * ceil(2*(d/g)/(n+1))`).
    cost: [[u32; 11]; 11],
    /// Maximum cost over all non-multiples of `d = 2^a`.
    max_cost: [u32; 11],
}

impl WShiftTable {
    fn new(n: u32) -> Self {
        let k = n + 1;
        let mut cost = [[0u32; 11]; 11];
        let mut max_cost = [0u32; 11];
        for a in 1..=10 {
            let d = 1u32 << a;
            let mut mc = 0u32;
            for tz in 0..a {
                let g = 1u32 << tz;
                let dg = d / g;
                let c = g * ((2 * dg - 1) / k + 1);
                cost[a][tz] = c;
                if c > mc {
                    mc = c;
                }
            }
            max_cost[a] = mc;
        }
        Self { cost, max_cost }
    }

    /// True if `v` (of length `<= n`, with `f = n - v.len()` free coordinates) is closed by
    /// all-even (`e >= 1`) or weighted shift `W` at some `d = 2^a` (`1 <= a <= e`).
    ///
    /// For `n >= 3`, every surviving primitive completion MUST have at least 2 odd coordinates
    /// (0 odd = all-even, 1 odd = `d=2` weighted shift with cost `1 < 2`). Thus at least
    /// `need_odd = max(0, min_odd - k_odd)` of the `f` free coordinates must be odd (`tz = 0`),
    /// tightening the worst-case cost bound at every `d = 2^a`.
    #[inline]
    fn closes(&self, n: usize, e: u32, v: &[u32]) -> bool {
        if e == 0 {
            return false;
        }
        let f = n - v.len();
        let k_odd = v.iter().filter(|&&x| (x & 1) == 1).count();
        let min_odd = if n >= 3 { 2 } else { 1 };
        if k_odd + f < min_odd {
            return true;
        }
        let need_odd = min_odd.saturating_sub(k_odd);
        let free_other = f - need_odd;
        let max_a = (e as usize).min(10);
        for a in 1..=max_a {
            let d = 1u32 << a;
            let mut bad =
                (need_odd as u32) * self.cost[a][0] + (free_other as u32) * self.max_cost[a];
            if bad >= d {
                continue;
            }
            for &x in v {
                let tz = (x.trailing_zeros() as usize).min(a);
                if tz < a {
                    bad += self.cost[a][tz];
                    if bad >= d {
                        break;
                    }
                }
            }
            if bad < d {
                return true;
            }
        }
        false
    }
}

/// Checks if `v` (of length `n`) lies in the signed unit-orbit of `(1, 2, ..., n)` modulo `q = 2^e * p`.
fn is_tight_orbit_mod_q(v: &[u32], q: u32, e: u32) -> bool {
    let n = v.len();
    if n == 0 || (q as usize) <= 2 * n {
        return false;
    }
    // Fast 2-adic valuation histogram filter: multiplying by an odd unit preserves v_2(x)
    // for all powers of 2 dividing q.
    for a in 1..=e {
        let mask = (1u32 << a) - 1;
        let want = n >> a;
        let mut got = 0usize;
        for &x in v {
            if (x & mask) == 0 {
                got += 1;
            }
        }
        if got != want {
            return false;
        }
    }
    let full_mask: u32 = if n == 32 { u32::MAX } else { (1u32 << n) - 1 };
    let q64 = q as u64;
    // Try every coordinate x_i coprime to q (i.e. odd when e >= 1; p ∤ x_i is guaranteed)
    // as the preimage of ±1 mod q.
    for &x in v {
        if e > 0 && (x & 1) == 0 {
            continue;
        }
        if let Some(inv) = mod_inv(x, q) {
            let inv64 = inv as u64;
            let mut seen = 0u32;
            let mut ok = true;
            for &y in v {
                let r = fold_mod(inv64 * (y as u64), q64);
                if r == 0 || (r as usize) > n {
                    ok = false;
                    break;
                }
                let bit = 1u32 << (r - 1);
                if (seen & bit) != 0 {
                    ok = false;
                    break;
                }
                seen |= bit;
            }
            if ok && seen == full_mask {
                return true;
            }
        }
    }
    false
}

/// Global canonical unit-orbit representative of a sorted set `v` of folded `p`-unit residues
/// modulo `m = 2^e * p`. Returns a fixed-size canonical key `(len, [u32; MAX_N])`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct NodeKey {
    len: u8,
    vals: [u32; MAX_N],
}

impl NodeKey {
    fn from_slice(s: &[u32]) -> Self {
        let mut vals = [0u32; MAX_N];
        let len = s.len();
        vals[..len].copy_from_slice(s);
        vals[..len].sort_unstable();
        Self {
            len: len as u8,
            vals,
        }
    }
    #[inline]
    fn as_slice(&self) -> &[u32] {
        &self.vals[..self.len as usize]
    }
}

fn canonical_orbit_mod_m(v: &[u32], m: u32, e: u32) -> NodeKey {
    let len = v.len();
    debug_assert!(len > 0 && len <= MAX_N);
    // Find minimum 2-adic valuation r = min_{x in v} min(v_2(x), e)
    let mut min_tz = e;
    for &x in v {
        let tz = x.trailing_zeros().min(e);
        if tz < min_tz {
            min_tz = tz;
            if min_tz == 0 {
                break;
            }
        }
    }
    let m_red = m >> min_tz;
    let m64 = m as u64;
    let mut best = [u32::MAX; MAX_N];
    let mut tmp = [0u32; MAX_N];
    for &x in v {
        if x.trailing_zeros().min(e) != min_tz {
            continue;
        }
        let y = x >> min_tz;
        if let Some(inv) = mod_inv(y, m_red) {
            let inv64 = inv as u64;
            for (dst, &z) in tmp[..len].iter_mut().zip(v.iter()) {
                *dst = fold_mod(inv64 * (z as u64), m64);
            }
            tmp[..len].sort_unstable();
            if tmp[..len] < best[..len] {
                best[..len].copy_from_slice(&tmp[..len]);
            }
        }
    }
    NodeKey {
        len: len as u8,
        vals: best,
    }
}

// ============================================================================
// Fast bitmask SAT solver for lifting an n-tuple from M -> 2M
// ============================================================================

/// A clause over `n <= 24` boolean variables: satisfied iff `(val & pos) != 0 || (!val & neg) != 0`.
/// Invariant: `(pos & neg) == 0`.
#[derive(Clone, Copy)]
struct Clause {
    pos: u32,
    neg: u32,
}

/// Propagates unit clauses with active-clause compaction and branches via MRV on the
/// shortest unsatisfied clause, invoking `on_solution(val_mask)` for every satisfying
/// assignment `val_mask: u32`. Returns `false` if aborted early by `on_solution`.
fn sat_enumerate(
    n: usize,
    clauses: &mut [Clause],
    mut act_len: usize,
    mut assigned: u32,
    mut val: u32,
    require_any_even: bool,
    even_if_one: u32,
    on_solution: &mut impl FnMut(u32) -> bool,
) -> bool {
    let all_vars = (1u32 << n) - 1;
    let mut best_len: u32;
    let mut best_var: u32;
    let mut best_prefer_one: bool;

    // Unit propagation loop with in-place active-clause compaction
    loop {
        let mut changed = false;
        best_len = u32::MAX;
        best_var = 0;
        best_prefer_one = true;
        let mut i = 0;
        while i < act_len {
            let c = clauses[i];
            if ((val & c.pos) | ((assigned & !val) & c.neg)) != 0 {
                act_len -= 1;
                clauses.swap(i, act_len);
                continue;
            }
            let unassigned = all_vars & !assigned;
            let rem_pos = c.pos & unassigned;
            let rem_neg = c.neg & unassigned;
            let rem = rem_pos | rem_neg;
            if rem == 0 {
                return true; // conflict -> backtrack (not aborted)
            }
            if (rem & (rem - 1)) == 0 {
                assigned |= rem;
                if rem_pos != 0 {
                    val |= rem;
                }
                act_len -= 1;
                clauses.swap(i, act_len);
                changed = true;
                continue;
            }
            let len = rem.count_ones();
            if len < best_len {
                best_len = len;
                let bit = rem & rem.wrapping_neg();
                best_var = bit;
                best_prefer_one = (rem_pos & bit) != 0;
            }
            i += 1;
        }
        // Optional half-period clause at e=1: at least one coordinate must be even
        if require_any_even {
            let even_if_zero = all_vars & !even_if_one;
            let any_even_sat =
                ((val & even_if_one) | ((assigned & !val) & even_if_zero)) != 0;
            if !any_even_sat {
                let rem = all_vars & !assigned;
                if rem == 0 {
                    return true; // conflict
                }
                if (rem & (rem - 1)) == 0 {
                    assigned |= rem;
                    if (rem & even_if_one) != 0 {
                        val |= rem;
                    }
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    if assigned == all_vars {
        return on_solution(val);
    }

    let unassigned = all_vars & !assigned;
    if best_var == 0 || act_len == 0 {
        best_var = unassigned & unassigned.wrapping_neg();
        best_prefer_one = false;
    }

    let first_val = if best_prefer_one {
        val | best_var
    } else {
        val
    };
    let second_val = if best_prefer_one {
        val
    } else {
        val | best_var
    };
    if !sat_enumerate(
        n,
        clauses,
        act_len,
        assigned | best_var,
        first_val,
        require_any_even,
        even_if_one,
        on_solution,
    ) {
        return false;
    }
    sat_enumerate(
        n,
        clauses,
        act_len,
        assigned | best_var,
        second_val,
        require_any_even,
        even_if_one,
        on_solution,
    )
}

// ============================================================================
// Precomputed Level-0 & Level-1 tables for prime p
// ============================================================================

struct PrimeTables<M: BitMask> {
    h: usize,
    all_times: M,
    /// `cov[x]` = bitmask of folded times `t in 1..=h` covered by `x in 1..=h` (0-indexed: `x-1`, `t-1`).
    cov: Vec<M>,
    /// `time_cands[t]` = bitmask of classes `x in 1..=h` covering time `t`.
    time_cands: Vec<M>,
    /// `ratio[x * h + y]` = `fold_p(x^{-1} * y)` for `x, y in 1..=h` (0-indexed).
    ratio: Vec<u16>,
    /// For `e = 1` (`2p`): `e1_cov0[x]` = odd times `2*idx+1` (`idx < h`) covered by `lift0 = x`,
    /// `e1_cov1[x]` = odd times covered by `lift1 = p - x`.
    e1_cov0: Vec<M>,
    e1_cov1: Vec<M>,
    e1_any: Vec<M>,
    /// `wshift` table for dyadic divisors.
    wshift: WShiftTable,
}

impl<M: BitMask> PrimeTables<M> {
    fn new(n: usize, p: u32) -> Self {
        let h = ((p - 1) / 2) as usize;
        assert!(h <= M::CAP, "h={h} exceeds mask capacity {}", M::CAP);
        let all_times = M::all_bits(h);
        let mut cov = vec![M::zero(); h];
        let mut time_cands = vec![M::zero(); h];
        for xi in 0..h {
            let x = (xi + 1) as u32;
            let mut m = M::zero();
            for ti in 0..h {
                let t = (ti + 1) as u32;
                if covers_time(n as u32, t, p, x) {
                    m.set_bit(ti);
                    time_cands[ti].set_bit(xi);
                }
            }
            cov[xi] = m;
        }
        // Ratio table: ratio[xi * h + yi] = fold_p((xi+1)^{-1} * (yi+1))
        let mut invs = vec![0u32; h];
        for xi in 0..h {
            invs[xi] = mod_inv((xi + 1) as u32, p).unwrap();
        }
        let mut ratio = vec![0u16; h * h];
        for xi in 0..h {
            let inv = invs[xi] as u64;
            let row = xi * h;
            for yi in 0..h {
                ratio[row + yi] = fold_mod(inv * ((yi + 1) as u64), p as u64) as u16;
            }
        }
        // Level-1 (mod 2p) odd-time coverage bitmasks
        let two_p = 2 * p;
        let mut e1_cov0 = vec![M::zero(); h];
        let mut e1_cov1 = vec![M::zero(); h];
        let mut e1_any = vec![M::zero(); h];
        for xi in 0..h {
            let x0 = (xi + 1) as u32;
            let x1 = p - x0;
            let mut m0 = M::zero();
            let mut m1 = M::zero();
            for ti in 0..h {
                let t_odd = (2 * ti + 1) as u32;
                if covers_time(n as u32, t_odd, two_p, x0) {
                    m0.set_bit(ti);
                }
                if covers_time(n as u32, t_odd, two_p, x1) {
                    m1.set_bit(ti);
                }
            }
            e1_cov0[xi] = m0;
            e1_cov1[xi] = m1;
            e1_any[xi] = m0.or(m1);
        }

        Self {
            h,
            all_times,
            cov,
            time_cands,
            ratio,
            e1_cov0,
            e1_cov1,
            e1_any,
            wshift: WShiftTable::new(n as u32),
        }
    }

    /// True iff `c` (1-based sorted values in `1..=h` with `c[0] == 1`) is the lexicographically
    /// smallest representative of its `(Z/pZ)^*` unit orbit, with `c[1]` short-circuiting.
    #[inline]
    fn is_canonical_cover(&self, c: &[u32]) -> bool {
        let len = c.len();
        if len <= 1 {
            return true;
        }
        let c1 = c[1] as u16;
        let mut tmp = [0u32; MAX_N];
        for &x in &c[1..] {
            let row = ((x - 1) as usize) * self.h;
            let mut has_tie = false;
            for &y in c.iter() {
                let r = self.ratio[row + (y - 1) as usize];
                if r > 1 {
                    if r < c1 {
                        return false;
                    }
                    if r == c1 {
                        has_tie = true;
                    }
                }
            }
            if !has_tie {
                continue;
            }
            for (dst, &y) in tmp[..len].iter_mut().zip(c.iter()) {
                *dst = self.ratio[row + (y - 1) as usize] as u32;
            }
            tmp[..len].sort_unstable();
            if tmp[..len] < *c {
                return false;
            }
        }
        true
    }

    /// Precomputes bitmask `compat[xi]` of classes `zi` with `ratio[xi][zi] >= c1` and `ratio[zi][xi] >= c1`.
    fn fill_compat_for_c1(&self, c1: u32, out: &mut [M]) {
        let c1_u16 = c1 as u16;
        for xi in 0..self.h {
            let row = xi * self.h;
            let mut m = M::zero();
            for zi in 0..self.h {
                if self.ratio[row + zi] >= c1_u16 && self.ratio[zi * self.h + xi] >= c1_u16 {
                    m.set_bit(zi);
                }
            }
            out[xi] = m;
        }
    }
}

// ============================================================================
// Dyadic lifting for full n-tuples (used by Census half and Tree half |X|==n)
// ============================================================================

#[derive(Clone, Copy)]
struct LiftCfg {
    n: usize,
    p: u32,
    max_e: u32,
    q0: u32,
    strict_parity: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LiftOutcome {
    Closed,
    TightOnly,
    NonTightSurvivor,
    TimedOut,
}

/// Lifts a full `n`-tuple `w` at level `e >= 1` (even modulus `M = 2^e * p`) to level
/// `e + 1` (`2M`) using zero-division additive stepping, `u = 1 + M` symmetry breaking,
/// and active-clause-compacting SAT enumeration.
fn generate_full_lifts_ge2(
    n: usize,
    m: u32,
    w: &[u32],
    clauses_buf: &mut Vec<Clause>,
    mut on_lift: impl FnMut(&[u32]) -> bool,
) -> bool {
    let two_m = 2 * m;
    let k = (n + 1) as u32;
    let thresh = (two_m - 1) / k;
    let hi_thresh = m - thresh;
    let num_t = (m / 2) as usize; // odd times t = 1, 3, ..., m - 1

    // Zero-division additive stepping into compact stack/heap arrays
    // (Use clauses_buf as storage for (pos, neg) per odd time, then compact in place!)
    clauses_buf.clear();
    clauses_buf.resize(num_t, Clause { pos: 0, neg: 0 });
    for (i, &wi_raw) in w.iter().enumerate() {
        let bit = 1u32 << i;
        let wi = if wi_raw >= two_m { wi_raw % two_m } else { wi_raw };
        let step = {
            let s = wi + wi;
            if s >= two_m { s - two_m } else { s }
        };
        let mut r = wi;
        for cl in clauses_buf.iter_mut() {
            let d = if r <= m { r } else { two_m - r };
            if d <= thresh {
                cl.neg |= bit;
            } else if d >= hi_thresh {
                cl.pos |= bit;
            }
            r += step;
            if r >= two_m {
                r -= two_m;
            }
        }
    }

    let mut assigned = 0u32;
    let mut val = 0u32;
    // u = 1 + M unit-orbit symmetry (valid for even M): fix first odd coordinate to bit 0
    for (i, &wi) in w.iter().enumerate() {
        if (wi & 1) == 1 {
            assigned |= 1u32 << i;
            break;
        }
    }

    let mut write = 0usize;
    for read in 0..num_t {
        let cl = clauses_buf[read];
        let any = cl.pos | cl.neg;
        if any == 0 {
            return true; // Empty clause -> 0 lifts!
        }
        if ((val & cl.pos) | ((assigned & !val) & cl.neg)) != 0 {
            continue;
        }
        if (any & (any - 1)) == 0 {
            let want_one = cl.pos != 0;
            if (assigned & any) != 0 {
                if ((val & any) != 0) != want_one {
                    return true; // Contradiction!
                }
            } else {
                assigned |= any;
                if want_one {
                    val |= any;
                }
            }
        } else {
            clauses_buf[write] = cl;
            write += 1;
        }
    }
    clauses_buf.truncate(write);

    let mut next_w = [0u32; MAX_N];
    sat_enumerate(
        n,
        clauses_buf,
        write,
        assigned,
        val,
        false,
        0,
        &mut |sol_mask| {
            for i in 0..n {
                next_w[i] = if ((sol_mask >> i) & 1) != 0 {
                    m - w[i]
                } else {
                    w[i]
                };
            }
            on_lift(&next_w[..n])
        },
    )
}

/// Streams a single `n`-element minimal cover `c` (1-based classes in `1..=h`) directly
/// through dyadic levels `e = 1..=max_e` (Census half, `F = ∅`).
fn close_census_cover<M: BitMask>(
    tbl: &PrimeTables<M>,
    cfg: &LiftCfg,
    c: &[u32],
    clauses_e1: &mut Vec<Clause>,
    clauses_stack: &mut [Vec<Clause>],
    saw_tight: &mut bool,
    example_survivor: &mut Option<Vec<u32>>,
    deadline: Option<Instant>,
    timed_out: &AtomicBool,
) -> LiftOutcome {
    if timed_out.load(Ordering::Relaxed) {
        return LiftOutcome::TimedOut;
    }
    let n = cfg.n;
    // Check e = 0 tight orbit if p >= q0 (non-strict mode)
    if !cfg.strict_parity && cfg.p >= cfg.q0 && is_tight_orbit_mod_q(c, cfg.p, 0) {
        *saw_tight = true;
        return LiftOutcome::TightOnly;
    }
    if cfg.max_e == 0 {
        if is_tight_orbit_mod_q(c, cfg.p, 0) {
            *saw_tight = true;
            return LiftOutcome::TightOnly;
        }
        if example_survivor.is_none() {
            *example_survivor = Some(c.to_vec());
        }
        return LiftOutcome::NonTightSurvivor;
    }

    // Fast e = 1 (mod 2p) bitwise OR + unique-time unit-forcing reject!
    let mut seen1 = M::zero();
    let mut seen2 = M::zero();
    for &x in c {
        let a = tbl.e1_any[(x - 1) as usize];
        seen2 = seen2.or(seen1.and(a));
        seen1 = seen1.or(a);
    }
    if seen1 != tbl.all_times {
        return LiftOutcome::Closed;
    }

    let unique = seen1.and_not(seen2);
    let mut assigned = 0u32;
    let mut val = 0u32;
    let mut sat_times = M::zero();
    let mut even_if_one = 0u32;
    for (i, &x) in c.iter().enumerate() {
        let xi = (x - 1) as usize;
        if (x & 1) == 1 {
            even_if_one |= 1u32 << i;
        }
        let u = tbl.e1_any[xi].and(unique);
        if !u.is_zero() {
            let need0 = !tbl.e1_cov0[xi].and(u).is_zero();
            let need1 = !tbl.e1_cov1[xi].and(u).is_zero();
            if need0 && need1 {
                return LiftOutcome::Closed; // Immediate O(n) contradiction!
            }
            assigned |= 1u32 << i;
            if need1 {
                val |= 1u32 << i;
                sat_times = sat_times.or(tbl.e1_cov1[xi]);
            } else {
                sat_times = sat_times.or(tbl.e1_cov0[xi]);
            }
        }
    }

    // Build e = 1 clauses ONLY for odd times not already satisfied by forced variables
    clauses_e1.clear();
    let rem_times = tbl.all_times.and_not(sat_times);
    let mut conflict = false;
    rem_times.for_each_bit(|ti| {
        if conflict {
            return;
        }
        let mut pos = 0u32;
        let mut neg = 0u32;
        for (i, &x) in c.iter().enumerate() {
            if ((assigned >> i) & 1) != 0 {
                continue;
            }
            let xi = (x - 1) as usize;
            if tbl.e1_cov0[xi].get_bit(ti) {
                neg |= 1u32 << i;
            } else if tbl.e1_cov1[xi].get_bit(ti) {
                pos |= 1u32 << i;
            }
        }
        let any = pos | neg;
        if any == 0 {
            conflict = true;
            return;
        }
        if (any & (any - 1)) == 0 {
            let want_one = pos != 0;
            if (assigned & any) != 0 {
                if ((val & any) != 0) != want_one {
                    conflict = true;
                    return;
                }
            } else {
                assigned |= any;
                if want_one {
                    val |= any;
                }
            }
        } else {
            clauses_e1.push(Clause { pos, neg });
        }
    });
    if conflict {
        return LiftOutcome::Closed;
    }

    let mut outcome = LiftOutcome::Closed;
    let mut w1 = [0u32; MAX_N];

    let act_len = clauses_e1.len();
    sat_enumerate(
        n,
        clauses_e1,
        act_len,
        assigned,
        val,
        true,
        even_if_one,
        &mut |sol_mask| {
            for i in 0..n {
                let x = c[i];
                w1[i] = if ((sol_mask >> i) & 1) != 0 {
                    cfg.p - x
                } else {
                    x
                };
            }
            if tbl.wshift.closes(n, 1, &w1[..n]) {
                return true;
            }
            let q1 = 2 * cfg.p;
            if !cfg.strict_parity && q1 >= cfg.q0 && is_tight_orbit_mod_q(&w1[..n], q1, 1) {
                *saw_tight = true;
                if outcome == LiftOutcome::Closed {
                    outcome = LiftOutcome::TightOnly;
                }
                return true;
            }
            if cfg.max_e == 1 {
                if is_tight_orbit_mod_q(&w1[..n], q1, 1) {
                    *saw_tight = true;
                    if outcome == LiftOutcome::Closed {
                        outcome = LiftOutcome::TightOnly;
                    }
                    return true;
                }
                if example_survivor.is_none() {
                    *example_survivor = Some(w1[..n].to_vec());
                }
                outcome = LiftOutcome::NonTightSurvivor;
                return false; // stop early on non-tight survivor
            }
            // Recurse into e = 2..=max_e
            let sub = lift_full_recursive(
                &tbl.wshift,
                cfg,
                1,
                &w1[..n],
                clauses_stack,
                saw_tight,
                example_survivor,
                deadline,
                timed_out,
            );
            match sub {
                LiftOutcome::Closed => true,
                LiftOutcome::TightOnly => {
                    if outcome == LiftOutcome::Closed {
                        outcome = LiftOutcome::TightOnly;
                    }
                    true
                }
                LiftOutcome::NonTightSurvivor => {
                    outcome = LiftOutcome::NonTightSurvivor;
                    false
                }
                LiftOutcome::TimedOut => {
                    outcome = LiftOutcome::TimedOut;
                    false
                }
            }
        },
    );

    outcome
}

fn lift_full_recursive(
    wshift: &WShiftTable,
    cfg: &LiftCfg,
    e: u32,
    w: &[u32],
    clauses_stack: &mut [Vec<Clause>],
    saw_tight: &mut bool,
    example_survivor: &mut Option<Vec<u32>>,
    deadline: Option<Instant>,
    timed_out: &AtomicBool,
) -> LiftOutcome {
    if let Some(dl) = deadline {
        if Instant::now() >= dl {
            timed_out.store(true, Ordering::Relaxed);
            return LiftOutcome::TimedOut;
        }
    }
    let m = cfg.p << e;
    let next_e = e + 1;
    let next_m = m << 1;
    let (cur_buf, rest_stack) = clauses_stack.split_first_mut().unwrap();
    let mut outcome = LiftOutcome::Closed;

    generate_full_lifts_ge2(cfg.n, m, w, cur_buf, |w_next| {
        if wshift.closes(cfg.n, next_e, w_next) {
            return true;
        }
        if !cfg.strict_parity
            && next_m >= cfg.q0
            && is_tight_orbit_mod_q(w_next, next_m, next_e)
        {
            *saw_tight = true;
            if outcome == LiftOutcome::Closed {
                outcome = LiftOutcome::TightOnly;
            }
            return true;
        }
        if next_e == cfg.max_e {
            if is_tight_orbit_mod_q(w_next, next_m, next_e) {
                *saw_tight = true;
                if outcome == LiftOutcome::Closed {
                    outcome = LiftOutcome::TightOnly;
                }
                return true;
            }
            if example_survivor.is_none() {
                *example_survivor = Some(w_next.to_vec());
            }
            outcome = LiftOutcome::NonTightSurvivor;
            return false;
        }
        let sub = lift_full_recursive(
            wshift,
            cfg,
            next_e,
            w_next,
            rest_stack,
            saw_tight,
            example_survivor,
            deadline,
            timed_out,
        );
        match sub {
            LiftOutcome::Closed => true,
            LiftOutcome::TightOnly => {
                if outcome == LiftOutcome::Closed {
                    outcome = LiftOutcome::TightOnly;
                }
                true
            }
            LiftOutcome::NonTightSurvivor => {
                outcome = LiftOutcome::NonTightSurvivor;
                false
            }
            LiftOutcome::TimedOut => {
                outcome = LiftOutcome::TimedOut;
                false
            }
        }
    });

    outcome
}

// ============================================================================
// Phase 1: Orderly Canonical Minimal-Cover Enumeration + Streaming Census Half
// ============================================================================

struct WorkerStats {
    cover_nodes: u64,
    l1_covers: u64,
    l1_hash: u128,
    census_covers: u64,
    tree_covers: u64,
    size_hist: [u64; MAX_N + 1],
    saw_tight: bool,
    non_tight_survivor: Option<Vec<u32>>,
    tree_roots: Vec<NodeKey>,
}

impl WorkerStats {
    fn new() -> Self {
        Self {
            cover_nodes: 0,
            l1_covers: 0,
            l1_hash: 0,
            census_covers: 0,
            tree_covers: 0,
            size_hist: [0; MAX_N + 1],
            saw_tight: false,
            non_tight_survivor: None,
            tree_roots: Vec::new(),
        }
    }
}

struct DfsCtx<'a, M: BitMask> {
    tbl: &'a PrimeTables<M>,
    cfg: &'a LiftCfg,
    s0: usize,
    use_wgain: bool,
    c1: u32,
    compat_c1: Vec<M>,
    stats: &'a mut WorkerStats,
    clauses_e1: Vec<Clause>,
    clauses_stack: Vec<Vec<Clause>>,
    deadline: Option<Instant>,
    timed_out: &'a AtomicBool,
    found_survivor: &'a AtomicBool,
}

impl<'a, M: BitMask> DfsCtx<'a, M> {
    /// Checks whether adding class `xi` (0-based) to `chosen` keeps every element in `chosen`
    /// irredundant (i.e. each still owns at least one privately covered time).
    #[inline]
    fn preserves_irredundance(&self, chosen: &[u32], cov: M, cov2: M, xi: usize) -> bool {
        let ax = self.tbl.cov[xi];
        // New element must cover at least one uncovered time
        if ax.and_not(cov).is_zero() {
            return false;
        }
        let new_cov = cov.or(ax);
        let new_cov2 = cov2.or(cov.and(ax));
        let priv_all = new_cov.and_not(new_cov2);
        for &c in chosen {
            if self.tbl.cov[(c - 1) as usize].and(priv_all).is_zero() {
                return false;
            }
        }
        true
    }

    fn dfs(&mut self, chosen: &mut Vec<u32>, mut cov: M, mut cov2: M, mut cand: M) {
        self.stats.cover_nodes += 1;
        if (self.stats.cover_nodes & 4095) == 0 {
            if self.found_survivor.load(Ordering::Relaxed)
                || self.timed_out.load(Ordering::Relaxed)
            {
                return;
            }
            if let Some(dl) = self.deadline {
                if Instant::now() >= dl {
                    self.timed_out.store(true, Ordering::Relaxed);
                    return;
                }
            }
        }

        let start_len = chosen.len();
        let max_len = self.cfg.n;

        // Unit propagation + candidate filtering loop
        loop {
            if cov == self.tbl.all_times {
                // Found an inclusion-minimal cover! Check canonical unit-orbit representative.
                let mut sorted = [0u32; MAX_N];
                let len = chosen.len();
                sorted[..len].copy_from_slice(chosen);
                sorted[..len].sort_unstable();
                if self.tbl.is_canonical_cover(&sorted[..len]) {
                    self.stats.l1_covers += 1;
                    self.stats.l1_hash = self
                        .stats
                        .l1_hash
                        .wrapping_add(l1_tuple_hash128(self.cfg.p, &sorted[..len]));
                    self.stats.size_hist[len] += 1;
                    if len > self.s0 {
                        // Census half (|C| = n, F = ∅): stream directly through dyadic lift!
                        self.stats.census_covers += 1;
                        let out = close_census_cover(
                            self.tbl,
                            self.cfg,
                            &sorted[..len],
                            &mut self.clauses_e1,
                            &mut self.clauses_stack,
                            &mut self.stats.saw_tight,
                            &mut self.stats.non_tight_survivor,
                            self.deadline,
                            self.timed_out,
                        );
                        if out == LiftOutcome::NonTightSurvivor {
                            self.found_survivor.store(true, Ordering::Relaxed);
                        }
                    } else {
                        // Tree half (|C| <= s0): record minimal cover for canonical-parent lift tree
                        self.stats.tree_covers += 1;
                        self.stats
                            .tree_roots
                            .push(NodeKey::from_slice(&sorted[..len]));
                    }
                }
                chosen.truncate(start_len);
                return;
            }

            let rem = max_len - chosen.len();
            if rem == 0 {
                chosen.truncate(start_len);
                return;
            }

            let uncov = self.tbl.all_times.and_not(cov);

            // Fast irredundance pre-filter: any chosen element with a SINGLE private time
            // immediately forbids all candidates covering that time in one bitwise AND-NOT.
            let priv_all = cov.and_not(cov2);
            let mut multi_priv = [M::zero(); MAX_N];
            let mut n_multi = 0usize;
            for &c in chosen.iter() {
                let pc = self.tbl.cov[(c - 1) as usize].and(priv_all);
                if pc.is_single_bit() {
                    cand = cand.and_not(self.tbl.time_cands[pc.trailing_zeros()]);
                } else {
                    multi_priv[n_multi] = pc;
                    n_multi += 1;
                }
            }

            // Fast leaf when rem == 1: any valid final class must cover ALL bits of `uncov`!
            if rem == 1 {
                let mut valid = cand;
                uncov.for_each_bit(|ti| {
                    valid = valid.and(self.tbl.time_cands[ti]);
                });
                if !valid.is_zero() {
                    let mut sorted = [0u32; MAX_N];
                    let len = max_len;
                    valid.for_each_bit(|xi| {
                        if self.found_survivor.load(Ordering::Relaxed)
                            || self.timed_out.load(Ordering::Relaxed)
                        {
                            return;
                        }
                        let ax = self.tbl.cov[xi];
                        for k in 0..n_multi {
                            if multi_priv[k].and_not(ax).is_zero() {
                                return;
                            }
                        }
                        sorted[..len - 1].copy_from_slice(chosen);
                        sorted[len - 1] = (xi + 1) as u32;
                        sorted[..len].sort_unstable();
                        if self.tbl.is_canonical_cover(&sorted[..len]) {
                            self.stats.l1_covers += 1;
                            self.stats.l1_hash = self
                                .stats
                                .l1_hash
                                .wrapping_add(l1_tuple_hash128(self.cfg.p, &sorted[..len]));
                            self.stats.size_hist[len] += 1;
                            if len > self.s0 {
                                self.stats.census_covers += 1;
                                let out = close_census_cover(
                                    self.tbl,
                                    self.cfg,
                                    &sorted[..len],
                                    &mut self.clauses_e1,
                                    &mut self.clauses_stack,
                                    &mut self.stats.saw_tight,
                                    &mut self.stats.non_tight_survivor,
                                    self.deadline,
                                    self.timed_out,
                                );
                                if out == LiftOutcome::NonTightSurvivor {
                                    self.found_survivor.store(true, Ordering::Relaxed);
                                }
                            } else {
                                self.stats.tree_covers += 1;
                                self.stats
                                    .tree_roots
                                    .push(NodeKey::from_slice(&sorted[..len]));
                            }
                        }
                    });
                }
                chosen.truncate(start_len);
                return;
            }

            let uncov_cnt = uncov.count_ones();

            // Filter remaining candidates & build O(max_gain) counting histogram for top-rem bound.
            let mut filtered = M::zero();
            let mut gain_hist = [0u32; 64];
            let mut n_cand = 0usize;
            let mut union_cand = M::zero();
            let mut max_gain = 0usize;

            cand.for_each_bit(|xi| {
                let ax = self.tbl.cov[xi];
                let g = ax.and(uncov).count_ones() as usize;
                if g == 0 {
                    return;
                }
                for k in 0..n_multi {
                    if multi_priv[k].and_not(ax).is_zero() {
                        return;
                    }
                }
                filtered.set_bit(xi);
                union_cand = union_cand.or(ax);
                gain_hist[g] += 1;
                n_cand += 1;
                if g > max_gain {
                    max_gain = g;
                }
            });
            cand = filtered;

            if n_cand == 0 || uncov.and_not(union_cand) != M::zero() {
                chosen.truncate(start_len);
                return;
            }
            if (max_gain as u32) * (rem as u32) < uncov_cnt {
                chosen.truncate(start_len);
                return;
            }
            // Exact top-rem sum bound in O(max_gain)
            let mut top_sum = 0u32;
            let mut need = rem as u32;
            let mut g = max_gain;
            while g > 0 && need > 0 {
                let take = gain_hist[g].min(need);
                top_sum += take * (g as u32);
                need -= take;
                g -= 1;
            }
            if top_sum < uncov_cnt {
                chosen.truncate(start_len);
                return;
            }

            // Find MRV uncovered time + compute initial inverse-degree weights for (B)/(E) pruning
            let mut best_t = usize::MAX;
            let mut best_deg = u32::MAX;
            let mut forced_xi = usize::MAX;
            let mut t_weights = [0u64; 256];
            let mut total_w = 0u64;
            let do_wgain = self.use_wgain && rem >= 2 && n_cand > rem;
            const WSCALE: u64 = 1u64 << 16;

            uncov.for_each_bit(|ti| {
                let deg = self.tbl.time_cands[ti].and(cand).count_ones();
                if deg < best_deg {
                    best_deg = deg;
                    best_t = ti;
                    if deg == 1 {
                        forced_xi = self.tbl.time_cands[ti].and(cand).trailing_zeros();
                    }
                }
                if do_wgain && deg > 0 {
                    let w = WSCALE / (deg as u64);
                    t_weights[ti] = w;
                    total_w += w;
                }
            });

            if best_deg == 0 {
                chosen.truncate(start_len);
                return;
            }
            if best_deg == 1 {
                // Forced move!
                let x = (forced_xi + 1) as u32;
                if !self.preserves_irredundance(chosen, cov, cov2, forced_xi) {
                    chosen.truncate(start_len);
                    return;
                }
                let ax = self.tbl.cov[forced_xi];
                cov2 = cov2.or(cov.and(ax));
                cov = cov.or(ax);
                chosen.push(x);
                cand.clear_bit(forced_xi);
                cand = cand.and(self.compat_c1[forced_xi]);
                continue;
            }

            // Adaptive multi-round subgradient weighted-gain (B) & (E) pruning (rem >= 2)
            if do_wgain {
                let mut c_idx = [0u16; 256];
                let mut c_wg = [0u64; 256];
                let mut xi_to_pos = [0u16; 256];
                let mut nc = 0usize;
                cand.for_each_bit(|xi| {
                    let mut wg = 0u64;
                    self.tbl.cov[xi].and(uncov).for_each_bit(|ti| {
                        wg += t_weights[ti];
                    });
                    xi_to_pos[xi] = nc as u16;
                    c_idx[nc] = xi as u16;
                    c_wg[nc] = wg;
                    nc += 1;
                });

                let max_rounds: usize = if rem >= 3 { 7 } else { 3 };
                let mut eliminated = false;
                for round in 0..max_rounds {
                    let mut top_wg = [0u64; MAX_N];
                    let mut top_xi = [0usize; MAX_N];
                    for i in 0..nc {
                        let w = c_wg[i];
                        if w > top_wg[rem - 1] {
                            let mut pos = rem - 1;
                            while pos > 0 && w > top_wg[pos - 1] {
                                top_wg[pos] = top_wg[pos - 1];
                                top_xi[pos] = top_xi[pos - 1];
                                pos -= 1;
                            }
                            top_wg[pos] = w;
                            top_xi[pos] = c_idx[i] as usize;
                        }
                    }
                    let top_w_sum: u64 = top_wg[..rem].iter().sum();
                    if top_w_sum < total_w {
                        // Rule (B): even the top `rem` weighted gains cannot cover `total_w`!
                        chosen.truncate(start_len);
                        return;
                    }
                    // Rule (E): eliminate any candidate xi with gain + top_{rem-1} < total_w
                    let top_rm1_sum = top_w_sum - top_wg[rem - 1];
                    let min_need = total_w.saturating_sub(top_rm1_sum);
                    if min_need > 0 {
                        for i in 0..nc {
                            if c_wg[i] < min_need {
                                cand.clear_bit(c_idx[i] as usize);
                                eliminated = true;
                            }
                        }
                        if eliminated {
                            break;
                        }
                    }
                    if round + 1 == max_rounds {
                        break;
                    }
                    // Primal feasibility check on top `rem` candidates + Polyak subgradient step
                    let mut top_cov = M::zero();
                    for k in 0..rem {
                        top_cov = top_cov.or(self.tbl.cov[top_xi[k]]);
                    }
                    let missed = uncov.and_not(top_cov);
                    if missed.is_zero() {
                        // Top `rem` candidates cover `uncov` (LP-feasible); stop subgradient rounds
                        break;
                    }
                    let missed_cnt = missed.count_ones() as u64;
                    let gap = top_w_sum - total_w;
                    let delta = ((gap * 3) / (2 * missed_cnt) + 1).min(1u64 << 24);
                    total_w += delta * missed_cnt;
                    // Incremental gain update: only touch candidates covering `missed` times!
                    missed.for_each_bit(|ti| {
                        self.tbl.time_cands[ti].and(cand).for_each_bit(|xi| {
                            c_wg[xi_to_pos[xi] as usize] += delta;
                        });
                    });
                }
                if eliminated {
                    // Re-run loop to pick up newly forced unit propagations!
                    continue;
                }
            }

            // Branch on candidates covering `best_t`, ordered by descending gain
            let mut branch_cands = [0u16; 256];
            let mut branch_gains = [0u32; 256];
            let mut nb = 0usize;
            self.tbl.time_cands[best_t].and(cand).for_each_bit(|xi| {
                branch_cands[nb] = xi as u16;
                branch_gains[nb] = self.tbl.cov[xi].and(uncov).count_ones();
                nb += 1;
            });
            // Insertion sort by descending gain (nb is tiny)
            for i in 1..nb {
                let c_key = branch_cands[i];
                let g_key = branch_gains[i];
                let mut j = i;
                while j > 0 && branch_gains[j - 1] < g_key {
                    branch_cands[j] = branch_cands[j - 1];
                    branch_gains[j] = branch_gains[j - 1];
                    j -= 1;
                }
                branch_cands[j] = c_key;
                branch_gains[j] = g_key;
            }

            let mut rem_cand = cand;
            for i in 0..nb {
                if self.found_survivor.load(Ordering::Relaxed)
                    || self.timed_out.load(Ordering::Relaxed)
                {
                    break;
                }
                let xi = branch_cands[i] as usize;
                rem_cand.clear_bit(xi);
                let x = (xi + 1) as u32;
                let ax = self.tbl.cov[xi];
                let child_cov2 = cov2.or(cov.and(ax));
                let child_cov = cov.or(ax);
                let child_cand = rem_cand.and(self.compat_c1[xi]);
                chosen.push(x);
                self.dfs(chosen, child_cov, child_cov2, child_cand);
                chosen.pop();
            }

            chosen.truncate(start_len);
            return;
        }
    }
}

/// Depth-2 work item for balanced parallel cover enumeration.
struct CoverTask<M: BitMask> {
    c1: u32,
    chosen: Vec<u32>,
    cov: M,
    cov2: M,
    cand: M,
}

fn build_cover_tasks<M: BitMask>(tbl: &PrimeTables<M>, n: usize) -> Vec<CoverTask<M>> {
    let mut tasks = Vec::new();
    let cov0 = tbl.cov[0];
    let cov2_0 = M::zero();

    for c1_idx in 1..tbl.h {
        let c1 = (c1_idx + 1) as u32;
        let a1 = tbl.cov[c1_idx];
        // Check irredundance of {1, c1}
        let cov1 = cov0.or(a1);
        let cov2_1 = cov2_0.or(cov0.and(a1));
        let priv1 = cov1.and_not(cov2_1);
        if cov0.and(priv1).is_zero() || a1.and(priv1).is_zero() {
            continue;
        }
        // Build initial candidate set for this c1:
        // z > c1, ratio[z][1] >= c1, ratio[c1][z] >= c1, ratio[z][c1] >= c1
        let mut cand1 = M::zero();
        let row_c1 = c1_idx * tbl.h;
        for zi in (c1_idx + 1)..tbl.h {
            if tbl.ratio[zi * tbl.h] as u32 >= c1
                && tbl.ratio[row_c1 + zi] as u32 >= c1
                && tbl.ratio[zi * tbl.h + c1_idx] as u32 >= c1
            {
                cand1.set_bit(zi);
            }
        }
        if cov1 == tbl.all_times || n <= 2 || cand1.is_zero() {
            tasks.push(CoverTask {
                c1,
                chosen: vec![1, c1],
                cov: cov1,
                cov2: cov2_1,
                cand: cand1,
            });
            continue;
        }
        // Split small c1 branches one level deeper via MRV for smooth 4-thread load balance
        if c1 <= 12 {
            let uncov = tbl.all_times.and_not(cov1);
            let mut best_t = usize::MAX;
            let mut best_deg = u32::MAX;
            uncov.for_each_bit(|ti| {
                let d = tbl.time_cands[ti].and(cand1).count_ones();
                if d < best_deg {
                    best_deg = d;
                    best_t = ti;
                }
            });
            if best_deg == 0 {
                continue;
            }
            let mut rem_cand = cand1;
            tbl.time_cands[best_t].and(cand1).for_each_bit(|xi| {
                rem_cand.clear_bit(xi);
                let ax = tbl.cov[xi];
                let c_cov = cov1.or(ax);
                let c_cov2 = cov2_1.or(cov1.and(ax));
                let priv_c = c_cov.and_not(c_cov2);
                if cov0.and(priv_c).is_zero()
                    || a1.and(priv_c).is_zero()
                    || ax.and(priv_c).is_zero()
                {
                    return;
                }
                let row_x = xi * tbl.h;
                let mut child_cand = M::zero();
                rem_cand.for_each_bit(|zi| {
                    if tbl.ratio[row_x + zi] as u32 >= c1
                        && tbl.ratio[zi * tbl.h + xi] as u32 >= c1
                    {
                        child_cand.set_bit(zi);
                    }
                });
                tasks.push(CoverTask {
                    c1,
                    chosen: vec![1, c1, (xi + 1) as u32],
                    cov: c_cov,
                    cov2: c_cov2,
                    cand: child_cand,
                });
            });
        } else {
            tasks.push(CoverTask {
                c1,
                chosen: vec![1, c1],
                cov: cov1,
                cov2: cov2_1,
                cand: cand1,
            });
        }
    }
    tasks
}

// ============================================================================
// Phase 2: Tree Half (|C| <= s0) — Canonical-Parent Dyadic Lift Tree
// ============================================================================

/// Dynamic bitset over the `num_cands` valid folded `p`-unit residues `y in 1..(M_next/2)`.
#[derive(Clone)]
struct DynBits {
    words: Vec<u64>,
}

impl DynBits {
    fn zeros(n_words: usize) -> Self {
        Self {
            words: vec![0u64; n_words],
        }
    }
    fn all_ones(n_bits: usize) -> Self {
        let n_words = (n_bits + 63) / 64;
        let mut words = vec![u64::MAX; n_words];
        if n_bits % 64 != 0 {
            words[n_words - 1] = (1u64 << (n_bits % 64)) - 1;
        }
        Self { words }
    }
    #[inline]
    fn set(&mut self, i: usize) {
        self.words[i >> 6] |= 1u64 << (i & 63);
    }
    #[inline]
    fn is_zero(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }
    #[inline]
    fn and_assign(&mut self, other: &DynBits) {
        for (a, &b) in self.words.iter_mut().zip(other.words.iter()) {
            *a &= b;
        }
    }
    #[inline]
    fn intersects(&self, other: &DynBits) -> bool {
        self.words
            .iter()
            .zip(other.words.iter())
            .any(|(&a, &b)| (a & b) != 0)
    }
    fn for_each_bit(&self, mut f: impl FnMut(usize)) {
        for (wi, &w0) in self.words.iter().enumerate() {
            let mut w = w0;
            let base = wi * 64;
            while w != 0 {
                let b = w.trailing_zeros() as usize;
                f(base + b);
                w &= w - 1;
            }
        }
    }
}

/// Precomputed odd-time coverage tables for lazy free-coordinate completion at level `e >= 1`
/// (modulus `two_m = 2^e * p`, `m = 2^{e-1} * p`).
struct LevelFreeTable {
    /// Valid folded `p`-unit residues `y in 1..m` (`p ∤ y`).
    cands: Vec<u32>,
    /// Odd times checked at this level: `{1, 3, ..., m-1}` plus `{p}` when `e == 1`.
    odd_times: Vec<u32>,
    /// `time_cands[ti]` = bitset of candidate indices covering `odd_times[ti]`.
    time_cands: Vec<DynBits>,
    /// Maximum number of odd times any single candidate covers.
    max_odd_cov: usize,
    /// `cand_times[ci]` = list of odd-time indices covered by `cands[ci]`.
    cand_times: Vec<Vec<u16>>,
}

impl LevelFreeTable {
    fn new(n: usize, p: u32, e: u32) -> Self {
        let m = p << (e - 1);
        let two_m = m << 1;
        let mut cands = Vec::with_capacity(m as usize);
        for y in 1..m {
            if y % p != 0 {
                cands.push(y);
            }
        }
        let mut odd_times = Vec::with_capacity((m / 2 + 2) as usize);
        let mut t = 1u32;
        while t < m {
            odd_times.push(t);
            t += 2;
        }
        if e == 1 {
            odd_times.push(p); // half-period time 1/2
        }
        let n_cands = cands.len();
        let n_words = (n_cands + 63) / 64;
        let mut time_cands = vec![DynBits::zeros(n_words); odd_times.len()];
        let mut cand_times = vec![Vec::new(); n_cands];
        let mut max_odd_cov = 0usize;
        for (ci, &y) in cands.iter().enumerate() {
            let mut cnt = 0usize;
            for (ti, &t_odd) in odd_times.iter().enumerate() {
                let cov = if e == 1 && t_odd == p {
                    (y & 1) == 0
                } else {
                    covers_time(n as u32, t_odd, two_m, y)
                };
                if cov {
                    time_cands[ti].set(ci);
                    cand_times[ci].push(ti as u16);
                    cnt += 1;
                }
            }
            if cnt > max_odd_cov {
                max_odd_cov = cnt;
            }
        }
        Self {
            cands,
            odd_times,
            time_cands,
            max_odd_cov,
            cand_times,
        }
    }
}

/// Minimal cover enumeration of `uncov_times` using `<= f` candidates from `ft.cands`.
/// Calls `on_cover(chosen_y)` for each minimal cover `Y` (elements in `1..m`).
fn cover_uncov_times(
    ft: &LevelFreeTable,
    uncov: &[usize],
    f: usize,
    chosen: &mut Vec<u32>,
    forbidden: &mut Vec<bool>,
    on_cover: &mut impl FnMut(&[u32]) -> bool,
) -> bool {
    if uncov.is_empty() {
        return on_cover(chosen);
    }
    if f == 0 {
        return true;
    }
    if uncov.len() > f * ft.max_odd_cov {
        return true;
    }
    if f == 1 {
        // Intersect time_cands for all uncovered times!
        let mut inter = ft.time_cands[uncov[0]].clone();
        for &ti in &uncov[1..] {
            inter.and_assign(&ft.time_cands[ti]);
            if inter.is_zero() {
                return true;
            }
        }
        let mut keep_going = true;
        inter.for_each_bit(|ci| {
            if keep_going && !forbidden[ci] {
                chosen.push(ft.cands[ci]);
                keep_going = on_cover(chosen);
                chosen.pop();
            }
        });
        return keep_going;
    }

    // Pick MRV uncovered time with fewest non-forbidden candidates
    let mut best_ti = uncov[0];
    let mut best_cands: Vec<usize> = Vec::new();
    let mut best_deg = usize::MAX;
    let mut cur_cands = Vec::new();
    for &ti in uncov {
        cur_cands.clear();
        ft.time_cands[ti].for_each_bit(|ci| {
            if !forbidden[ci] {
                cur_cands.push(ci);
            }
        });
        if cur_cands.is_empty() {
            return true;
        }
        if cur_cands.len() < best_deg {
            best_deg = cur_cands.len();
            best_ti = ti;
            best_cands.clone_from(&cur_cands);
            if best_deg == 1 {
                break;
            }
        }
    }
    let _ = best_ti;

    // Order candidates by how many uncovered times they hit (descending)
    let mut scored: Vec<(usize, usize)> = best_cands
        .into_iter()
        .map(|ci| {
            let mut hit = 0usize;
            for &ti in uncov {
                if ft.cand_times[ci].binary_search(&(ti as u16)).is_ok() {
                    hit += 1;
                }
            }
            (hit, ci)
        })
        .collect();
    scored.sort_unstable_by(|a, b| b.0.cmp(&a.0));

    let mut pushed_forb = Vec::new();
    let mut next_uncov = Vec::with_capacity(uncov.len());
    for (_, ci) in scored {
        forbidden[ci] = true;
        pushed_forb.push(ci);
        next_uncov.clear();
        for &ti in uncov {
            if ft.cand_times[ci].binary_search(&(ti as u16)).is_err() {
                next_uncov.push(ti);
            }
        }
        chosen.push(ft.cands[ci]);
        let ok = cover_uncov_times(ft, &next_uncov, f - 1, chosen, forbidden, on_cover);
        chosen.pop();
        if !ok {
            for idx in pushed_forb {
                forbidden[idx] = false;
            }
            return false;
        }
    }
    for idx in pushed_forb {
        forbidden[idx] = false;
    }
    true
}

/// Lifts a partial node `x` (`|x| = s < n`, `f = n - s >= 1`) from `m = 2^{e-1} p` to `2m = 2^e p`,
/// pruning branches whose definitely-uncovered odd times cannot be covered by `<= f` free coordinates,
/// and emitting all minimal completed nodes `Z = X' ∪ Y` (`|Z| <= n`) to `on_node`.
fn lift_partial_node(
    cfg: &LiftCfg,
    ft: &LevelFreeTable,
    e: u32,
    x: &[u32],
    deadline: Option<Instant>,
    timed_out: &AtomicBool,
    on_node: &mut impl FnMut(&[u32]) -> bool,
) -> bool {
    let s = x.len();
    let f = cfg.n - s;
    let m = cfg.p << (e - 1);
    let two_m = m << 1;

    // Build per-odd-time (pos_mask, neg_mask) over the s variables of x via zero-division additive stepping
    let n_times = ft.odd_times.len();
    let mut t_pos = vec![0u32; n_times];
    let mut t_neg = vec![0u32; n_times];
    let mut init_uncov = Vec::new();
    let k32 = (cfg.n + 1) as u32;
    let thresh = (two_m - 1) / k32;
    let hi_thresh = m - thresh;
    let n_regular = if e == 1 { n_times - 1 } else { n_times };

    for (i, &xi_raw) in x.iter().enumerate() {
        let bit = 1u32 << i;
        let xi = if xi_raw >= two_m { xi_raw % two_m } else { xi_raw };
        let step = {
            let st = xi + xi;
            if st >= two_m { st - two_m } else { st }
        };
        let mut r = xi;
        for ti in 0..n_regular {
            let d = if r <= m { r } else { two_m - r };
            if d <= thresh {
                t_neg[ti] |= bit;
            } else if d >= hi_thresh {
                t_pos[ti] |= bit;
            }
            r += step;
            if r >= two_m {
                r -= two_m;
            }
        }
        if e == 1 {
            // Half-period time t_odd == p
            if (xi & 1) == 0 {
                t_neg[n_regular] |= bit;
            } else {
                t_pos[n_regular] |= bit;
            }
        }
    }
    for ti in 0..n_times {
        if (t_pos[ti] | t_neg[ti]) == 0 {
            init_uncov.push(ti);
        }
    }

    if init_uncov.len() > f * ft.max_odd_cov {
        return true;
    }

    // For f == 1, maintain exact intersection of free_cands across all definitely-uncovered times
    let init_free = if f == 1 {
        let mut fc = DynBits::all_ones(ft.cands.len());
        for &ti in &init_uncov {
            fc.and_assign(&ft.time_cands[ti]);
            if fc.is_zero() {
                return true;
            }
        }
        Some(fc)
    } else {
        None
    };

    // Active times: those with (pos | neg) != 0
    let active_times: Vec<usize> = (0..n_times)
        .filter(|&ti| (t_pos[ti] | t_neg[ti]) != 0)
        .collect();

    let mut chosen_y = Vec::with_capacity(f);
    let mut forbidden = vec![false; ft.cands.len()];
    let mut z_buf = [0u32; MAX_N];
    let mut lift_steps = 0u64;

    fn dfs_lift(
        s: usize,
        f: usize,
        m: u32,
        x: &[u32],
        ft: &LevelFreeTable,
        t_pos: &[u32],
        t_neg: &[u32],
        active_times: &[usize],
        assigned: u32,
        val: u32,
        uncov: &mut Vec<usize>,
        free_cands: Option<&DynBits>,
        chosen_y: &mut Vec<u32>,
        forbidden: &mut Vec<bool>,
        z_buf: &mut [u32; MAX_N],
        lift_steps: &mut u64,
        deadline: Option<Instant>,
        timed_out: &AtomicBool,
        on_node: &mut impl FnMut(&[u32]) -> bool,
    ) -> bool {
        *lift_steps += 1;
        if (*lift_steps & 4095) == 0 {
            if timed_out.load(Ordering::Relaxed) {
                return false;
            }
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    timed_out.store(true, Ordering::Relaxed);
                    return false;
                }
            }
        }
        let all_vars = (1u32 << s) - 1;
        let unassigned = all_vars & !assigned;
        let saved_uncov_len = uncov.len();

        // Partition active_times into: satisfied (drop), newly uncovered (push once to uncov),
        // and still-active (pass down to children so no time is ever double-counted!).
        let mut next_active = Vec::with_capacity(active_times.len());
        let mut local_free: Option<DynBits> = None;
        let mut best_var = 0u32;
        let mut best_len = u32::MAX;
        let mut best_prefer_one = true;

        for &ti in active_times {
            let pos = t_pos[ti];
            let neg = t_neg[ti];
            if ((val & pos) | ((assigned & !val) & neg)) != 0 {
                continue; // satisfied by X' -> drop from next_active
            }
            let rem_pos = pos & unassigned;
            let rem_neg = neg & unassigned;
            let rem = rem_pos | rem_neg;
            if rem == 0 {
                // Newly uncovered by X'! Added ONCE and dropped from next_active.
                uncov.push(ti);
                if uncov.len() > f * ft.max_odd_cov {
                    uncov.truncate(saved_uncov_len);
                    return true;
                }
                if f == 1 {
                    if local_free.is_none() {
                        local_free = Some(free_cands.unwrap().clone());
                    }
                    let fc = local_free.as_mut().unwrap();
                    fc.and_assign(&ft.time_cands[ti]);
                    if fc.is_zero() {
                        uncov.truncate(saved_uncov_len);
                        return true;
                    }
                }
            } else {
                next_active.push(ti);
                let len = rem.count_ones();
                if len < best_len {
                    best_len = len;
                    let bit = rem & rem.wrapping_neg();
                    best_var = bit;
                    best_prefer_one = (rem_pos & bit) != 0;
                }
            }
        }

        // Quick pairwise-disjointness bound for f >= 2 when uncov has grown
        if f >= 2 && uncov.len() > f && uncov.len() > saved_uncov_len {
            // Greedy independent set of uncovered times (at most f+1)
            let mut indep: [usize; MAX_N] = [0; MAX_N];
            let mut n_ind = 0usize;
            for &ti in uncov.iter() {
                let mut disj = true;
                for &tj in &indep[..n_ind] {
                    if ft.time_cands[ti].intersects(&ft.time_cands[tj]) {
                        disj = false;
                        break;
                    }
                }
                if disj {
                    indep[n_ind] = ti;
                    n_ind += 1;
                    if n_ind > f {
                        uncov.truncate(saved_uncov_len);
                        return true;
                    }
                }
            }
        }

        let cur_free = local_free.as_ref().or(free_cands);

        if assigned == all_vars {
            // Leaf of X' lift! Build X' and complete with minimal Y covering uncov
            for i in 0..s {
                z_buf[i] = if ((val >> i) & 1) != 0 { m - x[i] } else { x[i] };
            }
            let ok = if uncov.is_empty() {
                on_node(&z_buf[..s])
            } else if f == 1 {
                let mut keep = true;
                cur_free.unwrap().for_each_bit(|ci| {
                    if keep {
                        z_buf[s] = ft.cands[ci];
                        keep = on_node(&z_buf[..s + 1]);
                    }
                });
                keep
            } else {
                chosen_y.clear();
                cover_uncov_times(ft, uncov, f, chosen_y, forbidden, &mut |y_slice| {
                    let tot = s + y_slice.len();
                    z_buf[s..tot].copy_from_slice(y_slice);
                    on_node(&z_buf[..tot])
                })
            };
            uncov.truncate(saved_uncov_len);
            return ok;
        }

        if best_var == 0 {
            best_var = unassigned & unassigned.wrapping_neg();
            best_prefer_one = false;
        }

        // Branch on satisfying the tightest active time first!
        let first_val = if best_prefer_one {
            val | best_var
        } else {
            val
        };
        let second_val = if best_prefer_one {
            val
        } else {
            val | best_var
        };

        let ok1 = dfs_lift(
            s,
            f,
            m,
            x,
            ft,
            t_pos,
            t_neg,
            &next_active,
            assigned | best_var,
            first_val,
            uncov,
            cur_free,
            chosen_y,
            forbidden,
            z_buf,
            lift_steps,
            deadline,
            timed_out,
            on_node,
        );
        if !ok1 {
            uncov.truncate(saved_uncov_len);
            return false;
        }
        let ok2 = dfs_lift(
            s,
            f,
            m,
            x,
            ft,
            t_pos,
            t_neg,
            &next_active,
            assigned | best_var,
            second_val,
            uncov,
            cur_free,
            chosen_y,
            forbidden,
            z_buf,
            lift_steps,
            deadline,
            timed_out,
            on_node,
        );
        uncov.truncate(saved_uncov_len);
        ok2
    }

    dfs_lift(
        s,
        f,
        m,
        x,
        ft,
        &t_pos,
        &t_neg,
        &active_times,
        0,
        0,
        &mut init_uncov,
        init_free.as_ref(),
        &mut chosen_y,
        &mut forbidden,
        &mut z_buf,
        &mut lift_steps,
        deadline,
        timed_out,
        on_node,
    )
}

/// Runs the level-by-level canonical-parent dyadic lift tree on all `tree_roots` (`|C| <= s0`).
fn run_tree_half(
    cfg: &LiftCfg,
    wshift: &WShiftTable,
    mut roots: Vec<NodeKey>,
    threads: usize,
    deadline: Option<Instant>,
    timed_out: &AtomicBool,
    found_survivor: &AtomicBool,
    level_counts: &mut Vec<usize>,
) -> (LiftOutcome, Option<Vec<u32>>) {
    // Deduplicate level-0 roots
    roots.sort_unstable();
    roots.dedup();
    level_counts.push(roots.len());
    if roots.is_empty() {
        return (LiftOutcome::Closed, None);
    }

    let mut saw_tight = false;
    let mut cur_nodes = roots;

    for e in 1..=cfg.max_e {
        if found_survivor.load(Ordering::Relaxed) || timed_out.load(Ordering::Relaxed) {
            break;
        }
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                timed_out.store(true, Ordering::Relaxed);
                break;
            }
        }
        if cur_nodes.is_empty() {
            break;
        }

        let has_partial = cur_nodes.iter().any(|k| (k.len as usize) < cfg.n);
        let free_tbl = if has_partial {
            Some(LevelFreeTable::new(cfg.n, cfg.p, e))
        } else {
            None
        };

        let m_prev = cfg.p << (e - 1);
        let m_next = m_prev << 1;
        let next_idx = AtomicUsize::new(0);
        let n_nodes = cur_nodes.len();
        let any_tight = AtomicBool::new(false);
        let surv_mutex: Mutex<Option<Vec<u32>>> = Mutex::new(None);
        let shard_sets: Mutex<Vec<HashSet<NodeKey>>> = Mutex::new(Vec::new());

        let n_workers = threads.min(n_nodes).max(1);
        thread::scope(|sc| {
            for _ in 0..n_workers {
                let nodes_ref = &cur_nodes;
                let ft_ref = free_tbl.as_ref();
                let next_idx_ref = &next_idx;
                let any_tight_ref = &any_tight;
                let surv_ref = &surv_mutex;
                let shard_ref = &shard_sets;
                sc.spawn(move || {
                    let mut local_next: HashSet<NodeKey> = HashSet::new();
                    let mut clauses_buf: Vec<Clause> = Vec::with_capacity(512);
                    loop {
                        if found_survivor.load(Ordering::Relaxed)
                            || timed_out.load(Ordering::Relaxed)
                        {
                            break;
                        }
                        let idx = next_idx_ref.fetch_add(1, Ordering::Relaxed);
                        if idx >= n_nodes {
                            break;
                        }
                        if (idx & 63) == 0 {
                            if let Some(dl) = deadline {
                                if Instant::now() >= dl {
                                    timed_out.store(true, Ordering::Relaxed);
                                    break;
                                }
                            }
                        }
                        let node = &nodes_ref[idx];
                        let s = node.len as usize;
                        let mut clauses_e2_buf: Vec<Clause> = Vec::with_capacity(256);
                        let mut handle_z = |z: &[u32]| -> bool {
                            if wshift.closes(cfg.n, e, z) {
                                return true;
                            }
                            if z.len() == cfg.n {
                                if !cfg.strict_parity
                                    && m_next >= cfg.q0
                                    && is_tight_orbit_mod_q(z, m_next, e)
                                {
                                    any_tight_ref.store(true, Ordering::Relaxed);
                                    return true;
                                }
                                if e == cfg.max_e {
                                    if is_tight_orbit_mod_q(z, m_next, e) {
                                        any_tight_ref.store(true, Ordering::Relaxed);
                                        return true;
                                    }
                                    let mut guard = surv_ref.lock().unwrap();
                                    if guard.is_none() {
                                        *guard = Some(z.to_vec());
                                    }
                                    found_survivor.store(true, Ordering::Relaxed);
                                    return false;
                                }
                                // Fast lookahead filter at e == 1: avoid canonicalizing & hashing
                                // full-size nodes that have 0 witness-free lifts at e == 2!
                                if e == 1 {
                                    let mut has_child = false;
                                    generate_full_lifts_ge2(
                                        cfg.n,
                                        m_next,
                                        z,
                                        &mut clauses_e2_buf,
                                        |w2| {
                                            if !wshift.closes(cfg.n, 2, w2) {
                                                has_child = true;
                                                return false; // found at least 1 surviving child!
                                            }
                                            true
                                        },
                                    );
                                    if !has_child {
                                        return true;
                                    }
                                }
                            } else if e == cfg.max_e {
                                // Partial node survived all the way to max_e -> conservative survivor
                                let mut guard = surv_ref.lock().unwrap();
                                if guard.is_none() {
                                    *guard = Some(z.to_vec());
                                }
                                found_survivor.store(true, Ordering::Relaxed);
                                return false;
                            }
                            let canon = canonical_orbit_mod_m(z, m_next, e);
                            local_next.insert(canon);
                            true
                        };

                        if s == cfg.n {
                            if e == 1 {
                                // Should only occur if s0 == n (pure-tree mode)
                                lift_partial_node(
                                    cfg,
                                    ft_ref.unwrap(),
                                    e,
                                    node.as_slice(),
                                    deadline,
                                    timed_out,
                                    &mut handle_z,
                                );
                            } else {
                                generate_full_lifts_ge2(
                                    cfg.n,
                                    m_prev,
                                    node.as_slice(),
                                    &mut clauses_buf,
                                    handle_z,
                                );
                            }
                        } else {
                            lift_partial_node(
                                cfg,
                                ft_ref.unwrap(),
                                e,
                                node.as_slice(),
                                deadline,
                                timed_out,
                                &mut handle_z,
                            );
                        }
                    }
                    shard_ref.lock().unwrap().push(local_next);
                });
            }
        });

        if any_tight.load(Ordering::Relaxed) {
            saw_tight = true;
        }
        if found_survivor.load(Ordering::Relaxed) {
            let ex = surv_mutex.into_inner().unwrap();
            return (LiftOutcome::NonTightSurvivor, ex);
        }
        if timed_out.load(Ordering::Relaxed) {
            return (LiftOutcome::TimedOut, None);
        }

        // Merge deduplicated canonical orbits for next level
        let mut merged: HashSet<NodeKey> = HashSet::new();
        for set in shard_sets.into_inner().unwrap() {
            merged.extend(set);
        }
        cur_nodes = merged.into_iter().collect();
        cur_nodes.sort_unstable();
        level_counts.push(cur_nodes.len());
    }

    if timed_out.load(Ordering::Relaxed) {
        (LiftOutcome::TimedOut, None)
    } else if saw_tight {
        (LiftOutcome::TightOnly, None)
    } else {
        (LiftOutcome::Closed, None)
    }
}

// ============================================================================
// Top-level Hybrid Solver Driver
// ============================================================================

struct HybridResult {
    verdict: &'static str,
    wall_ms: f64,
    phase1_ms: f64,
    phase2_ms: f64,
    cover_nodes: u64,
    l1_covers: u64,
    l1_hash: u128,
    census_covers: u64,
    tree_covers: u64,
    work_items: usize,
    total_work_items: usize,
    size_hist: [u64; MAX_N + 1],
    tree_levels: Vec<usize>,
    example_survivor: Option<Vec<u32>>,
}

fn solve_hybrid_with_mask<M: BitMask>(
    cfg: LiftCfg,
    s0: usize,
    threads: usize,
    timeout_ms: Option<u64>,
    shard: (usize, usize),
    use_wgain: bool,
) -> HybridResult {
    let t0 = Instant::now();
    let deadline = timeout_ms.map(|ms| t0 + Duration::from_millis(ms));
    let timed_out = AtomicBool::new(false);
    let found_survivor = AtomicBool::new(false);

    let tbl = PrimeTables::<M>::new(cfg.n, cfg.p);
    let all_tasks = build_cover_tasks(&tbl, cfg.n);
    let total_work_items = all_tasks.len();
    let (shard_idx, shard_total) = shard;
    let tasks: Vec<CoverTask<M>> = if shard_total <= 1 {
        all_tasks
    } else {
        all_tasks
            .into_iter()
            .enumerate()
            .filter_map(|(idx, t)| if idx % shard_total == shard_idx { Some(t) } else { None })
            .collect()
    };
    let work_items = tasks.len();
    if std::env::var("LR_SHARD_INFO").is_ok() || shard_total > 1 {
        eprintln!("SHARD {shard_idx}/{shard_total}: {work_items} of {total_work_items} work items");
    }

    let next_task = AtomicUsize::new(0);
    let n_tasks = tasks.len();
    let worker_results: Mutex<Vec<WorkerStats>> = Mutex::new(Vec::new());

    let n_workers = threads.min(n_tasks.max(1)).max(1);
    thread::scope(|sc| {
        for _ in 0..n_workers {
            let tbl_ref = &tbl;
            let tasks_ref = &tasks;
            let next_ref = &next_task;
            let out_ref = &worker_results;
            let to_ref = &timed_out;
            let fs_ref = &found_survivor;
            sc.spawn(move || {
                let mut stats = WorkerStats::new();
                let mut ctx = DfsCtx {
                    tbl: tbl_ref,
                    cfg: &cfg,
                    s0,
                    use_wgain,
                    c1: 0,
                    compat_c1: vec![M::zero(); tbl_ref.h],
                    stats: &mut stats,
                    clauses_e1: Vec::with_capacity(tbl_ref.h),
                    clauses_stack: vec![Vec::with_capacity(512); (cfg.max_e as usize) + 1],
                    deadline,
                    timed_out: to_ref,
                    found_survivor: fs_ref,
                };
                let mut chosen = Vec::with_capacity(cfg.n);
                loop {
                    if fs_ref.load(Ordering::Relaxed) || to_ref.load(Ordering::Relaxed) {
                        break;
                    }
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= n_tasks {
                        break;
                    }
                    let task = &tasks_ref[idx];
                    if task.c1 != ctx.c1 {
                        ctx.c1 = task.c1;
                        tbl_ref.fill_compat_for_c1(task.c1, &mut ctx.compat_c1);
                    }
                    chosen.clear();
                    chosen.extend_from_slice(&task.chosen);
                    ctx.dfs(&mut chosen, task.cov, task.cov2, task.cand);
                }
                out_ref.lock().unwrap().push(stats);
            });
        }
    });

    let phase1_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let mut cover_nodes = 0u64;
    let mut l1_covers = 0u64;
    let mut l1_hash = 0u128;
    let mut census_covers = 0u64;
    let mut tree_covers = 0u64;
    let mut size_hist = [0u64; MAX_N + 1];
    let mut saw_tight = false;
    let mut example_survivor: Option<Vec<u32>> = None;
    let mut tree_roots: Vec<NodeKey> = Vec::new();

    for st in worker_results.into_inner().unwrap() {
        cover_nodes += st.cover_nodes;
        l1_covers += st.l1_covers;
        l1_hash = l1_hash.wrapping_add(st.l1_hash);
        census_covers += st.census_covers;
        tree_covers += st.tree_covers;
        for i in 0..=MAX_N {
            size_hist[i] += st.size_hist[i];
        }
        saw_tight |= st.saw_tight;
        if example_survivor.is_none() {
            example_survivor = st.non_tight_survivor;
        }
        tree_roots.extend(st.tree_roots);
    }

    let mut tree_levels = Vec::new();
    let t_p2 = Instant::now();
    if !found_survivor.load(Ordering::Relaxed) && !timed_out.load(Ordering::Relaxed) {
        let (tree_out, tree_surv) = run_tree_half(
            &cfg,
            &tbl.wshift,
            tree_roots,
            threads,
            deadline,
            &timed_out,
            &found_survivor,
            &mut tree_levels,
        );
        match tree_out {
            LiftOutcome::TightOnly => saw_tight = true,
            LiftOutcome::NonTightSurvivor => {
                if example_survivor.is_none() {
                    example_survivor = tree_surv;
                }
            }
            LiftOutcome::Closed | LiftOutcome::TimedOut => {}
        }
    }
    let phase2_ms = t_p2.elapsed().as_secs_f64() * 1000.0;
    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let verdict = if found_survivor.load(Ordering::Relaxed) {
        "SURVIVOR"
    } else if timed_out.load(Ordering::Relaxed) {
        "TIMEOUT"
    } else if saw_tight {
        "TIGHT"
    } else {
        "EMPTY"
    };

    HybridResult {
        verdict,
        wall_ms,
        phase1_ms,
        phase2_ms,
        cover_nodes,
        l1_covers,
        l1_hash,
        census_covers,
        tree_covers,
        work_items,
        total_work_items,
        size_hist,
        tree_levels,
        example_survivor,
    }
}

#[allow(clippy::too_many_arguments)]
fn solve_hybrid_full(
    n: usize,
    p: u32,
    max_e: u32,
    s0: usize,
    q0: u32,
    strict_parity: bool,
    threads: usize,
    timeout_ms: Option<u64>,
    shard: (usize, usize),
    use_wgain: bool,
) -> HybridResult {
    assert!(n >= 2 && n <= MAX_N, "n={n} out of range 2..={MAX_N}");
    assert!(p >= 3 && (p & 1) == 1 && is_prime(p), "p={p} must be an odd prime");
    let cfg = LiftCfg {
        n,
        p,
        max_e,
        q0,
        strict_parity,
    };
    let h = ((p - 1) / 2) as usize;
    if h <= 128 {
        solve_hybrid_with_mask::<u128>(cfg, s0, threads, timeout_ms, shard, use_wgain)
    } else if h <= 256 {
        solve_hybrid_with_mask::<Mask256>(cfg, s0, threads, timeout_ms, shard, use_wgain)
    } else {
        panic!("p={p} exceeds supported max prime 513 (h={h} > 256)");
    }
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
fn solve_hybrid(
    n: usize,
    p: u32,
    max_e: u32,
    s0: usize,
    q0: u32,
    strict_parity: bool,
    threads: usize,
    timeout_ms: Option<u64>,
) -> HybridResult {
    solve_hybrid_full(n, p, max_e, s0, q0, strict_parity, threads, timeout_ms, (0, 1), true)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!(
            "Usage: lr_hybrid <n> <p> [--threads T] [--timeout-ms MS] [--max-e E] [--s0 S0] [--q0 Q0] [--shard i/N] [--no-wgain] [--strict-parity] [--verbose]"
        );
        std::process::exit(2);
    }
    let n: usize = args[1].parse().expect("invalid n");
    let p: u32 = args[2].parse().expect("invalid p");

    let mut threads: usize = 4;
    let mut timeout_ms: Option<u64> = None;
    let mut max_e: u32 = if p <= 256 { 6 } else { 5 };
    let mut s0: usize = n - 1;
    let mut q0: u32 = (n as u32) * ((n as u32) + 1) + 1;
    let mut strict_parity = false;
    let mut use_wgain = true;
    let mut shard: (usize, usize) = env::var("LR_SHARD")
        .ok()
        .map(|s| parse_shard_spec(&s))
        .unwrap_or((0, 1));
    let mut verbose = false;

    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => {
                i += 1;
                threads = args[i].parse::<usize>().expect("invalid --threads").max(1);
            }
            "--timeout-ms" => {
                i += 1;
                timeout_ms = Some(args[i].parse().expect("invalid --timeout-ms"));
            }
            "--max-e" => {
                i += 1;
                max_e = args[i].parse().expect("invalid --max-e");
            }
            "--s0" => {
                i += 1;
                s0 = args[i].parse().expect("invalid --s0");
            }
            "--q0" => {
                i += 1;
                q0 = args[i].parse().expect("invalid --q0");
            }
            "--shard" => {
                i += 1;
                shard = parse_shard_spec(&args[i]);
            }
            "--no-wgain" => {
                use_wgain = false;
            }
            "--strict-parity" => {
                strict_parity = true;
            }
            "--verbose" => {
                verbose = true;
            }
            other => {
                eprintln!("Unknown flag: {other}");
                std::process::exit(2);
            }
        }
        i += 1;
    }

    let res = solve_hybrid_full(
        n,
        p,
        max_e,
        s0,
        q0,
        strict_parity,
        threads,
        timeout_ms,
        shard,
        use_wgain,
    );

    if verbose {
        let hist_str: Vec<String> = (1..=n)
            .filter(|&s| res.size_hist[s] > 0)
            .map(|s| format!("s{s}:{}", res.size_hist[s]))
            .collect();
        eprintln!(
            "HYBRID n={} (k={}) p={} s0={} max_e={} q0={} shard={}/{} verdict={} time={:.2}ms (p1={:.2}ms p2={:.2}ms) nodes={} l1={} l1_hash={:032x} (cens={} tree={}) hist=[{}] tree_levels={:?}",
            n,
            n + 1,
            p,
            s0,
            max_e,
            q0,
            shard.0,
            shard.1,
            res.verdict,
            res.wall_ms,
            res.phase1_ms,
            res.phase2_ms,
            res.cover_nodes,
            res.l1_covers,
            res.l1_hash,
            res.census_covers,
            res.tree_covers,
            hist_str.join(","),
            res.tree_levels,
        );
        if let Some(ref ex) = res.example_survivor {
            eprintln!("  example survivor: {:?}", ex);
        }
    }

    // Machine-readable JSON line parsed by scripts/bench_vs_silver.py and tools/fleet/*.py
    println!(
        "{{\"verdict\":\"{}\",\"wall_ms\":{:.2},\"cover_nodes\":{},\"l1_covers\":{},\"l1_hash\":\"{:032x}\",\"census_covers\":{},\"tree_covers\":{},\"work_items\":{},\"total_work_items\":{},\"phase1_ms\":{:.2},\"phase2_ms\":{:.2},\"survivors\":{}}}",
        res.verdict,
        res.wall_ms,
        res.cover_nodes,
        res.l1_covers,
        res.l1_hash,
        res.census_covers,
        res.tree_covers,
        res.work_items,
        res.total_work_items,
        res.phase1_ms,
        res.phase2_ms,
        if res.verdict == "SURVIVOR" { 1 } else { 0 }
    );
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_wshift_and_all_even() {
        let ws = WShiftTable::new(18);
        // All-even closes at e >= 1
        let evens = [2u32; 18];
        assert!(ws.closes(18, 1, &evens));
        // 1 odd + 17 even closes by d=2 weighted shift (cost 1 < 2)
        let mut one_odd = [2u32; 18];
        one_odd[0] = 1;
        assert!(ws.closes(18, 1, &one_odd));
        // 2 odd + 16 even does NOT close at d=2 (cost 2 >= 2)
        let mut two_odd = [2u32; 18];
        two_odd[0] = 1;
        two_odd[1] = 3;
        assert!(!ws.closes(18, 1, &two_odd));
        // 1 odd + 1 (≡ 2 mod 4) + 16 (≡ 0 mod 4) closes at d=4 (cost 1 + 2 = 3 < 4)
        let mut d4 = [4u32; 18];
        d4[0] = 1;
        d4[1] = 2;
        assert!(ws.closes(18, 2, &d4));
        // 2 odd + 1 (≡ 2 mod 4) + 15 (≡ 0 mod 4) has cost 1 + 1 + 2 = 4 >= 4
        d4[2] = 3;
        assert!(!ws.closes(18, 2, &d4));
    }

    #[test]
    fn test_tight_orbit_mod_q() {
        // n=11, p=47, e=4 -> q = 752
        let tight: Vec<u32> = (1..=11).collect();
        assert!(is_tight_orbit_mod_q(&tight, 752, 4));
        // Multiply by odd unit 13 mod 752 and fold
        let scaled: Vec<u32> = tight.iter().map(|&x| fold_mod(13 * (x as u64), 752)).collect();
        assert!(is_tight_orbit_mod_q(&scaled, 752, 4));
        // Perturb one coordinate
        let mut bad = scaled.clone();
        bad[0] = (bad[0] + 2) % 752;
        assert!(!is_tight_orbit_mod_q(&bad, 752, 4));
    }

    #[test]
    fn test_canonical_orbit_invariance() {
        let p = 47u32;
        let e = 3u32;
        let m = p << e;
        let base = vec![1, 2, 5, 8, 12, 19];
        let k0 = canonical_orbit_mod_m(&base, m, e);
        for u in [3u32, 7, 11, 25, 101] {
            if gcd(u, m) == 1 {
                let scaled: Vec<u32> = base.iter().map(|&x| fold_mod((u as u64) * (x as u64), m as u64)).collect();
                assert_eq!(k0, canonical_orbit_mod_m(&scaled, m, e));
            }
        }
    }

    #[test]
    fn test_k12_primes_close() {
        // n=11 (k=12), p=47: tight orbit closes at e=4 (16*47 = 752)
        let r47 = solve_hybrid(11, 47, 4, 10, 133, false, 2, Some(10000));
        assert_eq!(r47.verdict, "TIGHT");
        // n=11 (k=12), p=53: closes
        let r53 = solve_hybrid(11, 53, 4, 10, 133, false, 2, Some(10000));
        assert!(r53.verdict == "TIGHT" || r53.verdict == "EMPTY");
        // n=11 (k=12), p=131: EMPTY (no covers of size <= 11? or all close)
        let r131 = solve_hybrid(11, 131, 4, 10, 133, false, 2, Some(10000));
        assert!(r131.verdict == "TIGHT" || r131.verdict == "EMPTY");
    }

    #[test]
    fn test_k13_and_k14_strict_parity() {
        // n=12 (k=13), p=97, e=4 -> TIGHT (exact parity with lr-solver)
        let r97 = solve_hybrid(12, 97, 4, 11, u32::MAX, true, 4, Some(10000));
        assert_eq!(r97.verdict, "TIGHT");
        // n=13 (k=14), p=151, e=4 -> SURVIVOR (exact parity with lr-solver)
        let r151 = solve_hybrid(13, 151, 4, 12, u32::MAX, true, 4, Some(10000));
        assert_eq!(r151.verdict, "SURVIVOR");
    }

    #[test]
    fn test_sharding_and_wgain_l1_hash_invariance() {
        // Test exact l1_covers & 128-bit additive l1_hash invariance across:
        // (1) adaptive wgain enabled vs --no-wgain reference mode
        // (2) 1-thread vs 4-thread execution
        // (3) 4-way deterministic sharding (sum(work_items) == total_work_items, sum(l1_hash) mod 2^128)
        for &(n, p) in &[(11usize, 47u32), (11, 53), (11, 59)] {
            let full_opt = solve_hybrid_full(n, p, 4, n - 1, 1000, false, 4, Some(10000), (0, 1), true);
            let full_ref = solve_hybrid_full(n, p, 4, n - 1, 1000, false, 1, Some(10000), (0, 1), false);
            assert_eq!(full_opt.verdict, full_ref.verdict, "verdict mismatch n={n} p={p}");
            assert_eq!(full_opt.l1_covers, full_ref.l1_covers, "l1_covers mismatch n={n} p={p}");
            assert_eq!(full_opt.l1_hash, full_ref.l1_hash, "l1_hash mismatch n={n} p={p}");
            assert_ne!(full_opt.l1_hash, 0, "expected nonzero l1_hash n={n} p={p}");
            assert_eq!(full_opt.work_items, full_opt.total_work_items);

            let mut sum_l1 = 0u64;
            let mut sum_hash = 0u128;
            let mut sum_items = 0usize;
            let mut any_tight = false;
            for si in 0..4 {
                let sh = solve_hybrid_full(n, p, 4, n - 1, 1000, false, 2, Some(10000), (si, 4), true);
                assert_eq!(sh.total_work_items, full_opt.total_work_items);
                assert!(sh.verdict == "EMPTY" || sh.verdict == "TIGHT");
                if sh.verdict == "TIGHT" {
                    any_tight = true;
                }
                sum_l1 += sh.l1_covers;
                sum_hash = sum_hash.wrapping_add(sh.l1_hash);
                sum_items += sh.work_items;
            }
            assert_eq!(sum_items, full_opt.total_work_items, "work_items partition mismatch n={n} p={p}");
            assert_eq!(sum_l1, full_opt.l1_covers, "sharded l1_covers mismatch n={n} p={p}");
            assert_eq!(sum_hash, full_opt.l1_hash, "sharded l1_hash mismatch n={n} p={p}");
            assert_eq!(any_tight, full_opt.verdict == "TIGHT");
        }
        // Also verify 4-way sharding invariance on k=13 (n=12, p=97)
        let full97 = solve_hybrid_full(12, 97, 4, 11, 1000, false, 4, Some(10000), (0, 1), true);
        assert_eq!(full97.verdict, "TIGHT");
        let mut s_l1 = 0u64;
        let mut s_hash = 0u128;
        let mut s_items = 0usize;
        for si in 0..4 {
            let sh = solve_hybrid_full(12, 97, 4, 11, 1000, false, 2, Some(10000), (si, 4), true);
            s_l1 += sh.l1_covers;
            s_hash = s_hash.wrapping_add(sh.l1_hash);
            s_items += sh.work_items;
        }
        assert_eq!(s_items, full97.total_work_items);
        assert_eq!(s_l1, full97.l1_covers);
        assert_eq!(s_hash, full97.l1_hash);
    }
}
