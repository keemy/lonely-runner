//! Standalone Silver `tree-pure` (`s0 = n`) modular sieve solver.
//!
//! Implements:
//! 1. Proposition 2.5 (`DyadicHorn.lean`): exact Band-1 (`N < q < 2N`) level-1 Horn-clause
//!    enumeration and Burnside unit-orbit canonicalization.
//! 2. Inclusion-minimal level-1 cover enumeration (`s <= n`, `s0 = n`) for Band-2+ primes (`q > 2N`).
//! 3. Per-level Burnside unit/sign/permutation canonical-parent dyadic lift tree (`PrimeLiftTree`,
//!    `ProductionRoutes.lean`) with zero-division additive-stepping bitmask SAT-enum lifting,
//!    precomputed modular-inverse tables, `divLeaf 2` (all-even), `closedLeaf d` (weighted shift `W`),
//!    `tightLeaf` (`Tight K Q0` / `HypTightH`), and adaptive `2^j` lifting.
//!
//! CLI:
//!   lr_tree_pure <n> <p> [--threads T] [--timeout-ms MS] [--max-e E] [--q0 Q0] [--trace]

use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

const MAX_N: usize = 24;
const MAX_H_WORDS: usize = 4; // supports h = (p-1)/2 <= 256 (primes up to 509)

/// Compact 256-bit mask for level-1 folded classes/times (`h <= 256`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
struct Mask256([u64; MAX_H_WORDS]);

impl Mask256 {
    #[inline(always)]
    fn zero() -> Self {
        Self([0; MAX_H_WORDS])
    }

    #[inline(always)]
    fn all_bits(h: usize) -> Self {
        let mut w = [0u64; MAX_H_WORDS];
        let full = h / 64;
        let rem = h % 64;
        for i in 0..full {
            w[i] = u64::MAX;
        }
        if rem > 0 {
            w[full] = (1u64 << rem) - 1;
        }
        Self(w)
    }

    #[inline(always)]
    fn set(&mut self, idx: usize) {
        self.0[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline(always)]
    fn clear(&mut self, idx: usize) {
        self.0[idx >> 6] &= !(1u64 << (idx & 63));
    }

    #[inline(always)]
    fn is_zero(&self) -> bool {
        self.0[0] == 0 && self.0[1] == 0 && self.0[2] == 0 && self.0[3] == 0
    }

    #[inline(always)]
    fn union(&self, other: &Self) -> Self {
        Self([
            self.0[0] | other.0[0],
            self.0[1] | other.0[1],
            self.0[2] | other.0[2],
            self.0[3] | other.0[3],
        ])
    }

    #[inline(always)]
    fn and(&self, other: &Self) -> Self {
        Self([
            self.0[0] & other.0[0],
            self.0[1] & other.0[1],
            self.0[2] & other.0[2],
            self.0[3] & other.0[3],
        ])
    }

    #[inline(always)]
    fn and_not(&self, other: &Self) -> Self {
        Self([
            self.0[0] & !other.0[0],
            self.0[1] & !other.0[1],
            self.0[2] & !other.0[2],
            self.0[3] & !other.0[3],
        ])
    }

    #[inline(always)]
    fn count_ones(&self) -> u32 {
        self.0[0].count_ones()
            + self.0[1].count_ones()
            + self.0[2].count_ones()
            + self.0[3].count_ones()
    }

    #[inline(always)]
    fn iter_ones(&self) -> Mask256Iter {
        Mask256Iter {
            words: self.0,
            word_idx: 0,
        }
    }
}

struct Mask256Iter {
    words: [u64; MAX_H_WORDS],
    word_idx: usize,
}

impl Iterator for Mask256Iter {
    type Item = usize;

    #[inline(always)]
    fn next(&mut self) -> Option<usize> {
        while self.word_idx < MAX_H_WORDS {
            let w = self.words[self.word_idx];
            if w != 0 {
                let tz = w.trailing_zeros() as usize;
                self.words[self.word_idx] = w & (w - 1);
                return Some((self.word_idx << 6) + tz);
            }
            self.word_idx += 1;
        }
        None
    }
}

/// Fixed-capacity sorted vector of `len <= MAX_N` residues.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct SmallVec {
    data: [u32; MAX_N],
    len: u8,
}

impl SmallVec {
    #[inline(always)]
    fn from_slice(s: &[u32]) -> Self {
        let mut data = [0u32; MAX_N];
        data[..s.len()].copy_from_slice(s);
        Self {
            data,
            len: s.len() as u8,
        }
    }

    #[inline(always)]
    fn as_slice(&self) -> &[u32] {
        &self.data[..self.len as usize]
    }
}

// ============================================================================
// Exact modular arithmetic & precomputed inverse tables
// ============================================================================

#[inline(always)]
fn splitmix64_mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Order-independent 128-bit fingerprint of a sorted canonical work item (orbit or cover).
/// Matches `lr-solver`'s additive `l1_hash` convention (`wrapping_add` mod `2^128`).
#[inline]
fn l1_tuple_hash128(q: u32, sorted_vals: &[u32]) -> u128 {
    let len = sorted_vals.len();
    let mut h0: u64 = 0x243f_6a88_85a3_08d3 ^ ((len as u64) << 32) ^ (q as u64);
    let mut h1: u64 = 0x1319_8a2e_0370_7344 ^ ((q as u64) << 32) ^ (len as u64);
    for &x in sorted_vals {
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
fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = b;
        b = a % b;
        a = t;
    }
    a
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

#[inline(always)]
fn fold_mod(a: u64, m: u64) -> u32 {
    let r = a % m;
    r.min(m - r) as u32
}

#[inline(always)]
fn is_bad(n: u32, t: u32, m: u32, v: u32) -> bool {
    let d = fold_mod((t as u64) * (v as u64), m as u64) as u64;
    ((n as u64) + 1) * d < (m as u64)
}

#[inline(always)]
fn even_lift(q: u32, x: u32) -> u32 {
    if x % 2 == 0 { x } else { q - x }
}

#[inline(always)]
fn odd_lift(q: u32, x: u32) -> u32 {
    if x % 2 == 1 { x } else { q - x }
}

/// Default unconditional tight-orbit threshold `Q0(n)`:
/// - For prime `N = n + 1` (e.g., `n = 16 -> 257`, `n = 18 -> 325`): `n^2 + 1`.
/// - For `n = 17` (`N = 18`): Silver's `Tight_17(336)` = `336`.
/// - For other composite `N = n + 1`: `n * (n + 1) + 1`.
fn default_q0(n: u32) -> u32 {
    if is_prime(n + 1) {
        n * n + 1
    } else if n == 17 {
        336
    } else {
        n * (n + 1) + 1
    }
}

/// Precomputed modular inverse table for `M = 2^e * q` (for `r in 0..=M/2`, 0 if not a unit).
struct InvTables {
    /// `inv[e][r]` = `r^{-1} mod (q << e)` for `r <= (q << e) / 2` when `e <= max_e`.
    inv: Vec<Vec<u32>>,
}

impl InvTables {
    fn new(q: u32, max_e: usize) -> Self {
        let mut inv = Vec::with_capacity(max_e + 1);
        for e in 0..=max_e {
            let m = q << e;
            let half = (m / 2) as usize;
            let mut tbl = vec![0u32; half + 1];
            for r in 1..=half {
                if let Some(iv) = mod_inv(r as u32, m) {
                    tbl[r] = iv;
                }
            }
            inv.push(tbl);
        }
        Self { inv }
    }

    #[inline(always)]
    fn get_inv(&self, e: usize, r: u32) -> u32 {
        self.inv[e][r as usize]
    }
}

/// Exact `O(m^2 log m)` canonical representative of `w` under `G_M = (Z/MZ)^x ⋉ ({±1}^m ⋊ S_m)`
/// for `M = 2^e * q` (`q` odd prime, `q ∤ w_i` for all `i`), using precomputed inverse tables.
fn canon_vec_fast(w: &[u32], q: u32, e: usize, inv_tbl: &InvTables) -> SmallVec {
    let len = w.len();
    debug_assert!(len > 0 && len <= MAX_N);
    let m = q << e;
    let m64 = m as u64;
    let j = e as u32;

    // Find minimum 2-adic valuation (capped at j) among w_i mod m.
    let mut a_min = j;
    for &x in w {
        let xm = if x >= m { x % m } else { x };
        let tz = if xm == 0 { j } else { xm.trailing_zeros().min(j) };
        if tz < a_min {
            a_min = tz;
            if a_min == 0 {
                break;
            }
        }
    }

    let e_red = e - (a_min as usize);
    let m_red = q << e_red;
    let m_red_half = m_red / 2;

    let mut best = [u32::MAX; MAX_N];
    let mut cand = [0u32; MAX_N];
    let mut tried = [0u32; MAX_N];
    let mut n_tried = 0usize;

    for &x in w {
        let xm = if x >= m { x % m } else { x };
        let tz = if xm == 0 { j } else { xm.trailing_zeros().min(j) };
        if tz != a_min {
            continue;
        }
        let shifted = xm >> a_min;
        let f = if shifted <= m_red_half {
            shifted
        } else {
            m_red - shifted
        };
        if tried[..n_tried].contains(&f) {
            continue;
        }
        tried[n_tried] = f;
        n_tried += 1;

        let inv64 = inv_tbl.get_inv(e_red, f) as u64;
        for (dst, &wi) in cand[..len].iter_mut().zip(w.iter()) {
            let r = ((wi as u64) * inv64) % m64;
            *dst = r.min(m64 - r) as u32;
        }
        cand[..len].sort_unstable();
        if cand[..len] < best[..len] {
            best[..len].copy_from_slice(&cand[..len]);
        }
    }

    let mut data = [0u32; MAX_N];
    data[..len].copy_from_slice(&best[..len]);
    SmallVec {
        data,
        len: len as u8,
    }
}

#[cfg(test)]
fn canon_vec(w: &[u32], m: u32) -> SmallVec {
    let e = m.trailing_zeros() as usize;
    let q = m >> e;
    let tbl = InvTables::new(q, e);
    canon_vec_fast(w, q, e, &tbl)
}

/// `divLeaf 2`: all coordinates are even (contradicts primitivity).
#[inline(always)]
fn is_all_even(w: &[u32]) -> bool {
    w.iter().all(|&x| (x & 1) == 0)
}

/// Precomputed division-free weighted-shift cost table for dyadic divisors `d = 2^a` (`1 <= a <= 10`).
struct WShiftTable {
    cost: [[u32; 11]; 11],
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

    /// Division-free `closedLeaf d` (weighted shift `W`) + `divLeaf d` check for all `d = 2^a` (`1 <= a <= e`).
    #[inline(always)]
    fn closes(&self, n: usize, e: usize, w: &[u32], d_rem: usize) -> bool {
        if e == 0 {
            return false;
        }
        let k_odd = w.iter().filter(|&&x| (x & 1) == 1).count();
        let min_odd = if n >= 3 { 2 } else { 1 };
        if k_odd + d_rem < min_odd {
            return true;
        }
        let need_odd = min_odd.saturating_sub(k_odd);
        let free_other = d_rem - need_odd;
        let max_a = e.min(10);
        for a in 1..=max_a {
            let d = 1u32 << a;
            let mut bad =
                (need_odd as u32) * self.cost[a][0] + (free_other as u32) * self.max_cost[a];
            if bad >= d {
                continue;
            }
            for &x in w {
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

/// 2-adic valuation histogram `[count(2^1 | x), ..., count(2^8 | x)]` used as a ~5ns
/// pre-filter before calling `canon_vec_fast` for tight-orbit checks.
#[inline(always)]
fn two_adic_hist(w: &[u32], e: usize) -> [u8; 9] {
    let mut h = [0u8; 9];
    let max_a = e.min(8);
    for &x in w {
        let tz = (x.trailing_zeros() as usize).min(max_a);
        for a in 1..=tz {
            h[a] += 1;
        }
    }
    h
}

/// Precomputed canonical tight-orbit keys at modulus `M = q << e`.
fn tight_canon_keys(n: usize, q: u32, e: usize, inv_tbl: &InvTables) -> Vec<SmallVec> {
    let m = q << e;
    let mut keys = Vec::with_capacity(2);
    let base: Vec<u32> = (1..=(n as u32)).map(|x| x % m).collect();
    if base.iter().all(|&x| x % q != 0) {
        keys.push(canon_vec_fast(&base, q, e, inv_tbl));
    }
    if n == 13 {
        let u13: Vec<u32> = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 24]
            .iter()
            .map(|&x| x % m)
            .collect();
        if u13.iter().all(|&x| x % q != 0) {
            keys.push(canon_vec_fast(&u13, q, e, inv_tbl));
        }
    } else if n == 19 {
        let u19: Vec<u32> = [
            1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 36,
        ]
        .iter()
        .map(|&x| x % m)
        .collect();
        if u19.iter().all(|&x| x % q != 0) {
            keys.push(canon_vec_fast(&u19, q, e, inv_tbl));
        }
    }
    keys
}

// ============================================================================
// Proposition 2.5: Band-1 DyadicHorn (`N < q < 2N`)
// ============================================================================

struct Band1HornResult {
    horn_words_nonempty: u64,
    orbits_2q: Vec<SmallVec>,
}

fn band1_dyadic_horn(n: usize, q: u32, inv_tbl: &InvTables) -> Band1HornResult {
    let h = ((q - 1) / 2) as usize;
    assert!(h <= n && h <= 30, "Band-1 requires h <= n <= 30");
    let d = n - h;
    let cap_n = (n + 1) as u32;
    let has_r3 = 3 * cap_n < 2 * q;

    let mut mul2 = vec![0usize; h];
    let mut mul3 = vec![0usize; h];
    for i in 0..h {
        let x = (i + 1) as u32;
        mul2[i] = (fold_mod(2 * x as u64, q as u64) - 1) as usize;
        mul3[i] = (fold_mod(3 * x as u64, q as u64) - 1) as usize;
    }

    let mut clauses_of: Vec<Vec<usize>> = vec![Vec::new(); h];
    for i in 0..h {
        clauses_of[i].push(i);
        if has_r3 && mul3[i] != i {
            clauses_of[mul3[i]].push(i);
        }
        if mul2[i] != i && (!has_r3 || mul2[i] != mul3[i]) {
            clauses_of[mul2[i]].push(i);
        }
    }

    if d == 0 {
        let mut words: Vec<u32> = Vec::new();
        let mut val = [-1i8; 32];

        fn dfs_horn_d0(
            h: usize,
            has_r3: bool,
            mul2: &[usize],
            mul3: &[usize],
            clauses_of: &[Vec<usize>],
            val: &mut [i8; 32],
            trail: &mut Vec<usize>,
            words: &mut Vec<u32>,
        ) {
            let mut pick = usize::MAX;
            for i in 0..h {
                if val[i] == -1 {
                    pick = i;
                    break;
                }
            }
            if pick == usize::MAX {
                let mut mask = 0u32;
                for i in 0..h {
                    if val[i] == 1 {
                        mask |= 1u32 << i;
                    }
                }
                words.push(mask);
                return;
            }

            for assign in [0i8, 1i8] {
                let saved = trail.len();
                let mut queue = Vec::new();
                val[pick] = assign;
                trail.push(pick);
                queue.push(pick);
                let mut ok = true;

                let mut head = 0;
                while head < queue.len() && ok {
                    let v = queue[head];
                    head += 1;
                    for &c in &clauses_of[v] {
                        let a = c;
                        let tgt = mul2[c];
                        if !has_r3 {
                            if val[a] == 1 {
                                if val[tgt] == 0 {
                                    ok = false;
                                    break;
                                } else if val[tgt] == -1 {
                                    val[tgt] = 1;
                                    trail.push(tgt);
                                    queue.push(tgt);
                                }
                            } else if val[tgt] == 0 && val[a] == -1 {
                                val[a] = 0;
                                trail.push(a);
                                queue.push(a);
                            }
                        } else {
                            let b = mul3[c];
                            let va = val[a];
                            let vb = val[b];
                            let vt = val[tgt];
                            if va == 1 && vb == 1 {
                                if vt == 0 {
                                    ok = false;
                                    break;
                                } else if vt == -1 {
                                    val[tgt] = 1;
                                    trail.push(tgt);
                                    queue.push(tgt);
                                }
                            } else if vt == 0 {
                                if va == 1 && vb == -1 {
                                    val[b] = 0;
                                    trail.push(b);
                                    queue.push(b);
                                } else if vb == 1 && va == -1 {
                                    val[a] = 0;
                                    trail.push(a);
                                    queue.push(a);
                                }
                            }
                        }
                    }
                }

                if ok {
                    dfs_horn_d0(h, has_r3, mul2, mul3, clauses_of, val, trail, words);
                }
                while trail.len() > saved {
                    let u = trail.pop().unwrap();
                    val[u] = -1;
                }
            }
        }

        let mut trail = Vec::with_capacity(h);
        dfs_horn_d0(
            h,
            has_r3,
            &mul2,
            &mul3,
            &clauses_of,
            &mut val,
            &mut trail,
            &mut words,
        );

        let all_even_mask = (1u32 << h) - 1;
        let horn_words_nonempty = words.iter().filter(|&&m| m != 0).count() as u64;

        let mut orbit_set: HashSet<SmallVec> = HashSet::new();
        let mut w_buf = [0u32; MAX_N];
        for mask in words {
            if mask == 0 || mask == all_even_mask {
                continue;
            }
            for i in 0..h {
                let x = (i + 1) as u32;
                w_buf[i] = if (mask >> i) & 1 != 0 {
                    even_lift(q, x)
                } else {
                    odd_lift(q, x)
                };
            }
            orbit_set.insert(canon_vec_fast(&w_buf[..n], q, 1, inv_tbl));
        }

        let mut orbits_2q: Vec<SmallVec> = orbit_set.into_iter().collect();
        orbits_2q.sort_unstable_by(|a, b| a.as_slice().cmp(b.as_slice()));
        return Band1HornResult {
            horn_words_nonempty,
            orbits_2q,
        };
    }

    // General Band-1 case: d = n - h > 0.
    let mut l1_orbits: HashSet<SmallVec> = HashSet::new();
    let mut f_buf = vec![0u32; d];
    fn gen_f_multisets(
        h: usize,
        q: u32,
        inv_tbl: &InvTables,
        start: usize,
        idx: usize,
        f_buf: &mut [u32],
        out: &mut HashSet<SmallVec>,
    ) {
        if idx == f_buf.len() {
            let mut v = [0u32; MAX_N];
            for i in 0..h {
                v[i] = (i + 1) as u32;
            }
            for (j, &x) in f_buf.iter().enumerate() {
                v[h + j] = x;
            }
            out.insert(canon_vec_fast(&v[..h + f_buf.len()], q, 0, inv_tbl));
            return;
        }
        for c in start..=h {
            f_buf[idx] = c as u32;
            gen_f_multisets(h, q, inv_tbl, c, idx + 1, f_buf, out);
        }
    }
    gen_f_multisets(h, q, inv_tbl, 1, 0, &mut f_buf, &mut l1_orbits);

    let mut orbit_set: HashSet<SmallVec> = HashSet::new();
    let mut horn_words_nonempty = 0u64;

    for l1 in l1_orbits {
        let mut mult = [0u8; 32];
        for &x in l1.as_slice() {
            mult[(x - 1) as usize] += 1;
        }
        let rep_classes: Vec<usize> = (0..h).filter(|&i| mult[i] >= 2).collect();

        #[allow(clippy::too_many_arguments)]
        fn branch_rep(
            rep_idx: usize,
            rep_classes: &[usize],
            mult: &[u8; 32],
            even_cnt: &mut [u8; 32],
            state: &mut [i8; 32],
            h: usize,
            n: usize,
            q: u32,
            inv_tbl: &InvTables,
            has_r3: bool,
            mul2: &[usize],
            mul3: &[usize],
            clauses_of: &[Vec<usize>],
            horn_words_nonempty: &mut u64,
            orbit_set: &mut HashSet<SmallVec>,
        ) {
            if rep_idx == rep_classes.len() {
                let mut trail = Vec::with_capacity(h);
                let mut queue = Vec::with_capacity(h);
                let mut ok = true;

                for c in 0..h {
                    let a = c;
                    let tgt = mul2[c];
                    if state[tgt] == 2 || state[a] == 2 {
                        continue;
                    }
                    if !has_r3 {
                        if state[a] == 1 {
                            if state[tgt] == 0 {
                                ok = false;
                                break;
                            } else if state[tgt] == -1 {
                                state[tgt] = 1;
                                trail.push(tgt);
                                queue.push(tgt);
                            }
                        } else if state[tgt] == 0 && state[a] == -1 {
                            state[a] = 0;
                            trail.push(a);
                            queue.push(a);
                        }
                    } else {
                        let b = mul3[c];
                        if state[b] == 2 {
                            continue;
                        }
                        if state[a] == 1 && state[b] == 1 {
                            if state[tgt] == 0 {
                                ok = false;
                                break;
                            } else if state[tgt] == -1 {
                                state[tgt] = 1;
                                trail.push(tgt);
                                queue.push(tgt);
                            }
                        } else if state[tgt] == 0 {
                            if state[a] == 1 && state[b] == -1 {
                                state[b] = 0;
                                trail.push(b);
                                queue.push(b);
                            } else if state[b] == 1 && state[a] == -1 {
                                state[a] = 0;
                                trail.push(a);
                                queue.push(a);
                            }
                        }
                    }
                }

                let mut head = 0;
                while head < queue.len() && ok {
                    let v = queue[head];
                    head += 1;
                    for &c in &clauses_of[v] {
                        let a = c;
                        let tgt = mul2[c];
                        if state[tgt] == 2 || state[a] == 2 {
                            continue;
                        }
                        if !has_r3 {
                            if state[a] == 1 {
                                if state[tgt] == 0 {
                                    ok = false;
                                    break;
                                } else if state[tgt] == -1 {
                                    state[tgt] = 1;
                                    trail.push(tgt);
                                    queue.push(tgt);
                                }
                            } else if state[tgt] == 0 && state[a] == -1 {
                                state[a] = 0;
                                trail.push(a);
                                queue.push(a);
                            }
                        } else {
                            let b = mul3[c];
                            if state[b] == 2 {
                                continue;
                            }
                            if state[a] == 1 && state[b] == 1 {
                                if state[tgt] == 0 {
                                    ok = false;
                                    break;
                                } else if state[tgt] == -1 {
                                    state[tgt] = 1;
                                    trail.push(tgt);
                                    queue.push(tgt);
                                }
                            } else if state[tgt] == 0 {
                                if state[a] == 1 && state[b] == -1 {
                                    state[b] = 0;
                                    trail.push(b);
                                    queue.push(b);
                                } else if state[b] == 1 && state[a] == -1 {
                                    state[a] = 0;
                                    trail.push(a);
                                    queue.push(a);
                                }
                            }
                        }
                    }
                }

                if ok {
                    #[allow(clippy::too_many_arguments)]
                    fn dfs_pure(
                        h: usize,
                        n: usize,
                        q: u32,
                        inv_tbl: &InvTables,
                        has_r3: bool,
                        mul2: &[usize],
                        mul3: &[usize],
                        clauses_of: &[Vec<usize>],
                        mult: &[u8; 32],
                        even_cnt: &[u8; 32],
                        state: &mut [i8; 32],
                        trail: &mut Vec<usize>,
                        horn_words_nonempty: &mut u64,
                        orbit_set: &mut HashSet<SmallVec>,
                    ) {
                        let mut pick = usize::MAX;
                        for i in 0..h {
                            if state[i] == -1 {
                                pick = i;
                                break;
                            }
                        }
                        if pick == usize::MAX {
                            let mut has_even = false;
                            let mut has_odd = false;
                            for i in 0..h {
                                if state[i] == 1 || state[i] == 2 {
                                    has_even = true;
                                }
                                if state[i] == 0 || state[i] == 2 {
                                    has_odd = true;
                                }
                            }
                            if !has_even {
                                return;
                            }
                            *horn_words_nonempty += 1;
                            if !has_odd {
                                return;
                            }
                            let mut w = [0u32; MAX_N];
                            let mut idx = 0;
                            for i in 0..h {
                                let x = (i + 1) as u32;
                                let ec = if mult[i] == 1 {
                                    if state[i] == 1 { 1 } else { 0 }
                                } else {
                                    even_cnt[i]
                                };
                                let oc = mult[i] - ec;
                                let el = even_lift(q, x);
                                let ol = odd_lift(q, x);
                                for _ in 0..ec {
                                    w[idx] = el;
                                    idx += 1;
                                }
                                for _ in 0..oc {
                                    w[idx] = ol;
                                    idx += 1;
                                }
                            }
                            orbit_set.insert(canon_vec_fast(&w[..n], q, 1, inv_tbl));
                            return;
                        }

                        for assign in [0i8, 1i8] {
                            let saved = trail.len();
                            let mut queue = Vec::new();
                            state[pick] = assign;
                            trail.push(pick);
                            queue.push(pick);
                            let mut ok = true;
                            let mut head = 0;
                            while head < queue.len() && ok {
                                let v = queue[head];
                                head += 1;
                                for &c in &clauses_of[v] {
                                    let a = c;
                                    let tgt = mul2[c];
                                    if state[tgt] == 2 || state[a] == 2 {
                                        continue;
                                    }
                                    if !has_r3 {
                                        if state[a] == 1 {
                                            if state[tgt] == 0 {
                                                ok = false;
                                                break;
                                            } else if state[tgt] == -1 {
                                                state[tgt] = 1;
                                                trail.push(tgt);
                                                queue.push(tgt);
                                            }
                                        } else if state[tgt] == 0 && state[a] == -1 {
                                            state[a] = 0;
                                            trail.push(a);
                                            queue.push(a);
                                        }
                                    } else {
                                        let b = mul3[c];
                                        if state[b] == 2 {
                                            continue;
                                        }
                                        if state[a] == 1 && state[b] == 1 {
                                            if state[tgt] == 0 {
                                                ok = false;
                                                break;
                                            } else if state[tgt] == -1 {
                                                state[tgt] = 1;
                                                trail.push(tgt);
                                                queue.push(tgt);
                                            }
                                        } else if state[tgt] == 0 {
                                            if state[a] == 1 && state[b] == -1 {
                                                state[b] = 0;
                                                trail.push(b);
                                                queue.push(b);
                                            } else if state[b] == 1 && state[a] == -1 {
                                                state[a] = 0;
                                                trail.push(a);
                                                queue.push(a);
                                            }
                                        }
                                    }
                                }
                            }
                            if ok {
                                dfs_pure(
                                    h,
                                    n,
                                    q,
                                    inv_tbl,
                                    has_r3,
                                    mul2,
                                    mul3,
                                    clauses_of,
                                    mult,
                                    even_cnt,
                                    state,
                                    trail,
                                    horn_words_nonempty,
                                    orbit_set,
                                );
                            }
                            while trail.len() > saved {
                                let u = trail.pop().unwrap();
                                state[u] = -1;
                            }
                        }
                    }

                    dfs_pure(
                        h,
                        n,
                        q,
                        inv_tbl,
                        has_r3,
                        mul2,
                        mul3,
                        clauses_of,
                        mult,
                        even_cnt,
                        state,
                        &mut trail,
                        horn_words_nonempty,
                        orbit_set,
                    );
                }

                while let Some(u) = trail.pop() {
                    state[u] = -1;
                }
                return;
            }

            let cls = rep_classes[rep_idx];
            let m_c = mult[cls];
            for ec in 0..=m_c {
                even_cnt[cls] = ec;
                state[cls] = if ec == 0 {
                    0
                } else if ec == m_c {
                    1
                } else {
                    2
                };
                branch_rep(
                    rep_idx + 1,
                    rep_classes,
                    mult,
                    even_cnt,
                    state,
                    h,
                    n,
                    q,
                    inv_tbl,
                    has_r3,
                    mul2,
                    mul3,
                    clauses_of,
                    horn_words_nonempty,
                    orbit_set,
                );
            }
            state[cls] = -1;
        }

        let mut even_cnt = [0u8; 32];
        let mut state = [-1i8; 32];
        branch_rep(
            0,
            &rep_classes,
            &mult,
            &mut even_cnt,
            &mut state,
            h,
            n,
            q,
            inv_tbl,
            has_r3,
            &mul2,
            &mul3,
            &clauses_of,
            &mut horn_words_nonempty,
            &mut orbit_set,
        );
    }

    let mut orbits_2q: Vec<SmallVec> = orbit_set.into_iter().collect();
    orbits_2q.sort_unstable_by(|a, b| a.as_slice().cmp(b.as_slice()));
    Band1HornResult {
        horn_words_nonempty,
        orbits_2q,
    }
}

// ============================================================================
// Band-2+ Minimal Level-1 Cover Enumeration (`q > 2N`, `s <= n`)
// ============================================================================

fn enumerate_minimal_covers(
    n: usize,
    q: u32,
    inv_tbl: &InvTables,
    stop: &AtomicBool,
    deadline: Instant,
) -> Result<Vec<SmallVec>, ()> {
    let h = ((q - 1) / 2) as usize;
    assert!(h <= MAX_H_WORDS * 64, "prime q too large for Mask256");

    let mut bad_of = vec![Mask256::zero(); h];
    for x in 0..h {
        let xv = (x + 1) as u32;
        for t in 0..h {
            let tv = (t + 1) as u32;
            if is_bad(n as u32, tv, q, xv) {
                bad_of[x].set(t);
            }
        }
    }
    let all_times = Mask256::all_bits(h);
    let max_cov_size = bad_of[0].count_ones() as usize;

    let mut selected = [0usize; MAX_N];
    selected[0] = 0;
    let covered0 = bad_of[0];
    let mut avail0 = all_times;
    avail0.clear(0);

    let mut orbits: HashSet<SmallVec> = HashSet::new();
    let mut nodes: u64 = 0;

    #[allow(clippy::too_many_arguments)]
    fn dfs_cov(
        n: usize,
        q: u32,
        inv_tbl: &InvTables,
        max_cov_size: usize,
        bad_of: &[Mask256],
        all_times: Mask256,
        selected: &mut [usize; MAX_N],
        sel_len: usize,
        covered: Mask256,
        mut avail: Mask256,
        orbits: &mut HashSet<SmallVec>,
        nodes: &mut u64,
        stop: &AtomicBool,
        deadline: Instant,
    ) -> Result<(), ()> {
        *nodes += 1;
        if (*nodes & 4095) == 0 {
            if stop.load(Ordering::Relaxed) || Instant::now() >= deadline {
                stop.store(true, Ordering::Relaxed);
                return Err(());
            }
        }

        let uncov = all_times.and_not(&covered);
        if uncov.is_zero() {
            for i in 0..sel_len {
                let mut rest = Mask256::zero();
                for j in 0..sel_len {
                    if i != j {
                        rest = rest.union(&bad_of[selected[j]]);
                    }
                }
                if rest == all_times {
                    return Ok(());
                }
            }
            let mut v = [0u32; MAX_N];
            for i in 0..sel_len {
                v[i] = (selected[i] + 1) as u32;
            }
            orbits.insert(canon_vec_fast(&v[..sel_len], q, 0, inv_tbl));
            return Ok(());
        }

        let rem = n - sel_len;
        if rem == 0 {
            return Ok(());
        }
        let uncov_cnt = uncov.count_ones() as usize;
        if uncov_cnt > rem * max_cov_size {
            return Ok(());
        }

        let mut best_cands = Mask256::zero();
        let mut best_cnt = u32::MAX;
        for t in uncov.iter_ones() {
            let cands = bad_of[t].and(&avail);
            let cnt = cands.count_ones();
            if cnt == 0 {
                return Ok(());
            }
            if cnt < best_cnt {
                best_cnt = cnt;
                best_cands = cands;
                if cnt == 1 {
                    break;
                }
            }
        }

        for x in best_cands.iter_ones() {
            avail.clear(x);
            selected[sel_len] = x;
            let new_cov = covered.union(&bad_of[x]);
            dfs_cov(
                n,
                q,
                inv_tbl,
                max_cov_size,
                bad_of,
                all_times,
                selected,
                sel_len + 1,
                new_cov,
                avail,
                orbits,
                nodes,
                stop,
                deadline,
            )?;
        }
        Ok(())
    }

    dfs_cov(
        n,
        q,
        inv_tbl,
        max_cov_size,
        &bad_of,
        all_times,
        &mut selected,
        1,
        covered0,
        avail0,
        &mut orbits,
        &mut nodes,
        stop,
        deadline,
    )?;

    let mut out: Vec<SmallVec> = orbits.into_iter().collect();
    // Sort by size DESCENDING so fast `s = n` covers run alongside smaller `s` covers
    out.sort_unstable_by(|a, b| a.len.cmp(&b.len).then_with(|| a.as_slice().cmp(b.as_slice())));
    Ok(out)
}

// ============================================================================
// Zero-Division Additive-Stepping SAT-Enum Dyadic Lifting (`M -> 2M`)
// ============================================================================

#[derive(Clone, Copy)]
struct SatClause {
    pos: u32,
    neg: u32,
}

/// Reusable per-thread scratch buffers (zero heap allocation in hot lifting loops).
struct LiftScratch {
    pos: Vec<u32>,
    neg: Vec<u32>,
    clauses: Vec<SatClause>,
    raw: Vec<SmallVec>,
    level_children: Vec<Vec<SmallVec>>,
}

impl LiftScratch {
    fn new(max_m: usize, max_e: usize) -> Self {
        Self {
            pos: Vec::with_capacity(max_m / 2 + 2),
            neg: Vec::with_capacity(max_m / 2 + 2),
            clauses: Vec::with_capacity(max_m / 2 + 32),
            raw: Vec::with_capacity(256),
            level_children: (0..=max_e).map(|_| Vec::with_capacity(64)).collect(),
        }
    }
}

/// Build the odd-time SAT clauses for lifting `parent` (length `len`) from `m` to `2*m`
/// using ZERO divisions and ZERO multiplications in the inner loop!
///
/// Uses the exact identity: for odd `t`, `t * (v + m) ≡ t * v + m (mod 2m)`, so
/// `dist_mod(t * (v + m), 2m) = m - dist_mod(t * v, 2m)`.
/// Therefore:
/// - `b0` (`δ_i = 0` covers `t`) iff `d <= thresh` where `thresh = (2*m - 1) / (n + 1)`
/// - `b1` (`δ_i = 1` covers `t`) iff `d >= m - thresh`
/// Since `2 * thresh < m` for `n >= 2`, `b0` and `b1` are mutually exclusive!
#[inline]
fn build_odd_clauses(n: usize, m: u32, parent: &[u32], scratch: &mut LiftScratch) -> usize {
    let num_t = ((m + 1) / 2) as usize; // t = 1, 3, ..., <= m
    let m2 = 2 * m;
    let thresh = (m2 - 1) / ((n as u32) + 1);
    let hi_thresh = m - thresh;

    scratch.pos.clear();
    scratch.neg.clear();
    scratch.pos.resize(num_t, 0);
    scratch.neg.resize(num_t, 0);

    let pos_slice = &mut scratch.pos[..num_t];
    let neg_slice = &mut scratch.neg[..num_t];

    for (i, &v_raw) in parent.iter().enumerate() {
        let bit = 1u32 << i;
        let v = if v_raw >= m2 { v_raw % m2 } else { v_raw };
        let step = {
            let s = v + v;
            if s >= m2 { s - m2 } else { s }
        };
        let mut r = v; // t = 1: r = 1 * v mod m2
        for idx in 0..num_t {
            let d = if r <= m { r } else { m2 - r };
            if d <= thresh {
                neg_slice[idx] |= bit;
            } else if d >= hi_thresh {
                pos_slice[idx] |= bit;
            }
            r += step;
            if r >= m2 {
                r -= m2;
            }
        }
    }
    num_t
}

/// Lift a full `n`-tuple `parent` (sorted, witness-free mod `M = q << e`) to all witness-free
/// child orbits mod `2M = q << (e + 1)`.
///
/// Key optimization: skips `canon_vec_fast` entirely when `<= 1` child survives (unless caller
/// needs canonical form for `tight_keys`), avoiding 95%+ of canonicalization calls at deep levels!
fn lift_full_mod_2m(
    n: usize,
    q: u32,
    e: usize,
    parent: &[u32],
    need_canon_single: bool,
    inv_tbl: &InvTables,
    scratch: &mut LiftScratch,
    out_children: &mut Vec<SmallVec>,
) {
    out_children.clear();
    let m = q << e;
    let m2 = m << 1;

    let num_t = build_odd_clauses(n, m, parent, scratch);
    scratch.clauses.clear();

    // u = 1 + M symmetry for M even (e >= 1): fix first odd coordinate to δ = 0
    let mut a0 = 0u32;
    let mut a1 = 0u32;
    if e >= 1 {
        for i in 0..n {
            if (parent[i] & 1) == 1 {
                a0 |= 1u32 << i;
                break;
            }
        }
    }

    // Upfront unit-clause folding + early contradiction exit before entering sat_dfs
    for idx in 0..num_t {
        let p = scratch.pos[idx];
        let g = scratch.neg[idx];
        if ((p & a1) | (g & a0)) != 0 {
            continue;
        }
        let rp = p & !a0;
        let rg = g & !a1;
        let rem = rp | rg;
        if rem == 0 {
            return; // UNSAT: odd time 2*idx+1 cannot be covered by any lift
        }
        if (rem & (rem - 1)) == 0 {
            if rp != 0 {
                a1 |= rp;
            } else {
                a0 |= rg;
            }
        } else {
            scratch.clauses.push(SatClause { pos: p, neg: g });
        }
    }

    // Duplicate-value symmetry: if parent[i] == parent[i+1], enforce δ_i <= δ_{i+1}
    for i in 0..n.saturating_sub(1) {
        if parent[i] == parent[i + 1] {
            scratch.clauses.push(SatClause {
                pos: 1u32 << (i + 1),
                neg: 1u32 << i,
            });
        }
    }

    let all_vars = (1u32 << n) - 1;
    scratch.raw.clear();
    let mut buf = [0u32; MAX_N];
    let init_len = scratch.clauses.len();

    fn sat_dfs(
        n: usize,
        m: u32,
        m2: u32,
        parent: &[u32],
        clauses: &mut [SatClause],
        mut act_len: usize,
        all_vars: u32,
        mut a0: u32,
        mut a1: u32,
        buf: &mut [u32; MAX_N],
        raw: &mut Vec<SmallVec>,
    ) {
        let mut pick_var = 0u32;
        loop {
            let mut propagated = false;
            let mut best_len = u32::MAX;
            let mut i = 0;
            while i < act_len {
                let cl = clauses[i];
                if ((cl.pos & a1) | (cl.neg & a0)) != 0 {
                    act_len -= 1;
                    clauses.swap(i, act_len);
                    continue;
                }
                let rem_pos = cl.pos & !a0;
                let rem_neg = cl.neg & !a1;
                let rem = rem_pos | rem_neg;
                if rem == 0 {
                    return;
                }
                if (rem & (rem - 1)) == 0 {
                    if rem_pos != 0 {
                        a1 |= rem_pos;
                    } else {
                        a0 |= rem_neg;
                    }
                    act_len -= 1;
                    clauses.swap(i, act_len);
                    propagated = true;
                    continue;
                }
                let cnt = rem.count_ones();
                if cnt < best_len {
                    best_len = cnt;
                    pick_var = rem.trailing_zeros();
                }
                i += 1;
            }
            if !propagated {
                break;
            }
        }

        let unassigned = all_vars & !(a0 | a1);
        if unassigned == 0 {
            let mut has_odd = false;
            for i in 0..n {
                let v = if (a1 >> i) & 1 != 0 {
                    parent[i] + m
                } else {
                    parent[i]
                };
                let f = if v <= m { v } else { m2 - v };
                if (f & 1) == 1 {
                    has_odd = true;
                }
                buf[i] = f;
            }
            if has_odd {
                buf[..n].sort_unstable();
                raw.push(SmallVec::from_slice(&buf[..n]));
            }
            return;
        }

        if act_len == 0 {
            pick_var = unassigned.trailing_zeros();
        }
        let bit = 1u32 << pick_var;
        sat_dfs(n, m, m2, parent, clauses, act_len, all_vars, a0 | bit, a1, buf, raw);
        sat_dfs(n, m, m2, parent, clauses, act_len, all_vars, a0, a1 | bit, buf, raw);
    }

    sat_dfs(
        n,
        m,
        m2,
        parent,
        &mut scratch.clauses,
        init_len,
        all_vars,
        a0,
        a1,
        &mut buf,
        &mut scratch.raw,
    );

    if scratch.raw.is_empty() {
        return;
    }
    if scratch.raw.len() == 1 && !need_canon_single {
        out_children.push(scratch.raw[0]);
        return;
    }
    if scratch.raw.len() == 1 {
        out_children.push(canon_vec_fast(scratch.raw[0].as_slice(), q, e + 1, inv_tbl));
        return;
    }

    // Deduplicate >= 2 children by canonical orbit key mod 2M
    let mut seen: HashSet<SmallVec> = HashSet::with_capacity(scratch.raw.len());
    for &w in &scratch.raw {
        let c = canon_vec_fast(w.as_slice(), q, e + 1, inv_tbl);
        if seen.insert(c) {
            out_children.push(c);
        }
    }
}

/// Precompute max odd times covered by any single residue `r ∈ [1, M]` (`q ∤ r`) mod `2M`.
fn max_odd_coverage(n: u32, q: u32, m: u32) -> usize {
    let m2 = 2 * m;
    let thresh = (m2 - 1) / (n + 1);
    let num_t = ((m + 1) / 2) as usize;
    let mut best = 0usize;
    for r in 1..=m {
        if r % q == 0 {
            continue;
        }
        let step = {
            let s = r + r;
            if s >= m2 { s - m2 } else { s }
        };
        let mut cur = r;
        let mut cnt = 0usize;
        for _ in 0..num_t {
            let d = if cur <= m { cur } else { m2 - cur };
            if d <= thresh {
                cnt += 1;
            }
            cur += step;
            if cur >= m2 {
                cur -= m2;
            }
        }
        if cnt > best {
            best = cnt;
        }
    }
    best
}

/// Lift a partial tuple `parent` (`len < n`) from `M` to `2M` with uncovered-time budget pruning.
fn lift_partial_mod_2m(
    n: usize,
    q: u32,
    e: usize,
    parent: &[u32],
    max_uncov_budget: usize,
    inv_tbl: &InvTables,
    scratch: &mut LiftScratch,
    out_children: &mut Vec<SmallVec>,
) {
    out_children.clear();
    let len = parent.len();
    let m = q << e;
    let m2 = m << 1;

    let num_t = build_odd_clauses(n, m, parent, scratch);
    scratch.clauses.clear();
    let mut base_uncov = 0usize;
    for idx in 0..num_t {
        let p = scratch.pos[idx];
        let g = scratch.neg[idx];
        if (p | g) == 0 {
            base_uncov += 1;
            if base_uncov > max_uncov_budget {
                return;
            }
        } else {
            scratch.clauses.push(SatClause { pos: p, neg: g });
        }
    }

    let mut a0 = 0u32;
    let a1 = 0u32;
    if e >= 1 {
        for i in 0..len {
            if (parent[i] & 1) == 1 {
                a0 |= 1u32 << i;
                break;
            }
        }
    }

    let all_vars = (1u32 << len) - 1;
    let mut seen: HashSet<SmallVec> = HashSet::new();
    let mut buf = [0u32; MAX_N];

    #[allow(clippy::too_many_arguments)]
    fn partial_dfs(
        len: usize,
        q: u32,
        e: usize,
        m: u32,
        m2: u32,
        parent: &[u32],
        clauses: &[SatClause],
        all_vars: u32,
        a0: u32,
        a1: u32,
        base_uncov: usize,
        budget: usize,
        inv_tbl: &InvTables,
        buf: &mut [u32; MAX_N],
        seen: &mut HashSet<SmallVec>,
        out_children: &mut Vec<SmallVec>,
    ) {
        let mut falsified = base_uncov;
        let mut best_var = u32::MAX;
        let mut best_len = u32::MAX;
        for cl in clauses {
            if ((cl.pos & a1) | (cl.neg & a0)) != 0 {
                continue;
            }
            let rem = (cl.pos & !a0) | (cl.neg & !a1);
            if rem == 0 {
                falsified += 1;
                if falsified > budget {
                    return;
                }
            } else {
                let cnt = rem.count_ones();
                if cnt < best_len {
                    best_len = cnt;
                    best_var = rem.trailing_zeros();
                }
            }
        }

        let unassigned = all_vars & !(a0 | a1);
        if unassigned == 0 {
            for i in 0..len {
                let v = if (a1 >> i) & 1 != 0 {
                    parent[i] + m
                } else {
                    parent[i]
                };
                buf[i] = if v <= m { v } else { m2 - v };
            }
            let c = canon_vec_fast(&buf[..len], q, e + 1, inv_tbl);
            if seen.insert(c) {
                out_children.push(c);
            }
            return;
        }

        let pick = if best_var != u32::MAX {
            best_var
        } else {
            unassigned.trailing_zeros()
        };
        let bit = 1u32 << pick;

        let can_0 = !(pick > 0
            && parent[pick as usize] == parent[(pick - 1) as usize]
            && ((a1 >> (pick - 1)) & 1 != 0));
        let can_1 = !(pick + 1 < len as u32
            && parent[pick as usize] == parent[(pick + 1) as usize]
            && ((a0 >> (pick + 1)) & 1 != 0));

        if can_0 {
            partial_dfs(
                len, q, e, m, m2, parent, clauses, all_vars, a0 | bit, a1, base_uncov, budget,
                inv_tbl, buf, seen, out_children,
            );
        }
        if can_1 {
            partial_dfs(
                len, q, e, m, m2, parent, clauses, all_vars, a0, a1 | bit, base_uncov, budget,
                inv_tbl, buf, seen, out_children,
            );
        }
    }

    partial_dfs(
        len,
        q,
        e,
        m,
        m2,
        parent,
        &scratch.clauses,
        all_vars,
        a0,
        a1,
        base_uncov,
        max_uncov_budget,
        inv_tbl,
        &mut buf,
        &mut seen,
        out_children,
    );
}

// ============================================================================
// Recursive PrimeLiftTree Engine
// ============================================================================

struct TreeContext {
    n: usize,
    q: u32,
    max_e: usize,
    inv_tbl: InvTables,
    wshift: WShiftTable,
    tight_keys: Vec<Vec<SmallVec>>,
    tight_hists: Vec<Vec<[u8; 9]>>,
    max_odd_cov: Vec<usize>,
    level_orbits: Vec<AtomicU64>,
    closed_div: AtomicU64,
    closed_wshift: AtomicU64,
    closed_tight: AtomicU64,
    nodes_visited: AtomicU64,
    survivors: Mutex<Vec<(usize, SmallVec)>>,
    tight_hits: Mutex<Vec<(usize, SmallVec)>>,
    stop: AtomicBool,
    deadline: Instant,
}

impl TreeContext {
    fn new(n: usize, q: u32, q0: u32, max_e: usize, timeout_ms: u64) -> Self {
        let require_coprime = is_prime((n + 1) as u32);
        let inv_tbl = InvTables::new(q, max_e);
        let wshift = WShiftTable::new(n as u32);
        let mut tight_keys = Vec::with_capacity(max_e + 1);
        let mut tight_hists = Vec::with_capacity(max_e + 1);
        let mut max_odd_cov = vec![0usize; max_e + 1];
        for e in 0..=max_e {
            let m = q.checked_shl(e as u32).unwrap_or(u32::MAX);
            if m != u32::MAX && m >= q0 && (!require_coprime || gcd(m, (n + 1) as u32) == 1) {
                let keys = tight_canon_keys(n, q, e, &inv_tbl);
                let hists: Vec<[u8; 9]> = keys.iter().map(|k| two_adic_hist(k.as_slice(), e)).collect();
                tight_keys.push(keys);
                tight_hists.push(hists);
            } else {
                tight_keys.push(Vec::new());
                tight_hists.push(Vec::new());
            }
            if e >= 1 && m != u32::MAX {
                max_odd_cov[e] = max_odd_coverage(n as u32, q, m / 2);
            }
        }
        let level_orbits = (0..=max_e).map(|_| AtomicU64::new(0)).collect();
        Self {
            n,
            q,
            max_e,
            inv_tbl,
            wshift,
            tight_keys,
            tight_hists,
            max_odd_cov,
            level_orbits,
            closed_div: AtomicU64::new(0),
            closed_wshift: AtomicU64::new(0),
            closed_tight: AtomicU64::new(0),
            nodes_visited: AtomicU64::new(0),
            survivors: Mutex::new(Vec::new()),
            tight_hits: Mutex::new(Vec::new()),
            stop: AtomicBool::new(false),
            deadline: Instant::now() + std::time::Duration::from_millis(timeout_ms),
        }
    }

    #[inline(always)]
    fn check_timeout(&self) -> bool {
        let nv = self.nodes_visited.fetch_add(1, Ordering::Relaxed);
        if (nv & 1023) == 0 {
            if self.stop.load(Ordering::Relaxed) || Instant::now() >= self.deadline {
                self.stop.store(true, Ordering::Relaxed);
                return true;
            }
        }
        self.stop.load(Ordering::Relaxed)
    }

    /// Close a full `n`-tuple `w` at level `e` (`M = q << e`).
    fn explore_full(&self, e: usize, w: SmallVec, scratch: &mut LiftScratch) {
        if self.check_timeout() {
            return;
        }
        self.level_orbits[e].fetch_add(1, Ordering::Relaxed);

        // 1. divLeaf 2
        if e >= 1 && is_all_even(w.as_slice()) {
            self.closed_div.fetch_add(1, Ordering::Relaxed);
            return;
        }

        // 2. closedLeaf d (division-free precomputed weighted shift W)
        if e >= 1 && self.wshift.closes(self.n, e, w.as_slice(), 0) {
            self.closed_wshift.fetch_add(1, Ordering::Relaxed);
            return;
        }

        // 3. tightLeaf (guarded by ~5ns 2-adic valuation histogram filter before canon_vec_fast!)
        if !self.tight_keys[e].is_empty() {
            let h = two_adic_hist(w.as_slice(), e);
            if self.tight_hists[e].contains(&h) {
                let cw = canon_vec_fast(w.as_slice(), self.q, e, &self.inv_tbl);
                if self.tight_keys[e].contains(&cw) {
                    self.closed_tight.fetch_add(1, Ordering::Relaxed);
                    let mut th = self.tight_hits.lock().unwrap();
                    if !th.contains(&(e, cw)) {
                        th.push((e, cw));
                    }
                    return;
                }
            }
        }

        // 4. Max depth
        if e >= self.max_e {
            let cw = canon_vec_fast(w.as_slice(), self.q, e, &self.inv_tbl);
            let mut sv = self.survivors.lock().unwrap();
            if sv.len() < 1024 {
                sv.push((e, cw));
            }
            return;
        }

        // 5. Lift M -> 2M (reusing per-depth children buffer — zero heap allocation!)
        // Skip canonicalization for single children: tightLeaf above canonicalizes on demand
        // only when the 2-adic valuation histogram matches!
        let mut children = std::mem::take(&mut scratch.level_children[e]);
        lift_full_mod_2m(
            self.n,
            self.q,
            e,
            w.as_slice(),
            false,
            &self.inv_tbl,
            scratch,
            &mut children,
        );
        for &child in &children {
            if self.stop.load(Ordering::Relaxed) {
                break;
            }
            self.explore_full(e + 1, child, scratch);
        }
        scratch.level_children[e] = children;
    }

    /// Collect all canonical minimal completions of a partial tuple `w` (`len < n`) at level `e`
    /// that cover all odd times mod `M = q << e`, deduplicating them in `completed_at_e` BEFORE
    /// lifting to `e + 1`.
    fn complete_at_level(
        &self,
        e: usize,
        w: SmallVec,
        forbidden: &mut Vec<u32>,
        completed_at_e: &mut HashSet<SmallVec>,
    ) {
        if self.check_timeout() {
            return;
        }
        let len = w.len as usize;
        let d_rem = self.n - len;
        let m = self.q << e;

        if e >= 1 && self.wshift.closes(self.n, e, w.as_slice(), d_rem) {
            self.closed_wshift.fetch_add(1, Ordering::Relaxed);
            return;
        }

        // Find uncovered odd times mod M using zero-division additive stepping
        let half = m / 2;
        let num_t = ((half + 1) / 2) as usize; // odd t = 1, 3, ..., <= half
        let thresh = (m - 1) / ((self.n as u32) + 1);
        let mut cov_flags = vec![false; num_t];
        for &v_raw in w.as_slice() {
            let v = if v_raw >= m { v_raw % m } else { v_raw };
            let step = {
                let s = v + v;
                if s >= m { s - m } else { s }
            };
            let mut r = v;
            for flag in cov_flags.iter_mut() {
                if !*flag {
                    let d = if r <= half { r } else { m - r };
                    if d <= thresh {
                        *flag = true;
                    }
                }
                r += step;
                if r >= m {
                    r -= m;
                }
            }
        }
        let mut uncov_times: Vec<u32> = Vec::new();
        for (idx, &is_cov) in cov_flags.iter().enumerate() {
            if !is_cov {
                uncov_times.push((2 * idx + 1) as u32);
            }
        }

        if uncov_times.is_empty() {
            // All odd times covered!
            if e >= 1 && is_all_even(w.as_slice()) {
                if len == self.n {
                    self.closed_div.fetch_add(1, Ordering::Relaxed);
                    return;
                }
                // Primitive completion MUST have at least one odd free coordinate!
                // Branch on all odd r in 1..=half (q ∤ r), deduplicated by canon_vec_fast.
                let mut next_buf = [0u32; MAX_N];
                next_buf[..len].copy_from_slice(w.as_slice());
                let mut r = 1u32;
                while r <= half {
                    if r % self.q != 0 && !forbidden.contains(&r) {
                        next_buf[len] = r;
                        completed_at_e.insert(canon_vec_fast(
                            &next_buf[..len + 1],
                            self.q,
                            e,
                            &self.inv_tbl,
                        ));
                    }
                    r += 2;
                }
                return;
            }
            completed_at_e.insert(canon_vec_fast(w.as_slice(), self.q, e, &self.inv_tbl));
            return;
        }

        if d_rem == 0 || uncov_times.len() > d_rem * self.max_odd_cov[e] {
            return;
        }

        // MRV: pick uncovered odd time with fewest valid candidates r in 1..=half (q ∤ r).
        // Fast path: when q ∤ ut (almost always), ut is a unit mod M, so r ≡ ± s * ut^{-1} (mod M)
        // for s in 1..=thresh — O(thresh) instead of O(M/2)!
        let mut best_cands: Vec<u32> = Vec::new();
        let mut best_cnt = usize::MAX;
        let mut cands_buf: Vec<u32> = Vec::new();
        let m64 = m as u64;
        for &ut in &uncov_times {
            cands_buf.clear();
            let inv_ut = self.inv_tbl.get_inv(e, ut);
            if inv_ut != 0 {
                let inv64 = inv_ut as u64;
                for s in 1..=thresh {
                    let r = fold_mod((s as u64) * inv64, m64);
                    if r == 0 || r % self.q == 0 || forbidden.contains(&r) {
                        continue;
                    }
                    if !cands_buf.contains(&r) {
                        cands_buf.push(r);
                    }
                }
            } else {
                // ut is a multiple of q (e.g., ut = q, meaning time 1/2 -> any even r works)
                for r in 1..=half {
                    if r % self.q == 0 || forbidden.contains(&r) {
                        continue;
                    }
                    if fold_mod((ut as u64) * (r as u64), m64) <= thresh {
                        cands_buf.push(r);
                    }
                }
            }
            if cands_buf.is_empty() {
                return;
            }
            if cands_buf.len() < best_cnt {
                best_cnt = cands_buf.len();
                best_cands.clear();
                best_cands.extend_from_slice(&cands_buf);
                if best_cnt == 1 {
                    break;
                }
            }
        }

        let saved_forb = forbidden.len();
        let mut next_buf = [0u32; MAX_N];
        next_buf[..len].copy_from_slice(w.as_slice());

        for &r in &best_cands {
            if self.stop.load(Ordering::Relaxed) {
                break;
            }
            next_buf[len] = r;
            let mut next_w = SmallVec::from_slice(&next_buf[..len + 1]);
            next_w.data[..len + 1].sort_unstable();
            self.complete_at_level(e, next_w, forbidden, completed_at_e);
            forbidden.push(r);
        }
        forbidden.truncate(saved_forb);
    }

    /// Close a partial canonical tuple `w` (`len < n`) that ALREADY covers all times at level `e`.
    fn explore_partial(&self, e: usize, w: SmallVec, scratch: &mut LiftScratch) {
        if self.check_timeout() {
            return;
        }
        let len = w.len as usize;
        if len == self.n {
            self.explore_full(e, w, scratch);
            return;
        }
        self.level_orbits[e].fetch_add(1, Ordering::Relaxed);
        let d_rem = self.n - len;

        if e >= 1 && self.wshift.closes(self.n, e, w.as_slice(), d_rem) {
            self.closed_wshift.fetch_add(1, Ordering::Relaxed);
            return;
        }

        if e >= self.max_e {
            let mut sv = self.survivors.lock().unwrap();
            if sv.len() < 1024 {
                sv.push((e, w));
            }
            return;
        }

        // Lift partial tuple from M to 2M, then complete & deduplicate all resulting orbits at e+1!
        let mut lifted = Vec::new();
        let budget = d_rem * self.max_odd_cov[e + 1];
        lift_partial_mod_2m(
            self.n,
            self.q,
            e,
            w.as_slice(),
            budget,
            &self.inv_tbl,
            scratch,
            &mut lifted,
        );

        let mut completed_next: HashSet<SmallVec> = HashSet::new();
        let mut forb = Vec::new();
        for child in lifted {
            if self.stop.load(Ordering::Relaxed) {
                return;
            }
            forb.clear();
            self.complete_at_level(e + 1, child, &mut forb, &mut completed_next);
        }

        for next_w in completed_next {
            if self.stop.load(Ordering::Relaxed) {
                return;
            }
            self.explore_partial(e + 1, next_w, scratch);
        }
    }
}

// ============================================================================
// Top-level Solve Driver
// ============================================================================

struct SolveReport {
    n: usize,
    q: u32,
    q0: u32,
    max_e: usize,
    band1: bool,
    horn_words: u64,
    l1_roots: usize,
    l1_hash: u128,
    work_items: usize,
    total_work_items: usize,
    verdict: &'static str,
    wall_ms: f64,
    nodes: u64,
    level_orbits: Vec<u64>,
    closed_div: u64,
    closed_wshift: u64,
    closed_tight: u64,
    tight_hits: Vec<(usize, SmallVec)>,
    survivors: usize,
}

#[allow(clippy::too_many_arguments)]
fn solve_tree_pure_full(
    n: usize,
    q: u32,
    threads: usize,
    timeout_ms: u64,
    max_e_opt: Option<usize>,
    q0_opt: Option<u32>,
    shard: (usize, usize),
) -> SolveReport {
    let t0 = Instant::now();
    let q0 = q0_opt.unwrap_or_else(|| default_q0(n as u32));
    let default_max_e = {
        let mut e = 4usize;
        while ((q as u64) << e) < (q0 as u64) && e < 10 {
            e += 1;
        }
        (e + 3).min(8)
    };
    let max_e = max_e_opt.unwrap_or(default_max_e);
    let ctx = Arc::new(TreeContext::new(n, q, q0, max_e, timeout_ms));
    let threads = threads.max(1);
    let max_m = (q as usize) << max_e;
    let (shard_idx, shard_total) = shard;

    let cap_n = (n + 1) as u32;
    let band1 = q > cap_n && q < 2 * cap_n;

    let (horn_words, l1_roots, l1_hash, work_items, total_work_items) = if band1 {
        let horn = band1_dyadic_horn(n, q, &ctx.inv_tbl);
        let total_items = horn.orbits_2q.len();
        let shard_orbits: Vec<SmallVec> = if shard_total <= 1 {
            horn.orbits_2q
        } else {
            horn.orbits_2q
                .into_iter()
                .enumerate()
                .filter_map(|(idx, o)| if idx % shard_total == shard_idx { Some(o) } else { None })
                .collect()
        };
        let shard_len = shard_orbits.len();
        if std::env::var("LR_SHARD_INFO").is_ok() || shard_total > 1 {
            eprintln!("SHARD {shard_idx}/{shard_total}: {shard_len} of {total_items} work items");
        }
        let mut l1_hash = 0u128;
        for o in &shard_orbits {
            l1_hash = l1_hash.wrapping_add(l1_tuple_hash128(q, o.as_slice()));
        }
        let orbits = Arc::new(shard_orbits);
        let next_idx = Arc::new(AtomicUsize::new(0));

        std::thread::scope(|s| {
            for _ in 0..threads.min(shard_len.max(1)) {
                let ctx = Arc::clone(&ctx);
                let orbits = Arc::clone(&orbits);
                let next_idx = Arc::clone(&next_idx);
                s.spawn(move || {
                    let mut scratch = LiftScratch::new(max_m, max_e);
                    loop {
                        if ctx.stop.load(Ordering::Relaxed) {
                            break;
                        }
                        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                        if idx >= orbits.len() {
                            break;
                        }
                        ctx.explore_full(1, orbits[idx], &mut scratch);
                    }
                });
            }
        });
        (horn.horn_words_nonempty, shard_len, l1_hash, shard_len, total_items)
    } else {
        match enumerate_minimal_covers(n, q, &ctx.inv_tbl, &ctx.stop, ctx.deadline) {
            Ok(all_covers) => {
                let total_items = all_covers.len();
                let shard_covers: Vec<SmallVec> = if shard_total <= 1 {
                    all_covers
                } else {
                    all_covers
                        .into_iter()
                        .enumerate()
                        .filter_map(|(idx, c)| if idx % shard_total == shard_idx { Some(c) } else { None })
                        .collect()
                };
                let shard_len = shard_covers.len();
                if std::env::var("LR_SHARD_INFO").is_ok() || shard_total > 1 {
                    eprintln!("SHARD {shard_idx}/{shard_total}: {shard_len} of {total_items} work items");
                }
                let mut l1_hash = 0u128;
                for c in &shard_covers {
                    l1_hash = l1_hash.wrapping_add(l1_tuple_hash128(q, c.as_slice()));
                }
                let covers = Arc::new(shard_covers);
                let next_idx = Arc::new(AtomicUsize::new(0));
                std::thread::scope(|s| {
                    for _ in 0..threads.min(shard_len.max(1)) {
                        let ctx = Arc::clone(&ctx);
                        let covers = Arc::clone(&covers);
                        let next_idx = Arc::clone(&next_idx);
                        s.spawn(move || {
                            let mut scratch = LiftScratch::new(max_m, max_e);
                            loop {
                                if ctx.stop.load(Ordering::Relaxed) {
                                    break;
                                }
                                let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                                if idx >= covers.len() {
                                    break;
                                }
                                let c = covers[idx];
                                if c.len as usize == n {
                                    ctx.explore_full(0, c, &mut scratch);
                                } else {
                                    ctx.explore_partial(0, c, &mut scratch);
                                }
                            }
                        });
                    }
                });
                (0u64, shard_len, l1_hash, shard_len, total_items)
            }
            Err(()) => (0u64, 0, 0u128, 0, 0),
        }
    };

    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let timed_out = ctx.stop.load(Ordering::Relaxed);
    let survivors = ctx.survivors.lock().unwrap().len();
    let tight_hits = ctx.tight_hits.lock().unwrap().clone();
    let closed_tight = ctx.closed_tight.load(Ordering::Relaxed);

    let verdict = if timed_out {
        "TIMEOUT"
    } else if survivors > 0 {
        "SURVIVOR"
    } else if closed_tight > 0 {
        "TIGHT"
    } else {
        "EMPTY"
    };

    let level_orbits: Vec<u64> = ctx
        .level_orbits
        .iter()
        .map(|a| a.load(Ordering::Relaxed))
        .collect();

    SolveReport {
        n,
        q,
        q0,
        max_e,
        band1,
        horn_words,
        l1_roots,
        l1_hash,
        work_items,
        total_work_items,
        verdict,
        wall_ms,
        nodes: ctx.nodes_visited.load(Ordering::Relaxed),
        level_orbits,
        closed_div: ctx.closed_div.load(Ordering::Relaxed),
        closed_wshift: ctx.closed_wshift.load(Ordering::Relaxed),
        closed_tight,
        tight_hits,
        survivors,
    }
}

#[cfg(test)]
fn solve_tree_pure(
    n: usize,
    q: u32,
    threads: usize,
    timeout_ms: u64,
    max_e_opt: Option<usize>,
    q0_opt: Option<u32>,
) -> SolveReport {
    solve_tree_pure_full(n, q, threads, timeout_ms, max_e_opt, q0_opt, (0, 1))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!(
            "Usage: {} <n> <p> [--threads T] [--timeout-ms MS] [--max-e E] [--q0 Q0] [--shard i/N] [--no-wgain] [--trace]",
            args[0]
        );
        std::process::exit(2);
    }
    let n: usize = args[1].parse().expect("invalid n");
    let q: u32 = args[2].parse().expect("invalid p");
    assert!(n >= 2 && n <= MAX_N, "n must be in 2..={MAX_N}");
    assert!(is_prime(q) && q > (n + 1) as u32, "p must be prime > n+1");

    let mut threads: usize = 4;
    let mut timeout_ms: u64 = 12000;
    let mut max_e: Option<usize> = None;
    let mut q0: Option<u32> = None;
    let mut shard: (usize, usize) = std::env::var("LR_SHARD")
        .ok()
        .map(|s| parse_shard_spec(&s))
        .unwrap_or((0, 1));
    let mut trace = false;

    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("invalid --threads");
            }
            "--timeout-ms" => {
                i += 1;
                timeout_ms = args[i].parse().expect("invalid --timeout-ms");
            }
            "--max-e" => {
                i += 1;
                max_e = Some(args[i].parse().expect("invalid --max-e"));
            }
            "--q0" => {
                i += 1;
                q0 = Some(args[i].parse().expect("invalid --q0"));
            }
            "--shard" => {
                i += 1;
                shard = parse_shard_spec(&args[i]);
            }
            "--no-wgain" => {
                // Accepted for uniform --ref-cpu CLI parity across engines
            }
            "--trace" => {
                trace = true;
            }
            other => {
                eprintln!("Unknown argument: {other}");
                std::process::exit(2);
            }
        }
        i += 1;
    }

    let rep = solve_tree_pure_full(n, q, threads, timeout_ms, max_e, q0, shard);

    if trace {
        eprintln!(
            "[lr_tree_pure] k={} (n={}) q={} Q0={} max_e={} band1={} shard={}/{} verdict={} wall={:.2}ms l1_hash={:032x}",
            rep.n + 1,
            rep.n,
            rep.q,
            rep.q0,
            rep.max_e,
            rep.band1,
            shard.0,
            shard.1,
            rep.verdict,
            rep.wall_ms,
            rep.l1_hash
        );
        if rep.band1 {
            eprintln!(
                "  DyadicHorn (Prop 2.5): horn_words={} primitive_orbits_2q={}",
                rep.horn_words, rep.l1_roots
            );
        } else {
            eprintln!("  Minimal covers (s<=n): l1_orbits={}", rep.l1_roots);
        }
        for (e, &cnt) in rep.level_orbits.iter().enumerate() {
            if cnt > 0 {
                eprintln!("  level 2^{}*{} = {}: {} orbits", e, rep.q, rep.q << e, cnt);
            }
        }
        eprintln!(
            "  closures: divLeaf={} wshift={} tightLeaf={} survivors={}",
            rep.closed_div, rep.closed_wshift, rep.closed_tight, rep.survivors
        );
        for (e, v) in &rep.tight_hits {
            eprintln!(
                "  tight orbit at 2^{}*{} = {}: {:?}",
                e,
                rep.q,
                rep.q << e,
                v.as_slice()
            );
        }
    }

    println!(
        "{{\"verdict\":\"{}\",\"wall_ms\":{:.2},\"nodes\":{},\"l1_covers\":{},\"l1_hash\":\"{:032x}\",\"work_items\":{},\"total_work_items\":{},\"horn_words\":{},\"survivors\":{},\"closed_tight\":{},\"closed_wshift\":{},\"closed_div\":{}}}",
        rep.verdict,
        rep.wall_ms,
        rep.nodes,
        rep.l1_roots,
        rep.l1_hash,
        rep.work_items,
        rep.total_work_items,
        rep.horn_words,
        rep.survivors,
        rep.closed_tight,
        rep.closed_wshift,
        rep.closed_div
    );
}

// ============================================================================
// Unit & Regression Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_q37_horn_exact_trace() {
        let inv_tbl = InvTables::new(37, 2);
        let horn = band1_dyadic_horn(18, 37, &inv_tbl);
        assert_eq!(horn.horn_words_nonempty, 16_156);
        assert_eq!(horn.orbits_2q.len(), 905);

        let rep = solve_tree_pure(18, 37, 4, 10_000, Some(5), Some(325));
        assert_eq!(rep.verdict, "TIGHT");
        assert_eq!(rep.survivors, 0);
        assert_eq!(rep.horn_words, 16_156);
        assert_eq!(rep.l1_roots, 905);
        assert_eq!(rep.level_orbits[1], 905);
        assert_eq!(rep.closed_tight, 1);
        assert_eq!(rep.tight_hits.len(), 1);
        assert_eq!(rep.tight_hits[0].0, 4); // 16 * 37 = 592
        assert_eq!(
            rep.tight_hits[0].1.as_slice(),
            &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
        );
    }

    #[test]
    fn test_band1_small_primes() {
        for &q in &[17u32, 19, 23] {
            let rep = solve_tree_pure(11, q, 2, 5000, Some(6), Some(default_q0(11)));
            assert!(
                rep.verdict == "EMPTY" || rep.verdict == "TIGHT",
                "k=12 q={q} unexpected verdict {}",
                rep.verdict
            );
        }
    }

    #[test]
    fn test_canon_vec_invariance() {
        let m = 4 * 37u32;
        let v = [1u32, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18];
        let c0 = canon_vec(&v, m);
        let mut v2 = [0u32; 18];
        for i in 0..18 {
            let x = (23 * v[17 - i]) % m;
            v2[i] = if i % 2 == 0 { x } else { (m - x) % m };
        }
        let c1 = canon_vec(&v2, m);
        assert_eq!(c0, c1);
    }

    #[test]
    fn test_band2_small_primes() {
        // Test Band-2+ minimal-cover enumeration + partial-tuple lifting on k=7 (n=6, 2N=14)
        for &q in &[17u32, 19, 23, 29] {
            let rep = solve_tree_pure(6, q, 2, 5000, Some(6), Some(default_q0(6)));
            assert!(
                rep.verdict == "EMPTY" || rep.verdict == "TIGHT",
                "k=7 q={q} unexpected verdict {}",
                rep.verdict
            );
        }
        // Also verify Band-1 parity on k=15 (n=14) q=29 and k=16 (n=15) q=31
        let r15 = solve_tree_pure(14, 29, 4, 5000, Some(6), Some(default_q0(14)));
        assert_eq!(r15.verdict, "TIGHT");
        assert_eq!(r15.survivors, 0);
        let r16 = solve_tree_pure(15, 31, 4, 5000, Some(6), Some(default_q0(15)));
        assert_eq!(r16.verdict, "TIGHT");
        assert_eq!(r16.survivors, 0);
    }

    #[test]
    fn test_sharding_and_l1_hash_invariance() {
        // Band-1 (k=15 q=29) and Band-2+ (k=7 q=29): verify exact partition & additive l1_hash
        for &(n, q, max_e) in &[(14usize, 29u32, 6usize), (6, 29, 6)] {
            let full = solve_tree_pure_full(n, q, 4, 10_000, Some(max_e), Some(default_q0(n as u32)), (0, 1));
            let single = solve_tree_pure_full(n, q, 1, 10_000, Some(max_e), Some(default_q0(n as u32)), (0, 1));
            assert_eq!(full.verdict, single.verdict);
            assert_eq!(full.l1_roots, single.l1_roots);
            assert_eq!(full.l1_hash, single.l1_hash);
            assert_ne!(full.l1_hash, 0);
            assert_eq!(full.work_items, full.total_work_items);

            let mut sum_l1 = 0usize;
            let mut sum_hash = 0u128;
            let mut sum_items = 0usize;
            let mut any_tight = false;
            for si in 0..4 {
                let sh = solve_tree_pure_full(
                    n,
                    q,
                    2,
                    10_000,
                    Some(max_e),
                    Some(default_q0(n as u32)),
                    (si, 4),
                );
                assert_eq!(sh.total_work_items, full.total_work_items);
                assert!(sh.verdict == "EMPTY" || sh.verdict == "TIGHT");
                if sh.verdict == "TIGHT" {
                    any_tight = true;
                }
                sum_l1 += sh.l1_roots;
                sum_hash = sum_hash.wrapping_add(sh.l1_hash);
                sum_items += sh.work_items;
            }
            assert_eq!(sum_items, full.total_work_items);
            assert_eq!(sum_l1, full.l1_roots);
            assert_eq!(sum_hash, full.l1_hash);
            assert_eq!(any_tight, full.verdict == "TIGHT");
        }
    }
}
