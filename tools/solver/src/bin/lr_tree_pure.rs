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
use std::hash::{BuildHasher, Hash, Hasher};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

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
    fn get(&self, idx: usize) -> bool {
        (self.0[idx >> 6] >> (idx & 63)) & 1 != 0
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

/// Compact 512-bit mask for level-`e` odd times (`num_t <= 512`, `m <= 2048`).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
struct Mask512([u64; 8]);

impl Mask512 {
    #[inline(always)]
    fn zero() -> Self {
        Self([0; 8])
    }

    #[inline(always)]
    fn all_bits(n: usize) -> Self {
        let mut w = [0u64; 8];
        let full = n / 64;
        let rem = n % 64;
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
    fn get(&self, idx: usize) -> bool {
        (self.0[idx >> 6] >> (idx & 63)) & 1 != 0
    }

    #[inline(always)]
    fn is_zero(&self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3] | self.0[4] | self.0[5] | self.0[6] | self.0[7]) == 0
    }

    #[inline(always)]
    fn union(&self, other: &Self) -> Self {
        let mut out = [0u64; 8];
        for i in 0..8 {
            out[i] = self.0[i] | other.0[i];
        }
        Self(out)
    }

    #[inline(always)]
    fn and(&self, other: &Self) -> Self {
        let mut out = [0u64; 8];
        for i in 0..8 {
            out[i] = self.0[i] & other.0[i];
        }
        Self(out)
    }

    #[inline(always)]
    fn and_not(&self, other: &Self) -> Self {
        let mut out = [0u64; 8];
        for i in 0..8 {
            out[i] = self.0[i] & !other.0[i];
        }
        Self(out)
    }

    #[inline(always)]
    fn iter_ones(&self) -> Mask512Iter {
        Mask512Iter {
            words: self.0,
            word_idx: 0,
        }
    }
}

struct Mask512Iter {
    words: [u64; 8],
    word_idx: usize,
}

impl Iterator for Mask512Iter {
    type Item = usize;

    #[inline(always)]
    fn next(&mut self) -> Option<usize> {
        while self.word_idx < 8 {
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

/// Generic fixed-width bitmask (`W * 64` bits) for zero-allocation monomorphized `CompleteMasks<TW, CW>`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct BitMask<const W: usize>([u64; W]);

impl<const W: usize> BitMask<W> {
    #[inline(always)]
    fn zero() -> Self {
        Self([0u64; W])
    }

    #[inline(always)]
    fn all_bits(n: usize) -> Self {
        let mut w = [0u64; W];
        let full = n / 64;
        let rem = n % 64;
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
    fn get(&self, idx: usize) -> bool {
        (self.0[idx >> 6] >> (idx & 63)) & 1 != 0
    }

    #[inline(always)]
    fn or_assign(&mut self, other: &Self) {
        for i in 0..W {
            self.0[i] |= other.0[i];
        }
    }

    #[inline(always)]
    fn is_zero(&self) -> bool {
        let mut acc = 0u64;
        for i in 0..W {
            acc |= self.0[i];
        }
        acc == 0
    }

    #[inline(always)]
    fn union(&self, other: &Self) -> Self {
        let mut out = [0u64; W];
        for i in 0..W {
            out[i] = self.0[i] | other.0[i];
        }
        Self(out)
    }

    #[inline(always)]
    fn and(&self, other: &Self) -> Self {
        let mut out = [0u64; W];
        for i in 0..W {
            out[i] = self.0[i] & other.0[i];
        }
        Self(out)
    }

    #[inline(always)]
    fn and_not(&self, other: &Self) -> Self {
        let mut out = [0u64; W];
        for i in 0..W {
            out[i] = self.0[i] & !other.0[i];
        }
        Self(out)
    }

    #[inline(always)]
    fn and_assign(&mut self, other: &Self) {
        for i in 0..W {
            self.0[i] &= other.0[i];
        }
    }

    #[inline(always)]
    fn and_not_words(&self, forb: &[u64; W]) -> Self {
        let mut out = [0u64; W];
        for i in 0..W {
            out[i] = self.0[i] & !forb[i];
        }
        Self(out)
    }

    #[inline(always)]
    fn intersects(&self, other: &Self) -> bool {
        let mut acc = 0u64;
        for i in 0..W {
            acc |= self.0[i] & other.0[i];
        }
        acc != 0
    }

    #[inline(always)]
    fn count_ones(&self) -> u32 {
        let mut c = 0u32;
        for i in 0..W {
            c += self.0[i].count_ones();
        }
        c
    }

    #[inline(always)]
    fn iter_ones(&self) -> BitMaskIter<W> {
        BitMaskIter {
            words: self.0,
            word_idx: 0,
        }
    }
}

struct BitMaskIter<const W: usize> {
    words: [u64; W],
    word_idx: usize,
}

impl<const W: usize> Iterator for BitMaskIter<W> {
    type Item = usize;

    #[inline(always)]
    fn next(&mut self) -> Option<usize> {
        while self.word_idx < W {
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

/// Fast non-cryptographic FxHash-style hasher for hot `SmallVec` orbit sets.
#[derive(Clone, Copy, Default)]
struct FastBuildHasher;

struct FastHasher(u64);

impl Hasher for FastHasher {
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 32)
    }

    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ (b as u64)).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
    }

    #[inline(always)]
    fn write_u8(&mut self, i: u8) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline(always)]
    fn write_u32(&mut self, i: u32) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

impl BuildHasher for FastBuildHasher {
    type Hasher = FastHasher;

    #[inline(always)]
    fn build_hasher(&self) -> Self::Hasher {
        FastHasher(0x243f_6a88_85a3_08d3)
    }
}

type FastHashSet<T> = HashSet<T, FastBuildHasher>;

/// Fixed-capacity sorted vector of `len <= MAX_N` residues.
#[derive(Clone, Copy, Debug)]
struct SmallVec {
    data: [u32; MAX_N],
    len: u8,
}

impl PartialEq for SmallVec {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for SmallVec {}

impl Hash for SmallVec {
    #[inline(always)]
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u8(self.len);
        for &x in self.as_slice() {
            state.write_u32(x);
        }
    }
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

/// Concrete-`Q` pure-dyadic tight-orbit threshold `Q0(q)` for `k = 12` (`n = 11`, `N = 12 = 2^2 * 3`):
/// - Every prime `q >= 167` closes both `d = 4` (`2 -> 4` collapse) and `d = 3` at `L = 1` (`Q = q`).
/// - All `33` floor primes in `[13, 163]` match `ConcreteQCertsK12_16.lean` (`L in {1, 2, 4, 8, 16}`).
/// - Fallback for non-prime/out-of-range `q`: asymptotic `505` (`CompositeTightK12.lean`).
fn k12_concrete_q0(q: u32) -> u32 {
    if q >= 167 && is_prime(q) {
        return q;
    }
    match q {
        13 => 16 * q,
        17 | 19 | 23 | 29 => 8 * q,
        31 | 37 | 41 | 43 | 47 | 53 | 59 | 71 | 73 | 79 => 4 * q,
        61 | 67 | 83 | 89 | 97 | 101 | 103 | 107 | 109 | 113 | 127 | 131 | 163 => 2 * q,
        137 | 139 | 149 | 151 | 157 => q,
        _ => 505,
    }
}

/// Concrete-`Q` pure-dyadic tight-orbit threshold `Q0(q)` for `k = 14` (`n = 13`, `N = 14 = 2 * 7`):
/// - Every prime `q >= 307` closes both `d = 2` and `d = 7` at `L = 1` (`Q = q`).
/// - All `56` floor primes in `[17, 293]` match `ConcreteQCertsK12_16.lean` (`L in {1, 2, 4, 8, 16}`).
/// - Fallback for non-prime/out-of-range `q`: asymptotic `771` (`CompositeTightK14.lean`).
fn k14_concrete_q0(q: u32) -> u32 {
    if q >= 307 && is_prime(q) {
        return q;
    }
    match q {
        17 | 19 | 23 | 31 | 37 => 16 * q,
        29 | 41 | 43 | 53 | 59 | 71 => 8 * q,
        47 | 61 | 67 | 73 | 79 | 83 | 89 | 101 | 103 | 109 | 113 | 151 => 4 * q,
        97 | 107 | 127 | 131 | 137 | 139 | 149 | 157 | 167 | 173 | 179 | 197 | 199 | 211 | 227
        | 233 | 239 | 281 | 293 => 2 * q,
        163 | 181 | 191 | 193 | 223 | 229 | 241 | 251 | 257 | 263 | 269 | 271 | 277 | 283 => q,
        _ => 771,
    }
}

/// Concrete-`Q` pure-dyadic tight-orbit threshold `Q0(q)` for `k = 15` (`n = 14`, `N = 15 = 3 * 5`):
/// - Every prime `q >= 239` closes both `d = 3` and `d = 5` at `L = 1` (`Q = q`).
/// - All `45` floor primes in `[17, 233]` match `ConcreteQCertsK12_16.lean` (`L in {1, 2, 4, 8, 16}`).
/// - Fallback for non-prime/out-of-range `q`: asymptotic `901` (`CompositeTightK15.lean`).
fn k15_concrete_q0(q: u32) -> u32 {
    if q >= 239 && is_prime(q) {
        return q;
    }
    match q {
        17 | 19 => 16 * q,
        23 | 29 | 31 | 41 => 8 * q,
        37 | 43 | 47 | 53 | 59 | 61 | 67 | 71 | 73 | 79 | 83 => 4 * q,
        89 | 97 | 101 | 103 | 107 | 109 | 137 | 139 | 151 | 167 | 181 | 227 | 233 => 2 * q,
        113 | 127 | 131 | 149 | 157 | 163 | 173 | 179 | 191 | 193 | 197 | 199 | 211 | 223 | 229 => q,
        _ => 901,
    }
}

/// Concrete-`Q` pure-dyadic tight-orbit threshold `Q0(q)` for `k = 16` (`n = 15`, `N = 16 = 2^4`):
/// - Every prime `q >= 239` closes `d = 16` (`2 -> 4 -> 8 -> 16` collapse) at `L = 1` (`Q = q`).
/// - All `45` floor primes in `[17, 233]` match `ConcreteQCertsK12_16.lean` (`L in {1, 2, 4, 8}`).
/// - Fallback for non-prime/out-of-range `q`: asymptotic `881` (`CompositeTightK16.lean`).
fn k16_concrete_q0(q: u32) -> u32 {
    if q >= 239 && is_prime(q) {
        return q;
    }
    match q {
        17 | 19 | 23 | 29 | 31 => 8 * q,
        37 | 41 | 43 | 47 | 53 | 67 => 4 * q,
        59 | 61 | 71 | 73 | 79 | 83 | 89 | 97 | 101 | 103 | 107 | 109 | 113 | 127 | 131 | 137
        | 139 | 149 | 163 | 173 | 179 | 191 | 193 | 227 | 233 => 2 * q,
        151 | 157 | 167 | 181 | 197 | 199 | 211 | 223 | 229 => q,
        _ => 881,
    }
}

/// Concrete-`Q` pure-dyadic tight-orbit threshold `Q0(q)` for `k = 20` (`n = 19`, std `[1..19]`):
/// - Every prime `q >= 337` closes both `d = 4` and `d = 5` at `L = 1` (`Q = q`),
///   verified across all `224` primes in `[337, 1901]` and asymptotically for all `Q >= 1901`.
/// - All `54` pure-dyadic floor primes in `[37, 331] \ {41, 43}` match `ConcreteQCertsK20.lean`
///   (`Q = L * q in [254, 662]`, `v_2(L) <= 3`, `L in {1, 2, 4, 8}`).
/// - For the 5 floor primes `{23, 29, 31, 41, 43}` whose `ConcreteQCertsK20` modulus used `3 | L`,
///   pure dyadic lifting `2^e * q` closes both `d = 4` and `d = 5` at:
///   `23 -> 736 (32*23)`, `29 -> 464 (16*29)`, `31 -> 248 (8*31)`, `41 -> 656 (16*41)`, `43 -> 688 (16*43)`.
/// - Fallback for composite/other `q`: asymptotic `1901` (`CompositeTightK20.lean`).
fn k20_concrete_q0(q: u32) -> u32 {
    if q >= 337 && is_prime(q) {
        return q;
    }
    match q {
        23 => 736, // 32 * 23 (d4+d5 verified; old Q0=1901 needed 128*23=2944)
        29 => 464, // 16 * 29 (d4+d5 verified; old Q0=1901 needed 128*29=3712)
        31 => 248, //  8 * 31 (d4+d5 verified; old Q0=1901 needed  64*31=1984)
        41 => 656, // 16 * 41 (d4+d5 verified; old Q0=1901 needed  64*41=2624)
        43 => 688, // 16 * 43 (d4+d5 verified; old Q0=1901 needed  64*43=2752)
        37 | 47 | 53 | 59 | 61 | 67 | 71 => 8 * q,
        73 | 79 | 83 | 89 | 97 | 101 | 103 | 107 | 109 | 113 | 131 | 151 => 4 * q,
        127 | 137 | 139 | 149 | 157 | 163 | 167 | 173 | 179 | 181 | 191 | 193 | 197 | 199
        | 211 | 223 | 227 | 229 | 233 | 239 | 241 | 251 | 263 | 271 | 277 | 281 | 283 | 293
        | 311 | 313 | 331 => 2 * q,
        257 | 269 | 307 | 317 => q,
        _ => 1901,
    }
}

/// Default unconditional tight-orbit threshold `Q0(n)` (asymptotic):
/// - `n = 11` (`k = 12`): `505` (`CompositeTightK12.lean`; see `default_q0_for_prime` for concrete-`Q`).
/// - `n = 12` (`k = 13`, prime `N = 13`): `144` (`12^2`, `ConcreteQCertsK17.hypTightH_12_ge144`).
/// - `n = 13` (`k = 14`): `771` (`CompositeTightK14.lean`; see `default_q0_for_prime` for concrete-`Q`).
/// - `n = 14` (`k = 15`): `901` (`CompositeTightK15.lean`; see `default_q0_for_prime` for concrete-`Q`).
/// - `n = 15` (`k = 16`): `881` (`CompositeTightK16.lean`; see `default_q0_for_prime` for concrete-`Q`).
/// - `n = 16` (`k = 17`, prime `N = 17`): `256` (`16^2`, `ConcreteQCertsK17.hypTightH_16_ge256`).
/// - `n = 17` (`k = 18`): Silver's `Tight_17(336)` = `336`.
/// - `n = 18` (`k = 19`, prime `N = 19`): `325` (`18^2 + 1`, `CompositeTightQ0`).
/// - `n = 19` (`k = 20`): `1901` (`CompositeTightK20.lean`; see `default_q0_for_prime` for concrete-`Q`).
/// - `n = 20` (`k = 21`): `2311` (`CompositeTightQ0.hypTightH_20_of_d7_ge2311`, 3.09x below `7141`).
/// - Other prime `N = n + 1`: `n^2 + 1`.
/// - Other composite `N = n + 1`: `n * (n + 1) + 1`.
fn default_q0(n: u32) -> u32 {
    match n {
        11 => 505,
        12 => 144,
        13 => 771,
        14 => 901,
        15 => 881,
        16 => 256,
        17 => 336,
        19 => 1901,
        20 => 2311,
        _ => {
            if is_prime(n + 1) {
                n * n + 1
            } else {
                n * (n + 1) + 1
            }
        }
    }
}

/// Default tight-orbit threshold `Q0(n, q)` incorporating verified concrete-`Q` closures
/// for `k = 12..17` (`n = 11..16`) and `k = 20` (`n = 19`), preserving `k = 18..21` identically.
fn default_q0_for_prime(n: u32, q: u32) -> u32 {
    match n {
        11 => k12_concrete_q0(q),
        12 => 144,
        13 => k14_concrete_q0(q),
        14 => k15_concrete_q0(q),
        15 => k16_concrete_q0(q),
        16 => 256,
        19 => k20_concrete_q0(q),
        _ => default_q0(n),
    }
}

/// Precomputed modular inverse & Barrett fast-mod tables for `M = 2^e * q`
/// (for `r in 0..=M/2`, 0 if not a unit).
struct InvTables {
    /// `inv[e][r]` = `r^{-1} mod (q << e)` for `r <= (q << e) / 2` when `e <= max_e`.
    inv: Vec<Vec<u32>>,
    /// `m_val[e]` = `q << e`.
    m_val: Vec<u32>,
    /// `m_half[e]` = `(q << e) / 2`.
    m_half: Vec<u32>,
    /// `recip[e]` = `floor(2^64 / (q << e))` for exact zero-division Barrett reduction.
    recip: Vec<u64>,
}

impl InvTables {
    fn new(q: u32, max_e: usize) -> Self {
        let mut inv = Vec::with_capacity(max_e + 1);
        let mut m_val = Vec::with_capacity(max_e + 1);
        let mut m_half = Vec::with_capacity(max_e + 1);
        let mut recip = Vec::with_capacity(max_e + 1);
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
            m_val.push(m);
            m_half.push(half as u32);
            recip.push(((1u128 << 64) / (m as u128)) as u64);
        }
        Self {
            inv,
            m_val,
            m_half,
            recip,
        }
    }

    #[inline(always)]
    fn get_inv(&self, e: usize, r: u32) -> u32 {
        self.inv[e][r as usize]
    }

    /// Exact zero-division `prod % (q << e)` for any `prod < 2^64`.
    #[inline(always)]
    fn fast_mod(&self, e: usize, prod: u64) -> u32 {
        let m = self.m_val[e] as u64;
        let rec = self.recip[e];
        let q_est = (((prod as u128) * (rec as u128)) >> 64) as u64;
        let mut r = prod.wrapping_sub(q_est.wrapping_mul(m));
        if r >= m {
            r -= m;
        }
        r as u32
    }

    /// Exact zero-division `fold_mod(prod, q << e)` for any `prod < 2^64`.
    #[inline(always)]
    fn fast_fold_mod(&self, e: usize, prod: u64) -> u32 {
        let r = self.fast_mod(e, prod);
        let half = self.m_half[e];
        if r <= half { r } else { self.m_val[e] - r }
    }
}

/// Fast inline insertion sort for tiny slices (`len <= MAX_N = 24`).
#[inline(always)]
fn sort_small_u32(a: &mut [u32]) {
    let n = a.len();
    for i in 1..n {
        let key = a[i];
        let mut j = i;
        while j > 0 && a[j - 1] > key {
            a[j] = a[j - 1];
            j -= 1;
        }
        a[j] = key;
    }
}

/// Exact `O(m^2)` canonical representative of `w` under `G_M = (Z/MZ)^x ⋉ ({±1}^m ⋊ S_m)`
/// for `M = 2^e * q` (`q` odd prime, `q ∤ w_i` for all `i`), using:
/// 1. Zero-division Barrett fast-mod (`InvTables::fast_fold_mod`).
/// 2. Exact max-multiplicity filter: since `q ∤ w_i`, every scaled entry is `>= 1 << a_min`
///    and the multiplicity of `1 << a_min` equals the multiplicity of `f` in `w`, so ONLY
///    candidates `f` achieving `max_mult` can be lexicographically minimal.
/// 3. Two-smallest early-abort: tracks `(s1, s2)` among entries `> min_val` while scaling and
///    skips sorting completely (~85-95% of candidates) whenever `(s1, s2) > (best_s1, best_s2)`.
fn canon_vec_fast(w: &[u32], q: u32, e: usize, inv_tbl: &InvTables) -> SmallVec {
    let len = w.len();
    debug_assert!(len > 0 && len <= MAX_N);
    let m = inv_tbl.m_val[e];
    let m64 = m as u64;
    let m_half = inv_tbl.m_half[e];
    let recip = inv_tbl.recip[e];
    let j = e as u32;

    // Pass 1: reduce mod m into stack buffer and find minimum 2-adic valuation a_min.
    let mut xm_buf = [0u32; MAX_N];
    let mut a_min = j;
    for i in 0..len {
        let x = w[i];
        let xm = if x >= m {
            inv_tbl.fast_mod(e, x as u64)
        } else {
            x
        };
        xm_buf[i] = xm;
        let tz = if xm == 0 { j } else { xm.trailing_zeros().min(j) };
        if tz < a_min {
            a_min = tz;
        }
    }

    let e_red = e - (a_min as usize);
    let m_red = inv_tbl.m_val[e_red];
    let m_red_half = inv_tbl.m_half[e_red];
    let min_val = 1u32 << a_min;

    // Pass 2: collect distinct candidate unit factors f (with tz == a_min) and their multiplicities.
    let mut cand_f = [0u32; MAX_N];
    let mut cand_cnt = [0u8; MAX_N];
    let mut n_cands = 0usize;
    let mut max_mult = 0u8;

    for i in 0..len {
        let xm = xm_buf[i];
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
        let mut found = false;
        for k in 0..n_cands {
            if cand_f[k] == f {
                cand_cnt[k] += 1;
                if cand_cnt[k] > max_mult {
                    max_mult = cand_cnt[k];
                }
                found = true;
                break;
            }
        }
        if !found {
            cand_f[n_cands] = f;
            cand_cnt[n_cands] = 1;
            if 1 > max_mult {
                max_mult = 1;
            }
            n_cands += 1;
        }
    }

    let k_mult = max_mult as usize;
    let inv_slice = &inv_tbl.inv[e_red];
    let mut best = [u32::MAX; MAX_N];
    let mut cand = [0u32; MAX_N];
    let mut has_best = false;
    let mut best_s1 = u32::MAX;
    let mut best_s2 = u32::MAX;

    for ci in 0..n_cands {
        if cand_cnt[ci] != max_mult {
            continue;
        }
        let inv64 = inv_slice[cand_f[ci] as usize] as u64;

        if !has_best {
            for i in 0..len {
                let prod = (xm_buf[i] as u64) * inv64;
                let q_est = (((prod as u128) * (recip as u128)) >> 64) as u64;
                let mut r = prod.wrapping_sub(q_est.wrapping_mul(m64));
                if r >= m64 {
                    r -= m64;
                }
                let r32 = r as u32;
                cand[i] = if r32 <= m_half { r32 } else { m - r32 };
            }
            sort_small_u32(&mut cand[..len]);
            best[..len].copy_from_slice(&cand[..len]);
            best_s1 = if k_mult < len { best[k_mult] } else { u32::MAX };
            best_s2 = if k_mult + 1 < len {
                best[k_mult + 1]
            } else {
                u32::MAX
            };
            has_best = true;
            continue;
        }

        // Track the two smallest values strictly greater than min_val while scaling.
        let mut s1 = u32::MAX;
        let mut s2 = u32::MAX;
        for i in 0..len {
            let prod = (xm_buf[i] as u64) * inv64;
            let q_est = (((prod as u128) * (recip as u128)) >> 64) as u64;
            let mut r = prod.wrapping_sub(q_est.wrapping_mul(m64));
            if r >= m64 {
                r -= m64;
            }
            let r32 = r as u32;
            let v = if r32 <= m_half { r32 } else { m - r32 };
            cand[i] = v;
            if v > min_val {
                if v < s1 {
                    s2 = s1;
                    s1 = v;
                } else if v < s2 {
                    s2 = v;
                }
            }
        }

        // Exact early-abort: skip sorting if (s1, s2) > (best_s1, best_s2).
        if s1 > best_s1 || (s1 == best_s1 && s2 > best_s2) {
            continue;
        }

        sort_small_u32(&mut cand[..len]);
        if cand[..len] < best[..len] {
            best[..len].copy_from_slice(&cand[..len]);
            best_s1 = if k_mult < len { best[k_mult] } else { u32::MAX };
            best_s2 = if k_mult + 1 < len {
                best[k_mult + 1]
            } else {
                u32::MAX
            };
        }
    }

    let _ = q;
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
    /// `max_cost_from[a][min_b]` = `max_{min_b <= t < a} cost[a][t]` (0 if `min_b >= a`).
    max_cost_from: [[u32; 11]; 11],
}

impl WShiftTable {
    fn new(n: u32) -> Self {
        let k = n + 1;
        let mut cost = [[0u32; 11]; 11];
        let mut max_cost = [0u32; 11];
        let mut max_cost_from = [[0u32; 11]; 11];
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
            let mut suf_max = 0u32;
            for tz in (0..a).rev() {
                if cost[a][tz] > suf_max {
                    suf_max = cost[a][tz];
                }
                max_cost_from[a][tz] = suf_max;
            }
        }
        Self {
            cost,
            max_cost,
            max_cost_from,
        }
    }

    /// Exact coupled multi-divisor dyadic valuation search: returns `true` iff there exists a
    /// nondecreasing capped 2-adic valuation tuple `(b_1 <= ... <= b_rem)` in `{min_b..=max_a}^rem`
    /// such that `cur_bad[a] + sum_j cost[a][b_j] >= 2^a` simultaneously for all `2 <= a <= max_a`.
    fn exists_valid_valuations(
        &self,
        max_a: usize,
        rem: usize,
        min_b: usize,
        cur_bad: &[u32; 11],
    ) -> bool {
        let mut first_active = 0usize;
        for a in 2..=max_a {
            let d = 1u32 << a;
            if cur_bad[a] < d {
                if rem == 0 {
                    return false;
                }
                if cur_bad[a] + (rem as u32) * self.max_cost_from[a][min_b] < d {
                    return false;
                }
                if first_active == 0 {
                    first_active = a;
                }
            }
        }
        if first_active == 0 {
            return true;
        }
        for b in min_b..first_active {
            let mut nxt = *cur_bad;
            for a in (b + 1)..=max_a {
                nxt[a] += self.cost[a][b];
            }
            if self.exists_valid_valuations(max_a, rem - 1, b, &nxt) {
                return true;
            }
        }
        false
    }

    /// Division-free `closedLeaf d` (weighted shift `W`) + `divLeaf d` check for all `d = 2^a` (`1 <= a <= e`).
    /// For `e >= 3` and `free_other >= 1`, performs exact coupled multi-divisor valuation checking
    /// across all `d = 2^a` (`1 <= a <= e`) simultaneously (zero overhead on `e <= 2` or `free_other == 0`).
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
        if max_a < 3 || free_other == 0 {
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
            return false;
        }

        let mut base_bad = [0u32; 11];
        for &x in w {
            let tz = (x.trailing_zeros() as usize).min(max_a);
            for a in (tz + 1)..=max_a {
                base_bad[a] += self.cost[a][tz];
            }
        }
        let mut cur_bad = [0u32; 11];
        for a in 2..=max_a {
            let d = 1u32 << a;
            let cb = base_bad[a] + (need_odd as u32) * self.cost[a][0];
            if cb + (free_other as u32) * self.max_cost[a] < d {
                return true;
            }
            cur_bad[a] = cb;
        }
        !self.exists_valid_valuations(max_a, free_other, 0, &cur_bad)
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
/// For `n == 19` (`k = 20`), `std` (`[1..19]`) and `u19Base` (`[1..17, 19, 36]`) are gated
/// independently because `u19Base` has distinct concrete/asymptotic thresholds (`Q = 743` or `Q >= 2081`).
fn tight_canon_keys(
    n: usize,
    q: u32,
    e: usize,
    inv_tbl: &InvTables,
    include_std: bool,
    include_u19: bool,
) -> Vec<SmallVec> {
    let m = q << e;
    let mut keys = Vec::with_capacity(2);
    if include_std {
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
        }
    }
    if n == 19 && include_u19 {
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

fn band1_dyadic_horn(n: usize, q: u32, inv_tbl: &InvTables, threads: usize) -> Band1HornResult {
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
                let mut queue = [0usize; 32];
                let mut q_tail = 1usize;
                val[pick] = assign;
                trail.push(pick);
                queue[0] = pick;
                let mut ok = true;

                let mut head = 0usize;
                while head < q_tail && ok {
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
                                    queue[q_tail] = tgt;
                                    q_tail += 1;
                                }
                            } else if val[tgt] == 0 && val[a] == -1 {
                                val[a] = 0;
                                trail.push(a);
                                queue[q_tail] = a;
                                q_tail += 1;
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
                                    queue[q_tail] = tgt;
                                    q_tail += 1;
                                }
                            } else if vt == 0 {
                                if va == 1 && vb == -1 {
                                    val[b] = 0;
                                    trail.push(b);
                                    queue[q_tail] = b;
                                    q_tail += 1;
                                } else if vb == 1 && va == -1 {
                                    val[a] = 0;
                                    trail.push(a);
                                    queue[q_tail] = a;
                                    q_tail += 1;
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
            let mut trail = [0usize; 32];
            let mut t_len = 0usize;
            let mut queue = [0usize; 32];
            let mut q_tail = 0usize;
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
                            trail[t_len] = tgt;
                            t_len += 1;
                            queue[q_tail] = tgt;
                            q_tail += 1;
                        }
                    } else if state[tgt] == 0 && state[a] == -1 {
                        state[a] = 0;
                        trail[t_len] = a;
                        t_len += 1;
                        queue[q_tail] = a;
                        q_tail += 1;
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
                            trail[t_len] = tgt;
                            t_len += 1;
                            queue[q_tail] = tgt;
                            q_tail += 1;
                        }
                    } else if state[tgt] == 0 {
                        if state[a] == 1 && state[b] == -1 {
                            state[b] = 0;
                            trail[t_len] = b;
                            t_len += 1;
                            queue[q_tail] = b;
                            q_tail += 1;
                        } else if state[b] == 1 && state[a] == -1 {
                            state[a] = 0;
                            trail[t_len] = a;
                            t_len += 1;
                            queue[q_tail] = a;
                            q_tail += 1;
                        }
                    }
                }
            }

            let mut head = 0usize;
            while head < q_tail && ok {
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
                                trail[t_len] = tgt;
                                t_len += 1;
                                queue[q_tail] = tgt;
                                q_tail += 1;
                            }
                        } else if state[tgt] == 0 && state[a] == -1 {
                            state[a] = 0;
                            trail[t_len] = a;
                            t_len += 1;
                            queue[q_tail] = a;
                            q_tail += 1;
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
                                trail[t_len] = tgt;
                                t_len += 1;
                                queue[q_tail] = tgt;
                                q_tail += 1;
                            }
                        } else if state[tgt] == 0 {
                            if state[a] == 1 && state[b] == -1 {
                                state[b] = 0;
                                trail[t_len] = b;
                                t_len += 1;
                                queue[q_tail] = b;
                                q_tail += 1;
                            } else if state[b] == 1 && state[a] == -1 {
                                state[a] = 0;
                                trail[t_len] = a;
                                t_len += 1;
                                queue[q_tail] = a;
                                q_tail += 1;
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
                    trail: &mut [usize; 32],
                    t_len: usize,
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
                        let mut cur_t = t_len;
                        let mut queue = [0usize; 32];
                        let mut q_tail = 1usize;
                        state[pick] = assign;
                        trail[cur_t] = pick;
                        cur_t += 1;
                        queue[0] = pick;
                        let mut ok = true;
                        let mut head = 0usize;
                        while head < q_tail && ok {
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
                                            trail[cur_t] = tgt;
                                            cur_t += 1;
                                            queue[q_tail] = tgt;
                                            q_tail += 1;
                                        }
                                    } else if state[tgt] == 0 && state[a] == -1 {
                                        state[a] = 0;
                                        trail[cur_t] = a;
                                        cur_t += 1;
                                        queue[q_tail] = a;
                                        q_tail += 1;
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
                                            trail[cur_t] = tgt;
                                            cur_t += 1;
                                            queue[q_tail] = tgt;
                                            q_tail += 1;
                                        }
                                    } else if state[tgt] == 0 {
                                        if state[a] == 1 && state[b] == -1 {
                                            state[b] = 0;
                                            trail[cur_t] = b;
                                            cur_t += 1;
                                            queue[q_tail] = b;
                                            q_tail += 1;
                                        } else if state[b] == 1 && state[a] == -1 {
                                            state[a] = 0;
                                            trail[cur_t] = a;
                                            cur_t += 1;
                                            queue[q_tail] = a;
                                            q_tail += 1;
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
                                cur_t,
                                horn_words_nonempty,
                                orbit_set,
                            );
                        }
                        while cur_t > t_len {
                            cur_t -= 1;
                            state[trail[cur_t]] = -1;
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
                    t_len,
                    horn_words_nonempty,
                    orbit_set,
                );
            }

            while t_len > 0 {
                t_len -= 1;
                state[trail[t_len]] = -1;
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

    let l1_vec: Vec<SmallVec> = l1_orbits.into_iter().collect();
    let use_threads = threads.max(1).min(l1_vec.len().max(1));

    let (horn_words_nonempty, orbit_set) = if use_threads <= 1 || l1_vec.len() < 16 {
        let mut orbit_set: HashSet<SmallVec> = HashSet::new();
        let mut horn_words_nonempty = 0u64;
        for &l1 in &l1_vec {
            let mut mult = [0u8; 32];
            for &x in l1.as_slice() {
                mult[(x - 1) as usize] += 1;
            }
            let rep_classes: Vec<usize> = (0..h).filter(|&i| mult[i] >= 2).collect();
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
        (horn_words_nonempty, orbit_set)
    } else {
        let next_i = AtomicUsize::new(0);
        let partial_results: Mutex<Vec<(u64, HashSet<SmallVec>)>> =
            Mutex::new(Vec::with_capacity(use_threads));
        std::thread::scope(|s| {
            for _ in 0..use_threads {
                let next_i = &next_i;
                let l1_vec = &l1_vec;
                let mul2 = &mul2;
                let mul3 = &mul3;
                let clauses_of = &clauses_of;
                let partial_results = &partial_results;
                s.spawn(move || {
                    let mut local_orbits: HashSet<SmallVec> = HashSet::new();
                    let mut local_words = 0u64;
                    loop {
                        let idx = next_i.fetch_add(1, Ordering::Relaxed);
                        if idx >= l1_vec.len() {
                            break;
                        }
                        let l1 = l1_vec[idx];
                        let mut mult = [0u8; 32];
                        for &x in l1.as_slice() {
                            mult[(x - 1) as usize] += 1;
                        }
                        let rep_classes: Vec<usize> = (0..h).filter(|&i| mult[i] >= 2).collect();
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
                            mul2,
                            mul3,
                            clauses_of,
                            &mut local_words,
                            &mut local_orbits,
                        );
                    }
                    partial_results.lock().unwrap().push((local_words, local_orbits));
                });
            }
        });
        let mut total_words = 0u64;
        let mut merged: HashSet<SmallVec> = HashSet::new();
        for (w, set) in partial_results.into_inner().unwrap() {
            total_words += w;
            if merged.is_empty() {
                merged = set;
            } else {
                merged.extend(set);
            }
        }
        (total_words, merged)
    };

    let mut orbits_2q: Vec<SmallVec> = orbit_set.into_iter().collect();
    orbits_2q.sort_unstable_by(|a, b| a.as_slice().cmp(b.as_slice()));
    Band1HornResult {
        horn_words_nonempty,
        orbits_2q,
    }
}

// ============================================================================
// Band-2+ Minimal Level-1 Cover Enumeration (`q > 2N`, `s <= n`)
// with O4/O5 Orderly Pruning, Internal Minimality, and Adaptive (B)/(E) wgain
// ============================================================================

fn enumerate_minimal_covers(
    n: usize,
    q: u32,
    inv_tbl: &InvTables,
    use_wgain: bool,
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

    let mut inv_q = vec![0u32; h];
    for x in 0..h {
        inv_q[x] = inv_tbl.get_inv(0, (x + 1) as u32);
    }

    let mut selected = [0usize; MAX_N];
    selected[0] = 0;
    let covered0 = bad_of[0];
    let mut avail0 = all_times;
    avail0.clear(0);

    let mut orbits: HashSet<SmallVec> = HashSet::new();
    let mut nodes: u64 = 0;

    let uncov0 = all_times.and_not(&covered0);
    if uncov0.is_zero() {
        let v = [1u32];
        orbits.insert(canon_vec_fast(&v, q, 0, inv_tbl));
        let out: Vec<SmallVec> = orbits.into_iter().collect();
        return Ok(out);
    }
    if n <= 1 {
        return Ok(Vec::new());
    }

    // Root MRV time t0 and O4/O5 root_rank table
    let mut root_cands_mask = Mask256::zero();
    let mut best_root_cnt = u32::MAX;
    for t in uncov0.iter_ones() {
        let cands = bad_of[t].and(&avail0);
        let cnt = cands.count_ones();
        if cnt == 0 {
            return Ok(Vec::new());
        }
        if cnt < best_root_cnt {
            best_root_cnt = cnt;
            root_cands_mask = cands;
            if cnt == 1 {
                break;
            }
        }
    }

    let mut root_list: Vec<usize> = Vec::with_capacity(best_root_cnt as usize);
    let mut root_rank = vec![u16::MAX; h];
    for x in root_cands_mask.iter_ones() {
        root_rank[x] = root_list.len() as u16;
        root_list.push(x);
    }

    #[allow(clippy::too_many_arguments)]
    fn dfs_cov(
        n: usize,
        q: u32,
        inv_tbl: &InvTables,
        inv_q: &[u32],
        root_rank: &[u16],
        rho: u16,
        max_cov_size: usize,
        bad_of: &[Mask256],
        all_times: Mask256,
        selected: &mut [usize; MAX_N],
        sel_len: usize,
        covered: Mask256,
        twice: Mask256,
        mut avail: Mask256,
        use_wgain: bool,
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
            // Internal minimality already guarantees no selected element is redundant!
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

        // MRV + degree collection for adaptive (B)/(E) wgain lower bound
        let mut best_cands = Mask256::zero();
        let mut best_cnt = u32::MAX;
        let mut ut_idx = [0usize; 256];
        let mut ut_wt = [0u32; 256];
        let mut u_len = 0usize;
        let mut w_tot = 0u32;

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
            let wt = 2520u32 / cnt.min(2520);
            ut_idx[u_len] = t;
            ut_wt[u_len] = wt;
            w_tot += wt;
            u_len += 1;
        }

        // Adaptive (B)/(E) inverse-degree wgain pruning when branching (best_cnt > 1 && rem >= 2)
        if use_wgain && best_cnt > 1 && rem >= 2 && u_len == uncov_cnt {
            let mut max_g = 0u32;
            let mut x_buf = [0usize; 256];
            let mut g_buf = [0u32; 256];
            let mut x_len = 0usize;

            for x in avail.iter_ones() {
                let cov_x = bad_of[x].and(&uncov);
                if cov_x.is_zero() {
                    avail.clear(x);
                    continue;
                }
                let mut g = 0u32;
                for k in 0..u_len {
                    if cov_x.get(ut_idx[k]) {
                        g += ut_wt[k];
                    }
                }
                if g > max_g {
                    max_g = g;
                }
                x_buf[x_len] = x;
                g_buf[x_len] = g;
                x_len += 1;
            }
            // (B) Dual lower bound: rem * max_g < w_tot => infeasible!
            if (rem as u32) * max_g < w_tot {
                return Ok(());
            }
            // (E) Candidate elimination: g_x + (rem - 1) * max_g < w_tot => x cannot be in any cover!
            let min_req = w_tot.saturating_sub(((rem - 1) as u32) * max_g);
            if min_req > 0 {
                for k in 0..x_len {
                    if g_buf[k] < min_req {
                        avail.clear(x_buf[k]);
                    }
                }
                best_cands = best_cands.and(&avail);
                if best_cands.is_zero() {
                    return Ok(());
                }
            }
        }

        for x in best_cands.iter_ones() {
            avail.clear(x);

            // O4 orderly check: reject if any pair (selected[k], x) has root_rank < rho
            if rho > 0 {
                let inv_x = inv_q[x] as u64;
                let xv = (x + 1) as u64;
                let mut o4_cut = false;
                for k in 0..sel_len {
                    let s = selected[k];
                    let r1 = inv_tbl.fast_fold_mod(0, ((s + 1) as u64) * inv_x) as usize - 1;
                    if root_rank[r1] < rho {
                        o4_cut = true;
                        break;
                    }
                    let r2 = inv_tbl.fast_fold_mod(0, xv * (inv_q[s] as u64)) as usize - 1;
                    if root_rank[r2] < rho {
                        o4_cut = true;
                        break;
                    }
                }
                if o4_cut {
                    continue;
                }
            }

            // Internal inclusion-minimality check: every selected element must retain >= 1 unique time
            let bx = bad_of[x];
            let new_twice = twice.union(&covered.and(&bx));
            let new_cov = covered.union(&bx);
            if bx.and_not(&new_twice).is_zero() {
                continue;
            }
            let mut redundant = false;
            for k in 0..sel_len {
                if bad_of[selected[k]].and_not(&new_twice).is_zero() {
                    redundant = true;
                    break;
                }
            }
            if redundant {
                continue;
            }

            selected[sel_len] = x;
            dfs_cov(
                n,
                q,
                inv_tbl,
                inv_q,
                root_rank,
                rho,
                max_cov_size,
                bad_of,
                all_times,
                selected,
                sel_len + 1,
                new_cov,
                new_twice,
                avail,
                use_wgain,
                orbits,
                nodes,
                stop,
                deadline,
            )?;
        }
        Ok(())
    }

    for (rho_usize, &r_rho) in root_list.iter().enumerate() {
        let rho = rho_usize as u16;
        avail0.clear(r_rho);

        let bx = bad_of[r_rho];
        let twice1 = covered0.and(&bx);
        let covered1 = covered0.union(&bx);
        if covered0.and_not(&twice1).is_zero() || bx.and_not(&twice1).is_zero() {
            continue;
        }

        // O5 eager avail filtering for subtree rho
        let mut avail1 = avail0;
        if rho > 0 {
            let r_val = (r_rho + 1) as u64;
            let inv_r = inv_q[r_rho] as u64;
            for x in avail0.iter_ones() {
                if root_rank[x] < rho {
                    avail1.clear(x);
                    continue;
                }
                let inv_x = inv_q[x] as u64;
                let r0x = inv_tbl.fast_fold_mod(0, inv_x) as usize - 1;
                if root_rank[r0x] < rho {
                    avail1.clear(x);
                    continue;
                }
                let r1x = inv_tbl.fast_fold_mod(0, r_val * inv_x) as usize - 1;
                if root_rank[r1x] < rho {
                    avail1.clear(x);
                    continue;
                }
                let rx1 = inv_tbl.fast_fold_mod(0, ((x + 1) as u64) * inv_r) as usize - 1;
                if root_rank[rx1] < rho {
                    avail1.clear(x);
                }
            }
        }

        selected[1] = r_rho;
        dfs_cov(
            n,
            q,
            inv_tbl,
            &inv_q,
            &root_rank,
            rho,
            max_cov_size,
            &bad_of,
            all_times,
            &mut selected,
            2,
            covered1,
            twice1,
            avail1,
            use_wgain,
            &mut orbits,
            &mut nodes,
            stop,
            deadline,
        )?;
    }

    let mut out: Vec<SmallVec> = orbits.into_iter().collect();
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

/// Reusable per-thread scratch buffers and thread-local counters (zero heap allocation
/// and zero atomic RMW contention in hot lifting loops).
struct LiftScratch {
    pos: Vec<u32>,
    neg: Vec<u32>,
    clauses: Vec<SatClause>,
    raw: Vec<SmallVec>,
    level_children: Vec<Vec<SmallVec>>,
    local_nodes: u64,
    local_level_orbits: [u64; 16],
    local_closed_div: u64,
    local_closed_wshift: u64,
    local_closed_tight: u64,
}

impl LiftScratch {
    fn new(max_m: usize, max_e: usize) -> Self {
        Self {
            pos: Vec::with_capacity(max_m / 2 + 2),
            neg: Vec::with_capacity(max_m / 2 + 2),
            clauses: Vec::with_capacity(max_m / 2 + 32),
            raw: Vec::with_capacity(256),
            level_children: (0..=max_e).map(|_| Vec::with_capacity(64)).collect(),
            local_nodes: 0,
            local_level_orbits: [0u64; 16],
            local_closed_div: 0,
            local_closed_wshift: 0,
            local_closed_tight: 0,
        }
    }

    fn flush_to(&mut self, ctx: &TreeContext) {
        if self.local_nodes > 0 {
            ctx.nodes_visited
                .fetch_add(self.local_nodes, Ordering::Relaxed);
            self.local_nodes = 0;
        }
        for (e, cnt) in self.local_level_orbits.iter_mut().enumerate() {
            if *cnt > 0 && e < ctx.level_orbits.len() {
                ctx.level_orbits[e].fetch_add(*cnt, Ordering::Relaxed);
                *cnt = 0;
            }
        }
        if self.local_closed_div > 0 {
            ctx.closed_div
                .fetch_add(self.local_closed_div, Ordering::Relaxed);
            self.local_closed_div = 0;
        }
        if self.local_closed_wshift > 0 {
            ctx.closed_wshift
                .fetch_add(self.local_closed_wshift, Ordering::Relaxed);
            self.local_closed_wshift = 0;
        }
        if self.local_closed_tight > 0 {
            ctx.closed_tight
                .fetch_add(self.local_closed_tight, Ordering::Relaxed);
            self.local_closed_tight = 0;
        }
    }
}

/// Multi-level dynamic work-stealing pool across `q, 2q, 4q, 8q, ...` levels.
/// Zero-lock overhead when all workers are busy (`idle_workers == 0`).
#[derive(Clone, Copy)]
struct WorkTask {
    e: u8,
    is_full: bool,
    w: SmallVec,
}

struct WorkPoolState {
    tasks: Vec<WorkTask>,
    active_workers: usize,
    done: bool,
}

struct WorkPool {
    state: Mutex<WorkPoolState>,
    cv: Condvar,
    idle_workers: AtomicUsize,
}

impl WorkPool {
    fn new(num_workers: usize) -> Self {
        Self {
            state: Mutex::new(WorkPoolState {
                tasks: Vec::with_capacity(4096),
                active_workers: num_workers,
                done: false,
            }),
            cv: Condvar::new(),
            idle_workers: AtomicUsize::new(0),
        }
    }

    #[inline(always)]
    fn has_idle(&self) -> bool {
        self.idle_workers.load(Ordering::Relaxed) > 0
    }

    /// Push sibling tasks into the shared pool when at least one worker is idle.
    fn push_slice(&self, e: usize, is_full: bool, items: &[SmallVec]) {
        if items.is_empty() {
            return;
        }
        let mut st = self.state.lock().unwrap();
        let eu8 = e as u8;
        for &w in items {
            st.tasks.push(WorkTask {
                e: eu8,
                is_full,
                w,
            });
        }
        if items.len() == 1 {
            self.cv.notify_one();
        } else {
            self.cv.notify_all();
        }
    }

    /// Pop a stolen task or sleep until work arrives or all workers finish.
    fn pop_or_wait(&self, stop: &AtomicBool, deadline: Instant) -> Option<WorkTask> {
        let mut st = self.state.lock().unwrap();
        if stop.load(Ordering::Relaxed) || st.done {
            st.done = true;
            self.cv.notify_all();
            return None;
        }
        if let Some(t) = st.tasks.pop() {
            return Some(t);
        }
        st.active_workers -= 1;
        if st.active_workers == 0 {
            st.done = true;
            self.cv.notify_all();
            return None;
        }
        self.idle_workers.fetch_add(1, Ordering::Release);
        loop {
            if stop.load(Ordering::Relaxed) || Instant::now() >= deadline {
                stop.store(true, Ordering::Relaxed);
                st.done = true;
                self.idle_workers.fetch_sub(1, Ordering::AcqRel);
                self.cv.notify_all();
                return None;
            }
            if st.done {
                self.idle_workers.fetch_sub(1, Ordering::AcqRel);
                return None;
            }
            if let Some(t) = st.tasks.pop() {
                st.active_workers += 1;
                self.idle_workers.fetch_sub(1, Ordering::AcqRel);
                return Some(t);
            }
            let (guard, _) = self.cv.wait_timeout(st, Duration::from_millis(5)).unwrap();
            st = guard;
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

    let plen = parent.len();
    let mut i = 0usize;
    while i < plen {
        let v_raw = parent[i];
        let mut bit = 1u32 << i;
        i += 1;
        while i < plen && parent[i] == v_raw {
            bit |= 1u32 << i;
            i += 1;
        }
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

/// Precomputed bit-parallel odd-time coverage masks for lifting `M = q << e` to `2M`.
/// Covers all levels where `num_t = (M + 1) / 2 <= 512` (i.e. `M <= 1024`, `2M <= 2048`), fitting in L2 cache.
struct LiftLevelMasks {
    all_t: Mask512,
    /// `neg[v]` = odd times `t` covered by `v` with `δ = 0` (`d <= thresh`).
    neg: Vec<Mask512>,
    /// `pos[v]` = odd times `t` covered by `v` with `δ = 1` (`d >= m - thresh`).
    pos: Vec<Mask512>,
    /// `any[v]` = `neg[v] | pos[v]`.
    any: Vec<Mask512>,
}

impl LiftLevelMasks {
    fn new(n: usize, m: u32) -> Option<Self> {
        let num_t = ((m + 1) / 2) as usize;
        if num_t > 512 {
            return None;
        }
        let m2 = 2 * m;
        let thresh = (m2 - 1) / ((n as u32) + 1);
        let hi_thresh = m - thresh;
        let max_v = (m / 2) as usize;
        let mut neg = vec![Mask512::zero(); max_v + 1];
        let mut pos = vec![Mask512::zero(); max_v + 1];
        let mut any = vec![Mask512::zero(); max_v + 1];

        for v in 0..=max_v {
            let v32 = v as u32;
            let step = {
                let s = v32 + v32;
                if s >= m2 { s - m2 } else { s }
            };
            let mut r = v32;
            let mut nm = Mask512::zero();
            let mut pm = Mask512::zero();
            for idx in 0..num_t {
                let d = if r <= m { r } else { m2 - r };
                if d <= thresh {
                    nm.set(idx);
                } else if d >= hi_thresh {
                    pm.set(idx);
                }
                r += step;
                if r >= m2 {
                    r -= m2;
                }
            }
            neg[v] = nm;
            pos[v] = pm;
            any[v] = nm.union(&pm);
        }

        Some(Self {
            all_t: Mask512::all_bits(num_t),
            neg,
            pos,
            any,
        })
    }
}

/// Lift a full `n`-tuple `parent` (sorted, witness-free mod `M = q << e`) to all witness-free
/// child orbits mod `2M = q << (e + 1)`.
///
/// Key optimizations:
/// - Bit-parallel `Mask256` UNSAT & unit-propagation pre-pass (`~20-60ns`) when `level_masks` is available,
///   killing 99%+ of dead nodes without ever building the full clause list!
/// - Skips `canon_vec_fast` when `<= 1` child survives (unless caller needs canonical form).
#[allow(clippy::too_many_arguments)]
fn lift_full_mod_2m(
    n: usize,
    q: u32,
    e: usize,
    parent: &[u32],
    need_canon_single: bool,
    inv_tbl: &InvTables,
    level_masks: Option<&LiftLevelMasks>,
    scratch: &mut LiftScratch,
    out_children: &mut Vec<SmallVec>,
) {
    out_children.clear();
    let m = q << e;
    let m2 = m << 1;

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

    let all_vars = (1u32 << n) - 1;
    scratch.clauses.clear();

    if let Some(lm) = level_masks {
        let mut pv = [0usize; MAX_N];
        for i in 0..n {
            let v = parent[i];
            debug_assert!(v <= m / 2);
            pv[i] = v as usize;
        }
        let neg = &lm.neg;
        let pos = &lm.pos;
        let any = &lm.any;
        let all_t = lm.all_t;

        // Bit-parallel fixed-point unit propagation + instant UNSAT detection
        let mut sat = Mask512::zero();
        if a0 != 0 {
            sat = neg[pv[a0.trailing_zeros() as usize]];
        }
        let mut unsat = all_t.and_not(&sat);

        while !unsat.is_zero() {
            let unass = all_vars & !(a0 | a1);
            let mut seen1 = Mask512::zero();
            let mut seen2 = Mask512::zero();
            let mut u = unass;
            while u != 0 {
                let i = u.trailing_zeros() as usize;
                u &= u - 1;
                let am = any[pv[i]];
                seen2 = seen2.union(&seen1.and(&am));
                seen1 = seen1.union(&am);
            }
            if !unsat.and_not(&seen1).is_zero() {
                return; // Instant UNSAT!
            }
            let units = unsat.and_not(&seen2);
            if units.is_zero() {
                break;
            }
            let mut new_a0 = 0u32;
            let mut new_a1 = 0u32;
            let mut u2 = unass;
            while u2 != 0 {
                let i = u2.trailing_zeros() as usize;
                u2 &= u2 - 1;
                let v = pv[i];
                let hit_n = !neg[v].and(&units).is_zero();
                let hit_p = !pos[v].and(&units).is_zero();
                if hit_n && hit_p {
                    return; // Contradiction: variable forced to both 0 and 1!
                }
                if hit_n {
                    new_a0 |= 1u32 << i;
                    sat = sat.union(&neg[v]);
                } else if hit_p {
                    new_a1 |= 1u32 << i;
                    sat = sat.union(&pos[v]);
                }
            }
            a0 |= new_a0;
            a1 |= new_a1;
            unsat = all_t.and_not(&sat);
        }

        // Only build clauses for the remaining unsatisfied odd times (typically 0..20)
        if !unsat.is_zero() {
            let unass = all_vars & !(a0 | a1);
            let mut u_idx = [0usize; MAX_N];
            let mut u_cnt = 0usize;
            let mut u = unass;
            while u != 0 {
                u_idx[u_cnt] = u.trailing_zeros() as usize;
                u_cnt += 1;
                u &= u - 1;
            }
            for t in unsat.iter_ones() {
                let mut p_mask = 0u32;
                let mut g_mask = 0u32;
                for k in 0..u_cnt {
                    let i = u_idx[k];
                    let v = pv[i];
                    if neg[v].get(t) {
                        g_mask |= 1u32 << i;
                    } else if pos[v].get(t) {
                        p_mask |= 1u32 << i;
                    }
                }
                scratch.clauses.push(SatClause {
                    pos: p_mask,
                    neg: g_mask,
                });
            }
        }
    } else {
        let num_t = build_odd_clauses(n, m, parent, scratch);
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
    }

    // Duplicate-value symmetry: if parent[i] == parent[i+1], enforce δ_i <= δ_{i+1}
    for i in 0..n.saturating_sub(1) {
        if parent[i] == parent[i + 1] {
            let bi = 1u32 << i;
            let bj = 1u32 << (i + 1);
            // If δ_i = 1 and δ_{i+1} = 0 already forced, prune immediately!
            if (a1 & bi) != 0 && (a0 & bj) != 0 {
                return;
            }
            if (a0 & bi) == 0 && (a1 & bj) == 0 {
                scratch.clauses.push(SatClause { pos: bj, neg: bi });
            }
        }
    }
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
    if scratch.raw.len() == 1 {
        if !need_canon_single {
            let mut single = scratch.raw[0];
            sort_small_u32(&mut single.data[..n]);
            out_children.push(single);
        } else {
            out_children.push(canon_vec_fast(scratch.raw[0].as_slice(), q, e + 1, inv_tbl));
        }
        return;
    }

    // Zero-allocation deduplication of >= 2 children by canonical orbit key mod 2M
    if scratch.raw.len() <= 8 {
        for &w in &scratch.raw {
            let c = canon_vec_fast(w.as_slice(), q, e + 1, inv_tbl);
            if !out_children.contains(&c) {
                out_children.push(c);
            }
        }
    } else {
        for &w in &scratch.raw {
            out_children.push(canon_vec_fast(w.as_slice(), q, e + 1, inv_tbl));
        }
        out_children.sort_unstable_by(|a, b| a.as_slice().cmp(b.as_slice()));
        out_children.dedup();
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
    wshift: &WShiftTable,
    scratch: &mut LiftScratch,
    out_children: &mut Vec<SmallVec>,
) {
    out_children.clear();
    let len = parent.len();
    let d_rem = n - len;
    let m = q << e;
    let m2 = m << 1;
    let e_next = e + 1;

    // Precompute exact e_next = e + 1 wshift upper-bound & forced-bit masks (e >= 1, e_next <= 10)
    let (ws_active, ws_d, ws_cost_e, ws_base_bad, ws_keep_pos, ws_keep_neg) =
        if e >= 1 && e_next <= 10 {
            let d = 1u32 << e_next;
            let k_odd = parent.iter().filter(|&&x| (x & 1) == 1).count();
            let min_odd = if n >= 3 { 2 } else { 1 };
            if k_odd + d_rem < min_odd {
                scratch.local_closed_wshift += 1;
                return;
            }
            let need_odd = min_odd.saturating_sub(k_odd);
            let free_other = d_rem - need_odd;
            let mut base_bad = (need_odd as u32) * wshift.cost[e_next][0]
                + (free_other as u32) * wshift.max_cost[e_next];
            let mask_e = (1u32 << e) - 1;
            let mut keep_pos = 0u32;
            let mut keep_neg = 0u32;
            for (i, &x) in parent.iter().enumerate() {
                if (x & mask_e) != 0 {
                    let tz = x.trailing_zeros() as usize;
                    base_bad += wshift.cost[e_next][tz];
                } else if ((x >> e) & 1) == 0 {
                    keep_pos |= 1u32 << i;
                } else {
                    keep_neg |= 1u32 << i;
                }
            }
            let cost_e = wshift.cost[e_next][e];
            let active = base_bad < d && cost_e > 0;
            (active, d, cost_e, base_bad, keep_pos, keep_neg)
        } else {
            (false, 0, 0, 0, 0, 0)
        };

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
    let mut buf = [0u32; MAX_N];
    let mut local_ws_closed = 0u64;

    #[allow(clippy::too_many_arguments)]
    fn partial_dfs(
        n: usize,
        len: usize,
        d_rem: usize,
        q: u32,
        e: usize,
        m: u32,
        m2: u32,
        parent: &[u32],
        clauses: &[SatClause],
        all_vars: u32,
        mut a0: u32,
        mut a1: u32,
        base_uncov: usize,
        budget: usize,
        ws_active: bool,
        ws_d: u32,
        ws_cost_e: u32,
        ws_base_bad: u32,
        ws_keep_pos: u32,
        ws_keep_neg: u32,
        inv_tbl: &InvTables,
        wshift: &WShiftTable,
        buf: &mut [u32; MAX_N],
        local_ws_closed: &mut u64,
        out_children: &mut Vec<SmallVec>,
    ) {
        if ws_active {
            loop {
                let alive = (ws_keep_pos & !a0) | (ws_keep_neg & !a1);
                let max_bad = ws_base_bad + alive.count_ones() * ws_cost_e;
                if max_bad < ws_d {
                    *local_ws_closed += 1;
                    return;
                }
                if max_bad - ws_d < ws_cost_e {
                    let unass = all_vars & !(a0 | a1);
                    let force1 = ws_keep_pos & unass;
                    let force0 = ws_keep_neg & unass;
                    if (force1 | force0) != 0 {
                        a1 |= force1;
                        a0 |= force0;
                        // Propagate duplicate-value symmetry after forcing
                        let mut changed = true;
                        while changed {
                            changed = false;
                            for i in 0..len.saturating_sub(1) {
                                if parent[i] == parent[i + 1] {
                                    let bi = 1u32 << i;
                                    let bj = 1u32 << (i + 1);
                                    if (a1 & bi) != 0 {
                                        if (a0 & bj) != 0 {
                                            return;
                                        }
                                        if (a1 & bj) == 0 {
                                            a1 |= bj;
                                            changed = true;
                                        }
                                    } else if (a0 & bj) != 0 && (a0 & bi) == 0 {
                                        a0 |= bi;
                                        changed = true;
                                    }
                                }
                            }
                        }
                        continue;
                    }
                }
                break;
            }
        }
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
            if wshift.closes(n, e + 1, &buf[..len], d_rem) {
                *local_ws_closed += 1;
                return;
            }
            let c = canon_vec_fast(&buf[..len], q, e + 1, inv_tbl);
            out_children.push(c);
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
                n, len, d_rem, q, e, m, m2, parent, clauses, all_vars, a0 | bit, a1, base_uncov,
                budget, ws_active, ws_d, ws_cost_e, ws_base_bad, ws_keep_pos, ws_keep_neg,
                inv_tbl, wshift, buf, local_ws_closed, out_children,
            );
        }
        if can_1 {
            partial_dfs(
                n, len, d_rem, q, e, m, m2, parent, clauses, all_vars, a0, a1 | bit, base_uncov,
                budget, ws_active, ws_d, ws_cost_e, ws_base_bad, ws_keep_pos, ws_keep_neg,
                inv_tbl, wshift, buf, local_ws_closed, out_children,
            );
        }
    }

    partial_dfs(
        n,
        len,
        d_rem,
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
        ws_active,
        ws_d,
        ws_cost_e,
        ws_base_bad,
        ws_keep_pos,
        ws_keep_neg,
        inv_tbl,
        wshift,
        &mut buf,
        &mut local_ws_closed,
        out_children,
    );
    scratch.local_closed_wshift += local_ws_closed;
    if out_children.len() > 1 {
        out_children.sort_unstable_by(|a, b| a.as_slice().cmp(b.as_slice()));
        out_children.dedup();
    }
}

/// Precomputed monomorphized bitmask tables for zero-allocation Band-2+ `complete_at_level`.
struct CompleteMasks<const TW: usize, const CW: usize> {
    all_t: BitMask<TW>,
    /// `cov[r]` = odd times `t = 2*idx + 1 <= half` covered by residue `r` mod `m`.
    cov: Vec<BitMask<TW>>,
    /// `time_cands[ti]` = all valid residues `r in 1..=half` (`q ∤ r`) covering odd time `2*ti + 1`.
    time_cands: Vec<Vec<u16>>,
    /// `cand_mask[ti]` = bitmask of all valid residues `r in 1..=half` (`q ∤ r`) covering `ti`.
    cand_mask: Vec<BitMask<CW>>,
    /// All valid residues `r in 1..=half` (`q ∤ r`).
    all_cands_mask: BitMask<CW>,
    /// All valid odd residues `r in 1..=half` (`q ∤ r`, `r` odd).
    odd_cands_mask: BitMask<CW>,
    /// `tz_mask[t]` = valid residues `r in 1..=half` (`q ∤ r`) with `r.trailing_zeros().min(11) == t`.
    tz_mask: [BitMask<CW>; 12],
}

impl<const TW: usize, const CW: usize> CompleteMasks<TW, CW> {
    fn build(n: usize, q: u32, m: u32) -> Self {
        let half = (m / 2) as usize;
        let num_t = (half + 1) / 2;
        debug_assert!(num_t <= TW * 64 && half < CW * 64);
        let thresh = (m - 1) / ((n as u32) + 1);
        let mut cov = vec![BitMask::<TW>::zero(); half + 1];
        let mut time_cands: Vec<Vec<u16>> = (0..num_t).map(|_| Vec::new()).collect();
        let mut cand_mask = vec![BitMask::<CW>::zero(); num_t];
        let mut all_cands_mask = BitMask::<CW>::zero();
        let mut odd_cands_mask = BitMask::<CW>::zero();
        let mut tz_mask = [BitMask::<CW>::zero(); 12];
        let half32 = half as u32;
        for r in 1..=half {
            let r32 = r as u32;
            if r32 % q == 0 {
                continue;
            }
            all_cands_mask.set(r);
            if (r & 1) == 1 {
                odd_cands_mask.set(r);
            }
            tz_mask[(r32.trailing_zeros() as usize).min(11)].set(r);
            let step = {
                let s = r32 + r32;
                if s >= m { s - m } else { s }
            };
            let mut cur = r32;
            let mut mask = BitMask::<TW>::zero();
            for ti in 0..num_t {
                let d = if cur <= half32 { cur } else { m - cur };
                if d <= thresh {
                    mask.set(ti);
                    time_cands[ti].push(r as u16);
                    cand_mask[ti].set(r);
                }
                cur += step;
                if cur >= m {
                    cur -= m;
                }
            }
            cov[r] = mask;
        }
        Self {
            all_t: BitMask::<TW>::all_bits(num_t),
            cov,
            time_cands,
            cand_mask,
            all_cands_mask,
            odd_cands_mask,
            tz_mask,
        }
    }
}

/// Width-dispatched `CompleteMasks` covering `m <= 1024` (4/8 words), `m <= 2048` (8/16 words),
/// and `m <= 4096` (16/32 words) with zero overhead on small levels.
enum CompleteLevelMasks {
    M1024(Box<CompleteMasks<4, 8>>),
    M2048(Box<CompleteMasks<8, 16>>),
    M4096(Box<CompleteMasks<16, 32>>),
}

impl CompleteLevelMasks {
    fn new(n: usize, q: u32, m: u32) -> Option<Self> {
        let half = (m / 2) as usize;
        let num_t = (half + 1) / 2;
        if num_t <= 256 && half < 512 {
            Some(Self::M1024(Box::new(CompleteMasks::<4, 8>::build(n, q, m))))
        } else if num_t <= 512 && half < 1024 {
            Some(Self::M2048(Box::new(CompleteMasks::<8, 16>::build(n, q, m))))
        } else if num_t <= 1024 && half < 2048 {
            Some(Self::M4096(Box::new(CompleteMasks::<16, 32>::build(n, q, m))))
        } else {
            None
        }
    }
}

/// Compact 64-shard per-level canonical orbit deduplicator for Band-2+ (`!band1`).
/// Eliminates duplicate subtrees across overlapping partial completions while capping memory.
const DEDUP_SHARDS: usize = 64;
const DEDUP_MAX_PER_SHARD: usize = 65_536; // <= 4.19M entries per level

struct ShardedOrbitDedup {
    shards: Vec<Mutex<FastHashSet<SmallVec>>>,
}

impl ShardedOrbitDedup {
    fn new() -> Self {
        Self {
            shards: (0..DEDUP_SHARDS)
                .map(|_| Mutex::new(FastHashSet::default()))
                .collect(),
        }
    }

    #[inline]
    fn shard_idx(w: &SmallVec) -> usize {
        let mut h = (w.len as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        for &x in w.as_slice() {
            h = splitmix64_mix(h ^ (x as u64));
        }
        (h as usize) & (DEDUP_SHARDS - 1)
    }

    /// Returns `true` if `w` is newly seen (or cache is full), `false` if already explored.
    #[inline]
    fn try_insert(&self, w: SmallVec) -> bool {
        let mut guard = self.shards[Self::shard_idx(&w)].lock().unwrap();
        if guard.contains(&w) {
            return false;
        }
        if guard.len() < DEDUP_MAX_PER_SHARD {
            guard.insert(w);
        }
        true
    }
}

/// Verify Toner Prop C.2 finite lift certificate for the tight orbit `[1..n]` mod `q`:
/// returns `true` iff every dyadic lift of `canon([1..n] mod q)` up to `2^e_tight * q >= Q0`
/// closes cleanly via `divLeaf`, `wshift`, or `tightLeaf` with 0 non-tight survivors.
fn verify_c2_tight_cert(
    n: usize,
    q: u32,
    max_e: usize,
    inv_tbl: &InvTables,
    wshift: &WShiftTable,
    lift_masks: &[Option<LiftLevelMasks>],
    tight_keys: &[Vec<SmallVec>],
    tight_hists: &[Vec<[u8; 9]>],
) -> Option<SmallVec> {
    if (n as u32) >= q {
        return None;
    }
    let mut base = [0u32; MAX_N];
    for i in 0..n {
        base[i] = (i + 1) as u32;
    }
    let root = canon_vec_fast(&base[..n], q, 0, inv_tbl);

    let max_m = (q as usize) << max_e;
    let mut scratch = LiftScratch::new(max_m, max_e);
    let mut budget = 50_000usize;
    let mut hit_tight = false;

    #[allow(clippy::too_many_arguments)]
    fn c2_dfs(
        n: usize,
        q: u32,
        e: usize,
        max_e: usize,
        w: SmallVec,
        inv_tbl: &InvTables,
        wshift: &WShiftTable,
        lift_masks: &[Option<LiftLevelMasks>],
        tight_keys: &[Vec<SmallVec>],
        tight_hists: &[Vec<[u8; 9]>],
        scratch: &mut LiftScratch,
        budget: &mut usize,
        hit_tight: &mut bool,
    ) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;

        if e >= 1 && is_all_even(w.as_slice()) {
            return true;
        }
        if e >= 1 && wshift.closes(n, e, w.as_slice(), 0) {
            return true;
        }
        if !tight_keys[e].is_empty() {
            let h = two_adic_hist(w.as_slice(), e);
            if tight_hists[e].contains(&h) {
                let cw = canon_vec_fast(w.as_slice(), q, e, inv_tbl);
                if tight_keys[e].contains(&cw) {
                    *hit_tight = true;
                    return true;
                }
            }
        }
        if e >= max_e {
            return false;
        }

        let mut children = std::mem::take(&mut scratch.level_children[e]);
        lift_full_mod_2m(
            n,
            q,
            e,
            w.as_slice(),
            false,
            inv_tbl,
            lift_masks[e].as_ref(),
            scratch,
            &mut children,
        );
        let mut all_ok = true;
        for &ch in &children {
            if !c2_dfs(
                n,
                q,
                e + 1,
                max_e,
                ch,
                inv_tbl,
                wshift,
                lift_masks,
                tight_keys,
                tight_hists,
                scratch,
                budget,
                hit_tight,
            ) {
                all_ok = false;
                break;
            }
        }
        scratch.level_children[e] = children;
        all_ok
    }

    if c2_dfs(
        n,
        q,
        0,
        max_e,
        root,
        inv_tbl,
        wshift,
        lift_masks,
        tight_keys,
        tight_hists,
        &mut scratch,
        &mut budget,
        &mut hit_tight,
    ) && hit_tight
    {
        Some(root)
    } else {
        None
    }
}

// ============================================================================
// Recursive PrimeLiftTree Engine
// ============================================================================

struct TreeContext {
    n: usize,
    q: u32,
    max_e: usize,
    band1: bool,
    inv_tbl: InvTables,
    wshift: WShiftTable,
    lift_masks: Vec<Option<LiftLevelMasks>>,
    complete_masks: Vec<Option<CompleteLevelMasks>>,
    level_dedup: Vec<Option<ShardedOrbitDedup>>,
    dedup_skip_e1: AtomicBool,
    e1_shard: (usize, usize),
    e1_sub_stats: Mutex<(usize, usize, u128)>,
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
    fn new(n: usize, q: u32, q0: u32, max_e: usize, timeout_ms: u64, band1: bool) -> Self {
        let require_coprime = is_prime((n + 1) as u32);
        let inv_tbl = InvTables::new(q, max_e);
        let wshift = WShiftTable::new(n as u32);
        let mut tight_keys = Vec::with_capacity(max_e + 1);
        let mut tight_hists = Vec::with_capacity(max_e + 1);
        let mut lift_masks = Vec::with_capacity(max_e + 1);
        let mut complete_masks = Vec::with_capacity(max_e + 1);
        let mut level_dedup = Vec::with_capacity(max_e + 1);
        let mut max_odd_cov = vec![0usize; max_e + 1];
        for e in 0..=max_e {
            let m = q.checked_shl(e as u32).unwrap_or(u32::MAX);
            if m != u32::MAX {
                lift_masks.push(LiftLevelMasks::new(n, m));
            } else {
                lift_masks.push(None);
            }
            if !band1 && e >= 1 && m != u32::MAX {
                complete_masks.push(CompleteLevelMasks::new(n, q, m));
            } else {
                complete_masks.push(None);
            }
            if !band1 && (1..=6).contains(&e) {
                level_dedup.push(Some(ShardedOrbitDedup::new()));
            } else {
                level_dedup.push(None);
            }
            let std_ok =
                m != u32::MAX && m >= q0 && (!require_coprime || gcd(m, (n + 1) as u32) == 1);
            let u19_ok = n == 19 && m != u32::MAX && (m >= 2081 || m == 743);
            if std_ok || u19_ok {
                let keys = tight_canon_keys(n, q, e, &inv_tbl, std_ok, u19_ok);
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
        // For Band-2+ (`!band1`), verify Toner Prop C.2 finite certificate for `[1..n] mod q`
        // so the tight-orbit cover at e = 0 closes immediately without re-lifting.
        if !band1 && tight_keys[0].is_empty() {
            if let Some(c2_root) = verify_c2_tight_cert(
                n,
                q,
                max_e,
                &inv_tbl,
                &wshift,
                &lift_masks,
                &tight_keys,
                &tight_hists,
            ) {
                let h0 = two_adic_hist(c2_root.as_slice(), 0);
                tight_keys[0].push(c2_root);
                tight_hists[0].push(h0);
            }
        }
        let level_orbits = (0..=max_e).map(|_| AtomicU64::new(0)).collect();
        Self {
            n,
            q,
            max_e,
            band1,
            inv_tbl,
            wshift,
            lift_masks,
            complete_masks,
            level_dedup,
            dedup_skip_e1: AtomicBool::new(false),
            e1_shard: (0, 1),
            e1_sub_stats: Mutex::new((0, 0, 0)),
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
    fn check_timeout(&self, scratch: &mut LiftScratch) -> bool {
        scratch.local_nodes += 1;
        if (scratch.local_nodes & 4095) == 0 {
            if self.stop.load(Ordering::Relaxed) || Instant::now() >= self.deadline {
                self.stop.store(true, Ordering::Relaxed);
                return true;
            }
        }
        false
    }

    /// Close a full `n`-tuple `w` at level `e` (`M = q << e`).
    fn explore_full(&self, e: usize, w: SmallVec, scratch: &mut LiftScratch, pool: &WorkPool) {
        if self.check_timeout(scratch) {
            return;
        }
        // Compact sharded per-level dedup for Band-2+ (`!band1`) at e = 1..=3
        if !self.band1 && !(e == 1 && self.dedup_skip_e1.load(Ordering::Relaxed)) {
            if let Some(ref dedup) = self.level_dedup[e] {
                let cw = canon_vec_fast(w.as_slice(), self.q, e, &self.inv_tbl);
                if !dedup.try_insert(cw) {
                    return;
                }
            }
        }
        scratch.local_level_orbits[e] += 1;

        // 1. divLeaf 2
        if e >= 1 && is_all_even(w.as_slice()) {
            scratch.local_closed_div += 1;
            return;
        }

        // 2. closedLeaf d (division-free precomputed weighted shift W)
        if e >= 1 && self.wshift.closes(self.n, e, w.as_slice(), 0) {
            scratch.local_closed_wshift += 1;
            return;
        }

        // 3. tightLeaf (guarded by ~5ns 2-adic valuation histogram filter before canon_vec_fast!)
        if !self.tight_keys[e].is_empty() {
            let h = two_adic_hist(w.as_slice(), e);
            if self.tight_hists[e].contains(&h) {
                let cw = canon_vec_fast(w.as_slice(), self.q, e, &self.inv_tbl);
                if self.tight_keys[e].contains(&cw) {
                    scratch.local_closed_tight += 1;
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
        let mut children = std::mem::take(&mut scratch.level_children[e]);
        lift_full_mod_2m(
            self.n,
            self.q,
            e,
            w.as_slice(),
            false,
            &self.inv_tbl,
            self.lift_masks[e].as_ref(),
            scratch,
            &mut children,
        );
        if !self.band1 && e == 0 && self.e1_shard.1 > 1 {
            let (sub_idx, sub_tot) = self.e1_shard;
            let total = children.len();
            let mut kept: Vec<SmallVec> = Vec::with_capacity(total / sub_tot + 4);
            let mut sub_hash = 0u128;
            for &ch in &children {
                let cw = canon_vec_fast(ch.as_slice(), self.q, 1, &self.inv_tbl);
                let h = l1_tuple_hash128(self.q << 1, cw.as_slice());
                if (h as usize) % sub_tot == sub_idx {
                    sub_hash = sub_hash.wrapping_add(h);
                    kept.push(ch);
                }
            }
            {
                let mut st = self.e1_sub_stats.lock().unwrap();
                st.0 += kept.len();
                st.1 += total;
                st.2 = st.2.wrapping_add(sub_hash);
            }
            scratch.level_children[e] = children;
            if kept.is_empty() {
                return;
            }
            if kept.len() >= 2 && e + 1 < self.max_e && pool.has_idle() {
                pool.push_slice(e + 1, true, &kept[1..]);
                self.explore_full(e + 1, kept[0], scratch, pool);
                return;
            }
            for &child in &kept {
                if self.stop.load(Ordering::Relaxed) {
                    break;
                }
                self.explore_full(e + 1, child, scratch, pool);
            }
            return;
        }
        if children.len() >= 2 && e + 1 < self.max_e && pool.has_idle() {
            // Dynamically share sibling subtrees with idle workers (eliminates tail stragglers!)
            pool.push_slice(e + 1, true, &children[1..]);
            let first = children[0];
            scratch.level_children[e] = children;
            self.explore_full(e + 1, first, scratch, pool);
            return;
        }
        for &child in &children {
            if self.stop.load(Ordering::Relaxed) {
                break;
            }
            self.explore_full(e + 1, child, scratch, pool);
        }
        scratch.level_children[e] = children;
    }

    /// Fast zero-allocation lookahead: returns `true` iff full `n`-tuple `parent` at level `e`
    /// (`m = q << e`) has at least one witness-free, non-all-even, non-`wshift`-closed lift at `2m`.
    fn has_any_full_lift_mod_2m(&self, e: usize, parent: &[u32]) -> bool {
        let lm = match self.lift_masks[e].as_ref() {
            Some(lm) => lm,
            None => return true,
        };
        let n = self.n;
        let m = self.q << e;
        let m2 = m << 1;
        let all_vars = (1u32 << n) - 1;

        let mut pv = [0usize; MAX_N];
        let mut a0 = 0u32;
        let mut a1 = 0u32;
        for i in 0..n {
            let v = parent[i];
            pv[i] = v as usize;
            if e >= 1 && a0 == 0 && (v & 1) == 1 {
                a0 = 1u32 << i;
            }
        }

        let neg = &lm.neg;
        let pos = &lm.pos;
        let any = &lm.any;
        let all_t = lm.all_t;

        let mut sat = Mask512::zero();
        if a0 != 0 {
            sat = neg[pv[a0.trailing_zeros() as usize]];
        }
        let mut unsat = all_t.and_not(&sat);

        while !unsat.is_zero() {
            let unass = all_vars & !(a0 | a1);
            let mut seen1 = Mask512::zero();
            let mut seen2 = Mask512::zero();
            let mut u = unass;
            while u != 0 {
                let i = u.trailing_zeros() as usize;
                u &= u - 1;
                let am = any[pv[i]];
                seen2 = seen2.union(&seen1.and(&am));
                seen1 = seen1.union(&am);
            }
            if !unsat.and_not(&seen1).is_zero() {
                return false;
            }
            let units = unsat.and_not(&seen2);
            if units.is_zero() {
                break;
            }
            let mut new_a0 = 0u32;
            let mut new_a1 = 0u32;
            let mut u2 = unass;
            while u2 != 0 {
                let i = u2.trailing_zeros() as usize;
                u2 &= u2 - 1;
                let v = pv[i];
                let hit_n = !neg[v].and(&units).is_zero();
                let hit_p = !pos[v].and(&units).is_zero();
                if hit_n && hit_p {
                    return false;
                }
                if hit_n {
                    new_a0 |= 1u32 << i;
                    sat = sat.union(&neg[v]);
                } else if hit_p {
                    new_a1 |= 1u32 << i;
                    sat = sat.union(&pos[v]);
                }
            }
            a0 |= new_a0;
            a1 |= new_a1;
            unsat = all_t.and_not(&sat);
        }

        let mut clauses = [SatClause { pos: 0, neg: 0 }; 256];
        let mut c_len = 0usize;
        if !unsat.is_zero() {
            let unass = all_vars & !(a0 | a1);
            let mut u_idx = [0usize; MAX_N];
            let mut u_cnt = 0usize;
            let mut u = unass;
            while u != 0 {
                u_idx[u_cnt] = u.trailing_zeros() as usize;
                u_cnt += 1;
                u &= u - 1;
            }
            for t in unsat.iter_ones() {
                let mut p_mask = 0u32;
                let mut g_mask = 0u32;
                for k in 0..u_cnt {
                    let i = u_idx[k];
                    let v = pv[i];
                    if neg[v].get(t) {
                        g_mask |= 1u32 << i;
                    } else if pos[v].get(t) {
                        p_mask |= 1u32 << i;
                    }
                }
                clauses[c_len] = SatClause {
                    pos: p_mask,
                    neg: g_mask,
                };
                c_len += 1;
            }
        }

        fn sat_exists(
            n: usize,
            e_next: usize,
            m: u32,
            m2: u32,
            parent: &[u32],
            wshift: &WShiftTable,
            clauses: &mut [SatClause],
            mut act_len: usize,
            all_vars: u32,
            mut a0: u32,
            mut a1: u32,
        ) -> bool {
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
                        return false;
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
                let mut buf = [0u32; MAX_N];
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
                return has_odd && !wshift.closes(n, e_next, &buf[..n], 0);
            }

            if act_len == 0 {
                pick_var = unassigned.trailing_zeros();
            }
            let bit = 1u32 << pick_var;
            sat_exists(n, e_next, m, m2, parent, wshift, clauses, act_len, all_vars, a0 | bit, a1)
                || sat_exists(n, e_next, m, m2, parent, wshift, clauses, act_len, all_vars, a0, a1 | bit)
        }

        sat_exists(
            n,
            e + 1,
            m,
            m2,
            parent,
            &self.wshift,
            &mut clauses[..c_len],
            c_len,
            all_vars,
            a0,
            a1,
        )
    }

    /// Zero-allocation bitmask `complete_at_level` fast path for `m <= 4096` (`CompleteMasks<TW, CW>`)
    /// with internal inclusion-minimality of added residues `Y`, `BitMask<CW>` `d_rem == 1` intersection,
    /// pairwise-disjointness lower bound for `d_rem >= 2`, and `e == 1` full-tuple lookahead.
    #[allow(clippy::too_many_arguments)]
    fn complete_at_level_fast<const TW: usize, const CW: usize>(
        &self,
        e: usize,
        w: SmallVec,
        covered: BitMask<TW>,
        init_uncov: BitMask<TW>,
        added_r: &mut [u16; MAX_N],
        added_len: usize,
        added_once: BitMask<TW>,
        added_twice: BitMask<TW>,
        forb_bits: &mut [u64; CW],
        cm: &CompleteMasks<TW, CW>,
        completed_at_e: &mut FastHashSet<SmallVec>,
        scratch: &mut LiftScratch,
    ) {
        if self.check_timeout(scratch) {
            return;
        }
        let len = w.len as usize;
        let d_rem = self.n - len;

        if e >= 1 && self.wshift.closes(self.n, e, w.as_slice(), d_rem) {
            scratch.local_closed_wshift += 1;
            return;
        }

        let uncov = cm.all_t.and_not(&covered);
        if uncov.is_zero() {
            if e >= 1 && is_all_even(w.as_slice()) {
                if len == self.n {
                    scratch.local_closed_div += 1;
                    return;
                }
                let mut next_buf = [0u32; MAX_N];
                next_buf[..len].copy_from_slice(w.as_slice());
                let do_lookahead =
                    len + 1 == self.n && e == 1 && e + 1 <= self.max_e && self.tight_keys[e].is_empty();
                for r in cm.odd_cands_mask.iter_ones() {
                    next_buf[len] = r as u32;
                    if self.wshift.closes(self.n, e, &next_buf[..len + 1], self.n - (len + 1)) {
                        scratch.local_closed_wshift += 1;
                        continue;
                    }
                    if do_lookahead && !self.has_any_full_lift_mod_2m(e, &next_buf[..len + 1]) {
                        continue;
                    }
                    completed_at_e.insert(canon_vec_fast(
                        &next_buf[..len + 1],
                        self.q,
                        e,
                        &self.inv_tbl,
                    ));
                }
                return;
            }
            if len == self.n
                && e == 1
                && e + 1 <= self.max_e
                && self.tight_keys[e].is_empty()
                && !self.has_any_full_lift_mod_2m(e, w.as_slice())
            {
                return;
            }
            completed_at_e.insert(canon_vec_fast(w.as_slice(), self.q, e, &self.inv_tbl));
            return;
        }

        if d_rem == 0 {
            return;
        }
        let uncov_cnt = uncov.count_ones() as usize;
        if uncov_cnt > d_rem * self.max_odd_cov[e] {
            return;
        }

        // Exact WShift 2-adic valuation filter: any tz class whose addition leaves d_rem - 1 slots
        // closed by WShift cannot appear in any non-WShift-closed completion of `w`.
        let valid_cands = if e >= 1 {
            let max_a = e.min(10);
            let min_odd = if self.n >= 3 { 2 } else { 1 };
            let mut k_odd_w = 0usize;
            let mut bad_w = [0u32; 11];
            for &x in w.as_slice() {
                if (x & 1) == 1 {
                    k_odd_w += 1;
                }
                let tz = (x.trailing_zeros() as usize).min(max_a);
                for a in (tz + 1)..=max_a {
                    bad_w[a] += self.wshift.cost[a][tz];
                }
            }
            let d_rem1 = d_rem - 1;
            let mut allowed = BitMask::<CW>::zero();
            let mut all_ok = true;
            for tz in 0..=max_a {
                let k_odd1 = k_odd_w + usize::from(tz == 0);
                let mut ok = k_odd1 + d_rem1 >= min_odd;
                if ok {
                    let need_odd1 = min_odd.saturating_sub(k_odd1);
                    let free_other1 = d_rem1 - need_odd1;
                    let mut cur_bad = [0u32; 11];
                    for a in 1..=max_a {
                        let c_r = if tz < a { self.wshift.cost[a][tz] } else { 0 };
                        let cb = bad_w[a] + c_r + (need_odd1 as u32) * self.wshift.cost[a][0];
                        if cb + (free_other1 as u32) * self.wshift.max_cost[a] < (1u32 << a) {
                            ok = false;
                            break;
                        }
                        cur_bad[a] = cb;
                    }
                    if ok && max_a >= 3 && free_other1 >= 1 {
                        ok = self
                            .wshift
                            .exists_valid_valuations(max_a, free_other1, 0, &cur_bad);
                    }
                }
                if ok {
                    if tz < max_a {
                        allowed.or_assign(&cm.tz_mask[tz]);
                    } else {
                        for t in max_a..12 {
                            allowed.or_assign(&cm.tz_mask[t]);
                        }
                    }
                } else {
                    all_ok = false;
                }
            }
            if all_ok {
                cm.all_cands_mask.and_not_words(forb_bits)
            } else {
                let vc = allowed.and_not_words(forb_bits);
                if vc.is_zero() {
                    scratch.local_closed_wshift += 1;
                    return;
                }
                vc
            }
        } else {
            cm.all_cands_mask.and_not_words(forb_bits)
        };

        // Fast exact leaf intersection when d_rem == 1: single non-forbidden residue must cover all uncov!
        if d_rem == 1 {
            let mut free = valid_cands;
            for ti in uncov.iter_ones() {
                free.and_assign(&cm.cand_mask[ti]);
                if free.is_zero() {
                    return;
                }
            }
            let mut next_buf = [0u32; MAX_N];
            next_buf[..len].copy_from_slice(w.as_slice());
            let do_lookahead = e == 1 && e + 1 <= self.max_e && self.tight_keys[e].is_empty();
            for r in free.iter_ones() {
                // Internal inclusion-minimality of Y on init_uncov
                if added_len > 0 {
                    let cr = cm.cov[r].and(&init_uncov);
                    let new_twice = added_twice.union(&added_once.and(&cr));
                    let mut redundant = false;
                    for k in 0..added_len {
                        let ck = cm.cov[added_r[k] as usize].and(&init_uncov);
                        if ck.and_not(&new_twice).is_zero() {
                            redundant = true;
                            break;
                        }
                    }
                    if redundant {
                        continue;
                    }
                }
                next_buf[len] = r as u32;
                if e >= 1 && is_all_even(&next_buf[..len + 1]) {
                    scratch.local_closed_div += 1;
                } else if do_lookahead && !self.has_any_full_lift_mod_2m(e, &next_buf[..len + 1]) {
                    continue;
                } else {
                    completed_at_e.insert(canon_vec_fast(
                        &next_buf[..len + 1],
                        self.q,
                        e,
                        &self.inv_tbl,
                    ));
                }
            }
            return;
        }

        // Greedy pairwise-disjointness bound when d_rem >= 2 and uncov_cnt > d_rem
        if uncov_cnt > d_rem {
            let mut indep = [BitMask::<CW>::zero(); MAX_N];
            let mut n_ind = 0usize;
            for ti in uncov.iter_ones() {
                let m_ti = cm.cand_mask[ti].and(&valid_cands);
                if m_ti.is_zero() {
                    return;
                }
                let mut disj = true;
                for k in 0..n_ind {
                    if m_ti.intersects(&indep[k]) {
                        disj = false;
                        break;
                    }
                }
                if disj {
                    if n_ind >= d_rem {
                        return;
                    }
                    indep[n_ind] = m_ti;
                    n_ind += 1;
                }
            }
        }

        // MRV over precomputed time_cands[ti] using valid_cands (zero heap allocation!)
        let mut best_ti = usize::MAX;
        let mut best_cnt = usize::MAX;
        for ti in uncov.iter_ones() {
            let cnt = cm.cand_mask[ti].and(&valid_cands).count_ones() as usize;
            if cnt == 0 {
                return;
            }
            if cnt < best_cnt {
                best_cnt = cnt;
                best_ti = ti;
                if cnt == 1 {
                    break;
                }
            }
        }

        let mut next_buf = [0u32; MAX_N];
        next_buf[..len].copy_from_slice(w.as_slice());
        let mut set_bits = [0u16; 64];
        let mut n_set = 0usize;
        let mut overflow_set: Vec<u16> = Vec::new();

        for &r16 in &cm.time_cands[best_ti] {
            let r = r16 as usize;
            if !valid_cands.get(r) {
                continue;
            }
            if self.stop.load(Ordering::Relaxed) {
                break;
            }
            // Internal inclusion-minimality of Y on init_uncov
            let cr = cm.cov[r].and(&init_uncov);
            let new_twice = added_twice.union(&added_once.and(&cr));
            let new_once = added_once.union(&cr);
            let mut redundant = false;
            for k in 0..added_len {
                let ck = cm.cov[added_r[k] as usize].and(&init_uncov);
                if ck.and_not(&new_twice).is_zero() {
                    redundant = true;
                    break;
                }
            }
            if !redundant {
                added_r[added_len] = r16;
                next_buf[len] = r as u32;
                let mut next_w = SmallVec::from_slice(&next_buf[..len + 1]);
                sort_small_u32(&mut next_w.data[..len + 1]);
                let new_cov = covered.union(&cm.cov[r]);
                self.complete_at_level_fast(
                    e,
                    next_w,
                    new_cov,
                    init_uncov,
                    added_r,
                    added_len + 1,
                    new_once,
                    new_twice,
                    forb_bits,
                    cm,
                    completed_at_e,
                    scratch,
                );
            }

            forb_bits[r >> 6] |= 1u64 << (r & 63);
            if n_set < set_bits.len() {
                set_bits[n_set] = r16;
                n_set += 1;
            } else {
                overflow_set.push(r16);
            }
        }
        for k in 0..n_set {
            let r = set_bits[k] as usize;
            forb_bits[r >> 6] &= !(1u64 << (r & 63));
        }
        for r16 in overflow_set {
            let r = r16 as usize;
            forb_bits[r >> 6] &= !(1u64 << (r & 63));
        }
    }

    /// Fused zero-allocation partial-tuple lift + completion from level `e` (`M = q << e`) to
    /// level `e + 1` (`2M <= 4096`) using width-dispatched `CompleteLevelMasks`.
    fn lift_and_complete_partial_fast(
        &self,
        e: usize,
        parent: &[u32],
        cm: &CompleteLevelMasks,
        completed_next: &mut FastHashSet<SmallVec>,
        scratch: &mut LiftScratch,
    ) {
        match cm {
            CompleteLevelMasks::M1024(m) => {
                self.lift_and_complete_partial_fast_impl(e, parent, m, completed_next, scratch)
            }
            CompleteLevelMasks::M2048(m) => {
                self.lift_and_complete_partial_fast_impl(e, parent, m, completed_next, scratch)
            }
            CompleteLevelMasks::M4096(m) => {
                self.lift_and_complete_partial_fast_impl(e, parent, m, completed_next, scratch)
            }
        }
    }

    fn lift_and_complete_partial_fast_impl<const TW: usize, const CW: usize>(
        &self,
        e: usize,
        parent: &[u32],
        cm: &CompleteMasks<TW, CW>,
        completed_next: &mut FastHashSet<SmallVec>,
        scratch: &mut LiftScratch,
    ) {
        #[derive(Clone, Copy)]
        struct TimedClause {
            pos: u32,
            neg: u32,
            ti: u16,
        }

        let len = parent.len();
        let d_rem = self.n - len;
        let m = self.q << e;
        let m2 = m << 1;
        let e_next = e + 1;

        let num_t = build_odd_clauses(self.n, m, parent, scratch);

        // Unit symmetry `u = 1 + M` for `e >= 1`: fix first odd coordinate to δ = 0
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

        // Duplicate-value symmetry: parent[i] == parent[i+1] => δ_i <= δ_{i+1}
        let mut sym_clauses = [(0u32, 0u32); MAX_N];
        let mut n_sym = 0usize;
        for i in 0..len.saturating_sub(1) {
            if parent[i] == parent[i + 1] {
                sym_clauses[n_sym] = (1u32 << i, 1u32 << (i + 1));
                n_sym += 1;
            }
        }

        // Precompute exact e_next = e + 1 wshift upper-bound & forced-bit masks (e >= 1, e_next <= 10):
        // Every i with 2^e ∤ parent[i] has invariant 2-adic cost; every i with 2^e | parent[i]
        // has cost = cost[e_next][e] on one lift bit (keep_e_pos/keep_e_neg) and 0 on the other.
        let (ws_active, ws_d, ws_cost_e, ws_base_bad, ws_keep_pos, ws_keep_neg) =
            if e >= 1 && e_next <= 10 {
                let d = 1u32 << e_next;
                let k_odd = parent.iter().filter(|&&x| (x & 1) == 1).count();
                let min_odd = if self.n >= 3 { 2 } else { 1 };
                if k_odd + d_rem < min_odd {
                    scratch.local_closed_wshift += 1;
                    return;
                }
                let need_odd = min_odd.saturating_sub(k_odd);
                let free_other = d_rem - need_odd;
                let mut base_bad = (need_odd as u32) * self.wshift.cost[e_next][0]
                    + (free_other as u32) * self.wshift.max_cost[e_next];
                let mask_e = (1u32 << e) - 1;
                let mut keep_pos = 0u32;
                let mut keep_neg = 0u32;
                for (i, &x) in parent.iter().enumerate() {
                    if (x & mask_e) != 0 {
                        let tz = x.trailing_zeros() as usize;
                        base_bad += self.wshift.cost[e_next][tz];
                    } else if ((x >> e) & 1) == 0 {
                        // δ_i = 1 gives (x + q<<e) with bit e = 1 => tz == e (keeps cost_e)
                        keep_pos |= 1u32 << i;
                    } else {
                        // δ_i = 0 gives x with bit e = 1 => tz == e (keeps cost_e)
                        keep_neg |= 1u32 << i;
                    }
                }
                let cost_e = self.wshift.cost[e_next][e];
                let active = base_bad < d && cost_e > 0;
                (active, d, cost_e, base_bad, keep_pos, keep_neg)
            } else {
                (false, 0, 0, 0, 0, 0)
            };

        let mut clauses = [TimedClause { pos: 0, neg: 0, ti: 0 }; 1024];
        let mut c_len = 0usize;

        if d_rem == 1 {
            let mut free_cands = cm.all_cands_mask;
            let mut has_uncov = false;
            for ti in 0..num_t {
                let p = scratch.pos[ti];
                let g = scratch.neg[ti];
                if (p | g) == 0 {
                    has_uncov = true;
                    free_cands.and_assign(&cm.cand_mask[ti]);
                    if free_cands.is_zero() {
                        return;
                    }
                } else {
                    clauses[c_len] = TimedClause {
                        pos: p,
                        neg: g,
                        ti: ti as u16,
                    };
                    c_len += 1;
                }
            }

            let do_lookahead =
                e_next == 1 && e_next + 1 <= self.max_e && self.tight_keys[e_next].is_empty();

            #[allow(clippy::too_many_arguments)]
            fn dfs_d1<const TW: usize, const CW: usize>(
                ctx: &TreeContext,
                len: usize,
                e_next: usize,
                m: u32,
                m2: u32,
                parent: &[u32],
                cm: &CompleteMasks<TW, CW>,
                sym_clauses: &[(u32, u32)],
                clauses: &mut [TimedClause],
                mut act_len: usize,
                all_vars: u32,
                mut a0: u32,
                mut a1: u32,
                mut free_cands: BitMask<CW>,
                mut has_uncov: bool,
                do_lookahead: bool,
                ws_active: bool,
                ws_d: u32,
                ws_cost_e: u32,
                ws_base_bad: u32,
                ws_keep_pos: u32,
                ws_keep_neg: u32,
                completed_next: &mut FastHashSet<SmallVec>,
                scratch: &mut LiftScratch,
            ) {
                if ctx.check_timeout(scratch) {
                    return;
                }
                let mut hard_best_len;
                let mut hard_pick_var = 0u32;
                let mut soft_best_len;
                let mut soft_pick_var = 0u32;
                let mut soft_prefer_one = false;

                loop {
                    let mut propagated = false;
                    // Exact wshift e_next subtree pruning & forced-bit propagation
                    if ws_active {
                        let alive = (ws_keep_pos & !a0) | (ws_keep_neg & !a1);
                        let max_bad = ws_base_bad + alive.count_ones() * ws_cost_e;
                        if max_bad < ws_d {
                            scratch.local_closed_wshift += 1;
                            return;
                        }
                        if max_bad - ws_d < ws_cost_e {
                            let unass = all_vars & !(a0 | a1);
                            let force1 = ws_keep_pos & unass;
                            let force0 = ws_keep_neg & unass;
                            if (force1 | force0) != 0 {
                                a1 |= force1;
                                a0 |= force0;
                                propagated = true;
                            }
                        }
                    }
                    // Propagate duplicate symmetry clauses (δ_i <= δ_{i+1})
                    for &(bi, bj) in sym_clauses {
                        if (a1 & bi) != 0 {
                            if (a0 & bj) != 0 {
                                return;
                            }
                            if (a1 & bj) == 0 {
                                a1 |= bj;
                                propagated = true;
                            }
                        } else if (a0 & bj) != 0 && (a0 & bi) == 0 {
                            a0 |= bi;
                            propagated = true;
                        }
                    }

                    hard_best_len = u32::MAX;
                    soft_best_len = u32::MAX;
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
                            has_uncov = true;
                            free_cands.and_assign(&cm.cand_mask[cl.ti as usize]);
                            if free_cands.is_zero() {
                                return;
                            }
                            act_len -= 1;
                            clauses.swap(i, act_len);
                            propagated = true;
                            continue;
                        }
                        if !free_cands.intersects(&cm.cand_mask[cl.ti as usize]) {
                            // Hard clause: no remaining free residue can cover cl.ti!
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
                            if cnt < hard_best_len {
                                hard_best_len = cnt;
                                hard_pick_var = rem.trailing_zeros();
                            }
                        } else if hard_best_len == u32::MAX {
                            let cnt = rem.count_ones();
                            if cnt < soft_best_len {
                                soft_best_len = cnt;
                                soft_pick_var = rem.trailing_zeros();
                                soft_prefer_one = ((rem_pos >> soft_pick_var) & 1) != 0;
                            }
                        }
                        i += 1;
                    }
                    if !propagated {
                        break;
                    }
                }

                let unassigned = all_vars & !(a0 | a1);
                if unassigned == 0 {
                    let mut z = [0u32; MAX_N];
                    for i in 0..len {
                        let v = if (a1 >> i) & 1 != 0 {
                            parent[i] + m
                        } else {
                            parent[i]
                        };
                        z[i] = if v <= m { v } else { m2 - v };
                    }
                    if !has_uncov {
                        if is_all_even(&z[..len]) {
                            for r in cm.odd_cands_mask.iter_ones() {
                                z[len] = r as u32;
                                if ctx.wshift.closes(ctx.n, e_next, &z[..len + 1], 0) {
                                    scratch.local_closed_wshift += 1;
                                    continue;
                                }
                                if do_lookahead && !ctx.has_any_full_lift_mod_2m(e_next, &z[..len + 1]) {
                                    continue;
                                }
                                completed_next.insert(canon_vec_fast(
                                    &z[..len + 1],
                                    ctx.q,
                                    e_next,
                                    &ctx.inv_tbl,
                                ));
                            }
                        } else if ctx.wshift.closes(ctx.n, e_next, &z[..len], 1) {
                            scratch.local_closed_wshift += 1;
                        } else {
                            completed_next.insert(canon_vec_fast(
                                &z[..len],
                                ctx.q,
                                e_next,
                                &ctx.inv_tbl,
                            ));
                        }
                    } else {
                        for r in free_cands.iter_ones() {
                            z[len] = r as u32;
                            if is_all_even(&z[..len + 1]) {
                                scratch.local_closed_div += 1;
                            } else if ctx.wshift.closes(ctx.n, e_next, &z[..len + 1], 0) {
                                scratch.local_closed_wshift += 1;
                            } else if do_lookahead && !ctx.has_any_full_lift_mod_2m(e_next, &z[..len + 1]) {
                                continue;
                            } else {
                                completed_next.insert(canon_vec_fast(
                                    &z[..len + 1],
                                    ctx.q,
                                    e_next,
                                    &ctx.inv_tbl,
                                ));
                            }
                        }
                    }
                    return;
                }

                let (pick_var, prefer_one) = if hard_best_len != u32::MAX {
                    (hard_pick_var, false)
                } else if soft_best_len != u32::MAX {
                    (soft_pick_var, soft_prefer_one)
                } else {
                    (unassigned.trailing_zeros(), false)
                };
                let bit = 1u32 << pick_var;
                if prefer_one {
                    dfs_d1(
                        ctx, len, e_next, m, m2, parent, cm, sym_clauses, clauses, act_len,
                        all_vars, a0, a1 | bit, free_cands, has_uncov, do_lookahead,
                        ws_active, ws_d, ws_cost_e, ws_base_bad, ws_keep_pos, ws_keep_neg,
                        completed_next, scratch,
                    );
                    if !ctx.stop.load(Ordering::Relaxed) {
                        dfs_d1(
                            ctx, len, e_next, m, m2, parent, cm, sym_clauses, clauses, act_len,
                            all_vars, a0 | bit, a1, free_cands, has_uncov, do_lookahead,
                            ws_active, ws_d, ws_cost_e, ws_base_bad, ws_keep_pos, ws_keep_neg,
                            completed_next, scratch,
                        );
                    }
                } else {
                    dfs_d1(
                        ctx, len, e_next, m, m2, parent, cm, sym_clauses, clauses, act_len,
                        all_vars, a0 | bit, a1, free_cands, has_uncov, do_lookahead,
                        ws_active, ws_d, ws_cost_e, ws_base_bad, ws_keep_pos, ws_keep_neg,
                        completed_next, scratch,
                    );
                    if !ctx.stop.load(Ordering::Relaxed) {
                        dfs_d1(
                            ctx, len, e_next, m, m2, parent, cm, sym_clauses, clauses, act_len,
                            all_vars, a0, a1 | bit, free_cands, has_uncov, do_lookahead,
                            ws_active, ws_d, ws_cost_e, ws_base_bad, ws_keep_pos, ws_keep_neg,
                            completed_next, scratch,
                        );
                    }
                }
            }

            dfs_d1(
                self,
                len,
                e_next,
                m,
                m2,
                parent,
                cm,
                &sym_clauses[..n_sym],
                &mut clauses[..c_len],
                c_len,
                all_vars,
                a0,
                a1,
                free_cands,
                has_uncov,
                do_lookahead,
                ws_active,
                ws_d,
                ws_cost_e,
                ws_base_bad,
                ws_keep_pos,
                ws_keep_neg,
                completed_next,
                scratch,
            );
            return;
        }

        // Case d_rem >= 2: pairwise-disjointness bound + saturated forced-literal propagation + direct completion
        let budget = d_rem * self.max_odd_cov[e_next];
        let mut init_uncov = BitMask::<TW>::zero();
        let mut init_indep = [0u16; MAX_N];
        let mut init_n_ind = 0usize;
        let mut init_uncov_cnt = 0usize;

        for ti in 0..num_t {
            let p = scratch.pos[ti];
            let g = scratch.neg[ti];
            if (p | g) == 0 {
                init_uncov.set(ti);
                init_uncov_cnt += 1;
                if init_uncov_cnt > budget {
                    return;
                }
                let mut disj = true;
                for k in 0..init_n_ind {
                    if cm.cand_mask[ti].intersects(&cm.cand_mask[init_indep[k] as usize]) {
                        disj = false;
                        break;
                    }
                }
                if disj {
                    if init_n_ind >= d_rem {
                        return;
                    }
                    init_indep[init_n_ind] = ti as u16;
                    init_n_ind += 1;
                }
            } else {
                clauses[c_len] = TimedClause {
                    pos: p,
                    neg: g,
                    ti: ti as u16,
                };
                c_len += 1;
            }
        }

        #[allow(clippy::too_many_arguments)]
        fn dfs_dge2<const TW: usize, const CW: usize>(
            ctx: &TreeContext,
            len: usize,
            d_rem: usize,
            budget: usize,
            e_next: usize,
            m: u32,
            m2: u32,
            parent: &[u32],
            cm: &CompleteMasks<TW, CW>,
            sym_clauses: &[(u32, u32)],
            clauses: &mut [TimedClause],
            mut act_len: usize,
            all_vars: u32,
            mut a0: u32,
            mut a1: u32,
            mut uncov: BitMask<TW>,
            mut uncov_cnt: usize,
            mut indep: [u16; MAX_N],
            mut n_ind: usize,
            ws_active: bool,
            ws_d: u32,
            ws_cost_e: u32,
            ws_base_bad: u32,
            ws_keep_pos: u32,
            ws_keep_neg: u32,
            completed_next: &mut FastHashSet<SmallVec>,
            scratch: &mut LiftScratch,
        ) {
            if ctx.check_timeout(scratch) {
                return;
            }
            let mut hard_best_len;
            let mut hard_pick_var = 0u32;
            let mut soft_best_len;
            let mut soft_pick_var = 0u32;
            let mut soft_prefer_one = false;

            loop {
                let mut propagated = false;
                if ws_active {
                    let alive = (ws_keep_pos & !a0) | (ws_keep_neg & !a1);
                    let max_bad = ws_base_bad + alive.count_ones() * ws_cost_e;
                    if max_bad < ws_d {
                        scratch.local_closed_wshift += 1;
                        return;
                    }
                    if max_bad - ws_d < ws_cost_e {
                        let unass = all_vars & !(a0 | a1);
                        let force1 = ws_keep_pos & unass;
                        let force0 = ws_keep_neg & unass;
                        if (force1 | force0) != 0 {
                            a1 |= force1;
                            a0 |= force0;
                            propagated = true;
                        }
                    }
                }
                for &(bi, bj) in sym_clauses {
                    if (a1 & bi) != 0 {
                        if (a0 & bj) != 0 {
                            return;
                        }
                        if (a1 & bj) == 0 {
                            a1 |= bj;
                            propagated = true;
                        }
                    } else if (a0 & bj) != 0 && (a0 & bi) == 0 {
                        a0 |= bi;
                        propagated = true;
                    }
                }

                hard_best_len = u32::MAX;
                soft_best_len = u32::MAX;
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
                        let ti = cl.ti as usize;
                        uncov.set(ti);
                        uncov_cnt += 1;
                        if uncov_cnt > budget {
                            return;
                        }
                        let mut disj = true;
                        for k in 0..n_ind {
                            if cm.cand_mask[ti].intersects(&cm.cand_mask[indep[k] as usize]) {
                                disj = false;
                                break;
                            }
                        }
                        if disj {
                            if n_ind >= d_rem {
                                return;
                            }
                            indep[n_ind] = cl.ti;
                            n_ind += 1;
                            if n_ind == d_rem {
                                propagated = true;
                            }
                        }
                        act_len -= 1;
                        clauses.swap(i, act_len);
                        continue;
                    }
                    if n_ind == d_rem {
                        let ti = cl.ti as usize;
                        let mut disj = true;
                        for k in 0..n_ind {
                            if cm.cand_mask[ti].intersects(&cm.cand_mask[indep[k] as usize]) {
                                disj = false;
                                break;
                            }
                        }
                        if disj {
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
                            if cnt < hard_best_len {
                                hard_best_len = cnt;
                                hard_pick_var = rem.trailing_zeros();
                            }
                            i += 1;
                            continue;
                        }
                    }
                    if hard_best_len == u32::MAX {
                        let cnt = rem.count_ones();
                        if cnt < soft_best_len {
                            soft_best_len = cnt;
                            soft_pick_var = rem.trailing_zeros();
                            soft_prefer_one = ((rem_pos >> soft_pick_var) & 1) != 0;
                        }
                    }
                    i += 1;
                }
                if !propagated {
                    break;
                }
            }

            let unassigned = all_vars & !(a0 | a1);
            if unassigned == 0 {
                let mut z = [0u32; MAX_N];
                for i in 0..len {
                    let v = if (a1 >> i) & 1 != 0 {
                        parent[i] + m
                    } else {
                        parent[i]
                    };
                    z[i] = if v <= m { v } else { m2 - v };
                }
                sort_small_u32(&mut z[..len]);
                if ctx.wshift.closes(ctx.n, e_next, &z[..len], d_rem) {
                    scratch.local_closed_wshift += 1;
                    return;
                }
                if uncov.is_zero() {
                    if is_all_even(&z[..len]) {
                        for r in cm.odd_cands_mask.iter_ones() {
                            z[len] = r as u32;
                            if ctx.wshift.closes(ctx.n, e_next, &z[..len + 1], d_rem - 1) {
                                scratch.local_closed_wshift += 1;
                                continue;
                            }
                            completed_next.insert(canon_vec_fast(
                                &z[..len + 1],
                                ctx.q,
                                e_next,
                                &ctx.inv_tbl,
                            ));
                        }
                    } else {
                        completed_next.insert(canon_vec_fast(
                            &z[..len],
                            ctx.q,
                            e_next,
                            &ctx.inv_tbl,
                        ));
                    }
                    return;
                }
                let child = SmallVec::from_slice(&z[..len]);
                let init_cov = cm.all_t.and_not(&uncov);
                let mut forb_bits = [0u64; CW];
                let mut added_r = [0u16; MAX_N];
                ctx.complete_at_level_fast(
                    e_next,
                    child,
                    init_cov,
                    uncov,
                    &mut added_r,
                    0,
                    BitMask::<TW>::zero(),
                    BitMask::<TW>::zero(),
                    &mut forb_bits,
                    cm,
                    completed_next,
                    scratch,
                );
                return;
            }

            let (pick_var, prefer_one) = if hard_best_len != u32::MAX {
                (hard_pick_var, false)
            } else if soft_best_len != u32::MAX {
                (soft_pick_var, soft_prefer_one)
            } else {
                (unassigned.trailing_zeros(), false)
            };
            let bit = 1u32 << pick_var;
            if prefer_one {
                dfs_dge2(
                    ctx, len, d_rem, budget, e_next, m, m2, parent, cm, sym_clauses, clauses,
                    act_len, all_vars, a0, a1 | bit, uncov, uncov_cnt, indep, n_ind,
                    ws_active, ws_d, ws_cost_e, ws_base_bad, ws_keep_pos, ws_keep_neg,
                    completed_next, scratch,
                );
                if !ctx.stop.load(Ordering::Relaxed) {
                    dfs_dge2(
                        ctx, len, d_rem, budget, e_next, m, m2, parent, cm, sym_clauses, clauses,
                        act_len, all_vars, a0 | bit, a1, uncov, uncov_cnt, indep, n_ind,
                        ws_active, ws_d, ws_cost_e, ws_base_bad, ws_keep_pos, ws_keep_neg,
                        completed_next, scratch,
                    );
                }
            } else {
                dfs_dge2(
                    ctx, len, d_rem, budget, e_next, m, m2, parent, cm, sym_clauses, clauses,
                    act_len, all_vars, a0 | bit, a1, uncov, uncov_cnt, indep, n_ind,
                    ws_active, ws_d, ws_cost_e, ws_base_bad, ws_keep_pos, ws_keep_neg,
                    completed_next, scratch,
                );
                if !ctx.stop.load(Ordering::Relaxed) {
                    dfs_dge2(
                        ctx, len, d_rem, budget, e_next, m, m2, parent, cm, sym_clauses, clauses,
                        act_len, all_vars, a0, a1 | bit, uncov, uncov_cnt, indep, n_ind,
                        ws_active, ws_d, ws_cost_e, ws_base_bad, ws_keep_pos, ws_keep_neg,
                        completed_next, scratch,
                    );
                }
            }
        }

        dfs_dge2(
            self,
            len,
            d_rem,
            budget,
            e_next,
            m,
            m2,
            parent,
            cm,
            &sym_clauses[..n_sym],
            &mut clauses[..c_len],
            c_len,
            all_vars,
            a0,
            a1,
            init_uncov,
            init_uncov_cnt,
            init_indep,
            init_n_ind,
            ws_active,
            ws_d,
            ws_cost_e,
            ws_base_bad,
            ws_keep_pos,
            ws_keep_neg,
            completed_next,
            scratch,
        );
    }

    /// Collect all canonical minimal completions of a partial tuple `w` (`len < n`) at level `e`
    /// that cover all odd times mod `M = q << e`, deduplicating them in `completed_at_e` BEFORE
    /// lifting to `e + 1`.
    fn complete_at_level(
        &self,
        e: usize,
        w: SmallVec,
        forbidden: &mut Vec<u32>,
        completed_at_e: &mut FastHashSet<SmallVec>,
        scratch: &mut LiftScratch,
    ) {
        if self.check_timeout(scratch) {
            return;
        }
        let len = w.len as usize;
        let d_rem = self.n - len;
        let m = self.q << e;

        if e >= 1 && self.wshift.closes(self.n, e, w.as_slice(), d_rem) {
            scratch.local_closed_wshift += 1;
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
                    scratch.local_closed_div += 1;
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
            self.complete_at_level(e, next_w, forbidden, completed_at_e, scratch);
            forbidden.push(r);
        }
        forbidden.truncate(saved_forb);
    }

    /// Close a partial canonical tuple `w` (`len < n`) that ALREADY covers all times at level `e`.
    fn explore_partial(&self, e: usize, w: SmallVec, scratch: &mut LiftScratch, pool: &WorkPool) {
        if self.check_timeout(scratch) {
            return;
        }
        let len = w.len as usize;
        if len == self.n {
            self.explore_full(e, w, scratch, pool);
            return;
        }
        // Compact sharded per-level dedup for Band-2+ partial orbits at e = 1..=3
        if !self.band1 && !(e == 1 && self.dedup_skip_e1.load(Ordering::Relaxed)) {
            if let Some(ref dedup) = self.level_dedup[e] {
                if !dedup.try_insert(w) {
                    return;
                }
            }
        }
        scratch.local_level_orbits[e] += 1;
        let d_rem = self.n - len;

        if e >= 1 && self.wshift.closes(self.n, e, w.as_slice(), d_rem) {
            scratch.local_closed_wshift += 1;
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
        let mut completed_next: FastHashSet<SmallVec> = FastHashSet::default();
        if let Some(ref cm) = self.complete_masks[e + 1] {
            self.lift_and_complete_partial_fast(
                e,
                w.as_slice(),
                cm,
                &mut completed_next,
                scratch,
            );
        } else {
            let mut lifted = Vec::new();
            let budget = d_rem * self.max_odd_cov[e + 1];
            lift_partial_mod_2m(
                self.n,
                self.q,
                e,
                w.as_slice(),
                budget,
                &self.inv_tbl,
                &self.wshift,
                scratch,
                &mut lifted,
            );
            let mut forb = Vec::new();
            for child in lifted {
                if self.stop.load(Ordering::Relaxed) {
                    return;
                }
                forb.clear();
                self.complete_at_level(e + 1, child, &mut forb, &mut completed_next, scratch);
            }
        }

        if !self.band1 && e == 0 && self.e1_shard.1 > 1 {
            let (sub_idx, sub_tot) = self.e1_shard;
            let total = completed_next.len();
            let mut kept_vec: Vec<SmallVec> = Vec::with_capacity(total / sub_tot + 16);
            let mut sub_hash = 0u128;
            for o in completed_next {
                let h = l1_tuple_hash128(self.q << 1, o.as_slice());
                if (h as usize) % sub_tot == sub_idx {
                    sub_hash = sub_hash.wrapping_add(h);
                    kept_vec.push(o);
                }
            }
            {
                let mut st = self.e1_sub_stats.lock().unwrap();
                st.0 += kept_vec.len();
                st.1 += total;
                st.2 = st.2.wrapping_add(sub_hash);
            }
            if kept_vec.is_empty() {
                return;
            }
            // Place smallest-len (heaviest d_rem) orbits at the back of the LIFO WorkPool so
            // all worker threads process the hardest partial orbits first (LPT scheduling).
            kept_vec.sort_unstable_by(|a, b| b.len.cmp(&a.len));
            if kept_vec.len() >= 2 && e + 1 < self.max_e && pool.has_idle() {
                let first = kept_vec.pop().unwrap();
                pool.push_slice(e + 1, false, &kept_vec);
                self.explore_partial(e + 1, first, scratch, pool);
                return;
            }
            for next_w in kept_vec.into_iter().rev() {
                if self.stop.load(Ordering::Relaxed) {
                    break;
                }
                self.explore_partial(e + 1, next_w, scratch, pool);
            }
            return;
        }

        if completed_next.len() >= 2 && e + 1 < self.max_e && pool.has_idle() {
            let next_vec: Vec<SmallVec> = completed_next.into_iter().collect();
            pool.push_slice(e + 1, false, &next_vec[1..]);
            self.explore_partial(e + 1, next_vec[0], scratch, pool);
            return;
        }

        for next_w in completed_next {
            if self.stop.load(Ordering::Relaxed) {
                return;
            }
            self.explore_partial(e + 1, next_w, scratch, pool);
        }
    }
}

// ============================================================================
// Top-level Solve Driver
// ============================================================================

/// Controls whether Band-2 (`q > 2N`) work items are sharded at level `q` (`Level1`),
/// expanded one dyadic step to deduplicated canonical `G_{2q}` orbits (`Level2`), or
/// expanded automatically whenever the level-`q` cover count is small (`<= 256`, `Auto`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SplitLevel {
    Auto,
    Level1,
    Level2,
}

fn parse_split_level(s: &str) -> SplitLevel {
    match s.trim().to_ascii_lowercase().as_str() {
        "auto" => SplitLevel::Auto,
        "1" | "q" => SplitLevel::Level1,
        "2" | "2q" => SplitLevel::Level2,
        other => panic!("invalid --split-level '{other}' (expected 1, 2, or auto)"),
    }
}

const AUTO_SPLIT_2Q_ROOT_THRESHOLD: usize = 256;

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
    e1_sub_items: usize,
    e1_total_items: usize,
    e1_hash: u128,
    verdict: &'static str,
    wall_ms: f64,
    nodes: u64,
    level_orbits: Vec<u64>,
    closed_div: u64,
    closed_wshift: u64,
    closed_tight: u64,
    tight_hits: Vec<(usize, SmallVec)>,
    survivors: usize,
    survivor_samples: Vec<(usize, SmallVec)>,
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
fn solve_tree_pure_full_ex(
    n: usize,
    q: u32,
    threads: usize,
    timeout_ms: u64,
    max_e_opt: Option<usize>,
    q0_opt: Option<u32>,
    shard: (usize, usize),
    use_wgain: bool,
    split_level: SplitLevel,
) -> SolveReport {
    solve_tree_pure_full_ex_sub(
        n,
        q,
        threads,
        timeout_ms,
        max_e_opt,
        q0_opt,
        shard,
        (0, 1),
        use_wgain,
        split_level,
    )
}

#[allow(clippy::too_many_arguments)]
fn solve_tree_pure_full_ex_sub(
    n: usize,
    q: u32,
    threads: usize,
    timeout_ms: u64,
    max_e_opt: Option<usize>,
    q0_opt: Option<u32>,
    shard: (usize, usize),
    e1_shard: (usize, usize),
    use_wgain: bool,
    split_level: SplitLevel,
) -> SolveReport {
    let t0 = Instant::now();
    let q0 = q0_opt.unwrap_or_else(|| default_q0_for_prime(n as u32, q));
    let default_max_e = {
        let mut e = 4usize;
        while ((q as u64) << e) < (q0 as u64) && e < 10 {
            e += 1;
        }
        (e + 3).min(8)
    };
    let max_e = max_e_opt.unwrap_or(default_max_e);
    let cap_n = (n + 1) as u32;
    let band1 = q > cap_n && q < 2 * cap_n;
    let mut ctx_raw = TreeContext::new(n, q, q0, max_e, timeout_ms, band1);
    ctx_raw.e1_shard = e1_shard;
    let ctx = Arc::new(ctx_raw);
    let threads = threads.max(1);
    let max_m = (q as usize) << max_e;
    let (shard_idx, shard_total) = shard;

    let (horn_words, l1_roots, l1_hash, work_items, total_work_items) = if band1 {
        let horn = band1_dyadic_horn(n, q, &ctx.inv_tbl, threads);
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
        let num_workers = if shard_len == 0 { 0 } else { threads };
        let pool = Arc::new(WorkPool::new(num_workers));

        std::thread::scope(|s| {
            for _ in 0..num_workers {
                let ctx = Arc::clone(&ctx);
                let orbits = Arc::clone(&orbits);
                let next_idx = Arc::clone(&next_idx);
                let pool = Arc::clone(&pool);
                s.spawn(move || {
                    let mut scratch = LiftScratch::new(max_m, max_e);
                    loop {
                        if ctx.stop.load(Ordering::Relaxed) {
                            break;
                        }
                        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                        if idx < orbits.len() {
                            ctx.explore_full(1, orbits[idx], &mut scratch, &pool);
                            continue;
                        }
                        if let Some(task) = pool.pop_or_wait(&ctx.stop, ctx.deadline) {
                            ctx.explore_full(task.e as usize, task.w, &mut scratch, &pool);
                        } else {
                            break;
                        }
                    }
                    scratch.flush_to(&ctx);
                });
            }
        });
        (horn.horn_words_nonempty, shard_len, l1_hash, shard_len, total_items)
    } else {
        match enumerate_minimal_covers(n, q, &ctx.inv_tbl, use_wgain, &ctx.stop, ctx.deadline) {
            Ok(all_covers) => {
                let expand_2q = max_e >= 1
                    && match split_level {
                        SplitLevel::Level1 => false,
                        SplitLevel::Level2 => true,
                        SplitLevel::Auto => {
                            all_covers.len() <= AUTO_SPLIT_2Q_ROOT_THRESHOLD
                                && ctx.complete_masks[1].is_some()
                        }
                    };

                if expand_2q {
                    // Record any level-0 (e = 0) tight closures (L = 1 or C.2) on shard 0 and
                    // expand remaining level-q canonical covers one dyadic step (q -> 2q) in
                    // parallel, deduplicating globally under G_{2q} before applying --shard i/N.
                    let mut expand_roots: Vec<SmallVec> = Vec::with_capacity(all_covers.len());
                    for c in all_covers {
                        if c.len as usize == n && !ctx.tight_keys[0].is_empty() {
                            let h = two_adic_hist(c.as_slice(), 0);
                            if ctx.tight_hists[0].contains(&h) && ctx.tight_keys[0].contains(&c) {
                                if shard_idx == 0 {
                                    ctx.closed_tight.fetch_add(1, Ordering::Relaxed);
                                    let mut th = ctx.tight_hits.lock().unwrap();
                                    if !th.contains(&(0, c)) {
                                        th.push((0, c));
                                    }
                                }
                                continue;
                            }
                        }
                        expand_roots.push(c);
                    }
                    if shard_idx == 0 {
                        ctx.level_orbits[0]
                            .fetch_add(expand_roots.len() as u64, Ordering::Relaxed);
                    }

                    let exp_threads = threads.min(expand_roots.len().max(1));
                    let next_r = AtomicUsize::new(0);
                    const EXP_BUCKETS: usize = 64;
                    let bucket_sets: Vec<Mutex<FastHashSet<SmallVec>>> = (0..EXP_BUCKETS)
                        .map(|_| Mutex::new(FastHashSet::default()))
                        .collect();
                    let do_e1_lookahead = max_e >= 2 && ctx.tight_keys[1].is_empty();

                    std::thread::scope(|s| {
                        for _ in 0..exp_threads {
                            let ctx = Arc::clone(&ctx);
                            let expand_roots = &expand_roots;
                            let next_r = &next_r;
                            let bucket_sets = &bucket_sets;
                            s.spawn(move || {
                                let mut scratch = LiftScratch::new(max_m, max_e);
                                let mut local_2q: FastHashSet<SmallVec> = FastHashSet::default();
                                let mut children: Vec<SmallVec> = Vec::new();
                                let mut flush_bufs: Vec<Vec<SmallVec>> =
                                    (0..EXP_BUCKETS).map(|_| Vec::new()).collect();
                                loop {
                                    if ctx.stop.load(Ordering::Relaxed) {
                                        break;
                                    }
                                    let idx = next_r.fetch_add(1, Ordering::Relaxed);
                                    if idx >= expand_roots.len() {
                                        break;
                                    }
                                    local_2q.clear();
                                    let c = expand_roots[idx];
                                    if c.len as usize == n {
                                        lift_full_mod_2m(
                                            n,
                                            q,
                                            0,
                                            c.as_slice(),
                                            true,
                                            &ctx.inv_tbl,
                                            ctx.lift_masks[0].as_ref(),
                                            &mut scratch,
                                            &mut children,
                                        );
                                        for &ch in &children {
                                            if is_all_even(ch.as_slice()) {
                                                scratch.local_closed_div += 1;
                                                continue;
                                            }
                                            if ctx.wshift.closes(n, 1, ch.as_slice(), 0) {
                                                scratch.local_closed_wshift += 1;
                                                continue;
                                            }
                                            if do_e1_lookahead
                                                && !ctx.has_any_full_lift_mod_2m(1, ch.as_slice())
                                            {
                                                continue;
                                            }
                                            local_2q.insert(ch);
                                        }
                                    } else if let Some(ref cm) = ctx.complete_masks[1] {
                                        ctx.lift_and_complete_partial_fast(
                                            0,
                                            c.as_slice(),
                                            cm,
                                            &mut local_2q,
                                            &mut scratch,
                                        );
                                    } else {
                                        let mut lifted = Vec::new();
                                        let budget = (n - c.len as usize) * ctx.max_odd_cov[1];
                                        lift_partial_mod_2m(
                                            n,
                                            q,
                                            0,
                                            c.as_slice(),
                                            budget,
                                            &ctx.inv_tbl,
                                            &ctx.wshift,
                                            &mut scratch,
                                            &mut lifted,
                                        );
                                        let mut forb = Vec::new();
                                        for child in lifted {
                                            if ctx.stop.load(Ordering::Relaxed) {
                                                break;
                                            }
                                            forb.clear();
                                            ctx.complete_at_level(
                                                1,
                                                child,
                                                &mut forb,
                                                &mut local_2q,
                                                &mut scratch,
                                            );
                                        }
                                    }
                                    // Flush per-cover 2q orbits into 64 hash buckets in parallel
                                    for o in local_2q.drain() {
                                        let b = ShardedOrbitDedup::shard_idx(&o) & (EXP_BUCKETS - 1);
                                        flush_bufs[b].push(o);
                                    }
                                    for b in 0..EXP_BUCKETS {
                                        if !flush_bufs[b].is_empty() {
                                            let mut g = bucket_sets[b].lock().unwrap();
                                            g.extend(flush_bufs[b].drain(..));
                                        }
                                    }
                                }
                                scratch.flush_to(&ctx);
                            });
                        }
                    });

                    if ctx.stop.load(Ordering::Relaxed) {
                        (0u64, 0, 0u128, 0, 0)
                    } else {
                        // Extract exact total_items & deterministic hash-partitioned shard_orbits
                        // in parallel across the 64 buckets (zero single-threaded merge or full sort!).
                        let next_b = AtomicUsize::new(0);
                        let total_items_atom = AtomicUsize::new(0);
                        let shard_chunks: Mutex<Vec<Vec<SmallVec>>> =
                            Mutex::new(Vec::with_capacity(threads));
                        std::thread::scope(|s| {
                            for _ in 0..threads.min(EXP_BUCKETS) {
                                let next_b = &next_b;
                                let bucket_sets = &bucket_sets;
                                let total_items_atom = &total_items_atom;
                                let shard_chunks = &shard_chunks;
                                s.spawn(move || {
                                    let mut local_kept: Vec<SmallVec> = Vec::new();
                                    let mut local_cnt = 0usize;
                                    loop {
                                        let b = next_b.fetch_add(1, Ordering::Relaxed);
                                        if b >= EXP_BUCKETS {
                                            break;
                                        }
                                        let set = std::mem::take(&mut *bucket_sets[b].lock().unwrap());
                                        local_cnt += set.len();
                                        if shard_total <= 1 {
                                            local_kept.extend(set.into_iter());
                                        } else {
                                            for o in set {
                                                let h = l1_tuple_hash128(q, o.as_slice());
                                                if (h as usize) % shard_total == shard_idx {
                                                    local_kept.push(o);
                                                }
                                            }
                                        }
                                    }
                                    total_items_atom.fetch_add(local_cnt, Ordering::Relaxed);
                                    shard_chunks.lock().unwrap().push(local_kept);
                                });
                            }
                        });
                        let total_items = total_items_atom.load(Ordering::Relaxed);
                        let mut shard_orbits: Vec<SmallVec> = Vec::new();
                        for mut ch in shard_chunks.into_inner().unwrap() {
                            shard_orbits.append(&mut ch);
                        }
                        // Sort kept shard by length (largest s first when popped from back)
                        shard_orbits.sort_unstable_by(|a, b| {
                            a.len.cmp(&b.len).then_with(|| a.as_slice().cmp(b.as_slice()))
                        });
                        let shard_len = shard_orbits.len();
                        if std::env::var("LR_SHARD_INFO").is_ok() || shard_total > 1 {
                            eprintln!(
                                "SHARD {shard_idx}/{shard_total}: {shard_len} of {total_items} work items"
                            );
                        }
                        let mut l1_hash = 0u128;
                        for o in &shard_orbits {
                            l1_hash = l1_hash.wrapping_add(l1_tuple_hash128(q, o.as_slice()));
                        }

                        // `orbits_2q` is already globally deduplicated under G_{2q}.
                        ctx.dedup_skip_e1.store(true, Ordering::Relaxed);
                        let orbits = Arc::new(shard_orbits);
                        let next_idx = Arc::new(AtomicUsize::new(0));
                        let num_workers = if shard_len == 0 { 0 } else { threads };
                        let pool = Arc::new(WorkPool::new(num_workers));
                        std::thread::scope(|s| {
                            for _ in 0..num_workers {
                                let ctx = Arc::clone(&ctx);
                                let orbits = Arc::clone(&orbits);
                                let next_idx = Arc::clone(&next_idx);
                                let pool = Arc::clone(&pool);
                                s.spawn(move || {
                                    let mut scratch = LiftScratch::new(max_m, max_e);
                                    loop {
                                        if ctx.stop.load(Ordering::Relaxed) {
                                            break;
                                        }
                                        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                                        if idx < orbits.len() {
                                            let o = orbits[orbits.len() - 1 - idx];
                                            if o.len as usize == n {
                                                ctx.explore_full(1, o, &mut scratch, &pool);
                                            } else {
                                                ctx.explore_partial(1, o, &mut scratch, &pool);
                                            }
                                            continue;
                                        }
                                        if let Some(task) = pool.pop_or_wait(&ctx.stop, ctx.deadline)
                                        {
                                            if task.is_full {
                                                ctx.explore_full(
                                                    task.e as usize,
                                                    task.w,
                                                    &mut scratch,
                                                    &pool,
                                                );
                                            } else {
                                                ctx.explore_partial(
                                                    task.e as usize,
                                                    task.w,
                                                    &mut scratch,
                                                    &pool,
                                                );
                                            }
                                        } else {
                                            break;
                                        }
                                    }
                                    scratch.flush_to(&ctx);
                                });
                            }
                        });
                        (0u64, shard_len, l1_hash, shard_len, total_items)
                    }
                } else {
                    let total_items = all_covers.len();
                    let shard_covers: Vec<SmallVec> = if shard_total <= 1 {
                        all_covers
                    } else {
                        all_covers
                            .into_iter()
                            .enumerate()
                            .filter_map(|(idx, c)| {
                                if idx % shard_total == shard_idx {
                                    Some(c)
                                } else {
                                    None
                                }
                            })
                            .collect()
                    };
                    let shard_len = shard_covers.len();
                    if std::env::var("LR_SHARD_INFO").is_ok() || shard_total > 1 {
                        eprintln!(
                            "SHARD {shard_idx}/{shard_total}: {shard_len} of {total_items} work items"
                        );
                    }
                    let mut l1_hash = 0u128;
                    for c in &shard_covers {
                        l1_hash = l1_hash.wrapping_add(l1_tuple_hash128(q, c.as_slice()));
                    }
                    let covers = Arc::new(shard_covers);
                    let next_idx = Arc::new(AtomicUsize::new(0));
                    let num_workers = if shard_len == 0 { 0 } else { threads };
                    let pool = Arc::new(WorkPool::new(num_workers));
                    std::thread::scope(|s| {
                        for _ in 0..num_workers {
                            let ctx = Arc::clone(&ctx);
                            let covers = Arc::clone(&covers);
                            let next_idx = Arc::clone(&next_idx);
                            let pool = Arc::clone(&pool);
                            s.spawn(move || {
                                let mut scratch = LiftScratch::new(max_m, max_e);
                                loop {
                                    if ctx.stop.load(Ordering::Relaxed) {
                                        break;
                                    }
                                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                                    if idx < covers.len() {
                                        // Process from largest s (s = n) down so fast full covers run first
                                        let c = covers[covers.len() - 1 - idx];
                                        if c.len as usize == n {
                                            ctx.explore_full(0, c, &mut scratch, &pool);
                                        } else {
                                            ctx.explore_partial(0, c, &mut scratch, &pool);
                                        }
                                        continue;
                                    }
                                    if let Some(task) = pool.pop_or_wait(&ctx.stop, ctx.deadline) {
                                        if task.is_full {
                                            ctx.explore_full(
                                                task.e as usize,
                                                task.w,
                                                &mut scratch,
                                                &pool,
                                            );
                                        } else {
                                            ctx.explore_partial(
                                                task.e as usize,
                                                task.w,
                                                &mut scratch,
                                                &pool,
                                            );
                                        }
                                    } else {
                                        break;
                                    }
                                }
                                scratch.flush_to(&ctx);
                            });
                        }
                    });
                    (0u64, shard_len, l1_hash, shard_len, total_items)
                }
            }
            Err(()) => (0u64, 0, 0u128, 0, 0),
        }
    };

    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let timed_out = ctx.stop.load(Ordering::Relaxed);
    let survivor_samples: Vec<(usize, SmallVec)> = {
        let sv = ctx.survivors.lock().unwrap();
        sv.iter().take(12).copied().collect()
    };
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

    let (e1_sub_items, e1_total_items, e1_hash) = *ctx.e1_sub_stats.lock().unwrap();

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
        e1_sub_items,
        e1_total_items,
        e1_hash,
        verdict,
        wall_ms,
        nodes: ctx.nodes_visited.load(Ordering::Relaxed),
        level_orbits,
        closed_div: ctx.closed_div.load(Ordering::Relaxed),
        closed_wshift: ctx.closed_wshift.load(Ordering::Relaxed),
        closed_tight,
        tight_hits,
        survivors,
        survivor_samples,
    }
}

#[cfg(test)]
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
    solve_tree_pure_full_ex(
        n,
        q,
        threads,
        timeout_ms,
        max_e_opt,
        q0_opt,
        shard,
        true,
        SplitLevel::Auto,
    )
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

/// Standalone Toner Prop C.2 tight-orbit dyadic-lift verifier (`--c2-only`):
/// Lifts `canon([1..n] mod q)` dyadically up to `2^e * q >= q0` using `divLeaf`, `wshift`,
/// and `tightLeaf`, reporting exact nodes, level orbit counts, and wall time.
fn solve_c2_only(
    n: usize,
    q: u32,
    timeout_ms: u64,
    max_e_opt: Option<usize>,
    q0_opt: Option<u32>,
) -> SolveReport {
    let t0 = Instant::now();
    let q0 = q0_opt.unwrap_or_else(|| default_q0_for_prime(n as u32, q));
    let mut e_tight = 0usize;
    while ((q as u64) << e_tight) < (q0 as u64) && e_tight < 10 {
        e_tight += 1;
    }
    let max_e = max_e_opt.unwrap_or((e_tight + 3).min(8));
    let inv_tbl = InvTables::new(q, max_e);
    let wshift = WShiftTable::new(n as u32);
    let require_coprime = is_prime((n + 1) as u32);
    let mut lift_masks = Vec::with_capacity(max_e + 1);
    let mut tight_keys = Vec::with_capacity(max_e + 1);
    let mut tight_hists = Vec::with_capacity(max_e + 1);
    for e in 0..=max_e {
        let m = q.checked_shl(e as u32).unwrap_or(u32::MAX);
        if m != u32::MAX {
            lift_masks.push(LiftLevelMasks::new(n, m));
        } else {
            lift_masks.push(None);
        }
        let std_ok = m != u32::MAX && m >= q0 && (!require_coprime || gcd(m, (n + 1) as u32) == 1);
        let u19_ok = n == 19 && m != u32::MAX && (m >= 2081 || m == 743);
        if std_ok || u19_ok {
            let keys = tight_canon_keys(n, q, e, &inv_tbl, std_ok, u19_ok);
            let hists: Vec<[u8; 9]> = keys.iter().map(|k| two_adic_hist(k.as_slice(), e)).collect();
            tight_keys.push(keys);
            tight_hists.push(hists);
        } else {
            tight_keys.push(Vec::new());
            tight_hists.push(Vec::new());
        }
    }

    let mut base = [0u32; MAX_N];
    for i in 0..n {
        base[i] = (i + 1) as u32;
    }
    let root = canon_vec_fast(&base[..n], q, 0, &inv_tbl);
    let l1_hash = l1_tuple_hash128(q, root.as_slice());

    let max_m = (q as usize) << max_e;
    let mut scratch = LiftScratch::new(max_m, max_e);
    let deadline = Instant::now() + Duration::from_millis(timeout_ms);
    let mut level_orbits = vec![0u64; max_e + 1];
    let mut level_seen: Vec<HashSet<SmallVec>> = (0..=max_e).map(|_| HashSet::new()).collect();
    let mut nodes: u64 = 0;
    let mut closed_div: u64 = 0;
    let mut closed_wshift: u64 = 0;
    let mut closed_tight: u64 = 0;
    let mut tight_hits: Vec<(usize, SmallVec)> = Vec::new();
    let mut survivors: usize = 0;
    let mut timed_out = false;

    #[allow(clippy::too_many_arguments)]
    fn c2_walk(
        n: usize,
        q: u32,
        e: usize,
        max_e: usize,
        w: SmallVec,
        inv_tbl: &InvTables,
        wshift: &WShiftTable,
        lift_masks: &[Option<LiftLevelMasks>],
        tight_keys: &[Vec<SmallVec>],
        tight_hists: &[Vec<[u8; 9]>],
        scratch: &mut LiftScratch,
        deadline: Instant,
        level_orbits: &mut [u64],
        level_seen: &mut [HashSet<SmallVec>],
        nodes: &mut u64,
        closed_div: &mut u64,
        closed_wshift: &mut u64,
        closed_tight: &mut u64,
        tight_hits: &mut Vec<(usize, SmallVec)>,
        survivors: &mut usize,
        timed_out: &mut bool,
    ) {
        if *timed_out {
            return;
        }
        *nodes += 1;
        if (*nodes & 1023) == 0 && Instant::now() >= deadline {
            *timed_out = true;
            return;
        }
        if e >= 1 && e <= 4 {
            let cw = canon_vec_fast(w.as_slice(), q, e, inv_tbl);
            if !level_seen[e].insert(cw) {
                return;
            }
        }
        level_orbits[e] += 1;

        if e >= 1 && is_all_even(w.as_slice()) {
            *closed_div += 1;
            return;
        }
        if e >= 1 && wshift.closes(n, e, w.as_slice(), 0) {
            *closed_wshift += 1;
            return;
        }
        if !tight_keys[e].is_empty() {
            let h = two_adic_hist(w.as_slice(), e);
            if tight_hists[e].contains(&h) {
                let cw = canon_vec_fast(w.as_slice(), q, e, inv_tbl);
                if tight_keys[e].contains(&cw) {
                    *closed_tight += 1;
                    if !tight_hits.contains(&(e, cw)) {
                        tight_hits.push((e, cw));
                    }
                    return;
                }
            }
        }
        if e >= max_e {
            *survivors += 1;
            return;
        }

        let mut children = std::mem::take(&mut scratch.level_children[e]);
        lift_full_mod_2m(
            n,
            q,
            e,
            w.as_slice(),
            false,
            inv_tbl,
            lift_masks[e].as_ref(),
            scratch,
            &mut children,
        );
        for &ch in &children {
            c2_walk(
                n,
                q,
                e + 1,
                max_e,
                ch,
                inv_tbl,
                wshift,
                lift_masks,
                tight_keys,
                tight_hists,
                scratch,
                deadline,
                level_orbits,
                level_seen,
                nodes,
                closed_div,
                closed_wshift,
                closed_tight,
                tight_hits,
                survivors,
                timed_out,
            );
            if *timed_out {
                break;
            }
        }
        scratch.level_children[e] = children;
    }

    c2_walk(
        n,
        q,
        0,
        max_e,
        root,
        &inv_tbl,
        &wshift,
        &lift_masks,
        &tight_keys,
        &tight_hists,
        &mut scratch,
        deadline,
        &mut level_orbits,
        &mut level_seen,
        &mut nodes,
        &mut closed_div,
        &mut closed_wshift,
        &mut closed_tight,
        &mut tight_hits,
        &mut survivors,
        &mut timed_out,
    );

    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let verdict = if timed_out {
        "TIMEOUT"
    } else if survivors > 0 {
        "SURVIVOR"
    } else if closed_tight > 0 {
        "TIGHT"
    } else {
        "EMPTY"
    };

    SolveReport {
        n,
        q,
        q0,
        max_e,
        band1: false,
        horn_words: 0,
        l1_roots: 1,
        l1_hash,
        work_items: 1,
        total_work_items: 1,
        e1_sub_items: 0,
        e1_total_items: 0,
        e1_hash: 0,
        verdict,
        wall_ms,
        nodes,
        level_orbits,
        closed_div,
        closed_wshift,
        closed_tight,
        tight_hits,
        survivors,
        survivor_samples: Vec::new(),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!(
            "Usage: {} <n> <p> [--threads T] [--timeout-ms MS] [--max-e E] [--q0 Q0] [--shard i/N] [--e1-shard j/M] [--split-level 1|2|auto] [--c2-only] [--no-wgain] [--trace]",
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
    let mut e1_shard: (usize, usize) = std::env::var("LR_E1_SHARD")
        .ok()
        .map(|s| parse_shard_spec(&s))
        .unwrap_or((0, 1));
    let mut split_level: SplitLevel = std::env::var("LR_SPLIT_LEVEL")
        .ok()
        .map(|s| parse_split_level(&s))
        .unwrap_or(SplitLevel::Auto);
    let mut use_wgain = true;
    let mut c2_only = false;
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
            "--e1-shard" => {
                i += 1;
                e1_shard = parse_shard_spec(&args[i]);
            }
            "--split-level" => {
                i += 1;
                split_level = parse_split_level(&args[i]);
            }
            "--c2-only" => {
                c2_only = true;
            }
            "--no-wgain" => {
                use_wgain = false;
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

    let rep = if c2_only {
        solve_c2_only(n, q, timeout_ms, max_e, q0)
    } else {
        let eff_split = if e1_shard.1 > 1 {
            SplitLevel::Level1
        } else {
            split_level
        };
        solve_tree_pure_full_ex_sub(
            n,
            q,
            threads,
            timeout_ms,
            max_e,
            q0,
            shard,
            e1_shard,
            use_wgain,
            eff_split,
        )
    };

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
        if e1_shard.1 > 1 {
            eprintln!(
                "  e1_shard={}/{}: kept={} of {} total_e1_orbits e1_hash={:032x}",
                e1_shard.0, e1_shard.1, rep.e1_sub_items, rep.e1_total_items, rep.e1_hash
            );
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
        for (e, v) in &rep.survivor_samples {
            eprintln!(
                "  survivor at 2^{}*{} = {} (len={}): {:?}",
                e,
                rep.q,
                rep.q << e,
                v.len,
                v.as_slice()
            );
        }
    }

    if e1_shard.1 > 1 {
        println!(
            "{{\"verdict\":\"{}\",\"q0\":{},\"max_e\":{},\"wall_ms\":{:.2},\"nodes\":{},\"l1_covers\":{},\"l1_hash\":\"{:032x}\",\"work_items\":{},\"total_work_items\":{},\"e1_sub_items\":{},\"e1_total_items\":{},\"e1_hash\":\"{:032x}\",\"horn_words\":{},\"survivors\":{},\"closed_tight\":{},\"closed_wshift\":{},\"closed_div\":{}}}",
            rep.verdict,
            rep.q0,
            rep.max_e,
            rep.wall_ms,
            rep.nodes,
            rep.l1_roots,
            rep.l1_hash,
            rep.work_items,
            rep.total_work_items,
            rep.e1_sub_items,
            rep.e1_total_items,
            rep.e1_hash,
            rep.horn_words,
            rep.survivors,
            rep.closed_tight,
            rep.closed_wshift,
            rep.closed_div
        );
    } else {
        println!(
            "{{\"verdict\":\"{}\",\"q0\":{},\"max_e\":{},\"wall_ms\":{:.2},\"nodes\":{},\"l1_covers\":{},\"l1_hash\":\"{:032x}\",\"work_items\":{},\"total_work_items\":{},\"horn_words\":{},\"survivors\":{},\"closed_tight\":{},\"closed_wshift\":{},\"closed_div\":{}}}",
            rep.verdict,
            rep.q0,
            rep.max_e,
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
        let horn = band1_dyadic_horn(18, 37, &inv_tbl, 1);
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
        assert_eq!(rep.tight_hits[0].1.as_slice(), &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]);
        assert_eq!(rep.l1_hash, 0x3fea_4b36_6157_4d39_70d0_0a15_b1a2_a761u128);
    }

    #[test]
    fn test_band2_o4_o5_wgain_exact_l1_hash() {
        // Verify O4/O5 + (B)/(E) wgain cover enumeration matches exact baseline l1_covers & l1_hash,
        // and verify by brute-force over all u in (Z/53Z)^x that all 60 covers are pairwise
        // G_53-inequivalent canonical orbits.
        let inv_tbl = InvTables::new(53, 1);
        let stop = AtomicBool::new(false);
        let deadline = Instant::now() + Duration::from_secs(10);
        let covers = enumerate_minimal_covers(18, 53, &inv_tbl, true, &stop, deadline).unwrap();
        let covers_ref =
            enumerate_minimal_covers(18, 53, &inv_tbl, false, &stop, deadline).unwrap();
        assert_eq!(covers, covers_ref);
        assert_eq!(covers.len(), 60);
        let mut h = 0u128;
        let mut seen_orbit: HashSet<SmallVec> = HashSet::new();
        for c in &covers {
            h = h.wrapping_add(l1_tuple_hash128(53, c.as_slice()));
            // Brute-force canonical rep over all u in 1..53
            let mut best = [u32::MAX; MAX_N];
            let len = c.len as usize;
            let mut buf = [0u32; MAX_N];
            for u in 1..53u32 {
                for (i, &x) in c.as_slice().iter().enumerate() {
                    buf[i] = fold_mod((u as u64) * (x as u64), 53);
                }
                sort_small_u32(&mut buf[..len]);
                if buf[..len] < best[..len] {
                    best[..len].copy_from_slice(&buf[..len]);
                }
            }
            let brute = SmallVec::from_slice(&best[..len]);
            assert_eq!(*c, brute, "canon_vec_fast mismatch vs brute-force G_53");
            assert!(
                seen_orbit.insert(brute),
                "duplicate G_53 orbit found among 60 covers"
            );
        }
        assert_eq!(h, 0x832a_627d_f1dd_90e6_ea0f_3aef_a1ab_dddau128);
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
        let r15 = solve_tree_pure(14, 29, 4, 5000, Some(6), Some(default_q0_for_prime(14, 29)));
        assert_eq!(r15.verdict, "TIGHT");
        assert_eq!(r15.survivors, 0);
        let r16 = solve_tree_pure(15, 31, 4, 5000, Some(6), Some(default_q0_for_prime(15, 31)));
        assert_eq!(r16.verdict, "TIGHT");
        assert_eq!(r16.survivors, 0);
    }

    #[test]
    fn test_k19_k20_k21_q0_and_concrete_q_table() {
        // k = 19 (n = 18): exact minimal Q0 = 325 (CompositeTightQ0.hypTightH_18_ge325)
        assert_eq!(default_q0(18), 325);
        assert_eq!(default_q0_for_prime(18, 41), 325);
        assert_eq!(default_q0_for_prime(18, 331), 325);

        // k = 21 (n = 20): exact minimal Q0 = 2311 (CompositeTightQ0.hypTightH_20_of_d7_ge2311)
        assert_eq!(default_q0(20), 2311);
        assert_eq!(default_q0_for_prime(20, 41), 2311);

        // k = 20 (n = 19): asymptotic 1901, concrete-Q per-prime table for all primes p >= 23
        assert_eq!(default_q0(19), 1901);
        assert_eq!(default_q0_for_prime(19, 127), 254); // 2 * 127 (7.48x drop)
        assert_eq!(default_q0_for_prime(19, 257), 257); // L = 1
        assert_eq!(default_q0_for_prime(19, 331), 662); // 2 * 331
        assert_eq!(default_q0_for_prime(19, 337), 337); // L = 1
        assert_eq!(default_q0_for_prime(19, 743), 743); // L = 1
        assert_eq!(default_q0_for_prime(19, 23), 736);  // 32 * 23 (pure dyadic)
        assert_eq!(default_q0_for_prime(19, 29), 464);  // 16 * 29 (pure dyadic)
        assert_eq!(default_q0_for_prime(19, 31), 248);  // 8 * 31 (pure dyadic)
        assert_eq!(default_q0_for_prime(19, 41), 656);  // 16 * 41 (pure dyadic)
        assert_eq!(default_q0_for_prime(19, 43), 688);  // 16 * 43 (pure dyadic)

        // Verify every single prime in [23, 743] gets a concrete Q = 2^e * p strictly below 1901
        let mut count = 0usize;
        for p in 23u32..=743 {
            if is_prime(p) {
                let q0 = default_q0_for_prime(19, p);
                assert!(q0 < 1901, "p={p} got q0={q0} >= 1901");
                assert_eq!(q0 % p, 0, "p={p} q0={q0} not multiple of p");
                let l = q0 / p;
                assert!(l.is_power_of_two(), "p={p} L={l} not power of two");
                count += 1;
            }
        }
        assert_eq!(count, 124);
    }

    #[test]
    fn test_k20_concrete_q_l1_hash_parity() {
        // 1. Verify concrete-Q tight_keys + C.2 instant closure at e = 0 for k = 20, p = 127 (Q = 254)
        //    and confirm u19Base is NOT prematurely activated at m = 254 (< 2081, != 743).
        let ctx127 = TreeContext::new(19, 127, k20_concrete_q0(127), 4, 5_000, false);
        assert_eq!(ctx127.tight_keys[1].len(), 1); // only std [1..19] at 2*127 = 254, not u19Base
        assert_eq!(ctx127.tight_keys[0].len(), 1); // C.2 tight cert closes [1..19] mod 127 at e = 0

        // 2. Verify L = 1 closure at e = 0 for k = 20, p = 257 and p = 743 (where u19Base also closes)
        let ctx257 = TreeContext::new(19, 257, k20_concrete_q0(257), 2, 5_000, false);
        assert_eq!(ctx257.tight_keys[0].len(), 1); // std only at 257
        let ctx743 = TreeContext::new(19, 743, k20_concrete_q0(743), 1, 5_000, false);
        assert_eq!(ctx743.tight_keys[0].len(), 2); // std + u19Base (hypTightH_u19_743)

        // 3. Verify exact l1_hash & work_items parity on Band-1 k = 20, p = 37 (Q = 296 vs old Q0 = 1901)
        let r_new = solve_tree_pure_full(19, 37, 4, 15_000, None, None, (0, 256));
        assert_eq!(r_new.q0, 296);
        assert_eq!(r_new.verdict, "EMPTY");
        assert_eq!(r_new.survivors, 0);
        assert_eq!(r_new.l1_hash, 0xac35_b3c1_024e_a91e_d396_c095_4a29_dc60u128);

        let r_old = solve_tree_pure_full(19, 37, 4, 15_000, None, Some(1901), (0, 256));
        assert_eq!(r_old.q0, 1901);
        assert_eq!(r_old.verdict, r_new.verdict);
        assert_eq!(r_old.l1_hash, r_new.l1_hash);
        assert_eq!(r_old.l1_roots, r_new.l1_roots);
    }

    #[test]
    fn test_k12_to_k17_concrete_q_schedules_and_parity() {
        // Prime k = 13 (n = 12) & k = 17 (n = 16): exact K^2 thresholds from ConcreteQCertsK17
        assert_eq!(default_q0(12), 144);
        assert_eq!(default_q0_for_prime(12, 17), 144);
        assert_eq!(default_q0(16), 256);
        assert_eq!(default_q0_for_prime(16, 19), 256);

        // Composite k = 12, 14, 15, 16: every prime in range gets pure-dyadic Q < old asymptotic Q0
        let specs: &[(u32, u32, u32, u32, u32, usize)] = &[
            (11, 13, 503, 505, 167, 91),
            (13, 17, 769, 771, 307, 130),
            (14, 17, 887, 901, 239, 148),
            (15, 17, 877, 881, 239, 145),
        ];
        for &(n, lo, hi, old_q0, l1_from, want_cnt) in specs {
            assert_eq!(default_q0(n), old_q0);
            assert_eq!(default_q0_for_prime(n, lo - 2), old_q0);
            let mut cnt = 0usize;
            for p in lo..=hi {
                if is_prime(p) {
                    let q0 = default_q0_for_prime(n, p);
                    assert!(q0 < old_q0, "n={n} p={p} q0={q0} >= old_q0={old_q0}");
                    assert_eq!(q0 % p, 0, "n={n} p={p} q0={q0} not multiple of p");
                    let l = q0 / p;
                    assert!(l.is_power_of_two(), "n={n} p={p} L={l} not power of two");
                    if p >= l1_from {
                        assert_eq!(l, 1, "n={n} p={p} >= {l1_from} must close at L=1");
                    }
                    cnt += 1;
                }
            }
            assert_eq!(cnt, want_cnt, "prime count mismatch n={n}");
        }

        // Exact l1_hash & verdict parity between concrete-Q and old asymptotic Q0 on k=12, k=15, k=16
        for &(n, q, old_q0, want_q0) in &[
            (11usize, 17u32, 505u32, 136u32), // k=12: 8*17 = 136 vs 505
            (14usize, 29u32, 901u32, 232u32), // k=15: 8*29 = 232 vs 901
            (15usize, 31u32, 881u32, 248u32), // k=16: 8*31 = 248 vs 881
        ] {
            let r_new = solve_tree_pure_full(n, q, 4, 10_000, Some(6), None, (0, 1));
            let r_old = solve_tree_pure_full(n, q, 4, 10_000, Some(6), Some(old_q0), (0, 1));
            assert_eq!(r_new.q0, want_q0, "n={n} q={q} q0 mismatch");
            assert_eq!(r_new.verdict, "TIGHT");
            assert_eq!(r_new.survivors, 0);
            assert!(
                r_old.verdict == "TIGHT" || r_old.verdict == "EMPTY",
                "n={n} q={q} unexpected old verdict {}",
                r_old.verdict
            );
            assert_eq!(r_old.survivors, 0);
            assert_eq!(r_new.l1_hash, r_old.l1_hash);
            assert_eq!(r_new.l1_roots, r_old.l1_roots);
        }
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

    #[test]
    fn test_band2_split_level_parity_and_no_wgain() {
        // Verify exact verdict/tightness parity between split-level 1, split-level 2 (auto),
        // and 1T --no-wgain, plus exact additive l1_hash across 4 shards on Band-2 primes.
        for &(n, q, max_e) in &[(6usize, 17u32, 6usize), (6, 23, 6), (6, 29, 6), (14, 59, 7)] {
            let q0 = Some(default_q0_for_prime(n as u32, q));
            let r_l1 = solve_tree_pure_full_ex(n, q, 4, 15_000, Some(max_e), q0, (0, 1), true, SplitLevel::Level1);
            let r_l2 = solve_tree_pure_full_ex(n, q, 4, 15_000, Some(max_e), q0, (0, 1), true, SplitLevel::Level2);
            let r_nw = solve_tree_pure_full_ex(n, q, 1, 15_000, Some(max_e), q0, (0, 1), false, SplitLevel::Level2);

            assert!(r_l1.verdict == "EMPTY" || r_l1.verdict == "TIGHT");
            assert_eq!(r_l1.verdict, r_l2.verdict, "n={n} q={q} split-level verdict mismatch");
            assert_eq!(r_l1.closed_tight, r_l2.closed_tight);
            assert_eq!(r_l1.survivors, 0);
            assert_eq!(r_l2.survivors, 0);
            assert_eq!(r_l2.verdict, r_nw.verdict);
            assert_eq!(r_l2.total_work_items, r_nw.total_work_items);
            assert_eq!(r_l2.l1_hash, r_nw.l1_hash);

            let mut sum_items = 0usize;
            let mut sum_hash = 0u128;
            let mut any_tight = false;
            for si in 0..4 {
                let sh = solve_tree_pure_full_ex(n, q, 2, 15_000, Some(max_e), q0, (si, 4), true, SplitLevel::Level2);
                assert_eq!(sh.total_work_items, r_l2.total_work_items);
                assert_eq!(sh.survivors, 0);
                if sh.verdict == "TIGHT" {
                    any_tight = true;
                }
                sum_items += sh.work_items;
                sum_hash = sum_hash.wrapping_add(sh.l1_hash);
            }
            assert_eq!(sum_items, r_l2.total_work_items);
            assert_eq!(sum_hash, r_l2.l1_hash);
            assert_eq!(any_tight, r_l2.verdict == "TIGHT");
        }
    }

    #[test]
    fn test_coupled_wshift_soundness_and_partial_closure() {
        // 1. Exhaustive brute-force equivalence check against all valuation tuples (b_1..b_{d_rem})
        //    in {0..=e}^{d_rem} across multiple (n, e, d_rem) and valuation profiles.
        fn brute_coupled_closes(ws: &WShiftTable, n: usize, e: usize, w: &[u32], d_rem: usize) -> bool {
            if e == 0 {
                return false;
            }
            let min_odd = if n >= 3 { 2 } else { 1 };
            let k_odd = w.iter().filter(|&&x| (x & 1) == 1).count();
            let mut base_bad = [0u32; 11];
            for a in 1..=e {
                for &x in w {
                    let tz = (x.trailing_zeros() as usize).min(a);
                    if tz < a {
                        base_bad[a] += ws.cost[a][tz];
                    }
                }
            }
            let mut cur = [0usize; 4];
            fn rec(
                ws: &WShiftTable,
                e: usize,
                min_odd: usize,
                k_odd: usize,
                base_bad: &[u32; 11],
                d_rem: usize,
                idx: usize,
                cur: &mut [usize; 4],
            ) -> bool {
                if idx == d_rem {
                    let add_odd = cur[..d_rem].iter().filter(|&&b| b == 0).count();
                    if k_odd + add_odd < min_odd {
                        return false;
                    }
                    for a in 1..=e {
                        let mut tot = base_bad[a];
                        for &b in &cur[..d_rem] {
                            if b < a {
                                tot += ws.cost[a][b];
                            }
                        }
                        if tot < (1u32 << a) {
                            return false;
                        }
                    }
                    return true;
                }
                for b in 0..=e {
                    cur[idx] = b;
                    if rec(ws, e, min_odd, k_odd, base_bad, d_rem, idx + 1, cur) {
                        return true;
                    }
                }
                false
            }
            !rec(ws, e, min_odd, k_odd, &base_bad, d_rem, 0, &mut cur)
        }

        let profiles: &[&[u32]] = &[
            &[1, 3, 64, 128],
            &[1, 2, 4, 32],
            &[1, 15, 32, 64, 96],
            &[2, 4, 8, 16],
            &[1, 3, 5, 8, 16, 32],
            &[1, 3, 4, 32, 64],
            &[1, 2, 16, 32],
        ];
        for &n in &[2usize, 6, 14, 17, 18] {
            let ws = WShiftTable::new(n as u32);
            for e in 1..=5 {
                for d_rem in 0..=3 {
                    for &w in profiles {
                        assert_eq!(
                            ws.closes(n, e, w, d_rem),
                            brute_coupled_closes(&ws, n, e, w, d_rem),
                            "coupled WShift mismatch for n={n} e={e} d_rem={d_rem} w={w:?}"
                        );
                    }
                }
            }
        }

        // 2. Partial d_rem = 2 tuples from k=18 p=53 (len=15, n=17) and k=19 p=53 (len=16, n=18)
        //    must close at e = 4 (while surviving e <= 3).
        let ws17 = WShiftTable::new(17);
        let k18_p53_e6_partial = [
            1u32, 15, 64, 256, 384, 448, 576, 640, 704, 832, 960, 1024, 1088, 1536, 1600,
        ];
        assert!(!ws17.closes(17, 3, &k18_p53_e6_partial, 2));
        assert!(ws17.closes(17, 4, &k18_p53_e6_partial, 2));
        assert!(ws17.closes(17, 6, &k18_p53_e6_partial, 2));

        let ws18 = WShiftTable::new(18);
        let k19_p53_fam_a = [
            1u32, 93, 128, 192, 256, 320, 448, 576, 704, 768, 896, 960, 1024, 1088, 1280, 1664,
        ];
        let k19_p53_fam_b = [
            1u32, 32, 93, 192, 704, 736, 768, 800, 1024, 1088, 1120, 1248, 1280, 1376, 1440, 1568,
        ];
        for fam in [&k19_p53_fam_a, &k19_p53_fam_b] {
            assert!(!ws18.closes(18, 3, fam, 2));
            assert!(ws18.closes(18, 4, fam, 2));
            assert!(ws18.closes(18, 6, fam, 2));
        }

        // 3. Partial d_rem = 3 tuple at k=19 (2 odds + 13 multiples of 32) closes at e = 5.
        let k19_drem3 = [1u32, 93, 32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352, 384, 416];
        assert!(!ws18.closes(18, 4, &k19_drem3, 3));
        assert!(ws18.closes(18, 5, &k19_drem3, 3));

        // 4. Genuine full-tuple (d_rem = 0) dyadic survivors on k=18 p=37/41 must NOT be closed.
        let k18_p37_full = [
            1u32, 3, 4, 13, 25, 28, 45, 59, 128, 320, 384, 512, 832, 896, 960, 1088, 1152,
        ];
        let k18_p41_full = [
            1u32, 28, 128, 211, 269, 298, 312, 320, 384, 496, 512, 576, 896, 960, 1088, 1216, 1280,
        ];
        assert!(!ws17.closes(17, 6, &k18_p37_full, 0));
        assert!(!ws17.closes(17, 6, &k18_p41_full, 0));
    }

    #[test]
    fn test_e1_subshard_partition_parity() {
        // Verify exact partition & additive 128-bit e1_hash across --e1-shard j/M on Band-2 primes.
        for &(n, q, max_e) in &[(6usize, 29u32, 6usize), (14, 59, 7)] {
            let q0 = Some(default_q0_for_prime(n as u32, q));
            let r_full = solve_tree_pure_full_ex(n, q, 4, 15_000, Some(max_e), q0, (0, 1), true, SplitLevel::Level1);
            assert!(r_full.verdict == "EMPTY" || r_full.verdict == "TIGHT");
            assert_eq!(r_full.survivors, 0);

            let mut sum_items_2 = 0usize;
            let mut sum_hash_2 = 0u128;
            let mut tot_2 = None;
            let mut any_tight_2 = false;
            for j in 0..2 {
                let r = solve_tree_pure_full_ex_sub(n, q, 2, 15_000, Some(max_e), q0, (0, 1), (j, 2), true, SplitLevel::Level1);
                assert!(r.verdict == "EMPTY" || r.verdict == "TIGHT");
                assert_eq!(r.survivors, 0);
                assert_eq!(r.l1_hash, r_full.l1_hash);
                if let Some(t) = tot_2 {
                    assert_eq!(r.e1_total_items, t);
                } else {
                    tot_2 = Some(r.e1_total_items);
                }
                sum_items_2 += r.e1_sub_items;
                sum_hash_2 = sum_hash_2.wrapping_add(r.e1_hash);
                if r.verdict == "TIGHT" {
                    any_tight_2 = true;
                }
            }
            assert_eq!(sum_items_2, tot_2.unwrap());
            assert!(sum_items_2 > 0);
            assert_eq!(any_tight_2, r_full.verdict == "TIGHT");

            let mut sum_items_4 = 0usize;
            let mut sum_hash_4 = 0u128;
            let mut any_tight_4 = false;
            for j in 0..4 {
                let r = solve_tree_pure_full_ex_sub(n, q, 2, 15_000, Some(max_e), q0, (0, 1), (j, 4), true, SplitLevel::Level1);
                assert!(r.verdict == "EMPTY" || r.verdict == "TIGHT");
                assert_eq!(r.survivors, 0);
                assert_eq!(r.e1_total_items, tot_2.unwrap());
                sum_items_4 += r.e1_sub_items;
                sum_hash_4 = sum_hash_4.wrapping_add(r.e1_hash);
                if r.verdict == "TIGHT" {
                    any_tight_4 = true;
                }
            }
            assert_eq!(sum_items_4, sum_items_2);
            assert_eq!(sum_hash_4, sum_hash_2);
            assert_eq!(any_tight_4, any_tight_2);
        }
    }
}
