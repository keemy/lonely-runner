//! Exact modular arithmetic, primality, few-exception bounds (Allikvere Lemma 4.6),
//! and precomputed `u64` good-time witness tables matching Lean's `CoverChecker` / `CompositeElim`.

use crate::bitset::BitSet;

pub const MAX_N: usize = 20;

#[inline(always)]
pub fn dist_mod(a: u64, q: u64) -> u64 {
    let r = a % q;
    r.min(q - r)
}

/// Exact match for `CoverChecker.coverGapHoldsNat`:
/// `(n + 1) * dist_mod(t * v, q) >= q`.
#[inline(always)]
pub fn gap_holds(n: u32, t: u32, q: u32, v: u32) -> bool {
    let tv = (t as u64) * (v as u64);
    let q64 = q as u64;
    ((n as u64) + 1) * dist_mod(tv, q64) >= q64
}

pub fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = b;
        b = a % b;
        a = t;
    }
    a
}

pub fn is_prime(d: u32) -> bool {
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

/// If `p = q^e` for a prime `q` and `e >= 1`, returns `Some((q, e))`; otherwise `None`.
pub fn prime_power_decomp(p: u32) -> Option<(u32, u32)> {
    if p < 2 {
        return None;
    }
    let pdivs = prime_divisors(p);
    if pdivs.len() != 1 {
        return None;
    }
    let q = pdivs[0];
    let mut tmp = p;
    let mut e = 0u32;
    while tmp % q == 0 {
        tmp /= q;
        e += 1;
    }
    if tmp == 1 && e >= 1 {
        Some((q, e))
    } else {
        None
    }
}

/// Returns `true` iff `p = q^e` for an odd prime `q` and `e >= 1`.
#[allow(dead_code)]
pub fn is_odd_prime_power(p: u32) -> bool {
    p >= 3 && (p & 1) == 1 && prime_power_decomp(p).is_some()
}

/// Returns `true` iff `p = q^e >= 3` for any prime `q` (odd or `q = 2`, `e >= 2`).
pub fn is_prime_power(p: u32) -> bool {
    p >= 3 && prime_power_decomp(p).is_some()
}

/// Modular inverse `a^{-1} mod m` via extended Euclidean algorithm.
/// Returns `Some(x)` with `1 <= x < m` if `gcd(a, m) == 1`, or `None` if `a` is not a unit mod `m`.
pub fn mod_inv(a: u32, m: u32) -> Option<u32> {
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

/// Distinct prime divisors of `x` in ascending order.
pub fn prime_divisors(mut x: u32) -> Vec<u32> {
    let mut out = Vec::new();
    let mut d = 2u32;
    while (d as u64) * (d as u64) <= x as u64 {
        if x % d == 0 {
            out.push(d);
            while x % d == 0 {
                x /= d;
            }
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if x > 1 {
        out.push(x);
    }
    out
}

/// Maximum exception count `e` satisfying Allikvere Lemma 4.6 (`CompositeElim.hasFewExceptionPrime`):
/// `1 <= e < n` and `e * ((2 * d - 1) / (n + 1) + 1) < d`.
/// Returns `0` if no such `e >= 1` exists.
pub fn few_except_max_e(n: u32, d: u32) -> u32 {
    if !is_prime(d) {
        return 0;
    }
    let factor = (2 * d - 1) / (n + 1) + 1;
    let max_strict = (d - 1) / factor;
    max_strict.min(n - 1)
}

/// Toner Lemma C.3 (weighted shift) for composite modulus `d >= 4`:
/// Let `E = {i : d ∤ u_i}` and `g_i = gcd(u_i, d)`. If at least one `u_i` is divisible by `d`
/// and `sum_{i in E} g_i * ceil(2*(d/g_i)/(n+1)) < d`, then `u` has a witness.
pub fn has_weighted_shift(n: u32, d: u32, u: &[u32]) -> bool {
    if d < 2 || n == 0 {
        return false;
    }
    let k = n + 1;
    let mut has_div = false;
    let mut bad = 0u32;
    for &v in u {
        if v % d == 0 {
            has_div = true;
        } else {
            let g = gcd(v, d);
            let dg = d / g;
            bad += g * ((2 * dg - 1) / k + 1);
            if bad >= d {
                return false;
            }
        }
    }
    has_div && bad < d
}

/// Canonical `fix0` prefix computation matching `Symmetry.exists_canonical_improper_primePow`:
/// Given lifting step factors `steps = [c_0, c_1, ...]`, finds the maximal leading prime-power
/// prefix `q^k` (for a single prime `q`, coprime to `p` and to the remaining product `ell_rem`).
/// Returns `(q, k, ell_fix, ell_rem, fix0_flags)` where `fix0_flags[i] = true` on that prefix.
pub fn compute_fix0_schedule(p: u32, steps: &[u32]) -> (u32, u32, u32, u32, Vec<bool>) {
    let mut fix_flags = vec![false; steps.len()];
    if steps.is_empty() {
        return (2, 0, 1, 1, fix_flags);
    }
    // `Symmetry.exists_canonical_improper_primePow` requires `Nat.Prime p` so every coordinate
    // is automatically coprime to `p`. For composite `p` (e.g. `2^e`, `5^3`), coordinates coprime
    // to `q` may all share a factor with `p`, so `fix0` is disabled for soundness.
    if !is_prime(p) {
        let ell_all: u32 = steps.iter().product();
        return (2, 0, 1, ell_all, fix_flags);
    }
    // Check if first step is a power of some prime q not dividing p
    let pdivs0 = prime_divisors(steps[0]);
    if pdivs0.len() != 1 || p % pdivs0[0] == 0 {
        let ell_rem: u32 = steps.iter().product();
        return (2, 0, 1, ell_rem, fix_flags);
    }
    let q = pdivs0[0];
    let mut prefix_len = 0usize;
    let mut ell_fix = 1u32;
    let mut k = 0u32;
    for &c in steps {
        let mut tmp = c;
        let mut e = 0u32;
        while tmp % q == 0 {
            tmp /= q;
            e += 1;
        }
        if tmp == 1 {
            prefix_len += 1;
            ell_fix *= c;
            k += e;
        } else {
            break;
        }
    }
    let ell_rem: u32 = steps[prefix_len..].iter().product();
    // Verify `Coprime ell_rem (q^k * p)` as required by `exists_canonical_extImproper_primePow`
    if gcd(ell_rem, q) != 1 || gcd(ell_rem, p) != 1 {
        let ell_all: u32 = steps.iter().product();
        return (2, 0, 1, ell_all, fix_flags);
    }
    for i in 0..prefix_len {
        fix_flags[i] = true;
    }
    (q, k, ell_fix, ell_rem, fix_flags)
}

/// Level-1 cover problem tables (exact match for `CoverChecker.maskTable` & `coverersTable`).
pub struct CoverTables {
    pub n: usize,
    pub p: u32,
    pub half: usize,
    pub nw: usize,
    pub full: BitSet,
    /// `masks[v]` for `1 <= v <= half`: bit `t` (`0 <= t < half`) set iff `(t + 1)` is bad for `v`.
    pub masks: Vec<BitSet>,
    /// `coverers[t]` for `0 <= t < half`: ascending list of `v in 1..=half` covering time `t`.
    pub coverers: Vec<Vec<u16>>,
    /// Bitset version of `coverers[t]` (bit `v` set iff `v` covers time `t`, for fast MRV popcount!).
    pub coverer_bits: Vec<BitSet>,
    pub cov_nw: usize,
    /// `disjoint_times[t]`: bit `s` (`0 <= s < half`) set iff `s != t` and
    /// `coverer_bits[t] ∩ coverer_bits[s] = ∅` (static Cayley disjointness graph).
    pub disjoint_times: Vec<BitSet>,
    /// True iff `disjoint_times[t]` is non-empty for some `t`.
    pub has_disjoint_pairs: bool,
    /// Number of 4-bit time nibbles `ceil(half / 4)` for NEON `pattab` weighted-gain evaluation.
    pub n_nibs: usize,
    /// Speed count `half + 1` rounded up to a multiple of 16 for SIMD-aligned `mask_nibs`.
    pub n_v_pad: usize,
    /// Transposed 4-bit nibble masks: `mask_nibs[nib * n_v_pad + v]` holds the 4-bit pattern of
    /// times `(4*nib)..(4*nib+4)` covered by speed `v` (`0` for `v == 0` or `v > half`).
    pub mask_nibs: Vec<u8>,
    /// Maximum number of bad times covered by any single speed `v in 1..=half` (for `u16` overflow guard).
    pub max_mask_pop: usize,
}

impl CoverTables {
    pub fn new(n: usize, p: u32) -> Self {
        // Any modulus p >= 3 (odd or even, including prime powers 2^e and odd q^e) is allowed
        // (PrimePowerGate: any modulus m > 0 works).
        // Under v <-> p - v, nonzero residues mod p fold into 1..=half with half = p / 2
        // (for odd p: (p - 1) / 2; for even p: p / 2, including the self-conjugate midpoint t = v = p / 2).
        assert!(p >= 3, "p must be >= 3, got {p}");
        let half = (p / 2) as usize;
        assert!(
            half <= 639,
            "p too large for 640-bit BitSet (max half = 639, i.e. p <= 1279), got {p}"
        );
        let nw = (half + 63) / 64;
        let cov_nw = (half + 1 + 63) / 64;
        let full = BitSet::full(half);
        let mut masks = vec![BitSet::ZERO; half + 1];
        let mut coverers = vec![Vec::new(); half];
        let mut coverer_bits = vec![BitSet::ZERO; half];
        let mut max_mask_pop = 0usize;
        for v in 1..=half {
            let mut pop = 0usize;
            for t in 0..half {
                // `isBadTime n p (t + 1) v` == `!gap_holds(n, t + 1, p, v)`
                if !gap_holds(n as u32, (t + 1) as u32, p, v as u32) {
                    masks[v].set(t);
                    coverers[t].push(v as u16);
                    coverer_bits[t].set(v);
                    pop += 1;
                }
            }
            if pop > max_mask_pop {
                max_mask_pop = pop;
            }
        }
        let n_nibs = (half + 3) / 4;
        let n_v_pad = ((half + 1) + 15) & !15;
        let mut mask_nibs = vec![0u8; n_nibs * n_v_pad];
        for v in 1..=half {
            for nb in 0..n_nibs {
                mask_nibs[nb * n_v_pad + v] =
                    ((masks[v].w[nb >> 4] >> ((nb & 15) << 2)) & 0xF) as u8;
            }
        }
        let mut disjoint_times = vec![BitSet::ZERO; half];
        let mut has_disjoint_pairs = false;
        for t in 0..half {
            for s in (t + 1)..half {
                let mut overlap = 0u64;
                for w in 0..cov_nw {
                    overlap |= coverer_bits[t].w[w] & coverer_bits[s].w[w];
                }
                if overlap == 0 {
                    disjoint_times[t].set(s);
                    disjoint_times[s].set(t);
                    has_disjoint_pairs = true;
                }
            }
        }
        Self {
            n,
            p,
            half,
            nw,
            full,
            masks,
            coverers,
            coverer_bits,
            cov_nw,
            disjoint_times,
            has_disjoint_pairs,
            n_nibs,
            n_v_pad,
            mask_nibs,
            max_mask_pop,
        }
    }
}

/// Precomputed bitmask witness & prime-divisor tables for a single lifting level `ell` (`q = ell * p`).
#[allow(dead_code)]
pub struct LevelTables {
    pub n: usize,
    pub ell: u32,
    pub p: u32,
    pub q: u32,
    /// Ordered witness times `t in 1..=(q / 2)` partitioned into 64-bit chunks.
    /// Chunk 0 holds the highest-hit-rate witness times (all multiples `k * p`, then small `t` coprime to `p`).
    pub witness_times: Vec<u32>,
    pub n_chunks: usize,
    /// Flat `[r * n_chunks + c]`: 64-bit mask where bit `b` is 1 iff `gap_holds(n, witness_times[64*c + b], q, r)`.
    pub good_masks: Vec<u64>,
    /// Fast first-chunk table (`good0[r] == good_masks[r * n_chunks]`) for L1-cache-hot inner loops.
    pub good0: Vec<u64>,
    /// Fast second-chunk table (`good1[r]`, 0 if `n_chunks < 2`).
    pub good1: Vec<u64>,
    /// Fast 4-chunk hot table (`[u64; 4]` per residue `r`) covering 256 witness times in 4 registers!
    pub good4: Vec<[u64; 4]>,
    /// Precomputed 256-bit evenly-spaced witness table (`k*p` + evenly spaced across `1..=half_q`)
    /// for zero-allocation bit-parallel `dom_dfs_prime_lift`.
    pub dom_good: Vec<[u64; 4]>,
    /// Prime divisors `d` of `ell * p` (Lean `isProper` / `isExtImproper` use primes of `ℓ·m`).
    pub ell_primes: Vec<u32>,
    /// For each `d` in `ell_primes`, max `e` for `fewExcept d` (Allikvere Lemma 4.6).
    pub ell_few_max: Vec<u32>,
    /// Composite divisors `d >= 4` of `ell` (and small composite divisors of `ell * p` when `p` is composite)
    /// for Toner Lemma C.3 weighted shift, enabled via `LR_WSHIFT=1`.
    pub wshift_d: Vec<u32>,
}

impl LevelTables {
    pub fn new(n: usize, ell: u32, p: u32) -> Self {
        let q = ell * p;
        let half_q = q / 2;
        let mut witness_times = Vec::with_capacity(half_q as usize);
        let mut seen = vec![false; (half_q + 1) as usize];

        // Priority 1: `t = k * p` (pure level-`ell` grid times; very high hit rate & cheap!)
        let mut k = 1u32;
        while k * p <= half_q {
            let t = k * p;
            witness_times.push(t);
            seen[t as usize] = true;
            k += 1;
        }
        // Priority 2a: fresh lifted times `gcd(t, ell) == 1` where `u_0 = 1` is GOOD
        // (`t >= ceil(q / (n + 1))`), so all 256 hot bits in `good4` stay live even for large `p`!
        for t in 1..=half_q {
            if !seen[t as usize] && gcd(t, ell) == 1 && gap_holds(n as u32, t, q, 1) {
                witness_times.push(t);
                seen[t as usize] = true;
            }
        }
        // Priority 2b: remaining times where `u_0 = 1` is GOOD
        for t in 1..=half_q {
            if !seen[t as usize] && gap_holds(n as u32, t, q, 1) {
                witness_times.push(t);
                seen[t as usize] = true;
            }
        }
        // Priority 3: all remaining times in `1..=half_q`
        for t in 1..=half_q {
            if !seen[t as usize] {
                witness_times.push(t);
                seen[t as usize] = true;
            }
        }

        let n_chunks = (witness_times.len() + 63) / 64;
        let q_us = q as usize;
        let mut good_masks = vec![0u64; q_us * n_chunks];
        let mut good0 = vec![0u64; q_us];
        let mut good1 = vec![0u64; q_us];
        let mut good4 = vec![[0u64; 4]; q_us];
        let mut dom_good = vec![[0u64; 4]; q_us];

        // Build up to 256 evenly-spaced witness times for bit-parallel `dom_dfs_prime_lift`:
        // all pure `k * p` grid times plus evenly spaced times across `1..=half_q`.
        let mut dom_ts: Vec<u32> = Vec::with_capacity(256);
        let max_kp = (ell / 2).min(256);
        for k_idx in 1..=max_kp {
            let t = k_idx * p;
            if t >= 1 && t <= half_q {
                dom_ts.push(t);
            }
        }
        let rem_slots = 256usize.saturating_sub(dom_ts.len());
        if rem_slots > 0 && half_q > 0 {
            let step = (half_q / (rem_slots as u32)).max(1);
            let mut t = 1u32;
            while t <= half_q && dom_ts.len() < 256 {
                if !t.is_multiple_of(p) || (t / p) > max_kp {
                    dom_ts.push(t);
                }
                t += step;
            }
        }

        for r in 0..q_us {
            let base = r * n_chunks;
            for (idx, &t) in witness_times.iter().enumerate() {
                if gap_holds(n as u32, t, q, r as u32) {
                    good_masks[base + (idx >> 6)] |= 1u64 << (idx & 63);
                }
            }
            for (idx, &t) in dom_ts.iter().enumerate() {
                if gap_holds(n as u32, t, q, r as u32) {
                    dom_good[r][idx >> 6] |= 1u64 << (idx & 63);
                }
            }
            if n_chunks >= 1 {
                good0[r] = good_masks[base];
                good4[r][0] = good_masks[base];
            }
            if n_chunks >= 2 {
                good1[r] = good_masks[base + 1];
                good4[r][1] = good_masks[base + 1];
            }
            if n_chunks >= 3 {
                good4[r][2] = good_masks[base + 2];
            }
            if n_chunks >= 4 {
                good4[r][3] = good_masks[base + 3];
            }
        }

        // Lean `hasFewExceptionPrime` / `isProper` use primes d | ell*p. For prime p the extra d = p never
        // fires (all coordinates are units mod p); for composite p = q^e the d = q rules are needed,
        // otherwise spurious survivors appear (round-6 audit, ideas/M_composite_moduli.md).
        let ell_primes = prime_divisors(ell * p);
        let ell_few_max = ell_primes
            .iter()
            .map(|&d| few_except_max_e(n as u32, d))
            .collect();

        let mut wshift_d = Vec::new();
        for d in 4..=ell {
            if ell % d == 0 && !is_prime(d) {
                wshift_d.push(d);
            }
        }
        if !is_prime(p) {
            let q_max = q.min(640);
            for d in 4..=q_max {
                if q % d == 0 && !is_prime(d) {
                    wshift_d.push(d);
                }
            }
        }
        wshift_d.sort_unstable();
        wshift_d.dedup();

        Self {
            n,
            ell,
            p,
            q,
            witness_times,
            n_chunks,
            good_masks,
            good0,
            good1,
            good4,
            dom_good,
            ell_primes,
            ell_few_max,
            wshift_d,
        }
    }

    /// Check GCD obstruction (`gcdFail skip d`), few-exception shift (`fewExcept d`),
    /// or weighted composite shift (`has_weighted_shift`).
    /// Returns:
    /// - `Some((false, skip, d))` for `gcdFail skip d` (valid for both `I` and `I_ext`)
    /// - `Some((true, 0, d))` for `fewExcept d` / `weightedShift d` (only returned when `use_ext` / `use_wshift` is true)
    /// - `None` otherwise.
    #[inline(always)]
    pub fn check_div_obstruction(
        &self,
        v: &[u32],
        use_ext: bool,
        use_wshift: bool,
    ) -> Option<(bool, usize, u32)> {
        for (pi, &d) in self.ell_primes.iter().enumerate() {
            let mut not_dvd = 0u32;
            let mut last_skip = 0usize;
            for (i, &vi) in v.iter().enumerate() {
                if vi % d != 0 {
                    not_dvd += 1;
                    last_skip = i;
                }
            }
            if not_dvd == 0 {
                return Some((false, 0, d));
            }
            if not_dvd == 1 {
                return Some((false, last_skip, d));
            }
            if use_ext && not_dvd <= self.ell_few_max[pi] {
                return Some((true, 0, d));
            }
        }
        if use_wshift && !self.wshift_d.is_empty() {
            let n = self.n as u32;
            for &d in &self.wshift_d {
                if has_weighted_shift(n, d, v) {
                    return Some((true, 0, d));
                }
            }
        }
        None
    }

    /// Scan remaining witness chunks (`start_chunk..n_chunks`) for a grid time witness `t`.
    #[inline(always)]
    pub fn find_witness_from_chunk(&self, v: &[u32], start_chunk: usize) -> Option<u32> {
        let nc = self.n_chunks;
        for c in start_chunk..nc {
            let mut m = u64::MAX;
            for &vi in v {
                m &= unsafe { *self.good_masks.get_unchecked((vi as usize) * nc + c) };
                if m == 0 {
                    break;
                }
            }
            if m != 0 {
                let bit = m.trailing_zeros() as usize;
                return Some(self.witness_times[(c << 6) + bit]);
            }
        }
        None
    }

    /// Full witness check across all chunks.
    #[inline(always)]
    pub fn find_witness(&self, v: &[u32]) -> Option<u32> {
        self.find_witness_from_chunk(v, 0)
    }
}
