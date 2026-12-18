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
use std::sync::{Mutex, OnceLock};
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

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = b;
        b = a % b;
        a = t;
    }
    a
}

fn is_squarefree(mut d: u32) -> bool {
    if d < 2 {
        return false;
    }
    let mut k = 2u32;
    while (k as u64) * (k as u64) <= d as u64 {
        if d % k == 0 {
            d /= k;
            if d % k == 0 {
                return false;
            }
        }
        k += if k == 2 { 1 } else { 2 };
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

/// Concrete-`Q` entry for `k = 20` (`n = 19`) from `LonelyRunner/Sieve/ConcreteQCertsK20.lean`
/// (`ideas/RESULTS_bt1_concrete_q0.md` §4): all 124 primes `p ∈ [23, 743]` close both `d = 4`
/// and `d = 5` at `Q = L * p` with `v_2(L) <= 3`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ConcreteQEntry {
    p: u32,
    l_mult: u32,
    v2_l: u32,
    q: u32,
}

/// Complete `k = 12` (`n = 11`, `N = 12 = 2^2 * 3`) pure-dyadic concrete-`Q` floor table
/// (`p ∈ [13, 163]`, 33 primes; every prime `p >= 167` closes at `L = 1, Q = p`,
/// matching `LonelyRunner/Sieve/ConcreteQCertsK12_16.lean` + `CompositeTightK12.lean`).
const K12_CONCRETE_Q_FLOOR: &[(u32, u32)] = &[
    (13, 16),
    (17, 8),
    (19, 8),
    (23, 8),
    (29, 8),
    (31, 4),
    (37, 4),
    (41, 4),
    (43, 4),
    (47, 4),
    (53, 4),
    (59, 4),
    (61, 2),
    (67, 2),
    (71, 4),
    (73, 4),
    (79, 4),
    (83, 2),
    (89, 2),
    (97, 2),
    (101, 2),
    (103, 2),
    (107, 2),
    (109, 2),
    (113, 2),
    (127, 2),
    (131, 2),
    (137, 1),
    (139, 1),
    (149, 1),
    (151, 1),
    (157, 1),
    (163, 2),
];

/// Looks up the verified `k = 12` (`n = 11`) pure-dyadic concrete-`Q` schedule entry
/// for any prime `p >= 13` (`L = 1` for all `p >= 167`).
fn k12_concrete_q_entry(p: u32) -> Option<ConcreteQEntry> {
    if !is_prime(p) || p < 13 {
        return None;
    }
    if p >= 167 {
        return Some(ConcreteQEntry {
            p,
            l_mult: 1,
            v2_l: 0,
            q: p,
        });
    }
    K12_CONCRETE_Q_FLOOR
        .binary_search_by_key(&p, |&(pp, _)| pp)
        .ok()
        .map(|idx| {
            let l_mult = K12_CONCRETE_Q_FLOOR[idx].1;
            ConcreteQEntry {
                p,
                l_mult,
                v2_l: l_mult.trailing_zeros(),
                q: l_mult * p,
            }
        })
}

/// Complete `k = 14` (`n = 13`, `N = 14 = 2 * 7`) pure-dyadic concrete-`Q` floor table
/// (`p ∈ [17, 293]`, 56 primes; every prime `p >= 307` closes at `L = 1, Q = p`,
/// matching `LonelyRunner/Sieve/ConcreteQCertsK12_16.lean` + `CompositeTightK14.lean`).
const K14_CONCRETE_Q_FLOOR: &[(u32, u32)] = &[
    (17, 16),
    (19, 16),
    (23, 16),
    (29, 8),
    (31, 16),
    (37, 16),
    (41, 8),
    (43, 8),
    (47, 4),
    (53, 8),
    (59, 8),
    (61, 4),
    (67, 4),
    (71, 8),
    (73, 4),
    (79, 4),
    (83, 4),
    (89, 4),
    (97, 2),
    (101, 4),
    (103, 4),
    (107, 2),
    (109, 4),
    (113, 4),
    (127, 2),
    (131, 2),
    (137, 2),
    (139, 2),
    (149, 2),
    (151, 4),
    (157, 2),
    (163, 1),
    (167, 2),
    (173, 2),
    (179, 2),
    (181, 1),
    (191, 1),
    (193, 1),
    (197, 2),
    (199, 2),
    (211, 2),
    (223, 1),
    (227, 2),
    (229, 1),
    (233, 2),
    (239, 2),
    (241, 1),
    (251, 1),
    (257, 1),
    (263, 1),
    (269, 1),
    (271, 1),
    (277, 1),
    (281, 2),
    (283, 1),
    (293, 2),
];

/// Looks up the verified `k = 14` (`n = 13`) pure-dyadic concrete-`Q` schedule entry
/// for any prime `p >= 17` (`L = 1` for all `p >= 307`).
fn k14_concrete_q_entry(p: u32) -> Option<ConcreteQEntry> {
    if !is_prime(p) || p < 17 {
        return None;
    }
    if p >= 307 {
        return Some(ConcreteQEntry {
            p,
            l_mult: 1,
            v2_l: 0,
            q: p,
        });
    }
    K14_CONCRETE_Q_FLOOR
        .binary_search_by_key(&p, |&(pp, _)| pp)
        .ok()
        .map(|idx| {
            let l_mult = K14_CONCRETE_Q_FLOOR[idx].1;
            ConcreteQEntry {
                p,
                l_mult,
                v2_l: l_mult.trailing_zeros(),
                q: l_mult * p,
            }
        })
}

/// Complete `k = 15` (`n = 14`, `N = 15 = 3 * 5`) pure-dyadic concrete-`Q` floor table
/// (`p ∈ [17, 233]`, 45 primes; every prime `p >= 239` closes at `L = 1, Q = p`,
/// matching `LonelyRunner/Sieve/ConcreteQCertsK12_16.lean` + `CompositeTightK15.lean`).
const K15_CONCRETE_Q_FLOOR: &[(u32, u32)] = &[
    (17, 16),
    (19, 16),
    (23, 8),
    (29, 8),
    (31, 8),
    (37, 4),
    (41, 8),
    (43, 4),
    (47, 4),
    (53, 4),
    (59, 4),
    (61, 4),
    (67, 4),
    (71, 4),
    (73, 4),
    (79, 4),
    (83, 4),
    (89, 2),
    (97, 2),
    (101, 2),
    (103, 2),
    (107, 2),
    (109, 2),
    (113, 1),
    (127, 1),
    (131, 1),
    (137, 2),
    (139, 2),
    (149, 1),
    (151, 2),
    (157, 1),
    (163, 1),
    (167, 2),
    (173, 1),
    (179, 1),
    (181, 2),
    (191, 1),
    (193, 1),
    (197, 1),
    (199, 1),
    (211, 1),
    (223, 1),
    (227, 2),
    (229, 1),
    (233, 2),
];

/// Looks up the verified `k = 15` (`n = 14`) pure-dyadic concrete-`Q` schedule entry
/// for any prime `p >= 17` (`L = 1` for all `p >= 239`).
fn k15_concrete_q_entry(p: u32) -> Option<ConcreteQEntry> {
    if !is_prime(p) || p < 17 {
        return None;
    }
    if p >= 239 {
        return Some(ConcreteQEntry {
            p,
            l_mult: 1,
            v2_l: 0,
            q: p,
        });
    }
    K15_CONCRETE_Q_FLOOR
        .binary_search_by_key(&p, |&(pp, _)| pp)
        .ok()
        .map(|idx| {
            let l_mult = K15_CONCRETE_Q_FLOOR[idx].1;
            ConcreteQEntry {
                p,
                l_mult,
                v2_l: l_mult.trailing_zeros(),
                q: l_mult * p,
            }
        })
}

/// Complete `k = 16` (`n = 15`, `N = 16 = 2^4`) pure-dyadic concrete-`Q` floor table
/// (`p ∈ [17, 233]`, 45 primes; every prime `p >= 239` closes at `L = 1, Q = p`,
/// matching `LonelyRunner/Sieve/ConcreteQCertsK12_16.lean` + `CompositeTightK16.lean`).
const K16_CONCRETE_Q_FLOOR: &[(u32, u32)] = &[
    (17, 8),
    (19, 8),
    (23, 8),
    (29, 8),
    (31, 8),
    (37, 4),
    (41, 4),
    (43, 4),
    (47, 4),
    (53, 4),
    (59, 2),
    (61, 2),
    (67, 4),
    (71, 2),
    (73, 2),
    (79, 2),
    (83, 2),
    (89, 2),
    (97, 2),
    (101, 2),
    (103, 2),
    (107, 2),
    (109, 2),
    (113, 2),
    (127, 2),
    (131, 2),
    (137, 2),
    (139, 2),
    (149, 2),
    (151, 1),
    (157, 1),
    (163, 2),
    (167, 1),
    (173, 2),
    (179, 2),
    (181, 1),
    (191, 2),
    (193, 2),
    (197, 1),
    (199, 1),
    (211, 1),
    (223, 1),
    (227, 2),
    (229, 1),
    (233, 2),
];

/// Looks up the verified `k = 16` (`n = 15`) pure-dyadic concrete-`Q` schedule entry
/// for any prime `p >= 17` (`L = 1` for all `p >= 239`).
fn k16_concrete_q_entry(p: u32) -> Option<ConcreteQEntry> {
    if !is_prime(p) || p < 17 {
        return None;
    }
    if p >= 239 {
        return Some(ConcreteQEntry {
            p,
            l_mult: 1,
            v2_l: 0,
            q: p,
        });
    }
    K16_CONCRETE_Q_FLOOR
        .binary_search_by_key(&p, |&(pp, _)| pp)
        .ok()
        .map(|idx| {
            let l_mult = K16_CONCRETE_Q_FLOOR[idx].1;
            ConcreteQEntry {
                p,
                l_mult,
                v2_l: l_mult.trailing_zeros(),
                q: l_mult * p,
            }
        })
}

/// Complete `k = 18` (`n = 17`, `N = 18 = 2 * 3^2`) pure-dyadic concrete-`Q` floor table
/// (`p ∈ [19, 331]`, 60 primes; every prime `p ∈ [337, 1621]` closes at `L = 1, Q = p`,
/// matching `LonelyRunner/Sieve/ConcreteQCertsK18.lean` + `CompositeTightK18.lean`).
const K18_CONCRETE_Q_FLOOR: &[(u32, u32)] = &[
    (19, 32),
    (23, 32),
    (29, 16),
    (31, 16),
    (37, 16),
    (41, 16),
    (43, 16),
    (47, 16),
    (53, 16),
    (59, 8),
    (61, 4),
    (67, 4),
    (71, 4),
    (73, 8),
    (79, 2),
    (83, 4),
    (89, 4),
    (97, 2),
    (101, 4),
    (103, 2),
    (107, 4),
    (109, 4),
    (113, 4),
    (127, 4),
    (131, 2),
    (137, 2),
    (139, 2),
    (149, 2),
    (151, 2),
    (157, 2),
    (163, 2),
    (167, 2),
    (173, 1),
    (179, 1),
    (181, 2),
    (191, 2),
    (193, 2),
    (197, 1),
    (199, 2),
    (211, 2),
    (223, 2),
    (227, 1),
    (229, 1),
    (233, 1),
    (239, 1),
    (241, 1),
    (251, 1),
    (257, 1),
    (263, 1),
    (269, 1),
    (271, 2),
    (277, 1),
    (281, 1),
    (283, 1),
    (293, 1),
    (307, 1),
    (311, 1),
    (313, 1),
    (317, 1),
    (331, 2),
];

/// Looks up the verified `k = 18` (`n = 17`) pure-dyadic concrete-`Q` schedule entry
/// for any prime `p >= 19` (`L = 1` for all `p >= 337`).
fn k18_concrete_q_entry(p: u32) -> Option<ConcreteQEntry> {
    if !is_prime(p) || p < 19 {
        return None;
    }
    if p >= 337 {
        return Some(ConcreteQEntry {
            p,
            l_mult: 1,
            v2_l: 0,
            q: p,
        });
    }
    K18_CONCRETE_Q_FLOOR
        .binary_search_by_key(&p, |&(pp, _)| pp)
        .ok()
        .map(|idx| {
            let l_mult = K18_CONCRETE_Q_FLOOR[idx].1;
            ConcreteQEntry {
                p,
                l_mult,
                v2_l: l_mult.trailing_zeros(),
                q: l_mult * p,
            }
        })
}

/// Complete `k = 20` (`n = 19`) concrete-`Q` floor + transition table (`p ∈ [23, 331]`).
/// Every prime `p ∈ [337, 743]` (all 65 consecutive primes) closes at `L = 1, v_2(L) = 0, Q = p`.
const K20_CONCRETE_Q_FLOOR: &[(u32, u32)] = &[
    (23, 24),
    (29, 24),
    (31, 12),
    (37, 8),
    (41, 12),
    (43, 12),
    (47, 8),
    (53, 8),
    (59, 8),
    (61, 8),
    (67, 8),
    (71, 8),
    (73, 4),
    (79, 4),
    (83, 4),
    (89, 4),
    (97, 4),
    (101, 4),
    (103, 4),
    (107, 4),
    (109, 4),
    (113, 4),
    (127, 2),
    (131, 4),
    (137, 2),
    (139, 2),
    (149, 2),
    (151, 4),
    (157, 2),
    (163, 2),
    (167, 2),
    (173, 2),
    (179, 2),
    (181, 2),
    (191, 2),
    (193, 2),
    (197, 2),
    (199, 2),
    (211, 2),
    (223, 2),
    (227, 2),
    (229, 2),
    (233, 2),
    (239, 2),
    (241, 2),
    (251, 2),
    (257, 1),
    (263, 2),
    (269, 1),
    (271, 2),
    (277, 2),
    (281, 2),
    (283, 2),
    (293, 2),
    (307, 1),
    (311, 2),
    (313, 2),
    (317, 1),
    (331, 2),
];

/// Looks up the verified `k = 20` (`n = 19`) concrete-`Q` schedule entry (`v_2(L) <= 3`)
/// for any prime `p ∈ [23, 743]`.
fn k20_concrete_q_entry(p: u32) -> Option<ConcreteQEntry> {
    if !is_prime(p) || p < 23 || p > 743 {
        return None;
    }
    if p >= 337 {
        return Some(ConcreteQEntry {
            p,
            l_mult: 1,
            v2_l: 0,
            q: p,
        });
    }
    K20_CONCRETE_Q_FLOOR
        .binary_search_by_key(&p, |&(pp, _)| pp)
        .ok()
        .map(|idx| {
            let l_mult = K20_CONCRETE_Q_FLOOR[idx].1;
            ConcreteQEntry {
                p,
                l_mult,
                v2_l: l_mult.trailing_zeros(),
                q: l_mult * p,
            }
        })
}

/// Pure-kernel unconditional tight-lift closures (`LonelyRunner/Sieve/DyadicDoublingTwoStep.lean`)
/// for `k = 19` standard (`n = 18`, `stdBase 18`): `(p, start_q)` for `closeS19_127` (`127`),
/// `closeS19_278` (`2 * 139`), and `closeS19_314` (`2 * 157`).
/// Note: `gate19` (`139, 157, 173, 179, 229, 233` at `Q = p`) additionally requires
/// `LonelyRunnerPosInt 17 (1/18)` + distinct positive primitive speeds and is NOT folded into
/// this unconditional table.
const K19_STD_DYADIC_DOUBLING_FLOOR: &[(u32, u32)] = &[
    (127, 127),
    (139, 278),
    (157, 314),
];

/// Pure-kernel dyadic tight-lift doubling thresholds (`LonelyRunner/Sieve/DyadicDoublingCerts.lean`
/// + `LonelyRunner/Sieve/DyadicDoublingTwoStep.lean`) for `k = 20` standard (`n = 19`, `stdBase 19`):
/// `(p, start_q)` where every `2^a * start_q` is certified unconditionally (`universalS20` certifies
/// all `Q >= 651`; odd-modulus closures `137 -> 137`, `173 -> 173`, `529 -> 529`).
const K20_STD_DYADIC_DOUBLING_FLOOR: &[(u32, u32)] = &[
    (127, 254),
    (131, 262),
    (137, 137),
    (139, 278),
    (149, 298),
    (151, 302),
    (157, 314),
    (163, 326),
    (167, 334),
    (173, 173),
    (179, 358),
    (529, 529),
];

/// Pure-kernel dyadic tight-lift doubling thresholds (`LonelyRunner/Sieve/DyadicDoublingCerts.lean`
/// + `LonelyRunner/Sieve/DyadicDoublingTwoStep.lean`) for `k = 20` `u19Base` (`n = 19`,
/// `[1..=17, 19, 36]`): `(p, start_q)` where every `2^a * start_q` is certified unconditionally
/// (`universalU20` certifies all `Q >= 651`).
/// Kept strictly separate from `k = 20` std: `p = 127` starts at `254` (`closeU20_254`, NEVER `127`),
/// `p = 137` starts at `274` (NEVER `137`, unlike std `closeS20_137`), and odd-modulus closures
/// apply only to `173` (`closeU20_173`) and `529` (`closeU20_529`).
const K20_U19_DYADIC_DOUBLING_FLOOR: &[(u32, u32)] = &[
    (127, 254),
    (131, 262),
    (137, 274),
    (139, 278),
    (149, 298),
    (151, 302),
    (157, 314),
    (163, 326),
    (167, 334),
    (173, 173),
    (179, 358),
    (529, 529),
];

/// Pure-kernel dyadic tight-lift doubling thresholds (`LonelyRunner/Sieve/DyadicDoublingCerts.lean`
/// + `LonelyRunner/Sieve/DyadicDoublingTwoStep.lean`) for `k = 21` standard (`n = 20`, `stdBase 20`):
/// `(p, start_q)` where every `2^a * start_q` is certified unconditionally below `universalS21`
/// (`Q >= 457`): `29 -> 232` (`closeS21_232`), `31 -> 248` (`closeS21_248`),
/// `137 -> 274` (`closeS21_274`), `163 -> 326` (`closeS21_326`), `167 -> 167` (`closeS21_167`),
/// and all other floor primes in `[127, 179]` `-> 2*p`.
const K21_STD_DYADIC_DOUBLING_FLOOR: &[(u32, u32)] = &[
    (29, 232),
    (31, 248),
    (127, 254),
    (131, 262),
    (137, 274),
    (139, 278),
    (149, 298),
    (151, 302),
    (157, 314),
    (163, 326),
    (167, 167),
    (173, 346),
    (179, 358),
];

#[inline(always)]
fn k19_std_dyadic_doubling_q0(p: u32) -> Option<u32> {
    K19_STD_DYADIC_DOUBLING_FLOOR
        .binary_search_by_key(&p, |&(pp, _)| pp)
        .ok()
        .map(|idx| K19_STD_DYADIC_DOUBLING_FLOOR[idx].1)
}

#[inline(always)]
fn k20_std_dyadic_doubling_q0(p: u32) -> Option<u32> {
    K20_STD_DYADIC_DOUBLING_FLOOR
        .binary_search_by_key(&p, |&(pp, _)| pp)
        .ok()
        .map(|idx| K20_STD_DYADIC_DOUBLING_FLOOR[idx].1)
}

#[inline(always)]
fn k20_u19_dyadic_doubling_q0(p: u32) -> Option<u32> {
    K20_U19_DYADIC_DOUBLING_FLOOR
        .binary_search_by_key(&p, |&(pp, _)| pp)
        .ok()
        .map(|idx| K20_U19_DYADIC_DOUBLING_FLOOR[idx].1)
}

#[inline(always)]
fn k21_std_dyadic_doubling_q0(p: u32) -> Option<u32> {
    K21_STD_DYADIC_DOUBLING_FLOOR
        .binary_search_by_key(&p, |&(pp, _)| pp)
        .ok()
        .map(|idx| K21_STD_DYADIC_DOUBLING_FLOOR[idx].1)
}

/// Returns true iff `m = 2^a * p` (`a >= 0`, odd `p`) lies on a certified `u19Base`
/// dyadic doubling chain in `DyadicDoublingCerts.lean` / `DyadicDoublingTwoStep.lean`.
#[inline(always)]
fn is_certified_u19_dyadic_doubling(m: u32) -> bool {
    if m == 0 {
        return false;
    }
    let odd_part = m >> m.trailing_zeros();
    if let Some(start_q) = k20_u19_dyadic_doubling_q0(odd_part) {
        m >= start_q
    } else {
        false
    }
}

/// Default unconditional tight-orbit threshold `Q0(n, p)`:
/// - `k = 12` (`n = 11`): pure-dyadic concrete-`Q` schedule (`d = 2, 4, 3`, `L = 1` for `p >= 167`
///   and 5 floor primes in `[137, 157]`, `L = 2..16` below; fallback `505`, `ConcreteQCertsK12_16.lean`).
/// - `k = 13` (`n = 12`, prime `k`): `Q0 = 144` (`12^2`, `ConcreteQCertsK17.hypTightH_12_ge144`).
/// - `k = 14` (`n = 13`): pure-dyadic concrete-`Q` schedule (`d = 2, 7`, `L = 1` for `p >= 307`
///   and 14 floor primes in `[163, 283]`, `L = 2..16` below; fallback `771`, `ConcreteQCertsK12_16.lean`).
/// - `k = 15` (`n = 14`): pure-dyadic concrete-`Q` schedule (`d = 3, 5`, `L = 1` for `p >= 239`
///   and 15 floor primes in `[113, 229]`, `L = 2..16` below; fallback `901`, `ConcreteQCertsK12_16.lean`).
/// - `k = 16` (`n = 15`): pure-dyadic concrete-`Q` schedule (`d = 2 -> 4 -> 8 -> 16`, `L = 1` for
///   `p >= 239` and 9 floor primes in `[151, 229]`, `L = 2..8` below; fallback `881`, `ConcreteQCertsK12_16.lean`).
/// - `k = 17` (`n = 16`, prime `k`): `Q0 = 256` (`16^2`, `ConcreteQCertsK17.hypTightH_16_ge256`).
/// - `k = 18` (`n = 17`): pure-dyadic concrete-`Q` schedule (`d = 2, 3, 9`) across all primes
///   `p >= 19` (`L = 1` for `p >= 337` and 20 floor primes in `[173, 317]`, `L = 2..32` below),
///   falling back to `CompositeTightK18` asymptotic `Q0 = 1621`.
/// - `k = 19` (`n = 18`, prime `k`): unconditional `DyadicDoublingTwoStep` (`127 -> 127`,
///   `139 -> 278`, `157 -> 314`), falling back to `Q0 = 325` (`18^2 + 1`).
/// - `k = 20` (`n = 19`): concrete-`Q` (`Q = L * p`, `v_2(L) <= 3`) combined with certified
///   pure-kernel dyadic doubling (`DyadicDoublingCerts` + `DyadicDoublingTwoStep`, lowering
///   `131 -> 262`, `137 -> 137`, `151 -> 302`, `173 -> 173`, `529 -> 529`),
///   plus verified pure-dyadic `2^e * p` thresholds for the five `3 | L` floor primes
///   (`23 -> 736`, `29 -> 464`, `31 -> 248`, `41 -> 656`, `43 -> 688`),
///   falling back to unconditional `universalS20` `Q0 = 651` otherwise.
/// - `k = 21` (`n = 20`): certified pure-kernel dyadic doubling (`DyadicDoublingCerts` +
///   `DyadicDoublingTwoStep`) for floor primes (`29 -> 232`, `31 -> 248`, `137 -> 274`,
///   `163 -> 326`, `167 -> 167`, others in `[127, 179]` `-> 2*p`), falling back to
///   unconditional `universalS21` `Q0 = 457` (odd or even, subsuming `667` and replacing `2311`).
/// - Other prime `k = n + 1`: `n^2 + 1`.
/// - Other composite `k = n + 1`: `n * (n + 1) + 1`.
fn default_q0(n: usize, p: u32) -> u32 {
    let n32 = n as u32;
    match n {
        11 => {
            if let Some(entry) = k12_concrete_q_entry(p) {
                return entry.q;
            }
            505
        }
        12 => 144, // k = 13: n^2 = 144 (ConcreteQCertsK17.hypTightH_12_ge144)
        13 => {
            if let Some(entry) = k14_concrete_q_entry(p) {
                return entry.q;
            }
            771
        }
        14 => {
            if let Some(entry) = k15_concrete_q_entry(p) {
                return entry.q;
            }
            901
        }
        15 => {
            if let Some(entry) = k16_concrete_q_entry(p) {
                return entry.q;
            }
            881
        }
        16 => 256, // k = 17: n^2 = 256 (ConcreteQCertsK17.hypTightH_16_ge256)
        17 => {
            if let Some(entry) = k18_concrete_q_entry(p) {
                return entry.q;
            }
            1621
        }
        18 => k19_std_dyadic_doubling_q0(p).unwrap_or(325), // k = 19: DyadicDoublingTwoStep + 18^2 + 1 = 325
        19 => {
            // k = 20: pure-dyadic concrete-Q schedule + DyadicDoublingCerts + DyadicDoublingTwoStep
            if p >= 337 && is_prime(p) {
                return p;
            }
            match p {
                23 => 736, // 32 * 23 (ConcreteQCertsK20 uses 24 * 23 = 552)
                29 => 464, // 16 * 29 (ConcreteQCertsK20 uses 24 * 29 = 696)
                31 => 248, //  8 * 31 (ConcreteQCertsK20 uses 12 * 31 = 372)
                41 => 656, // 16 * 41 (ConcreteQCertsK20 uses 12 * 41 = 492)
                43 => 688, // 16 * 43 (ConcreteQCertsK20 uses 12 * 43 = 516)
                _ => {
                    let cq = k20_concrete_q_entry(p)
                        .filter(|e| e.l_mult == (1u32 << e.v2_l))
                        .map(|e| e.q);
                    let dd = k20_std_dyadic_doubling_q0(p);
                    match (cq, dd) {
                        (Some(a), Some(b)) => a.min(b),
                        (Some(a), None) => a,
                        (None, Some(b)) => b,
                        (None, None) => 651, // unconditional universalS20 (Q >= 651)
                    }
                }
            }
        }
        20 => {
            if let Some(dd_q) = k21_std_dyadic_doubling_q0(p) {
                return dd_q;
            }
            457 // k = 21: unconditional universalS21 (Q >= 457, odd or even)
        }
        _ => {
            if is_prime(n32 + 1) {
                n32 * n32 + 1
            } else {
                n32 * (n32 + 1) + 1
            }
        }
    }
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
    fn get_u16_chunk(self, blk: usize) -> u16;
    fn get_nib(self, nib: usize) -> u8;
    fn clear_u16_chunk(&mut self, blk: usize, mask: u16);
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
    fn get_u16_chunk(self, blk: usize) -> u16 {
        (self >> (blk << 4)) as u16
    }
    #[inline(always)]
    fn get_nib(self, nib: usize) -> u8 {
        ((self >> (nib << 2)) & 0xF) as u8
    }
    #[inline(always)]
    fn clear_u16_chunk(&mut self, blk: usize, mask: u16) {
        *self &= !((mask as u128) << (blk << 4));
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
    fn get_u16_chunk(self, blk: usize) -> u16 {
        let w = blk >> 2;
        let sh = (blk & 3) << 4;
        (self.0[w] >> sh) as u16
    }
    #[inline(always)]
    fn get_nib(self, nib: usize) -> u8 {
        let w = nib >> 4;
        let sh = (nib & 15) << 2;
        ((self.0[w] >> sh) & 0xF) as u8
    }
    #[inline(always)]
    fn clear_u16_chunk(&mut self, blk: usize, mask: u16) {
        let w = blk >> 2;
        let sh = (blk & 3) << 4;
        self.0[w] &= !((mask as u64) << sh);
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

#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct Mask512([u64; 8]);

impl BitMask for Mask512 {
    const CAP: usize = 512;
    #[inline(always)]
    fn zero() -> Self {
        Mask512([0; 8])
    }
    #[inline(always)]
    fn all_bits(len: usize) -> Self {
        let mut w = [0u64; 8];
        for i in 0..8 {
            let lo = i * 64;
            if len > lo {
                let rem = len - lo;
                w[i] = if rem >= 64 { u64::MAX } else { (1u64 << rem) - 1 };
            }
        }
        Mask512(w)
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]
            | self.0[4] | self.0[5] | self.0[6] | self.0[7])
            == 0
    }
    #[inline(always)]
    fn or(self, o: Self) -> Self {
        Mask512([
            self.0[0] | o.0[0], self.0[1] | o.0[1], self.0[2] | o.0[2], self.0[3] | o.0[3],
            self.0[4] | o.0[4], self.0[5] | o.0[5], self.0[6] | o.0[6], self.0[7] | o.0[7],
        ])
    }
    #[inline(always)]
    fn and(self, o: Self) -> Self {
        Mask512([
            self.0[0] & o.0[0], self.0[1] & o.0[1], self.0[2] & o.0[2], self.0[3] & o.0[3],
            self.0[4] & o.0[4], self.0[5] & o.0[5], self.0[6] & o.0[6], self.0[7] & o.0[7],
        ])
    }
    #[inline(always)]
    fn and_not(self, o: Self) -> Self {
        Mask512([
            self.0[0] & !o.0[0], self.0[1] & !o.0[1], self.0[2] & !o.0[2], self.0[3] & !o.0[3],
            self.0[4] & !o.0[4], self.0[5] & !o.0[5], self.0[6] & !o.0[6], self.0[7] & !o.0[7],
        ])
    }
    #[inline(always)]
    fn count_ones(self) -> u32 {
        self.0[0].count_ones() + self.0[1].count_ones() + self.0[2].count_ones() + self.0[3].count_ones()
            + self.0[4].count_ones() + self.0[5].count_ones() + self.0[6].count_ones() + self.0[7].count_ones()
    }
    #[inline(always)]
    fn trailing_zeros(self) -> usize {
        for i in 0..8 {
            if self.0[i] != 0 {
                return i * 64 + self.0[i].trailing_zeros() as usize;
            }
        }
        512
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
    fn get_u16_chunk(self, blk: usize) -> u16 {
        let w = blk >> 2;
        let sh = (blk & 3) << 4;
        (self.0[w] >> sh) as u16
    }
    #[inline(always)]
    fn get_nib(self, nib: usize) -> u8 {
        let w = nib >> 4;
        let sh = (nib & 15) << 2;
        ((self.0[w] >> sh) & 0xF) as u8
    }
    #[inline(always)]
    fn clear_u16_chunk(&mut self, blk: usize, mask: u16) {
        let w = blk >> 2;
        let sh = (blk & 3) << 4;
        self.0[w] &= !((mask as u64) << sh);
    }
    #[inline(always)]
    fn for_each_bit(self, mut f: impl FnMut(usize)) {
        for i in 0..8 {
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

#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct Mask640([u64; 10]);

impl BitMask for Mask640 {
    const CAP: usize = 640;
    #[inline(always)]
    fn zero() -> Self {
        Mask640([0; 10])
    }
    #[inline(always)]
    fn all_bits(len: usize) -> Self {
        let mut w = [0u64; 10];
        for i in 0..10 {
            let lo = i * 64;
            if len > lo {
                let rem = len - lo;
                w[i] = if rem >= 64 { u64::MAX } else { (1u64 << rem) - 1 };
            }
        }
        Mask640(w)
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3] | self.0[4]
            | self.0[5] | self.0[6] | self.0[7] | self.0[8] | self.0[9])
            == 0
    }
    #[inline(always)]
    fn or(self, o: Self) -> Self {
        Mask640([
            self.0[0] | o.0[0], self.0[1] | o.0[1], self.0[2] | o.0[2], self.0[3] | o.0[3], self.0[4] | o.0[4],
            self.0[5] | o.0[5], self.0[6] | o.0[6], self.0[7] | o.0[7], self.0[8] | o.0[8], self.0[9] | o.0[9],
        ])
    }
    #[inline(always)]
    fn and(self, o: Self) -> Self {
        Mask640([
            self.0[0] & o.0[0], self.0[1] & o.0[1], self.0[2] & o.0[2], self.0[3] & o.0[3], self.0[4] & o.0[4],
            self.0[5] & o.0[5], self.0[6] & o.0[6], self.0[7] & o.0[7], self.0[8] & o.0[8], self.0[9] & o.0[9],
        ])
    }
    #[inline(always)]
    fn and_not(self, o: Self) -> Self {
        Mask640([
            self.0[0] & !o.0[0], self.0[1] & !o.0[1], self.0[2] & !o.0[2], self.0[3] & !o.0[3], self.0[4] & !o.0[4],
            self.0[5] & !o.0[5], self.0[6] & !o.0[6], self.0[7] & !o.0[7], self.0[8] & !o.0[8], self.0[9] & !o.0[9],
        ])
    }
    #[inline(always)]
    fn count_ones(self) -> u32 {
        self.0[0].count_ones() + self.0[1].count_ones() + self.0[2].count_ones() + self.0[3].count_ones() + self.0[4].count_ones()
            + self.0[5].count_ones() + self.0[6].count_ones() + self.0[7].count_ones() + self.0[8].count_ones() + self.0[9].count_ones()
    }
    #[inline(always)]
    fn trailing_zeros(self) -> usize {
        for i in 0..10 {
            if self.0[i] != 0 {
                return i * 64 + self.0[i].trailing_zeros() as usize;
            }
        }
        640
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
    fn get_u16_chunk(self, blk: usize) -> u16 {
        let w = blk >> 2;
        let sh = (blk & 3) << 4;
        (self.0[w] >> sh) as u16
    }
    #[inline(always)]
    fn get_nib(self, nib: usize) -> u8 {
        let w = nib >> 4;
        let sh = (nib & 15) << 2;
        ((self.0[w] >> sh) & 0xF) as u8
    }
    #[inline(always)]
    fn clear_u16_chunk(&mut self, blk: usize, mask: u16) {
        let w = blk >> 2;
        let sh = (blk & 3) << 4;
        self.0[w] &= !((mask as u64) << sh);
    }
    #[inline(always)]
    fn for_each_bit(self, mut f: impl FnMut(usize)) {
        for i in 0..10 {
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
        if rem == 1 {
            // Non-recursive fast path for the last free coordinate.
            for b in min_b..first_active {
                let mut ok = true;
                for a in first_active..=max_a {
                    if cur_bad[a] + self.cost[a][b] < (1u32 << a) {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    return true;
                }
            }
            return false;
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

    /// True if `v` (of length `<= n`, with `f = n - v.len()` free coordinates) is closed by
    /// all-even (`e >= 1`) or coupled multi-divisor weighted shift `W` across `d = 2^a` (`1 <= a <= e`).
    ///
    /// For `n >= 3`, every surviving primitive completion MUST have at least 2 odd coordinates
    /// (0 odd = all-even, 1 odd = `d=2` weighted shift with cost `1 < 2`). Thus at least
    /// `need_odd = max(0, min_odd - k_odd)` of the `f` free coordinates must be odd (`tz = 0`),
    /// and for `max_a >= 3 && free_other >= 1` the remaining `free_other` coordinates are checked
    /// via exact coupled multi-divisor valuation search across all `2 <= a <= max_a` simultaneously.
    #[inline]
    fn closes(&self, n: usize, e: u32, v: &[u32]) -> bool {
        if e == 0 {
            return false;
        }
        let f = n - v.len();
        let min_odd = if n >= 3 { 2 } else { 1 };
        let max_a = (e as usize).min(10);

        if max_a == 1 {
            if f >= min_odd {
                return false;
            }
            let need = min_odd - f;
            let mut k_odd = 0usize;
            for &x in v {
                if (x & 1) == 1 {
                    k_odd += 1;
                    if k_odd >= need {
                        return false;
                    }
                }
            }
            return true;
        }

        // Single-pass 2-adic valuation histogram (computes k_odd = cnt[0] in the same pass).
        let mut cnt = [0u32; 11];
        for &x in v {
            let tz = (x.trailing_zeros() as usize).min(max_a);
            cnt[tz] += 1;
        }
        let k_odd = cnt[0] as usize;
        if k_odd + f < min_odd {
            return true;
        }
        let need_odd = min_odd.saturating_sub(k_odd);
        let free_other = f - need_odd;
        cnt[0] += need_odd as u32;

        if free_other == 0 {
            for a in 2..=max_a {
                let d = 1u32 << a;
                let mut bad = 0u32;
                for tz in 0..a {
                    bad += cnt[tz] * self.cost[a][tz];
                }
                if bad < d {
                    return true;
                }
            }
            return false;
        }

        if max_a < 3 {
            // max_a == 2: only d = 4 remains (d = 2 already satisfied by cnt[0] >= min_odd).
            let bad = cnt[0] * self.cost[2][0]
                + cnt[1] * self.cost[2][1]
                + (free_other as u32) * self.max_cost[2];
            return bad < 4;
        }

        // Coupled multi-divisor check for max_a >= 3 && free_other >= 1.
        let mut cur_bad = [0u32; 11];
        let mut all_satisfied = true;
        for a in 2..=max_a {
            let d = 1u32 << a;
            let mut cb = 0u32;
            for tz in 0..a {
                cb += cnt[tz] * self.cost[a][tz];
            }
            if cb < d {
                if cb + (free_other as u32) * self.max_cost[a] < d {
                    return true;
                }
                all_satisfied = false;
            }
            cur_bad[a] = cb;
        }
        if all_satisfied {
            return false;
        }
        !self.exists_valid_valuations(max_a, free_other, 0, &cur_bad)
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

/// Second `k = 20` (`n = 19`) tight base tuple (`CompositeTightBase.u19Base`):
/// `(1, 2, ..., 17, 19, 36)`.
#[cfg(test)]
const U19_BASE: [u32; 19] = [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 36,
];

/// Verified tight-orbit modulus threshold for `u19Base` (`[1..=17, 19, 36]`):
/// `DyadicDoublingTwoStep.universalU20` proves `u19Base` unconditionally for all `Q >= 651`
/// (subsuming `CompositeTightK20` `Q >= 2081` and `CompositeTightConcreteQ` `Q = 743`), and
/// `DyadicDoublingCerts` + `DyadicDoublingTwoStep` prove the certified chains in
/// `K20_U19_DYADIC_DOUBLING_FLOOR` (`127 -> 254`, `173 -> 173`, `529 -> 529`, etc.).
/// Kept strictly separate from the standard `q0` threshold (e.g. `137` is NOT certified for
/// `u19Base` even though `closeS20_137` certifies `k = 20` std; `394 = 2*197` and `650` are NOT
/// certified for `u19Base`).
#[inline(always)]
fn u19_modulus_ok(n: usize, m: u32) -> bool {
    n == 19 && (m >= 651 || is_certified_u19_dyadic_doubling(m))
}

/// Checks if `v` (of length `19`) lies in the signed unit-orbit of `u19Base = (1..=17, 19, 36)`
/// modulo `q = 2^e * p`.
fn is_u19_tight_orbit_mod_q(v: &[u32], q: u32, e: u32) -> bool {
    if v.len() != 19 || q <= 72 {
        return false;
    }
    // Exact 2-adic valuation counts for U19_BASE = [1..=17, 19, 36]:
    // divisible by 2: 9, by 4: 5, by 8: 2, by 16: 1, by 32+: 0.
    const WANT_V2: [usize; 5] = [19, 9, 5, 2, 1];
    for a in 1..=e {
        let mask = (1u32 << a) - 1;
        let want = if (a as usize) < WANT_V2.len() {
            WANT_V2[a as usize]
        } else {
            0
        };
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
    const FULL_MASK: u32 = (1u32 << 19) - 1;
    let q64 = q as u64;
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
                let bit = match r {
                    1..=17 => 1u32 << (r - 1),
                    19 => 1u32 << 17,
                    36 => 1u32 << 18,
                    _ => {
                        ok = false;
                        break;
                    }
                };
                if (seen & bit) != 0 {
                    ok = false;
                    break;
                }
                seen |= bit;
            }
            if ok && seen == FULL_MASK {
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
        // Optional half-period clause at e=1: at least one coordinate must be even,
        // and for n >= 3 at least two coordinates must be odd (else closed by all-even or d=2 W).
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
            if n >= 3 {
                let fixed_odd = (val & even_if_zero) | ((assigned & !val) & even_if_one);
                let n_odd = fixed_odd.count_ones();
                if n_odd < 2 {
                    let rem = all_vars & !assigned;
                    let n_rem = rem.count_ones();
                    if n_odd + n_rem < 2 {
                        return true; // conflict: cannot reach 2 odd coords (closed by all-even / d=2 W)
                    }
                    if n_odd + n_rem == 2 && n_rem > 0 {
                        // All remaining unassigned vars must be odd!
                        assigned |= rem;
                        val |= rem & even_if_zero;
                        changed = true;
                    }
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
    p: u32,
    h: usize,
    all_times: M,
    /// Bitmask of valid folded speeds `x in 1..=h` (`gcd(x, p) == 1` when `units_only`, else `all_times`).
    unit_mask: M,
    /// `cov[x]` = bitmask of folded times `t in 1..=h` covered by `x in 1..=h` (0-indexed: `x-1`, `t-1`).
    cov: Vec<M>,
    /// `time_cands[t]` = bitmask of classes `x in 1..=h` covering time `t`.
    time_cands: Vec<M>,
    /// `coverers[t]` = sorted list of 1-based classes `x in 1..=h` covering time `t`.
    coverers: Vec<Vec<u16>>,
    /// `ratio[x * h + y]` = `fold_p((x+1)^{-1} * (y+1))` for `x, y in 0..h` (1-based value in `1..=h`).
    ratio: Vec<u16>,
    /// `prod[x * h + y]` = `fold_p((x+1) * (y+1))` for `x, y in 0..h` (1-based value in `1..=h`).
    prod: Vec<u16>,
    /// O3/O4/O5 orderly symmetry tables:
    /// `root_t0` = root MRV uncovered time after choosing `{1}` (`usize::MAX` if `{1}` covers all).
    root_t0: usize,
    /// `root_rank[xi]` = index of `xi + 1` in `coverers[root_t0]`, or `u16::MAX`.
    root_rank: Vec<u16>,
    /// `tau1_time[rho]` = depth-2 MRV uncovered time after `{1, r_rho}` with `R_{<rho}` forbidden.
    tau1_time: Vec<usize>,
    /// `rank1[rho][xi]` = index of `xi + 1` in `coverers[tau1_time[rho]]`, or `u16::MAX`.
    rank1: Vec<Vec<u16>>,
    /// For `e = 1` (`2p`): `e1_cov0[x]` = odd times `2*idx+1` (`idx < h`) covered by `lift0 = x`,
    /// `e1_cov1[x]` = odd times covered by `lift1 = p - x`.
    e1_cov0: Vec<M>,
    e1_cov1: Vec<M>,
    e1_any: Vec<M>,
    /// Precomputed nibble-LUT tables for SIMD weighted-gain `(B)/(E)` pruning:
    /// `n_v_pad` = `h` rounded up to multiple of 16 (`<= 256`), `n_blks = n_v_pad / 16`,
    /// `n_nibs = (h + 3) / 4` (`<= 64`).
    n_v_pad: usize,
    n_blks: usize,
    n_nibs: usize,
    max_cov_deg: usize,
    /// `mask_nibs[nib * n_v_pad + xi]` = 4-bit nibble `(cov[xi] >> (4 * nib)) & 0xF`.
    mask_nibs: Vec<u8>,
    /// Precomputed inverse-degree weights `(4096 / d).clamp(1, w_cap)` for `d in 1..=640`.
    inv_deg_u16: [u16; 641],
    /// `wshift` table for dyadic divisors.
    wshift: WShiftTable,
}

impl<M: BitMask> PrimeTables<M> {
    fn pick_mrv_time_raw(
        all_times: M,
        time_cands: &[M],
        cov: M,
        forb: M,
    ) -> Option<(usize, u32)> {
        let uncov = all_times.and_not(cov);
        if uncov.is_zero() {
            return None;
        }
        let mut best_t = usize::MAX;
        let mut best_deg = u32::MAX;
        uncov.for_each_bit(|ti| {
            let deg = time_cands[ti].and_not(forb).count_ones();
            if deg < best_deg {
                best_deg = deg;
                best_t = ti;
            }
        });
        Some((best_t, best_deg))
    }

    #[cfg(test)]
    fn new(n: usize, p: u32) -> Self {
        Self::new_with_mode(n, p, false)
    }

    fn new_with_mode(n: usize, p: u32, units_only: bool) -> Self {
        let h = ((p - 1) / 2) as usize;
        assert!(h <= M::CAP, "h={h} exceeds mask capacity {}", M::CAP);
        let all_times = M::all_bits(h);
        let unit_mask = if units_only {
            let mut um = M::zero();
            for xi in 0..h {
                if gcd((xi + 1) as u32, p) == 1 {
                    um.set_bit(xi);
                }
            }
            um
        } else {
            all_times
        };
        let mut cov = vec![M::zero(); h];
        let mut time_cands = vec![M::zero(); h];
        let mut coverers = vec![Vec::new(); h];
        for xi in 0..h {
            if units_only && !unit_mask.get_bit(xi) {
                continue;
            }
            let x = (xi + 1) as u32;
            let mut m = M::zero();
            for ti in 0..h {
                let t = (ti + 1) as u32;
                if covers_time(n as u32, t, p, x) {
                    m.set_bit(ti);
                    time_cands[ti].set_bit(xi);
                    coverers[ti].push(x as u16);
                }
            }
            cov[xi] = m;
        }
        // Ratio and product tables:
        // ratio[xi * h + yi] = fold_p((xi+1)^{-1} * (yi+1))
        // prod[xi * h + yi]  = fold_p((xi+1) * (yi+1))
        let mut invs = vec![0u32; h];
        for xi in 0..h {
            if units_only && !unit_mask.get_bit(xi) {
                continue;
            }
            invs[xi] = mod_inv((xi + 1) as u32, p).unwrap();
        }
        let mut ratio = vec![0u16; h * h];
        let mut prod = vec![0u16; h * h];
        for xi in 0..h {
            if units_only && !unit_mask.get_bit(xi) {
                continue;
            }
            let inv = invs[xi] as u64;
            let x_val = (xi + 1) as u64;
            let row = xi * h;
            for yi in 0..h {
                if units_only && !unit_mask.get_bit(yi) {
                    continue;
                }
                let y_val = (yi + 1) as u64;
                ratio[row + yi] = fold_mod(inv * y_val, p as u64) as u16;
                prod[row + yi] = fold_mod(x_val * y_val, p as u64) as u16;
            }
        }

        // O3/O4 root_t0, root_rank, tau1_time, rank1 (matching lr-solver LR_ORDERLY=5)
        let mut root_t0 = usize::MAX;
        let mut root_rank = vec![u16::MAX; h];
        let mut tau1_time = Vec::new();
        let mut rank1 = Vec::new();
        if let Some((t0, _)) = Self::pick_mrv_time_raw(all_times, &time_cands, cov[0], M::zero()) {
            root_t0 = t0;
            for (i, &v16) in coverers[t0].iter().enumerate() {
                root_rank[(v16 - 1) as usize] = i as u16;
            }
            let mut f = M::zero();
            for &r16 in &coverers[t0] {
                let ri = (r16 - 1) as usize;
                let cov1 = cov[0].or(cov[ri]);
                let mut rk = vec![u16::MAX; h];
                let mut t1 = usize::MAX;
                if let Some((t, _)) = Self::pick_mrv_time_raw(all_times, &time_cands, cov1, f) {
                    t1 = t;
                    for (i, &v16) in coverers[t].iter().enumerate() {
                        rk[(v16 - 1) as usize] = i as u16;
                    }
                }
                tau1_time.push(t1);
                rank1.push(rk);
                f.set_bit(ri);
            }
        }

        // Level-1 (mod 2p) odd-time coverage bitmasks
        let two_p = 2 * p;
        let mut e1_cov0 = vec![M::zero(); h];
        let mut e1_cov1 = vec![M::zero(); h];
        let mut e1_any = vec![M::zero(); h];
        for xi in 0..h {
            if units_only && !unit_mask.get_bit(xi) {
                continue;
            }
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

        // Precompute nibble-LUT matrix `mask_nibs[nib * n_v_pad + xi]` for SIMD wgain
        let n_v_pad = (h + 15) & !15;
        let n_blks = n_v_pad >> 4;
        let n_nibs = (h + 3) >> 2;
        let mut mask_nibs = vec![0u8; n_nibs * n_v_pad];
        let mut max_cov_deg = 0usize;
        for xi in 0..h {
            let deg = cov[xi].count_ones() as usize;
            if deg > max_cov_deg {
                max_cov_deg = deg;
            }
            for nib in 0..n_nibs {
                mask_nibs[nib * n_v_pad + xi] = cov[xi].get_nib(nib);
            }
        }
        let mut inv_deg_u16 = [0u16; 641];
        // Scale 4096 gives 8x finer precision than 512 while keeping max_cov_deg * (4096/2) safely < 65535
        // (clamp to 2048 max per time so even large max_cov_deg never overflows u16).
        let w_cap = (30000 / max_cov_deg.max(1)).clamp(256, 2048);
        for d in 1..=640 {
            inv_deg_u16[d] = (4096 / d).clamp(1, w_cap) as u16;
        }

        Self {
            p,
            h,
            all_times,
            unit_mask,
            cov,
            time_cands,
            coverers,
            ratio,
            prod,
            root_t0,
            root_rank,
            tau1_time,
            rank1,
            e1_cov0,
            e1_cov1,
            e1_any,
            n_v_pad,
            n_blks,
            n_nibs,
            max_cov_deg,
            mask_nibs,
            inv_deg_u16,
            wshift: WShiftTable::new(n as u32),
        }
    }

    /// Computes the orbit-invariant 128-bit hash of the lexicographically smallest
    /// `(Z/pZ)^*` unit-orbit representative of `c`.
    /// This ensures `l1_hash` is bit-for-bit identical across all symmetry-breaking
    /// orderings (O2/O3/O4/O5), scalar vs SIMD wgain, thread counts, and shards.
    #[inline]
    fn canon_lex_min_hash(&self, c: &[u32]) -> u128 {
        let len = c.len();
        if len <= 1 {
            return l1_tuple_hash128(self.p, c);
        }
        let h = self.h;
        // Pass 1: find the minimum second element `min_r` across all copies `x^{-1} c`
        let mut min_r = u16::MAX;
        for &x in c {
            let row = ((x - 1) as usize) * h;
            for &y in c {
                if y != x {
                    let r = self.ratio[row + (y - 1) as usize];
                    if r < min_r {
                        min_r = r;
                    }
                }
            }
        }
        // Pass 2: materialize & sort only copies achieving `min_r`
        let mut best = [u32::MAX; MAX_N];
        let mut tmp = [0u32; MAX_N];
        for &x in c {
            let row = ((x - 1) as usize) * h;
            let mut has_min = false;
            for &y in c {
                if y != x && self.ratio[row + (y - 1) as usize] == min_r {
                    has_min = true;
                    break;
                }
            }
            if !has_min {
                continue;
            }
            for (dst, &y) in tmp[..len].iter_mut().zip(c.iter()) {
                *dst = self.ratio[row + (y - 1) as usize] as u32;
            }
            tmp[..len].sort_unstable();
            if tmp[..len] < best[..len] {
                best[..len].copy_from_slice(&tmp[..len]);
            }
        }
        l1_tuple_hash128(self.p, &best[..len])
    }

    /// Fast O(n^2) zero-division check whether an `n`-element set `c ⊆ {1, ..., h}`
    /// lies in the `(Z/pZ)^*` unit-orbit of `{1, 2, ..., n}` modulo `p`.
    /// Because `|c| = n <= h`, a lift of `c` modulo `2^e * p` can be in the tight orbit
    /// ONLY if `c` itself is in the tight orbit modulo `p`.
    #[inline]
    fn is_tight_mod_p(&self, c: &[u32]) -> bool {
        let n = c.len();
        if n == 0 || n > self.h {
            return false;
        }
        let h = self.h;
        let n16 = n as u16;
        for &x in c {
            let row = ((x - 1) as usize) * h;
            let mut ok = true;
            for &y in c {
                if self.ratio[row + (y - 1) as usize] > n16 {
                    ok = false;
                    break;
                }
            }
            if ok {
                return true;
            }
        }
        false
    }

    /// Fast O(n^2) zero-division check whether a 19-element set `c ⊆ {1, ..., h}`
    /// lies in the `(Z/pZ)^*` unit-orbit of `u19Base = {1..=17, 19, 36}` modulo `p`.
    #[inline]
    fn is_u19_tight_mod_p(&self, c: &[u32]) -> bool {
        if c.len() != 19 || self.h < 19 {
            return false;
        }
        let r36 = fold_mod(36, self.p as u64) as u16;
        if r36 == 0 || r36 <= 17 || r36 == 19 {
            return false;
        }
        let h = self.h;
        const FULL_MASK: u32 = (1u32 << 19) - 1;
        for &x in c {
            let row = ((x - 1) as usize) * h;
            let mut seen = 0u32;
            let mut ok = true;
            for &y in c {
                let r = self.ratio[row + (y - 1) as usize];
                let bit = if (1..=17).contains(&r) {
                    1u32 << (r - 1)
                } else if r == 19 {
                    1u32 << 17
                } else if r == r36 {
                    1u32 << 18
                } else {
                    ok = false;
                    break;
                };
                if (seen & bit) != 0 {
                    ok = false;
                    break;
                }
                seen |= bit;
            }
            if ok && seen == FULL_MASK {
                return true;
            }
        }
        false
    }
}

/// Per-worker cache for O3 forbid bitmasks (`rho`) and O5 depth-3 MRV rank tables (`rho`, `sigma`).
struct O5Cache<M: BitMask> {
    o3_valid: bool,
    o3_rho: u16,
    o3_forb: Vec<M>,
    o5_valid: bool,
    o5_rho: u16,
    o5_sigma: u16,
    o5_t2: usize,
    o5_rank2: Vec<u16>,
}

impl<M: BitMask> O5Cache<M> {
    fn new(h: usize) -> Self {
        Self {
            o3_valid: false,
            o3_rho: u16::MAX,
            o3_forb: vec![M::zero(); h],
            o5_valid: false,
            o5_rho: u16::MAX,
            o5_sigma: u16::MAX,
            o5_t2: usize::MAX,
            o5_rank2: vec![u16::MAX; h],
        }
    }

    fn ensure_o3(&mut self, tbl: &PrimeTables<M>, rho: u16) {
        if self.o3_valid && self.o3_rho == rho {
            return;
        }
        self.o3_valid = true;
        self.o3_rho = rho;
        if tbl.root_t0 == usize::MAX || rho == 0 {
            for m in self.o3_forb.iter_mut() {
                *m = M::zero();
            }
            return;
        }
        let r_less = &tbl.coverers[tbl.root_t0][..rho as usize];
        let h = tbl.h;
        for xi in 0..h {
            if !tbl.unit_mask.get_bit(xi) {
                self.o3_forb[xi] = M::zero();
                continue;
            }
            let mut f = M::zero();
            let row_x = xi * h;
            for &r16 in r_less {
                let ri = (r16 - 1) as usize;
                // fold(x * r) = prod[xi * h + ri]
                let p_xr = (tbl.prod[row_x + ri] - 1) as usize;
                f.set_bit(p_xr);
                // fold(x * r^{-1}) = fold(r^{-1} * x) = ratio[ri * h + xi]
                let q_xr = (tbl.ratio[ri * h + xi] - 1) as usize;
                f.set_bit(q_xr);
            }
            self.o3_forb[xi] = f;
        }
    }

    fn ensure_o5(&mut self, tbl: &PrimeTables<M>, rho: u16, sigma: u16) {
        if self.o5_valid && self.o5_rho == rho && self.o5_sigma == sigma {
            return;
        }
        self.o5_valid = true;
        self.o5_rho = rho;
        self.o5_sigma = sigma;
        self.o5_t2 = usize::MAX;
        self.o5_rank2.fill(u16::MAX);
        if tbl.root_t0 == usize::MAX
            || (rho as usize) >= tbl.tau1_time.len()
            || sigma == u16::MAX
        {
            return;
        }
        let t1 = tbl.tau1_time[rho as usize];
        if t1 == usize::MAX || (sigma as usize) >= tbl.coverers[t1].len() {
            return;
        }
        let r_rho = (tbl.coverers[tbl.root_t0][rho as usize] - 1) as usize;
        let s_sigma = (tbl.coverers[t1][sigma as usize] - 1) as usize;
        let cov = tbl.cov[0].or(tbl.cov[r_rho]).or(tbl.cov[s_sigma]);
        let mut f = M::zero();
        for &v16 in &tbl.coverers[tbl.root_t0][..rho as usize] {
            f.set_bit((v16 - 1) as usize);
        }
        for &v16 in &tbl.coverers[t1][..sigma as usize] {
            f.set_bit((v16 - 1) as usize);
        }
        if let Some((t2, _)) =
            PrimeTables::pick_mrv_time_raw(tbl.all_times, &tbl.time_cands, cov, f)
        {
            self.o5_t2 = t2;
            for (i, &v16) in tbl.coverers[t2].iter().enumerate() {
                self.o5_rank2[(v16 - 1) as usize] = i as u16;
            }
        }
    }

    /// O4 cut: canonical key `(rho, sigma)`. Returns `true` if `chosen[0..depth]` is non-canonical.
    #[inline]
    fn o4_cut(tbl: &PrimeTables<M>, chosen: &[u32], full: bool) -> bool {
        let depth = chosen.len();
        if depth < 3 || tbl.root_t0 == usize::MAX {
            return false;
        }
        let rho = tbl.root_rank[(chosen[1] - 1) as usize] as usize;
        if rho >= tbl.rank1.len() {
            return false;
        }
        let rk1 = &tbl.rank1[rho];
        let sigma = rk1[(chosen[2] - 1) as usize];
        if sigma == u16::MAX {
            return false;
        }
        let h = tbl.h;
        let r_rho_i = (chosen[1] - 1) as usize;
        let lo = if full { 0 } else { depth - 1 };
        let new_v = chosen[lo];
        let mut pre = M::zero();
        for &v in chosen {
            pre.set_bit((v - 1) as usize);
        }
        for si in 0..depth {
            let s = chosen[si];
            if s == 1 {
                continue;
            }
            let s_i = (s - 1) as usize;
            let b1_i = (tbl.prod[s_i * h + r_rho_i] - 1) as usize;
            if !pre.get_bit(b1_i) {
                continue;
            }
            let bnew = !full && si < lo && (b1_i + 1) as u32 == new_v;
            let a_lo = if full || si >= lo || bnew { 0 } else { lo };
            let row_s = s_i * h;
            for &a in &chosen[a_lo..depth] {
                let q_i = (tbl.ratio[row_s + (a - 1) as usize] - 1) as usize;
                if rk1[q_i] < sigma {
                    return true;
                }
            }
        }
        false
    }

    /// O5 cut: canonical key `(rho, sigma, tau, sorted)`. Returns `true` if `chosen` is non-canonical.
    #[inline]
    fn o5_cut(&mut self, tbl: &PrimeTables<M>, chosen: &[u32], full: bool) -> bool {
        let depth = chosen.len();
        if depth < 4 || tbl.root_t0 == usize::MAX {
            return false;
        }
        let rho = tbl.root_rank[(chosen[1] - 1) as usize];
        if (rho as usize) >= tbl.rank1.len() {
            return false;
        }
        let sigma = tbl.rank1[rho as usize][(chosen[2] - 1) as usize];
        if sigma == u16::MAX {
            return false;
        }
        self.ensure_o5(tbl, rho, sigma);
        let rk2 = &self.o5_rank2;
        let tau = rk2[(chosen[3] - 1) as usize];
        if tau == u16::MAX {
            return false;
        }
        let h = tbl.h;
        let r_rho_i = (chosen[1] - 1) as usize;
        let s_sig_i = (chosen[2] - 1) as usize;
        let lo = if full { 0 } else { depth - 1 };
        let new_v = chosen[lo];
        let mut pre = M::zero();
        for &v in chosen {
            pre.set_bit((v - 1) as usize);
        }
        for si in 0..depth {
            let s = chosen[si];
            if s == 1 {
                continue;
            }
            let s_i = (s - 1) as usize;
            let b1_i = (tbl.prod[s_i * h + r_rho_i] - 1) as usize;
            if !pre.get_bit(b1_i) {
                continue;
            }
            let b2_i = (tbl.prod[s_i * h + s_sig_i] - 1) as usize;
            if !pre.get_bit(b2_i) {
                continue;
            }
            let bnew = !full
                && si < lo
                && ((b1_i + 1) as u32 == new_v || (b2_i + 1) as u32 == new_v);
            let a_lo = if full || si >= lo || bnew { 0 } else { lo };
            let row_s = s_i * h;
            for &a in &chosen[a_lo..depth] {
                let q_i = (tbl.ratio[row_s + (a - 1) as usize] - 1) as usize;
                if rk2[q_i] < tau {
                    return true;
                }
            }
        }
        false
    }

    /// Sound O4 forbid propagation: clears candidates from `cand` that would violate O4.
    #[inline]
    fn apply_o4_forb(tbl: &PrimeTables<M>, chosen: &[u32], full: bool, cand: &mut M) {
        let depth = chosen.len();
        if depth < 3 || tbl.root_t0 == usize::MAX {
            return;
        }
        let rho = tbl.root_rank[(chosen[1] - 1) as usize] as usize;
        if rho >= tbl.rank1.len() || rho >= tbl.tau1_time.len() {
            return;
        }
        let t1 = tbl.tau1_time[rho];
        if t1 == usize::MAX {
            return;
        }
        let rk1 = &tbl.rank1[rho];
        let sigma = rk1[(chosen[2] - 1) as usize];
        if sigma == 0 || sigma == u16::MAX {
            return;
        }
        let s_less = &tbl.coverers[t1][..sigma as usize];
        let h = tbl.h;
        let r_rho_i = (chosen[1] - 1) as usize;
        let lo = if full { 0 } else { depth - 1 };
        let new_v = chosen[lo];
        let new_i = (new_v - 1) as usize;
        let mut pre = M::zero();
        for &v in chosen {
            pre.set_bit((v - 1) as usize);
        }
        for si in 0..depth {
            let s = chosen[si];
            if s == 1 {
                continue;
            }
            let s_i = (s - 1) as usize;
            let row_s = s_i * h;
            let b1_i = (tbl.prod[row_s + r_rho_i] - 1) as usize;
            if pre.get_bit(b1_i) {
                if full || si >= lo || (b1_i + 1) as u32 == new_v {
                    for &w16 in s_less {
                        cand.clear_bit((tbl.prod[row_s + (w16 - 1) as usize] - 1) as usize);
                    }
                }
            } else if full || si >= lo {
                if chosen.iter().any(|&a| rk1[(tbl.ratio[row_s + (a - 1) as usize] - 1) as usize] < sigma) {
                    cand.clear_bit(b1_i);
                }
            } else if rk1[(tbl.ratio[row_s + new_i] - 1) as usize] < sigma {
                cand.clear_bit(b1_i);
            }
        }
        let row_rr = r_rho_i * h;
        if full {
            for &b in chosen {
                let x = tbl.ratio[row_rr + (b - 1) as usize];
                if x > 1 {
                    let x_i = (x - 1) as usize;
                    let row_x = x_i * h;
                    if chosen.iter().any(|&a| rk1[(tbl.ratio[row_x + (a - 1) as usize] - 1) as usize] < sigma) {
                        cand.clear_bit(x_i);
                    }
                }
            }
        } else {
            let x_new = tbl.ratio[row_rr + new_i];
            if x_new > 1 {
                let x_i = (x_new - 1) as usize;
                let row_x = x_i * h;
                if chosen.iter().any(|&a| rk1[(tbl.ratio[row_x + (a - 1) as usize] - 1) as usize] < sigma) {
                    cand.clear_bit(x_i);
                }
            }
            for &b in &chosen[..lo] {
                let x = tbl.ratio[row_rr + (b - 1) as usize];
                if x > 1 {
                    let x_i = (x - 1) as usize;
                    if rk1[(tbl.ratio[x_i * h + new_i] - 1) as usize] < sigma {
                        cand.clear_bit(x_i);
                    }
                }
            }
        }
    }

    /// Sound O5 forbid propagation: clears candidates from `cand` that would violate O5.
    #[inline]
    fn apply_o5_forb(&mut self, tbl: &PrimeTables<M>, chosen: &[u32], full: bool, cand: &mut M) {
        let depth = chosen.len();
        if depth < 4 || tbl.root_t0 == usize::MAX {
            return;
        }
        let rho = tbl.root_rank[(chosen[1] - 1) as usize];
        if (rho as usize) >= tbl.rank1.len() {
            return;
        }
        let sigma = tbl.rank1[rho as usize][(chosen[2] - 1) as usize];
        if sigma == u16::MAX {
            return;
        }
        self.ensure_o5(tbl, rho, sigma);
        if self.o5_t2 == usize::MAX {
            return;
        }
        let rk2 = &self.o5_rank2;
        let tau = rk2[(chosen[3] - 1) as usize];
        if tau == 0 || tau == u16::MAX {
            return;
        }
        let t_less = &tbl.coverers[self.o5_t2][..tau as usize];
        let h = tbl.h;
        let r_rho_i = (chosen[1] - 1) as usize;
        let s_sig_i = (chosen[2] - 1) as usize;
        let lo = if full { 0 } else { depth - 1 };
        let new_v = chosen[lo];
        let new_i = (new_v - 1) as usize;
        let mut pre = M::zero();
        for &v in chosen {
            pre.set_bit((v - 1) as usize);
        }
        for si in 0..depth {
            let s = chosen[si];
            if s == 1 {
                continue;
            }
            let s_i = (s - 1) as usize;
            let row_s = s_i * h;
            let b1_i = (tbl.prod[row_s + r_rho_i] - 1) as usize;
            let b2_i = (tbl.prod[row_s + s_sig_i] - 1) as usize;
            let hb1 = pre.get_bit(b1_i);
            let hb2 = pre.get_bit(b2_i);
            if hb1 && hb2 {
                if full || si >= lo || (b1_i + 1) as u32 == new_v || (b2_i + 1) as u32 == new_v {
                    for &w16 in t_less {
                        cand.clear_bit((tbl.prod[row_s + (w16 - 1) as usize] - 1) as usize);
                    }
                }
            } else if hb1 {
                if full || si >= lo || (b1_i + 1) as u32 == new_v {
                    if chosen.iter().any(|&a| rk2[(tbl.ratio[row_s + (a - 1) as usize] - 1) as usize] < tau) {
                        cand.clear_bit(b2_i);
                    }
                } else if rk2[(tbl.ratio[row_s + new_i] - 1) as usize] < tau {
                    cand.clear_bit(b2_i);
                }
            } else if hb2 {
                if full || si >= lo || (b2_i + 1) as u32 == new_v {
                    if chosen.iter().any(|&a| rk2[(tbl.ratio[row_s + (a - 1) as usize] - 1) as usize] < tau) {
                        cand.clear_bit(b1_i);
                    }
                } else if rk2[(tbl.ratio[row_s + new_i] - 1) as usize] < tau {
                    cand.clear_bit(b1_i);
                }
            }
        }
        let row_rr = r_rho_i * h;
        for (bi, &b) in chosen.iter().enumerate() {
            let x = tbl.ratio[row_rr + (b - 1) as usize];
            if x <= 1 {
                continue;
            }
            let x_i = (x - 1) as usize;
            let row_x = x_i * h;
            let b2_i = (tbl.prod[row_x + s_sig_i] - 1) as usize;
            if pre.get_bit(b2_i) {
                if full || bi >= lo || (b2_i + 1) as u32 == new_v {
                    if chosen.iter().any(|&a| rk2[(tbl.ratio[row_x + (a - 1) as usize] - 1) as usize] < tau) {
                        cand.clear_bit(x_i);
                    }
                } else if rk2[(tbl.ratio[row_x + new_i] - 1) as usize] < tau {
                    cand.clear_bit(x_i);
                }
            }
        }
    }

    /// Exact leaf dedupe under O5 canonical key `(rho, sigma, tau, sorted_tuple)`.
    /// Keeps `sorted` (already sorted, 1-based, containing `1`) iff its key is minimal
    /// among all copies `s^{-1} * sorted` for `s in sorted`.
    #[inline]
    fn leaf_is_canonical_o5(&mut self, tbl: &PrimeTables<M>, sorted: &[u32]) -> bool {
        let len = sorted.len();
        if len <= 1 || tbl.root_t0 == usize::MAX {
            return true;
        }
        let h = tbl.h;
        let mut rho = u16::MAX;
        for &v in sorted {
            rho = rho.min(tbl.root_rank[(v - 1) as usize]);
        }
        let mut st = u16::MAX;
        let mut tt = u16::MAX;
        if (rho as usize) < tbl.rank1.len() {
            let rk1 = &tbl.rank1[rho as usize];
            for &v in sorted {
                st = st.min(rk1[(v - 1) as usize]);
            }
            if st != u16::MAX {
                self.ensure_o5(tbl, rho, st);
                let rk2 = &self.o5_rank2;
                for &v in sorted {
                    tt = tt.min(rk2[(v - 1) as usize]);
                }
            }
        }
        let mut u = [0u32; MAX_N];
        for &s in sorted {
            if s == 1 {
                continue;
            }
            let row_s = ((s - 1) as usize) * h;
            let mut ru = u16::MAX;
            for i in 0..len {
                let y = tbl.ratio[row_s + (sorted[i] - 1) as usize];
                u[i] = y as u32;
                ru = ru.min(tbl.root_rank[(y - 1) as usize]);
            }
            if ru < rho {
                return false;
            }
            if ru == rho {
                if (rho as usize) < tbl.rank1.len() {
                    let rk1 = &tbl.rank1[rho as usize];
                    let mut su = u16::MAX;
                    for &y in &u[..len] {
                        su = su.min(rk1[(y - 1) as usize]);
                    }
                    if su < st {
                        return false;
                    }
                    if su > st {
                        continue;
                    }
                    if st != u16::MAX {
                        let rk2 = &self.o5_rank2;
                        let mut tu = u16::MAX;
                        for &y in &u[..len] {
                            tu = tu.min(rk2[(y - 1) as usize]);
                        }
                        if tu < tt {
                            return false;
                        }
                        if tu > tt {
                            continue;
                        }
                    }
                }
                u[..len].sort_unstable();
                if u[..len] < *sorted {
                    return false;
                }
            }
        }
        true
    }
}

// ============================================================================
// SIMD Weighted-Gain (B)/(E) Pruning (ARM64 NEON + x86-64 AVX2 + Scalar)
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
enum WGainOutcome {
    Keep,
    Pruned,
    Eliminated,
}

/// Zero-allocation per-worker scratch buffers for nibble-LUT SIMD weighted-gain `(B)/(E)` pruning.
struct WGainSimdScratch {
    w_u16: [u16; 640],
    gains_u16: [u16; 640],
    active_blks: [u8; 40],
    active_blk_masks: [u16; 40],
    u8_row_offs: [usize; 160],
    lut_u8: [[u8; 16]; 160],
    u16_row_offs: [usize; 160],
    lut_lo: [[u8; 16]; 160],
    lut_hi: [[u8; 16]; 160],
}

impl WGainSimdScratch {
    fn new() -> Self {
        Self {
            w_u16: [0; 640],
            gains_u16: [0; 640],
            active_blks: [0; 40],
            active_blk_masks: [0; 40],
            u8_row_offs: [0; 160],
            lut_u8: [[0; 16]; 160],
            u16_row_offs: [0; 160],
            lut_lo: [[0; 16]; 160],
            lut_hi: [[0; 16]; 160],
        }
    }

    #[inline(always)]
    fn build_lut_u8(w0: u8, w1: u8, w2: u8, w3: u8, out: &mut [u8; 16]) {
        let w01 = w0.wrapping_add(w1);
        out[0] = 0;
        out[1] = w0;
        out[2] = w1;
        out[3] = w01;
        out[4] = w2;
        out[5] = w0.wrapping_add(w2);
        out[6] = w1.wrapping_add(w2);
        out[7] = w01.wrapping_add(w2);
        for i in 0..8 {
            out[8 + i] = out[i].wrapping_add(w3);
        }
    }

    #[inline(always)]
    fn build_lut_u16(w0: u16, w1: u16, w2: u16, w3: u16, lo: &mut [u8; 16], hi: &mut [u8; 16]) {
        let w01 = w0.wrapping_add(w1);
        let base: [u16; 8] = [
            0,
            w0,
            w1,
            w01,
            w2,
            w0.wrapping_add(w2),
            w1.wrapping_add(w2),
            w01.wrapping_add(w2),
        ];
        for i in 0..8 {
            let v0 = base[i];
            lo[i] = v0 as u8;
            hi[i] = (v0 >> 8) as u8;
            let v1 = v0.wrapping_add(w3);
            lo[8 + i] = v1 as u8;
            hi[8 + i] = (v1 >> 8) as u8;
        }
    }

    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    #[inline]
    unsafe fn eval_gains_neon(
        &mut self,
        mask_nibs: &[u8],
        n_u8: usize,
        n_u16: usize,
        n_blks: usize,
        accumulate: bool,
    ) {
        use std::arch::aarch64::*;
        const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
        const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
        unsafe {
            let mask_ptr = mask_nibs.as_ptr();
            let out_ptr = self.gains_u16.as_mut_ptr();
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());

            let mut bi = 0usize;
            while bi + 3 < n_blks {
                let b0 = (*self.active_blks.get_unchecked(bi) as usize) << 4;
                let b1 = (*self.active_blks.get_unchecked(bi + 1) as usize) << 4;
                let b2 = (*self.active_blks.get_unchecked(bi + 2) as usize) << 4;
                let b3 = (*self.active_blks.get_unchecked(bi + 3) as usize) << 4;
                let (mut a0l, mut a0h, mut a1l, mut a1h, mut a2l, mut a2h, mut a3l, mut a3h) =
                    if accumulate {
                        (
                            vld1q_u16(out_ptr.add(b0)),
                            vld1q_u16(out_ptr.add(b0 + 8)),
                            vld1q_u16(out_ptr.add(b1)),
                            vld1q_u16(out_ptr.add(b1 + 8)),
                            vld1q_u16(out_ptr.add(b2)),
                            vld1q_u16(out_ptr.add(b2 + 8)),
                            vld1q_u16(out_ptr.add(b3)),
                            vld1q_u16(out_ptr.add(b3 + 8)),
                        )
                    } else {
                        (
                            vdupq_n_u16(0),
                            vdupq_n_u16(0),
                            vdupq_n_u16(0),
                            vdupq_n_u16(0),
                            vdupq_n_u16(0),
                            vdupq_n_u16(0),
                            vdupq_n_u16(0),
                            vdupq_n_u16(0),
                        )
                    };
                for a in 0..n_u8 {
                    let tlut = vld1q_u8(self.lut_u8.get_unchecked(a).as_ptr());
                    let row = mask_ptr.add(*self.u8_row_offs.get_unchecked(a));
                    let g0 = vqtbl1q_u8(tlut, vld1q_u8(row.add(b0)));
                    let g1 = vqtbl1q_u8(tlut, vld1q_u8(row.add(b1)));
                    let g2 = vqtbl1q_u8(tlut, vld1q_u8(row.add(b2)));
                    let g3 = vqtbl1q_u8(tlut, vld1q_u8(row.add(b3)));
                    a0l = vaddw_u8(a0l, vget_low_u8(g0));
                    a0h = vaddw_high_u8(a0h, g0);
                    a1l = vaddw_u8(a1l, vget_low_u8(g1));
                    a1h = vaddw_high_u8(a1h, g1);
                    a2l = vaddw_u8(a2l, vget_low_u8(g2));
                    a2h = vaddw_high_u8(a2h, g2);
                    a3l = vaddw_u8(a3l, vget_low_u8(g3));
                    a3h = vaddw_high_u8(a3h, g3);
                }
                for a in 0..n_u16 {
                    let tlo = vld1q_u8(self.lut_lo.get_unchecked(a).as_ptr());
                    let thi = vld1q_u8(self.lut_hi.get_unchecked(a).as_ptr());
                    let row = mask_ptr.add(*self.u16_row_offs.get_unchecked(a));
                    let i0 = vld1q_u8(row.add(b0));
                    let i1 = vld1q_u8(row.add(b1));
                    let i2 = vld1q_u8(row.add(b2));
                    let i3 = vld1q_u8(row.add(b3));
                    let lo0 = vqtbl1q_u8(tlo, i0);
                    let hi0 = vqtbl1q_u8(thi, i0);
                    let lo1 = vqtbl1q_u8(tlo, i1);
                    let hi1 = vqtbl1q_u8(thi, i1);
                    let lo2 = vqtbl1q_u8(tlo, i2);
                    let hi2 = vqtbl1q_u8(thi, i2);
                    let lo3 = vqtbl1q_u8(tlo, i3);
                    let hi3 = vqtbl1q_u8(thi, i3);
                    a0l = vaddq_u16(a0l, vreinterpretq_u16_u8(vzip1q_u8(lo0, hi0)));
                    a0h = vaddq_u16(a0h, vreinterpretq_u16_u8(vzip2q_u8(lo0, hi0)));
                    a1l = vaddq_u16(a1l, vreinterpretq_u16_u8(vzip1q_u8(lo1, hi1)));
                    a1h = vaddq_u16(a1h, vreinterpretq_u16_u8(vzip2q_u8(lo1, hi1)));
                    a2l = vaddq_u16(a2l, vreinterpretq_u16_u8(vzip1q_u8(lo2, hi2)));
                    a2h = vaddq_u16(a2h, vreinterpretq_u16_u8(vzip2q_u8(lo2, hi2)));
                    a3l = vaddq_u16(a3l, vreinterpretq_u16_u8(vzip1q_u8(lo3, hi3)));
                    a3h = vaddq_u16(a3h, vreinterpretq_u16_u8(vzip2q_u8(lo3, hi3)));
                }
                let m0 = vdupq_n_u16(*self.active_blk_masks.get_unchecked(bi));
                let m1 = vdupq_n_u16(*self.active_blk_masks.get_unchecked(bi + 1));
                let m2 = vdupq_n_u16(*self.active_blk_masks.get_unchecked(bi + 2));
                let m3 = vdupq_n_u16(*self.active_blk_masks.get_unchecked(bi + 3));
                vst1q_u16(out_ptr.add(b0), vandq_u16(a0l, vtstq_u16(m0, v_pow_lo)));
                vst1q_u16(out_ptr.add(b0 + 8), vandq_u16(a0h, vtstq_u16(m0, v_pow_hi)));
                vst1q_u16(out_ptr.add(b1), vandq_u16(a1l, vtstq_u16(m1, v_pow_lo)));
                vst1q_u16(out_ptr.add(b1 + 8), vandq_u16(a1h, vtstq_u16(m1, v_pow_hi)));
                vst1q_u16(out_ptr.add(b2), vandq_u16(a2l, vtstq_u16(m2, v_pow_lo)));
                vst1q_u16(out_ptr.add(b2 + 8), vandq_u16(a2h, vtstq_u16(m2, v_pow_hi)));
                vst1q_u16(out_ptr.add(b3), vandq_u16(a3l, vtstq_u16(m3, v_pow_lo)));
                vst1q_u16(out_ptr.add(b3 + 8), vandq_u16(a3h, vtstq_u16(m3, v_pow_hi)));
                bi += 4;
            }
            while bi < n_blks {
                let b0 = (*self.active_blks.get_unchecked(bi) as usize) << 4;
                let (mut a0l, mut a0h) = if accumulate {
                    (vld1q_u16(out_ptr.add(b0)), vld1q_u16(out_ptr.add(b0 + 8)))
                } else {
                    (vdupq_n_u16(0), vdupq_n_u16(0))
                };
                for a in 0..n_u8 {
                    let tlut = vld1q_u8(self.lut_u8.get_unchecked(a).as_ptr());
                    let row = mask_ptr.add(*self.u8_row_offs.get_unchecked(a));
                    let g0 = vqtbl1q_u8(tlut, vld1q_u8(row.add(b0)));
                    a0l = vaddw_u8(a0l, vget_low_u8(g0));
                    a0h = vaddw_high_u8(a0h, g0);
                }
                for a in 0..n_u16 {
                    let tlo = vld1q_u8(self.lut_lo.get_unchecked(a).as_ptr());
                    let thi = vld1q_u8(self.lut_hi.get_unchecked(a).as_ptr());
                    let row = mask_ptr.add(*self.u16_row_offs.get_unchecked(a));
                    let i0 = vld1q_u8(row.add(b0));
                    let lo0 = vqtbl1q_u8(tlo, i0);
                    let hi0 = vqtbl1q_u8(thi, i0);
                    a0l = vaddq_u16(a0l, vreinterpretq_u16_u8(vzip1q_u8(lo0, hi0)));
                    a0h = vaddq_u16(a0h, vreinterpretq_u16_u8(vzip2q_u8(lo0, hi0)));
                }
                let m0 = vdupq_n_u16(*self.active_blk_masks.get_unchecked(bi));
                vst1q_u16(out_ptr.add(b0), vandq_u16(a0l, vtstq_u16(m0, v_pow_lo)));
                vst1q_u16(out_ptr.add(b0 + 8), vandq_u16(a0h, vtstq_u16(m0, v_pow_hi)));
                bi += 1;
            }
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx2")]
    unsafe fn eval_gains_avx2(
        &mut self,
        mask_nibs: &[u8],
        n_u8: usize,
        n_u16: usize,
        n_blks: usize,
        accumulate: bool,
    ) {
        use std::arch::x86_64::*;
        const POW16: [u16; 16] = [
            1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768,
        ];
        unsafe {
            let mask_ptr = mask_nibs.as_ptr();
            let out_ptr = self.gains_u16.as_mut_ptr();
            let v_pow16 = _mm256_loadu_si256(POW16.as_ptr() as *const __m256i);
            let zero256 = _mm256_setzero_si256();

            let mut bi = 0usize;
            while bi + 1 < n_blks {
                let b0 = (*self.active_blks.get_unchecked(bi) as usize) << 4;
                let b1 = (*self.active_blks.get_unchecked(bi + 1) as usize) << 4;
                // Lane 0 of acc_lo = b0[0..8], Lane 1 of acc_lo = b1[0..8]
                // Lane 0 of acc_hi = b0[8..16], Lane 1 of acc_hi = b1[8..16]
                let (mut acc_lo, mut acc_hi) = if accumulate {
                    let g0 = _mm256_loadu_si256(out_ptr.add(b0) as *const __m256i);
                    let g1 = _mm256_loadu_si256(out_ptr.add(b1) as *const __m256i);
                    (
                        _mm256_permute2x128_si256::<0x20>(g0, g1),
                        _mm256_permute2x128_si256::<0x31>(g0, g1),
                    )
                } else {
                    (zero256, zero256)
                };
                for a in 0..n_u8 {
                    let tlut = _mm256_broadcastsi128_si256(_mm_loadu_si128(
                        self.lut_u8.get_unchecked(a).as_ptr() as *const __m128i,
                    ));
                    let row = mask_ptr.add(*self.u8_row_offs.get_unchecked(a));
                    let lo128 = _mm_loadu_si128(row.add(b0) as *const __m128i);
                    let hi128 = _mm_loadu_si128(row.add(b1) as *const __m128i);
                    let idx = _mm256_inserti128_si256(_mm256_castsi128_si256(lo128), hi128, 1);
                    let g = _mm256_shuffle_epi8(tlut, idx);
                    acc_lo = _mm256_add_epi16(acc_lo, _mm256_unpacklo_epi8(g, zero256));
                    acc_hi = _mm256_add_epi16(acc_hi, _mm256_unpackhi_epi8(g, zero256));
                }
                for a in 0..n_u16 {
                    let tlo = _mm256_broadcastsi128_si256(_mm_loadu_si128(
                        self.lut_lo.get_unchecked(a).as_ptr() as *const __m128i,
                    ));
                    let thi = _mm256_broadcastsi128_si256(_mm_loadu_si128(
                        self.lut_hi.get_unchecked(a).as_ptr() as *const __m128i,
                    ));
                    let row = mask_ptr.add(*self.u16_row_offs.get_unchecked(a));
                    let lo128 = _mm_loadu_si128(row.add(b0) as *const __m128i);
                    let hi128 = _mm_loadu_si128(row.add(b1) as *const __m128i);
                    let idx = _mm256_inserti128_si256(_mm256_castsi128_si256(lo128), hi128, 1);
                    let lo = _mm256_shuffle_epi8(tlo, idx);
                    let hi = _mm256_shuffle_epi8(thi, idx);
                    acc_lo = _mm256_add_epi16(acc_lo, _mm256_unpacklo_epi8(lo, hi));
                    acc_hi = _mm256_add_epi16(acc_hi, _mm256_unpackhi_epi8(lo, hi));
                }
                let am0 = _mm256_set1_epi16(*self.active_blk_masks.get_unchecked(bi) as i16);
                let mask0 = _mm256_cmpeq_epi16(_mm256_and_si256(am0, v_pow16), v_pow16);
                let am1 = _mm256_set1_epi16(*self.active_blk_masks.get_unchecked(bi + 1) as i16);
                let mask1 = _mm256_cmpeq_epi16(_mm256_and_si256(am1, v_pow16), v_pow16);
                let g0 = _mm256_and_si256(_mm256_permute2x128_si256::<0x20>(acc_lo, acc_hi), mask0);
                let g1 = _mm256_and_si256(_mm256_permute2x128_si256::<0x31>(acc_lo, acc_hi), mask1);
                _mm256_storeu_si256(out_ptr.add(b0) as *mut __m256i, g0);
                _mm256_storeu_si256(out_ptr.add(b1) as *mut __m256i, g1);
                bi += 2;
            }
            if bi < n_blks {
                let b0 = (*self.active_blks.get_unchecked(bi) as usize) << 4;
                let mut acc = if accumulate {
                    _mm256_loadu_si256(out_ptr.add(b0) as *const __m256i)
                } else {
                    zero256
                };
                for a in 0..n_u8 {
                    let tlut = _mm_loadu_si128(
                        self.lut_u8.get_unchecked(a).as_ptr() as *const __m128i,
                    );
                    let row = mask_ptr.add(*self.u8_row_offs.get_unchecked(a));
                    let idx = _mm_loadu_si128(row.add(b0) as *const __m128i);
                    let g = _mm_shuffle_epi8(tlut, idx);
                    acc = _mm256_add_epi16(acc, _mm256_cvtepu8_epi16(g));
                }
                for a in 0..n_u16 {
                    let tlo = _mm_loadu_si128(
                        self.lut_lo.get_unchecked(a).as_ptr() as *const __m128i,
                    );
                    let thi = _mm_loadu_si128(
                        self.lut_hi.get_unchecked(a).as_ptr() as *const __m128i,
                    );
                    let row = mask_ptr.add(*self.u16_row_offs.get_unchecked(a));
                    let idx = _mm_loadu_si128(row.add(b0) as *const __m128i);
                    let lo = _mm_shuffle_epi8(tlo, idx);
                    let hi = _mm_shuffle_epi8(thi, idx);
                    let v_lo = _mm_unpacklo_epi8(lo, hi);
                    let v_hi = _mm_unpackhi_epi8(lo, hi);
                    let v256 = _mm256_inserti128_si256(_mm256_castsi128_si256(v_lo), v_hi, 1);
                    acc = _mm256_add_epi16(acc, v256);
                }
                let am0 = _mm256_set1_epi16(*self.active_blk_masks.get_unchecked(bi) as i16);
                let mask0 = _mm256_cmpeq_epi16(_mm256_and_si256(am0, v_pow16), v_pow16);
                _mm256_storeu_si256(out_ptr.add(b0) as *mut __m256i, _mm256_and_si256(acc, mask0));
            }
        }
    }

    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    #[inline]
    fn eval_gains_scalar(
        &mut self,
        mask_nibs: &[u8],
        n_u8: usize,
        n_u16: usize,
        n_blks: usize,
        accumulate: bool,
    ) {
        for bi in 0..n_blks {
            let base = (self.active_blks[bi] as usize) << 4;
            let amask = self.active_blk_masks[bi];
            if !accumulate {
                self.gains_u16[base..base + 16].fill(0);
            }
            for a in 0..n_u8 {
                let row = &mask_nibs[self.u8_row_offs[a] + base..];
                let lut = &self.lut_u8[a];
                for r in 0..16 {
                    self.gains_u16[base + r] =
                        self.gains_u16[base + r].wrapping_add(lut[row[r] as usize] as u16);
                }
            }
            for a in 0..n_u16 {
                let row = &mask_nibs[self.u16_row_offs[a] + base..];
                let llo = &self.lut_lo[a];
                let lhi = &self.lut_hi[a];
                for r in 0..16 {
                    let idx = row[r] as usize;
                    let v = (llo[idx] as u16) | ((lhi[idx] as u16) << 8);
                    self.gains_u16[base + r] = self.gains_u16[base + r].wrapping_add(v);
                }
            }
            for r in 0..16 {
                if ((amask >> r) & 1) == 0 {
                    self.gains_u16[base + r] = 0;
                }
            }
        }
    }

    #[inline(always)]
    fn eval_gains(
        &mut self,
        mask_nibs: &[u8],
        n_u8: usize,
        n_u16: usize,
        n_blks: usize,
        accumulate: bool,
    ) {
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        unsafe {
            self.eval_gains_neon(mask_nibs, n_u8, n_u16, n_blks, accumulate);
        }
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("avx2") {
                unsafe {
                    self.eval_gains_avx2(mask_nibs, n_u8, n_u16, n_blks, accumulate);
                }
            } else {
                self.eval_gains_scalar(mask_nibs, n_u8, n_u16, n_blks, accumulate);
            }
        }
        #[cfg(not(any(
            all(target_arch = "aarch64", target_endian = "little"),
            target_arch = "x86_64"
        )))]
        {
            self.eval_gains_scalar(mask_nibs, n_u8, n_u16, n_blks, accumulate);
        }
    }

    /// Runs adaptive multi-round subgradient weighted-gain `(B)/(E)` pruning using
    /// SIMD nibble-LUT evaluation (NEON on ARM64, AVX2 on x86-64).
    #[inline]
    fn prune<M: BitMask>(
        &mut self,
        tbl: &PrimeTables<M>,
        uncov: M,
        cand: &mut M,
        rem: usize,
        mut total_w: u64,
    ) -> WGainOutcome {
        // 1. Collect active 16-candidate blocks from `cand`
        let mut n_act_blks = 0usize;
        for blk in 0..tbl.n_blks {
            let m = cand.get_u16_chunk(blk);
            if m != 0 {
                self.active_blks[n_act_blks] = blk as u8;
                self.active_blk_masks[n_act_blks] = m;
                n_act_blks += 1;
            }
        }
        if n_act_blks == 0 {
            return WGainOutcome::Pruned;
        }

        // 2. Build round-0 nibble LUTs (split into 8-bit fast path vs 16-bit path)
        let mut n_u8 = 0usize;
        let mut n_u16 = 0usize;
        let n_v_pad = tbl.n_v_pad;
        for nib in 0..tbl.n_nibs {
            let um = uncov.get_nib(nib);
            if um == 0 {
                continue;
            }
            let t0 = nib << 2;
            let w0 = if (um & 1) != 0 { self.w_u16[t0] } else { 0 };
            let w1 = if (um & 2) != 0 { self.w_u16[t0 + 1] } else { 0 };
            let w2 = if (um & 4) != 0 { self.w_u16[t0 + 2] } else { 0 };
            let w3 = if (um & 8) != 0 { self.w_u16[t0 + 3] } else { 0 };
            let sum4 = (w0 as u32) + (w1 as u32) + (w2 as u32) + (w3 as u32);
            if sum4 <= 255 {
                self.u8_row_offs[n_u8] = nib * n_v_pad;
                Self::build_lut_u8(w0 as u8, w1 as u8, w2 as u8, w3 as u8, &mut self.lut_u8[n_u8]);
                n_u8 += 1;
            } else {
                self.u16_row_offs[n_u16] = nib * n_v_pad;
                Self::build_lut_u16(
                    w0,
                    w1,
                    w2,
                    w3,
                    &mut self.lut_lo[n_u16],
                    &mut self.lut_hi[n_u16],
                );
                n_u16 += 1;
            }
        }

        // 3. Evaluate round-0 gains across all active blocks via SIMD
        self.eval_gains(&tbl.mask_nibs, n_u8, n_u16, n_act_blks, false);

        let mut max_rounds: usize = if rem >= 3 { 7 } else { 3 };

        for round in 0..max_rounds {
            // Find top-`rem` candidates across active blocks (with NEON block-max skip on aarch64)
            let mut top_wg = [0u16; MAX_N];
            let mut top_xi = [0usize; MAX_N];
            let mut kth = 0u16;
            for bi in 0..n_act_blks {
                let base = (self.active_blks[bi] as usize) << 4;
                #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
                if kth > 0 {
                    use std::arch::aarch64::*;
                    let bmax = unsafe {
                        let ptr = self.gains_u16.as_ptr().add(base);
                        let v0 = vld1q_u16(ptr);
                        let v1 = vld1q_u16(ptr.add(8));
                        vmaxvq_u16(vmaxq_u16(v0, v1))
                    };
                    if bmax <= kth {
                        continue;
                    }
                }
                let mut m = self.active_blk_masks[bi];
                while m != 0 {
                    let lane = m.trailing_zeros() as usize;
                    m &= m - 1;
                    let xi = base + lane;
                    let w = self.gains_u16[xi];
                    if w > kth {
                        let mut pos = rem - 1;
                        while pos > 0 && w > top_wg[pos - 1] {
                            top_wg[pos] = top_wg[pos - 1];
                            top_xi[pos] = top_xi[pos - 1];
                            pos -= 1;
                        }
                        top_wg[pos] = w;
                        top_xi[pos] = xi;
                        kth = top_wg[rem - 1];
                    }
                }
            }

            let mut top_w_sum = 0u64;
            for k in 0..rem {
                top_w_sum += top_wg[k] as u64;
            }
            if top_w_sum < total_w {
                return WGainOutcome::Pruned;
            }

            // Rule (E): eliminate any candidate xi with gain[xi] + top_{rem-1} < total_w
            let top_rm1_sum = top_w_sum - (top_wg[rem - 1] as u64);
            let min_need = total_w.saturating_sub(top_rm1_sum);
            if min_need > 0 {
                let min_need_u16 = min_need.min(u16::MAX as u64) as u16;
                let mut eliminated = false;
                #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
                {
                    use std::arch::aarch64::*;
                    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
                    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
                    unsafe {
                        let v_min = vdupq_n_u16(min_need_u16);
                        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
                        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
                        let ptr_base = self.gains_u16.as_ptr();
                        for bi in 0..n_act_blks {
                            let blk = *self.active_blks.get_unchecked(bi) as usize;
                            let base = blk << 4;
                            let amask = *self.active_blk_masks.get_unchecked(bi);
                            let c_lo = vcltq_u16(vld1q_u16(ptr_base.add(base)), v_min);
                            let c_hi = vcltq_u16(vld1q_u16(ptr_base.add(base + 8)), v_min);
                            let kill = (vaddvq_u16(vandq_u16(c_lo, v_pow_lo))
                                | vaddvq_u16(vandq_u16(c_hi, v_pow_hi)))
                                & amask;
                            if kill != 0 {
                                cand.clear_u16_chunk(blk, kill);
                                eliminated = true;
                            }
                        }
                    }
                }
                #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
                {
                    for bi in 0..n_act_blks {
                        let blk = self.active_blks[bi] as usize;
                        let base = blk << 4;
                        let mut m = self.active_blk_masks[bi];
                        let mut kill = 0u16;
                        while m != 0 {
                            let lane = m.trailing_zeros() as usize;
                            m &= m - 1;
                            if self.gains_u16[base + lane] < min_need_u16 {
                                kill |= 1u16 << lane;
                            }
                        }
                        if kill != 0 {
                            cand.clear_u16_chunk(blk, kill);
                            eliminated = true;
                        }
                    }
                }
                if eliminated {
                    return WGainOutcome::Eliminated;
                }
            }

            let gap = top_w_sum - total_w;
            // Adaptive round budget from round-0 slack: avoid wasting 6 subgradient rounds
            // on loose nodes where LP slack is huge.
            if round == 0 {
                if gap * 3 > total_w {
                    break;
                } else if gap * 7 > total_w {
                    max_rounds = max_rounds.min(3);
                }
            }
            if round + 1 >= max_rounds {
                break;
            }

            // Primal feasibility check on top `rem` candidates
            let mut top_cov = M::zero();
            for k in 0..rem {
                top_cov = top_cov.or(tbl.cov[top_xi[k]]);
            }
            let missed = uncov.and_not(top_cov);
            if missed.is_zero() {
                break;
            }

            let missed_cnt = missed.count_ones() as u64;
            let raw_delta = (gap * 3) / (2 * missed_cnt) + 1;
            // Strict u16 overflow guard: ensure max gain never exceeds 65000
            let max_hit = missed_cnt.min(tbl.max_cov_deg as u64).max(1);
            let headroom = 65000u64.saturating_sub(top_wg[0] as u64);
            let max_safe_delta = headroom / max_hit;
            if max_safe_delta == 0 {
                break;
            }
            let delta = raw_delta.min(max_safe_delta).min(8192) as u16;
            total_w += (delta as u64) * missed_cnt;

            // Build incremental delta LUTs ONLY for nibbles containing `missed` bits
            let mut d_u8 = 0usize;
            let mut d_u16 = 0usize;
            for nib in 0..tbl.n_nibs {
                let mm = missed.get_nib(nib);
                if mm == 0 {
                    continue;
                }
                let d0 = if (mm & 1) != 0 { delta } else { 0 };
                let d1 = if (mm & 2) != 0 { delta } else { 0 };
                let d2 = if (mm & 4) != 0 { delta } else { 0 };
                let d3 = if (mm & 8) != 0 { delta } else { 0 };
                let sum4 = (d0 as u32) + (d1 as u32) + (d2 as u32) + (d3 as u32);
                if sum4 <= 255 {
                    self.u8_row_offs[d_u8] = nib * n_v_pad;
                    Self::build_lut_u8(d0 as u8, d1 as u8, d2 as u8, d3 as u8, &mut self.lut_u8[d_u8]);
                    d_u8 += 1;
                } else {
                    self.u16_row_offs[d_u16] = nib * n_v_pad;
                    Self::build_lut_u16(
                        d0,
                        d1,
                        d2,
                        d3,
                        &mut self.lut_lo[d_u16],
                        &mut self.lut_hi[d_u16],
                    );
                    d_u16 += 1;
                }
            }

            // Incremental SIMD accumulate into `gains_u16`
            self.eval_gains(&tbl.mask_nibs, d_u8, d_u16, n_act_blks, true);
        }

        WGainOutcome::Keep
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

/// Precomputed odd-time coverage columns for a full lift `m -> 2m` (even `m`).
///
/// For each folded residue `x in 1..=m`, stores two bitmasks per 64-time block:
/// `pairs[b][x][0]` for polarity 0 (`x`) and `pairs[b][x][1]` for polarity 1 (`m - x`).
/// Shared read-only across worker threads; falls back to `generate_full_lifts_ge2` when
/// `m > 2048` (or `n < 3` / odd `m`).
struct OddTimeColumns {
    m: u32,
    n: usize,
    pairs: Vec<Vec<[u64; 2]>>,
}

impl OddTimeColumns {
    fn new(n: usize, m: u32) -> Self {
        let len = (m / 2) as usize;
        let mut pairs = Vec::new();
        if m <= 2048 && (m & 1) == 0 && n >= 3 {
            let two_m = 2 * m;
            let th = (two_m - 1) / (n as u32 + 1);
            let hi_th = m - th;
            for start in (0..len).step_by(64) {
                let mut block = vec![[0u64; 2]; m as usize + 1];
                let count = 64.min(len - start);
                let t0 = 2 * start as u32 + 1;
                for x in 1..=m {
                    let mut r = (t0 * x) % two_m;
                    let step = {
                        let s = x + x;
                        if s >= two_m { s - two_m } else { s }
                    };
                    let mut c0 = 0u64;
                    let mut c1 = 0u64;
                    for j in 0..count {
                        let d = r.min(two_m - r);
                        if d <= th {
                            c0 |= 1u64 << j;
                        } else if d >= hi_th {
                            c1 |= 1u64 << j;
                        }
                        r += step;
                        if r >= two_m {
                            r -= two_m;
                        }
                    }
                    block[x as usize] = [c0, c1];
                }
                pairs.push(block);
            }
        }
        Self { m, n, pairs }
    }

    fn run_bits<const T: usize>(
        &self,
        w: &[u32],
        mut on_lift: impl FnMut(&[u32]) -> bool,
    ) -> bool {
        let n = self.n;
        let m = self.m;
        let len = (m / 2) as usize;
        let n_blocks = self.pairs.len();
        let mut cov0 = [[0u64; T]; MAX_N];
        let mut cov1 = [[0u64; T]; MAX_N];
        let mut uncov = [0u64; T];
        for (b, col) in self.pairs.iter().enumerate() {
            uncov[b] = u64::MAX >> 64usize.saturating_sub(len - 64 * b);
            for (i, &x) in w.iter().enumerate() {
                let [a, c] = col[x as usize];
                cov0[i][b] = a;
                cov1[i][b] = c;
            }
        }
        let mut assigned = 0u32;
        // u = 1 + M unit-orbit symmetry (valid for even M): fix first odd coordinate to bit 0
        if let Some(i) = w.iter().position(|&v| (v & 1) == 1) {
            assigned = 1u32 << i;
            for b in 0..n_blocks {
                uncov[b] &= !cov0[i][b];
            }
        }

        #[allow(clippy::too_many_arguments)]
        fn dfs<const T: usize>(
            n: usize,
            m: u32,
            w: &[u32],
            cov0: &[[u64; T]; MAX_N],
            cov1: &[[u64; T]; MAX_N],
            mut uncov: [u64; T],
            mut assigned: u32,
            mut val: u32,
            on_lift: &mut impl FnMut(&[u32]) -> bool,
        ) -> bool {
            let all_vars = (1u32 << n) - 1;
            let mut best_idx = usize::MAX;
            let mut best_prefer_one = false;

            loop {
                let mut any_uncov = 0u64;
                for b in 0..T {
                    any_uncov |= uncov[b];
                }
                if any_uncov == 0 {
                    break;
                }
                let unass = all_vars & !assigned;
                if unass == 0 {
                    return true;
                }
                let mut c1 = [0u64; T];
                let mut c2 = [0u64; T];
                let mut c3 = [0u64; T];
                let mut u = unass;
                while u != 0 {
                    let i = u.trailing_zeros() as usize;
                    u &= u - 1;
                    for b in 0..T {
                        let ac = (cov0[i][b] | cov1[i][b]) & uncov[b];
                        c3[b] |= c2[b] & ac;
                        c2[b] |= c1[b] & ac;
                        c1[b] |= ac;
                    }
                }
                let mut uniq = [0u64; T];
                let mut any_uniq = 0u64;
                for b in 0..T {
                    if (uncov[b] & !c1[b]) != 0 {
                        return true;
                    }
                    uniq[b] = uncov[b] & !c2[b];
                    any_uniq |= uniq[b];
                }
                if any_uniq != 0 {
                    let mut forced = false;
                    let mut u = unass;
                    while u != 0 {
                        let i = u.trailing_zeros() as usize;
                        let bit = 1u32 << i;
                        u &= u - 1;
                        let mut hit0 = 0u64;
                        let mut hit1 = 0u64;
                        for b in 0..T {
                            hit0 |= cov0[i][b] & uniq[b];
                            hit1 |= cov1[i][b] & uniq[b];
                        }
                        if hit0 != 0 {
                            if hit1 != 0 {
                                return true;
                            }
                            assigned |= bit;
                            for b in 0..T {
                                uncov[b] &= !cov0[i][b];
                            }
                            forced = true;
                        } else if hit1 != 0 {
                            assigned |= bit;
                            val |= bit;
                            for b in 0..T {
                                uncov[b] &= !cov1[i][b];
                            }
                            forced = true;
                        }
                    }
                    if forced {
                        continue;
                    }
                }

                // Pick MRV variable from a binary clause if present, else any uncovered time
                let mut target_b = 0usize;
                let mut target_mask = 0u64;
                for b in 0..T {
                    let bin = uncov[b] & c2[b] & !c3[b];
                    if bin != 0 {
                        target_b = b;
                        target_mask = bin & bin.wrapping_neg();
                        break;
                    }
                }
                if target_mask == 0 {
                    for b in 0..T {
                        if uncov[b] != 0 {
                            target_b = b;
                            target_mask = uncov[b] & uncov[b].wrapping_neg();
                            break;
                        }
                    }
                }
                let mut u = unass;
                while u != 0 {
                    let i = u.trailing_zeros() as usize;
                    u &= u - 1;
                    if (cov1[i][target_b] & target_mask) != 0 {
                        best_idx = i;
                        best_prefer_one = true;
                        break;
                    }
                    if (cov0[i][target_b] & target_mask) != 0 {
                        best_idx = i;
                        best_prefer_one = false;
                        break;
                    }
                }
                break;
            }

            if assigned == all_vars {
                let mut next_w = [0u32; MAX_N];
                for (i, &x) in w.iter().enumerate() {
                    next_w[i] = if ((val >> i) & 1) != 0 { m - x } else { x };
                }
                return on_lift(&next_w[..n]);
            }

            if best_idx == usize::MAX {
                let unass = all_vars & !assigned;
                best_idx = unass.trailing_zeros() as usize;
                best_prefer_one = false;
            }
            let bit = 1u32 << best_idx;
            let next_assigned = assigned | bit;

            for step in 0..2 {
                let pick_one = if step == 0 {
                    best_prefer_one
                } else {
                    !best_prefer_one
                };
                let mut next_uncov = uncov;
                if pick_one {
                    for b in 0..T {
                        next_uncov[b] &= !cov1[best_idx][b];
                    }
                } else {
                    for b in 0..T {
                        next_uncov[b] &= !cov0[best_idx][b];
                    }
                }
                let next_val = if pick_one { val | bit } else { val };
                if !dfs::<T>(
                    n,
                    m,
                    w,
                    cov0,
                    cov1,
                    next_uncov,
                    next_assigned,
                    next_val,
                    on_lift,
                ) {
                    return false;
                }
            }
            true
        }

        dfs::<T>(n, m, w, &cov0, &cov1, uncov, assigned, 0, &mut on_lift)
    }

    fn run(
        &self,
        w: &[u32],
        buf: &mut Vec<Clause>,
        on_lift: impl FnMut(&[u32]) -> bool,
    ) -> bool {
        let n = self.n;
        let m = self.m;
        if self.pairs.is_empty() || w.iter().any(|&x| x == 0 || x > m) {
            return generate_full_lifts_ge2(n, m, w, buf, on_lift);
        }
        match self.pairs.len() {
            0..=4 => self.run_bits::<4>(w, on_lift),
            5..=8 => self.run_bits::<8>(w, on_lift),
            _ => self.run_bits::<16>(w, on_lift),
        }
    }
}

/// Streams a single `n`-element minimal cover `c` (1-based classes in `1..=h`) directly
/// through dyadic levels `e = 1..=max_e` (Census half, `F = ∅`).
fn close_census_cover<M: BitMask>(
    tbl: &PrimeTables<M>,
    cfg: &LiftCfg,
    c: &[u32],
    clauses_e1: &mut Vec<Clause>,
    clauses_stack: &mut [Vec<Clause>],
    pos_arr: &mut [u32; 640],
    neg_arr: &mut [u32; 640],
    saw_tight: &mut bool,
    example_survivor: &mut Option<Vec<u32>>,
    deadline: Option<Instant>,
    timed_out: &AtomicBool,
) -> LiftOutcome {
    if timed_out.load(Ordering::Relaxed) {
        return LiftOutcome::TimedOut;
    }
    let n = cfg.n;
    // Exact O(n^2) zero-division checks mod p: no lift mod 2^e p can be tight unless c is tight mod p!
    let may_be_std = tbl.is_tight_mod_p(c);
    let may_be_u19 = tbl.is_u19_tight_mod_p(c);
    // Check e = 0 tight orbits if modulus meets the respective threshold (non-strict mode)
    if !cfg.strict_parity
        && ((may_be_std && cfg.p >= cfg.q0) || (may_be_u19 && u19_modulus_ok(n, cfg.p)))
    {
        *saw_tight = true;
        return LiftOutcome::TightOnly;
    }
    if cfg.max_e == 0 {
        if (cfg.strict_parity && may_be_std) || (may_be_u19 && u19_modulus_ok(n, cfg.p)) {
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

    // Build e = 1 clauses via sparse scatter ONLY for unassigned coords & remaining odd times.
    // `pos_arr` and `neg_arr` are kept zeroed between calls by clearing each touched `ti` on read.
    clauses_e1.clear();
    let rem_times = tbl.all_times.and_not(sat_times);
    if !rem_times.is_zero() {
        for (i, &x) in c.iter().enumerate() {
            if ((assigned >> i) & 1) != 0 {
                continue;
            }
            let xi = (x - 1) as usize;
            let bit = 1u32 << i;
            tbl.e1_cov0[xi].and(rem_times).for_each_bit(|ti| {
                neg_arr[ti] |= bit;
            });
            tbl.e1_cov1[xi].and(rem_times).for_each_bit(|ti| {
                pos_arr[ti] |= bit;
            });
        }
        let mut conflict = false;
        rem_times.for_each_bit(|ti| {
            let pos = pos_arr[ti];
            let neg = neg_arr[ti];
            pos_arr[ti] = 0;
            neg_arr[ti] = 0;
            if conflict {
                return;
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
            let std_tight_e1 = may_be_std
                && !cfg.strict_parity
                && q1 >= cfg.q0
                && is_tight_orbit_mod_q(&w1[..n], q1, 1);
            let u19_tight_e1 = may_be_u19
                && !cfg.strict_parity
                && u19_modulus_ok(n, q1)
                && is_u19_tight_orbit_mod_q(&w1[..n], q1, 1);
            if std_tight_e1 || u19_tight_e1 {
                *saw_tight = true;
                if outcome == LiftOutcome::Closed {
                    outcome = LiftOutcome::TightOnly;
                }
                return true;
            }
            if cfg.max_e == 1 {
                let std_max_e1 = cfg.strict_parity
                    && may_be_std
                    && is_tight_orbit_mod_q(&w1[..n], q1, 1);
                let u19_max_e1 = may_be_u19
                    && u19_modulus_ok(n, q1)
                    && is_u19_tight_orbit_mod_q(&w1[..n], q1, 1);
                if std_max_e1 || u19_max_e1 {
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
                may_be_std,
                may_be_u19,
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
    may_be_std: bool,
    may_be_u19: bool,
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
        let std_tight = may_be_std
            && !cfg.strict_parity
            && next_m >= cfg.q0
            && is_tight_orbit_mod_q(w_next, next_m, next_e);
        let u19_tight = may_be_u19
            && !cfg.strict_parity
            && u19_modulus_ok(cfg.n, next_m)
            && is_u19_tight_orbit_mod_q(w_next, next_m, next_e);
        if std_tight || u19_tight {
            *saw_tight = true;
            if outcome == LiftOutcome::Closed {
                outcome = LiftOutcome::TightOnly;
            }
            return true;
        }
        if next_e == cfg.max_e {
            let std_max = cfg.strict_parity
                && may_be_std
                && is_tight_orbit_mod_q(w_next, next_m, next_e);
            let u19_max = may_be_u19
                && u19_modulus_ok(cfg.n, next_m)
                && is_u19_tight_orbit_mod_q(w_next, next_m, next_e);
            if std_max || u19_max {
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
            may_be_std,
            may_be_u19,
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
    flush_phase2_ms: f64,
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
            flush_phase2_ms: 0.0,
        }
    }
}

struct DfsCtx<'a, M: BitMask> {
    tbl: &'a PrimeTables<M>,
    cfg: &'a LiftCfg,
    tree_ctx: &'a TreeCtx<'a>,
    s0: usize,
    use_wgain: bool,
    o5: O5Cache<M>,
    wgain: WGainSimdScratch,
    stats: &'a mut WorkerStats,
    clauses_e1: Vec<Clause>,
    clauses_stack: Vec<Vec<Clause>>,
    pos_arr: [u32; 640],
    neg_arr: [u32; 640],
    deadline: Option<Instant>,
    timed_out: &'a AtomicBool,
    found_survivor: &'a AtomicBool,
}

impl<'a, M: BitMask> DfsCtx<'a, M> {
    #[inline]
    fn push_tree_root(&mut self, slice: &[u32]) {
        self.stats.tree_covers += 1;
        self.stats.tree_roots.push(NodeKey::from_slice(slice));
        if self.stats.tree_roots.len() >= TREE_CPU_FLUSH_CAP {
            let t_fl = Instant::now();
            let chunk = std::mem::take(&mut self.stats.tree_roots);
            let mut tmp_levels = Vec::new();
            let (out, surv) = run_tree_half_with_ctx(
                self.tree_ctx,
                chunk,
                1,
                self.deadline,
                self.timed_out,
                self.found_survivor,
                &mut tmp_levels,
            );
            self.stats.flush_phase2_ms += t_fl.elapsed().as_secs_f64() * 1000.0;
            match out {
                LiftOutcome::TightOnly => self.stats.saw_tight = true,
                LiftOutcome::NonTightSurvivor => {
                    if self.stats.non_tight_survivor.is_none() {
                        self.stats.non_tight_survivor = surv;
                    }
                }
                LiftOutcome::Closed | LiftOutcome::TimedOut => {}
            }
        }
    }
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
                // Found an inclusion-minimal cover! Check O5 canonical unit-orbit representative.
                let mut sorted = [0u32; MAX_N];
                let len = chosen.len();
                sorted[..len].copy_from_slice(chosen);
                sorted[..len].sort_unstable();
                if self.o5.leaf_is_canonical_o5(self.tbl, &sorted[..len]) {
                    self.stats.l1_covers += 1;
                    self.stats.l1_hash = self
                        .stats
                        .l1_hash
                        .wrapping_add(self.tbl.canon_lex_min_hash(&sorted[..len]));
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
                            &mut self.pos_arr,
                            &mut self.neg_arr,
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
                        self.push_tree_root(&sorted[..len]);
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
                        if self.o5.leaf_is_canonical_o5(self.tbl, &sorted[..len]) {
                            self.stats.l1_covers += 1;
                            self.stats.l1_hash = self
                                .stats
                                .l1_hash
                                .wrapping_add(self.tbl.canon_lex_min_hash(&sorted[..len]));
                            self.stats.size_hist[len] += 1;
                            if len > self.s0 {
                                self.stats.census_covers += 1;
                                let out = close_census_cover(
                                    self.tbl,
                                    self.cfg,
                                    &sorted[..len],
                                    &mut self.clauses_e1,
                                    &mut self.clauses_stack,
                                    &mut self.pos_arr,
                                    &mut self.neg_arr,
                                    &mut self.stats.saw_tight,
                                    &mut self.stats.non_tight_survivor,
                                    self.deadline,
                                    self.timed_out,
                                );
                                if out == LiftOutcome::NonTightSurvivor {
                                    self.found_survivor.store(true, Ordering::Relaxed);
                                }
                            } else {
                                self.push_tree_root(&sorted[..len]);
                            }
                        }
                    });
                }
                chosen.truncate(start_len);
                return;
            }

            // Fast exact bitset-intersection solver for rem == 2 (bypasses wgain, O4/O5 forb, recursion)
            if rem == 2 {
                let mut best_t = usize::MAX;
                let mut best_deg = u32::MAX;
                uncov.for_each_bit(|ti| {
                    let deg = self.tbl.time_cands[ti].and(cand).count_ones();
                    if deg < best_deg {
                        best_deg = deg;
                        best_t = ti;
                    }
                });
                if best_deg > 0 {
                    let mut rem_cand = cand;
                    let mut sorted = [0u32; MAX_N];
                    let base_len = chosen.len();
                    let t_cands = self.tbl.time_cands[best_t].and(cand);
                    t_cands.for_each_bit(|xi| {
                        if self.found_survivor.load(Ordering::Relaxed)
                            || self.timed_out.load(Ordering::Relaxed)
                        {
                            return;
                        }
                        rem_cand.clear_bit(xi);
                        let ax = self.tbl.cov[xi];
                        for k in 0..n_multi {
                            if multi_priv[k].and_not(ax).is_zero() {
                                return;
                            }
                        }
                        let u2 = uncov.and_not(ax);
                        if u2.is_zero() {
                            // Minimal (n-1)-cover!
                            let len = base_len + 1;
                            sorted[..base_len].copy_from_slice(chosen);
                            sorted[base_len] = (xi + 1) as u32;
                            sorted[..len].sort_unstable();
                            if self.o5.leaf_is_canonical_o5(self.tbl, &sorted[..len]) {
                                self.stats.l1_covers += 1;
                                self.stats.l1_hash = self
                                    .stats
                                    .l1_hash
                                    .wrapping_add(self.tbl.canon_lex_min_hash(&sorted[..len]));
                                self.stats.size_hist[len] += 1;
                                if len > self.s0 {
                                    self.stats.census_covers += 1;
                                    let out = close_census_cover(
                                        self.tbl,
                                        self.cfg,
                                        &sorted[..len],
                                        &mut self.clauses_e1,
                                        &mut self.clauses_stack,
                                        &mut self.pos_arr,
                                        &mut self.neg_arr,
                                        &mut self.stats.saw_tight,
                                        &mut self.stats.non_tight_survivor,
                                        self.deadline,
                                        self.timed_out,
                                    );
                                    if out == LiftOutcome::NonTightSurvivor {
                                        self.found_survivor.store(true, Ordering::Relaxed);
                                    }
                                } else {
                                    self.push_tree_root(&sorted[..len]);
                                }
                            }
                            return;
                        }
                        let mut valid = rem_cand.and_not(self.o5.o3_forb[xi]);
                        if valid.is_zero() {
                            return;
                        }
                        // Intersect all uncovered times in u2 (early exit as soon as valid == 0)
                        let mut u2_rem = u2;
                        while !u2_rem.is_zero() {
                            let ti = u2_rem.trailing_zeros();
                            u2_rem.clear_bit(ti);
                            valid = valid.and(self.tbl.time_cands[ti]);
                            if valid.is_zero() {
                                return;
                            }
                        }
                        // Check irredundance of `chosen ∪ {xi+1}` for each surviving partner `yi`
                        let child_cov = cov.or(ax);
                        let child_cov2 = cov2.or(cov.and(ax));
                        let child_priv = child_cov.and_not(child_cov2);
                        let x_priv = ax.and(child_priv);
                        let mut c_priv = [M::zero(); MAX_N];
                        let mut n_cp = 0usize;
                        if x_priv.is_single_bit() {
                            valid = valid.and_not(self.tbl.time_cands[x_priv.trailing_zeros()]);
                            if valid.is_zero() {
                                return;
                            }
                        } else {
                            c_priv[n_cp] = x_priv;
                            n_cp += 1;
                        }
                        for k in 0..n_multi {
                            let pc = multi_priv[k].and_not(ax);
                            if pc.is_single_bit() {
                                valid = valid.and_not(self.tbl.time_cands[pc.trailing_zeros()]);
                                if valid.is_zero() {
                                    return;
                                }
                            } else {
                                c_priv[n_cp] = pc;
                                n_cp += 1;
                            }
                        }
                        let len = max_len;
                        valid.for_each_bit(|yi| {
                            if self.found_survivor.load(Ordering::Relaxed)
                                || self.timed_out.load(Ordering::Relaxed)
                            {
                                return;
                            }
                            let ay = self.tbl.cov[yi];
                            for k in 0..n_cp {
                                if c_priv[k].and_not(ay).is_zero() {
                                    return;
                                }
                            }
                            sorted[..base_len].copy_from_slice(chosen);
                            sorted[base_len] = (xi + 1) as u32;
                            sorted[base_len + 1] = (yi + 1) as u32;
                            sorted[..len].sort_unstable();
                            if self.o5.leaf_is_canonical_o5(self.tbl, &sorted[..len]) {
                                self.stats.l1_covers += 1;
                                self.stats.l1_hash = self
                                    .stats
                                    .l1_hash
                                    .wrapping_add(self.tbl.canon_lex_min_hash(&sorted[..len]));
                                self.stats.size_hist[len] += 1;
                                if len > self.s0 {
                                    self.stats.census_covers += 1;
                                    let out = close_census_cover(
                                        self.tbl,
                                        self.cfg,
                                        &sorted[..len],
                                        &mut self.clauses_e1,
                                        &mut self.clauses_stack,
                                        &mut self.pos_arr,
                                        &mut self.neg_arr,
                                        &mut self.stats.saw_tight,
                                        &mut self.stats.non_tight_survivor,
                                        self.deadline,
                                        self.timed_out,
                                    );
                                    if out == LiftOutcome::NonTightSurvivor {
                                        self.found_survivor.store(true, Ordering::Relaxed);
                                    }
                                } else {
                                    self.push_tree_root(&sorted[..len]);
                                }
                            }
                        });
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

            // Find MRV uncovered time + compute initial inverse-degree weights for SIMD (B)/(E) pruning
            let mut best_t = usize::MAX;
            let mut best_deg = u32::MAX;
            let mut forced_xi = usize::MAX;
            let mut total_w = 0u64;
            let do_wgain = self.use_wgain && rem >= 2 && n_cand > rem;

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
                    let w = self.tbl.inv_deg_u16[deg as usize];
                    self.wgain.w_u16[ti] = w;
                    total_w += w as u64;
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
                chosen.push(x);
                if O5Cache::o4_cut(self.tbl, chosen, false)
                    || self.o5.o5_cut(self.tbl, chosen, false)
                {
                    chosen.truncate(start_len);
                    return;
                }
                let ax = self.tbl.cov[forced_xi];
                cov2 = cov2.or(cov.and(ax));
                cov = cov.or(ax);
                cand.clear_bit(forced_xi);
                cand = cand.and_not(self.o5.o3_forb[forced_xi]);
                O5Cache::apply_o4_forb(self.tbl, chosen, false, &mut cand);
                self.o5.apply_o5_forb(self.tbl, chosen, false, &mut cand);
                continue;
            }

            // Adaptive multi-round SIMD nibble-LUT weighted-gain (B) & (E) pruning (rem >= 2)
            if do_wgain {
                match self.wgain.prune(self.tbl, uncov, &mut cand, rem, total_w) {
                    WGainOutcome::Pruned => {
                        chosen.truncate(start_len);
                        return;
                    }
                    WGainOutcome::Eliminated => {
                        // Re-run loop to pick up newly forced unit propagations!
                        continue;
                    }
                    WGainOutcome::Keep => {}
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
                chosen.push(x);
                if O5Cache::o4_cut(self.tbl, chosen, false)
                    || self.o5.o5_cut(self.tbl, chosen, false)
                {
                    chosen.pop();
                    continue;
                }
                let ax = self.tbl.cov[xi];
                let child_cov2 = cov2.or(cov.and(ax));
                let child_cov = cov.or(ax);
                let mut child_cand = rem_cand.and_not(self.o5.o3_forb[xi]);
                O5Cache::apply_o4_forb(self.tbl, chosen, false, &mut child_cand);
                self.o5.apply_o5_forb(self.tbl, chosen, false, &mut child_cand);
                self.dfs(chosen, child_cov, child_cov2, child_cand);
                chosen.pop();
            }

            chosen.truncate(start_len);
            return;
        }
    }
}

/// Depth-3 O5 work item for balanced parallel cover enumeration & deterministic sharding.
struct CoverTask<M: BitMask> {
    rho: u16,
    sigma: u16,
    chosen: Vec<u32>,
    cov: M,
    cov2: M,
    cand: M,
}

fn build_cover_tasks<M: BitMask>(tbl: &PrimeTables<M>, n: usize) -> Vec<CoverTask<M>> {
    let mut tasks = Vec::new();
    let cov0 = tbl.cov[0];
    let cov2_0 = M::zero();

    if cov0 == tbl.all_times || tbl.root_t0 == usize::MAX {
        tasks.push(CoverTask {
            rho: u16::MAX,
            sigma: u16::MAX,
            chosen: vec![1],
            cov: cov0,
            cov2: cov2_0,
            cand: M::zero(),
        });
        return tasks;
    }

    let t0 = tbl.root_t0;
    let mut o5 = O5Cache::new(tbl.h);
    let mut r_forb = M::zero();
    r_forb.set_bit(0); // class 1 is already chosen

    for (rho, &r16) in tbl.coverers[t0].iter().enumerate() {
        let rho_u16 = rho as u16;
        let ri = (r16 - 1) as usize;
        r_forb.set_bit(ri);

        let a1 = tbl.cov[ri];
        let cov1 = cov0.or(a1);
        let cov2_1 = cov2_0.or(cov0.and(a1));
        let priv1 = cov1.and_not(cov2_1);
        if cov0.and(priv1).is_zero() || a1.and(priv1).is_zero() {
            continue;
        }

        o5.ensure_o3(tbl, rho_u16);
        let cand1 = tbl
            .unit_mask
            .and_not(r_forb)
            .and_not(o5.o3_forb[0])
            .and_not(o5.o3_forb[ri]);

        if cov1 == tbl.all_times || n <= 2 || tbl.tau1_time[rho] == usize::MAX {
            tasks.push(CoverTask {
                rho: rho_u16,
                sigma: u16::MAX,
                chosen: vec![1, r16 as u32],
                cov: cov1,
                cov2: cov2_1,
                cand: cand1,
            });
            continue;
        }

        let t1 = tbl.tau1_time[rho];
        let mut rem_cand1 = cand1;
        for (sigma, &s16) in tbl.coverers[t1].iter().enumerate() {
            let si = (s16 - 1) as usize;
            if !rem_cand1.get_bit(si) {
                continue;
            }
            rem_cand1.clear_bit(si);

            let a2 = tbl.cov[si];
            let cov_d2 = cov1.or(a2);
            let cov2_d2 = cov2_1.or(cov1.and(a2));
            let priv_d2 = cov_d2.and_not(cov2_d2);
            if cov0.and(priv_d2).is_zero()
                || a1.and(priv_d2).is_zero()
                || a2.and(priv_d2).is_zero()
            {
                continue;
            }

            let chosen2 = [1u32, r16 as u32, s16 as u32];
            if O5Cache::o4_cut(tbl, &chosen2, true) {
                continue;
            }
            let mut cand2 = rem_cand1.and_not(o5.o3_forb[si]);
            O5Cache::apply_o4_forb(tbl, &chosen2, true, &mut cand2);

            let sigma_u16 = sigma as u16;
            o5.ensure_o5(tbl, rho_u16, sigma_u16);

            if cov_d2 == tbl.all_times || n <= 3 || o5.o5_t2 == usize::MAX {
                tasks.push(CoverTask {
                    rho: rho_u16,
                    sigma: sigma_u16,
                    chosen: chosen2.to_vec(),
                    cov: cov_d2,
                    cov2: cov2_d2,
                    cand: cand2,
                });
                continue;
            }

            let t2 = o5.o5_t2;
            let mut rem_cand2 = cand2;
            for &u16_v in &tbl.coverers[t2] {
                let ui = (u16_v - 1) as usize;
                if !rem_cand2.get_bit(ui) {
                    continue;
                }
                rem_cand2.clear_bit(ui);

                let a3 = tbl.cov[ui];
                let cov_d3 = cov_d2.or(a3);
                let cov2_d3 = cov2_d2.or(cov_d2.and(a3));
                let priv_d3 = cov_d3.and_not(cov2_d3);
                if cov0.and(priv_d3).is_zero()
                    || a1.and(priv_d3).is_zero()
                    || a2.and(priv_d3).is_zero()
                    || a3.and(priv_d3).is_zero()
                {
                    continue;
                }

                let chosen3 = [1u32, r16 as u32, s16 as u32, u16_v as u32];
                if O5Cache::o4_cut(tbl, &chosen3, false) || o5.o5_cut(tbl, &chosen3, true) {
                    continue;
                }
                let mut cand3 = rem_cand2.and_not(o5.o3_forb[ui]);
                O5Cache::apply_o4_forb(tbl, &chosen3, false, &mut cand3);
                o5.apply_o5_forb(tbl, &chosen3, true, &mut cand3);

                tasks.push(CoverTask {
                    rho: rho_u16,
                    sigma: sigma_u16,
                    chosen: chosen3.to_vec(),
                    cov: cov_d3,
                    cov2: cov2_d3,
                    cand: cand3,
                });
            }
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
    if f == 2 && ft.cands.len() <= 1024 {
        let mut visit = |idxs: &[usize]| -> bool {
            if idxs.iter().any(|&ci| forbidden[ci]) {
                return true;
            }
            let before = chosen.len();
            for &ci in idxs {
                chosen.push(ft.cands[ci]);
            }
            let cont = on_cover(chosen);
            chosen.truncate(before);
            cont
        };
        return match ft.cands.len() {
            0..=256 => pair_covers_idx::<4>(ft, uncov, &mut visit),
            257..=512 => pair_covers_idx::<8>(ft, uncov, &mut visit),
            _ => pair_covers_idx::<16>(ft, uncov, &mut visit),
        };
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

/// Exact two-free-coordinate feasibility check for a prefix of mandatory odd times (`<= 14`).
///
/// Decides whether two candidate residues (not necessarily distinct) can cover all times in
/// `us[..us.len().min(14)]`. Used as a sound pruning filter when `f == 2` and `ft.cands.len() <= 1024`.
fn two_ok<const W: usize>(ft: &LevelFreeTable, us: &[usize]) -> bool {
    if us.is_empty() {
        return true;
    }
    fn go<const W: usize>(
        ft: &LevelFreeTable,
        left: &[usize],
        mut a: [u64; W],
        mut b: [u64; W],
    ) -> bool {
        for (j, &ti) in left.iter().enumerate() {
            let mut aa = [0u64; W];
            let mut bb = [0u64; W];
            let mut sa = 0u64;
            let mut sb = 0u64;
            for (k, &v) in ft.time_cands[ti].words.iter().enumerate() {
                aa[k] = a[k] & v;
                bb[k] = b[k] & v;
                sa |= aa[k];
                sb |= bb[k];
            }
            if sa == 0 && sb == 0 {
                return false;
            }
            if sa == 0 {
                b = bb;
            } else if sb == 0 {
                a = aa;
            } else if aa != a && bb != b {
                if go(ft, &left[j + 1..], aa, b) {
                    return true;
                }
                b = bb;
            }
        }
        true
    }
    let mut a = [0u64; W];
    let first = &ft.time_cands[us[0]].words;
    a[..first.len()].copy_from_slice(first);
    if a.iter().all(|&w| w == 0) {
        return false;
    }
    go(ft, &us[1..], a, [!0u64; W])
}

#[derive(Copy, Clone)]
struct LiftOneRow<const T: usize> {
    last: [u64; T],
    cov: [[u64; T]; 2],
    bit: u32,
}

/// Fast transposed-clause DFS for `f == 1` partial lifts: charges each odd time to the
/// free-coordinate pool exactly when its last remaining variable is assigned.
#[allow(clippy::too_many_arguments)]
fn lift_one<const T: usize, const F: usize>(
    ft: &LevelFreeTable,
    m: u32,
    n: usize,
    e: u32,
    wshift: Option<&WShiftTable>,
    x: &[u32],
    p: &[u32],
    q: &[u32],
    free: &DynBits,
    sym_idx: Option<usize>,
    deadline: Option<Instant>,
    timed_out: &AtomicBool,
    cb: &mut impl FnMut(&[u32]) -> bool,
) -> bool {
    let mut pool = [0u64; F];
    pool[..free.words.len()].copy_from_slice(&free.words);
    let mut init_need = p.iter().zip(q).any(|(&a, &b)| (a | b) == 0);
    let mut rem = (1u32 << x.len()) - 1;
    let mut init_miss = [!0u64; T];
    let mut n_rows = x.len();
    if let Some(si) = sym_idx {
        let sbit = 1u32 << si;
        rem ^= sbit;
        n_rows -= 1;
        for i in 0..p.len() {
            if (q[i] & sbit) != 0 {
                init_miss[i / 64] &= !(1u64 << (i % 64));
            } else if (p[i] & sbit) != 0 && ((p[i] | q[i]) & rem) == 0 {
                let list = &ft.time_cands[i].words;
                let mut any = 0u64;
                for (dst, &v) in pool.iter_mut().zip(list) {
                    *dst &= v;
                    any |= *dst;
                }
                if any == 0 {
                    return true;
                }
                init_need = true;
                init_miss[i / 64] &= !(1u64 << (i % 64));
            }
        }
    }

    let mut order = [LiftOneRow {
        last: [0u64; T],
        cov: [[0u64; T]; 2],
        bit: 0,
    }; MAX_N];
    for row in &mut order[..n_rows] {
        let mut score = [0u32; MAX_N];
        for i in 0..p.len() {
            if ((init_miss[i / 64] >> (i % 64)) & 1) == 0 {
                continue;
            }
            let r = (p[i] | q[i]) & rem;
            let cnt = r.count_ones();
            if cnt == 1 {
                score[r.trailing_zeros() as usize] += 1024;
            } else if cnt == 2 {
                let mut u = r;
                while u != 0 {
                    score[u.trailing_zeros() as usize] += 16;
                    u &= u - 1;
                }
            } else if cnt == 3 {
                let mut u = r;
                while u != 0 {
                    score[u.trailing_zeros() as usize] += 1;
                    u &= u - 1;
                }
            }
        }
        let j = (0..x.len())
            .filter(|&j| ((rem >> j) & 1) != 0)
            .max_by_key(|&j| score[j])
            .unwrap();
        row.bit = 1u32 << j;
        for i in 0..p.len() {
            let bit = 1u64 << (i % 64);
            if ((p[i] | q[i]) & rem) == row.bit {
                row.last[i / 64] |= bit;
            }
            if (p[i] & row.bit) != 0 {
                row.cov[1][i / 64] |= bit;
            }
            if (q[i] & row.bit) != 0 {
                row.cov[0][i / 64] |= bit;
            }
        }
        rem ^= row.bit;
    }

    #[allow(clippy::too_many_arguments)]
    fn dfs<const T: usize, const F: usize>(
        ft: &LevelFreeTable,
        m: u32,
        n: usize,
        e: u32,
        wshift: Option<&WShiftTable>,
        x: &[u32],
        rows: &[LiftOneRow<T>],
        miss: [u64; T],
        pool: [u64; F],
        val: u32,
        need: bool,
        ticks: &mut u64,
        deadline: Option<Instant>,
        timed_out: &AtomicBool,
        cb: &mut impl FnMut(&[u32]) -> bool,
    ) -> bool {
        *ticks += 1;
        if (*ticks & 4095) == 0 {
            if timed_out.load(Ordering::Relaxed) {
                return false;
            }
            if deadline.is_some_and(|d| Instant::now() >= d) {
                timed_out.store(true, Ordering::Relaxed);
                return false;
            }
        }
        if rows.is_empty() {
            let mut out = [0u32; MAX_N];
            for (i, &v) in x.iter().enumerate() {
                out[i] = if ((val >> i) & 1) == 0 { v } else { m - v };
            }
            if let Some(ws) = wshift {
                if e >= 2 && ws.closes(n, e, &out[..x.len()]) {
                    return true;
                }
            }
            if !need {
                return cb(&out[..x.len()]);
            }
            for (b, &set) in pool.iter().enumerate() {
                let mut y = set;
                while y != 0 {
                    out[x.len()] = ft.cands[b * 64 + y.trailing_zeros() as usize];
                    if !cb(&out[..x.len() + 1]) {
                        return false;
                    }
                    y &= y - 1;
                }
            }
            return true;
        }
        let row = &rows[0];
        'branch: for k in 0..2 {
            let mut left = miss;
            let mut valid = pool;
            let mut charge = need;
            for b in 0..T {
                left[b] &= !row.cov[k][b];
                let mut expired = left[b] & row.last[b];
                while expired != 0 {
                    let list = &ft.time_cands[b * 64 + expired.trailing_zeros() as usize].words;
                    let mut any = 0u64;
                    for (dst, &v) in valid.iter_mut().zip(list) {
                        *dst &= v;
                        any |= *dst;
                    }
                    if any == 0 {
                        continue 'branch;
                    }
                    charge = true;
                    expired &= expired - 1;
                }
            }
            if !dfs(
                ft,
                m,
                n,
                e,
                wshift,
                x,
                &rows[1..],
                left,
                valid,
                val | if k == 1 { row.bit } else { 0 },
                charge,
                ticks,
                deadline,
                timed_out,
                cb,
            ) {
                return false;
            }
        }
        true
    }

    let mut ticks = 0u64;
    dfs(
        ft,
        m,
        n,
        e,
        wshift,
        x,
        &order[..n_rows],
        init_miss,
        pool,
        0,
        init_need,
        &mut ticks,
        deadline,
        timed_out,
        cb,
    )
}

/// Exact bitset-intersection enumerator for all singleton and inclusion-minimal unordered
/// two-element completions of `us`, emitting candidate indices (`&[]`, `&[i]`, or `&[x, y]`)
/// into `ft.cands` (`ft.cands.len() <= 64 * W`).
///
/// A pair that hits the first missed time twice appears in both orientations; keep the smaller
/// index first.
fn pair_covers_idx<const W: usize>(
    ft: &LevelFreeTable,
    us: &[usize],
    cb: &mut impl FnMut(&[usize]) -> bool,
) -> bool {
    fn emit<const W: usize>(
        ft: &LevelFreeTable,
        rows: &[usize],
        first: &[u64],
        mut a: [u64; W],
        mut b: [u64; W],
        cb: &mut impl FnMut(&[usize]) -> bool,
    ) -> bool {
        for (i, &t) in rows.iter().enumerate() {
            let row = &ft.time_cands[t].words;
            let mut yes = [0u64; W];
            let mut no = [0u64; W];
            let mut bp = [0u64; W];
            let (mut ya, mut na, mut yb) = (0u64, 0u64, 0u64);
            for (j, &v) in row.iter().enumerate() {
                yes[j] = a[j] & v;
                no[j] = a[j] & !v;
                bp[j] = b[j] & v;
                ya |= yes[j];
                na |= no[j];
                yb |= bp[j];
            }
            if na == 0 || bp == b {
                continue;
            }
            if ya != 0 && yb != 0 && !emit(ft, &rows[i + 1..], first, yes, b, cb) {
                return false;
            }
            if yb == 0 {
                if ya == 0 {
                    return true;
                }
                a = yes;
            } else {
                a = no;
                b = bp;
            }
        }
        for (i, &av) in a.iter().enumerate() {
            let mut v = av;
            while v != 0 {
                let x = 64 * i + v.trailing_zeros() as usize;
                v &= v - 1;
                for (j, &bv) in b.iter().enumerate() {
                    let mut w = bv;
                    while w != 0 {
                        let y = 64 * j + w.trailing_zeros() as usize;
                        w &= w - 1;
                        if y <= x && ((first[j] >> (y % 64)) & 1) != 0 {
                            continue;
                        }
                        if !cb(&[x, y]) {
                            return false;
                        }
                    }
                }
            }
        }
        true
    }
    if us.is_empty() {
        return cb(&[]);
    }
    let first = &ft.time_cands[us[0]].words;
    let mut a = [0u64; W];
    let mut b = [0u64; W];
    for (j, &v) in first.iter().enumerate() {
        let mut single = v;
        for &t in &us[1..] {
            single &= ft.time_cands[t].words[j];
            if single == 0 {
                break;
            }
        }
        a[j] = v & !single;
        let rem_bits = ft.cands.len().saturating_sub(64 * j);
        b[j] = !single & (u64::MAX >> (64usize.saturating_sub(rem_bits)));
        while single != 0 {
            let i = 64 * j + single.trailing_zeros() as usize;
            if !cb(&[i]) {
                return false;
            }
            single &= single - 1;
        }
    }
    if a.iter().all(|&v| v == 0) {
        return true;
    }
    emit(ft, &us[1..], first, a, b, cb)
}

/// Emit all singleton and inclusion-minimal unordered two-element completions of `us`
/// as residue slices into `ft.cands` (`ft.cands.len() <= 64 * W`).
fn pair_covers<const W: usize>(
    ft: &LevelFreeTable,
    us: &[usize],
    cb: &mut impl FnMut(&[u32]) -> bool,
) -> bool {
    pair_covers_idx::<W>(ft, us, &mut |idxs| match idxs {
        [] => cb(&[]),
        &[i] => cb(&[ft.cands[i]]),
        &[x, y] => cb(&[ft.cands[x], ft.cands[y]]),
        _ => unreachable!(),
    })
}

/// Fast transposed-clause DFS for `f == 2` partial lifts: tracks still-missing odd times in
/// fixed-size bitsets, pushes newly expired times onto `uncov`, prunes with `two_ok`, and
/// completes leaves via `pair_covers`.
#[allow(clippy::too_many_arguments)]
fn lift_two<const T: usize, const F: usize>(
    ft: &LevelFreeTable,
    m: u32,
    n: usize,
    e: u32,
    wshift: Option<&WShiftTable>,
    x: &[u32],
    p: &[u32],
    q: &[u32],
    uncov: &mut Vec<usize>,
    sym_idx: Option<usize>,
    deadline: Option<Instant>,
    timed_out: &AtomicBool,
    cb: &mut impl FnMut(&[u32]) -> bool,
) -> bool {
    let mut rem = (1u32 << x.len()) - 1;
    let mut init_miss = [!0u64; T];
    let mut n_rows = x.len();
    if let Some(si) = sym_idx {
        let sbit = 1u32 << si;
        rem ^= sbit;
        n_rows -= 1;
        for i in 0..p.len() {
            if (q[i] & sbit) != 0 {
                init_miss[i / 64] &= !(1u64 << (i % 64));
            } else if (p[i] & sbit) != 0 && ((p[i] | q[i]) & rem) == 0 {
                uncov.push(i);
                init_miss[i / 64] &= !(1u64 << (i % 64));
            }
        }
        if uncov.len() > 2 * ft.max_odd_cov {
            return true;
        }
    }

    let mut order = [LiftOneRow {
        last: [0u64; T],
        cov: [[0u64; T]; 2],
        bit: 0,
    }; MAX_N];
    for row in &mut order[..n_rows] {
        let mut score = [0u32; MAX_N];
        for i in 0..p.len() {
            if ((init_miss[i / 64] >> (i % 64)) & 1) == 0 {
                continue;
            }
            let r = (p[i] | q[i]) & rem;
            let cnt = r.count_ones();
            if cnt == 1 {
                score[r.trailing_zeros() as usize] += 1024;
            } else if cnt == 2 {
                let mut u = r;
                while u != 0 {
                    score[u.trailing_zeros() as usize] += 16;
                    u &= u - 1;
                }
            } else if cnt == 3 {
                let mut u = r;
                while u != 0 {
                    score[u.trailing_zeros() as usize] += 1;
                    u &= u - 1;
                }
            }
        }
        let j = (0..x.len())
            .filter(|&j| ((rem >> j) & 1) != 0)
            .max_by_key(|&j| score[j])
            .unwrap();
        row.bit = 1u32 << j;
        for i in 0..p.len() {
            let bit = 1u64 << (i % 64);
            if ((p[i] | q[i]) & rem) == row.bit {
                row.last[i / 64] |= bit;
            }
            if (p[i] & row.bit) != 0 {
                row.cov[1][i / 64] |= bit;
            }
            if (q[i] & row.bit) != 0 {
                row.cov[0][i / 64] |= bit;
            }
        }
        rem ^= row.bit;
    }

    #[allow(clippy::too_many_arguments)]
    fn dfs<const T: usize, const F: usize>(
        ft: &LevelFreeTable,
        m: u32,
        n: usize,
        e: u32,
        wshift: Option<&WShiftTable>,
        x: &[u32],
        rows: &[LiftOneRow<T>],
        miss: [u64; T],
        uncov: &mut Vec<usize>,
        val: u32,
        ticks: &mut u64,
        deadline: Option<Instant>,
        timed_out: &AtomicBool,
        cb: &mut impl FnMut(&[u32]) -> bool,
    ) -> bool {
        *ticks += 1;
        if (*ticks & 4095) == 0 {
            if timed_out.load(Ordering::Relaxed) {
                return false;
            }
            if deadline.is_some_and(|d| Instant::now() >= d) {
                timed_out.store(true, Ordering::Relaxed);
                return false;
            }
        }
        if rows.is_empty() {
            let mut out = [0u32; MAX_N];
            for (i, &v) in x.iter().enumerate() {
                out[i] = if ((val >> i) & 1) == 0 { v } else { m - v };
            }
            if let Some(ws) = wshift {
                if e >= 2 && ws.closes(n, e, &out[..x.len()]) {
                    return true;
                }
            }
            return pair_covers::<F>(ft, uncov, &mut |ys| {
                out[x.len()..x.len() + ys.len()].copy_from_slice(ys);
                cb(&out[..x.len() + ys.len()])
            });
        }
        let base = uncov.len();
        let row = &rows[0];
        for k in 0..2 {
            let mut left = miss;
            for b in 0..T {
                left[b] &= !row.cov[k][b];
                let mut bits = left[b] & row.last[b];
                while bits != 0 {
                    uncov.push(b * 64 + bits.trailing_zeros() as usize);
                    bits &= bits - 1;
                }
            }
            if uncov.len() <= 2 * ft.max_odd_cov
                && (uncov.len() == base || uncov.len() <= 2 || two_ok::<F>(ft, uncov))
                && !dfs::<T, F>(
                    ft,
                    m,
                    n,
                    e,
                    wshift,
                    x,
                    &rows[1..],
                    left,
                    uncov,
                    val | if k == 1 { row.bit } else { 0 },
                    ticks,
                    deadline,
                    timed_out,
                    cb,
                )
            {
                uncov.truncate(base);
                return false;
            }
            uncov.truncate(base);
        }
        true
    }

    if uncov.len() > 2 && !two_ok::<F>(ft, uncov) {
        return true;
    }
    let mut ticks = 0u64;
    dfs::<T, F>(
        ft,
        m,
        n,
        e,
        wshift,
        x,
        &order[..n_rows],
        init_miss,
        uncov,
        0,
        &mut ticks,
        deadline,
        timed_out,
        cb,
    )
}

/// Lifts a partial node `x` (`|x| = s < n`, `f = n - s >= 1`) from `m = 2^{e-1} p` to `2m = 2^e p`,
/// pruning branches whose definitely-uncovered odd times cannot be covered by `<= f` free coordinates,
/// and emitting all minimal completed nodes `Z = X' ∪ Y` (`|Z| <= n`) to `on_node`.
#[allow(clippy::too_many_arguments)]
fn lift_partial_node(
    cfg: &LiftCfg,
    ft: &LevelFreeTable,
    wshift: Option<&WShiftTable>,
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

    // u = 1 + m unit-orbit symmetry (valid for even m, i.e., e >= 2):
    // multiplying Z by u = 1 + m (mod 2m) fixes all even residues and flips every odd
    // residue v <-> m - v, so fixing the first odd coordinate of x to bit 0 halves the tree.
    let sym_idx = if e >= 2 {
        x.iter().position(|&v| (v & 1) == 1)
    } else {
        None
    };

    if f == 2 {
        if n_times <= 128 && ft.cands.len() <= 256 {
            return lift_two::<2, 4>(
                ft, m, cfg.n, e, wshift, x, &t_pos, &t_neg, &mut init_uncov, sym_idx, deadline,
                timed_out, on_node,
            );
        }
        if n_times <= 256 && ft.cands.len() <= 512 {
            return lift_two::<4, 8>(
                ft, m, cfg.n, e, wshift, x, &t_pos, &t_neg, &mut init_uncov, sym_idx, deadline,
                timed_out, on_node,
            );
        }
        if n_times <= 512 && ft.cands.len() <= 1024 {
            return lift_two::<8, 16>(
                ft, m, cfg.n, e, wshift, x, &t_pos, &t_neg, &mut init_uncov, sym_idx, deadline,
                timed_out, on_node,
            );
        }
    }

    if let Some(pool) = &init_free {
        if n_times <= 128 && pool.words.len() <= 4 {
            return lift_one::<2, 4>(
                ft, m, cfg.n, e, wshift, x, &t_pos, &t_neg, pool, sym_idx, deadline, timed_out,
                on_node,
            );
        }
        if n_times <= 256 && pool.words.len() <= 8 {
            return lift_one::<4, 8>(
                ft, m, cfg.n, e, wshift, x, &t_pos, &t_neg, pool, sym_idx, deadline, timed_out,
                on_node,
            );
        }
        if n_times <= 512 && pool.words.len() <= 16 {
            return lift_one::<8, 16>(
                ft, m, cfg.n, e, wshift, x, &t_pos, &t_neg, pool, sym_idx, deadline, timed_out,
                on_node,
            );
        }
    }

    // Active times: those with (pos | neg) != 0
    let active_times: Vec<usize> = (0..n_times)
        .filter(|&ti| (t_pos[ti] | t_neg[ti]) != 0)
        .collect();

    let mut chosen_y = Vec::with_capacity(f);
    let mut forbidden = vec![false; ft.cands.len()];
    let mut z_buf = [0u32; MAX_N];
    let mut lift_steps = 0u64;

    #[allow(clippy::too_many_arguments)]
    fn dfs_lift(
        s: usize,
        f: usize,
        m: u32,
        e: u32,
        wshift: Option<&WShiftTable>,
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

        if f == 2 && uncov.len() >= 5 && (uncov.len() > saved_uncov_len || assigned == 0) {
            let ok = match ft.cands.len() {
                0..=256 => two_ok::<4>(ft, uncov),
                257..=512 => two_ok::<8>(ft, uncov),
                513..=1024 => two_ok::<16>(ft, uncov),
                _ => true,
            };
            if !ok {
                uncov.truncate(saved_uncov_len);
                return true;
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
            if let Some(ws) = wshift {
                if e >= 2 && ws.closes(s + f, e, &z_buf[..s]) {
                    uncov.truncate(saved_uncov_len);
                    return true;
                }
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
            } else if f == 2 && ft.cands.len() <= 1024 {
                let mut accept = |y: &[u32]| {
                    let tot = s + y.len();
                    z_buf[s..tot].copy_from_slice(y);
                    on_node(&z_buf[..tot])
                };
                match ft.cands.len() {
                    0..=256 => pair_covers::<4>(ft, uncov, &mut accept),
                    257..=512 => pair_covers::<8>(ft, uncov, &mut accept),
                    _ => pair_covers::<16>(ft, uncov, &mut accept),
                }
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
            e,
            wshift,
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
            e,
            wshift,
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

    let init_assigned = sym_idx.map_or(0u32, |si| 1u32 << si);
    dfs_lift(
        s,
        f,
        m,
        e,
        wshift,
        x,
        ft,
        &t_pos,
        &t_neg,
        &active_times,
        init_assigned,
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

/// Memory bounds for Phase 1 streaming flushes and Phase 2 canonical-parent lift tree.
/// Keeps peak RSS strictly bounded (`<< 1 GB`) even on high-multiplicity primes (e.g. `k = 19, p = 199`).
const TREE_GPU_FLUSH_CAP: usize = 65_536;
const TREE_CPU_FLUSH_CAP: usize = 16_384;
const TREE_LOCAL_NEXT_CAP: usize = 32_768;
const TREE_MERGED_CAP: usize = 262_144;

/// Shared, lazily initialized per-level tables for Phase 2 tree lifting.
/// Built once per solve and reused across any Phase 1 streaming flushes and DFS spills.
struct TreeCtx<'a> {
    cfg: &'a LiftCfg,
    wshift: &'a WShiftTable,
    free_tables: Vec<OnceLock<LevelFreeTable>>,
    cols_tables: Vec<OnceLock<OddTimeColumns>>,
}

impl<'a> TreeCtx<'a> {
    fn new(cfg: &'a LiftCfg, wshift: &'a WShiftTable) -> Self {
        let n_lvls = (cfg.max_e as usize) + 1;
        let mut free_tables = Vec::with_capacity(n_lvls);
        let mut cols_tables = Vec::with_capacity(n_lvls);
        for _ in 0..n_lvls {
            free_tables.push(OnceLock::new());
            cols_tables.push(OnceLock::new());
        }
        Self {
            cfg,
            wshift,
            free_tables,
            cols_tables,
        }
    }

    #[inline]
    fn free_table(&self, e: u32) -> &LevelFreeTable {
        self.free_tables[e as usize]
            .get_or_init(|| LevelFreeTable::new(self.cfg.n, self.cfg.p, e))
    }

    /// Returns `OddTimeColumns` for modulus `cfg.p << e` (used to lift full-size nodes
    /// from level `e` to `e + 1`, and for the `e == 1` fast lookahead at `e = 1`).
    #[inline]
    fn cols_at_level(&self, e: u32) -> &OddTimeColumns {
        self.cols_tables[e as usize]
            .get_or_init(|| OddTimeColumns::new(self.cfg.n, self.cfg.p << e))
    }
}

/// Recursively closes a node `z` at level `e` (`1 <= e < cfg.max_e`) down to `cfg.max_e`
/// in `O(max_e)` stack space with zero `HashSet` allocation.
/// Returns `true` if `z` closed (or tight-only), `false` if a non-tight survivor was found
/// or `timed_out` / `found_survivor` triggered.
#[allow(clippy::too_many_arguments)]
fn dfs_close_node(
    ctx: &TreeCtx,
    e: u32,
    z: &[u32],
    clauses_stack: &mut [Vec<Clause>],
    ticks: &mut u64,
    deadline: Option<Instant>,
    timed_out: &AtomicBool,
    found_survivor: &AtomicBool,
    any_tight: &AtomicBool,
    surv_mutex: &Mutex<Option<Vec<u32>>>,
) -> bool {
    *ticks += 1;
    if (*ticks & 4095) == 0 {
        if found_survivor.load(Ordering::Relaxed) || timed_out.load(Ordering::Relaxed) {
            return false;
        }
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                timed_out.store(true, Ordering::Relaxed);
                return false;
            }
        }
    }
    let cfg = ctx.cfg;
    let next_e = e + 1;
    let m_next = cfg.p << next_e;
    let (cur_buf, rest_stack) = clauses_stack.split_first_mut().unwrap();

    let mut handle_child = |child: &[u32]| -> bool {
        if ctx.wshift.closes(cfg.n, next_e, child) {
            return true;
        }
        if child.len() == cfg.n {
            let std_tight = !cfg.strict_parity
                && m_next >= cfg.q0
                && is_tight_orbit_mod_q(child, m_next, next_e);
            let u19_tight = !cfg.strict_parity
                && u19_modulus_ok(cfg.n, m_next)
                && is_u19_tight_orbit_mod_q(child, m_next, next_e);
            if std_tight || u19_tight {
                any_tight.store(true, Ordering::Relaxed);
                return true;
            }
            if next_e == cfg.max_e {
                let std_max = cfg.strict_parity && is_tight_orbit_mod_q(child, m_next, next_e);
                let u19_max = u19_modulus_ok(cfg.n, m_next)
                    && is_u19_tight_orbit_mod_q(child, m_next, next_e);
                if std_max || u19_max {
                    any_tight.store(true, Ordering::Relaxed);
                    return true;
                }
                let mut guard = surv_mutex.lock().unwrap();
                if guard.is_none() {
                    *guard = Some(child.to_vec());
                }
                found_survivor.store(true, Ordering::Relaxed);
                return false;
            }
            dfs_close_node(
                ctx,
                next_e,
                child,
                rest_stack,
                ticks,
                deadline,
                timed_out,
                found_survivor,
                any_tight,
                surv_mutex,
            )
        } else if next_e == cfg.max_e {
            let mut guard = surv_mutex.lock().unwrap();
            if guard.is_none() {
                *guard = Some(child.to_vec());
            }
            found_survivor.store(true, Ordering::Relaxed);
            return false;
        } else {
            dfs_close_node(
                ctx,
                next_e,
                child,
                rest_stack,
                ticks,
                deadline,
                timed_out,
                found_survivor,
                any_tight,
                surv_mutex,
            )
        }
    };

    if z.len() == cfg.n {
        ctx.cols_at_level(e).run(z, cur_buf, handle_child)
    } else {
        lift_partial_node(
            cfg,
            ctx.free_table(next_e),
            Some(ctx.wshift),
            next_e,
            z,
            deadline,
            timed_out,
            &mut handle_child,
        )
    }
}

/// Runs the bounded-memory level-by-level canonical-parent dyadic lift tree on `roots` (`|C| <= s0`).
/// When a worker's per-level `HashSet<NodeKey>` reaches its cap, overflow children are closed
/// directly via `dfs_close_node` in `O(max_e)` stack space, eliminating unbounded memory growth.
fn run_tree_half_with_ctx(
    ctx: &TreeCtx,
    mut roots: Vec<NodeKey>,
    threads: usize,
    deadline: Option<Instant>,
    timed_out: &AtomicBool,
    found_survivor: &AtomicBool,
    level_counts: &mut Vec<usize>,
) -> (LiftOutcome, Option<Vec<u32>>) {
    let cfg = ctx.cfg;
    let wshift = ctx.wshift;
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
        let has_full = cur_nodes.iter().any(|k| (k.len as usize) == cfg.n);
        let ft_ref = if has_partial || e == 1 {
            Some(ctx.free_table(e))
        } else {
            None
        };

        let m_prev = cfg.p << (e - 1);
        let m_next = m_prev << 1;
        let cols_ref = if e == 1 {
            Some(ctx.cols_at_level(1))
        } else if has_full {
            Some(ctx.cols_at_level(e - 1))
        } else {
            None
        };

        let next_idx = AtomicUsize::new(0);
        let n_nodes = cur_nodes.len();
        let any_tight = AtomicBool::new(false);
        let surv_mutex: Mutex<Option<Vec<u32>>> = Mutex::new(None);
        let shard_sets: Mutex<Vec<HashSet<NodeKey>>> = Mutex::new(Vec::new());

        let n_workers = threads.min(n_nodes).max(1);
        let local_cap = (TREE_MERGED_CAP / n_workers).clamp(1024, TREE_LOCAL_NEXT_CAP);
        thread::scope(|sc| {
            for _ in 0..n_workers {
                let nodes_ref = &cur_nodes;
                let next_idx_ref = &next_idx;
                let any_tight_ref = &any_tight;
                let surv_ref = &surv_mutex;
                let shard_ref = &shard_sets;
                sc.spawn(move || {
                    let mut local_next: HashSet<NodeKey> = HashSet::new();
                    let mut clauses_buf: Vec<Clause> = Vec::with_capacity(512);
                    let mut clauses_e2_buf: Vec<Clause> = Vec::with_capacity(256);
                    let mut dfs_stack: Vec<Vec<Clause>> =
                        vec![Vec::with_capacity(256); (cfg.max_e as usize).max(1)];
                    let mut dfs_ticks: u64 = 0;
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
                        let mut handle_z = |z: &[u32]| -> bool {
                            if wshift.closes(cfg.n, e, z) {
                                return true;
                            }
                            if z.len() == cfg.n {
                                let std_tight = !cfg.strict_parity
                                    && m_next >= cfg.q0
                                    && is_tight_orbit_mod_q(z, m_next, e);
                                let u19_tight = !cfg.strict_parity
                                    && u19_modulus_ok(cfg.n, m_next)
                                    && is_u19_tight_orbit_mod_q(z, m_next, e);
                                if std_tight || u19_tight {
                                    any_tight_ref.store(true, Ordering::Relaxed);
                                    return true;
                                }
                                if e == cfg.max_e {
                                    let std_max = cfg.strict_parity
                                        && is_tight_orbit_mod_q(z, m_next, e);
                                    let u19_max = u19_modulus_ok(cfg.n, m_next)
                                        && is_u19_tight_orbit_mod_q(z, m_next, e);
                                    if std_max || u19_max {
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
                            } else if e == cfg.max_e {
                                // Partial node survived all the way to max_e -> conservative survivor
                                let mut guard = surv_ref.lock().unwrap();
                                if guard.is_none() {
                                    *guard = Some(z.to_vec());
                                }
                                found_survivor.store(true, Ordering::Relaxed);
                                return false;
                            }

                            if local_next.len() >= local_cap {
                                // Bounded-memory spill: close this surviving child directly via DFS
                                // in O(max_e) stack space instead of growing HashSet<NodeKey>.
                                return dfs_close_node(
                                    ctx,
                                    e,
                                    z,
                                    &mut dfs_stack,
                                    &mut dfs_ticks,
                                    deadline,
                                    timed_out,
                                    found_survivor,
                                    any_tight_ref,
                                    surv_ref,
                                );
                            }

                            if z.len() == cfg.n && e == 1 {
                                // Fast lookahead filter at e == 1: avoid canonicalizing & hashing
                                // full-size nodes that have 0 witness-free lifts at e == 2!
                                let mut has_child = false;
                                cols_ref.unwrap().run(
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
                                    Some(wshift),
                                    e,
                                    node.as_slice(),
                                    deadline,
                                    timed_out,
                                    &mut handle_z,
                                );
                            } else {
                                cols_ref.unwrap().run(
                                    node.as_slice(),
                                    &mut clauses_buf,
                                    handle_z,
                                );
                            }
                        } else {
                            lift_partial_node(
                                cfg,
                                ft_ref.unwrap(),
                                Some(wshift),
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

        // Merge deduplicated canonical orbits for next level (strictly bounded by TREE_MERGED_CAP)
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

/// Runs the level-by-level canonical-parent dyadic lift tree on all `tree_roots` (`|C| <= s0`).
#[cfg(test)]
fn run_tree_half(
    cfg: &LiftCfg,
    wshift: &WShiftTable,
    roots: Vec<NodeKey>,
    threads: usize,
    deadline: Option<Instant>,
    timed_out: &AtomicBool,
    found_survivor: &AtomicBool,
    level_counts: &mut Vec<usize>,
) -> (LiftOutcome, Option<Vec<u32>>) {
    let ctx = TreeCtx::new(cfg, wshift);
    run_tree_half_with_ctx(
        &ctx,
        roots,
        threads,
        deadline,
        timed_out,
        found_survivor,
        level_counts,
    )
}

// ============================================================================
// Breakthrough B5: Purpose-Built GPU cov2 Minimal-Cover DFS + Streaming Census Lift
// ============================================================================

#[cfg(any(target_os = "macos", feature = "cuda"))]
mod gpu_b5 {
    use super::*;
    use std::collections::HashMap;
    use std::ffi::{CStr, CString};
    use std::os::raw::{c_char, c_int, c_void};

    #[cfg(all(target_os = "macos", not(feature = "cuda")))]
    const HYBRID_MSL_SOURCE: &str = include_str!("../../metal/hybrid_dfs.metal");
    #[cfg(feature = "cuda")]
    const HYBRID_MSL_SOURCE: &str = "";

    const CTRL_CENSUS_CNT: usize = 1;
    const CTRL_TREE_CNT: usize = 2;
    const CTRL_OV_CNT: usize = 3;
    const CTRL_FALLBACK_CNT: usize = 4;
    const CTRL_TRUNCATED: usize = 5;
    const CTRL_LIFT_CLOSED: usize = 7;
    const CTRL_LIFT_E1_KILLED: usize = 8;
    const CTRL_LIFT_E2_KILLED: usize = 9;
    const CTRL_LIFT_E3_KILLED: usize = 10;
    const CTRL_LIFT_E4_KILLED: usize = 11;

    const HARD_MAX_BUF: u32 = 4_194_304;

    #[repr(C)]
    #[derive(Clone, Copy, Debug)]
    pub struct HybridGpuParams {
        pub n: u32,
        pub p: u32,
        pub m: u32,
        pub nw: u32,
        pub l_len: u32,
        pub s0: u32,
        pub max_e: u32,
        pub q0: u32,
        pub strict_parity: u32,
        pub use_wgain: u32,
        pub num_rho: u32,
        pub max_l_stride: u32,
        pub max_cov_deg: u32,
        pub num_items: u32,
        pub step_budget: u32,
        pub max_census: u32,
        pub max_tree: u32,
        pub max_overflow: u32,
        pub max_fallback: u32,
        pub tail_mask: u32,
        pub last_w: u32,
        pub _pad0: u32,
        pub _pad1: u32,
        pub _pad2: u32,
    }

    #[repr(C)]
    #[derive(Clone, Copy, Debug)]
    pub struct HybridWorkItem {
        pub cov: [u32; 8],
        pub cov2: [u32; 8],
        pub cand: [u32; 8],
        pub chosen_log: [u8; 24],
        pub rho: u16,
        pub sigma: u16,
        pub o5_id: u16,
        pub depth: u16,
        pub branch_t: u16,
        pub _pad: u16,
    }

    #[repr(C)]
    #[derive(Clone, Copy, Debug)]
    pub struct HybridLeaf {
        pub vals: [u16; 24],
        pub len: u16,
        pub flags: u16,
    }

    #[repr(C)]
    #[derive(Clone, Copy, Debug, Default)]
    pub struct HybridSgStats {
        pub cover_nodes: u64,
        pub l1_covers: u64,
        pub census_covers: u64,
        pub census_e1_fast_killed: u64,
        pub tree_covers: u64,
        pub l1_hash_lo: u64,
        pub l1_hash_hi: u64,
        pub size_hist: [u64; 25],
    }

    unsafe extern "C" {
        fn lr_hybrid_gpu_init(
            msl_source: *const c_char,
            nw: u32,
            hankel_win: *const u32,
            hankel_win_len: usize,
            exp_tbl: *const u16,
            exp_tbl_len: usize,
            l_list: *const u16,
            l_list_len: usize,
            r_less_log: *const u16,
            r_less_log_len: usize,
            root_rank_log: *const u16,
            root_rank_log_len: usize,
            rank1_log: *const u8,
            rank1_log_len: usize,
            s_less_log: *const u16,
            s_less_log_len: usize,
            rank2_log: *const u8,
            rank2_log_len: usize,
            t_less_log: *const u16,
            t_less_log_len: usize,
            e1_cov0_log: *const u32,
            e1_cov0_len: usize,
            e1_cov1_log: *const u32,
            e1_cov1_len: usize,
            inv_deg_u16: *const u16,
            inv_deg_len: usize,
            wshift_cost: *const u32,
            wshift_cost_len: usize,
            err_buf: *mut c_char,
            err_len: usize,
            dev_name_out: *mut c_char,
            dev_name_len: usize,
        ) -> *mut c_void;

        fn lr_hybrid_gpu_run_batch(
            ctx: *mut c_void,
            params: *const HybridGpuParams,
            items: *const HybridWorkItem,
            num_items: u32,
            stats_out: *mut HybridSgStats,
            ctrl_out: *mut u32,
            tree_ptr_out: *mut *const HybridLeaf,
            fallback_ptr_out: *mut *const HybridLeaf,
            ov_ptr_out: *mut *const HybridWorkItem,
            gpu_ms_out: *mut f64,
            err_buf: *mut c_char,
            err_len: usize,
        ) -> c_int;

        fn lr_hybrid_gpu_free(ctx: *mut c_void);
    }

    /// Discrete-log Hankel tables (`<= 8 KB` hot tables) verified exhaustively against `PrimeTables`.
    pub(super) struct HybridLogcTables {
        pub m: usize,
        pub nw: usize,
        pub exp_tbl: Vec<u16>,
        pub log_tbl: Vec<u16>,
        pub l_list: Vec<u16>,
        pub hankel_win: Vec<u32>,
        pub r_less_log: Vec<u16>,
        pub root_rank_log: Vec<u16>,
        pub rank1_log: Vec<u8>,
        pub s_less_log: Vec<u16>,
        pub rank2_log: Vec<u8>,
        pub t_less_log: Vec<u16>,
        pub o5_map: HashMap<(u16, u16), u16>,
        pub e1_cov0_log: Vec<u32>,
        pub e1_cov1_log: Vec<u32>,
        pub wshift_cost: Vec<u32>,
        pub num_rho: usize,
        pub max_l_stride: usize,
        pub tail_mask: u32,
        pub last_w: u32,
    }

    fn mod_pow(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
        let mut res = 1u64;
        base %= modulus;
        while exp > 0 {
            if (exp & 1) != 0 {
                res = (res * base) % modulus;
            }
            base = (base * base) % modulus;
            exp >>= 1;
        }
        res
    }

    fn primitive_root_prime(p: u32) -> u32 {
        if p == 3 {
            return 2;
        }
        let phi = p - 1;
        let mut factors = Vec::new();
        let mut rem = phi;
        let mut d = 2u32;
        while d * d <= rem {
            if rem % d == 0 {
                factors.push(d);
                while rem % d == 0 {
                    rem /= d;
                }
            }
            d += 1;
        }
        if rem > 1 {
            factors.push(rem);
        }
        for g in 2..p {
            let mut ok = true;
            for &q in &factors {
                if mod_pow(g as u64, (phi / q) as u64, p as u64) == 1 {
                    ok = false;
                    break;
                }
            }
            if ok {
                return g;
            }
        }
        unreachable!("prime p={p} always has a primitive root");
    }

    pub(super) fn build_logc_tables<M: BitMask>(
        tbl: &PrimeTables<M>,
        tasks: &[CoverTask<M>],
    ) -> Result<HybridLogcTables, String> {
        let p = tbl.p;
        let m = tbl.h;
        if !is_prime(p) {
            return Err(format!("GPU LogCDFS requires prime modulus (got M={p})"));
        }
        if m == 0 || m > 256 {
            return Err(format!("m={m} out of GPU range 1..=256"));
        }
        let nw: usize = if m <= 128 { 4 } else { 8 };
        let g = primitive_root_prime(p) as u64;
        let p64 = p as u64;

        let mut exp_tbl = vec![0u16; m];
        let mut log_tbl = vec![u16::MAX; m + 1];
        let mut cur = 1u64;
        for i in 0..m {
            let v = fold_mod(cur, p64) as usize;
            if v == 0 || v > m || log_tbl[v] != u16::MAX {
                return Err(format!("discrete-log bijection failed for p={p}"));
            }
            exp_tbl[i] = v as u16;
            log_tbl[v] = i as u16;
            cur = (cur * g) % p64;
        }
        assert_eq!(exp_tbl[0], 1);
        assert_eq!(log_tbl[1], 0);

        // L = { log[x] : x in coverers[0] (i.e. x covers t = 1) }
        let mut l_list: Vec<u16> = tbl.coverers[0]
            .iter()
            .map(|&v| log_tbl[v as usize])
            .collect();
        l_list.sort_unstable();
        let l_len = l_list.len();
        if l_len >= 255 {
            return Err(format!("|L|={l_len} exceeds u8 rank sentinel"));
        }

        // Build periodic bit-row R[0 .. m + 32*nw + 32) and 32-bit Hankel window table
        let mut in_l = vec![false; m];
        for &l in &l_list {
            in_l[l as usize] = true;
        }
        let win_len = m + 32 * nw;
        let mut hankel_win = vec![0u32; win_len];
        for o in 0..win_len {
            let mut w = 0u32;
            for b in 0..32 {
                if in_l[(o + b) % m] {
                    w |= 1u32 << b;
                }
            }
            hankel_win[o] = w;
        }

        let last_w = ((m - 1) >> 5) as u32;
        let tail_rem = m & 31;
        let tail_mask: u32 = if tail_rem == 0 {
            u32::MAX
        } else {
            (1u32 << tail_rem) - 1
        };

        // Exhaustive verification of Hankel identity against PrimeTables::cov & time_cands!
        for i in 0..m {
            let raw_v = (exp_tbl[i] - 1) as usize;
            for j in 0..m {
                let raw_t = (exp_tbl[j] - 1) as usize;
                let w = j >> 5;
                let mut word = hankel_win[i + (w << 5)];
                if (w as u32) == last_w {
                    word &= tail_mask;
                }
                let got = ((word >> (j & 31)) & 1) != 0;
                if got != tbl.cov[raw_v].get_bit(raw_t) || got != tbl.time_cands[raw_t].get_bit(raw_v)
                {
                    return Err(format!("Hankel verification failed at p={p} i={i} j={j}"));
                }
            }
        }

        // O3/O4 tables in log coordinates
        let num_rho = if tbl.root_t0 != usize::MAX {
            tbl.coverers[tbl.root_t0].len()
        } else {
            0
        };
        let mut r_less_log = Vec::with_capacity(num_rho);
        if tbl.root_t0 != usize::MAX {
            for &v16 in &tbl.coverers[tbl.root_t0] {
                r_less_log.push(log_tbl[v16 as usize]);
            }
        }
        let mut root_rank_log = vec![u16::MAX; m];
        for li in 0..m {
            root_rank_log[li] = tbl.root_rank[(exp_tbl[li] - 1) as usize];
        }

        let max_l_stride = l_len.max(1);
        let mut rank1_log = vec![0xFFu8; num_rho.max(1) * m];
        let mut s_less_log = vec![0u16; num_rho.max(1) * max_l_stride];
        for rho in 0..num_rho {
            let rk1 = &tbl.rank1[rho];
            for li in 0..m {
                let r = rk1[(exp_tbl[li] - 1) as usize];
                rank1_log[rho * m + li] = if r == u16::MAX { 0xFFu8 } else { r as u8 };
            }
            let t1 = tbl.tau1_time[rho];
            if t1 != usize::MAX {
                for (k, &v16) in tbl.coverers[t1].iter().enumerate() {
                    s_less_log[rho * max_l_stride + k] = log_tbl[v16 as usize];
                }
            }
        }

        // O5 rank2_log / t_less_log indexed by sequential o5_id for every distinct (rho, sigma) in tasks
        let mut o5_map: HashMap<(u16, u16), u16> = HashMap::new();
        let mut o5_pairs: Vec<(u16, u16)> = Vec::new();
        for t in tasks {
            if t.rho != u16::MAX && t.sigma != u16::MAX {
                let key = (t.rho, t.sigma);
                if !o5_map.contains_key(&key) {
                    let id = o5_pairs.len() as u16;
                    o5_map.insert(key, id);
                    o5_pairs.push(key);
                }
            }
        }
        let num_o5 = o5_pairs.len().max(1);
        let mut rank2_log = vec![0xFFu8; num_o5 * m];
        let mut t_less_log = vec![0u16; num_o5 * max_l_stride];
        let mut o5_tmp = O5Cache::new(m);
        for (id, &(rho, sigma)) in o5_pairs.iter().enumerate() {
            o5_tmp.ensure_o5(tbl, rho, sigma);
            for li in 0..m {
                let r = o5_tmp.o5_rank2[(exp_tbl[li] - 1) as usize];
                rank2_log[id * m + li] = if r == u16::MAX { 0xFFu8 } else { r as u8 };
            }
            if o5_tmp.o5_t2 != usize::MAX {
                for (k, &v16) in tbl.coverers[o5_tmp.o5_t2].iter().enumerate() {
                    t_less_log[id * max_l_stride + k] = log_tbl[v16 as usize];
                }
            }
        }

        // e = 1 odd-time coverage bitmasks indexed by log-speed `li` (raw odd-time bits 0..m)
        let mut e1_cov0_log = vec![0u32; m * nw];
        let mut e1_cov1_log = vec![0u32; m * nw];
        for li in 0..m {
            let raw_xi = (exp_tbl[li] - 1) as usize;
            let m0 = tbl.e1_cov0[raw_xi];
            let m1 = tbl.e1_cov1[raw_xi];
            for ti in 0..m {
                let w = ti >> 5;
                let bit = 1u32 << (ti & 31);
                if m0.get_bit(ti) {
                    e1_cov0_log[li * nw + w] |= bit;
                }
                if m1.get_bit(ti) {
                    e1_cov1_log[li * nw + w] |= bit;
                }
            }
        }

        let mut wshift_cost = Vec::with_capacity(121);
        for a in 0..11 {
            for tz in 0..11 {
                wshift_cost.push(tbl.wshift.cost[a][tz]);
            }
        }

        Ok(HybridLogcTables {
            m,
            nw,
            exp_tbl,
            log_tbl,
            l_list,
            hankel_win,
            r_less_log,
            root_rank_log,
            rank1_log,
            s_less_log,
            rank2_log,
            t_less_log,
            o5_map,
            e1_cov0_log,
            e1_cov1_log,
            wshift_cost,
            num_rho,
            max_l_stride,
            tail_mask,
            last_w,
        })
    }

    fn permute_raw_mask_to_log<M: BitMask>(raw_mask: M, log_tbl: &[u16]) -> [u32; 8] {
        let mut out = [0u32; 8];
        raw_mask.for_each_bit(|raw_i| {
            let li = log_tbl[raw_i + 1] as usize;
            out[li >> 5] |= 1u32 << (li & 31);
        });
        out
    }

    pub(super) struct HybridGpuCtx {
        raw: *mut c_void,
        pub dev_name: String,
    }

    impl HybridGpuCtx {
        pub(super) fn new<M: BitMask>(
            tbl: &PrimeTables<M>,
            lt: &HybridLogcTables,
        ) -> Result<Self, String> {
            let msl_c = CString::new(HYBRID_MSL_SOURCE).map_err(|e| e.to_string())?;
            let mut err_buf = vec![0u8; 2048];
            let mut dev_buf = vec![0u8; 128];
            let ptr = unsafe {
                lr_hybrid_gpu_init(
                    msl_c.as_ptr(),
                    lt.nw as u32,
                    lt.hankel_win.as_ptr(),
                    lt.hankel_win.len(),
                    lt.exp_tbl.as_ptr(),
                    lt.exp_tbl.len(),
                    lt.l_list.as_ptr(),
                    lt.l_list.len(),
                    lt.r_less_log.as_ptr(),
                    lt.r_less_log.len(),
                    lt.root_rank_log.as_ptr(),
                    lt.root_rank_log.len(),
                    lt.rank1_log.as_ptr(),
                    lt.rank1_log.len(),
                    lt.s_less_log.as_ptr(),
                    lt.s_less_log.len(),
                    lt.rank2_log.as_ptr(),
                    lt.rank2_log.len(),
                    lt.t_less_log.as_ptr(),
                    lt.t_less_log.len(),
                    lt.e1_cov0_log.as_ptr(),
                    lt.e1_cov0_log.len(),
                    lt.e1_cov1_log.as_ptr(),
                    lt.e1_cov1_log.len(),
                    tbl.inv_deg_u16.as_ptr(),
                    257.min(tbl.inv_deg_u16.len()),
                    lt.wshift_cost.as_ptr(),
                    lt.wshift_cost.len(),
                    err_buf.as_mut_ptr() as *mut c_char,
                    err_buf.len(),
                    dev_buf.as_mut_ptr() as *mut c_char,
                    dev_buf.len(),
                )
            };
            if ptr.is_null() {
                let msg = unsafe { CStr::from_ptr(err_buf.as_ptr() as *const c_char) }
                    .to_string_lossy()
                    .into_owned();
                return Err(msg);
            }
            let dev_name = unsafe { CStr::from_ptr(dev_buf.as_ptr() as *const c_char) }
                .to_string_lossy()
                .into_owned();
            Ok(Self { raw: ptr, dev_name })
        }

        #[allow(clippy::too_many_arguments)]
        fn run_batch_zero_drop<M: BitMask>(
            &self,
            base_params: HybridGpuParams,
            items: &[HybridWorkItem],
            tbl: &PrimeTables<M>,
            cfg: &LiftCfg,
            threads: usize,
            deadline: Option<Instant>,
            timed_out: &AtomicBool,
            found_survivor: &AtomicBool,
            agg_stats: &mut HybridSgStats,
            total_gpu_ms: &mut f64,
            total_lift_closed: &mut u64,
            total_lift_e1: &mut u64,
            total_lift_e2: &mut u64,
            total_lift_e3: &mut u64,
            total_lift_e4: &mut u64,
            total_fallback: &mut u64,
            saw_tight: &mut bool,
            example_survivor: &mut Option<Vec<u32>>,
            tree_roots: &mut Vec<NodeKey>,
            next_queue: &mut Vec<HybridWorkItem>,
        ) -> Result<(), String> {
            if items.is_empty()
                || found_survivor.load(Ordering::Relaxed)
                || timed_out.load(Ordering::Relaxed)
            {
                return Ok(());
            }
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    timed_out.store(true, Ordering::Relaxed);
                    return Ok(());
                }
            }

            let mut params = base_params;
            params.num_items = items.len() as u32;
            let mut stats = HybridSgStats::default();
            let mut ctrl = [0u32; 16];
            let mut tree_ptr: *const HybridLeaf = std::ptr::null();
            let mut fb_ptr: *const HybridLeaf = std::ptr::null();
            let mut ov_ptr: *const HybridWorkItem = std::ptr::null();
            let mut gpu_ms = 0.0f64;
            let mut err_buf = vec![0u8; 1024];

            let rc = unsafe {
                lr_hybrid_gpu_run_batch(
                    self.raw,
                    &params,
                    items.as_ptr(),
                    items.len() as u32,
                    &mut stats,
                    ctrl.as_mut_ptr(),
                    &mut tree_ptr,
                    &mut fb_ptr,
                    &mut ov_ptr,
                    &mut gpu_ms,
                    err_buf.as_mut_ptr() as *mut c_char,
                    err_buf.len(),
                )
            };
            if rc != 0 {
                let msg = unsafe { CStr::from_ptr(err_buf.as_ptr() as *const c_char) }
                    .to_string_lossy()
                    .into_owned();
                return Err(msg);
            }
            *total_gpu_ms += gpu_ms;

            // Zero-drop truncation recovery: discard partial stats and halve batch (or double caps)
            if ctrl[CTRL_TRUNCATED] != 0
                || ctrl[CTRL_CENSUS_CNT] > params.max_census
                || ctrl[CTRL_TREE_CNT] > params.max_tree
                || ctrl[CTRL_OV_CNT] > params.max_overflow
                || ctrl[CTRL_FALLBACK_CNT] > params.max_fallback
            {
                if items.len() >= 2 {
                    let mid = items.len() / 2;
                    self.run_batch_zero_drop(
                        base_params,
                        &items[..mid],
                        tbl,
                        cfg,
                        threads,
                        deadline,
                        timed_out,
                        found_survivor,
                        agg_stats,
                        total_gpu_ms,
                        total_lift_closed,
                        total_lift_e1,
                        total_lift_e2,
                        total_lift_e3,
                        total_lift_e4,
                        total_fallback,
                        saw_tight,
                        example_survivor,
                        tree_roots,
                        next_queue,
                    )?;
                    self.run_batch_zero_drop(
                        base_params,
                        &items[mid..],
                        tbl,
                        cfg,
                        threads,
                        deadline,
                        timed_out,
                        found_survivor,
                        agg_stats,
                        total_gpu_ms,
                        total_lift_closed,
                        total_lift_e1,
                        total_lift_e2,
                        total_lift_e3,
                        total_lift_e4,
                        total_fallback,
                        saw_tight,
                        example_survivor,
                        tree_roots,
                        next_queue,
                    )?;
                    return Ok(());
                } else {
                    let mut grown = base_params;
                    grown.max_census = (grown.max_census.saturating_mul(2)).min(HARD_MAX_BUF);
                    grown.max_tree = (grown.max_tree.saturating_mul(2)).min(HARD_MAX_BUF);
                    grown.max_overflow = (grown.max_overflow.saturating_mul(2)).min(HARD_MAX_BUF);
                    grown.max_fallback = (grown.max_fallback.saturating_mul(2)).min(HARD_MAX_BUF);
                    grown.step_budget = (grown.step_budget / 2).max(16);
                    if grown.max_census == base_params.max_census
                        && grown.max_tree == base_params.max_tree
                        && grown.step_budget == base_params.step_budget
                    {
                        return Err(format!(
                            "GPU batch exceeded HARD_MAX_BUF ({HARD_MAX_BUF}): ctrl={ctrl:?}"
                        ));
                    }
                    return self.run_batch_zero_drop(
                        grown,
                        items,
                        tbl,
                        cfg,
                        threads,
                        deadline,
                        timed_out,
                        found_survivor,
                        agg_stats,
                        total_gpu_ms,
                        total_lift_closed,
                        total_lift_e1,
                        total_lift_e2,
                        total_lift_e3,
                        total_lift_e4,
                        total_fallback,
                        saw_tight,
                        example_survivor,
                        tree_roots,
                        next_queue,
                    );
                }
            }

            // Batch succeeded losslessly: merge stats!
            agg_stats.cover_nodes += stats.cover_nodes;
            agg_stats.l1_covers += stats.l1_covers;
            agg_stats.census_covers += stats.census_covers;
            agg_stats.census_e1_fast_killed += stats.census_e1_fast_killed;
            agg_stats.tree_covers += stats.tree_covers;
            let cur_h = ((agg_stats.l1_hash_hi as u128) << 64) | (agg_stats.l1_hash_lo as u128);
            let add_h = ((stats.l1_hash_hi as u128) << 64) | (stats.l1_hash_lo as u128);
            let new_h = cur_h.wrapping_add(add_h);
            agg_stats.l1_hash_lo = new_h as u64;
            agg_stats.l1_hash_hi = (new_h >> 64) as u64;
            for k in 0..25 {
                agg_stats.size_hist[k] += stats.size_hist[k];
            }
            *total_lift_closed += ctrl[CTRL_LIFT_CLOSED] as u64;
            *total_lift_e1 += ctrl[CTRL_LIFT_E1_KILLED] as u64;
            *total_lift_e2 += ctrl[CTRL_LIFT_E2_KILLED] as u64;
            *total_lift_e3 += ctrl[CTRL_LIFT_E3_KILLED] as u64;
            *total_lift_e4 += ctrl[CTRL_LIFT_E4_KILLED] as u64;

            // Collect tree-half covers (|C| <= s0)
            let tree_cnt = ctrl[CTRL_TREE_CNT] as usize;
            if tree_cnt > 0 && !tree_ptr.is_null() {
                let slice = unsafe { std::slice::from_raw_parts(tree_ptr, tree_cnt) };
                tree_roots.reserve(tree_cnt);
                for lf in slice {
                    let len = lf.len as usize;
                    let mut vals = [0u32; MAX_N];
                    for i in 0..len {
                        vals[i] = lf.vals[i] as u32;
                    }
                    tree_roots.push(NodeKey {
                        len: len as u8,
                        vals,
                    });
                }
            }

            // Collect overflow work items
            let ov_cnt = ctrl[CTRL_OV_CNT] as usize;
            if ov_cnt > 0 && !ov_ptr.is_null() {
                let slice = unsafe { std::slice::from_raw_parts(ov_ptr, ov_cnt) };
                next_queue.extend_from_slice(slice);
            }

            // Resolve CPU fallback census covers (tight orbits + deep e >= 3 survivors)
            let fb_cnt = ctrl[CTRL_FALLBACK_CNT] as usize;
            *total_fallback += fb_cnt as u64;
            if fb_cnt > 0 && !fb_ptr.is_null() {
                let fb_slice = unsafe { std::slice::from_raw_parts(fb_ptr, fb_cnt) };
                if fb_cnt <= 32 || threads <= 1 {
                    let mut clauses_e1 = Vec::with_capacity(tbl.h);
                    let mut clauses_stack = vec![Vec::with_capacity(512); (cfg.max_e as usize) + 1];
                    let mut pos_arr = [0u32; 640];
                    let mut neg_arr = [0u32; 640];
                    let mut c_buf = [0u32; MAX_N];
                    for lf in fb_slice {
                        if found_survivor.load(Ordering::Relaxed)
                            || timed_out.load(Ordering::Relaxed)
                        {
                            break;
                        }
                        let len = lf.len as usize;
                        for i in 0..len {
                            c_buf[i] = lf.vals[i] as u32;
                        }
                        let out = close_census_cover(
                            tbl,
                            cfg,
                            &c_buf[..len],
                            &mut clauses_e1,
                            &mut clauses_stack,
                            &mut pos_arr,
                            &mut neg_arr,
                            saw_tight,
                            example_survivor,
                            deadline,
                            timed_out,
                        );
                        if out == LiftOutcome::NonTightSurvivor {
                            found_survivor.store(true, Ordering::Relaxed);
                            break;
                        }
                    }
                } else {
                    let next_fb = AtomicUsize::new(0);
                    let any_tight = AtomicBool::new(false);
                    let surv_mtx: Mutex<Option<Vec<u32>>> = Mutex::new(None);
                    let n_w = threads.min(fb_cnt).max(1);
                    thread::scope(|sc| {
                        for _ in 0..n_w {
                            let next_ref = &next_fb;
                            let tight_ref = &any_tight;
                            let surv_ref = &surv_mtx;
                            sc.spawn(move || {
                                let mut clauses_e1 = Vec::with_capacity(tbl.h);
                                let mut clauses_stack =
                                    vec![Vec::with_capacity(512); (cfg.max_e as usize) + 1];
                                let mut pos_arr = [0u32; 640];
                                let mut neg_arr = [0u32; 640];
                                let mut c_buf = [0u32; MAX_N];
                                let mut local_tight = false;
                                let mut local_surv: Option<Vec<u32>> = None;
                                loop {
                                    if found_survivor.load(Ordering::Relaxed)
                                        || timed_out.load(Ordering::Relaxed)
                                    {
                                        break;
                                    }
                                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                                    if idx >= fb_cnt {
                                        break;
                                    }
                                    let lf = &fb_slice[idx];
                                    let len = lf.len as usize;
                                    for i in 0..len {
                                        c_buf[i] = lf.vals[i] as u32;
                                    }
                                    let out = close_census_cover(
                                        tbl,
                                        cfg,
                                        &c_buf[..len],
                                        &mut clauses_e1,
                                        &mut clauses_stack,
                                        &mut pos_arr,
                                        &mut neg_arr,
                                        &mut local_tight,
                                        &mut local_surv,
                                        deadline,
                                        timed_out,
                                    );
                                    if out == LiftOutcome::NonTightSurvivor {
                                        found_survivor.store(true, Ordering::Relaxed);
                                        break;
                                    }
                                }
                                if local_tight {
                                    tight_ref.store(true, Ordering::Relaxed);
                                }
                                if let Some(sv) = local_surv {
                                    let mut g = surv_ref.lock().unwrap();
                                    if g.is_none() {
                                        *g = Some(sv);
                                    }
                                }
                            });
                        }
                    });
                    if any_tight.load(Ordering::Relaxed) {
                        *saw_tight = true;
                    }
                    if example_survivor.is_none() {
                        *example_survivor = surv_mtx.into_inner().unwrap();
                    }
                }
            }

            Ok(())
        }
    }

    impl Drop for HybridGpuCtx {
        fn drop(&mut self) {
            if !self.raw.is_null() {
                unsafe { lr_hybrid_gpu_free(self.raw) };
                self.raw = std::ptr::null_mut();
            }
        }
    }

    pub(super) struct GpuPhase1Out {
        pub stats: HybridSgStats,
        pub saw_tight: bool,
        pub example_survivor: Option<Vec<u32>>,
        pub tree_roots: Vec<NodeKey>,
        pub gpu_ms: f64,
        pub flush_phase2_ms: f64,
        pub dev_name: String,
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn run_phase1_gpu<M: BitMask>(
        tbl: &PrimeTables<M>,
        cfg: &LiftCfg,
        tree_ctx: &TreeCtx,
        tasks: &[CoverTask<M>],
        s0: usize,
        use_wgain: bool,
        threads: usize,
        deadline: Option<Instant>,
        timed_out: &AtomicBool,
        found_survivor: &AtomicBool,
    ) -> Result<GpuPhase1Out, String> {
        let lt = build_logc_tables(tbl, tasks)?;
        let ctx = HybridGpuCtx::new(tbl, &lt)?;

        // Convert CoverTask<M> into log-coordinate HybridWorkItems
        let mut queue: Vec<HybridWorkItem> = Vec::with_capacity(tasks.len());
        for t in tasks {
            let mut chosen_log = [0u8; 24];
            for (i, &v) in t.chosen.iter().enumerate() {
                chosen_log[i] = lt.log_tbl[v as usize] as u8;
            }
            let o5_id = if t.rho != u16::MAX && t.sigma != u16::MAX {
                *lt.o5_map.get(&(t.rho, t.sigma)).unwrap_or(&u16::MAX)
            } else {
                u16::MAX
            };
            queue.push(HybridWorkItem {
                cov: permute_raw_mask_to_log(t.cov, &lt.log_tbl),
                cov2: permute_raw_mask_to_log(t.cov2, &lt.log_tbl),
                cand: permute_raw_mask_to_log(t.cand, &lt.log_tbl),
                chosen_log,
                rho: t.rho,
                sigma: t.sigma,
                o5_id,
                depth: t.chosen.len() as u16,
                branch_t: u16::MAX,
                _pad: 0,
            });
        }

        let default_batch_items: usize = env::var("LR_HYBRID_GPU_BATCH")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(8192)
            .clamp(256, 65536);
        let budget_env = env::var("LR_HYBRID_GPU_BUDGET")
            .ok()
            .and_then(|s| s.parse::<u32>().ok());
        let budget_overridden = budget_env.is_some();
        let default_step_budget: u32 = budget_env.unwrap_or(512).clamp(32, 65536);

        let base_params = HybridGpuParams {
            n: cfg.n as u32,
            p: cfg.p,
            m: lt.m as u32,
            nw: lt.nw as u32,
            l_len: lt.l_list.len() as u32,
            s0: s0 as u32,
            max_e: cfg.max_e,
            q0: cfg.q0,
            strict_parity: if cfg.strict_parity { 1 } else { 0 },
            use_wgain: if use_wgain { 1 } else { 0 },
            num_rho: lt.num_rho as u32,
            max_l_stride: lt.max_l_stride as u32,
            max_cov_deg: tbl.max_cov_deg as u32,
            num_items: 0,
            step_budget: default_step_budget,
            max_census: 2_097_152,
            max_tree: 1_048_576,
            max_overflow: 262_144,
            max_fallback: 131_072,
            tail_mask: lt.tail_mask,
            last_w: lt.last_w,
            _pad0: 0,
            _pad1: 0,
            _pad2: 0,
        };

        let mut agg_stats = HybridSgStats::default();
        let mut total_gpu_ms = 0.0f64;
        let mut total_lift_closed = 0u64;
        let mut total_lift_e1 = 0u64;
        let mut total_lift_e2 = 0u64;
        let mut total_lift_e3 = 0u64;
        let mut total_lift_e4 = 0u64;
        let mut total_fallback = 0u64;
        let mut saw_tight = false;
        let mut example_survivor: Option<Vec<u32>> = None;
        let mut tree_roots: Vec<NodeKey> = Vec::new();
        let mut next_queue: Vec<HybridWorkItem> = Vec::new();
        let mut flush_phase2_ms = 0.0f64;
        let mut batches = 0u32;

        // Overlap Phase 1 GPU batches with Phase 2 CPU tree lifting via a bounded channel:
        // once `tree_roots` reaches `TREE_GPU_PIPE_CHUNK`, ship the chunk to a background
        // Phase 2 consumer so the GPU immediately launches the next batch while CPU lifts.
        const TREE_GPU_PIPE_CHUNK: usize = 8_192;
        let mut gpu_err: Option<String> = None;
        let (bg_tight, bg_surv) = thread::scope(|sc| {
            let (tx, rx) = std::sync::mpsc::sync_channel::<Vec<NodeKey>>(2);
            let bg_threads = threads.saturating_sub(1).max(1);
            let bg_handle = sc.spawn(move || {
                let mut local_tight = false;
                let mut local_surv: Option<Vec<u32>> = None;
                while let Ok(chunk) = rx.recv() {
                    if found_survivor.load(Ordering::Relaxed)
                        || timed_out.load(Ordering::Relaxed)
                    {
                        break;
                    }
                    let mut tmp_levels = Vec::new();
                    let (out, surv) = run_tree_half_with_ctx(
                        tree_ctx,
                        chunk,
                        bg_threads,
                        deadline,
                        timed_out,
                        found_survivor,
                        &mut tmp_levels,
                    );
                    match out {
                        LiftOutcome::TightOnly => local_tight = true,
                        LiftOutcome::NonTightSurvivor => {
                            if local_surv.is_none() {
                                local_surv = surv;
                            }
                        }
                        LiftOutcome::Closed | LiftOutcome::TimedOut => {}
                    }
                }
                (local_tight, local_surv)
            });

            while !queue.is_empty()
                && !found_survivor.load(Ordering::Relaxed)
                && !timed_out.load(Ordering::Relaxed)
            {
                if let Some(dl) = deadline {
                    if Instant::now() >= dl {
                        timed_out.store(true, Ordering::Relaxed);
                        break;
                    }
                }
                // Queue-size-adaptive step budget:
                // - While queue < 4096 (both startup fan-out and tail stragglers), use smaller budgets
                //   so heavy subtrees split across all GPU SIMD-groups instead of straggling.
                // - On fully saturated NW=8 batches (p in [257..511], queue >= batch_items), raise
                //   budget to 1024 (unless overridden via LR_HYBRID_GPU_BUDGET) to amortize spills.
                let mut batch_params = base_params;
                if queue.len() < 1024 {
                    batch_params.step_budget = 64.min(default_step_budget);
                } else if queue.len() < 2048 {
                    batch_params.step_budget = 128.min(default_step_budget);
                } else if queue.len() < 4096 {
                    batch_params.step_budget = 256.min(default_step_budget);
                } else if !budget_overridden && lt.nw == 8 && queue.len() >= default_batch_items {
                    batch_params.step_budget = 1024;
                }

                let take = queue.len().min(default_batch_items);
                // Pop from the back (LIFO) to keep work-item queue bounded in memory
                let start = queue.len() - take;
                let batch: Vec<HybridWorkItem> = queue.drain(start..).collect();
                next_queue.clear();

                if let Err(err) = ctx.run_batch_zero_drop(
                    batch_params,
                    &batch,
                    tbl,
                    cfg,
                    threads,
                    deadline,
                    timed_out,
                    found_survivor,
                    &mut agg_stats,
                    &mut total_gpu_ms,
                    &mut total_lift_closed,
                    &mut total_lift_e1,
                    &mut total_lift_e2,
                    &mut total_lift_e3,
                    &mut total_lift_e4,
                    &mut total_fallback,
                    &mut saw_tight,
                    &mut example_survivor,
                    &mut tree_roots,
                    &mut next_queue,
                ) {
                    gpu_err = Some(err);
                    break;
                }
                queue.append(&mut next_queue);
                if tree_roots.len() >= TREE_GPU_PIPE_CHUNK.min(TREE_GPU_FLUSH_CAP)
                    && !found_survivor.load(Ordering::Relaxed)
                    && !timed_out.load(Ordering::Relaxed)
                {
                    let chunk = std::mem::take(&mut tree_roots);
                    let t_fl = Instant::now();
                    let _ = tx.send(chunk);
                    flush_phase2_ms += t_fl.elapsed().as_secs_f64() * 1000.0;
                }
                batches += 1;
            }
            drop(tx);
            let t_join = Instant::now();
            let res = bg_handle.join().unwrap();
            flush_phase2_ms += t_join.elapsed().as_secs_f64() * 1000.0;
            res
        });
        if let Some(err) = gpu_err {
            return Err(err);
        }
        if bg_tight {
            saw_tight = true;
        }
        if example_survivor.is_none() {
            example_survivor = bg_surv;
        }

        if env::var("LR_GPU_DEBUG").is_ok() {
            eprintln!(
                "HYBRID_GPUTOTAL dev={} batches={} gpu_ms={:.2} nodes={} l1={} cens={} (e1_fast={} k2_closed={} [e1={} e2={} e3={} e4={}] cpu_fb={}) tree={}",
                ctx.dev_name,
                batches,
                total_gpu_ms,
                agg_stats.cover_nodes,
                agg_stats.l1_covers,
                agg_stats.census_covers,
                agg_stats.census_e1_fast_killed,
                total_lift_closed,
                total_lift_e1,
                total_lift_e2,
                total_lift_e3,
                total_lift_e4,
                total_fallback,
                agg_stats.tree_covers,
            );
        }

        Ok(GpuPhase1Out {
            stats: agg_stats,
            saw_tight,
            example_survivor,
            tree_roots,
            gpu_ms: total_gpu_ms,
            flush_phase2_ms,
            dev_name: ctx.dev_name.clone(),
        })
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
    gpu_ms: f64,
    used_gpu: bool,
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

#[allow(clippy::too_many_arguments)]
fn solve_hybrid_with_mask<M: BitMask>(
    cfg: LiftCfg,
    s0: usize,
    threads: usize,
    timeout_ms: Option<u64>,
    shard: (usize, usize),
    use_wgain: bool,
    use_gpu: bool,
    units_only: bool,
) -> HybridResult {
    let t0 = Instant::now();
    let deadline = timeout_ms.map(|ms| t0 + Duration::from_millis(ms));
    let timed_out = AtomicBool::new(false);
    let found_survivor = AtomicBool::new(false);

    let tbl = PrimeTables::<M>::new_with_mode(cfg.n, cfg.p, units_only);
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

    let mut cover_nodes = 0u64;
    let mut l1_covers = 0u64;
    let mut l1_hash = 0u128;
    let mut census_covers = 0u64;
    let mut tree_covers = 0u64;
    let mut size_hist = [0u64; MAX_N + 1];
    let mut saw_tight = false;
    let mut example_survivor: Option<Vec<u32>> = None;
    let mut tree_roots: Vec<NodeKey> = Vec::new();
    let mut gpu_ms = 0.0f64;
    let mut flush_phase2_ms = 0.0f64;
    let mut used_gpu = false;
    let tree_ctx = TreeCtx::new(&cfg, &tbl.wshift);

    #[cfg(any(target_os = "macos", feature = "cuda"))]
    if use_gpu && !tasks.is_empty() {
        match gpu_b5::run_phase1_gpu(
            &tbl,
            &cfg,
            &tree_ctx,
            &tasks,
            s0,
            use_wgain,
            threads,
            deadline,
            &timed_out,
            &found_survivor,
        ) {
            Ok(out) => {
                used_gpu = true;
                gpu_ms = out.gpu_ms;
                flush_phase2_ms = out.flush_phase2_ms;
                cover_nodes = out.stats.cover_nodes;
                l1_covers = out.stats.l1_covers;
                l1_hash = ((out.stats.l1_hash_hi as u128) << 64) | (out.stats.l1_hash_lo as u128);
                census_covers = out.stats.census_covers;
                tree_covers = out.stats.tree_covers;
                for i in 0..=MAX_N {
                    size_hist[i] = out.stats.size_hist[i];
                }
                saw_tight = out.saw_tight;
                example_survivor = out.example_survivor;
                tree_roots = out.tree_roots;
                let _ = out.dev_name;
            }
            Err(err) => {
                eprintln!("WARNING: lr_hybrid GPU init/run failed ({err}); falling back to CPU");
            }
        }
    }
    #[cfg(not(any(target_os = "macos", feature = "cuda")))]
    if use_gpu {
        eprintln!("WARNING: lr_hybrid built without Metal/CUDA GPU backend; running on CPU");
    }

    if !used_gpu {
        let next_task = AtomicUsize::new(0);
        let n_tasks = tasks.len();
        let worker_results: Mutex<Vec<WorkerStats>> = Mutex::new(Vec::new());

        let n_workers = threads.min(n_tasks.max(1)).max(1);
        thread::scope(|sc| {
            for _ in 0..n_workers {
                let tbl_ref = &tbl;
                let tree_ctx_ref = &tree_ctx;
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
                        tree_ctx: tree_ctx_ref,
                        s0,
                        use_wgain,
                        o5: O5Cache::new(tbl_ref.h),
                        wgain: WGainSimdScratch::new(),
                        stats: &mut stats,
                        clauses_e1: Vec::with_capacity(tbl_ref.h),
                        clauses_stack: vec![Vec::with_capacity(512); (cfg.max_e as usize) + 1],
                        pos_arr: [0u32; 640],
                        neg_arr: [0u32; 640],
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
                        if task.rho != u16::MAX {
                            ctx.o5.ensure_o3(tbl_ref, task.rho);
                            if task.sigma != u16::MAX {
                                ctx.o5.ensure_o5(tbl_ref, task.rho, task.sigma);
                            }
                        }
                        chosen.clear();
                        chosen.extend_from_slice(&task.chosen);
                        ctx.dfs(&mut chosen, task.cov, task.cov2, task.cand);
                    }
                    out_ref.lock().unwrap().push(stats);
                });
            }
        });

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
            flush_phase2_ms += st.flush_phase2_ms / (n_workers as f64);
        }
    }

    let phase1_ms = (t0.elapsed().as_secs_f64() * 1000.0 - flush_phase2_ms).max(0.0);

    let mut tree_levels = Vec::new();
    let t_p2 = Instant::now();
    if !found_survivor.load(Ordering::Relaxed) && !timed_out.load(Ordering::Relaxed) {
        let (tree_out, tree_surv) = run_tree_half_with_ctx(
            &tree_ctx,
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
    let phase2_ms = flush_phase2_ms + t_p2.elapsed().as_secs_f64() * 1000.0;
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
        gpu_ms,
        used_gpu,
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
fn solve_hybrid_full_opts(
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
    use_gpu: bool,
    units_only: bool,
) -> HybridResult {
    assert!(n >= 2 && n <= MAX_N, "n={n} out of range 2..={MAX_N}");
    if units_only {
        assert!(
            p >= 3 && (p & 1) == 1 && is_squarefree(p),
            "p={p} must be an odd squarefree integer in --units-only mode"
        );
    } else {
        assert!(p >= 3 && (p & 1) == 1 && is_prime(p), "p={p} must be an odd prime");
    }
    let cfg = LiftCfg {
        n,
        p,
        max_e,
        q0,
        strict_parity,
    };
    let h = ((p - 1) / 2) as usize;
    if h <= 128 {
        solve_hybrid_with_mask::<u128>(cfg, s0, threads, timeout_ms, shard, use_wgain, use_gpu, units_only)
    } else if h <= 256 {
        solve_hybrid_with_mask::<Mask256>(cfg, s0, threads, timeout_ms, shard, use_wgain, use_gpu, units_only)
    } else if h <= 512 {
        solve_hybrid_with_mask::<Mask512>(cfg, s0, threads, timeout_ms, shard, use_wgain, use_gpu, units_only)
    } else if h <= 640 {
        solve_hybrid_with_mask::<Mask640>(cfg, s0, threads, timeout_ms, shard, use_wgain, use_gpu, units_only)
    } else {
        panic!("p={p} exceeds supported max modulus 1281 (h={h} > 640)");
    }
}

#[cfg(test)]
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
    solve_hybrid_full_opts(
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
        false,
        false,
    )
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
            "Usage: lr_hybrid <n> <p> [--threads T] [--timeout-ms MS] [--max-e E] [--s0 S0] [--q0 Q0] [--shard i/N] [--units-only] [--gpu | --no-gpu] [--no-wgain] [--strict-parity] [--verbose]"
        );
        std::process::exit(2);
    }
    let n: usize = args[1].parse().expect("invalid n");
    let p: u32 = args[2].parse().expect("invalid p");

    let mut threads: usize = 4;
    let mut timeout_ms: Option<u64> = None;
    let mut max_e: u32 = if p <= 256 { 6 } else { 5 };
    let mut s0: usize = n - 1;
    let mut q0: u32 = env::var("LR_Q0")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or_else(|| default_q0(n, p));
    let mut strict_parity = false;
    let mut use_wgain = true;
    let mut use_gpu: bool = env::var("LR_GPU")
        .ok()
        .is_some_and(|v| !v.is_empty() && v != "0");
    let mut units_only: bool = env::var("LR_UNITS_ONLY")
        .ok()
        .is_some_and(|v| !v.is_empty() && v != "0");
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
            "--gpu" => {
                use_gpu = true;
            }
            "--no-gpu" => {
                use_gpu = false;
            }
            "--no-wgain" => {
                use_wgain = false;
            }
            "--strict-parity" => {
                strict_parity = true;
            }
            "--units-only" => {
                units_only = true;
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

    let res = solve_hybrid_full_opts(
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
        use_gpu,
        units_only,
    );

    if verbose {
        let cq_opt = match n {
            11 => k12_concrete_q_entry(p),
            13 => k14_concrete_q_entry(p),
            14 => k15_concrete_q_entry(p),
            15 => k16_concrete_q_entry(p),
            17 => k18_concrete_q_entry(p),
            19 => k20_concrete_q_entry(p),
            _ => None,
        };
        if let Some(cq) = cq_opt {
            eprintln!(
                "  k={} concrete-Q entry: p={} L={} v2(L)={} Q={} (effective q0={})",
                n + 1, cq.p, cq.l_mult, cq.v2_l, cq.q, q0
            );
        }
        let hist_str: Vec<String> = (1..=n)
            .filter(|&s| res.size_hist[s] > 0)
            .map(|s| format!("s{s}:{}", res.size_hist[s]))
            .collect();
        eprintln!(
            "HYBRID n={} (k={}) p={} s0={} max_e={} q0={} shard={}/{} gpu={} verdict={} time={:.2}ms (p1={:.2}ms p2={:.2}ms gpu_ms={:.2}ms) nodes={} l1={} l1_hash={:032x} (cens={} tree={}) hist=[{}] tree_levels={:?}",
            n,
            n + 1,
            p,
            s0,
            max_e,
            q0,
            shard.0,
            shard.1,
            if res.used_gpu { 1 } else { 0 },
            res.verdict,
            res.wall_ms,
            res.phase1_ms,
            res.phase2_ms,
            res.gpu_ms,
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
        "{{\"verdict\":\"{}\",\"wall_ms\":{:.2},\"cover_nodes\":{},\"l1_covers\":{},\"l1_hash\":\"{:032x}\",\"census_covers\":{},\"tree_covers\":{},\"work_items\":{},\"total_work_items\":{},\"phase1_ms\":{:.2},\"phase2_ms\":{:.2},\"gpu_ms\":{:.2},\"gpu\":{},\"survivors\":{}}}",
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
        res.gpu_ms,
        if res.used_gpu { 1 } else { 0 },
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
            let q0 = default_q0(n, p);
            let full_opt = solve_hybrid_full(n, p, 4, n - 1, q0, false, 4, Some(10000), (0, 1), true);
            let full_ref = solve_hybrid_full(n, p, 4, n - 1, q0, false, 1, Some(10000), (0, 1), false);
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
                let sh = solve_hybrid_full(n, p, 4, n - 1, q0, false, 2, Some(10000), (si, 4), true);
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

    #[test]
    fn test_k19_k20_concrete_q_and_k21_defaults() {
        // k = 19 (n = 18): unconditional DyadicDoublingTwoStep (127, 278, 314) + Q0 = 325
        // (gate19 primes 229, 233 stay at 325 without explicit gate-level opt-in)
        assert_eq!(default_q0(18, 127), 127);
        assert_eq!(default_q0(18, 139), 278);
        assert_eq!(default_q0(18, 157), 314);
        assert_eq!(default_q0(18, 211), 325);
        assert_eq!(default_q0(18, 229), 325);
        assert_eq!(default_q0(18, 233), 325);
        // k = 21 (n = 20): DyadicDoublingCerts + DyadicDoublingTwoStep + universalS21 (457)
        assert_eq!(default_q0(20, 29), 232);
        assert_eq!(default_q0(20, 31), 248);
        assert_eq!(default_q0(20, 127), 254);
        assert_eq!(default_q0(20, 137), 274);
        assert_eq!(default_q0(20, 163), 326);
        assert_eq!(default_q0(20, 167), 167);
        assert_eq!(default_q0(20, 211), 457);
        assert_eq!(default_q0(20, 229), 457);
        assert_eq!(default_q0(20, 667), 457);
        // k = 18 (n = 17): pure-dyadic concrete-Q schedule across all 250 primes in [19, 1621]
        assert_eq!(default_q0(17, 17), 1621); // fallback for p < 19
        let mut k18_count = 0usize;
        for p in 19u32..=1621 {
            if is_prime(p) {
                let e = k18_concrete_q_entry(p)
                    .unwrap_or_else(|| panic!("missing k=18 concrete-Q entry for prime p={p}"));
                assert_eq!(e.p, p);
                assert_eq!(e.l_mult, 1u32 << e.v2_l, "k=18 p={p} must be pure dyadic");
                assert_eq!(e.q, e.l_mult * p);
                assert_eq!(default_q0(17, p), e.q, "k=18 default_q0 mismatch p={p}");
                if p >= 337 {
                    assert_eq!(e.l_mult, 1, "k=18 p={p} >= 337 must close at L=1");
                }
                k18_count += 1;
            }
        }
        assert_eq!(k18_count, 250, "expected 250 primes in [19, 1621]");
        // Spot check flagship k=18 floor & transition primes
        assert_eq!(default_q0(17, 19), 608); // L = 32
        assert_eq!(default_q0(17, 79), 158); // L = 2 (min Q = 158)
        assert_eq!(default_q0(17, 127), 508); // L = 4
        assert_eq!(default_q0(17, 173), 173); // L = 1 (first L=1)
        assert_eq!(default_q0(17, 271), 542); // L = 2
        assert_eq!(default_q0(17, 331), 662); // L = 2
        assert_eq!(default_q0(17, 337), 337); // L = 1 (all p >= 337)
        // k = 20 (n = 19): concrete-Q table across all 124 primes in [23, 743]
        let mut count = 0usize;
        for p in 23u32..=743 {
            if is_prime(p) {
                let e = k20_concrete_q_entry(p)
                    .unwrap_or_else(|| panic!("missing k=20 concrete-Q entry for prime p={p}"));
                assert_eq!(e.p, p);
                assert_eq!(e.q, e.l_mult * p);
                assert!(e.v2_l <= 3, "p={p} has v2(L)={} > 3", e.v2_l);
                if e.l_mult == (1u32 << e.v2_l) {
                    let want = match k20_std_dyadic_doubling_q0(p) {
                        Some(dd) => e.q.min(dd),
                        None => e.q,
                    };
                    assert_eq!(default_q0(19, p), want, "pure dyadic p={p}");
                } else {
                    // Five 3|L primes use exact verified pure-dyadic 2^e * p thresholds matching lr_tree_pure
                    let want = match p {
                        23 => 736,
                        29 => 464,
                        31 => 248,
                        41 => 656,
                        43 => 688,
                        _ => 1901,
                    };
                    assert_eq!(default_q0(19, p), want, "non-dyadic p={p}");
                }
                count += 1;
            }
        }
        assert_eq!(count, 124, "expected 124 primes in [23, 743]");
        // Spot check flagship k=20 floor primes
        assert_eq!(default_q0(19, 127), 254); // L = 2, v2 = 1
        assert_eq!(default_q0(19, 131), 262); // DyadicDoublingCerts.closeS20_262
        assert_eq!(default_q0(19, 151), 302); // DyadicDoublingCerts.closeS20_302
        assert_eq!(default_q0(19, 211), 422); // L = 2, v2 = 1
        assert_eq!(default_q0(19, 257), 257); // L = 1, v2 = 0
        assert_eq!(default_q0(19, 331), 662); // L = 2, v2 = 1
        assert_eq!(default_q0(19, 337), 337); // L = 1, v2 = 0
    }

    #[test]
    fn test_k12_to_k17_concrete_q_schedules() {
        // Prime k = 13 (n = 12) & k = 17 (n = 16): exact K^2 thresholds from ConcreteQCertsK17
        assert_eq!(default_q0(12, 17), 144);
        assert_eq!(default_q0(12, 149), 144);
        assert_eq!(default_q0(16, 19), 256);
        assert_eq!(default_q0(16, 257), 256);

        // Composite k = 12, 14, 15, 16: verify every single prime in each range is pure dyadic & strictly below old Q0
        let specs: &[(usize, u32, u32, u32, u32, usize, fn(u32) -> Option<ConcreteQEntry>)] = &[
            (11, 13, 503, 505, 167, 91, k12_concrete_q_entry),
            (13, 17, 769, 771, 307, 130, k14_concrete_q_entry),
            (14, 17, 887, 901, 239, 148, k15_concrete_q_entry),
            (15, 17, 877, 881, 239, 145, k16_concrete_q_entry),
        ];
        for &(n, lo, hi, old_q0, l1_from, want_cnt, lookup) in specs {
            assert_eq!(default_q0(n, lo - 2), old_q0, "fallback mismatch n={n}");
            let mut cnt = 0usize;
            for p in lo..=hi {
                if is_prime(p) {
                    let e = lookup(p).unwrap_or_else(|| panic!("missing n={n} entry p={p}"));
                    assert_eq!(e.p, p);
                    assert_eq!(e.l_mult, 1u32 << e.v2_l, "n={n} p={p} must be pure dyadic");
                    assert_eq!(e.q, e.l_mult * p);
                    assert!(e.q < old_q0, "n={n} p={p} Q={} >= old_q0={old_q0}", e.q);
                    assert_eq!(default_q0(n, p), e.q, "n={n} default_q0 mismatch p={p}");
                    if p >= l1_from {
                        assert_eq!(e.l_mult, 1, "n={n} p={p} >= {l1_from} must close at L=1");
                    }
                    cnt += 1;
                }
            }
            assert_eq!(cnt, want_cnt, "prime count mismatch n={n}");
        }

        // Spot check flagship k = 12, 14, 15, 16 concrete-Q entries
        assert_eq!(default_q0(11, 13), 208);  // k=12: 16*13
        assert_eq!(default_q0(11, 61), 122);  // k=12: 2*61 (min pure-dyadic Q)
        assert_eq!(default_q0(11, 137), 137); // k=12: lowest L=1 prime
        assert_eq!(default_q0(11, 163), 326); // k=12: 2*163
        assert_eq!(default_q0(11, 167), 167); // k=12: consecutive L=1 block
        assert_eq!(default_q0(13, 163), 163); // k=14: global Q_min & lowest L=1 prime
        assert_eq!(default_q0(13, 293), 586); // k=14: 2*293
        assert_eq!(default_q0(13, 307), 307); // k=14: consecutive L=1 block
        assert_eq!(default_q0(14, 113), 113); // k=15: global Q_min & lowest L=1 prime
        assert_eq!(default_q0(14, 233), 466); // k=15: 2*233
        assert_eq!(default_q0(14, 239), 239); // k=15: consecutive L=1 block
        assert_eq!(default_q0(15, 59), 118);  // k=16: global Q_min = 2*59
        assert_eq!(default_q0(15, 151), 151); // k=16: lowest L=1 prime
        assert_eq!(default_q0(15, 239), 239); // k=16: consecutive L=1 block

        // Exact l1_hash & verdict parity between concrete-Q and old asymptotic Q0 on k=12 p=137
        let r_cq = solve_hybrid_full(11, 137, 4, 10, default_q0(11, 137), false, 2, Some(10000), (0, 1), true);
        let r_old = solve_hybrid_full(11, 137, 4, 10, 505, false, 2, Some(10000), (0, 1), true);
        assert_eq!(r_cq.verdict, r_old.verdict);
        assert_eq!(r_cq.l1_covers, r_old.l1_covers);
        assert_eq!(r_cq.l1_hash, r_old.l1_hash);
    }

    #[cfg(any(target_os = "macos", feature = "cuda"))]
    #[test]
    fn test_hybrid_logc_hankel_tables_nw4_and_nw8() {
        for &(n, p) in &[(11usize, 47u32), (18, 127), (18, 211), (19, 257)] {
            let tbl = PrimeTables::<u128>::new(n, p);
            let tasks = build_cover_tasks(&tbl, n);
            let lt = gpu_b5::build_logc_tables(&tbl, &tasks).expect("NW=4 LogCDFS table build");
            assert_eq!(lt.nw, 4);
            assert!(lt.hankel_win.len() * 4 <= 2048, "NW=4 window table <= 2 KB");
        }
        for &(n, p) in &[(11usize, 263u32), (18, 313), (19, 331), (20, 509)] {
            let tbl = PrimeTables::<Mask256>::new(n, p);
            let tasks = build_cover_tasks(&tbl, n);
            let lt = gpu_b5::build_logc_tables(&tbl, &tasks).expect("NW=8 LogCDFS table build");
            assert_eq!(lt.nw, 8);
            assert!(lt.hankel_win.len() * 4 <= 4096, "NW=8 window table <= 4 KB");
        }
    }

    #[cfg(any(target_os = "macos", feature = "cuda"))]
    #[test]
    fn test_gpu_cpu_exact_parity_nw4_and_nw8() {
        // Exact bit-for-bit l1_covers, l1_hash, census_covers, tree_covers & verdict parity
        // across NW=4 full closures, SURVIVOR cases, 4-way sharding, and NW=8 (p=263 > 257).
        for &(n, p, max_e, strict) in &[
            (11usize, 47u32, 4u32, true),
            (11, 101, 4, true),
            (11, 131, 4, true),
            (11, 163, 4, true),
            (12, 97, 4, true),
            (13, 151, 4, true),
            (14, 29, 2, true),
            (14, 151, 2, true),
            (11, 263, 4, false), // exercises NW = 8 kernel!
        ] {
            let q0 = if strict { u32::MAX } else { default_q0(n, p) };
            let cpu = solve_hybrid_full_opts(
                n, p, max_e, n - 1, q0, strict, 4, Some(15000), (0, 1), true, false, false,
            );
            let gpu = solve_hybrid_full_opts(
                n, p, max_e, n - 1, q0, strict, 4, Some(15000), (0, 1), true, true, false,
            );
            assert!(gpu.used_gpu, "expected GPU execution for n={n} p={p}");
            assert_eq!(gpu.verdict, cpu.verdict, "verdict mismatch n={n} p={p}");
            if cpu.verdict != "SURVIVOR" {
                assert_eq!(gpu.l1_covers, cpu.l1_covers, "l1_covers mismatch n={n} p={p}");
                assert_eq!(gpu.l1_hash, cpu.l1_hash, "l1_hash mismatch n={n} p={p}");
                assert_eq!(gpu.census_covers, cpu.census_covers, "census mismatch n={n} p={p}");
                assert_eq!(gpu.tree_covers, cpu.tree_covers, "tree mismatch n={n} p={p}");
                assert_eq!(gpu.size_hist, cpu.size_hist, "size_hist mismatch n={n} p={p}");
            }
        }
        // Also verify 4-way deterministic shard parity between CPU and GPU on k=12 p=163
        let full_cpu = solve_hybrid_full_opts(
            11, 163, 4, 10, u32::MAX, true, 4, Some(15000), (0, 1), true, false, false,
        );
        let mut sum_l1 = 0u64;
        let mut sum_hash = 0u128;
        for si in 0..4 {
            let sh = solve_hybrid_full_opts(
                11, 163, 4, 10, u32::MAX, true, 4, Some(15000), (si, 4), true, true, false,
            );
            assert!(sh.used_gpu);
            sum_l1 += sh.l1_covers;
            sum_hash = sum_hash.wrapping_add(sh.l1_hash);
        }
        assert_eq!(sum_l1, full_cpu.l1_covers);
        assert_eq!(sum_hash, full_cpu.l1_hash);
    }

    #[test]
    fn test_u19_base_orbit_and_census_closure() {
        // 1. Threshold separation: u19Base is valid ONLY at n == 19 with
        //    m >= 651 (universalU20) || certified DyadicDoublingCerts/TwoStep u19Base chain.
        assert!(u19_modulus_ok(19, 651)); // universalU20
        assert!(u19_modulus_ok(19, 743));
        assert!(u19_modulus_ok(19, 2081));
        assert!(u19_modulus_ok(19, 2768));
        assert!(u19_modulus_ok(19, 254)); // closeU20_254 (2*127)
        assert!(u19_modulus_ok(19, 508)); // closeU20_508 (4*127)
        assert!(u19_modulus_ok(19, 173)); // closeU20_173
        assert!(u19_modulus_ok(19, 346)); // closeU20_346 (2*173)
        assert!(u19_modulus_ok(19, 529)); // closeU20_529
        assert!(u19_modulus_ok(19, 1384)); // closeU20_1384 (8*173)
        assert!(!u19_modulus_ok(19, 127)); // NEGATIVE CONTROL: odd 127 NOT certified for u19Base!
        assert!(!u19_modulus_ok(19, 137)); // NEGATIVE CONTROL: 137 certified for std ONLY, NOT u19Base!
        assert!(!u19_modulus_ok(19, 394)); // NEGATIVE CONTROL: 2*197 < 651 NOT certified for u19Base!
        assert!(!u19_modulus_ok(19, 650)); // NEGATIVE CONTROL: 650 < 651 universalU20 boundary!
        assert!(!u19_modulus_ok(18, 651));
        assert!(!u19_modulus_ok(20, 651));
        assert!(!u19_modulus_ok(18, 2081));
        assert!(!u19_modulus_ok(20, 2081));

        // 2. Direct orbit recognition mod Q (including concrete Q = 743 and dyadic lifts).
        let std19: Vec<u32> = (1..=19).collect();
        let mut perturbed = U19_BASE.to_vec();
        perturbed[18] = 35; // 36 -> 35
        assert!(is_u19_tight_orbit_mod_q(&U19_BASE, 743, 0));
        let scaled743: Vec<u32> = U19_BASE
            .iter()
            .map(|&x| fold_mod(29 * (x as u64), 743))
            .collect();
        assert!(is_u19_tight_orbit_mod_q(&scaled743, 743, 0));
        assert!(!is_u19_tight_orbit_mod_q(&std19, 743, 0));
        assert!(!is_u19_tight_orbit_mod_q(&perturbed, 743, 0));

        // 3. All 10 minimal u19Base covers in [83, 251]:
        //    173, 197, 199, 211, 223, 229, 233, 239, 241, 251.
        let minimal_u19_primes: [u32; 10] = [173, 197, 199, 211, 223, 229, 233, 239, 241, 251];
        for &p in &minimal_u19_primes {
            let tbl = PrimeTables::<u128>::new(19, p);
            assert!(
                tbl.is_u19_tight_mod_p(&U19_BASE),
                "p={p}: expected u19Base recognized mod p"
            );
            assert!(
                !tbl.is_tight_mod_p(&U19_BASE),
                "p={p}: u19Base must NOT be recognized as std mod p"
            );
            assert!(
                !tbl.is_u19_tight_mod_p(&std19),
                "p={p}: std tuple must be rejected as u19Base"
            );
            assert!(
                !tbl.is_u19_tight_mod_p(&perturbed),
                "p={p}: perturbed 36->35 must be rejected as u19Base"
            );

            // At max_e = 6 (m = 64*p >= 11072 >= 2081), close_census_cover must return TightOnly!
            let cfg_ok = LiftCfg {
                n: 19,
                p,
                max_e: 6,
                q0: default_q0(19, p),
                strict_parity: false,
            };
            let mut clauses_e1 = Vec::with_capacity(tbl.h);
            let mut clauses_stack = vec![Vec::with_capacity(512); 7];
            let mut pos_arr = [0u32; 640];
            let mut neg_arr = [0u32; 640];
            let mut saw_tight = false;
            let mut example_survivor = None;
            let timed_out = AtomicBool::new(false);
            let out = close_census_cover(
                &tbl,
                &cfg_ok,
                &U19_BASE,
                &mut clauses_e1,
                &mut clauses_stack,
                &mut pos_arr,
                &mut neg_arr,
                &mut saw_tight,
                &mut example_survivor,
                None,
                &timed_out,
            );
            assert_eq!(
                out,
                LiftOutcome::TightOnly,
                "p={p}: expected TightOnly for u19Base at max_e=6, got {out:?} (surv={example_survivor:?})"
            );
            assert!(saw_tight, "p={p}: expected saw_tight == true");
            assert!(example_survivor.is_none(), "p={p}: expected no survivor");

            // Negative control: for uncertified primes p in [197..=251], at max_e = 1,
            // m = 2*p <= 502 < 651 (and not in DyadicDoublingCerts/TwoStep u19Base table),
            // even though 2*p >= default_q0(19, p) (std threshold!).
            // u19Base MUST NOT be closed prematurely!
            // (p = 173 IS certified via closeU20_173 at 173 / 346.)
            if p >= 197 {
                assert!(2 * p < 651 && !u19_modulus_ok(19, 2 * p));
                assert!(2 * p >= default_q0(19, p));
                let cfg_low = LiftCfg {
                    n: 19,
                    p,
                    max_e: 1,
                    q0: default_q0(19, p),
                    strict_parity: false,
                };
                let mut saw_tight_low = false;
                let mut surv_low = None;
                let out_low = close_census_cover(
                    &tbl,
                    &cfg_low,
                    &U19_BASE,
                    &mut clauses_e1,
                    &mut clauses_stack,
                    &mut pos_arr,
                    &mut neg_arr,
                    &mut saw_tight_low,
                    &mut surv_low,
                    None,
                    &timed_out,
                );
                assert_eq!(
                    out_low,
                    LiftOutcome::NonTightSurvivor,
                    "p={p}: u19Base must NOT close prematurely at m={} < 651",
                    2 * p
                );
                assert!(!saw_tight_low, "p={p}: saw_tight must remain false when m < 651");
                assert!(surv_low.is_some(), "p={p}: expected survivor witness at m < 651");
            }
        }

        // 4. Tree-half check on p = 173 (certified at 173/346 via closeU20_173) and p = 197
        //    (certified at 788 = 4*197 >= 651 via universalU20, rejected at max_e = 1, 2*197 = 394 < 651).
        let ws = WShiftTable::new(19);
        let root_u19 = NodeKey::from_slice(&U19_BASE);
        let cfg_tree_173_ok = LiftCfg {
            n: 19,
            p: 173,
            max_e: 3,
            q0: default_q0(19, 173),
            strict_parity: false,
        };
        let mut lvl_173 = Vec::new();
        let (out_173, surv_173) = run_tree_half(
            &cfg_tree_173_ok,
            &ws,
            vec![root_u19],
            2,
            None,
            &AtomicBool::new(false),
            &AtomicBool::new(false),
            &mut lvl_173,
        );
        assert_eq!(out_173, LiftOutcome::TightOnly);
        assert!(surv_173.is_none());

        let cfg_tree_ok = LiftCfg {
            n: 19,
            p: 197,
            max_e: 2,
            q0: default_q0(19, 197),
            strict_parity: false,
        };
        let mut lvl_ok = Vec::new();
        let (out_t_ok, surv_t_ok) = run_tree_half(
            &cfg_tree_ok,
            &ws,
            vec![root_u19],
            2,
            None,
            &AtomicBool::new(false),
            &AtomicBool::new(false),
            &mut lvl_ok,
        );
        assert_eq!(out_t_ok, LiftOutcome::TightOnly);
        assert!(surv_t_ok.is_none());

        let cfg_tree_low = LiftCfg {
            n: 19,
            p: 197,
            max_e: 1,
            q0: default_q0(19, 197),
            strict_parity: false,
        };
        let mut lvl_low = Vec::new();
        let (out_t_low, surv_t_low) = run_tree_half(
            &cfg_tree_low,
            &ws,
            vec![root_u19],
            2,
            None,
            &AtomicBool::new(false),
            &AtomicBool::new(false),
            &mut lvl_low,
        );
        assert_eq!(out_t_low, LiftOutcome::NonTightSurvivor);
        assert!(surv_t_low.is_some());
    }

    #[test]
    fn test_k18_to_k21_tight_orbit_and_q0_parity() {
        // k = 18 (n = 17): ConcreteQCertsK18 schedule + std17 orbit closure, no u19Base.
        assert_eq!(default_q0(17, 17), 1621);
        assert_eq!(default_q0(17, 19), 608);
        assert_eq!(default_q0(17, 79), 158);
        assert_eq!(default_q0(17, 173), 173);
        assert_eq!(default_q0(17, 331), 662);
        assert_eq!(default_q0(17, 337), 337);
        assert_eq!(default_q0(17, 509), 509);
        assert!(!u19_modulus_ok(17, 2081));
        assert!(!u19_modulus_ok(17, 743));

        let std17: Vec<u32> = (1..=17).collect();
        let scaled17: Vec<u32> = std17
            .iter()
            .map(|&x| fold_mod(19 * (x as u64), 662))
            .collect();
        assert!(is_tight_orbit_mod_q(&std17, 173, 0));
        assert!(is_tight_orbit_mod_q(&scaled17, 662, 1));
        let mut bad17 = std17.clone();
        bad17[16] = 18;
        assert!(!is_tight_orbit_mod_q(&bad17, 173, 0));

        let tbl17 = PrimeTables::<u128>::new(17, 173);
        assert!(tbl17.is_tight_mod_p(&std17));
        assert!(!tbl17.is_u19_tight_mod_p(&std17));
        {
            let cfg17 = LiftCfg {
                n: 17,
                p: 173,
                max_e: 0,
                q0: default_q0(17, 173),
                strict_parity: false,
            };
            let mut cl_e1 = Vec::new();
            let mut cl_stk = vec![Vec::new(); 1];
            let mut pa = [0u32; 640];
            let mut na = [0u32; 640];
            let mut saw_t = false;
            let mut ex = None;
            let to = AtomicBool::new(false);
            let out = close_census_cover(
                &tbl17, &cfg17, &std17, &mut cl_e1, &mut cl_stk, &mut pa, &mut na,
                &mut saw_t, &mut ex, None, &to,
            );
            assert_eq!(out, LiftOutcome::TightOnly);
            assert!(saw_t && ex.is_none());
        }

        // k = 19 (n = 18, prime k = 19): unconditional DyadicDoublingTwoStep (127, 278, 314) + Q0 = 325.
        assert_eq!(default_q0(18, 127), 127);
        assert_eq!(default_q0(18, 139), 278);
        assert_eq!(default_q0(18, 157), 314);
        for &p in &[37u32, 173, 229, 233, 331, 337] {
            assert_eq!(default_q0(18, p), 325);
        }
        assert!(!u19_modulus_ok(18, 2081));
        assert!(!u19_modulus_ok(18, 743));

        let std18: Vec<u32> = (1..=18).collect();
        let scaled18: Vec<u32> = std18
            .iter()
            .map(|&x| fold_mod(23 * (x as u64), 346))
            .collect();
        assert!(is_tight_orbit_mod_q(&std18, 331, 0));
        assert!(is_tight_orbit_mod_q(&scaled18, 346, 1));
        let mut bad18 = std18.clone();
        bad18[17] = 19;
        assert!(!is_tight_orbit_mod_q(&bad18, 331, 0));

        let tbl18 = PrimeTables::<u128>::new(18, 173);
        assert!(tbl18.is_tight_mod_p(&std18));
        assert!(!tbl18.is_u19_tight_mod_p(&std18));
        {
            let cfg18 = LiftCfg {
                n: 18,
                p: 173,
                max_e: 4,
                q0: default_q0(18, 173), // 325 <= 2*173 = 346
                strict_parity: false,
            };
            let mut cl_e1 = Vec::with_capacity(tbl18.h);
            let mut cl_stk = vec![Vec::with_capacity(512); 5];
            let mut pa = [0u32; 640];
            let mut na = [0u32; 640];
            let mut saw_t = false;
            let mut ex = None;
            let to = AtomicBool::new(false);
            let out = close_census_cover(
                &tbl18, &cfg18, &std18, &mut cl_e1, &mut cl_stk, &mut pa, &mut na,
                &mut saw_t, &mut ex, None, &to,
            );
            assert_eq!(out, LiftOutcome::TightOnly);
            assert!(saw_t && ex.is_none());
        }

        // k = 20 (n = 19): std19 closes at default_q0(19, 173) = 346 (e = 1),
        // while u19Base is gated separately at m >= 2081 || m == 743.
        let std19: Vec<u32> = (1..=19).collect();
        let tbl19 = PrimeTables::<u128>::new(19, 173);
        assert!(tbl19.is_tight_mod_p(&std19));
        assert!(!tbl19.is_u19_tight_mod_p(&std19));
        {
            let cfg19 = LiftCfg {
                n: 19,
                p: 173,
                max_e: 4,
                q0: default_q0(19, 173), // 346 == 2*173
                strict_parity: false,
            };
            let mut cl_e1 = Vec::with_capacity(tbl19.h);
            let mut cl_stk = vec![Vec::with_capacity(512); 5];
            let mut pa = [0u32; 640];
            let mut na = [0u32; 640];
            let mut saw_t = false;
            let mut ex = None;
            let to = AtomicBool::new(false);
            let out = close_census_cover(
                &tbl19, &cfg19, &std19, &mut cl_e1, &mut cl_stk, &mut pa, &mut na,
                &mut saw_t, &mut ex, None, &to,
            );
            assert_eq!(out, LiftOutcome::TightOnly);
            assert!(saw_t && ex.is_none());
        }

        // k = 21 (n = 20): DyadicDoublingCerts/TwoStep floor primes + universalS21 (457), no u19Base.
        for &p in &[43u32, 229, 257, 337, 509, 667] {
            assert_eq!(default_q0(20, p), 457);
        }
        assert_eq!(default_q0(20, 29), 232);
        assert_eq!(default_q0(20, 31), 248);
        assert_eq!(default_q0(20, 127), 254);
        assert_eq!(default_q0(20, 137), 274);
        assert_eq!(default_q0(20, 163), 326);
        assert_eq!(default_q0(20, 167), 167);
        assert_eq!(default_q0(20, 173), 346);
        assert!(!u19_modulus_ok(20, 2081));
        assert!(!u19_modulus_ok(20, 743));

        let std20: Vec<u32> = (1..=20).collect();
        let scaled20: Vec<u32> = std20
            .iter()
            .map(|&x| fold_mod(31 * (x as u64), 2768))
            .collect();
        assert!(is_tight_orbit_mod_q(&std20, 2768, 4));
        assert!(is_tight_orbit_mod_q(&scaled20, 2768, 4));
        let mut bad20 = std20.clone();
        bad20[19] = 21;
        assert!(!is_tight_orbit_mod_q(&bad20, 2768, 4));

        let tbl20 = PrimeTables::<u128>::new(20, 173);
        assert!(tbl20.is_tight_mod_p(&std20));
        assert!(!tbl20.is_u19_tight_mod_p(&std20));
    }

    /// Independent exhaustive brute-force enumerator of canonical `(Z/MZ)^*`-orbit
    /// inclusion-minimal unit level-1 covers of size `<= n` modulo odd squarefree `M`.
    /// Zero O3/O4/O5, zero wgain, zero MRV — pure combinatorial ground truth.
    fn brute_force_unit_covers(n: usize, m: u32) -> (u64, u128, [u64; MAX_N + 1]) {
        let h = ((m - 1) / 2) as usize;
        assert!(h <= 128);
        let all_times: u128 = if h == 128 { u128::MAX } else { (1u128 << h) - 1 };
        let units: Vec<u32> = (1..=h as u32).filter(|&x| gcd(x, m) == 1).collect();
        let mut cov_of: Vec<u128> = vec![0; h + 1];
        for &x in &units {
            let mut mask = 0u128;
            for ti in 0..h {
                if covers_time(n as u32, (ti + 1) as u32, m, x) {
                    mask |= 1u128 << ti;
                }
            }
            cov_of[x as usize] = mask;
        }

        // Recursive subset enumeration with `1` fixed (every unit cover has an orbit copy with 1)
        let mut seen_orbits: HashSet<Vec<u32>> = HashSet::new();
        let mut cur: Vec<u32> = vec![1];

        fn rec(
            n: usize,
            m: u32,
            all_times: u128,
            units: &[u32],
            cov_of: &[u128],
            start_idx: usize,
            cur: &mut Vec<u32>,
            cov: u128,
            seen_orbits: &mut HashSet<Vec<u32>>,
        ) {
            if cov == all_times {
                // Check inclusion-minimality: removing any element must uncover some time
                let mut minimal = true;
                for drop_i in 0..cur.len() {
                    let mut sub = 0u128;
                    for (j, &x) in cur.iter().enumerate() {
                        if j != drop_i {
                            sub |= cov_of[x as usize];
                        }
                    }
                    if sub == all_times {
                        minimal = false;
                        break;
                    }
                }
                if minimal {
                    // Canonical lex-min `(Z/MZ)^*`-orbit representative
                    let mut best: Vec<u32> = vec![u32::MAX; cur.len()];
                    for &x in cur.iter() {
                        let inv = mod_inv(x, m).unwrap() as u64;
                        let mut scaled: Vec<u32> = cur
                            .iter()
                            .map(|&y| fold_mod(inv * (y as u64), m as u64))
                            .collect();
                        scaled.sort_unstable();
                        if scaled < best {
                            best = scaled;
                        }
                    }
                    seen_orbits.insert(best);
                }
                return;
            }
            if cur.len() == n {
                return;
            }
            for idx in start_idx..units.len() {
                let x = units[idx];
                let new_cov = cov | cov_of[x as usize];
                if new_cov == cov {
                    continue; // cannot be inclusion-minimal if adding x covers nothing new
                }
                cur.push(x);
                rec(n, m, all_times, units, cov_of, idx + 1, cur, new_cov, seen_orbits);
                cur.pop();
            }
        }

        // units[0] == 1, so start from index 1
        rec(n, m, all_times, &units, &cov_of, 1, &mut cur, cov_of[1], &mut seen_orbits);

        let mut total_hash = 0u128;
        let mut hist = [0u64; MAX_N + 1];
        for rep in &seen_orbits {
            hist[rep.len()] += 1;
            total_hash = total_hash.wrapping_add(l1_tuple_hash128(m, rep));
        }
        (seen_orbits.len() as u64, total_hash, hist)
    }

    #[test]
    fn test_units_only_semiprime_brute_force_parity() {
        // Test bit-exact parity against independent exhaustive brute-force enumerator
        // on small semiprimes: (n=4, M=35=5*7), (n=5, M=77=7*11), (n=6, M=143=11*13).
        for &(n, m) in &[(4usize, 35u32), (5, 77), (6, 143)] {
            let (bf_cnt, bf_hash, bf_hist) = brute_force_unit_covers(n, m);

            let res_wgain = solve_hybrid_full_opts(
                n, m, 5, n - 1, default_q0(n, m), false, 2, None, (0, 1), true, false, true,
            );
            let res_nowgain = solve_hybrid_full_opts(
                n, m, 5, n - 1, default_q0(n, m), false, 2, None, (0, 1), false, false, true,
            );

            assert_eq!(
                res_wgain.l1_covers, bf_cnt,
                "l1_covers mismatch vs brute force for n={n} M={m}"
            );
            assert_eq!(
                res_wgain.l1_hash, bf_hash,
                "l1_hash mismatch vs brute force for n={n} M={m}"
            );
            assert_eq!(
                res_wgain.size_hist, bf_hist,
                "size_hist mismatch vs brute force for n={n} M={m}"
            );
            assert_eq!(res_nowgain.l1_covers, bf_cnt);
            assert_eq!(res_nowgain.l1_hash, bf_hash);
            assert_eq!(res_wgain.verdict, res_nowgain.verdict);

            // Shard invariance across 4 shards
            let mut sh_covers = 0u64;
            let mut sh_hash = 0u128;
            for si in 0..4 {
                let r = solve_hybrid_full_opts(
                    n, m, 5, n - 1, default_q0(n, m), false, 2, None, (si, 4), true, false, true,
                );
                sh_covers += r.l1_covers;
                sh_hash = sh_hash.wrapping_add(r.l1_hash);
            }
            assert_eq!(sh_covers, bf_cnt, "shard l1_covers mismatch for n={n} M={m}");
            assert_eq!(sh_hash, bf_hash, "shard l1_hash mismatch for n={n} M={m}");
        }
    }

    #[test]
    fn test_units_only_mask512_mask640_smoke() {
        // Verify Mask512 (M=667=23*29, h=333) and Mask640 (M=1081=23*47, h=540) construct & run cleanly
        let tbl512 = PrimeTables::<Mask512>::new_with_mode(17, 667, true);
        assert_eq!(tbl512.h, 333);
        assert_eq!(tbl512.unit_mask.count_ones(), (22 * 28 / 2) as u32);
        assert!(!tbl512.unit_mask.get_bit(22)); // x=23 is non-unit
        assert!(!tbl512.unit_mask.get_bit(28)); // x=29 is non-unit
        assert!(tbl512.cov[22].is_zero());

        let tbl640 = PrimeTables::<Mask640>::new_with_mode(20, 1081, true);
        assert_eq!(tbl640.h, 540);
        assert_eq!(tbl640.unit_mask.count_ones(), (22 * 46 / 2) as u32);
        assert!(!tbl640.unit_mask.get_bit(22)); // x=23 is non-unit
        assert!(!tbl640.unit_mask.get_bit(46)); // x=47 is non-unit
        assert!(tbl640.cov[46].is_zero());

        // Verify tight-orbit closure (std19 + u19Base for k=20 M=713=23*31; std20 for k=21 M=667=23*29)
        let tbl_k20 = PrimeTables::<Mask512>::new_with_mode(19, 713, true);
        let cfg_k20 = LiftCfg { n: 19, p: 713, max_e: 4, q0: default_q0(19, 713), strict_parity: false };
        assert_eq!(cfg_k20.q0, 651);
        let std19: Vec<u32> = (1..=19).collect();
        assert!(tbl_k20.is_tight_mod_p(&std19));
        assert!(tbl_k20.is_u19_tight_mod_p(&U19_BASE));
        let mut cl_e1 = Vec::with_capacity(tbl_k20.h);
        let mut cl_stk = vec![Vec::with_capacity(512); 5];
        let mut pa = [0u32; 640];
        let mut na = [0u32; 640];
        let to = AtomicBool::new(false);
        for tup in [&std19[..], &U19_BASE[..]] {
            let mut saw_t = false;
            let mut ex = None;
            let out = close_census_cover(
                &tbl_k20, &cfg_k20, tup, &mut cl_e1, &mut cl_stk, &mut pa, &mut na,
                &mut saw_t, &mut ex, None, &to,
            );
            assert_eq!(out, LiftOutcome::TightOnly);
            assert!(saw_t && ex.is_none());
        }

        let tbl_k21 = PrimeTables::<Mask512>::new_with_mode(20, 667, true);
        let cfg_k21 = LiftCfg { n: 20, p: 667, max_e: 4, q0: default_q0(20, 667), strict_parity: false };
        assert_eq!(cfg_k21.q0, 457);
        let std20: Vec<u32> = (1..=20).collect();
        assert!(tbl_k21.is_tight_mod_p(&std20));
        let mut saw_t = false;
        let mut ex = None;
        let out = close_census_cover(
            &tbl_k21, &cfg_k21, &std20, &mut cl_e1, &mut cl_stk, &mut pa, &mut na,
            &mut saw_t, &mut ex, None, &to,
        );
        assert_eq!(out, LiftOutcome::TightOnly);
        assert!(saw_t && ex.is_none());
    }

    #[test]
    fn test_dyadic_doubling_thresholds_and_u19_negative_control() {
        // 1. Verify family-keyed DyadicDoublingCerts + DyadicDoublingTwoStep tables.
        assert_eq!(k19_std_dyadic_doubling_q0(127), Some(127));
        assert_eq!(k19_std_dyadic_doubling_q0(139), Some(278));
        assert_eq!(k19_std_dyadic_doubling_q0(157), Some(314));
        assert_eq!(k19_std_dyadic_doubling_q0(229), None); // gate19 guarded, NOT unconditional
        assert_eq!(k20_std_dyadic_doubling_q0(127), Some(254));
        assert_eq!(k20_std_dyadic_doubling_q0(137), Some(137));
        assert_eq!(k20_std_dyadic_doubling_q0(173), Some(173));
        assert_eq!(k20_std_dyadic_doubling_q0(529), Some(529));
        assert_eq!(k20_u19_dyadic_doubling_q0(127), Some(254));
        assert_eq!(k20_u19_dyadic_doubling_q0(137), Some(274));
        assert_eq!(k20_u19_dyadic_doubling_q0(173), Some(173));
        assert_eq!(k20_u19_dyadic_doubling_q0(529), Some(529));
        assert_eq!(k21_std_dyadic_doubling_q0(29), Some(232));
        assert_eq!(k21_std_dyadic_doubling_q0(31), Some(248));
        assert_eq!(k21_std_dyadic_doubling_q0(127), Some(254));
        assert_eq!(k21_std_dyadic_doubling_q0(137), Some(274));
        assert_eq!(k21_std_dyadic_doubling_q0(163), Some(326));
        assert_eq!(k21_std_dyadic_doubling_q0(167), Some(167));

        // 2. Strict family separation negative controls:
        //    - k = 20 u19Base at p = 137 MUST NOT close at Q = 137 (e = 0), even though
        //      k = 20 std DOES close at Q = 137 (closeS20_137); u19Base closes at Q = 274 (e = 1).
        //    - k = 20 u19Base at p = 127 MUST NOT close at Q = 127 (e = 0), and DOES close at
        //      Q = 254 (closeU20_254).
        assert!(!u19_modulus_ok(19, 127));
        assert!(u19_modulus_ok(19, 254));
        assert!(u19_modulus_ok(19, 508));
        assert!(!u19_modulus_ok(19, 137));
        assert!(u19_modulus_ok(19, 274));
        assert!(u19_modulus_ok(19, 173));
        assert!(u19_modulus_ok(19, 529));
        assert!(!u19_modulus_ok(19, 650));
        assert!(u19_modulus_ok(19, 651));

        let tbl137 = PrimeTables::<u128>::new(19, 137);
        assert!(tbl137.is_u19_tight_mod_p(&U19_BASE));
        let std19: Vec<u32> = (1..=19).collect();
        assert!(tbl137.is_tight_mod_p(&std19));

        let mut cl_e1 = Vec::with_capacity(tbl137.h);
        let mut cl_stk = vec![Vec::with_capacity(512); 5];
        let mut pa = [0u32; 640];
        let mut na = [0u32; 640];
        let to = AtomicBool::new(false);

        // u19Base at p = 137, max_e = 0 (Q = 137): MUST NOT close (even though std q0 == 137)!
        let cfg137_e0 = LiftCfg {
            n: 19,
            p: 137,
            max_e: 0,
            q0: default_q0(19, 137), // 137 (std threshold!)
            strict_parity: false,
        };
        assert_eq!(cfg137_e0.q0, 137);
        let (mut saw_t, mut ex) = (false, None);
        let out_u19_137 = close_census_cover(
            &tbl137, &cfg137_e0, &U19_BASE, &mut cl_e1, &mut cl_stk, &mut pa, &mut na,
            &mut saw_t, &mut ex, None, &to,
        );
        assert_eq!(
            out_u19_137,
            LiftOutcome::NonTightSurvivor,
            "u19Base at p=137, Q=137 MUST NOT close"
        );
        assert!(!saw_t && ex.is_some());

        // Meanwhile k = 20 std at p = 137, max_e = 0 (Q = 137) DOES close via closeS20_137!
        let (mut saw_std137, mut ex_std137) = (false, None);
        let out_std_137 = close_census_cover(
            &tbl137, &cfg137_e0, &std19, &mut cl_e1, &mut cl_stk, &mut pa, &mut na,
            &mut saw_std137, &mut ex_std137, None, &to,
        );
        assert_eq!(out_std_137, LiftOutcome::TightOnly);
        assert!(saw_std137 && ex_std137.is_none());

        // u19Base at p = 127 closes at Q = 254 (closeU20_254, max_e = 4 -> 2032 < old 2081).
        let tbl127 = PrimeTables::<u128>::new(19, 127);
        let cfg_e4 = LiftCfg {
            n: 19,
            p: 127,
            max_e: 4,
            q0: default_q0(19, 127),
            strict_parity: false,
        };
        let (mut saw_t2, mut ex2) = (false, None);
        let out_u19_254 = close_census_cover(
            &tbl127, &cfg_e4, &U19_BASE, &mut cl_e1, &mut cl_stk, &mut pa, &mut na,
            &mut saw_t2, &mut ex2, None, &to,
        );
        assert_eq!(out_u19_254, LiftOutcome::TightOnly, "u19Base at p=127 (Q=254) MUST close");
        assert!(saw_t2 && ex2.is_none());

        let ws19 = WShiftTable::new(19);
        let root_u19 = NodeKey::from_slice(&U19_BASE);
        let mut lvl2 = Vec::new();
        let (out_tree_254, surv_tree_254) = run_tree_half(
            &cfg_e4,
            &ws19,
            vec![root_u19],
            2,
            None,
            &AtomicBool::new(false),
            &AtomicBool::new(false),
            &mut lvl2,
        );
        assert_eq!(out_tree_254, LiftOutcome::TightOnly);
        assert!(surv_tree_254.is_none());

        // 3. Leaf modulus audit negative control (§1 line 39):
        //    In non-strict mode, a standard tight orbit at max_e with m < q0 MUST NOT be labeled
        //    TightOnly (must return NonTightSurvivor) in both census and tree halves!
        //    Test k = 21 std at p = 211 (q0 = 457): max_e = 0 (211 < 457) and max_e = 1 (422 < 457).
        let std20: Vec<u32> = (1..=20).collect();
        let tbl211 = PrimeTables::<u128>::new(20, 211);
        for &me in &[0u32, 1u32] {
            let cfg_below = LiftCfg {
                n: 20,
                p: 211,
                max_e: me,
                q0: default_q0(20, 211), // 457 > 422 = 2 * 211
                strict_parity: false,
            };
            let (mut st_b, mut ex_b) = (false, None);
            let out_b = close_census_cover(
                &tbl211, &cfg_below, &std20, &mut cl_e1, &mut cl_stk, &mut pa, &mut na,
                &mut st_b, &mut ex_b, None, &to,
            );
            assert_eq!(
                out_b,
                LiftOutcome::NonTightSurvivor,
                "k=21 std p=211 max_e={me} (m={} < 457) MUST NOT close as TightOnly",
                211u32 << me
            );
            assert!(!st_b && ex_b.is_some());
        }
        let ws20 = WShiftTable::new(20);
        let root_std20 = NodeKey::from_slice(&std20);
        let mut lvl_b = Vec::new();
        let (out_tb, surv_tb) = run_tree_half(
            &LiftCfg { n: 20, p: 211, max_e: 1, q0: default_q0(20, 211), strict_parity: false },
            &ws20,
            vec![root_std20],
            2,
            None,
            &AtomicBool::new(false),
            &AtomicBool::new(false),
            &mut lvl_b,
        );
        assert_eq!(out_tb, LiftOutcome::NonTightSurvivor);
        assert!(surv_tb.is_some());

        // 4. k = 21 std early thresholds: 137 -> 274, 163 -> 326, 167 -> 167, 229 -> 457 (458 at e=1).
        for &(p, expected_q0) in &[(137u32, 274u32), (163, 326), (167, 167), (229, 457)] {
            assert_eq!(default_q0(20, p), expected_q0);
            let tbl20 = PrimeTables::<u128>::new(20, p);
            let cfg20 = LiftCfg { n: 20, p, max_e: 4, q0: expected_q0, strict_parity: false };
            let mut saw_20 = false;
            let mut ex_20 = None;
            let out_20 = close_census_cover(
                &tbl20, &cfg20, &std20, &mut cl_e1, &mut cl_stk, &mut pa, &mut na,
                &mut saw_20, &mut ex_20, None, &to,
            );
            assert_eq!(out_20, LiftOutcome::TightOnly, "k=21 std p={p} Q={expected_q0} must close");
            assert!(saw_20 && ex_20.is_none());
        }
    }

    #[test]
    fn test_dyadic_doubling_shard_parity_vs_old_q0() {
        // Parity test: verify identical outcomes (verdict, l1_covers, l1_hash, size_hist,
        // example_survivor) between the new early DyadicDoublingCerts/TwoStep Q0 thresholds and
        // the old higher Q0 thresholds on fast tail shards (no timeouts) and tight-orbit roots.
        //
        // 1. Tail shard parity on k = 20 (n = 19, p = 131: new q0 = 262 vs old q0 = 524)
        //    and k = 21 (n = 20, p = 137: new q0 = 274 vs old q0 = 2311).
        for &(n, p, new_q0, old_q0, shard) in &[
            (19usize, 131u32, 262u32, 524u32, (83usize, 84usize)),
            (20usize, 137u32, 274u32, 2311u32, (83usize, 84usize)),
        ] {
            assert_eq!(default_q0(n, p), new_q0);
            let r_new = solve_hybrid_full(
                n, p, 5, n - 1, new_q0, false, 2, Some(15_000), shard, true,
            );
            let r_old = solve_hybrid_full(
                n, p, 5, n - 1, old_q0, false, 2, Some(15_000), shard, true,
            );
            assert_ne!(r_new.verdict, "TIMEOUT", "n={n} p={p} new_q0 timed out");
            assert_ne!(r_old.verdict, "TIMEOUT", "n={n} p={p} old_q0 timed out");
            assert_eq!(r_new.verdict, r_old.verdict, "verdict mismatch n={n} p={p}");
            assert_eq!(r_new.l1_covers, r_old.l1_covers, "l1_covers mismatch n={n} p={p}");
            assert_eq!(r_new.l1_hash, r_old.l1_hash, "l1_hash mismatch n={n} p={p}");
            assert_eq!(r_new.size_hist, r_old.size_hist, "size_hist mismatch n={n} p={p}");
            assert_eq!(
                r_new.example_survivor, r_old.example_survivor,
                "survivor mismatch n={n} p={p}"
            );
        }

        // 2. Direct tight-orbit parity on census cover (new early Q0 vs old higher Q0 at max_e = 5):
        let std19: Vec<u32> = (1..=19).collect();
        let std20: Vec<u32> = (1..=20).collect();
        let mut cl_e1 = Vec::with_capacity(256);
        let mut cl_stk = vec![Vec::with_capacity(512); 6];
        let mut pa = [0u32; 640];
        let mut na = [0u32; 640];
        let to = AtomicBool::new(false);

        for &(n, p, old_q0) in &[
            (19usize, 131u32, 524u32),
            (19usize, 151u32, 604u32),
            (20usize, 127u32, 2311u32),
            (20usize, 137u32, 2311u32),
            (20usize, 163u32, 2311u32),
        ] {
            let tbl = PrimeTables::<u128>::new(n, p);
            let tup: &[u32] = if n == 19 { &std19 } else { &std20 };
            let cfg_new = LiftCfg { n, p, max_e: 5, q0: default_q0(n, p), strict_parity: false };
            let cfg_old = LiftCfg { n, p, max_e: 5, q0: old_q0, strict_parity: false };
            let (mut st_new, mut ex_new) = (false, None);
            let (mut st_old, mut ex_old) = (false, None);
            let out_new = close_census_cover(
                &tbl, &cfg_new, tup, &mut cl_e1, &mut cl_stk, &mut pa, &mut na,
                &mut st_new, &mut ex_new, None, &to,
            );
            let out_old = close_census_cover(
                &tbl, &cfg_old, tup, &mut cl_e1, &mut cl_stk, &mut pa, &mut na,
                &mut st_old, &mut ex_old, None, &to,
            );
            assert_eq!(out_new, LiftOutcome::TightOnly);
            assert_eq!(out_old, LiftOutcome::TightOnly);
            assert_eq!(st_new, st_old);
            assert!(ex_new.is_none() && ex_old.is_none());
        }
    }

    #[test]
    fn test_round6_phase2_optimizations_parity() {
        // Positive and negative controls for Round 6 #1 (OddTimeColumns), #2 (two_ok),
        // and #3 (lift_one) against exact reference paths.
        let mut seed = 503u64;
        let mut draw = |m: u32| -> u32 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            ((seed >> 32) as u32) % m
        };

        // 1. OddTimeColumns::run vs generate_full_lifts_ge2 (including m > 2048 fallback)
        let mut n_full_hits = 0usize;
        let mut n_full_empty = 0usize;
        for &(n, p, max_e) in &[(6usize, 17u32, 3u32), (8, 29, 3), (18, 239, 3), (19, 529, 3)] {
            for e in 1..=max_e {
                let m = p << e;
                let cols = OddTimeColumns::new(n, m);
                if m > 2048 {
                    assert!(cols.pairs.is_empty(), "m={m} must use fallback");
                }
                let mut buf = Vec::new();
                for it in 0..40 {
                    let mut x = vec![1u32; n];
                    for v in &mut x {
                        *v = 1 + draw(m - 1);
                    }
                    if it % 4 == 0 {
                        for (j, v) in x.iter_mut().enumerate() {
                            *v = j as u32 + 1;
                        }
                    }
                    let mut a = Vec::new();
                    let mut b = Vec::new();
                    generate_full_lifts_ge2(n, m, &x, &mut buf, |z| {
                        a.push(z.to_vec());
                        true
                    });
                    cols.run(&x, &mut buf, |z| {
                        b.push(z.to_vec());
                        true
                    });
                    a.sort_unstable();
                    b.sort_unstable();
                    assert_eq!(a, b, "OddTimeColumns mismatch n={n} p={p} m={m}");
                    if a.is_empty() {
                        n_full_empty += 1;
                    } else {
                        n_full_hits += 1;
                    }
                }
            }
        }
        assert!(n_full_hits > 0 && n_full_empty > 0);

        // 2. two_ok vs exact pair enumeration
        let mut n_two_true = 0usize;
        let mut n_two_false = 0usize;
        for &(n, p) in &[(6usize, 17u32), (8, 29), (18, 239)] {
            let ft = LevelFreeTable::new(n, p, 1);
            assert!(ft.cands.len() <= 1024);
            for _ in 0..100 {
                let len = 5 + draw(10) as usize;
                let u: Vec<usize> = (0..len)
                    .map(|_| draw(ft.odd_times.len() as u32) as usize)
                    .collect();
                let prefix = &u[..u.len().min(14)];
                let by_pair = (0..ft.cands.len()).any(|i| {
                    let mut s = DynBits::all_ones(ft.cands.len());
                    for &t in prefix {
                        let pool = &ft.time_cands[t];
                        if ((pool.words[i / 64] >> (i % 64)) & 1) == 0 {
                            s.and_assign(pool);
                        }
                        if s.is_zero() {
                            return false;
                        }
                    }
                    true
                });
                let fast = two_ok::<16>(&ft, &u);
                assert_eq!(by_pair, fast, "two_ok mismatch n={n} p={p}");
                if fast {
                    n_two_true += 1;
                } else {
                    n_two_false += 1;
                }
            }
        }
        assert!(n_two_true > 0 && n_two_false > 0);
    }

    /// Reference stock `cover_uncov_times` without the Round 7 `f == 2` `pair_covers_idx` shortcut,
    /// used as an independent oracle for Round 7 #2/#5 parity tests.
    fn cover_uncov_times_ref(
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
                best_cands.clone_from(&cur_cands);
                if best_deg == 1 {
                    break;
                }
            }
        }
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
            let ok = cover_uncov_times_ref(ft, &next_uncov, f - 1, chosen, forbidden, on_cover);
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

    #[test]
    fn test_round7_pair_covers_ab_and_cancellation() {
        // Port of ideas/k19_21_round7/pair_test.inc: 3,000 deterministic sets across 10 configs,
        // comparing sorted output multisets (with multiplicities) against stock reference,
        // brute-force pair enumeration for p < 60, and early callback cancellation.
        let mut rng = 37317u64;
        let mut draw = |max: usize| {
            rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
            (rng >> 20) as usize % max
        };
        let mut tally = [0usize; 3];
        let mut empty = 0usize;
        let mut cases = 0usize;
        for (n, p, e) in [
            (6usize, 17u32, 1u32),
            (8, 29, 2),
            (18, 229, 1),
            (18, 233, 1),
            (18, 239, 1),
            (18, 239, 2),
            (18, 239, 3),
            (19, 271, 1),
            (20, 281, 1),
            (20, 509, 2),
        ] {
            let ft = LevelFreeTable::new(n, p, e);
            // Verify two_ok empty-input guard (Round 7 #6)
            assert!(two_ok::<16>(&ft, &[]));
            for i in 0..300 {
                let len = if i == 0 { 0 } else { 1 + draw(23) };
                let mut u: Vec<usize> = (0..len).map(|_| draw(ft.odd_times.len())).collect();
                let mut seen = HashSet::new();
                u.retain(|t| seen.insert(*t));
                let mut a: Vec<Vec<u32>> = Vec::new();
                let mut b: Vec<Vec<u32>> = Vec::new();
                assert!(cover_uncov_times_ref(
                    &ft,
                    &u,
                    2,
                    &mut Vec::new(),
                    &mut vec![false; ft.cands.len()],
                    &mut |v| {
                        let mut x = v.to_vec();
                        x.sort_unstable();
                        a.push(x);
                        true
                    }
                ));
                let mut emit = |v: &[u32]| {
                    let mut x = v.to_vec();
                    x.sort_unstable();
                    b.push(x);
                    true
                };
                let ok = match ft.cands.len() {
                    0..=256 => pair_covers::<4>(&ft, &u, &mut emit),
                    257..=512 => pair_covers::<8>(&ft, &u, &mut emit),
                    _ => pair_covers::<16>(&ft, &u, &mut emit),
                };
                a.sort_unstable();
                b.sort_unstable();
                assert!(
                    ok && a == b && a.windows(2).all(|z| z[0] != z[1]),
                    "pair_covers mismatch n={n} p={p} e={e} u={u:?} {} {}",
                    a.len(),
                    b.len()
                );
                if p < 60 && !u.is_empty() {
                    let hit = |j: usize, t: usize| (ft.time_cands[t].words[j / 64] >> (j % 64)) & 1 == 1;
                    let single = |j: usize| u.iter().all(|&t| hit(j, t));
                    let mut brute: Vec<Vec<u32>> = Vec::new();
                    for j in 0..ft.cands.len() {
                        if single(j) {
                            brute.push(vec![ft.cands[j]]);
                            continue;
                        }
                        for k in (j + 1)..ft.cands.len() {
                            if !single(k) && u.iter().all(|&t| hit(j, t) || hit(k, t)) {
                                brute.push(vec![ft.cands[j], ft.cands[k]]);
                            }
                        }
                    }
                    brute.sort_unstable();
                    assert_eq!(brute, a, "brute force mismatch n={n} p={p} e={e}");
                }
                for v in &a {
                    tally[v.len()] += 1;
                }
                if a.is_empty() {
                    empty += 1;
                }
                cases += 1;
                let mut visits = 0usize;
                let complete = pair_covers::<16>(&ft, &u, &mut |_| {
                    visits += 1;
                    false
                });
                assert_eq!(complete, a.is_empty());
                assert_eq!(visits, (!complete) as usize);
            }
        }
        assert_eq!(cases, 3000);
        assert!(empty > 0 && tally[0] > 0 && tally[1] > 0 && tally[2] > 0);
    }

    #[test]
    fn test_round7_forbidden_tail_prefix_and_cancellation() {
        // Verify Round 7 #5 (recursive pair tail at f == 2 inside cover_uncov_times) with
        // non-empty forbidden sets, non-empty chosen prefixes, prefix restoration on cancellation,
        // and f == 3 recursion against cover_uncov_times_ref.
        let mut rng = 918273u64;
        let mut draw = |max: usize| {
            rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
            (rng >> 20) as usize % max
        };
        let mut total_emitted = 0usize;
        for &(n, p, e) in &[(6usize, 17u32, 1u32), (8, 29, 2), (18, 229, 1), (18, 239, 1)] {
            let ft = LevelFreeTable::new(n, p, e);
            for case_i in 0..120 {
                let len = 1 + draw(18);
                let mut u: Vec<usize> = (0..len).map(|_| draw(ft.odd_times.len())).collect();
                let mut seen = HashSet::new();
                u.retain(|t| seen.insert(*t));
                let mut forb = vec![false; ft.cands.len()];
                for ci in 0..ft.cands.len() {
                    if draw(5) == 0 {
                        forb[ci] = true;
                    }
                }
                let f = if case_i % 4 == 0 && p < 60 { 3 } else { 2 };
                let prefix = vec![7u32, 13u32];
                let mut chosen_ref = prefix.clone();
                let mut chosen_fast = prefix.clone();
                let mut forb_ref = forb.clone();
                let mut forb_fast = forb.clone();
                let mut out_ref: Vec<Vec<u32>> = Vec::new();
                let mut out_fast: Vec<Vec<u32>> = Vec::new();
                assert!(cover_uncov_times_ref(
                    &ft,
                    &u,
                    f,
                    &mut chosen_ref,
                    &mut forb_ref,
                    &mut |v| {
                        let mut x = v.to_vec();
                        x.sort_unstable();
                        out_ref.push(x);
                        true
                    }
                ));
                assert!(cover_uncov_times(
                    &ft,
                    &u,
                    f,
                    &mut chosen_fast,
                    &mut forb_fast,
                    &mut |v| {
                        let mut x = v.to_vec();
                        x.sort_unstable();
                        out_fast.push(x);
                        true
                    }
                ));
                assert_eq!(chosen_ref, prefix);
                assert_eq!(chosen_fast, prefix);
                assert_eq!(forb_ref, forb);
                assert_eq!(forb_fast, forb);
                out_ref.sort_unstable();
                out_fast.sort_unstable();
                assert_eq!(out_ref, out_fast, "forbidden tail mismatch n={n} p={p} f={f}");
                total_emitted += out_fast.len();

                // Verify cancellation restores chosen prefix and forbidden array
                let mut chosen_cancel = prefix.clone();
                let mut forb_cancel = forb.clone();
                let mut visits = 0usize;
                let complete = cover_uncov_times(
                    &ft,
                    &u,
                    f,
                    &mut chosen_cancel,
                    &mut forb_cancel,
                    &mut |_| {
                        visits += 1;
                        false
                    },
                );
                assert_eq!(complete, out_fast.is_empty());
                assert_eq!(visits, (!complete) as usize);
                assert_eq!(chosen_cancel, prefix, "chosen prefix not restored on cancellation");
                assert_eq!(forb_cancel, forb, "forbidden not restored on cancellation");
            }
        }
        assert!(total_emitted > 0);
    }

    #[test]
    fn test_round7_dfs_close_node_parity() {
        // Verify that bounded-memory DFS spill (`dfs_close_node`) matches BFS `run_tree_half`
        // across Closed, TightOnly, and NonTightSurvivor cases.
        let ws19 = WShiftTable::new(19);
        let root_u19 = NodeKey::from_slice(&U19_BASE);

        // 1. TightOnly at e = 2 (k = 20, p = 197, u19Base)
        let cfg_tight = LiftCfg {
            n: 19,
            p: 197,
            max_e: 2,
            q0: default_q0(19, 197),
            strict_parity: false,
        };
        let ctx_tight = TreeCtx::new(&cfg_tight, &ws19);
        let ft1 = ctx_tight.free_table(1);
        let mut stack = vec![Vec::with_capacity(256); 3];
        let mut ticks = 0u64;
        let to = AtomicBool::new(false);
        let fs = AtomicBool::new(false);
        let any_t = AtomicBool::new(false);
        let surv: Mutex<Option<Vec<u32>>> = Mutex::new(None);
        let mut e1_children = Vec::new();
        lift_partial_node(&cfg_tight, ft1, Some(&ws19), 1, root_u19.as_slice(), None, &to, &mut |z| {
            if !ws19.closes(cfg_tight.n, 1, z) {
                e1_children.push(z.to_vec());
            }
            true
        });
        assert!(!e1_children.is_empty());
        for z in &e1_children {
            assert!(dfs_close_node(
                &ctx_tight, 1, z, &mut stack, &mut ticks, None, &to, &fs, &any_t, &surv,
            ));
        }
        assert!(any_t.load(Ordering::Relaxed));
        assert!(!fs.load(Ordering::Relaxed));
        assert!(surv.into_inner().unwrap().is_none());

        // 2. NonTightSurvivor at max_e = 2 when q0 is artificially high (k = 21 std at p = 211, max_e = 2 -> m = 844 >= 457 closes, max_e = 1 -> m = 422 < 457 survives; test e = 1 -> 2 with q0 = 10000)
        let ws20 = WShiftTable::new(20);
        let std20: Vec<u32> = (1..=20).collect();
        let cfg_surv = LiftCfg {
            n: 20,
            p: 211,
            max_e: 2,
            q0: 10_000,
            strict_parity: false,
        };
        let ctx_surv = TreeCtx::new(&cfg_surv, &ws20);
        let to2 = AtomicBool::new(false);
        let fs2 = AtomicBool::new(false);
        let any_t2 = AtomicBool::new(false);
        let surv2: Mutex<Option<Vec<u32>>> = Mutex::new(None);
        let mut stack2 = vec![Vec::with_capacity(256); 3];
        let mut ticks2 = 0u64;
        let ok = dfs_close_node(
            &ctx_surv, 1, &std20, &mut stack2, &mut ticks2, None, &to2, &fs2, &any_t2, &surv2,
        );
        assert!(!ok);
        assert!(fs2.load(Ordering::Relaxed));
        assert!(surv2.into_inner().unwrap().is_some());
    }

    #[test]
    fn test_coupled_wshift_k19_p179_regression() {
        // Exact k = 19 (n = 18), p = 179 shard 2/32 false-survivor family (length 16, f = 2):
        // 2 odd coordinates + 14 coordinates divisible by 64.
        // Uncoupled WShift never closes this for f = 2 (since 2 * max_cost[a] == 2^a),
        // whereas coupled multi-divisor WShift closes it cleanly at e = 4.
        let ws = WShiftTable::new(18);
        let surv: [u32; 16] = [
            1, 64, 309, 5376, 5248, 640, 5056, 4800, 1152, 4224, 3968, 2048, 3648, 2176, 2240,
            2432,
        ];
        // At e <= 3, valuation pair (tz=1, tz=2) satisfies a = 2 (2+2=4) and a = 3 (2+2+4=8).
        assert!(!ws.closes(18, 1, &surv));
        assert!(!ws.closes(18, 2, &surv));
        assert!(!ws.closes(18, 3, &surv));
        // At e >= 4, satisfying a = 4 (need +12 -> {2,3} or {3,3}) forces a = 2 to stay at 2 < 4.
        assert!(ws.closes(18, 4, &surv));
        assert!(ws.closes(18, 5, &surv));
        assert!(ws.closes(18, 6, &surv));
        // Prefix monotonicity: any 1-element extension also closes at e = 4.
        for tz in 0..=4u32 {
            let mut ext = surv.to_vec();
            ext.push(1u32 << tz);
            assert!(ws.closes(18, 4, &ext));
        }
    }

    #[test]
    fn test_coupled_wshift_bruteforce_parity() {
        // Brute-force oracle over all nondecreasing valuation tuples in {0..=max_a}^f.
        fn brute_exists(
            ws: &WShiftTable,
            n: usize,
            max_a: usize,
            rem: usize,
            min_b: usize,
            cnt: &mut [u32; 11],
        ) -> bool {
            if rem == 0 {
                let min_odd = if n >= 3 { 2 } else { 1 };
                if (cnt[0] as usize) < min_odd {
                    return false;
                }
                for a in 1..=max_a {
                    let d = 1u32 << a;
                    let mut bad = 0u32;
                    for tz in 0..a {
                        bad += cnt[tz] * ws.cost[a][tz];
                    }
                    if bad < d {
                        return false;
                    }
                }
                return true;
            }
            for b in min_b..=max_a {
                cnt[b] += 1;
                if brute_exists(ws, n, max_a, rem - 1, b, cnt) {
                    cnt[b] -= 1;
                    return true;
                }
                cnt[b] -= 1;
            }
            false
        }

        fn brute_closes(ws: &WShiftTable, n: usize, e: u32, v: &[u32]) -> bool {
            if e == 0 {
                return false;
            }
            let max_a = (e as usize).min(10);
            let f = n - v.len();
            let mut cnt = [0u32; 11];
            for &x in v {
                cnt[(x.trailing_zeros() as usize).min(max_a)] += 1;
            }
            !brute_exists(ws, n, max_a, f, 0, &mut cnt)
        }

        let mut seed = 0x517c_c1b7_2722_0a95u64;
        let mut next_u32 = || -> u32 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 32) as u32
        };

        let mut n_true = 0usize;
        let mut n_false = 0usize;
        let mut n_coupled_only = 0usize;
        let mut n_mono_checks = 0usize;

        for n in 12..=20usize {
            let ws = WShiftTable::new(n as u32);
            for f in 0..=4usize {
                let s = n - f;
                for e in 1..=6u32 {
                    for trial in 0..24 {
                        let mut v = Vec::with_capacity(s);
                        // Mix sparse-low-valuation (high v_2) and general distributions
                        // to exercise all fast paths, rem == 1, and coupled-only closures.
                        let mode = trial % 4;
                        for idx in 0..s {
                            let tz = match mode {
                                0 => {
                                    // Sparse odd/low-v2: mostly high v_2
                                    if idx < 2 && (next_u32() % 3 != 0) {
                                        0
                                    } else if idx < 4 && (next_u32() % 3 == 0) {
                                        (next_u32() % (e + 1)) as u32
                                    } else {
                                        e
                                    }
                                }
                                1 => (next_u32() % (e + 2)) as u32,
                                2 => {
                                    // Mostly divisible by 2^(e-1)
                                    let r = next_u32() % 8;
                                    if r == 0 {
                                        0
                                    } else if r == 1 {
                                        1
                                    } else {
                                        e.saturating_sub(1) + (r & 1)
                                    }
                                }
                                _ => {
                                    // Geometric-like 2-adic valuation
                                    (next_u32() | (1u32 << 10)).trailing_zeros()
                                }
                            };
                            let odd_part = (next_u32() % 50) * 2 + 1;
                            v.push(odd_part << tz.min(10));
                        }

                        let got = ws.closes(n, e, &v);
                        let want = brute_closes(&ws, n, e, &v);
                        assert_eq!(
                            got, want,
                            "WShiftTable::closes parity mismatch: n={n} f={f} e={e} v={v:?}"
                        );
                        if got {
                            n_true += 1;
                            // Track cases that ONLY coupled WShift closes (f >= 2 and each single a passes uncoupled)
                            if f >= 2 && e >= 3 {
                                let k_odd = v.iter().filter(|&&x| (x & 1) == 1).count();
                                let need_odd = 2usize.saturating_sub(k_odd);
                                if need_odd <= f && f - need_odd >= 2 {
                                    n_coupled_only += 1;
                                }
                            }
                            // Prefix-monotonicity check: any extension of a closed prefix MUST remain closed.
                            if f >= 1 {
                                let max_a = (e as usize).min(10);
                                let mut ext = v.clone();
                                ext.push(0);
                                for tz in 0..=max_a {
                                    ext[s] = 1u32 << tz;
                                    assert!(
                                        ws.closes(n, e, &ext),
                                        "Prefix monotonicity violated: n={n} f={f} e={e} tz={tz} v={v:?}"
                                    );
                                    n_mono_checks += 1;
                                }
                            }
                        } else {
                            n_false += 1;
                        }
                    }
                }
            }
        }
        assert!(n_true > 500, "expected many closed cases, got {n_true}");
        assert!(n_false > 500, "expected many open cases, got {n_false}");
        assert!(
            n_coupled_only > 50,
            "expected coupled-only f>=2 closures, got {n_coupled_only}"
        );
        assert!(n_mono_checks > 1000);
    }
}
