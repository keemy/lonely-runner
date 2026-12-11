//! Exact profile-level SC/SCP Gram-determinant cap generator & verifier (`RelationCaps*`).
//!
//! Adapted with MIT attribution from David H. Silver (`github.com/silverdavi/lonely-runner`,
//! Zenodo `10.5281/zenodo.24822932`).

use std::collections::BTreeMap;
use std::fs;
use std::io::BufWriter;
use std::path::Path;
use std::thread;
use std::time::Instant;

use crate::bigint::BigUint;
use crate::json::{write_json_compact, JsonValue};

pub fn riesz_delta_lo(n: usize) -> Option<(u64, u64)> {
    match n {
        11 => Some((1464, 1000)),
        12 => Some((2230, 1000)),
        13 => Some((3097, 1000)),
        14 => Some((4066, 1000)),
        15 => Some((5137, 1000)),
        16 => Some((6308, 1000)),
        17 => Some((7581, 1000)),
        18 => Some((8956, 1000)),
        19 => Some((10431, 1000)),
        20 => Some((12008, 1000)),
        _ => None,
    }
}

pub fn g_full(r: usize, a: usize) -> u128 {
    if a % 2 == 0 {
        (a as u128 - 1).pow(r as u32)
    } else {
        (a as u128) * (a as u128 - 2).pow((r - 1) as u32)
    }
}

#[inline]
fn r6_eig_ok(j: usize, prod_all: u128, t: u128, l: u128) -> bool {
    if l > 1000 {
        return false;
    }
    if j == 1 {
        return true;
    }
    // Check L * (1000*j - L)^(j-1) * prod_all <= T * 1000^j * (j-1)^(j-1) in BigUint to prevent any overflow!
    let lhs = BigUint::from_u128(l)
        .mul(&BigUint::from_u128(1000 * j as u128 - l).pow((j - 1) as u32))
        .mul(&BigUint::from_u128(prod_all));
    let rhs = BigUint::from_u128(t)
        .mul(&BigUint::from_u64(1000).pow(j as u32))
        .mul(&BigUint::from_u64((j - 1) as u64).pow((j - 1) as u32));
    lhs <= rhs
}

pub fn r6_eig_l(j: usize, prod_all: u128, t: u128) -> u128 {
    if j <= 1 {
        return 1000;
    }
    let mut lo = 0u128;
    let mut hi = 1000u128;
    for _ in 0..11 {
        if lo < hi {
            let mid = (lo + hi + 1) / 2;
            if r6_eig_ok(j, prod_all, t, mid) {
                lo = mid;
            } else {
                hi = mid - 1;
            }
        }
    }
    lo
}

fn r6_count_odd_aux(
    s: &[usize],
    l: u128,
    rem: u128,
    b: u128,
    t: u128,
    prod_all: u128,
    par: bool,
) -> u128 {
    if s.is_empty() {
        return if par { 1 } else { 0 };
    }
    let si = s[0] as u128;
    let rest = &s[1..];
    let mut acc = r6_count_odd_aux(rest, l, rem, b, t, prod_all, par);
    let mut c: u128 = 1;
    loop {
        let term = l.saturating_mul(si).saturating_mul(c).saturating_mul(c);
        if term <= rem {
            let c2tsi = c
                .checked_mul(c)
                .and_then(|x| x.checked_mul(t))
                .and_then(|x| x.checked_mul(si));
            let bpa = b.checked_mul(prod_all);
            let ok = match (c2tsi, bpa) {
                (Some(lv), Some(rv)) => lv <= rv,
                _ => {
                    BigUint::from_u128(c)
                        .pow(2)
                        .mul(&BigUint::from_u128(t))
                        .mul(&BigUint::from_u128(si))
                        <= BigUint::from_u128(b).mul(&BigUint::from_u128(prod_all))
                }
            };
            if ok {
                acc += 2 * r6_count_odd_aux(rest, l, rem - term, b, t, prod_all, par ^ (c % 2 == 1));
                c += 1;
                continue;
            }
        }
        break;
    }
    acc
}

pub fn r6_abel_sum(n_odd: usize, dn: u64, dd: u64, m_vals: &[u128]) -> BigUint {
    let mut acc = BigUint::zero();
    let mut idx = 0usize;
    let mut w = 3usize;
    while w <= n_odd {
        let mw = BigUint::from_u128(m_vals[idx]);
        if w < n_odd {
            let coeff = 3 * dn as u64 + (3 * w as u64 - 2) * dd;
            let term = mw
                .mul_u64(coeff)
                .shl(n_odd - w - 2);
            acc = acc.add(&term);
        } else {
            let coeff = dn as u64 + (w as u64) * dd;
            let term = mw.mul_u64(coeff);
            acc = acc.add(&term);
        }
        idx += 1;
        w += 2;
    }
    acc
}

fn binom_u128(n: usize, k: usize) -> u128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut res = 1u128;
    for i in 0..k {
        res = res * (n - i) as u128 / (i + 1) as u128;
    }
    res
}

fn max_wt_codim1(a: usize, w: usize) -> u128 {
    if w > a || a <= 1 {
        return 0;
    }
    let mut best = 0u128;
    for k in 1..a {
        let mut s = 0u128;
        let lim = k.min(w);
        let mut t = 0usize;
        while t <= lim {
            if w - t <= a - k {
                s += binom_u128(k, t) * binom_u128(a - k, w - t);
            }
            t += 2;
        }
        if s > best {
            best = s;
        }
    }
    best
}

/// Exact maximum number of weight-3 vectors in any `F_2^a` subspace of codimension >= 2,
/// computed over all rank-2 parity-check syndrome partitions `(c0, c1, c2, c3)` in `F_2^2`
/// (Breakthrough #4b: tightens `a = 7..12` from `20, 31, 46, 64, 93, 130` to `12, 20, 35, 56, 84, 120`).
pub fn max_w3_codim2(a: usize) -> u128 {
    if a < 3 {
        return 0;
    }
    let mut best = 0u128;
    for c0 in 0..a {
        for c1 in 1..=(a - c0) {
            for c2 in 1..=(a - c0 - c1) {
                let c3 = a - c0 - c1 - c2;
                let cnt = binom_u128(c0, 3)
                    + (c0 as u128)
                        * (binom_u128(c1, 2) + binom_u128(c2, 2) + binom_u128(c3, 2))
                    + (c1 as u128) * (c2 as u128) * (c3 as u128);
                if cnt > best {
                    best = cnt;
                }
            }
        }
    }
    best
}

/// Exact hyperplane-counting upper bound on the number of odd-weight `w` vectors in an `F_2`-subspace
/// `W ≤ F_2^a` of codimension `≥ codim` containing an odd-weight vector (`1 ∉ W^⊥`):
/// - `codim == 0`: `binom(a, w)`
/// - `codim >= 1`: double-counting `(u, S)` over `u ∈ W^⊥ \ {0}` (each `u ≠ 0, 1` has `|u^⊥ ∩ binom([a], w)| ≤ b1`)
///   gives `2^(c-1) |A| + (2^(c-1) - 1) b0 <= (2^c - 1) b1`, hence
///   `|A| <= floor(((2^c - 1) * b1 - (2^(c-1) - 1) * b0) / 2^(c-1))`.
/// - When `codim >= 2` and `w == 3`, also intersects with the exact `codim = 2` syndrome-partition bound
///   `max_w3_codim2(a)` (Breakthrough #4b).
pub fn subspace_odd_wt_cap_c2(a: usize, codim: usize, w: usize) -> u128 {
    use std::sync::OnceLock;
    static CACHE: OnceLock<(Vec<u128>, Vec<u128>, Vec<u128>)> = OnceLock::new();
    let (b0_tab, b1_tab, w3_c2_tab) = CACHE.get_or_init(|| {
        let mut t0 = vec![0u128; 25 * 25];
        let mut t1 = vec![0u128; 25 * 25];
        let mut t2 = vec![0u128; 25];
        for aa in 1..=24 {
            t2[aa] = max_w3_codim2(aa);
            for ww in (1..=aa).step_by(2) {
                let b0 = binom_u128(aa, ww);
                let b1 = if aa >= 2 { max_wt_codim1(aa, ww).min(b0) } else { 0 };
                t0[aa * 25 + ww] = b0;
                t1[aa * 25 + ww] = b1;
            }
        }
        (t0, t1, t2)
    });
    if a <= 24 && w <= a && w % 2 == 1 {
        let b0 = b0_tab[a * 25 + w];
        if codim == 0 {
            return b0;
        }
        let b1 = b1_tab[a * 25 + w];
        let c = codim.min(20);
        let p2c = 1u128 << c;
        let p2cm1 = 1u128 << (c - 1);
        let lhs = (p2c - 1) * b1;
        let sub = (p2cm1 - 1) * b0;
        let hyp = if lhs <= sub {
            0
        } else {
            ((lhs - sub) / p2cm1).min(b1)
        };
        if codim >= 2 && w == 3 {
            hyp.min(w3_c2_tab[a])
        } else {
            hyp
        }
    } else {
        binom_u128(a, w)
    }
}

pub fn cum_k_bounds(a: usize, s: &[usize]) -> Vec<u128> {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let mut out = Vec::new();
    let mut sup_acc: u128 = 0;
    let mut w = 3usize;
    while w <= n_odd {
        let jw = s.iter().filter(|&&x| x <= w).count();
        if jw == 0 {
            out.push(0);
        } else {
            let pow2 = 1u128 << jw;
            let codim = a.saturating_sub(jw);
            let c_u = pow2.min(2 * subspace_odd_wt_cap_c2(a, codim, w));
            sup_acc = sup_acc.saturating_add(c_u);
            out.push(pow2.min(sup_acc));
        }
        w += 2;
    }
    out
}

pub fn hyperplane_odd_wt_cap(a: usize, codim: usize, w: usize) -> u128 {
    let b0 = binom_u128(a, w);
    if codim == 0 {
        return b0;
    }
    let b1 = if a >= 2 && w <= a {
        max_wt_codim1(a, w).min(b0)
    } else {
        0
    };
    let c = codim.min(20);
    let p2c = 1u128 << c;
    let p2cm1 = 1u128 << (c - 1);
    let lhs = (p2c - 1) * b1;
    let sub = (p2cm1 - 1) * b0;
    if lhs <= sub {
        0
    } else {
        ((lhs - sub) / p2cm1).min(b1)
    }
}

pub fn cum_k_bounds_core(a: usize, s: &[usize]) -> Vec<u128> {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let mut out = Vec::new();
    let mut sup_acc: u128 = 0;
    let mut w = 3usize;
    while w <= n_odd {
        let jw = s.iter().filter(|&&x| x <= w).count();
        if jw == 0 {
            out.push(0);
        } else {
            let pow2 = 1u128 << jw;
            let codim = a.saturating_sub(jw);
            let c_u = pow2.min(2 * hyperplane_odd_wt_cap(a, codim, w));
            sup_acc = sup_acc.saturating_add(c_u);
            out.push(pow2.min(sup_acc));
        }
        w += 2;
    }
    out
}

/// Exact Fischer support-`k` Gram-determinant feasibility check (Theorem 3C Part 1):
/// `w / sum_sc2 * ((k - w / sum_sc2) / (k - 1))^(k - 1) >= T / p` in exact `BigUint` arithmetic.
pub fn fischer_support_ok(k: usize, w: usize, sum_sc2: u128, t: u128, prod_all: u128) -> bool {
    if k <= 1 || (w as u128) >= sum_sc2 {
        return true;
    }
    let k_u = k as u128;
    let w_u = w as u128;
    let lhs = BigUint::from_u128(w_u)
        .mul(&BigUint::from_u128(k_u * sum_sc2 - w_u).pow((k - 1) as u32))
        .mul(&BigUint::from_u128(prod_all));
    let rhs = BigUint::from_u128(t)
        .mul(&BigUint::from_u128(sum_sc2).pow(k as u32))
        .mul(&BigUint::from_u64((k - 1) as u64).pow((k - 1) as u32));
    lhs >= rhs
}

#[inline]
fn isqrt_u128(n: u128) -> u128 {
    if n <= 1 {
        return n;
    }
    let mut x = 1u128 << ((128 - n.leading_zeros() + 1) / 2);
    loop {
        let y = (x + n / x) / 2;
        if y >= x {
            return x;
        }
        x = y;
    }
}

/// Exact AM-GM dual certificate for the Rank-1 Spectral-Cone Bound (Theorem 3C Part 2):
/// Checks whether `∃ m ∈ ℕ` (`μ = m / 1000`) proving
/// `((μ + j) / j)^j < (1 + μ q1)(1 + μ q2) * (T / p)`,
/// which guarantees `(u_1 · y)^2 >= q_num / q_den` for every `y` with `‖y‖^2 = s_num / s_den`
/// and `y^T M y <= 1`.
pub fn cone_cert_holds(
    j: usize,
    s_num: u128,
    s_den: u128,
    q_num: u128,
    q_den: u128,
    t: u128,
    prod_all: u128,
) -> bool {
    if j <= 2 || s_num <= s_den || q_num == 0 || q_num * s_den >= s_num * q_den {
        return false;
    }
    let d = 2 * s_den * q_den;
    let s_d = 2 * s_num * q_den;
    let q_d = 2 * q_num * s_den;
    let (q1, q2) = if 2 * q_d >= s_d {
        (q_d, s_d - q_d)
    } else {
        (s_d / 2, s_d / 2)
    };
    let m_scale: u128 = 1000;
    let a = ((j - 2) as u128) * q1 * q2;
    let b_pos = ((j - 1) as i128) * (s_d as i128) * (d as i128)
        - 2 * (j as i128) * (q1 as i128) * (q2 as i128);
    let c_neg = (j as u128) * (s_d - d) * d;
    let b_abs = b_pos.unsigned_abs();
    let disc = b_abs * b_abs + 4 * a * c_neg;
    let sq = isqrt_u128(disc * m_scale * m_scale) as i128;
    let num = sq - b_pos * (m_scale as i128);
    let m0: u128 = if num > 0 {
        (num as u128) / (2 * a)
    } else {
        0
    };
    let md = m_scale * d;
    let md_sq = BigUint::from_u128(md).pow(2);
    let mj = m_scale * (j as u128);
    let mj_pow = BigUint::from_u128(mj).pow(j as u32);
    let p_big = BigUint::from_u128(prod_all);
    let t_big = BigUint::from_u128(t);
    for m in [m0, m0 + 1] {
        let lhs = BigUint::from_u128(m + mj)
            .pow(j as u32)
            .mul(&md_sq)
            .mul(&p_big);
        let rhs = mj_pow
            .mul(&BigUint::from_u128(md + m * q1))
            .mul(&BigUint::from_u128(md + m * q2))
            .mul(&t_big);
        if lhs < rhs {
            return true;
        }
    }
    false
}

/// Certified signed-PAV lookup table for `|S| = 3` spherical packing (Theorem 3C Part 3):
/// entries `(q100, cap)` sorted descending by `q100` (`θ^2 >= q100 / 100 => count <= cap`),
/// mirroring `LonelyRunner.RelationCapsSpecCone.coneWt3Table`.
pub fn cone_wt3_table(j: usize) -> &'static [(u128, u128)] {
    match j {
        3 => &[(201, 2), (120, 4)],
        4 => &[(251, 2), (234, 4), (226, 6), (151, 8), (135, 10), (120, 14)],
        5 => &[(251, 2), (234, 4), (226, 6), (201, 8), (185, 12), (135, 20), (120, 26)],
        6 => &[(251, 2), (234, 4), (226, 6), (201, 8), (185, 16), (151, 20), (120, 40)],
        7 => &[
            (251, 2),
            (234, 4),
            (226, 6),
            (201, 10),
            (175, 20),
            (170, 22),
            (151, 30),
            (135, 40),
            (130, 50),
            (120, 70),
        ],
        8 => &[
            (251, 2),
            (234, 4),
            (226, 6),
            (220, 10),
            (201, 12),
            (170, 24),
            (165, 30),
            (160, 32),
            (140, 42),
            (135, 44),
            (130, 62),
            (125, 70),
            (120, 72),
        ],
        9 => &[
            (251, 2),
            (234, 4),
            (226, 6),
            (220, 10),
            (201, 14),
            (170, 28),
            (165, 30),
            (160, 32),
            (155, 42),
            (151, 44),
            (135, 56),
            (130, 74),
            (125, 84),
            (120, 88),
        ],
        10 => &[
            (251, 2),
            (234, 4),
            (226, 6),
            (220, 10),
            (201, 16),
            (165, 32),
            (160, 34),
            (155, 42),
            (151, 46),
            (145, 58),
            (135, 72),
            (130, 86),
            (125, 100),
            (120, 108),
        ],
        11 => &[
            (251, 2),
            (234, 4),
            (226, 6),
            (220, 10),
            (201, 18),
            (160, 36),
            (155, 42),
            (151, 46),
            (145, 66),
            (135, 90),
            (130, 98),
            (125, 116),
            (120, 128),
        ],
        _ => &[],
    }
}

/// Certified Cauchy-Schwarz spherical-packing thresholds for `|S| = 5` (Theorem 3C Part 3):
/// `(q100, cap)` where `θ^2 >= q100 / 100 => count <= cap` (`m <= floor(1 / (θ^2 - 4))`).
const CONE_WT5_THRESH: &[(u128, u128)] = &[
    (501, 0),
    (451, 2),
    (434, 4),
    (426, 6),
    (421, 8),
    (417, 10),
    (410, 20),
];

/// Split odd-combination counter for Theorem 3C:
/// returns `(cnt_s1, wt3_cnt, wt3_min_sum, wt5_cnt, wt5_min_sum, cnt_other)` with
/// Fischer support-`|S|` pruning applied to all `supp_k >= 2` vectors.
fn count_odd_spec_cone_aux(
    s: &[usize],
    l: u128,
    rem: u128,
    w: usize,
    t: u128,
    prod_all: u128,
    supp_k: usize,
    sum_sc2: u128,
    par: bool,
    all_unit: bool,
) -> (u128, u128, u128, u128, u128, u128) {
    if s.is_empty() {
        if !par {
            return (0, 0, u128::MAX, 0, u128::MAX, 0);
        }
        if supp_k == 1 {
            return (1, 0, u128::MAX, 0, u128::MAX, 0);
        }
        if !fischer_support_ok(supp_k, w, sum_sc2, t, prod_all) {
            return (0, 0, u128::MAX, 0, u128::MAX, 0);
        }
        if supp_k == 3 && all_unit {
            return (0, 1, sum_sc2, 0, u128::MAX, 0);
        }
        if supp_k == 5 && all_unit {
            return (0, 0, u128::MAX, 1, sum_sc2, 0);
        }
        return (0, 0, u128::MAX, 0, u128::MAX, 1);
    }
    let si = s[0] as u128;
    let rest = &s[1..];
    let (mut c1, mut w3, mut w3m, mut w5, mut w5m, mut co) = count_odd_spec_cone_aux(
        rest, l, rem, w, t, prod_all, supp_k, sum_sc2, par, all_unit,
    );
    let mut c: u128 = 1;
    loop {
        let term = l.saturating_mul(si).saturating_mul(c).saturating_mul(c);
        if term <= rem {
            let c2tsi = c
                .checked_mul(c)
                .and_then(|x| x.checked_mul(t))
                .and_then(|x| x.checked_mul(si));
            let wpa = (w as u128).checked_mul(prod_all);
            let ok = match (c2tsi, wpa) {
                (Some(lv), Some(rv)) => lv <= rv,
                _ => {
                    BigUint::from_u128(c)
                        .pow(2)
                        .mul(&BigUint::from_u128(t))
                        .mul(&BigUint::from_u128(si))
                        <= BigUint::from_u128(w as u128).mul(&BigUint::from_u128(prod_all))
                }
            };
            if ok {
                let (a1, a3, a3m, a5, a5m, ao) = count_odd_spec_cone_aux(
                    rest,
                    l,
                    rem - term,
                    w,
                    t,
                    prod_all,
                    supp_k + 1,
                    sum_sc2 + si * c * c,
                    par ^ (c % 2 == 1),
                    all_unit && c == 1,
                );
                c1 += 2 * a1;
                w3 += 2 * a3;
                if a3 > 0 && a3m < w3m {
                    w3m = a3m;
                }
                w5 += 2 * a5;
                if a5 > 0 && a5m < w5m {
                    w5m = a5m;
                }
                co += 2 * ao;
                c += 1;
                continue;
            }
        }
        break;
    }
    (c1, w3, w3m, w5, w5m, co)
}

/// Theorem 3C odd-combination count bound (Fischer + Rank-1 Spectral-Cone for `|S| = 3, 5`).
pub fn count_odd_spec_cone(s: &[usize], l: u128, w: usize, t: u128, prod_all: u128) -> u128 {
    let jw = s.len();
    if jw == 0 {
        return 0;
    }
    let s_max = s[jw - 1] as u128;
    let w_u = w as u128;
    let (c1, w3, w3m, w5, w5m, co) =
        count_odd_spec_cone_aux(s, l, 1000 * w_u, w, t, prod_all, 0, 0, false, true);
    let mut w3_cap = w3;
    if w3 > 0 && w3m > w_u {
        let tbl = cone_wt3_table(jw);
        if let Some(&(q_lo, _)) = tbl.last() {
            if cone_cert_holds(jw, w3m, w_u, q_lo * s_max, 100 * w_u, t, prod_all) {
                for &(q100, cap) in tbl {
                    if cap >= w3_cap {
                        continue;
                    }
                    if cone_cert_holds(jw, w3m, w_u, q100 * s_max, 100 * w_u, t, prod_all) {
                        w3_cap = cap;
                        break;
                    }
                }
            }
        }
    }
    let mut w5_cap = w5;
    if w5 > 0 && w5m > w_u && jw >= 5 {
        if cone_cert_holds(jw, w5m, w_u, 451 * s_max, 100 * w_u, t, prod_all) {
            if cone_cert_holds(jw, w5m, w_u, 501 * s_max, 100 * w_u, t, prod_all) {
                w5_cap = 0;
            } else {
                w5_cap = w5_cap.min(2);
            }
        } else if cone_cert_holds(jw, w5m, w_u, 410 * s_max, 100 * w_u, t, prod_all) {
            for &(q100, cap) in CONE_WT5_THRESH {
                if cap >= w5_cap {
                    continue;
                }
                if cone_cert_holds(jw, w5m, w_u, q100 * s_max, 100 * w_u, t, prod_all) {
                    w5_cap = cap;
                    break;
                }
            }
        }
    }
    c1 + w3_cap + w5_cap + co
}

pub fn check_seq_spec_cone(n: usize, a: usize, s: &[usize], t: u128, use_sc: bool) -> bool {
    let mut p = 1u128;
    for &x in s {
        p *= x as u128;
    }
    if p <= t {
        return true;
    }
    let (dn, dd) = riesz_delta_lo(n).expect("missing rieszDelta for n");
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let rhs = BigUint::from_u64(dn).shl(n_odd);
    let cu_list = cum_k_bounds_core(a, s);
    if r6_abel_sum(n_odd, dn, dd, &cu_list) <= rhs {
        return true;
    }
    if !use_sc || 4 * t < p {
        return false;
    }
    let r = s.len();
    let mut ls = vec![0u128; r + 1];
    for j in 1..=r {
        ls[j] = r6_eig_l(j, p, t);
    }
    let mut md1 = Vec::with_capacity(cu_list.len());
    let mut idx = 0usize;
    let mut w = 3usize;
    while w <= n_odd {
        let jw = s.iter().filter(|&&x| x <= w).count();
        let cu = cu_list[idx];
        if jw == 0 {
            md1.push(0);
        } else {
            let l = ls[jw];
            if l == 0 {
                md1.push(cu);
            } else {
                let cnt = count_odd_spec_cone(&s[..jw], l, w, t, p);
                md1.push(cu.min(cnt));
            }
        }
        idx += 1;
        w += 2;
    }
    r6_abel_sum(n_odd, dn, dd, &md1) <= rhs
}

pub fn check_seq_scp(n: usize, a: usize, s: &[usize], t: u128, use_sc: bool) -> bool {
    let mut p = 1u128;
    for &x in s {
        p *= x as u128;
    }
    if p <= t {
        return true;
    }
    let (dn, dd) = riesz_delta_lo(n).expect("missing rieszDelta for n");
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let rhs = BigUint::from_u64(dn).shl(n_odd);
    let cu_list = cum_k_bounds(a, s);
    if r6_abel_sum(n_odd, dn, dd, &cu_list) <= rhs {
        return true;
    }
    if !use_sc || 4 * t < p {
        return false;
    }
    let r = s.len();
    let mut ls = vec![0u128; r + 1];
    for j in 1..=r {
        ls[j] = r6_eig_l(j, p, t);
    }
    let mut md1 = Vec::with_capacity(cu_list.len());
    let mut idx = 0usize;
    let mut w = 3usize;
    while w <= n_odd {
        let jw = s.iter().filter(|&&x| x <= w).count();
        let cu = cu_list[idx];
        if jw == 0 {
            md1.push(0);
        } else {
            let l = ls[jw];
            if l == 0 {
                md1.push(cu);
            } else {
                let cnt = r6_count_odd_aux(&s[..jw], l, 1000 * w as u128, w as u128, t, p, false);
                md1.push(cu.min(cnt));
            }
        }
        idx += 1;
        w += 2;
    }
    r6_abel_sum(n_odd, dn, dd, &md1) <= rhs
}

const DP_SHIFT: usize = 22;
const DP_SCALE: i128 = 1i128 << (DP_SHIFT - 1);

#[inline]
fn w_scaled_a(s: usize) -> i128 {
    if s <= DP_SHIFT {
        1i128 << (DP_SHIFT - s)
    } else {
        0
    }
}

#[inline]
fn w_scaled_b(s: usize) -> i128 {
    (s as i128) * w_scaled_a(s)
}

#[inline]
fn lf_le_dlo(a1: i128, b1: i128, a2: i128, b2: i128, dn: i128, dd: i128) -> bool {
    a1 <= a2 && a1 * dn + b1 * dd <= a2 * dn + b2 * dd
}

#[inline]
fn lf_passes(a: i128, b: i128, dn: i128, dd: i128) -> bool {
    a <= DP_SCALE && a * dn + b * dd <= DP_SCALE * dn
}

#[inline]
fn count_le(seq: &[usize], w: usize) -> usize {
    seq.iter().filter(|&&x| x <= w).count()
}

#[inline]
fn count_le_take(seq: &[usize], k: usize, w: usize) -> usize {
    seq.iter().take(k).filter(|&&x| x <= w).count()
}

fn build_n_odd(seq: &[usize], a_lim: usize) -> Vec<usize> {
    let n_slots = if a_lim >= 3 { (a_lim - 3) / 2 + 1 } else { 0 };
    let mut n_odd = Vec::with_capacity(n_slots);
    let mut w = 3usize;
    while w <= a_lim {
        let kw = count_le(seq, w);
        let nw = if kw == 0 {
            0
        } else if w <= 5 {
            1usize << (kw - 1)
        } else {
            let mut s_prev = 0usize;
            let u_max = w - 4;
            let mut u = 3usize;
            while u <= u_max {
                s_prev += n_odd[(u - 3) / 2];
                u += 2;
            }
            let cap = 1usize << (kw - 1);
            cap * (1 + s_prev).min(cap)
        };
        n_odd.push(nw);
        w += 2;
    }
    n_odd
}

#[inline]
fn get_n_odd(n_odd: &[usize], u: usize) -> usize {
    if u >= 3 && u % 2 == 1 {
        let idx = (u - 3) / 2;
        if idx < n_odd.len() {
            return n_odd[idx];
        }
    }
    0
}

fn sum_layers_go(seq: &[usize], k_lo: usize) -> (i128, i128) {
    let mut aa = 0i128;
    let mut ab = 0i128;
    for (idx, &sk) in seq.iter().enumerate() {
        let k = idx + 1;
        if k >= k_lo + 1 {
            let num_new = if k == 1 { 1i128 } else { 1i128 << (k - 2) };
            aa += num_new * w_scaled_a(sk);
            ab += num_new * w_scaled_b(sk);
        }
    }
    (aa, ab)
}

fn a_coeff_gen(seq: &[usize], a_lim: usize, j: usize) -> (i128, i128) {
    let s1 = seq[0];
    let thresh = j + s1;
    let k_lo = count_le(seq, thresh);
    let (base_a, base_b) = if k_lo >= 1 && thresh <= a_lim {
        let m35 = count_le_take(seq, k_lo, 5);
        let avail_lo = ((1i128 << (k_lo - 1)) - (m35 as i128)).max(0);
        (avail_lo * w_scaled_a(thresh), avail_lo * w_scaled_b(thresh))
    } else {
        (0, 0)
    };
    let (la, lb) = sum_layers_go(seq, k_lo);
    (base_a + la, base_b + lb)
}

fn a_coeff_333(seq: &[usize], a_lim: usize, j: usize) -> (i128, i128) {
    let thresh = j + 3;
    let k_lo = 3usize.max(count_le(seq, thresh));
    let (base_a, base_b) = if thresh <= a_lim {
        let avail_lo = ((1i128 << (k_lo - 1)) - 4).max(0);
        (avail_lo * w_scaled_a(thresh), avail_lo * w_scaled_b(thresh))
    } else {
        (0, 0)
    };
    let (la, lb) = sum_layers_go(seq, k_lo);
    (base_a + la, base_b + lb)
}

fn build_coset_table(
    seq: &[usize],
    n_odd: &[usize],
    a_lim: usize,
    s1: usize,
    g_set: &[usize],
) -> Vec<(usize, i128, i128)> {
    let mut tbl = Vec::new();
    let mut s = 3usize;
    while s <= a_lim {
        let kw = count_le(seq, s);
        if kw == 0 {
            tbl.push((s, 0, 0));
        } else {
            let non_g: usize = if s >= s1 + 4 {
                (4..=s - s1)
                    .step_by(2)
                    .filter(|j| !g_set.contains(j))
                    .map(|j| get_n_odd(n_odd, s - j))
                    .sum()
            } else {
                0
            };
            let mk = (1 + non_g).min(1usize << (kw - 1)) as i128;
            tbl.push((s, mk * w_scaled_a(s), mk * w_scaled_b(s)));
        }
        s += 2;
    }
    tbl
}

#[inline]
fn best_coset(tbl: &[(usize, i128, i128)], lo_s: usize) -> (i128, i128) {
    let mut ma = 0i128;
    let mut mb = 0i128;
    for &(s, a, b) in tbl {
        if s >= lo_s {
            if a > ma {
                ma = a;
            }
            if b > mb {
                mb = b;
            }
        }
    }
    (ma, mb)
}

pub fn check_seq_333(a_lim: usize, seq: &[usize], dn: i128, dd: i128) -> bool {
    let r = seq.len();
    let base_a = 5 * w_scaled_a(4);
    let base_b = 7 * w_scaled_a(3);
    if r == 3 {
        return lf_passes(base_a, base_b, dn, dd);
    }
    if seq[3] <= 9 {
        return false;
    }
    let n_odd = build_n_odd(seq, a_lim);
    let mut g_set = Vec::new();
    if a_lim >= 7 {
        for j in (4..=a_lim - 3).step_by(2) {
            let (aa, ab) = a_coeff_333(seq, a_lim, j);
            if lf_le_dlo(aa, ab, w_scaled_a(j), w_scaled_b(j), dn, dd) {
                g_set.push(j);
            }
        }
    }
    let tbl = build_coset_table(seq, &n_odd, a_lim, 3, &g_set);
    let mut tot_a = base_a;
    let mut tot_b = base_b;
    for &(j, cap) in &[(4usize, 3i128), (6, 12), (8, 12)] {
        if g_set.contains(&j) {
            let (aa, ab) = a_coeff_333(seq, a_lim, j);
            tot_a += cap * aa;
            tot_b += cap * ab;
        }
    }
    for (idx, &sk) in seq.iter().enumerate().skip(3) {
        let num_new = 1i128 << (idx - 1);
        let (ba, bb) = best_coset(&tbl, sk);
        tot_a += num_new * ba;
        tot_b += num_new * bb;
    }
    lf_passes(tot_a, tot_b, dn, dd)
}

pub fn check_seq_335(a_lim: usize, seq: &[usize], dn: i128, dd: i128) -> bool {
    let base_a = 37 * w_scaled_a(7);
    let base_b = 125 * w_scaled_a(7);
    if seq.len() == 3 {
        return lf_passes(base_a, base_b, dn, dd);
    }
    if seq[3] <= 11 {
        return false;
    }
    let n_odd = build_n_odd(seq, a_lim);
    let mut g_set = Vec::new();
    if a_lim >= 7 {
        for j in (4..=a_lim - 3).step_by(2) {
            let (aa, ab) = a_coeff_333(seq, a_lim, j);
            if lf_le_dlo(aa, ab, w_scaled_a(j), w_scaled_b(j), dn, dd) {
                g_set.push(j);
            }
        }
    }
    if !g_set.contains(&4) {
        return false;
    }
    let (a4, b4) = a_coeff_333(seq, a_lim, 4);
    if !lf_le_dlo(a4, b4, 5 * w_scaled_a(7), 13 * w_scaled_a(7), dn, dd) {
        return false;
    }
    let tbl = build_coset_table(seq, &n_odd, a_lim, 3, &g_set);
    let mut tot_a = base_a;
    let mut tot_b = base_b;
    for (idx, &sk) in seq.iter().enumerate().skip(3) {
        let num_new = 1i128 << (idx - 1);
        let (ba, bb) = best_coset(&tbl, sk);
        tot_a += num_new * ba;
        tot_b += num_new * bb;
    }
    lf_passes(tot_a, tot_b, dn, dd)
}

fn schur_kills(seq: &[usize], t_cap: u128, s1: usize, w0: usize, k: usize, t: usize, kw0: usize) -> bool {
    let r = seq.len();
    let lo_r = k.max(kw0).max(3);
    if lo_r > r {
        return false;
    }
    let lhs_pow = match (s1 as u128 * w0 as u128).checked_sub(1).and_then(|v| v.checked_pow(t as u32)) {
        Some(v) => v,
        None => return false,
    };
    let rhs = t_cap.saturating_mul((s1 as u128).pow((t - 1) as u32));
    let mut lhs = lhs_pow;
    for &w in &seq[(t + 1).min(r)..r] {
        match lhs.checked_mul(w as u128) {
            Some(v) => lhs = v,
            None => return false,
        }
    }
    lhs <= rhs
}

fn schur_cap_k(seq: &[usize], t_cap: Option<u128>, s1: usize, w0: usize, k: usize, kw0: usize) -> i128 {
    let max_cap = (1i128 << (k - 1)) - 1;
    let q_max = if k >= 2 {
        if let Some(tc) = t_cap {
            let mut found_t = None;
            for t in 1..k {
                if schur_kills(seq, tc, s1, w0, k, t, kw0) {
                    found_t = Some(t);
                    break;
                }
            }
            match found_t {
                Some(t) => (1i128 << (t - 1)) - 1,
                None => max_cap,
            }
        } else {
            max_cap
        }
    } else {
        max_cap
    };
    max_cap.min((1i128 << (k - 2)) + q_max)
}

pub fn check_seq_gen(a_lim: usize, seq: &[usize], dn: i128, dd: i128, t_cap: Option<u128>) -> bool {
    if seq.is_empty() {
        return true;
    }
    let s1 = seq[0];
    let n_odd = build_n_odd(seq, a_lim);
    let mut g_set = Vec::new();
    if a_lim >= s1 + 4 {
        for j in (4..=a_lim - s1).step_by(2) {
            let (aa, ab) = a_coeff_gen(seq, a_lim, j);
            if lf_le_dlo(aa, ab, w_scaled_a(j), w_scaled_b(j), dn, dd) {
                g_set.push(j);
            }
        }
    }
    let tbl = build_coset_table(seq, &n_odd, a_lim, s1, &g_set);
    let v_lo: Vec<(i128, i128)> = seq.iter().map(|&sk| best_coset(&tbl, sk)).collect();
    let mut tot_a_base = 0i128;
    let mut tot_b_base = 0i128;
    for (idx, &(ba, bb)) in v_lo.iter().enumerate() {
        let num_new = if idx == 0 { 1i128 } else { 1i128 << (idx - 1) };
        tot_a_base += num_new * ba;
        tot_b_base += num_new * bb;
    }
    if lf_passes(tot_a_base, tot_b_base, dn, dd) {
        return true;
    }
    if seq.len() <= 1 {
        return false;
    }
    let mut w0 = s1;
    while w0 + 1 <= a_lim {
        let kw0 = count_le(seq, w0);
        let mut hi_a = 0i128;
        let mut hi_b = 0i128;
        let mut caps = Vec::with_capacity(seq.len() - 1);
        let mut d_as = Vec::with_capacity(seq.len() - 1);
        let mut d_bs = Vec::with_capacity(seq.len() - 1);
        for idx in 1..seq.len() {
            let k = idx + 1;
            let sk = seq[idx];
            let (la, lb) = v_lo[idx];
            let num_new = 1i128 << (k - 2);
            let forced_s = sk.max(w0 + 2);
            let (ha, hb) = best_coset(&tbl, forced_s);
            hi_a += num_new * ha;
            hi_b += num_new * hb;
            d_as.push(0.max(la - ha));
            d_bs.push(0.max(lb - hb));
            caps.push(schur_cap_k(seq, t_cap, s1, w0, k, kw0));
        }
        let abel = |caps_l: &[i128], diffs_l: &[i128]| -> i128 {
            let mut smax = vec![0i128; diffs_l.len()];
            let mut cur = 0i128;
            for i in (0..diffs_l.len()).rev() {
                cur = cur.max(diffs_l[i]);
                smax[i] = cur;
            }
            let mut tot = 0i128;
            for i in 0..caps_l.len() {
                let nxt = if i + 1 < smax.len() { smax[i + 1] } else { 0 };
                tot += caps_l[i] * (smax[i] - nxt);
            }
            tot
        };
        if lf_passes(
            v_lo[0].0 + hi_a + abel(&caps, &d_as),
            v_lo[0].1 + hi_b + abel(&caps, &d_bs),
            dn,
            dd,
        ) {
            return true;
        }
        w0 += 2;
    }
    false
}

const DP30_SHIFT: usize = 30;
const DP30_SCALE: i128 = 1i128 << (DP30_SHIFT - 1);

#[inline]
fn w30_a(s: usize) -> i128 {
    if s <= DP30_SHIFT {
        1i128 << (DP30_SHIFT - s)
    } else {
        0
    }
}

#[inline]
fn w30_b(s: usize) -> i128 {
    (s as i128) * w30_a(s)
}

#[inline]
fn lf30_passes(a: i128, b: i128, dn: i128, dd: i128) -> bool {
    a <= DP30_SCALE && a * dn + b * dd <= DP30_SCALE * dn
}

/// Support-deduplicated `[3, 3, 3, w_3 >= 5, ...]` Riesz check:
/// Uses `riesz_T3_bound` (`O3 - E3 <= (5/8)δ + 7/4`, `|E3_4^+| <= 3`, `|E3_6^+| <= 12`, `|E3_8^+| <= 12`)
/// and deduplicates `O \ O3` against `E \ E3` using `universal_support_dedup_riesz_le`'s split map
/// (requiring `∑_{x ∈ K} wR(x) <= 2δ` so every `e ∈ (E \ E3)^+` cancels its entire fiber).
/// At layer `idx = 3`, `K_rem` and `supp(O \ O3)` have `<= 4` supports if `w_3 >= 11` (all `L3` cosets
/// have weight `<= 9 < w_3`), else `<= 5` supports (at least `{supp(h0), supp(h1), supp(h2)}` of weight 3 excluded).
pub fn check_seq_333_dedup(a_lim: usize, seq: &[usize], dn: i128, dd: i128) -> bool {
    if seq.len() < 4 || seq[0] != 3 || seq[1] != 3 || seq[2] != 3 || seq[3] < 5 {
        return false;
    }
    let mut rem_a = 0i128;
    let mut rem_b = 0i128;
    let mut sh_a = 0i128;
    let mut sh_b = 0i128;
    for (idx, &sk) in seq.iter().enumerate().skip(3) {
        let cnt = if idx == 3 && seq[3] < 11 {
            5i128
        } else {
            1i128 << (idx - 1)
        };
        rem_a += cnt * w30_a(sk);
        rem_b += cnt * w30_b(sk);
        for &(we, ecap) in &[(4usize, 3i128), (6, 12), (8, 12)] {
            if we + sk <= a_lim {
                sh_a += ecap * cnt * w30_a(we + sk);
                sh_b += ecap * cnt * w30_b(we + sk);
            }
        }
    }
    // Check ∑_{x ∈ K} wR(x) <= 2δ: K ∩ O3 has <= 4 supports of wt >= 3 (<= δ + 3),
    // so (δ + 3) + rem <= 2δ <=> rem + 3 <= δ.
    if !lf30_passes(rem_a, rem_b + 3 * DP30_SCALE, dn, dd) {
        return false;
    }
    let ta = (5i128 << 26) + rem_a + sh_a;
    let tb = (7i128 << 27) + rem_b + sh_b;
    lf30_passes(ta, tb, dn, dd)
}

/// Support-deduplicated `[3, 3, 5, w_3 >= 5, ...]` Riesz check:
/// Uses `riesz_335_V3_bound`:
/// - Case `E3_4 = ∅`: `∑_{O3} wR <= (37/64)δ + 125/64`, ZERO `E` pairs spent on `O3` (so no shift term!).
/// - Case `E3_4 ≠ ∅`: spend 1 pair `e_* ∈ E3_4^+` (`O3 - 2w(4) <= (1/2)δ + 7/4`), leaving only `e_*`'s
///   wt-4 shift on `supp(O \ O3)`.
pub fn check_seq_335_dedup(a_lim: usize, seq: &[usize], dn: i128, dd: i128) -> bool {
    if seq.len() < 4 || seq[0] != 3 || seq[1] != 3 || seq[2] != 5 || seq[3] < 5 {
        return false;
    }
    let mut rem_a = 0i128;
    let mut rem_b = 0i128;
    let mut sh4_a = 0i128;
    let mut sh4_b = 0i128;
    for (idx, &sk) in seq.iter().enumerate().skip(3) {
        let cnt_k = if idx == 3 && seq[3] < 13 {
            5i128
        } else {
            1i128 << (idx - 1)
        };
        let cnt_orem = if idx == 3 {
            if seq[3] >= 13 {
                4i128
            } else if seq[3] >= 7 {
                5i128
            } else {
                6i128
            }
        } else {
            1i128 << (idx - 1)
        };
        rem_a += cnt_k * w30_a(sk);
        rem_b += cnt_k * w30_b(sk);
        if 4 + sk <= a_lim {
            sh4_a += cnt_orem * w30_a(4 + sk);
            sh4_b += cnt_orem * w30_b(4 + sk);
        }
    }
    // Check ∑_{x ∈ K} wR(x) <= 2δ: K ∩ O3 ⊆ O3 has ∑ wR <= (5/8)δ + 9/4.
    let ka = (5i128 << 26) + rem_a;
    let kb = (9i128 << 27) + rem_b;
    if !(ka <= 2 * DP30_SCALE && ka * dn + kb * dd <= 2 * DP30_SCALE * dn) {
        return false;
    }
    let ta1 = (37i128 << 23) + rem_a;
    let tb1 = (125i128 << 23) + rem_b;
    let ta2 = (1i128 << 28) + rem_a + sh4_a;
    let tb2 = (7i128 << 27) + rem_b + sh4_b;
    lf30_passes(ta1, tb1, dn, dd) && lf30_passes(ta2, tb2, dn, dd)
}

pub fn check_seq_rr(n: usize, a: usize, s: &[usize], t_cap: Option<u128>) -> bool {
    let (dn, dd) = riesz_delta_lo(n).expect("missing rieszDelta for n");
    let (dn, dd) = (dn as i128, dd as i128);
    if s.len() >= 3 && s[0] == 3 && s[1] == 3 && s[2] == 3 {
        check_seq_333(a, s, dn, dd) || check_seq_333_dedup(a, s, dn, dd)
    } else if a >= 7 && s.len() >= 3 && s[0] == 3 && s[1] == 3 && s[2] == 5 {
        check_seq_335(a, s, dn, dd)
            || check_seq_335_dedup(a, s, dn, dd)
            || check_seq_gen(a, s, dn, dd, t_cap)
    } else {
        check_seq_gen(a, s, dn, dd, t_cap)
    }
}

#[allow(dead_code)]
pub fn find_scp_cap(n: usize, r: usize, a: usize, use_sc: bool) -> (u128, u128, u64) {
    find_scp_cap_mode(n, r, a, use_sc, false)
}

pub fn find_scp_cap_mode(
    n: usize,
    r: usize,
    a: usize,
    use_sc: bool,
    spec_cone: bool,
) -> (u128, u128, u64) {
    let n_odd = if a % 2 == 1 { a } else { a - 1 };
    let mut best_pure = 0u128;
    let mut leaves = 0u64;

    fn dfs_pure(
        n: usize,
        r: usize,
        a: usize,
        rem: usize,
        max_w: usize,
        sum_sf: usize,
        prod_sf: u128,
        spec_cone: bool,
        rev_s: &mut Vec<usize>,
        best_pure: &mut u128,
        leaves: &mut u64,
    ) {
        if rem == 0 {
            *leaves += 1;
            if sum_sf < a || prod_sf <= *best_pure {
                return;
            }
            let s: Vec<usize> = rev_s.iter().rev().copied().collect();
            if a % 2 == 1 && r >= 2 && s[r - 2] == a {
                return;
            }
            let pure_ok = if spec_cone {
                check_seq_spec_cone(n, a, &s, 0, false)
            } else {
                check_seq_scp(n, a, &s, 0, false)
            };
            if !pure_ok && !check_seq_rr(n, a, &s, None) && prod_sf > *best_pure {
                *best_pure = prod_sf;
            }
            return;
        }
        let max_poss = prod_sf.saturating_mul((max_w as u128).saturating_pow(rem as u32));
        if max_poss <= *best_pure || sum_sf + rem * max_w < a {
            return;
        }
        let mut w = max_w;
        while w >= 3 {
            rev_s.push(w);
            dfs_pure(
                n,
                r,
                a,
                rem - 1,
                w,
                sum_sf + w,
                prod_sf * w as u128,
                spec_cone,
                rev_s,
                best_pure,
                leaves,
            );
            rev_s.pop();
            if w <= 3 {
                break;
            }
            w -= 2;
        }
    }

    let mut rev_s = Vec::with_capacity(r);
    dfs_pure(
        n,
        r,
        a,
        r,
        n_odd,
        0,
        1,
        spec_cone,
        &mut rev_s,
        &mut best_pure,
        &mut leaves,
    );
    if !use_sc || best_pure == 0 {
        return (best_pure, best_pure, leaves);
    }

    let t_min_needed = (best_pure + 3) / 4;
    let mut cands_set = std::collections::BTreeSet::new();
    cands_set.insert(best_pure);
    let mut surv_ge: Vec<(u128, Vec<usize>)> = Vec::new();

    fn dfs_sc(
        n: usize,
        r: usize,
        a: usize,
        rem: usize,
        max_w: usize,
        sum_sf: usize,
        prod_sf: u128,
        t_min_needed: u128,
        best_pure: u128,
        spec_cone: bool,
        rev_s: &mut Vec<usize>,
        surv_ge: &mut Vec<(u128, Vec<usize>)>,
        cands_set: &mut std::collections::BTreeSet<u128>,
    ) {
        if rem == 0 {
            if sum_sf < a || prod_sf < t_min_needed {
                return;
            }
            let s: Vec<usize> = rev_s.iter().rev().copied().collect();
            if a % 2 == 1 && r >= 2 && s[r - 2] == a {
                return;
            }
            let pure_ok = if spec_cone {
                check_seq_spec_cone(n, a, &s, 0, false)
            } else {
                check_seq_scp(n, a, &s, 0, false)
            };
            if !pure_ok && !check_seq_rr(n, a, &s, None) {
                if prod_sf <= best_pure {
                    cands_set.insert(prod_sf);
                }
                surv_ge.push((prod_sf, s));
            }
            return;
        }
        let max_poss = prod_sf.saturating_mul((max_w as u128).saturating_pow(rem as u32));
        if max_poss < t_min_needed || sum_sf + rem * max_w < a {
            return;
        }
        let mut w = max_w;
        while w >= 3 {
            rev_s.push(w);
            dfs_sc(
                n,
                r,
                a,
                rem - 1,
                w,
                sum_sf + w,
                prod_sf * w as u128,
                t_min_needed,
                best_pure,
                spec_cone,
                rev_s,
                surv_ge,
                cands_set,
            );
            rev_s.pop();
            if w <= 3 {
                break;
            }
            w -= 2;
        }
    }

    dfs_sc(
        n,
        r,
        a,
        r,
        n_odd,
        0,
        1,
        t_min_needed,
        best_pure,
        spec_cone,
        &mut rev_s,
        &mut surv_ge,
        &mut cands_set,
    );
    // Exact integer binary search over T in [ceil(best_pure / 4), best_pure] since
    // `r6EigL`, `fischer_support_ok`, `cone_cert_holds`, and `schur_kills` are all monotone in `T`.
    let mut lo = (best_pure + 3) / 4;
    let mut hi = best_pure;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if surv_ge
            .iter()
            .filter(|(p, _)| *p > mid)
            .all(|(_, s)| {
                let sc_ok = if spec_cone {
                    check_seq_spec_cone(n, a, s, mid, true)
                } else {
                    check_seq_scp(n, a, s, mid, true)
                };
                sc_ok || check_seq_rr(n, a, s, Some(mid))
            })
        {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let best_sc = lo;
    (best_pure, best_sc, leaves)
}

#[allow(dead_code)]
pub fn compute_caps_parallel(
    ns: &[usize],
    r_lo: usize,
    r_hi: usize,
    use_sc: bool,
    workers: usize,
) -> BTreeMap<(usize, usize, usize), (u128, u128)> {
    compute_caps_parallel_mode(ns, r_lo, r_hi, use_sc, false, workers)
}

pub fn compute_caps_parallel_mode(
    ns: &[usize],
    r_lo: usize,
    r_hi: usize,
    use_sc: bool,
    spec_cone: bool,
    workers: usize,
) -> BTreeMap<(usize, usize, usize), (u128, u128)> {
    let mut jobs = Vec::new();
    for &n in ns {
        for r in r_lo..=r_hi {
            for a in (r + 1)..=n {
                jobs.push((n, r, a));
            }
        }
    }
    let w = workers.max(1).min(jobs.len().max(1));
    let mut results: Vec<Option<(usize, usize, usize, u128, u128)>> = vec![None; jobs.len()];
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let mutex = std::sync::Mutex::new(&mut results);
    thread::scope(|s| {
        for _ in 0..w {
            s.spawn(|| loop {
                let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= jobs.len() {
                    break;
                }
                let (n, r, a) = jobs[idx];
                let (p, sc, _) = find_scp_cap_mode(n, r, a, use_sc, spec_cone);
                let mut g = mutex.lock().unwrap();
                g[idx] = Some((n, r, a, p, sc));
            });
        }
    });
    let mut map = BTreeMap::new();
    for item in results.into_iter().flatten() {
        map.insert((item.0, item.1, item.2), (item.3, item.4));
    }
    map
}

fn parse_lean_sccap(txt: &str, ns: &[usize]) -> BTreeMap<(usize, usize, usize), u128> {
    let mut out = BTreeMap::new();
    for &n in ns {
        let marker = format!("def scCap{}", n);
        let part = txt.split(&marker).nth(1).unwrap().split("def ").next().unwrap();
        for line in part.lines() {
            let t = line.trim();
            if let Some(rest) = t.strip_prefix('|') {
                if let Some((r_str, rhs)) = rest.split_once("=> lookupCap a [") {
                    let r: usize = r_str.trim().parse().unwrap();
                    let list_str = rhs.split(']').next().unwrap();
                    let mut cur = list_str;
                    while let Some(p0) = cur.find('(') {
                        let p1 = cur[p0 + 1..].find(')').unwrap() + p0 + 1;
                        let parts: Vec<&str> = cur[p0 + 1..p1].split(',').collect();
                        let a: usize = parts[0].trim().parse().unwrap();
                        let cap: u128 = parts[1].trim().parse().unwrap();
                        out.insert((n, r, a), cap);
                        cur = &cur[p1 + 1..];
                    }
                }
            }
        }
    }
    out
}

pub fn emit_relation_caps_low_lean(
    caps: &BTreeMap<(usize, usize, usize), (u128, u128)>,
    ns: &[usize],
    r_lo: usize,
    r_hi: usize,
) -> String {
    let mut out = Vec::new();
    out.push("module".to_string());
    out.push(String::new());
    out.push("public import LonelyRunner.Sieve.RelationCaps".to_string());
    out.push("public import LonelyRunner.Sieve.RelationRankLow".to_string());
    out.push(String::new());
    out.push("@[expose] public section".to_string());
    out.push(String::new());
    out.push("/-!".to_string());
    out.push("# Lower-`k` Profile-Level SC/SCP Gram-Determinant Caps (`n = 13..16`, `k = 14..17`)".to_string());
    out.push(String::new());
    out.push("Generated deterministically by `tools/wbounds` (`lr-wbounds sc-caps`), reusing".to_string());
    out.push("`LonelyRunner.RelationCaps.checkCapRowRange` / `rankR_det_le_of_checkProfileSC`".to_string());
    out.push("and `rieszDelta_{thirteen..sixteen}_ge`.".to_string());
    out.push(String::new());
    out.push("All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,".to_string());
    out.push("zero `sorry`, zero `native_decide`, and zero warnings.".to_string());
    out.push("-/".to_string());
    out.push(String::new());
    out.push("namespace LonelyRunner.RelationCapsLow".to_string());
    out.push(String::new());
    out.push("open scoped BigOperators Matrix".to_string());
    out.push("open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.RelationCaps".to_string());
    out.push(String::new());

    for &n in ns {
        out.push(format!("def scCap{} (r a : ℕ) : ℕ :=", n));
        out.push("  match r with".to_string());
        let r_start = if n <= 14 { 3 } else { r_lo.max(4) };
        let r_end = r_hi.min(n - 1);
        for r in r_start..=r_end {
            let entries: Vec<String> = ((r + 1)..=n)
                .map(|a| format!("({}, {})", a, caps[&(n, r, a)].1))
                .collect();
            out.push(format!("  | {} => lookupCap a [{}]", r, entries.join(", ")));
        }
        out.push("  | _ => 0".to_string());
        out.push(String::new());
    }

    let riesz_names = |n: usize| -> (&'static str, u64, u64) {
        match n {
            13 => ("rieszDelta_thirteen_ge", 3097, 1000),
            14 => ("rieszDelta_fourteen_ge", 4066, 1000),
            15 => ("rieszDelta_fifteen_ge", 5137, 1000),
            16 => ("rieszDelta_sixteen_ge", 6308, 1000),
            _ => panic!("unsupported n={}", n),
        }
    };

    for &n in ns {
        let (rthm, dn, dd) = riesz_names(n);
        let r_start = if n <= 14 { 3 } else { r_lo.max(4) };
        let r_end = r_hi.min(n - 1);
        for r in r_start..=r_end {
            out.push(format!(
                "theorem scCap{}_r{}_ok : checkCapRowRange {} {} {} {} scCap{} = true := by decide +kernel",
                n, r, n, r, dn, dd, n
            ));
        }
        out.push(String::new());
        out.push(format!(
            "theorem checkProfileSC_scCap{} {{r a : ℕ}} (hrlo : {} ≤ r) (hrhi : r ≤ {}) (hra : r + 1 ≤ a) (han : a ≤ {}) :",
            n, r_start, r_end, n
        ));
        out.push(format!(
            "    checkProfileSC r a (scCap{} r a) {} {} = true := by",
            n, dn, dd
        ));
        let ors: Vec<String> = (r_start..=r_end).map(|r| format!("r = {}", r)).collect();
        out.push(format!("  have hcases : {} := by omega", ors.join(" ∨ ")));
        let rfls = vec!["rfl"; r_end - r_start + 1].join(" | ");
        out.push(format!("  rcases hcases with {}", rfls));
        for r in r_start..=r_end {
            out.push(format!("  · exact checkProfileSC_of_rowRange scCap{}_r{}_ok hra han", n, r));
        }
        out.push(String::new());
        out.push(format!(
            "/-- Unconditional Gram-determinant bound at `n = {}` for any greedy basis of rank `r ∈ {}..{}` and support `a ∈ r+1..{}`. -/",
            n, r_start, r_end, n
        ));
        out.push(format!(
            "theorem rankR_det_le_scCap{} {{a r : ℕ}} (hrlo : {} ≤ r) (hrhi : r ≤ {}) (hra : r + 1 ≤ a) (han : a ≤ {})",
            n, r_start, r_end, n
        ));
        out.push(format!("    {{v : Fin a → ℕ}} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)"));
        out.push(format!("    (hriesz : rieszDelta {} <", n));
        out.push("      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),".to_string());
        out.push(format!("        (rieszDelta {} + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -", n));
        out.push("      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),".to_string());
        out.push(format!("        (rieszDelta {} + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x))", n));
        out.push("    {h : Fin r → Fin a → ℤ}".to_string());
        out.push("    (hh_O : ∀ k : Fin r, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))".to_string());
        out.push("    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))".to_string());
        out.push("    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))".to_string());
        out.push("    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),".to_string());
        out.push("      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k)))".to_string());
        out.push("    (hh_greedy : ∀ (j : Fin r) (x : Fin a → ℤ),".to_string());
        out.push("      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →".to_string());
        out.push("      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →".to_string());
        out.push("      l1Weight (h j) ≤ l1Weight x)".to_string());
        out.push("    (hh_full : ∀ i : Fin a, ∃ k : Fin r, h k i ≠ 0) :".to_string());
        out.push("    ∃ (b : Fin r → Fin a → ℤ),".to_string());
        out.push("      LinearIndependent ℝ (fun k => vecR (b k)) ∧".to_string());
        out.push("      (∀ k : Fin r, ∑ i : Fin a, b k i * (v i : ℤ) = 0) ∧".to_string());
        out.push("      Submodule.span ℝ (Set.range fun k => vecR (b k)) =".to_string());
        out.push("        Submodule.span ℝ (Set.range fun k => vecR (h k)) ∧".to_string());
        out.push(format!("      (gramMat (fun k => vecR (b k))).det ≤ (scCap{} r a : ℝ) := by", n));
        out.push("  exact rankR_profile_det_le_of_check (by omega) hra (by omega) (by omega)".to_string());
        out.push(format!("    (checkProfileSC_scCap{} hrlo hrhi hra han)", n));
        out.push(format!("    (by have h := {}; push_cast at h; exact h)", rthm));
        out.push("    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full".to_string());
        out.push(String::new());
    }

    out.push("end LonelyRunner.RelationCapsLow".to_string());
    out.push(String::new());
    out.join("\n")
}

pub fn run_cli(args: &[String]) {
    let mut ns = Vec::new();
    let mut r_lo = 3usize;
    let mut r_hi = 11usize;
    let mut workers = 6usize;
    let mut use_sc = true;
    let mut spec_cone = false;
    let mut verify_against: Option<String> = None;
    let mut emit_lean_path: Option<String> = None;
    let mut out_json_path: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--n" => {
                i += 1;
                while i < args.len() && !args[i].starts_with("--") {
                    ns.push(args[i].parse().unwrap());
                    i += 1;
                }
            }
            "--r-range" => {
                r_lo = args[i + 1].parse().unwrap();
                r_hi = args[i + 2].parse().unwrap();
                i += 3;
            }
            "--workers" => {
                workers = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--no-sc" => {
                use_sc = false;
                i += 1;
            }
            "--spec-cone" => {
                spec_cone = true;
                i += 1;
            }
            "--verify-against" => {
                verify_against = Some(args[i + 1].clone());
                i += 2;
            }
            "--emit-lean" => {
                emit_lean_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--out-json" => {
                out_json_path = Some(args[i + 1].clone());
                i += 2;
            }
            other => panic!("Unknown arg for sc-caps: {}", other),
        }
    }
    if ns.is_empty() {
        ns = vec![17, 18, 19, 20];
    }

    let t0 = Instant::now();
    let caps = compute_caps_parallel_mode(&ns, r_lo, r_hi, use_sc, spec_cone, workers);
    eprintln!(
        "[sc-caps] Computed {} (n, r, a) caps across n={:?}, r={}..{} (spec_cone={}) in {:.4}s (workers={})",
        caps.len(),
        ns,
        r_lo,
        r_hi,
        spec_cone,
        t0.elapsed().as_secs_f64(),
        workers
    );

    if let Some(ref lean_path) = verify_against {
        let txt = fs::read_to_string(Path::new(lean_path)).unwrap();
        let ref_caps = parse_lean_sccap(&txt, &ns);
        for (&(n, r, a), &expected_sc) in &ref_caps {
            let (_, got_sc) = caps[&(n, r, a)];
            assert_eq!(
                got_sc, expected_sc,
                "scCap mismatch at (n={}, r={}, a={}): got {}, expected {}",
                n, r, a, got_sc, expected_sc
            );
        }
        eprintln!(
            "[sc-caps] Verified 100% exact match across {} entries against {}",
            ref_caps.len(),
            lean_path
        );
    }

    if let Some(ref out_path) = emit_lean_path {
        let src = emit_relation_caps_low_lean(&caps, &ns, r_lo, r_hi);
        let lines = src.lines().count();
        fs::write(out_path, src).unwrap();
        eprintln!("[sc-caps] Wrote {} ({} lines)", out_path, lines);
    }

    if let Some(ref json_path) = out_json_path {
        let mut by_n: BTreeMap<usize, Vec<JsonValue>> = BTreeMap::new();
        for (&(n, r, a), &(pure_cap, sc_cap)) in &caps {
            by_n.entry(n).or_default().push(JsonValue::Object(vec![
                ("r".into(), JsonValue::Int(r as i128)),
                ("a".into(), JsonValue::Int(a as i128)),
                ("pure".into(), JsonValue::Int(pure_cap as i128)),
                ("sc".into(), JsonValue::Int(sc_cap as i128)),
            ]));
        }
        let caps_obj = JsonValue::Object(
            by_n.into_iter()
                .map(|(n, rows)| (n.to_string(), JsonValue::Array(rows)))
                .collect(),
        );
        let root = JsonValue::Object(vec![
            (
                "algo".into(),
                JsonValue::Str(if spec_cone {
                    "RelationCapsSpecCone Theorem 3C (Fischer + Spectral-Cone |S|=3,5 + RelationRank DP)".into()
                } else {
                    "RelationCaps SCP + RelationRank DP (333 + Gen + SchurCapK)".into()
                }),
            ),
            ("caps".into(), caps_obj),
        ]);
        if let Some(parent) = Path::new(json_path).parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).unwrap();
            }
        }
        let f = fs::File::create(json_path).unwrap();
        let mut bw = BufWriter::new(f);
        write_json_compact(&mut bw, &root).unwrap();
        eprintln!("[sc-caps] Wrote {}", json_path);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_max_w3_codim2_exact_values() {
        // Verified values from BREAKTHROUGH_RESEARCH_MATH.md §C BT#4b:
        // a = 7..12 -> 12, 20, 35, 56, 84, 120
        let expected = [(7, 12u128), (8, 20), (9, 35), (10, 56), (11, 84), (12, 120)];
        for (a, exp) in expected {
            assert_eq!(max_w3_codim2(a), exp, "max_w3_codim2({})", a);
            assert!(
                subspace_odd_wt_cap_c2(a, 2, 3) <= exp,
                "subspace_odd_wt_cap_c2({}, 2, 3) should be <= {}",
                a,
                exp
            );
            assert_eq!(subspace_odd_wt_cap_c2(a, 2, 3), exp);
        }
    }

    #[test]
    fn test_spec_cone_audit_targets() {
        // Verify Theorem 3C (--spec-cone) matches or strictly beats every target in
        // ideas/AUDIT_campaign_a_5_10_nats.md §3.3 and strictly dominates baseline scCap.
        let targets: &[(usize, usize, usize, u128)] = &[
            (17, 6, 11, 34190),
            (17, 6, 12, 35937),
            (17, 7, 10, 371829),
            (17, 7, 11, 454458),
            (18, 6, 11, 29413),
            (18, 6, 12, 35937),
            (18, 7, 10, 307707),
            (18, 7, 11, 376087),
            (18, 8, 13, 17852337),
            (19, 6, 11, 27698),
            (19, 6, 12, 34151),
            (19, 7, 10, 298371),
            (19, 7, 11, 371829),
            (19, 8, 10, 2686337),
            (20, 6, 11, 24798),
            (20, 6, 12, 32185),
            (20, 7, 10, 298371),
            (20, 7, 11, 371829),
            (20, 8, 10, 2685333),
        ];
        for &(n, r, a, target) in targets {
            let (_, base_sc, _) = find_scp_cap_mode(n, r, a, true, false);
            let (_, cone_sc, _) = find_scp_cap_mode(n, r, a, true, true);
            assert!(
                cone_sc <= target,
                "SpecCone cap at ({},{},{}) = {} exceeds audit target {}",
                n,
                r,
                a,
                cone_sc,
                target
            );
            assert!(
                cone_sc <= base_sc,
                "SpecCone cap at ({},{},{}) = {} exceeds baseline {}",
                n,
                r,
                a,
                cone_sc,
                base_sc
            );
        }
    }
}
