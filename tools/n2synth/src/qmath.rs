//! Fast checked-i128 `Q` rational math with transparent `BigRat` overflow fallback,
//! exact Wave N2 kernel checkers, quartic tangents, Taylor exp bounds, and float estimators.

use crate::bigint::{gcd_u128, BigRat, BigUint};
use crate::types::{ColoopWfCell, CoupledD1CellQ, CoupledJ2CellQ, CoupledJ3D2CellQ, RppN3Sjm3WfCell};
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::sync::OnceLock;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Q {
    pub n: i128,
    pub d: i128,
}

#[derive(Clone, Debug)]
pub struct Tang {
    pub a: Q,
    pub b: Q,
    pub a_big: BigRat,
    pub b_big: BigRat,
    pub af: f64,
    pub bf: f64,
}

#[inline]
fn div_i128_by_u128(n: i128, g: u128) -> i128 {
    if g == 1 {
        return n;
    }
    let nu = n.unsigned_abs();
    let q = if nu <= u64::MAX as u128 {
        ((nu as u64) / (g as u64)) as u128
    } else {
        nu / g
    };
    if n < 0 { -(q as i128) } else { q as i128 }
}

#[inline]
fn div_pos_i128_by_u128(d: i128, g: u128) -> i128 {
    if g == 1 {
        return d;
    }
    let du = d as u128;
    if du <= u64::MAX as u128 {
        ((du as u64) / (g as u64)) as i128
    } else {
        (du / g) as i128
    }
}

#[inline]
pub fn q_new(n: i128, d: i128) -> Option<Q> {
    if d == 0 {
        return None;
    }
    if n == 0 {
        return Some(Q { n: 0, d: 1 });
    }
    if d == 1 {
        return Some(Q { n, d: 1 });
    }
    let (nn, dd) = if d < 0 {
        (n.checked_neg()?, d.checked_neg()?)
    } else {
        (n, d)
    };
    if dd == 1 {
        return Some(Q { n: nn, d: 1 });
    }
    let g = gcd_u128(nn.unsigned_abs(), dd as u128);
    if g == 1 {
        Some(Q { n: nn, d: dd })
    } else {
        Some(Q {
            n: div_i128_by_u128(nn, g),
            d: div_pos_i128_by_u128(dd, g),
        })
    }
}

#[inline]
pub fn q_int(v: i128) -> Q {
    Q { n: v, d: 1 }
}

#[inline]
pub fn q_half() -> Q {
    Q { n: 1, d: 2 }
}

#[inline]
pub fn q_zero() -> Q {
    Q { n: 0, d: 1 }
}

#[inline]
pub fn q_one() -> Q {
    Q { n: 1, d: 1 }
}

#[inline]
fn i128_to_f64(v: i128) -> f64 {
    if v >= i64::MIN as i128 && v <= i64::MAX as i128 {
        (v as i64) as f64
    } else {
        v as f64
    }
}

#[inline]
pub fn q_f64(q: Q) -> f64 {
    i128_to_f64(q.n) / i128_to_f64(q.d)
}

#[inline]
fn q_half_mul(k: i32) -> Q {
    let ki = k as i128;
    if ki & 1 == 0 {
        Q { n: ki >> 1, d: 1 }
    } else {
        Q { n: ki, d: 2 }
    }
}

pub fn q_from_big(r: &BigRat) -> Option<Q> {
    let nu = r.num.to_u128()?;
    let du = r.den.to_u128()?;
    if nu > (i128::MAX as u128) || du > (i128::MAX as u128) {
        return None;
    }
    let n = if r.neg { -(nu as i128) } else { nu as i128 };
    Some(Q { n, d: du as i128 })
}

#[inline]
pub fn q_add(a: Q, b: Q) -> Option<Q> {
    if a.n == 0 {
        return Some(b);
    }
    if b.n == 0 {
        return Some(a);
    }
    if a.d == b.d {
        let num = a.n.checked_add(b.n)?;
        if a.d == 1 {
            return Some(Q { n: num, d: 1 });
        }
        return q_new(num, a.d);
    }
    if a.d == 1 {
        let num = a.n.checked_mul(b.d)?.checked_add(b.n)?;
        return Some(if num == 0 { q_zero() } else { Q { n: num, d: b.d } });
    }
    if b.d == 1 {
        let num = b.n.checked_mul(a.d)?.checked_add(a.n)?;
        return Some(if num == 0 { q_zero() } else { Q { n: num, d: a.d } });
    }
    let g = gcd_u128(a.d as u128, b.d as u128);
    if g == 1 {
        let num = a.n.checked_mul(b.d)?.checked_add(b.n.checked_mul(a.d)?)?;
        if num == 0 {
            return Some(q_zero());
        }
        let den = a.d.checked_mul(b.d)?;
        return Some(Q { n: num, d: den });
    }
    let ad = div_pos_i128_by_u128(a.d, g);
    let bd = div_pos_i128_by_u128(b.d, g);
    let num = a.n.checked_mul(bd)?.checked_add(b.n.checked_mul(ad)?)?;
    if num == 0 {
        return Some(q_zero());
    }
    let g2 = gcd_u128(num.unsigned_abs(), g);
    let num_r = div_i128_by_u128(num, g2);
    let den_r = div_pos_i128_by_u128(a.d, g2).checked_mul(bd)?;
    Some(Q { n: num_r, d: den_r })
}

#[inline]
pub fn q_sub(a: Q, b: Q) -> Option<Q> {
    if b.n == 0 {
        return Some(a);
    }
    q_add(a, Q { n: b.n.checked_neg()?, d: b.d })
}

#[inline]
pub fn q_mul(a: Q, b: Q) -> Option<Q> {
    if a.n == 0 || b.n == 0 {
        return Some(q_zero());
    }
    if a.d == 1 && b.d == 1 {
        return Some(Q {
            n: a.n.checked_mul(b.n)?,
            d: 1,
        });
    }
    let g1 = if b.d == 1 { 1 } else { gcd_u128(a.n.unsigned_abs(), b.d as u128) };
    let g2 = if a.d == 1 { 1 } else { gcd_u128(b.n.unsigned_abs(), a.d as u128) };
    let num = div_i128_by_u128(a.n, g1).checked_mul(div_i128_by_u128(b.n, g2))?;
    let den = div_pos_i128_by_u128(a.d, g2).checked_mul(div_pos_i128_by_u128(b.d, g1))?;
    Some(Q { n: num, d: den })
}

#[inline]
pub fn q_div(a: Q, b: Q) -> Option<Q> {
    if b.n == 0 {
        return None;
    }
    let inv = if b.n < 0 {
        Q {
            n: b.d.checked_neg()?,
            d: b.n.checked_neg()?,
        }
    } else {
        Q { n: b.d, d: b.n }
    };
    q_mul(a, inv)
}

#[inline]
pub fn q_sq(a: Q) -> Option<Q> {
    if a.n == 0 {
        return Some(q_zero());
    }
    Some(Q {
        n: a.n.checked_mul(a.n)?,
        d: a.d.checked_mul(a.d)?,
    })
}

#[inline]
pub fn q_le(a: Q, b: Q) -> Option<bool> {
    if a.d == b.d {
        return Some(a.n <= b.n);
    }
    if (a.n < 0) != (b.n < 0) {
        return Some(a.n < 0);
    }
    if let (Some(lhs), Some(rhs)) = (a.n.checked_mul(b.d), b.n.checked_mul(a.d)) {
        return Some(lhs <= rhs);
    }
    let g = gcd_u128(a.d as u128, b.d as u128);
    let lhs = a.n.checked_mul(div_pos_i128_by_u128(b.d, g))?;
    let rhs = b.n.checked_mul(div_pos_i128_by_u128(a.d, g))?;
    Some(lhs <= rhs)
}

#[inline]
pub fn q_lt(a: Q, b: Q) -> Option<bool> {
    if a.d == b.d {
        return Some(a.n < b.n);
    }
    if (a.n < 0) != (b.n < 0) {
        return Some(a.n < 0);
    }
    if let (Some(lhs), Some(rhs)) = (a.n.checked_mul(b.d), b.n.checked_mul(a.d)) {
        return Some(lhs < rhs);
    }
    let g = gcd_u128(a.d as u128, b.d as u128);
    let lhs = a.n.checked_mul(div_pos_i128_by_u128(b.d, g))?;
    let rhs = b.n.checked_mul(div_pos_i128_by_u128(a.d, g))?;
    Some(lhs < rhs)
}

#[inline]
pub fn q_min(a: Q, b: Q) -> Option<Q> {
    Some(if q_le(a, b)? { a } else { b })
}

#[inline]
pub fn q_max(a: Q, b: Q) -> Option<Q> {
    Some(if q_le(a, b)? { b } else { a })
}

/// Checks `a * b * c <= rhs` without GCD when intermediate products fit in `i128`.
#[inline]
fn q_mul3_le(a: Q, b: Q, c: Q, rhs: Q) -> Option<bool> {
    if let (Some(ab_n), Some(ab_d)) = (a.n.checked_mul(b.n), a.d.checked_mul(b.d)) {
        if let (Some(abc_n), Some(abc_d)) = (ab_n.checked_mul(c.n), ab_d.checked_mul(c.d)) {
            if let (Some(lhs), Some(r)) = (abc_n.checked_mul(rhs.d), rhs.n.checked_mul(abc_d)) {
                return Some(lhs <= r);
            }
        }
    }
    q_le(q_mul(q_mul(a, b)?, c)?, rhs)
}

/// Checks `lhs < a * b * c` without GCD when intermediate products fit in `i128`.
#[inline]
fn q_lt_mul3(lhs: Q, a: Q, b: Q, c: Q) -> Option<bool> {
    if let (Some(ab_n), Some(ab_d)) = (a.n.checked_mul(b.n), a.d.checked_mul(b.d)) {
        if let (Some(abc_n), Some(abc_d)) = (ab_n.checked_mul(c.n), ab_d.checked_mul(c.d)) {
            if let (Some(l), Some(r)) = (lhs.n.checked_mul(abc_d), abc_n.checked_mul(lhs.d)) {
                return Some(l < r);
            }
        }
    }
    q_lt(lhs, q_mul(q_mul(a, b)?, c)?)
}

/// Exact 1D lower envelope of the 30 tangent lines `af + bf * u` for `u >= 0`.
struct TangEnvSeg {
    u_start: f64,
    af: f64,
    bf: f64,
    orig_idx: usize,
}

static TANG_ENV: OnceLock<Vec<TangEnvSeg>> = OnceLock::new();

fn get_tang_env() -> &'static [TangEnvSeg] {
    TANG_ENV.get_or_init(|| {
        let tangs = get_tangents();
        let mut lines: Vec<(usize, f64, f64)> = tangs
            .iter()
            .enumerate()
            .map(|(i, t)| (i, t.af, t.bf))
            .collect();
        // Sort by decreasing slope bf, then increasing intercept af
        lines.sort_by(|x, y| {
            y.2.total_cmp(&x.2).then_with(|| x.1.total_cmp(&y.1))
        });
        let mut hull: Vec<TangEnvSeg> = Vec::with_capacity(lines.len());
        for (idx, a, b) in lines {
            if let Some(last) = hull.last() {
                if (last.bf - b).abs() < 1e-15 {
                    continue; // same slope, higher or equal intercept
                }
            }
            let mut u_start = 0.0_f64;
            while let Some(last) = hull.last() {
                let u_int = (a - last.af) / (last.bf - b);
                if u_int <= last.u_start {
                    hull.pop();
                } else {
                    u_start = u_int;
                    break;
                }
            }
            hull.push(TangEnvSeg {
                u_start: u_start.max(0.0),
                af: a,
                bf: b,
                orig_idx: idx,
            });
        }
        hull
    })
}

#[inline]
fn lookup_tang_env(u: f64) -> &'static TangEnvSeg {
    let env = get_tang_env();
    // Binary search for largest index with env[i].u_start <= u
    let mut lo = 0usize;
    let mut hi = env.len();
    while lo + 1 < hi {
        let mid = (lo + hi) >> 1;
        if env[mid].u_start <= u {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    &env[lo]
}

static TANGENTS: OnceLock<Vec<Tang>> = OnceLock::new();

pub fn get_tangents() -> &'static [Tang] {
    TANGENTS.get_or_init(|| {
        let t0_list: &[(i128, i128)] = &[
            (70, 100), (66, 100), (74, 100), (62, 100), (78, 100),
            (68, 100), (72, 100), (64, 100), (76, 100), (80, 100),
            (60, 100), (82, 100), (84, 100), (86, 100), (88, 100),
            (90, 100), (93, 100), (96, 100), (1, 1),
            (56, 100), (52, 100), (48, 100), (42, 100), (36, 100),
            (30, 100), (24, 100), (18, 100), (12, 100), (6, 100), (2, 100),
        ];
        let mut out = Vec::with_capacity(t0_list.len());
        for &(tn, td) in t0_list {
            let g = gcd_u128(tn as u128, td as u128) as i128;
            let p = BigUint::from_u64((tn / g) as u64);
            let q = BigUint::from_u64((td / g) as u64);
            // a_ex = (8 q^2 + 14 p q + 6 p^2) / (q * (8 q + 7 p))
            let q2 = q.mul(&q);
            let pq = p.mul(&q);
            let p2 = p.mul(&p);
            let lin = q.mul_u64(8).add(&p.mul_u64(7));
            let a_num_ex = q2.mul_u64(8).add(&pq.mul_u64(14)).add(&p2.mul_u64(6));
            let a_den_ex = q.mul(&lin);
            let a_ex = BigRat::from_big(false, a_num_ex.clone(), a_den_ex.clone());
            let mut a_q = BigRat::from_f64_ceil(a_ex.to_f64(), 2000);
            while a_q < a_ex {
                a_q = a_q.add(&BigRat::from_i128(1, 2000));
            }
            // b_ex = (q + p)^2 * q^6 / (p^7 * (8 q + 7 p))
            let qp = q.add(&p);
            let b_num_ex = qp.mul(&qp).mul(&q.pow(6));
            let b_den_ex = p.pow(7).mul(&lin);
            let b_ex = BigRat::from_big(false, b_num_ex, b_den_ex);
            let bf_ex = b_ex.to_f64();
            let b_den_c: i128 = if bf_ex < 20.0 {
                2000
            } else if bf_ex < 500.0 {
                50
            } else {
                1
            };
            let mut b_q = BigRat::from_f64_ceil(bf_ex, b_den_c);
            while b_q < b_ex {
                b_q = b_q.add(&BigRat::from_i128(1, b_den_c));
            }
            let aq = q_from_big(&a_q).expect("tangent a fits i128");
            let bq = q_from_big(&b_q).expect("tangent b fits i128");
            out.push(Tang {
                a: aq,
                b: bq,
                a_big: a_q,
                b_big: b_q,
                af: q_f64(aq),
                bf: q_f64(bq),
            });
        }
        out
    })
}

#[inline]
pub fn quad_max_on_f(alpha: f64, b_slope: f64, rho: f64, c_slope: f64, lo: f64, hi: f64) -> f64 {
    let v_lo = (alpha + b_slope * lo) * (rho - c_slope * lo);
    let v_hi = (alpha + b_slope * hi) * (rho - c_slope * hi);
    if c_slope <= 0.0 || b_slope <= 0.0 {
        return v_lo.max(v_hi);
    }
    let x_star = (b_slope * rho - alpha * c_slope) / (2.0 * b_slope * c_slope);
    let x_clamp = x_star.clamp(lo, hi);
    let v_c = (alpha + b_slope * x_clamp) * (rho - c_slope * x_clamp);
    v_lo.max(v_hi).max(v_c)
}

fn quad_max_on_q(alpha: Q, b_slope: Q, rho: Q, c_slope: Q, lo: Q, hi: Q) -> Option<Q> {
    let v_lo = q_mul(q_add(alpha, q_mul(b_slope, lo)?)?, q_sub(rho, q_mul(c_slope, lo)?)?)?;
    let v_hi = q_mul(q_add(alpha, q_mul(b_slope, hi)?)?, q_sub(rho, q_mul(c_slope, hi)?)?)?;
    if c_slope.n <= 0 || b_slope.n <= 0 {
        return q_max(v_lo, v_hi);
    }
    let num = q_sub(q_mul(b_slope, rho)?, q_mul(alpha, c_slope)?)?;
    let den = q_mul(q_mul(q_int(2), b_slope)?, c_slope)?;
    let x_star = q_div(num, den)?;
    let x_clamp = q_max(lo, q_min(hi, x_star)?)?;
    let v_c = q_mul(
        q_add(alpha, q_mul(b_slope, x_clamp)?)?,
        q_sub(rho, q_mul(c_slope, x_clamp)?)?,
    )?;
    q_max(q_max(v_lo, v_hi)?, v_c)
}

fn quad_max_on_big(
    alpha: &BigRat,
    b_slope: &BigRat,
    rho: &BigRat,
    c_slope: &BigRat,
    lo: &BigRat,
    hi: &BigRat,
) -> BigRat {
    let eval = |x: &BigRat| alpha.add(&b_slope.mul(x)).mul(&rho.sub(&c_slope.mul(x)));
    let v_lo = eval(lo);
    let v_hi = eval(hi);
    let best = if v_lo >= v_hi { v_lo } else { v_hi };
    if !c_slope.is_pos() || !b_slope.is_pos() {
        return best;
    }
    let num = b_slope.mul(rho).sub(&alpha.mul(c_slope));
    let den = BigRat::from_int(2).mul(b_slope).mul(c_slope);
    let x_star = num.div(&den);
    if &x_star > lo && &x_star < hi {
        let v_c = eval(&x_star);
        if v_c > best { v_c } else { best }
    } else {
        best
    }
}

#[inline]
fn check_tang_edge_q_r4(
    tangs: &[Tang],
    has_k0: bool,
    k: i32,
    r2_4: Q,
    r2_4_f: f64,
    w_hi: Q,
    h_up: Q,
    rhs_sq: Q,
) -> Option<bool> {
    if k == 0 {
        return Some(true);
    }
    let h_up_f = q_f64(h_up);
    let rhs_f = q_f64(rhs_sq);
    let kf = k as f64;
    if r2_4_f * (2.0 * kf) * h_up_f <= rhs_f * 1.000001 {
        if q_mul3_le(r2_4, q_int(2 * (k as i128)), h_up, rhs_sq)? {
            return Some(true);
        }
    }
    if has_k0 && k == 1 {
        return q_mul3_le(r2_4, q_int(2), h_up, rhs_sq);
    }
    let w_rem = q_max(q_zero(), q_sub(w_hi, q_half())?)?;
    let w_hi_f = q_f64(w_hi);
    let w_rem_f = q_f64(w_rem);
    let km1 = (k - 1) as i128;
    let ki = k as i128;

    // O(log 30) lower-envelope lookup finds the optimal tangent immediately!
    let u = if has_k0 {
        w_rem_f / (kf - 1.0)
    } else {
        w_hi_f / kf
    };
    let best_seg = lookup_tang_env(u);
    let best_q_f = if has_k0 {
        2.0 + (kf - 1.0) * best_seg.af + best_seg.bf * w_rem_f
    } else {
        kf * best_seg.af + best_seg.bf * w_hi_f
    };
    if r2_4_f * best_q_f * h_up_f > rhs_f * 1.000001 {
        return Some(false);
    }
    // Check optimal tangent first
    let t_best = &tangs[best_seg.orig_idx];
    let q_up_best = if has_k0 {
        q_add(
            q_add(q_int(2), q_mul(q_int(km1), t_best.a)?)?,
            q_mul(t_best.b, w_rem)?,
        )?
    } else {
        q_add(q_mul(q_int(ki), t_best.a)?, q_mul(t_best.b, w_hi)?)?
    };
    if q_mul3_le(r2_4, q_up_best, h_up, rhs_sq)? {
        return Some(true);
    }
    // Fallback: check any other tangent within float tolerance
    for (idx, t) in tangs.iter().enumerate() {
        if idx == best_seg.orig_idx {
            continue;
        }
        let q_up_f = if has_k0 {
            2.0 + (kf - 1.0) * t.af + t.bf * w_rem_f
        } else {
            kf * t.af + t.bf * w_hi_f
        };
        if r2_4_f * q_up_f * h_up_f <= rhs_f * 1.000001 {
            let q_up = if has_k0 {
                q_add(
                    q_add(q_int(2), q_mul(q_int(km1), t.a)?)?,
                    q_mul(t.b, w_rem)?,
                )?
            } else {
                q_add(q_mul(q_int(ki), t.a)?, q_mul(t.b, w_hi)?)?
            };
            if q_mul3_le(r2_4, q_up, h_up, rhs_sq)? {
                return Some(true);
            }
        }
    }
    Some(false)
}

fn check_tang_edge_q_inner(
    tangs: &[Tang],
    has_k0: bool,
    k: i32,
    r: Q,
    w_hi: Q,
    h_up: Q,
    rhs_sq: Q,
) -> Option<bool> {
    if k == 0 {
        return Some(true);
    }
    let r2_4 = q_mul(q_int(4), q_sq(r)?)?;
    check_tang_edge_q_r4(tangs, has_k0, k, r2_4, q_f64(r2_4), w_hi, h_up, rhs_sq)
}

fn check_tang_edge_big(
    tangs: &[Tang],
    has_k0: bool,
    k: i32,
    r: &BigRat,
    w_hi: &BigRat,
    h_up: &BigRat,
    rhs_sq: &BigRat,
) -> bool {
    if k == 0 {
        return true;
    }
    let r2_4 = BigRat::from_int(4).mul(&r.sq());
    if &r2_4.mul(&BigRat::from_int(2 * (k as i128))).mul(h_up) <= rhs_sq {
        return true;
    }
    if has_k0 && k == 1 {
        return &r2_4.mul(&BigRat::from_int(2)).mul(h_up) <= rhs_sq;
    }
    let half = BigRat::half();
    let w_rem = if w_hi > &half { w_hi.sub(&half) } else { BigRat::zero() };
    for t in tangs {
        let q_up = if has_k0 {
            BigRat::from_int(2)
                .add(&BigRat::from_int((k - 1) as i128).mul(&t.a_big))
                .add(&t.b_big.mul(&w_rem))
        } else {
            BigRat::from_int(k as i128).mul(&t.a_big).add(&t.b_big.mul(w_hi))
        };
        if &r2_4.mul(&q_up).mul(h_up) <= rhs_sq {
            return true;
        }
    }
    false
}

pub fn check_tang_edge(
    has_k0: bool,
    k: i32,
    r: &BigRat,
    w_hi: &BigRat,
    h_up: &BigRat,
    rhs_sq: &BigRat,
) -> bool {
    let tangs = get_tangents();
    if let (Some(rq), Some(whq), Some(hq), Some(rhsq)) = (
        q_from_big(r),
        q_from_big(w_hi),
        q_from_big(h_up),
        q_from_big(rhs_sq),
    ) {
        if let Some(res) = check_tang_edge_q_inner(tangs, has_k0, k, rq, whq, hq, rhsq) {
            return res;
        }
    }
    check_tang_edge_big(tangs, has_k0, k, r, w_hi, h_up, rhs_sq)
}

#[allow(clippy::too_many_arguments)]
fn check_tang_quad_pair_q_inner(
    tangs: &[Tang],
    has_k0: bool,
    k: i32,
    r: Q,
    rho: Q,
    c_slope: Q,
    lo: Q,
    hi: Q,
    rhs_sq: Q,
) -> Option<bool> {
    if q_lt(hi, lo)? {
        return Some(true);
    }
    let r2_4 = q_mul(q_int(4), q_sq(r)?)?;
    let h_max = q_max(q_zero(), q_sub(rho, q_mul(c_slope, lo)?)?)?;
    if q_le(q_mul(q_mul(r2_4, q_int(2 * (k as i128)))?, h_max)?, rhs_sq)? {
        return Some(true);
    }
    if has_k0 && k == 1 {
        return q_le(q_mul(q_mul(r2_4, q_int(2))?, h_max)?, rhs_sq);
    }
    let r2_4_f = q_f64(r2_4);
    let rho_f = q_f64(rho);
    let c_f = q_f64(c_slope);
    let lo_f = q_f64(lo);
    let hi_f = q_f64(hi);
    let rhs_f = q_f64(rhs_sq);
    let kf = k as f64;
    let km1 = (k - 1) as i128;
    let ki = k as i128;
    for t in tangs {
        let alpha_f = if has_k0 {
            2.0 + (kf - 1.0) * t.af - 0.5 * t.bf
        } else {
            kf * t.af
        };
        if r2_4_f * quad_max_on_f(alpha_f, t.bf, rho_f, c_f, lo_f, hi_f) <= rhs_f * 1.000001 {
            let alpha = if has_k0 {
                q_sub(
                    q_add(q_int(2), q_mul(q_int(km1), t.a)?)?,
                    q_mul(t.b, q_half())?,
                )?
            } else {
                q_mul(q_int(ki), t.a)?
            };
            let qm = quad_max_on_q(alpha, t.b, rho, c_slope, lo, hi)?;
            if q_le(q_mul(r2_4, qm)?, rhs_sq)? {
                return Some(true);
            }
        }
    }
    Some(false)
}

#[allow(clippy::too_many_arguments)]
fn check_tang_quad_pair_big(
    tangs: &[Tang],
    has_k0: bool,
    k: i32,
    r: &BigRat,
    rho: &BigRat,
    c_slope: &BigRat,
    lo: &BigRat,
    hi: &BigRat,
    rhs_sq: &BigRat,
) -> bool {
    if hi < lo {
        return true;
    }
    let r2_4 = BigRat::from_int(4).mul(&r.sq());
    let h_raw = rho.sub(&c_slope.mul(lo));
    let h_max = if h_raw.is_pos() { h_raw } else { BigRat::zero() };
    if &r2_4.mul(&BigRat::from_int(2 * (k as i128))).mul(&h_max) <= rhs_sq {
        return true;
    }
    if has_k0 && k == 1 {
        return &r2_4.mul(&BigRat::from_int(2)).mul(&h_max) <= rhs_sq;
    }
    let half = BigRat::half();
    for t in tangs {
        let alpha = if has_k0 {
            BigRat::from_int(2)
                .add(&BigRat::from_int((k - 1) as i128).mul(&t.a_big))
                .sub(&t.b_big.mul(&half))
        } else {
            BigRat::from_int(k as i128).mul(&t.a_big)
        };
        let qm = quad_max_on_big(&alpha, &t.b_big, rho, c_slope, lo, hi);
        if &r2_4.mul(&qm) <= rhs_sq {
            return true;
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
pub fn check_tang_quad_pair(
    has_k0: bool,
    k: i32,
    r: &BigRat,
    rho: &BigRat,
    c_slope: &BigRat,
    lo: &BigRat,
    hi: &BigRat,
    rhs_sq: &BigRat,
) -> bool {
    let tangs = get_tangents();
    if let (Some(rq), Some(rhoq), Some(cq), Some(loq), Some(hiq), Some(rhsq)) = (
        q_from_big(r),
        q_from_big(rho),
        q_from_big(c_slope),
        q_from_big(lo),
        q_from_big(hi),
        q_from_big(rhs_sq),
    ) {
        if let Some(res) = check_tang_quad_pair_q_inner(tangs, has_k0, k, rq, rhoq, cq, loq, hiq, rhsq) {
            return res;
        }
    }
    check_tang_quad_pair_big(tangs, has_k0, k, r, rho, c_slope, lo, hi, rhs_sq)
}

#[allow(clippy::too_many_arguments)]
fn check_rpp_s0_tang_skip_q_inner(
    tangs: &[Tang],
    n: i32,
    j: i32,
    g: Q,
    r: Q,
    w_lo: Q,
    w_hi: Q,
    skip_min_k: i32,
) -> Option<bool> {
    if !(g.n >= 0 && r.n >= 0 && w_lo.n > 0 && q_le(w_lo, w_hi)?) {
        return Some(false);
    }
    let two_n_g = q_mul(q_int(2 * (n as i128)), g)?;
    if q_lt(q_int((j + 1) as i128), two_n_g)? {
        return Some(false);
    }
    let rhs0 = q_sq(q_sub(q_int((j + 1) as i128), two_n_g)?)?;
    if !check_tang_edge_q_inner(tangs, true, n, r, w_hi, q_int(j as i128), rhs0)? {
        return Some(false);
    }
    let c_slope = q_div(q_one(), w_hi)?;
    let half = q_half();
    for rho in 2..=j {
        let k_max = (n - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if rho == 2 && k >= skip_min_k {
                continue;
            }
            if k + j + 2 <= n + rho {
                let wg_min = q_max(q_zero(), q_sub(w_lo, q_new((n - k) as i128, 2)?)?)?;
                let wg_max = q_min(q_new(k as i128, 2)?, w_hi)?;
                if q_lt(wg_max, wg_min)? {
                    continue;
                }
                let two_k_g = q_mul(q_int(2 * (k as i128)), g)?;
                let rho_q = q_int(rho as i128);
                if q_lt(rho_q, two_k_g)? {
                    return Some(false);
                }
                let rhs_sq = q_sq(q_sub(rho_q, two_k_g)?)?;
                if !check_tang_quad_pair_q_inner(
                    tangs, false, k, r, rho_q, c_slope, wg_min, q_min(wg_max, q_sub(w_hi, half)?)?, rhs_sq,
                )? {
                    return Some(false);
                }
                if !check_tang_quad_pair_q_inner(
                    tangs, true, k, r, rho_q, c_slope, q_max(wg_min, half)?, wg_max, rhs_sq,
                )? {
                    return Some(false);
                }
            }
        }
    }
    Some(true)
}

pub fn check_rpp_s0_tang_skip(
    n: i32,
    j: i32,
    g: &BigRat,
    r: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    skip_min_k: i32,
) -> bool {
    let tangs = get_tangents();
    if let (Some(gq), Some(rq), Some(wlq), Some(whq)) = (
        q_from_big(g),
        q_from_big(r),
        q_from_big(w_lo),
        q_from_big(w_hi),
    ) {
        if let Some(res) = check_rpp_s0_tang_skip_q_inner(tangs, n, j, gq, rq, wlq, whq, skip_min_k) {
            return res;
        }
    }
    // Exact BigRat fallback
    if !(g.is_nonneg() && r.is_nonneg() && w_lo.is_pos() && w_lo <= w_hi) {
        return false;
    }
    let two_n_g = BigRat::from_int(2 * (n as i128)).mul(g);
    let jp1 = BigRat::from_int((j + 1) as i128);
    if jp1 < two_n_g {
        return false;
    }
    let rhs0 = jp1.sub(&two_n_g).sq();
    if !check_tang_edge(true, n, r, w_hi, &BigRat::from_int(j as i128), &rhs0) {
        return false;
    }
    let c_slope = w_hi.recip();
    let half = BigRat::half();
    for rho in 2..=j {
        let k_max = (n - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if rho == 2 && k >= skip_min_k {
                continue;
            }
            if k + j + 2 <= n + rho {
                let raw_min = w_lo.sub(&BigRat::from_i128((n - k) as i128, 2));
                let wg_min = if raw_min.is_pos() { raw_min } else { BigRat::zero() };
                let khalf = BigRat::from_i128(k as i128, 2);
                let wg_max = if &khalf < w_hi { khalf } else { w_hi.clone() };
                if wg_max < wg_min {
                    continue;
                }
                let rho_b = BigRat::from_int(rho as i128);
                let two_k_g = BigRat::from_int(2 * (k as i128)).mul(g);
                if rho_b < two_k_g {
                    return false;
                }
                let rhs_sq = rho_b.sub(&two_k_g).sq();
                let w_hi_m = w_hi.sub(&half);
                let hi1 = if wg_max < w_hi_m { wg_max.clone() } else { w_hi_m };
                if !check_tang_quad_pair(false, k, r, &rho_b, &c_slope, &wg_min, &hi1, &rhs_sq) {
                    return false;
                }
                let lo2 = if wg_min > half { wg_min } else { half.clone() };
                if !check_tang_quad_pair(true, k, r, &rho_b, &c_slope, &lo2, &wg_max, &rhs_sq) {
                    return false;
                }
            }
        }
    }
    true
}

/// Wave N3-W3 dual `(s2_skip, s3_skip)` `s = 0` tangent checker (`Rank3DeepShiftN3W3.checkRppS0TangSkip3Q`).
#[allow(clippy::too_many_arguments)]
fn check_rpp_s0_tang_skip3_q_inner(
    tangs: &[Tang],
    n: i32,
    j: i32,
    g: Q,
    r: Q,
    w_lo: Q,
    w_hi: Q,
    s2_skip: i32,
    s3_skip: i32,
) -> Option<bool> {
    if !(g.n >= 0 && r.n >= 0 && w_lo.n > 0 && q_le(w_lo, w_hi)?) {
        return Some(false);
    }
    let two_n_g = q_mul(q_int(2 * (n as i128)), g)?;
    if q_lt(q_int((j + 1) as i128), two_n_g)? {
        return Some(false);
    }
    let rhs0 = q_sq(q_sub(q_int((j + 1) as i128), two_n_g)?)?;
    if !check_tang_edge_q_inner(tangs, true, n, r, w_hi, q_int(j as i128), rhs0)? {
        return Some(false);
    }
    let c_slope = q_div(q_one(), w_hi)?;
    let half = q_half();
    for rho in 2..=j {
        let k_max = (n - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if (rho == 2 && k >= s2_skip) || (rho == 3 && k >= s3_skip) {
                continue;
            }
            if k + j + 2 <= n + rho {
                let wg_min = q_max(q_zero(), q_sub(w_lo, q_new((n - k) as i128, 2)?)?)?;
                let wg_max = q_min(q_new(k as i128, 2)?, w_hi)?;
                if q_lt(wg_max, wg_min)? {
                    continue;
                }
                let two_k_g = q_mul(q_int(2 * (k as i128)), g)?;
                let rho_q = q_int(rho as i128);
                if q_lt(rho_q, two_k_g)? {
                    return Some(false);
                }
                let rhs_sq = q_sq(q_sub(rho_q, two_k_g)?)?;
                if !check_tang_quad_pair_q_inner(
                    tangs, false, k, r, rho_q, c_slope, wg_min, q_min(wg_max, q_sub(w_hi, half)?)?, rhs_sq,
                )? {
                    return Some(false);
                }
                if !check_tang_quad_pair_q_inner(
                    tangs, true, k, r, rho_q, c_slope, q_max(wg_min, half)?, wg_max, rhs_sq,
                )? {
                    return Some(false);
                }
            }
        }
    }
    Some(true)
}

#[allow(clippy::too_many_arguments)]
pub fn check_rpp_s0_tang_skip3(
    n: i32,
    j: i32,
    g: &BigRat,
    r: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    s2_skip: i32,
    s3_skip: i32,
) -> bool {
    let tangs = get_tangents();
    if let (Some(gq), Some(rq), Some(wlq), Some(whq)) = (
        q_from_big(g),
        q_from_big(r),
        q_from_big(w_lo),
        q_from_big(w_hi),
    ) {
        if let Some(res) =
            check_rpp_s0_tang_skip3_q_inner(tangs, n, j, gq, rq, wlq, whq, s2_skip, s3_skip)
        {
            return res;
        }
    }
    // Exact BigRat fallback
    if !(g.is_nonneg() && r.is_nonneg() && w_lo.is_pos() && w_lo <= w_hi) {
        return false;
    }
    let two_n_g = BigRat::from_int(2 * (n as i128)).mul(g);
    let jp1 = BigRat::from_int((j + 1) as i128);
    if jp1 < two_n_g {
        return false;
    }
    let rhs0 = jp1.sub(&two_n_g).sq();
    if !check_tang_edge(true, n, r, w_hi, &BigRat::from_int(j as i128), &rhs0) {
        return false;
    }
    let c_slope = w_hi.recip();
    let half = BigRat::half();
    for rho in 2..=j {
        let k_max = (n - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if (rho == 2 && k >= s2_skip) || (rho == 3 && k >= s3_skip) {
                continue;
            }
            if k + j + 2 <= n + rho {
                let raw_min = w_lo.sub(&BigRat::from_i128((n - k) as i128, 2));
                let wg_min = if raw_min.is_pos() { raw_min } else { BigRat::zero() };
                let khalf = BigRat::from_i128(k as i128, 2);
                let wg_max = if &khalf < w_hi { khalf } else { w_hi.clone() };
                if wg_max < wg_min {
                    continue;
                }
                let rho_b = BigRat::from_int(rho as i128);
                let two_k_g = BigRat::from_int(2 * (k as i128)).mul(g);
                if rho_b < two_k_g {
                    return false;
                }
                let rhs_sq = rho_b.sub(&two_k_g).sq();
                let w_hi_m = w_hi.sub(&half);
                let hi1 = if wg_max < w_hi_m { wg_max.clone() } else { w_hi_m };
                if !check_tang_quad_pair(false, k, r, &rho_b, &c_slope, &wg_min, &hi1, &rhs_sq) {
                    return false;
                }
                let lo2 = if wg_min > half { wg_min } else { half.clone() };
                if !check_tang_quad_pair(true, k, r, &rho_b, &c_slope, &lo2, &wg_max, &rhs_sq) {
                    return false;
                }
            }
        }
    }
    true
}

fn coloop_alpha_q(lam: Q, wf_lo: Q, w_hi: Q) -> Option<Q> {
    if lam.n == 0 {
        return q_div(q_int(-1), w_hi);
    }
    let t1 = q_div(q_sq(lam)?, wf_lo)?;
    let oml = q_sub(q_one(), lam)?;
    let t2 = q_div(q_sq(oml)?, w_hi)?;
    q_sub(t1, t2)
}

#[allow(clippy::too_many_arguments)]
fn check_coloop_lambda_tang_cell_skip_q_inner(
    tangs: &[Tang],
    n: i32,
    j: i32,
    s: i32,
    g: Q,
    r: Q,
    w_hi: Q,
    skip_min_k: i32,
    case_a: bool,
    wf_lo: Q,
    wf_hi: Q,
    lam: Q,
) -> Option<bool> {
    if !(wf_lo.n >= 0
        && q_le(wf_lo, wf_hi)?
        && wf_hi.n > 0
        && lam.n >= 0
        && q_le(lam, q_one())?
        && (lam.n == 0 || wf_lo.n > 0))
    {
        return Some(false);
    }
    let k_f = n - s;
    let half = q_half();
    let w_cap = if case_a {
        q_max(q_zero(), q_min(half, q_sub(w_hi, wf_lo)?)?)?
    } else {
        half
    };
    let alpha = coloop_alpha_q(lam, wf_lo, w_hi)?;
    let col_rhs = q_sq(q_sub(half, g)?)?;
    let r2 = q_sq(r)?;
    if !case_a {
        let lhs1 = q_mul(r2, q_int(2))?;
        let fac = q_add(q_one(), q_mul(half, alpha)?)?;
        let lhs2 = q_mul(lhs1, fac)?;
        if !(q_le(lhs1, col_rhs)? && q_le(lhs2, col_rhs)?) {
            return Some(false);
        }
    } else {
        let mut ok_col = false;
        let fac = q_add(q_one(), q_mul(w_cap, alpha)?)?;
        for t in tangs {
            let q_cap = q_min(q_int(2), q_add(t.a, q_mul(t.b, w_cap)?)?)?;
            let rq = q_mul(r2, q_cap)?;
            if q_le(rq, col_rhs)? && q_le(q_mul(rq, fac)?, col_rhs)? {
                ok_col = true;
                break;
            }
        }
        if !ok_col {
            return Some(false);
        }
    }
    let oml = q_sub(q_one(), lam)?;
    let oml2 = q_sq(oml)?;
    let h_f = q_add(
        q_int((j - s) as i128),
        q_mul(oml2, q_max(q_zero(), q_sub(q_one(), q_div(wf_lo, w_hi)?)?)?)?,
    )?;
    let two_kf_g = q_mul(q_int(2 * (k_f as i128)), g)?;
    let jms1 = q_int((j - s + 1) as i128);
    if q_lt(jms1, two_kf_g)? {
        return Some(false);
    }
    let rhs_f = q_sq(q_sub(jms1, two_kf_g)?)?;
    if !check_tang_edge_q_inner(tangs, case_a, k_f, r, wf_hi, h_f, rhs_f)? {
        return Some(false);
    }
    let c_slope = q_add(
        q_div(q_sub(q_one(), oml2)?, wf_hi)?,
        q_div(oml2, w_hi)?,
    )?;
    for rho in 2..=(j - s) {
        let k_max = (k_f - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if rho == 2 && k >= skip_min_k {
                continue;
            }
            if k + j + 2 <= n + rho {
                let wh_min = q_max(q_zero(), q_sub(wf_lo, q_new((k_f - k) as i128, 2)?)?)?;
                let wh_max = q_min(q_new(k as i128, 2)?, wf_hi)?;
                if q_lt(wh_max, wh_min)? {
                    continue;
                }
                let two_k_g = q_mul(q_int(2 * (k as i128)), g)?;
                let rho_q = q_int(rho as i128);
                if q_lt(rho_q, two_k_g)? {
                    return Some(false);
                }
                let rhs_sq = q_sq(q_sub(rho_q, two_k_g)?)?;
                if !case_a {
                    if !check_tang_quad_pair_q_inner(
                        tangs, false, k, r, rho_q, c_slope, wh_min, wh_max, rhs_sq,
                    )? {
                        return Some(false);
                    }
                } else {
                    if !check_tang_quad_pair_q_inner(
                        tangs, false, k, r, rho_q, c_slope, wh_min, q_min(wh_max, q_sub(wf_hi, half)?)?, rhs_sq,
                    )? {
                        return Some(false);
                    }
                    if !check_tang_quad_pair_q_inner(
                        tangs, true, k, r, rho_q, c_slope, q_max(wh_min, half)?, wh_max, rhs_sq,
                    )? {
                        return Some(false);
                    }
                }
            }
        }
    }
    Some(true)
}

#[allow(clippy::too_many_arguments)]
pub fn check_coloop_lambda_tang_cell_skip(
    n: i32,
    j: i32,
    s: i32,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    skip_min_k: i32,
    case_a: bool,
    wf_lo: &BigRat,
    wf_hi: &BigRat,
    lam: &BigRat,
) -> bool {
    let tangs = get_tangents();
    if let (Some(gq), Some(rq), Some(whq), Some(wflq), Some(wfhq), Some(lq)) = (
        q_from_big(g),
        q_from_big(r),
        q_from_big(w_hi),
        q_from_big(wf_lo),
        q_from_big(wf_hi),
        q_from_big(lam),
    ) {
        if let Some(res) = check_coloop_lambda_tang_cell_skip_q_inner(
            tangs, n, j, s, gq, rq, whq, skip_min_k, case_a, wflq, wfhq, lq,
        ) {
            return res;
        }
    }
    // Exact BigRat fallback
    let one = BigRat::one();
    let half = BigRat::half();
    if !(wf_lo.is_nonneg()
        && wf_lo <= wf_hi
        && wf_hi.is_pos()
        && lam.is_nonneg()
        && lam <= &one
        && (lam.is_zero() || wf_lo.is_pos()))
    {
        return false;
    }
    let k_f = n - s;
    let w_cap = if case_a {
        let diff = w_hi.sub(wf_lo);
        let mn = if diff < half { diff } else { half.clone() };
        if mn.is_pos() { mn } else { BigRat::zero() }
    } else {
        half.clone()
    };
    let oml = one.sub(lam);
    let oml2 = oml.sq();
    let alpha = if lam.is_zero() {
        BigRat::from_int(-1).div(w_hi)
    } else {
        lam.sq().div(wf_lo).sub(&oml2.div(w_hi))
    };
    let col_rhs = half.sub(g).sq();
    let r2 = r.sq();
    if !case_a {
        let lhs1 = r2.mul(&BigRat::from_int(2));
        let lhs2 = lhs1.mul(&one.add(&half.mul(&alpha)));
        if !(lhs1 <= col_rhs && lhs2 <= col_rhs) {
            return false;
        }
    } else {
        let fac = one.add(&w_cap.mul(&alpha));
        let two = BigRat::from_int(2);
        let mut ok_col = false;
        for t in tangs {
            let lin = t.a_big.add(&t.b_big.mul(&w_cap));
            let q_cap = if lin < two { lin } else { two.clone() };
            let rq = r2.mul(&q_cap);
            if rq <= col_rhs && rq.mul(&fac) <= col_rhs {
                ok_col = true;
                break;
            }
        }
        if !ok_col {
            return false;
        }
    }
    let frac_rem = one.sub(&wf_lo.div(w_hi));
    let frac_rem = if frac_rem.is_pos() { frac_rem } else { BigRat::zero() };
    let h_f = BigRat::from_int((j - s) as i128).add(&oml2.mul(&frac_rem));
    let two_kf_g = BigRat::from_int(2 * (k_f as i128)).mul(g);
    let jms1 = BigRat::from_int((j - s + 1) as i128);
    if jms1 < two_kf_g {
        return false;
    }
    let rhs_f = jms1.sub(&two_kf_g).sq();
    if !check_tang_edge(case_a, k_f, r, wf_hi, &h_f, &rhs_f) {
        return false;
    }
    let c_slope = one.sub(&oml2).div(wf_hi).add(&oml2.div(w_hi));
    for rho in 2..=(j - s) {
        let k_max = (k_f - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if rho == 2 && k >= skip_min_k {
                continue;
            }
            if k + j + 2 <= n + rho {
                let raw_min = wf_lo.sub(&BigRat::from_i128((k_f - k) as i128, 2));
                let wh_min = if raw_min.is_pos() { raw_min } else { BigRat::zero() };
                let khalf = BigRat::from_i128(k as i128, 2);
                let wh_max = if &khalf < wf_hi { khalf } else { wf_hi.clone() };
                if wh_max < wh_min {
                    continue;
                }
                let rho_b = BigRat::from_int(rho as i128);
                let two_k_g = BigRat::from_int(2 * (k as i128)).mul(g);
                if rho_b < two_k_g {
                    return false;
                }
                let rhs_sq = rho_b.sub(&two_k_g).sq();
                if !case_a {
                    if !check_tang_quad_pair(false, k, r, &rho_b, &c_slope, &wh_min, &wh_max, &rhs_sq) {
                        return false;
                    }
                } else {
                    let wf_m = wf_hi.sub(&half);
                    let hi1 = if wh_max < wf_m { wh_max.clone() } else { wf_m };
                    if !check_tang_quad_pair(false, k, r, &rho_b, &c_slope, &wh_min, &hi1, &rhs_sq) {
                        return false;
                    }
                    let lo2 = if wh_min > half { wh_min } else { half.clone() };
                    if !check_tang_quad_pair(true, k, r, &rho_b, &c_slope, &lo2, &wh_max, &rhs_sq) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// Wave N3-W3 dual `(s2_skip, s3_skip)` coloop-lambda cell checker (`Rank3DeepShiftN3W3.checkColoopLambdaTangCellSkip3Q`).
#[allow(clippy::too_many_arguments)]
fn check_coloop_lambda_tang_cell_skip3_q_inner(
    tangs: &[Tang],
    n: i32,
    j: i32,
    s: i32,
    g: Q,
    r: Q,
    w_hi: Q,
    s2_skip: i32,
    s3_skip: i32,
    case_a: bool,
    wf_lo: Q,
    wf_hi: Q,
    lam: Q,
) -> Option<bool> {
    if !(wf_lo.n >= 0
        && q_le(wf_lo, wf_hi)?
        && wf_hi.n > 0
        && lam.n >= 0
        && q_le(lam, q_one())?
        && (lam.n == 0 || wf_lo.n > 0))
    {
        return Some(false);
    }
    let k_f = n - s;
    let half = q_half();
    let w_cap = if case_a {
        q_max(q_zero(), q_min(half, q_sub(w_hi, wf_lo)?)?)?
    } else {
        half
    };
    let alpha = coloop_alpha_q(lam, wf_lo, w_hi)?;
    let col_rhs = q_sq(q_sub(half, g)?)?;
    let r2 = q_sq(r)?;
    if !case_a {
        let lhs1 = q_mul(r2, q_int(2))?;
        let fac = q_add(q_one(), q_mul(half, alpha)?)?;
        let lhs2 = q_mul(lhs1, fac)?;
        if !(q_le(lhs1, col_rhs)? && q_le(lhs2, col_rhs)?) {
            return Some(false);
        }
    } else {
        let mut ok_col = false;
        let fac = q_add(q_one(), q_mul(w_cap, alpha)?)?;
        for t in tangs {
            let q_cap = q_min(q_int(2), q_add(t.a, q_mul(t.b, w_cap)?)?)?;
            let rq = q_mul(r2, q_cap)?;
            if q_le(rq, col_rhs)? && q_le(q_mul(rq, fac)?, col_rhs)? {
                ok_col = true;
                break;
            }
        }
        if !ok_col {
            return Some(false);
        }
    }
    let oml = q_sub(q_one(), lam)?;
    let oml2 = q_sq(oml)?;
    let h_f = q_add(
        q_int((j - s) as i128),
        q_mul(oml2, q_max(q_zero(), q_sub(q_one(), q_div(wf_lo, w_hi)?)?)?)?,
    )?;
    let two_kf_g = q_mul(q_int(2 * (k_f as i128)), g)?;
    let jms1 = q_int((j - s + 1) as i128);
    if q_lt(jms1, two_kf_g)? {
        return Some(false);
    }
    let rhs_f = q_sq(q_sub(jms1, two_kf_g)?)?;
    if !check_tang_edge_q_inner(tangs, case_a, k_f, r, wf_hi, h_f, rhs_f)? {
        return Some(false);
    }
    let c_slope = q_add(
        q_div(q_sub(q_one(), oml2)?, wf_hi)?,
        q_div(oml2, w_hi)?,
    )?;
    for rho in 2..=(j - s) {
        let k_max = (k_f - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if (rho == 2 && k >= s2_skip) || (rho == 3 && k >= s3_skip) {
                continue;
            }
            if k + j + 2 <= n + rho {
                let wh_min = q_max(q_zero(), q_sub(wf_lo, q_new((k_f - k) as i128, 2)?)?)?;
                let wh_max = q_min(q_new(k as i128, 2)?, wf_hi)?;
                if q_lt(wh_max, wh_min)? {
                    continue;
                }
                let two_k_g = q_mul(q_int(2 * (k as i128)), g)?;
                let rho_q = q_int(rho as i128);
                if q_lt(rho_q, two_k_g)? {
                    return Some(false);
                }
                let rhs_sq = q_sq(q_sub(rho_q, two_k_g)?)?;
                if !case_a {
                    if !check_tang_quad_pair_q_inner(
                        tangs, false, k, r, rho_q, c_slope, wh_min, wh_max, rhs_sq,
                    )? {
                        return Some(false);
                    }
                } else {
                    if !check_tang_quad_pair_q_inner(
                        tangs, false, k, r, rho_q, c_slope, wh_min, q_min(wh_max, q_sub(wf_hi, half)?)?, rhs_sq,
                    )? {
                        return Some(false);
                    }
                    if !check_tang_quad_pair_q_inner(
                        tangs, true, k, r, rho_q, c_slope, q_max(wh_min, half)?, wh_max, rhs_sq,
                    )? {
                        return Some(false);
                    }
                }
            }
        }
    }
    Some(true)
}

#[allow(clippy::too_many_arguments)]
pub fn check_coloop_lambda_tang_cell_skip3(
    n: i32,
    j: i32,
    s: i32,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    s2_skip: i32,
    s3_skip: i32,
    case_a: bool,
    wf_lo: &BigRat,
    wf_hi: &BigRat,
    lam: &BigRat,
) -> bool {
    let tangs = get_tangents();
    if let (Some(gq), Some(rq), Some(whq), Some(wflq), Some(wfhq), Some(lq)) = (
        q_from_big(g),
        q_from_big(r),
        q_from_big(w_hi),
        q_from_big(wf_lo),
        q_from_big(wf_hi),
        q_from_big(lam),
    ) {
        if let Some(res) = check_coloop_lambda_tang_cell_skip3_q_inner(
            tangs, n, j, s, gq, rq, whq, s2_skip, s3_skip, case_a, wflq, wfhq, lq,
        ) {
            return res;
        }
    }
    // Exact BigRat fallback
    let one = BigRat::one();
    let half = BigRat::half();
    if !(wf_lo.is_nonneg()
        && wf_lo <= wf_hi
        && wf_hi.is_pos()
        && lam.is_nonneg()
        && lam <= &one
        && (lam.is_zero() || wf_lo.is_pos()))
    {
        return false;
    }
    let k_f = n - s;
    let w_cap = if case_a {
        let diff = w_hi.sub(wf_lo);
        let mn = if diff < half { diff } else { half.clone() };
        if mn.is_pos() { mn } else { BigRat::zero() }
    } else {
        half.clone()
    };
    let oml = one.sub(lam);
    let oml2 = oml.sq();
    let alpha = if lam.is_zero() {
        BigRat::from_int(-1).div(w_hi)
    } else {
        lam.sq().div(wf_lo).sub(&oml2.div(w_hi))
    };
    let col_rhs = half.sub(g).sq();
    let r2 = r.sq();
    if !case_a {
        let lhs1 = r2.mul(&BigRat::from_int(2));
        let lhs2 = lhs1.mul(&one.add(&half.mul(&alpha)));
        if !(lhs1 <= col_rhs && lhs2 <= col_rhs) {
            return false;
        }
    } else {
        let fac = one.add(&w_cap.mul(&alpha));
        let two = BigRat::from_int(2);
        let mut ok_col = false;
        for t in tangs {
            let lin = t.a_big.add(&t.b_big.mul(&w_cap));
            let q_cap = if lin < two { lin } else { two.clone() };
            let rq = r2.mul(&q_cap);
            if rq <= col_rhs && rq.mul(&fac) <= col_rhs {
                ok_col = true;
                break;
            }
        }
        if !ok_col {
            return false;
        }
    }
    let frac_rem = one.sub(&wf_lo.div(w_hi));
    let frac_rem = if frac_rem.is_pos() { frac_rem } else { BigRat::zero() };
    let h_f = BigRat::from_int((j - s) as i128).add(&oml2.mul(&frac_rem));
    let two_kf_g = BigRat::from_int(2 * (k_f as i128)).mul(g);
    let jms1 = BigRat::from_int((j - s + 1) as i128);
    if jms1 < two_kf_g {
        return false;
    }
    let rhs_f = jms1.sub(&two_kf_g).sq();
    if !check_tang_edge(case_a, k_f, r, wf_hi, &h_f, &rhs_f) {
        return false;
    }
    let c_slope = one.sub(&oml2).div(wf_hi).add(&oml2.div(w_hi));
    for rho in 2..=(j - s) {
        let k_max = (k_f - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if (rho == 2 && k >= s2_skip) || (rho == 3 && k >= s3_skip) {
                continue;
            }
            if k + j + 2 <= n + rho {
                let raw_min = wf_lo.sub(&BigRat::from_i128((k_f - k) as i128, 2));
                let wh_min = if raw_min.is_pos() { raw_min } else { BigRat::zero() };
                let khalf = BigRat::from_i128(k as i128, 2);
                let wh_max = if &khalf < wf_hi { khalf } else { wf_hi.clone() };
                if wh_max < wh_min {
                    continue;
                }
                let rho_b = BigRat::from_int(rho as i128);
                let two_k_g = BigRat::from_int(2 * (k as i128)).mul(g);
                if rho_b < two_k_g {
                    return false;
                }
                let rhs_sq = rho_b.sub(&two_k_g).sq();
                if !case_a {
                    if !check_tang_quad_pair(false, k, r, &rho_b, &c_slope, &wh_min, &wh_max, &rhs_sq) {
                        return false;
                    }
                } else {
                    let wf_m = wf_hi.sub(&half);
                    let hi1 = if wh_max < wf_m { wh_max.clone() } else { wf_m };
                    if !check_tang_quad_pair(false, k, r, &rho_b, &c_slope, &wh_min, &hi1, &rhs_sq) {
                        return false;
                    }
                    let lo2 = if wh_min > half { wh_min } else { half.clone() };
                    if !check_tang_quad_pair(true, k, r, &rho_b, &c_slope, &lo2, &wh_max, &rhs_sq) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// Exact mirror of Lean `ColoopLambdaShift.checkCellsCoverQ`.
pub fn check_cells_cover_coloop(lo: &BigRat, hi: &BigRat, cells: &[ColoopWfCell]) -> bool {
    if hi < lo {
        return true;
    }
    let mut cur = lo.clone();
    for c in cells {
        if c.wf_lo > cur {
            return false;
        }
        if hi <= &c.wf_hi {
            return true;
        }
        if c.wf_hi > cur {
            cur = c.wf_hi.clone();
        }
    }
    false
}

/// Exact mirror of Lean `Rank3DeepShiftN3W3.checkColoopLambdaTangRowSkip3Q`.
#[allow(clippy::too_many_arguments, dead_code)]
pub fn check_coloop_lambda_tang_row_skip3(
    n: i32,
    j: i32,
    s: i32,
    g: &BigRat,
    r: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    wf_floor: &BigRat,
    s2_skip: i32,
    s3_skip: i32,
    cells_a: &[ColoopWfCell],
    cells_b: &[ColoopWfCell],
) -> bool {
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    if !(1 <= s
        && s < j
        && j <= n - 2
        && g.is_nonneg()
        && two.mul(g) <= one
        && r.is_nonneg()
        && w_lo.is_pos()
        && w_lo <= w_hi)
    {
        return false;
    }
    let k_f = n - s;
    let s_half = BigRat::from_i128(s as i128, 2);
    let kf_half = BigRat::from_i128(k_f as i128, 2);
    let wf_min_a = half.clone().max(wf_floor.clone()).max(w_lo.sub(&s_half));
    let wf_max_a = kf_half.clone().min(w_hi.clone());
    let wf_min_b = BigRat::zero().max(wf_floor.clone()).max(w_lo.sub(&s_half));
    let wf_max_b = kf_half.min(w_hi.sub(&half));
    check_cells_cover_coloop(&wf_min_a, &wf_max_a, cells_a)
        && cells_a.iter().all(|c| {
            check_coloop_lambda_tang_cell_skip3(
                n, j, s, g, r, w_hi, s2_skip, s3_skip, true, &c.wf_lo, &c.wf_hi, &c.lam,
            )
        })
        && check_cells_cover_coloop(&wf_min_b, &wf_max_b, cells_b)
        && cells_b.iter().all(|c| {
            check_coloop_lambda_tang_cell_skip3(
                n, j, s, g, r, w_hi, s2_skip, s3_skip, false, &c.wf_lo, &c.wf_hi, &c.lam,
            )
        })
}

/// Exact mirror of Lean `QuarticN3DeepKernelW3.checkRppN3Sjm3WfCellW3Q`.
#[allow(clippy::too_many_arguments, dead_code)]
pub fn check_rpp_n3_sjm3_wf_cell_w3(
    n: i32,
    j: i32,
    s2_skip: i32,
    s3_skip: i32,
    g: &BigRat,
    r_rad: &BigRat,
    w_hi: &BigRat,
    case_a: bool,
    cell: &RppN3Sjm3WfCell,
) -> bool {
    match cell {
        RppN3Sjm3WfCell::Iso { w_lo, w_hi: cw_hi, lam } => check_coloop_lambda_tang_cell_skip3(
            n,
            j,
            j - 3,
            g,
            r_rad,
            w_hi,
            s2_skip,
            s3_skip,
            case_a,
            w_lo,
            cw_hi,
            lam,
        ),
        RppN3Sjm3WfCell::Aniso3Sjm3(c) => check_rpp_n3_sjm3_aniso3_skip(
            n,
            j,
            s2_skip,
            s3_skip,
            w_hi,
            case_a,
            &c.w_lo,
            &c.w_hi,
            &c.lam,
            &c.alpha_sq,
            &c.r1,
            &c.r2,
        ),
    }
}

#[inline]
pub fn max_non_sup_card_submod(n: i32, j: i32, s: i32, k_star: i32, rho: i32) -> i32 {
    if rho <= j - s - 2 {
        (n + rho - j - k_star).max(0)
    } else {
        (n - s - k_star).max(0)
    }
}

#[inline]
pub fn max_non_sup_sdiff_card_submod(n: i32, j: i32, s: i32, k_star: i32, rho: i32) -> i32 {
    if rho <= j - s - 1 {
        (n + rho - j - 1 - k_star).max(0)
    } else {
        (n - s - k_star).max(0)
    }
}

#[allow(clippy::too_many_arguments)]
fn check_rpp_n2_cell_q_inner(
    tangs: &[Tang],
    n: i32,
    j: i32,
    s: i32,
    k_g: i32,
    w_hi: Q,
    case_a: bool,
    w_lo: Q,
    w_hi_c: Q,
    lam: Q,
    a2: Q,
    r1: Q,
    r2: Q,
) -> Option<bool> {
    let g = q_new(1, (n + 1) as i128)?;
    let half = q_half();
    let w_g_hi = if case_a {
        q_min(w_hi_c, q_min(q_new(k_g as i128, 2)?, w_hi)?)?
    } else {
        q_min(w_hi_c, q_min(q_new(k_g as i128, 2)?, q_sub(w_hi, half)?)?)?
    };
    let w_off_hi = if case_a {
        q_max(q_zero(), q_sub(w_hi, q_max(half, w_lo)?)?)?
    } else {
        q_max(q_zero(), q_sub(w_hi, w_lo)?)?
    };
    let lam2 = q_sq(lam)?;
    let h_off_single = if lam.n == 0 {
        q_one()
    } else {
        q_add(q_one(), q_div(q_mul(lam2, half)?, w_lo)?)?
    };
    let oml2 = q_sq(q_sub(q_one(), lam)?)?;
    let h_g_up = q_add(q_one(), q_mul(oml2, q_sub(q_one(), q_div(w_lo, w_hi)?)?)?)?;
    let one_m_2g_sq = q_sq(q_sub(q_one(), q_mul(q_int(2), g)?)?)?;
    let r1_sq = q_sq(r1)?;
    let r2_sq = q_sq(r2)?;
    let two_kg_g = q_mul(q_int(2 * (k_g as i128)), g)?;

    if !(2 <= j - s
        && j <= n - 2
        && 2 <= k_g
        && k_g <= n - j
        && w_hi.n > 0
        && w_lo.n >= 0
        && q_le(w_lo, w_hi_c)?
        && lam.n >= 0
        && q_le(lam, q_one())?
        && (lam.n == 0 || w_lo.n > 0)
        && r1.n >= 0
        && r2.n >= 0
        && a2.n > 0
        && q_le(a2, q_one())?
        && q_le(r1_sq, q_mul(a2, r2_sq)?)?
        && q_le(q_mul(q_mul(q_int(8), r2_sq)?, h_off_single)?, one_m_2g_sq)?
        && q_le(q_mul(q_int(8), r1_sq)?, one_m_2g_sq)?
        && h_g_up.n >= 0
        && q_le(two_kg_g, q_int(2))?)
    {
        return Some(false);
    }
    let rhs_g = q_sq(q_sub(q_int(2), two_kg_g)?)?;
    if !check_tang_edge_q_inner(tangs, case_a, k_g, r1, w_g_hi, h_g_up, rhs_g)? {
        return Some(false);
    }

    let om_w_t = q_mul(
        oml2,
        q_max(q_zero(), q_sub(q_one(), q_div(q_max(half, w_lo)?, w_hi)?)?)?,
    )?;
    let om_w_f = q_mul(oml2, q_max(q_zero(), q_sub(q_one(), q_div(w_lo, w_hi)?)?)?)?;
    let r2_4 = q_mul(q_int(4), r2_sq)?;
    let r2_4_f = q_f64(r2_4);
    let w_hi_m_half = q_sub(w_hi, half)?;
    let lam2_div_wlo = if lam.n == 0 {
        q_zero()
    } else {
        q_div(lam2, w_lo)?
    };
    for off in 0..(j - s - 1) {
        let rho = off + 3;
        let max_a = if rho <= j - s {
            n + rho - j - 2 - k_g
        } else {
            n - s - k_g
        };
        for k_a in 1..=max_a {
            let k_h = k_g + k_a;
            let ka_h = q_half_mul(k_a);
            let kh_h = q_half_mul(k_h);
            let w_a = q_min(ka_h, w_off_hi)?;
            let tl = if lam.n == 0 {
                q_zero()
            } else {
                q_mul(lam2_div_wlo, w_a)?
            };
            let h_a = q_add(q_int(rho as i128), tl)?;
            let wh_plus_ka = q_add(w_hi_c, ka_h)?;
            let w_h_t = q_min(kh_h, q_min(wh_plus_ka, w_hi)?)?;
            let w_h_f = q_min(kh_h, q_min(wh_plus_ka, w_hi_m_half)?)?;
            let h_h_t = q_add(q_add(q_int((rho - 1) as i128), om_w_t)?, tl)?;
            let h_h_f = q_add(q_add(q_int((rho - 1) as i128), om_w_f)?, tl)?;
            let two_kh_g = q_mul(q_int(2 * (k_h as i128)), g)?;
            let direct_ok = if q_le(two_kh_g, q_int(rho as i128))? {
                let rhs_d = q_sq(q_sub(q_int(rho as i128), two_kh_g)?)?;
                check_tang_edge_q_r4(tangs, true, k_h, r2_4, r2_4_f, w_h_t, h_h_t, rhs_d)?
                    && (case_a || check_tang_edge_q_r4(tangs, false, k_h, r2_4, r2_4_f, w_h_f, h_h_f, rhs_d)?)
            } else {
                false
            };
            if direct_ok {
                continue;
            }
            let two_ka_g = q_mul(q_int(2 * (k_a as i128)), g)?;
            let split_ok = if q_le(two_ka_g, q_int((rho - 2) as i128))? {
                let rhs_s = q_sq(q_sub(q_int((rho - 2) as i128), two_ka_g)?)?;
                check_tang_edge_q_r4(tangs, !case_a, k_a, r2_4, r2_4_f, w_a, h_a, rhs_s)?
                    && (case_a || check_tang_edge_q_r4(tangs, false, k_a, r2_4, r2_4_f, w_a, h_a, rhs_s)?)
            } else {
                false
            };
            if !split_ok {
                return Some(false);
            }
        }
    }

    for off in 0..(j - s - 1) {
        let rho = off + 2;
        let max_disj = max_non_sup_card_submod(n, j, s, k_g, rho);
        let max_sd = max_non_sup_sdiff_card_submod(n, j, s, k_g, rho);
        for k_d in 1..=max_disj {
            let w_d = q_min(q_half_mul(k_d), w_off_hi)?;
            let h_d = if lam.n == 0 {
                q_int(rho as i128)
            } else {
                q_add(q_int(rho as i128), q_mul(lam2_div_wlo, w_d)?)?
            };
            let two_kd_g = q_mul(q_int(2 * (k_d as i128)), g)?;
            if q_lt(q_int(rho as i128), two_kd_g)? {
                return Some(false);
            }
            let rhs = q_sq(q_sub(q_int(rho as i128), two_kd_g)?)?;
            if !check_tang_edge_q_r4(tangs, !case_a, k_d, r2_4, r2_4_f, w_d, h_d, rhs)? {
                return Some(false);
            }
            if !case_a && !check_tang_edge_q_r4(tangs, false, k_d, r2_4, r2_4_f, w_d, h_d, rhs)? {
                return Some(false);
            }
        }
        for k_a in 1..=max_sd {
            let w_a = q_min(q_half_mul(k_a), w_off_hi)?;
            let h_a = if lam.n == 0 {
                q_int(rho as i128)
            } else {
                q_add(q_int(rho as i128), q_mul(lam2_div_wlo, w_a)?)?
            };
            let two_ka_g = q_mul(q_int(2 * (k_a as i128)), g)?;
            if q_lt(q_int((rho - 1) as i128), two_ka_g)? {
                return Some(false);
            }
            let rhs = q_sq(q_sub(q_int((rho - 1) as i128), two_ka_g)?)?;
            if !check_tang_edge_q_r4(tangs, !case_a, k_a, r2_4, r2_4_f, w_a, h_a, rhs)? {
                return Some(false);
            }
            if !case_a && !check_tang_edge_q_r4(tangs, false, k_a, r2_4, r2_4_f, w_a, h_a, rhs)? {
                return Some(false);
            }
        }
    }
    Some(true)
}

#[allow(clippy::too_many_arguments)]
pub fn check_rpp_n2_cell(
    n: i32,
    j: i32,
    s: i32,
    k_g: i32,
    w_hi: &BigRat,
    case_a: bool,
    w_lo: &BigRat,
    w_hi_c: &BigRat,
    lam: &BigRat,
    a2: &BigRat,
    r1: &BigRat,
    r2: &BigRat,
) -> bool {
    let tangs = get_tangents();
    if let (Some(whq), Some(wlq), Some(whcq), Some(lq), Some(a2q), Some(r1q), Some(r2q)) = (
        q_from_big(w_hi),
        q_from_big(w_lo),
        q_from_big(w_hi_c),
        q_from_big(lam),
        q_from_big(a2),
        q_from_big(r1),
        q_from_big(r2),
    ) {
        if let Some(res) = check_rpp_n2_cell_q_inner(
            tangs, n, j, s, k_g, whq, case_a, wlq, whcq, lq, a2q, r1q, r2q,
        ) {
            return res;
        }
    }
    // Exact BigRat fallback
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let zero = BigRat::zero();
    let bmin = |a: BigRat, b: BigRat| if a <= b { a } else { b };
    let bmax = |a: BigRat, b: BigRat| if a >= b { a } else { b };

    let w_g_hi = if case_a {
        bmin(w_hi_c.clone(), bmin(BigRat::from_i128(k_g as i128, 2), w_hi.clone()))
    } else {
        bmin(w_hi_c.clone(), bmin(BigRat::from_i128(k_g as i128, 2), w_hi.sub(&half)))
    };
    let w_off_hi = if case_a {
        bmax(zero.clone(), w_hi.sub(&bmax(half.clone(), w_lo.clone())))
    } else {
        bmax(zero.clone(), w_hi.sub(w_lo))
    };
    let lam2 = lam.sq();
    let h_off_single = if lam.is_zero() {
        one.clone()
    } else {
        one.add(&lam2.mul(&half).div(w_lo))
    };
    let oml2 = one.sub(lam).sq();
    let h_g_up = one.add(&oml2.mul(&one.sub(&w_lo.div(w_hi))));
    let one_m_2g_sq = one.sub(&BigRat::from_int(2).mul(&g)).sq();
    let r1_sq = r1.sq();
    let r2_sq = r2.sq();
    let two_kg_g = BigRat::from_int(2 * (k_g as i128)).mul(&g);

    if !(2 <= j - s
        && j <= n - 2
        && 2 <= k_g
        && k_g <= n - j
        && w_hi.is_pos()
        && w_lo.is_nonneg()
        && w_lo <= w_hi_c
        && lam.is_nonneg()
        && lam <= &one
        && (lam.is_zero() || w_lo.is_pos())
        && r1.is_nonneg()
        && r2.is_nonneg()
        && a2.is_pos()
        && a2 <= &one
        && r1_sq <= a2.mul(&r2_sq)
        && BigRat::from_int(8).mul(&r2_sq).mul(&h_off_single) <= one_m_2g_sq
        && BigRat::from_int(8).mul(&r1_sq) <= one_m_2g_sq
        && h_g_up.is_nonneg()
        && two_kg_g <= BigRat::from_int(2))
    {
        return false;
    }
    let rhs_g = BigRat::from_int(2).sub(&two_kg_g).sq();
    if !check_tang_edge(case_a, k_g, r1, &w_g_hi, &h_g_up, &rhs_g) {
        return false;
    }
    let om_w_t = oml2.mul(&bmax(zero.clone(), one.sub(&bmax(half.clone(), w_lo.clone()).div(w_hi))));
    let om_w_f = oml2.mul(&bmax(zero.clone(), one.sub(&w_lo.div(w_hi))));
    for off in 0..(j - s - 1) {
        let rho = off + 3;
        let max_a = if rho <= j - s { n + rho - j - 2 - k_g } else { n - s - k_g };
        for k_a in 1..=max_a {
            let k_h = k_g + k_a;
            let w_a = bmin(BigRat::from_i128(k_a as i128, 2), w_off_hi.clone());
            let tl = if lam.is_zero() { zero.clone() } else { lam2.mul(&w_a).div(w_lo) };
            let h_a = BigRat::from_int(rho as i128).add(&tl);
            let w_h_t = bmin(
                BigRat::from_i128(k_h as i128, 2),
                bmin(w_hi_c.add(&BigRat::from_i128(k_a as i128, 2)), w_hi.clone()),
            );
            let w_h_f = bmin(
                BigRat::from_i128(k_h as i128, 2),
                bmin(w_hi_c.add(&BigRat::from_i128(k_a as i128, 2)), w_hi.sub(&half)),
            );
            let h_h_t = BigRat::from_int((rho - 1) as i128).add(&om_w_t).add(&tl);
            let h_h_f = BigRat::from_int((rho - 1) as i128).add(&om_w_f).add(&tl);
            let two_kh_g = BigRat::from_int(2 * (k_h as i128)).mul(&g);
            let rho_b = BigRat::from_int(rho as i128);
            let direct_ok = if two_kh_g <= rho_b {
                let rhs_d = rho_b.sub(&two_kh_g).sq();
                check_tang_edge(true, k_h, r2, &w_h_t, &h_h_t, &rhs_d)
                    && (case_a || check_tang_edge(false, k_h, r2, &w_h_f, &h_h_f, &rhs_d))
            } else {
                false
            };
            if direct_ok {
                continue;
            }
            let two_ka_g = BigRat::from_int(2 * (k_a as i128)).mul(&g);
            let rm2 = BigRat::from_int((rho - 2) as i128);
            let split_ok = if two_ka_g <= rm2 {
                let rhs_s = rm2.sub(&two_ka_g).sq();
                check_tang_edge(!case_a, k_a, r2, &w_a, &h_a, &rhs_s)
                    && check_tang_edge(false, k_a, r2, &w_a, &h_a, &rhs_s)
            } else {
                false
            };
            if !split_ok {
                return false;
            }
        }
    }
    for off in 0..(j - s - 1) {
        let rho = off + 2;
        let max_disj = max_non_sup_card_submod(n, j, s, k_g, rho);
        let max_sd = max_non_sup_sdiff_card_submod(n, j, s, k_g, rho);
        let rho_b = BigRat::from_int(rho as i128);
        let rm1 = BigRat::from_int((rho - 1) as i128);
        for k_d in 1..=max_disj {
            let w_d = bmin(BigRat::from_i128(k_d as i128, 2), w_off_hi.clone());
            let h_d = if lam.is_zero() {
                rho_b.clone()
            } else {
                rho_b.add(&lam2.mul(&w_d).div(w_lo))
            };
            let two_kd_g = BigRat::from_int(2 * (k_d as i128)).mul(&g);
            if rho_b < two_kd_g {
                return false;
            }
            let rhs = rho_b.sub(&two_kd_g).sq();
            if !check_tang_edge(!case_a, k_d, r2, &w_d, &h_d, &rhs)
                || !check_tang_edge(false, k_d, r2, &w_d, &h_d, &rhs)
            {
                return false;
            }
        }
        for k_a in 1..=max_sd {
            let w_a = bmin(BigRat::from_i128(k_a as i128, 2), w_off_hi.clone());
            let h_a = if lam.is_zero() {
                rho_b.clone()
            } else {
                rho_b.add(&lam2.mul(&w_a).div(w_lo))
            };
            let two_ka_g = BigRat::from_int(2 * (k_a as i128)).mul(&g);
            if rm1 < two_ka_g {
                return false;
            }
            let rhs = rm1.sub(&two_ka_g).sq();
            if !check_tang_edge(!case_a, k_a, r2, &w_a, &h_a, &rhs)
                || !check_tang_edge(false, k_a, r2, &w_a, &h_a, &rhs)
            {
                return false;
            }
        }
    }
    true
}

#[inline]
pub fn q_tang_ub_f(has_k0: bool, k: i32, w_hi_f: f64) -> f64 {
    if k <= 0 {
        return 0.0;
    }
    if has_k0 && k == 1 {
        return 2.0;
    }
    let kf = k as f64;
    let best = 2.0 * kf;
    let q_env = if has_k0 {
        let w_rem = (w_hi_f - 0.5).max(0.0);
        let seg = lookup_tang_env(w_rem / (kf - 1.0));
        2.0 + (kf - 1.0) * seg.af + seg.bf * w_rem
    } else {
        let seg = lookup_tang_env(w_hi_f / kf);
        kf * seg.af + seg.bf * w_hi_f
    };
    best.min(q_env)
}

#[allow(clippy::too_many_arguments)]
pub fn est_r2_r1_f(
    n: i32,
    j: i32,
    s: i32,
    k_g: i32,
    w_hi_f: f64,
    case_a: bool,
    cl_f: f64,
    ch_f: f64,
    lam_f: f64,
    r_t3w_sq_cap_f: Option<f64>,
) -> (f64, f64) {
    let g = 1.0 / ((n + 1) as f64);
    if 2.0 * (k_g as f64) * g > 2.0 {
        return (0.0, 0.0);
    }
    let w_off_hi = if case_a {
        (w_hi_f - cl_f.max(0.5)).max(0.0)
    } else {
        (w_hi_f - cl_f).max(0.0)
    };
    let h_off_s = if lam_f == 0.0 {
        1.0
    } else {
        1.0 + lam_f * lam_f * 0.5 / cl_f
    };
    let mut r2_sq = ((1.0 - 2.0 * g).powi(2)) / (8.0 * h_off_s);
    if let Some(cap) = r_t3w_sq_cap_f {
        r2_sq = r2_sq.min(cap / h_off_s);
    }
    if r2_sq <= 0.0 {
        return (0.0, 0.0);
    }
    let om2 = (1.0 - lam_f) * (1.0 - lam_f);
    let lam2 = lam_f * lam_f;

    for off in 0..(j - s - 1) {
        let rho = off + 3;
        let max_a = if rho <= j - s {
            n + rho - j - 2 - k_g
        } else {
            n - s - k_g
        };
        let rhof = rho as f64;
        for k_a in 1..=max_a {
            let k_h = k_g + k_a;
            let w_a = (0.5 * (k_a as f64)).min(w_off_hi);
            let tl = if lam_f == 0.0 { 0.0 } else { lam2 * w_a / cl_f };
            let h_a = rhof + tl;
            let mut r2_dir = 0.0;
            if 2.0 * (k_h as f64) * g <= rhof {
                let rhs_d = (rhof - 2.0 * (k_h as f64) * g).powi(2);
                let w_ht = (0.5 * (k_h as f64)).min((ch_f + 0.5 * (k_a as f64)).min(w_hi_f));
                let h_ht = (rhof - 1.0) + om2 * (1.0 - cl_f.max(0.5) / w_hi_f).max(0.0) + tl;
                let qt = q_tang_ub_f(true, k_h, w_ht);
                r2_dir = if qt > 0.0 && h_ht > 0.0 {
                    rhs_d / (4.0 * qt * h_ht)
                } else {
                    1e9
                };
                if !case_a {
                    let w_hf = (0.5 * (k_h as f64)).min((ch_f + 0.5 * (k_a as f64)).min(w_hi_f - 0.5));
                    let h_hf = (rhof - 1.0) + om2 * (1.0 - cl_f / w_hi_f).max(0.0) + tl;
                    let qf = q_tang_ub_f(false, k_h, w_hf);
                    if qf > 0.0 && h_hf > 0.0 {
                        r2_dir = r2_dir.min(rhs_d / (4.0 * qf * h_hf));
                    }
                }
            }
            let mut r2_spl = 0.0;
            if 2.0 * (k_a as f64) * g <= rhof - 2.0 {
                let rhs_s = (rhof - 2.0 - 2.0 * (k_a as f64) * g).powi(2);
                let qm = q_tang_ub_f(!case_a, k_a, w_a).max(q_tang_ub_f(false, k_a, w_a));
                r2_spl = if qm > 0.0 && h_a > 0.0 {
                    rhs_s / (4.0 * qm * h_a)
                } else {
                    1e9
                };
            }
            let lim = r2_dir.max(r2_spl);
            if lim < r2_sq {
                r2_sq = lim;
                if r2_sq <= 0.0 {
                    return (0.0, 0.0);
                }
            }
        }
    }

    for off in 0..(j - s - 1) {
        let rho = off + 2;
        let rhof = rho as f64;
        let max_disj = max_non_sup_card_submod(n, j, s, k_g, rho);
        let max_sd = max_non_sup_sdiff_card_submod(n, j, s, k_g, rho);
        for k_d in 1..=max_disj {
            if 2.0 * (k_d as f64) * g > rhof {
                return (0.0, 0.0);
            }
            let w_d = (0.5 * (k_d as f64)).min(w_off_hi);
            let h_d = if lam_f == 0.0 { rhof } else { rhof + lam2 * w_d / cl_f };
            let rhs = (rhof - 2.0 * (k_d as f64) * g).powi(2);
            let qm = q_tang_ub_f(!case_a, k_d, w_d).max(q_tang_ub_f(false, k_d, w_d));
            if qm > 0.0 && h_d > 0.0 {
                let lim = rhs / (4.0 * qm * h_d);
                if lim < r2_sq {
                    r2_sq = lim;
                }
            }
        }
        for k_a in 1..=max_sd {
            if 2.0 * (k_a as f64) * g > rhof - 1.0 {
                return (0.0, 0.0);
            }
            let w_a = (0.5 * (k_a as f64)).min(w_off_hi);
            let h_a = if lam_f == 0.0 { rhof } else { rhof + lam2 * w_a / cl_f };
            let rhs = (rhof - 1.0 - 2.0 * (k_a as f64) * g).powi(2);
            let qm = q_tang_ub_f(!case_a, k_a, w_a).max(q_tang_ub_f(false, k_a, w_a));
            if qm > 0.0 && h_a > 0.0 {
                let lim = rhs / (4.0 * qm * h_a);
                if lim < r2_sq {
                    r2_sq = lim;
                }
            }
        }
        if r2_sq <= 0.0 {
            return (0.0, 0.0);
        }
    }

    let w_g_hi = if case_a {
        ch_f.min((0.5 * (k_g as f64)).min(w_hi_f))
    } else {
        ch_f.min((0.5 * (k_g as f64)).min(w_hi_f - 0.5))
    };
    let h_g_up = 1.0 + om2 * (1.0 - cl_f / w_hi_f);
    if h_g_up <= 0.0 {
        return (0.0, 0.0);
    }
    let rhs_g = (2.0 - 2.0 * (k_g as f64) * g).powi(2);
    let qg = q_tang_ub_f(case_a, k_g, w_g_hi);
    let lim_g = if qg > 0.0 {
        rhs_g / (4.0 * qg * h_g_up)
    } else {
        1e9
    };
    let r1_sq = r2_sq.min(((1.0 - 2.0 * g).powi(2)) / 8.0).min(lim_g);
    if r1_sq <= 0.0 {
        return (0.0, 0.0);
    }
    (r1_sq.sqrt(), r2_sq.sqrt())
}

// ============================================================================
// HKZ-3 anisotropic lifts (exact Q + BigRat fallback + f64)
// ============================================================================

struct Hkz3Consts {
    tail_q: Vec<Q>,
    adj_q: Vec<Q>,
    #[allow(dead_code)]
    adj3_q: Vec<Q>,
    inv_tail_q: Vec<Q>,
    inv_adj_q: Vec<Q>,
    inv_adj3_q: Vec<Q>,
    tail_big: Vec<BigRat>,
    adj_big: Vec<BigRat>,
    adj3_big: Vec<BigRat>,
    tail_f: Vec<f64>,
    adj_f: Vec<f64>,
    #[allow(dead_code)]
    adj3_f: Vec<f64>,
}

static HKZ3_CONSTS: OnceLock<Hkz3Consts> = OnceLock::new();

fn get_hkz3_consts() -> &'static Hkz3Consts {
    HKZ3_CONSTS.get_or_init(|| {
        let mut tail_q = vec![q_zero(); 26];
        let mut adj_q = vec![q_zero(); 26];
        let mut adj3_q = vec![q_zero(); 26];
        let mut tail_big = vec![BigRat::zero(); 26];
        let mut adj_big = vec![BigRat::zero(); 26];
        let mut adj3_big = vec![BigRat::zero(); 26];
        tail_q[1] = q_one();
        tail_q[2] = q_new(7, 4).unwrap();
        tail_q[3] = q_new(29, 12).unwrap();
        tail_big[1] = BigRat::one();
        tail_big[2] = BigRat::from_i128(7, 4);
        tail_big[3] = BigRat::from_i128(29, 12);
        let q34 = q_new(3, 4).unwrap();
        let b34 = BigRat::from_i128(3, 4);
        for l in 4..26 {
            tail_q[l] = q_add(q_one(), q_mul(q34, tail_q[l - 1]).unwrap()).unwrap();
            tail_big[l] = BigRat::one().add(&b34.mul(&tail_big[l - 1]));
        }
        adj_q[2] = q_one();
        adj_q[3] = q_new(4, 3).unwrap();
        adj_big[2] = BigRat::one();
        adj_big[3] = BigRat::from_i128(4, 3);
        let q37 = q_new(3, 7).unwrap();
        let b37 = BigRat::from_i128(3, 7);
        for l in 4..26 {
            adj_q[l] = q_add(q_one(), q_mul(q37, q_sub(tail_q[l - 1], q_one()).unwrap()).unwrap()).unwrap();
            adj_big[l] = BigRat::one().add(&b37.mul(&tail_big[l - 1].sub(&BigRat::one())));
        }
        adj3_q[3] = q_one();
        adj3_big[3] = BigRat::one();
        let q14 = q_new(1, 4).unwrap();
        let b14 = BigRat::from_i128(1, 4);
        for l in 4..26 {
            adj3_q[l] = q_add(q_one(), q_mul(q14, q_sub(tail_q[l - 2], q_one()).unwrap()).unwrap()).unwrap();
            adj3_big[l] = BigRat::one().add(&b14.mul(&tail_big[l - 2].sub(&BigRat::one())));
        }
        let inv_tail_q = tail_q
            .iter()
            .map(|&q| if q.n != 0 { Q { n: q.d, d: q.n } } else { q_zero() })
            .collect();
        let inv_adj_q = adj_q
            .iter()
            .map(|&q| if q.n != 0 { Q { n: q.d, d: q.n } } else { q_zero() })
            .collect();
        let inv_adj3_q = adj3_q
            .iter()
            .map(|&q| if q.n != 0 { Q { n: q.d, d: q.n } } else { q_zero() })
            .collect();
        let tail_f = tail_q.iter().map(|&q| q_f64(q)).collect();
        let adj_f = adj_q.iter().map(|&q| q_f64(q)).collect();
        let adj3_f = adj3_q.iter().map(|&q| q_f64(q)).collect();
        Hkz3Consts {
            tail_q,
            adj_q,
            adj3_q,
            inv_tail_q,
            inv_adj_q,
            inv_adj3_q,
            tail_big,
            adj_big,
            adj3_big,
            tail_f,
            adj_f,
            adj3_f,
        }
    })
}

/// Upgraded Wave N3-W4 3-step HKZ-3 constants matching:
/// - `Hkz3VoronoiN3.hkz3TailConstN3`
/// - `QuarticN3DeepHkz3LiftKernel.hkz3AdjConstN3Exact`
/// - `QuarticN3DeepHkz3LiftKernel.hkz3Adj3ConstN3`
fn get_hkz3_consts_n3() -> &'static Hkz3Consts {
    static HKZ3_N3: OnceLock<Hkz3Consts> = OnceLock::new();
    HKZ3_N3.get_or_init(|| {
        let mut tail_q = vec![q_zero(); 26];
        let mut adj_q = vec![q_zero(); 26];
        let mut adj3_q = vec![q_zero(); 26];
        let mut tail_big = vec![BigRat::zero(); 26];
        let mut adj_big = vec![BigRat::zero(); 26];
        let mut adj3_big = vec![BigRat::zero(); 26];

        let tail_tbl: [(usize, i128, i128); 16] = [
            (1, 1, 1),
            (2, 7, 4),
            (3, 29, 12),
            (4, 2899, 1000),
            (5, 3312, 1000),
            (6, 3622, 1000),
            (7, 3878, 1000),
            (8, 4076, 1000),
            (9, 4236, 1000),
            (10, 4361, 1000),
            (11, 4461, 1000),
            (12, 4540, 1000),
            (13, 4603, 1000),
            (14, 4653, 1000),
            (15, 4693, 1000),
            (16, 4724, 1000),
        ];
        for (l, num, den) in tail_tbl {
            tail_q[l] = q_new(num, den).unwrap();
            tail_big[l] = BigRat::from_i128(num, den);
        }
        let q34 = q_new(3, 4).unwrap();
        let b34 = BigRat::from_i128(3, 4);
        for l in 17..26 {
            tail_q[l] = q_add(q_one(), q_mul(q34, tail_q[l - 1]).unwrap()).unwrap();
            tail_big[l] = BigRat::one().add(&b34.mul(&tail_big[l - 1]));
        }

        let adj_tbl: [(usize, i128, i128); 15] = [
            (2, 1, 1),
            (3, 4, 3),
            (4, 1623, 1000),
            (5, 1842, 1000),
            (6, 2021, 1000),
            (7, 2161, 1000),
            (8, 2273, 1000),
            (9, 2361, 1000),
            (10, 2431, 1000),
            (11, 2487, 1000),
            (12, 2531, 1000),
            (13, 2566, 1000),
            (14, 2594, 1000),
            (15, 2616, 1000),
            (16, 2634, 1000),
        ];
        for (l, num, den) in adj_tbl {
            adj_q[l] = q_new(num, den).unwrap();
            adj_big[l] = BigRat::from_i128(num, den);
        }
        let q37 = q_new(3, 7).unwrap();
        let b37 = BigRat::from_i128(3, 7);
        for l in 17..26 {
            adj_q[l] = q_add(q_one(), q_mul(q37, q_sub(tail_q[l - 1], q_one()).unwrap()).unwrap()).unwrap();
            adj_big[l] = BigRat::one().add(&b37.mul(&tail_big[l - 1].sub(&BigRat::one())));
        }

        adj3_q[3] = q_one();
        adj3_big[3] = BigRat::one();
        let q14 = q_new(1, 4).unwrap();
        let b14 = BigRat::from_i128(1, 4);
        for l in 4..26 {
            adj3_q[l] = q_add(q_one(), q_mul(q14, q_sub(tail_q[l - 2], q_one()).unwrap()).unwrap()).unwrap();
            adj3_big[l] = BigRat::one().add(&b14.mul(&tail_big[l - 2].sub(&BigRat::one())));
        }

        let inv_tail_q = tail_q
            .iter()
            .map(|&q| if q.n != 0 { Q { n: q.d, d: q.n } } else { q_zero() })
            .collect();
        let inv_adj_q = adj_q
            .iter()
            .map(|&q| if q.n != 0 { Q { n: q.d, d: q.n } } else { q_zero() })
            .collect();
        let inv_adj3_q = adj3_q
            .iter()
            .map(|&q| if q.n != 0 { Q { n: q.d, d: q.n } } else { q_zero() })
            .collect();
        let tail_f = tail_q.iter().map(|&q| q_f64(q)).collect();
        let adj_f = adj_q.iter().map(|&q| q_f64(q)).collect();
        let adj3_f = adj3_q.iter().map(|&q| q_f64(q)).collect();
        Hkz3Consts {
            tail_q,
            adj_q,
            adj3_q,
            inv_tail_q,
            inv_adj_q,
            inv_adj3_q,
            tail_big,
            adj_big,
            adj3_big,
            tail_f,
            adj_f,
            adj3_f,
        }
    })
}

fn lift_aniso1_f_with(c: &Hkz3Consts, j: usize, c1: f64, a2: f64, prev_fs_f: &[f64]) -> f64 {
    if j == 0 {
        return c1;
    }
    let om = 1.0 - a2;
    let mut best = c1 / (a2 + om / c.tail_f[j]);
    for a in 1..j {
        let fa = if a - 1 < prev_fs_f.len() { prev_fs_f[a - 1] } else { 0.0 };
        let ct = c.tail_f[j - a];
        let v = (c1 + (om / ct) * fa) / (a2 + om / ct);
        if v < best {
            best = v;
        }
    }
    best
}

pub fn lift_aniso1_f(j: usize, c1: f64, a2: f64, prev_fs_f: &[f64]) -> f64 {
    lift_aniso1_f_with(get_hkz3_consts(), j, c1, a2, prev_fs_f)
}

pub fn lift_aniso1_n3_f(j: usize, c1: f64, a2: f64, prev_fs_f: &[f64]) -> f64 {
    lift_aniso1_f_with(get_hkz3_consts_n3(), j, c1, a2, prev_fs_f)
}

fn lift_aniso2_f_with(c: &Hkz3Consts, j: usize, c2: f64, a2: f64, prev_fs_f: &[f64]) -> f64 {
    if j < 2 {
        return 0.0;
    }
    let om = 1.0 - a2;
    let mut best = 1e30_f64;
    for a in 0..j {
        let fa = if a == 0 {
            0.0
        } else if a - 1 < prev_fs_f.len() {
            prev_fs_f[a - 1]
        } else {
            0.0
        };
        for b in (a + 1)..j {
            let v = if b == a + 1 {
                let ca = c.adj_f[j - a];
                (c2 + (om / ca) * fa) / (a2 + om / ca)
            } else {
                let fb = if b - 1 < prev_fs_f.len() { prev_fs_f[b - 1] } else { 0.0 };
                let ca = c.tail_f[b - a];
                let cb = c.tail_f[j - b];
                if cb <= ca {
                    (c2 + om * (fa / ca + fb * (1.0 / cb - 1.0 / ca))) / (a2 + om / cb)
                } else {
                    (c2 + (om / ca) * fa) / (a2 + om / ca)
                }
            };
            if v < best {
                best = v;
            }
        }
    }
    best
}

pub fn lift_aniso2_f(j: usize, c2: f64, a2: f64, prev_fs_f: &[f64]) -> f64 {
    lift_aniso2_f_with(get_hkz3_consts(), j, c2, a2, prev_fs_f)
}

pub fn lift_aniso2_n3_f(j: usize, c2: f64, a2: f64, prev_fs_f: &[f64]) -> f64 {
    lift_aniso2_f_with(get_hkz3_consts_n3(), j, c2, a2, prev_fs_f)
}

fn lift_aniso1_ge_q_with(c: &Hkz3Consts, j: usize, c1: Q, a2: Q, prev_fs: &[Q], ft: Q) -> Option<bool> {
    if j == 0 {
        return q_le(ft, c1);
    }
    if j >= c.tail_q.len() {
        return None;
    }
    let om = q_sub(q_one(), a2)?;
    if a2.n < 0 || om.n < 0 || (a2.n == 0 && om.n == 0) {
        return None;
    }
    // (c1 + (om/ct)*fa) / (a2 + om/ct) < ft  <=>  c1 - ft*a2 < (om/ct)*(ft - fa)
    let diff_c = q_sub(c1, q_mul(ft, a2)?)?;
    for a in 0..j {
        let inv_ct = c.inv_tail_q[j - a];
        let fa = if a == 0 {
            q_zero()
        } else if a - 1 < prev_fs.len() {
            prev_fs[a - 1]
        } else {
            q_zero()
        };
        if q_lt_mul3(diff_c, om, inv_ct, q_sub(ft, fa)?)? {
            return Some(false);
        }
    }
    Some(true)
}

fn lift_aniso1_ge_with(c: &Hkz3Consts, j: usize, c1: &BigRat, a2: &BigRat, prev_fs: &[BigRat], ft: &BigRat) -> bool {
    if prev_fs.len() <= 32 {
        if let (Some(c1q), Some(a2q), Some(ftq)) = (q_from_big(c1), q_from_big(a2), q_from_big(ft)) {
            let mut pqs = [q_zero(); 32];
            let mut all_ok = true;
            for (i, pf) in prev_fs.iter().enumerate() {
                if let Some(pq) = q_from_big(pf) {
                    pqs[i] = pq;
                } else {
                    all_ok = false;
                    break;
                }
            }
            if all_ok {
                if let Some(res) = lift_aniso1_ge_q_with(c, j, c1q, a2q, &pqs[..prev_fs.len()], ftq) {
                    return res;
                }
            }
        }
    }
    if j == 0 {
        return ft <= c1;
    }
    let om = BigRat::one().sub(a2);
    for a in 0..j {
        let ct = &c.tail_big[j - a];
        let om_ct = om.div(ct);
        let den = a2.add(&om_ct);
        let num = if a == 0 {
            c1.clone()
        } else {
            let p_prev = prev_fs.get(a - 1).cloned().unwrap_or_else(BigRat::zero);
            c1.add(&om_ct.mul(&p_prev))
        };
        if &num.div(&den) < ft {
            return false;
        }
    }
    true
}

pub fn lift_aniso1_ge(j: usize, c1: &BigRat, a2: &BigRat, prev_fs: &[BigRat], ft: &BigRat) -> bool {
    lift_aniso1_ge_with(get_hkz3_consts(), j, c1, a2, prev_fs, ft)
}

pub fn lift_aniso1_n3_ge(j: usize, c1: &BigRat, a2: &BigRat, prev_fs: &[BigRat], ft: &BigRat) -> bool {
    lift_aniso1_ge_with(get_hkz3_consts_n3(), j, c1, a2, prev_fs, ft)
}

fn lift_aniso2_ge_q_with(c: &Hkz3Consts, j: usize, c2: Q, a2: Q, prev_fs: &[Q], ft: Q) -> Option<bool> {
    if j < 2 {
        return q_le(ft, q_zero());
    }
    if j >= c.tail_q.len() {
        return None;
    }
    let om = q_sub(q_one(), a2)?;
    if a2.n < 0 || om.n < 0 || (a2.n == 0 && om.n == 0) {
        return None;
    }
    let diff_c = q_sub(c2, q_mul(ft, a2)?)?;
    for a in 0..j {
        let fa = if a == 0 {
            q_zero()
        } else if a - 1 < prev_fs.len() {
            prev_fs[a - 1]
        } else {
            q_zero()
        };
        let ft_m_fa = q_sub(ft, fa)?;
        for b in (a + 1)..j {
            let fail = if b == a + 1 {
                let inv_ca = c.inv_adj_q[j - a];
                q_lt_mul3(diff_c, om, inv_ca, ft_m_fa)?
            } else {
                let fb = if b - 1 < prev_fs.len() { prev_fs[b - 1] } else { q_zero() };
                let ca = c.tail_q[b - a];
                let cb = c.tail_q[j - b];
                if q_le(cb, ca)? {
                    let inv_ca = c.inv_tail_q[b - a];
                    let inv_cb = c.inv_tail_q[j - b];
                    // diff_c < om * ((ft - fb)/cb + (fb - fa)/ca)
                    let t1 = q_mul(q_sub(ft, fb)?, inv_cb)?;
                    let t2 = q_mul(q_sub(fb, fa)?, inv_ca)?;
                    q_lt(diff_c, q_mul(om, q_add(t1, t2)?)?)?
                } else {
                    let inv_ca = c.inv_tail_q[b - a];
                    q_lt_mul3(diff_c, om, inv_ca, ft_m_fa)?
                }
            };
            if fail {
                return Some(false);
            }
        }
    }
    Some(true)
}

fn lift_aniso2_ge_with(c: &Hkz3Consts, j: usize, c2: &BigRat, a2: &BigRat, prev_fs: &[BigRat], ft: &BigRat) -> bool {
    if prev_fs.len() <= 32 {
        if let (Some(c2q), Some(a2q), Some(ftq)) = (q_from_big(c2), q_from_big(a2), q_from_big(ft)) {
            let mut pqs = [q_zero(); 32];
            let mut all_ok = true;
            for (i, pf) in prev_fs.iter().enumerate() {
                if let Some(pq) = q_from_big(pf) {
                    pqs[i] = pq;
                } else {
                    all_ok = false;
                    break;
                }
            }
            if all_ok {
                if let Some(res) = lift_aniso2_ge_q_with(c, j, c2q, a2q, &pqs[..prev_fs.len()], ftq) {
                    return res;
                }
            }
        }
    }
    if j < 2 {
        return ft <= &BigRat::zero();
    }
    let om = BigRat::one().sub(a2);
    for a in 0..j {
        let fa = if a == 0 {
            BigRat::zero()
        } else {
            prev_fs.get(a - 1).cloned().unwrap_or_else(BigRat::zero)
        };
        for b in (a + 1)..j {
            let v = if b == a + 1 {
                let ca = &c.adj_big[j - a];
                let om_ca = om.div(ca);
                c2.add(&om_ca.mul(&fa)).div(&a2.add(&om_ca))
            } else {
                let fb = prev_fs.get(b - 1).cloned().unwrap_or_else(BigRat::zero);
                let ca = &c.tail_big[b - a];
                let cb = &c.tail_big[j - b];
                if cb <= ca {
                    let inv_ca = ca.recip();
                    let inv_cb = cb.recip();
                    let diff_inv = inv_cb.sub(&inv_ca);
                    let term = fa.mul(&inv_ca).add(&fb.mul(&diff_inv));
                    c2.add(&om.mul(&term)).div(&a2.add(&om.mul(&inv_cb)))
                } else {
                    let om_ca = om.div(ca);
                    c2.add(&om_ca.mul(&fa)).div(&a2.add(&om_ca))
                }
            };
            if &v < ft {
                return false;
            }
        }
    }
    true
}

pub fn lift_aniso2_ge(j: usize, c2: &BigRat, a2: &BigRat, prev_fs: &[BigRat], ft: &BigRat) -> bool {
    lift_aniso2_ge_with(get_hkz3_consts(), j, c2, a2, prev_fs, ft)
}

pub fn lift_aniso2_n3_ge(j: usize, c2: &BigRat, a2: &BigRat, prev_fs: &[BigRat], ft: &BigRat) -> bool {
    lift_aniso2_ge_with(get_hkz3_consts_n3(), j, c2, a2, prev_fs, ft)
}

// ============================================================================
// Exact Quartic Functions & Taylor Exp / RatLogCert
// ============================================================================

pub fn speed_weight_quartic_tq(t: &BigRat) -> BigRat {
    BigRat::one().add(t)
}

pub fn rpp_w_quartic_tq(t: &BigRat) -> BigRat {
    t.pow(8).div(&BigRat::one().add(t))
}

pub fn hi_quartic_q(t: &BigRat) -> BigRat {
    let t8 = t.pow(8);
    let num = BigRat::from_int(8).add(&BigRat::from_int(7).mul(t));
    let den = BigRat::one().add(t).sq();
    t8.mul(&num).div(&den)
}

pub fn h_out_quartic_q(t: &BigRat) -> BigRat {
    let t8 = t.pow(8);
    let num = BigRat::from_int(8).add(&BigRat::from_int(7).mul(t));
    let den = BigRat::one().add(t);
    t8.mul(&num).div(&den)
}

pub fn psi_quartic_q(t: &BigRat) -> BigRat {
    let t7 = t.pow(7);
    let poly = BigRat::from_int(64)
        .add(&BigRat::from_int(111).mul(t))
        .add(&BigRat::from_int(49).mul(&t.sq()));
    t7.mul(&poly).div(&BigRat::one().add(t))
}

pub fn jensen_alpha_quartic_q(t0: &BigRat) -> BigRat {
    BigRat::from_int(8)
        .mul(&BigRat::one().add(t0).sq())
        .div(&BigRat::from_int(8).add(&BigRat::from_int(7).mul(t0)))
}

pub fn jensen_beta_quartic_q(t0: &BigRat) -> BigRat {
    t0.pow(9).div(&BigRat::from_int(8).add(&BigRat::from_int(7).mul(t0)))
}

pub fn taylor_exp_lo_step_big(y: &BigRat) -> BigRat {
    let y2 = y.sq();
    let y3 = y2.mul(y);
    let y4 = y2.sq();
    BigRat::one()
        .add(y)
        .add(&y2.div(&BigRat::from_int(2)))
        .add(&y3.div(&BigRat::from_int(6)))
        .add(&y4.div(&BigRat::from_int(24)))
}

pub fn taylor_exp_lo_big(k_steps: u32, x: &BigRat) -> BigRat {
    taylor_exp_lo_step_big(&x.div(&BigRat::from_int(k_steps as i128))).pow(k_steps)
}

pub fn taylor_exp_neg_lo_step_big(y: &BigRat) -> BigRat {
    let y2 = y.sq();
    let y3 = y2.mul(y);
    let y4 = y2.sq();
    let y5 = y4.mul(y);
    BigRat::one()
        .sub(y)
        .add(&y2.div(&BigRat::from_int(2)))
        .sub(&y3.div(&BigRat::from_int(6)))
        .add(&y4.div(&BigRat::from_int(24)))
        .sub(&y5.div(&BigRat::from_int(120)))
}

fn taylor_step_biguint(x_neg: bool, a: &BigUint, b: &BigUint) -> Option<(BigUint, BigUint)> {
    if a.is_zero() {
        let one = BigUint::one();
        return Some((one.clone(), one));
    }
    let a2 = a.mul(a);
    let b2 = b.mul(b);
    let a3 = a2.mul(a);
    let b3 = b2.mul(b);
    let a4 = a2.mul(&a2);
    let b4 = b2.mul(&b2);
    if x_neg {
        let sd = b4.mul_u64(24);
        let sn = sd
            .add(&a.mul(&b3).mul_u64(24))
            .add(&a2.mul(&b2).mul_u64(12))
            .add(&a3.mul(b).mul_u64(4))
            .add(&a4);
        Some((sn, sd))
    } else {
        let a5 = a4.mul(a);
        let b5 = b4.mul(b);
        let sd = b5.mul_u64(120);
        let pos = sd
            .add(&a2.mul(&b3).mul_u64(60))
            .add(&a4.mul(b).mul_u64(5));
        let neg = a
            .mul(&b4)
            .mul_u64(120)
            .add(&a3.mul(&b2).mul_u64(20))
            .add(&a5);
        let sn = pos.sub_checked(&neg)?;
        if sn.is_zero() {
            return None;
        }
        Some((sn, sd))
    }
}

pub fn check_exp_div_pow(k_exp: u32, m: u32, x: &BigRat, w: &BigRat, cap: &BigRat) -> bool {
    if k_exp == 0 || !w.is_pos() || !cap.is_pos() {
        return false;
    }
    let wm_n = w.num.pow(m);
    let wm_d = w.den.pow(m);
    if x.is_zero() {
        let lhs = cap.den.mul(&wm_d);
        let rhs = cap.num.mul(&wm_n);
        return lhs.cmp_val(&rhs) != Ordering::Greater;
    }
    let b = x.den.mul_u64(k_exp as u64);
    let (sn, sd) = match taylor_step_biguint(x.neg, &x.num, &b) {
        Some(v) => v,
        None => return false,
    };
    let lhs = cap.den.mul(&wm_d).mul(&sd.pow(k_exp));
    let rhs = cap.num.mul(&wm_n).mul(&sn.pow(k_exp));
    lhs.cmp_val(&rhs) != Ordering::Greater
}

fn simplest_rat_in_f64(lo: f64, hi: f64) -> Option<(i64, i64)> {
    if !(lo.is_finite() && hi.is_finite() && lo > 0.0 && lo < hi) {
        return None;
    }
    let c = lo.ceil();
    if c <= hi && c <= (i64::MAX as f64) {
        return Some((c as i64, 1));
    }
    let mut p0: i128 = 0;
    let mut q0: i128 = 1;
    let mut p1: i128 = 1;
    let mut q1: i128 = 0;
    let mut a_lo = lo;
    let mut a_hi = hi;
    for _ in 0..64 {
        let f_lo = a_lo.floor();
        let f_hi = a_hi.floor();
        if !f_lo.is_finite() || !f_hi.is_finite() || f_lo < 0.0 || f_lo > 1e15 {
            break;
        }
        let k = f_lo as i128;
        if f_lo != f_hi {
            let a = k + 1;
            let pn = a * p1 + p0;
            let qn = a * q1 + q0;
            if pn > 0 && qn > 0 && pn <= (i64::MAX as i128) && qn <= (i64::MAX as i128) {
                return Some((pn as i64, qn as i64));
            }
            return None;
        }
        let pn = k * p1 + p0;
        let qn = k * q1 + q0;
        if pn > (i64::MAX as i128) || qn > (i64::MAX as i128) {
            return None;
        }
        p0 = p1;
        q0 = q1;
        p1 = pn;
        q1 = qn;
        let r_lo = a_lo - f_lo;
        let r_hi = a_hi - f_hi;
        if r_lo <= 1e-15 {
            if p1 > 0 && q1 > 0 {
                return Some((p1 as i64, q1 as i64));
            }
            return None;
        }
        a_lo = 1.0 / r_hi;
        a_hi = 1.0 / r_lo;
    }
    None
}

pub fn synth_exp_div_pow_fast(m: u32, x: &BigRat, w: &BigRat) -> (u32, BigRat) {
    let wf = w.to_f64();
    let wm_f = wf.powi(m as i32);
    let x_f = x.to_f64();
    let abs_x_f = x_f.abs();

    let k_exp: u32 = if x.is_zero() {
        1
    } else if x.neg {
        if abs_x_f <= 0.6 {
            2
        } else if abs_x_f <= 1.5 {
            4
        } else if abs_x_f <= 3.5 {
            8
        } else {
            14
        }
    } else {
        let mut ke: u32 = ((abs_x_f * 1.25).ceil().max(1.0)) as u32;
        loop {
            let y = abs_x_f / (ke as f64);
            let y2 = y * y;
            let y3 = y2 * y;
            let y4 = y2 * y2;
            let y5 = y4 * y;
            let step_f = 1.0 - y + y2 / 2.0 - y3 / 6.0 + y4 / 24.0 - y5 / 120.0;
            if step_f > 1e-6 {
                break;
            }
            ke *= 2;
        }
        ke
    };

    let wm_n = w.num.pow(m);
    let wm_d = w.den.pow(m);

    // Compute exact numerator/denominator of exact = 1 / (w^m * step^k_exp) = lhs_base / rhs_base
    let (mut ke_final, lhs_base, rhs_base) = if x.is_zero() {
        (1u32, wm_d, wm_n)
    } else {
        let mut ke = k_exp;
        loop {
            let b = x.den.mul_u64(ke as u64);
            if let Some((sn, sd)) = taylor_step_biguint(x.neg, &x.num, &b) {
                break (ke, wm_d.mul(&sd.pow(ke)), wm_n.mul(&sn.pow(ke)));
            }
            ke *= 2;
        }
    };
    let _ = &mut ke_final;

    // Fast path: f64 continued fraction candidate checked exactly in BigUint!
    if wm_f.is_finite() && wm_f > 0.0 {
        let exact_f = (lhs_base.log_f64() - rhs_base.log_f64()).exp();
        if exact_f.is_finite() && exact_f > 1e-16 && exact_f < 1e16 {
            for &(lo_m, hi_m) in &[(1.0001, 1.0049), (1.001, 1.005), (1.004, 1.005)] {
                if let Some((cn, cd)) = simplest_rat_in_f64(exact_f * lo_m, exact_f * hi_m) {
                    let lhs = lhs_base.mul_u64(cd as u64);
                    let rhs = rhs_base.mul_u64(cn as u64);
                    if lhs.cmp_val(&rhs) != Ordering::Greater {
                        return (ke_final, BigRat::from_i128(cn as i128, cd as i128));
                    }
                }
            }
        }
    }

    // Exact BigRat fallback (zero overflow, works for arbitrary magnitudes up to 10^1000+)
    if x.is_zero() {
        let exact = BigRat::from_big(false, lhs_base, rhs_base);
        if exact.den.to_u64().map_or(false, |d| d <= 100_000_000) {
            return (ke_final, exact);
        }
        let hi_n = exact.num.mul_u64(201);
        let hi_d = exact.den.mul_u64(200);
        let cap = BigRat::simplest_in_interval_raw(&exact.num, &exact.den, &hi_n, &hi_d);
        return (ke_final, cap);
    }
    // Avoid expensive multi-limb GCD on lhs_base/rhs_base: simplest_in_interval_raw is scale-invariant!
    let hi_n = lhs_base.mul_u64(201);
    let hi_d = rhs_base.mul_u64(200);
    let cap = BigRat::simplest_in_interval_raw(&lhs_base, &rhs_base, &hi_n, &hi_d);
    (ke_final, cap)
}

pub fn find_t_ceil_w_quartic(m_grid: u64, w_num: &BigUint, w_den: &BigUint) -> u64 {
    if w_den <= &w_num.mul_u64(2) {
        return m_grid;
    }
    let mut lo = 0u64;
    let mut hi = m_grid;
    let m7 = BigUint::from_u64(m_grid).pow(7);
    let wm7 = w_num.mul(&m7);
    for _ in 0..15 {
        if hi <= lo {
            return hi;
        }
        let mid = (lo + hi) / 2;
        let mid8 = BigUint::from_u64(mid).pow(8);
        let lhs = wm7.mul_u64(m_grid + mid);
        let rhs = mid8.mul(w_den);
        if lhs <= rhs {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    hi
}

pub fn q_quartic_of_w_up(m_grid: u64, w_target: &BigRat) -> BigRat {
    if m_grid == 0 {
        return BigRat::from_int(2);
    }
    if !w_target.is_pos() {
        return BigRat::one();
    }
    let m = find_t_ceil_w_quartic(m_grid, &w_target.num, &w_target.den);
    BigRat::from_i128((m_grid + m) as i128, m_grid as i128)
}

pub fn q_prod_no_k0_cap_w_quartic(m_grid: u64, w_hi: &BigRat, s: u32) -> BigRat {
    if s == 0 {
        return BigRat::one();
    }
    let half = BigRat::half();
    let raw = w_hi.sub(&half).div(&BigRat::from_int(s as i128));
    let w_avg = if !raw.is_pos() {
        BigRat::zero()
    } else if raw > half {
        half
    } else {
        raw
    };
    q_quartic_of_w_up(m_grid, &w_avg).pow(s)
}

pub fn q_prod_cap_w_quartic(m_grid: u64, w_hi: &BigRat, r: u32) -> BigRat {
    if r == 0 {
        return BigRat::one();
    }
    if r == 1 {
        return BigRat::from_int(2);
    }
    BigRat::from_int(2).mul(&q_prod_no_k0_cap_w_quartic(m_grid, w_hi, r - 1))
}

pub fn th2_quartic_w(m_grid: u64, j: u32, w_hi: &BigRat, fj: &BigRat, eta_sq: &BigRat) -> BigRat {
    let qpc = q_prod_cap_w_quartic(m_grid, w_hi, j);
    let fj_div_j = fj.div(&BigRat::from_int(j as i128));
    qpc.mul(&fj_div_j.pow(j)).div(eta_sq)
}

#[inline]
pub fn q_quartic_of_w_up_f64(m_grid: u64, w_target: f64) -> f64 {
    if w_target <= 0.0 {
        return 1.0;
    }
    if w_target >= 0.5 {
        return 2.0;
    }
    let mf = m_grid as f64;
    let t0 = w_target.powf(0.125);
    let t0 = (w_target * (1.0 + t0)).powf(0.125);
    let mut i = ((t0 * mf) as u64).min(m_grid);
    while i > 0 {
        let t = ((i - 1) as f64) / mf;
        let t2 = t * t;
        let t4 = t2 * t2;
        if (t4 * t4) / (1.0 + t) >= w_target {
            i -= 1;
        } else {
            break;
        }
    }
    while i < m_grid {
        let t = (i as f64) / mf;
        let t2 = t * t;
        let t4 = t2 * t2;
        if (t4 * t4) / (1.0 + t) < w_target {
            i += 1;
        } else {
            break;
        }
    }
    1.0 + (i as f64) / mf
}

#[inline]
pub fn q_prod_cap_w_quartic_f(m_grid: u64, w_hi: f64, j: usize) -> f64 {
    if j == 0 {
        return 1.0;
    }
    if j == 1 {
        return 2.0;
    }
    let w_avg = ((w_hi - 0.5) / ((j - 1) as f64)).clamp(0.0, 0.5);
    2.0 * q_quartic_of_w_up_f64(m_grid, w_avg).powi((j - 1) as i32)
}

thread_local! {
    static E_LO_POW_CACHE: RefCell<HashMap<u32, (BigUint, BigUint)>> = RefCell::new(HashMap::new());
}

fn with_e_lo_pow<R>(m_int: u32, f: impl FnOnce(&BigUint, &BigUint) -> R) -> R {
    E_LO_POW_CACHE.with(|cell| {
        let mut map = cell.borrow_mut();
        let entry = map.entry(m_int).or_insert_with(|| {
            // e_lo = 2718281828 / 1000000000 = 679570457 / 250000000
            (
                BigUint::from_u64(679_570_457).pow(m_int),
                BigUint::from_u64(250_000_000).pow(m_int),
            )
        });
        f(&entry.0, &entry.1)
    })
}

/// Advances `(s_num, s_den, p_pow)` representing `sum_{i=0}^{cur_i-1} (p/q)^i / i!`
/// up to `target_t` terms with ZERO `BigUint::gcd` calls!
fn advance_exp_series_raw(
    p: &BigUint,
    q: &BigUint,
    s_num: &mut BigUint,
    s_den: &mut BigUint,
    p_pow: &mut BigUint,
    cur_i: &mut u32,
    target_t: u32,
) {
    while *cur_i < target_t {
        if *cur_i == 0 {
            *s_num = BigUint::one();
            *s_den = BigUint::one();
            *p_pow = BigUint::one();
        } else {
            let qi = q.mul_u64(*cur_i as u64);
            *p_pow = p_pow.mul(p);
            *s_num = s_num.mul(&qi).add(p_pow);
            *s_den = s_den.mul(&qi);
        }
        *cur_i += 1;
    }
}

fn check_rat_log_cert_with_epow(
    n: u32,
    ratio: &BigRat,
    e_num_m: &BigUint,
    e_den_m: &BigUint,
    t_terms: u32,
    r_rem: &BigRat,
) -> bool {
    if !ratio.is_pos() || !r_rem.is_nonneg() {
        return false;
    }
    let mut s_num = BigUint::zero();
    let mut s_den = BigUint::one();
    let mut p_pow = BigUint::one();
    let mut cur_i = 0u32;
    advance_exp_series_raw(&r_rem.num, &r_rem.den, &mut s_num, &mut s_den, &mut p_pow, &mut cur_i, t_terms);
    let (rn, rd) = if n == 1 {
        (ratio.num.clone(), ratio.den.clone())
    } else {
        (ratio.num.pow(n), ratio.den.pow(n))
    };
    let lhs_n = rn.mul(e_den_m).mul(&s_den);
    let rhs_n = rd.mul(e_num_m).mul(&s_num);
    lhs_n.cmp_val(&rhs_n) == Ordering::Less
}

pub fn check_rat_log_cert(
    n: u32,
    ratio: &BigRat,
    b_val: &BigRat,
    m_int: u32,
    t_terms: u32,
    r_rem: &BigRat,
) -> bool {
    if !ratio.is_pos() || !r_rem.is_nonneg() {
        return false;
    }
    let two_b = BigRat::from_int(2).mul(b_val);
    if BigRat::from_int(m_int as i128).add(r_rem) > two_b {
        return false;
    }
    // Fast f64 reject when clearly false
    let lhs_log = (n as f64) * ratio.log_abs_f64();
    let rhs_log_est = (m_int as f64) * (2.718_281_828_f64).ln() + r_rem.to_f64();
    if lhs_log > rhs_log_est + 1e-6 {
        return false;
    }
    with_e_lo_pow(m_int, |e_num_m, e_den_m| {
        check_rat_log_cert_with_epow(n, ratio, e_num_m, e_den_m, t_terms, r_rem)
    })
}

pub fn synthesize_rat_log_cert_1(x_u: &BigRat, b_q: &BigRat) -> Option<(u32, u32, BigRat)> {
    let two_b = BigRat::from_int(2).mul(b_q);
    if !two_b.is_nonneg() {
        return None;
    }
    let m_int = two_b.floor_nonneg_i64() as u32;
    let r_rem = two_b.sub(&BigRat::from_int(m_int as i128));
    let lhs_log = x_u.log_abs_f64();
    let e_ln = (2.718_281_828_f64).ln();
    if lhs_log > (m_int as f64) * e_ln + r_rem.to_f64() + 1e-6 {
        return None;
    }
    with_e_lo_pow(m_int, |e_num_m, e_den_m| {
        let lhs_base = x_u.num.mul(e_den_m);
        let rhs_base = x_u.den.mul(e_num_m);
        if lhs_log < (m_int as f64) * e_ln + 1e-6 && lhs_base.cmp_val(&rhs_base) == Ordering::Less {
            return Some((m_int, 1, BigRat::zero()));
        }
        let mut s_num = BigUint::zero();
        let mut s_den = BigUint::one();
        let mut p_pow = BigUint::one();
        let mut cur_i = 0u32;
        for &t_terms in &[4u32, 10, 18, 22, 26] {
            advance_exp_series_raw(&r_rem.num, &r_rem.den, &mut s_num, &mut s_den, &mut p_pow, &mut cur_i, t_terms);
            if lhs_base.mul(&s_den).cmp_val(&rhs_base.mul(&s_num)) == Ordering::Less {
                return Some((m_int, t_terms, r_rem));
            }
        }
        None
    })
}

pub fn synthesize_rat_log_cert_2(ratio: &BigRat, b_q: &BigRat) -> Option<(u32, u32, BigRat)> {
    let two_b = BigRat::from_int(2).mul(b_q);
    if !two_b.is_nonneg() {
        return None;
    }
    let m_int = two_b.floor_nonneg_i64() as u32;
    let r_rem = two_b.sub(&BigRat::from_int(m_int as i128));
    with_e_lo_pow(m_int, |e_num_m, e_den_m| {
        let lhs_base = ratio.num.sqr().mul(e_den_m);
        let rhs_base = ratio.den.sqr().mul(e_num_m);
        let mut s_num = BigUint::zero();
        let mut s_den = BigUint::one();
        let mut p_pow = BigUint::one();
        let mut cur_i = 0u32;
        for &t_terms in &[18u32, 22, 26] {
            advance_exp_series_raw(&r_rem.num, &r_rem.den, &mut s_num, &mut s_den, &mut p_pow, &mut cur_i, t_terms);
            if lhs_base.mul(&s_den).cmp_val(&rhs_base.mul(&s_num)) == Ordering::Less {
                return Some((m_int, t_terms, r_rem));
            }
        }
        None
    })
}

pub fn build_rat_log_cert_for_ratio(n: u32, ratio: &BigRat) -> (BigRat, (u32, u32, BigRat)) {
    let exact_b = 0.5 * (n as f64) * ratio.log_abs_f64();
    for &eps in &[2e-4_f64, 5e-4, 1e-3, 3e-3, 1e-2] {
        let lo_q = BigRat::from_f64_ceil(exact_b + eps * 0.25, 100_000);
        let hi_q = BigRat::from_f64_ceil(exact_b + eps, 100_000);
        if lo_q.is_nonneg() && lo_q <= hi_q {
            let b_q = BigRat::simplest_in_interval(&lo_q, &hi_q);
            let two_b = BigRat::from_int(2).mul(&b_q);
            let m_int = two_b.floor_nonneg_i64() as u32;
            let r_rem = two_b.sub(&BigRat::from_int(m_int as i128));
            if check_rat_log_cert(n, ratio, &b_q, m_int, 18, &r_rem) {
                return (b_q, (m_int, 18, r_rem));
            }
        }
    }
    let b_q = BigRat::from_f64_ceil(exact_b + 0.02, 1000);
    let two_b = BigRat::from_int(2).mul(&b_q);
    let m_int = two_b.floor_nonneg_i64() as u32;
    let r_rem = two_b.sub(&BigRat::from_int(m_int as i128));
    assert!(
        check_rat_log_cert(n, ratio, &b_q, m_int, 22, &r_rem),
        "RatLogCert fallback failed"
    );
    (b_q, (m_int, 22, r_rem))
}

// ============================================================================
// T3w & Stage-0 Boost Checkers
// ============================================================================

pub fn check_t3w_fj_closed(n: i32, k: i32, fj: &BigRat) -> bool {
    if !fj.is_nonneg() || k > n {
        return false;
    }
    let gap = BigRat::from_i128(1, (k + 1) as i128).sub(&BigRat::from_i128(1, (n + 1) as i128));
    fj <= &BigRat::from_int(2).mul(&gap.sq())
}

pub fn check_stage2_wcompl_eta(
    n: i32,
    k: i32,
    j: u32,
    m_grid: u64,
    d_cap: u128,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fj: &BigRat,
    eta_sq: &BigRat,
) -> bool {
    if !(1 <= j && 2 <= k && k <= n && d_cap >= 1 && m_grid > 0 && w_lo.is_pos()) {
        return false;
    }
    let th2 = th2_quartic_w(m_grid, j, w_hi, fj, eta_sq);
    if !th2.is_nonneg() {
        return false;
    }
    let d_big = BigUint::from_u128(d_cap);
    let rho_hi = BigRat::from_big(false, d_big.mul(&d_big), BigUint::one()).mul(&th2);
    BigRat::from_i128((n - k) as i128, 2) < BigRat::one().sub(&rho_hi).mul(w_lo)
}

pub fn check_stage2_rho_t3w_eta(
    n: i32,
    k: i32,
    j: u32,
    m_grid: u64,
    d_cap: u128,
    w_hi: &BigRat,
    fj: &BigRat,
    eta_sq: &BigRat,
) -> bool {
    if !(1 <= j && 2 <= k && k < n && d_cap >= 1 && m_grid > 0 && fj.is_nonneg() && w_hi.is_pos()) {
        return false;
    }
    let th2 = th2_quartic_w(m_grid, j, w_hi, fj, eta_sq);
    if !th2.is_nonneg() {
        return false;
    }
    let d_big = BigUint::from_u128(d_cap);
    let w_raw = BigRat::from_big(false, d_big.mul(&d_big), BigUint::one()).mul(&th2).mul(w_hi);
    let half = BigRat::half();
    let w_cap = if w_raw < half { w_raw } else { half };
    let q_c = q_quartic_of_w_up(m_grid, &w_cap);
    let gap = BigRat::from_i128(1, (k + 1) as i128).sub(&BigRat::from_i128(1, (n + 1) as i128));
    q_c.mul(fj) <= BigRat::from_int(4).mul(&gap.sq())
}

pub fn t3w_boost_f(
    n: i32,
    k: i32,
    allow_ed: bool,
    w_hi_f: f64,
    x_max_f: f64,
    fv: f64,
    cuts: &[f64],
) -> bool {
    if k < 2 || k > n || w_hi_f < 0.5 || fv < 0.0 {
        return false;
    }
    let tangs = get_tangents();
    let g = 1.0 / ((n + 1) as f64);
    let gap = 1.0 / ((k + 1) as f64) - g;
    let one_m = 1.0 - 0.5 / w_hi_f;
    if x_max_f >= 0.5 {
        let mut a_ok = fv * one_m <= 2.0 * gap * gap;
        if !a_ok && allow_ed && 2.0 * (k as f64) * g < 1.0 {
            let rhs = (1.0 - 2.0 * (k as f64) * g).powi(2);
            let w_rem = (w_hi_f - 0.5).max(0.0);
            for t in tangs {
                if fv * one_m * (2.0 + ((k - 1) as f64) * t.af + t.bf * w_rem) <= rhs {
                    a_ok = true;
                    break;
                }
            }
        }
        if !a_ok {
            return false;
        }
    }
    let hi = x_max_f.min(w_hi_f - 0.5);
    if hi < 0.0 {
        return true;
    }
    let c_slope = 1.0 / w_hi_f;
    let rhs_pt = 4.0 * gap * gap;
    let rhs_ed = if allow_ed && 2.0 * (k as f64) * g < 1.0 {
        (1.0 - 2.0 * (k as f64) * g).powi(2)
    } else {
        -1.0
    };
    let mut cur = 0.0;
    for &c in cuts {
        if c <= cur {
            continue;
        }
        let seg_hi = hi.min(c);
        let mut seg_ok = false;
        for t in tangs {
            if fv * quad_max_on_f(t.af, t.bf, 1.0, c_slope, cur, seg_hi) <= rhs_pt {
                seg_ok = true;
                break;
            }
        }
        if !seg_ok && rhs_ed > 0.0 {
            for t in tangs {
                if fv * quad_max_on_f((k as f64) * t.af, t.bf, 1.0, c_slope, cur, seg_hi) <= rhs_ed {
                    seg_ok = true;
                    break;
                }
            }
        }
        if !seg_ok {
            return false;
        }
        if hi <= c {
            return true;
        }
        cur = c;
    }
    for t in tangs {
        if fv * quad_max_on_f(t.af, t.bf, 1.0, c_slope, cur, hi) <= rhs_pt {
            return true;
        }
    }
    if rhs_ed > 0.0 {
        for t in tangs {
            if fv * quad_max_on_f((k as f64) * t.af, t.bf, 1.0, c_slope, cur, hi) <= rhs_ed {
                return true;
            }
        }
    }
    false
}

fn check_t3w_boost_branch_a_q(
    tangs: &[Tang],
    n: i32,
    k: i32,
    allow_edmonds: bool,
    w_hi: Q,
    fj: Q,
) -> Option<bool> {
    if k < 2 || k > n || !q_le(q_half(), w_hi)? || fj.n < 0 {
        return Some(false);
    }
    let g = q_div(q_one(), q_int((n + 1) as i128))?;
    let gap = q_sub(q_div(q_one(), q_int((k + 1) as i128))?, g)?;
    let one_m = q_sub(q_one(), q_div(q_half(), w_hi)?)?;
    let lhs_pt = q_mul(fj, one_m)?;
    let rhs_pt = q_mul(q_int(2), q_sq(gap)?)?;
    if q_le(lhs_pt, rhs_pt)? {
        return Some(true);
    }
    if allow_edmonds {
        let two_kg = q_mul(q_int(2 * (k as i128)), g)?;
        if q_lt(two_kg, q_one())? {
            let rhs_ed = q_sq(q_sub(q_one(), two_kg)?)?;
            let w_rem = q_max(q_zero(), q_sub(w_hi, q_half())?)?;
            let km1 = q_int((k - 1) as i128);
            for t in tangs {
                let q_sum = q_add(q_add(q_int(2), q_mul(km1, t.a)?)?, q_mul(t.b, w_rem)?)?;
                if q_le(q_mul(lhs_pt, q_sum)?, rhs_ed)? {
                    return Some(true);
                }
            }
        }
    }
    Some(false)
}

fn check_t3w_boost_branch_b_seg_q(
    tangs: &[Tang],
    n: i32,
    k: i32,
    allow_edmonds: bool,
    w_hi: Q,
    fj: Q,
    lo: Q,
    hi: Q,
) -> Option<bool> {
    if q_lt(hi, lo)? {
        return Some(true);
    }
    let g = q_div(q_one(), q_int((n + 1) as i128))?;
    let gap = q_sub(q_div(q_one(), q_int((k + 1) as i128))?, g)?;
    let c_slope = q_div(q_one(), w_hi)?;
    let rhs_pt = q_mul(q_int(4), q_sq(gap)?)?;
    for t in tangs {
        let m = quad_max_on_q(t.a, t.b, q_one(), c_slope, lo, hi)?;
        if q_le(q_mul(fj, m)?, rhs_pt)? {
            return Some(true);
        }
    }
    if allow_edmonds {
        let two_kg = q_mul(q_int(2 * (k as i128)), g)?;
        if q_lt(two_kg, q_one())? {
            let rhs_ed = q_sq(q_sub(q_one(), two_kg)?)?;
            let kq = q_int(k as i128);
            for t in tangs {
                let m = quad_max_on_q(q_mul(kq, t.a)?, t.b, q_one(), c_slope, lo, hi)?;
                if q_le(q_mul(fj, m)?, rhs_ed)? {
                    return Some(true);
                }
            }
        }
    }
    Some(false)
}

#[allow(clippy::too_many_arguments)]
fn check_t3w_boost_branch_b_q(
    tangs: &[Tang],
    n: i32,
    k: i32,
    allow_edmonds: bool,
    w_hi: Q,
    x_max: Q,
    fj: Q,
    cuts: &[Q],
) -> Option<bool> {
    if k < 2 || k > n || !q_le(q_half(), w_hi)? || fj.n < 0 {
        return Some(false);
    }
    let hi = q_min(x_max, q_sub(w_hi, q_half())?)?;
    if hi.n < 0 {
        return Some(true);
    }
    let mut cur = q_zero();
    for &c in cuts {
        if q_le(c, cur)? {
            continue;
        }
        if q_le(hi, c)? {
            return check_t3w_boost_branch_b_seg_q(tangs, n, k, allow_edmonds, w_hi, fj, cur, hi);
        }
        if !check_t3w_boost_branch_b_seg_q(tangs, n, k, allow_edmonds, w_hi, fj, cur, c)? {
            return Some(false);
        }
        cur = c;
    }
    check_t3w_boost_branch_b_seg_q(tangs, n, k, allow_edmonds, w_hi, fj, cur, hi)
}

fn check_t3w_boost_branch_a_big(
    tangs: &[Tang],
    n: i32,
    k: i32,
    allow_edmonds: bool,
    w_hi: &BigRat,
    fj: &BigRat,
) -> bool {
    let half = BigRat::half();
    if !(2 <= k && k <= n && &half <= w_hi && fj.is_nonneg()) {
        return false;
    }
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let gap = BigRat::from_i128(1, (k + 1) as i128).sub(&g);
    let one_m = BigRat::one().sub(&half.div(w_hi));
    let lhs_pt = fj.mul(&one_m);
    if lhs_pt <= BigRat::from_int(2).mul(&gap.sq()) {
        return true;
    }
    if allow_edmonds {
        let two_kg = BigRat::from_int(2 * (k as i128)).mul(&g);
        if two_kg < BigRat::one() {
            let rhs = BigRat::one().sub(&two_kg).sq();
            let w_rem = if w_hi > &half { w_hi.sub(&half) } else { BigRat::zero() };
            for t in tangs {
                let q_sum = BigRat::from_int(2)
                    .add(&BigRat::from_int((k - 1) as i128).mul(&t.a_big))
                    .add(&t.b_big.mul(&w_rem));
                if lhs_pt.mul(&q_sum) <= rhs {
                    return true;
                }
            }
        }
    }
    false
}

fn check_t3w_boost_branch_b_seg_big(
    tangs: &[Tang],
    n: i32,
    k: i32,
    allow_edmonds: bool,
    w_hi: &BigRat,
    fj: &BigRat,
    lo: &BigRat,
    hi: &BigRat,
) -> bool {
    if hi < lo {
        return true;
    }
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let gap = BigRat::from_i128(1, (k + 1) as i128).sub(&g);
    let c_slope = w_hi.recip();
    let one = BigRat::one();
    let rhs_pt = BigRat::from_int(4).mul(&gap.sq());
    for t in tangs {
        if fj.mul(&quad_max_on_big(&t.a_big, &t.b_big, &one, &c_slope, lo, hi)) <= rhs_pt {
            return true;
        }
    }
    if allow_edmonds {
        let two_kg = BigRat::from_int(2 * (k as i128)).mul(&g);
        if two_kg < one {
            let rhs_ed = one.sub(&two_kg).sq();
            for t in tangs {
                let ka = BigRat::from_int(k as i128).mul(&t.a_big);
                if fj.mul(&quad_max_on_big(&ka, &t.b_big, &one, &c_slope, lo, hi)) <= rhs_ed {
                    return true;
                }
            }
        }
    }
    false
}

fn check_t3w_boost_branch_b_big(
    tangs: &[Tang],
    n: i32,
    k: i32,
    allow_edmonds: bool,
    w_hi: &BigRat,
    x_max: &BigRat,
    fj: &BigRat,
    cuts: &[BigRat],
) -> bool {
    let half = BigRat::half();
    if !(2 <= k && k <= n && &half <= w_hi && fj.is_nonneg()) {
        return false;
    }
    let wh_m = w_hi.sub(&half);
    let hi = if x_max < &wh_m { x_max.clone() } else { wh_m };
    if hi.is_neg() {
        return true;
    }
    let mut cur = BigRat::zero();
    for c in cuts {
        if c <= &cur {
            continue;
        }
        if &hi <= c {
            return check_t3w_boost_branch_b_seg_big(tangs, n, k, allow_edmonds, w_hi, fj, &cur, &hi);
        }
        if !check_t3w_boost_branch_b_seg_big(tangs, n, k, allow_edmonds, w_hi, fj, &cur, c) {
            return false;
        }
        cur = c.clone();
    }
    check_t3w_boost_branch_b_seg_big(tangs, n, k, allow_edmonds, w_hi, fj, &cur, &hi)
}

pub fn check_t3w_boost(
    n: i32,
    k: i32,
    allow_edmonds: bool,
    w_hi: &BigRat,
    fj: &BigRat,
    cuts: &[BigRat],
) -> bool {
    let tangs = get_tangents();
    if let (Some(whq), Some(fjq)) = (q_from_big(w_hi), q_from_big(fj)) {
        let mut cq = Vec::with_capacity(cuts.len());
        let mut ok_c = true;
        for c in cuts {
            if let Some(v) = q_from_big(c) {
                cq.push(v);
            } else {
                ok_c = false;
                break;
            }
        }
        if ok_c {
            if let Some(res) = (|| {
                if !check_t3w_boost_branch_a_q(tangs, n, k, allow_edmonds, whq, fjq)? {
                    return Some(false);
                }
                let xm = q_sub(whq, q_half())?;
                check_t3w_boost_branch_b_q(tangs, n, k, allow_edmonds, whq, xm, fjq, &cq)
            })() {
                return res;
            }
        }
    }
    check_t3w_boost_branch_a_big(tangs, n, k, allow_edmonds, w_hi, fj)
        && check_t3w_boost_branch_b_big(tangs, n, k, allow_edmonds, w_hi, &w_hi.sub(&BigRat::half()), fj, cuts)
}

#[allow(clippy::too_many_arguments)]
pub fn check_rho_t3w_boost_eta(
    n: i32,
    k: i32,
    j: u32,
    m_th2: u64,
    d_cap: u128,
    allow_edmonds: bool,
    w_hi: &BigRat,
    fj: &BigRat,
    eta_sq: &BigRat,
    cuts: &[BigRat],
) -> bool {
    let half = BigRat::half();
    if !(1 <= j && 2 <= k && k <= n && d_cap >= 1 && m_th2 > 0 && &half <= w_hi && fj.is_nonneg()) {
        return false;
    }
    let th2 = th2_quartic_w(m_th2, j, w_hi, fj, eta_sq);
    if !th2.is_nonneg() {
        return false;
    }
    let d_big = BigUint::from_u128(d_cap);
    let x_max = BigRat::from_big(false, d_big.mul(&d_big), BigUint::one()).mul(&th2).mul(w_hi);
    let tangs = get_tangents();
    if let (Some(whq), Some(xmq), Some(fjq)) = (q_from_big(w_hi), q_from_big(&x_max), q_from_big(fj)) {
        let mut cq = Vec::with_capacity(cuts.len());
        let mut ok_c = true;
        for c in cuts {
            if let Some(v) = q_from_big(c) {
                cq.push(v);
            } else {
                ok_c = false;
                break;
            }
        }
        if ok_c {
            if let Some(res) = (|| {
                let a_ok = q_lt(xmq, q_half())?
                    || check_t3w_boost_branch_a_q(tangs, n, k, allow_edmonds, whq, fjq)?;
                if !a_ok {
                    return Some(false);
                }
                check_t3w_boost_branch_b_q(tangs, n, k, allow_edmonds, whq, xmq, fjq, &cq)
            })() {
                return res;
            }
        }
    }
    let a_ok = x_max < half || check_t3w_boost_branch_a_big(tangs, n, k, allow_edmonds, w_hi, fj);
    a_ok && check_t3w_boost_branch_b_big(tangs, n, k, allow_edmonds, w_hi, &x_max, fj, cuts)
}

// ============================================================================
// Wave N3 Exact Math Checkers (Rank3FlatShiftN3 & QuarticBoostN2Fusion)
// ============================================================================

pub fn hkz3_tail_const_big(l: usize) -> BigRat {
    let c = get_hkz3_consts();
    if l < c.tail_big.len() {
        c.tail_big[l].clone()
    } else {
        let mut cur = c.tail_big[c.tail_big.len() - 1].clone();
        let b34 = BigRat::from_i128(3, 4);
        for _ in c.tail_big.len()..=l {
            cur = BigRat::one().add(&b34.mul(&cur));
        }
        cur
    }
}

/// Upgraded 3-step `Hkz3VoronoiN3.hkz3TailConstN3`.
pub fn hkz3_tail_const_n3_big(l: usize) -> BigRat {
    let c = get_hkz3_consts_n3();
    if l < c.tail_big.len() {
        c.tail_big[l].clone()
    } else {
        let mut cur = c.tail_big[c.tail_big.len() - 1].clone();
        let b34 = BigRat::from_i128(3, 4);
        for _ in c.tail_big.len()..=l {
            cur = BigRat::one().add(&b34.mul(&cur));
        }
        cur
    }
}

/// Upgraded 3-step `QuarticN3DeepHkz3LiftKernel.hkz3AdjConstN3Exact`.
#[allow(dead_code)]
pub fn hkz3_adj_const_n3_exact_big(l: usize) -> BigRat {
    let c = get_hkz3_consts_n3();
    if l < c.adj_big.len() {
        c.adj_big[l].clone()
    } else {
        let t_prev = hkz3_tail_const_n3_big(l - 1);
        BigRat::one().add(&BigRat::from_i128(3, 7).mul(&t_prev.sub(&BigRat::one())))
    }
}

/// Upgraded 3-step `QuarticN3DeepHkz3LiftKernel.hkz3Adj3ConstN3`.
#[allow(dead_code)]
pub fn hkz3_adj3_const_n3_big(l: usize) -> BigRat {
    let c = get_hkz3_consts_n3();
    if l < c.adj3_big.len() {
        c.adj3_big[l].clone()
    } else {
        let t_prev = hkz3_tail_const_n3_big(l - 2);
        BigRat::one().add(&BigRat::from_i128(1, 4).mul(&t_prev.sub(&BigRat::one())))
    }
}

fn lift_aniso3_f_with(c: &Hkz3Consts, j: usize, c3: f64, a2: f64, prev_fs_f: &[f64]) -> f64 {
    if j < 3 {
        return 0.0;
    }
    let om = 1.0 - a2;
    let mut best = 1e30_f64;
    for a in 0..j {
        let fa = if a == 0 {
            0.0
        } else if a - 1 < prev_fs_f.len() {
            prev_fs_f[a - 1]
        } else {
            0.0
        };
        for b in (a + 1)..j {
            let fb = if b - 1 < prev_fs_f.len() {
                prev_fs_f[b - 1]
            } else {
                0.0
            };
            for cc_idx in (b + 1)..j {
                let fc = if cc_idx - 1 < prev_fs_f.len() {
                    prev_fs_f[cc_idx - 1]
                } else {
                    0.0
                };
                let v = if b == a + 1 && cc_idx == b + 1 {
                    let c3k = c.adj3_f[j - a];
                    (c3 + (om / c3k) * fa) / (a2 + om / c3k)
                } else if b == a + 1 {
                    let cab = c.adj_f[cc_idx - a];
                    let cc = c.tail_f[j - cc_idx];
                    if cc <= cab {
                        (c3 + om * (fa / cab + fc * (1.0 / cc - 1.0 / cab))) / (a2 + om / cc)
                    } else {
                        (c3 + (om / cab) * fa) / (a2 + om / cab)
                    }
                } else if cc_idx == b + 1 {
                    let ca = c.tail_f[b - a];
                    let cbc = c.adj_f[j - b];
                    if cbc <= ca {
                        (c3 + om * (fa / ca + fb * (1.0 / cbc - 1.0 / ca))) / (a2 + om / cbc)
                    } else {
                        (c3 + (om / ca) * fa) / (a2 + om / ca)
                    }
                } else {
                    let ca = c.tail_f[b - a];
                    let cb = c.tail_f[cc_idx - b];
                    let cc = c.tail_f[j - cc_idx];
                    if cb <= ca {
                        if cc <= cb {
                            (c3 + om * (fa / ca + fb * (1.0 / cb - 1.0 / ca) + fc * (1.0 / cc - 1.0 / cb)))
                                / (a2 + om / cc)
                        } else {
                            (c3 + om * (fa / ca + fb * (1.0 / cb - 1.0 / ca))) / (a2 + om / cb)
                        }
                    } else if cc <= ca {
                        (c3 + om * (fa / ca + fc * (1.0 / cc - 1.0 / ca))) / (a2 + om / cc)
                    } else {
                        (c3 + (om / ca) * fa) / (a2 + om / ca)
                    }
                };
                if v < best {
                    best = v;
                }
            }
        }
    }
    best
}

#[allow(dead_code)]
pub fn lift_aniso3_f(j: usize, c3: f64, a2: f64, prev_fs_f: &[f64]) -> f64 {
    lift_aniso3_f_with(get_hkz3_consts(), j, c3, a2, prev_fs_f)
}

pub fn lift_aniso3_n3_f(j: usize, c3: f64, a2: f64, prev_fs_f: &[f64]) -> f64 {
    lift_aniso3_f_with(get_hkz3_consts_n3(), j, c3, a2, prev_fs_f)
}

fn lift_aniso3_ge_q_with(c: &Hkz3Consts, j: usize, c3: Q, a2: Q, prev_fs: &[Q], ft: Q) -> Option<bool> {
    if j < 3 {
        return q_le(ft, q_zero());
    }
    if j >= c.tail_q.len() {
        return None;
    }
    let om = q_sub(q_one(), a2)?;
    for a in 0..j {
        let fa = if a == 0 {
            q_zero()
        } else if a - 1 < prev_fs.len() {
            prev_fs[a - 1]
        } else {
            q_zero()
        };
        for b in (a + 1)..j {
            let fb = if b - 1 < prev_fs.len() {
                prev_fs[b - 1]
            } else {
                q_zero()
            };
            for cc_idx in (b + 1)..j {
                let fc = if cc_idx - 1 < prev_fs.len() {
                    prev_fs[cc_idx - 1]
                } else {
                    q_zero()
                };
                let (lhs, rhs) = if b == a + 1 && cc_idx == b + 1 {
                    let inv_c3 = c.inv_adj3_q[j - a];
                    let om_c3 = q_mul(om, inv_c3)?;
                    let denom = q_add(a2, om_c3)?;
                    let num = q_add(c3, q_mul(om_c3, fa)?)?;
                    (q_mul(ft, denom)?, num)
                } else if b == a + 1 {
                    let cab = c.adj_q[cc_idx - a];
                    let cc = c.tail_q[j - cc_idx];
                    let inv_cab = c.inv_adj_q[cc_idx - a];
                    if q_le(cc, cab)? {
                        let inv_cc = c.inv_tail_q[j - cc_idx];
                        let denom = q_add(a2, q_mul(om, inv_cc)?)?;
                        let t1 = q_mul(fa, inv_cab)?;
                        let t2 = q_mul(fc, q_sub(inv_cc, inv_cab)?)?;
                        let num = q_add(c3, q_mul(om, q_add(t1, t2)?)?)?;
                        (q_mul(ft, denom)?, num)
                    } else {
                        let om_cab = q_mul(om, inv_cab)?;
                        let denom = q_add(a2, om_cab)?;
                        let num = q_add(c3, q_mul(om_cab, fa)?)?;
                        (q_mul(ft, denom)?, num)
                    }
                } else if cc_idx == b + 1 {
                    let ca = c.tail_q[b - a];
                    let cbc = c.adj_q[j - b];
                    let inv_ca = c.inv_tail_q[b - a];
                    if q_le(cbc, ca)? {
                        let inv_cbc = c.inv_adj_q[j - b];
                        let denom = q_add(a2, q_mul(om, inv_cbc)?)?;
                        let t1 = q_mul(fa, inv_ca)?;
                        let t2 = q_mul(fb, q_sub(inv_cbc, inv_ca)?)?;
                        let num = q_add(c3, q_mul(om, q_add(t1, t2)?)?)?;
                        (q_mul(ft, denom)?, num)
                    } else {
                        let om_ca = q_mul(om, inv_ca)?;
                        let denom = q_add(a2, om_ca)?;
                        let num = q_add(c3, q_mul(om_ca, fa)?)?;
                        (q_mul(ft, denom)?, num)
                    }
                } else {
                    let ca = c.tail_q[b - a];
                    let cb = c.tail_q[cc_idx - b];
                    let cc = c.tail_q[j - cc_idx];
                    let inv_ca = c.inv_tail_q[b - a];
                    if q_le(cb, ca)? {
                        let inv_cb = c.inv_tail_q[cc_idx - b];
                        if q_le(cc, cb)? {
                            let inv_cc = c.inv_tail_q[j - cc_idx];
                            let denom = q_add(a2, q_mul(om, inv_cc)?)?;
                            let t1 = q_mul(fa, inv_ca)?;
                            let t2 = q_mul(fb, q_sub(inv_cb, inv_ca)?)?;
                            let t3 = q_mul(fc, q_sub(inv_cc, inv_cb)?)?;
                            let num = q_add(c3, q_mul(om, q_add(q_add(t1, t2)?, t3)?)?)?;
                            (q_mul(ft, denom)?, num)
                        } else {
                            let denom = q_add(a2, q_mul(om, inv_cb)?)?;
                            let t1 = q_mul(fa, inv_ca)?;
                            let t2 = q_mul(fb, q_sub(inv_cb, inv_ca)?)?;
                            let num = q_add(c3, q_mul(om, q_add(t1, t2)?)?)?;
                            (q_mul(ft, denom)?, num)
                        }
                    } else if q_le(cc, ca)? {
                        let inv_cc = c.inv_tail_q[j - cc_idx];
                        let denom = q_add(a2, q_mul(om, inv_cc)?)?;
                        let t1 = q_mul(fa, inv_ca)?;
                        let t2 = q_mul(fc, q_sub(inv_cc, inv_ca)?)?;
                        let num = q_add(c3, q_mul(om, q_add(t1, t2)?)?)?;
                        (q_mul(ft, denom)?, num)
                    } else {
                        let om_ca = q_mul(om, inv_ca)?;
                        let denom = q_add(a2, om_ca)?;
                        let num = q_add(c3, q_mul(om_ca, fa)?)?;
                        (q_mul(ft, denom)?, num)
                    }
                };
                if !q_le(lhs, rhs)? {
                    return Some(false);
                }
            }
        }
    }
    Some(true)
}

fn lift_aniso3_ge_with(c: &Hkz3Consts, j: usize, c3: &BigRat, a2: &BigRat, prev_fs: &[BigRat], ft: &BigRat) -> bool {
    if j < 3 {
        return ft <= &BigRat::zero();
    }
    if let (Some(c3q), Some(a2q), Some(ftq)) = (q_from_big(c3), q_from_big(a2), q_from_big(ft)) {
        let mut pfq = Vec::with_capacity(prev_fs.len());
        let mut ok_pf = true;
        for f in prev_fs {
            if let Some(q) = q_from_big(f) {
                pfq.push(q);
            } else {
                ok_pf = false;
                break;
            }
        }
        if ok_pf {
            if let Some(res) = lift_aniso3_ge_q_with(c, j, c3q, a2q, &pfq, ftq) {
                return res;
            }
        }
    }
    let one = BigRat::one();
    let om = one.sub(a2);
    let zero = BigRat::zero();
    for a in 0..j {
        let fa = if a == 0 {
            &zero
        } else if a - 1 < prev_fs.len() {
            &prev_fs[a - 1]
        } else {
            &zero
        };
        for b in (a + 1)..j {
            let fb = if b - 1 < prev_fs.len() {
                &prev_fs[b - 1]
            } else {
                &zero
            };
            for cc_idx in (b + 1)..j {
                let fc = if cc_idx - 1 < prev_fs.len() {
                    &prev_fs[cc_idx - 1]
                } else {
                    &zero
                };
                let v = if b == a + 1 && cc_idx == b + 1 {
                    let c3k = &c.adj3_big[j - a];
                    let om_c3 = om.div(c3k);
                    c3.add(&om_c3.mul(fa)).div(&a2.add(&om_c3))
                } else if b == a + 1 {
                    let cab = &c.adj_big[cc_idx - a];
                    let cc = &c.tail_big[j - cc_idx];
                    if cc <= cab {
                        let inv_cab = cab.recip();
                        let inv_cc = cc.recip();
                        c3.add(&om.mul(&fa.mul(&inv_cab).add(&fc.mul(&inv_cc.sub(&inv_cab)))))
                            .div(&a2.add(&om.mul(&inv_cc)))
                    } else {
                        let om_cab = om.div(cab);
                        c3.add(&om_cab.mul(fa)).div(&a2.add(&om_cab))
                    }
                } else if cc_idx == b + 1 {
                    let ca = &c.tail_big[b - a];
                    let cbc = &c.adj_big[j - b];
                    if cbc <= ca {
                        let inv_ca = ca.recip();
                        let inv_cbc = cbc.recip();
                        c3.add(&om.mul(&fa.mul(&inv_ca).add(&fb.mul(&inv_cbc.sub(&inv_ca)))))
                            .div(&a2.add(&om.mul(&inv_cbc)))
                    } else {
                        let om_ca = om.div(ca);
                        c3.add(&om_ca.mul(fa)).div(&a2.add(&om_ca))
                    }
                } else {
                    let ca = &c.tail_big[b - a];
                    let cb = &c.tail_big[cc_idx - b];
                    let cc = &c.tail_big[j - cc_idx];
                    let inv_ca = ca.recip();
                    if cb <= ca {
                        let inv_cb = cb.recip();
                        if cc <= cb {
                            let inv_cc = cc.recip();
                            c3.add(
                                &om.mul(
                                    &fa.mul(&inv_ca)
                                        .add(&fb.mul(&inv_cb.sub(&inv_ca)))
                                        .add(&fc.mul(&inv_cc.sub(&inv_cb))),
                                ),
                            )
                            .div(&a2.add(&om.mul(&inv_cc)))
                        } else {
                            c3.add(&om.mul(&fa.mul(&inv_ca).add(&fb.mul(&inv_cb.sub(&inv_ca)))))
                                .div(&a2.add(&om.mul(&inv_cb)))
                        }
                    } else if cc <= ca {
                        let inv_cc = cc.recip();
                        c3.add(&om.mul(&fa.mul(&inv_ca).add(&fc.mul(&inv_cc.sub(&inv_ca)))))
                            .div(&a2.add(&om.mul(&inv_cc)))
                    } else {
                        let om_ca = om.div(ca);
                        c3.add(&om_ca.mul(fa)).div(&a2.add(&om_ca))
                    }
                };
                if ft > &v {
                    return false;
                }
            }
        }
    }
    true
}

pub fn lift_aniso3_ge(j: usize, c3: &BigRat, a2: &BigRat, prev_fs: &[BigRat], ft: &BigRat) -> bool {
    lift_aniso3_ge_with(get_hkz3_consts(), j, c3, a2, prev_fs, ft)
}

pub fn lift_aniso3_n3_ge(j: usize, c3: &BigRat, a2: &BigRat, prev_fs: &[BigRat], ft: &BigRat) -> bool {
    lift_aniso3_ge_with(get_hkz3_consts_n3(), j, c3, a2, prev_fs, ft)
}

/// Exact checker matching `QuarticN2Kernel.checkLiftJ2Hkz3CoupledQ`.
pub fn check_lift_j2_hkz3_coupled(
    f1: &BigRat,
    c2: &BigRat,
    alpha_sq: &BigRat,
    a1: &BigRat,
    b1: &BigRat,
    r0: &BigRat,
    s2_lb: &BigRat,
    cells: &[CoupledJ2CellQ],
) -> bool {
    let zero = BigRat::zero();
    let one = BigRat::one();
    let half = BigRat::half();
    if !(a1.is_nonneg() && b1.is_nonneg() && r0.is_nonneg() && f1.is_nonneg() && alpha_sq.is_pos() && alpha_sq <= &one) {
        return false;
    }
    let mut cur = zero.clone();
    for c in cells {
        if !(&c.p_lo <= &cur && &c.p_lo <= &c.p_hi) {
            return false;
        }
        if c.p_hi > cur {
            cur = c.p_hi.clone();
        }
    }
    if cur < one {
        return false;
    }
    let om = one.sub(alpha_sq);
    let seven = BigRat::from_int(7);
    let three = BigRat::from_int(3);
    let two = BigRat::from_int(2);
    for c in cells {
        if !(c.p_lo.is_nonneg() && c.p_lo <= c.p_hi && c.p_hi <= one) {
            return false;
        }
        if c.p_hi <= half {
            let t0_lb = if c.m_hi.is_pos()
                && c.u_hi.is_nonneg()
                && c.p_hi.mul(&one.sub(&c.p_lo)) <= c.u_hi.sq()
                && a1.sq().mul(&c.p_hi)
                    .add(&b1.sq().mul(&one.sub(&c.p_lo)))
                    .add(&two.mul(a1).mul(b1).mul(&c.u_hi))
                    <= c.m_hi.sq()
            {
                let cand = r0.sq().div(&c.m_hi.sq());
                if &cand > f1 { cand } else { f1.clone() }
            } else {
                f1.clone()
            };
            let lhs = s2_lb.mul(&alpha_sq.add(&om.mul(&one.sub(&c.p_lo))));
            let rhs = c2.add(&om.mul(&one.sub(&two.mul(&c.p_hi))).mul(&t0_lb));
            if lhs > rhs {
                return false;
            }
        } else {
            if c.p_lo < half {
                return false;
            }
            let lhs = s2_lb.mul(&alpha_sq.add(&om.mul(&three.add(&c.p_hi).div(&seven))));
            if &lhs > c2 {
                return false;
            }
        }
    }
    true
}

fn check_lift_coupled_d1_hkz3_inner(
    j: usize,
    c1: &BigRat,
    alpha_sq: &BigRat,
    sj_lb: &BigRat,
    prev_fs: &[BigRat],
    cells: &[CoupledD1CellQ],
    use_hkz3_n3: bool,
) -> bool {
    let zero = BigRat::zero();
    let one = BigRat::one();
    let half = BigRat::half();
    if !(j >= 2 && alpha_sq.is_pos() && alpha_sq <= &one && sj_lb.is_nonneg()) {
        return false;
    }
    let mut cur = zero.clone();
    for c in cells {
        if !(&c.q_lo <= &cur && &c.q_lo <= &c.q_hi) {
            return false;
        }
        if c.q_hi > cur {
            cur = c.q_hi.clone();
        }
    }
    if cur < one {
        return false;
    }
    let fjm1 = if j < 2 || j - 2 >= prev_fs.len() { &zero } else { &prev_fs[j - 2] };
    let fjm2 = if j < 3 || j - 3 >= prev_fs.len() { &zero } else { &prev_fs[j - 3] };
    let om = one.sub(alpha_sq);
    let two = BigRat::from_int(2);
    let three = BigRat::from_int(3);
    let seven = BigRat::from_int(7);
    for c in cells {
        if !(c.q_lo.is_nonneg() && c.q_lo <= c.q_hi && c.q_hi <= one && c.s_prev_lb.is_nonneg()) {
            return false;
        }
        if c.q_hi <= half {
            let s_lb = if &c.s_prev_lb > fjm1 { &c.s_prev_lb } else { fjm1 };
            let lhs = sj_lb.mul(&alpha_sq.add(&om.mul(&one.sub(&c.q_lo))));
            let rhs = c1.add(&om.mul(&one.sub(&two.mul(&c.q_hi))).mul(s_lb));
            if lhs > rhs {
                return false;
            }
        } else {
            if c.q_lo < half {
                return false;
            }
            let frac = three.add(&c.q_hi).div(&seven);
            let lhs0 = sj_lb.mul(&alpha_sq.add(&om.mul(&frac)));
            let rhs0 = c1.add(&om.mul(&frac).mul(fjm2));
            if lhs0 > rhs0 {
                return false;
            }
            for a in 0..(j - 2) {
                let fa = if a == 0 || a - 1 >= prev_fs.len() { &zero } else { &prev_fs[a - 1] };
                let ca = if use_hkz3_n3 {
                    hkz3_tail_const_n3_big(j - 1 - a)
                } else {
                    hkz3_tail_const_big(j - 1 - a)
                };
                let q_over_ca = c.q_hi.div(&ca);
                let one_m_qhi = one.sub(&c.q_hi);
                let one_m_qlo = one.sub(&c.q_lo);
                let ok_low = || {
                    let lhs = sj_lb.mul(&alpha_sq.add(&om.mul(&one_m_qlo)));
                    let rhs = c1.add(
                        &om.mul(
                            &q_over_ca
                                .mul(fa)
                                .add(&one_m_qlo.sub(&q_over_ca).mul(fjm1)),
                        ),
                    );
                    lhs <= rhs
                };
                let ok_high = || {
                    let lhs = sj_lb.mul(&alpha_sq.add(&om.mul(&q_over_ca)));
                    let rhs = c1.add(&om.mul(&q_over_ca).mul(fa));
                    lhs <= rhs
                };
                let ok_a = if q_over_ca <= one_m_qhi {
                    ok_low()
                } else if one_m_qlo <= q_over_ca {
                    ok_high()
                } else {
                    ok_low() && ok_high()
                };
                if !ok_a {
                    return false;
                }
            }
        }
    }
    true
}

/// Exact checker matching `Rank3FlatShiftN3.checkLiftCoupledD1Hkz3Q`.
pub fn check_lift_coupled_d1_hkz3(
    j: usize,
    c1: &BigRat,
    alpha_sq: &BigRat,
    sj_lb: &BigRat,
    prev_fs: &[BigRat],
    cells: &[CoupledD1CellQ],
) -> bool {
    check_lift_coupled_d1_hkz3_inner(j, c1, alpha_sq, sj_lb, prev_fs, cells, false)
}

/// Exact upgraded 3-step checker matching `QuarticN3DeepHkz3LiftKernel.checkLiftCoupledD1Hkz3N3Q`.
pub fn check_lift_coupled_d1_hkz3_n3(
    j: usize,
    c1: &BigRat,
    alpha_sq: &BigRat,
    sj_lb: &BigRat,
    prev_fs: &[BigRat],
    cells: &[CoupledD1CellQ],
) -> bool {
    check_lift_coupled_d1_hkz3_inner(j, c1, alpha_sq, sj_lb, prev_fs, cells, true)
}

/// Exact checker matching `Rank3FlatShiftN3.checkLiftJ3D2CoupledQ`.
pub fn check_lift_j3_d2_coupled(
    f1: &BigRat,
    c2: &BigRat,
    alpha_sq: &BigRat,
    s3_lb: &BigRat,
    cells: &[CoupledJ3D2CellQ],
) -> bool {
    let zero = BigRat::zero();
    let one = BigRat::one();
    let four = BigRat::from_int(4);
    if !(f1.is_nonneg() && alpha_sq.is_pos() && alpha_sq <= &one) {
        return false;
    }
    let mut cur = zero.clone();
    for c in cells {
        if !(&c.p_lo <= &cur && &c.p_lo <= &c.p_hi) {
            return false;
        }
        if c.p_hi > cur {
            cur = c.p_hi.clone();
        }
    }
    if cur < one {
        return false;
    }
    let om = one.sub(alpha_sq);
    for c in cells {
        if !(c.p_lo.is_nonneg() && c.p_lo <= c.p_hi && c.p_hi <= one && c.t0_lb.is_nonneg()) {
            return false;
        }
        let t0 = if &c.t0_lb > f1 { &c.t0_lb } else { f1 };
        let cond1 = s3_lb.mul(&one.sub(&om.mul(&c.p_lo).div(&four))) <= *c2
            || *s3_lb <= c2.add(&om.mul(&one.sub(&c.p_hi)).mul(t0));
        let cond2 = *s3_lb <= c2.add(&om.mul(&one.sub(&c.p_hi.div(&four))).mul(t0));
        if !(cond1 && cond2) {
            return false;
        }
    }
    true
}

/// Float fast-check for Sharp Quadratic Branch A (`k_0 in C`).
pub fn t3w_boost_branch_a_sharp_f(
    n: i32,
    k: i32,
    allow_ed: bool,
    w_hi_f: f64,
    x_max_f: f64,
    fv: f64,
    cuts_a: &[f64],
) -> bool {
    if k < 2 || k > n || w_hi_f < 0.5 || fv < 0.0 {
        return false;
    }
    let hi = (x_max_f - 0.5).min(w_hi_f - 0.5);
    if hi < 0.0 {
        return true;
    }
    let tangs = get_tangents();
    let g = 1.0 / ((n + 1) as f64);
    let gap = 1.0 / ((k + 1) as f64) - g;
    let one_m0 = 1.0 - 0.5 / w_hi_f;
    if fv * one_m0 <= 2.0 * gap * gap {
        return true;
    }
    if !(allow_ed && 2.0 * (k as f64) * g < 1.0) {
        return false;
    }
    let c_slope = 1.0 / w_hi_f;
    let rhs = (1.0 - 2.0 * (k as f64) * g).powi(2);
    let km1 = (k - 1) as f64;
    let seg_ok = |lo: f64, hi_s: f64| -> bool {
        if hi_s < lo {
            return true;
        }
        for t in tangs {
            if fv * quad_max_on_f(2.0 + km1 * t.af, t.bf, one_m0, c_slope, lo, hi_s) <= rhs {
                return true;
            }
        }
        false
    };
    let mut cur = 0.0;
    for &c in cuts_a {
        if c <= cur {
            continue;
        }
        if hi <= c {
            return seg_ok(cur, hi);
        }
        if !seg_ok(cur, c) {
            return false;
        }
        cur = c;
    }
    seg_ok(cur, hi)
}

/// Float fast-check for Branch B (`k_0 notin C`) on `[x_lo_f, min(x_hi_f, w_hi_f - 0.5)]`.
#[allow(clippy::too_many_arguments)]
pub fn t3w_boost_branch_b_range_f(
    n: i32,
    k: i32,
    allow_ed: bool,
    w_hi_f: f64,
    x_lo_f: f64,
    x_hi_f: f64,
    fv: f64,
    cuts_b: &[f64],
) -> bool {
    if k < 2 || k > n || w_hi_f < 0.5 || fv < 0.0 || x_lo_f < 0.0 {
        return false;
    }
    let hi = x_hi_f.min(w_hi_f - 0.5);
    if hi < x_lo_f {
        return true;
    }
    let tangs = get_tangents();
    let g = 1.0 / ((n + 1) as f64);
    let gap = 1.0 / ((k + 1) as f64) - g;
    let c_slope = 1.0 / w_hi_f;
    let rhs_pt = 4.0 * gap * gap;
    let rhs_ed = if allow_ed && 2.0 * (k as f64) * g < 1.0 {
        (1.0 - 2.0 * (k as f64) * g).powi(2)
    } else {
        -1.0
    };
    let seg_ok = |lo: f64, hi_s: f64| -> bool {
        if hi_s < lo {
            return true;
        }
        for t in tangs {
            if fv * quad_max_on_f(t.af, t.bf, 1.0, c_slope, lo, hi_s) <= rhs_pt {
                return true;
            }
        }
        if rhs_ed > 0.0 {
            for t in tangs {
                if fv * quad_max_on_f((k as f64) * t.af, t.bf, 1.0, c_slope, lo, hi_s) <= rhs_ed {
                    return true;
                }
            }
        }
        false
    };
    let mut cur = x_lo_f;
    for &c in cuts_b {
        if c <= cur {
            continue;
        }
        if hi <= c {
            return seg_ok(cur, hi);
        }
        if !seg_ok(cur, c) {
            return false;
        }
        cur = c;
    }
    seg_ok(cur, hi)
}

#[allow(clippy::too_many_arguments)]
pub fn t3w_boost_sharp_f(
    n: i32,
    k: i32,
    allow_ed: bool,
    w_hi_f: f64,
    x_max_f: f64,
    fv: f64,
    cuts_a: &[f64],
    cuts_b: &[f64],
) -> bool {
    let a_ok = x_max_f < 0.5 || t3w_boost_branch_a_sharp_f(n, k, allow_ed, w_hi_f, x_max_f, fv, cuts_a);
    a_ok && t3w_boost_branch_b_range_f(n, k, allow_ed, w_hi_f, 0.0, x_max_f, fv, cuts_b)
}

#[allow(clippy::too_many_arguments)]
fn check_t3w_boost_branch_a_sharp_seg_q(
    tangs: &[Tang],
    n: i32,
    k: i32,
    allow_edmonds: bool,
    w_hi: Q,
    fj: Q,
    lo: Q,
    hi: Q,
) -> Option<bool> {
    if q_lt(hi, lo)? {
        return Some(true);
    }
    let g = q_div(q_one(), q_int((n + 1) as i128))?;
    let gap = q_sub(q_div(q_one(), q_int((k + 1) as i128))?, g)?;
    let one_m0 = q_sub(q_one(), q_div(q_half(), w_hi)?)?;
    let c_slope = q_div(q_one(), w_hi)?;
    if q_le(q_mul(fj, one_m0)?, q_mul(q_int(2), q_sq(gap)?)?)? {
        return Some(true);
    }
    if allow_edmonds {
        let two_kg = q_mul(q_int(2 * (k as i128)), g)?;
        if q_lt(two_kg, q_one())? {
            let rhs = q_sq(q_sub(q_one(), two_kg)?)?;
            let km1 = q_int((k - 1) as i128);
            for t in tangs {
                let alpha = q_add(q_int(2), q_mul(km1, t.a)?)?;
                let m = quad_max_on_q(alpha, t.b, one_m0, c_slope, lo, hi)?;
                if q_le(q_mul(fj, m)?, rhs)? {
                    return Some(true);
                }
            }
        }
    }
    Some(false)
}

#[allow(clippy::too_many_arguments)]
fn check_t3w_boost_branch_a_sharp_seg_big(
    tangs: &[Tang],
    n: i32,
    k: i32,
    allow_edmonds: bool,
    w_hi: &BigRat,
    fj: &BigRat,
    lo: &BigRat,
    hi: &BigRat,
) -> bool {
    if hi < lo {
        return true;
    }
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let gap = BigRat::from_i128(1, (k + 1) as i128).sub(&g);
    let one_m0 = BigRat::one().sub(&BigRat::half().div(w_hi));
    let c_slope = w_hi.recip();
    if fj.mul(&one_m0) <= BigRat::from_int(2).mul(&gap.sq()) {
        return true;
    }
    if allow_edmonds {
        let two_kg = BigRat::from_int(2 * (k as i128)).mul(&g);
        if two_kg < BigRat::one() {
            let rhs = BigRat::one().sub(&two_kg).sq();
            let km1 = BigRat::from_int((k - 1) as i128);
            let two = BigRat::from_int(2);
            for t in tangs {
                let alpha = two.add(&km1.mul(&t.a_big));
                if fj.mul(&quad_max_on_big(&alpha, &t.b_big, &one_m0, &c_slope, lo, hi)) <= rhs {
                    return true;
                }
            }
        }
    }
    false
}

/// Exact checker matching `QuarticBoostN2Fusion.checkT3wBoostBranchASharpQ`.
pub fn check_t3w_boost_branch_a_sharp(
    n: i32,
    k: i32,
    allow_edmonds: bool,
    w_hi: &BigRat,
    x_max: &BigRat,
    fj: &BigRat,
    cuts: &[BigRat],
) -> bool {
    let half = BigRat::half();
    if !(2 <= k && k <= n && &half <= w_hi && fj.is_nonneg()) {
        return false;
    }
    let tangs = get_tangents();
    if let (Some(whq), Some(xmq), Some(fjq)) = (q_from_big(w_hi), q_from_big(x_max), q_from_big(fj)) {
        let mut cq = Vec::with_capacity(cuts.len());
        let mut ok_c = true;
        for c in cuts {
            if let Some(v) = q_from_big(c) {
                cq.push(v);
            } else {
                ok_c = false;
                break;
            }
        }
        if ok_c {
            if let Some(res) = (|| {
                let hi = q_min(q_sub(xmq, q_half())?, q_sub(whq, q_half())?)?;
                if hi.n < 0 {
                    return Some(true);
                }
                let mut cur = q_zero();
                for &c in &cq {
                    if q_le(c, cur)? {
                        continue;
                    }
                    if q_le(hi, c)? {
                        return check_t3w_boost_branch_a_sharp_seg_q(tangs, n, k, allow_edmonds, whq, fjq, cur, hi);
                    }
                    if !check_t3w_boost_branch_a_sharp_seg_q(tangs, n, k, allow_edmonds, whq, fjq, cur, c)? {
                        return Some(false);
                    }
                    cur = c;
                }
                check_t3w_boost_branch_a_sharp_seg_q(tangs, n, k, allow_edmonds, whq, fjq, cur, hi)
            })() {
                return res;
            }
        }
    }
    let xm_m = x_max.sub(&half);
    let wh_m = w_hi.sub(&half);
    let hi = if xm_m < wh_m { xm_m } else { wh_m };
    if hi.is_neg() {
        return true;
    }
    let mut cur = BigRat::zero();
    for c in cuts {
        if c <= &cur {
            continue;
        }
        if &hi <= c {
            return check_t3w_boost_branch_a_sharp_seg_big(tangs, n, k, allow_edmonds, w_hi, fj, &cur, &hi);
        }
        if !check_t3w_boost_branch_a_sharp_seg_big(tangs, n, k, allow_edmonds, w_hi, fj, &cur, c) {
            return false;
        }
        cur = c.clone();
    }
    check_t3w_boost_branch_a_sharp_seg_big(tangs, n, k, allow_edmonds, w_hi, fj, &cur, &hi)
}

/// Exact checker matching `QuarticBoostN2Fusion.checkT3wBoostBranchBRangeQ`.
#[allow(clippy::too_many_arguments)]
pub fn check_t3w_boost_branch_b_range(
    n: i32,
    k: i32,
    allow_edmonds: bool,
    w_hi: &BigRat,
    x_lo: &BigRat,
    x_hi: &BigRat,
    fj: &BigRat,
    cuts: &[BigRat],
) -> bool {
    let half = BigRat::half();
    if !(2 <= k && k <= n && &half <= w_hi && fj.is_nonneg() && x_lo.is_nonneg()) {
        return false;
    }
    let tangs = get_tangents();
    if let (Some(whq), Some(xlq), Some(xhq), Some(fjq)) = (
        q_from_big(w_hi),
        q_from_big(x_lo),
        q_from_big(x_hi),
        q_from_big(fj),
    ) {
        let mut cq = Vec::with_capacity(cuts.len());
        let mut ok_c = true;
        for c in cuts {
            if let Some(v) = q_from_big(c) {
                cq.push(v);
            } else {
                ok_c = false;
                break;
            }
        }
        if ok_c {
            if let Some(res) = (|| {
                let hi = q_min(xhq, q_sub(whq, q_half())?)?;
                if q_lt(hi, xlq)? {
                    return Some(true);
                }
                let mut cur = xlq;
                for &c in &cq {
                    if q_le(c, cur)? {
                        continue;
                    }
                    if q_le(hi, c)? {
                        return check_t3w_boost_branch_b_seg_q(tangs, n, k, allow_edmonds, whq, fjq, cur, hi);
                    }
                    if !check_t3w_boost_branch_b_seg_q(tangs, n, k, allow_edmonds, whq, fjq, cur, c)? {
                        return Some(false);
                    }
                    cur = c;
                }
                check_t3w_boost_branch_b_seg_q(tangs, n, k, allow_edmonds, whq, fjq, cur, hi)
            })() {
                return res;
            }
        }
    }
    let wh_m = w_hi.sub(&half);
    let hi = if x_hi < &wh_m { x_hi.clone() } else { wh_m };
    if &hi < x_lo {
        return true;
    }
    let mut cur = x_lo.clone();
    for c in cuts {
        if c <= &cur {
            continue;
        }
        if &hi <= c {
            return check_t3w_boost_branch_b_seg_big(tangs, n, k, allow_edmonds, w_hi, fj, &cur, &hi);
        }
        if !check_t3w_boost_branch_b_seg_big(tangs, n, k, allow_edmonds, w_hi, fj, &cur, c) {
            return false;
        }
        cur = c.clone();
    }
    check_t3w_boost_branch_b_seg_big(tangs, n, k, allow_edmonds, w_hi, fj, &cur, &hi)
}

/// Exact checker matching `QuarticBoostN2Fusion.checkT3wBoostSharpQ`.
pub fn check_t3w_boost_sharp(
    n: i32,
    k: i32,
    allow_edmonds: bool,
    w_hi: &BigRat,
    fj: &BigRat,
    cuts_a: &[BigRat],
    cuts_b: &[BigRat],
) -> bool {
    check_t3w_boost_branch_a_sharp(n, k, allow_edmonds, w_hi, w_hi, fj, cuts_a)
        && check_t3w_boost_branch_b_range(n, k, allow_edmonds, w_hi, &BigRat::zero(), &w_hi.sub(&BigRat::half()), fj, cuts_b)
}

/// Exact checker matching `QuarticBoostN2Fusion.checkRhoT3wBoostSharpEtaQ`.
#[allow(clippy::too_many_arguments)]
pub fn check_rho_t3w_boost_sharp_eta(
    n: i32,
    k: i32,
    j: u32,
    m_th2: u64,
    d_cap: u128,
    allow_edmonds: bool,
    w_hi: &BigRat,
    fj: &BigRat,
    eta_sq: &BigRat,
    cuts_a: &[BigRat],
    cuts_b: &[BigRat],
) -> bool {
    let half = BigRat::half();
    if !(1 <= j && 2 <= k && k <= n && d_cap >= 1 && m_th2 > 0 && &half <= w_hi && fj.is_nonneg()) {
        return false;
    }
    let th2 = th2_quartic_w(m_th2, j, w_hi, fj, eta_sq);
    if !th2.is_nonneg() {
        return false;
    }
    let d_big = BigUint::from_u128(d_cap);
    let x_max = BigRat::from_big(false, d_big.mul(&d_big), BigUint::one()).mul(&th2).mul(w_hi);
    let a_ok = x_max < half || check_t3w_boost_branch_a_sharp(n, k, allow_edmonds, w_hi, &x_max, fj, cuts_a);
    a_ok && check_t3w_boost_branch_b_range(n, k, allow_edmonds, w_hi, &BigRat::zero(), &x_max, fj, cuts_b)
}

// ============================================================================
// 8. Wave N3-W2 Deep Rank-3 Checkers & Float Estimators (`Rank3DeepShiftN3`)
// ============================================================================

#[inline]
pub fn max_non_sup_card_rank3(n: i32, j: i32, s: i32, k_star: i32, rho: i32) -> i32 {
    if rho + 3 <= j - s {
        (n + rho + 1 - j - k_star).max(0)
    } else {
        (n - s - k_star).max(0)
    }
}

#[inline]
pub fn max_non_sup_sdiff1_rank3(n: i32, j: i32, s: i32, k_star: i32, rho: i32) -> i32 {
    if rho + 2 <= j - s {
        (n + rho - j - k_star).max(0)
    } else {
        (n - s - k_star).max(0)
    }
}

#[inline]
pub fn max_non_sup_sdiff2_rank3(n: i32, j: i32, s: i32, k_star: i32, rho: i32) -> i32 {
    if rho + 1 <= j - s {
        (n + rho - j - 1 - k_star).max(0)
    } else {
        (n - s - k_star).max(0)
    }
}

/// Fast `Q` inner check matching `Rank3DeepShiftN3.checkSharpRk1DropQ`.
fn check_sharp_rk1_drop_q_inner(n: i32, max_c: i32, r1: Q, r_t3w_sq: Q, m1_drop: Q) -> Option<bool> {
    let g = q_new(1, (n + 1) as i128)?;
    let two_g = q_mul(q_int(2), g)?;
    let r1_sq = q_sq(r1)?;
    if !(r1.n >= 0
        && r_t3w_sq.n > 0
        && m1_drop.n >= 0
        && q_le(m1_drop, q_one())?
        && q_le(two_g, m1_drop)?
        && q_le(q_mul(q_int(8), r1_sq)?, q_sq(q_sub(m1_drop, two_g)?)?)?)
    {
        return Some(false);
    }
    let four_r1_sq = q_mul(q_int(4), r1_sq)?;
    for c in 2..=max_c {
        let rhs = q_sub(q_new(1, (c + 1) as i128)?, g)?;
        if rhs.n <= 0 || q_lt(q_sq(rhs)?, r_t3w_sq)? {
            continue;
        }
        let two_cg = q_mul(q_int(2 * (c as i128)), g)?;
        if !q_le(two_cg, m1_drop)? {
            return Some(false);
        }
        let lhs = q_mul(q_mul(four_r1_sq, q_int(c as i128))?, q_sq(rhs)?)?;
        let rhs_chk = q_mul(q_sq(q_sub(m1_drop, two_cg)?)?, r_t3w_sq)?;
        if !q_le(lhs, rhs_chk)? {
            return Some(false);
        }
    }
    Some(true)
}

/// Exact rational checker matching `Rank3DeepShiftN3.checkSharpRk1DropQ`.
pub fn check_sharp_rk1_drop(
    n: i32,
    max_c: i32,
    r1: &BigRat,
    r_t3w_sq: &BigRat,
    m1_drop: &BigRat,
) -> bool {
    if let (Some(r1q), Some(rtq), Some(m1q)) = (q_from_big(r1), q_from_big(r_t3w_sq), q_from_big(m1_drop)) {
        if let Some(res) = check_sharp_rk1_drop_q_inner(n, max_c, r1q, rtq, m1q) {
            return res;
        }
    }
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let one = BigRat::one();
    let two_g = BigRat::from_int(2).mul(&g);
    let r1_sq = r1.sq();
    if !(r1.is_nonneg()
        && r_t3w_sq.is_pos()
        && m1_drop.is_nonneg()
        && m1_drop <= &one
        && two_g <= *m1_drop
        && BigRat::from_int(8).mul(&r1_sq) <= m1_drop.sub(&two_g).sq())
    {
        return false;
    }
    let four_r1_sq = BigRat::from_int(4).mul(&r1_sq);
    for c in 2..=max_c {
        let rhs = BigRat::from_i128(1, (c + 1) as i128).sub(&g);
        let rhs_sq = rhs.sq();
        if !rhs.is_pos() || rhs_sq < *r_t3w_sq {
            continue;
        }
        let two_cg = BigRat::from_int(2 * (c as i128)).mul(&g);
        if two_cg > *m1_drop {
            return false;
        }
        let lhs = four_r1_sq.mul(&BigRat::from_int(c as i128)).mul(&rhs_sq);
        let rhs_chk = m1_drop.sub(&two_cg).sq().mul(r_t3w_sq);
        if lhs > rhs_chk {
            return false;
        }
    }
    true
}

/// Float upper bound on `m1Drop` matching `checkSharpRk1DropQ`.
#[inline]
pub fn sharp_rk1_inter_drop_f(r1: f64, r_t3w: f64, g: f64, max_c: i32) -> f64 {
    let mut worst = (2.0 * g + 2.0 * r1 * std::f64::consts::SQRT_2).min(1.0);
    if r_t3w <= 1e-12 {
        return 1.0;
    }
    for c in 2..=max_c {
        let rhs_t3w = 1.0 / ((c + 1) as f64) - g;
        if rhs_t3w <= 0.0 || r_t3w > rhs_t3w + 1e-12 {
            break;
        }
        let val = (2.0 * (c as f64) * g + 2.0 * (r1 / r_t3w) * (c as f64).sqrt() * rhs_t3w).min(1.0);
        if val > worst {
            worst = val;
        }
    }
    worst
}

/// Compute a compact certified rational `m1_drop <= 1` passing `check_sharp_rk1_drop`.
pub fn compute_sharp_m1_drop_q(
    n: i32,
    max_c: i32,
    r1: &BigRat,
    r_t3w_sq: &BigRat,
) -> Option<BigRat> {
    if !r1.is_nonneg() || !r_t3w_sq.is_pos() {
        return None;
    }
    let g_f = 1.0 / ((n + 1) as f64);
    let est = sharp_rk1_inter_drop_f(r1.to_f64(), r_t3w_sq.to_f64().sqrt(), g_f, max_c);
    let one = BigRat::one();
    let den: i128 = 1000;
    let base_i = ((est * (den as f64)).ceil() as i128).clamp(1, den);
    for delta in [0i128, 1, 2, 5, 10, 25] {
        let num = (base_i + delta).min(den);
        let cand = BigRat::from_i128(num, den);
        if check_sharp_rk1_drop(n, max_c, r1, r_t3w_sq, &cand) {
            return Some(cand);
        }
        if num == den {
            break;
        }
    }
    if check_sharp_rk1_drop(n, max_c, r1, r_t3w_sq, &one) {
        Some(one)
    } else {
        None
    }
}

/// Exact checker matching `Rank3FlatShiftN3.checkRppN3Sjm3Aniso3SkipQ`.
#[allow(clippy::too_many_arguments)]
pub fn check_rpp_n3_sjm3_aniso3_skip(
    n: i32,
    j: i32,
    s2_skip: i32,
    s3_skip: i32,
    w_hi: &BigRat,
    case_a: bool,
    w_lo: &BigRat,
    w_hi_c: &BigRat,
    lam: &BigRat,
    alpha_sq: &BigRat,
    r1: &BigRat,
    r2: &BigRat,
) -> bool {
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let s = j - 3;
    let k_f = n - s;
    let k_lim2 = (s2_skip - 1).max(0).min(n - j);
    let k_lim3 = (s3_skip - 1).max(0).min((n - j + 1).min(k_f - 1));
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let three = BigRat::from_int(3);
    let four = BigRat::from_int(4);
    let eight = BigRat::from_int(8);
    let w_hi_cell = if case_a {
        w_hi_c.clone().min(w_hi.clone())
    } else {
        w_hi_c.clone().min(w_hi.sub(&half))
    };
    let one_m_2g_sq = one.sub(&two.mul(&g)).sq();
    let r1_sq = r1.sq();
    let r2_sq = r2.sq();
    if !(4 <= j
        && j <= n - 2
        && w_lo.is_pos()
        && w_lo <= w_hi_c
        && w_hi.is_pos()
        && r1.is_nonneg()
        && r2.is_nonneg()
        && alpha_sq.is_pos()
        && alpha_sq <= &one
        && *lam == one
        && r1_sq <= alpha_sq.mul(&r2_sq)
        && eight.mul(&r2_sq).mul(&one.add(&half.div(w_lo))) <= one_m_2g_sq
        && eight.mul(&r1_sq) <= one_m_2g_sq
        && BigRat::from_int(2 * (k_lim2 as i128)).mul(&g) <= two
        && BigRat::from_int(2 * (k_lim3 as i128)).mul(&g) <= three
        && BigRat::from_int(2 * (k_f as i128)).mul(&g) <= four)
    {
        return false;
    }
    let wf_cap = BigRat::from_i128(k_f as i128, 2).min(w_hi_cell.clone());
    let rhs_f = four.sub(&BigRat::from_int(2 * (k_f as i128)).mul(&g)).sq();
    if !check_tang_edge(case_a, k_f, r1, &wf_cap, &three, &rhs_f) {
        return false;
    }
    for k in 2..=k_lim2 {
        let wk_cap = BigRat::from_i128(k as i128, 2).min(w_hi_cell.clone());
        let rhs_k = two.sub(&BigRat::from_int(2 * (k as i128)).mul(&g)).sq();
        if !check_tang_edge(case_a, k, r1, &wk_cap, &two, &rhs_k) {
            return false;
        }
        if case_a && !check_tang_edge(false, k, r1, &wk_cap, &two, &rhs_k) {
            return false;
        }
    }
    for k in 3..=k_lim3 {
        let wk_cap = BigRat::from_i128(k as i128, 2).min(w_hi_cell.clone());
        let rhs_k = three.sub(&BigRat::from_int(2 * (k as i128)).mul(&g)).sq();
        if !check_tang_edge(case_a, k, r1, &wk_cap, &three, &rhs_k) {
            return false;
        }
        if case_a && !check_tang_edge(false, k, r1, &wk_cap, &three, &rhs_k) {
            return false;
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn check_rpp_n2_cell_sharp_q_inner(
    tangs: &[Tang],
    n: i32,
    j: i32,
    s: i32,
    k_g: i32,
    s3_skip: i32,
    w_hi: Q,
    m1_drop: Q,
    case_a: bool,
    use_max_card: bool,
    w_lo: Q,
    w_hi_c: Q,
    lam: Q,
    a2: Q,
    r1: Q,
    r2: Q,
) -> Option<bool> {
    let g = q_new(1, (n + 1) as i128)?;
    let half = q_half();
    let w_g_hi = if case_a {
        q_min(w_hi_c, q_min(q_new(k_g as i128, 2)?, w_hi)?)?
    } else {
        q_min(w_hi_c, q_min(q_new(k_g as i128, 2)?, q_sub(w_hi, half)?)?)?
    };
    let w_off_hi = if case_a {
        q_max(q_zero(), q_sub(w_hi, q_max(half, w_lo)?)?)?
    } else {
        q_max(q_zero(), q_sub(w_hi, w_lo)?)?
    };
    let lam2 = q_sq(lam)?;
    let h_off_single = if lam.n == 0 {
        q_one()
    } else {
        q_add(q_one(), q_div(q_mul(lam2, half)?, w_lo)?)?
    };
    let oml2 = q_sq(q_sub(q_one(), lam)?)?;
    let h_g_up = q_add(q_one(), q_mul(oml2, q_sub(q_one(), q_div(w_lo, w_hi)?)?)?)?;
    let one_m_2g_sq = q_sq(q_sub(q_one(), q_mul(q_int(2), g)?)?)?;
    let r1_sq = q_sq(r1)?;
    let r2_sq = q_sq(r2)?;
    let r_t3w_sq = q_mul(r2_sq, h_off_single)?;
    let two_kg_g = q_mul(q_int(2 * (k_g as i128)), g)?;

    if !(2 <= j - s
        && j <= n - 2
        && 2 <= k_g
        && k_g <= n - j
        && w_hi.n > 0
        && w_lo.n >= 0
        && q_le(w_lo, w_hi_c)?
        && lam.n >= 0
        && q_le(lam, q_one())?
        && (lam.n == 0 || w_lo.n > 0)
        && r1.n >= 0
        && r2.n >= 0
        && a2.n > 0
        && q_le(a2, q_one())?
        && q_le(r1_sq, q_mul(a2, r2_sq)?)?
        && q_le(q_mul(q_int(8), r_t3w_sq)?, one_m_2g_sq)?
        && q_le(q_mul(q_int(8), r1_sq)?, one_m_2g_sq)?
        && h_g_up.n >= 0
        && q_le(two_kg_g, q_int(2))?
        && m1_drop.n >= 0
        && q_le(m1_drop, q_one())?)
    {
        return Some(false);
    }
    if !check_sharp_rk1_drop_q_inner(n, k_g, r1, r_t3w_sq, m1_drop)? {
        return Some(false);
    }
    let rhs_g = q_sq(q_sub(q_int(2), two_kg_g)?)?;
    if !check_tang_edge_q_inner(tangs, case_a, k_g, r1, w_g_hi, h_g_up, rhs_g)? {
        return Some(false);
    }

    let om_w_t = q_mul(
        oml2,
        q_max(q_zero(), q_sub(q_one(), q_div(q_max(half, w_lo)?, w_hi)?)?)?,
    )?;
    let om_w_f = q_mul(oml2, q_max(q_zero(), q_sub(q_one(), q_div(w_lo, w_hi)?)?)?)?;
    let r2_4 = q_mul(q_int(4), r2_sq)?;
    let r2_4_f = q_f64(r2_4);
    let w_hi_m_half = q_sub(w_hi, half)?;
    let lam2_div_wlo = if lam.n == 0 { q_zero() } else { q_div(lam2, w_lo)? };

    for off in 0..(j - s - 1).max(0) {
        let rho = off + 3;
        let max_a0 = if rho <= j - s {
            (n + rho - j - 2 - k_g).max(0)
        } else {
            (n - s - k_g).max(0)
        };
        let max_a = if rho == 3 && rho <= j - s {
            ((s3_skip - 1).max(0) - k_g).max(0).min(max_a0)
        } else {
            max_a0
        };
        for k_a in 1..=max_a {
            let k_h = k_g + k_a;
            let ka_h = q_half_mul(k_a);
            let kh_h = q_half_mul(k_h);
            let w_a = q_min(ka_h, w_off_hi)?;
            let tl = if lam.n == 0 { q_zero() } else { q_mul(lam2_div_wlo, w_a)? };
            let h_a = q_add(q_int(rho as i128), tl)?;
            let wh_plus_ka = q_add(w_hi_c, ka_h)?;
            let w_h_t = q_min(kh_h, q_min(wh_plus_ka, w_hi)?)?;
            let w_h_f = q_min(kh_h, q_min(wh_plus_ka, w_hi_m_half)?)?;
            let h_h_t = q_add(q_add(q_int((rho - 1) as i128), om_w_t)?, tl)?;
            let h_h_f = q_add(q_add(q_int((rho - 1) as i128), om_w_f)?, tl)?;
            let two_kh_g = q_mul(q_int(2 * (k_h as i128)), g)?;
            let direct_ok = if q_le(two_kh_g, q_int(rho as i128))? {
                let rhs_d = q_sq(q_sub(q_int(rho as i128), two_kh_g)?)?;
                check_tang_edge_q_r4(tangs, true, k_h, r2_4, r2_4_f, w_h_t, h_h_t, rhs_d)?
                    && (case_a || check_tang_edge_q_r4(tangs, false, k_h, r2_4, r2_4_f, w_h_f, h_h_f, rhs_d)?)
            } else {
                false
            };
            if direct_ok {
                continue;
            }
            let two_ka_g = q_mul(q_int(2 * (k_a as i128)), g)?;
            let split_ok = if q_le(two_ka_g, q_int((rho - 2) as i128))? {
                let rhs_s = q_sq(q_sub(q_int((rho - 2) as i128), two_ka_g)?)?;
                check_tang_edge_q_r4(tangs, !case_a, k_a, r2_4, r2_4_f, w_a, h_a, rhs_s)?
                    && (case_a || check_tang_edge_q_r4(tangs, false, k_a, r2_4, r2_4_f, w_a, h_a, rhs_s)?)
            } else {
                false
            };
            if !split_ok {
                return Some(false);
            }
        }
    }

    for off in 0..(j - s - 1).max(0) {
        let rho = off + 2;
        let max_disj0 = max_non_sup_card_submod(n, j, s, k_g, rho);
        let max_sd10 = max_non_sup_sdiff_card_submod(n, j, s, k_g, rho);
        let max_disj = if rho == 2 && use_max_card {
            k_g.min(max_disj0)
        } else if rho == 3 {
            (s3_skip - 1).max(0).min(max_disj0)
        } else {
            max_disj0
        };
        let max_sd1 = if rho == 2 && use_max_card {
            (k_g - 1).max(0).min(max_sd10)
        } else if rho == 3 {
            (s3_skip - 2).max(0).min(max_sd10)
        } else {
            max_sd10
        };
        let rho_q = q_int(rho as i128);
        let rho_m_m1 = q_sub(rho_q, m1_drop)?;
        for k_d in 1..=max_disj {
            let w_d = q_min(q_half_mul(k_d), w_off_hi)?;
            let h_d = if lam.n == 0 { rho_q } else { q_add(rho_q, q_mul(lam2_div_wlo, w_d)?)? };
            let two_kd_g = q_mul(q_int(2 * (k_d as i128)), g)?;
            if q_lt(rho_q, two_kd_g)? {
                return Some(false);
            }
            let rhs = q_sq(q_sub(rho_q, two_kd_g)?)?;
            if !check_tang_edge_q_r4(tangs, !case_a, k_d, r2_4, r2_4_f, w_d, h_d, rhs)? {
                return Some(false);
            }
            if !case_a && !check_tang_edge_q_r4(tangs, false, k_d, r2_4, r2_4_f, w_d, h_d, rhs)? {
                return Some(false);
            }
        }
        for k_a in 1..=max_sd1 {
            let w_a = q_min(q_half_mul(k_a), w_off_hi)?;
            let h_a = if lam.n == 0 { rho_q } else { q_add(rho_q, q_mul(lam2_div_wlo, w_a)?)? };
            let two_ka_g = q_mul(q_int(2 * (k_a as i128)), g)?;
            if q_lt(rho_m_m1, two_ka_g)? {
                return Some(false);
            }
            let rhs = q_sq(q_sub(rho_m_m1, two_ka_g)?)?;
            if !check_tang_edge_q_r4(tangs, !case_a, k_a, r2_4, r2_4_f, w_a, h_a, rhs)? {
                return Some(false);
            }
            if !case_a && !check_tang_edge_q_r4(tangs, false, k_a, r2_4, r2_4_f, w_a, h_a, rhs)? {
                return Some(false);
            }
        }
    }
    Some(true)
}

/// Exact rational checker matching `Rank3DeepShiftN3.checkRppN2CellSharpQ`.
#[allow(clippy::too_many_arguments)]
pub fn check_rpp_n2_cell_sharp(
    n: i32,
    j: i32,
    s: i32,
    k_g: i32,
    s3_skip: i32,
    w_hi: &BigRat,
    m1_drop: &BigRat,
    case_a: bool,
    use_max_card: bool,
    w_lo: &BigRat,
    w_hi_c: &BigRat,
    lam: &BigRat,
    a2: &BigRat,
    r1: &BigRat,
    r2: &BigRat,
) -> bool {
    let tangs = get_tangents();
    if let (Some(whq), Some(m1q), Some(wlq), Some(whcq), Some(lq), Some(a2q), Some(r1q), Some(r2q)) = (
        q_from_big(w_hi),
        q_from_big(m1_drop),
        q_from_big(w_lo),
        q_from_big(w_hi_c),
        q_from_big(lam),
        q_from_big(a2),
        q_from_big(r1),
        q_from_big(r2),
    ) {
        if let Some(res) = check_rpp_n2_cell_sharp_q_inner(
            tangs, n, j, s, k_g, s3_skip, whq, m1q, case_a, use_max_card, wlq, whcq, lq, a2q, r1q, r2q,
        ) {
            return res;
        }
    }
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let zero = BigRat::zero();
    let w_g_hi = if case_a {
        w_hi_c.clone().min(BigRat::from_i128(k_g as i128, 2).min(w_hi.clone()))
    } else {
        w_hi_c.clone().min(BigRat::from_i128(k_g as i128, 2).min(w_hi.sub(&half)))
    };
    let w_off_hi = if case_a {
        zero.clone().max(w_hi.sub(&half.clone().max(w_lo.clone())))
    } else {
        zero.clone().max(w_hi.sub(w_lo))
    };
    let lam2 = lam.sq();
    let h_off_single = if lam.is_zero() {
        one.clone()
    } else {
        one.add(&lam2.mul(&half).div(w_lo))
    };
    let oml2 = one.sub(lam).sq();
    let h_g_up = one.add(&oml2.mul(&one.sub(&w_lo.div(w_hi))));
    let one_m_2g_sq = one.sub(&BigRat::from_int(2).mul(&g)).sq();
    let r1_sq = r1.sq();
    let r2_sq = r2.sq();
    let r_t3w_sq = r2_sq.mul(&h_off_single);
    let two_kg_g = BigRat::from_int(2 * (k_g as i128)).mul(&g);

    if !(2 <= j - s
        && j <= n - 2
        && 2 <= k_g
        && k_g <= n - j
        && w_hi.is_pos()
        && w_lo.is_nonneg()
        && w_lo <= w_hi_c
        && lam.is_nonneg()
        && lam <= &one
        && (lam.is_zero() || w_lo.is_pos())
        && r1.is_nonneg()
        && r2.is_nonneg()
        && a2.is_pos()
        && a2 <= &one
        && r1_sq <= a2.mul(&r2_sq)
        && BigRat::from_int(8).mul(&r_t3w_sq) <= one_m_2g_sq
        && BigRat::from_int(8).mul(&r1_sq) <= one_m_2g_sq
        && h_g_up.is_nonneg()
        && two_kg_g <= BigRat::from_int(2)
        && m1_drop.is_nonneg()
        && m1_drop <= &one)
    {
        return false;
    }
    if !check_sharp_rk1_drop(n, k_g, r1, &r_t3w_sq, m1_drop) {
        return false;
    }
    let rhs_g = BigRat::from_int(2).sub(&two_kg_g).sq();
    if !check_tang_edge(case_a, k_g, r1, &w_g_hi, &h_g_up, &rhs_g) {
        return false;
    }
    let om_w_t = oml2.mul(&zero.clone().max(one.sub(&half.clone().max(w_lo.clone()).div(w_hi))));
    let om_w_f = oml2.mul(&zero.clone().max(one.sub(&w_lo.div(w_hi))));
    for off in 0..(j - s - 1).max(0) {
        let rho = off + 3;
        let max_a0 = if rho <= j - s {
            (n + rho - j - 2 - k_g).max(0)
        } else {
            (n - s - k_g).max(0)
        };
        let max_a = if rho == 3 && rho <= j - s {
            ((s3_skip - 1).max(0) - k_g).max(0).min(max_a0)
        } else {
            max_a0
        };
        for k_a in 1..=max_a {
            let k_h = k_g + k_a;
            let w_a = BigRat::from_i128(k_a as i128, 2).min(w_off_hi.clone());
            let tl = if lam.is_zero() { zero.clone() } else { lam2.mul(&w_a).div(w_lo) };
            let h_a = BigRat::from_int(rho as i128).add(&tl);
            let w_h_t = BigRat::from_i128(k_h as i128, 2)
                .min(w_hi_c.add(&BigRat::from_i128(k_a as i128, 2)).min(w_hi.clone()));
            let w_h_f = BigRat::from_i128(k_h as i128, 2)
                .min(w_hi_c.add(&BigRat::from_i128(k_a as i128, 2)).min(w_hi.sub(&half)));
            let h_h_t = BigRat::from_int((rho - 1) as i128).add(&om_w_t).add(&tl);
            let h_h_f = BigRat::from_int((rho - 1) as i128).add(&om_w_f).add(&tl);
            let two_kh_g = BigRat::from_int(2 * (k_h as i128)).mul(&g);
            let rho_b = BigRat::from_int(rho as i128);
            let direct_ok = if two_kh_g <= rho_b {
                let rhs_d = rho_b.sub(&two_kh_g).sq();
                check_tang_edge(true, k_h, r2, &w_h_t, &h_h_t, &rhs_d)
                    && (case_a || check_tang_edge(false, k_h, r2, &w_h_f, &h_h_f, &rhs_d))
            } else {
                false
            };
            if direct_ok {
                continue;
            }
            let two_ka_g = BigRat::from_int(2 * (k_a as i128)).mul(&g);
            let rm2 = BigRat::from_int((rho - 2) as i128);
            let split_ok = if two_ka_g <= rm2 {
                let rhs_s = rm2.sub(&two_ka_g).sq();
                check_tang_edge(!case_a, k_a, r2, &w_a, &h_a, &rhs_s)
                    && (case_a || check_tang_edge(false, k_a, r2, &w_a, &h_a, &rhs_s))
            } else {
                false
            };
            if !split_ok {
                return false;
            }
        }
    }
    for off in 0..(j - s - 1).max(0) {
        let rho = off + 2;
        let max_disj0 = max_non_sup_card_submod(n, j, s, k_g, rho);
        let max_sd10 = max_non_sup_sdiff_card_submod(n, j, s, k_g, rho);
        let max_disj = if rho == 2 && use_max_card {
            k_g.min(max_disj0)
        } else if rho == 3 {
            (s3_skip - 1).max(0).min(max_disj0)
        } else {
            max_disj0
        };
        let max_sd1 = if rho == 2 && use_max_card {
            (k_g - 1).max(0).min(max_sd10)
        } else if rho == 3 {
            (s3_skip - 2).max(0).min(max_sd10)
        } else {
            max_sd10
        };
        let rho_b = BigRat::from_int(rho as i128);
        let rho_m_m1 = rho_b.sub(m1_drop);
        for k_d in 1..=max_disj {
            let w_d = BigRat::from_i128(k_d as i128, 2).min(w_off_hi.clone());
            let h_d = if lam.is_zero() {
                rho_b.clone()
            } else {
                rho_b.add(&lam2.mul(&w_d).div(w_lo))
            };
            let two_kd_g = BigRat::from_int(2 * (k_d as i128)).mul(&g);
            if rho_b < two_kd_g {
                return false;
            }
            let rhs = rho_b.sub(&two_kd_g).sq();
            if !check_tang_edge(!case_a, k_d, r2, &w_d, &h_d, &rhs)
                || (!case_a && !check_tang_edge(false, k_d, r2, &w_d, &h_d, &rhs))
            {
                return false;
            }
        }
        for k_a in 1..=max_sd1 {
            let w_a = BigRat::from_i128(k_a as i128, 2).min(w_off_hi.clone());
            let h_a = if lam.is_zero() {
                rho_b.clone()
            } else {
                rho_b.add(&lam2.mul(&w_a).div(w_lo))
            };
            let two_ka_g = BigRat::from_int(2 * (k_a as i128)).mul(&g);
            if rho_m_m1 < two_ka_g {
                return false;
            }
            let rhs = rho_m_m1.sub(&two_ka_g).sq();
            if !check_tang_edge(!case_a, k_a, r2, &w_a, &h_a, &rhs)
                || (!case_a && !check_tang_edge(false, k_a, r2, &w_a, &h_a, &rhs))
            {
                return false;
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn check_rpp_n3_rank3_cell_sharp_q_inner(
    tangs: &[Tang],
    n: i32,
    j: i32,
    s: i32,
    k_h: i32,
    skip2: i32,
    w_hi: Q,
    m1_drop: Q,
    case_a: bool,
    use_max_card: bool,
    w_lo: Q,
    w_hi_c: Q,
    lam: Q,
    a2: Q,
    r1: Q,
    r2: Q,
) -> Option<bool> {
    let g = q_new(1, (n + 1) as i128)?;
    let half = q_half();
    let w_h_hi = if case_a {
        q_min(w_hi_c, q_min(q_new(k_h as i128, 2)?, w_hi)?)?
    } else {
        q_min(w_hi_c, q_min(q_new(k_h as i128, 2)?, q_sub(w_hi, half)?)?)?
    };
    let w_off_hi = if case_a {
        q_max(q_zero(), q_sub(w_hi, q_max(half, w_lo)?)?)?
    } else {
        q_max(q_zero(), q_sub(w_hi, w_lo)?)?
    };
    let lam2 = q_sq(lam)?;
    let h_off_single = if lam.n == 0 {
        q_one()
    } else {
        q_add(q_one(), q_div(q_mul(lam2, half)?, w_lo)?)?
    };
    let oml2 = q_sq(q_sub(q_one(), lam)?)?;
    let h_h_up = q_add(q_int(2), q_mul(oml2, q_sub(q_one(), q_div(w_lo, w_hi)?)?)?)?;
    let k2_sub_max = (k_h - 1).max(0).min((skip2 - 1).max(0).min(n - j));
    let one_m_2g_sq = q_sq(q_sub(q_one(), q_mul(q_int(2), g)?)?)?;
    let r1_sq = q_sq(r1)?;
    let r2_sq = q_sq(r2)?;
    let r_t3w_sq = q_mul(r2_sq, h_off_single)?;
    let two_kh_g = q_mul(q_int(2 * (k_h as i128)), g)?;
    let two_k2_g = q_mul(q_int(2 * (k2_sub_max as i128)), g)?;

    if !(3 <= j - s
        && j <= n - 2
        && 3 <= k_h
        && k_h <= n - j + 1
        && w_hi.n > 0
        && w_lo.n >= 0
        && q_le(w_lo, w_hi_c)?
        && lam.n >= 0
        && q_le(lam, q_one())?
        && (lam.n == 0 || w_lo.n > 0)
        && r1.n >= 0
        && r2.n >= 0
        && a2.n > 0
        && q_le(a2, q_one())?
        && q_le(r1_sq, q_mul(a2, r2_sq)?)?
        && q_le(q_mul(q_int(8), r_t3w_sq)?, one_m_2g_sq)?
        && q_le(q_mul(q_int(8), r1_sq)?, one_m_2g_sq)?
        && h_h_up.n >= 0
        && q_le(two_kh_g, q_int(3))?
        && q_le(two_k2_g, q_int(2))?
        && m1_drop.n >= 0
        && q_le(m1_drop, q_one())?)
    {
        return Some(false);
    }
    if !check_sharp_rk1_drop_q_inner(n, k_h, r1, r_t3w_sq, m1_drop)? {
        return Some(false);
    }
    let rhs_h = q_sq(q_sub(q_int(3), two_kh_g)?)?;
    if !check_tang_edge_q_inner(tangs, case_a, k_h, r1, w_h_hi, h_h_up, rhs_h)? {
        return Some(false);
    }
    let r1_4 = q_mul(q_int(4), r1_sq)?;
    let r1_4_f = q_f64(r1_4);
    for k2 in 2..=k2_sub_max {
        let w2 = q_min(q_half_mul(k2), w_h_hi)?;
        let rhs2 = q_sq(q_sub(q_int(2), q_mul(q_int(2 * (k2 as i128)), g)?)?)?;
        if !check_tang_edge_q_r4(tangs, case_a, k2, r1_4, r1_4_f, w2, q_int(2), rhs2)? {
            return Some(false);
        }
        if case_a && !check_tang_edge_q_r4(tangs, false, k2, r1_4, r1_4_f, w2, q_int(2), rhs2)? {
            return Some(false);
        }
    }

    let om_w_t = q_mul(
        oml2,
        q_max(q_zero(), q_sub(q_one(), q_div(q_max(half, w_lo)?, w_hi)?)?)?,
    )?;
    let om_w_f = q_mul(oml2, q_max(q_zero(), q_sub(q_one(), q_div(w_lo, w_hi)?)?)?)?;
    let r2_4 = q_mul(q_int(4), r2_sq)?;
    let r2_4_f = q_f64(r2_4);
    let w_hi_m_half = q_sub(w_hi, half)?;
    let lam2_div_wlo = if lam.n == 0 { q_zero() } else { q_div(lam2, w_lo)? };

    for off in 0..(j - s - 2).max(0) {
        let rho = off + 4;
        let max_a = if rho <= j - s {
            (n + rho - j - 2 - k_h).max(0)
        } else {
            (n - s - k_h).max(0)
        };
        for k_a in 1..=max_a {
            let k_tot = k_h + k_a;
            let ka_h = q_half_mul(k_a);
            let kt_h = q_half_mul(k_tot);
            let w_a = q_min(ka_h, w_off_hi)?;
            let tl = if lam.n == 0 { q_zero() } else { q_mul(lam2_div_wlo, w_a)? };
            let h_a = q_add(q_int(rho as i128), tl)?;
            let wh_plus_ka = q_add(w_hi_c, ka_h)?;
            let w_h_t = q_min(kt_h, q_min(wh_plus_ka, w_hi)?)?;
            let w_h_f = q_min(kt_h, q_min(wh_plus_ka, w_hi_m_half)?)?;
            let h_h_t = q_add(q_add(q_int((rho - 1) as i128), om_w_t)?, tl)?;
            let h_h_f = q_add(q_add(q_int((rho - 1) as i128), om_w_f)?, tl)?;
            let two_kt_g = q_mul(q_int(2 * (k_tot as i128)), g)?;
            let direct_ok = if q_le(two_kt_g, q_int(rho as i128))? {
                let rhs_d = q_sq(q_sub(q_int(rho as i128), two_kt_g)?)?;
                check_tang_edge_q_r4(tangs, true, k_tot, r2_4, r2_4_f, w_h_t, h_h_t, rhs_d)?
                    && (case_a || check_tang_edge_q_r4(tangs, false, k_tot, r2_4, r2_4_f, w_h_f, h_h_f, rhs_d)?)
            } else {
                false
            };
            if direct_ok {
                continue;
            }
            let two_ka_g = q_mul(q_int(2 * (k_a as i128)), g)?;
            let split_ok = if q_le(two_ka_g, q_int((rho - 3) as i128))? {
                let rhs_s = q_sq(q_sub(q_int((rho - 3) as i128), two_ka_g)?)?;
                check_tang_edge_q_r4(tangs, !case_a, k_a, r2_4, r2_4_f, w_a, h_a, rhs_s)?
                    && (case_a || check_tang_edge_q_r4(tangs, false, k_a, r2_4, r2_4_f, w_a, h_a, rhs_s)?)
            } else {
                false
            };
            if !split_ok {
                return Some(false);
            }
        }
    }

    for off in 0..(j - s - 1).max(0) {
        let rho = off + 2;
        let max_disj0 = max_non_sup_card_rank3(n, j, s, k_h, rho);
        let max_sd10 = max_non_sup_sdiff1_rank3(n, j, s, k_h, rho);
        let max_sd20 = if rho <= 2 { 0 } else { max_non_sup_sdiff2_rank3(n, j, s, k_h, rho) };
        let max_disj = if rho == 2 {
            (skip2 - 1).max(0).min(max_disj0)
        } else if rho == 3 && use_max_card {
            k_h.min(max_disj0)
        } else {
            max_disj0
        };
        let max_sd1 = if rho == 2 {
            (skip2 - 2).max(0).min(max_sd10)
        } else if rho == 3 && use_max_card {
            (k_h - 1).max(0).min(max_sd10)
        } else {
            max_sd10
        };
        let max_sd2 = if rho == 3 && use_max_card {
            (k_h - 2).max(0).min(max_sd20)
        } else {
            max_sd20
        };
        let rho_q = q_int(rho as i128);
        let rho_m_m1 = q_sub(rho_q, m1_drop)?;
        let rho_m_2 = q_int((rho - 2) as i128);
        for k_d in 1..=max_disj {
            let w_d = q_min(q_half_mul(k_d), w_off_hi)?;
            let h_d = if lam.n == 0 { rho_q } else { q_add(rho_q, q_mul(lam2_div_wlo, w_d)?)? };
            let two_kd_g = q_mul(q_int(2 * (k_d as i128)), g)?;
            if q_lt(rho_q, two_kd_g)? {
                return Some(false);
            }
            let rhs = q_sq(q_sub(rho_q, two_kd_g)?)?;
            if !check_tang_edge_q_r4(tangs, !case_a, k_d, r2_4, r2_4_f, w_d, h_d, rhs)? {
                return Some(false);
            }
            if !case_a && !check_tang_edge_q_r4(tangs, false, k_d, r2_4, r2_4_f, w_d, h_d, rhs)? {
                return Some(false);
            }
        }
        for k_a in 1..=max_sd1 {
            let w_a = q_min(q_half_mul(k_a), w_off_hi)?;
            let h_a = if lam.n == 0 { rho_q } else { q_add(rho_q, q_mul(lam2_div_wlo, w_a)?)? };
            let two_ka_g = q_mul(q_int(2 * (k_a as i128)), g)?;
            if q_lt(rho_m_m1, two_ka_g)? {
                return Some(false);
            }
            let rhs = q_sq(q_sub(rho_m_m1, two_ka_g)?)?;
            if !check_tang_edge_q_r4(tangs, !case_a, k_a, r2_4, r2_4_f, w_a, h_a, rhs)? {
                return Some(false);
            }
            if !case_a && !check_tang_edge_q_r4(tangs, false, k_a, r2_4, r2_4_f, w_a, h_a, rhs)? {
                return Some(false);
            }
        }
        for k_a in 1..=max_sd2 {
            let w_a = q_min(q_half_mul(k_a), w_off_hi)?;
            let h_a = if lam.n == 0 { rho_q } else { q_add(rho_q, q_mul(lam2_div_wlo, w_a)?)? };
            let two_ka_g = q_mul(q_int(2 * (k_a as i128)), g)?;
            if q_lt(rho_m_2, two_ka_g)? {
                return Some(false);
            }
            let rhs = q_sq(q_sub(rho_m_2, two_ka_g)?)?;
            if !check_tang_edge_q_r4(tangs, !case_a, k_a, r2_4, r2_4_f, w_a, h_a, rhs)? {
                return Some(false);
            }
            if !case_a && !check_tang_edge_q_r4(tangs, false, k_a, r2_4, r2_4_f, w_a, h_a, rhs)? {
                return Some(false);
            }
        }
    }
    Some(true)
}

/// Exact rational checker matching `Rank3DeepShiftN3.checkRppN3Rank3CellSharpQ`.
/// (At `m1_drop = 1`, `use_max_card = false`, this is also identical to `checkRppN3Rank3CellQ && checkSharpRk1DropQ ... 1`.)
#[allow(clippy::too_many_arguments)]
pub fn check_rpp_n3_rank3_cell_sharp(
    n: i32,
    j: i32,
    s: i32,
    k_h: i32,
    skip2: i32,
    w_hi: &BigRat,
    m1_drop: &BigRat,
    case_a: bool,
    use_max_card: bool,
    w_lo: &BigRat,
    w_hi_c: &BigRat,
    lam: &BigRat,
    a2: &BigRat,
    r1: &BigRat,
    r2: &BigRat,
) -> bool {
    let tangs = get_tangents();
    if let (Some(whq), Some(m1q), Some(wlq), Some(whcq), Some(lq), Some(a2q), Some(r1q), Some(r2q)) = (
        q_from_big(w_hi),
        q_from_big(m1_drop),
        q_from_big(w_lo),
        q_from_big(w_hi_c),
        q_from_big(lam),
        q_from_big(a2),
        q_from_big(r1),
        q_from_big(r2),
    ) {
        if let Some(res) = check_rpp_n3_rank3_cell_sharp_q_inner(
            tangs, n, j, s, k_h, skip2, whq, m1q, case_a, use_max_card, wlq, whcq, lq, a2q, r1q, r2q,
        ) {
            return res;
        }
    }
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let zero = BigRat::zero();
    let two = BigRat::from_int(2);
    let three = BigRat::from_int(3);
    let w_h_hi = if case_a {
        w_hi_c.clone().min(BigRat::from_i128(k_h as i128, 2).min(w_hi.clone()))
    } else {
        w_hi_c.clone().min(BigRat::from_i128(k_h as i128, 2).min(w_hi.sub(&half)))
    };
    let w_off_hi = if case_a {
        zero.clone().max(w_hi.sub(&half.clone().max(w_lo.clone())))
    } else {
        zero.clone().max(w_hi.sub(w_lo))
    };
    let lam2 = lam.sq();
    let h_off_single = if lam.is_zero() {
        one.clone()
    } else {
        one.add(&lam2.mul(&half).div(w_lo))
    };
    let oml2 = one.sub(lam).sq();
    let h_h_up = two.add(&oml2.mul(&one.sub(&w_lo.div(w_hi))));
    let k2_sub_max = (k_h - 1).max(0).min((skip2 - 1).max(0).min(n - j));
    let one_m_2g_sq = one.sub(&two.mul(&g)).sq();
    let r1_sq = r1.sq();
    let r2_sq = r2.sq();
    let r_t3w_sq = r2_sq.mul(&h_off_single);
    let two_kh_g = BigRat::from_int(2 * (k_h as i128)).mul(&g);
    let two_k2_g = BigRat::from_int(2 * (k2_sub_max as i128)).mul(&g);

    if !(3 <= j - s
        && j <= n - 2
        && 3 <= k_h
        && k_h <= n - j + 1
        && w_hi.is_pos()
        && w_lo.is_nonneg()
        && w_lo <= w_hi_c
        && lam.is_nonneg()
        && lam <= &one
        && (lam.is_zero() || w_lo.is_pos())
        && r1.is_nonneg()
        && r2.is_nonneg()
        && a2.is_pos()
        && a2 <= &one
        && r1_sq <= a2.mul(&r2_sq)
        && BigRat::from_int(8).mul(&r_t3w_sq) <= one_m_2g_sq
        && BigRat::from_int(8).mul(&r1_sq) <= one_m_2g_sq
        && h_h_up.is_nonneg()
        && two_kh_g <= three
        && two_k2_g <= two
        && m1_drop.is_nonneg()
        && m1_drop <= &one)
    {
        return false;
    }
    if !check_sharp_rk1_drop(n, k_h, r1, &r_t3w_sq, m1_drop) {
        return false;
    }
    let rhs_h = three.sub(&two_kh_g).sq();
    if !check_tang_edge(case_a, k_h, r1, &w_h_hi, &h_h_up, &rhs_h) {
        return false;
    }
    for k2 in 2..=k2_sub_max {
        let w2 = BigRat::from_i128(k2 as i128, 2).min(w_h_hi.clone());
        let rhs2 = two.sub(&BigRat::from_int(2 * (k2 as i128)).mul(&g)).sq();
        if !check_tang_edge(case_a, k2, r1, &w2, &two, &rhs2)
            || (case_a && !check_tang_edge(false, k2, r1, &w2, &two, &rhs2))
        {
            return false;
        }
    }
    let om_w_t = oml2.mul(&zero.clone().max(one.sub(&half.clone().max(w_lo.clone()).div(w_hi))));
    let om_w_f = oml2.mul(&zero.clone().max(one.sub(&w_lo.div(w_hi))));
    for off in 0..(j - s - 2).max(0) {
        let rho = off + 4;
        let max_a = if rho <= j - s {
            (n + rho - j - 2 - k_h).max(0)
        } else {
            (n - s - k_h).max(0)
        };
        for k_a in 1..=max_a {
            let k_tot = k_h + k_a;
            let w_a = BigRat::from_i128(k_a as i128, 2).min(w_off_hi.clone());
            let tl = if lam.is_zero() { zero.clone() } else { lam2.mul(&w_a).div(w_lo) };
            let h_a = BigRat::from_int(rho as i128).add(&tl);
            let w_h_t = BigRat::from_i128(k_tot as i128, 2)
                .min(w_hi_c.add(&BigRat::from_i128(k_a as i128, 2)).min(w_hi.clone()));
            let w_h_f = BigRat::from_i128(k_tot as i128, 2)
                .min(w_hi_c.add(&BigRat::from_i128(k_a as i128, 2)).min(w_hi.sub(&half)));
            let h_h_t = BigRat::from_int((rho - 1) as i128).add(&om_w_t).add(&tl);
            let h_h_f = BigRat::from_int((rho - 1) as i128).add(&om_w_f).add(&tl);
            let two_kt_g = BigRat::from_int(2 * (k_tot as i128)).mul(&g);
            let rho_b = BigRat::from_int(rho as i128);
            let direct_ok = if two_kt_g <= rho_b {
                let rhs_d = rho_b.sub(&two_kt_g).sq();
                check_tang_edge(true, k_tot, r2, &w_h_t, &h_h_t, &rhs_d)
                    && (case_a || check_tang_edge(false, k_tot, r2, &w_h_f, &h_h_f, &rhs_d))
            } else {
                false
            };
            if direct_ok {
                continue;
            }
            let two_ka_g = BigRat::from_int(2 * (k_a as i128)).mul(&g);
            let rm3 = BigRat::from_int((rho - 3) as i128);
            let split_ok = if two_ka_g <= rm3 {
                let rhs_s = rm3.sub(&two_ka_g).sq();
                check_tang_edge(!case_a, k_a, r2, &w_a, &h_a, &rhs_s)
                    && (case_a || check_tang_edge(false, k_a, r2, &w_a, &h_a, &rhs_s))
            } else {
                false
            };
            if !split_ok {
                return false;
            }
        }
    }
    for off in 0..(j - s - 1).max(0) {
        let rho = off + 2;
        let max_disj0 = max_non_sup_card_rank3(n, j, s, k_h, rho);
        let max_sd10 = max_non_sup_sdiff1_rank3(n, j, s, k_h, rho);
        let max_sd20 = if rho <= 2 { 0 } else { max_non_sup_sdiff2_rank3(n, j, s, k_h, rho) };
        let max_disj = if rho == 2 {
            (skip2 - 1).max(0).min(max_disj0)
        } else if rho == 3 && use_max_card {
            k_h.min(max_disj0)
        } else {
            max_disj0
        };
        let max_sd1 = if rho == 2 {
            (skip2 - 2).max(0).min(max_sd10)
        } else if rho == 3 && use_max_card {
            (k_h - 1).max(0).min(max_sd10)
        } else {
            max_sd10
        };
        let max_sd2 = if rho == 3 && use_max_card {
            (k_h - 2).max(0).min(max_sd20)
        } else {
            max_sd20
        };
        let rho_b = BigRat::from_int(rho as i128);
        let rho_m_m1 = rho_b.sub(m1_drop);
        let rho_m_2 = BigRat::from_int((rho - 2) as i128);
        for k_d in 1..=max_disj {
            let w_d = BigRat::from_i128(k_d as i128, 2).min(w_off_hi.clone());
            let h_d = if lam.is_zero() {
                rho_b.clone()
            } else {
                rho_b.add(&lam2.mul(&w_d).div(w_lo))
            };
            let two_kd_g = BigRat::from_int(2 * (k_d as i128)).mul(&g);
            if rho_b < two_kd_g {
                return false;
            }
            let rhs = rho_b.sub(&two_kd_g).sq();
            if !check_tang_edge(!case_a, k_d, r2, &w_d, &h_d, &rhs)
                || (!case_a && !check_tang_edge(false, k_d, r2, &w_d, &h_d, &rhs))
            {
                return false;
            }
        }
        for k_a in 1..=max_sd1 {
            let w_a = BigRat::from_i128(k_a as i128, 2).min(w_off_hi.clone());
            let h_a = if lam.is_zero() {
                rho_b.clone()
            } else {
                rho_b.add(&lam2.mul(&w_a).div(w_lo))
            };
            let two_ka_g = BigRat::from_int(2 * (k_a as i128)).mul(&g);
            if rho_m_m1 < two_ka_g {
                return false;
            }
            let rhs = rho_m_m1.sub(&two_ka_g).sq();
            if !check_tang_edge(!case_a, k_a, r2, &w_a, &h_a, &rhs)
                || (!case_a && !check_tang_edge(false, k_a, r2, &w_a, &h_a, &rhs))
            {
                return false;
            }
        }
        for k_a in 1..=max_sd2 {
            let w_a = BigRat::from_i128(k_a as i128, 2).min(w_off_hi.clone());
            let h_a = if lam.is_zero() {
                rho_b.clone()
            } else {
                rho_b.add(&lam2.mul(&w_a).div(w_lo))
            };
            let two_ka_g = BigRat::from_int(2 * (k_a as i128)).mul(&g);
            if rho_m_2 < two_ka_g {
                return false;
            }
            let rhs = rho_m_2.sub(&two_ka_g).sq();
            if !check_tang_edge(!case_a, k_a, r2, &w_a, &h_a, &rhs)
                || (!case_a && !check_tang_edge(false, k_a, r2, &w_a, &h_a, &rhs))
            {
                return false;
            }
        }
    }
    true
}

/// Optimize `(r1_est, r2_est, m1_drop_est, best_fj)` for `checkRppN2CellSharpQ` over `alpha_sq`
/// (evaluating the exact `aniso1`/`aniso2` lift on each `alpha_sq` candidate).
#[allow(clippy::too_many_arguments)]
pub fn est_r2_r1_sharp_opt_f(
    n: i32,
    j: i32,
    s: i32,
    k_g: i32,
    s3_skip: i32,
    w_hi_f: f64,
    case_a: bool,
    cl_f: f64,
    ch_f: f64,
    lam_f: f64,
    use_max_card: bool,
    r_t3w_sq_cap_f: Option<f64>,
    prev_fs_f: &[f64],
) -> (f64, f64, f64, f64) {
    est_r2_r1_sharp_opt_f_with_hkz3(
        n, j, s, k_g, s3_skip, w_hi_f, case_a, cl_f, ch_f, lam_f, use_max_card, r_t3w_sq_cap_f,
        prev_fs_f, false,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn est_r2_r1_sharp_opt_f_with_hkz3(
    n: i32,
    j: i32,
    s: i32,
    k_g: i32,
    s3_skip: i32,
    w_hi_f: f64,
    case_a: bool,
    cl_f: f64,
    ch_f: f64,
    lam_f: f64,
    use_max_card: bool,
    r_t3w_sq_cap_f: Option<f64>,
    prev_fs_f: &[f64],
    use_hkz3_n3: bool,
) -> (f64, f64, f64, f64) {
    let g = 1.0 / ((n + 1) as f64);
    if 2.0 * (k_g as f64) * g > 2.0 {
        return (0.0, 0.0, 1.0, 0.0);
    }
    let w_off_hi = if case_a {
        (w_hi_f - cl_f.max(0.5)).max(0.0)
    } else {
        (w_hi_f - cl_f).max(0.0)
    };
    let h_off_s = if lam_f == 0.0 {
        1.0
    } else if cl_f <= 1e-12 {
        return (0.0, 0.0, 1.0, 0.0);
    } else {
        1.0 + lam_f * lam_f * 0.5 / cl_f
    };
    let rsq_cap = (1.0 - 2.0 * g).powi(2) / 8.0;
    let mut r2_sq_base = rsq_cap / h_off_s;
    if let Some(cap) = r_t3w_sq_cap_f {
        r2_sq_base = r2_sq_base.min(cap / h_off_s);
    }
    if r2_sq_base <= 0.0 {
        return (0.0, 0.0, 1.0, 0.0);
    }
    let om2 = (1.0 - lam_f) * (1.0 - lam_f);
    let lam2 = lam_f * lam_f;

    let w_g_hi = if case_a {
        ch_f.min((k_g as f64) * 0.5).min(w_hi_f)
    } else {
        ch_f.min((k_g as f64) * 0.5).min(w_hi_f - 0.5)
    };
    let h_g_up = 1.0 + om2 * (1.0 - cl_f / w_hi_f);
    if h_g_up <= 0.0 {
        return (0.0, 0.0, 1.0, 0.0);
    }
    let rhs_g = 2.0 - 2.0 * (k_g as f64) * g;
    let q_g = q_tang_ub_f(case_a, k_g, w_g_hi);
    let r1_sq_cap = rsq_cap.min((rhs_g * rhs_g) / (4.0 * q_g * h_g_up));
    if r1_sq_cap <= 0.0 {
        return (0.0, 0.0, 1.0, 0.0);
    }

    // Supersets
    for off in 0..(j - s - 1).max(0) {
        let rho = off + 3;
        let max_a0 = if rho <= j - s {
            (n + rho - j - 2 - k_g).max(0)
        } else {
            (n - s - k_g).max(0)
        };
        let max_a = if rho == 3 && rho <= j - s {
            ((s3_skip - 1).max(0) - k_g).max(0).min(max_a0)
        } else {
            max_a0
        };
        for k_a in 1..=max_a {
            let k_h = k_g + k_a;
            let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
            let tl = if lam_f == 0.0 { 0.0 } else { lam2 * w_a / cl_f };
            let h_a = (rho as f64) + tl;
            let w_h_t = ((k_h as f64) * 0.5).min(ch_f + (k_a as f64) * 0.5).min(w_hi_f);
            let w_h_f = ((k_h as f64) * 0.5).min(ch_f + (k_a as f64) * 0.5).min(w_hi_f - 0.5);
            let h_h_t = ((rho - 1) as f64) + om2 * (1.0 - cl_f.max(0.5) / w_hi_f).max(0.0) + tl;
            let h_h_f = ((rho - 1) as f64) + om2 * (1.0 - cl_f / w_hi_f).max(0.0) + tl;
            let rhs_d = (rho as f64) - 2.0 * (k_h as f64) * g;
            let r2_dir = if rhs_d > 0.0 {
                let b1 = (rhs_d * rhs_d) / (4.0 * q_tang_ub_f(true, k_h, w_h_t) * h_h_t);
                if case_a {
                    b1
                } else {
                    b1.min((rhs_d * rhs_d) / (4.0 * q_tang_ub_f(false, k_h, w_h_f) * h_h_f))
                }
            } else {
                0.0
            };
            let rhs_s = ((rho - 2) as f64) - 2.0 * (k_a as f64) * g;
            let r2_spl = if rhs_s > 0.0 {
                let b1 = (rhs_s * rhs_s) / (4.0 * q_tang_ub_f(!case_a, k_a, w_a) * h_a);
                if case_a {
                    b1
                } else {
                    b1.min((rhs_s * rhs_s) / (4.0 * q_tang_ub_f(false, k_a, w_a) * h_a))
                }
            } else {
                0.0
            };
            r2_sq_base = r2_sq_base.min(r2_dir.max(r2_spl));
        }
    }
    // Disjoint non-supersets
    for off in 0..(j - s - 1).max(0) {
        let rho = off + 2;
        let max_disj0 = max_non_sup_card_submod(n, j, s, k_g, rho);
        let max_disj = if rho == 2 && use_max_card {
            k_g.min(max_disj0)
        } else if rho == 3 {
            (s3_skip - 1).max(0).min(max_disj0)
        } else {
            max_disj0
        };
        for k_d in 1..=max_disj {
            let w_d = ((k_d as f64) * 0.5).min(w_off_hi);
            let h_d = (rho as f64) + if lam_f == 0.0 { 0.0 } else { lam2 * w_d / cl_f };
            let rhs = (rho as f64) - 2.0 * (k_d as f64) * g;
            if rhs <= 0.0 {
                return (0.0, 0.0, 1.0, 0.0);
            }
            let b1 = (rhs * rhs) / (4.0 * q_tang_ub_f(!case_a, k_d, w_d) * h_d);
            let b = if case_a {
                b1
            } else {
                b1.min((rhs * rhs) / (4.0 * q_tang_ub_f(false, k_d, w_d) * h_d))
            };
            r2_sq_base = r2_sq_base.min(b);
        }
    }
    if r2_sq_base <= 0.0 {
        return (0.0, 0.0, 1.0, 0.0);
    }

    let mut sd1_terms: Vec<(f64, f64, f64, f64)> = Vec::with_capacity(16);
    for off in 0..(j - s - 1).max(0) {
        let rho = off + 2;
        let max_sd10 = max_non_sup_sdiff_card_submod(n, j, s, k_g, rho);
        let max_sd1 = if rho == 2 && use_max_card {
            (k_g - 1).max(0).min(max_sd10)
        } else if rho == 3 {
            (s3_skip - 2).max(0).min(max_sd10)
        } else {
            max_sd10
        };
        for k_a in 1..=max_sd1 {
            let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
            let h_a = (rho as f64) + if lam_f == 0.0 { 0.0 } else { lam2 * w_a / cl_f };
            let q1 = q_tang_ub_f(!case_a, k_a, w_a);
            let q_max = if case_a { q1 } else { q1.max(q_tang_ub_f(false, k_a, w_a)) };
            sd1_terms.push((rho as f64, k_a as f64, h_a, q_max));
        }
    }

    let a_bal = (r1_sq_cap / r2_sq_base).clamp(0.02, 1.0);
    let a2_grid = [
        1.0,
        0.78,
        0.60,
        0.45,
        0.32,
        0.22,
        0.14,
        0.08,
        0.04,
        a_bal,
        (0.7 * a_bal).max(0.02),
    ];
    let is_lam1 = (lam_f - 1.0).abs() < 1e-12;
    let ju = j as usize;
    let mut best = (0.0_f64, 0.0_f64, 1.0_f64, 0.0_f64);

    for &a2_target in &a2_grid {
        let mut r2_cur = r2_sq_base;
        let mut m1_cur = 1.0_f64;
        let mut ok = true;
        for _ in 0..3 {
            let r1_sq = r1_sq_cap.min(a2_target * r2_cur);
            let r1_use = r1_sq.sqrt();
            let r_t3w = (r2_cur * h_off_s).sqrt();
            m1_cur = sharp_rk1_inter_drop_f(r1_use, r_t3w, g, k_g);
            let mut r2_next = r2_sq_base;
            for &(rho_f, ka_f, h_a, q_max) in &sd1_terms {
                let rhs = rho_f - m1_cur - 2.0 * ka_f * g;
                if rhs <= 0.0 {
                    ok = false;
                    break;
                }
                let b = (rhs * rhs) / (4.0 * q_max * h_a);
                if b < r2_next {
                    r2_next = b;
                }
            }
            if !ok || r2_next <= 0.0 {
                ok = false;
                break;
            }
            r2_cur = r2_next;
        }
        if !ok {
            continue;
        }
        let r1_sq = r1_sq_cap.min(a2_target * r2_cur);
        let a2_act = (r1_sq / r2_cur).clamp(1e-9, 1.0);
        let fj = if is_lam1 {
            if use_hkz3_n3 {
                lift_aniso1_n3_f(ju, 4.0 * r1_sq, a2_act, prev_fs_f)
            } else {
                lift_aniso1_f(ju, 4.0 * r1_sq, a2_act, prev_fs_f)
            }
        } else if use_hkz3_n3 {
            lift_aniso2_n3_f(ju, 4.0 * r1_sq, a2_act, prev_fs_f)
        } else {
            lift_aniso2_f(ju, 4.0 * r1_sq, a2_act, prev_fs_f)
        };
        if fj > best.3 {
            best = (r1_sq.sqrt(), r2_cur.sqrt(), m1_cur, fj);
        }
    }
    best
}

/// Optimize `(r1_est, r2_est, m1_drop_est, best_fj)` for `checkRppN3Rank3CellSharpQ` over `alpha_sq`
/// (evaluating the exact `aniso2`/`aniso3` lift on each `alpha_sq` candidate).
#[allow(clippy::too_many_arguments, dead_code)]
pub fn est_r2_r1_rank3_opt_f(
    n: i32,
    j: i32,
    s: i32,
    k_h: i32,
    skip2: i32,
    w_hi_f: f64,
    case_a: bool,
    cl_f: f64,
    ch_f: f64,
    lam_f: f64,
    use_max_card: bool,
    r_t3w_sq_cap_f: Option<f64>,
    prev_fs_f: &[f64],
) -> (f64, f64, f64, f64) {
    est_r2_r1_rank3_opt_f_with_hkz3(
        n, j, s, k_h, skip2, w_hi_f, case_a, cl_f, ch_f, lam_f, use_max_card, r_t3w_sq_cap_f,
        prev_fs_f, false,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn est_r2_r1_rank3_opt_f_with_hkz3(
    n: i32,
    j: i32,
    s: i32,
    k_h: i32,
    skip2: i32,
    w_hi_f: f64,
    case_a: bool,
    cl_f: f64,
    ch_f: f64,
    lam_f: f64,
    use_max_card: bool,
    r_t3w_sq_cap_f: Option<f64>,
    prev_fs_f: &[f64],
    use_hkz3_n3: bool,
) -> (f64, f64, f64, f64) {
    let g = 1.0 / ((n + 1) as f64);
    let k2_sub_max = (k_h - 1).max(0).min((skip2 - 1).max(0).min(n - j));
    if 2.0 * (k_h as f64) * g > 3.0 || 2.0 * (k2_sub_max as f64) * g > 2.0 {
        return (0.0, 0.0, 1.0, 0.0);
    }
    let w_off_hi = if case_a {
        (w_hi_f - cl_f.max(0.5)).max(0.0)
    } else {
        (w_hi_f - cl_f).max(0.0)
    };
    let h_off_s = if lam_f == 0.0 {
        1.0
    } else if cl_f <= 1e-12 {
        return (0.0, 0.0, 1.0, 0.0);
    } else {
        1.0 + lam_f * lam_f * 0.5 / cl_f
    };
    let rsq_cap = (1.0 - 2.0 * g).powi(2) / 8.0;
    let mut r2_sq_base = rsq_cap / h_off_s;
    if let Some(cap) = r_t3w_sq_cap_f {
        r2_sq_base = r2_sq_base.min(cap / h_off_s);
    }
    if r2_sq_base <= 0.0 {
        return (0.0, 0.0, 1.0, 0.0);
    }
    let om2 = (1.0 - lam_f) * (1.0 - lam_f);
    let lam2 = lam_f * lam_f;

    let w_h_hi = if case_a {
        ch_f.min((k_h as f64) * 0.5).min(w_hi_f)
    } else {
        ch_f.min((k_h as f64) * 0.5).min(w_hi_f - 0.5)
    };
    let h_h_up = 2.0 + om2 * (1.0 - cl_f / w_hi_f);
    if h_h_up <= 0.0 {
        return (0.0, 0.0, 1.0, 0.0);
    }
    let rhs_h = 3.0 - 2.0 * (k_h as f64) * g;
    let mut r1_sq_cap = rsq_cap.min((rhs_h * rhs_h) / (4.0 * q_tang_ub_f(case_a, k_h, w_h_hi) * h_h_up));
    for k2 in 2..=k2_sub_max {
        let w2 = ((k2 as f64) * 0.5).min(w_h_hi);
        let rhs2 = 2.0 - 2.0 * (k2 as f64) * g;
        if rhs2 <= 0.0 {
            return (0.0, 0.0, 1.0, 0.0);
        }
        r1_sq_cap = r1_sq_cap.min((rhs2 * rhs2) / (8.0 * q_tang_ub_f(case_a, k2, w2)));
        if case_a {
            r1_sq_cap = r1_sq_cap.min((rhs2 * rhs2) / (8.0 * q_tang_ub_f(false, k2, w2)));
        }
    }
    if r1_sq_cap <= 0.0 {
        return (0.0, 0.0, 1.0, 0.0);
    }

    // Supersets
    for off in 0..(j - s - 2).max(0) {
        let rho = off + 4;
        let max_a = if rho <= j - s {
            (n + rho - j - 2 - k_h).max(0)
        } else {
            (n - s - k_h).max(0)
        };
        for k_a in 1..=max_a {
            let k_tot = k_h + k_a;
            let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
            let tl = if lam_f == 0.0 { 0.0 } else { lam2 * w_a / cl_f };
            let h_a = (rho as f64) + tl;
            let w_h_t = ((k_tot as f64) * 0.5).min(ch_f + (k_a as f64) * 0.5).min(w_hi_f);
            let w_h_f = ((k_tot as f64) * 0.5).min(ch_f + (k_a as f64) * 0.5).min(w_hi_f - 0.5);
            let h_h_t = ((rho - 1) as f64) + om2 * (1.0 - cl_f.max(0.5) / w_hi_f).max(0.0) + tl;
            let h_h_f = ((rho - 1) as f64) + om2 * (1.0 - cl_f / w_hi_f).max(0.0) + tl;
            let rhs_d = (rho as f64) - 2.0 * (k_tot as f64) * g;
            let r2_dir = if rhs_d > 0.0 {
                let b1 = (rhs_d * rhs_d) / (4.0 * q_tang_ub_f(true, k_tot, w_h_t) * h_h_t);
                if case_a {
                    b1
                } else {
                    b1.min((rhs_d * rhs_d) / (4.0 * q_tang_ub_f(false, k_tot, w_h_f) * h_h_f))
                }
            } else {
                0.0
            };
            let rhs_s = ((rho - 3) as f64) - 2.0 * (k_a as f64) * g;
            let r2_spl = if rhs_s > 0.0 {
                let b1 = (rhs_s * rhs_s) / (4.0 * q_tang_ub_f(!case_a, k_a, w_a) * h_a);
                if case_a {
                    b1
                } else {
                    b1.min((rhs_s * rhs_s) / (4.0 * q_tang_ub_f(false, k_a, w_a) * h_a))
                }
            } else {
                0.0
            };
            r2_sq_base = r2_sq_base.min(r2_dir.max(r2_spl));
        }
    }
    // Disjoint + sd2 non-supersets
    for off in 0..(j - s - 1).max(0) {
        let rho = off + 2;
        let max_disj0 = max_non_sup_card_rank3(n, j, s, k_h, rho);
        let max_sd20 = if rho <= 2 { 0 } else { max_non_sup_sdiff2_rank3(n, j, s, k_h, rho) };
        let max_disj = if rho == 2 {
            (skip2 - 1).max(0).min(max_disj0)
        } else if rho == 3 && use_max_card {
            k_h.min(max_disj0)
        } else {
            max_disj0
        };
        let max_sd2 = if rho == 3 && use_max_card {
            (k_h - 2).max(0).min(max_sd20)
        } else {
            max_sd20
        };
        for k_d in 1..=max_disj {
            let w_d = ((k_d as f64) * 0.5).min(w_off_hi);
            let h_d = (rho as f64) + if lam_f == 0.0 { 0.0 } else { lam2 * w_d / cl_f };
            let rhs = (rho as f64) - 2.0 * (k_d as f64) * g;
            if rhs <= 0.0 {
                return (0.0, 0.0, 1.0, 0.0);
            }
            let b1 = (rhs * rhs) / (4.0 * q_tang_ub_f(!case_a, k_d, w_d) * h_d);
            let b = if case_a {
                b1
            } else {
                b1.min((rhs * rhs) / (4.0 * q_tang_ub_f(false, k_d, w_d) * h_d))
            };
            r2_sq_base = r2_sq_base.min(b);
        }
        for k_a in 1..=max_sd2 {
            let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
            let h_a = (rho as f64) + if lam_f == 0.0 { 0.0 } else { lam2 * w_a / cl_f };
            let rhs = ((rho - 2) as f64) - 2.0 * (k_a as f64) * g;
            if rhs <= 0.0 {
                return (0.0, 0.0, 1.0, 0.0);
            }
            let b1 = (rhs * rhs) / (4.0 * q_tang_ub_f(!case_a, k_a, w_a) * h_a);
            let b = if case_a {
                b1
            } else {
                b1.min((rhs * rhs) / (4.0 * q_tang_ub_f(false, k_a, w_a) * h_a))
            };
            r2_sq_base = r2_sq_base.min(b);
        }
    }
    if r2_sq_base <= 0.0 {
        return (0.0, 0.0, 1.0, 0.0);
    }

    let mut sd1_terms: Vec<(f64, f64, f64, f64)> = Vec::with_capacity(16);
    for off in 0..(j - s - 1).max(0) {
        let rho = off + 2;
        let max_sd10 = max_non_sup_sdiff1_rank3(n, j, s, k_h, rho);
        let max_sd1 = if rho == 2 {
            (skip2 - 2).max(0).min(max_sd10)
        } else if rho == 3 && use_max_card {
            (k_h - 1).max(0).min(max_sd10)
        } else {
            max_sd10
        };
        for k_a in 1..=max_sd1 {
            let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
            let h_a = (rho as f64) + if lam_f == 0.0 { 0.0 } else { lam2 * w_a / cl_f };
            let q1 = q_tang_ub_f(!case_a, k_a, w_a);
            let q_max = if case_a { q1 } else { q1.max(q_tang_ub_f(false, k_a, w_a)) };
            sd1_terms.push((rho as f64, k_a as f64, h_a, q_max));
        }
    }

    let a_bal = (r1_sq_cap / r2_sq_base).clamp(0.02, 1.0);
    let a2_grid = [
        1.0,
        0.78,
        0.60,
        0.45,
        0.32,
        0.22,
        0.14,
        0.08,
        0.04,
        a_bal,
        (0.7 * a_bal).max(0.02),
    ];
    let is_lam1 = (lam_f - 1.0).abs() < 1e-12;
    let ju = j as usize;
    let mut best = (0.0_f64, 0.0_f64, 1.0_f64, 0.0_f64);

    for &a2_target in &a2_grid {
        let mut r2_cur = r2_sq_base;
        let mut m1_cur = 1.0_f64;
        let mut ok = true;
        for _ in 0..3 {
            let r1_sq = r1_sq_cap.min(a2_target * r2_cur);
            let r1_use = r1_sq.sqrt();
            let r_t3w = (r2_cur * h_off_s).sqrt();
            m1_cur = sharp_rk1_inter_drop_f(r1_use, r_t3w, g, k_h);
            let mut r2_next = r2_sq_base;
            for &(rho_f, ka_f, h_a, q_max) in &sd1_terms {
                let rhs = rho_f - m1_cur - 2.0 * ka_f * g;
                if rhs <= 0.0 {
                    ok = false;
                    break;
                }
                let b = (rhs * rhs) / (4.0 * q_max * h_a);
                if b < r2_next {
                    r2_next = b;
                }
            }
            if !ok || r2_next <= 0.0 {
                ok = false;
                break;
            }
            r2_cur = r2_next;
        }
        if !ok {
            continue;
        }
        let r1_sq = r1_sq_cap.min(a2_target * r2_cur);
        let a2_act = (r1_sq / r2_cur).clamp(1e-9, 1.0);
        let fj = if is_lam1 {
            if use_hkz3_n3 {
                lift_aniso2_n3_f(ju, 4.0 * r1_sq, a2_act, prev_fs_f)
            } else {
                lift_aniso2_f(ju, 4.0 * r1_sq, a2_act, prev_fs_f)
            }
        } else if use_hkz3_n3 {
            lift_aniso3_n3_f(ju, 4.0 * r1_sq, a2_act, prev_fs_f)
        } else {
            lift_aniso3_f(ju, 4.0 * r1_sq, a2_act, prev_fs_f)
        };
        if fj > best.3 {
            best = (r1_sq.sqrt(), r2_cur.sqrt(), m1_cur, fj);
        }
    }
    best
}
