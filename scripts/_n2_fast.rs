//! Zero-dependency exact checked-i128 rational & float inner kernels for
//! `scripts/emit_n2_delta_k18_21.py`.
//!
//! Boolean `extern "C"` entrypoints return:
//!   1  => true (exact)
//!   0  => false (exact)
//!  -1  => i128 overflow or uninitialized tangents (caller falls back to Python Fraction)

use std::sync::OnceLock;

#[derive(Clone, Copy, Debug)]
struct Q {
    n: i128,
    d: i128,
}

#[derive(Clone, Copy, Debug)]
struct Tang {
    a: Q,
    b: Q,
    af: f64,
    bf: f64,
}

static TANGENTS: OnceLock<Vec<Tang>> = OnceLock::new();

#[inline]
fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[inline]
fn q_new(n: i128, d: i128) -> Option<Q> {
    if d == 0 {
        return None;
    }
    let (nn, dd) = if d < 0 {
        (n.checked_neg()?, d.checked_neg()?)
    } else {
        (n, d)
    };
    if nn == 0 {
        return Some(Q { n: 0, d: 1 });
    }
    let g = gcd_u128(nn.unsigned_abs(), dd as u128) as i128;
    Some(Q {
        n: nn / g,
        d: dd / g,
    })
}

#[inline]
fn q_int(v: i128) -> Q {
    Q { n: v, d: 1 }
}

#[inline]
fn q_half() -> Q {
    Q { n: 1, d: 2 }
}

#[inline]
fn q_zero() -> Q {
    Q { n: 0, d: 1 }
}

#[inline]
fn q_one() -> Q {
    Q { n: 1, d: 1 }
}

#[inline]
fn q_f64(q: Q) -> f64 {
    (q.n as f64) / (q.d as f64)
}

#[inline]
fn q_add(a: Q, b: Q) -> Option<Q> {
    let g = gcd_u128(a.d as u128, b.d as u128) as i128;
    let ad = a.d / g;
    let bd = b.d / g;
    let num = a.n.checked_mul(bd)?.checked_add(b.n.checked_mul(ad)?)?;
    let den = a.d.checked_mul(bd)?;
    q_new(num, den)
}

#[inline]
fn q_sub(a: Q, b: Q) -> Option<Q> {
    let g = gcd_u128(a.d as u128, b.d as u128) as i128;
    let ad = a.d / g;
    let bd = b.d / g;
    let num = a.n.checked_mul(bd)?.checked_sub(b.n.checked_mul(ad)?)?;
    let den = a.d.checked_mul(bd)?;
    q_new(num, den)
}

#[inline]
fn q_mul(a: Q, b: Q) -> Option<Q> {
    if a.n == 0 || b.n == 0 {
        return Some(q_zero());
    }
    let g1 = gcd_u128(a.n.unsigned_abs(), b.d as u128) as i128;
    let g2 = gcd_u128(b.n.unsigned_abs(), a.d as u128) as i128;
    let num = (a.n / g1).checked_mul(b.n / g2)?;
    let den = (a.d / g2).checked_mul(b.d / g1)?;
    Some(Q { n: num, d: den })
}

#[inline]
fn q_div(a: Q, b: Q) -> Option<Q> {
    if b.n == 0 {
        return None;
    }
    let inv = q_new(b.d, b.n)?;
    q_mul(a, inv)
}

#[inline]
fn q_sq(a: Q) -> Option<Q> {
    q_mul(a, a)
}

#[inline]
fn q_le(a: Q, b: Q) -> Option<bool> {
    let g = gcd_u128(a.d as u128, b.d as u128) as i128;
    let lhs = a.n.checked_mul(b.d / g)?;
    let rhs = b.n.checked_mul(a.d / g)?;
    Some(lhs <= rhs)
}

#[inline]
fn q_lt(a: Q, b: Q) -> Option<bool> {
    let g = gcd_u128(a.d as u128, b.d as u128) as i128;
    let lhs = a.n.checked_mul(b.d / g)?;
    let rhs = b.n.checked_mul(a.d / g)?;
    Some(lhs < rhs)
}

#[inline]
fn q_min(a: Q, b: Q) -> Option<Q> {
    Some(if q_le(a, b)? { a } else { b })
}

#[inline]
fn q_max(a: Q, b: Q) -> Option<Q> {
    Some(if q_le(a, b)? { b } else { a })
}

#[inline]
fn quad_max_on_f(alpha: f64, b_slope: f64, rho: f64, c_slope: f64, lo: f64, hi: f64) -> f64 {
    let v_lo = (alpha + b_slope * lo) * (rho - c_slope * lo);
    let v_hi = (alpha + b_slope * hi) * (rho - c_slope * hi);
    if c_slope <= 0.0 {
        return if v_lo >= v_hi { v_lo } else { v_hi };
    }
    let x_star = (b_slope * rho - alpha * c_slope) / (2.0 * b_slope * c_slope);
    let x_clamp = if x_star < lo {
        lo
    } else if x_star > hi {
        hi
    } else {
        x_star
    };
    let v_c = (alpha + b_slope * x_clamp) * (rho - c_slope * x_clamp);
    v_lo.max(v_hi).max(v_c)
}

fn quad_max_on_q(alpha: Q, b_slope: Q, rho: Q, c_slope: Q, lo: Q, hi: Q) -> Option<Q> {
    let v_lo = q_mul(q_add(alpha, q_mul(b_slope, lo)?)?, q_sub(rho, q_mul(c_slope, lo)?)?)?;
    let v_hi = q_mul(q_add(alpha, q_mul(b_slope, hi)?)?, q_sub(rho, q_mul(c_slope, hi)?)?)?;
    if c_slope.n <= 0 {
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

fn check_tang_edge_inner(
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
    let lhs0 = q_mul(q_mul(r2_4, q_int(2 * (k as i128)))?, h_up)?;
    if q_le(lhs0, rhs_sq)? {
        return Some(true);
    }
    if has_k0 && k == 1 {
        let lhs1 = q_mul(q_mul(r2_4, q_int(2))?, h_up)?;
        return q_le(lhs1, rhs_sq);
    }
    let w_rem = q_max(q_zero(), q_sub(w_hi, q_half())?)?;
    let r2_4_f = q_f64(r2_4);
    let h_up_f = q_f64(h_up);
    let rhs_f = q_f64(rhs_sq);
    let w_hi_f = q_f64(w_hi);
    let w_rem_f = q_f64(w_rem);
    let kf = k as f64;
    let km1 = (k - 1) as i128;
    let ki = k as i128;
    for t in tangs {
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
            if q_le(q_mul(q_mul(r2_4, q_up)?, h_up)?, rhs_sq)? {
                return Some(true);
            }
        }
    }
    Some(false)
}

fn check_tang_quad_pair_inner(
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

fn check_rpp_s0_tang_skip_inner(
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
    if !check_tang_edge_inner(tangs, true, n, r, w_hi, q_int(j as i128), rhs0)? {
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
                if !check_tang_quad_pair_inner(
                    tangs,
                    false,
                    k,
                    r,
                    rho_q,
                    c_slope,
                    wg_min,
                    q_min(wg_max, q_sub(w_hi, half)?)?,
                    rhs_sq,
                )? {
                    return Some(false);
                }
                if !check_tang_quad_pair_inner(
                    tangs,
                    true,
                    k,
                    r,
                    rho_q,
                    c_slope,
                    q_max(wg_min, half)?,
                    wg_max,
                    rhs_sq,
                )? {
                    return Some(false);
                }
            }
        }
    }
    Some(true)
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
fn check_coloop_lambda_tang_cell_skip_inner(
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
    if !check_tang_edge_inner(tangs, case_a, k_f, r, wf_hi, h_f, rhs_f)? {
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
                    if !check_tang_quad_pair_inner(
                        tangs, false, k, r, rho_q, c_slope, wh_min, wh_max, rhs_sq,
                    )? {
                        return Some(false);
                    }
                } else {
                    if !check_tang_quad_pair_inner(
                        tangs,
                        false,
                        k,
                        r,
                        rho_q,
                        c_slope,
                        wh_min,
                        q_min(wh_max, q_sub(wf_hi, half)?)?,
                        rhs_sq,
                    )? {
                        return Some(false);
                    }
                    if !check_tang_quad_pair_inner(
                        tangs,
                        true,
                        k,
                        r,
                        rho_q,
                        c_slope,
                        q_max(wh_min, half)?,
                        wh_max,
                        rhs_sq,
                    )? {
                        return Some(false);
                    }
                }
            }
        }
    }
    Some(true)
}

#[inline]
fn max_non_sup_card_submod(n: i32, j: i32, s: i32, k_star: i32, rho: i32) -> i32 {
    if rho <= j - s - 2 {
        (n + rho - j - k_star).max(0)
    } else {
        (n - s - k_star).max(0)
    }
}

#[inline]
fn max_non_sup_sdiff_card_submod(n: i32, j: i32, s: i32, k_star: i32, rho: i32) -> i32 {
    if rho <= j - s - 1 {
        (n + rho - j - 1 - k_star).max(0)
    } else {
        (n - s - k_star).max(0)
    }
}

#[allow(clippy::too_many_arguments)]
fn check_rpp_n2_cell_inner(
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
    if !check_tang_edge_inner(tangs, case_a, k_g, r1, w_g_hi, h_g_up, rhs_g)? {
        return Some(false);
    }

    // Superset H >= G_* (rho = 3..j-s+1)
    let om_w_t = q_mul(
        oml2,
        q_max(q_zero(), q_sub(q_one(), q_div(q_max(half, w_lo)?, w_hi)?)?)?,
    )?;
    let om_w_f = q_mul(oml2, q_max(q_zero(), q_sub(q_one(), q_div(w_lo, w_hi)?)?)?)?;
    for off in 0..(j - s - 1) {
        let rho = off + 3;
        let max_a = if rho <= j - s {
            n + rho - j - 2 - k_g
        } else {
            n - s - k_g
        };
        for k_a in 1..=max_a {
            let k_h = k_g + k_a;
            let w_a = q_min(q_new(k_a as i128, 2)?, w_off_hi)?;
            let tl = if lam.n == 0 {
                q_zero()
            } else {
                q_div(q_mul(lam2, w_a)?, w_lo)?
            };
            let h_a = q_add(q_int(rho as i128), tl)?;
            let w_h_t = q_min(
                q_new(k_h as i128, 2)?,
                q_min(q_add(w_hi_c, q_new(k_a as i128, 2)?)?, w_hi)?,
            )?;
            let w_h_f = q_min(
                q_new(k_h as i128, 2)?,
                q_min(
                    q_add(w_hi_c, q_new(k_a as i128, 2)?)?,
                    q_sub(w_hi, half)?,
                )?,
            )?;
            let h_h_t = q_add(q_add(q_int((rho - 1) as i128), om_w_t)?, tl)?;
            let h_h_f = q_add(q_add(q_int((rho - 1) as i128), om_w_f)?, tl)?;
            let two_kh_g = q_mul(q_int(2 * (k_h as i128)), g)?;
            let direct_ok = if q_le(two_kh_g, q_int(rho as i128))? {
                let rhs_d = q_sq(q_sub(q_int(rho as i128), two_kh_g)?)?;
                check_tang_edge_inner(tangs, true, k_h, r2, w_h_t, h_h_t, rhs_d)?
                    && (case_a || check_tang_edge_inner(tangs, false, k_h, r2, w_h_f, h_h_f, rhs_d)?)
            } else {
                false
            };
            if direct_ok {
                continue;
            }
            let two_ka_g = q_mul(q_int(2 * (k_a as i128)), g)?;
            let split_ok = if q_le(two_ka_g, q_int((rho - 2) as i128))? {
                let rhs_s = q_sq(q_sub(q_int((rho - 2) as i128), two_ka_g)?)?;
                check_tang_edge_inner(tangs, !case_a, k_a, r2, w_a, h_a, rhs_s)?
                    && check_tang_edge_inner(tangs, false, k_a, r2, w_a, h_a, rhs_s)?
            } else {
                false
            };
            if !split_ok {
                return Some(false);
            }
        }
    }

    // Non-superset H (rho = 2..j-s)
    for off in 0..(j - s - 1) {
        let rho = off + 2;
        let max_disj = max_non_sup_card_submod(n, j, s, k_g, rho);
        let max_sd = max_non_sup_sdiff_card_submod(n, j, s, k_g, rho);
        for k_d in 1..=max_disj {
            let w_d = q_min(q_new(k_d as i128, 2)?, w_off_hi)?;
            let h_d = if lam.n == 0 {
                q_int(rho as i128)
            } else {
                q_add(q_int(rho as i128), q_div(q_mul(lam2, w_d)?, w_lo)?)?
            };
            let two_kd_g = q_mul(q_int(2 * (k_d as i128)), g)?;
            if q_lt(q_int(rho as i128), two_kd_g)? {
                return Some(false);
            }
            let rhs = q_sq(q_sub(q_int(rho as i128), two_kd_g)?)?;
            if !check_tang_edge_inner(tangs, !case_a, k_d, r2, w_d, h_d, rhs)? {
                return Some(false);
            }
            if !check_tang_edge_inner(tangs, false, k_d, r2, w_d, h_d, rhs)? {
                return Some(false);
            }
        }
        for k_a in 1..=max_sd {
            let w_a = q_min(q_new(k_a as i128, 2)?, w_off_hi)?;
            let h_a = if lam.n == 0 {
                q_int(rho as i128)
            } else {
                q_add(q_int(rho as i128), q_div(q_mul(lam2, w_a)?, w_lo)?)?
            };
            let two_ka_g = q_mul(q_int(2 * (k_a as i128)), g)?;
            if q_lt(q_int((rho - 1) as i128), two_ka_g)? {
                return Some(false);
            }
            let rhs = q_sq(q_sub(q_int((rho - 1) as i128), two_ka_g)?)?;
            if !check_tang_edge_inner(tangs, !case_a, k_a, r2, w_a, h_a, rhs)? {
                return Some(false);
            }
            if !check_tang_edge_inner(tangs, false, k_a, r2, w_a, h_a, rhs)? {
                return Some(false);
            }
        }
    }
    Some(true)
}

#[inline]
fn q_tang_ub_f(tangs: &[Tang], has_k0: bool, k: i32, w_hi_f: f64) -> f64 {
    if k <= 0 {
        return 0.0;
    }
    if has_k0 && k == 1 {
        return 2.0;
    }
    let kf = k as f64;
    let mut best = 2.0 * kf;
    let w_rem = (w_hi_f - 0.5).max(0.0);
    for t in tangs {
        let q_up = if has_k0 {
            2.0 + (kf - 1.0) * t.af + t.bf * w_rem
        } else {
            kf * t.af + t.bf * w_hi_f
        };
        if q_up < best {
            best = q_up;
        }
    }
    best
}

#[no_mangle]
pub unsafe extern "C" fn n2_init_tangents(
    len: usize,
    a_n: *const i64,
    a_d: *const i64,
    b_n: *const i64,
    b_d: *const i64,
) -> i32 {
    if len == 0 || a_n.is_null() || a_d.is_null() || b_n.is_null() || b_d.is_null() {
        return -1;
    }
    let mut v = Vec::with_capacity(len);
    for i in 0..len {
        let an = *a_n.add(i) as i128;
        let ad = *a_d.add(i) as i128;
        let bn = *b_n.add(i) as i128;
        let bd = *b_d.add(i) as i128;
        let a = match q_new(an, ad) {
            Some(q) => q,
            None => return -1,
        };
        let b = match q_new(bn, bd) {
            Some(q) => q,
            None => return -1,
        };
        v.push(Tang {
            a,
            b,
            af: q_f64(a),
            bf: q_f64(b),
        });
    }
    let _ = TANGENTS.set(v);
    1
}

#[no_mangle]
pub extern "C" fn n2_check_tang_edge(
    has_k0: i32,
    k: i32,
    rn: i64,
    rd: i64,
    whn: i64,
    whd: i64,
    hn: i64,
    hd: i64,
    rhsn: i64,
    rhsd: i64,
) -> i32 {
    let tangs = match TANGENTS.get() {
        Some(t) => t,
        None => return -1,
    };
    let res = (|| {
        let r = q_new(rn as i128, rd as i128)?;
        let w_hi = q_new(whn as i128, whd as i128)?;
        let h_up = q_new(hn as i128, hd as i128)?;
        let rhs = q_new(rhsn as i128, rhsd as i128)?;
        check_tang_edge_inner(tangs, has_k0 != 0, k, r, w_hi, h_up, rhs)
    })();
    match res {
        Some(true) => 1,
        Some(false) => 0,
        None => -1,
    }
}

#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn n2_check_tang_quad_pair(
    has_k0: i32,
    k: i32,
    rn: i64,
    rd: i64,
    rhon: i64,
    rhod: i64,
    cn: i64,
    cd: i64,
    lon: i64,
    lod: i64,
    hin: i64,
    hid: i64,
    rhsn: i64,
    rhsd: i64,
) -> i32 {
    let tangs = match TANGENTS.get() {
        Some(t) => t,
        None => return -1,
    };
    let res = (|| {
        let r = q_new(rn as i128, rd as i128)?;
        let rho = q_new(rhon as i128, rhod as i128)?;
        let c = q_new(cn as i128, cd as i128)?;
        let lo = q_new(lon as i128, lod as i128)?;
        let hi = q_new(hin as i128, hid as i128)?;
        let rhs = q_new(rhsn as i128, rhsd as i128)?;
        check_tang_quad_pair_inner(tangs, has_k0 != 0, k, r, rho, c, lo, hi, rhs)
    })();
    match res {
        Some(true) => 1,
        Some(false) => 0,
        None => -1,
    }
}

#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn n2_check_rpp_s0_tang_skip(
    n: i32,
    j: i32,
    gn: i64,
    gd: i64,
    rn: i64,
    rd: i64,
    wlon: i64,
    wlod: i64,
    whin: i64,
    whid: i64,
    skip_min_k: i32,
) -> i32 {
    let tangs = match TANGENTS.get() {
        Some(t) => t,
        None => return -1,
    };
    let res = (|| {
        let g = q_new(gn as i128, gd as i128)?;
        let r = q_new(rn as i128, rd as i128)?;
        let w_lo = q_new(wlon as i128, wlod as i128)?;
        let w_hi = q_new(whin as i128, whid as i128)?;
        check_rpp_s0_tang_skip_inner(tangs, n, j, g, r, w_lo, w_hi, skip_min_k)
    })();
    match res {
        Some(true) => 1,
        Some(false) => 0,
        None => -1,
    }
}

#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn n2_check_coloop_lambda_tang_cell_skip(
    n: i32,
    j: i32,
    s: i32,
    gn: i64,
    gd: i64,
    rn: i64,
    rd: i64,
    whin: i64,
    whid: i64,
    skip_min_k: i32,
    case_a: i32,
    wflon: i64,
    wflod: i64,
    wfhin: i64,
    wfhid: i64,
    lamn: i64,
    lamd: i64,
) -> i32 {
    let tangs = match TANGENTS.get() {
        Some(t) => t,
        None => return -1,
    };
    let res = (|| {
        let g = q_new(gn as i128, gd as i128)?;
        let r = q_new(rn as i128, rd as i128)?;
        let w_hi = q_new(whin as i128, whid as i128)?;
        let wf_lo = q_new(wflon as i128, wflod as i128)?;
        let wf_hi = q_new(wfhin as i128, wfhid as i128)?;
        let lam = q_new(lamn as i128, lamd as i128)?;
        check_coloop_lambda_tang_cell_skip_inner(
            tangs,
            n,
            j,
            s,
            g,
            r,
            w_hi,
            skip_min_k,
            case_a != 0,
            wf_lo,
            wf_hi,
            lam,
        )
    })();
    match res {
        Some(true) => 1,
        Some(false) => 0,
        None => -1,
    }
}

#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn n2_check_rpp_n2_cell(
    n: i32,
    j: i32,
    s: i32,
    k_g: i32,
    whin: i64,
    whid: i64,
    case_a: i32,
    wlon: i64,
    wlod: i64,
    whicn: i64,
    whicd: i64,
    lamn: i64,
    lamd: i64,
    a2n: i64,
    a2d: i64,
    r1n: i64,
    r1d: i64,
    r2n: i64,
    r2d: i64,
) -> i32 {
    let tangs = match TANGENTS.get() {
        Some(t) => t,
        None => return -1,
    };
    let res = (|| {
        let w_hi = q_new(whin as i128, whid as i128)?;
        let w_lo = q_new(wlon as i128, wlod as i128)?;
        let w_hi_c = q_new(whicn as i128, whicd as i128)?;
        let lam = q_new(lamn as i128, lamd as i128)?;
        let a2 = q_new(a2n as i128, a2d as i128)?;
        let r1 = q_new(r1n as i128, r1d as i128)?;
        let r2 = q_new(r2n as i128, r2d as i128)?;
        check_rpp_n2_cell_inner(
            tangs,
            n,
            j,
            s,
            k_g,
            w_hi,
            case_a != 0,
            w_lo,
            w_hi_c,
            lam,
            a2,
            r1,
            r2,
        )
    })();
    match res {
        Some(true) => 1,
        Some(false) => 0,
        None => -1,
    }
}

#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn n2_est_r2_r1_f(
    n: i32,
    j: i32,
    s: i32,
    k_g: i32,
    w_hi_f: f64,
    case_a_i: i32,
    cl_f: f64,
    ch_f: f64,
    lam_f: f64,
    has_cap: i32,
    r_t3w_sq_cap_f: f64,
    out_r1: *mut f64,
    out_r2: *mut f64,
) {
    *out_r1 = 0.0;
    *out_r2 = 0.0;
    let tangs = match TANGENTS.get() {
        Some(t) => t,
        None => return,
    };
    let case_a = case_a_i != 0;
    let g = 1.0 / ((n + 1) as f64);
    if 2.0 * (k_g as f64) * g > 2.0 {
        return;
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
    if has_cap != 0 {
        r2_sq = r2_sq.min(r_t3w_sq_cap_f / h_off_s);
    }
    if r2_sq <= 0.0 {
        return;
    }
    let om2 = (1.0 - lam_f) * (1.0 - lam_f);
    let lam2 = lam_f * lam_f;

    // Superset H >= G_*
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
            let tl = if lam_f == 0.0 {
                0.0
            } else {
                lam2 * w_a / cl_f
            };
            let h_a = rhof + tl;
            let mut r2_dir = 0.0;
            if 2.0 * (k_h as f64) * g <= rhof {
                let rhs_d = (rhof - 2.0 * (k_h as f64) * g).powi(2);
                let w_ht = (0.5 * (k_h as f64)).min((ch_f + 0.5 * (k_a as f64)).min(w_hi_f));
                let h_ht = (rhof - 1.0) + om2 * (1.0 - cl_f.max(0.5) / w_hi_f).max(0.0) + tl;
                let qt = q_tang_ub_f(tangs, true, k_h, w_ht);
                r2_dir = if qt > 0.0 && h_ht > 0.0 {
                    rhs_d / (4.0 * qt * h_ht)
                } else {
                    1e9
                };
                if !case_a {
                    let w_hf =
                        (0.5 * (k_h as f64)).min((ch_f + 0.5 * (k_a as f64)).min(w_hi_f - 0.5));
                    let h_hf = (rhof - 1.0) + om2 * (1.0 - cl_f / w_hi_f).max(0.0) + tl;
                    let qf = q_tang_ub_f(tangs, false, k_h, w_hf);
                    if qf > 0.0 && h_hf > 0.0 {
                        r2_dir = r2_dir.min(rhs_d / (4.0 * qf * h_hf));
                    }
                }
            }
            let mut r2_spl = 0.0;
            if 2.0 * (k_a as f64) * g <= rhof - 2.0 {
                let rhs_s = (rhof - 2.0 - 2.0 * (k_a as f64) * g).powi(2);
                let q1 = q_tang_ub_f(tangs, !case_a, k_a, w_a);
                let q2 = q_tang_ub_f(tangs, false, k_a, w_a);
                let qm = q1.max(q2);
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
                    return;
                }
            }
        }
    }

    // Non-superset H
    for off in 0..(j - s - 1) {
        let rho = off + 2;
        let rhof = rho as f64;
        let max_disj = max_non_sup_card_submod(n, j, s, k_g, rho);
        let max_sd = max_non_sup_sdiff_card_submod(n, j, s, k_g, rho);
        for k_d in 1..=max_disj {
            if 2.0 * (k_d as f64) * g > rhof {
                return;
            }
            let w_d = (0.5 * (k_d as f64)).min(w_off_hi);
            let h_d = if lam_f == 0.0 {
                rhof
            } else {
                rhof + lam2 * w_d / cl_f
            };
            let rhs = (rhof - 2.0 * (k_d as f64) * g).powi(2);
            let qm = q_tang_ub_f(tangs, !case_a, k_d, w_d).max(q_tang_ub_f(tangs, false, k_d, w_d));
            if qm > 0.0 && h_d > 0.0 {
                let lim = rhs / (4.0 * qm * h_d);
                if lim < r2_sq {
                    r2_sq = lim;
                }
            }
        }
        for k_a in 1..=max_sd {
            if 2.0 * (k_a as f64) * g > rhof - 1.0 {
                return;
            }
            let w_a = (0.5 * (k_a as f64)).min(w_off_hi);
            let h_a = if lam_f == 0.0 {
                rhof
            } else {
                rhof + lam2 * w_a / cl_f
            };
            let rhs = (rhof - 1.0 - 2.0 * (k_a as f64) * g).powi(2);
            let qm = q_tang_ub_f(tangs, !case_a, k_a, w_a).max(q_tang_ub_f(tangs, false, k_a, w_a));
            if qm > 0.0 && h_a > 0.0 {
                let lim = rhs / (4.0 * qm * h_a);
                if lim < r2_sq {
                    r2_sq = lim;
                }
            }
        }
        if r2_sq <= 0.0 {
            return;
        }
    }

    // r1 limit on G_*
    let w_g_hi = if case_a {
        ch_f.min((0.5 * (k_g as f64)).min(w_hi_f))
    } else {
        ch_f.min((0.5 * (k_g as f64)).min(w_hi_f - 0.5))
    };
    let h_g_up = 1.0 + om2 * (1.0 - cl_f / w_hi_f);
    if h_g_up <= 0.0 {
        return;
    }
    let rhs_g = (2.0 - 2.0 * (k_g as f64) * g).powi(2);
    let qg = q_tang_ub_f(tangs, case_a, k_g, w_g_hi);
    let lim_g = if qg > 0.0 {
        rhs_g / (4.0 * qg * h_g_up)
    } else {
        1e9
    };
    let r1_sq = r2_sq.min(((1.0 - 2.0 * g).powi(2)) / 8.0).min(lim_g);
    if r1_sq <= 0.0 {
        return;
    }
    *out_r1 = r1_sq.sqrt();
    *out_r2 = r2_sq.sqrt();
}

static HKZ3_CONSTS: OnceLock<(Vec<Q>, Vec<Q>)> = OnceLock::new();

fn get_hkz3_consts() -> &'static (Vec<Q>, Vec<Q>) {
    HKZ3_CONSTS.get_or_init(|| {
        let mut tail = vec![q_zero(); 26];
        let mut adj = vec![q_zero(); 26];
        tail[1] = q_one();
        tail[2] = q_new(7, 4).unwrap();
        tail[3] = q_new(29, 12).unwrap();
        let q34 = q_new(3, 4).unwrap();
        for l in 4..26 {
            tail[l] = q_add(q_one(), q_mul(q34, tail[l - 1]).unwrap()).unwrap();
        }
        adj[2] = q_one();
        adj[3] = q_new(4, 3).unwrap();
        let q37 = q_new(3, 7).unwrap();
        for l in 4..26 {
            adj[l] = q_add(
                q_one(),
                q_mul(q37, q_sub(tail[l - 1], q_one()).unwrap()).unwrap(),
            )
            .unwrap();
        }
        (tail, adj)
    })
}

fn lift_aniso1_ge_inner(j: i32, c1: Q, a2: Q, prev_fs: &[Q], ft: Q) -> Option<bool> {
    if j <= 0 {
        return q_le(ft, c1);
    }
    let ju = j as usize;
    let (tail, _) = get_hkz3_consts();
    if ju >= tail.len() {
        return None;
    }
    let om = q_sub(q_one(), a2)?;
    for a in 0..ju {
        let ct = tail[ju - a];
        let om_ct = q_div(om, ct)?;
        let den = q_add(a2, om_ct)?;
        let num = if a == 0 {
            c1
        } else {
            let p_prev = if a - 1 < prev_fs.len() {
                prev_fs[a - 1]
            } else {
                q_zero()
            };
            q_add(c1, q_mul(om_ct, p_prev)?)?
        };
        let v = q_div(num, den)?;
        if q_lt(v, ft)? {
            return Some(false);
        }
    }
    Some(true)
}

fn lift_aniso2_ge_inner(j: i32, c2: Q, a2: Q, prev_fs: &[Q], ft: Q) -> Option<bool> {
    if j < 2 {
        return q_le(ft, q_zero());
    }
    let ju = j as usize;
    let (tail, adj) = get_hkz3_consts();
    if ju >= tail.len() {
        return None;
    }
    let om = q_sub(q_one(), a2)?;
    for a in 0..ju {
        let fa = if a == 0 {
            q_zero()
        } else if a - 1 < prev_fs.len() {
            prev_fs[a - 1]
        } else {
            q_zero()
        };
        for b in (a + 1)..ju {
            let v = if b == a + 1 {
                let ca = adj[ju - a];
                let om_ca = q_div(om, ca)?;
                let num = q_add(c2, q_mul(om_ca, fa)?)?;
                let den = q_add(a2, om_ca)?;
                q_div(num, den)?
            } else {
                let fb = if b - 1 < prev_fs.len() {
                    prev_fs[b - 1]
                } else {
                    q_zero()
                };
                let ca = tail[b - a];
                let cb = tail[ju - b];
                if q_le(cb, ca)? {
                    let inv_ca = q_div(q_one(), ca)?;
                    let inv_cb = q_div(q_one(), cb)?;
                    let diff_inv = q_sub(inv_cb, inv_ca)?;
                    let term = q_add(q_mul(fa, inv_ca)?, q_mul(fb, diff_inv)?)?;
                    let num = q_add(c2, q_mul(om, term)?)?;
                    let den = q_add(a2, q_mul(om, inv_cb)?)?;
                    q_div(num, den)?
                } else {
                    let om_ca = q_div(om, ca)?;
                    let num = q_add(c2, q_mul(om_ca, fa)?)?;
                    let den = q_add(a2, om_ca)?;
                    q_div(num, den)?
                }
            };
            if q_lt(v, ft)? {
                return Some(false);
            }
        }
    }
    Some(true)
}

#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn n2_lift_aniso1_ge(
    j: i32,
    c1n: i64,
    c1d: i64,
    a2n: i64,
    a2d: i64,
    pf_len: usize,
    pfn: *const i64,
    pfd: *const i64,
    ftn: i64,
    ftd: i64,
) -> i32 {
    if pf_len > 0 && (pfn.is_null() || pfd.is_null()) {
        return -1;
    }
    let res = (|| {
        let c1 = q_new(c1n as i128, c1d as i128)?;
        let a2 = q_new(a2n as i128, a2d as i128)?;
        let ft = q_new(ftn as i128, ftd as i128)?;
        let mut pfs = Vec::with_capacity(pf_len);
        for i in 0..pf_len {
            pfs.push(q_new(*pfn.add(i) as i128, *pfd.add(i) as i128)?);
        }
        lift_aniso1_ge_inner(j, c1, a2, &pfs, ft)
    })();
    match res {
        Some(true) => 1,
        Some(false) => 0,
        None => -1,
    }
}

#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn n2_lift_aniso2_ge(
    j: i32,
    c2n: i64,
    c2d: i64,
    a2n: i64,
    a2d: i64,
    pf_len: usize,
    pfn: *const i64,
    pfd: *const i64,
    ftn: i64,
    ftd: i64,
) -> i32 {
    if pf_len > 0 && (pfn.is_null() || pfd.is_null()) {
        return -1;
    }
    let res = (|| {
        let c2 = q_new(c2n as i128, c2d as i128)?;
        let a2 = q_new(a2n as i128, a2d as i128)?;
        let ft = q_new(ftn as i128, ftd as i128)?;
        let mut pfs = Vec::with_capacity(pf_len);
        for i in 0..pf_len {
            pfs.push(q_new(*pfn.add(i) as i128, *pfd.add(i) as i128)?);
        }
        lift_aniso2_ge_inner(j, c2, a2, &pfs, ft)
    })();
    match res {
        Some(true) => 1,
        Some(false) => 0,
        None => -1,
    }
}

fn q_pow(mut base: Q, mut exp: u32) -> Option<Q> {
    let mut acc = q_one();
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = q_mul(acc, base)?;
        }
        exp >>= 1;
        if exp > 0 {
            base = q_mul(base, base)?;
        }
    }
    Some(acc)
}

fn taylor_exp_lo_step_q(y: Q) -> Option<Q> {
    let y2 = q_mul(y, y)?;
    let y3 = q_mul(y2, y)?;
    let y4 = q_mul(y2, y2)?;
    let s1 = q_add(q_one(), y)?;
    let s2 = q_add(s1, q_div(y2, q_int(2))?)?;
    let s3 = q_add(s2, q_div(y3, q_int(6))?)?;
    q_add(s3, q_div(y4, q_int(24))?)
}

fn taylor_exp_neg_lo_step_q(y: Q) -> Option<Q> {
    let y2 = q_mul(y, y)?;
    let y3 = q_mul(y2, y)?;
    let y4 = q_mul(y2, y2)?;
    let y5 = q_mul(y4, y)?;
    let s1 = q_sub(q_one(), y)?;
    let s2 = q_add(s1, q_div(y2, q_int(2))?)?;
    let s3 = q_sub(s2, q_div(y3, q_int(6))?)?;
    let s4 = q_add(s3, q_div(y4, q_int(24))?)?;
    q_sub(s4, q_div(y5, q_int(120))?)
}

#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn n2_check_exp_div_pow(
    k_exp: i32,
    m: i32,
    xn: i64,
    xd: i64,
    wn: i64,
    wd: i64,
    cn: i64,
    cd: i64,
) -> i32 {
    if k_exp <= 0 || m < 0 {
        return 0;
    }
    let res = (|| {
        let x = q_new(xn as i128, xd as i128)?;
        let w = q_new(wn as i128, wd as i128)?;
        let cap = q_new(cn as i128, cd as i128)?;
        if w.n <= 0 || cap.n <= 0 {
            return Some(false);
        }
        let wm = q_pow(w, m as u32)?;
        let ke = k_exp as u32;
        if x.n <= 0 {
            let neg_x = Q {
                n: x.n.checked_neg()?,
                d: x.d,
            };
            let step = taylor_exp_lo_step_q(q_div(neg_x, q_int(k_exp as i128))?)?;
            let rhs = q_mul(q_mul(cap, wm)?, q_pow(step, ke)?)?;
            q_le(q_one(), rhs)
        } else {
            let step = taylor_exp_neg_lo_step_q(q_div(x, q_int(k_exp as i128))?)?;
            if step.n <= 0 {
                return Some(false);
            }
            let rhs = q_mul(q_mul(cap, wm)?, q_pow(step, ke)?)?;
            q_le(q_one(), rhs)
        }
    })();
    match res {
        Some(true) => 1,
        Some(false) => 0,
        None => -1,
    }
}

#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn n2_tail_le_screen_f(
    n: i32,
    k: i32,
    r: i32,
    t_size: i32,
    is_sharp_i: i32,
    w_lo_f: f64,
    w_hi_f: f64,
    rho_f: f64,
    w_cut_f: f64,
    target_log: f64,
    nt: usize,
    mu_t_p: *const f64,
    lmin_t_p: *const f64,
    lmout_t_p: *const f64,
    nc: usize,
    mu_c_p: *const f64,
    lmin_c_p: *const f64,
    lmout_c_p: *const f64,
    ne: usize,
    mu_e_p: *const f64,
    lmin_e_p: *const f64,
    lmout_e_p: *const f64,
    out_indices: *mut i32,
    max_out: usize,
) -> usize {
    let is_sharp = is_sharp_i != 0;
    let n_a_lo = 0.max(k + t_size - n);
    let n_a_hi = k.min(t_size);
    let lw_lo = w_lo_f.ln();
    let lw_hi = w_hi_f.ln();
    let nf = n as f64;
    let n_log2 = nf * 2.0_f64.ln();
    let thresh = target_log + 0.05;
    let mut count = 0usize;

    for it in 0..nt {
        let mu_t = *mu_t_p.add(it);
        let lmin_t = *lmin_t_p.add(it);
        let lmout_t = *lmout_t_p.add(it);
        for ic in 0..nc {
            let mu_c = *mu_c_p.add(ic);
            let lmin_c = *lmin_c_p.add(ic);
            let lmout_c = *lmout_c_p.add(ic);
            let mt_le_mc = mu_t <= mu_c;
            for ie in 0..ne {
                let mu_e = *mu_e_p.add(ie);
                let lmin_e = *lmin_e_p.add(ie);
                let lmout_e = *lmout_e_p.add(ie);
                let alpha_w = mu_c * rho_f + mu_e;
                let beta_c = (if is_sharp { 0.5 * mu_e } else { 0.0 }) - mu_t * w_cut_f;
                let end_log = (alpha_w * w_lo_f - beta_c - nf * lw_lo)
                    .max(alpha_w * w_hi_f - beta_c - nf * lw_hi);
                let mut worst_f = -1e300_f64;
                let mut rejected = false;
                'na_loop: for n_a in n_a_lo..=n_a_hi {
                    let n1 = if mt_le_mc { k } else { k - n_a };
                    let n2 = if mt_le_mc { t_size - n_a } else { t_size };
                    let n3 = n - n1 - n2;
                    let r1_max = r.min(n1);
                    for r1 in 0..=r1_max {
                        let r2_max = (r - r1).min(n2);
                        for r2 in 0..=r2_max {
                            let r3 = r - r1 - r2;
                            if n3 < r3 {
                                continue;
                            }
                            let p12 = end_log
                                + (r1 as f64) * lmin_c
                                + ((n1 - r1) as f64) * lmout_c
                                + (r2 as f64) * lmin_t
                                + ((n2 - r2) as f64) * lmout_t;
                            let vf = if is_sharp {
                                let bi = if r3 >= 1 {
                                    p12 + ((r3 - 1) as f64) * lmin_e + ((n3 - r3) as f64) * lmout_e
                                } else {
                                    -1e300
                                };
                                let bo = if r3 + 1 <= n3 {
                                    -n_log2
                                        + p12
                                        + (r3 as f64) * lmin_e
                                        + ((n3 - 1 - r3) as f64) * lmout_e
                                } else {
                                    -1e300
                                };
                                bi.max(bo)
                            } else {
                                p12 + (r3 as f64) * lmin_e + ((n3 - r3) as f64) * lmout_e
                            };
                            if vf > worst_f {
                                worst_f = vf;
                                if worst_f >= thresh {
                                    rejected = true;
                                    break 'na_loop;
                                }
                            }
                        }
                    }
                }
                if !rejected && worst_f < thresh && count < max_out {
                    *out_indices.add(count) = (it * (nc * ne) + ic * ne + ie) as i32;
                    count += 1;
                }
            }
        }
    }
    count
}

#[inline]
fn eval_m_in_out_f(n: i32, mu_f: f64) -> (f64, f64) {
    let nf = n as f64;
    if mu_f <= 0.0 {
        return (0.0, -nf * 2.0_f64.ln());
    }
    let t_est = (1.0 / mu_f).powf(0.125).clamp(1e-12, 1.0);
    let t_in = if mu_f * 15.0 / 4.0 <= 8.0 {
        1.0
    } else {
        let mut lo_i = (t_est * 0.5).max(1e-12);
        let mut hi_i = (t_est * 2.0).min(1.0);
        for _ in 0..18 {
            let mid = 0.5 * (lo_i + hi_i);
            let m2 = mid * mid;
            let m4 = m2 * m2;
            let m8 = m4 * m4;
            let op = 1.0 + mid;
            if mu_f * m8 * (8.0 + 7.0 * mid) / (op * op) <= 8.0 {
                lo_i = mid;
            } else {
                hi_i = mid;
            }
        }
        0.5 * (lo_i + hi_i)
    };
    let ti2 = t_in * t_in;
    let ti4 = ti2 * ti2;
    let lm_in = 8.0 * t_in.ln() - mu_f * (ti4 * ti4) / (1.0 + t_in);

    let nm8 = (n - 8) as f64;
    let t_out = if nm8 + mu_f * 7.5 <= 8.0 {
        1.0
    } else {
        let mut lo_o = 1e-12_f64;
        let mut hi_o = t_in.min(1.0);
        for _ in 0..22 {
            let mid = 0.5 * (lo_o + hi_o);
            let m2 = mid * mid;
            let m4 = m2 * m2;
            let m8 = m4 * m4;
            if nm8 * mid + mu_f * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 {
                lo_o = mid;
            } else {
                hi_o = mid;
            }
        }
        0.5 * (lo_o + hi_o)
    };
    let to2 = t_out * t_out;
    let to4 = to2 * to2;
    let lm_out =
        8.0 * t_out.ln() - nf * (1.0 + t_out).ln() - mu_f * (to4 * to4) / (1.0 + t_out);
    (lm_in, lm_out)
}

#[no_mangle]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn n2_split_choose_mu_f(
    n: i32,
    k: i32,
    r_c: i32,
    r_e: i32,
    is_sharp_i: i32,
    w_lo_f: f64,
    w_hi_f: f64,
    rho_f: f64,
    has_budget: i32,
    budget_log: f64,
    out_mc: *mut f64,
    out_me: *mut f64,
) {
    let is_sharp = is_sharp_i != 0;
    let e = n - k;
    let lw_lo = w_lo_f.ln();
    let lw_hi = w_hi_f.ln();
    let beta_f = if is_sharp { 0.5 } else { 0.0 };
    let n_log2 = (n as f64) * 2.0_f64.ln();
    let kf = k as f64;
    let ef = e as f64;
    let rcf = r_c as f64;
    let kmrc = (k - r_c) as f64;
    let ref_ = r_e as f64;
    let emre = (e - r_e) as f64;

    let eval_c = |mu_f: f64| -> f64 {
        let (lmi, lmo) = eval_m_in_out_f(n, mu_f);
        let end_c = (mu_f * rho_f * w_lo_f - kf * lw_lo).max(mu_f * rho_f * w_hi_f - kf * lw_hi);
        end_c + rcf * lmi + kmrc * lmo
    };

    let eval_e = |mu_f: f64| -> f64 {
        let (lmi, lmo) = eval_m_in_out_f(n, mu_f);
        let end_e = (mu_f * (w_lo_f - beta_f) - ef * lw_lo)
            .max(mu_f * (w_hi_f - beta_f) - ef * lw_hi);
        if is_sharp {
            let mut best = -1e300_f64;
            if r_e >= 1 {
                best = best.max(end_e + ((r_e - 1) as f64) * lmi + emre * lmo);
            }
            if r_e <= e - 1 {
                best = best.max(-n_log2 + end_e + ref_ * lmi + ((e - 1 - r_e) as f64) * lmo);
            }
            best
        } else {
            end_e + ref_ * lmi + emre * lmo
        }
    };

    let mu_opt_c = kf / (rho_f * 0.5 * (w_lo_f + w_hi_f)).max(1e-36);
    let m_facs = [0.04, 0.10, 0.22, 0.45, 0.70, 0.90, 1.0, 1.25, 1.6, 2.2, 3.2];
    let mut c_cands = [0.0_f64; 12];
    let mut nc = 1usize;
    c_cands[0] = 0.0;
    for &mf in &m_facs {
        let v = mu_opt_c * mf;
        if v <= 1e36 {
            c_cands[nc] = v;
            nc += 1;
        }
    }
    let e_cands = [
        0.0, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 256.0,
    ];

    let mut chosen_mc: Option<f64> = None;
    let mut chosen_me: Option<f64> = None;

    if has_budget != 0 {
        let vc0 = eval_c(0.0);
        let ve0 = eval_e(0.0);
        if vc0 + ve0 <= budget_log {
            chosen_mc = Some(0.0);
            chosen_me = Some(0.0);
        } else {
            for &mc in &c_cands[..nc] {
                if eval_c(mc) + ve0 <= budget_log {
                    chosen_mc = Some(mc);
                    chosen_me = Some(0.0);
                    break;
                }
            }
            if chosen_mc.is_none() {
                let mut best_mc_tmp = c_cands[0];
                let mut vc_best = eval_c(best_mc_tmp);
                for &mc in &c_cands[1..nc] {
                    let v = eval_c(mc);
                    if v < vc_best {
                        vc_best = v;
                        best_mc_tmp = mc;
                    }
                }
                for &me in &e_cands {
                    let ve = eval_e(me);
                    if vc_best + ve <= budget_log {
                        chosen_me = Some(me);
                        for &mc in &c_cands[..nc] {
                            if eval_c(mc) + ve <= budget_log {
                                chosen_mc = Some(mc);
                                break;
                            }
                        }
                        if chosen_mc.is_none() {
                            chosen_mc = Some(best_mc_tmp);
                        }
                        break;
                    }
                }
            }
        }
    }

    let (mc_fin, me_fin) = match (chosen_mc, chosen_me) {
        (Some(mc), Some(me)) => (mc, me),
        _ => {
            let mut best_mc = c_cands[0];
            let mut vc_b = eval_c(best_mc);
            for &mc in &c_cands[1..nc] {
                let v = eval_c(mc);
                if v < vc_b {
                    vc_b = v;
                    best_mc = mc;
                }
            }
            let mut best_me = e_cands[0];
            let mut ve_b = eval_e(best_me);
            for &me in &e_cands[1..] {
                let v = eval_e(me);
                if v < ve_b {
                    ve_b = v;
                    best_me = me;
                }
            }
            if best_me > 0.0 {
                let base_me = best_me;
                for &fac in &[0.65, 0.8, 1.0, 1.25, 1.55] {
                    let cand = base_me * fac;
                    let v = eval_e(cand);
                    if v < ve_b {
                        ve_b = v;
                        best_me = cand;
                    }
                }
            }
            (best_mc, best_me)
        }
    };
    *out_mc = mc_fin;
    *out_me = me_fin;
}
