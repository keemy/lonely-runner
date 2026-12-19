//! Exact `H_W` calculus & TailCut2 synthesizers, `.ign` and `.anisoFull` R++ synthesizers,
//! and Voronoi2D / HKZ-3 pooling (`build_stage_row`).

use crate::bigint::{BigRat, BigUint};
use crate::qmath::{
    build_rat_log_cert_for_ratio, check_coloop_lambda_tang_cell_skip,
    check_coloop_lambda_tang_cell_skip3, check_exp_div_pow,
    check_lift_coupled_d1_hkz3, check_lift_coupled_d1_hkz3_n3, check_lift_j2_hkz3_coupled,
    check_lift_j3_d2_coupled,
    check_rat_log_cert, check_rpp_n2_cell, check_rpp_n2_cell_sharp,
    check_rpp_n3_rank3_cell_sharp, check_rpp_n3_sjm3_aniso3_skip, check_rpp_s0_tang_skip,
    check_rpp_s0_tang_skip3,
    check_tang_edge, compute_sharp_m1_drop_q, est_r2_r1_f, est_r2_r1_rank3_opt_f_with_hkz3,
    est_r2_r1_sharp_opt_f, est_r2_r1_sharp_opt_f_with_hkz3,
    get_tangents, h_out_quartic_q, hi_quartic_q, hkz3_tail_const_n3_big,
    jensen_alpha_quartic_q, jensen_beta_quartic_q,
    lift_aniso1_f, lift_aniso1_ge, lift_aniso1_n3_ge, lift_aniso2_f, lift_aniso2_ge,
    lift_aniso2_n3_ge, lift_aniso3_f, lift_aniso3_ge, lift_aniso3_n3_f, lift_aniso3_n3_ge,
    psi_quartic_q, quad_max_on_f, rpp_w_quartic_tq, speed_weight_quartic_tq,
    synth_exp_div_pow_fast, taylor_exp_lo_big, taylor_exp_neg_lo_step_big,
};
use crate::types::{
    CalcCertKind, CalcEntry, CalcNegCert, CalcPosCert, CellRowHkz3, ColoopRow, ColoopWfCell,
    CoupledD1CellQ, CoupledJ2CellQ, CoupledJ3D2CellQ, FxHashMap, LagrangeCert, PoolMode,
    QuarticHWCert, QuarticHWCertIgnition, QuarticHWEntryIgnition, QuarticRppEntryIgnition,
    QuarticRppN2Entry, QuarticRppN3DeepEntry, QuarticRppN3DeepHkz3Entry, QuarticRppN3DeepW3Entry,
    QuarticRppN3Entry, QuarticStageRow, RatLogCert,
    RppN2CellQ, RppN2Rank2Entry, RppN2WfCell, RppN2WfPair, RppN3DeepColoopRow, RppN3DeepSjm2Row,
    RppN3DeepSjm3Row, RppN3Rank2CellDeep, RppN3Rank2EntryDeep, RppN3Rank3CellDeep,
    RppN3Rank3EntryDeep, RppN3Sjm3WfCell, RppN3WfCell, RppN3WfPair,
};
use std::collections::HashMap;

pub const HKZ3_SCALE: u64 = 100_000_000;

pub const VOR2D_CERT16: [u128; 17] = [
    0,
    1,
    4,
    27,
    256,
    3_125,
    46_656,
    823_543,
    16_777_216,
    1_852_559_191,
    84_149_659_974,
    4_746_203_859_144,
    332_274_225_323_762,
    28_875_843_235_296_767,
    3_117_595_285_750_683_081,
    418_587_598_521_110_169_008,
    69_978_243_607_628_398_543_942,
];

/// Wave N3 upgraded `vor2dCert16N3` (`Hkz3VoronoiN3.lean`), 2.92x..11.82x tighter for `L = 9..16`.
pub const VOR2D_CERT16_N3: [u128; 17] = [
    0,
    1,
    4,
    27,
    256,
    3_125,
    46_656,
    823_543,
    16_777_216,
    635_000_000,
    24_000_000_000,
    1_120_000_000_000,
    64_500_000_000_000,
    4_580_000_000_000_000,
    402_000_000_000_000_000,
    43_800_000_000_000_000_000,
    5_920_000_000_000_000_000_000,
];

pub const HKZ3_CERT_NUM16: [u128; 16] = [
    1,
    49,
    35_823,
    738_717,
    1_028_879,
    749_338_867,
    1_737_500,
    50_767_708,
    1_852_559_191,
    84_149_659_974,
    4_746_203_859_144,
    332_274_225_323_762,
    28_875_843_235_296_767,
    3_117_595_285_750_683_081,
    418_587_598_521_110_169_008,
    69_978_243_607_628_398_543_942,
];

pub const HKZ3_CERT_DEN16: [u64; 16] = [1, 12, 1250, 2500, 250, 10000, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1];

pub const CALC_NEG_BASES: &[(u64, u64)] = &[
    (21, 20), (11, 10), (23, 20), (6, 5), (5, 4), (13, 10), (27, 20), (7, 5),
    (3, 2), (8, 5), (7, 4), (19, 10), (21, 10), (23, 10), (5, 2), (11, 4),
    (3, 1), (7, 2), (4, 1), (5, 1), (6, 1), (8, 1), (11, 1),
];

pub const CALC_POS_BASES: &[(u64, u64)] = &[
    (1, 1), (21, 20), (11, 10), (6, 5), (7, 5), (8, 5), (2, 1), (3, 1), (5, 1), (10, 1), (25, 1),
];

pub fn eta_for_mode(mode: PoolMode, j: usize) -> BigRat {
    match mode {
        PoolMode::Vor2D => BigRat::from_i128(16, 27).pow((j / 2) as u32),
        PoolMode::Hkz3 => BigRat::one(),
    }
}

pub fn stage0_fj_q(n: usize, j: usize) -> BigRat {
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let d = BigRat::from_i128(1, (n + 1 - j) as i128);
    let diff = d.sub(&g);
    BigRat::from_i128(80, 27).mul(&diff.sq())
}

// ============================================================================
// 1. Calculus & TailCut2 `H_W` Synthesizers
// ============================================================================

fn bracket_log_rat(num: u64, den: u64) -> (BigRat, BigRat, u32) {
    if num == den {
        return (BigRat::zero(), BigRat::zero(), 1);
    }
    let val = (num as f64 / den as f64).ln();
    let k_steps: u32 = if val <= 1.2 {
        8
    } else if val <= 2.5 {
        16
    } else {
        32
    };
    let b_rat = BigRat::from_i128(num as i128, den as i128);
    let scale: i128 = 100_000;
    let mut lo_n = ((val * (scale as f64)).floor() as i128 - 1).max(0);
    let mut hi_n = (val * (scale as f64)).ceil() as i128 + 1;
    let one = BigRat::one();
    while lo_n > 0 {
        let lo = BigRat::from_i128(lo_n, scale);
        let step = taylor_exp_neg_lo_step_big(&lo.div(&BigRat::from_int(k_steps as i128)));
        if step.is_pos() && one <= b_rat.mul(&step.pow(k_steps)) {
            break;
        }
        lo_n -= 1;
    }
    loop {
        let hi = BigRat::from_i128(hi_n, scale);
        if b_rat <= taylor_exp_lo_big(k_steps, &hi) {
            break;
        }
        hi_n += 1;
    }
    (BigRat::from_i128(lo_n, scale), BigRat::from_i128(hi_n, scale), k_steps)
}

fn synthesize_quartic_calc_neg(n: usize, d_num: u64, d_den: u64) -> CalcEntry {
    let (mu_lo, mu_hi, k_mu) = bracket_log_rat(d_num, d_den);
    let mu_lo_f = mu_lo.to_f64();
    let mu_hi_f = mu_hi.to_f64();
    let t_den: i128 = 50_000;
    let c_den: i128 = 100_000;
    let nf = n as f64;
    let n_rat = BigRat::from_int(n as i128);
    let eight = BigRat::from_int(8);
    let one = BigRat::one();
    let step_t = BigRat::from_i128(1, t_den);

    let hb_f = |t: f64, mu: f64| -> f64 {
        nf * t / (1.0 + t) + nf * mu * t.powi(8) * (8.0 + 7.0 * t) / ((1.0 + t) * (1.0 + t))
    };
    let hi_f = |t: f64, mu: f64| -> f64 {
        nf * mu * t.powi(8) * (8.0 + 7.0 * t) / ((1.0 + t) * (1.0 + t))
    };
    let hb_q = |t: &BigRat, mu: &BigRat| -> BigRat {
        n_rat.mul(t).div(&one.add(t)).add(&n_rat.mul(mu).mul(&hi_quartic_q(t)))
    };

    let (tb_l, tb_r) = if hb_f(1.0, mu_hi_f) <= 8.0 {
        (one.clone(), one.clone())
    } else {
        let (mut lo, mut hi) = (1e-6_f64, 1.0_f64);
        for _ in 0..55 {
            let mid = 0.5 * (lo + hi);
            if hb_f(mid, mu_hi_f) <= 8.0 { lo = mid; } else { hi = mid; }
        }
        let mut tl = BigRat::from_f64_floor(lo, t_den).max(step_t.clone());
        while hb_q(&tl, &mu_hi) > eight {
            tl = tl.sub(&step_t).max(step_t.clone());
        }
        let tr = if hb_f(1.0, mu_lo_f) < 8.0 {
            one.clone()
        } else {
            let (mut lo2, mut hi2) = (tl.to_f64(), 1.0_f64);
            for _ in 0..55 {
                let mid = 0.5 * (lo2 + hi2);
                if hb_f(mid, mu_lo_f) < 8.0 { lo2 = mid; } else { hi2 = mid; }
            }
            let mut tr = BigRat::from_f64_ceil(hi2, t_den).min(one.clone());
            while tr < one && hb_q(&tr, &mu_lo) < eight {
                tr = tr.add(&step_t).min(one.clone());
            }
            tr
        };
        (tl, tr)
    };

    let (ti_l, ti_r) = if hi_f(1.0, mu_hi_f) <= 8.0 {
        (one.clone(), one.clone())
    } else {
        let (mut lo, mut hi) = (1e-6_f64, 1.0_f64);
        for _ in 0..55 {
            let mid = 0.5 * (lo + hi);
            if hi_f(mid, mu_hi_f) <= 8.0 { lo = mid; } else { hi = mid; }
        }
        let mut tl = BigRat::from_f64_floor(lo, t_den).max(step_t.clone());
        while n_rat.mul(&mu_hi).mul(&hi_quartic_q(&tl)) > eight {
            tl = tl.sub(&step_t).max(step_t.clone());
        }
        let tr = if hi_f(1.0, mu_lo_f) < 8.0 {
            one.clone()
        } else {
            let (mut lo2, mut hi2) = (tl.to_f64(), 1.0_f64);
            for _ in 0..55 {
                let mid = 0.5 * (lo2 + hi2);
                if hi_f(mid, mu_lo_f) < 8.0 { lo2 = mid; } else { hi2 = mid; }
            }
            let mut tr = BigRat::from_f64_ceil(hi2, t_den).min(one.clone());
            while tr < one && n_rat.mul(&mu_lo).mul(&hi_quartic_q(&tr)) < eight {
                tr = tr.add(&step_t).min(one.clone());
            }
            tr
        };
        (tl, tr)
    };

    let arg_b = mu_lo.mul(&rpp_w_quartic_tq(&tb_l));
    let arg_i = mu_lo.mul(&rpp_w_quartic_tq(&ti_l));
    let k_b: u32 = if arg_b.to_f64() <= 0.5 { 4 } else { 8 };
    let k_i: u32 = if arg_i.to_f64() <= 0.5 { 4 } else { 8 };
    let exp_b = taylor_exp_lo_big(k_b, &arg_b);
    let exp_i = taylor_exp_lo_big(k_i, &arg_i);

    let cb_exact = speed_weight_quartic_tq(&tb_l).to_f64() * exp_b.to_f64() / tb_r.to_f64().powf(8.0 / nf);
    let ci_exact = exp_i.to_f64() / ti_r.to_f64().powf(8.0 / nf);
    let step_c = BigRat::from_i128(1, c_den);
    let sw_b_n = speed_weight_quartic_tq(&tb_l).pow(n as u32).mul(&exp_b.pow(n as u32));
    let tb_r8 = tb_r.pow(8);
    let mut cb_q = BigRat::from_f64_floor(cb_exact, c_den);
    while cb_q.pow(n as u32).mul(&tb_r8) > sw_b_n {
        cb_q = cb_q.sub(&step_c);
    }
    let exp_i_n = exp_i.pow(n as u32);
    let ti_r8 = ti_r.pow(8);
    let mut ci_q = BigRat::from_f64_floor(ci_exact, c_den);
    while ci_q.pow(n as u32).mul(&ti_r8) > exp_i_n {
        ci_q = ci_q.sub(&step_c);
    }

    CalcEntry {
        is_pos: false,
        b_num: d_num,
        b_den: d_den,
        cb_num: cb_q.num.to_u64().unwrap(),
        cb_den: cb_q.den.to_u64().unwrap(),
        ci_num: ci_q.num.to_u64().unwrap(),
        ci_den: ci_q.den.to_u64().unwrap(),
        cert: CalcCertKind::Neg(CalcNegCert {
            mu_lo,
            mu_hi,
            k_mu,
            tb_l,
            tb_r,
            k_b,
            ti_l,
            ti_r,
            k_i,
        }),
    }
}

fn synthesize_quartic_calc_pos(n: usize, c_num: u64, c_den: u64) -> CalcEntry {
    let (lam_lo, lam_hi, k_lam) = bracket_log_rat(c_num, c_den);
    let lam_lo_f = lam_lo.to_f64();
    let lam_hi_f = lam_hi.to_f64();
    let t_den: i128 = 50_000;
    let val_den: i128 = 100_000;
    let c_f = (c_num as f64) / (c_den as f64);
    let nf = n as f64;
    let n_rat = BigRat::from_int(n as i128);
    let eight = BigRat::from_int(8);
    let one = BigRat::one();
    let zero = BigRat::zero();
    let step_t = BigRat::from_i128(1, t_den);
    let step_v = BigRat::from_i128(1, val_den);

    let mut ci_q = BigRat::from_f64_floor(c_f.powf(-0.5), val_den);
    while ci_q.num.mul(&ci_q.num).mul_u64(c_num) > ci_q.den.mul(&ci_q.den).mul_u64(c_den) {
        ci_q = ci_q.sub(&step_v);
    }

    let psi_f = |t: f64| -> f64 { t.powi(7) * (64.0 + 111.0 * t + 49.0 * t * t) / (1.0 + t) };
    let phi_f = |t: f64, lam: f64| -> f64 {
        nf * t / (1.0 + t) - 8.0 - nf * lam * t.powi(8) * (8.0 + 7.0 * t) / ((1.0 + t) * (1.0 + t))
    };
    let phi_q = |t: &BigRat, lam: &BigRat| -> BigRat {
        n_rat.mul(t).div(&one.add(t)).sub(&eight).sub(&n_rat.mul(lam).mul(&hi_quartic_q(t)))
    };

    let t_peak = if lam_hi_f * psi_f(1.0) <= 1.0 {
        1.0
    } else {
        let (mut lo, mut hi) = (1e-6_f64, 1.0_f64);
        for _ in 0..55 {
            let mid = 0.5 * (lo + hi);
            if lam_hi_f * psi_f(mid) <= 1.0 { lo = mid; } else { hi = mid; }
        }
        lo
    };

    if phi_f(t_peak, lam_lo_f) < -1e-4 {
        let mut t_l = BigRat::from_f64_floor(t_peak, t_den).max(step_t.clone());
        while lam_hi.mul(&psi_quartic_q(&t_l)) > one {
            t_l = t_l.sub(&step_t).max(step_t.clone());
        }
        let t_r = if lam_lo_f * psi_f(1.0) < 1.0 {
            one.clone()
        } else {
            let (mut lo2, mut hi2) = (t_l.to_f64(), 1.0_f64);
            for _ in 0..55 {
                let mid = 0.5 * (lo2 + hi2);
                if lam_lo_f * psi_f(mid) < 1.0 { lo2 = mid; } else { hi2 = mid; }
            }
            let mut tr = BigRat::from_f64_ceil(hi2, t_den).min(one.clone());
            while tr < one && lam_lo.mul(&psi_quartic_q(&tr)) < one {
                tr = tr.add(&step_t).min(one.clone());
            }
            tr
        };
        let chk = n_rat
            .mul(&t_r)
            .div(&one.add(&t_r))
            .sub(&eight)
            .sub(&n_rat.mul(&lam_lo).mul(&hi_quartic_q(&t_l)));
        if chk <= zero {
            let mut cb_q = BigRat::from_f64_floor(2.0 * c_f.powf(-0.5), val_den);
            while cb_q.num.mul(&cb_q.num).mul_u64(c_num) > cb_q.den.mul(&cb_q.den).mul_u64(4 * c_den) {
                cb_q = cb_q.sub(&step_v);
            }
            return CalcEntry {
                is_pos: true,
                b_num: c_num,
                b_den: c_den,
                cb_num: cb_q.num.to_u64().unwrap(),
                cb_den: cb_q.den.to_u64().unwrap(),
                ci_num: ci_q.num.to_u64().unwrap(),
                ci_den: ci_q.den.to_u64().unwrap(),
                cert: CalcCertKind::Pos(CalcPosCert {
                    lam_lo,
                    lam_hi,
                    k_lam,
                    is_mono_dec: true,
                    t_l,
                    t_r,
                    k_b: 4,
                }),
            };
        }
    }

    let (mut lo, mut hi) = (1e-6_f64, t_peak);
    for _ in 0..55 {
        let mid = 0.5 * (lo + hi);
        if phi_f(mid, lam_lo_f) <= 0.0 { lo = mid; } else { hi = mid; }
    }
    let mut t_l = BigRat::from_f64_floor(lo, t_den).max(step_t.clone());
    while lam_hi.mul(&psi_quartic_q(&t_l)) > one || phi_q(&t_l, &lam_lo) > zero {
        t_l = t_l.sub(&step_t).max(step_t.clone());
    }
    let t_r = if phi_f(t_peak, lam_hi_f) <= 0.0 {
        one.clone()
    } else {
        let (mut lo2, mut hi2) = (t_l.to_f64(), t_peak);
        for _ in 0..55 {
            let mid = 0.5 * (lo2 + hi2);
            if phi_f(mid, lam_hi_f) < 0.0 { lo2 = mid; } else { hi2 = mid; }
        }
        let mut tr = BigRat::from_f64_ceil(hi2, t_den).min(one.clone());
        while tr < one && phi_q(&tr, &lam_hi) < zero {
            tr = tr.add(&step_t).min(one.clone());
        }
        tr
    };
    let arg_r = lam_hi.mul(&rpp_w_quartic_tq(&t_r));
    let mut k_b: u32 = if arg_r.to_f64() <= 0.5 { 4 } else { 16 };
    let mut step_b = taylor_exp_neg_lo_step_big(&arg_r.div(&BigRat::from_int(k_b as i128)));
    while !step_b.is_pos() {
        k_b *= 2;
        step_b = taylor_exp_neg_lo_step_big(&arg_r.div(&BigRat::from_int(k_b as i128)));
    }
    let step_b_pow = step_b.pow(k_b);
    let cb_box = speed_weight_quartic_tq(&t_l).to_f64() * step_b_pow.to_f64() / t_r.to_f64().powf(8.0 / nf);
    let cb_at1 = 2.0 * c_f.powf(-0.5);
    let rhs_box = speed_weight_quartic_tq(&t_l).pow(n as u32).mul(&step_b_pow.pow(n as u32));
    let tr8 = t_r.pow(8);
    let mut cb_q = BigRat::from_f64_floor(cb_box.min(cb_at1), val_den);
    while cb_q.num.mul(&cb_q.num).mul_u64(c_num) > cb_q.den.mul(&cb_q.den).mul_u64(4 * c_den)
        || cb_q.pow(n as u32).mul(&tr8) > rhs_box
    {
        cb_q = cb_q.sub(&step_v);
    }

    CalcEntry {
        is_pos: true,
        b_num: c_num,
        b_den: c_den,
        cb_num: cb_q.num.to_u64().unwrap(),
        cb_den: cb_q.den.to_u64().unwrap(),
        ci_num: ci_q.num.to_u64().unwrap(),
        ci_den: ci_q.den.to_u64().unwrap(),
        cert: CalcCertKind::Pos(CalcPosCert {
            lam_lo,
            lam_hi,
            k_lam,
            is_mono_dec: false,
            t_l,
            t_r,
            k_b,
        }),
    }
}

pub fn synthesize_calc_table_for_n(n: usize) -> Vec<CalcEntry> {
    let mut rows = Vec::with_capacity(CALC_NEG_BASES.len() + CALC_POS_BASES.len());
    for &(dn, dd) in CALC_NEG_BASES {
        rows.push(synthesize_quartic_calc_neg(n, dn, dd));
    }
    for &(cn, cd) in CALC_POS_BASES {
        rows.push(synthesize_quartic_calc_pos(n, cn, cd));
    }
    rows
}

fn check_rat_le_pow_nat(r_num: &BigUint, r_den: &BigUint, b_num: u64, b_den: u64, exp_q: &BigRat) -> bool {
    if r_num.is_zero() || r_den.is_zero() || !exp_q.is_nonneg() {
        return false;
    }
    let en = exp_q.num.to_u64().unwrap() as u32;
    let ed = exp_q.den.to_u64().unwrap() as u32;
    let lhs = r_num.pow(ed).mul(&BigUint::from_u64(b_den).pow(en));
    let rhs = BigUint::from_u64(b_num).pow(en).mul(&r_den.pow(ed));
    lhs <= rhs
}

fn check_rat_le_w_div_pow_nat(
    e_num: &BigUint,
    e_den: &BigUint,
    d_num: u64,
    d_den: u64,
    w_end: &BigRat,
    exp_q: &BigRat,
) -> bool {
    if e_num.is_zero() || e_den.is_zero() || !w_end.is_pos() || !exp_q.is_nonneg() {
        return false;
    }
    let en = exp_q.num.to_u64().unwrap() as u32;
    let ed = exp_q.den.to_u64().unwrap() as u32;
    let lhs = e_num.pow(ed).mul(&BigUint::from_u64(d_num).pow(en)).mul(&w_end.den.pow(ed));
    let rhs = w_end.num.pow(ed).mul(&e_den.pow(ed)).mul(&BigUint::from_u64(d_den).pow(en));
    lhs <= rhs
}

pub fn synthesize_lagrange_min_cert(mu: &BigRat) -> LagrangeCert {
    let mu_f = mu.to_f64();
    let eff_den: i128 = if mu_f <= 1e5 {
        2048
    } else if mu_f <= 1e8 {
        4096
    } else {
        let p = ((mu_f.max(1.0).log10() / 8.0).ceil() as u32 + 3).clamp(4, 13);
        10i128.pow(p)
    };
    let one = BigRat::one();
    let eight = BigRat::from_int(8);
    let step = BigRat::from_i128(1, eff_den);

    let (t_l, t_r) = if mu.is_zero() || mu_f * 3.75 <= 8.0 {
        (one.clone(), one.clone())
    } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..55 {
            let mid = 0.5 * (lo + hi);
            let m2 = mid * mid;
            let m4 = m2 * m2;
            let m8 = m4 * m4;
            let op = 1.0 + mid;
            if mu_f * m8 * (8.0 + 7.0 * mid) / (op * op) <= 8.0 {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let mut tl = BigRat::from_f64_floor(lo, eff_den).max(step.clone());
        while mu.mul(&hi_quartic_q(&tl)) > eight {
            tl = tl.sub(&step).max(step.clone());
        }
        let mut tr = BigRat::from_f64_ceil(hi, eff_den).min(one.clone());
        while tr < one && mu.mul(&hi_quartic_q(&tr)) < eight {
            tr = tr.add(&step).min(one.clone());
        }
        (tl, tr)
    };
    let arg = mu.mul(&rpp_w_quartic_tq(&t_l));
    let af = arg.to_f64();
    let k_exp: u32 = if arg.is_zero() {
        1
    } else if af <= 0.6 {
        4
    } else if af <= 1.5 {
        6
    } else if af <= 3.5 {
        10
    } else {
        14
    };
    let exact_b = t_r.pow(8).div(&taylor_exp_lo_big(k_exp, &arg));
    let bound = if exact_b == one {
        one
    } else {
        BigRat::simplest_in_interval(&exact_b, &exact_b.mul(&BigRat::from_i128(10005, 10000)))
    };
    LagrangeCert {
        mu: mu.clone(),
        t_l,
        t_r,
        k_exp,
        bound,
    }
}

pub fn synthesize_lagrange_mout_cert(n: usize, mu: &BigRat) -> LagrangeCert {
    let mu_f = mu.to_f64();
    let eff_den: i128 = if mu_f <= 1e5 {
        2048
    } else if mu_f <= 1e8 {
        4096
    } else {
        let p = ((mu_f.max(1.0).log10() / 8.0).ceil() as u32 + 3).clamp(4, 13);
        10i128.pow(p)
    };
    let one = BigRat::one();
    let eight = BigRat::from_int(8);
    let nm8_r = BigRat::from_int((n - 8) as i128);
    let nm8_f = (n - 8) as f64;
    let step = BigRat::from_i128(1, eff_den);

    let (t_l, t_r) = if nm8_f + mu_f * 7.5 <= 8.0 {
        (one.clone(), one.clone())
    } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..55 {
            let mid = 0.5 * (lo + hi);
            let m2 = mid * mid;
            let m4 = m2 * m2;
            let m8 = m4 * m4;
            if nm8_f * mid + mu_f * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let mut tl = BigRat::from_f64_floor(lo, eff_den).max(step.clone());
        while nm8_r.mul(&tl).add(&mu.mul(&h_out_quartic_q(&tl))) > eight {
            tl = tl.sub(&step).max(step.clone());
        }
        let mut tr = BigRat::from_f64_ceil(hi, eff_den).min(one.clone());
        while tr < one && nm8_r.mul(&tr).add(&mu.mul(&h_out_quartic_q(&tr))) < eight {
            tr = tr.add(&step).min(one.clone());
        }
        (tl, tr)
    };
    let arg = mu.mul(&rpp_w_quartic_tq(&t_l));
    let af = arg.to_f64();
    let k_exp: u32 = if arg.is_zero() {
        1
    } else if af <= 0.6 {
        4
    } else if af <= 1.5 {
        6
    } else if af <= 3.5 {
        10
    } else {
        14
    };
    let denom = one.add(&t_l).pow(n as u32).mul(&taylor_exp_lo_big(k_exp, &arg));
    let exact_b = t_r.pow(8).div(&denom);
    let bound = if arg.is_zero() {
        exact_b
    } else {
        BigRat::simplest_in_interval(&exact_b, &exact_b.mul(&BigRat::from_i128(10005, 10000)))
    };
    LagrangeCert {
        mu: mu.clone(),
        t_l,
        t_r,
        k_exp,
        bound,
    }
}

fn synthesize_tail_cut2_for_interval(
    n: usize,
    s: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    w_cut: &BigRat,
) -> HashMap<usize, QuarticHWEntryIgnition> {
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let w_cut_f = w_cut.to_f64();
    let ts: Vec<f64> = (1..=1500).map(|i| (i as f64) / 1500.0).collect();
    let ws: Vec<f64> = ts.iter().map(|&t| t.powi(8) / (1.0 + t)).collect();
    let qs: Vec<f64> = ts.iter().map(|&t| 1.0 + t).collect();

    let mu1_grid: [u64; 13] = [0, 1, 2, 3, 5, 7, 10, 14, 19, 25, 34, 46, 62];
    let mu2_opt = ((n - s) as f64) / w_cut_f.max(1e-6);
    let mut mu2_grid: Vec<u64> = [0.15, 0.30, 0.55, 0.85, 1.15, 1.55, 2.10]
        .iter()
        .map(|&m| ((m * mu2_opt).round() as u64).max(1))
        .collect();
    mu2_grid.sort();
    mu2_grid.dedup();

    let eval_m = |mu: u64| -> (f64, f64) {
        let mf = mu as f64;
        let mut mi = 0.0_f64;
        let mut mo = 0.0_f64;
        for i in 0..ts.len() {
            let t8 = ts[i].powi(8);
            let e = (-mf * ws[i]).exp();
            let v1 = t8 * e;
            let v2 = (t8 / qs[i].powi(n as i32)) * e;
            if v1 > mi { mi = v1; }
            if v2 > mo { mo = v2; }
        }
        (mi, mo)
    };
    let m1_f: Vec<(u64, f64, f64)> = mu1_grid.iter().map(|&m| { let (a, b) = eval_m(m); (m, a, b) }).collect();
    let m2_f: Vec<(u64, f64, f64)> = mu2_grid.iter().map(|&m| { let (a, b) = eval_m(m); (m, a, b) }).collect();

    let mut lag_cache: HashMap<u64, (LagrangeCert, LagrangeCert)> = HashMap::new();
    let half = BigRat::half();
    let one = BigRat::one();
    let two_neg_n = BigRat::from_i128(1, 2).pow(n as u32);
    let mut out = HashMap::new();

    for &r in &[5usize, 6, 7, 8] {
        let mut cands: Vec<(f64, u64, u64)> = Vec::new();
        for &(mu1, mi1, mo1) in &m1_f {
            let ep1 = (((mu1 as f64) * (w_lo_f - 0.5)).exp() / w_lo_f.powi(n as i32))
                .max(((mu1 as f64) * (w_hi_f - 0.5)).exp() / w_hi_f.powi(n as i32));
            for &(mu2, mi2, mo2) in &m2_f {
                let pref = ep1 * ((mu2 as f64) * w_cut_f).exp();
                let mut worst = 0.0_f64;
                for &k0_in in &[true, false] {
                    let rr = if k0_in { r - 1 } else { r };
                    let qk0 = if k0_in { 1.0 } else { 2.0_f64.powi(-(n as i32)) };
                    let t_lo = rr.saturating_sub(s - 1);
                    let t_hi = rr.min(n - s);
                    for t in t_lo..=t_hi {
                        let rhs = pref
                            * qk0
                            * mi1.powi((rr - t) as i32)
                            * mo1.powi((s - 1 - (rr - t)) as i32)
                            * mi2.powi(t as i32)
                            * mo2.powi((n - s - t) as i32);
                        if rhs > worst {
                            worst = rhs;
                        }
                    }
                }
                if worst > 0.0 && worst.is_finite() {
                    cands.push((worst.powf(-1.0 / (n as f64)), mu1, mu2));
                }
            }
        }
        cands.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap_or(std::cmp::Ordering::Equal));
        let mut best: Option<QuarticHWEntryIgnition> = None;
        for &(_, mu1_i, mu2_i) in cands.iter().take(3) {
            let mu1_q = BigRat::from_int(mu1_i as i128);
            let mu2_q = BigRat::from_int(mu2_i as i128);
            let (cert_in1, cert_out1) = lag_cache
                .entry(mu1_i)
                .or_insert_with(|| (synthesize_lagrange_min_cert(&mu1_q), synthesize_lagrange_mout_cert(n, &mu1_q)))
                .clone();
            let (cert_in2, cert_out2) = lag_cache
                .entry(mu2_i)
                .or_insert_with(|| (synthesize_lagrange_min_cert(&mu2_q), synthesize_lagrange_mout_cert(n, &mu2_q)))
                .clone();
            let x1_lo = mu1_q.mul(&w_lo.sub(&half));
            let x1_hi = mu1_q.mul(&w_hi.sub(&half));
            let (k1_lo, c1_lo) = synth_exp_div_pow_fast(n as u32, &x1_lo, w_lo);
            let (k1_hi, c1_hi) = synth_exp_div_pow_fast(n as u32, &x1_hi, w_hi);
            let mut k_exp1 = k1_lo.max(k1_hi);
            let mut e_cap1 = if c1_lo >= c1_hi { c1_lo } else { c1_hi };
            while !(check_exp_div_pow(k_exp1, n as u32, &x1_lo, w_lo, &e_cap1)
                && check_exp_div_pow(k_exp1, n as u32, &x1_hi, w_hi, &e_cap1))
            {
                k_exp1 *= 2;
                e_cap1 = e_cap1.mul(&BigRat::from_i128(1002, 1000));
            }
            let (k_exp2, e_cap2) = synth_exp_div_pow_fast(1, &mu2_q.mul(w_cut), &one);
            let mut worst_q = BigRat::zero();
            for &k0_in in &[true, false] {
                let rr = if k0_in { r - 1 } else { r };
                let qk0 = if k0_in { one.clone() } else { two_neg_n.clone() };
                for t in 0..=rr {
                    if t <= n - s && rr - t <= s - 1 {
                        let prod = e_cap1
                            .mul(&e_cap2)
                            .mul(&qk0)
                            .mul(&cert_in1.bound.pow((rr - t) as u32))
                            .mul(&cert_out1.bound.pow((s - 1 - (rr - t)) as u32))
                            .mul(&cert_in2.bound.pow(t as u32))
                            .mul(&cert_out2.bound.pow((n - s - t) as u32));
                        if prod > worst_q {
                            worst_q = prod;
                        }
                    }
                }
            }
            if !worst_q.is_pos() {
                continue;
            }
            let h_f = (-worst_q.log_abs_f64() / (n as f64)).exp();
            let mut h_val = BigRat::from_f64_floor(h_f * 0.9999, 10);
            let step10 = BigRat::from_i128(1, 10);
            while h_val.is_pos() && h_val.pow(n as u32).mul(&worst_q) > one {
                h_val = h_val.sub(&step10);
            }
            if h_val.is_pos() && h_val.pow(n as u32).mul(&worst_q) <= one {
                if best.as_ref().map_or(true, |b| h_val > b.h_val) {
                    best = Some(QuarticHWEntryIgnition {
                        r,
                        h_val,
                        cert: QuarticHWCertIgnition::TailCutDirectW2 {
                            s,
                            k_exp1,
                            k_exp2,
                            w_cut: w_cut.clone(),
                            mu1: mu1_q,
                            mu2: mu2_q,
                            e_cap1,
                            e_cap2,
                            cert_in1,
                            cert_out1,
                            cert_in2,
                            cert_out2,
                        },
                    });
                }
            }
        }
        if let Some(b) = best {
            out.insert(r, b);
        }
    }
    out
}

pub fn compute_best_hw_all_ranks(
    n: usize,
    ranks: &[usize],
    w_lo: &BigRat,
    w_hi: &BigRat,
    calc_table: &[CalcEntry],
    tail_le: Option<(usize, &BigRat)>,
) -> Vec<QuarticHWEntryIgnition> {
    let half = BigRat::half();
    let one = BigRat::one();
    let d_lo = w_lo.sub(&half);
    let d_hi = w_hi.sub(&half);
    let d_lo_f = d_lo.to_f64();
    let d_hi_f = d_hi.to_f64();
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();

    let mut best_t0 = half.clone();
    let mut best_s2 = BigRat::from_int(-1);
    let nm1_r = BigRat::from_int((n - 1) as i128);
    for num in 1..=200 {
        let t0 = BigRat::from_i128(num, 200);
        let s2 = one
            .add(&jensen_alpha_quartic_q(&t0).mul(&d_lo))
            .sub(&nm1_r.mul(&jensen_beta_quartic_q(&t0)));
        if s2 > best_s2 {
            best_s2 = s2;
            best_t0 = t0;
        }
    }
    let step20k = BigRat::from_i128(1, 20_000);
    let step20 = BigRat::from_i128(1, 20);
    let mut s2_lo = if best_s2.is_pos() {
        BigRat::from_f64_floor(best_s2.to_f64(), 20_000)
    } else {
        BigRat::zero()
    };
    while s2_lo > best_s2 {
        s2_lo = s2_lo.sub(&step20k);
    }

    let tc_by_r = if let Some((s_le, w_le)) = tail_le {
        synthesize_tail_cut2_for_interval(n, s_le, w_lo, w_hi, w_le)
    } else {
        HashMap::new()
    };

    let mut result = Vec::with_capacity(ranks.len());
    for &r in ranks {
        let mut best: Option<QuarticHWEntryIgnition> = None;
        for row in calc_table {
            let cb_q = BigRat::from_i128(row.cb_num as i128, row.cb_den as i128);
            let ci_q = BigRat::from_i128(row.ci_num as i128, row.ci_den as i128);
            let base_f = (row.b_num as f64) / (row.b_den as f64);
            let cb_nr = cb_q.pow((n - r) as u32);
            let ci_rm1 = ci_q.pow((r - 1) as u32);
            let cb_nm1r = cb_q.pow((n - 1 - r) as u32);
            let ci_r = ci_q.pow(r as u32);

            if row.is_pos {
                let cpos = match &row.cert {
                    CalcCertKind::Pos(c) => c,
                    _ => unreachable!(),
                };
                let mut r_lo_q = BigRat::from_f64_floor(base_f.powf(d_lo_f), 20_000);
                while r_lo_q.is_pos()
                    && !check_rat_le_pow_nat(&r_lo_q.num, &r_lo_q.den, row.b_num, row.b_den, &d_lo)
                {
                    r_lo_q = r_lo_q.sub(&step20k);
                }
                if r_lo_q.is_pos() {
                    let rhs = w_lo.mul(&r_lo_q).mul(&cb_nr).mul(&ci_rm1);
                    let mut h_q = BigRat::from_f64_floor(rhs.to_f64(), 20);
                    while h_q > rhs {
                        h_q = h_q.sub(&step20);
                    }
                    if h_q.is_pos() && best.as_ref().map_or(true, |b| h_q > b.h_val) {
                        best = Some(QuarticHWEntryIgnition {
                            r,
                            h_val: h_q,
                            cert: QuarticHWCertIgnition::Std(QuarticHWCert::DirectPos {
                                c_num: row.b_num,
                                c_den: row.b_den,
                                aux_num: r_lo_q.num.to_u64().unwrap(),
                                aux_den: r_lo_q.den.to_u64().unwrap(),
                                cb_num: row.cb_num,
                                cb_den: row.cb_den,
                                ci_num: row.ci_num,
                                ci_den: row.ci_den,
                                cert: cpos.clone(),
                            }),
                        });
                    }
                    if s2_lo.is_pos() {
                        let rhs2 = s2_lo.mul(&r_lo_q).mul(&cb_nm1r).mul(&ci_r);
                        let mut h_q2 = BigRat::from_f64_floor(rhs2.to_f64(), 20);
                        while h_q2 > rhs2 {
                            h_q2 = h_q2.sub(&step20);
                        }
                        if h_q2.is_pos() && best.as_ref().map_or(true, |b| h_q2 > b.h_val) {
                            best = Some(QuarticHWEntryIgnition {
                                r,
                                h_val: h_q2,
                                cert: QuarticHWCertIgnition::Std(QuarticHWCert::SchurPos {
                                    t0_num: best_t0.num.to_u64().unwrap(),
                                    t0_den: best_t0.den.to_u64().unwrap(),
                                    s2_num: s2_lo.num.to_u64().unwrap(),
                                    s2_den: s2_lo.den.to_u64().unwrap(),
                                    c_num: row.b_num,
                                    c_den: row.b_den,
                                    aux_num: r_lo_q.num.to_u64().unwrap(),
                                    aux_den: r_lo_q.den.to_u64().unwrap(),
                                    cb_num: row.cb_num,
                                    cb_den: row.cb_den,
                                    ci_num: row.ci_num,
                                    ci_den: row.ci_den,
                                    cert: cpos.clone(),
                                }),
                            });
                        }
                    }
                }
            } else {
                let cneg = match &row.cert {
                    CalcCertKind::Neg(c) => c,
                    _ => unreachable!(),
                };
                let e_lo_f = w_lo_f * base_f.powf(-d_lo_f);
                let e_hi_f = w_hi_f * base_f.powf(-d_hi_f);
                let mut e_min_q = BigRat::from_f64_floor(e_lo_f.min(e_hi_f), 20_000);
                while e_min_q.is_pos()
                    && !(check_rat_le_w_div_pow_nat(&e_min_q.num, &e_min_q.den, row.b_num, row.b_den, w_lo, &d_lo)
                        && check_rat_le_w_div_pow_nat(&e_min_q.num, &e_min_q.den, row.b_num, row.b_den, w_hi, &d_hi))
                {
                    e_min_q = e_min_q.sub(&step20k);
                }
                if e_min_q.is_pos() {
                    let rhs = e_min_q.mul(&cb_nr).mul(&ci_rm1);
                    let mut h_q = BigRat::from_f64_floor(rhs.to_f64(), 20);
                    while h_q > rhs {
                        h_q = h_q.sub(&step20);
                    }
                    if h_q.is_pos() && best.as_ref().map_or(true, |b| h_q > b.h_val) {
                        best = Some(QuarticHWEntryIgnition {
                            r,
                            h_val: h_q,
                            cert: QuarticHWCertIgnition::Std(QuarticHWCert::DirectNeg {
                                d_num: row.b_num,
                                d_den: row.b_den,
                                aux_num: e_min_q.num.to_u64().unwrap(),
                                aux_den: e_min_q.den.to_u64().unwrap(),
                                cb_num: row.cb_num,
                                cb_den: row.cb_den,
                                ci_num: row.ci_num,
                                ci_den: row.ci_den,
                                cert: cneg.clone(),
                            }),
                        });
                    }
                }
                if s2_lo.is_pos() {
                    let mut r_hi_q = BigRat::from_f64_floor(base_f.powf(-d_hi_f), 20_000);
                    while r_hi_q.is_pos()
                        && !check_rat_le_w_div_pow_nat(&r_hi_q.num, &r_hi_q.den, row.b_num, row.b_den, &one, &d_hi)
                    {
                        r_hi_q = r_hi_q.sub(&step20k);
                    }
                    if r_hi_q.is_pos() {
                        let rhs2 = s2_lo.mul(&r_hi_q).mul(&cb_nm1r).mul(&ci_r);
                        let mut h_q2 = BigRat::from_f64_floor(rhs2.to_f64(), 20);
                        while h_q2 > rhs2 {
                            h_q2 = h_q2.sub(&step20);
                        }
                        if h_q2.is_pos() && best.as_ref().map_or(true, |b| h_q2 > b.h_val) {
                            best = Some(QuarticHWEntryIgnition {
                                r,
                                h_val: h_q2,
                                cert: QuarticHWCertIgnition::Std(QuarticHWCert::SchurNeg {
                                    t0_num: best_t0.num.to_u64().unwrap(),
                                    t0_den: best_t0.den.to_u64().unwrap(),
                                    s2_num: s2_lo.num.to_u64().unwrap(),
                                    s2_den: s2_lo.den.to_u64().unwrap(),
                                    d_num: row.b_num,
                                    d_den: row.b_den,
                                    aux_num: r_hi_q.num.to_u64().unwrap(),
                                    aux_den: r_hi_q.den.to_u64().unwrap(),
                                    cb_num: row.cb_num,
                                    cb_den: row.cb_den,
                                    ci_num: row.ci_num,
                                    ci_den: row.ci_den,
                                    cert: cneg.clone(),
                                }),
                            });
                        }
                    }
                }
            }
        }
        let mut best_ent = best.unwrap_or_else(|| panic!("No std H_W cert for n={} r={}", n, r));
        if let Some(tc) = tc_by_r.get(&r) {
            if tc.h_val > best_ent.h_val {
                best_ent = tc.clone();
            }
        }
        result.push(best_ent);
    }
    result
}

pub fn compute_best_hw_all_ranks_cached(
    n: usize,
    ranks: &[usize],
    w_lo: &BigRat,
    w_hi: &BigRat,
    calc_table: &[CalcEntry],
    tail_le: Option<(usize, &BigRat)>,
    sc: &mut RppSubCache,
) -> Vec<QuarticHWEntryIgnition> {
    let std_key = (w_lo.clone(), w_hi.clone());
    let mut base = if let Some(v) = sc.hw_std.get(&std_key) {
        v.clone()
    } else {
        let v = compute_best_hw_all_ranks(n, ranks, w_lo, w_hi, calc_table, None);
        sc.hw_std.insert(std_key, v.clone());
        v
    };
    if let Some((s_le, w_le)) = tail_le {
        let tc_key = (s_le, w_lo.clone(), w_hi.clone(), w_le.clone());
        let tc_by_r = sc
            .hw_tc
            .entry(tc_key)
            .or_insert_with(|| synthesize_tail_cut2_for_interval(n, s_le, w_lo, w_hi, w_le));
        for ent in &mut base {
            if let Some(tc) = tc_by_r.get(&ent.r) {
                if tc.h_val > ent.h_val {
                    *ent = tc.clone();
                }
            }
        }
    }
    base
}

// ============================================================================
// 2. Pooling (`Vor2D` & `HKZ-3`) and `build_stage_row`
// ============================================================================

pub fn pav_geom_rho_f64(fs_in: &[f64], rho: f64) -> Vec<f64> {
    let m = fs_in.len();
    let mut f = fs_in.to_vec();
    for j in (0..m.saturating_sub(1)).rev() {
        if f[j + 1] < f[j] {
            f[j] = f[j + 1];
        }
    }
    let inv_rho = 1.0 / rho;
    let mut w = Vec::with_capacity(m);
    let mut cur_w = 1.0_f64;
    for _ in 0..m {
        w.push(cur_w);
        cur_w *= inv_rho;
    }
    let mut blocks: Vec<(f64, f64, usize, usize)> = Vec::with_capacity(m);
    for j in 0..m {
        let db = if j > 0 { f[j] - f[j - 1] } else { f[j] };
        blocks.push((db, w[j], j, j));
        while blocks.len() >= 2 {
            let len = blocks.len();
            if blocks[len - 2].0 / blocks[len - 2].1 > blocks[len - 1].0 / blocks[len - 1].1 {
                let b2 = blocks.pop().unwrap();
                let b1 = blocks.pop().unwrap();
                blocks.push((b1.0 + b2.0, b1.1 + b2.1, b1.2, b2.3));
            } else {
                break;
            }
        }
    }
    let mut g = Vec::with_capacity(m);
    let mut acc = 0.0_f64;
    for (db, sw, s, e) in blocks {
        let y = db / sw;
        for i in s..=e {
            acc += y * w[i];
            g.push(acc);
        }
    }
    g
}

pub fn eval_pooling_log_plast(fs_raw: &[f64], use_vor2d: bool) -> f64 {
    eval_pooling_log_plast_mode(fs_raw, use_vor2d, false)
}

pub fn eval_pooling_log_plast_mode(fs_raw: &[f64], use_vor2d: bool, n3_mode: bool) -> f64 {
    let m = fs_raw.len();
    let mut cands: Vec<Vec<f64>> = Vec::with_capacity(7);
    cands.push(fs_raw.to_vec());
    for &rho in &[1.0, 0.98, 0.95, 0.90, 0.85, 0.793] {
        let g = pav_geom_rho_f64(fs_raw, rho);
        cands.push((0..m).map(|j| fs_raw[j].min(g[j])).collect());
    }
    let vor_tbl = if n3_mode { &VOR2D_CERT16_N3 } else { &VOR2D_CERT16 };
    let mut best_log_p = -1e18_f64;
    let mut log_ps = vec![0.0_f64; m];
    for cand in &cands {
        let mut ok = true;
        for j in 0..m {
            let prev = if j > 0 { cand[j - 1] } else { 0.0 };
            if cand[j] <= prev + 1e-15 {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        for b in 0..m {
            let mut best_b = 1e18_f64;
            for a in 0..=b {
                let prev_f = if a > 0 { cand[a - 1] } else { 0.0 };
                let prev_lp = if a > 0 { log_ps[a - 1] } else { 0.0 };
                let length = b - a + 1;
                let log_c = if use_vor2d {
                    (vor_tbl[length] as f64).ln()
                } else {
                    (HKZ3_CERT_NUM16[length - 1] as f64).ln() - (HKZ3_CERT_DEN16[length - 1] as f64).ln()
                };
                let val = prev_lp + (length as f64) * (cand[b] - prev_f).ln() - log_c;
                if val < best_b {
                    best_b = val;
                }
            }
            log_ps[b] = best_b;
        }
        if log_ps[m - 1] > best_log_p {
            best_log_p = log_ps[m - 1];
        }
    }
    best_log_p
}

pub fn compute_vor2d_ps_nat(fs_nat: &[u64]) -> Option<Vec<BigUint>> {
    compute_vor2d_ps_nat_table(fs_nat, &VOR2D_CERT16)
}

pub fn compute_vor2d_ps_nat_n3(fs_nat: &[u64]) -> Option<Vec<BigUint>> {
    compute_vor2d_ps_nat_table(fs_nat, &VOR2D_CERT16_N3)
}

fn compute_vor2d_ps_nat_table(fs_nat: &[u64], tbl: &[u128; 17]) -> Option<Vec<BigUint>> {
    let m = fs_nat.len();
    for j in 0..m {
        let prev = if j > 0 { fs_nat[j - 1] } else { 0 };
        if prev >= fs_nat[j] {
            return None;
        }
    }
    let mut ps: Vec<BigUint> = Vec::with_capacity(m);
    for b in 0..m {
        let mut best_p: Option<BigUint> = None;
        for a in 0..=b {
            let prev_f = if a > 0 { fs_nat[a - 1] } else { 0 };
            let prev_p = if a > 0 { ps[a - 1].clone() } else { BigUint::one() };
            let length = b - a + 1;
            let df = BigUint::from_u64(fs_nat[b] - prev_f).pow(length as u32);
            let denom = BigUint::from_u128(tbl[length]);
            let (val, _) = prev_p.mul(&df).div_rem(&denom);
            if best_p.as_ref().map_or(true, |bp| &val < bp) {
                best_p = Some(val);
            }
        }
        let bp = best_p?;
        if bp.is_zero() {
            return None;
        }
        ps.push(bp);
    }
    Some(ps)
}

pub fn compute_hkz3_ps_nat(fs_nat: &[u64]) -> Option<Vec<BigUint>> {
    let m = fs_nat.len();
    for j in 0..m {
        let prev = if j > 0 { fs_nat[j - 1] } else { 0 };
        if prev >= fs_nat[j] {
            return None;
        }
    }
    let mut ps: Vec<BigUint> = Vec::with_capacity(m);
    for b in 0..m {
        let mut best_p: Option<BigUint> = None;
        for a in 0..=b {
            let prev_f = if a > 0 { fs_nat[a - 1] } else { 0 };
            let prev_p = if a > 0 { ps[a - 1].clone() } else { BigUint::one() };
            let length = b - a + 1;
            let df = BigUint::from_u64(fs_nat[b] - prev_f).pow(length as u32);
            let num_c = BigUint::from_u128(HKZ3_CERT_NUM16[length - 1]);
            let den_c = HKZ3_CERT_DEN16[length - 1];
            let numer = prev_p.mul(&df).mul_u64(den_c);
            let (val, _) = numer.div_rem(&num_c);
            if best_p.as_ref().map_or(true, |bp| &val < bp) {
                best_p = Some(val);
            }
        }
        let bp = best_p?;
        if bp.is_zero() {
            return None;
        }
        ps.push(bp);
    }
    Some(ps)
}

pub fn build_stage_row(
    mode: PoolMode,
    n: usize,
    r: usize,
    d_cell: u128,
    x_q: &BigRat,
    fs: &[BigRat],
    b_cap: Option<&BigRat>,
) -> Option<QuarticStageRow> {
    build_stage_row_mode(mode, n, r, d_cell, x_q, fs, b_cap, false)
}

#[allow(clippy::too_many_arguments)]
pub fn build_stage_row_mode(
    mode: PoolMode,
    n: usize,
    r: usize,
    d_cell: u128,
    x_q: &BigRat,
    fs: &[BigRat],
    b_cap: Option<&BigRat>,
    n3_mode: bool,
) -> Option<QuarticStageRow> {
    let m = n - 1 - r;
    let fs_f: Vec<f64> = fs.iter().map(|v| v.to_f64()).collect();
    let mut raw: Vec<u64> = fs_f.iter().map(|&v| (v * (HKZ3_SCALE as f64)).floor().max(0.0) as u64).collect();
    for j in 0..m {
        while raw[j] > 0 && BigRat::from_i128(raw[j] as i128, HKZ3_SCALE as i128) > fs[j] {
            raw[j] -= 1;
        }
    }
    let mut cands: Vec<Vec<u64>> = Vec::with_capacity(7);
    cands.push(raw.clone());
    for &rho in &[1.0, 0.98, 0.95, 0.90, 0.85, 0.793] {
        let g = pav_geom_rho_f64(&fs_f, rho);
        let mut gn: Vec<u64> = (0..m)
            .map(|j| raw[j].min((g[j] * (HKZ3_SCALE as f64)).floor().max(0.0) as u64))
            .collect();
        for j in (0..m.saturating_sub(1)).rev() {
            if gn[j] >= gn[j + 1] {
                gn[j] = gn[j + 1].saturating_sub(1).max(1);
            }
        }
        cands.push(gn);
    }
    let mut best_fs_nat: Option<Vec<u64>> = None;
    let mut best_ps_nat: Option<Vec<BigUint>> = None;
    for cand in cands {
        let ps_opt = match mode {
            PoolMode::Vor2D => {
                if n3_mode {
                    compute_vor2d_ps_nat_n3(&cand)
                } else {
                    compute_vor2d_ps_nat(&cand)
                }
            }
            PoolMode::Hkz3 => compute_hkz3_ps_nat(&cand),
        };
        if let Some(ps_list) = ps_opt {
            if best_ps_nat.as_ref().map_or(true, |bp| ps_list[m - 1] > bp[m - 1]) {
                best_fs_nat = Some(cand);
                best_ps_nat = Some(ps_list);
            }
        }
    }
    let fs_nat = best_fs_nat?;
    let ps_nat = best_ps_nat?;
    let scale_m = BigUint::from_u64(HKZ3_SCALE).pow(m as u32);
    let p_last = BigRat::from_big(false, ps_nat[m - 1].clone(), scale_m);
    let ratio = x_q.div(&BigRat::from_int((4 * n * n) as i128).mul(&p_last));
    let (mut b_prime, (mut cm, mut ct, mut cr)) = build_rat_log_cert_for_ratio(n as u32, &ratio);
    if let Some(bc) = b_cap {
        if &b_prime > bc {
            let exact_b = 0.5 * (n as f64) * ratio.log_abs_f64();
            if exact_b < bc.to_f64() - 1e-6 {
                let two_b = BigRat::from_int(2).mul(bc);
                let m_int = two_b.floor_nonneg_i64() as u32;
                let r_rem = two_b.sub(&BigRat::from_int(m_int as i128));
                for &t_terms in &[18u32, 22, 26] {
                    if check_rat_log_cert(n as u32, &ratio, bc, m_int, t_terms, &r_rem) {
                        b_prime = bc.clone();
                        cm = m_int;
                        ct = t_terms;
                        cr = r_rem;
                        break;
                    }
                }
            }
        }
    }
    Some(QuarticStageRow {
        b_stage: b_prime.clone(),
        row: CellRowHkz3 {
            r,
            m,
            d_cell,
            x: x_q.clone(),
            fs: fs.to_vec(),
            fs_nat,
            ps_nat,
            b_prime,
            cert: RatLogCert {
                m: cm,
                t: ct,
                r_rem: cr,
            },
        },
    })
}

// ============================================================================
// 3. `.ign` R++ Synthesizer & Float `compute_rpp_per_s`
// ============================================================================

fn max_coloop_lam_f(r_f: f64, g_f: f64, w_hi_f: f64, case_a: bool, wf_lo_f: f64) -> f64 {
    if wf_lo_f <= 0.0 {
        return 0.0;
    }
    let w_cap_f = if case_a {
        (w_hi_f - wf_lo_f).min(0.5).max(0.0)
    } else {
        0.5
    };
    let q_cap_f = if case_a {
        let mut best = 2.0_f64;
        for t in get_tangents() {
            let v = t.af + t.bf * w_cap_f;
            if v < best { best = v; }
        }
        best
    } else {
        2.0
    };
    let rhs = (0.5 - g_f) * (0.5 - g_f);
    if r_f * r_f * q_cap_f > rhs {
        return -1.0;
    }
    if w_cap_f <= 0.0 {
        return 1.0;
    }
    let alpha_max = (rhs / (r_f * r_f * q_cap_f) - 1.0) / w_cap_f;
    if 1.0 / wf_lo_f <= alpha_max {
        return 1.0;
    }
    if -1.0 / w_hi_f > alpha_max {
        return -1.0;
    }
    let (mut lo, mut hi) = (0.0_f64, 1.0_f64);
    for _ in 0..30 {
        let mid = 0.5 * (lo + hi);
        let val = (mid * mid) / wf_lo_f - ((1.0 - mid) * (1.0 - mid)) / w_hi_f;
        if val <= alpha_max { lo = mid; } else { hi = mid; }
    }
    lo
}

fn find_lam_for_cell(
    n: i32,
    j: i32,
    s: i32,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    case_a: bool,
    wf_lo: &BigRat,
    wf_hi: &BigRat,
) -> Option<BigRat> {
    let zero = BigRat::zero();
    if check_coloop_lambda_tang_cell_skip(n, j, s, g, r, w_hi, n + 1, case_a, wf_lo, wf_hi, &zero) {
        return Some(zero);
    }
    if !wf_lo.is_pos() {
        return None;
    }
    let lam_max_f = max_coloop_lam_f(r.to_f64(), g.to_f64(), w_hi.to_f64(), case_a, wf_lo.to_f64());
    if lam_max_f <= 0.0 {
        return None;
    }
    let mut cands: Vec<BigRat> = Vec::new();
    for &den in &[20i128, 100, 500, 2000] {
        let num = (lam_max_f * (den as f64)).floor() as i128;
        for delta in 0..=2 {
            let v = num - delta;
            if v > 0 && v <= den {
                let c = BigRat::from_i128(v, den);
                if !cands.contains(&c) {
                    cands.push(c);
                }
            }
        }
    }
    for lam in &cands {
        if check_coloop_lambda_tang_cell_skip(n, j, s, g, r, w_hi, n + 1, case_a, wf_lo, wf_hi, lam) {
            return Some(lam.clone());
        }
    }
    for &frac in &[0.95, 0.85, 0.70, 0.50, 0.30, 0.15] {
        let lam = BigRat::from_f64_floor(lam_max_f * frac, 100);
        if lam.is_pos()
            && check_coloop_lambda_tang_cell_skip(n, j, s, g, r, w_hi, n + 1, case_a, wf_lo, wf_hi, &lam)
        {
            return Some(lam);
        }
    }
    None
}

fn synthesize_wf_partition(
    n: i32,
    j: i32,
    s: i32,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    case_a: bool,
    lo: &BigRat,
    hi: &BigRat,
    max_cells: usize,
) -> Option<Vec<ColoopWfCell>> {
    if hi < lo {
        return Some(Vec::new());
    }
    let mut cells = Vec::new();
    let mut stack = vec![(lo.clone(), hi.clone(), 0usize)];
    let p5000 = BigRat::from_i128(1, 5000);
    let p20000 = BigRat::from_i128(1, 20000);
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    while let Some((a, b, depth)) = stack.pop() {
        if let Some(lam) = find_lam_for_cell(n, j, s, g, r, w_hi, case_a, &a, &b) {
            cells.push(ColoopWfCell { wf_lo: a, wf_hi: b, lam });
            if cells.len() > max_cells {
                return None;
            }
            continue;
        }
        if depth >= 12 || cells.len() + stack.len() + 2 > max_cells {
            return None;
        }
        let mid = if a.is_zero() && b > p5000 {
            let raw = b.div(&two).min(p20000.clone().max(b.div(&four)));
            let sh = ((-raw.to_f64().log2()).ceil() as u32).max(1).min(30);
            let m = BigRat::from_i128(1, 1i128 << sh);
            if m >= b { a.add(&b).div(&two) } else { m }
        } else {
            a.add(&b).div(&two)
        };
        stack.push((mid.clone(), b, depth + 1));
        stack.push((a, mid, depth + 1));
    }
    cells.sort_by(|x, y| x.wf_lo.cmp(&y.wf_lo));
    Some(cells)
}

pub fn synthesize_rpp_level_tang_bounded(
    n: usize,
    j: usize,
    s_max: usize,
    s_cut_max: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    wf_cut: &BigRat,
    r_den: i128,
) -> (BigRat, Vec<ColoopRow>) {
    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let s_cap = (j - 1).min(s_max);
    let col_rhs = half.sub(&g).sq();
    let r_max_col = (0.5 - g.to_f64()) / std::f64::consts::SQRT_2;

    let mut lo_n: i128 = 1;
    let mut hi_n: i128 = (r_max_col * (r_den as f64)).floor() as i128;
    while lo_n < hi_n {
        let mid_n = (lo_n + hi_n + 1) / 2;
        let r_try = BigRat::from_i128(mid_n, r_den);
        if BigRat::from_int(2).mul(&r_try.sq()) <= col_rhs
            && check_rpp_s0_tang_skip(ni, ji, &g, &r_try, w_lo, w_hi, ni + 1)
        {
            lo_n = mid_n;
        } else {
            hi_n = mid_n - 1;
        }
    }
    let r_s0_n = lo_n;
    if s_cap == 0 {
        return (BigRat::from_i128(r_s0_n, r_den), Vec::new());
    }

    let try_r = |r_num: i128, max_cells: usize| -> Option<Vec<ColoopRow>> {
        let r_q = BigRat::from_i128(r_num, r_den);
        if !(BigRat::from_int(2).mul(&r_q.sq()) <= col_rhs
            && check_rpp_s0_tang_skip(ni, ji, &g, &r_q, w_lo, w_hi, ni + 1))
        {
            return None;
        }
        let mut rows = Vec::with_capacity(s_cap);
        for s in 1..=s_cap {
            let wf_floor = if s <= s_cut_max { wf_cut.clone() } else { BigRat::zero() };
            let k_f = n - s;
            let sh = BigRat::from_i128(s as i128, 2);
            let kfh = BigRat::from_i128(k_f as i128, 2);
            let wf_min_a = half.clone().max(wf_floor.clone()).max(w_lo.sub(&sh));
            let wf_max_a = kfh.clone().min(w_hi.clone());
            let wf_min_b = wf_floor.max(w_lo.sub(&sh));
            let wf_max_b = kfh.min(w_hi.sub(&half));
            let ca = synthesize_wf_partition(ni, ji, s as i32, &g, &r_q, w_hi, true, &wf_min_a, &wf_max_a, max_cells)?;
            let cb = synthesize_wf_partition(ni, ji, s as i32, &g, &r_q, w_hi, false, &wf_min_b, &wf_max_b, max_cells)?;
            rows.push((ca, cb));
        }
        Some(rows)
    };

    for &back in &[0i128, 1] {
        let cand = (r_s0_n - back).max(1);
        if let Some(rows) = try_r(cand, if back == 0 { 10 } else { 18 }) {
            return (BigRat::from_i128(cand, r_den), rows);
        }
    }

    let (mut lo_b, mut hi_b) = (1i128, r_s0_n - 1);
    let mut best_rows: Option<Vec<ColoopRow>> = None;
    let mut best_n = 1i128;
    while lo_b <= hi_b {
        let mid_n = (lo_b + hi_b) / 2;
        if let Some(rows) = try_r(mid_n, 28) {
            best_n = mid_n;
            best_rows = Some(rows);
            lo_b = mid_n + 1;
        } else {
            hi_b = mid_n - 1;
        }
    }
    (BigRat::from_i128(best_n, r_den), best_rows.expect("Bounded R++ synthesis failed"))
}

// Fast float `compute_rpp_per_s` for greedy cell merging estimate
fn check_tang_edge_f(has_k0: bool, k: i32, r2_4: f64, w_hi: f64, h_up: f64, rhs: f64) -> bool {
    if k == 0 {
        return true;
    }
    let kf = k as f64;
    if r2_4 * (2.0 * kf) * h_up <= rhs {
        return true;
    }
    if has_k0 && k == 1 {
        return r2_4 * 2.0 * h_up <= rhs;
    }
    let w_rem = (w_hi - 0.5).max(0.0);
    for t in get_tangents() {
        let q_up = if has_k0 { 2.0 + (kf - 1.0) * t.af + t.bf * w_rem } else { kf * t.af + t.bf * w_hi };
        if r2_4 * q_up * h_up <= rhs {
            return true;
        }
    }
    false
}

fn check_tang_quad_pair_f(has_k0: bool, k: i32, r2_4: f64, rho: f64, c_slope: f64, lo: f64, hi: f64, rhs: f64) -> bool {
    if hi < lo {
        return true;
    }
    let kf = k as f64;
    let h_max = (rho - c_slope * lo).max(0.0);
    if r2_4 * (2.0 * kf) * h_max <= rhs {
        return true;
    }
    if has_k0 && k == 1 {
        return r2_4 * 2.0 * h_max <= rhs;
    }
    for t in get_tangents() {
        let alpha = if has_k0 { 2.0 + (kf - 1.0) * t.af - 0.5 * t.bf } else { kf * t.af };
        if r2_4 * quad_max_on_f(alpha, t.bf, rho, c_slope, lo, hi) <= rhs {
            return true;
        }
    }
    false
}

fn check_rpp_s0_tang_f64(n: i32, j: i32, g: f64, r: f64, w_lo: f64, w_hi: f64) -> bool {
    let r2_4 = 4.0 * r * r;
    if 2.0 * (n as f64) * g > (j + 1) as f64 {
        return false;
    }
    let rhs0 = ((j + 1) as f64 - 2.0 * (n as f64) * g).powi(2);
    if !check_tang_edge_f(true, n, r2_4, w_hi, j as f64, rhs0) {
        return false;
    }
    let c_slope = 1.0 / w_hi;
    for rho in 2..=j {
        let k_max = (n - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if k + j + 2 > n + rho {
                continue;
            }
            let wg_min = (w_lo - 0.5 * ((n - k) as f64)).max(0.0);
            let wg_max = (0.5 * (k as f64)).min(w_hi);
            if wg_max < wg_min {
                continue;
            }
            if 2.0 * (k as f64) * g > rho as f64 {
                return false;
            }
            let rhs = (rho as f64 - 2.0 * (k as f64) * g).powi(2);
            if !check_tang_quad_pair_f(false, k, r2_4, rho as f64, c_slope, wg_min, wg_max.min(w_hi - 0.5), rhs) {
                return false;
            }
            if !check_tang_quad_pair_f(true, k, r2_4, rho as f64, c_slope, wg_min.max(0.5), wg_max, rhs) {
                return false;
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn check_coloop_cell_f(
    n: i32,
    j: i32,
    s: i32,
    g: f64,
    r: f64,
    w_hi: f64,
    case_a: bool,
    wf_lo: f64,
    wf_hi: f64,
    lam: f64,
) -> bool {
    let k_f = n - s;
    let r2_4 = 4.0 * r * r;
    let oml2 = (1.0 - lam) * (1.0 - lam);
    let h_f = ((j - s) as f64) + oml2 * (1.0 - wf_lo / w_hi).max(0.0);
    if 2.0 * (k_f as f64) * g > (j - s + 1) as f64 {
        return false;
    }
    let rhs_f = ((j - s + 1) as f64 - 2.0 * (k_f as f64) * g).powi(2);
    if !check_tang_edge_f(case_a, k_f, r2_4, wf_hi, h_f, rhs_f) {
        return false;
    }
    let c_slope = (1.0 - oml2) / wf_hi + oml2 / w_hi;
    for rho in 2..=(j - s) {
        let k_max = (k_f - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if k + j + 2 > n + rho {
                continue;
            }
            let wh_min = (wf_lo - 0.5 * ((k_f - k) as f64)).max(0.0);
            let wh_max = (0.5 * (k as f64)).min(wf_hi);
            if wh_max < wh_min {
                continue;
            }
            if 2.0 * (k as f64) * g > rho as f64 {
                return false;
            }
            let rhs = (rho as f64 - 2.0 * (k as f64) * g).powi(2);
            if !case_a {
                if !check_tang_quad_pair_f(false, k, r2_4, rho as f64, c_slope, wh_min, wh_max, rhs) {
                    return false;
                }
            } else {
                if !check_tang_quad_pair_f(false, k, r2_4, rho as f64, c_slope, wh_min, wh_max.min(wf_hi - 0.5), rhs) {
                    return false;
                }
                if !check_tang_quad_pair_f(true, k, r2_4, rho as f64, c_slope, wh_min.max(0.5), wh_max, rhs) {
                    return false;
                }
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn check_coloop_case_feasible_f(
    n: i32,
    j: i32,
    s: i32,
    g: f64,
    r: f64,
    w_lo: f64,
    w_hi: f64,
    case_a: bool,
    wf_floor: f64,
) -> bool {
    let k_f = n - s;
    let (lo_dom, hi_dom) = if case_a {
        ((w_lo - 0.5 * (s as f64)).max(0.5), (0.5 * (k_f as f64)).min(w_hi))
    } else {
        ((w_lo - 0.5 * (s as f64)).max(wf_floor), (0.5 * (k_f as f64)).min(w_hi - 0.5))
    };
    if hi_dom < lo_dom || hi_dom <= 0.0 {
        return true;
    }
    if lo_dom == 0.0 {
        let eps = hi_dom.min(1e-6);
        if !check_coloop_cell_f(n, j, s, g, r, w_hi, case_a, 0.0, eps, 0.0) {
            return false;
        }
    }
    let mut stack = vec![(lo_dom, hi_dom, 0usize)];
    let mut cells_used = 0usize;
    while let Some((a, b, depth)) = stack.pop() {
        if b <= a {
            continue;
        }
        let lam = max_coloop_lam_f(r, g, w_hi, case_a, a);
        if lam >= 0.0 && check_coloop_cell_f(n, j, s, g, r, w_hi, case_a, a, b, lam) {
            cells_used += 1;
            continue;
        }
        if depth >= 14 || cells_used > 64 || (b - a) < 1e-6 {
            return false;
        }
        let mid = if a == 0.0 && b > 1e-4 {
            (b * 0.25).max(1e-5)
        } else {
            0.5 * (a + b)
        };
        stack.push((mid, b, depth + 1));
        stack.push((a, mid, depth + 1));
    }
    true
}

pub fn compute_rpp_per_s_f(
    n: usize,
    max_j: usize,
    w_lo: f64,
    w_hi: f64,
    s_cut_max: usize,
    wf_cut: f64,
) -> Vec<Vec<f64>> {
    let ni = n as i32;
    let g = 1.0 / ((n + 1) as f64);
    let r_col_cap = (0.5 - g) / std::f64::consts::SQRT_2;
    let mut out = vec![Vec::new(); max_j + 1];
    for j in 1..=max_j {
        let ji = j as i32;
        let (mut lo, mut hi) = (0.0_f64, r_col_cap);
        for _ in 0..22 {
            let mid = 0.5 * (lo + hi);
            if check_rpp_s0_tang_f64(ni, ji, g, mid, w_lo, w_hi) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let r_s0 = lo;
        let mut per_s = vec![r_s0];
        for s in 1..j {
            let wf_fl = if wf_cut > 0.0 && s <= s_cut_max { wf_cut } else { 0.0 };
            let ok_top = check_coloop_case_feasible_f(ni, ji, s as i32, g, r_s0, w_lo, w_hi, true, 0.0)
                && check_coloop_case_feasible_f(ni, ji, s as i32, g, r_s0, w_lo, w_hi, false, wf_fl);
            if ok_top {
                per_s.push(r_s0);
                continue;
            }
            let (mut lo_s, mut hi_s) = (0.0_f64, r_s0);
            for _ in 0..20 {
                let mid = 0.5 * (lo_s + hi_s);
                let ok = check_coloop_case_feasible_f(ni, ji, s as i32, g, mid, w_lo, w_hi, true, 0.0)
                    && check_coloop_case_feasible_f(ni, ji, s as i32, g, mid, w_lo, w_hi, false, wf_fl);
                if ok { lo_s = mid; } else { hi_s = mid; }
            }
            per_s.push(lo_s);
        }
        out[j] = per_s;
    }
    out
}

// ============================================================================
// 4. Wave N2 `.anisoFull` R++ Synthesizers
// ============================================================================

pub fn tail_ge_list_wf_floor(ge_list: &[(usize, BigRat)], s: usize) -> BigRat {
    let mut acc = BigRat::zero();
    for (sc, wc) in ge_list {
        if s <= *sc && wc > &acc {
            acc = wc.clone();
        }
    }
    acc
}

pub fn t3w_lim_for_k(n: usize, k_req: usize) -> BigRat {
    let gap = BigRat::from_i128(1, (k_req + 1) as i128).sub(&BigRat::from_i128(1, (n + 1) as i128));
    BigRat::from_int(2).mul(&gap.sq())
}

fn check_rpp_n2_cover_cells(lo: &BigRat, hi: &BigRat, cells: &[RppN2CellQ]) -> bool {
    if hi < lo {
        return true;
    }
    if cells.is_empty() {
        return false;
    }
    if !(&cells[0].w_lo <= lo && cells[0].w_lo <= cells[0].w_hi) {
        return false;
    }
    let mut cur = cells[0].w_hi.clone();
    for c in &cells[1..] {
        if !(&c.w_lo <= &cur && c.w_lo <= c.w_hi) {
            return false;
        }
        if c.w_hi > cur {
            cur = c.w_hi.clone();
        }
    }
    hi <= &cur
}

fn check_rpp_n2_cover_wf(lo: &BigRat, hi: &BigRat, cells: &[RppN2WfCell]) -> bool {
    if hi < lo {
        return true;
    }
    if cells.is_empty() {
        return false;
    }
    if !(cells[0].w_lo() <= lo && cells[0].w_lo() <= cells[0].w_hi()) {
        return false;
    }
    let mut cur = cells[0].w_hi().clone();
    for c in &cells[1..] {
        if !(c.w_lo() <= &cur && c.w_lo() <= c.w_hi()) {
            return false;
        }
        if c.w_hi() > &cur {
            cur = c.w_hi().clone();
        }
    }
    hi <= &cur
}

fn check_rpp_n2_sjm1_aniso1(n: i32, j: i32, w_hi: &BigRat, case_a: bool, c: &RppN2CellQ) -> bool {
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let k_f = n - (j - 1);
    let w_hi_cell = if case_a {
        c.w_hi.clone().min(w_hi.clone())
    } else {
        c.w_hi.clone().min(w_hi.sub(&half))
    };
    let one_m_2g_sq = one.sub(&BigRat::from_int(2).mul(&g)).sq();
    let r1_sq = c.r1.sq();
    let r2_sq = c.r2.sq();
    let two_kf_g = BigRat::from_int(2 * (k_f as i128)).mul(&g);
    if !(2 <= j
        && j <= n - 2
        && c.w_lo.is_pos()
        && c.w_lo <= c.w_hi
        && w_hi.is_pos()
        && c.r1.is_nonneg()
        && c.r2.is_nonneg()
        && c.alpha_sq.is_pos()
        && c.alpha_sq <= one
        && c.lam == one
        && r1_sq <= c.alpha_sq.mul(&r2_sq)
        && BigRat::from_int(8).mul(&r2_sq).mul(&one.add(&half.div(&c.w_lo))) <= one_m_2g_sq
        && BigRat::from_int(8).mul(&r1_sq) <= one_m_2g_sq
        && two_kf_g <= BigRat::from_int(2))
    {
        return false;
    }
    let wk = BigRat::from_i128(k_f as i128, 2).min(w_hi_cell);
    let rhs = BigRat::from_int(2).sub(&two_kf_g).sq();
    check_tang_edge(case_a, k_f, &c.r1, &wk, &one, &rhs)
}

fn check_rpp_n2_sjm1_aniso2(n: i32, j: i32, w_hi: &BigRat, case_a: bool, c: &RppN2CellQ) -> bool {
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let k_f = n - (j - 1);
    let w_hi_cell = if case_a {
        c.w_hi.clone().min(w_hi.clone())
    } else {
        c.w_hi.clone().min(w_hi.sub(&half))
    };
    let h_f = BigRat::from_int(2).sub(&c.w_lo.div(w_hi));
    let one_m_2g_sq = one.sub(&BigRat::from_int(2).mul(&g)).sq();
    let r1_sq = c.r1.sq();
    let r2_sq = c.r2.sq();
    let two_kf_g = BigRat::from_int(2 * (k_f as i128)).mul(&g);
    if !(2 <= j
        && j <= n - 2
        && c.w_lo.is_nonneg()
        && c.w_lo <= c.w_hi
        && w_hi.is_pos()
        && c.r1.is_nonneg()
        && c.r2.is_nonneg()
        && c.alpha_sq.is_pos()
        && c.alpha_sq <= one
        && c.lam.is_zero()
        && r1_sq <= c.alpha_sq.mul(&r2_sq)
        && BigRat::from_int(8).mul(&r2_sq) <= one_m_2g_sq
        && BigRat::from_int(8).mul(&r1_sq) <= one_m_2g_sq
        && h_f.is_nonneg()
        && two_kf_g <= BigRat::from_int(2))
    {
        return false;
    }
    let wk = BigRat::from_i128(k_f as i128, 2).min(w_hi_cell);
    let rhs = BigRat::from_int(2).sub(&two_kf_g).sq();
    check_tang_edge(case_a, k_f, &c.r1, &wk, &h_f, &rhs)
}

fn check_rpp_n2_sjm2_aniso2_skip(
    n: i32,
    j: i32,
    s2_skip: i32,
    w_hi: &BigRat,
    case_a: bool,
    c: &RppN2CellQ,
) -> bool {
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let three = BigRat::from_int(3);
    let k_f = n - (j - 2);
    let k_lim2 = (s2_skip - 1).min(n - j);
    let w_hi_cell = if case_a {
        c.w_hi.clone().min(w_hi.clone())
    } else {
        c.w_hi.clone().min(w_hi.sub(&half))
    };
    let one_m_2g_sq = one.sub(&two.mul(&g)).sq();
    let r1_sq = c.r1.sq();
    let r2_sq = c.r2.sq();
    let two_kf_g = BigRat::from_int(2 * (k_f as i128)).mul(&g);
    if !(3 <= j
        && j <= n - 2
        && c.w_lo.is_pos()
        && c.w_lo <= c.w_hi
        && w_hi.is_pos()
        && c.r1.is_nonneg()
        && c.r2.is_nonneg()
        && c.alpha_sq.is_pos()
        && c.alpha_sq <= one
        && c.lam == one
        && r1_sq <= c.alpha_sq.mul(&r2_sq)
        && BigRat::from_int(8).mul(&r2_sq).mul(&one.add(&half.div(&c.w_lo))) <= one_m_2g_sq
        && BigRat::from_int(8).mul(&r1_sq) <= one_m_2g_sq
        && BigRat::from_int(2 * (k_lim2 as i128)).mul(&g) <= two
        && two_kf_g <= three)
    {
        return false;
    }
    let wkf = BigRat::from_i128(k_f as i128, 2).min(w_hi_cell.clone());
    let rhs3 = three.sub(&two_kf_g).sq();
    if !check_tang_edge(case_a, k_f, &c.r1, &wkf, &two, &rhs3) {
        return false;
    }
    for k in 2..=k_lim2 {
        let wk = BigRat::from_i128(k as i128, 2).min(w_hi_cell.clone());
        let rhs2 = two.sub(&BigRat::from_int(2 * (k as i128)).mul(&g)).sq();
        if !check_tang_edge(case_a, k, &c.r1, &wk, &two, &rhs2)
            || !check_tang_edge(false, k, &c.r1, &wk, &two, &rhs2)
        {
            return false;
        }
    }
    true
}

fn snap_alpha_sq(r1: &BigRat, r2: &BigRat) -> BigRat {
    let one = BigRat::one();
    let r1_sq = r1.sq();
    let r2_sq = r2.sq();
    let ratio_f = r1_sq.to_f64() / r2_sq.to_f64();
    let num = ((ratio_f * 1000.0).ceil() as i128).max(1);
    let mut a2 = BigRat::from_i128(num, 1000).min(one.clone());
    let step = BigRat::from_i128(1, 1000);
    while a2 < one && r1_sq > a2.mul(&r2_sq) {
        a2 = a2.add(&step);
    }
    if a2 > one { one } else { a2 }
}

#[allow(clippy::too_many_arguments)]
fn synthesize_wf_partition_skip(
    n: i32,
    j: i32,
    s: i32,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    skip_min_k: i32,
    case_a: bool,
    wf_min: &BigRat,
    wf_max: &BigRat,
    max_cells: usize,
) -> Option<Vec<ColoopWfCell>> {
    if wf_max < wf_min {
        return Some(Vec::new());
    }
    let lams = [
        BigRat::zero(),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
    ];
    let mut out = Vec::new();
    let mut stack = vec![(wf_min.clone(), wf_max.clone(), 0usize)];
    let two = BigRat::from_int(2);
    while let Some((lo, hi, depth)) = stack.pop() {
        let mut found = None;
        for lv in &lams {
            if lv.is_pos() && !lo.is_pos() {
                continue;
            }
            if check_coloop_lambda_tang_cell_skip(n, j, s, g, r, w_hi, skip_min_k, case_a, &lo, &hi, lv) {
                found = Some(lv.clone());
                break;
            }
        }
        if let Some(lv) = found {
            out.push(ColoopWfCell { wf_lo: lo, wf_hi: hi, lam: lv });
            if out.len() > max_cells {
                return None;
            }
            continue;
        }
        if depth >= 5 || out.len() + stack.len() >= max_cells {
            return None;
        }
        let mid = lo.add(&hi).div(&two);
        stack.push((mid.clone(), hi, depth + 1));
        stack.push((lo, mid, depth + 1));
    }
    out.sort_by(|a, b| a.wf_lo.cmp(&b.wf_lo));
    Some(out)
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_rpp_n2_rank2_entries(
    n: usize,
    j: usize,
    s: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    skip_min_k: usize,
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
) -> Option<(Vec<RppN2Rank2Entry>, BigRat)> {
    if skip_min_k > n {
        return Some((Vec::new(), BigRat::zero()));
    }
    if j < s + 2 {
        return None;
    }
    if skip_min_k > n - j {
        return Some((Vec::new(), BigRat::zero()));
    }
    let ni = n as i32;
    let ji = j as i32;
    let si = s as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let eight = BigRat::from_int(8);
    let one_m_2g_sq = one.sub(&two.mul(&g)).sq();
    let r_den: i128 = 5000;
    let k_lo = 2.max(skip_min_k);
    let k_hi = n - j;
    let mut entries = Vec::new();
    let mut max_t3w_sq = BigRat::zero();
    let w_hi_f = w_hi.to_f64();
    let prev_fs_f: Vec<f64> = prev_fs.iter().map(|x| x.to_f64()).collect();
    let fj_target_f = fj_target.to_f64();
    let rt_cap_f = r_t3w_sq_cap.map(|x| x.to_f64());

    let lam_cands_pos = [
        BigRat::zero(),
        BigRat::one(),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(3, 8),
        BigRat::from_i128(1, 8),
        BigRat::from_i128(1, 16),
    ];
    let lam_cands_zero = [BigRat::zero()];

    for k_g in k_lo..=k_hi {
        let kgi = k_g as i32;
        let nmk_h = BigRat::from_i128((n - k_g) as i128, 2);
        let kg_h = BigRat::from_i128(k_g as i128, 2);
        let lo_a = half.clone().max(w_lo.sub(&nmk_h));
        let hi_a = kg_h.clone().min(w_hi.clone());
        let lo_b = tail_ge_list_wf_floor(ge_list, n - k_g).max(w_lo.sub(&nmk_h));
        let hi_b = kg_h.min(w_hi.sub(&half));

        let make_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> Option<RppN2CellQ> {
            let lams: &[BigRat] = if cl.is_pos() { &lam_cands_pos } else { &lam_cands_zero };
            let cl_f = cl.to_f64();
            let ch_f = ch.to_f64();
            for lam in lams {
                let lam_f = lam.to_f64();
                let (r1_est, r2_est) = est_r2_r1_f(ni, ji, si, kgi, w_hi_f, case_a, cl_f, ch_f, lam_f, rt_cap_f);
                if r1_est <= 0.0 || r2_est <= 0.0 {
                    continue;
                }
                let a2_est = ((r1_est * r1_est) / (r2_est * r2_est)).min(1.0);
                let lv_est = if lam == &one {
                    lift_aniso1_f(j, 4.0 * r1_est * r1_est, a2_est, &prev_fs_f)
                } else {
                    lift_aniso2_f(j, 4.0 * r1_est * r1_est, a2_est, &prev_fs_f)
                };
                if lv_est < fj_target_f * 0.995 {
                    continue;
                }
                let h_off_s = if lam.is_zero() {
                    one.clone()
                } else {
                    one.add(&lam.sq().mul(&half).div(cl))
                };
                let mut r2_cap = ((one_m_2g_sq.to_f64() / (8.0 * h_off_s.to_f64())).sqrt() * (r_den as f64)).floor() as i128;
                if let Some(cap) = r_t3w_sq_cap {
                    let c_t3w = ((cap.to_f64() / h_off_s.to_f64()).sqrt() * (r_den as f64)).floor() as i128;
                    r2_cap = r2_cap.min(c_t3w);
                }
                if r2_cap < 1 {
                    continue;
                }
                // Fast 1-call path
                let r2_i = r2_cap.min(((r2_est * (r_den as f64)) as i128 - 1).max(1));
                let r1_i = r2_i.min(((r1_est * (r_den as f64)) as i128 - 1).max(1));
                let r2q_f = BigRat::from_i128(r2_i, r_den);
                let r1q_f = BigRat::from_i128(r1_i, r_den);
                let a2_f = snap_alpha_sq(&r1q_f, &r2q_f);
                let c1_f = four.mul(&r1q_f.sq());
                let lift_ok = if lam == &one {
                    lift_aniso1_ge(j, &c1_f, &a2_f, prev_fs, fj_target)
                } else {
                    lift_aniso2_ge(j, &c1_f, &a2_f, prev_fs, fj_target)
                };
                if lift_ok
                    && r_t3w_sq_cap.map_or(true, |cap| r2q_f.sq().mul(&h_off_s) <= *cap)
                    && check_rpp_n2_cell(ni, ji, si, kgi, w_hi, case_a, cl, ch, lam, &a2_f, &r1q_f, &r2q_f)
                {
                    return Some(RppN2CellQ {
                        w_lo: cl.clone(),
                        w_hi: ch.clone(),
                        lam: lam.clone(),
                        alpha_sq: a2_f,
                        r1: r1q_f,
                        r2: r2q_f,
                    });
                }
                // Fallback local exact search
                let r2_start = r2_cap.min(((r2_est * (r_den as f64)) as i128).max(1));
                let zero = BigRat::zero();
                let mut best_r2 = 0i128;
                if check_rpp_n2_cell(
                    ni, ji, si, kgi, w_hi, case_a, cl, ch, lam, &one, &zero, &BigRat::from_i128(r2_start, r_den),
                ) {
                    best_r2 = r2_start;
                } else {
                    let mut lo2 = (r2_start - 10).max(1);
                    if !check_rpp_n2_cell(
                        ni, ji, si, kgi, w_hi, case_a, cl, ch, lam, &one, &zero, &BigRat::from_i128(lo2, r_den),
                    ) {
                        lo2 = 1;
                    }
                    let mut hi2 = r2_start - 1;
                    while lo2 <= hi2 {
                        let mid2 = (lo2 + hi2) / 2;
                        if check_rpp_n2_cell(
                            ni, ji, si, kgi, w_hi, case_a, cl, ch, lam, &one, &zero, &BigRat::from_i128(mid2, r_den),
                        ) {
                            best_r2 = mid2;
                            lo2 = mid2 + 1;
                        } else {
                            hi2 = mid2 - 1;
                        }
                    }
                }
                if best_r2 < 1 {
                    continue;
                }
                let r2q = BigRat::from_i128(best_r2, r_den);
                let w_g_hi = if case_a {
                    ch.clone().min(BigRat::from_i128(kgi as i128, 2).min(w_hi.clone()))
                } else {
                    ch.clone().min(BigRat::from_i128(kgi as i128, 2).min(w_hi.sub(&half)))
                };
                let h_g_up = one.add(&one.sub(lam).sq().mul(&one.sub(&cl.div(w_hi))));
                let rhs_g = two.sub(&BigRat::from_int(2 * (kgi as i128)).mul(&g)).sq();
                let r1_start = best_r2.min(((r1_est * (r_den as f64)) as i128).max(1));
                let mut best_r1 = 0i128;
                let r1_ok = |m1: i128| -> bool {
                    let rq = BigRat::from_i128(m1, r_den);
                    eight.mul(&rq.sq()) <= one_m_2g_sq && check_tang_edge(case_a, kgi, &rq, &w_g_hi, &h_g_up, &rhs_g)
                };
                if r1_ok(r1_start) {
                    best_r1 = r1_start;
                } else {
                    let mut lo1 = (r1_start - 10).max(1);
                    if !r1_ok(lo1) {
                        lo1 = 1;
                    }
                    let mut hi1 = r1_start - 1;
                    while lo1 <= hi1 {
                        let mid1 = (lo1 + hi1) / 2;
                        if r1_ok(mid1) {
                            best_r1 = mid1;
                            lo1 = mid1 + 1;
                        } else {
                            hi1 = mid1 - 1;
                        }
                    }
                }
                if best_r1 < 1 {
                    continue;
                }
                let r1q = BigRat::from_i128(best_r1, r_den);
                let a2 = snap_alpha_sq(&r1q, &r2q);
                let c1 = four.mul(&r1q.sq());
                let lift_ok2 = if lam == &one {
                    lift_aniso1_ge(j, &c1, &a2, prev_fs, fj_target)
                } else {
                    lift_aniso2_ge(j, &c1, &a2, prev_fs, fj_target)
                };
                if !lift_ok2 {
                    continue;
                }
                if let Some(cap) = r_t3w_sq_cap {
                    if r2q.sq().mul(&h_off_s) > *cap {
                        continue;
                    }
                }
                if check_rpp_n2_cell(ni, ji, si, kgi, w_hi, case_a, cl, ch, lam, &a2, &r1q, &r2q) {
                    return Some(RppN2CellQ {
                        w_lo: cl.clone(),
                        w_hi: ch.clone(),
                        lam: lam.clone(),
                        alpha_sq: a2,
                        r1: r1q,
                        r2: r2q,
                    });
                }
            }
            None
        };

        let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> Option<Vec<RppN2CellQ>> {
            if hi_r < lo_r {
                return Some(Vec::new());
            }
            let mut out = Vec::new();
            let p1 = BigRat::from_i128(1, 2000);
            let p2 = BigRat::from_i128(1, 40);
            let mut stack = if lo_r < &p1 && hi_r > &p2 {
                vec![(p2.clone(), hi_r.clone(), 0usize), (p1.clone(), p2, 0), (lo_r.clone(), p1, 0)]
            } else if lo_r < &p1 && hi_r > &p1 {
                vec![(p1.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p1, 0)]
            } else if lo_r < &p2 && hi_r > &p2 {
                vec![(p2.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p2, 0)]
            } else {
                vec![(lo_r.clone(), hi_r.clone(), 0usize)]
            };
            while let Some((cl, ch, depth)) = stack.pop() {
                if let Some(c) = make_cell(case_a, &cl, &ch) {
                    out.push(c);
                    if out.len() > 24 {
                        return None;
                    }
                    continue;
                }
                if depth >= 5 || out.len() + stack.len() >= 24 {
                    return None;
                }
                let mid = cl.add(&ch).div(&two);
                stack.push((mid.clone(), ch, depth + 1));
                stack.push((cl, mid, depth + 1));
            }
            out.sort_by(|a, b| a.w_lo.cmp(&b.w_lo));
            if check_rpp_n2_cover_cells(lo_r, hi_r, &out) {
                Some(out)
            } else {
                None
            }
        };

        let ca = cover(true, &lo_a, &hi_a)?;
        let cb = cover(false, &lo_b, &hi_b)?;
        for c in ca.iter().chain(cb.iter()) {
            let h_os = if c.lam.is_zero() {
                one.clone()
            } else {
                one.add(&c.lam.sq().mul(&half).div(&c.w_lo))
            };
            let v = c.r2.sq().mul(&h_os);
            if v > max_t3w_sq {
                max_t3w_sq = v;
            }
        }
        entries.push(RppN2Rank2Entry {
            k_g,
            cells_a: ca,
            cells_b: cb,
        });
    }
    let rt_out = if max_t3w_sq.is_pos() {
        max_t3w_sq.ceil_sig(6)
    } else {
        BigRat::zero()
    };
    Some((entries, rt_out))
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_rpp_n2_sjm1_wf_row(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
) -> Option<RppN2WfPair> {
    if j < 2 || j > n - 2 {
        return None;
    }
    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let s = j - 1;
    let k_f = n - s;
    let wff = tail_ge_list_wf_floor(ge_list, s);
    let sh = BigRat::from_i128(s as i128, 2);
    let kfh = BigRat::from_i128(k_f as i128, 2);
    let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&sh));
    let hi_a = kfh.clone().min(w_hi.clone());
    let lo_b = wff.max(w_lo.sub(&sh));
    let hi_b = kfh.min(w_hi.sub(&half));
    let r_den: i128 = 5000;
    let one_m_2g_sq_f = one.sub(&two.mul(&g)).sq().to_f64();
    let rhs_f = two.sub(&BigRat::from_int(2 * (k_f as i128)).mul(&g)).sq();
    let lams_iso = [
        BigRat::zero(),
        BigRat::from_i128(1, 8),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 8),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
    ];

    let try_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> Option<RppN2WfCell> {
        for lv in &lams_iso {
            if lv.is_pos() && !cl.is_pos() {
                continue;
            }
            if check_coloop_lambda_tang_cell_skip(ni, ji, s as i32, &g, rq, w_hi, ni + 1, case_a, cl, ch, lv) {
                return Some(RppN2WfCell::Iso {
                    w_lo: cl.clone(),
                    w_hi: ch.clone(),
                    lam: lv.clone(),
                });
            }
        }
        let w_hi_cell = if case_a {
            ch.clone().min(w_hi.clone())
        } else {
            ch.clone().min(w_hi.sub(&half))
        };
        let r1_cap_fj = ((fj_target.to_f64() / 4.0).max(0.0).sqrt() * (r_den as f64)).floor() as i128;
        let r1_cap_bud = ((one_m_2g_sq_f / 8.0).sqrt() * (r_den as f64)).floor() as i128;
        let r1_hi_base = r1_cap_fj.min(r1_cap_bud);
        if r1_hi_base < 1 {
            return None;
        }
        let w_kf = BigRat::from_i128(k_f as i128, 2).min(w_hi_cell);
        // 2. Try aniso1 (lam = 1) when cl > 0
        if cl.is_pos() {
            let r2_max_i = ((one_m_2g_sq_f / (8.0 * (1.0 + 0.5 / cl.to_f64()))).sqrt() * (r_den as f64)).floor() as i128;
            if r2_max_i >= 1 {
                let r2q = BigRat::from_i128(r2_max_i, r_den);
                let (mut lo1, mut hi1, mut best1) = (1i128, r1_hi_base.min(r2_max_i), 0i128);
                while lo1 <= hi1 {
                    let m1 = (lo1 + hi1) / 2;
                    let r1q = BigRat::from_i128(m1, r_den);
                    if check_tang_edge(case_a, k_f as i32, &r1q, &w_kf, &one, &rhs_f) {
                        best1 = m1;
                        lo1 = m1 + 1;
                    } else {
                        hi1 = m1 - 1;
                    }
                }
                if best1 >= 1 {
                    for &mult in &[100i128, 92, 84] {
                        let b1 = ((best1 * mult) / 100).max(1);
                        let r1q = BigRat::from_i128(b1, r_den);
                        let a2 = snap_alpha_sq(&r1q, &r2q);
                        let c1 = four.mul(&r1q.sq());
                        if &c1 <= fj_target && lift_aniso1_ge(j, &c1, &a2, prev_fs, fj_target) {
                            let c = RppN2CellQ {
                                w_lo: cl.clone(),
                                w_hi: ch.clone(),
                                lam: one.clone(),
                                alpha_sq: a2,
                                r1: r1q,
                                r2: r2q.clone(),
                            };
                            if check_rpp_n2_sjm1_aniso1(ni, ji, w_hi, case_a, &c) {
                                return Some(RppN2WfCell::Aniso1(c));
                            }
                        }
                    }
                }
            }
        }
        // 3. Try aniso2 (lam = 0)
        let h_f0 = two.sub(&cl.div(w_hi));
        if h_f0.is_nonneg() {
            let r2_max_i = r1_cap_bud;
            let r2q = BigRat::from_i128(r2_max_i, r_den);
            let (mut lo1, mut hi1, mut best1) = (1i128, r1_hi_base.min(r2_max_i), 0i128);
            while lo1 <= hi1 {
                let m1 = (lo1 + hi1) / 2;
                let r1q = BigRat::from_i128(m1, r_den);
                if check_tang_edge(case_a, k_f as i32, &r1q, &w_kf, &h_f0, &rhs_f) {
                    best1 = m1;
                    lo1 = m1 + 1;
                } else {
                    hi1 = m1 - 1;
                }
            }
            if best1 >= 1 {
                for &mult in &[100i128, 90] {
                    let b1 = ((best1 * mult) / 100).max(1);
                    let r1q = BigRat::from_i128(b1, r_den);
                    let a2 = snap_alpha_sq(&r1q, &r2q);
                    let c1 = four.mul(&r1q.sq());
                    if &c1 <= fj_target && lift_aniso2_ge(j, &c1, &a2, prev_fs, fj_target) {
                        let c = RppN2CellQ {
                            w_lo: cl.clone(),
                            w_hi: ch.clone(),
                            lam: BigRat::zero(),
                            alpha_sq: a2,
                            r1: r1q,
                            r2: r2q.clone(),
                        };
                        if check_rpp_n2_sjm1_aniso2(ni, ji, w_hi, case_a, &c) {
                            return Some(RppN2WfCell::Aniso2(c));
                        }
                    }
                }
            }
        }
        None
    };

    let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> Option<Vec<RppN2WfCell>> {
        if hi_r < lo_r {
            return Some(Vec::new());
        }
        let mut out = Vec::new();
        let p1 = BigRat::from_i128(1, 2000);
        let p2 = BigRat::from_i128(1, 40);
        let mut stack = if lo_r < &p1 && hi_r > &p2 {
            vec![(p2.clone(), hi_r.clone(), 0usize), (p1.clone(), p2, 0), (lo_r.clone(), p1, 0)]
        } else if lo_r < &p1 && hi_r > &p1 {
            vec![(p1.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p1, 0)]
        } else if lo_r < &p2 && hi_r > &p2 {
            vec![(p2.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p2, 0)]
        } else {
            vec![(lo_r.clone(), hi_r.clone(), 0usize)]
        };
        while let Some((cl, ch, depth)) = stack.pop() {
            if let Some(cell) = try_cell(case_a, &cl, &ch) {
                out.push(cell);
                if out.len() > 20 {
                    return None;
                }
                continue;
            }
            if depth >= 5 || out.len() + stack.len() >= 20 {
                return None;
            }
            let mid = cl.add(&ch).div(&two);
            stack.push((mid.clone(), ch, depth + 1));
            stack.push((cl, mid, depth + 1));
        }
        out.sort_by(|a, b| a.w_lo().cmp(b.w_lo()));
        if check_rpp_n2_cover_wf(lo_r, hi_r, &out) {
            Some(out)
        } else {
            None
        }
    };

    let ca = cover(true, &lo_a, &hi_a)?;
    let cb = cover(false, &lo_b, &hi_b)?;
    Some((ca, cb))
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_rpp_n2_sjm2_wf_row(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
) -> Option<(RppN2WfPair, usize, Vec<RppN2Rank2Entry>, BigRat)> {
    if j < 3 || j > n - 2 {
        return None;
    }
    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let s = j - 2;
    let k_f = n - s;
    let ku = (n - j) / 2 + 2;
    let wff = tail_ge_list_wf_floor(ge_list, s);
    let sh = BigRat::from_i128(s as i128, 2);
    let kfh = BigRat::from_i128(k_f as i128, 2);
    let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&sh));
    let hi_a = kfh.clone().min(w_hi.clone());
    let lo_b = wff.max(w_lo.sub(&sh));
    let hi_b = kfh.min(w_hi.sub(&half));
    let r_den: i128 = 5000;
    let one_m_2g_sq_f = one.sub(&two.mul(&g)).sq().to_f64();
    let lams_iso = [
        BigRat::zero(),
        BigRat::from_i128(1, 8),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 8),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
    ];

    let mut sk_cands = vec![n + 1];
    if ku <= n - j {
        for sk in (ku..=(n - j)).rev() {
            sk_cands.push(sk);
        }
    }

    for s2_skip in sk_cands {
        let try_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> Option<RppN2WfCell> {
            for lv in &lams_iso {
                if lv.is_pos() && !cl.is_pos() {
                    continue;
                }
                if check_coloop_lambda_tang_cell_skip(ni, ji, s as i32, &g, rq, w_hi, s2_skip as i32, case_a, cl, ch, lv) {
                    return Some(RppN2WfCell::Iso {
                        w_lo: cl.clone(),
                        w_hi: ch.clone(),
                        lam: lv.clone(),
                    });
                }
            }
            if !cl.is_pos() {
                return None;
            }
            let r1_cap_fj = ((fj_target.to_f64() / 4.0).max(0.0).sqrt() * (r_den as f64)).floor() as i128;
            let r1_cap_bud = ((one_m_2g_sq_f / 8.0).sqrt() * (r_den as f64)).floor() as i128;
            let r2_max_i = ((one_m_2g_sq_f / (8.0 * (1.0 + 0.5 / cl.to_f64()))).sqrt() * (r_den as f64)).floor() as i128;
            let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
            if hi1 < 1 || r2_max_i < 1 {
                return None;
            }
            let r2q = BigRat::from_i128(r2_max_i, r_den);
            let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
            while lo1 <= hi1_cur {
                let m1 = (lo1 + hi1_cur) / 2;
                let r1q = BigRat::from_i128(m1, r_den);
                let c_tst = RppN2CellQ {
                    w_lo: cl.clone(),
                    w_hi: ch.clone(),
                    lam: one.clone(),
                    alpha_sq: one.clone(),
                    r1: r1q,
                    r2: r2q.clone(),
                };
                if check_rpp_n2_sjm2_aniso2_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c_tst) {
                    best1 = m1;
                    lo1 = m1 + 1;
                } else {
                    hi1_cur = m1 - 1;
                }
            }
            if best1 >= 1 {
                for &mult in &[100i128, 90] {
                    let b1 = ((best1 * mult) / 100).max(1);
                    let r1q = BigRat::from_i128(b1, r_den);
                    let a2 = snap_alpha_sq(&r1q, &r2q);
                    let c1 = four.mul(&r1q.sq());
                    if &c1 <= fj_target && lift_aniso2_ge(j, &c1, &a2, prev_fs, fj_target) {
                        let c = RppN2CellQ {
                            w_lo: cl.clone(),
                            w_hi: ch.clone(),
                            lam: one.clone(),
                            alpha_sq: a2,
                            r1: r1q,
                            r2: r2q.clone(),
                        };
                        if check_rpp_n2_sjm2_aniso2_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c) {
                            return Some(RppN2WfCell::Aniso2(c));
                        }
                    }
                }
            }
            None
        };

        let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> Option<Vec<RppN2WfCell>> {
            if hi_r < lo_r {
                return Some(Vec::new());
            }
            let mut out = Vec::new();
            let p1 = BigRat::from_i128(1, 2000);
            let p2 = BigRat::from_i128(1, 40);
            let mut stack = if lo_r < &p1 && hi_r > &p2 {
                vec![(p2.clone(), hi_r.clone(), 0usize), (p1.clone(), p2, 0), (lo_r.clone(), p1, 0)]
            } else if lo_r < &p1 && hi_r > &p1 {
                vec![(p1.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p1, 0)]
            } else if lo_r < &p2 && hi_r > &p2 {
                vec![(p2.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p2, 0)]
            } else {
                vec![(lo_r.clone(), hi_r.clone(), 0usize)]
            };
            while let Some((cl, ch, depth)) = stack.pop() {
                if let Some(cell) = try_cell(case_a, &cl, &ch) {
                    out.push(cell);
                    if out.len() > 20 {
                        return None;
                    }
                    continue;
                }
                if depth >= 5 || out.len() + stack.len() >= 20 {
                    return None;
                }
                let mid = cl.add(&ch).div(&two);
                stack.push((mid.clone(), ch, depth + 1));
                stack.push((cl, mid, depth + 1));
            }
            out.sort_by(|a, b| a.w_lo().cmp(b.w_lo()));
            if check_rpp_n2_cover_wf(lo_r, hi_r, &out) {
                Some(out)
            } else {
                None
            }
        };

        let ca = match cover(true, &lo_a, &hi_a) {
            Some(v) => v,
            None => continue,
        };
        let cb = match cover(false, &lo_b, &hi_b) {
            Some(v) => v,
            None => continue,
        };
        let kr = (
            j,
            s,
            s2_skip,
            prev_fs.to_vec(),
            fj_target.clone(),
            r_t3w_sq_cap.cloned(),
            w_lo.clone(),
            w_hi.clone(),
            ge_list.to_vec(),
        );
        let r2_res = if let Some(v) = sc.r2.get(&kr) {
            v.clone()
        } else {
            let v = synthesize_rpp_n2_rank2_entries(
                n, j, s, w_lo, w_hi, ge_list, prev_fs, s2_skip, fj_target, r_t3w_sq_cap,
            );
            sc.r2.insert(kr, v.clone());
            v
        };
        if let Some((s2_r2, rt_s2)) = r2_res {
            return Some(((ca, cb), s2_skip, s2_r2, rt_s2));
        }
    }
    None
}

#[derive(Default)]
pub struct RppSubCache {
    pub hw_std: FxHashMap<(BigRat, BigRat), Vec<QuarticHWEntryIgnition>>,
    pub hw_tc: FxHashMap<(usize, BigRat, BigRat, BigRat), HashMap<usize, QuarticHWEntryIgnition>>,
    pub ign_b: FxHashMap<(usize, usize, BigRat, BigRat, usize, BigRat, i128), (BigRat, Vec<ColoopRow>)>,
    pub s0: FxHashMap<(usize, BigRat, BigRat, BigRat), Option<usize>>,
    pub s_row: FxHashMap<(usize, usize, BigRat, BigRat, BigRat, BigRat), Option<(ColoopRow, usize)>>,
    pub s1: FxHashMap<(usize, BigRat, Vec<BigRat>, BigRat, BigRat, BigRat, BigRat), Option<RppN2WfPair>>,
    pub s2: FxHashMap<
        (usize, BigRat, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(RppN2WfPair, usize, Vec<RppN2Rank2Entry>, BigRat)>,
    >,
    pub s1_n3: FxHashMap<(usize, BigRat, Vec<BigRat>, BigRat, BigRat, BigRat, BigRat), Option<RppN3WfPair>>,
    pub s2_n3: FxHashMap<
        (usize, BigRat, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(RppN3WfPair, usize, Vec<RppN2Rank2Entry>, BigRat)>,
    >,
    pub r2: FxHashMap<
        (usize, usize, usize, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(Vec<RppN2Rank2Entry>, BigRat)>,
    >,
    // Wave N3-W2 deep caches
    pub s0_deep: FxHashMap<(usize, BigRat, BigRat, BigRat), Option<usize>>,
    pub s_row_deep: FxHashMap<(usize, usize, BigRat, BigRat, BigRat, BigRat), Option<(ColoopRow, usize)>>,
    pub r2_deep: FxHashMap<
        (usize, usize, usize, usize, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(Vec<RppN3Rank2EntryDeep>, BigRat)>,
    >,
    pub r3_deep: FxHashMap<
        (usize, usize, usize, usize, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(Vec<RppN3Rank3EntryDeep>, BigRat)>,
    >,
    pub s2_deep: FxHashMap<
        (usize, BigRat, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(RppN3DeepSjm2Row, BigRat)>,
    >,
    pub s3_deep: FxHashMap<
        (usize, BigRat, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(RppN3DeepSjm3Row, BigRat)>,
    >,
    // Wave N3-W3 dual (s2_skip, s3_skip) caches
    pub s0_w3: FxHashMap<(usize, BigRat, BigRat, BigRat), Option<(usize, usize)>>,
    pub s_row_w3: FxHashMap<(usize, usize, BigRat, BigRat, BigRat, BigRat), Option<(ColoopRow, usize, usize)>>,
    pub s3_w3: FxHashMap<
        (usize, BigRat, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(RppN3DeepSjm3Row, BigRat)>,
    >,
    pub s1_w3: FxHashMap<(usize, BigRat, Vec<BigRat>, BigRat, BigRat, BigRat, BigRat), Option<RppN3WfPair>>,
    pub s2_w3: FxHashMap<
        (usize, BigRat, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(RppN3DeepSjm2Row, BigRat)>,
    >,
    pub r2_w3: FxHashMap<
        (usize, usize, usize, usize, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(Vec<RppN3Rank2EntryDeep>, BigRat)>,
    >,
    // Wave N3-W4 3-step HKZ-3 lift caches
    pub s1_n3_hkz3: FxHashMap<(usize, BigRat, Vec<BigRat>, BigRat, BigRat, BigRat, BigRat), Option<RppN3WfPair>>,
    pub r2_deep_hkz3: FxHashMap<
        (usize, usize, usize, usize, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(Vec<RppN3Rank2EntryDeep>, BigRat)>,
    >,
    pub r3_deep_hkz3: FxHashMap<
        (usize, usize, usize, usize, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(Vec<RppN3Rank3EntryDeep>, BigRat)>,
    >,
    pub s2_deep_hkz3: FxHashMap<
        (usize, BigRat, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(RppN3DeepSjm2Row, BigRat)>,
    >,
    pub s3_deep_hkz3: FxHashMap<
        (usize, BigRat, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>),
        Option<(RppN3DeepSjm3Row, BigRat)>,
    >,
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_rpp_n2_entry(
    n: usize,
    j: usize,
    s_max: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    k_t3w_req: Option<i32>,
    rpp_steps: usize,
    sc: &mut RppSubCache,
) -> (BigRat, QuarticRppN2Entry) {
    let (s_cut_head, wf_cut_head) = ge_list
        .first()
        .map(|(a, b)| (*a, b.clone()))
        .unwrap_or((0, BigRat::zero()));
    let ign_key = (j, s_max, w_lo.clone(), w_hi.clone(), s_cut_head, wf_cut_head.clone(), 10000);
    let (r_ign, rows_ign) = if let Some(v) = sc.ign_b.get(&ign_key) {
        v.clone()
    } else {
        let v = synthesize_rpp_level_tang_bounded(n, j, s_max, s_cut_head, w_lo, w_hi, &wf_cut_head, 10000);
        sc.ign_b.insert(ign_key, v.clone());
        v
    };
    let four = BigRat::from_int(4);
    let mut best_fj = four.mul(&r_ign.sq());
    let mut best_ent = QuarticRppN2Entry::Ign(QuarticRppEntryIgnition {
        j,
        s_max,
        r_rad: r_ign,
        rows: rows_ign,
    });

    if j >= 2 {
        let ni = n as i32;
        let ji = j as i32;
        let g = BigRat::from_i128(1, (n + 1) as i128);
        let half = BigRat::half();
        let two = BigRat::from_int(2);
        let col_rhs = half.sub(&g).sq();
        let r_den: i128 = 5000;
        let ku = (n - j) / 2 + 2;
        let use_s1 = 2 <= j && j - 1 <= s_max;
        let use_s2 = 3 <= j && j - 2 <= s_max;
        let s_dir_f = if use_s1 && use_s2 {
            s_max.min(j - 3)
        } else if use_s1 {
            s_max.min(j - 2)
        } else if use_s2 && s_max < j - 1 {
            s_max.min(j - 3)
        } else {
            s_max.min(j - 1)
        };

        let lim_k_req = k_t3w_req
            .filter(|&k| k > 0)
            .map(|k| t3w_lim_for_k(n, k as usize));
        let pf_vec = prev_fs.to_vec();

        let fj_hi_f = (2.0 * col_rhs.to_f64()).min(best_fj.to_f64() * 2.2);
        if fj_hi_f > best_fj.to_f64() * 1.01 {
            let mut lo_f = best_fj.to_f64();
            let mut hi_f = fj_hi_f;
            for _ in 0..rpp_steps {
                let mid_f = 0.5 * (lo_f + hi_f);
                let mid_q = BigRat::from_i128((mid_f * 1_000_000.0).floor() as i128, 1_000_000);
                if mid_q <= best_fj {
                    lo_f = mid_f;
                    continue;
                }
                let mut rq = BigRat::from_i128((0.5 * mid_q.to_f64().sqrt() * (r_den as f64)).ceil() as i128, r_den);
                if four.mul(&rq.sq()) < mid_q {
                    rq = rq.add(&BigRat::from_i128(1, r_den));
                }
                if two.mul(&rq.sq()) > col_rhs {
                    hi_f = mid_f;
                    continue;
                }
                let rt_cap: Option<BigRat> = if k_t3w_req == Some(-1) {
                    Some(mid_q.mul(&BigRat::from_i128(999, 4000)))
                } else if let Some(ref lk) = lim_k_req {
                    if &mid_q <= lk {
                        Some(lk.mul(&BigRat::from_i128(999, 4000)))
                    } else {
                        None
                    }
                } else {
                    None
                };

                let mut ok_mid = true;
                let mut s1_row: Option<RppN2WfPair> = None;
                if use_s1 {
                    let wff1 = tail_ge_list_wf_floor(ge_list, j - 1);
                    let k1 = (j, rq.clone(), pf_vec.clone(), mid_q.clone(), w_lo.clone(), w_hi.clone(), wff1);
                    let res1 = if let Some(v) = sc.s1.get(&k1) {
                        v.clone()
                    } else {
                        let v = synthesize_rpp_n2_sjm1_wf_row(n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q);
                        sc.s1.insert(k1, v.clone());
                        v
                    };
                    if let Some(r1) = res1 {
                        s1_row = Some(r1);
                    } else {
                        ok_mid = false;
                    }
                }

                let mut s2_row: Option<(RppN2WfPair, usize, Vec<RppN2Rank2Entry>)> = None;
                let mut max_rt = BigRat::zero();
                if ok_mid && use_s2 {
                    let k2 = (j, rq.clone(), pf_vec.clone(), mid_q.clone(), rt_cap.clone(), w_lo.clone(), w_hi.clone(), ge_list.to_vec());
                    let res2 = if let Some(v) = sc.s2.get(&k2) {
                        v.clone()
                    } else {
                        let v = synthesize_rpp_n2_sjm2_wf_row(
                            n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q, rt_cap.as_ref(), sc,
                        );
                        sc.s2.insert(k2, v.clone());
                        v
                    };
                    if let Some((cells, sk, r2, rt)) = res2 {
                        if rt > max_rt {
                            max_rt = rt;
                        }
                        s2_row = Some((cells, sk, r2));
                    } else {
                        ok_mid = false;
                    }
                }

                let mut s0_sk = n + 1;
                let mut s0_r2 = Vec::new();
                if ok_mid {
                    let ck0 = (j, rq.clone(), w_lo.clone(), w_hi.clone());
                    let sk_opt = if let Some(&v) = sc.s0.get(&ck0) {
                        v
                    } else {
                        let mut found = None;
                        if two.mul(&rq.sq()) <= col_rhs {
                            for sk in (ku..=(n - j + 1)).rev() {
                                let sk_eff = if sk > n - j { n + 1 } else { sk };
                                if check_rpp_s0_tang_skip(ni, ji, &g, &rq, w_lo, w_hi, sk_eff as i32) {
                                    found = Some(sk_eff);
                                    break;
                                }
                            }
                        }
                        sc.s0.insert(ck0, found);
                        found
                    };
                    if let Some(sk) = sk_opt {
                        s0_sk = sk;
                        let kr0 = (j, 0usize, sk, pf_vec.clone(), mid_q.clone(), rt_cap.clone(), w_lo.clone(), w_hi.clone(), ge_list.to_vec());
                        let r0_opt = if let Some(v) = sc.r2.get(&kr0) {
                            v.clone()
                        } else {
                            let v = synthesize_rpp_n2_rank2_entries(
                                n, j, 0, w_lo, w_hi, ge_list, prev_fs, sk, &mid_q, rt_cap.as_ref(),
                            );
                            sc.r2.insert(kr0, v.clone());
                            v
                        };
                        if let Some((r2v, rt0)) = r0_opt {
                            if rt0 > max_rt {
                                max_rt = rt0;
                            }
                            s0_r2 = r2v;
                        } else {
                            ok_mid = false;
                        }
                    } else {
                        ok_mid = false;
                    }
                }

                let mut c_rows_full = Vec::new();
                if ok_mid {
                    for s_v in 1..=s_dir_f {
                        let wff = tail_ge_list_wf_floor(ge_list, s_v);
                        let cks = (j, s_v, rq.clone(), w_lo.clone(), w_hi.clone(), wff.clone());
                        let sr_opt = if let Some(v) = sc.s_row.get(&cks) {
                            v.clone()
                        } else {
                            let kf = n - s_v;
                            let svh = BigRat::from_i128(s_v as i128, 2);
                            let kfh = BigRat::from_i128(kf as i128, 2);
                            let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&svh));
                            let hi_a = kfh.clone().min(w_hi.clone());
                            let lo_b = wff.clone().max(w_lo.sub(&svh));
                            let hi_b = kfh.min(w_hi.sub(&half));
                            let mut sk_cands = vec![n + 1];
                            if j >= s_v + 2 && ku <= n - j {
                                for sk in (ku..=(n - j)).rev() {
                                    sk_cands.push(sk);
                                }
                            }
                            let mut res_s = None;
                            for sk_eff in sk_cands {
                                if let Some(ca) = synthesize_wf_partition_skip(
                                    ni, ji, s_v as i32, &g, &rq, w_hi, sk_eff as i32, true, &lo_a, &hi_a, 24,
                                ) {
                                    if let Some(cb) = synthesize_wf_partition_skip(
                                        ni, ji, s_v as i32, &g, &rq, w_hi, sk_eff as i32, false, &lo_b, &hi_b, 24,
                                    ) {
                                        res_s = Some(((ca, cb), sk_eff));
                                        break;
                                    }
                                }
                            }
                            sc.s_row.insert(cks, res_s.clone());
                            res_s
                        };
                        if let Some((row_ab, sk_s)) = sr_opt {
                            let krs = (j, s_v, sk_s, pf_vec.clone(), mid_q.clone(), rt_cap.clone(), w_lo.clone(), w_hi.clone(), ge_list.to_vec());
                            let rs_opt = if let Some(v) = sc.r2.get(&krs) {
                                v.clone()
                            } else {
                                let v = synthesize_rpp_n2_rank2_entries(
                                    n, j, s_v, w_lo, w_hi, ge_list, prev_fs, sk_s, &mid_q, rt_cap.as_ref(),
                                );
                                sc.r2.insert(krs, v.clone());
                                v
                            };
                            if let Some((r2_s, rt_s)) = rs_opt {
                                if rt_s > max_rt {
                                    max_rt = rt_s;
                                }
                                c_rows_full.push((row_ab, sk_s, r2_s));
                            } else {
                                ok_mid = false;
                                break;
                            }
                        } else {
                            ok_mid = false;
                            break;
                        }
                    }
                }

                if ok_mid {
                    best_fj = mid_q;
                    best_ent = QuarticRppN2Entry::AnisoFull {
                        j,
                        s_max,
                        r_rad: rq,
                        r_t3w_sq: max_rt,
                        s0_skip: s0_sk,
                        s0_rank2: s0_r2,
                        coloop_rows: c_rows_full,
                        sjm2_row: s2_row,
                        sjm1_row: s1_row,
                    };
                    lo_f = mid_f;
                } else {
                    hi_f = mid_f;
                }
            }
        }
    }

    (best_fj, best_ent)
}

fn check_rpp_n2_wf_cell_fj(j: usize, fj: &BigRat, prev_fs: &[BigRat], wf: &RppN2WfCell) -> bool {
    match wf {
        RppN2WfCell::Iso { .. } => true,
        RppN2WfCell::Aniso1(c) => {
            let c1 = BigRat::from_int(4).mul(&c.r1.sq());
            fj >= &c1 && lift_aniso1_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
        }
        RppN2WfCell::Aniso2(c) => {
            let c1 = BigRat::from_int(4).mul(&c.r1.sq());
            fj >= &c1 && lift_aniso2_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
        }
    }
}

fn check_rpp_n2_rank2_fj(j: usize, fj: &BigRat, prev_fs: &[BigRat], entries: &[RppN2Rank2Entry]) -> bool {
    let one = BigRat::one();
    let four = BigRat::from_int(4);
    for ent in entries {
        for c in ent.cells_a.iter().chain(ent.cells_b.iter()) {
            let c1 = four.mul(&c.r1.sq());
            let ok = if c.lam == one {
                lift_aniso1_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
            } else {
                lift_aniso2_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
            };
            if !ok {
                return false;
            }
        }
    }
    true
}

pub fn check_rpp_n2_entry_fj_bound(ent: &QuarticRppN2Entry, fj: &BigRat, prev_fs: &[BigRat]) -> bool {
    let r_rad = match ent {
        QuarticRppN2Entry::Ign(e) => &e.r_rad,
        QuarticRppN2Entry::AnisoFull { r_rad, .. } => r_rad,
    };
    if !fj.is_nonneg() || fj > &BigRat::from_int(4).mul(&r_rad.sq()) {
        return false;
    }
    match ent {
        QuarticRppN2Entry::Ign(_) => true,
        QuarticRppN2Entry::AnisoFull {
            j,
            s_max,
            s0_rank2,
            coloop_rows,
            sjm2_row,
            sjm1_row,
            ..
        } => {
            if !check_rpp_n2_rank2_fj(*j, fj, prev_fs, s0_rank2) {
                return false;
            }
            for (_, _, r2_list) in coloop_rows {
                if !check_rpp_n2_rank2_fj(*j, fj, prev_fs, r2_list) {
                    return false;
                }
            }
            if let Some(((ca2, cb2), _, s2_r2)) = sjm2_row {
                if 3 <= *j && *j - 2 <= *s_max {
                    for wf in ca2.iter().chain(cb2.iter()) {
                        if !check_rpp_n2_wf_cell_fj(*j, fj, prev_fs, wf) {
                            return false;
                        }
                    }
                    if !check_rpp_n2_rank2_fj(*j, fj, prev_fs, s2_r2) {
                        return false;
                    }
                }
            }
            if let Some((ca1, cb1)) = sjm1_row {
                if 2 <= *j && *j - 1 <= *s_max {
                    for wf in ca1.iter().chain(cb1.iter()) {
                        if !check_rpp_n2_wf_cell_fj(*j, fj, prev_fs, wf) {
                            return false;
                        }
                    }
                }
            }
            true
        }
    }
}

// ============================================================================
// 5. Wave N3 R++ (`aniso3` at `s = j - 2`, Multi-Level Prefix Coupling)
// ============================================================================

fn check_rpp_n3_cover_wf(lo: &BigRat, hi: &BigRat, cells: &[RppN3WfCell]) -> bool {
    if hi < lo {
        return true;
    }
    if cells.is_empty() {
        return false;
    }
    if cells[0].w_lo() > lo || cells[0].w_lo() > cells[0].w_hi() {
        return false;
    }
    let mut cur = cells[0].w_hi().clone();
    for c in &cells[1..] {
        if c.w_lo() > &cur || c.w_lo() > c.w_hi() {
            return false;
        }
        if c.w_hi() > &cur {
            cur = c.w_hi().clone();
        }
    }
    hi <= &cur
}

/// Exact checker matching `Rank3FlatShiftN3.checkRppN3Sjm2Aniso3SkipQ`.
pub fn check_rpp_n3_sjm2_aniso3_skip(
    n: i32,
    j: i32,
    s2_skip: i32,
    w_hi: &BigRat,
    case_a: bool,
    c: &RppN2CellQ,
) -> bool {
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let s = j - 2;
    let k_f = n - s;
    let k_lim2 = (s2_skip - 1).min(n - j);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let three = BigRat::from_int(3);
    let eight = BigRat::from_int(8);
    let w_hi_cell = if case_a {
        c.w_hi.clone().min(w_hi.clone())
    } else {
        c.w_hi.clone().min(w_hi.sub(&half))
    };
    let h_f0 = three.sub(&c.w_lo.div(w_hi));
    let one_m_2g_sq = one.sub(&two.mul(&g)).sq();
    let r1_sq = c.r1.sq();
    let r2_sq = c.r2.sq();
    if !(3 <= j
        && j <= n - 2
        && c.w_lo.is_nonneg()
        && c.w_lo <= c.w_hi
        && w_hi.is_pos()
        && c.r1.is_nonneg()
        && c.r2.is_nonneg()
        && c.alpha_sq.is_pos()
        && c.alpha_sq <= one
        && c.lam.is_zero()
        && r1_sq <= c.alpha_sq.mul(&r2_sq)
        && eight.mul(&r2_sq) <= one_m_2g_sq
        && eight.mul(&r1_sq) <= one_m_2g_sq
        && h_f0.is_nonneg()
        && BigRat::from_int(2 * (k_lim2 as i128)).mul(&g) <= two
        && BigRat::from_int(2 * (k_f as i128)).mul(&g) <= three)
    {
        return false;
    }
    let wf_cap = BigRat::from_i128(k_f as i128, 2).min(w_hi_cell.clone());
    let rhs_f = three.sub(&BigRat::from_int(2 * (k_f as i128)).mul(&g)).sq();
    if !check_tang_edge(case_a, k_f, &c.r1, &wf_cap, &h_f0, &rhs_f) {
        return false;
    }
    for k in 2..=k_lim2 {
        let wk_cap = BigRat::from_i128(k as i128, 2).min(w_hi_cell.clone());
        let rhs_k = two.sub(&BigRat::from_int(2 * (k as i128)).mul(&g)).sq();
        if !check_tang_edge(case_a, k, &c.r1, &wk_cap, &two, &rhs_k) {
            return false;
        }
        if !check_tang_edge(false, k, &c.r1, &wk_cap, &two, &rhs_k) {
            return false;
        }
    }
    true
}

/// Build a compact `CoupledJ2CellQ` partition certifying `s2_lb <= S_2` via `checkLiftJ2Hkz3CoupledQ` (`R0 = 0`).
pub fn build_coupled_j2_cells(
    f1: &BigRat,
    c2: &BigRat,
    alpha_sq: &BigRat,
    s2_lb: &BigRat,
) -> Option<Vec<CoupledJ2CellQ>> {
    let zero = BigRat::zero();
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let om = one.sub(alpha_sq);
    // Necessary & sufficient check on [1/2, 1]: at p = 1, (3 + 1)/7 = 4/7.
    let upper_lhs = s2_lb.mul(&alpha_sq.add(&om.mul(&BigRat::from_i128(4, 7))));
    if &upper_lhs > c2 {
        return None;
    }
    let mut cells: Vec<CoupledJ2CellQ> = Vec::new();
    let mut cur = zero.clone();
    while cur < half {
        if cells.len() >= 16 {
            return None;
        }
        let mut step = half.sub(&cur);
        let mut found = None;
        for _ in 0..10 {
            let hi = cur.add(&step);
            let lhs = s2_lb.mul(&alpha_sq.add(&om.mul(&one.sub(&cur))));
            let rhs = c2.add(&om.mul(&one.sub(&two.mul(&hi))).mul(f1));
            if lhs <= rhs {
                found = Some(hi);
                break;
            }
            step = step.div(&two);
        }
        let hi = found?;
        cells.push(CoupledJ2CellQ {
            p_lo: cur,
            p_hi: hi.clone(),
            m_hi: zero.clone(),
            u_hi: zero.clone(),
        });
        cur = hi;
    }
    cells.push(CoupledJ2CellQ {
        p_lo: half,
        p_hi: one,
        m_hi: zero.clone(),
        u_hi: zero,
    });
    if check_lift_j2_hkz3_coupled(f1, c2, alpha_sq, &BigRat::zero(), &BigRat::zero(), &BigRat::zero(), s2_lb, &cells) {
        Some(cells)
    } else {
        None
    }
}

/// Build a compact `CoupledD1CellQ` partition certifying `sj_lb <= S_j` via `checkLiftCoupledD1Hkz3Q` (`j >= 2`).
pub fn build_coupled_d1_cells(
    j: usize,
    c1: &BigRat,
    alpha_sq: &BigRat,
    sj_lb: &BigRat,
    prev_fs: &[BigRat],
) -> Option<Vec<CoupledD1CellQ>> {
    build_coupled_d1_cells_mode(j, c1, alpha_sq, sj_lb, prev_fs, false)
}

fn build_coupled_d1_cells_mode(
    j: usize,
    c1: &BigRat,
    alpha_sq: &BigRat,
    sj_lb: &BigRat,
    prev_fs: &[BigRat],
    use_hkz3_n3: bool,
) -> Option<Vec<CoupledD1CellQ>> {
    if j < 2 {
        return None;
    }
    let zero = BigRat::zero();
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let fjm1 = if j - 2 < prev_fs.len() {
        prev_fs[j - 2].clone()
    } else {
        zero.clone()
    };
    let mut cells: Vec<CoupledD1CellQ> = Vec::new();
    // Lower half [0, 1/2]
    let om = one.sub(alpha_sq);
    let mut cur = zero.clone();
    while cur < half {
        if cells.len() >= 14 {
            return None;
        }
        let mut step = half.sub(&cur);
        let mut found = None;
        for _ in 0..10 {
            let hi = cur.add(&step);
            let lhs = sj_lb.mul(&alpha_sq.add(&om.mul(&one.sub(&cur))));
            let rhs = c1.add(&om.mul(&one.sub(&two.mul(&hi))).mul(&fjm1));
            if lhs <= rhs {
                found = Some(hi);
                break;
            }
            step = step.div(&two);
        }
        let hi = found?;
        cells.push(CoupledD1CellQ {
            q_lo: cur,
            q_hi: hi.clone(),
            s_prev_lb: fjm1.clone(),
        });
        cur = hi;
    }
    // Upper half [1/2, 1]
    let mut cur_u = half;
    while cur_u < one {
        if cells.len() >= 24 {
            return None;
        }
        let mut step = one.sub(&cur_u);
        let mut found = None;
        for _ in 0..10 {
            let hi = cur_u.add(&step);
            let cand = CoupledD1CellQ {
                q_lo: cur_u.clone(),
                q_hi: hi.clone(),
                s_prev_lb: fjm1.clone(),
            };
            // Validate this single cell using a temporary cover test via check_lift_coupled_d1_hkz3 logic
            let fjm2 = if j >= 3 && j - 3 < prev_fs.len() { &prev_fs[j - 3] } else { &zero };
            let frac = BigRat::from_int(3).add(&hi).div(&BigRat::from_int(7));
            let mut ok = sj_lb.mul(&alpha_sq.add(&om.mul(&frac))) <= c1.add(&om.mul(&frac).mul(fjm2));
            if ok {
                for a in 0..(j - 2) {
                    let fa = if a == 0 || a - 1 >= prev_fs.len() { &zero } else { &prev_fs[a - 1] };
                    let ca = if use_hkz3_n3 {
                        hkz3_tail_const_n3_big(j - 1 - a)
                    } else {
                        crate::qmath::hkz3_tail_const_big(j - 1 - a)
                    };
                    let q_over_ca = hi.div(&ca);
                    let one_m_qhi = one.sub(&hi);
                    let one_m_qlo = one.sub(&cur_u);
                    let ok_low = || {
                        let lhs = sj_lb.mul(&alpha_sq.add(&om.mul(&one_m_qlo)));
                        let rhs = c1.add(
                            &om.mul(&q_over_ca.mul(fa).add(&one_m_qlo.sub(&q_over_ca).mul(&fjm1))),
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
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                found = Some(cand);
                break;
            }
            step = step.div(&two);
        }
        let cand = found?;
        cur_u = cand.q_hi.clone();
        cells.push(cand);
    }
    let ok_all = if use_hkz3_n3 {
        check_lift_coupled_d1_hkz3_n3(j, c1, alpha_sq, sj_lb, prev_fs, &cells)
    } else {
        check_lift_coupled_d1_hkz3(j, c1, alpha_sq, sj_lb, prev_fs, &cells)
    };
    if ok_all {
        Some(cells)
    } else {
        None
    }
}

/// Build a compact `CoupledJ3D2CellQ` partition certifying `s3_lb <= S_3` via `checkLiftJ3D2CoupledQ` (`j = 3`).
pub fn build_coupled_j3_d2_cells(
    f1: &BigRat,
    c2: &BigRat,
    alpha_sq: &BigRat,
    s3_lb: &BigRat,
) -> Option<Vec<CoupledJ3D2CellQ>> {
    let zero = BigRat::zero();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let om = one.sub(alpha_sq);
    let mut cells: Vec<CoupledJ3D2CellQ> = Vec::new();
    let mut cur = zero;
    while cur < one {
        if cells.len() >= 16 {
            return None;
        }
        let mut step = one.sub(&cur);
        let mut found = None;
        for _ in 0..10 {
            let hi = cur.add(&step);
            let cond1 = s3_lb.mul(&one.sub(&om.mul(&cur).div(&four))) <= *c2
                || *s3_lb <= c2.add(&om.mul(&one.sub(&hi)).mul(f1));
            let cond2 = *s3_lb <= c2.add(&om.mul(&one.sub(&hi.div(&four))).mul(f1));
            if cond1 && cond2 {
                found = Some(hi);
                break;
            }
            step = step.div(&two);
        }
        let hi = found?;
        cells.push(CoupledJ3D2CellQ {
            p_lo: cur,
            p_hi: hi.clone(),
            t0_lb: f1.clone(),
        });
        cur = hi;
    }
    if check_lift_j3_d2_coupled(f1, c2, alpha_sq, s3_lb, &cells) {
        Some(cells)
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_rpp_n3_sjm1_wf_row(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
) -> Option<RppN3WfPair> {
    synthesize_rpp_n3_sjm1_wf_row_mode(n, j, rq, w_lo, w_hi, ge_list, prev_fs, fj_target, false)
}

#[allow(clippy::too_many_arguments)]
fn synthesize_rpp_n3_sjm1_wf_row_mode(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    use_hkz3_n3: bool,
) -> Option<RppN3WfPair> {
    if j < 2 || j > n - 2 {
        return None;
    }
    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let s = j - 1;
    let k_f = n - s;
    let wff = tail_ge_list_wf_floor(ge_list, s);
    let sh = BigRat::from_i128(s as i128, 2);
    let kfh = BigRat::from_i128(k_f as i128, 2);
    let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&sh));
    let hi_a = kfh.clone().min(w_hi.clone());
    let lo_b = wff.max(w_lo.sub(&sh));
    let hi_b = kfh.min(w_hi.sub(&half));
    let r_den: i128 = 5000;
    let one_m_2g_sq_f = one.sub(&two.mul(&g)).sq().to_f64();
    let f1 = prev_fs.first().cloned().unwrap_or_else(BigRat::zero);
    let lams_iso = [
        BigRat::zero(),
        BigRat::from_i128(1, 8),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 8),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
    ];

    let try_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> Option<RppN3WfCell> {
        for lv in &lams_iso {
            if lv.is_pos() && !cl.is_pos() {
                continue;
            }
            if check_coloop_lambda_tang_cell_skip(ni, ji, s as i32, &g, rq, w_hi, (n + 1) as i32, case_a, cl, ch, lv) {
                return Some(RppN3WfCell::Iso {
                    w_lo: cl.clone(),
                    w_hi: ch.clone(),
                    lam: lv.clone(),
                });
            }
        }
        let r1_cap_fj = ((fj_target.to_f64() / 4.0).max(0.0).sqrt() * (r_den as f64)).floor() as i128;
        let r1_cap_bud = ((one_m_2g_sq_f / 8.0).sqrt() * (r_den as f64)).floor() as i128;

        // 1. Try lam = 1, d_1 = 1 (aniso1, aniso1CoupledJ2, aniso1Coupled) when cl > 0
        if cl.is_pos() {
            let r2_max_i = ((one_m_2g_sq_f / (8.0 * (1.0 + 0.5 / cl.to_f64()))).sqrt() * (r_den as f64)).floor() as i128;
            let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
            if hi1 >= 1 && r2_max_i >= 1 {
                let r2q = BigRat::from_i128(r2_max_i, r_den);
                let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
                while lo1 <= hi1_cur {
                    let m1 = (lo1 + hi1_cur) / 2;
                    let r1q = BigRat::from_i128(m1, r_den);
                    let c_tst = RppN2CellQ {
                        w_lo: cl.clone(),
                        w_hi: ch.clone(),
                        lam: one.clone(),
                        alpha_sq: one.clone(),
                        r1: r1q,
                        r2: r2q.clone(),
                    };
                    if check_rpp_n2_sjm1_aniso1(ni, ji, w_hi, case_a, &c_tst) {
                        best1 = m1;
                        lo1 = m1 + 1;
                    } else {
                        hi1_cur = m1 - 1;
                    }
                }
                if best1 >= 1 {
                    let mults_a1: &[i128] = if use_hkz3_n3 {
                        &[100, 90, 80, 70, 60, 50]
                    } else {
                        &[100, 90, 80]
                    };
                    let max_j_coupled = if use_hkz3_n3 { 8 } else { 4 };
                    for &mult in mults_a1 {
                        let b1 = ((best1 * mult) / 100).max(1);
                        let r1q = BigRat::from_i128(b1, r_den);
                        let a2 = snap_alpha_sq(&r1q, &r2q);
                        let c1 = four.mul(&r1q.sq());
                        if &c1 <= fj_target {
                            let c = RppN2CellQ {
                                w_lo: cl.clone(),
                                w_hi: ch.clone(),
                                lam: one.clone(),
                                alpha_sq: a2.clone(),
                                r1: r1q,
                                r2: r2q.clone(),
                            };
                            if check_rpp_n2_sjm1_aniso1(ni, ji, w_hi, case_a, &c) {
                                let l1_ok = if use_hkz3_n3 {
                                    lift_aniso1_n3_ge(j, &c1, &a2, prev_fs, fj_target)
                                } else {
                                    lift_aniso1_ge(j, &c1, &a2, prev_fs, fj_target)
                                };
                                if l1_ok {
                                    return Some(RppN3WfCell::Aniso1(c));
                                }
                                if j == 2 {
                                    if let Some(cells) = build_coupled_j2_cells(&f1, &c1, &a2, fj_target) {
                                        return Some(RppN3WfCell::Aniso1CoupledJ2 {
                                            c,
                                            a1: BigRat::zero(),
                                            b1: BigRat::zero(),
                                            cells,
                                        });
                                    }
                                } else if j <= max_j_coupled {
                                    if let Some(cells) = build_coupled_d1_cells_mode(j, &c1, &a2, fj_target, prev_fs, use_hkz3_n3) {
                                        return Some(RppN3WfCell::Aniso1Coupled { c, cells });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // 2. Try lam = 0, d_1 = 2 (aniso2, aniso2CoupledJ3) — works even at cl == 0!
        let r2_max_i = r1_cap_bud;
        let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
        if hi1 >= 1 && r2_max_i >= 1 {
            let r2q = BigRat::from_i128(r2_max_i, r_den);
            let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
            while lo1 <= hi1_cur {
                let m1 = (lo1 + hi1_cur) / 2;
                let r1q = BigRat::from_i128(m1, r_den);
                let c_tst = RppN2CellQ {
                    w_lo: cl.clone(),
                    w_hi: ch.clone(),
                    lam: BigRat::zero(),
                    alpha_sq: one.clone(),
                    r1: r1q,
                    r2: r2q.clone(),
                };
                if check_rpp_n2_sjm1_aniso2(ni, ji, w_hi, case_a, &c_tst) {
                    best1 = m1;
                    lo1 = m1 + 1;
                } else {
                    hi1_cur = m1 - 1;
                }
            }
            if best1 >= 1 {
                let mults_a2: &[i128] = if use_hkz3_n3 {
                    &[100, 90, 80, 70, 60]
                } else {
                    &[100, 90, 80]
                };
                for &mult in mults_a2 {
                    let b1 = ((best1 * mult) / 100).max(1);
                    let r1q = BigRat::from_i128(b1, r_den);
                    let a2 = snap_alpha_sq(&r1q, &r2q);
                    let c1 = four.mul(&r1q.sq());
                    if &c1 <= fj_target {
                        let c = RppN2CellQ {
                            w_lo: cl.clone(),
                            w_hi: ch.clone(),
                            lam: BigRat::zero(),
                            alpha_sq: a2.clone(),
                            r1: r1q,
                            r2: r2q.clone(),
                        };
                        if check_rpp_n2_sjm1_aniso2(ni, ji, w_hi, case_a, &c) {
                            let l2_ok = if use_hkz3_n3 {
                                lift_aniso2_n3_ge(j, &c1, &a2, prev_fs, fj_target)
                            } else {
                                lift_aniso2_ge(j, &c1, &a2, prev_fs, fj_target)
                            };
                            if l2_ok {
                                return Some(RppN3WfCell::Aniso2(c));
                            }
                            if j == 3 {
                                if let Some(cells) = build_coupled_j3_d2_cells(&f1, &c1, &a2, fj_target) {
                                    return Some(RppN3WfCell::Aniso2CoupledJ3 { c, cells });
                                }
                            }
                        }
                    }
                }
            }
        }
        None
    };

    let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> Option<Vec<RppN3WfCell>> {
        if hi_r < lo_r {
            return Some(Vec::new());
        }
        let mut out = Vec::new();
        let max_cells = if use_hkz3_n3 { 24 } else { 20 };
        let mut stack: Vec<(BigRat, BigRat, usize)> = if use_hkz3_n3 {
            let knots = [
                BigRat::from_i128(1, 2000),
                BigRat::from_i128(1, 200),
                BigRat::from_i128(1, 40),
                BigRat::from_i128(1, 10),
            ];
            let mut pts = vec![lo_r.clone()];
            for kp in &knots {
                if kp > lo_r && kp < hi_r {
                    pts.push(kp.clone());
                }
            }
            pts.push(hi_r.clone());
            pts.windows(2)
                .rev()
                .map(|w| (w[0].clone(), w[1].clone(), 0usize))
                .collect()
        } else {
            let p1 = BigRat::from_i128(1, 2000);
            let p2 = BigRat::from_i128(1, 40);
            if lo_r < &p1 && hi_r > &p2 {
                vec![(p2.clone(), hi_r.clone(), 0usize), (p1.clone(), p2, 0), (lo_r.clone(), p1, 0)]
            } else if lo_r < &p1 && hi_r > &p1 {
                vec![(p1.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p1, 0)]
            } else if lo_r < &p2 && hi_r > &p2 {
                vec![(p2.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p2, 0)]
            } else {
                vec![(lo_r.clone(), hi_r.clone(), 0usize)]
            }
        };
        while let Some((cl, ch, depth)) = stack.pop() {
            if let Some(cell) = try_cell(case_a, &cl, &ch) {
                out.push(cell);
                if out.len() > max_cells {
                    return None;
                }
                continue;
            }
            if depth >= 5 || out.len() + stack.len() >= max_cells {
                return None;
            }
            let mid = cl.add(&ch).div(&two);
            stack.push((mid.clone(), ch, depth + 1));
            stack.push((cl, mid, depth + 1));
        }
        out.sort_by(|a, b| a.w_lo().cmp(b.w_lo()));
        if check_rpp_n3_cover_wf(lo_r, hi_r, &out) {
            Some(out)
        } else {
            None
        }
    };

    let ca = cover(true, &lo_a, &hi_a)?;
    let cb = cover(false, &lo_b, &hi_b)?;
    Some((ca, cb))
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_rpp_n3_sjm2_wf_row(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
) -> Option<(RppN3WfPair, usize, Vec<RppN2Rank2Entry>, BigRat)> {
    if j < 3 || j > n - 2 {
        return None;
    }
    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let s = j - 2;
    let k_f = n - s;
    let ku = (n - j) / 2 + 2;
    let wff = tail_ge_list_wf_floor(ge_list, s);
    let sh = BigRat::from_i128(s as i128, 2);
    let kfh = BigRat::from_i128(k_f as i128, 2);
    let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&sh));
    let hi_a = kfh.clone().min(w_hi.clone());
    let lo_b = wff.max(w_lo.sub(&sh));
    let hi_b = kfh.min(w_hi.sub(&half));
    let r_den: i128 = 5000;
    let one_m_2g_sq_f = one.sub(&two.mul(&g)).sq().to_f64();
    let f1 = prev_fs.first().cloned().unwrap_or_else(BigRat::zero);
    let lams_iso = [
        BigRat::zero(),
        BigRat::from_i128(1, 8),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 8),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
    ];

    let mut sk_cands = vec![n + 1];
    if ku <= n - j {
        for sk in (ku..=(n - j)).rev() {
            sk_cands.push(sk);
        }
    }

    for s2_skip in sk_cands {
        let try_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> Option<RppN3WfCell> {
            for lv in &lams_iso {
                if lv.is_pos() && !cl.is_pos() {
                    continue;
                }
                if check_coloop_lambda_tang_cell_skip(ni, ji, s as i32, &g, rq, w_hi, s2_skip as i32, case_a, cl, ch, lv) {
                    return Some(RppN3WfCell::Iso {
                        w_lo: cl.clone(),
                        w_hi: ch.clone(),
                        lam: lv.clone(),
                    });
                }
            }
            let r1_cap_fj = ((fj_target.to_f64() / 4.0).max(0.0).sqrt() * (r_den as f64)).floor() as i128;
            let r1_cap_bud = ((one_m_2g_sq_f / 8.0).sqrt() * (r_den as f64)).floor() as i128;

            // 1. Try lam = 1, d_1 = 2 (aniso2, aniso2CoupledJ3) when cl > 0
            if cl.is_pos() {
                let r2_max_i = ((one_m_2g_sq_f / (8.0 * (1.0 + 0.5 / cl.to_f64()))).sqrt() * (r_den as f64)).floor() as i128;
                let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
                if hi1 >= 1 && r2_max_i >= 1 {
                    let r2q = BigRat::from_i128(r2_max_i, r_den);
                    let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
                    while lo1 <= hi1_cur {
                        let m1 = (lo1 + hi1_cur) / 2;
                        let r1q = BigRat::from_i128(m1, r_den);
                        let c_tst = RppN2CellQ {
                            w_lo: cl.clone(),
                            w_hi: ch.clone(),
                            lam: one.clone(),
                            alpha_sq: one.clone(),
                            r1: r1q,
                            r2: r2q.clone(),
                        };
                        if check_rpp_n2_sjm2_aniso2_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c_tst) {
                            best1 = m1;
                            lo1 = m1 + 1;
                        } else {
                            hi1_cur = m1 - 1;
                        }
                    }
                    if best1 >= 1 {
                        for &mult in &[100i128, 90] {
                            let b1 = ((best1 * mult) / 100).max(1);
                            let r1q = BigRat::from_i128(b1, r_den);
                            let a2 = snap_alpha_sq(&r1q, &r2q);
                            let c1 = four.mul(&r1q.sq());
                            if &c1 <= fj_target {
                                let c = RppN2CellQ {
                                    w_lo: cl.clone(),
                                    w_hi: ch.clone(),
                                    lam: one.clone(),
                                    alpha_sq: a2.clone(),
                                    r1: r1q,
                                    r2: r2q.clone(),
                                };
                                if check_rpp_n2_sjm2_aniso2_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c) {
                                    if lift_aniso2_ge(j, &c1, &a2, prev_fs, fj_target) {
                                        return Some(RppN3WfCell::Aniso2(c));
                                    }
                                    if j == 3 {
                                        if let Some(cells) = build_coupled_j3_d2_cells(&f1, &c1, &a2, fj_target) {
                                            return Some(RppN3WfCell::Aniso2CoupledJ3 { c, cells });
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // 2. Wave N3 Track #3a: lam = 0, d_1 = 3 (aniso3) — works even at cl == 0 with ZERO 1/W_F blowup!
            let r2_max_i = r1_cap_bud;
            let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
            if hi1 >= 1 && r2_max_i >= 1 {
                let r2q = BigRat::from_i128(r2_max_i, r_den);
                let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
                while lo1 <= hi1_cur {
                    let m1 = (lo1 + hi1_cur) / 2;
                    let r1q = BigRat::from_i128(m1, r_den);
                    let c_tst = RppN2CellQ {
                        w_lo: cl.clone(),
                        w_hi: ch.clone(),
                        lam: BigRat::zero(),
                        alpha_sq: one.clone(),
                        r1: r1q,
                        r2: r2q.clone(),
                    };
                    if check_rpp_n3_sjm2_aniso3_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c_tst) {
                        best1 = m1;
                        lo1 = m1 + 1;
                    } else {
                        hi1_cur = m1 - 1;
                    }
                }
                if best1 >= 1 {
                    for &mult in &[100i128, 90, 80] {
                        let b1 = ((best1 * mult) / 100).max(1);
                        let r1q = BigRat::from_i128(b1, r_den);
                        let a2 = snap_alpha_sq(&r1q, &r2q);
                        let c3 = four.mul(&r1q.sq());
                        if &c3 <= fj_target && lift_aniso3_ge(j, &c3, &a2, prev_fs, fj_target) {
                            let c = RppN2CellQ {
                                w_lo: cl.clone(),
                                w_hi: ch.clone(),
                                lam: BigRat::zero(),
                                alpha_sq: a2,
                                r1: r1q,
                                r2: r2q.clone(),
                            };
                            if check_rpp_n3_sjm2_aniso3_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c) {
                                return Some(RppN3WfCell::Aniso3(c));
                            }
                        }
                    }
                }
            }
            None
        };

        let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> Option<Vec<RppN3WfCell>> {
            if hi_r < lo_r {
                return Some(Vec::new());
            }
            let mut out = Vec::new();
            let p1 = BigRat::from_i128(1, 2000);
            let p2 = BigRat::from_i128(1, 40);
            let mut stack = if lo_r < &p1 && hi_r > &p2 {
                vec![(p2.clone(), hi_r.clone(), 0usize), (p1.clone(), p2, 0), (lo_r.clone(), p1, 0)]
            } else if lo_r < &p1 && hi_r > &p1 {
                vec![(p1.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p1, 0)]
            } else if lo_r < &p2 && hi_r > &p2 {
                vec![(p2.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p2, 0)]
            } else {
                vec![(lo_r.clone(), hi_r.clone(), 0usize)]
            };
            while let Some((cl, ch, depth)) = stack.pop() {
                if let Some(cell) = try_cell(case_a, &cl, &ch) {
                    out.push(cell);
                    if out.len() > 20 {
                        return None;
                    }
                    continue;
                }
                if depth >= 5 || out.len() + stack.len() >= 20 {
                    return None;
                }
                let mid = cl.add(&ch).div(&two);
                stack.push((mid.clone(), ch, depth + 1));
                stack.push((cl, mid, depth + 1));
            }
            out.sort_by(|a, b| a.w_lo().cmp(b.w_lo()));
            if check_rpp_n3_cover_wf(lo_r, hi_r, &out) {
                Some(out)
            } else {
                None
            }
        };

        let ca = match cover(true, &lo_a, &hi_a) {
            Some(v) => v,
            None => continue,
        };
        let cb = match cover(false, &lo_b, &hi_b) {
            Some(v) => v,
            None => continue,
        };
        let kr = (
            j,
            s,
            s2_skip,
            prev_fs.to_vec(),
            fj_target.clone(),
            r_t3w_sq_cap.cloned(),
            w_lo.clone(),
            w_hi.clone(),
            ge_list.to_vec(),
        );
        let r2_res = if let Some(v) = sc.r2.get(&kr) {
            v.clone()
        } else {
            let v = synthesize_rpp_n2_rank2_entries(
                n, j, s, w_lo, w_hi, ge_list, prev_fs, s2_skip, fj_target, r_t3w_sq_cap,
            );
            sc.r2.insert(kr, v.clone());
            v
        };
        if let Some((s2_r2, rt_s2)) = r2_res {
            return Some(((ca, cb), s2_skip, s2_r2, rt_s2));
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_rpp_n3_entry(
    n: usize,
    j: usize,
    s_max: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    k_t3w_req: Option<i32>,
    rpp_steps: usize,
    sc: &mut RppSubCache,
) -> (BigRat, QuarticRppN3Entry) {
    let (s_cut_head, wf_cut_head) = ge_list
        .first()
        .map(|(a, b)| (*a, b.clone()))
        .unwrap_or((0, BigRat::zero()));
    let ign_key = (j, s_max, w_lo.clone(), w_hi.clone(), s_cut_head, wf_cut_head.clone(), 10000);
    let (r_ign, rows_ign) = if let Some(v) = sc.ign_b.get(&ign_key) {
        v.clone()
    } else {
        let v = synthesize_rpp_level_tang_bounded(n, j, s_max, s_cut_head, w_lo, w_hi, &wf_cut_head, 10000);
        sc.ign_b.insert(ign_key, v.clone());
        v
    };
    let four = BigRat::from_int(4);
    let mut best_fj = four.mul(&r_ign.sq());
    let mut best_ent = QuarticRppN3Entry::Ign(QuarticRppEntryIgnition {
        j,
        s_max,
        r_rad: r_ign,
        rows: rows_ign,
    });

    if j >= 2 {
        let ni = n as i32;
        let ji = j as i32;
        let g = BigRat::from_i128(1, (n + 1) as i128);
        let half = BigRat::half();
        let two = BigRat::from_int(2);
        let col_rhs = half.sub(&g).sq();
        let r_den: i128 = 5000;
        let ku = (n - j) / 2 + 2;
        let use_s1 = 2 <= j && j - 1 <= s_max;
        let use_s2 = 3 <= j && j - 2 <= s_max;
        let s_dir_f = if use_s1 && use_s2 {
            s_max.min(j - 3)
        } else if use_s1 {
            s_max.min(j - 2)
        } else if use_s2 && s_max < j - 1 {
            s_max.min(j - 3)
        } else {
            s_max.min(j - 1)
        };

        let lim_k_req = k_t3w_req
            .filter(|&k| k > 0)
            .map(|k| t3w_lim_for_k(n, k as usize));
        let pf_vec = prev_fs.to_vec();

        let fj_hi_f = (2.0 * col_rhs.to_f64()).min(best_fj.to_f64() * 2.5);
        if fj_hi_f > best_fj.to_f64() * 1.01 {
            let mut lo_f = best_fj.to_f64();
            let mut hi_f = fj_hi_f;
            for _ in 0..rpp_steps {
                let mid_f = 0.5 * (lo_f + hi_f);
                let mid_q = BigRat::from_i128((mid_f * 1_000_000.0).floor() as i128, 1_000_000);
                if mid_q <= best_fj {
                    lo_f = mid_f;
                    continue;
                }
                let mut rq = BigRat::from_i128((0.5 * mid_q.to_f64().sqrt() * (r_den as f64)).ceil() as i128, r_den);
                if four.mul(&rq.sq()) < mid_q {
                    rq = rq.add(&BigRat::from_i128(1, r_den));
                }
                if two.mul(&rq.sq()) > col_rhs {
                    hi_f = mid_f;
                    continue;
                }
                let rt_cap: Option<BigRat> = if k_t3w_req == Some(-1) {
                    Some(mid_q.mul(&BigRat::from_i128(999, 4000)))
                } else if let Some(ref lk) = lim_k_req {
                    if &mid_q <= lk {
                        Some(lk.mul(&BigRat::from_i128(999, 4000)))
                    } else {
                        None
                    }
                } else {
                    None
                };

                let mut ok_mid = true;
                let mut s1_row: Option<RppN3WfPair> = None;
                if use_s1 {
                    let wff1 = tail_ge_list_wf_floor(ge_list, j - 1);
                    let k1 = (j, rq.clone(), pf_vec.clone(), mid_q.clone(), w_lo.clone(), w_hi.clone(), wff1);
                    let res1 = if let Some(v) = sc.s1_n3.get(&k1) {
                        v.clone()
                    } else {
                        let v = synthesize_rpp_n3_sjm1_wf_row(n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q);
                        sc.s1_n3.insert(k1, v.clone());
                        v
                    };
                    if let Some(r1) = res1 {
                        s1_row = Some(r1);
                    } else {
                        ok_mid = false;
                    }
                }

                let mut s2_row: Option<(RppN3WfPair, usize, Vec<RppN2Rank2Entry>)> = None;
                let mut max_rt = BigRat::zero();
                if ok_mid && use_s2 {
                    let k2 = (j, rq.clone(), pf_vec.clone(), mid_q.clone(), rt_cap.clone(), w_lo.clone(), w_hi.clone(), ge_list.to_vec());
                    let res2 = if let Some(v) = sc.s2_n3.get(&k2) {
                        v.clone()
                    } else {
                        let v = synthesize_rpp_n3_sjm2_wf_row(
                            n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q, rt_cap.as_ref(), sc,
                        );
                        sc.s2_n3.insert(k2, v.clone());
                        v
                    };
                    if let Some((cells, sk, r2, rt)) = res2 {
                        if rt > max_rt {
                            max_rt = rt;
                        }
                        s2_row = Some((cells, sk, r2));
                    } else {
                        ok_mid = false;
                    }
                }

                let mut s0_sk = n + 1;
                let mut s0_r2 = Vec::new();
                if ok_mid {
                    let ck0 = (j, rq.clone(), w_lo.clone(), w_hi.clone());
                    let sk_opt = if let Some(&v) = sc.s0.get(&ck0) {
                        v
                    } else {
                        let mut found = None;
                        if two.mul(&rq.sq()) <= col_rhs {
                            for sk in (ku..=(n - j + 1)).rev() {
                                let sk_eff = if sk > n - j { n + 1 } else { sk };
                                if check_rpp_s0_tang_skip(ni, ji, &g, &rq, w_lo, w_hi, sk_eff as i32) {
                                    found = Some(sk_eff);
                                    break;
                                }
                            }
                        }
                        sc.s0.insert(ck0, found);
                        found
                    };
                    if let Some(sk) = sk_opt {
                        s0_sk = sk;
                        let kr0 = (j, 0usize, sk, pf_vec.clone(), mid_q.clone(), rt_cap.clone(), w_lo.clone(), w_hi.clone(), ge_list.to_vec());
                        let r0_opt = if let Some(v) = sc.r2.get(&kr0) {
                            v.clone()
                        } else {
                            let v = synthesize_rpp_n2_rank2_entries(
                                n, j, 0, w_lo, w_hi, ge_list, prev_fs, sk, &mid_q, rt_cap.as_ref(),
                            );
                            sc.r2.insert(kr0, v.clone());
                            v
                        };
                        if let Some((r2v, rt0)) = r0_opt {
                            if rt0 > max_rt {
                                max_rt = rt0;
                            }
                            s0_r2 = r2v;
                        } else {
                            ok_mid = false;
                        }
                    } else {
                        ok_mid = false;
                    }
                }

                let mut c_rows_full = Vec::new();
                if ok_mid {
                    for s_v in 1..=s_dir_f {
                        let wff = tail_ge_list_wf_floor(ge_list, s_v);
                        let cks = (j, s_v, rq.clone(), w_lo.clone(), w_hi.clone(), wff.clone());
                        let sr_opt = if let Some(v) = sc.s_row.get(&cks) {
                            v.clone()
                        } else {
                            let kf = n - s_v;
                            let svh = BigRat::from_i128(s_v as i128, 2);
                            let kfh = BigRat::from_i128(kf as i128, 2);
                            let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&svh));
                            let hi_a = kfh.clone().min(w_hi.clone());
                            let lo_b = wff.clone().max(w_lo.sub(&svh));
                            let hi_b = kfh.min(w_hi.sub(&half));
                            let mut sk_cands = vec![n + 1];
                            if j >= s_v + 2 && ku <= n - j {
                                for sk in (ku..=(n - j)).rev() {
                                    sk_cands.push(sk);
                                }
                            }
                            let mut res_s = None;
                            for sk_eff in sk_cands {
                                if let Some(ca) = synthesize_wf_partition_skip(
                                    ni, ji, s_v as i32, &g, &rq, w_hi, sk_eff as i32, true, &lo_a, &hi_a, 24,
                                ) {
                                    if let Some(cb) = synthesize_wf_partition_skip(
                                        ni, ji, s_v as i32, &g, &rq, w_hi, sk_eff as i32, false, &lo_b, &hi_b, 24,
                                    ) {
                                        res_s = Some(((ca, cb), sk_eff));
                                        break;
                                    }
                                }
                            }
                            sc.s_row.insert(cks, res_s.clone());
                            res_s
                        };
                        if let Some((row_ab, sk_s)) = sr_opt {
                            let krs = (j, s_v, sk_s, pf_vec.clone(), mid_q.clone(), rt_cap.clone(), w_lo.clone(), w_hi.clone(), ge_list.to_vec());
                            let rs_opt = if let Some(v) = sc.r2.get(&krs) {
                                v.clone()
                            } else {
                                let v = synthesize_rpp_n2_rank2_entries(
                                    n, j, s_v, w_lo, w_hi, ge_list, prev_fs, sk_s, &mid_q, rt_cap.as_ref(),
                                );
                                sc.r2.insert(krs, v.clone());
                                v
                            };
                            if let Some((r2_s, rt_s)) = rs_opt {
                                if rt_s > max_rt {
                                    max_rt = rt_s;
                                }
                                c_rows_full.push((row_ab, sk_s, r2_s));
                            } else {
                                ok_mid = false;
                                break;
                            }
                        } else {
                            ok_mid = false;
                            break;
                        }
                    }
                }

                if ok_mid {
                    best_fj = mid_q;
                    best_ent = QuarticRppN3Entry::AnisoN3 {
                        j,
                        s_max,
                        r_rad: rq,
                        r_t3w_sq: max_rt,
                        s0_skip: s0_sk,
                        s0_rank2: s0_r2,
                        coloop_rows: c_rows_full,
                        sjm2_row: s2_row,
                        sjm1_row: s1_row,
                    };
                    lo_f = mid_f;
                } else {
                    hi_f = mid_f;
                }
            }
        }
    }
    (best_fj, best_ent)
}

fn check_rpp_n3_wf_cell_fj(j: usize, fj: &BigRat, prev_fs: &[BigRat], wf: &RppN3WfCell) -> bool {
    let four = BigRat::from_int(4);
    match wf {
        RppN3WfCell::Iso { .. } => true,
        RppN3WfCell::Aniso1(c) => {
            let c1 = four.mul(&c.r1.sq());
            fj >= &c1 && lift_aniso1_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
        }
        RppN3WfCell::Aniso2(c) => {
            let c1 = four.mul(&c.r1.sq());
            fj >= &c1 && lift_aniso2_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
        }
        RppN3WfCell::Aniso3(c) => {
            let c3 = four.mul(&c.r1.sq());
            fj >= &c3 && lift_aniso3_ge(j, &c3, &c.alpha_sq, prev_fs, fj)
        }
        RppN3WfCell::Aniso1Coupled { c, cells } => {
            let c1 = four.mul(&c.r1.sq());
            let fjm1 = if j >= 2 && j - 2 < prev_fs.len() {
                prev_fs[j - 2].clone()
            } else {
                BigRat::zero()
            };
            j >= 2
                && fj >= &c1
                && cells.iter().all(|cl| cl.s_prev_lb <= fjm1)
                && check_lift_coupled_d1_hkz3(j, &c1, &c.alpha_sq, fj, prev_fs, cells)
        }
        RppN3WfCell::Aniso1CoupledJ2 { c, a1, b1, cells } => {
            let c1 = four.mul(&c.r1.sq());
            let f1 = prev_fs.first().cloned().unwrap_or_else(BigRat::zero);
            j == 2
                && fj >= &c1
                && check_lift_j2_hkz3_coupled(&f1, &c1, &c.alpha_sq, a1, b1, &BigRat::zero(), fj, cells)
        }
        RppN3WfCell::Aniso2CoupledJ3 { c, cells } => {
            let c1 = four.mul(&c.r1.sq());
            let f1 = prev_fs.first().cloned().unwrap_or_else(BigRat::zero);
            j == 3
                && fj >= &c1
                && cells.iter().all(|cl| cl.t0_lb <= f1)
                && check_lift_j3_d2_coupled(&f1, &c1, &c.alpha_sq, fj, cells)
        }
    }
}

pub fn check_rpp_n3_entry_fj_bound(ent: &QuarticRppN3Entry, fj: &BigRat, prev_fs: &[BigRat]) -> bool {
    match ent {
        QuarticRppN3Entry::Ign(e) => fj.is_nonneg() && fj <= &BigRat::from_int(4).mul(&e.r_rad.sq()),
        QuarticRppN3Entry::N2(e) => check_rpp_n2_entry_fj_bound(e, fj, prev_fs),
        QuarticRppN3Entry::AnisoN3 {
            j,
            s_max,
            r_rad,
            s0_rank2,
            coloop_rows,
            sjm2_row,
            sjm1_row,
            ..
        } => {
            if !fj.is_nonneg() || fj > &BigRat::from_int(4).mul(&r_rad.sq()) {
                return false;
            }
            if !check_rpp_n2_rank2_fj(*j, fj, prev_fs, s0_rank2) {
                return false;
            }
            for (_, _, r2_list) in coloop_rows {
                if !check_rpp_n2_rank2_fj(*j, fj, prev_fs, r2_list) {
                    return false;
                }
            }
            if let Some(((ca2, cb2), _, s2_r2)) = sjm2_row {
                if 3 <= *j && *j - 2 <= *s_max {
                    for wf in ca2.iter().chain(cb2.iter()) {
                        if !check_rpp_n3_wf_cell_fj(*j, fj, prev_fs, wf) {
                            return false;
                        }
                    }
                    if !check_rpp_n2_rank2_fj(*j, fj, prev_fs, s2_r2) {
                        return false;
                    }
                }
            }
            if let Some((ca1, cb1)) = sjm1_row {
                if 2 <= *j && *j - 1 <= *s_max {
                    for wf in ca1.iter().chain(cb1.iter()) {
                        if !check_rpp_n3_wf_cell_fj(*j, fj, prev_fs, wf) {
                            return false;
                        }
                    }
                }
            }
            true
        }
    }
}

// ============================================================================
// 6. Wave N3-W2 Deep Rank-3 R++ (`anisoN3Deep`, `s = j - 3`, Sharp Rank-2/Rank-3)
// ============================================================================

fn check_cover_generic<T, FLo, FHi>(lo: &BigRat, hi: &BigRat, cells: &[T], get_lo: FLo, get_hi: FHi) -> bool
where
    FLo: Fn(&T) -> &BigRat,
    FHi: Fn(&T) -> &BigRat,
{
    if hi < lo {
        return true;
    }
    if cells.is_empty() {
        return false;
    }
    if get_lo(&cells[0]) > lo || get_lo(&cells[0]) > get_hi(&cells[0]) {
        return false;
    }
    let mut cur = get_hi(&cells[0]).clone();
    for c in &cells[1..] {
        if get_lo(c) > &cur || get_lo(c) > get_hi(c) {
            return false;
        }
        if get_hi(c) > &cur {
            cur = get_hi(c).clone();
        }
    }
    hi <= &cur
}

#[allow(clippy::too_many_arguments, dead_code)]
pub fn synthesize_rpp_n3_rank2_deep_entries(
    n: usize,
    j: usize,
    s: usize,
    s3_skip: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    skip_min_k: usize,
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
) -> Option<(Vec<RppN3Rank2EntryDeep>, BigRat)> {
    synthesize_rpp_n3_rank2_deep_entries_mode(
        n, j, s, s3_skip, w_lo, w_hi, ge_list, prev_fs, skip_min_k, fj_target, r_t3w_sq_cap, false,
    )
}

#[allow(clippy::too_many_arguments)]
fn synthesize_rpp_n3_rank2_deep_entries_mode(
    n: usize,
    j: usize,
    s: usize,
    s3_skip: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    skip_min_k: usize,
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    use_hkz3_n3: bool,
) -> Option<(Vec<RppN3Rank2EntryDeep>, BigRat)> {
    if skip_min_k > n {
        return Some((Vec::new(), BigRat::zero()));
    }
    if j < s + 2 {
        return None;
    }
    if skip_min_k > n - j {
        return Some((Vec::new(), BigRat::zero()));
    }
    let ni = n as i32;
    let ji = j as i32;
    let si = s as i32;
    let s3i = s3_skip as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let one_m_2g_sq = one.sub(&two.mul(&g)).sq();
    let r_den: i128 = 5000;
    let k_lo = 2.max(skip_min_k);
    let k_hi = n - j;
    let mut entries = Vec::new();
    let mut max_t3w_sq = BigRat::zero();
    let w_hi_f = w_hi.to_f64();
    let prev_fs_f: Vec<f64> = prev_fs.iter().map(|x| x.to_f64()).collect();
    let fj_target_f = fj_target.to_f64();
    let rt_cap_f = r_t3w_sq_cap.map(|x| x.to_f64());

    let mut lam_cands_pos = vec![
        BigRat::zero(),
        BigRat::one(),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(3, 8),
        BigRat::from_i128(1, 8),
        BigRat::from_i128(5, 8),
    ];
    if use_hkz3_n3 {
        lam_cands_pos.push(BigRat::from_i128(7, 8));
    }
    let lam_cands_zero = [BigRat::zero()];

    for k_g in k_lo..=k_hi {
        let kgi = k_g as i32;
        let nmk_h = BigRat::from_i128((n - k_g) as i128, 2);
        let kg_h = BigRat::from_i128(k_g as i128, 2);
        let lo_a = half.clone().max(w_lo.sub(&nmk_h));
        let hi_a = kg_h.clone().min(w_hi.clone());
        let lo_b = tail_ge_list_wf_floor(ge_list, n - k_g).max(w_lo.sub(&nmk_h));
        let hi_b = kg_h.min(w_hi.sub(&half));

        let make_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> Option<RppN3Rank2CellDeep> {
            let lams: &[BigRat] = if cl.is_pos() { &lam_cands_pos } else { &lam_cands_zero };
            let cl_f = cl.to_f64();
            let ch_f = ch.to_f64();
            for lam in lams {
                let lam_f = lam.to_f64();
                let (r1_est, r2_est, _, lv_est) = est_r2_r1_sharp_opt_f_with_hkz3(
                    ni, ji, si, kgi, s3i, w_hi_f, case_a, cl_f, ch_f, lam_f, true, rt_cap_f,
                    &prev_fs_f, use_hkz3_n3,
                );
                if r1_est <= 0.0 || r2_est <= 0.0 || lv_est < fj_target_f * 0.992 {
                    continue;
                }
                let h_off_s = if lam.is_zero() {
                    one.clone()
                } else {
                    one.add(&lam.sq().mul(&half).div(cl))
                };
                let mut r2_cap =
                    ((one_m_2g_sq.to_f64() / (8.0 * h_off_s.to_f64())).sqrt() * (r_den as f64)).floor() as i128;
                if let Some(cap) = r_t3w_sq_cap {
                    let c_t3w = ((cap.to_f64() / h_off_s.to_f64()).sqrt() * (r_den as f64)).floor() as i128;
                    r2_cap = r2_cap.min(c_t3w);
                }
                if r2_cap < 1 {
                    continue;
                }

                let r2_est_i = r2_cap.min(((r2_est * (r_den as f64)).floor() as i128).max(1));
                let r1_est_i = r2_est_i.min(((r1_est * (r_den as f64)).floor() as i128).max(1));

                let try_pair = |r1_i: i128, r2_i: i128| -> Option<RppN3Rank2CellDeep> {
                    if r1_i < 1 || r2_i < 1 || r1_i > r2_i {
                        return None;
                    }
                    let r1q = BigRat::from_i128(r1_i, r_den);
                    let r2q = BigRat::from_i128(r2_i, r_den);
                    let r_t3w_sq = r2q.sq().mul(&h_off_s);
                    if let Some(cap) = r_t3w_sq_cap {
                        if &r_t3w_sq > cap {
                            return None;
                        }
                    }
                    let a2 = snap_alpha_sq(&r1q, &r2q);
                    let c1 = four.mul(&r1q.sq());
                    let lift_ok = if lam == &one {
                        if use_hkz3_n3 {
                            lift_aniso1_n3_ge(j, &c1, &a2, prev_fs, fj_target)
                        } else {
                            lift_aniso1_ge(j, &c1, &a2, prev_fs, fj_target)
                        }
                    } else if use_hkz3_n3 {
                        lift_aniso2_n3_ge(j, &c1, &a2, prev_fs, fj_target)
                    } else {
                        lift_aniso2_ge(j, &c1, &a2, prev_fs, fj_target)
                    };
                    if !lift_ok {
                        return None;
                    }
                    if s3_skip > n && check_rpp_n2_cell(ni, ji, si, kgi, w_hi, case_a, cl, ch, lam, &a2, &r1q, &r2q) {
                        return Some(RppN3Rank2CellDeep::Base(RppN2CellQ {
                            w_lo: cl.clone(),
                            w_hi: ch.clone(),
                            lam: lam.clone(),
                            alpha_sq: a2,
                            r1: r1q,
                            r2: r2q,
                        }));
                    }
                    let m1_drop = compute_sharp_m1_drop_q(ni, kgi, &r1q, &r_t3w_sq)?;
                    if check_rpp_n2_cell_sharp(
                        ni, ji, si, kgi, s3i, w_hi, &m1_drop, case_a, true, cl, ch, lam, &a2, &r1q, &r2q,
                    ) {
                        return Some(RppN3Rank2CellDeep::Sharp {
                            c: RppN2CellQ {
                                w_lo: cl.clone(),
                                w_hi: ch.clone(),
                                lam: lam.clone(),
                                alpha_sq: a2,
                                r1: r1q,
                                r2: r2q,
                            },
                            m1_drop,
                            use_max_card: true,
                        });
                    }
                    None
                };

                for &dr2 in &[0i128, 1, 2, 5, 10] {
                    let r2_i = (r2_est_i - dr2).max(1);
                    for &dr1 in &[0i128, 1, 3] {
                        let r1_i = (r1_est_i - dr1).min(r2_i).max(1);
                        if let Some(cell) = try_pair(r1_i, r2_i) {
                            return Some(cell);
                        }
                    }
                    for &mult1 in &[95i128, 88, 80] {
                        let r1_i = ((r1_est_i * mult1) / 100).min(r2_i).max(1);
                        if let Some(cell) = try_pair(r1_i, r2_i) {
                            return Some(cell);
                        }
                    }
                }
            }
            None
        };

        let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> Option<Vec<RppN3Rank2CellDeep>> {
            if hi_r < lo_r {
                return Some(Vec::new());
            }
            let mut out = Vec::new();
            let mut stack: Vec<(BigRat, BigRat, usize)> = if use_hkz3_n3 {
                let knots = [
                    BigRat::from_i128(1, 2000),
                    BigRat::from_i128(1, 200),
                    BigRat::from_i128(1, 40),
                    BigRat::from_i128(1, 10),
                ];
                let mut pts = vec![lo_r.clone()];
                for kp in &knots {
                    if kp > lo_r && kp < hi_r {
                        pts.push(kp.clone());
                    }
                }
                pts.push(hi_r.clone());
                pts.windows(2)
                    .rev()
                    .map(|w| (w[0].clone(), w[1].clone(), 0usize))
                    .collect()
            } else {
                let p1 = BigRat::from_i128(1, 2000);
                let p2 = BigRat::from_i128(1, 40);
                if lo_r < &p1 && hi_r > &p2 {
                    vec![(p2.clone(), hi_r.clone(), 0usize), (p1.clone(), p2, 0), (lo_r.clone(), p1, 0)]
                } else if lo_r < &p1 && hi_r > &p1 {
                    vec![(p1.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p1, 0)]
                } else if lo_r < &p2 && hi_r > &p2 {
                    vec![(p2.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p2, 0)]
                } else {
                    vec![(lo_r.clone(), hi_r.clone(), 0usize)]
                }
            };
            while let Some((cl, ch, depth)) = stack.pop() {
                if let Some(c) = make_cell(case_a, &cl, &ch) {
                    out.push(c);
                    if out.len() > 24 {
                        return None;
                    }
                    continue;
                }
                if depth >= 5 || out.len() + stack.len() >= 24 {
                    return None;
                }
                let mid = cl.add(&ch).div(&two);
                stack.push((mid.clone(), ch, depth + 1));
                stack.push((cl, mid, depth + 1));
            }
            out.sort_by(|a, b| a.w_lo().cmp(b.w_lo()));
            if check_cover_generic(lo_r, hi_r, &out, |c| c.w_lo(), |c| c.w_hi()) {
                Some(out)
            } else {
                None
            }
        };

        let ca = cover(true, &lo_a, &hi_a)?;
        let cb = cover(false, &lo_b, &hi_b)?;
        for cd in ca.iter().chain(cb.iter()) {
            let c = cd.cell();
            let h_os = if c.lam.is_zero() {
                one.clone()
            } else {
                one.add(&c.lam.sq().mul(&half).div(&c.w_lo))
            };
            let v = c.r2.sq().mul(&h_os);
            if v > max_t3w_sq {
                max_t3w_sq = v;
            }
        }
        entries.push(RppN3Rank2EntryDeep {
            k_g,
            cells_a: ca,
            cells_b: cb,
        });
    }
    let rt_out = if max_t3w_sq.is_pos() {
        max_t3w_sq.ceil_sig(6)
    } else {
        BigRat::zero()
    };
    Some((entries, rt_out))
}

#[allow(clippy::too_many_arguments, dead_code)]
pub fn synthesize_rpp_n3_rank3_deep_entries(
    n: usize,
    j: usize,
    s: usize,
    skip2: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    skip_min_k: usize,
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
) -> Option<(Vec<RppN3Rank3EntryDeep>, BigRat)> {
    synthesize_rpp_n3_rank3_deep_entries_mode(
        n, j, s, skip2, w_lo, w_hi, ge_list, prev_fs, skip_min_k, fj_target, r_t3w_sq_cap, false,
    )
}

#[allow(clippy::too_many_arguments)]
fn synthesize_rpp_n3_rank3_deep_entries_mode(
    n: usize,
    j: usize,
    s: usize,
    skip2: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    skip_min_k: usize,
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    use_hkz3_n3: bool,
) -> Option<(Vec<RppN3Rank3EntryDeep>, BigRat)> {
    if skip_min_k > n {
        return Some((Vec::new(), BigRat::zero()));
    }
    if j < s + 3 {
        return None;
    }
    if skip_min_k > n - j + 1 {
        return Some((Vec::new(), BigRat::zero()));
    }
    let ni = n as i32;
    let ji = j as i32;
    let si = s as i32;
    let sk2i = skip2 as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let one_m_2g_sq = one.sub(&two.mul(&g)).sq();
    let r_den: i128 = 5000;
    let k_lo = 3.max(skip_min_k);
    let k_hi = n - j + 1;
    let mut entries = Vec::new();
    let mut max_t3w_sq = BigRat::zero();
    let w_hi_f = w_hi.to_f64();
    let prev_fs_f: Vec<f64> = prev_fs.iter().map(|x| x.to_f64()).collect();
    let fj_target_f = fj_target.to_f64();
    let rt_cap_f = r_t3w_sq_cap.map(|x| x.to_f64());

    let lam_cands_pos = [
        BigRat::zero(),
        BigRat::one(),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(3, 8),
        BigRat::from_i128(5, 8),
    ];
    let lam_cands_zero = [BigRat::zero()];

    for k_h in k_lo..=k_hi {
        let khi = k_h as i32;
        let nmk_h = BigRat::from_i128((n - k_h) as i128, 2);
        let kh_h = BigRat::from_i128(k_h as i128, 2);
        let lo_a = half.clone().max(w_lo.sub(&nmk_h));
        let hi_a = kh_h.clone().min(w_hi.clone());
        let lo_b = tail_ge_list_wf_floor(ge_list, n - k_h).max(w_lo.sub(&nmk_h));
        let hi_b = kh_h.min(w_hi.sub(&half));

        let make_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> Option<RppN3Rank3CellDeep> {
            let lams: &[BigRat] = if cl.is_pos() { &lam_cands_pos } else { &lam_cands_zero };
            let cl_f = cl.to_f64();
            let ch_f = ch.to_f64();
            for lam in lams {
                let lam_f = lam.to_f64();
                let (r1_est, r2_est, _, lv_est) = est_r2_r1_rank3_opt_f_with_hkz3(
                    ni, ji, si, khi, sk2i, w_hi_f, case_a, cl_f, ch_f, lam_f, true, rt_cap_f,
                    &prev_fs_f, use_hkz3_n3,
                );
                if r1_est <= 0.0 || r2_est <= 0.0 || lv_est < fj_target_f * 0.992 {
                    continue;
                }
                let h_off_s = if lam.is_zero() {
                    one.clone()
                } else {
                    one.add(&lam.sq().mul(&half).div(cl))
                };
                let mut r2_cap =
                    ((one_m_2g_sq.to_f64() / (8.0 * h_off_s.to_f64())).sqrt() * (r_den as f64)).floor() as i128;
                if let Some(cap) = r_t3w_sq_cap {
                    let c_t3w = ((cap.to_f64() / h_off_s.to_f64()).sqrt() * (r_den as f64)).floor() as i128;
                    r2_cap = r2_cap.min(c_t3w);
                }
                if r2_cap < 1 {
                    continue;
                }
                let r2_est_i = r2_cap.min(((r2_est * (r_den as f64)).floor() as i128).max(1));
                let r1_est_i = r2_est_i.min(((r1_est * (r_den as f64)).floor() as i128).max(1));

                let try_pair = |r1_i: i128, r2_i: i128| -> Option<RppN3Rank3CellDeep> {
                    if r1_i < 1 || r2_i < 1 || r1_i > r2_i {
                        return None;
                    }
                    let r1q = BigRat::from_i128(r1_i, r_den);
                    let r2q = BigRat::from_i128(r2_i, r_den);
                    let r_t3w_sq = r2q.sq().mul(&h_off_s);
                    if let Some(cap) = r_t3w_sq_cap {
                        if &r_t3w_sq > cap {
                            return None;
                        }
                    }
                    let a2 = snap_alpha_sq(&r1q, &r2q);
                    let c1 = four.mul(&r1q.sq());
                    let lift_ok = if lam == &one {
                        if use_hkz3_n3 {
                            lift_aniso2_n3_ge(j, &c1, &a2, prev_fs, fj_target)
                        } else {
                            lift_aniso2_ge(j, &c1, &a2, prev_fs, fj_target)
                        }
                    } else if use_hkz3_n3 {
                        lift_aniso3_n3_ge(j, &c1, &a2, prev_fs, fj_target)
                    } else {
                        lift_aniso3_ge(j, &c1, &a2, prev_fs, fj_target)
                    };
                    if !lift_ok {
                        return None;
                    }
                    let m1_drop = compute_sharp_m1_drop_q(ni, khi, &r1q, &r_t3w_sq)?;
                    if m1_drop == one
                        && check_rpp_n3_rank3_cell_sharp(
                            ni, ji, si, khi, sk2i, w_hi, &one, case_a, false, cl, ch, lam, &a2, &r1q, &r2q,
                        )
                    {
                        return Some(RppN3Rank3CellDeep::Base(RppN2CellQ {
                            w_lo: cl.clone(),
                            w_hi: ch.clone(),
                            lam: lam.clone(),
                            alpha_sq: a2,
                            r1: r1q,
                            r2: r2q,
                        }));
                    }
                    if check_rpp_n3_rank3_cell_sharp(
                        ni, ji, si, khi, sk2i, w_hi, &m1_drop, case_a, true, cl, ch, lam, &a2, &r1q, &r2q,
                    ) {
                        return Some(RppN3Rank3CellDeep::Sharp {
                            c: RppN2CellQ {
                                w_lo: cl.clone(),
                                w_hi: ch.clone(),
                                lam: lam.clone(),
                                alpha_sq: a2,
                                r1: r1q,
                                r2: r2q,
                            },
                            m1_drop,
                            use_max_card: true,
                        });
                    }
                    None
                };

                for &dr2 in &[0i128, 1, 2, 5, 10] {
                    let r2_i = (r2_est_i - dr2).max(1);
                    for &dr1 in &[0i128, 1, 3] {
                        let r1_i = (r1_est_i - dr1).min(r2_i).max(1);
                        if let Some(cell) = try_pair(r1_i, r2_i) {
                            return Some(cell);
                        }
                    }
                    for &mult1 in &[95i128, 88, 80] {
                        let r1_i = ((r1_est_i * mult1) / 100).min(r2_i).max(1);
                        if let Some(cell) = try_pair(r1_i, r2_i) {
                            return Some(cell);
                        }
                    }
                }
            }
            None
        };

        let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> Option<Vec<RppN3Rank3CellDeep>> {
            if hi_r < lo_r {
                return Some(Vec::new());
            }
            let mut out = Vec::new();
            let p1 = BigRat::from_i128(1, 2000);
            let p2 = BigRat::from_i128(1, 40);
            let mut stack = if lo_r < &p1 && hi_r > &p2 {
                vec![(p2.clone(), hi_r.clone(), 0usize), (p1.clone(), p2, 0), (lo_r.clone(), p1, 0)]
            } else if lo_r < &p1 && hi_r > &p1 {
                vec![(p1.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p1, 0)]
            } else if lo_r < &p2 && hi_r > &p2 {
                vec![(p2.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p2, 0)]
            } else {
                vec![(lo_r.clone(), hi_r.clone(), 0usize)]
            };
            while let Some((cl, ch, depth)) = stack.pop() {
                if let Some(c) = make_cell(case_a, &cl, &ch) {
                    out.push(c);
                    if out.len() > 24 {
                        return None;
                    }
                    continue;
                }
                if depth >= 5 || out.len() + stack.len() >= 24 {
                    return None;
                }
                let mid = cl.add(&ch).div(&two);
                stack.push((mid.clone(), ch, depth + 1));
                stack.push((cl, mid, depth + 1));
            }
            out.sort_by(|a, b| a.w_lo().cmp(b.w_lo()));
            if check_cover_generic(lo_r, hi_r, &out, |c| c.w_lo(), |c| c.w_hi()) {
                Some(out)
            } else {
                None
            }
        };

        let ca = cover(true, &lo_a, &hi_a)?;
        let cb = cover(false, &lo_b, &hi_b)?;
        for cd in ca.iter().chain(cb.iter()) {
            let c = cd.cell();
            let h_os = if c.lam.is_zero() {
                one.clone()
            } else {
                one.add(&c.lam.sq().mul(&half).div(&c.w_lo))
            };
            let v = c.r2.sq().mul(&h_os);
            if v > max_t3w_sq {
                max_t3w_sq = v;
            }
        }
        entries.push(RppN3Rank3EntryDeep {
            k_h,
            cells_a: ca,
            cells_b: cb,
        });
    }
    let rt_out = if max_t3w_sq.is_pos() {
        max_t3w_sq.ceil_sig(6)
    } else {
        BigRat::zero()
    };
    Some((entries, rt_out))
}

#[allow(clippy::too_many_arguments, dead_code)]
fn get_r2_deep_cached(
    n: usize,
    j: usize,
    s: usize,
    s3_skip: usize,
    skip_min_k: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
) -> Option<(Vec<RppN3Rank2EntryDeep>, BigRat)> {
    get_r2_deep_cached_mode(
        n, j, s, s3_skip, skip_min_k, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, false,
    )
}

#[allow(clippy::too_many_arguments)]
fn get_r2_deep_cached_mode(
    n: usize,
    j: usize,
    s: usize,
    s3_skip: usize,
    skip_min_k: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
    use_hkz3_n3: bool,
) -> Option<(Vec<RppN3Rank2EntryDeep>, BigRat)> {
    if skip_min_k > n || skip_min_k > n - j {
        return Some((Vec::new(), BigRat::zero()));
    }
    let eff_s3 = if s3_skip > n - j + 1 { n + 1 } else { s3_skip };
    let key = (
        j,
        s,
        eff_s3,
        skip_min_k,
        prev_fs.to_vec(),
        fj_target.clone(),
        r_t3w_sq_cap.cloned(),
        w_lo.clone(),
        w_hi.clone(),
        ge_list.to_vec(),
    );
    let cache = if use_hkz3_n3 { &mut sc.r2_deep_hkz3 } else { &mut sc.r2_deep };
    if let Some(v) = cache.get(&key) {
        return v.clone();
    }
    let v = synthesize_rpp_n3_rank2_deep_entries_mode(
        n, j, s, eff_s3, w_lo, w_hi, ge_list, prev_fs, skip_min_k, fj_target, r_t3w_sq_cap, use_hkz3_n3,
    );
    let cache = if use_hkz3_n3 { &mut sc.r2_deep_hkz3 } else { &mut sc.r2_deep };
    cache.insert(key, v.clone());
    v
}

#[allow(clippy::too_many_arguments)]
fn get_r3_deep_cached(
    n: usize,
    j: usize,
    s: usize,
    skip2: usize,
    skip_min_k: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
) -> Option<(Vec<RppN3Rank3EntryDeep>, BigRat)> {
    get_r3_deep_cached_mode(
        n, j, s, skip2, skip_min_k, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, false,
    )
}

#[allow(clippy::too_many_arguments)]
fn get_r3_deep_cached_mode(
    n: usize,
    j: usize,
    s: usize,
    skip2: usize,
    skip_min_k: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
    use_hkz3_n3: bool,
) -> Option<(Vec<RppN3Rank3EntryDeep>, BigRat)> {
    if skip_min_k > n || skip_min_k > n - j + 1 {
        return Some((Vec::new(), BigRat::zero()));
    }
    let eff_s2 = if skip2 > n - j { n + 1 } else { skip2 };
    let key = (
        j,
        s,
        eff_s2,
        skip_min_k,
        prev_fs.to_vec(),
        fj_target.clone(),
        r_t3w_sq_cap.cloned(),
        w_lo.clone(),
        w_hi.clone(),
        ge_list.to_vec(),
    );
    let cache = if use_hkz3_n3 { &mut sc.r3_deep_hkz3 } else { &mut sc.r3_deep };
    if let Some(v) = cache.get(&key) {
        return v.clone();
    }
    let v = synthesize_rpp_n3_rank3_deep_entries_mode(
        n, j, s, eff_s2, w_lo, w_hi, ge_list, prev_fs, skip_min_k, fj_target, r_t3w_sq_cap, use_hkz3_n3,
    );
    let cache = if use_hkz3_n3 { &mut sc.r3_deep_hkz3 } else { &mut sc.r3_deep };
    cache.insert(key, v.clone());
    v
}

/// Synthesize a bi-directional `(s2_rank2, s3_rank3, rank3_first, max_rt)` deep flat cascade.
#[allow(clippy::too_many_arguments)]
fn synthesize_deep_flat_cascade_mode(
    n: usize,
    j: usize,
    s: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    s2_skip: usize,
    s3_skip: usize,
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
    use_hkz3_n3: bool,
) -> Option<(Vec<RppN3Rank2EntryDeep>, Vec<RppN3Rank3EntryDeep>, bool, BigRat)> {
    let need2 = s2_skip <= n - j;
    let need3 = s3_skip <= n - j + 1;
    if !need2 && !need3 {
        return Some((Vec::new(), Vec::new(), false, BigRat::zero()));
    }
    if need2 && !need3 {
        let (r2, rt2) = get_r2_deep_cached_mode(n, j, s, n + 1, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, use_hkz3_n3)?;
        return Some((r2, Vec::new(), false, rt2));
    }
    if !need2 && need3 {
        let (r3, rt3) = get_r3_deep_cached_mode(n, j, s, n + 1, s3_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, use_hkz3_n3)?;
        return Some((Vec::new(), r3, true, rt3));
    }
    // Both needed: try rank3First = true (rank3 hands s3_skip to rank2), then rank3First = false (rank2 hands s2_skip to rank3).
    if let Some((r3, rt3)) = get_r3_deep_cached_mode(n, j, s, n + 1, s3_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, use_hkz3_n3) {
        if let Some((r2, rt2)) = get_r2_deep_cached_mode(n, j, s, s3_skip, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, use_hkz3_n3) {
            return Some((r2, r3, true, rt2.max(rt3)));
        }
    }
    if let Some((r2, rt2)) = get_r2_deep_cached_mode(n, j, s, n + 1, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, use_hkz3_n3) {
        if let Some((r3, rt3)) = get_r3_deep_cached_mode(n, j, s, s2_skip, s3_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, use_hkz3_n3) {
            return Some((r2, r3, false, rt2.max(rt3)));
        }
    }
    None
}

/// For `s = 0` or `1 <= s <= sDirectMax`: try `s3_skip = n + 1` first, then `rank3First = true` with decreasing `s3_skip`.
#[allow(clippy::too_many_arguments)]
fn synthesize_deep_cascade_for_s2(
    n: usize,
    j: usize,
    s: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    s2_skip: usize,
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
) -> Option<(Vec<RppN3Rank2EntryDeep>, usize, Vec<RppN3Rank3EntryDeep>, bool, BigRat)> {
    synthesize_deep_cascade_for_s2_mode(
        n, j, s, w_lo, w_hi, ge_list, prev_fs, s2_skip, fj_target, r_t3w_sq_cap, sc, false,
    )
}

#[allow(clippy::too_many_arguments)]
fn synthesize_deep_cascade_for_s2_mode(
    n: usize,
    j: usize,
    s: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    s2_skip: usize,
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
    use_hkz3_n3: bool,
) -> Option<(Vec<RppN3Rank2EntryDeep>, usize, Vec<RppN3Rank3EntryDeep>, bool, BigRat)> {
    if s2_skip > n - j {
        return Some((Vec::new(), n + 1, Vec::new(), false, BigRat::zero()));
    }
    if let Some((r2, rt2)) = get_r2_deep_cached_mode(n, j, s, n + 1, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, use_hkz3_n3) {
        return Some((r2, n + 1, Vec::new(), false, rt2));
    }
    if j >= s + 3 {
        let k3_max = (n - j + 1).min(n - s - 1);
        let k3_min = k3_max.saturating_sub(4).max(4);
        for s3_skip in (k3_min..=k3_max).rev() {
            if let Some((r3, rt3)) = get_r3_deep_cached_mode(n, j, s, n + 1, s3_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, use_hkz3_n3) {
                if let Some((r2, rt2)) = get_r2_deep_cached_mode(n, j, s, s3_skip, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, use_hkz3_n3) {
                    return Some((r2, s3_skip, r3, true, rt2.max(rt3)));
                }
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn synthesize_wf_partition_skip_deep(
    n: i32,
    j: i32,
    s: i32,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    skip_min_k: i32,
    case_a: bool,
    wf_min: &BigRat,
    wf_max: &BigRat,
    max_cells: usize,
) -> Option<Vec<ColoopWfCell>> {
    if wf_max < wf_min {
        return Some(Vec::new());
    }
    let lams = [
        BigRat::zero(),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
    ];
    let mut out = Vec::new();
    let p1 = BigRat::from_i128(1, 2000);
    let p2 = BigRat::from_i128(1, 40);
    let mut stack = if wf_min < &p1 && wf_max > &p2 {
        vec![(p2.clone(), wf_max.clone(), 0usize), (p1.clone(), p2, 0), (wf_min.clone(), p1, 0)]
    } else if wf_min < &p1 && wf_max > &p1 {
        vec![(p1.clone(), wf_max.clone(), 0usize), (wf_min.clone(), p1, 0)]
    } else if wf_min < &p2 && wf_max > &p2 {
        vec![(p2.clone(), wf_max.clone(), 0usize), (wf_min.clone(), p2, 0)]
    } else {
        vec![(wf_min.clone(), wf_max.clone(), 0usize)]
    };
    let two = BigRat::from_int(2);
    while let Some((lo, hi, depth)) = stack.pop() {
        let mut found = None;
        for lv in &lams {
            if lv.is_pos() && !lo.is_pos() {
                continue;
            }
            if check_coloop_lambda_tang_cell_skip(n, j, s, g, r, w_hi, skip_min_k, case_a, &lo, &hi, lv) {
                found = Some(lv.clone());
                break;
            }
        }
        if let Some(lv) = found {
            out.push(ColoopWfCell { wf_lo: lo, wf_hi: hi, lam: lv });
            if out.len() > max_cells {
                return None;
            }
            continue;
        }
        if depth >= 5 || out.len() + stack.len() >= max_cells {
            return None;
        }
        let mid = lo.add(&hi).div(&two);
        stack.push((mid.clone(), hi, depth + 1));
        stack.push((lo, mid, depth + 1));
    }
    out.sort_by(|a, b| a.wf_lo.cmp(&b.wf_lo));
    if check_cover_generic(wf_min, wf_max, &out, |c| &c.wf_lo, |c| &c.wf_hi) {
        Some(out)
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
fn synthesize_rpp_n3_deep_sjm2_row(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
) -> Option<(RppN3DeepSjm2Row, BigRat)> {
    synthesize_rpp_n3_deep_sjm2_row_mode(
        n, j, rq, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, false,
    )
}

#[allow(clippy::too_many_arguments)]
fn synthesize_rpp_n3_deep_sjm2_row_mode(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
    use_hkz3_n3: bool,
) -> Option<(RppN3DeepSjm2Row, BigRat)> {
    if j < 3 || j > n - 2 {
        return None;
    }
    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let s = j - 2;
    let k_f = n - s;
    let k2_max = n - j;
    let k2_min = k2_max.saturating_sub(6).max(3);
    let wff = tail_ge_list_wf_floor(ge_list, s);
    let sh = BigRat::from_i128(s as i128, 2);
    let kfh = BigRat::from_i128(k_f as i128, 2);
    let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&sh));
    let hi_a = kfh.clone().min(w_hi.clone());
    let lo_b = wff.max(w_lo.sub(&sh));
    let hi_b = kfh.min(w_hi.sub(&half));
    let r_den: i128 = 5000;
    let one_m_2g_sq_f = one.sub(&two.mul(&g)).sq().to_f64();
    let f1 = prev_fs.first().cloned().unwrap_or_else(BigRat::zero);
    let lams_iso = [
        BigRat::zero(),
        BigRat::from_i128(1, 8),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 8),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
    ];

    let mut sk_cands = vec![n + 1];
    if k2_min <= k2_max {
        for sk in (k2_min..=k2_max).rev() {
            sk_cands.push(sk);
        }
    }

    for s2_skip in sk_cands {
        let try_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> Option<RppN3WfCell> {
            for lv in &lams_iso {
                if lv.is_pos() && !cl.is_pos() {
                    continue;
                }
                if check_coloop_lambda_tang_cell_skip(ni, ji, s as i32, &g, rq, w_hi, s2_skip as i32, case_a, cl, ch, lv) {
                    return Some(RppN3WfCell::Iso {
                        w_lo: cl.clone(),
                        w_hi: ch.clone(),
                        lam: lv.clone(),
                    });
                }
            }
            let r1_cap_fj = ((fj_target.to_f64() / 4.0).max(0.0).sqrt() * (r_den as f64)).floor() as i128;
            let r1_cap_bud = ((one_m_2g_sq_f / 8.0).sqrt() * (r_den as f64)).floor() as i128;
            if cl.is_pos() {
                let r2_max_i = ((one_m_2g_sq_f / (8.0 * (1.0 + 0.5 / cl.to_f64()))).sqrt() * (r_den as f64)).floor() as i128;
                let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
                if hi1 >= 1 && r2_max_i >= 1 {
                    let r2q = BigRat::from_i128(r2_max_i, r_den);
                    let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
                    while lo1 <= hi1_cur {
                        let m1 = (lo1 + hi1_cur) / 2;
                        let r1q = BigRat::from_i128(m1, r_den);
                        let c_tst = RppN2CellQ {
                            w_lo: cl.clone(),
                            w_hi: ch.clone(),
                            lam: one.clone(),
                            alpha_sq: one.clone(),
                            r1: r1q,
                            r2: r2q.clone(),
                        };
                        if check_rpp_n2_sjm2_aniso2_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c_tst) {
                            best1 = m1;
                            lo1 = m1 + 1;
                        } else {
                            hi1_cur = m1 - 1;
                        }
                    }
                    if best1 >= 1 {
                        let mults_s2a2: &[i128] = if use_hkz3_n3 { &[100, 90, 80, 70] } else { &[100, 90] };
                        for &mult in mults_s2a2 {
                            let b1 = ((best1 * mult) / 100).max(1);
                            let r1q = BigRat::from_i128(b1, r_den);
                            let a2 = snap_alpha_sq(&r1q, &r2q);
                            let c1 = four.mul(&r1q.sq());
                            if &c1 <= fj_target {
                                let c = RppN2CellQ {
                                    w_lo: cl.clone(),
                                    w_hi: ch.clone(),
                                    lam: one.clone(),
                                    alpha_sq: a2.clone(),
                                    r1: r1q,
                                    r2: r2q.clone(),
                                };
                                if check_rpp_n2_sjm2_aniso2_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c) {
                                    let l2_ok = if use_hkz3_n3 {
                                        lift_aniso2_n3_ge(j, &c1, &a2, prev_fs, fj_target)
                                    } else {
                                        lift_aniso2_ge(j, &c1, &a2, prev_fs, fj_target)
                                    };
                                    if l2_ok {
                                        return Some(RppN3WfCell::Aniso2(c));
                                    }
                                    if j == 3 {
                                        if let Some(cells) = build_coupled_j3_d2_cells(&f1, &c1, &a2, fj_target) {
                                            return Some(RppN3WfCell::Aniso2CoupledJ3 { c, cells });
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let r2_max_i = r1_cap_bud;
            let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
            if hi1 >= 1 && r2_max_i >= 1 {
                let r2q = BigRat::from_i128(r2_max_i, r_den);
                let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
                while lo1 <= hi1_cur {
                    let m1 = (lo1 + hi1_cur) / 2;
                    let r1q = BigRat::from_i128(m1, r_den);
                    let c_tst = RppN2CellQ {
                        w_lo: cl.clone(),
                        w_hi: ch.clone(),
                        lam: BigRat::zero(),
                        alpha_sq: one.clone(),
                        r1: r1q,
                        r2: r2q.clone(),
                    };
                    if check_rpp_n3_sjm2_aniso3_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c_tst) {
                        best1 = m1;
                        lo1 = m1 + 1;
                    } else {
                        hi1_cur = m1 - 1;
                    }
                }
                if best1 >= 1 {
                    let mults_s2a3: &[i128] = if use_hkz3_n3 {
                        &[100, 90, 80, 70, 60]
                    } else {
                        &[100, 90, 80]
                    };
                    for &mult in mults_s2a3 {
                        let b1 = ((best1 * mult) / 100).max(1);
                        let r1q = BigRat::from_i128(b1, r_den);
                        let a2 = snap_alpha_sq(&r1q, &r2q);
                        let c3 = four.mul(&r1q.sq());
                        let l3_ok = if use_hkz3_n3 {
                            lift_aniso3_n3_ge(j, &c3, &a2, prev_fs, fj_target)
                        } else {
                            lift_aniso3_ge(j, &c3, &a2, prev_fs, fj_target)
                        };
                        if &c3 <= fj_target && l3_ok {
                            let c = RppN2CellQ {
                                w_lo: cl.clone(),
                                w_hi: ch.clone(),
                                lam: BigRat::zero(),
                                alpha_sq: a2,
                                r1: r1q,
                                r2: r2q.clone(),
                            };
                            if check_rpp_n3_sjm2_aniso3_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c) {
                                return Some(RppN3WfCell::Aniso3(c));
                            }
                        }
                    }
                }
            }
            None
        };

        let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> Option<Vec<RppN3WfCell>> {
            if hi_r < lo_r {
                return Some(Vec::new());
            }
            let mut out = Vec::new();
            let max_cells = if use_hkz3_n3 { 24 } else { 20 };
            let mut stack: Vec<(BigRat, BigRat, usize)> = if use_hkz3_n3 {
                let knots = [
                    BigRat::from_i128(1, 2000),
                    BigRat::from_i128(1, 200),
                    BigRat::from_i128(1, 40),
                    BigRat::from_i128(1, 10),
                ];
                let mut pts = vec![lo_r.clone()];
                for kp in &knots {
                    if kp > lo_r && kp < hi_r {
                        pts.push(kp.clone());
                    }
                }
                pts.push(hi_r.clone());
                pts.windows(2)
                    .rev()
                    .map(|w| (w[0].clone(), w[1].clone(), 0usize))
                    .collect()
            } else {
                let p1 = BigRat::from_i128(1, 2000);
                let p2 = BigRat::from_i128(1, 40);
                if lo_r < &p1 && hi_r > &p2 {
                    vec![(p2.clone(), hi_r.clone(), 0usize), (p1.clone(), p2, 0), (lo_r.clone(), p1, 0)]
                } else if lo_r < &p1 && hi_r > &p1 {
                    vec![(p1.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p1, 0)]
                } else if lo_r < &p2 && hi_r > &p2 {
                    vec![(p2.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p2, 0)]
                } else {
                    vec![(lo_r.clone(), hi_r.clone(), 0usize)]
                }
            };
            while let Some((cl, ch, depth)) = stack.pop() {
                if let Some(cell) = try_cell(case_a, &cl, &ch) {
                    out.push(cell);
                    if out.len() > max_cells {
                        return None;
                    }
                    continue;
                }
                if depth >= 5 || out.len() + stack.len() >= max_cells {
                    return None;
                }
                let mid = cl.add(&ch).div(&two);
                stack.push((mid.clone(), ch, depth + 1));
                stack.push((cl, mid, depth + 1));
            }
            out.sort_by(|a, b| a.w_lo().cmp(b.w_lo()));
            if check_rpp_n3_cover_wf(lo_r, hi_r, &out) {
                Some(out)
            } else {
                None
            }
        };

        let ca = match cover(true, &lo_a, &hi_a) {
            Some(v) => v,
            None => continue,
        };
        let cb = match cover(false, &lo_b, &hi_b) {
            Some(v) => v,
            None => continue,
        };
        if let Some((s2_r2, rt_s2)) = get_r2_deep_cached_mode(
            n, j, s, n + 1, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, use_hkz3_n3,
        ) {
            return Some((
                RppN3DeepSjm2Row {
                    cells_a: ca,
                    cells_b: cb,
                    s2_skip,
                    s2_rank2: s2_r2,
                },
                rt_s2,
            ));
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn synthesize_rpp_n3_deep_sjm3_row(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
) -> Option<(RppN3DeepSjm3Row, BigRat)> {
    synthesize_rpp_n3_deep_sjm3_row_mode(
        n, j, rq, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc, false,
    )
}

#[allow(clippy::too_many_arguments)]
fn synthesize_rpp_n3_deep_sjm3_row_mode(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
    use_hkz3_n3: bool,
) -> Option<(RppN3DeepSjm3Row, BigRat)> {
    if j < 4 || j > n - 2 {
        return None;
    }
    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let s = j - 3;
    let k_f = n - s;
    let k2_max = n - j;
    let k2_min = k2_max.saturating_sub(6).max(3);
    let k3_max = (n - j + 1).min(k_f - 1);
    let k3_min = k3_max.saturating_sub(4).max(4);
    let wff = tail_ge_list_wf_floor(ge_list, s);
    let sh = BigRat::from_i128(s as i128, 2);
    let kfh = BigRat::from_i128(k_f as i128, 2);
    let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&sh));
    let hi_a = kfh.clone().min(w_hi.clone());
    let lo_b = wff.max(w_lo.sub(&sh));
    let hi_b = kfh.min(w_hi.sub(&half));
    let r_den: i128 = 5000;
    let one_m_2g_sq_f = one.sub(&two.mul(&g)).sq().to_f64();
    let lams_iso = [
        BigRat::zero(),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
    ];

    let mut s2_cands = vec![n + 1];
    if k2_min <= k2_max {
        for sk in (k2_min..=k2_max).rev() {
            s2_cands.push(sk);
        }
    }
    let mut s3_cands = vec![n + 1];
    if k3_min <= k3_max {
        for sk in (k3_min..=k3_max).rev() {
            s3_cands.push(sk);
        }
    }

    for &s3_skip in &s3_cands {
        for &s2_skip in &s2_cands {
            let try_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> Option<RppN3Sjm3WfCell> {
                for lv in &lams_iso {
                    if lv.is_pos() && !cl.is_pos() {
                        continue;
                    }
                    if check_coloop_lambda_tang_cell_skip(ni, ji, s as i32, &g, rq, w_hi, s2_skip as i32, case_a, cl, ch, lv) {
                        return Some(RppN3Sjm3WfCell::Iso {
                            w_lo: cl.clone(),
                            w_hi: ch.clone(),
                            lam: lv.clone(),
                        });
                    }
                }
                if !cl.is_pos() {
                    return None;
                }
                let r1_cap_fj = ((fj_target.to_f64() / 4.0).max(0.0).sqrt() * (r_den as f64)).floor() as i128;
                let r1_cap_bud = ((one_m_2g_sq_f / 8.0).sqrt() * (r_den as f64)).floor() as i128;
                let r2_max_i = ((one_m_2g_sq_f / (8.0 * (1.0 + 0.5 / cl.to_f64()))).sqrt() * (r_den as f64)).floor() as i128;
                let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
                if hi1 < 1 || r2_max_i < 1 {
                    return None;
                }
                let r2q = BigRat::from_i128(r2_max_i, r_den);
                let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
                while lo1 <= hi1_cur {
                    let m1 = (lo1 + hi1_cur) / 2;
                    let r1q = BigRat::from_i128(m1, r_den);
                    if check_rpp_n3_sjm3_aniso3_skip(
                        ni, ji, s2_skip as i32, s3_skip as i32, w_hi, case_a, cl, ch, &one, &one, &r1q, &r2q,
                    ) {
                        best1 = m1;
                        lo1 = m1 + 1;
                    } else {
                        hi1_cur = m1 - 1;
                    }
                }
                if best1 >= 1 {
                    let prev_fs_f: Vec<f64> = prev_fs.iter().map(|x| x.to_f64()).collect();
                    let best1_f = (best1 as f64) / (r_den as f64);
                    let r2_f = (r2_max_i as f64) / (r_den as f64);
                    let r1_sq_m = best1_f * best1_f;
                    let r2_sq_m = r2_f * r2_f;
                    // Search alpha_sq grid (descending) so anisotropic lift is maximized even when best1 ~ r2
                    let mut cands_b1: Vec<i128> = Vec::with_capacity(12);
                    for &a2_g in &[1.0_f64, 0.78, 0.60, 0.45, 0.32, 0.22, 0.14, 0.08, 0.04] {
                        let r1_c = r1_sq_m.min(a2_g * r2_sq_m).sqrt();
                        let b1 = ((r1_c * (r_den as f64)).floor() as i128).clamp(1, best1);
                        let a2_act = ((b1 as f64) / (r2_max_i as f64)).powi(2).clamp(1e-9, 1.0);
                        let c3_f = 4.0 * ((b1 as f64) / (r_den as f64)).powi(2);
                        let l3_f = if use_hkz3_n3 {
                            lift_aniso3_n3_f(j, c3_f, a2_act, &prev_fs_f)
                        } else {
                            lift_aniso3_f(j, c3_f, a2_act, &prev_fs_f)
                        };
                        if l3_f >= fj_target.to_f64() * 0.992
                            && !cands_b1.contains(&b1)
                        {
                            cands_b1.push(b1);
                        }
                    }
                    if cands_b1.is_empty() {
                        cands_b1.push(best1);
                    }
                    for b1 in cands_b1 {
                        let r1q = BigRat::from_i128(b1, r_den);
                        let a2 = snap_alpha_sq(&r1q, &r2q);
                        let c3 = four.mul(&r1q.sq());
                        let l3_ok = if use_hkz3_n3 {
                            lift_aniso3_n3_ge(j, &c3, &a2, prev_fs, fj_target)
                        } else {
                            lift_aniso3_ge(j, &c3, &a2, prev_fs, fj_target)
                        };
                        if &c3 <= fj_target
                            && l3_ok
                            && check_rpp_n3_sjm3_aniso3_skip(
                                ni, ji, s2_skip as i32, s3_skip as i32, w_hi, case_a, cl, ch, &one, &a2, &r1q, &r2q,
                            )
                        {
                            return Some(RppN3Sjm3WfCell::Aniso3Sjm3(RppN2CellQ {
                                w_lo: cl.clone(),
                                w_hi: ch.clone(),
                                lam: one.clone(),
                                alpha_sq: a2,
                                r1: r1q,
                                r2: r2q.clone(),
                            }));
                        }
                    }
                }
                None
            };

            let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> Option<Vec<RppN3Sjm3WfCell>> {
                if hi_r < lo_r {
                    return Some(Vec::new());
                }
                let mut out = Vec::new();
                let p1 = BigRat::from_i128(1, 2000);
                let p2 = BigRat::from_i128(1, 40);
                let mut stack = if lo_r < &p1 && hi_r > &p2 {
                    vec![(p2.clone(), hi_r.clone(), 0usize), (p1.clone(), p2, 0), (lo_r.clone(), p1, 0)]
                } else if lo_r < &p1 && hi_r > &p1 {
                    vec![(p1.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p1, 0)]
                } else if lo_r < &p2 && hi_r > &p2 {
                    vec![(p2.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p2, 0)]
                } else {
                    vec![(lo_r.clone(), hi_r.clone(), 0usize)]
                };
                while let Some((cl, ch, depth)) = stack.pop() {
                    if let Some(cell) = try_cell(case_a, &cl, &ch) {
                        out.push(cell);
                        if out.len() > 20 {
                            return None;
                        }
                        continue;
                    }
                    if depth >= 5 || out.len() + stack.len() >= 20 {
                        return None;
                    }
                    let mid = cl.add(&ch).div(&two);
                    stack.push((mid.clone(), ch, depth + 1));
                    stack.push((cl, mid, depth + 1));
                }
                out.sort_by(|a, b| a.w_lo().cmp(b.w_lo()));
                if check_cover_generic(lo_r, hi_r, &out, |c| c.w_lo(), |c| c.w_hi()) {
                    Some(out)
                } else {
                    None
                }
            };

            let ca = match cover(true, &lo_a, &hi_a) {
                Some(v) => v,
                None => continue,
            };
            let cb = match cover(false, &lo_b, &hi_b) {
                Some(v) => v,
                None => continue,
            };
            if let Some((s2_r2, s3_r3, r3_first, rt_cas)) = synthesize_deep_flat_cascade_mode(
                n, j, s, w_lo, w_hi, ge_list, prev_fs, s2_skip, s3_skip, fj_target, r_t3w_sq_cap, sc, use_hkz3_n3,
            ) {
                return Some((
                    RppN3DeepSjm3Row {
                        cells_a: ca,
                        cells_b: cb,
                        s2_skip,
                        s2_rank2: s2_r2,
                        s3_skip,
                        s3_rank3: s3_r3,
                        rank3_first: r3_first,
                    },
                    rt_cas,
                ));
            }
        }
    }
    None
}

/// Synthesize a Wave N3-W2 `QuarticRppN3DeepEntry`, starting from the `QCert3` baseline
/// and upgrading to tag `3` (`.anisoN3Deep`) strictly when it achieves a higher `F_j`.
#[allow(clippy::too_many_arguments)]
pub fn synthesize_rpp_n3_deep_entry(
    n: usize,
    j: usize,
    s_max: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    k_t3w_req: Option<i32>,
    rpp_steps: usize,
    sc: &mut RppSubCache,
) -> (BigRat, QuarticRppN3DeepEntry) {
    let (mut best_fj, base_ent) = synthesize_rpp_n3_entry(
        n, j, s_max, w_lo, w_hi, ge_list, prev_fs, k_t3w_req, rpp_steps, sc,
    );
    let mut best_ent = QuarticRppN3DeepEntry::N3(base_ent);

    if j >= 2 {
        let ni = n as i32;
        let ji = j as i32;
        let g = BigRat::from_i128(1, (n + 1) as i128);
        let half = BigRat::half();
        let two = BigRat::from_int(2);
        let four = BigRat::from_int(4);
        let col_rhs = half.sub(&g).sq();
        let r_den: i128 = 5000;
        let k2_max = n - j;
        let k2_min = k2_max.saturating_sub(6).max(2);

        let use_s1 = 2 <= j && j - 1 <= s_max;
        let use_s2 = 3 <= j && j - 2 <= s_max;
        let use_s3 = 4 <= j && j - 3 <= s_max;
        let hi_s = s_max.min(j - 1);
        let hi1 = if hi_s == j - 1 && use_s1 { hi_s - 1 } else { hi_s };
        let hi2 = if hi1 == j - 2 && use_s2 { hi1 - 1 } else { hi1 };
        let s_dir_f = if hi2 == j - 3 && use_s3 { hi2 - 1 } else { hi2 };

        let lim_k_req = k_t3w_req
            .filter(|&k| k > 0)
            .map(|k| t3w_lim_for_k(n, k as usize));
        let pf_vec = prev_fs.to_vec();

        let fj_hi_f = (2.0 * col_rhs.to_f64()).min(best_fj.to_f64() * 2.0);
        if fj_hi_f > best_fj.to_f64() * 1.005 {
            let mut lo_f = best_fj.to_f64();
            let mut hi_f = fj_hi_f;
            for _ in 0..rpp_steps {
                let mid_f = 0.5 * (lo_f + hi_f);
                let mid_q = BigRat::from_i128((mid_f * 1_000_000.0).floor() as i128, 1_000_000);
                if mid_q <= best_fj {
                    lo_f = mid_f;
                    continue;
                }
                let mut rq = BigRat::from_i128((0.5 * mid_q.to_f64().sqrt() * (r_den as f64)).ceil() as i128, r_den);
                if four.mul(&rq.sq()) < mid_q {
                    rq = rq.add(&BigRat::from_i128(1, r_den));
                }
                if two.mul(&rq.sq()) > col_rhs {
                    hi_f = mid_f;
                    continue;
                }
                let rt_cap: Option<BigRat> = if k_t3w_req == Some(-1) {
                    Some(mid_q.mul(&BigRat::from_i128(999, 4000)))
                } else if let Some(ref lk) = lim_k_req {
                    if &mid_q <= lk {
                        Some(lk.mul(&BigRat::from_i128(999, 4000)))
                    } else {
                        None
                    }
                } else {
                    None
                };

                let mut ok_mid = true;
                let mut max_rt = BigRat::zero();

                // 1. s = j - 1
                let mut s1_row: Option<RppN3WfPair> = None;
                if use_s1 {
                    let wff1 = tail_ge_list_wf_floor(ge_list, j - 1);
                    let k1 = (j, rq.clone(), pf_vec.clone(), mid_q.clone(), w_lo.clone(), w_hi.clone(), wff1);
                    let res1 = if let Some(v) = sc.s1_n3.get(&k1) {
                        v.clone()
                    } else {
                        let v = synthesize_rpp_n3_sjm1_wf_row(n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q);
                        sc.s1_n3.insert(k1, v.clone());
                        v
                    };
                    if let Some(r1) = res1 {
                        s1_row = Some(r1);
                    } else {
                        ok_mid = false;
                    }
                }

                // 2. s = j - 2 (upgraded to RppN3Rank2EntryDeep)
                let mut s2_row: Option<RppN3DeepSjm2Row> = None;
                if ok_mid && use_s2 {
                    let k2 = (j, rq.clone(), pf_vec.clone(), mid_q.clone(), rt_cap.clone(), w_lo.clone(), w_hi.clone(), ge_list.to_vec());
                    let res2 = if let Some(v) = sc.s2_deep.get(&k2) {
                        v.clone()
                    } else {
                        let v = synthesize_rpp_n3_deep_sjm2_row(
                            n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q, rt_cap.as_ref(), sc,
                        );
                        sc.s2_deep.insert(k2, v.clone());
                        v
                    };
                    if let Some((row2, rt2)) = res2 {
                        if rt2 > max_rt {
                            max_rt = rt2;
                        }
                        s2_row = Some(row2);
                    } else {
                        ok_mid = false;
                    }
                }

                // 3. s = j - 3 (W2-a + W2-b + W2-c)
                let mut s3_row: Option<RppN3DeepSjm3Row> = None;
                if ok_mid && use_s3 {
                    let k3 = (j, rq.clone(), pf_vec.clone(), mid_q.clone(), rt_cap.clone(), w_lo.clone(), w_hi.clone(), ge_list.to_vec());
                    let res3 = if let Some(v) = sc.s3_deep.get(&k3) {
                        v.clone()
                    } else {
                        let v = synthesize_rpp_n3_deep_sjm3_row(
                            n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q, rt_cap.as_ref(), sc,
                        );
                        sc.s3_deep.insert(k3, v.clone());
                        v
                    };
                    if let Some((row3, rt3)) = res3 {
                        if rt3 > max_rt {
                            max_rt = rt3;
                        }
                        s3_row = Some(row3);
                    } else {
                        ok_mid = false;
                    }
                }

                // 4. s = 0 (with deep rank-2 + optional rank3First rank-3 handoff)
                let mut s0_sk2 = n + 1;
                let mut s0_r2 = Vec::new();
                let mut s0_sk3 = n + 1;
                let mut s0_r3 = Vec::new();
                let mut s0_r3_first = false;
                if ok_mid {
                    let ck0 = (j, rq.clone(), w_lo.clone(), w_hi.clone());
                    let sk_opt = if let Some(&v) = sc.s0_deep.get(&ck0) {
                        v
                    } else {
                        let mut found = None;
                        if two.mul(&rq.sq()) <= col_rhs {
                            for sk in (k2_min..=(k2_max + 1)).rev() {
                                let sk_eff = if sk > k2_max { n + 1 } else { sk };
                                if check_rpp_s0_tang_skip(ni, ji, &g, &rq, w_lo, w_hi, sk_eff as i32) {
                                    found = Some(sk_eff);
                                    break;
                                }
                            }
                        }
                        sc.s0_deep.insert(ck0, found);
                        found
                    };
                    if let Some(sk) = sk_opt {
                        s0_sk2 = sk;
                        if let Some((r2v, sk3v, r3v, r3f, rt0)) = synthesize_deep_cascade_for_s2(
                            n, j, 0, w_lo, w_hi, ge_list, prev_fs, sk, &mid_q, rt_cap.as_ref(), sc,
                        ) {
                            if rt0 > max_rt {
                                max_rt = rt0;
                            }
                            s0_r2 = r2v;
                            s0_sk3 = sk3v;
                            s0_r3 = r3v;
                            s0_r3_first = r3f;
                        } else {
                            ok_mid = false;
                        }
                    } else {
                        ok_mid = false;
                    }
                }

                // 5. 1 <= s <= s_dir_f (with deep rank-2 + optional rank3First rank-3 handoff)
                let mut c_rows_full = Vec::new();
                if ok_mid {
                    for s_v in 1..=s_dir_f {
                        let wff = tail_ge_list_wf_floor(ge_list, s_v);
                        let cks = (j, s_v, rq.clone(), w_lo.clone(), w_hi.clone(), wff.clone());
                        let sr_opt = if let Some(v) = sc.s_row_deep.get(&cks) {
                            v.clone()
                        } else {
                            let kf = n - s_v;
                            let svh = BigRat::from_i128(s_v as i128, 2);
                            let kfh = BigRat::from_i128(kf as i128, 2);
                            let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&svh));
                            let hi_a = kfh.clone().min(w_hi.clone());
                            let lo_b = wff.clone().max(w_lo.sub(&svh));
                            let hi_b = kfh.min(w_hi.sub(&half));
                            let mut sk_cands = vec![n + 1];
                            if j >= s_v + 2 && k2_min <= k2_max {
                                for sk in (k2_min..=k2_max).rev() {
                                    sk_cands.push(sk);
                                }
                            }
                            let mut res_s = None;
                            for sk_eff in sk_cands {
                                if let Some(ca) = synthesize_wf_partition_skip_deep(
                                    ni, ji, s_v as i32, &g, &rq, w_hi, sk_eff as i32, true, &lo_a, &hi_a, 24,
                                ) {
                                    if let Some(cb) = synthesize_wf_partition_skip_deep(
                                        ni, ji, s_v as i32, &g, &rq, w_hi, sk_eff as i32, false, &lo_b, &hi_b, 24,
                                    ) {
                                        res_s = Some(((ca, cb), sk_eff));
                                        break;
                                    }
                                }
                            }
                            sc.s_row_deep.insert(cks, res_s.clone());
                            res_s
                        };
                        if let Some(((ca, cb), sk_s)) = sr_opt {
                            if let Some((r2_s, sk3_s, r3_s, r3f_s, rt_s)) = synthesize_deep_cascade_for_s2(
                                n, j, s_v, w_lo, w_hi, ge_list, prev_fs, sk_s, &mid_q, rt_cap.as_ref(), sc,
                            ) {
                                if rt_s > max_rt {
                                    max_rt = rt_s;
                                }
                                c_rows_full.push(RppN3DeepColoopRow {
                                    cells_a: ca,
                                    cells_b: cb,
                                    s2_skip: sk_s,
                                    s2_rank2: r2_s,
                                    s3_skip: sk3_s,
                                    s3_rank3: r3_s,
                                    rank3_first: r3f_s,
                                });
                            } else {
                                ok_mid = false;
                                break;
                            }
                        } else {
                            ok_mid = false;
                            break;
                        }
                    }
                }

                if ok_mid {
                    best_fj = mid_q;
                    best_ent = QuarticRppN3DeepEntry::AnisoN3Deep {
                        j,
                        s_max,
                        r_rad: rq,
                        r_t3w_sq: max_rt,
                        s0_skip2: s0_sk2,
                        s0_rank2: s0_r2,
                        s0_skip3: s0_sk3,
                        s0_rank3: s0_r3,
                        s0_rank3_first: s0_r3_first,
                        coloop_rows: c_rows_full,
                        sjm3_row: s3_row,
                        sjm2_row: s2_row,
                        sjm1_row: s1_row,
                    };
                    lo_f = mid_f;
                } else {
                    hi_f = mid_f;
                }
            }
        }
    }
    (best_fj, best_ent)
}

fn check_rpp_n3_rank2_deep_fj(j: usize, fj: &BigRat, prev_fs: &[BigRat], entries: &[RppN3Rank2EntryDeep]) -> bool {
    let one = BigRat::one();
    let four = BigRat::from_int(4);
    for ent in entries {
        for cd in ent.cells_a.iter().chain(ent.cells_b.iter()) {
            let c = cd.cell();
            let c1 = four.mul(&c.r1.sq());
            let ok = if c.lam == one {
                lift_aniso1_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
            } else {
                lift_aniso2_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
            };
            if !ok {
                return false;
            }
        }
    }
    true
}

fn check_rpp_n3_rank3_deep_fj(j: usize, fj: &BigRat, prev_fs: &[BigRat], entries: &[RppN3Rank3EntryDeep]) -> bool {
    let one = BigRat::one();
    let four = BigRat::from_int(4);
    for ent in entries {
        for cd in ent.cells_a.iter().chain(ent.cells_b.iter()) {
            let c = cd.cell();
            let c1 = four.mul(&c.r1.sq());
            let ok = if c.lam == one {
                lift_aniso2_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
            } else {
                lift_aniso3_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
            };
            if !ok {
                return false;
            }
        }
    }
    true
}

fn check_rpp_n3_sjm3_wf_cell_fj(j: usize, fj: &BigRat, prev_fs: &[BigRat], wf: &RppN3Sjm3WfCell) -> bool {
    match wf {
        RppN3Sjm3WfCell::Iso { .. } => true,
        RppN3Sjm3WfCell::Aniso3Sjm3(c) => {
            let c3 = BigRat::from_int(4).mul(&c.r1.sq());
            fj >= &c3 && lift_aniso3_ge(j, &c3, &c.alpha_sq, prev_fs, fj)
        }
    }
}

pub fn check_rpp_n3_deep_entry_fj_bound(ent: &QuarticRppN3DeepEntry, fj: &BigRat, prev_fs: &[BigRat]) -> bool {
    match ent {
        QuarticRppN3DeepEntry::N3(e) => check_rpp_n3_entry_fj_bound(e, fj, prev_fs),
        QuarticRppN3DeepEntry::AnisoN3Deep {
            j,
            s_max,
            r_rad,
            s0_rank2,
            s0_rank3,
            coloop_rows,
            sjm3_row,
            sjm2_row,
            sjm1_row,
            ..
        } => {
            if !fj.is_nonneg() || fj > &BigRat::from_int(4).mul(&r_rad.sq()) {
                return false;
            }
            if !check_rpp_n3_rank2_deep_fj(*j, fj, prev_fs, s0_rank2)
                || !check_rpp_n3_rank3_deep_fj(*j, fj, prev_fs, s0_rank3)
            {
                return false;
            }
            for row in coloop_rows {
                if !check_rpp_n3_rank2_deep_fj(*j, fj, prev_fs, &row.s2_rank2)
                    || !check_rpp_n3_rank3_deep_fj(*j, fj, prev_fs, &row.s3_rank3)
                {
                    return false;
                }
            }
            if let Some(row3) = sjm3_row {
                if 4 <= *j && *j - 3 <= *s_max {
                    for wf in row3.cells_a.iter().chain(row3.cells_b.iter()) {
                        if !check_rpp_n3_sjm3_wf_cell_fj(*j, fj, prev_fs, wf) {
                            return false;
                        }
                    }
                    if !check_rpp_n3_rank2_deep_fj(*j, fj, prev_fs, &row3.s2_rank2)
                        || !check_rpp_n3_rank3_deep_fj(*j, fj, prev_fs, &row3.s3_rank3)
                    {
                        return false;
                    }
                }
            }
            if let Some(row2) = sjm2_row {
                if 3 <= *j && *j - 2 <= *s_max {
                    for wf in row2.cells_a.iter().chain(row2.cells_b.iter()) {
                        if !check_rpp_n3_wf_cell_fj(*j, fj, prev_fs, wf) {
                            return false;
                        }
                    }
                    if !check_rpp_n3_rank2_deep_fj(*j, fj, prev_fs, &row2.s2_rank2) {
                        return false;
                    }
                }
            }
            if let Some((ca1, cb1)) = sjm1_row {
                if 2 <= *j && *j - 1 <= *s_max {
                    for wf in ca1.iter().chain(cb1.iter()) {
                        if !check_rpp_n3_wf_cell_fj(*j, fj, prev_fs, wf) {
                            return false;
                        }
                    }
                }
            }
            true
        }
    }
}

// ============================================================================
// Wave N3-W3 Dual `(s2_skip, s3_skip)` R++ Synthesizer (`QuarticN3DeepKernelW3`)
// ============================================================================

/// Wave N3-W3 sharpened rank-2 deep flat cover with finer small-`W_G` knots (`1/2000, 1/200, 1/40, 1/10`)
/// and extended `lam` grid, strictly additive to `--mode n3-w3`.
#[allow(clippy::too_many_arguments)]
fn synthesize_rpp_n3_rank2_deep_entries_w3(
    n: usize,
    j: usize,
    s: usize,
    s3_skip: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    skip_min_k: usize,
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
) -> Option<(Vec<RppN3Rank2EntryDeep>, BigRat)> {
    if skip_min_k > n {
        return Some((Vec::new(), BigRat::zero()));
    }
    if j < s + 2 {
        return None;
    }
    if skip_min_k > n - j {
        return Some((Vec::new(), BigRat::zero()));
    }
    let ni = n as i32;
    let ji = j as i32;
    let si = s as i32;
    let s3i = s3_skip as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let one_m_2g_sq = one.sub(&two.mul(&g)).sq();
    let r_den: i128 = 5000;
    let k_lo = 2.max(skip_min_k);
    let k_hi = n - j;
    let mut entries = Vec::new();
    let mut max_t3w_sq = BigRat::zero();
    let w_hi_f = w_hi.to_f64();
    let prev_fs_f: Vec<f64> = prev_fs.iter().map(|x| x.to_f64()).collect();
    let fj_target_f = fj_target.to_f64();
    let rt_cap_f = r_t3w_sq_cap.map(|x| x.to_f64());

    let lam_cands_pos = [
        BigRat::zero(),
        BigRat::one(),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(3, 8),
        BigRat::from_i128(1, 8),
        BigRat::from_i128(5, 8),
        BigRat::from_i128(7, 8),
    ];
    let lam_cands_zero = [BigRat::zero()];
    let knots = [
        BigRat::from_i128(1, 2000),
        BigRat::from_i128(1, 200),
        BigRat::from_i128(1, 40),
        BigRat::from_i128(1, 10),
    ];

    for k_g in k_lo..=k_hi {
        let kgi = k_g as i32;
        let nmk_h = BigRat::from_i128((n - k_g) as i128, 2);
        let kg_h = BigRat::from_i128(k_g as i128, 2);
        let lo_a = half.clone().max(w_lo.sub(&nmk_h));
        let hi_a = kg_h.clone().min(w_hi.clone());
        let lo_b = tail_ge_list_wf_floor(ge_list, n - k_g).max(w_lo.sub(&nmk_h));
        let hi_b = kg_h.min(w_hi.sub(&half));

        let make_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> Option<RppN3Rank2CellDeep> {
            let lams: &[BigRat] = if cl.is_pos() { &lam_cands_pos } else { &lam_cands_zero };
            let cl_f = cl.to_f64();
            let ch_f = ch.to_f64();
            for lam in lams {
                let lam_f = lam.to_f64();
                let (r1_est, r2_est, _, lv_est) = est_r2_r1_sharp_opt_f(
                    ni, ji, si, kgi, s3i, w_hi_f, case_a, cl_f, ch_f, lam_f, true, rt_cap_f,
                    &prev_fs_f,
                );
                if r1_est <= 0.0 || r2_est <= 0.0 || lv_est < fj_target_f * 0.992 {
                    continue;
                }
                let h_off_s = if lam.is_zero() {
                    one.clone()
                } else {
                    one.add(&lam.sq().mul(&half).div(cl))
                };
                let mut r2_cap =
                    ((one_m_2g_sq.to_f64() / (8.0 * h_off_s.to_f64())).sqrt() * (r_den as f64)).floor() as i128;
                if let Some(cap) = r_t3w_sq_cap {
                    let c_t3w = ((cap.to_f64() / h_off_s.to_f64()).sqrt() * (r_den as f64)).floor() as i128;
                    r2_cap = r2_cap.min(c_t3w);
                }
                if r2_cap < 1 {
                    continue;
                }

                let r2_est_i = r2_cap.min(((r2_est * (r_den as f64)).floor() as i128).max(1));
                let r1_est_i = r2_est_i.min(((r1_est * (r_den as f64)).floor() as i128).max(1));

                let try_pair = |r1_i: i128, r2_i: i128| -> Option<RppN3Rank2CellDeep> {
                    if r1_i < 1 || r2_i < 1 || r1_i > r2_i {
                        return None;
                    }
                    let r1q = BigRat::from_i128(r1_i, r_den);
                    let r2q = BigRat::from_i128(r2_i, r_den);
                    let r_t3w_sq = r2q.sq().mul(&h_off_s);
                    if let Some(cap) = r_t3w_sq_cap {
                        if &r_t3w_sq > cap {
                            return None;
                        }
                    }
                    let a2 = snap_alpha_sq(&r1q, &r2q);
                    let c1 = four.mul(&r1q.sq());
                    let lift_ok = if lam == &one {
                        lift_aniso1_ge(j, &c1, &a2, prev_fs, fj_target)
                    } else {
                        lift_aniso2_ge(j, &c1, &a2, prev_fs, fj_target)
                    };
                    if !lift_ok {
                        return None;
                    }
                    if s3_skip > n && check_rpp_n2_cell(ni, ji, si, kgi, w_hi, case_a, cl, ch, lam, &a2, &r1q, &r2q) {
                        return Some(RppN3Rank2CellDeep::Base(RppN2CellQ {
                            w_lo: cl.clone(),
                            w_hi: ch.clone(),
                            lam: lam.clone(),
                            alpha_sq: a2,
                            r1: r1q,
                            r2: r2q,
                        }));
                    }
                    let m1_drop = compute_sharp_m1_drop_q(ni, kgi, &r1q, &r_t3w_sq)?;
                    if check_rpp_n2_cell_sharp(
                        ni, ji, si, kgi, s3i, w_hi, &m1_drop, case_a, true, cl, ch, lam, &a2, &r1q, &r2q,
                    ) {
                        return Some(RppN3Rank2CellDeep::Sharp {
                            c: RppN2CellQ {
                                w_lo: cl.clone(),
                                w_hi: ch.clone(),
                                lam: lam.clone(),
                                alpha_sq: a2,
                                r1: r1q,
                                r2: r2q,
                            },
                            m1_drop,
                            use_max_card: true,
                        });
                    }
                    None
                };

                for &dr2 in &[0i128, 1, 2, 5, 10] {
                    let r2_i = (r2_est_i - dr2).max(1);
                    for &dr1 in &[0i128, 1, 3] {
                        let r1_i = (r1_est_i - dr1).min(r2_i).max(1);
                        if let Some(cell) = try_pair(r1_i, r2_i) {
                            return Some(cell);
                        }
                    }
                    for &mult1 in &[95i128, 88, 80] {
                        let r1_i = ((r1_est_i * mult1) / 100).min(r2_i).max(1);
                        if let Some(cell) = try_pair(r1_i, r2_i) {
                            return Some(cell);
                        }
                    }
                }
            }
            None
        };

        let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> Option<Vec<RppN3Rank2CellDeep>> {
            if hi_r < lo_r {
                return Some(Vec::new());
            }
            let mut out = Vec::new();
            let mut pts = vec![lo_r.clone()];
            for kp in &knots {
                if kp > lo_r && kp < hi_r {
                    pts.push(kp.clone());
                }
            }
            pts.push(hi_r.clone());
            let mut stack: Vec<(BigRat, BigRat, usize)> = pts
                .windows(2)
                .rev()
                .map(|w| (w[0].clone(), w[1].clone(), 0usize))
                .collect();
            while let Some((cl, ch, depth)) = stack.pop() {
                if let Some(c) = make_cell(case_a, &cl, &ch) {
                    out.push(c);
                    if out.len() > 28 {
                        return None;
                    }
                    continue;
                }
                if depth >= 5 || out.len() + stack.len() >= 28 {
                    return None;
                }
                let mid = cl.add(&ch).div(&two);
                stack.push((mid.clone(), ch, depth + 1));
                stack.push((cl, mid, depth + 1));
            }
            out.sort_by(|a, b| a.w_lo().cmp(b.w_lo()));
            if check_cover_generic(lo_r, hi_r, &out, |c| c.w_lo(), |c| c.w_hi()) {
                Some(out)
            } else {
                None
            }
        };

        let ca = cover(true, &lo_a, &hi_a)?;
        let cb = cover(false, &lo_b, &hi_b)?;
        for cd in ca.iter().chain(cb.iter()) {
            let c = cd.cell();
            let h_os = if c.lam.is_zero() {
                one.clone()
            } else {
                one.add(&c.lam.sq().mul(&half).div(&c.w_lo))
            };
            let v = c.r2.sq().mul(&h_os);
            if v > max_t3w_sq {
                max_t3w_sq = v;
            }
        }
        entries.push(RppN3Rank2EntryDeep {
            k_g,
            cells_a: ca,
            cells_b: cb,
        });
    }
    Some((entries, max_t3w_sq))
}

#[allow(clippy::too_many_arguments)]
fn get_r2_w3_cached(
    n: usize,
    j: usize,
    s: usize,
    s3_skip: usize,
    s2_skip: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
) -> Option<(Vec<RppN3Rank2EntryDeep>, BigRat)> {
    if s2_skip > n || s2_skip > n - j {
        return Some((Vec::new(), BigRat::zero()));
    }
    let key = (
        j,
        s,
        s3_skip,
        s2_skip,
        prev_fs.to_vec(),
        fj_target.clone(),
        r_t3w_sq_cap.cloned(),
        w_lo.clone(),
        w_hi.clone(),
        ge_list.to_vec(),
    );
    if let Some(v) = sc.r2_w3.get(&key) {
        return v.clone();
    }
    let v = synthesize_rpp_n3_rank2_deep_entries_w3(
        n, j, s, s3_skip, w_lo, w_hi, ge_list, prev_fs, s2_skip, fj_target, r_t3w_sq_cap,
    );
    sc.r2_w3.insert(key, v.clone());
    v
}

#[allow(clippy::too_many_arguments)]
fn synthesize_deep_flat_cascade_w3(
    n: usize,
    j: usize,
    s: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    s2_skip: usize,
    s3_skip: usize,
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
) -> Option<(Vec<RppN3Rank2EntryDeep>, Vec<RppN3Rank3EntryDeep>, bool, BigRat)> {
    let need2 = s2_skip <= n - j;
    let need3 = s3_skip <= n - j + 1;
    if !need2 && !need3 {
        return Some((Vec::new(), Vec::new(), false, BigRat::zero()));
    }
    if need2 && !need3 {
        let (r2, rt2) = get_r2_w3_cached(n, j, s, n + 1, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc)?;
        return Some((r2, Vec::new(), false, rt2));
    }
    if !need2 && need3 {
        let (r3, rt3) = get_r3_deep_cached(n, j, s, n + 1, s3_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc)?;
        return Some((Vec::new(), r3, true, rt3));
    }
    if let Some((r3, rt3)) = get_r3_deep_cached(n, j, s, n + 1, s3_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc) {
        if let Some((r2, rt2)) = get_r2_w3_cached(n, j, s, s3_skip, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc) {
            return Some((r2, r3, true, rt2.max(rt3)));
        }
    }
    if let Some((r2, rt2)) = get_r2_w3_cached(n, j, s, n + 1, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc) {
        if let Some((r3, rt3)) = get_r3_deep_cached(n, j, s, s2_skip, s3_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc) {
            return Some((r2, r3, false, rt2.max(rt3)));
        }
    }
    None
}

/// Wave N3-W3 sharpened `s = j - 2` row synthesizer: finer small-`W_F` knots (`1/2000, 1/200, 1/40, 1/10`),
/// finer `r1` grid, and `r2_w3` rank-2 cover.
#[allow(clippy::too_many_arguments)]
fn synthesize_rpp_n3_deep_sjm2_row_w3(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
) -> Option<(RppN3DeepSjm2Row, BigRat)> {
    if j < 3 || j > n - 2 {
        return None;
    }
    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let s = j - 2;
    let k_f = n - s;
    let k2_max = n - j;
    let k2_min = k2_max.saturating_sub(6).max(3);
    let wff = tail_ge_list_wf_floor(ge_list, s);
    let sh = BigRat::from_i128(s as i128, 2);
    let kfh = BigRat::from_i128(k_f as i128, 2);
    let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&sh));
    let hi_a = kfh.clone().min(w_hi.clone());
    let lo_b = wff.max(w_lo.sub(&sh));
    let hi_b = kfh.min(w_hi.sub(&half));
    let r_den: i128 = 5000;
    let one_m_2g_sq_f = one.sub(&two.mul(&g)).sq().to_f64();
    let f1 = prev_fs.first().cloned().unwrap_or_else(BigRat::zero);
    let lams_iso = [
        BigRat::zero(),
        BigRat::from_i128(1, 8),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 8),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
    ];
    let knots = [
        BigRat::from_i128(1, 2000),
        BigRat::from_i128(1, 200),
        BigRat::from_i128(1, 40),
        BigRat::from_i128(1, 10),
    ];

    let mut sk_cands = vec![n + 1];
    if k2_min <= k2_max {
        for sk in (k2_min..=k2_max).rev() {
            sk_cands.push(sk);
        }
    }

    for s2_skip in sk_cands {
        let try_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> Option<RppN3WfCell> {
            for lv in &lams_iso {
                if lv.is_pos() && !cl.is_pos() {
                    continue;
                }
                if check_coloop_lambda_tang_cell_skip(ni, ji, s as i32, &g, rq, w_hi, s2_skip as i32, case_a, cl, ch, lv) {
                    return Some(RppN3WfCell::Iso {
                        w_lo: cl.clone(),
                        w_hi: ch.clone(),
                        lam: lv.clone(),
                    });
                }
            }
            let r1_cap_fj = ((fj_target.to_f64() / 4.0).max(0.0).sqrt() * (r_den as f64)).floor() as i128;
            let r1_cap_bud = ((one_m_2g_sq_f / 8.0).sqrt() * (r_den as f64)).floor() as i128;
            if cl.is_pos() {
                let r2_max_i = ((one_m_2g_sq_f / (8.0 * (1.0 + 0.5 / cl.to_f64()))).sqrt() * (r_den as f64)).floor() as i128;
                let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
                if hi1 >= 1 && r2_max_i >= 1 {
                    let r2q = BigRat::from_i128(r2_max_i, r_den);
                    let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
                    while lo1 <= hi1_cur {
                        let m1 = (lo1 + hi1_cur) / 2;
                        let r1q = BigRat::from_i128(m1, r_den);
                        let c_tst = RppN2CellQ {
                            w_lo: cl.clone(),
                            w_hi: ch.clone(),
                            lam: one.clone(),
                            alpha_sq: one.clone(),
                            r1: r1q,
                            r2: r2q.clone(),
                        };
                        if check_rpp_n2_sjm2_aniso2_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c_tst) {
                            best1 = m1;
                            lo1 = m1 + 1;
                        } else {
                            hi1_cur = m1 - 1;
                        }
                    }
                    if best1 >= 1 {
                        for &mult in &[100i128, 90, 80, 70, 60, 50] {
                            let b1 = ((best1 * mult) / 100).max(1);
                            let r1q = BigRat::from_i128(b1, r_den);
                            let a2 = snap_alpha_sq(&r1q, &r2q);
                            let c1 = four.mul(&r1q.sq());
                            if &c1 <= fj_target {
                                let c = RppN2CellQ {
                                    w_lo: cl.clone(),
                                    w_hi: ch.clone(),
                                    lam: one.clone(),
                                    alpha_sq: a2.clone(),
                                    r1: r1q,
                                    r2: r2q.clone(),
                                };
                                if check_rpp_n2_sjm2_aniso2_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c) {
                                    if lift_aniso2_ge(j, &c1, &a2, prev_fs, fj_target) {
                                        return Some(RppN3WfCell::Aniso2(c));
                                    }
                                    if j == 3 {
                                        if let Some(cells) = build_coupled_j3_d2_cells(&f1, &c1, &a2, fj_target) {
                                            return Some(RppN3WfCell::Aniso2CoupledJ3 { c, cells });
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let r2_max_i = r1_cap_bud;
            let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
            if hi1 >= 1 && r2_max_i >= 1 {
                let r2q = BigRat::from_i128(r2_max_i, r_den);
                let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
                while lo1 <= hi1_cur {
                    let m1 = (lo1 + hi1_cur) / 2;
                    let r1q = BigRat::from_i128(m1, r_den);
                    let c_tst = RppN2CellQ {
                        w_lo: cl.clone(),
                        w_hi: ch.clone(),
                        lam: BigRat::zero(),
                        alpha_sq: one.clone(),
                        r1: r1q,
                        r2: r2q.clone(),
                    };
                    if check_rpp_n3_sjm2_aniso3_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c_tst) {
                        best1 = m1;
                        lo1 = m1 + 1;
                    } else {
                        hi1_cur = m1 - 1;
                    }
                }
                if best1 >= 1 {
                    for &mult in &[100i128, 90, 80, 70, 60] {
                        let b1 = ((best1 * mult) / 100).max(1);
                        let r1q = BigRat::from_i128(b1, r_den);
                        let a2 = snap_alpha_sq(&r1q, &r2q);
                        let c3 = four.mul(&r1q.sq());
                        if &c3 <= fj_target && lift_aniso3_ge(j, &c3, &a2, prev_fs, fj_target) {
                            let c = RppN2CellQ {
                                w_lo: cl.clone(),
                                w_hi: ch.clone(),
                                lam: BigRat::zero(),
                                alpha_sq: a2,
                                r1: r1q,
                                r2: r2q.clone(),
                            };
                            if check_rpp_n3_sjm2_aniso3_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c) {
                                return Some(RppN3WfCell::Aniso3(c));
                            }
                        }
                    }
                }
            }
            None
        };

        let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> Option<Vec<RppN3WfCell>> {
            if hi_r < lo_r {
                return Some(Vec::new());
            }
            let mut out = Vec::new();
            let mut pts = vec![lo_r.clone()];
            for kp in &knots {
                if kp > lo_r && kp < hi_r {
                    pts.push(kp.clone());
                }
            }
            pts.push(hi_r.clone());
            let mut stack: Vec<(BigRat, BigRat, usize)> = pts
                .windows(2)
                .rev()
                .map(|w| (w[0].clone(), w[1].clone(), 0usize))
                .collect();
            while let Some((cl, ch, depth)) = stack.pop() {
                if let Some(cell) = try_cell(case_a, &cl, &ch) {
                    out.push(cell);
                    if out.len() > 24 {
                        return None;
                    }
                    continue;
                }
                if depth >= 5 || out.len() + stack.len() >= 24 {
                    return None;
                }
                let mid = cl.add(&ch).div(&two);
                stack.push((mid.clone(), ch, depth + 1));
                stack.push((cl, mid, depth + 1));
            }
            out.sort_by(|a, b| a.w_lo().cmp(b.w_lo()));
            if check_rpp_n3_cover_wf(lo_r, hi_r, &out) {
                Some(out)
            } else {
                None
            }
        };

        let ca = match cover(true, &lo_a, &hi_a) {
            Some(v) => v,
            None => continue,
        };
        let cb = match cover(false, &lo_b, &hi_b) {
            Some(v) => v,
            None => continue,
        };
        if let Some((s2_r2, rt_s2)) = get_r2_w3_cached(
            n, j, s, n + 1, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc,
        ) {
            return Some((
                RppN3DeepSjm2Row {
                    cells_a: ca,
                    cells_b: cb,
                    s2_skip,
                    s2_rank2: s2_r2,
                },
                rt_s2,
            ));
        }
    }
    None
}

/// Dual-skip deep flat cascade for Wave N3-W3 `s = 0` and `1 <= s <= sDirectMax`:
/// Guarantees returned `(s2_eff, r2, s3_eff, r3, r3_first, max_rt)` satisfies
/// `s2_eff <= s2_req`, `s3_eff <= s3_req`, and `checkDeepFlatCascadeQ == true`.
#[allow(clippy::too_many_arguments)]
fn synthesize_deep_cascade_dual(
    n: usize,
    j: usize,
    s: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    s2_req: usize,
    s3_req: usize,
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
) -> Option<(usize, Vec<RppN3Rank2EntryDeep>, usize, Vec<RppN3Rank3EntryDeep>, bool, BigRat)> {
    let s3_safe = if j >= s + 3 { s3_req } else { n + 1 };
    if let Some((r2, r3, r3f, rt)) = synthesize_deep_flat_cascade_w3(
        n, j, s, w_lo, w_hi, ge_list, prev_fs, s2_req, s3_safe, fj_target, r_t3w_sq_cap, sc,
    ) {
        return Some((s2_req, r2, s3_safe, r3, r3f, rt));
    }
    let k2_max = n - j;
    let k2_min = k2_max.saturating_sub(6).max(2);
    // If rank-2 is needed and j >= s + 3, try tightening s3_skip below s3_safe with rank3First = true.
    if s2_req <= k2_max && j >= s + 3 {
        let k3_max = (n - j + 1).min(n - s - 1);
        let k3_min = k3_max.saturating_sub(6).max(3);
        let s3_hi = s3_safe.saturating_sub(1).min(k3_max);
        if k3_min <= s3_hi {
            for s3_sk in (k3_min..=s3_hi).rev() {
                if let Some((r3, rt3)) = get_r3_deep_cached(
                    n, j, s, n + 1, s3_sk, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc,
                ) {
                    if let Some((r2, rt2)) = get_r2_w3_cached(
                        n, j, s, s3_sk, s2_req, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc,
                    ) {
                        return Some((s2_req, r2, s3_sk, r3, true, rt2.max(rt3)));
                    }
                }
            }
        }
    }
    // Symmetrically, if rank-3 is needed and j >= s + 2, try tightening s2_skip below s2_req with rank3First = false.
    if j >= s + 3 && s3_safe <= n - j + 1 && j >= s + 2 {
        let s2_hi = s2_req.saturating_sub(1).min(k2_max);
        if k2_min <= s2_hi {
            for s2_sk in (k2_min..=s2_hi).rev() {
                if let Some((r2, rt2)) = get_r2_w3_cached(
                    n, j, s, n + 1, s2_sk, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc,
                ) {
                    if let Some((r3, rt3)) = get_r3_deep_cached(
                        n, j, s, s2_sk, s3_safe, w_lo, w_hi, ge_list, prev_fs, fj_target, r_t3w_sq_cap, sc,
                    ) {
                        return Some((s2_sk, r2, s3_safe, r3, false, rt2.max(rt3)));
                    }
                }
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn synthesize_wf_partition_skip3_deep(
    n: i32,
    j: i32,
    s: i32,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    s2_skip: i32,
    s3_skip: i32,
    case_a: bool,
    wf_min: &BigRat,
    wf_max: &BigRat,
    max_cells: usize,
) -> Option<Vec<ColoopWfCell>> {
    if wf_max < wf_min {
        return Some(Vec::new());
    }
    let lams = [
        BigRat::zero(),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 8),
    ];
    let mut out = Vec::new();
    let p1 = BigRat::from_i128(1, 2000);
    let p2 = BigRat::from_i128(1, 40);
    let mut stack = if wf_min < &p1 && wf_max > &p2 {
        vec![(p2.clone(), wf_max.clone(), 0usize), (p1.clone(), p2, 0), (wf_min.clone(), p1, 0)]
    } else if wf_min < &p1 && wf_max > &p1 {
        vec![(p1.clone(), wf_max.clone(), 0usize), (wf_min.clone(), p1, 0)]
    } else if wf_min < &p2 && wf_max > &p2 {
        vec![(p2.clone(), wf_max.clone(), 0usize), (wf_min.clone(), p2, 0)]
    } else {
        vec![(wf_min.clone(), wf_max.clone(), 0usize)]
    };
    let two = BigRat::from_int(2);
    while let Some((lo, hi, depth)) = stack.pop() {
        let mut found = None;
        for lv in &lams {
            if lv.is_pos() && !lo.is_pos() {
                continue;
            }
            if check_coloop_lambda_tang_cell_skip3(
                n, j, s, g, r, w_hi, s2_skip, s3_skip, case_a, &lo, &hi, lv,
            ) {
                found = Some(lv.clone());
                break;
            }
        }
        if let Some(lv) = found {
            out.push(ColoopWfCell { wf_lo: lo, wf_hi: hi, lam: lv });
            if out.len() > max_cells {
                return None;
            }
            continue;
        }
        if depth >= 5 || out.len() + stack.len() >= max_cells {
            return None;
        }
        let mid = lo.add(&hi).div(&two);
        stack.push((mid.clone(), hi, depth + 1));
        stack.push((lo, mid, depth + 1));
    }
    out.sort_by(|a, b| a.wf_lo.cmp(&b.wf_lo));
    if check_cover_generic(wf_min, wf_max, &out, |c| &c.wf_lo, |c| &c.wf_hi) {
        Some(out)
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
fn synthesize_rpp_n3_deep_sjm3_row_w3(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    r_t3w_sq_cap: Option<&BigRat>,
    sc: &mut RppSubCache,
) -> Option<(RppN3DeepSjm3Row, BigRat)> {
    if j < 4 || j > n - 2 {
        return None;
    }
    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let s = j - 3;
    let k_f = n - s;
    let k2_max = n - j;
    let k2_min = k2_max.saturating_sub(6).max(3);
    let k3_max = (n - j + 1).min(k_f - 1);
    let k3_min = k3_max.saturating_sub(6).max(3);
    let wff = tail_ge_list_wf_floor(ge_list, s);
    let sh = BigRat::from_i128(s as i128, 2);
    let kfh = BigRat::from_i128(k_f as i128, 2);
    let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&sh));
    let hi_a = kfh.clone().min(w_hi.clone());
    let lo_b = wff.max(w_lo.sub(&sh));
    let hi_b = kfh.min(w_hi.sub(&half));
    let r_den: i128 = 5000;
    let one_m_2g_sq_f = one.sub(&two.mul(&g)).sq().to_f64();
    let lams_iso = [
        BigRat::zero(),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 8),
    ];

    let mut s2_cands = vec![n + 1];
    if k2_min <= k2_max {
        for sk in (k2_min..=k2_max).rev() {
            s2_cands.push(sk);
        }
    }
    let mut s3_cands = vec![n + 1];
    if k3_min <= k3_max {
        for sk in (k3_min..=k3_max).rev() {
            s3_cands.push(sk);
        }
    }

    for &s3_skip in &s3_cands {
        for &s2_skip in &s2_cands {
            let try_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> Option<RppN3Sjm3WfCell> {
                for lv in &lams_iso {
                    if lv.is_pos() && !cl.is_pos() {
                        continue;
                    }
                    if check_coloop_lambda_tang_cell_skip3(
                        ni, ji, s as i32, &g, rq, w_hi, s2_skip as i32, s3_skip as i32, case_a, cl, ch, lv,
                    ) {
                        return Some(RppN3Sjm3WfCell::Iso {
                            w_lo: cl.clone(),
                            w_hi: ch.clone(),
                            lam: lv.clone(),
                        });
                    }
                }
                if !cl.is_pos() {
                    return None;
                }
                let r1_cap_fj = ((fj_target.to_f64() / 4.0).max(0.0).sqrt() * (r_den as f64)).floor() as i128;
                let r1_cap_bud = ((one_m_2g_sq_f / 8.0).sqrt() * (r_den as f64)).floor() as i128;
                let r2_max_i = ((one_m_2g_sq_f / (8.0 * (1.0 + 0.5 / cl.to_f64()))).sqrt() * (r_den as f64)).floor() as i128;
                let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
                if hi1 < 1 || r2_max_i < 1 {
                    return None;
                }
                let r2q = BigRat::from_i128(r2_max_i, r_den);
                let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
                while lo1 <= hi1_cur {
                    let m1 = (lo1 + hi1_cur) / 2;
                    let r1q = BigRat::from_i128(m1, r_den);
                    if check_rpp_n3_sjm3_aniso3_skip(
                        ni, ji, s2_skip as i32, s3_skip as i32, w_hi, case_a, cl, ch, &one, &one, &r1q, &r2q,
                    ) {
                        best1 = m1;
                        lo1 = m1 + 1;
                    } else {
                        hi1_cur = m1 - 1;
                    }
                }
                if best1 >= 1 {
                    let prev_fs_f: Vec<f64> = prev_fs.iter().map(|x| x.to_f64()).collect();
                    let best1_f = (best1 as f64) / (r_den as f64);
                    let r2_f = (r2_max_i as f64) / (r_den as f64);
                    let r1_sq_m = best1_f * best1_f;
                    let r2_sq_m = r2_f * r2_f;
                    let mut cands_b1: Vec<i128> = Vec::with_capacity(12);
                    for &a2_g in &[1.0_f64, 0.78, 0.60, 0.45, 0.32, 0.22, 0.14, 0.08, 0.04] {
                        let r1_c = r1_sq_m.min(a2_g * r2_sq_m).sqrt();
                        let b1 = ((r1_c * (r_den as f64)).floor() as i128).clamp(1, best1);
                        let a2_act = ((b1 as f64) / (r2_max_i as f64)).powi(2).clamp(1e-9, 1.0);
                        let c3_f = 4.0 * ((b1 as f64) / (r_den as f64)).powi(2);
                        if lift_aniso3_f(j, c3_f, a2_act, &prev_fs_f) >= fj_target.to_f64() * 0.992
                            && !cands_b1.contains(&b1)
                        {
                            cands_b1.push(b1);
                        }
                    }
                    if cands_b1.is_empty() {
                        cands_b1.push(best1);
                    }
                    for b1 in cands_b1 {
                        let r1q = BigRat::from_i128(b1, r_den);
                        let a2 = snap_alpha_sq(&r1q, &r2q);
                        let c3 = four.mul(&r1q.sq());
                        if &c3 <= fj_target
                            && lift_aniso3_ge(j, &c3, &a2, prev_fs, fj_target)
                            && check_rpp_n3_sjm3_aniso3_skip(
                                ni, ji, s2_skip as i32, s3_skip as i32, w_hi, case_a, cl, ch, &one, &a2, &r1q, &r2q,
                            )
                        {
                            return Some(RppN3Sjm3WfCell::Aniso3Sjm3(RppN2CellQ {
                                w_lo: cl.clone(),
                                w_hi: ch.clone(),
                                lam: one.clone(),
                                alpha_sq: a2,
                                r1: r1q,
                                r2: r2q.clone(),
                            }));
                        }
                    }
                }
                None
            };

            let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> Option<Vec<RppN3Sjm3WfCell>> {
                if hi_r < lo_r {
                    return Some(Vec::new());
                }
                let mut out = Vec::new();
                let p1 = BigRat::from_i128(1, 2000);
                let p2 = BigRat::from_i128(1, 40);
                let mut stack = if lo_r < &p1 && hi_r > &p2 {
                    vec![(p2.clone(), hi_r.clone(), 0usize), (p1.clone(), p2, 0), (lo_r.clone(), p1, 0)]
                } else if lo_r < &p1 && hi_r > &p1 {
                    vec![(p1.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p1, 0)]
                } else if lo_r < &p2 && hi_r > &p2 {
                    vec![(p2.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p2, 0)]
                } else {
                    vec![(lo_r.clone(), hi_r.clone(), 0usize)]
                };
                while let Some((cl, ch, depth)) = stack.pop() {
                    if let Some(cell) = try_cell(case_a, &cl, &ch) {
                        out.push(cell);
                        if out.len() > 20 {
                            return None;
                        }
                        continue;
                    }
                    if depth >= 5 || out.len() + stack.len() >= 20 {
                        return None;
                    }
                    let mid = cl.add(&ch).div(&two);
                    stack.push((mid.clone(), ch, depth + 1));
                    stack.push((cl, mid, depth + 1));
                }
                out.sort_by(|a, b| a.w_lo().cmp(b.w_lo()));
                if check_cover_generic(lo_r, hi_r, &out, |c| c.w_lo(), |c| c.w_hi()) {
                    Some(out)
                } else {
                    None
                }
            };

            let ca = match cover(true, &lo_a, &hi_a) {
                Some(v) => v,
                None => continue,
            };
            let cb = match cover(false, &lo_b, &hi_b) {
                Some(v) => v,
                None => continue,
            };
            if let Some((s2_r2, s3_r3, r3_first, rt_cas)) = synthesize_deep_flat_cascade_w3(
                n, j, s, w_lo, w_hi, ge_list, prev_fs, s2_skip, s3_skip, fj_target, r_t3w_sq_cap, sc,
            ) {
                return Some((
                    RppN3DeepSjm3Row {
                        cells_a: ca,
                        cells_b: cb,
                        s2_skip,
                        s2_rank2: s2_r2,
                        s3_skip,
                        s3_rank3: s3_r3,
                        rank3_first: r3_first,
                    },
                    rt_cas,
                ));
            }
        }
    }
    None
}

/// Wave N3-W3 sharpened `s = j - 1` row synthesizer: fixes small positive `lo_b` pre-splitting
/// (`lo_r < 1/2000`, `1/40`, `1/10`) so clean `--ge` cuts (`s_t = 5, 6`) never regress `s = j - 1`,
/// searches a finer `r1` grid, and allows `Aniso1Coupled` for all `j >= 3`.
#[allow(clippy::too_many_arguments)]
fn synthesize_rpp_n3_sjm1_wf_row_w3(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
) -> Option<RppN3WfPair> {
    if j < 2 || j > n - 2 {
        return None;
    }
    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let s = j - 1;
    let k_f = n - s;
    let wff = tail_ge_list_wf_floor(ge_list, s);
    let sh = BigRat::from_i128(s as i128, 2);
    let kfh = BigRat::from_i128(k_f as i128, 2);
    let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&sh));
    let hi_a = kfh.clone().min(w_hi.clone());
    let lo_b = wff.max(w_lo.sub(&sh));
    let hi_b = kfh.min(w_hi.sub(&half));
    let r_den: i128 = 5000;
    let one_m_2g_sq_f = one.sub(&two.mul(&g)).sq().to_f64();
    let f1 = prev_fs.first().cloned().unwrap_or_else(BigRat::zero);
    let lams_iso = [
        BigRat::zero(),
        BigRat::from_i128(1, 8),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 8),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
    ];

    let try_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> Option<RppN3WfCell> {
        for lv in &lams_iso {
            if lv.is_pos() && !cl.is_pos() {
                continue;
            }
            if check_coloop_lambda_tang_cell_skip(ni, ji, s as i32, &g, rq, w_hi, (n + 1) as i32, case_a, cl, ch, lv) {
                return Some(RppN3WfCell::Iso {
                    w_lo: cl.clone(),
                    w_hi: ch.clone(),
                    lam: lv.clone(),
                });
            }
        }
        let r1_cap_fj = ((fj_target.to_f64() / 4.0).max(0.0).sqrt() * (r_den as f64)).floor() as i128;
        let r1_cap_bud = ((one_m_2g_sq_f / 8.0).sqrt() * (r_den as f64)).floor() as i128;

        // 1. Try lam = 1, d_1 = 1 (aniso1, aniso1CoupledJ2, aniso1Coupled) when cl > 0
        if cl.is_pos() {
            let r2_max_i = ((one_m_2g_sq_f / (8.0 * (1.0 + 0.5 / cl.to_f64()))).sqrt() * (r_den as f64)).floor() as i128;
            let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
            if hi1 >= 1 && r2_max_i >= 1 {
                let r2q = BigRat::from_i128(r2_max_i, r_den);
                let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
                while lo1 <= hi1_cur {
                    let m1 = (lo1 + hi1_cur) / 2;
                    let r1q = BigRat::from_i128(m1, r_den);
                    let c_tst = RppN2CellQ {
                        w_lo: cl.clone(),
                        w_hi: ch.clone(),
                        lam: one.clone(),
                        alpha_sq: one.clone(),
                        r1: r1q,
                        r2: r2q.clone(),
                    };
                    if check_rpp_n2_sjm1_aniso1(ni, ji, w_hi, case_a, &c_tst) {
                        best1 = m1;
                        lo1 = m1 + 1;
                    } else {
                        hi1_cur = m1 - 1;
                    }
                }
                if best1 >= 1 {
                    for &mult in &[100i128, 90, 80, 70, 60, 50] {
                        let b1 = ((best1 * mult) / 100).max(1);
                        let r1q = BigRat::from_i128(b1, r_den);
                        let a2 = snap_alpha_sq(&r1q, &r2q);
                        let c1 = four.mul(&r1q.sq());
                        if &c1 <= fj_target {
                            let c = RppN2CellQ {
                                w_lo: cl.clone(),
                                w_hi: ch.clone(),
                                lam: one.clone(),
                                alpha_sq: a2.clone(),
                                r1: r1q,
                                r2: r2q.clone(),
                            };
                            if check_rpp_n2_sjm1_aniso1(ni, ji, w_hi, case_a, &c) {
                                if lift_aniso1_ge(j, &c1, &a2, prev_fs, fj_target) {
                                    return Some(RppN3WfCell::Aniso1(c));
                                }
                                if j == 2 {
                                    if let Some(cells) = build_coupled_j2_cells(&f1, &c1, &a2, fj_target) {
                                        return Some(RppN3WfCell::Aniso1CoupledJ2 {
                                            c,
                                            a1: BigRat::zero(),
                                            b1: BigRat::zero(),
                                            cells,
                                        });
                                    }
                                } else if j <= 8 {
                                    if let Some(cells) = build_coupled_d1_cells(j, &c1, &a2, fj_target, prev_fs) {
                                        return Some(RppN3WfCell::Aniso1Coupled { c, cells });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // 2. Try lam = 0, d_1 = 2 (aniso2, aniso2CoupledJ3)
        let r2_max_i = r1_cap_bud;
        let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
        if hi1 >= 1 && r2_max_i >= 1 {
            let r2q = BigRat::from_i128(r2_max_i, r_den);
            let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
            while lo1 <= hi1_cur {
                let m1 = (lo1 + hi1_cur) / 2;
                let r1q = BigRat::from_i128(m1, r_den);
                let c_tst = RppN2CellQ {
                    w_lo: cl.clone(),
                    w_hi: ch.clone(),
                    lam: BigRat::zero(),
                    alpha_sq: one.clone(),
                    r1: r1q,
                    r2: r2q.clone(),
                };
                if check_rpp_n2_sjm1_aniso2(ni, ji, w_hi, case_a, &c_tst) {
                    best1 = m1;
                    lo1 = m1 + 1;
                } else {
                    hi1_cur = m1 - 1;
                }
            }
            if best1 >= 1 {
                for &mult in &[100i128, 90, 80, 70, 60] {
                    let b1 = ((best1 * mult) / 100).max(1);
                    let r1q = BigRat::from_i128(b1, r_den);
                    let a2 = snap_alpha_sq(&r1q, &r2q);
                    let c1 = four.mul(&r1q.sq());
                    if &c1 <= fj_target {
                        let c = RppN2CellQ {
                            w_lo: cl.clone(),
                            w_hi: ch.clone(),
                            lam: BigRat::zero(),
                            alpha_sq: a2.clone(),
                            r1: r1q,
                            r2: r2q.clone(),
                        };
                        if check_rpp_n2_sjm1_aniso2(ni, ji, w_hi, case_a, &c) {
                            if lift_aniso2_ge(j, &c1, &a2, prev_fs, fj_target) {
                                return Some(RppN3WfCell::Aniso2(c));
                            }
                            if j == 3 {
                                if let Some(cells) = build_coupled_j3_d2_cells(&f1, &c1, &a2, fj_target) {
                                    return Some(RppN3WfCell::Aniso2CoupledJ3 { c, cells });
                                }
                            }
                        }
                    }
                }
            }
        }
        None
    };

    let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> Option<Vec<RppN3WfCell>> {
        if hi_r < lo_r {
            return Some(Vec::new());
        }
        let mut out = Vec::new();
        let knots = [
            BigRat::from_i128(1, 2000),
            BigRat::from_i128(1, 200),
            BigRat::from_i128(1, 40),
            BigRat::from_i128(1, 10),
        ];
        let mut pts = vec![lo_r.clone()];
        for kp in &knots {
            if kp > lo_r && kp < hi_r {
                pts.push(kp.clone());
            }
        }
        pts.push(hi_r.clone());
        let mut stack: Vec<(BigRat, BigRat, usize)> = pts
            .windows(2)
            .rev()
            .map(|w| (w[0].clone(), w[1].clone(), 0usize))
            .collect();
        while let Some((cl, ch, depth)) = stack.pop() {
            if let Some(cell) = try_cell(case_a, &cl, &ch) {
                out.push(cell);
                if out.len() > 24 {
                    return None;
                }
                continue;
            }
            if depth >= 5 || out.len() + stack.len() >= 24 {
                return None;
            }
            let mid = cl.add(&ch).div(&two);
            stack.push((mid.clone(), ch, depth + 1));
            stack.push((cl, mid, depth + 1));
        }
        out.sort_by(|a, b| a.w_lo().cmp(b.w_lo()));
        if check_rpp_n3_cover_wf(lo_r, hi_r, &out) {
            Some(out)
        } else {
            None
        }
    };

    let ca = cover(true, &lo_a, &hi_a)?;
    let cb = cover(false, &lo_b, &hi_b)?;
    Some((ca, cb))
}

/// Upgrade an already-synthesized Wave N3-W2 `(base_fj, base_deep)` entry to Wave N3-W3 tag `4`
/// (`.anisoN3DeepW3`) STRICTLY when dual `(s2Skip, s3Skip)` on `s = 0`, `1 <= s <= sDirectMax`,
/// or `s = j - 3` `.iso` cells achieves a strictly larger `F_j > base_fj`.
#[allow(clippy::too_many_arguments)]
pub fn synthesize_rpp_n3_deep_w3_entry_from_base(
    n: usize,
    j: usize,
    s_max: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    k_t3w_req: Option<i32>,
    rpp_steps: usize,
    base_fj: BigRat,
    base_deep: QuarticRppN3DeepEntry,
    sc: &mut RppSubCache,
) -> (BigRat, QuarticRppN3DeepW3Entry) {
    let mut best_fj = base_fj;
    let mut best_ent = QuarticRppN3DeepW3Entry::Deep(base_deep);

    // Allow j >= 2 so `sjm1_w3` knot-splitting benefits low levels cleanly;
    // ρ = 3 skips remain disabled (s3_skip = n + 1) whenever j < s + 3.
    if j < 2 {
        return (best_fj, best_ent);
    }

    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let col_rhs = half.sub(&g).sq();
    let r_den: i128 = 5000;
    let k2_max = n - j;
    let k2_min = k2_max.saturating_sub(6).max(2);
    let k3_max_s0 = (n - j + 1).min(n - 1);
    let k3_min_s0 = k3_max_s0.saturating_sub(6).max(3);

    let use_s1 = 2 <= j && j - 1 <= s_max;
    let use_s2 = 3 <= j && j - 2 <= s_max;
    let use_s3 = 4 <= j && j - 3 <= s_max;
    let hi_s = s_max.min(j - 1);
    let hi1 = if hi_s == j - 1 && use_s1 { hi_s - 1 } else { hi_s };
    let hi2 = if hi1 == j - 2 && use_s2 { hi1 - 1 } else { hi1 };
    let s_dir_f = if hi2 == j - 3 && use_s3 { hi2 - 1 } else { hi2 };

    let lim_k_req = k_t3w_req
        .filter(|&k| k > 0)
        .map(|k| t3w_lim_for_k(n, k as usize));
    let pf_vec = prev_fs.to_vec();

    let fj_hi_f = (2.0 * col_rhs.to_f64()).min(best_fj.to_f64() * 2.5);
    if fj_hi_f > best_fj.to_f64() * 1.005 {
        let mut lo_f = best_fj.to_f64();
        let mut hi_f = fj_hi_f;
        for _ in 0..rpp_steps {
            let mid_f = 0.5 * (lo_f + hi_f);
            let mid_q = BigRat::from_i128((mid_f * 1_000_000.0).floor() as i128, 1_000_000);
            if mid_q <= best_fj {
                lo_f = mid_f;
                continue;
            }
            let mut rq = BigRat::from_i128((0.5 * mid_q.to_f64().sqrt() * (r_den as f64)).ceil() as i128, r_den);
            if four.mul(&rq.sq()) < mid_q {
                rq = rq.add(&BigRat::from_i128(1, r_den));
            }
            if two.mul(&rq.sq()) > col_rhs {
                hi_f = mid_f;
                continue;
            }
            let rt_cap: Option<BigRat> = if k_t3w_req == Some(-1) {
                Some(mid_q.mul(&BigRat::from_i128(999, 4000)))
            } else if let Some(ref lk) = lim_k_req {
                if &mid_q <= lk {
                    Some(lk.mul(&BigRat::from_i128(999, 4000)))
                } else {
                    None
                }
            } else {
                None
            };

            let mut ok_mid = true;
            let mut max_rt = BigRat::zero();

            // 1. s = j - 1 (Wave N3-W3: fixed lo_r < p1/p2/p3 pre-split + extended Aniso1Coupled)
            let mut s1_row: Option<RppN3WfPair> = None;
            if use_s1 {
                let wff1 = tail_ge_list_wf_floor(ge_list, j - 1);
                let k1 = (j, rq.clone(), pf_vec.clone(), mid_q.clone(), w_lo.clone(), w_hi.clone(), wff1);
                let res1 = if let Some(v) = sc.s1_w3.get(&k1) {
                    v.clone()
                } else {
                    let v = synthesize_rpp_n3_sjm1_wf_row_w3(n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q);
                    sc.s1_w3.insert(k1, v.clone());
                    v
                };
                if let Some(r1) = res1 {
                    s1_row = Some(r1);
                } else {
                    ok_mid = false;
                }
            }

            // 2. s = j - 2 (Wave N3-W3: finer knots + finer r1 grid + r2_w3)
            let mut s2_row: Option<RppN3DeepSjm2Row> = None;
            if ok_mid && use_s2 {
                let k2 = (j, rq.clone(), pf_vec.clone(), mid_q.clone(), rt_cap.clone(), w_lo.clone(), w_hi.clone(), ge_list.to_vec());
                let res2 = if let Some(v) = sc.s2_w3.get(&k2) {
                    v.clone()
                } else {
                    let v = synthesize_rpp_n3_deep_sjm2_row_w3(
                        n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q, rt_cap.as_ref(), sc,
                    );
                    sc.s2_w3.insert(k2, v.clone());
                    v
                };
                if let Some((row2, rt2)) = res2 {
                    if rt2 > max_rt {
                        max_rt = rt2;
                    }
                    s2_row = Some(row2);
                } else {
                    ok_mid = false;
                }
            }

            // 3. s = j - 3 (Wave N3-W3: .iso cells also skip s3_skip!)
            let mut s3_row: Option<RppN3DeepSjm3Row> = None;
            if ok_mid && use_s3 {
                let k3 = (j, rq.clone(), pf_vec.clone(), mid_q.clone(), rt_cap.clone(), w_lo.clone(), w_hi.clone(), ge_list.to_vec());
                let res3 = if let Some(v) = sc.s3_w3.get(&k3) {
                    v.clone()
                } else {
                    let v = synthesize_rpp_n3_deep_sjm3_row_w3(
                        n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q, rt_cap.as_ref(), sc,
                    );
                    sc.s3_w3.insert(k3, v.clone());
                    v
                };
                if let Some((row3, rt3)) = res3 {
                    if rt3 > max_rt {
                        max_rt = rt3;
                    }
                    s3_row = Some(row3);
                } else {
                    ok_mid = false;
                }
            }

            // 4. s = 0 (Wave N3-W3: checkRppS0TangSkip3Q dual (s2_skip, s3_skip)!)
            let mut s0_sk2 = n + 1;
            let mut s0_r2 = Vec::new();
            let mut s0_sk3 = n + 1;
            let mut s0_r3 = Vec::new();
            let mut s0_r3_first = false;
            if ok_mid {
                let ck0 = (j, rq.clone(), w_lo.clone(), w_hi.clone());
                let sk_opt = if let Some(&v) = sc.s0_w3.get(&ck0) {
                    v
                } else {
                    let mut found = None;
                    if j < 3 {
                        if two.mul(&rq.sq()) <= col_rhs {
                            for sk in (k2_min..=(k2_max + 1)).rev() {
                                let sk_eff = if sk > k2_max { n + 1 } else { sk };
                                if check_rpp_s0_tang_skip3(
                                    ni, ji, &g, &rq, w_lo, w_hi, sk_eff as i32, (n + 1) as i32,
                                ) {
                                    found = Some((sk_eff, n + 1));
                                    break;
                                }
                            }
                        }
                    } else if two.mul(&rq.sq()) <= col_rhs
                        && check_rpp_s0_tang_skip3(
                            ni, ji, &g, &rq, w_lo, w_hi, k2_min as i32, k3_min_s0 as i32,
                        )
                    {
                        // ρ = 2 and ρ = 3 are 100% separable in checkRppS0TangSkip3Q:
                        let mut s2_best = k2_min;
                        for sk in (k2_min..=(k2_max + 1)).rev() {
                            let sk_eff = if sk > k2_max { n + 1 } else { sk };
                            if check_rpp_s0_tang_skip3(
                                ni, ji, &g, &rq, w_lo, w_hi, sk_eff as i32, k3_min_s0 as i32,
                            ) {
                                s2_best = sk_eff;
                                break;
                            }
                        }
                        let mut s3_best = k3_min_s0;
                        for sk in (k3_min_s0..=(k3_max_s0 + 1)).rev() {
                            let sk_eff = if sk > k3_max_s0 { n + 1 } else { sk };
                            if check_rpp_s0_tang_skip3(
                                ni, ji, &g, &rq, w_lo, w_hi, s2_best as i32, sk_eff as i32,
                            ) {
                                s3_best = sk_eff;
                                break;
                            }
                        }
                        found = Some((s2_best, s3_best));
                    }
                    sc.s0_w3.insert(ck0, found);
                    found
                };
                if let Some((sk2_req, sk3_req)) = sk_opt {
                    if let Some((sk2_e, r2v, sk3_e, r3v, r3f, rt0)) = synthesize_deep_cascade_dual(
                        n, j, 0, w_lo, w_hi, ge_list, prev_fs, sk2_req, sk3_req, &mid_q, rt_cap.as_ref(), sc,
                    ) {
                        if rt0 > max_rt {
                            max_rt = rt0;
                        }
                        s0_sk2 = sk2_e;
                        s0_r2 = r2v;
                        s0_sk3 = sk3_e;
                        s0_r3 = r3v;
                        s0_r3_first = r3f;
                    } else {
                        ok_mid = false;
                    }
                } else {
                    ok_mid = false;
                }
            }

            // 5. 1 <= s <= s_dir_f (Wave N3-W3: checkColoopLambdaTangRowSkip3Q dual (s2_skip, s3_skip)!)
            let mut c_rows_full = Vec::new();
            if ok_mid {
                for s_v in 1..=s_dir_f {
                    let wff = tail_ge_list_wf_floor(ge_list, s_v);
                    let cks = (j, s_v, rq.clone(), w_lo.clone(), w_hi.clone(), wff.clone());
                    let sr_opt = if let Some(v) = sc.s_row_w3.get(&cks) {
                        v.clone()
                    } else {
                        let kf = n - s_v;
                        let svh = BigRat::from_i128(s_v as i128, 2);
                        let kfh = BigRat::from_i128(kf as i128, 2);
                        let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&svh));
                        let hi_a = kfh.clone().min(w_hi.clone());
                        let lo_b = wff.clone().max(w_lo.sub(&svh));
                        let hi_b = kfh.min(w_hi.sub(&half));

                        let try_row = |s2_sk: usize, s3_sk: usize| -> Option<ColoopRow> {
                            let ca = synthesize_wf_partition_skip3_deep(
                                ni, ji, s_v as i32, &g, &rq, w_hi, s2_sk as i32, s3_sk as i32, true, &lo_a, &hi_a, 24,
                            )?;
                            let cb = synthesize_wf_partition_skip3_deep(
                                ni, ji, s_v as i32, &g, &rq, w_hi, s2_sk as i32, s3_sk as i32, false, &lo_b, &hi_b, 24,
                            )?;
                            Some((ca, cb))
                        };

                        let res_s = if let Some(row0) = try_row(n + 1, n + 1) {
                            Some((row0, n + 1, n + 1))
                        } else if j < s_v + 3 {
                            // ρ = 3 never appears; only s2_skip applies (s3_skip MUST stay n + 1).
                            let mut found = None;
                            if j >= s_v + 2 && k2_min <= k2_max {
                                for sk in (k2_min..=k2_max).rev() {
                                    if let Some(row) = try_row(sk, n + 1) {
                                        found = Some((row, sk, n + 1));
                                        break;
                                    }
                                }
                            }
                            found
                        } else {
                            let k3_max_s = (n - j + 1).min(kf - 1);
                            let k3_min_s = k3_max_s.saturating_sub(6).max(3);
                            if let Some(row_min) = try_row(k2_min, k3_min_s) {
                                // Maximize s2_skip first (at s3 = k3_min_s), then maximize s3_skip (at s2_best).
                                let mut s2_best = k2_min;
                                let mut row_best = row_min;
                                for sk in ((k2_min + 1)..=(k2_max + 1)).rev() {
                                    let sk_eff = if sk > k2_max { n + 1 } else { sk };
                                    if let Some(row) = try_row(sk_eff, k3_min_s) {
                                        s2_best = sk_eff;
                                        row_best = row;
                                        break;
                                    }
                                }
                                let mut s3_best = k3_min_s;
                                for sk in ((k3_min_s + 1)..=(k3_max_s + 1)).rev() {
                                    let sk_eff = if sk > k3_max_s { n + 1 } else { sk };
                                    if let Some(row) = try_row(s2_best, sk_eff) {
                                        s3_best = sk_eff;
                                        row_best = row;
                                        break;
                                    }
                                }
                                Some((row_best, s2_best, s3_best))
                            } else {
                                None
                            }
                        };
                        sc.s_row_w3.insert(cks, res_s.clone());
                        res_s
                    };
                    if let Some(((ca, cb), sk2_req, sk3_req)) = sr_opt {
                        if let Some((sk2_e, r2_s, sk3_e, r3_s, r3f_s, rt_s)) = synthesize_deep_cascade_dual(
                            n, j, s_v, w_lo, w_hi, ge_list, prev_fs, sk2_req, sk3_req, &mid_q, rt_cap.as_ref(), sc,
                        ) {
                            if rt_s > max_rt {
                                max_rt = rt_s;
                            }
                            c_rows_full.push(RppN3DeepColoopRow {
                                cells_a: ca,
                                cells_b: cb,
                                s2_skip: sk2_e,
                                s2_rank2: r2_s,
                                s3_skip: sk3_e,
                                s3_rank3: r3_s,
                                rank3_first: r3f_s,
                            });
                        } else {
                            ok_mid = false;
                            break;
                        }
                    } else {
                        ok_mid = false;
                        break;
                    }
                }
            }

            if ok_mid {
                best_fj = mid_q;
                best_ent = QuarticRppN3DeepW3Entry::AnisoN3DeepW3 {
                    j,
                    s_max,
                    r_rad: rq,
                    r_t3w_sq: max_rt,
                    s0_skip2: s0_sk2,
                    s0_rank2: s0_r2,
                    s0_skip3: s0_sk3,
                    s0_rank3: s0_r3,
                    s0_rank3_first: s0_r3_first,
                    coloop_rows: c_rows_full,
                    sjm3_row: s3_row,
                    sjm2_row: s2_row,
                    sjm1_row: s1_row,
                };
                lo_f = mid_f;
            } else {
                hi_f = mid_f;
            }
        }
    }
    (best_fj, best_ent)
}

/// Standalone Wave N3-W3 entry synthesizer: runs Wave N3-W2 (`tags 0..3`) first, then upgrades to
/// tag `4` (`.anisoN3DeepW3`) only when dual `s3Skip` strictly improves `F_j`.
#[allow(clippy::too_many_arguments, dead_code)]
pub fn synthesize_rpp_n3_deep_w3_entry(
    n: usize,
    j: usize,
    s_max: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    k_t3w_req: Option<i32>,
    rpp_steps: usize,
    sc: &mut RppSubCache,
) -> (BigRat, QuarticRppN3DeepW3Entry) {
    let (base_fj, base_deep) = synthesize_rpp_n3_deep_entry(
        n, j, s_max, w_lo, w_hi, ge_list, prev_fs, k_t3w_req, rpp_steps, sc,
    );
    synthesize_rpp_n3_deep_w3_entry_from_base(
        n, j, s_max, w_lo, w_hi, ge_list, prev_fs, k_t3w_req, rpp_steps, base_fj, base_deep, sc,
    )
}

/// Exact mirror of Lean `QuarticN3DeepKernelW3.QuarticRppN3DeepW3Entry.checkFjBound`.
pub fn check_rpp_n3_deep_w3_entry_fj_bound(
    ent: &QuarticRppN3DeepW3Entry,
    fj: &BigRat,
    prev_fs: &[BigRat],
) -> bool {
    match ent {
        QuarticRppN3DeepW3Entry::Deep(e) => check_rpp_n3_deep_entry_fj_bound(e, fj, prev_fs),
        QuarticRppN3DeepW3Entry::AnisoN3DeepW3 {
            j,
            s_max,
            r_rad,
            s0_rank2,
            s0_rank3,
            coloop_rows,
            sjm3_row,
            sjm2_row,
            sjm1_row,
            ..
        } => {
            if !fj.is_nonneg() || fj > &BigRat::from_int(4).mul(&r_rad.sq()) {
                return false;
            }
            if !check_rpp_n3_rank2_deep_fj(*j, fj, prev_fs, s0_rank2)
                || !check_rpp_n3_rank3_deep_fj(*j, fj, prev_fs, s0_rank3)
            {
                return false;
            }
            for row in coloop_rows {
                if !check_rpp_n3_rank2_deep_fj(*j, fj, prev_fs, &row.s2_rank2)
                    || !check_rpp_n3_rank3_deep_fj(*j, fj, prev_fs, &row.s3_rank3)
                {
                    return false;
                }
            }
            if let Some(row3) = sjm3_row {
                if 4 <= *j && *j - 3 <= *s_max {
                    for wf in row3.cells_a.iter().chain(row3.cells_b.iter()) {
                        if !check_rpp_n3_sjm3_wf_cell_fj(*j, fj, prev_fs, wf) {
                            return false;
                        }
                    }
                    if !check_rpp_n3_rank2_deep_fj(*j, fj, prev_fs, &row3.s2_rank2)
                        || !check_rpp_n3_rank3_deep_fj(*j, fj, prev_fs, &row3.s3_rank3)
                    {
                        return false;
                    }
                }
            }
            if let Some(row2) = sjm2_row {
                if 3 <= *j && *j - 2 <= *s_max {
                    for wf in row2.cells_a.iter().chain(row2.cells_b.iter()) {
                        if !check_rpp_n3_wf_cell_fj(*j, fj, prev_fs, wf) {
                            return false;
                        }
                    }
                    if !check_rpp_n3_rank2_deep_fj(*j, fj, prev_fs, &row2.s2_rank2) {
                        return false;
                    }
                }
            }
            if let Some((ca1, cb1)) = sjm1_row {
                if 2 <= *j && *j - 1 <= *s_max {
                    for wf in ca1.iter().chain(cb1.iter()) {
                        if !check_rpp_n3_wf_cell_fj(*j, fj, prev_fs, wf) {
                            return false;
                        }
                    }
                }
            }
            true
        }
    }
}

// ============================================================================
// Wave N3-W4: 3-step HKZ-3 Lifts + Zero-Loss Pure-Iso Vor2D (`QuarticN3DeepHkz3LiftKernel`)
// ============================================================================

fn s_direct_max_aniso_n3_deep(
    j: usize,
    s_max: usize,
    sjm3_some: bool,
    sjm2_some: bool,
    sjm1_some: bool,
) -> usize {
    let hi = s_max.min(j.saturating_sub(1));
    let hi1 = if hi == j.saturating_sub(1) && 2 <= j && sjm1_some {
        hi - 1
    } else {
        hi
    };
    let hi2 = if hi1 == j.saturating_sub(2) && 3 <= j && sjm2_some {
        hi1 - 1
    } else {
        hi1
    };
    if hi2 == j.saturating_sub(3) && 4 <= j && sjm3_some {
        hi2 - 1
    } else {
        hi2
    }
}

/// Exact mirror of Lean `QuarticN3DeepHkz3LiftKernel.isPureIsoAnisoN3Deep`.
#[allow(clippy::too_many_arguments)]
pub fn is_pure_iso_aniso_n3_deep(
    n: usize,
    j: usize,
    s_max: usize,
    s0_skip2: usize,
    coloop_rows: &[RppN3DeepColoopRow],
    sjm3_row: Option<&RppN3DeepSjm3Row>,
    sjm2_row: Option<&RppN3DeepSjm2Row>,
    sjm1_row: Option<&RppN3WfPair>,
) -> bool {
    let s_direct_max = s_direct_max_aniso_n3_deep(
        j,
        s_max,
        sjm3_row.is_some(),
        sjm2_row.is_some(),
        sjm1_row.is_some(),
    );
    if !(n - j + if j <= 1 { 1 } else { 0 } < s0_skip2) {
        return false;
    }
    for idx in 0..s_direct_max {
        let s = idx + 1;
        let s2_skip = coloop_rows.get(idx).map(|r| r.s2_skip).unwrap_or(n + 1);
        if !(n - j + if j <= s + 1 { 1 } else { 0 } < s2_skip) {
            return false;
        }
    }
    if let Some(row) = sjm3_row {
        if 4 <= j && j - 3 <= s_max {
            if !(n - j < row.s2_skip)
                || !row.cells_a.iter().all(|c| matches!(c, RppN3Sjm3WfCell::Iso { .. }))
                || !row.cells_b.iter().all(|c| matches!(c, RppN3Sjm3WfCell::Iso { .. }))
            {
                return false;
            }
        }
    }
    if let Some(row) = sjm2_row {
        if 3 <= j && j - 2 <= s_max {
            if !(n - j < row.s2_skip)
                || !row.cells_a.iter().all(|c| matches!(c, RppN3WfCell::Iso { .. }))
                || !row.cells_b.iter().all(|c| matches!(c, RppN3WfCell::Iso { .. }))
            {
                return false;
            }
        }
    }
    if let Some((ca, cb)) = sjm1_row {
        if 2 <= j && j - 1 <= s_max {
            if !ca.iter().all(|c| matches!(c, RppN3WfCell::Iso { .. }))
                || !cb.iter().all(|c| matches!(c, RppN3WfCell::Iso { .. }))
            {
                return false;
            }
        }
    }
    true
}

/// Exact mirror of Lean `QuarticN3DeepHkz3LiftKernel.QuarticRppN3DeepHkz3Entry.isPureIso`.
pub fn is_pure_iso_rpp_n3_deep_hkz3(n: usize, ent: &QuarticRppN3DeepHkz3Entry) -> bool {
    match ent {
        QuarticRppN3DeepHkz3Entry::Deep(QuarticRppN3DeepEntry::AnisoN3Deep {
            j,
            s_max,
            s0_skip2,
            coloop_rows,
            sjm3_row,
            sjm2_row,
            sjm1_row,
            ..
        })
        | QuarticRppN3DeepHkz3Entry::AnisoN3DeepHkz3 {
            j,
            s_max,
            s0_skip2,
            coloop_rows,
            sjm3_row,
            sjm2_row,
            sjm1_row,
            ..
        } => is_pure_iso_aniso_n3_deep(
            n,
            *j,
            *s_max,
            *s0_skip2,
            coloop_rows,
            sjm3_row.as_ref(),
            sjm2_row.as_ref(),
            sjm1_row.as_ref(),
        ),
        _ => false,
    }
}

/// Zero-loss purely-isotropic `Vor2D` synthesizer for `--mode n3-w4`:
/// starts from `.ign` (which uses only `ge_list[0]`), and when `ge_list.len() >= 2 && j >= 2 && s_max >= 1`,
/// upgrades to a purely-isotropic tag-`4` `.AnisoN3DeepHkz3` entry using FULL `ge_list`
/// (with `is_pure_iso = true`, `r_t3w_sq = 0`, 100% sound under `PoolMode::Vor2D`!).
#[allow(clippy::too_many_arguments)]
pub fn synthesize_rpp_n3_deep_hkz3_pure_iso_entry(
    n: usize,
    j: usize,
    s_max: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    rpp_steps: usize,
    sc: &mut RppSubCache,
) -> (BigRat, QuarticRppN3DeepHkz3Entry) {
    let (s_t0, c_t0) = ge_list.first().cloned().unwrap_or((0, BigRat::zero()));
    let half = BigRat::half();
    let five = BigRat::from_int(5);
    let four = BigRat::from_int(4);
    let s_cap = (j - 1).min(s_max);
    let r_den_ign = if w_lo >= &half && w_hi <= &five && j <= 3 { 100_000 } else { 10_000 };
    let sc_key = (j, s_cap, w_lo.clone(), w_hi.clone(), s_t0, c_t0.clone(), r_den_ign);
    let (r_rad_ign, ign_rows) = if let Some(v) = sc.ign_b.get(&sc_key) {
        v.clone()
    } else {
        let v = synthesize_rpp_level_tang_bounded(n, j, s_cap, s_t0, w_lo, w_hi, &c_t0, r_den_ign);
        sc.ign_b.insert(sc_key, v.clone());
        v
    };
    let mut best_fj = four.mul(&r_rad_ign.sq());
    let mut best_ent = QuarticRppN3DeepHkz3Entry::Deep(QuarticRppN3DeepEntry::N3(
        QuarticRppN3Entry::Ign(QuarticRppEntryIgnition {
            j,
            s_max: if s_cap == j - 1 { n } else { s_cap },
            r_rad: r_rad_ign,
            rows: ign_rows,
        }),
    ));
    if ge_list.len() < 2 || j < 2 || s_max == 0 {
        return (best_fj, best_ent);
    }
    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let two = BigRat::from_int(2);
    let col_rhs = half.sub(&g).sq();
    let r_den: i128 = 5000;
    let s_dir_f = s_max.min(j - 1);
    let fj_hi_f = (2.0 * col_rhs.to_f64()).min(best_fj.to_f64() * 2.0);
    if fj_hi_f <= best_fj.to_f64() * 1.002 {
        return (best_fj, best_ent);
    }
    let mut lo_f = best_fj.to_f64();
    let mut hi_f = fj_hi_f;
    for _ in 0..rpp_steps {
        let mid_f = 0.5 * (lo_f + hi_f);
        let mid_q = BigRat::from_i128((mid_f * 1_000_000.0).floor() as i128, 1_000_000);
        if mid_q <= best_fj {
            lo_f = mid_f;
            continue;
        }
        let mut rq = BigRat::from_i128((0.5 * mid_q.to_f64().sqrt() * (r_den as f64)).ceil() as i128, r_den);
        if four.mul(&rq.sq()) < mid_q {
            rq = rq.add(&BigRat::from_i128(1, r_den));
        }
        if two.mul(&rq.sq()) > col_rhs {
            hi_f = mid_f;
            continue;
        }
        if !check_rpp_s0_tang_skip(ni, ji, &g, &rq, w_lo, w_hi, (n + 1) as i32) {
            hi_f = mid_f;
            continue;
        }
        let mut rows = Vec::with_capacity(s_dir_f);
        let mut ok_mid = true;
        for s_v in 1..=s_dir_f {
            let wff = tail_ge_list_wf_floor(ge_list, s_v);
            let kf = n - s_v;
            let svh = BigRat::from_i128(s_v as i128, 2);
            let kfh = BigRat::from_i128(kf as i128, 2);
            let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&svh));
            let hi_a = kfh.clone().min(w_hi.clone());
            let lo_b = wff.max(w_lo.sub(&svh));
            let hi_b = kfh.min(w_hi.sub(&half));
            let ca = match synthesize_wf_partition_skip_deep(
                ni, ji, s_v as i32, &g, &rq, w_hi, (n + 1) as i32, true, &lo_a, &hi_a, 24,
            ) {
                Some(v) => v,
                None => {
                    ok_mid = false;
                    break;
                }
            };
            let cb = match synthesize_wf_partition_skip_deep(
                ni, ji, s_v as i32, &g, &rq, w_hi, (n + 1) as i32, false, &lo_b, &hi_b, 24,
            ) {
                Some(v) => v,
                None => {
                    ok_mid = false;
                    break;
                }
            };
            rows.push(RppN3DeepColoopRow {
                cells_a: ca,
                cells_b: cb,
                s2_skip: n + 1,
                s2_rank2: Vec::new(),
                s3_skip: n + 1,
                s3_rank3: Vec::new(),
                rank3_first: false,
            });
        }
        if ok_mid {
            best_fj = mid_q;
            best_ent = QuarticRppN3DeepHkz3Entry::AnisoN3DeepHkz3 {
                j,
                s_max,
                r_rad: rq,
                r_t3w_sq: BigRat::zero(),
                s0_skip2: n + 1,
                s0_rank2: Vec::new(),
                s0_skip3: n + 1,
                s0_rank3: Vec::new(),
                s0_rank3_first: false,
                coloop_rows: rows,
                sjm3_row: None,
                sjm2_row: None,
                sjm1_row: None,
            };
            lo_f = mid_f;
        } else {
            hi_f = mid_f;
        }
    }
    (best_fj, best_ent)
}

/// Synthesize a Wave N3-W4 `QuarticRppN3DeepHkz3Entry`, starting from the `QCert3` baseline
/// (tags `0..2`) and upgrading to tag `4` (`.anisoN3DeepHkz3`, 3-step HKZ-3 lifts + deep rank-3)
/// strictly when it achieves a higher `F_j`.
#[allow(clippy::too_many_arguments)]
pub fn synthesize_rpp_n3_deep_hkz3_entry(
    n: usize,
    j: usize,
    s_max: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    k_t3w_req: Option<i32>,
    rpp_steps: usize,
    sc: &mut RppSubCache,
) -> (BigRat, QuarticRppN3DeepHkz3Entry) {
    let (mut best_fj, base_ent) = synthesize_rpp_n3_entry(
        n, j, s_max, w_lo, w_hi, ge_list, prev_fs, k_t3w_req, rpp_steps, sc,
    );
    let mut best_ent = QuarticRppN3DeepHkz3Entry::Deep(QuarticRppN3DeepEntry::N3(base_ent));

    if j >= 2 {
        let ni = n as i32;
        let ji = j as i32;
        let g = BigRat::from_i128(1, (n + 1) as i128);
        let half = BigRat::half();
        let two = BigRat::from_int(2);
        let four = BigRat::from_int(4);
        let col_rhs = half.sub(&g).sq();
        let r_den: i128 = 5000;
        let k2_max = n - j;
        let k2_min = k2_max.saturating_sub(6).max(2);

        let use_s1 = 2 <= j && j - 1 <= s_max;
        let use_s2 = 3 <= j && j - 2 <= s_max;
        let use_s3 = 4 <= j && j - 3 <= s_max;
        let hi_s = s_max.min(j - 1);
        let hi1 = if hi_s == j - 1 && use_s1 { hi_s - 1 } else { hi_s };
        let hi2 = if hi1 == j - 2 && use_s2 { hi1 - 1 } else { hi1 };
        let s_dir_f = if hi2 == j - 3 && use_s3 { hi2 - 1 } else { hi2 };

        let lim_k_req = k_t3w_req
            .filter(|&k| k > 0)
            .map(|k| t3w_lim_for_k(n, k as usize));
        let pf_vec = prev_fs.to_vec();

        let fj_hi_f = (2.0 * col_rhs.to_f64()).min(best_fj.to_f64() * 2.0);
        if fj_hi_f > best_fj.to_f64() * 1.005 {
            let mut lo_f = best_fj.to_f64();
            let mut hi_f = fj_hi_f;
            for _ in 0..rpp_steps {
                let mid_f = 0.5 * (lo_f + hi_f);
                let mid_q = BigRat::from_i128((mid_f * 1_000_000.0).floor() as i128, 1_000_000);
                if mid_q <= best_fj {
                    lo_f = mid_f;
                    continue;
                }
                let mut rq = BigRat::from_i128((0.5 * mid_q.to_f64().sqrt() * (r_den as f64)).ceil() as i128, r_den);
                if four.mul(&rq.sq()) < mid_q {
                    rq = rq.add(&BigRat::from_i128(1, r_den));
                }
                if two.mul(&rq.sq()) > col_rhs {
                    hi_f = mid_f;
                    continue;
                }
                let rt_cap: Option<BigRat> = if k_t3w_req == Some(-1) {
                    Some(mid_q.mul(&BigRat::from_i128(999, 4000)))
                } else if let Some(ref lk) = lim_k_req {
                    if &mid_q <= lk {
                        Some(lk.mul(&BigRat::from_i128(999, 4000)))
                    } else {
                        None
                    }
                } else {
                    None
                };

                let mut ok_mid = true;
                let mut max_rt = BigRat::zero();

                // 1. s = j - 1 (3-step HKZ-3 lifts)
                let mut s1_row: Option<RppN3WfPair> = None;
                if use_s1 {
                    let wff1 = tail_ge_list_wf_floor(ge_list, j - 1);
                    let k1 = (j, rq.clone(), pf_vec.clone(), mid_q.clone(), w_lo.clone(), w_hi.clone(), wff1);
                    let res1 = if let Some(v) = sc.s1_n3_hkz3.get(&k1) {
                        v.clone()
                    } else {
                        let v = synthesize_rpp_n3_sjm1_wf_row_mode(
                            n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q, true,
                        );
                        sc.s1_n3_hkz3.insert(k1, v.clone());
                        v
                    };
                    if let Some(r1) = res1 {
                        s1_row = Some(r1);
                    } else {
                        ok_mid = false;
                    }
                }

                // 2. s = j - 2 (3-step HKZ-3 lifts)
                let mut s2_row: Option<RppN3DeepSjm2Row> = None;
                if ok_mid && use_s2 {
                    let k2 = (j, rq.clone(), pf_vec.clone(), mid_q.clone(), rt_cap.clone(), w_lo.clone(), w_hi.clone(), ge_list.to_vec());
                    let res2 = if let Some(v) = sc.s2_deep_hkz3.get(&k2) {
                        v.clone()
                    } else {
                        let v = synthesize_rpp_n3_deep_sjm2_row_mode(
                            n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q, rt_cap.as_ref(), sc, true,
                        );
                        sc.s2_deep_hkz3.insert(k2, v.clone());
                        v
                    };
                    if let Some((row2, rt2)) = res2 {
                        if rt2 > max_rt {
                            max_rt = rt2;
                        }
                        s2_row = Some(row2);
                    } else {
                        ok_mid = false;
                    }
                }

                // 3. s = j - 3 (3-step HKZ-3 lifts)
                let mut s3_row: Option<RppN3DeepSjm3Row> = None;
                if ok_mid && use_s3 {
                    let k3 = (j, rq.clone(), pf_vec.clone(), mid_q.clone(), rt_cap.clone(), w_lo.clone(), w_hi.clone(), ge_list.to_vec());
                    let res3 = if let Some(v) = sc.s3_deep_hkz3.get(&k3) {
                        v.clone()
                    } else {
                        let v = synthesize_rpp_n3_deep_sjm3_row_mode(
                            n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q, rt_cap.as_ref(), sc, true,
                        );
                        sc.s3_deep_hkz3.insert(k3, v.clone());
                        v
                    };
                    if let Some((row3, rt3)) = res3 {
                        if rt3 > max_rt {
                            max_rt = rt3;
                        }
                        s3_row = Some(row3);
                    } else {
                        ok_mid = false;
                    }
                }

                // 4. s = 0 (3-step HKZ-3 lifts in deep rank-2/rank-3 cascade)
                let mut s0_sk2 = n + 1;
                let mut s0_r2 = Vec::new();
                let mut s0_sk3 = n + 1;
                let mut s0_r3 = Vec::new();
                let mut s0_r3_first = false;
                if ok_mid {
                    let ck0 = (j, rq.clone(), w_lo.clone(), w_hi.clone());
                    let sk_opt = if let Some(&v) = sc.s0_deep.get(&ck0) {
                        v
                    } else {
                        let mut found = None;
                        if two.mul(&rq.sq()) <= col_rhs {
                            for sk in (k2_min..=(k2_max + 1)).rev() {
                                let sk_eff = if sk > k2_max { n + 1 } else { sk };
                                if check_rpp_s0_tang_skip(ni, ji, &g, &rq, w_lo, w_hi, sk_eff as i32) {
                                    found = Some(sk_eff);
                                    break;
                                }
                            }
                        }
                        sc.s0_deep.insert(ck0, found);
                        found
                    };
                    if let Some(sk) = sk_opt {
                        s0_sk2 = sk;
                        if let Some((r2v, sk3v, r3v, r3f, rt0)) = synthesize_deep_cascade_for_s2_mode(
                            n, j, 0, w_lo, w_hi, ge_list, prev_fs, sk, &mid_q, rt_cap.as_ref(), sc, true,
                        ) {
                            if rt0 > max_rt {
                                max_rt = rt0;
                            }
                            s0_r2 = r2v;
                            s0_sk3 = sk3v;
                            s0_r3 = r3v;
                            s0_r3_first = r3f;
                        } else {
                            ok_mid = false;
                        }
                    } else {
                        ok_mid = false;
                    }
                }

                // 5. 1 <= s <= s_dir_f (3-step HKZ-3 lifts in deep rank-2/rank-3 cascade)
                let mut c_rows_full = Vec::new();
                if ok_mid {
                    for s_v in 1..=s_dir_f {
                        let wff = tail_ge_list_wf_floor(ge_list, s_v);
                        let cks = (j, s_v, rq.clone(), w_lo.clone(), w_hi.clone(), wff.clone());
                        let sr_opt = if let Some(v) = sc.s_row_deep.get(&cks) {
                            v.clone()
                        } else {
                            let kf = n - s_v;
                            let svh = BigRat::from_i128(s_v as i128, 2);
                            let kfh = BigRat::from_i128(kf as i128, 2);
                            let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&svh));
                            let hi_a = kfh.clone().min(w_hi.clone());
                            let lo_b = wff.clone().max(w_lo.sub(&svh));
                            let hi_b = kfh.min(w_hi.sub(&half));
                            let mut sk_cands = vec![n + 1];
                            if j >= s_v + 2 && k2_min <= k2_max {
                                for sk in (k2_min..=k2_max).rev() {
                                    sk_cands.push(sk);
                                }
                            }
                            let mut res_s = None;
                            for sk_eff in sk_cands {
                                if let Some(ca) = synthesize_wf_partition_skip_deep(
                                    ni, ji, s_v as i32, &g, &rq, w_hi, sk_eff as i32, true, &lo_a, &hi_a, 24,
                                ) {
                                    if let Some(cb) = synthesize_wf_partition_skip_deep(
                                        ni, ji, s_v as i32, &g, &rq, w_hi, sk_eff as i32, false, &lo_b, &hi_b, 24,
                                    ) {
                                        res_s = Some(((ca, cb), sk_eff));
                                        break;
                                    }
                                }
                            }
                            sc.s_row_deep.insert(cks, res_s.clone());
                            res_s
                        };
                        if let Some(((ca, cb), sk_s)) = sr_opt {
                            if let Some((r2_s, sk3_s, r3_s, r3f_s, rt_s)) = synthesize_deep_cascade_for_s2_mode(
                                n, j, s_v, w_lo, w_hi, ge_list, prev_fs, sk_s, &mid_q, rt_cap.as_ref(), sc, true,
                            ) {
                                if rt_s > max_rt {
                                    max_rt = rt_s;
                                }
                                c_rows_full.push(RppN3DeepColoopRow {
                                    cells_a: ca,
                                    cells_b: cb,
                                    s2_skip: sk_s,
                                    s2_rank2: r2_s,
                                    s3_skip: sk3_s,
                                    s3_rank3: r3_s,
                                    rank3_first: r3f_s,
                                });
                            } else {
                                ok_mid = false;
                                break;
                            }
                        } else {
                            ok_mid = false;
                            break;
                        }
                    }
                }

                if ok_mid {
                    best_fj = mid_q;
                    best_ent = QuarticRppN3DeepHkz3Entry::AnisoN3DeepHkz3 {
                        j,
                        s_max,
                        r_rad: rq,
                        r_t3w_sq: max_rt,
                        s0_skip2: s0_sk2,
                        s0_rank2: s0_r2,
                        s0_skip3: s0_sk3,
                        s0_rank3: s0_r3,
                        s0_rank3_first: s0_r3_first,
                        coloop_rows: c_rows_full,
                        sjm3_row: s3_row,
                        sjm2_row: s2_row,
                        sjm1_row: s1_row,
                    };
                    lo_f = mid_f;
                } else {
                    hi_f = mid_f;
                }
            }
        }
    }
    (best_fj, best_ent)
}

fn check_rpp_n3_rank2_deep_fj_n3(j: usize, fj: &BigRat, prev_fs: &[BigRat], entries: &[RppN3Rank2EntryDeep]) -> bool {
    let one = BigRat::one();
    let four = BigRat::from_int(4);
    for ent in entries {
        for cd in ent.cells_a.iter().chain(ent.cells_b.iter()) {
            let c = cd.cell();
            let c1 = four.mul(&c.r1.sq());
            let ok = if c.lam == one {
                lift_aniso1_n3_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
            } else {
                lift_aniso2_n3_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
            };
            if !ok {
                return false;
            }
        }
    }
    true
}

fn check_rpp_n3_rank3_deep_fj_n3(j: usize, fj: &BigRat, prev_fs: &[BigRat], entries: &[RppN3Rank3EntryDeep]) -> bool {
    let one = BigRat::one();
    let four = BigRat::from_int(4);
    for ent in entries {
        for cd in ent.cells_a.iter().chain(ent.cells_b.iter()) {
            let c = cd.cell();
            let c1 = four.mul(&c.r1.sq());
            let ok = if c.lam == one {
                lift_aniso2_n3_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
            } else {
                lift_aniso3_n3_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
            };
            if !ok {
                return false;
            }
        }
    }
    true
}

fn check_rpp_n3_wf_cell_fj_n3(j: usize, fj: &BigRat, prev_fs: &[BigRat], wf: &RppN3WfCell) -> bool {
    let four = BigRat::from_int(4);
    match wf {
        RppN3WfCell::Iso { .. } => true,
        RppN3WfCell::Aniso1(c) => {
            let c1 = four.mul(&c.r1.sq());
            fj >= &c1 && lift_aniso1_n3_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
        }
        RppN3WfCell::Aniso2(c) => {
            let c1 = four.mul(&c.r1.sq());
            fj >= &c1 && lift_aniso2_n3_ge(j, &c1, &c.alpha_sq, prev_fs, fj)
        }
        RppN3WfCell::Aniso3(c) => {
            let c3 = four.mul(&c.r1.sq());
            fj >= &c3 && lift_aniso3_n3_ge(j, &c3, &c.alpha_sq, prev_fs, fj)
        }
        RppN3WfCell::Aniso1Coupled { c, cells } => {
            let c1 = four.mul(&c.r1.sq());
            let fjm1 = if j >= 2 && j - 2 < prev_fs.len() {
                prev_fs[j - 2].clone()
            } else {
                BigRat::zero()
            };
            j >= 2
                && fj >= &c1
                && cells.iter().all(|cl| cl.s_prev_lb <= fjm1)
                && check_lift_coupled_d1_hkz3_n3(j, &c1, &c.alpha_sq, fj, prev_fs, cells)
        }
        RppN3WfCell::Aniso1CoupledJ2 { c, a1, b1, cells } => {
            let c1 = four.mul(&c.r1.sq());
            let f1 = prev_fs.first().cloned().unwrap_or_else(BigRat::zero);
            j == 2
                && fj >= &c1
                && check_lift_j2_hkz3_coupled(&f1, &c1, &c.alpha_sq, a1, b1, &BigRat::zero(), fj, cells)
        }
        RppN3WfCell::Aniso2CoupledJ3 { c, cells } => {
            let c1 = four.mul(&c.r1.sq());
            let f1 = prev_fs.first().cloned().unwrap_or_else(BigRat::zero);
            j == 3
                && fj >= &c1
                && cells.iter().all(|cl| cl.t0_lb <= f1)
                && check_lift_j3_d2_coupled(&f1, &c1, &c.alpha_sq, fj, cells)
        }
    }
}

fn check_rpp_n3_sjm3_wf_cell_fj_n3(j: usize, fj: &BigRat, prev_fs: &[BigRat], wf: &RppN3Sjm3WfCell) -> bool {
    match wf {
        RppN3Sjm3WfCell::Iso { .. } => true,
        RppN3Sjm3WfCell::Aniso3Sjm3(c) => {
            let c3 = BigRat::from_int(4).mul(&c.r1.sq());
            fj >= &c3 && lift_aniso3_n3_ge(j, &c3, &c.alpha_sq, prev_fs, fj)
        }
    }
}

/// Exact mirror of Lean `QuarticN3DeepHkz3LiftKernel.QuarticRppN3DeepHkz3Entry.checkFjBound`.
pub fn check_rpp_n3_deep_hkz3_entry_fj_bound(
    ent: &QuarticRppN3DeepHkz3Entry,
    fj: &BigRat,
    prev_fs: &[BigRat],
) -> bool {
    match ent {
        QuarticRppN3DeepHkz3Entry::Deep(e) => check_rpp_n3_deep_entry_fj_bound(e, fj, prev_fs),
        QuarticRppN3DeepHkz3Entry::AnisoN3DeepHkz3 {
            j,
            s_max,
            r_rad,
            s0_rank2,
            s0_rank3,
            coloop_rows,
            sjm3_row,
            sjm2_row,
            sjm1_row,
            ..
        } => {
            if !fj.is_nonneg() || fj > &BigRat::from_int(4).mul(&r_rad.sq()) {
                return false;
            }
            if !check_rpp_n3_rank2_deep_fj_n3(*j, fj, prev_fs, s0_rank2)
                || !check_rpp_n3_rank3_deep_fj_n3(*j, fj, prev_fs, s0_rank3)
            {
                return false;
            }
            for row in coloop_rows {
                if !check_rpp_n3_rank2_deep_fj_n3(*j, fj, prev_fs, &row.s2_rank2)
                    || !check_rpp_n3_rank3_deep_fj_n3(*j, fj, prev_fs, &row.s3_rank3)
                {
                    return false;
                }
            }
            if let Some(row3) = sjm3_row {
                if 4 <= *j && *j - 3 <= *s_max {
                    for wf in row3.cells_a.iter().chain(row3.cells_b.iter()) {
                        if !check_rpp_n3_sjm3_wf_cell_fj_n3(*j, fj, prev_fs, wf) {
                            return false;
                        }
                    }
                    if !check_rpp_n3_rank2_deep_fj_n3(*j, fj, prev_fs, &row3.s2_rank2)
                        || !check_rpp_n3_rank3_deep_fj_n3(*j, fj, prev_fs, &row3.s3_rank3)
                    {
                        return false;
                    }
                }
            }
            if let Some(row2) = sjm2_row {
                if 3 <= *j && *j - 2 <= *s_max {
                    for wf in row2.cells_a.iter().chain(row2.cells_b.iter()) {
                        if !check_rpp_n3_wf_cell_fj_n3(*j, fj, prev_fs, wf) {
                            return false;
                        }
                    }
                    if !check_rpp_n3_rank2_deep_fj_n3(*j, fj, prev_fs, &row2.s2_rank2) {
                        return false;
                    }
                }
            }
            if let Some((ca1, cb1)) = sjm1_row {
                if 2 <= *j && *j - 1 <= *s_max {
                    for wf in ca1.iter().chain(cb1.iter()) {
                        if !check_rpp_n3_wf_cell_fj_n3(*j, fj, prev_fs, wf) {
                            return false;
                        }
                    }
                }
            }
            true
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rpp_subcache_r2_keys_on_full_ge_list() {
        let w_lo = BigRat::one();
        let w_hi = BigRat::from_i128(41, 40);
        let prev_fs = vec![BigRat::from_i128(1, 2000)];
        let ge1 = vec![(3usize, BigRat::from_i128(1, 200))];
        let ge2 = vec![(6usize, BigRat::from_i128(1, 1000))];
        let mut sc = RppSubCache::default();

        let _ = synthesize_rpp_n2_entry(20, 2, 0, &w_lo, &w_hi, &ge1, &prev_fs, Some(18), 10, &mut sc);
        let (_, ent2) =
            synthesize_rpp_n2_entry(20, 2, 0, &w_lo, &w_hi, &ge2, &prev_fs, Some(18), 10, &mut sc);

        if let QuarticRppN2Entry::AnisoFull { s0_rank2, .. } = ent2 {
            let expected_lo_b = BigRat::from_i128(1, 1000);
            for r2 in &s0_rank2 {
                if r2.k_g == 18 {
                    assert!(
                        !r2.cells_b.is_empty(),
                        "expected non-empty cells_b for k_g=18"
                    );
                    assert!(
                        r2.cells_b[0].w_lo <= expected_lo_b,
                        "stale cache hit: cells_b[0].w_lo={} > lo_b={}",
                        r2.cells_b[0].w_lo,
                        expected_lo_b
                    );
                }
            }
        }
    }

    #[test]
    fn sjm1_wf_row_positive_ge_floor_no_regression() {
        let w_lo = BigRat::from_i128(32, 25);
        let w_hi = BigRat::from_i128(29, 20);
        let prev_fs = vec![
            BigRat::from_i128(2, 1000),
            BigRat::from_i128(4, 1000),
            BigRat::from_i128(6, 1000),
            BigRat::from_i128(8, 1000),
            BigRat::from_i128(10, 1000),
        ];
        let ge_base = vec![
            (3usize, BigRat::from_i128(1, 1000)),
            (3usize, BigRat::from_i128(1, 200)),
            (4usize, BigRat::from_i128(1, 100)),
        ];
        let mut ge_56 = ge_base.clone();
        ge_56.push((5, BigRat::from_i128(1, 100)));
        ge_56.push((6, BigRat::from_i128(1, 100)));
        let mut sc = RppSubCache::default();
        let (fj_base, _) = synthesize_rpp_n3_deep_entry(
            18, 6, 6, &w_lo, &w_hi, &ge_base, &prev_fs, None, 10, &mut sc,
        );
        let (fj_56, _) = synthesize_rpp_n3_deep_entry(
            18, 6, 6, &w_lo, &w_hi, &ge_56, &prev_fs, None, 10, &mut sc,
        );
        assert!(
            fj_56 >= fj_base,
            "adding clean s_t=5,6 ge cuts must not regress F_6: fj_56={} < fj_base={}",
            fj_56.to_f64(),
            fj_base.to_f64()
        );
    }
}
