#![allow(dead_code, unused_imports, unused_variables)]

#[path = "../../../../tools/n2synth/src/bigint.rs"]
mod bigint;
#[path = "../../../../tools/n2synth/src/caps.rs"]
mod caps;
#[path = "../../../../tools/n2synth/src/hw_rpp.rs"]
mod hw_rpp;
#[path = "../../../../tools/n2synth/src/qmath.rs"]
mod qmath;
#[path = "../../../../tools/n2synth/src/stage2.rs"]
mod stage2;
#[path = "../../../../tools/n2synth/src/types.rs"]
mod types;

use crate::bigint::{BigRat, BigUint};
use crate::caps::{build_n2_caps, max_odd_le, pareto_dedup_cells, CapPreset, KConfig};
use crate::hw_rpp::{
    build_stage_row_mode, compute_best_hw_all_ranks, eta_for_mode, stage0_fj_q,
    synthesize_calc_table_for_n, synthesize_rpp_level_tang_bounded, HKZ3_SCALE,
};
use crate::qmath::{
    check_exp_div_pow, check_t3w_fj_closed, h_out_quartic_q, hi_quartic_q, q_prod_cap_w_quartic_f,
    rpp_w_quartic_tq, synthesize_rat_log_cert_1, taylor_exp_lo_big, th2_quartic_w,
};
use crate::stage2::{
    fast_s2_check_jk_float_n3, pdd_loss_log, smallest_valid_gp, snap_clean_mu,
    synthesize_stage2_witness_n3, Stage2Cache,
};
use crate::types::{LagrangeCert, PoolMode};
use std::collections::{BTreeSet, HashMap};
use std::path::Path;

fn compute_nq_floor_simple(d_base: u64, b_target: &BigRat) -> BigUint {
    let log_nq = b_target.to_f64() - (d_base as f64).ln() - 0.05;
    if log_nq <= 0.0 { return BigUint::one(); }
    let exp_floor = (log_nq / std::f64::consts::LN_10).floor() as i32;
    let p = (exp_floor - 11).max(0) as u32;
    let mant = (log_nq - (p as f64) * std::f64::consts::LN_10).exp().floor() as u64;
    BigUint::from_u64(mant.max(1)).mul(&BigUint::from_u64(10).pow(p))
}

fn apply_d_pp(cfg: &mut KConfig, pps: &[u64]) {
    let mut facs = cfg.facs.clone();
    for &pp in pps {
        let (p, exp) = match pp { 512 => (2, 9), 243 => (3, 5), _ => panic!("bad pp") };
        if let Some(e) = facs.iter_mut().find(|(fp, _)| *fp == p) { e.1 = e.1.max(exp); }
        else { facs.push((p, exp)); }
    }
    facs.sort_by_key(|&(p, _)| p);
    let mut d = 1u64;
    for &(p, exp) in &facs { d *= p.pow(exp); }
    cfg.d_base = d;
    cfg.facs = facs;
}

/// Upgraded `synthesize_lagrange_min_cert` with fine `eff_den` (100% compatible with Lean kernel!).
fn synth_min_cert_sharp(mu: &BigRat) -> LagrangeCert {
    let mu_f = mu.to_f64();
    let eff_den: i128 = if mu_f <= 1e5 {
        2048
    } else if mu_f <= 1e8 {
        4096
    } else {
        let p = ((mu_f.max(1.0).log10() / 8.0).ceil() as u32 + 3).max(4).min(13);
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
            let m8 = mid.powi(8);
            let op = 1.0 + mid;
            if mu_f * m8 * (8.0 + 7.0 * mid) / (op * op) <= 8.0 { lo = mid; } else { hi = mid; }
        }
        let mut tl = BigRat::from_f64_floor(lo, eff_den).max(step.clone());
        while mu.mul(&hi_quartic_q(&tl)) > eight { tl = tl.sub(&step).max(step.clone()); }
        let mut tr = BigRat::from_f64_ceil(hi, eff_den).min(one.clone());
        while tr < one && mu.mul(&hi_quartic_q(&tr)) < eight { tr = tr.add(&step).min(one.clone()); }
        (tl, tr)
    };
    let arg = mu.mul(&rpp_w_quartic_tq(&t_l));
    let af = arg.to_f64();
    let k_exp: u32 = if arg.is_zero() { 1 } else if af <= 0.6 { 4 } else if af <= 1.5 { 6 } else if af <= 3.5 { 10 } else { 14 };
    let exact_b = t_r.pow(8).div(&taylor_exp_lo_big(k_exp, &arg));
    let bound = if exact_b == one { one } else {
        BigRat::simplest_in_interval(&exact_b, &exact_b.mul(&BigRat::from_i128(10005, 10000)))
    };
    LagrangeCert { mu: mu.clone(), t_l, t_r, k_exp, bound }
}

/// Upgraded `synthesize_lagrange_mout_cert` with fine `eff_den` (100% compatible with Lean kernel!).
fn synth_mout_cert_sharp(n: usize, mu: &BigRat) -> LagrangeCert {
    let mu_f = mu.to_f64();
    let eff_den: i128 = if mu_f <= 1e5 {
        2048
    } else if mu_f <= 1e8 {
        4096
    } else {
        let p = ((mu_f.max(1.0).log10() / 8.0).ceil() as u32 + 3).max(4).min(13);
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
            let m8 = mid.powi(8);
            if nm8_f * mid + mu_f * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 { lo = mid; } else { hi = mid; }
        }
        let mut tl = BigRat::from_f64_floor(lo, eff_den).max(step.clone());
        while nm8_r.mul(&tl).add(&mu.mul(&h_out_quartic_q(&tl))) > eight { tl = tl.sub(&step).max(step.clone()); }
        let mut tr = BigRat::from_f64_ceil(hi, eff_den).min(one.clone());
        while tr < one && nm8_r.mul(&tr).add(&mu.mul(&h_out_quartic_q(&tr))) < eight { tr = tr.add(&step).min(one.clone()); }
        (tl, tr)
    };
    let arg = mu.mul(&rpp_w_quartic_tq(&t_l));
    let af = arg.to_f64();
    let k_exp: u32 = if arg.is_zero() { 1 } else if af <= 0.6 { 4 } else if af <= 1.5 { 6 } else if af <= 3.5 { 10 } else { 14 };
    let denom = one.add(&t_l).pow(n as u32).mul(&taylor_exp_lo_big(k_exp, &arg));
    let exact_b = t_r.pow(8).div(&denom);
    let bound = if arg.is_zero() { exact_b } else {
        BigRat::simplest_in_interval(&exact_b, &exact_b.mul(&BigRat::from_i128(10005, 10000)))
    };
    LagrangeCert { mu: mu.clone(), t_l, t_r, k_exp, bound }
}

fn eval_m_in_out(n: usize, mu: f64) -> (f64, f64) {
    let nf = n as f64;
    if mu <= 0.0 { return (0.0, -nf * std::f64::consts::LN_2); }
    let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
    for _ in 0..40 {
        let mid = 0.5 * (lo + hi);
        let m8 = mid.powi(8);
        let op = 1.0 + mid;
        if mu * m8 * (8.0 + 7.0 * mid) / (op * op) <= 8.0 { lo = mid; } else { hi = mid; }
    }
    let ti = 0.5 * (lo + hi);
    let lmi = 8.0 * ti.ln() - mu * ti.powi(8) / (1.0 + ti);
    let nm8 = (n - 8) as f64;
    let (mut lo2, mut hi2) = (1e-12_f64, 1.0_f64);
    for _ in 0..40 {
        let mid = 0.5 * (lo2 + hi2);
        let m8 = mid.powi(8);
        if nm8 * mid + mu * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 { lo2 = mid; } else { hi2 = mid; }
    }
    let to = 0.5 * (lo2 + hi2);
    let lmo = 8.0 * to.ln() - nf * (1.0 + to).ln() - mu * to.powi(8) / (1.0 + to);
    (lmi, lmo)
}

struct SharpCache {
    min_c: HashMap<BigRat, LagrangeCert>,
    mout_c: HashMap<(usize, BigRat), LagrangeCert>,
}
impl SharpCache {
    fn new() -> Self { Self { min_c: HashMap::new(), mout_c: HashMap::new() } }
    fn min(&mut self, mu: &BigRat) -> LagrangeCert {
        self.min_c.entry(mu.clone()).or_insert_with(|| synth_min_cert_sharp(mu)).clone()
    }
    fn mout(&mut self, n: usize, mu: &BigRat) -> LagrangeCert {
        self.mout_c.entry((n, mu.clone())).or_insert_with(|| synth_mout_cert_sharp(n, mu)).clone()
    }
}

fn synth_coupled_exact_sharp(
    n: usize, k: usize, r: usize,
    w_lo: &BigRat, w_hi: &BigRat, rho_hi: &BigRat,
    lam_hi: &BigRat, b_tgt: &BigRat,
    cache: &mut Stage2Cache, sc: &mut SharpCache,
) -> bool {
    let e = n - k;
    if e == 0 || k > n || r > n { return false; }
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let rho_f = rho_hi.to_f64();
    if rho_f >= 1.0 { return false; }
    let target_log = 2.0 * b_tgt.to_f64() - (n as f64) * lam_hi.log_abs_f64();
    let nf = n as f64;
    let lw_lo = w_lo_f.ln();
    let lw_hi = w_hi_f.ln();
    let n_log2 = nf * std::f64::consts::LN_2;
    let rc_lo = r.saturating_sub(e);
    let rc_hi = r.min(k);

    let mu_c_opt = (k as f64) / (rho_f * 0.5 * (w_lo_f + w_hi_f)).max(1e-36);
    let mut mu_c_list = vec![0.0];
    for &fac in &[0.15, 0.30, 0.50, 0.70, 0.85, 1.0, 1.20, 1.45, 1.80, 2.40] {
        let v = mu_c_opt * fac;
        if v > 0.0 && v < 1e35 { mu_c_list.push(v); }
    }
    let mu_e_list = [0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0, 32.0];
    let c_vals: Vec<(f64, f64, f64)> = mu_c_list.iter().map(|&m| { let (a, b) = eval_m_in_out(n, m); (m, a, b) }).collect();
    let e_vals: Vec<(f64, f64, f64)> = mu_e_list.iter().map(|&m| { let (a, b) = eval_m_in_out(n, m); (m, a, b) }).collect();

    let mut cands: Vec<(f64, f64, f64)> = Vec::new();
    for &(mu_e, lmi_e, lmo_e) in &e_vals {
        for &(mu_c, lmi_c, lmo_c) in &c_vals {
            if mu_c < mu_e { continue; }
            let alpha_w = (mu_c - mu_e) * rho_f + mu_e;
            let beta_c = 0.5 * mu_e;
            let end_log = (alpha_w * w_lo_f - beta_c - nf * lw_lo).max(alpha_w * w_hi_f - beta_c - nf * lw_hi);
            let mut worst_rc = -1e300_f64;
            for r_c in rc_lo..=rc_hi {
                let r_e = r - r_c;
                let pc = end_log + (r_c as f64) * lmi_c + ((k - r_c) as f64) * lmo_c;
                let bi = if r_e >= 1 { pc + ((r_e - 1) as f64) * lmi_e + ((e - r_e) as f64) * lmo_e } else { -1e300 };
                let bo = if r_e + 1 <= e { -n_log2 + pc + (r_e as f64) * lmi_e + ((e - 1 - r_e) as f64) * lmo_e } else { -1e300 };
                worst_rc = worst_rc.max(bi.max(bo));
            }
            if worst_rc < target_log + 0.05 { cands.push((worst_rc, mu_e, mu_c)); }
        }
    }
    if cands.is_empty() { return false; }
    cands.sort_by(|a, b| a.0.total_cmp(&b.0));

    let half = BigRat::half();
    let half_n = half.pow(n as u32);
    let lam_n = lam_hi.pow(n as u32);

    for &(_, me_f, mc_f) in cands.iter().take(4) {
        let mu_e = snap_clean_mu(me_f);
        let mu_c = snap_clean_mu(mc_f).max(mu_e.clone());
        let min_c = sc.min(&mu_c);
        let mout_c = sc.mout(n, &mu_c);
        let min_e = sc.min(&mu_e);
        let mout_e = sc.mout(n, &mu_e);
        let alpha_w = mu_c.sub(&mu_e).mul(rho_hi).add(&mu_e);
        let beta_c = mu_e.mul(&half);
        let x_lo = alpha_w.mul(w_lo).sub(&beta_c);
        let x_hi = alpha_w.mul(w_hi).sub(&beta_c);
        let (k_lo, b_lo) = cache.get_exp_div_pow(n as u32, &x_lo, w_lo);
        let (k_hi, b_hi) = cache.get_exp_div_pow(n as u32, &x_hi, w_hi);
        let end_b = b_lo.max(b_hi);
        if !check_exp_div_pow(k_lo, n as u32, &x_lo, w_lo, &end_b)
            || !check_exp_div_pow(k_hi, n as u32, &x_hi, w_hi, &end_b)
        {
            continue;
        }
        let mut worst = BigRat::zero();
        for r_c in rc_lo..=rc_hi {
            let r_e = r - r_c;
            let pc = end_b.mul(&min_c.bound.pow(r_c as u32)).mul(&mout_c.bound.pow((k - r_c) as u32));
            let bi = if r_e >= 1 { pc.mul(&min_e.bound.pow((r_e - 1) as u32)).mul(&mout_e.bound.pow((e - r_e) as u32)) } else { BigRat::zero() };
            let bo = if r_e + 1 <= e { half_n.mul(&pc).mul(&min_e.bound.pow(r_e as u32)).mul(&mout_e.bound.pow((e - 1 - r_e) as u32)) } else { BigRat::zero() };
            let val = bi.max(bo);
            if val > worst { worst = val; }
        }
        if !worst.is_pos() { continue; }
        let lag_b = worst.ceil_sig(6);
        let x_u = lag_b.mul(&lam_n);
        if synthesize_rat_log_cert_1(&x_u, b_tgt).is_some() {
            return true;
        }
    }
    false
}

fn fast_coupled_fine_f(n: usize, k: usize, r: usize, w_lo: f64, w_hi: f64, rho: f64, ll_cur: f64, b_tgt: f64) -> bool {
    let e = n - k;
    if e == 0 || rho >= 0.999 || rho * w_hi >= 0.5 { return false; }
    let target_log = 2.0 * (b_tgt - 0.02) - (n as f64) * ll_cur;
    let nf = n as f64;
    let lw_lo = w_lo.ln();
    let lw_hi = w_hi.ln();
    let n_log2 = nf * std::f64::consts::LN_2;
    let rc_lo = r.saturating_sub(e);
    let rc_hi = r.min(k);
    let mu_c_opt = (k as f64) / (rho * 0.5 * (w_lo + w_hi)).max(1e-36);
    for &mu_e in &[0.0, 1.0, 2.0, 4.0, 8.0, 16.0] {
        let (lmi_e, lmo_e) = eval_m_in_out(n, mu_e);
        for &fac in &[0.50, 0.85, 1.0, 1.25, 1.80] {
            let mu_c = (mu_c_opt * fac).max(mu_e);
            if mu_c > 1e35 { continue; }
            let (lmi_c, lmo_c) = eval_m_in_out(n, mu_c);
            let alpha_w = (mu_c - mu_e) * rho + mu_e;
            let beta_c = 0.5 * mu_e;
            let end_log = (alpha_w * w_lo - beta_c - nf * lw_lo).max(alpha_w * w_hi - beta_c - nf * lw_hi);
            let mut worst_rc = -1e300_f64;
            for r_c in rc_lo..=rc_hi {
                let r_e = r - r_c;
                let pc = end_log + (r_c as f64) * lmi_c + ((k - r_c) as f64) * lmo_c;
                let bi = if r_e >= 1 { pc + ((r_e - 1) as f64) * lmi_e + ((e - r_e) as f64) * lmo_e } else { -1e300 };
                let bo = if r_e + 1 <= e { -n_log2 + pc + (r_e as f64) * lmi_e + ((e - 1 - r_e) as f64) * lmo_e } else { -1e300 };
                worst_rc = worst_rc.max(bi.max(bo));
            }
            if worst_rc < target_log { return true; }
        }
    }
    false
}

/// Upgraded `synthesize_stage2_tail_le_lagrange_coupled` with sharp `LagrangeCert` + richer `cands_e`!
fn synth_tail_le_coupled_sharp(
    n: usize, k: usize, r: usize, j: usize,
    n_q: &BigUint, facs: &[(u64, u32)],
    w_lo: &BigRat, w_hi: &BigRat, fj: &BigRat, eta_sq: &BigRat,
    lam_hi: &BigRat, b0: &BigRat, b_lower: &BigRat,
    s_t: usize, w_cut: &BigRat, subset_dmax: &[u64],
    cache: &mut Stage2Cache, sc: &mut SharpCache,
) -> bool {
    let t_size = n - s_t;
    let th2 = th2_quartic_w(256, j as u32, w_hi, fj, eta_sq);
    let e_idx = n - k;
    let gp = smallest_valid_gp(k, n_q, facs, b0);
    let d_cap = if e_idx < subset_dmax.len() { (subset_dmax[e_idx] as u128).min(gp.saturating_sub(1)) } else { gp.saturating_sub(1) };
    if d_cap == 0 { return false; }
    let db = BigUint::from_u128(d_cap);
    let rho_hi = BigRat::from_big(false, db.mul(&db), BigUint::one()).mul(&th2);
    if rho_hi >= BigRat::one() { return false; }
    let is_sharp = rho_hi < BigRat::from_int(2).mul(w_hi).recip();
    let rho_f = rho_hi.to_f64();
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let w_cut_f = w_cut.to_f64();
    let mu_c_opt = ((k as f64) / (rho_f * w_hi_f).max(1e-36)).max(0.0);
    let mu_t_opt = ((t_size as f64) / w_cut_f.max(1e-36)).max(0.0);
    let mk_cands = |opt: f64| -> Vec<BigRat> {
        let mut out = Vec::new();
        for f in [1.0, 0.5, 2.0, 0.25, 0.0] {
            let q = snap_clean_mu(opt * f);
            if !out.contains(&q) { out.push(q); }
        }
        out
    };
    let cands_c = mk_cands(mu_c_opt);
    let cands_t = mk_cands(mu_t_opt);
    let cands_e: Vec<BigRat> = [0, 1, 2, 4, 8, 16].iter().map(|&v| BigRat::from_int(v)).collect();
    let target_log = 2.0 * b_lower.to_f64() - (n as f64) * lam_hi.log_abs_f64();
    let n_a_lo = (k + t_size).saturating_sub(n);
    let n_a_hi = k.min(t_size);
    let lw_lo = w_lo_f.ln();
    let lw_hi = w_hi_f.ln();
    let nf = n as f64;
    let n_log2 = nf * std::f64::consts::LN_2;

    let mut info: HashMap<BigRat, (LagrangeCert, LagrangeCert, f64, f64)> = HashMap::new();
    for mu in cands_c.iter().chain(cands_t.iter()).chain(cands_e.iter()) {
        if !info.contains_key(mu) {
            let mc = sc.min(mu);
            let mo = sc.mout(n, mu);
            let lmi = mc.bound.log_abs_f64();
            let lmo = mo.bound.log_abs_f64();
            info.insert(mu.clone(), (mc, mo, lmi, lmo));
        }
    }
    let mut passing = Vec::new();
    for (it, mu_t) in cands_t.iter().enumerate() {
        let (_, _, lmin_t, lmout_t) = info[mu_t];
        let mu_t_f = mu_t.to_f64();
        for (ic, mu_c) in cands_c.iter().enumerate() {
            let (_, _, lmin_c, lmout_c) = info[mu_c];
            let mu_c_f = mu_c.to_f64();
            let mt_le_mc = mu_t <= mu_c;
            for (ie, mu_e) in cands_e.iter().enumerate() {
                if mu_e > mu_c || mu_e > mu_t { continue; }
                let (_, _, lmin_e, lmout_e) = info[mu_e];
                let mu_e_f = mu_e.to_f64();
                let alpha_w = (mu_c_f - mu_e_f) * rho_f + mu_e_f;
                let beta_c = (if is_sharp { 0.5 * mu_e_f } else { 0.0 }) - (mu_t_f - mu_e_f) * w_cut_f;
                let end_log = (alpha_w * w_lo_f - beta_c - nf * lw_lo).max(alpha_w * w_hi_f - beta_c - nf * lw_hi);
                let mut worst_f = -1e300_f64;
                'na: for n_a in n_a_lo..=n_a_hi {
                    let n1 = if mt_le_mc { k } else { k - n_a };
                    let n2 = if mt_le_mc { t_size - n_a } else { t_size };
                    let n3 = n - n1 - n2;
                    for r1 in 0..=r.min(n1) {
                        for r2 in 0..=(r - r1).min(n2) {
                            let r3 = r - r1 - r2;
                            if n3 < r3 { continue; }
                            let p12 = end_log + (r1 as f64) * lmin_c + ((n1 - r1) as f64) * lmout_c
                                + (r2 as f64) * lmin_t + ((n2 - r2) as f64) * lmout_t;
                            let vf = if is_sharp {
                                let bi = if r3 >= 1 { p12 + ((r3 - 1) as f64) * lmin_e + ((n3 - r3) as f64) * lmout_e } else { -1e300 };
                                let bo = if r3 + 1 <= n3 { -n_log2 + p12 + (r3 as f64) * lmin_e + ((n3 - 1 - r3) as f64) * lmout_e } else { -1e300 };
                                bi.max(bo)
                            } else {
                                p12 + (r3 as f64) * lmin_e + ((n3 - r3) as f64) * lmout_e
                            };
                            if vf > worst_f { worst_f = vf; if worst_f >= target_log + 0.05 { break 'na; } }
                        }
                    }
                }
                if worst_f < target_log + 0.05 { passing.push((worst_f, it, ic, ie)); }
            }
        }
    }
    if passing.is_empty() { return false; }
    passing.sort_by(|a, b| a.0.total_cmp(&b.0));
    let half = BigRat::half();
    let half_n = half.pow(n as u32);
    let lam_n = lam_hi.pow(n as u32);
    for &(_, it, ic, ie) in passing.iter().take(2) {
        let mu_t = &cands_t[it]; let mu_c = &cands_c[ic]; let mu_e = &cands_e[ie];
        let mt_le_mc = mu_t <= mu_c;
        let (ref min_c, ref mout_c, _, _) = info[mu_c];
        let (ref min_t, ref mout_t, _, _) = info[mu_t];
        let (ref min_e, ref mout_e, _, _) = info[mu_e];
        let alpha_w = mu_c.sub(mu_e).mul(&rho_hi).add(mu_e);
        let beta_c = if is_sharp { mu_e.mul(&half).sub(&mu_t.sub(mu_e).mul(w_cut)) } else { mu_t.sub(mu_e).mul(w_cut).neg() };
        let x_lo = alpha_w.mul(w_lo).sub(&beta_c);
        let x_hi = alpha_w.mul(w_hi).sub(&beta_c);
        let (k_lo, b_lo) = cache.get_exp_div_pow(n as u32, &x_lo, w_lo);
        let (k_hi, b_hi) = cache.get_exp_div_pow(n as u32, &x_hi, w_hi);
        let end_b = b_lo.max(b_hi);
        if !check_exp_div_pow(k_lo, n as u32, &x_lo, w_lo, &end_b) || !check_exp_div_pow(k_hi, n as u32, &x_hi, w_hi, &end_b) { continue; }
        let mut worst = BigRat::zero();
        for n_a in n_a_lo..=n_a_hi {
            let n1 = if mt_le_mc { k } else { k - n_a };
            let n2 = if mt_le_mc { t_size - n_a } else { t_size };
            let n3 = n - n1 - n2;
            for r1 in 0..=r.min(n1) {
                for r2 in 0..=(r - r1).min(n2) {
                    let r3 = r - r1 - r2;
                    if n3 < r3 { continue; }
                    let p12 = end_b.mul(&min_c.bound.pow(r1 as u32)).mul(&mout_c.bound.pow((n1 - r1) as u32))
                        .mul(&min_t.bound.pow(r2 as u32)).mul(&mout_t.bound.pow((n2 - r2) as u32));
                    let val = if is_sharp {
                        let bi = if r3 >= 1 { p12.mul(&min_e.bound.pow((r3 - 1) as u32)).mul(&mout_e.bound.pow((n3 - r3) as u32)) } else { BigRat::zero() };
                        let bo = if r3 + 1 <= n3 { half_n.mul(&p12).mul(&min_e.bound.pow(r3 as u32)).mul(&mout_e.bound.pow((n3 - 1 - r3) as u32)) } else { BigRat::zero() };
                        bi.max(bo)
                    } else {
                        p12.mul(&min_e.bound.pow(r3 as u32)).mul(&mout_e.bound.pow((n3 - r3) as u32))
                    };
                    if val > worst { worst = val; }
                }
            }
        }
        if !worst.is_pos() { continue; }
        let lag_b = worst.ceil_sig(6);
        let x_u = lag_b.mul(&lam_n);
        if synthesize_rat_log_cert_1(&x_u, b_lower).is_some() { return true; }
    }
    false
}

fn prove_pinch1() {
    println!("========================================================================");
    println!("PROVE PINCH 1: k=21, B_target=699.0, 874->873.5, ALL 67 CELLS (EXACT Q)");
    println!("========================================================================");
    let cfg = KConfig::for_k(21).unwrap();
    let preset = CapPreset::from_name("K21_V6").unwrap();
    let (_, active_cells) = build_n2_caps(Path::new("LonelyRunner/Sieve"), cfg.n, cfg.r_hi, &preset.overrides).unwrap();
    let dedup = pareto_dedup_cells(cfg.n, &active_cells);
    let calc_table = synthesize_calc_table_for_n(cfg.n);
    let n = cfg.n;
    let mut rank_set: BTreeSet<usize> = active_cells.iter().map(|&(r, _, _)| r).collect();
    rank_set.insert(cfg.r_hi);
    let ranks: Vec<usize> = rank_set.into_iter().collect();
    let pdd_losses: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();
    let b_target = BigRat::from_int(699);
    let n_q = compute_nq_floor_simple(cfg.d_base, &b_target);
    let log_nq_f = n_q.log_f64();
    let log_d_base = (cfg.d_base as f64).ln();
    let b_prior = BigRat::from_int(874);
    let b_round = BigRat::from_i128(1747, 2);
    let b_scen = BigRat::from_i128(8734, 10);
    let four = BigRat::from_int(4);
    let mut all_cells = dedup.clone();
    all_cells.push((cfg.r_hi, n - 1 - cfg.r_hi, max_odd_le(n).pow(cfg.r_hi as u32)));

    let mut sharp_cache = SharpCache::new();
    for &(wlabel, (ln, ld), (hn, hd)) in &[
        ("W=[2.47, 2.51] (unsplit)", (247i128, 100i128), (251i128, 100i128)),
        ("W=[2.10, 2.55] (full reg[20] unsplit!)", (210, 100), (255, 100)),
    ] {
        let w_lo = BigRat::from_i128(ln, ld);
        let w_hi = BigRat::from_i128(hn, hd);
        let hw_table = compute_best_hw_all_ranks(n, &ranks, &w_lo, &w_hi, &calc_table, None);
        let hw_by_r: HashMap<usize, BigRat> = hw_table.iter().map(|e| (e.r, e.h_val.clone())).collect();
        let mut rpp_cache: HashMap<(usize, usize), BigRat> = HashMap::new();
        let mut get_r = |j: usize, sm: usize| -> BigRat {
            let sc = (j - 1).min(sm);
            if let Some(v) = rpp_cache.get(&(j, sc)) { return v.clone(); }
            let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, sc, 0, &w_lo, &w_hi, &BigRat::zero(), if j <= 3 { 100_000 } else { 10_000 });
            rpp_cache.insert((j, sc), rr.clone());
            rr
        };
        let mut s2_cache = Stage2Cache::default();
        let mut fails = 0;
        let mut worst_pass = 0.0_f64;
        for &(r, s_max, d_cell) in &all_cells {
            let m = n - 1 - r;
            let h_val = &hw_by_r[&r];
            let x_q = BigRat::from_int((4 * n * n) as i128).mul(&BigRat::from_int(d_cell as i128)).div(h_val);
            let fcap_q: Vec<BigRat> = (1..=m).map(|j| four.mul(&get_r(j, s_max).sq())).collect();
            let f0_q: Vec<BigRat> = (1..=m).map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j))).collect();
            let mut curr = build_stage_row_mode(PoolMode::Vor2D, n, r, d_cell, &x_q, &f0_q, Some(&b_scen), true).unwrap();
            if curr.b_stage > b_scen {
                for _ in 0..15 {
                    let p_prev = curr.row.ps_nat[m - 1].clone();
                    let b0 = b_prior.clone().min(curr.b_stage.clone());
                    let scale_m = BigUint::from_u64(HKZ3_SCALE).pow(m as u32);
                    let lam_hi = BigRat::from_big(false, scale_m.mul_u64(d_cell), p_prev.clone()).ceil_sig(7);
                    let ll_cur_f = lam_hi.log_abs_f64();
                    let mut next_fs = curr.row.fs.clone();
                    let mut prog = false;
                    for j_idx in 0..m {
                        let j = j_idx + 1;
                        let f_prev = &curr.row.fs[j_idx];
                        let f_cap = &fcap_q[j_idx];
                        if f_prev >= f_cap { continue; }
                        let k_max = if s_max < j { n - j - 1 } else { n - j };
                        let eta_sq = eta_for_mode(PoolMode::Vor2D, j);
                        let eta_sq_f = eta_sq.to_f64();
                        let check_f = |fv: f64, sc: &mut Stage2Cache| -> bool {
                            for k_sz in (2..=k_max).rev() {
                                if fast_s2_check_jk_float_n3(
                                    n, j, k_sz, true, w_lo.to_f64(), w_hi.to_f64(), fv, eta_sq_f,
                                    b0.to_f64(), b_round.to_f64(), log_nq_f, log_d_base, &pdd_losses,
                                    &cfg.subset_dmax, r, ll_cur_f, 0.015, true, sc,
                                ) { continue; }
                                let th2_f = q_prod_cap_w_quartic_f(256, w_hi.to_f64(), j) * (fv / (j as f64)).powi(j as i32) / eta_sq_f;
                                let gp = smallest_valid_gp(k_sz, &n_q, &cfg.facs, &b0);
                                let e_idx = n - k_sz;
                                let d_eff = if e_idx < cfg.subset_dmax.len() { (cfg.subset_dmax[e_idx] as u128).min(gp - 1) } else { gp - 1 };
                                let rho = (d_eff as f64).powi(2) * th2_f;
                                if !fast_coupled_fine_f(n, k_sz, r, w_lo.to_f64(), w_hi.to_f64(), rho, ll_cur_f, b_round.to_f64()) {
                                    return false;
                                }
                            }
                            true
                        };
                        let mut lo_f = f_prev.to_f64();
                        let mut hi_f = f_cap.to_f64();
                        let target_f = if check_f(hi_f, &mut s2_cache) { hi_f } else {
                            for _ in 0..10 {
                                let mid = 0.5 * (lo_f + hi_f);
                                if check_f(mid, &mut s2_cache) { lo_f = mid; } else { hi_f = mid; }
                            }
                            lo_f
                        };
                        let mut cands = Vec::new();
                        if target_f >= f_cap.to_f64() * 0.9999 { cands.push(f_cap.clone()); }
                        else if target_f > f_prev.to_f64() * 1.001 {
                            let q = BigRat::from_i128((target_f * 1e6).floor() as i128, 1_000_000);
                            if &q > f_prev { cands.push(q); }
                        }
                        let ht = if target_f > f_prev.to_f64() * 1.001 { target_f } else { f_cap.to_f64() };
                        for &alpha in &[0.92_f64, 0.75, 0.50, 0.25, 0.12] {
                            let cf = f_prev.to_f64().powf(1.0 - alpha) * ht.powf(alpha);
                            let q = BigRat::from_i128((cf * 1e6).floor() as i128, 1_000_000);
                            if &q > f_prev && !cands.contains(&q) { cands.push(q); }
                        }
                        for cq in &cands {
                            let ok = (2..=k_max).rev().all(|k_sz| {
                                if check_t3w_fj_closed(n as i32, k_sz as i32, cq) { return true; }
                                if synthesize_stage2_witness_n3(
                                    PoolMode::Vor2D, n, k_sz, r, m, j, d_cell, &p_prev, &w_lo, &w_hi,
                                    cq, &b0, &b_round, &n_q, &cfg.facs, None, &[], &cfg.subset_dmax,
                                    true, true, &mut s2_cache,
                                ).is_some() { return true; }
                                let th2 = th2_quartic_w(256, j as u32, &w_hi, cq, &eta_sq);
                                let gp = smallest_valid_gp(k_sz, &n_q, &cfg.facs, &b0);
                                let e_idx = n - k_sz;
                                let d_eff = if e_idx < cfg.subset_dmax.len() { (cfg.subset_dmax[e_idx] as u128).min(gp - 1) } else { gp - 1 };
                                let db = BigUint::from_u128(d_eff);
                                let rho_hi = BigRat::from_big(false, db.mul(&db), BigUint::one()).mul(&th2);
                                rho_hi.mul(&w_hi) < BigRat::half()
                                    && synth_coupled_exact_sharp(n, k_sz, r, &w_lo, &w_hi, &rho_hi, &lam_hi, &b_round, &mut s2_cache, &mut sharp_cache)
                            });
                            if ok { next_fs[j_idx] = cq.clone(); prog = true; break; }
                        }
                    }
                    if !prog { break; }
                    let pb = curr.b_stage.to_f64();
                    curr = build_stage_row_mode(PoolMode::Vor2D, n, r, d_cell, &x_q, &next_fs, Some(&b_scen), true).unwrap();
                    if curr.b_stage <= b_scen { break; }
                    if pb - curr.b_stage.to_f64() < 0.005 { break; }
                }
            }
            if curr.b_stage > b_scen {
                fails += 1;
                println!("  [{}] FAIL r={} a={} d={} sm={}: b_end={:.3}", wlabel, r, n - s_max, d_cell, s_max, curr.b_stage.to_f64());
            } else if curr.b_stage.to_f64() > worst_pass {
                worst_pass = curr.b_stage.to_f64();
            }
        }
        println!("  [{}] EXACT Q RESULT: {}/{} PASSED (worst_b={:.3} <= 873.4)", wlabel, all_cells.len() - fails, all_cells.len(), worst_pass);
    }
}

fn prove_pinch2() {
    println!("\n========================================================================");
    println!("PROVE PINCH 2: k=19 (--d-pp 512,243) 570->569.5 reg[8,10,11] (EXACT Q)");
    println!("========================================================================");
    let mut cfg = KConfig::for_k(19).unwrap();
    apply_d_pp(&mut cfg, &[512, 243]);
    let n = cfg.n;
    let calc_table = synthesize_calc_table_for_n(n);
    let b_prior = BigRat::from_int(570);
    let b_round = BigRat::from_i128(1139, 2);
    let b_scen = BigRat::from_i128(5694, 10);
    let four = BigRat::from_int(4);
    let p10 = |e: u32| BigRat::from_big(false, BigUint::one(), BigUint::from_u64(10).pow(e));

    // Dense s=6 cascade: e = 22, 16, 11, 8, 5, 3, 2 -> TERMINAL!
    // (Testing with sharp TailLeCoupled + fine-mu coupled + alpha backoff!)
    let cuts: Vec<(usize, BigRat)> = vec![
        (6, p10(22)), (6, p10(16)), (6, p10(11)), (6, p10(8)),
        (6, p10(7)), (6, p10(6)), (6, p10(5)), (6, p10(4)), (6, p10(3)), (6, p10(2)),
    ];
    let mut sharp_cache = SharpCache::new();

    for &(bt_num, bt_den) in &[(5295i128, 10i128)] {
        let b_target = BigRat::from_i128(bt_num, bt_den);
        let n_q = compute_nq_floor_simple(cfg.d_base, &b_target);
        println!("\n--- B_target = {:.1} ---", b_target.to_f64());
        for &(reg_idx, (ln, ld), (hn, hd)) in &[
            (8usize, (88i128, 100i128), (915i128, 1000i128)),
            (10, (95, 100), (975, 1000)),
            (11, (975, 1000), (100, 100)),
        ] {
            let w_lo = BigRat::from_i128(ln, ld);
            let w_hi = BigRat::from_i128(hn, hd);
            let mut ge_accum: Vec<(usize, BigRat)> = Vec::new();
            let mut s2_cache = Stage2Cache::default();
            let mut summary = Vec::new();

            let mut solve_cell = |r: usize, d_cell: u64, s_max: usize, h_val: &BigRat,
                                  tl: Option<(usize, &BigRat)>, ge: &[(usize, BigRat)],
                                  s2_cache: &mut Stage2Cache, sc: &mut SharpCache| -> (bool, f64) {
                let m = n - 1 - r;
                let x_q = BigRat::from_int((4 * n * n) as i128).mul(&BigRat::from_int(d_cell as i128)).div(h_val);
                let (s_ch, wf_ch) = ge.first().map(|(a, b)| (*a, b.clone())).unwrap_or((0, BigRat::zero()));
                let fcap_q: Vec<BigRat> = (1..=m).map(|j| {
                    let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, (j - 1).min(s_max), s_ch, &w_lo, &w_hi, &wf_ch, if j <= 3 { 100_000 } else { 10_000 });
                    four.mul(&rr.sq())
                }).collect();
                let f0_q: Vec<BigRat> = (1..=m).map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j))).collect();
                let mut best_b = 999.0_f64;
                for mode in [PoolMode::Vor2D, PoolMode::Hkz3] {
                    let mut curr = build_stage_row_mode(mode, n, r, d_cell, &x_q, &f0_q, Some(&b_scen), true).unwrap();
                    if curr.b_stage <= b_scen { return (true, curr.b_stage.to_f64()); }
                    for _ in 0..12 {
                        let p_prev = curr.row.ps_nat[m - 1].clone();
                        let b0 = b_prior.clone().min(curr.b_stage.clone());
                        let scale_m = BigUint::from_u64(HKZ3_SCALE).pow(m as u32);
                        let lam_hi = BigRat::from_big(false, scale_m.mul_u64(d_cell), p_prev.clone()).ceil_sig(7);
                        let mut next_fs = curr.row.fs.clone();
                        let mut prog = false;
                        for j_idx in 0..m {
                            let j = j_idx + 1;
                            let f_prev = &curr.row.fs[j_idx];
                            let f_cap = &fcap_q[j_idx];
                            if f_prev >= f_cap { continue; }
                            let k_max = if s_max < j { n - j - 1 } else { n - j };
                            let eta_sq = eta_for_mode(mode, j);
                            let mut try_q = |cand: &BigRat, s2c: &mut Stage2Cache, shc: &mut SharpCache| -> bool {
                                (2..=k_max).rev().all(|k_sz| {
                                    if check_t3w_fj_closed(n as i32, k_sz as i32, cand) { return true; }
                                    if synthesize_stage2_witness_n3(
                                        mode, n, k_sz, r, m, j, d_cell, &p_prev, &w_lo, &w_hi,
                                        cand, &b0, &b_round, &n_q, &cfg.facs, tl, ge, &cfg.subset_dmax,
                                        true, true, s2c,
                                    ).is_some() { return true; }
                                    if let Some((st, wc)) = tl {
                                        if synth_tail_le_coupled_sharp(
                                            n, k_sz, r, j, &n_q, &cfg.facs, &w_lo, &w_hi, cand, &eta_sq,
                                            &lam_hi, &b0, &b_round, st, wc, &cfg.subset_dmax, s2c, shc,
                                        ) { return true; }
                                    }
                                    let th2 = th2_quartic_w(256, j as u32, &w_hi, cand, &eta_sq);
                                    let gp = smallest_valid_gp(k_sz, &n_q, &cfg.facs, &b0);
                                    let e_idx = n - k_sz;
                                    let d_eff = if e_idx < cfg.subset_dmax.len() { (cfg.subset_dmax[e_idx] as u128).min(gp - 1) } else { gp - 1 };
                                    let db = BigUint::from_u128(d_eff);
                                    let rho_hi = BigRat::from_big(false, db.mul(&db), BigUint::one()).mul(&th2);
                                    rho_hi.mul(&w_hi) < BigRat::half()
                                        && synth_coupled_exact_sharp(n, k_sz, r, &w_lo, &w_hi, &rho_hi, &lam_hi, &b_round, s2c, shc)
                                })
                            };
                            if try_q(f_cap, s2_cache, sc) {
                                next_fs[j_idx] = f_cap.clone(); prog = true;
                            } else {
                                let lo_f = f_prev.to_f64(); let hi_f = f_cap.to_f64();
                                for &a in &[0.75_f64, 0.50, 0.25, 0.12, 0.05] {
                                    let cf = lo_f.powf(1.0 - a) * hi_f.powf(a);
                                    let cq = BigRat::from_i128((cf * 1e6).floor() as i128, 1_000_000);
                                    if &cq > f_prev && try_q(&cq, s2_cache, sc) {
                                        next_fs[j_idx] = cq; prog = true; break;
                                    }
                                }
                            }
                        }
                        if !prog { break; }
                        let pb = curr.b_stage.to_f64();
                        curr = build_stage_row_mode(mode, n, r, d_cell, &x_q, &next_fs, Some(&b_scen), true).unwrap();
                        if curr.b_stage <= b_scen { return (true, curr.b_stage.to_f64()); }
                        if pb - curr.b_stage.to_f64() < 0.01 { break; }
                    }
                    best_b = best_b.min(curr.b_stage.to_f64());
                }
                (false, best_b)
            };

            // Check actual worst singletons: (5, 329, 10), (6, 31300, 0), (6, 24400, 2)
            for &(s_t, ref w_cut) in &cuts {
                let hw_t = compute_best_hw_all_ranks(n, &[5, 6], &w_lo, &w_hi, &calc_table, Some((s_t, w_cut)));
                let (ok5, b5) = solve_cell(5, 329, 10, &hw_t[0].h_val, Some((s_t, w_cut)), &ge_accum, &mut s2_cache, &mut sharp_cache);
                let (ok60, b60) = if ok5 { solve_cell(6, 31300, 0, &hw_t[1].h_val, Some((s_t, w_cut)), &ge_accum, &mut s2_cache, &mut sharp_cache) } else { (false, 999.0) };
                let (ok62, b62) = if ok60 { solve_cell(6, 24400, 2, &hw_t[1].h_val, Some((s_t, w_cut)), &ge_accum, &mut s2_cache, &mut sharp_cache) } else { (false, 999.0) };
                if ok5 && ok60 && ok62 {
                    summary.push(format!("(6,{:.0e}):OK", w_cut.to_f64()));
                    ge_accum.insert(0, (s_t, w_cut.clone()));
                } else {
                    summary.push(format!("(6,{:.0e}):FAIL({:.0},{:.0},{:.0})", w_cut.to_f64(), b5, b60, b62));
                }
            }
            let hw_t = compute_best_hw_all_ranks(n, &[5, 6], &w_lo, &w_hi, &calc_table, None);
            let (ok5, b5) = solve_cell(5, 329, 10, &hw_t[0].h_val, None, &ge_accum, &mut s2_cache, &mut sharp_cache);
            let (ok60, b60) = solve_cell(6, 31300, 0, &hw_t[1].h_val, None, &ge_accum, &mut s2_cache, &mut sharp_cache);
            let (ok62, b62) = solve_cell(6, 24400, 2, &hw_t[1].h_val, None, &ge_accum, &mut s2_cache, &mut sharp_cache);
            println!("  reg[{:2}]: {} | TERM: {}",
                reg_idx, summary.join(" "),
                if ok5 && ok60 && ok62 { "PASS!".to_string() } else { format!("FAIL({:.0},{:.0},{:.0})", b5, b60, b62) });
        }
    }
}

fn main() {
    prove_pinch2();
}
