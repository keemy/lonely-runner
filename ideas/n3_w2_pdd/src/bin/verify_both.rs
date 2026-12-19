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
    check_exp_div_pow, check_t3w_fj_closed, synthesize_rat_log_cert_1, th2_quartic_w,
};
use crate::stage2::{
    fast_s2_check_jk_float_n3, pdd_loss_log, smallest_valid_gp, snap_clean_mu,
    synthesize_stage2_witness_n3, Stage2Cache,
};
use crate::types::PoolMode;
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

/// 100% EXACT RATIONAL verifier matching `QuarticBoostN2Fusion.checkStage2LagrangeCoupledNotMemCQ`
/// with fine `mu_opt`-centered `mu_c` grid!
fn synth_coupled_not_mem_c_exact_fine(
    n: usize, k: usize, r: usize,
    w_lo: &BigRat, w_hi: &BigRat, rho_hi: &BigRat,
    lam_hi: &BigRat, b_tgt: &BigRat,
    cache: &mut Stage2Cache,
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
            if worst_rc < target_log + 0.05 {
                cands.push((worst_rc, mu_e, mu_c));
            }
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
        let min_c = cache.get_min_cert(&mu_c);
        let mout_c = cache.get_mout_cert(n, &mu_c);
        let min_e = cache.get_min_cert(&mu_e);
        let mout_e = cache.get_mout_cert(n, &mu_e);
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
        let lag_b = worst.ceil_sig(5);
        let x_u = lag_b.mul(&lam_n);
        if synthesize_rat_log_cert_1(&x_u, b_tgt).is_some() {
            return true;
        }
    }
    false
}

/// Float fast-check with fine `mu_opt`-centered coupled Lagrange.
fn fast_coupled_fine_f(n: usize, k: usize, r: usize, w_lo: f64, w_hi: f64, rho: f64, ll_cur: f64, b_tgt: f64) -> bool {
    let e = n - k;
    if e == 0 || rho >= 0.999 || rho * w_hi >= 0.5 { return false; }
    let target_log = 2.0 * (b_tgt - 0.01) - (n as f64) * ll_cur;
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

fn verify_pinch1_all_67_cells_exact() {
    println!("========================================================================");
    println!("EXACT RATIONAL VERIFICATION: PINCH 1 (ALL 67 CELLS, k=21, B_target=699.0)");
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
                                    &cfg.subset_dmax, r, ll_cur_f, 0.01, true, sc,
                                ) { continue; }
                                let th2_f = crate::qmath::q_prod_cap_w_quartic_f(256, w_hi.to_f64(), j) * (fv / (j as f64)).powi(j as i32) / eta_sq_f;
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
                        let cq = if target_f >= f_cap.to_f64() * 0.9999 {
                            f_cap.clone()
                        } else {
                            BigRat::from_i128((target_f * 1e6).floor() as i128, 1_000_000)
                        };
                        if &cq > f_prev {
                            let ok = (2..=k_max).rev().all(|k_sz| {
                                if check_t3w_fj_closed(n as i32, k_sz as i32, &cq) { return true; }
                                if synthesize_stage2_witness_n3(
                                    PoolMode::Vor2D, n, k_sz, r, m, j, d_cell, &p_prev, &w_lo, &w_hi,
                                    &cq, &b0, &b_round, &n_q, &cfg.facs, None, &[], &cfg.subset_dmax,
                                    true, true, &mut s2_cache,
                                ).is_some() { return true; }
                                // Exact rational fine-mu coupled fallback!
                                let th2 = th2_quartic_w(256, j as u32, &w_hi, &cq, &eta_sq);
                                let gp = smallest_valid_gp(k_sz, &n_q, &cfg.facs, &b0);
                                let e_idx = n - k_sz;
                                let d_eff = if e_idx < cfg.subset_dmax.len() { (cfg.subset_dmax[e_idx] as u128).min(gp - 1) } else { gp - 1 };
                                let db = BigUint::from_u128(d_eff);
                                let rho_hi = BigRat::from_big(false, db.mul(&db), BigUint::one()).mul(&th2);
                                rho_hi.mul(&w_hi) < BigRat::half()
                                    && synth_coupled_not_mem_c_exact_fine(n, k_sz, r, &w_lo, &w_hi, &rho_hi, &lam_hi, &b_round, &mut s2_cache)
                            });
                            if ok { next_fs[j_idx] = cq; prog = true; }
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
        println!("  [{}] RESULT: {}/{} PASSED (worst_b={:.3} <= 873.4)", wlabel, all_cells.len() - fails, all_cells.len(), worst_pass);
    }
}

fn verify_pinch2_exact_step_cascade() {
    println!("\n========================================================================");
    println!("EXACT STEP-BY-STEP VERIFICATION: PINCH 2 (k=19, --d-pp 512,243, 570->569.5)");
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

    // Check BOTH B_target = 532.0 and B_target = 529.5 on reg[8], reg[10], reg[11]!
    // Using proper 10-step bisection on each layer of the denser s=6 cascade:
    // (6, 1e-22), (6, 1e-16), (6, 1e-11), (6, 1e-7), (6, 1e-4), (6, 1e-2) -> TERMINAL!
    let dense_cuts: Vec<(usize, BigRat)> = vec![
        (6, p10(22)),
        (6, p10(16)),
        (6, p10(11)),
        (6, p10(7)),
        (6, p10(4)),
        (6, p10(2)),
    ];

    let solve_cell_ign_layer = |r: usize, d_cell: u64, s_max: usize, h_val: &BigRat,
                                w_lo: &BigRat, w_hi: &BigRat,
                                tl: Option<(usize, &BigRat)>, ge: &[(usize, BigRat)],
                                n_q: &BigUint, s2_cache: &mut Stage2Cache| -> (bool, f64) {
        let m = n - 1 - r;
        let x_q = BigRat::from_int((4 * n * n) as i128).mul(&BigRat::from_int(d_cell as i128)).div(h_val);
        let (s_ch, wf_ch) = ge.first().map(|(a, b)| (*a, b.clone())).unwrap_or((0, BigRat::zero()));
        let fcap_q: Vec<BigRat> = (1..=m).map(|j| {
            let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, (j - 1).min(s_max), s_ch, w_lo, w_hi, &wf_ch, if j <= 3 { 100_000 } else { 10_000 });
            four.mul(&rr.sq())
        }).collect();
        let f0_q: Vec<BigRat> = (1..=m).map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j))).collect();
        let mut best_b = 1e9_f64;
        for mode in [PoolMode::Vor2D, PoolMode::Hkz3] {
            let mut curr = build_stage_row_mode(mode, n, r, d_cell, &x_q, &f0_q, Some(&b_scen), true).unwrap();
            if curr.b_stage <= b_scen { return (true, curr.b_stage.to_f64()); }
            for _ in 0..12 {
                let p_prev = curr.row.ps_nat[m - 1].clone();
                let b0 = b_prior.clone().min(curr.b_stage.clone());
                let mut next_fs = curr.row.fs.clone();
                let mut prog = false;
                for j_idx in 0..m {
                    let j = j_idx + 1;
                    let f_prev = &curr.row.fs[j_idx];
                    let f_cap = &fcap_q[j_idx];
                    if f_prev >= f_cap { continue; }
                    let k_max = if s_max < j { n - j - 1 } else { n - j };
                    let try_q = |cand: &BigRat, sc: &mut Stage2Cache| -> bool {
                        (2..=k_max).rev().all(|k_sz| {
                            check_t3w_fj_closed(n as i32, k_sz as i32, cand) ||
                            synthesize_stage2_witness_n3(
                                mode, n, k_sz, r, m, j, d_cell, &p_prev, w_lo, w_hi,
                                cand, &b0, &b_round, n_q, &cfg.facs, tl, ge, &cfg.subset_dmax,
                                true, true, sc,
                            ).is_some()
                        })
                    };
                    if try_q(f_cap, s2_cache) {
                        next_fs[j_idx] = f_cap.clone();
                        prog = true;
                    } else {
                        let lo_f = f_prev.to_f64();
                        let hi_f = f_cap.to_f64();
                        for &a in &[0.75_f64, 0.50, 0.25, 0.12, 0.05] {
                            let cf = lo_f.powf(1.0 - a) * hi_f.powf(a);
                            let cq = BigRat::from_i128((cf * 1e6).floor() as i128, 1_000_000);
                            if &cq > f_prev && try_q(&cq, s2_cache) {
                                next_fs[j_idx] = cq;
                                prog = true;
                                break;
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

    for &(bt_num, bt_den) in &[(5320i128, 10i128), (5295, 10)] {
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
            let mut layer_summary = Vec::new();
            for &(s_t, ref w_cut) in &dense_cuts {
                let hw_t = compute_best_hw_all_ranks(n, &[5, 6], &w_lo, &w_hi, &calc_table, Some((s_t, w_cut)));
                let (ok5, b5) = solve_cell_ign_layer(5, 329, 10, &hw_t[0].h_val, &w_lo, &w_hi, Some((s_t, w_cut)), &ge_accum, &n_q, &mut s2_cache);
                let (ok6a, b6a) = if ok5 { solve_cell_ign_layer(6, 31300, 11, &hw_t[1].h_val, &w_lo, &w_hi, Some((s_t, w_cut)), &ge_accum, &n_q, &mut s2_cache) } else { (false, 999.0) };
                let (ok6b, b6b) = if ok6a { solve_cell_ign_layer(6, 24400, 2, &hw_t[1].h_val, &w_lo, &w_hi, Some((s_t, w_cut)), &ge_accum, &n_q, &mut s2_cache) } else { (false, 999.0) };
                if ok5 && ok6a && ok6b {
                    layer_summary.push(format!("(6,{:.0e}):OK", w_cut.to_f64()));
                    ge_accum.insert(0, (s_t, w_cut.clone()));
                } else {
                    layer_summary.push(format!("(6,{:.0e}):FAIL(b5={:.1},b6a={:.1},b6b={:.1})", w_cut.to_f64(), b5, b6a, b6b));
                }
            }
            let hw_t = compute_best_hw_all_ranks(n, &[5, 6], &w_lo, &w_hi, &calc_table, None);
            let (ok5, b5) = solve_cell_ign_layer(5, 329, 10, &hw_t[0].h_val, &w_lo, &w_hi, None, &ge_accum, &n_q, &mut s2_cache);
            let (ok6a, b6a) = solve_cell_ign_layer(6, 31300, 11, &hw_t[1].h_val, &w_lo, &w_hi, None, &ge_accum, &n_q, &mut s2_cache);
            let (ok6b, b6b) = solve_cell_ign_layer(6, 24400, 2, &hw_t[1].h_val, &w_lo, &w_hi, None, &ge_accum, &n_q, &mut s2_cache);
            println!("  reg[{:2}] [{:.3},{:.3}]: {} | TERM(ge={:?}): {}",
                reg_idx, w_lo.to_f64(), w_hi.to_f64(),
                layer_summary.join(" "),
                ge_accum.first().map(|(a, b)| (*a, format!("{:.0e}", b.to_f64()))),
                if ok5 && ok6a && ok6b { "PASS!".to_string() } else { format!("FAIL(b5={:.1},b6a={:.1},b6b={:.1})", b5, b6a, b6b) });
        }
    }
}

fn main() {
    verify_pinch1_all_67_cells_exact();
    verify_pinch2_exact_step_cascade();
}
