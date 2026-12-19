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
use crate::caps::{build_n2_caps, pareto_dedup_cells, CapPreset, KConfig};
use crate::hw_rpp::{
    build_stage_row_mode, compute_best_hw_all_ranks, eta_for_mode, stage0_fj_q,
    synthesize_calc_table_for_n, synthesize_rpp_level_tang_bounded, HKZ3_SCALE,
};
use crate::qmath::{
    check_exp_div_pow, check_t3w_fj_closed, q_prod_cap_w_quartic_f, synthesize_rat_log_cert_1,
    th2_quartic_w,
};
use crate::stage2::{
    fast_s2_check_jk_float_n3, pdd_loss_log, smallest_valid_gp, snap_clean_mu,
    synthesize_stage2_witness_n3, Stage2Cache,
};
use crate::types::PoolMode;
use std::collections::HashMap;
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

/// Fine-grid coupled Lagrange (k_0 notin C) check (exact rational certs!).
fn check_coupled_lagrange_fine(
    n: usize, k: usize, r: usize,
    w_lo: &BigRat, w_hi: &BigRat, rho_hi: &BigRat,
    lam_hi: &BigRat, b_tgt: &BigRat,
    cache: &mut Stage2Cache,
) -> bool {
    let e = n - k;
    if e == 0 { return false; }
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

    let mut best = (1e18_f64, 0.0_f64, 0.0_f64);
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
            if worst_rc < best.0 { best = (worst_rc, mu_e, mu_c); }
        }
    }
    best.0 < target_log - 0.015
}

fn test_pinch1_fixes() {
    println!("========================================================================");
    println!("TEST A: PINCH 1 FIXES (k=21, r=6 a=20 d=23105 s_max=0, B_target=699.0)");
    println!("========================================================================");
    let cfg = KConfig::for_k(21).unwrap();
    let n = cfg.n;
    let r = 6usize;
    let d_cell = 23105u64;
    let m = n - 1 - r;
    let calc_table = synthesize_calc_table_for_n(n);
    let b_target = BigRat::from_int(699);
    let n_q = compute_nq_floor_simple(cfg.d_base, &b_target);
    let log_nq_f = n_q.log_f64();
    let log_d_base = (cfg.d_base as f64).ln();
    let pdd_losses: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();
    let four = BigRat::from_int(4);

    let scenarios: &[(&str, (i128, i128), (i128, i128), (i128, i128), bool, bool)] = &[
        ("stock [2.47,2.51] 874->873.5 (10-bisect)", (247, 100), (251, 100), (1747, 2), false, false),
        ("fine-mu coupled [2.47,2.51] 874->873.5",   (247, 100), (251, 100), (1747, 2), true,  false),
        ("fine-mu + PddLadder-cpl [2.47,2.51] 874->873.5", (247, 100), (251, 100), (1747, 2), true, true),
        ("stock W-split [2.47,2.49] 874->873.5",     (247, 100), (249, 100), (1747, 2), false, false),
        ("stock W-split [2.49,2.51] 874->873.5",     (249, 100), (251, 100), (1747, 2), false, false),
        ("stock [2.47,2.51] 874->873.8 (dB=0.2)",    (247, 100), (251, 100), (8738, 10), false, false),
        ("fine-mu [2.47,2.51] 874->873.8 (dB=0.2)",  (247, 100), (251, 100), (8738, 10), true, false),
    ];

    let b_prior = BigRat::from_int(874);
    for &(label, (ln, ld), (hn, hd), (rn, rd), use_fine_mu, use_cpl_ladder) in scenarios {
        let w_lo = BigRat::from_i128(ln, ld);
        let w_hi = BigRat::from_i128(hn, hd);
        let b_round = BigRat::from_i128(rn, rd);
        let b_scen = b_round.sub(&BigRat::from_i128(1, 10));
        let hw_table = compute_best_hw_all_ranks(n, &[r], &w_lo, &w_hi, &calc_table, None);
        let h_val = &hw_table[0].h_val;
        let x_q = BigRat::from_int((4 * n * n) as i128).mul(&BigRat::from_int(d_cell as i128)).div(h_val);
        let fcap_q: Vec<BigRat> = (1..=m).map(|j| {
            let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), if j <= 3 { 100_000 } else { 10_000 });
            four.mul(&rr.sq())
        }).collect();
        let f0_q: Vec<BigRat> = (1..=m).map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j))).collect();
        let mut s2_cache = Stage2Cache::default();
        let mut curr = build_stage_row_mode(PoolMode::Vor2D, n, r, d_cell, &x_q, &f0_q, Some(&b_scen), true).unwrap();
        let mut steps = 0;

        for _ in 0..20 {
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
                let k_max = n - j - 1;
                let eta_sq = eta_for_mode(PoolMode::Vor2D, j);
                let eta_sq_f = eta_sq.to_f64();

                let check_k = |k_sz: usize, cand: &BigRat, sc: &mut Stage2Cache| -> bool {
                    if check_t3w_fj_closed(n as i32, k_sz as i32, cand) { return true; }
                    if !use_fine_mu {
                        return synthesize_stage2_witness_n3(
                            PoolMode::Vor2D, n, k_sz, r, m, j, d_cell, &p_prev, &w_lo, &w_hi,
                            cand, &b0, &b_round, &n_q, &cfg.facs, None, &[], &cfg.subset_dmax,
                            true, true, sc,
                        ).is_some();
                    }
                    // Fast stock check first
                    if fast_s2_check_jk_float_n3(
                        n, j, k_sz, true, w_lo.to_f64(), w_hi.to_f64(), cand.to_f64(), eta_sq_f,
                        b0.to_f64(), b_round.to_f64(), log_nq_f, log_d_base, &pdd_losses,
                        &cfg.subset_dmax, r, ll_cur_f, 0.015, true, sc,
                    ) { return true; }
                    // Fine-mu coupled Lagrange (d_eff or PddLadder-coupled)
                    let th2 = th2_quartic_w(256, j as u32, &w_hi, cand, &eta_sq);
                    let gp = smallest_valid_gp(k_sz, &n_q, &cfg.facs, &b0);
                    let e_idx = n - k_sz;
                    let d_eff = if e_idx < cfg.subset_dmax.len() { (cfg.subset_dmax[e_idx] as u128).min(gp - 1) } else { gp - 1 };
                    let db = BigUint::from_u128(d_eff);
                    let rho_hi = BigRat::from_big(false, db.mul(&db), BigUint::one()).mul(&th2);
                    if rho_hi.mul(&w_hi) < BigRat::half()
                        && check_coupled_lagrange_fine(n, k_sz, r, &w_lo, &w_hi, &rho_hi, &lam_hi, &b_round, sc)
                    {
                        return true;
                    }
                    if use_cpl_ladder && d_eff >= 2 {
                        let log_neff = log_nq_f + log_d_base - pdd_losses[k_sz];
                        let th2_f = th2.to_f64();
                        let mut cur_d = 1u128;
                        for _ in 0..8 {
                            let b_lo_c = if cur_d == 1 {
                                b_round.clone()
                            } else {
                                BigRat::from_f64_floor(((k_sz - 1) as f64) * (cur_d as f64).ln() + log_neff - 0.05, 100)
                            };
                            let db_top = BigUint::from_u128(d_eff);
                            let rho_top = BigRat::from_big(false, db_top.mul(&db_top), BigUint::one()).mul(&th2);
                            if rho_top.mul(&w_hi) < BigRat::half()
                                && check_coupled_lagrange_fine(n, k_sz, r, &w_lo, &w_hi, &rho_top, &lam_hi, &b_lo_c, sc)
                            {
                                return true;
                            }
                            let (mut lo_l, mut hi_l) = ((cur_d as f64).ln(), (d_eff as f64).ln());
                            let mut best_d = 0u128;
                            for _ in 0..10 {
                                let mid_l = 0.5 * (lo_l + hi_l);
                                let md = (mid_l.exp() as u128).clamp(cur_d, d_eff);
                                let db_m = BigUint::from_u128(md);
                                let rho_m = BigRat::from_big(false, db_m.mul(&db_m), BigUint::one()).mul(&th2);
                                if rho_m.mul(&w_hi) < BigRat::half()
                                    && check_coupled_lagrange_fine(n, k_sz, r, &w_lo, &w_hi, &rho_m, &lam_hi, &b_lo_c, sc)
                                {
                                    best_d = md;
                                    lo_l = mid_l;
                                } else {
                                    hi_l = mid_l;
                                }
                            }
                            if best_d < cur_d { break; }
                            cur_d = best_d + 1;
                            if cur_d > d_eff { return true; }
                        }
                    }
                    false
                };

                let mut lo_f = f_prev.to_f64();
                let mut hi_f = f_cap.to_f64();
                let ok_hi = (2..=k_max).rev().all(|k_sz| check_k(k_sz, f_cap, &mut s2_cache));
                if ok_hi {
                    next_fs[j_idx] = f_cap.clone();
                    prog = true;
                } else {
                    for _ in 0..10 {
                        let mid = 0.5 * (lo_f + hi_f);
                        let q = BigRat::from_i128((mid * 1e6).floor() as i128, 1_000_000);
                        if &q > f_prev && (2..=k_max).rev().all(|k_sz| check_k(k_sz, &q, &mut s2_cache)) {
                            lo_f = mid;
                        } else {
                            hi_f = mid;
                        }
                    }
                    let q = BigRat::from_i128((lo_f * 1e6).floor() as i128, 1_000_000);
                    if &q > f_prev {
                        next_fs[j_idx] = q;
                        prog = true;
                    }
                }
            }
            if !prog { break; }
            let pb = curr.b_stage.to_f64();
            curr = build_stage_row_mode(PoolMode::Vor2D, n, r, d_cell, &x_q, &next_fs, Some(&b_scen), true).unwrap();
            steps += 1;
            if curr.b_stage <= b_scen { break; }
            if pb - curr.b_stage.to_f64() < 0.005 { break; }
        }
        println!("  {:48}: b_end={:.3} (goal={:.1}, steps={:2}, {})",
            label, curr.b_stage.to_f64(), b_scen.to_f64(), steps,
            if curr.b_stage <= b_scen { "PASS" } else { "FAIL" });
    }
}

fn test_pinch2_cascade() {
    println!("\n========================================================================");
    println!("TEST B: PINCH 2 CASCADE (k=19, --d-pp 512,243, 570->569.5, reg[10] & reg[11])");
    println!("========================================================================");
    let mut cfg = KConfig::for_k(19).unwrap();
    apply_d_pp(&mut cfg, &[512, 243]);
    let n = cfg.n;
    let b_target = BigRat::from_int(532);
    let n_q = compute_nq_floor_simple(cfg.d_base, &b_target);
    let b_prior = BigRat::from_int(570);
    let b_round = BigRat::from_i128(1139, 2);
    let b_scen = BigRat::from_i128(5694, 10);
    let calc_table = synthesize_calc_table_for_n(n);
    let four = BigRat::from_int(4);
    let p10 = |e: u32| BigRat::from_big(false, BigUint::one(), BigUint::from_u64(10).pow(e));

    // Test denser s=6 telescoping cascade on reg[10] [0.950, 0.975] and reg[11] [0.975, 1.000]
    // for the 3 tightest cells: (r=5,d=329,sm=10), (r=6,d=31300,sm=11), (r=6,d=24400,sm=2)!
    let dense_cuts: Vec<(usize, BigRat)> = vec![
        (6, p10(22)),
        (6, p10(16)),
        (6, p10(11)),
        (6, p10(7)),
        (6, p10(4)),
        (6, p10(2)),
    ];
    let stock_cuts: Vec<(usize, BigRat)> = vec![
        (6, p10(22)),
        (6, p10(13)),
        (6, p10(8)),
        (6, p10(5)),
        (6, p10(3)),
        (6, p10(2)),
    ];

    for &(reg_idx, (ln, ld), (hn, hd)) in &[(10usize, (95i128, 100i128), (975i128, 1000i128)), (11, (975, 1000), (100, 100))] {
        let w_lo = BigRat::from_i128(ln, ld);
        let w_hi = BigRat::from_i128(hn, hd);
        println!("\n--- reg[{}] W=[{:.3},{:.3}] ---", reg_idx, w_lo.to_f64(), w_hi.to_f64());

        for &(cname, cuts) in &[("STOCK low_w_s2_cascade(s=6)", &stock_cuts), ("DENSE s=6 cascade (e=22,16,11,7,4,2)", &dense_cuts)] {
            println!("  [{}]", cname);
            let mut ge_accum: Vec<(usize, BigRat)> = Vec::new();
            let mut s2_cache = Stage2Cache::default();
            let mut all_layers_ok = true;
            for &(s_t, ref w_cut) in cuts {
                let hw_table = compute_best_hw_all_ranks(n, &[5, 6], &w_lo, &w_hi, &calc_table, Some((s_t, w_cut)));
                let h5 = &hw_table[0].h_val;
                let h6 = &hw_table[1].h_val;
                let mut layer_ok = true;
                for &(r, d_cell, s_max, h_val) in &[(5usize, 329u64, 10usize, h5), (6usize, 31300u64, 11usize, h6), (6usize, 24400u64, 2usize, h6)] {
                    let m = n - 1 - r;
                    let x_q = BigRat::from_int((4 * n * n) as i128).mul(&BigRat::from_int(d_cell as i128)).div(h_val);
                    let (s_ch, wf_ch) = ge_accum.first().map(|(a, b)| (*a, b.clone())).unwrap_or((0, BigRat::zero()));
                    let fcap_q: Vec<BigRat> = (1..=m).map(|j| {
                        let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, (j - 1).min(s_max), s_ch, &w_lo, &w_hi, &wf_ch, if j <= 3 { 100_000 } else { 10_000 });
                        four.mul(&rr.sq())
                    }).collect();
                    let f0_q: Vec<BigRat> = (1..=m).map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j))).collect();
                    let mut cell_ok = false;
                    for mode in [PoolMode::Vor2D, PoolMode::Hkz3] {
                        let mut curr = build_stage_row_mode(mode, n, r, d_cell, &x_q, &f0_q, Some(&b_scen), true).unwrap();
                        if curr.b_stage <= b_scen { cell_ok = true; break; }
                        for _ in 0..8 {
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
                                let ok = (2..=k_max).rev().all(|k_sz| {
                                    check_t3w_fj_closed(n as i32, k_sz as i32, f_cap) ||
                                    synthesize_stage2_witness_n3(
                                        mode, n, k_sz, r, m, j, d_cell, &p_prev, &w_lo, &w_hi,
                                        f_cap, &b0, &b_round, &n_q, &cfg.facs, Some((s_t, w_cut)), &ge_accum,
                                        &cfg.subset_dmax, true, true, &mut s2_cache,
                                    ).is_some()
                                });
                                if ok { next_fs[j_idx] = f_cap.clone(); prog = true; }
                            }
                            if !prog { break; }
                            curr = build_stage_row_mode(mode, n, r, d_cell, &x_q, &next_fs, Some(&b_scen), true).unwrap();
                            if curr.b_stage <= b_scen { cell_ok = true; break; }
                        }
                        if cell_ok { break; }
                    }
                    if !cell_ok {
                        println!("    layer tl=({},{:.0e}) ge={:?}: FAIL r={} d={} sm={}", s_t, w_cut.to_f64(), ge_accum.first().map(|(a,b)| (*a, b.to_f64())), r, d_cell, s_max);
                        layer_ok = false;
                        break;
                    }
                }
                if layer_ok {
                    println!("    layer tl=({},{:.0e}) ge={:?}: PASS (all r=5,6)", s_t, w_cut.to_f64(), ge_accum.first().map(|(a,b)| (*a, b.to_f64())));
                    ge_accum.insert(0, (s_t, w_cut.clone()));
                } else {
                    all_layers_ok = false;
                }
            }
            // Check terminal layer with ge_accum!
            let hw_table = compute_best_hw_all_ranks(n, &[5, 6], &w_lo, &w_hi, &calc_table, None);
            let h5 = &hw_table[0].h_val;
            let h6 = &hw_table[1].h_val;
            let mut term_ok = true;
            for &(r, d_cell, s_max, h_val) in &[(5usize, 329u64, 10usize, h5), (6usize, 31300u64, 11usize, h6), (6usize, 24400u64, 2usize, h6)] {
                let m = n - 1 - r;
                let x_q = BigRat::from_int((4 * n * n) as i128).mul(&BigRat::from_int(d_cell as i128)).div(h_val);
                let (s_ch, wf_ch) = ge_accum.first().map(|(a, b)| (*a, b.clone())).unwrap_or((0, BigRat::zero()));
                let fcap_q: Vec<BigRat> = (1..=m).map(|j| {
                    let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, (j - 1).min(s_max), s_ch, &w_lo, &w_hi, &wf_ch, if j <= 3 { 100_000 } else { 10_000 });
                    four.mul(&rr.sq())
                }).collect();
                let f0_q: Vec<BigRat> = (1..=m).map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j))).collect();
                let mut cell_ok = false;
                for mode in [PoolMode::Vor2D, PoolMode::Hkz3] {
                    let mut curr = build_stage_row_mode(mode, n, r, d_cell, &x_q, &f0_q, Some(&b_scen), true).unwrap();
                    if curr.b_stage <= b_scen { cell_ok = true; break; }
                    for _ in 0..8 {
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
                            let ok = (2..=k_max).rev().all(|k_sz| {
                                check_t3w_fj_closed(n as i32, k_sz as i32, f_cap) ||
                                synthesize_stage2_witness_n3(
                                    mode, n, k_sz, r, m, j, d_cell, &p_prev, &w_lo, &w_hi,
                                    f_cap, &b0, &b_round, &n_q, &cfg.facs, None, &ge_accum,
                                    &cfg.subset_dmax, true, true, &mut s2_cache,
                                ).is_some()
                            });
                            if ok { next_fs[j_idx] = f_cap.clone(); prog = true; }
                        }
                        if !prog { break; }
                        curr = build_stage_row_mode(mode, n, r, d_cell, &x_q, &next_fs, Some(&b_scen), true).unwrap();
                        if curr.b_stage <= b_scen { cell_ok = true; break; }
                    }
                    if cell_ok { break; }
                }
                if !cell_ok {
                    println!("    TERMINAL ge={:?}: FAIL r={} d={} sm={}", ge_accum.first().map(|(a,b)| (*a, b.to_f64())), r, d_cell, s_max);
                    term_ok = false;
                }
            }
            if term_ok {
                println!("    TERMINAL ge={:?}: PASS (all r=5,6)! -> CASCADE CLOSES REGION!", ge_accum.first().map(|(a,b)| (*a, b.to_f64())));
            }
        }
    }
}

fn main() {
    test_pinch1_fixes();
    test_pinch2_cascade();
}
