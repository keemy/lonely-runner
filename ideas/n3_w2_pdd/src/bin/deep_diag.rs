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
    check_t3w_fj_closed, q_prod_cap_w_quartic_f, th2_quartic_w,
};
use crate::stage2::{
    fast_s2_check_jk_float_n3, pdd_loss_log, smallest_valid_gp,
    synthesize_stage2_tail_le_lagrange_coupled, synthesize_stage2_witness_n3, Stage2Cache,
};
use crate::types::PoolMode;
use std::collections::{BTreeSet, HashMap};
use std::path::Path;

fn compute_nq_floor_simple(d_base: u64, b_target: &BigRat) -> BigUint {
    let log_nq = b_target.to_f64() - (d_base as f64).ln() - 0.05;
    if log_nq <= 0.0 {
        return BigUint::one();
    }
    let exp_floor = (log_nq / std::f64::consts::LN_10).floor() as i32;
    let p = (exp_floor - 11).max(0) as u32;
    let mant = (log_nq - (p as f64) * std::f64::consts::LN_10).exp().floor() as u64;
    BigUint::from_u64(mant.max(1)).mul(&BigUint::from_u64(10).pow(p))
}

fn apply_d_pp(cfg: &mut KConfig, pps: &[u64]) {
    let mut facs = cfg.facs.clone();
    for &pp in pps {
        let (p, exp) = match pp {
            512 => (2, 9),
            243 => (3, 5),
            _ => panic!("bad pp"),
        };
        if let Some(e) = facs.iter_mut().find(|(fp, _)| *fp == p) {
            e.1 = e.1.max(exp);
        } else {
            facs.push((p, exp));
        }
    }
    facs.sort_by_key(|&(p, _)| p);
    let mut d = 1u64;
    for &(p, exp) in &facs {
        d *= p.pow(exp);
    }
    cfg.d_base = d;
    cfg.facs = facs;
}

fn eval_m_in_out(n: usize, mu: f64) -> (f64, f64) {
    let nf = n as f64;
    if mu <= 0.0 {
        return (0.0, -nf * std::f64::consts::LN_2);
    }
    let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
    for _ in 0..45 {
        let mid = 0.5 * (lo + hi);
        let m8 = mid.powi(8);
        let op = 1.0 + mid;
        if mu * m8 * (8.0 + 7.0 * mid) / (op * op) <= 8.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let t_in = 0.5 * (lo + hi);
    let lm_in = 8.0 * t_in.ln() - mu * t_in.powi(8) / (1.0 + t_in);
    let nm8 = (n - 8) as f64;
    let (mut lo2, mut hi2) = (1e-12_f64, 1.0_f64);
    for _ in 0..45 {
        let mid = 0.5 * (lo2 + hi2);
        let m8 = mid.powi(8);
        if nm8 * mid + mu * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 {
            lo2 = mid;
        } else {
            hi2 = mid;
        }
    }
    let t_out = 0.5 * (lo2 + hi2);
    let lm_out = 8.0 * t_out.ln() - nf * (1.0 + t_out).ln() - mu * t_out.powi(8) / (1.0 + t_out);
    (lm_in, lm_out)
}

/// Exact fine-grid per-r_c coupled Lagrange (k_0 notin C) vs stock single-(mu_c,mu_e) coupled vs uncoupled.
fn compare_lagrange_variants(n: usize, k: usize, r: usize, w_lo: f64, w_hi: f64, rho: f64, ll_cur: f64, cache: &mut Stage2Cache) -> (f64, f64, f64) {
    let e = n - k;
    let nf = n as f64;
    let lw_lo = w_lo.ln();
    let lw_hi = w_hi.ln();
    let n_log2 = nf * std::f64::consts::LN_2;
    let rc_lo = r.saturating_sub(e);
    let rc_hi = r.min(k);

    // 1. Stock uncoupled
    let uncoupled = 0.5 * (cache.stage2_lagrange_log_f(n, k, r, w_lo, w_hi, rho) + nf * ll_cur);

    // Build fine mu grids
    let mu_c_opt = (k as f64) / (rho * 0.5 * (w_lo + w_hi)).max(1e-36);
    let mut mu_c_grid = vec![0.0];
    for p in -20..=20 {
        let v = mu_c_opt * 1.15_f64.powi(p);
        if v.is_finite() && v > 0.0 && v < 1e35 {
            mu_c_grid.push(v);
        }
    }
    let mut mu_e_grid = vec![0.0];
    for p in -10..=30 {
        mu_e_grid.push(1.25_f64.powi(p));
    }
    let c_vals: Vec<(f64, f64, f64)> = mu_c_grid.iter().map(|&m| { let (a, b) = eval_m_in_out(n, m); (m, a, b) }).collect();
    let e_vals: Vec<(f64, f64, f64)> = mu_e_grid.iter().map(|&m| { let (a, b) = eval_m_in_out(n, m); (m, a, b) }).collect();

    // 2. Single-(mu_c, mu_e) coupled (fine grid)
    let mut best_single = 1e18_f64;
    for &(mu_e, lmi_e, lmo_e) in &e_vals {
        for &(mu_c, lmi_c, lmo_c) in &c_vals {
            if mu_c < mu_e { continue; }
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
            if worst_rc < best_single { best_single = worst_rc; }
        }
    }

    // 3. Per-r_c coupled (different (mu_c, mu_e) for each r_c!)
    let mut worst_per_rc = -1e300_f64;
    for r_c in rc_lo..=rc_hi {
        let r_e = r - r_c;
        let mut best_rc = 1e18_f64;
        for &(mu_e, lmi_e, lmo_e) in &e_vals {
            for &(mu_c, lmi_c, lmo_c) in &c_vals {
                if mu_c < mu_e { continue; }
                let alpha_w = (mu_c - mu_e) * rho + mu_e;
                let beta_c = 0.5 * mu_e;
                let end_log = (alpha_w * w_lo - beta_c - nf * lw_lo).max(alpha_w * w_hi - beta_c - nf * lw_hi);
                let pc = end_log + (r_c as f64) * lmi_c + ((k - r_c) as f64) * lmo_c;
                let bi = if r_e >= 1 { pc + ((r_e - 1) as f64) * lmi_e + ((e - r_e) as f64) * lmo_e } else { -1e300 };
                let bo = if r_e + 1 <= e { -n_log2 + pc + (r_e as f64) * lmi_e + ((e - 1 - r_e) as f64) * lmo_e } else { -1e300 };
                let v = bi.max(bo);
                if v < best_rc { best_rc = v; }
            }
        }
        if best_rc > worst_per_rc { worst_per_rc = best_rc; }
    }

    (uncoupled, 0.5 * (best_single + nf * ll_cur), 0.5 * (worst_per_rc + nf * ll_cur))
}

fn test_pinch1_refinements() {
    println!("========================================================================");
    println!("PINCH 1 REFINEMENT ANALYSIS: k=21 r=6 a=20 d=23105 s_max=0 W=[2.47,2.51]");
    println!("========================================================================");
    let cfg = KConfig::for_k(21).unwrap();
    let n = cfg.n;
    let r = 6usize;
    let s_max = 0usize;
    let d_cell = 23105u64;
    let m = n - 1 - r;
    let calc_table = synthesize_calc_table_for_n(n);
    let w_lo = BigRat::from_i128(247, 100);
    let w_hi = BigRat::from_i128(251, 100);
    let hw_table = compute_best_hw_all_ranks(n, &[r], &w_lo, &w_hi, &calc_table, None);
    let h_val = &hw_table[0].h_val;
    let four = BigRat::from_int(4);
    let fcap_q: Vec<BigRat> = (1..=m).map(|j| {
        let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), if j <= 3 { 100_000 } else { 10_000 });
        four.mul(&rr.sq())
    }).collect();
    let f0_q: Vec<BigRat> = (1..=m).map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j))).collect();
    let x_q = BigRat::from_int((4 * n * n) as i128).mul(&BigRat::from_int(d_cell as i128)).div(h_val);
    let b_prior = BigRat::from_int(874);
    let b_round = BigRat::from_i128(1747, 2);
    let b_scen = BigRat::from_i128(8734, 10);
    let pdd_losses: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();

    // Test 1: Why did Stage B3 fail at B_target=703.0 / 702.0? Compare step_iters=12 (default) vs 20 (ext) & 7-step vs 10-step bisection!
    for &(bt_num, bt_den) in &[(7032i128, 10i128), (7030, 10), (7020, 10), (6990, 10)] {
        let b_target = BigRat::from_i128(bt_num, bt_den);
        let n_q = compute_nq_floor_simple(cfg.d_base, &b_target);
        let log_nq_f = n_q.log_f64();
        let log_d_base = (cfg.d_base as f64).ln();
        let mut s2_cache = Stage2Cache::default();

        for &(step_iters, stall_th, b_steps, label) in &[
            (12usize, 0.015_f64, 7usize, "stock-default(12,0.015,7)"),
            (20usize, 0.005_f64, 7usize, "stock-ext(20,0.005,7)"),
            (20usize, 0.005_f64, 10usize, "ext+10bisect(20,0.005,10)"),
        ] {
            let mut curr = build_stage_row_mode(PoolMode::Vor2D, n, r, d_cell, &x_q, &f0_q, Some(&b_scen), true).unwrap();
            let mut steps_taken = 0;
            for _ in 0..step_iters {
                let p_prev = curr.row.ps_nat[m - 1].clone();
                let b0 = b_prior.clone().min(curr.b_stage.clone());
                let ll_cur_f = (d_cell as f64).ln() - (p_prev.log_f64() - (m as f64) * (HKZ3_SCALE as f64).ln());
                let mut next_fs = curr.row.fs.clone();
                let mut prog = false;
                for j_idx in 0..m {
                    let j = j_idx + 1;
                    let f_prev = &curr.row.fs[j_idx];
                    let f_cap = &fcap_q[j_idx];
                    if f_prev >= f_cap { continue; }
                    let k_max = n - j - 1;
                    let eta_sq_f = eta_for_mode(PoolMode::Vor2D, j).to_f64();
                    let check_f = |fv: f64, sc: &mut Stage2Cache| -> bool {
                        for k_sz in (2..=k_max).rev() {
                            if !fast_s2_check_jk_float_n3(
                                n, j, k_sz, true, w_lo.to_f64(), w_hi.to_f64(), fv, eta_sq_f,
                                b0.to_f64(), b_round.to_f64(), log_nq_f, log_d_base, &pdd_losses,
                                &cfg.subset_dmax, r, ll_cur_f, 0.01, true, sc,
                            ) { return false; }
                        }
                        true
                    };
                    let mut lo_f = f_prev.to_f64();
                    let mut hi_f = f_cap.to_f64();
                    let target_f = if check_f(hi_f, &mut s2_cache) { hi_f } else {
                        for _ in 0..b_steps {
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
                    for &a in &[0.92_f64, 0.75, 0.50, 0.25, 0.12] {
                        let ht = if target_f > f_prev.to_f64() * 1.001 { target_f } else { f_cap.to_f64() };
                        let cf = f_prev.to_f64().powf(1.0 - a) * ht.powf(a);
                        let q = BigRat::from_i128((cf * 1e6).floor() as i128, 1_000_000);
                        if &q > f_prev && !cands.contains(&q) { cands.push(q); }
                    }
                    for cq in &cands {
                        let mut ok = true;
                        for k_sz in (2..=k_max).rev() {
                            if check_t3w_fj_closed(n as i32, k_sz as i32, cq) { continue; }
                            if synthesize_stage2_witness_n3(
                                PoolMode::Vor2D, n, k_sz, r, m, j, d_cell, &p_prev, &w_lo, &w_hi,
                                cq, &b0, &b_round, &n_q, &cfg.facs, None, &[], &cfg.subset_dmax,
                                true, true, &mut s2_cache,
                            ).is_none() { ok = false; break; }
                        }
                        if ok { next_fs[j_idx] = cq.clone(); prog = true; break; }
                    }
                }
                if !prog { break; }
                let pb = curr.b_stage.to_f64();
                curr = build_stage_row_mode(PoolMode::Vor2D, n, r, d_cell, &x_q, &next_fs, Some(&b_scen), true).unwrap();
                steps_taken += 1;
                if curr.b_stage <= b_scen { break; }
                if pb - curr.b_stage.to_f64() < stall_th { break; }
            }
            println!("  B_tgt={:.1} {:26}: b_end={:.3} (steps={:2}, {})",
                b_target.to_f64(), label, curr.b_stage.to_f64(), steps_taken,
                if curr.b_stage <= b_scen { "PASS" } else { "FAIL" });
        }
    }

    // Test 2: At B_target=699.0, compare Vor2D stalled state Lagrange variants (uncoupled vs single-coupled vs per-r_c-coupled vs W-split [2.47,2.49] & [2.49,2.51])!
    println!("\n--- Pinch 1 (B_target=699.0) Lagrange & W-split & D_512 comparison ---");
    let b_target = BigRat::from_int(699);
    let n_q = compute_nq_floor_simple(cfg.d_base, &b_target);
    let mut s2_cache = Stage2Cache::default();
    // Get Vor2D stalled state at B_target=699.0
    let mut curr = build_stage_row_mode(PoolMode::Vor2D, n, r, d_cell, &x_q, &f0_q, Some(&b_scen), true).unwrap();
    let log_nq_f = n_q.log_f64();
    let log_d_base = (cfg.d_base as f64).ln();
    for _ in 0..20 {
        let p_prev = curr.row.ps_nat[m - 1].clone();
        let b0 = b_prior.clone().min(curr.b_stage.clone());
        let ll_cur_f = (d_cell as f64).ln() - (p_prev.log_f64() - (m as f64) * (HKZ3_SCALE as f64).ln());
        let mut next_fs = curr.row.fs.clone();
        let mut prog = false;
        for j_idx in 0..m {
            let j = j_idx + 1;
            let f_prev = &curr.row.fs[j_idx];
            let f_cap = &fcap_q[j_idx];
            if f_prev >= f_cap { continue; }
            let k_max = n - j - 1;
            let eta_sq_f = eta_for_mode(PoolMode::Vor2D, j).to_f64();
            let mut lo_f = f_prev.to_f64();
            let mut hi_f = f_cap.to_f64();
            for _ in 0..10 {
                let mid = 0.5 * (lo_f + hi_f);
                let ok_f = (2..=k_max).rev().all(|k_sz| fast_s2_check_jk_float_n3(
                    n, j, k_sz, true, w_lo.to_f64(), w_hi.to_f64(), mid, eta_sq_f,
                    b0.to_f64(), b_round.to_f64(), log_nq_f, log_d_base, &pdd_losses,
                    &cfg.subset_dmax, r, ll_cur_f, 0.01, true, &mut s2_cache,
                ));
                if ok_f { lo_f = mid; } else { hi_f = mid; }
            }
            let cq = BigRat::from_i128((lo_f * 1e6).floor() as i128, 1_000_000);
            if &cq > f_prev {
                let ok = (2..=k_max).rev().all(|k_sz| {
                    check_t3w_fj_closed(n as i32, k_sz as i32, &cq) ||
                    synthesize_stage2_witness_n3(
                        PoolMode::Vor2D, n, k_sz, r, m, j, d_cell, &p_prev, &w_lo, &w_hi,
                        &cq, &b0, &b_round, &n_q, &cfg.facs, None, &[], &cfg.subset_dmax,
                        true, true, &mut s2_cache,
                    ).is_some()
                });
                if ok { next_fs[j_idx] = cq; prog = true; }
            }
        }
        if !prog { break; }
        let pb = curr.b_stage.to_f64();
        curr = build_stage_row_mode(PoolMode::Vor2D, n, r, d_cell, &x_q, &next_fs, Some(&b_scen), true).unwrap();
        if pb - curr.b_stage.to_f64() < 0.005 { break; }
    }
    let p_prev = curr.row.ps_nat[m - 1].clone();
    let ll_cur = (d_cell as f64).ln() - (p_prev.log_f64() - (m as f64) * (HKZ3_SCALE as f64).ln());
    println!("  Vor2D stalled at b={:.3} (need <= 873.4), ll_cur={:.4}:", curr.b_stage.to_f64(), ll_cur);
    for &(j, k_sz) in &[(2usize, 14usize), (3, 13), (4, 12), (6, 11), (7, 10), (8, 9), (9, 8), (11, 7), (13, 6)] {
        let f_try = BigRat::from_i128((curr.row.fs[j - 1].to_f64() * 1.05 * 1e6).floor() as i128, 1_000_000);
        let eta_sq = eta_for_mode(PoolMode::Vor2D, j);
        let th2 = th2_quartic_w(256, j as u32, &w_hi, &f_try, &eta_sq).to_f64();
        let gp = smallest_valid_gp(k_sz, &n_q, &cfg.facs, &b_prior);
        let e_idx = n - k_sz;
        let d_eff = if e_idx < cfg.subset_dmax.len() { (cfg.subset_dmax[e_idx] as u128).min(gp - 1) } else { gp - 1 };
        let rho = (d_eff as f64).powi(2) * th2;
        if rho < 0.999 {
            let (u, sc, pc) = compare_lagrange_variants(n, k_sz, r, 2.47, 2.51, rho, ll_cur, &mut s2_cache);
            let (_, sc_lo, _) = compare_lagrange_variants(n, k_sz, r, 2.47, 2.49, rho, ll_cur, &mut s2_cache);
            let (_, sc_hi, _) = compare_lagrange_variants(n, k_sz, r, 2.49, 2.51, rho, ll_cur, &mut s2_cache);
            println!("    j={:2} k={:2} rho={:.4} | uncoupl={:.3} single_cpl={:.3} per_rc_cpl={:.3} | W_split=({:.3},{:.3})",
                j, k_sz, rho, u, sc, pc, sc_lo, sc_hi);
        }
    }

    // Test 3: What if k=21 uses --d512 (D = 7,449,361,920) or --d-pp 512,243 at B_target=699.0?
    for &(label, pps) in &[("D_0 (2^4*3^2)", &[][..]), ("--d512 (2^9)", &[512u64][..]), ("--d-pp 512,243", &[512u64, 243][..])] {
        let mut c2 = KConfig::for_k(21).unwrap();
        if !pps.is_empty() { apply_d_pp(&mut c2, pps); }
        let nq2 = compute_nq_floor_simple(c2.d_base, &b_target);
        let pl2: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&c2.facs, kk) } else { 0.0 }).collect();
        // Check gp ratio for k=6..11
        let gp11 = smallest_valid_gp(11, &nq2, &c2.facs, &b_prior);
        let gp8 = smallest_valid_gp(8, &nq2, &c2.facs, &b_prior);
        let gp6 = smallest_valid_gp(6, &nq2, &c2.facs, &b_prior);
        println!("  [{}] log_D={:.3} pdd_loss[11]={:.3} pdd_loss[8]={:.3} | gp(11)={} gp(8)={} gp(6)={}",
            label, (c2.d_base as f64).ln(), pl2[11], pl2[8], gp11, gp8, gp6);
    }
}

fn test_pinch2_refinements() {
    println!("\n========================================================================");
    println!("PINCH 2 REFINEMENT ANALYSIS: k=19 (--d-pp 512,243) 570->569.5 reg[10] [0.950,0.975]");
    println!("========================================================================");
    let mut cfg = KConfig::for_k(19).unwrap();
    apply_d_pp(&mut cfg, &[512, 243]);
    let n = cfg.n;
    let b_target = BigRat::from_int(532);
    let n_q = compute_nq_floor_simple(cfg.d_base, &b_target);
    let b_prior = BigRat::from_int(570);
    let b_round = BigRat::from_i128(1139, 2);
    let w_lo = BigRat::from_i128(95, 100);
    let w_hi = BigRat::from_i128(975, 1000);
    let calc_table = synthesize_calc_table_for_n(n);
    let hw_table = compute_best_hw_all_ranks(n, &[5, 6], &w_lo, &w_hi, &calc_table, None);
    let h5 = &hw_table[0].h_val;
    let h6 = &hw_table[1].h_val;
    let mut s2_cache = Stage2Cache::default();

    // Check r=5 a=8 d=329 s_max=10: why did low_w_s2_cascade fail on tl=(6, 1e-5) and why did r=6 a=7 d=31300 fail on tl=(6, 1e-8)?
    // Also test what happens with ge_accum = [(10, 1e-9), (6, 1e-13), (6, 1e-22)]!
    let p10 = |e: u32| BigRat::from_big(false, BigUint::one(), BigUint::from_u64(10).pow(e));
    let ge_10_1e9 = vec![(10usize, p10(9)), (6, p10(13)), (6, p10(22))];
    let four = BigRat::from_int(4);

    for &(r, d_cell, s_max, h_val) in &[(5usize, 329u64, 10usize, h5), (6usize, 31300u64, 11usize, h6), (6usize, 24400u64, 2usize, h6)] {
        let m = n - 1 - r;
        let x_q = BigRat::from_int((4 * n * n) as i128).mul(&BigRat::from_int(d_cell as i128)).div(h_val);
        let fcap_q: Vec<BigRat> = (1..=m).map(|j| {
            let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, (j - 1).min(s_max), 0, &w_lo, &w_hi, &BigRat::zero(), if j <= 3 { 100_000 } else { 10_000 });
            four.mul(&rr.sq())
        }).collect();
        let f0_q: Vec<BigRat> = (1..=m).map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j))).collect();

        // Test terminal layer with ge_accum = [(10, 1e-9), (6, 1e-13), (6, 1e-22)] on Vor2D!
        let mut curr = build_stage_row_mode(PoolMode::Vor2D, n, r, d_cell, &x_q, &f0_q, None, true).unwrap();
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
                        PoolMode::Vor2D, n, k_sz, r, m, j, d_cell, &p_prev, &w_lo, &w_hi,
                        f_cap, &b0, &b_round, &n_q, &cfg.facs, None, &ge_10_1e9, &cfg.subset_dmax,
                        true, true, &mut s2_cache,
                    ).is_some()
                });
                if ok { next_fs[j_idx] = f_cap.clone(); prog = true; }
            }
            if !prog { break; }
            curr = build_stage_row_mode(PoolMode::Vor2D, n, r, d_cell, &x_q, &next_fs, None, true).unwrap();
            if curr.b_stage.to_f64() <= 569.4 { break; }
        }
        println!("  [term ge=(10,1e-9)+(6,1e-13)] r={} d={} s_max={}: b_end={:.2} (goal=569.4 -> {})",
            r, d_cell, s_max, curr.b_stage.to_f64(), if curr.b_stage.to_f64() <= 569.4 { "PASS" } else { "FAIL" });
    }
}

fn main() {
    test_pinch1_refinements();
    test_pinch2_refinements();
}
