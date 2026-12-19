#![allow(dead_code, unused_imports, unused_variables)]

#[path = "../../../tools/n2synth/src/bigint.rs"]
mod bigint;
#[path = "../../../tools/n2synth/src/caps.rs"]
mod caps;
#[path = "../../../tools/n2synth/src/hw_rpp.rs"]
mod hw_rpp;
#[path = "../../../tools/n2synth/src/qmath.rs"]
mod qmath;
#[path = "../../../tools/n2synth/src/stage2.rs"]
mod stage2;
#[path = "../../../tools/n2synth/src/types.rs"]
mod types;

use crate::bigint::{BigRat, BigUint};
use crate::caps::{build_n2_caps, max_odd_le, pareto_dedup_cells, CapPreset, KConfig};
use crate::hw_rpp::{
    build_stage_row_mode, compute_best_hw_all_ranks, eta_for_mode, stage0_fj_q,
    synthesize_calc_table_for_n, synthesize_rpp_level_tang_bounded, synthesize_rpp_n3_entry,
    RppSubCache, HKZ3_SCALE,
};
use crate::qmath::{
    check_t3w_fj_closed, t3w_boost_branch_a_sharp_f, t3w_boost_branch_b_range_f, th2_quartic_w,
};
use crate::stage2::{
    fast_s2_check_jk_float_n3, pdd_loss_log, smallest_valid_gp, synthesize_stage2_witness_n3,
    Stage2Cache,
};
use crate::types::{PoolMode, QuarticRppN3Entry};
use std::collections::{BTreeSet, HashMap};
use std::path::Path;

fn compute_nq_floor_simple(d_base: u64, b_target: &BigRat) -> BigUint {
    let log_nq = b_target.to_f64() - (d_base as f64).ln() - 0.05;
    if log_nq <= 0.0 {
        return BigUint::one();
    }
    let exp_floor = (log_nq / std::f64::consts::LN_10).floor() as i32;
    let sig_digits = 12i32;
    let p = (exp_floor - sig_digits + 1).max(0) as u32;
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

fn snap_clean_fj(cand_f: f64, f_prev_q: &BigRat, f_cap_q: &BigRat) -> BigRat {
    let f_cap_f = f_cap_q.to_f64();
    if cand_f >= f_cap_f * 0.999 {
        return f_cap_q.clone();
    }
    for &den in &[1000i128, 10_000, 100_000, 1_000_000] {
        let q = BigRat::from_i128((cand_f * (den as f64)).floor() as i128, den);
        if &q > f_prev_q && &q <= f_cap_q {
            return q;
        }
    }
    f_prev_q.clone()
}

/// Exact mirror of `synthesize_cell_chain_n3_ign` single round (with float binary search).
fn run_ign_cell_to_stall(
    mode: PoolMode,
    n: usize,
    r: usize,
    s_max: usize,
    d_cell: u64,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fcap_q: &[BigRat],
    b_prior: &BigRat,
    b_scen: &BigRat,
    b_round: &BigRat,
    n_q: &BigUint,
    d_base: u64,
    facs: &[(u64, u32)],
    pdd_losses: &[f64],
    subset_dmax: &[u64],
    s2_cache: &mut Stage2Cache,
) -> (f64, Vec<BigRat>, BigUint, bool) {
    let m = n - 1 - r;
    let x_q = BigRat::from_int((4 * n * n) as i128)
        .mul(&BigRat::from_int(d_cell as i128))
        .div(h_val);
    let f0_q: Vec<BigRat> = (1..=m)
        .map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j)))
        .collect();
    let mut curr = build_stage_row_mode(mode, n, r, d_cell, &x_q, &f0_q, Some(b_scen), true).unwrap();
    if &curr.b_stage <= b_scen {
        return (curr.b_stage.to_f64(), curr.row.fs, curr.row.ps_nat[m - 1].clone(), true);
    }
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let log_nq_f = n_q.log_f64();
    let log_d_base = (d_base as f64).ln();

    for _step in 0..20 {
        let p_prev = curr.row.ps_nat[m - 1].clone();
        let b0 = b_prior.clone().min(curr.b_stage.clone());
        let b0_f = b0.to_f64();
        let b_low_f = b_round.to_f64();
        let ll_cur_f = (d_cell as f64).ln()
            - (p_prev.log_f64() - (m as f64) * (HKZ3_SCALE as f64).ln());
        let mut next_fs = curr.row.fs.clone();
        let mut progressed = false;

        for j_idx in 0..m {
            let j = j_idx + 1;
            let f_prev = &curr.row.fs[j_idx];
            let f_cap = &fcap_q[j_idx];
            if f_prev >= f_cap {
                continue;
            }
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let eta_sq_f = eta_for_mode(mode, j).to_f64();
            let f_prev_f = f_prev.to_f64();
            let f_cap_f = f_cap.to_f64();

            let check_all_k_f = |fv: f64, cache: &mut Stage2Cache| -> bool {
                for k_sz in (2..=k_max).rev() {
                    if !fast_s2_check_jk_float_n3(
                        n, j, k_sz, true, w_lo_f, w_hi_f, fv, eta_sq_f, b0_f, b_low_f,
                        log_nq_f, log_d_base, pdd_losses, subset_dmax, r, ll_cur_f, 0.01,
                        true, cache,
                    ) {
                        return false;
                    }
                }
                true
            };
            let target_f = if check_all_k_f(f_cap_f, s2_cache) {
                f_cap_f
            } else {
                let mut lo_f = f_prev_f;
                let mut hi_f = f_cap_f;
                for _ in 0..10 {
                    let mid_f = 0.5 * (lo_f + hi_f);
                    if check_all_k_f(mid_f, s2_cache) {
                        lo_f = mid_f;
                    } else {
                        hi_f = mid_f;
                    }
                }
                lo_f
            };

            let mut try_exact = |cand_q: &BigRat, cache: &mut Stage2Cache| -> bool {
                for k_sz in (2..=k_max).rev() {
                    if check_t3w_fj_closed(n as i32, k_sz as i32, cand_q) {
                        continue;
                    }
                    if synthesize_stage2_witness_n3(
                        mode, n, k_sz, r, m, j, d_cell, &p_prev, w_lo, w_hi, cand_q, &b0,
                        b_round, n_q, facs, None, &[], subset_dmax, true, true, cache,
                    ).is_none() {
                        return false;
                    }
                }
                true
            };

            let mut cands = Vec::new();
            if target_f >= f_cap_f * 0.9999 {
                cands.push(f_cap.clone());
            } else if target_f > f_prev_f * 1.001 {
                let q1 = snap_clean_fj(target_f, f_prev, f_cap);
                if &q1 > f_prev {
                    cands.push(q1);
                }
            }
            for &alpha in &[0.92_f64, 0.75, 0.50, 0.25, 0.12] {
                let hi_t = if target_f > f_prev_f * 1.001 { target_f } else { f_cap_f };
                let cf = f_prev_f.powf(1.0 - alpha) * hi_t.powf(alpha);
                let cq = snap_clean_fj(cf, f_prev, f_cap);
                if &cq > f_prev && !cands.contains(&cq) {
                    cands.push(cq);
                }
            }
            for cq in &cands {
                if try_exact(cq, s2_cache) {
                    next_fs[j_idx] = cq.clone();
                    progressed = true;
                    break;
                }
            }
        }
        if !progressed {
            break;
        }
        let prev_b = curr.b_stage.to_f64();
        curr = build_stage_row_mode(mode, n, r, d_cell, &x_q, &next_fs, Some(b_scen), true).unwrap();
        if &curr.b_stage <= b_scen {
            return (curr.b_stage.to_f64(), curr.row.fs, curr.row.ps_nat[m - 1].clone(), true);
        }
        if prev_b - curr.b_stage.to_f64() < 0.005 {
            break;
        }
    }
    (curr.b_stage.to_f64(), curr.row.fs, curr.row.ps_nat[m - 1].clone(), false)
}

fn diagnose_pinch1() {
    println!("========================================================================");
    println!("PINCH 1 (EXACT MIRROR): k=21 (K21_V6, D_0, n3) 874->873.5 W=[2.47,2.51]");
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

    let w_lo = BigRat::from_i128(247, 100);
    let w_hi = BigRat::from_i128(251, 100);
    let hw_table = compute_best_hw_all_ranks(n, &ranks, &w_lo, &w_hi, &calc_table, None);
    let hw_by_r: HashMap<usize, BigRat> = hw_table.iter().map(|e| (e.r, e.h_val.clone())).collect();
    let pdd_losses: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();

    let b_prior = BigRat::from_int(874);
    let b_round = BigRat::from_i128(1747, 2);
    let b_scen = BigRat::from_i128(8734, 10);
    let four = BigRat::from_int(4);

    let mut ign_rpp_cache: HashMap<(usize, usize), BigRat> = HashMap::new();
    let mut get_r_ign = |j: usize, s_max: usize| -> BigRat {
        let s_cap = (j - 1).min(s_max);
        if let Some(v) = ign_rpp_cache.get(&(j, s_cap)) { return v.clone(); }
        let r_den = if j <= 3 { 100_000 } else { 10_000 };
        let (r_rad, _) = synthesize_rpp_level_tang_bounded(n, j, s_cap, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
        ign_rpp_cache.insert((j, s_cap), r_rad.clone());
        r_rad
    };

    let mut all_cells = dedup.clone();
    all_cells.push((cfg.r_hi, n - 1 - cfg.r_hi, max_odd_le(n).pow(cfg.r_hi as u32)));

    for &(bt_num, bt_den) in &[(7032i128, 10i128), (7030, 10), (7020, 10), (6990, 10)] {
        let b_target = BigRat::from_i128(bt_num, bt_den);
        let n_q = compute_nq_floor_simple(cfg.d_base, &b_target);
        let mut s2_cache = Stage2Cache::default();
        println!("\n--- B_target = {:.1} ---", b_target.to_f64());
        let mut n_fail = 0;
        for &(r, s_max, d_cell) in &all_cells {
            let a = n - s_max;
            let m = n - 1 - r;
            let h_val = &hw_by_r[&r];
            let fcap_q: Vec<BigRat> = (1..=m).map(|j| four.mul(&get_r_ign(j, s_max).sq())).collect();
            let (bv, _, _, ok_v) = run_ign_cell_to_stall(
                PoolMode::Vor2D, n, r, s_max, d_cell, h_val, &w_lo, &w_hi, &fcap_q,
                &b_prior, &b_scen, &b_round, &n_q, cfg.d_base, &cfg.facs, &pdd_losses, &cfg.subset_dmax, &mut s2_cache,
            );
            if ok_v { continue; }
            let (bh, fs_h, p_prev_h, ok_h) = run_ign_cell_to_stall(
                PoolMode::Hkz3, n, r, s_max, d_cell, h_val, &w_lo, &w_hi, &fcap_q,
                &b_prior, &b_scen, &b_round, &n_q, cfg.d_base, &cfg.facs, &pdd_losses, &cfg.subset_dmax, &mut s2_cache,
            );
            if ok_h { continue; }
            n_fail += 1;
            println!("  FAIL r={} a={} d={} s_max={} | vor={:.3} hkz={:.3} (goal=873.4)", r, a, d_cell, s_max, bv, bh);
            if bt_num == 7020 || bt_num == 6990 {
                // Only inspect the worst cell (r=6 a=20 d=23105) in detail
                if r == 6 && d_cell == 23105 {
                    let b0 = b_prior.clone();
                    let scale_m = BigUint::from_u64(HKZ3_SCALE).pow(m as u32);
                    let lam_hi = BigRat::from_big(false, scale_m.mul_u64(d_cell), p_prev_h.clone()).ceil_sig(7);
                    let ll_cur = lam_hi.log_abs_f64();
                    println!("    [DETAIL Hkz3 r=6 a=20 d=23105] stalled_b={:.3}, ll_cur={:.4}:", bh, ll_cur);
                    for j_idx in 0..m {
                        let j = j_idx + 1;
                        let f_prev = &fs_h[j_idx];
                        let f_cap = &fcap_q[j_idx];
                        if f_prev >= f_cap { continue; }
                        let f_try = BigRat::from_i128((f_prev.to_f64() * 1.03 * 1e6).floor() as i128, 1_000_000).min(f_cap.clone());
                        let k_max = if s_max < j { n - j - 1 } else { n - j };
                        let eta_sq = eta_for_mode(PoolMode::Hkz3, j);
                        let th2_f = th2_quartic_w(256, j as u32, &w_hi, &f_try, &eta_sq).to_f64();
                        let mut blockers = Vec::new();
                        for k_sz in 2..=k_max {
                            if check_t3w_fj_closed(n as i32, k_sz as i32, &f_try) { continue; }
                            if synthesize_stage2_witness_n3(
                                PoolMode::Hkz3, n, k_sz, r, m, j, d_cell, &p_prev_h, &w_lo, &w_hi,
                                &f_try, &b0, &b_round, &n_q, &cfg.facs, None, &[],
                                &cfg.subset_dmax, true, true, &mut s2_cache,
                            ).is_none() {
                                let gp = smallest_valid_gp(k_sz, &n_q, &cfg.facs, &b0);
                                let e_idx = n - k_sz;
                                let dmax = if e_idx < cfg.subset_dmax.len() { Some(cfg.subset_dmax[e_idx]) } else { None };
                                let d_eff = dmax.map_or(gp.saturating_sub(1), |dm| (dm as u128).min(gp.saturating_sub(1)));
                                let rho = (d_eff as f64).powi(2) * th2_f;
                                let x_max = rho * w_hi.to_f64();
                                let lg = if rho < 0.999 {
                                    0.5 * (s2_cache.stage2_lagrange_log_f(n, k_sz, r, w_lo.to_f64(), w_hi.to_f64(), rho) + (n as f64) * ll_cur)
                                } else { f64::INFINITY };
                                let br_a = x_max < 0.5 || t3w_boost_branch_a_sharp_f(n as i32, k_sz as i32, true, w_hi.to_f64(), x_max, f_try.to_f64(), &[0.2, 0.5, 1.0, 2.0]);
                                let br_b = t3w_boost_branch_b_range_f(n as i32, k_sz as i32, true, w_hi.to_f64(), 0.0, x_max, f_try.to_f64(), &[0.01, 0.05, 0.2, 0.5, 1.0, 2.0]);
                                blockers.push(format!("k={}(d_eff={},dmax={:?},rho={:.4},x={:.3},lag={:.2},A={},B={})",
                                    k_sz, d_eff, dmax, rho, x_max, lg, br_a, br_b));
                            }
                        }
                        if !blockers.is_empty() {
                            println!("      j={:2} f_prev={:.6} (cap={:.6}): {}", j, f_prev.to_f64(), f_cap.to_f64(), blockers.join(" | "));
                        }
                    }
                }
            }
        }
        if n_fail == 0 {
            println!("  ALL {} cells PASSED!", all_cells.len());
        }
    }
}

fn diagnose_pinch2() {
    println!("\n========================================================================");
    println!("PINCH 2: k=19 (K19_V6, --d-pp 512,243, n3) 570->569.5, reg[8,10,11], B_tgt=532");
    println!("========================================================================");
    let mut cfg = KConfig::for_k(19).unwrap();
    apply_d_pp(&mut cfg, &[512, 243]);
    let preset = CapPreset::from_name("K19_V6").unwrap();
    let (_, active_cells) = build_n2_caps(Path::new("LonelyRunner/Sieve"), cfg.n, cfg.r_hi, &preset.overrides).unwrap();
    let dedup = pareto_dedup_cells(cfg.n, &active_cells);
    let calc_table = synthesize_calc_table_for_n(cfg.n);
    let n = cfg.n;
    let mut rank_set: BTreeSet<usize> = active_cells.iter().map(|&(r, _, _)| r).collect();
    rank_set.insert(cfg.r_hi);
    let ranks: Vec<usize> = rank_set.into_iter().collect();
    let pdd_losses: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();

    let b_target = BigRat::from_int(532);
    let n_q = compute_nq_floor_simple(cfg.d_base, &b_target);
    let b_prior = BigRat::from_int(570);
    let b_round = BigRat::from_i128(1139, 2);
    let b_scen = BigRat::from_i128(5694, 10);
    let four = BigRat::from_int(4);

    let regs: &[(usize, (i128, i128), (i128, i128))] = &[
        (8, (88, 100), (915, 1000)),
        (10, (95, 100), (975, 1000)),
        (11, (975, 1000), (100, 100)),
    ];

    for &(reg_idx, (ln, ld), (hn, hd)) in regs {
        let w_lo = BigRat::from_i128(ln, ld);
        let w_hi = BigRat::from_i128(hn, hd);
        println!("\n--- reg[{}] W=[{:.3}, {:.3}] ---", reg_idx, w_lo.to_f64(), w_hi.to_f64());
        let hw_table = compute_best_hw_all_ranks(n, &ranks, &w_lo, &w_hi, &calc_table, None);
        let hw_by_r: HashMap<usize, BigRat> = hw_table.iter().map(|e| (e.r, e.h_val.clone())).collect();
        let mut s2_cache = Stage2Cache::default();
        let mut rpp_sc = RppSubCache::default();

        // Check ALL cells on .ign first (fast) and r=5,6 on anisoN3
        for &(r, s_max, d_cell) in &dedup {
            if r > 6 { continue; }
            let a = n - s_max;
            let m = n - 1 - r;
            let h_val = &hw_by_r[&r];
            let fcap_ign: Vec<BigRat> = (1..=m)
                .map(|j| {
                    let s_cap = (j - 1).min(s_max);
                    let r_den = if j <= 3 { 100_000 } else { 10_000 };
                    let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, s_cap, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                    four.mul(&rr.sq())
                })
                .collect();
            let x_val = BigRat::from_int((4 * n * n) as i128).mul(&BigRat::from_int(d_cell as i128)).div(h_val).ceil_sig(7);
            let top_vor = build_stage_row_mode(PoolMode::Vor2D, n, r, d_cell, &x_val, &fcap_ign, None, true).unwrap().b_stage.to_f64();
            let top_hkz = build_stage_row_mode(PoolMode::Hkz3, n, r, d_cell, &x_val, &fcap_ign, None, true).unwrap().b_stage.to_f64();

            let (bv, _, _, ok_v) = run_ign_cell_to_stall(
                PoolMode::Vor2D, n, r, s_max, d_cell, h_val, &w_lo, &w_hi, &fcap_ign,
                &b_prior, &b_scen, &b_round, &n_q, cfg.d_base, &cfg.facs, &pdd_losses, &cfg.subset_dmax, &mut s2_cache,
            );
            let (bh, fs_h, p_prev_h, ok_h) = run_ign_cell_to_stall(
                PoolMode::Hkz3, n, r, s_max, d_cell, h_val, &w_lo, &w_hi, &fcap_ign,
                &b_prior, &b_scen, &b_round, &n_q, cfg.d_base, &cfg.facs, &pdd_losses, &cfg.subset_dmax, &mut s2_cache,
            );
            if !ok_v && !ok_h {
                println!("  IGN-FAIL r={} a={} d={} s_max={} | top_vor={:.2} top_hkz={:.2} | stall_vor={:.2} stall_hkz={:.2}",
                    r, a, d_cell, s_max, top_vor, top_hkz, bv, bh);
                // Print blockers on Hkz3 .ign if top_hkz <= 575, OR check anisoN3 if top_hkz > 569.4
                if r == 5 || (r == 6 && (s_max == 0 || s_max == 2 || s_max == 11)) {
                    // Check why .ign stalled AND what anisoN3 gets
                    let b0 = b_prior.clone();
                    let scale_m = BigUint::from_u64(HKZ3_SCALE).pow(m as u32);
                    let lam_hi = BigRat::from_big(false, scale_m.mul_u64(d_cell), p_prev_h.clone()).ceil_sig(7);
                    let ll_cur = lam_hi.log_abs_f64();
                    for j_idx in 0..m {
                        let j = j_idx + 1;
                        let f_prev = &fs_h[j_idx];
                        let f_cap = &fcap_ign[j_idx];
                        if f_prev >= f_cap { continue; }
                        let f_try = BigRat::from_i128((f_prev.to_f64() * 1.05 * 1e6).floor() as i128, 1_000_000).min(f_cap.clone());
                        let k_max = if s_max < j { n - j - 1 } else { n - j };
                        let eta_sq = eta_for_mode(PoolMode::Hkz3, j);
                        let th2_f = th2_quartic_w(256, j as u32, &w_hi, &f_try, &eta_sq).to_f64();
                        let mut blockers = Vec::new();
                        for k_sz in 2..=k_max {
                            if check_t3w_fj_closed(n as i32, k_sz as i32, &f_try) { continue; }
                            if synthesize_stage2_witness_n3(
                                PoolMode::Hkz3, n, k_sz, r, m, j, d_cell, &p_prev_h, &w_lo, &w_hi,
                                &f_try, &b0, &b_round, &n_q, &cfg.facs, None, &[],
                                &cfg.subset_dmax, true, true, &mut s2_cache,
                            ).is_none() {
                                let gp = smallest_valid_gp(k_sz, &n_q, &cfg.facs, &b0);
                                let e_idx = n - k_sz;
                                let dmax = if e_idx < cfg.subset_dmax.len() { Some(cfg.subset_dmax[e_idx]) } else { None };
                                let d_eff = dmax.map_or(gp.saturating_sub(1), |dm| (dm as u128).min(gp.saturating_sub(1)));
                                let rho = (d_eff as f64).powi(2) * th2_f;
                                let lg = if rho < 0.999 {
                                    0.5 * (s2_cache.stage2_lagrange_log_f(n, k_sz, r, w_lo.to_f64(), w_hi.to_f64(), rho) + (n as f64) * ll_cur)
                                } else { f64::INFINITY };
                                blockers.push(format!("k={}(d_eff={},rho={:.4},lag={:.2})", k_sz, d_eff, rho, lg));
                            }
                        }
                        if !blockers.is_empty() {
                            println!("    [ign] j={:2} f_prev={:.5} (cap={:.5}): {}", j, f_prev.to_f64(), f_cap.to_f64(), blockers.join(" | "));
                        }
                    }
                    // Also check anisoN3 top_b (assuming all stage-2 passes)
                    let mut aniso_fs = fs_h.clone();
                    for j_idx in 0..m {
                        let j = j_idx + 1;
                        let pf_floor: Vec<BigRat> = aniso_fs.iter().take(j - 1).map(|x| x.floor_sig(4)).collect();
                        let (fc, _ent) = synthesize_rpp_n3_entry(n, j, s_max, &w_lo, &w_hi, &[], &pf_floor, None, 10, &mut rpp_sc);
                        if fc > aniso_fs[j_idx] {
                            aniso_fs[j_idx] = fc;
                        }
                    }
                    let top_aniso = build_stage_row_mode(PoolMode::Hkz3, n, r, d_cell, &x_val, &aniso_fs, None, true).unwrap().b_stage.to_f64();
                    println!("    [anisoN3 ideal top_b={:.2} (uncut)]", top_aniso);
                }
            }
        }
    }
}

fn main() {
    diagnose_pinch1();
    diagnose_pinch2();
}
