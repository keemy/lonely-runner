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
    build_stage_row_mode, compute_best_hw_all_ranks, eta_for_mode, eval_pooling_log_plast_mode,
    stage0_fj_q, synthesize_calc_table_for_n, synthesize_lagrange_min_cert,
    synthesize_lagrange_mout_cert, synthesize_rpp_level_tang_bounded, HKZ3_SCALE,
};
use crate::qmath::{check_t3w_fj_closed, q_prod_cap_w_quartic_f, th2_quartic_w};
use crate::stage2::{
    fast_s2_check_jk_float_n3, pdd_loss_log, smallest_valid_gp, synthesize_lagrange_coupled_cert,
    synthesize_stage2_witness_n3, Stage2Cache,
};
use crate::types::PoolMode;
use std::collections::{BTreeSet, HashMap};
use std::path::Path;

fn compute_nq_floor_exact(d_base: u64, b_target: &BigRat) -> BigUint {
    let log_nq = b_target.to_f64() - (d_base as f64).ln() - 0.05;
    let ln10 = 10.0_f64.ln();
    let e10 = (log_nq / ln10).floor() as i32;
    let mant = ((log_nq - (e10 as f64) * ln10).exp() * 1000.0).floor() as u64;
    let mut nq = BigUint::from_u64(mant).mul(&BigUint::from_u64(10).pow((e10 - 3).max(0) as u32));
    let b_f = b_target.to_f64();
    while nq.mul_u64(d_base).log_f64() >= b_f - 0.01 {
        let (q, _) = nq.mul_u64(99).div_rem_u64(100);
        nq = q;
    }
    nq
}

fn eval_m_in_out_f(n: usize, mu_f: f64) -> (f64, f64) {
    let nf = n as f64;
    if mu_f <= 0.0 {
        return (0.0, -nf * std::f64::consts::LN_2);
    }
    let t_in = if mu_f * 15.0 / 4.0 <= 8.0 {
        1.0
    } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..60 {
            let mid = 0.5 * (lo + hi);
            let m8 = mid.powi(8);
            let op = 1.0 + mid;
            if mu_f * m8 * (8.0 + 7.0 * mid) / (op * op) <= 8.0 {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        0.5 * (lo + hi)
    };
    let lm_in = 8.0 * t_in.ln() - mu_f * t_in.powi(8) / (1.0 + t_in);
    let nm8 = (n - 8) as f64;
    let t_out = if nm8 + mu_f * 7.5 <= 8.0 {
        1.0
    } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..60 {
            let mid = 0.5 * (lo + hi);
            let m8 = mid.powi(8);
            if nm8 * mid + mu_f * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        0.5 * (lo + hi)
    };
    let lm_out = 8.0 * t_out.ln() - nf * (1.0 + t_out).ln() - mu_f * t_out.powi(8) / (1.0 + t_out);
    (lm_in, lm_out)
}

/// Optimal unconstrained H_W with u_{k0}=1 factored out (for mu >= 0 or mu < 0!).
fn true_hw_log_f(n: usize, r: usize, w_lo: f64, w_hi: f64) -> (f64, f64, f64) {
    // Check both positive and negative mu:
    // min_mu max_{W in [w_lo, w_hi]} (mu*(W - 0.5) - n*ln W) + max( (r-1)*lm_in + (n-r)*lm_out, -n*ln2 + r*lm_in + (n-1-r)*lm_out )
    let nf = n as f64;
    let n_log2 = nf * std::f64::consts::LN_2;
    let eval_hw = |mu: f64| -> f64 {
        // Compute max_{t in (0,1]} 8*ln t - mu * t^8/(1+t) and max_{t in (0,1]} 8*ln t - n*ln(1+t) - mu*t^8/(1+t)
        let mut lmi = -1e300_f64;
        let mut lmo = -1e300_f64;
        for i in 1..=2000 {
            let t = (i as f64) / 2000.0;
            let w = t.powi(8) / (1.0 + t);
            let v1 = 8.0 * t.ln() - mu * w;
            let v2 = v1 - nf * (1.0 + t).ln();
            if v1 > lmi { lmi = v1; }
            if v2 > lmo { lmo = v2; }
        }
        let end = (mu * (w_lo - 0.5) - nf * w_lo.ln()).max(mu * (w_hi - 0.5) - nf * w_hi.ln());
        let bi = end + ((r - 1) as f64) * lmi + ((n - r) as f64) * lmo;
        let bo = -n_log2 + end + (r as f64) * lmi + ((n - 1 - r) as f64) * lmo;
        bi.max(bo)
    };
    let mut best_all = 1e300_f64;
    let mut best_mu_all = 0.0_f64;
    let mut best_pos = 1e300_f64;
    for i in -200..=400 {
        let mu = (i as f64) * 0.1;
        let v = eval_hw(mu);
        if v < best_all {
            best_all = v;
            best_mu_all = mu;
        }
        if mu >= 0.0 && v < best_pos {
            best_pos = v;
        }
    }
    // Note: H_W = exp(-val / n), so log(H_W) = -val / n
    (-best_all / nf, best_mu_all, -best_pos / nf)
}

fn coupled_detail(
    n: usize,
    k: usize,
    r: usize,
    w_lo: f64,
    w_hi: f64,
    rho: f64,
    ll_cur: f64,
) -> (f64, f64, f64, usize) {
    let e = n - k;
    let nf = n as f64;
    let lw_lo = w_lo.ln();
    let lw_hi = w_hi.ln();
    let n_log2 = nf * std::f64::consts::LN_2;
    let rc_lo = r.saturating_sub(e);
    let rc_hi = r.min(k);

    let mu_c_opt = (k as f64) / (rho * 0.5 * (w_lo + w_hi)).max(1e-36);
    let mut c_grid = vec![0.0];
    for i in -30..=30 {
        c_grid.push(mu_c_opt * 1.12_f64.powi(i));
    }
    let mut e_grid = vec![0.0];
    for i in 0..=40 {
        e_grid.push(0.25 * 1.18_f64.powi(i));
    }
    for &x in &e_grid {
        c_grid.push(x);
    }

    let c_vals: Vec<(f64, f64, f64)> = c_grid.into_iter().map(|m| { let (a, b) = eval_m_in_out_f(n, m); (m, a, b) }).collect();
    let e_vals: Vec<(f64, f64, f64)> = e_grid.into_iter().map(|m| { let (a, b) = eval_m_in_out_f(n, m); (m, a, b) }).collect();

    let mut best = f64::INFINITY;
    let mut best_mc = 0.0;
    let mut best_me = 0.0;
    let mut best_rc = 0usize;
    for &(mu_e, lmin_e, lmout_e) in &e_vals {
        for &(mu_c, lmin_c, lmout_c) in &c_vals {
            if mu_c < mu_e {
                continue;
            }
            let alpha_w = (mu_c - mu_e) * rho + mu_e;
            let beta_c = 0.5 * mu_e;
            let end_log = (alpha_w * w_lo - beta_c - nf * lw_lo)
                .max(alpha_w * w_hi - beta_c - nf * lw_hi);
            let mut worst_rc = -1e300_f64;
            let mut arg_rc = 0usize;
            for r_c in rc_lo..=rc_hi {
                let r_e = r - r_c;
                let pc = end_log + (r_c as f64) * lmin_c + ((k - r_c) as f64) * lmout_c;
                let bi = if r_e >= 1 {
                    pc + ((r_e - 1) as f64) * lmin_e + ((e - r_e) as f64) * lmout_e
                } else { -1e300 };
                let bo = if r_e + 1 <= e {
                    -n_log2 + pc + (r_e as f64) * lmin_e + ((e - 1 - r_e) as f64) * lmout_e
                } else { -1e300 };
                let vf = bi.max(bo);
                if vf > worst_rc {
                    worst_rc = vf;
                    arg_rc = r_c;
                }
            }
            if worst_rc < best {
                best = worst_rc;
                best_mc = mu_c;
                best_me = mu_e;
                best_rc = arg_rc;
            }
        }
    }
    (0.5 * (best + nf * ll_cur), best_mc, best_me, best_rc)
}

fn snap_clean_fj(cand_f: f64, f_prev_q: &BigRat, f_cap_q: &BigRat) -> BigRat {
    let p = ((-cand_f.max(1e-12).log10()).ceil() as i32 + 3).max(4).min(12) as u32;
    let den_f = 10i128.pow(p);
    let lo_c = BigRat::from_f64_floor(cand_f * 0.992, den_f);
    let hi_c = BigRat::from_f64_floor(cand_f, den_f).min(f_cap_q.clone());
    let lo_m = f_prev_q.clone().max(lo_c);
    if hi_c > lo_m && lo_m.is_nonneg() {
        let s = BigRat::simplest_in_interval(&lo_m, &hi_c);
        if &s > f_prev_q { s } else { hi_c }
    } else {
        hi_c
    }
}

/// Fast float-only stall B of a single cell under exact coupled Lagrange (with and without Vor2D/Hkz3).
#[allow(clippy::too_many_arguments)]
fn fast_float_stall_cell(
    mode: PoolMode,
    n: usize,
    r: usize,
    s_max: usize,
    d_cell: u64,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fcap_q: &[BigRat],
    b_prior_f: f64,
    b_round_f: f64,
    log_nq_f: f64,
    log_d_base: f64,
    pdd_losses: &[f64],
    subset_dmax: &[u64],
    s2_cache: &mut Stage2Cache,
) -> (f64, Vec<f64>) {
    let m = n - 1 - r;
    let use_vor = mode == PoolMode::Vor2D;
    let log_d = (d_cell as f64).ln();
    let log_h = h_val.log_abs_f64();
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let fcap_f: Vec<f64> = fcap_q.iter().map(|v| v.to_f64()).collect();
    let mut f_cur: Vec<f64> = (1..=m).map(|j| fcap_f[j - 1].min(stage0_fj_q(n, j).to_f64())).collect();
    let mut lp = eval_pooling_log_plast_mode(&f_cur, use_vor, true);
    let mut b_cur = 0.5 * (n as f64) * (log_d - log_h - lp);
    let mut ll_cur = log_d - lp;
    let mut b_pdd = b_cur.min(b_prior_f);
    for _ in 0..25 {
        let mut f_nxt = f_cur.clone();
        let mut moved = false;
        for j_idx in 0..m {
            let j = j_idx + 1;
            if f_cur[j_idx] >= fcap_f[j_idx] - 1e-12 { continue; }
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let eta_sq_f = eta_for_mode(mode, j).to_f64();
            let mut ok_f = |fv: f64| -> bool {
                for kk in (2..=k_max).rev() {
                    if !fast_s2_check_jk_float_n3(
                        n, j, kk, true, w_lo_f, w_hi_f, fv, eta_sq_f, b_pdd, b_round_f,
                        log_nq_f, log_d_base, pdd_losses, subset_dmax, r, ll_cur, 0.005, true, s2_cache,
                    ) {
                        return false;
                    }
                }
                true
            };
            if ok_f(fcap_f[j_idx]) {
                f_nxt[j_idx] = fcap_f[j_idx];
                moved = true;
            } else {
                let (mut lo, mut hi) = (f_cur[j_idx], fcap_f[j_idx]);
                for _ in 0..14 {
                    let mid = 0.5 * (lo + hi);
                    if ok_f(mid) { lo = mid; } else { hi = mid; }
                }
                if lo > f_cur[j_idx] * 1.0005 {
                    f_nxt[j_idx] = lo;
                    moved = true;
                }
            }
        }
        if !moved { break; }
        let prev_b = b_cur;
        f_cur = f_nxt;
        lp = eval_pooling_log_plast_mode(&f_cur, use_vor, true);
        b_cur = 0.5 * (n as f64) * (log_d - log_h - lp);
        ll_cur = ll_cur.min(log_d - lp);
        b_pdd = b_pdd.min(b_cur);
        if b_cur <= b_round_f - 0.1 { break; }
        if prev_b - b_cur < 0.002 { break; }
    }
    (b_cur, f_cur)
}

fn main() {
    let r = |a: i128, b: i128| BigRat::from_i128(a, b);
    let four = BigRat::from_int(4);

    // =========================================================================
    // PART 1: CHECK H_W SLACK & WHY coupled_best_b_f BEAT H_W ON k=21 & k=20!
    // =========================================================================
    println!("=== PART 1: H_W SLACK AUDIT (compute_best_hw_all_ranks vs true sharp H_W) ===");
    for &(k_val, r_rank, w_lo_n, w_hi_n) in &[
        (21usize, 6usize, 247i128, 251i128),
        (21, 6, 340, 345),
        (21, 6, 210, 255),
        (21, 6, 255, 310),
        (21, 6, 310, 380),
        (20, 6, 255, 310),
        (20, 6, 280, 285),
        (20, 5, 255, 310),
    ] {
        let cfg = KConfig::for_k(k_val).unwrap();
        let n = cfg.n;
        let calc = synthesize_calc_table_for_n(n);
        let w_lo = r(w_lo_n, 100);
        let w_hi = r(w_hi_n, 100);
        let hw = compute_best_hw_all_ranks(n, &[r_rank], &w_lo, &w_hi, &calc, None);
        let log_h_cur = hw[0].h_val.log_abs_f64();
        let (log_h_true, mu_opt, log_h_pos) = true_hw_log_f(n, r_rank, w_lo.to_f64(), w_hi.to_f64());
        let gain_nats = 0.5 * (n as f64) * (log_h_true - log_h_cur);
        println!(
            "  k={} n={} r={} W=[{:.2},{:.2}]: cur_H={:.1} (logH={:.5}) | true_H_log={:.5} (mu*={:.2}) | pos_mu_log={:.5} | H_W nat gap = {:.4} nats (cert={:?})",
            k_val, n, r_rank, w_lo.to_f64(), w_hi.to_f64(),
            hw[0].h_val.to_f64(), log_h_cur, log_h_true, mu_opt, log_h_pos, gain_nats,
            match &hw[0].cert {
                types::QuarticHWCertIgnition::Std(types::QuarticHWCert::DirectNeg { d_num, d_den, .. }) => format!("DirectNeg({}/{})", d_num, d_den),
                types::QuarticHWCertIgnition::Std(types::QuarticHWCert::DirectPos { c_num, c_den, .. }) => format!("DirectPos({}/{})", c_num, c_den),
                types::QuarticHWCertIgnition::Std(types::QuarticHWCert::SchurNeg { d_num, d_den, .. }) => format!("SchurNeg({}/{})", d_num, d_den),
                types::QuarticHWCertIgnition::Std(types::QuarticHWCert::SchurPos { c_num, c_den, .. }) => format!("SchurPos({}/{})", c_num, c_den),
                types::QuarticHWCertIgnition::TailCutDirectW2 { .. } => "TailCut2".into(),
            }
        );
    }

    // =========================================================================
    // PART 2: WHY DID coupled_best_b_f GIVE 870.104 ON k=21 [3.40, 3.45]?
    // =========================================================================
    println!("\n=== PART 2: COUPLED LAGRANGE mu* AUDIT ON k=21 W=[2.47,2.51] & [3.40,3.45] ===");
    {
        let n = 20usize;
        let r_rank = 6usize;
        for &(label, w_lo_f, w_hi_f, ll_cur, k_sz, rho) in &[
            ("W=[2.47,2.51] j=6 k=11", 2.47, 2.51, 97.70435, 11usize, 0.01011),
            ("W=[2.47,2.51] j=9 k=8",  2.47, 2.51, 97.70435, 8,  0.02888),
            ("W=[2.47,2.51] j=13 k=6", 2.47, 2.51, 97.70435, 6,  0.13424),
            ("W=[3.40,3.45] j=6 k=11", 3.40, 3.45, 97.93800, 11, 0.00986),
            ("W=[3.40,3.45] j=9 k=8",  3.40, 3.45, 97.93800, 8,  0.02937),
            ("W=[3.40,3.45] j=13 k=6", 3.40, 3.45, 97.93800, 6,  0.13775),
        ] {
            let (b_best, mc, me, rc) = coupled_detail(n, k_sz, r_rank, w_lo_f, w_hi_f, rho, ll_cur);
            println!(
                "  {}: B_cpl={:.4} at mu_c={:.3}, mu_e={:.3} (worst r_c={})",
                label, b_best, mc, me, rc
            );
        }
    }

    // =========================================================================
    // PART 3: FULL B-SWEEP FOR k=21 D_0 (B in [874..865]) & k=20 --d512 (B in [766..758])
    // =========================================================================
    println!("\n=== PART 3A: k=21 D_0 K21_V6 B_target=699.0 B-SWEEP (r=6, a=20, d=23105, s_max=0) ===");
    {
        let cfg = KConfig::for_k(21).unwrap();
        let n = cfg.n;
        let calc = synthesize_calc_table_for_n(n);
        let pdd_losses: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();
        let n_q = compute_nq_floor_exact(cfg.d_base, &r(699, 1));
        let log_nq_f = n_q.log_f64();
        let log_d_base = (cfg.d_base as f64).ln();
        let mut s2_cache = Stage2Cache::default();

        for &(w_label, w_lo_n, w_hi_n) in &[
            ("[2.10, 2.55] reg[9]",  210i128, 255i128),
            ("[2.47, 2.51]",         247,     251),
            ("[2.55, 3.10] reg[10]", 255,     310),
            ("[3.10, 3.80] reg[11]", 310,     380),
            ("[3.40, 3.45]",         340,     345),
        ] {
            let w_lo = r(w_lo_n, 100);
            let w_hi = r(w_hi_n, 100);
            let hw = compute_best_hw_all_ranks(n, &[6], &w_lo, &w_hi, &calc, None);
            let h_val = &hw[0].h_val;
            let m = n - 1 - 6;
            let fcap_q: Vec<BigRat> = (1..=m)
                .map(|j| {
                    let r_den = if j <= 3 { 100_000 } else { 10_000 };
                    let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                    four.mul(&rr.sq())
                })
                .collect();
            println!("  W = {} (H_W={:.1}):", w_label, h_val.to_f64());
            for &b_prior_10 in &[8760, 8740, 8720, 8710, 8700, 8690, 8680, 8670, 8660, 8650] {
                let bp = (b_prior_10 as f64) / 10.0;
                let br = bp - 0.25;
                let (bv, _) = fast_float_stall_cell(
                    PoolMode::Vor2D, n, 6, 0, 23105, h_val, &w_lo, &w_hi, &fcap_q,
                    bp, br, log_nq_f, log_d_base, &pdd_losses, &cfg.subset_dmax, &mut s2_cache,
                );
                let (bh, _) = fast_float_stall_cell(
                    PoolMode::Hkz3, n, 6, 0, 23105, h_val, &w_lo, &w_hi, &fcap_q,
                    bp, br, log_nq_f, log_d_base, &pdd_losses, &cfg.subset_dmax, &mut s2_cache,
                );
                let best_m = bv.min(bh);
                let status = if best_m <= br - 0.1 { "PASS" } else { "FAIL" };
                println!(
                    "    B={:.1}->{:.2} (scen={:.2}): Vor2D={:.3}, Hkz3={:.3} => {} (gap {:+.3})",
                    bp, br, br - 0.1, bv, bh, status, best_m - (br - 0.1)
                );
            }
        }
    }

    println!("\n=== PART 3B: k=20 --d512 K20_V6 B_target=611.5 B-SWEEP (reg[9..11], worst cells) ===");
    {
        let mut cfg = KConfig::for_k(20).unwrap();
        cfg.d_base = 7_449_361_920;
        cfg.facs[0] = (2, 9);
        let n = cfg.n;
        let calc = synthesize_calc_table_for_n(n);
        let pdd_losses: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();
        let n_q = compute_nq_floor_exact(cfg.d_base, &r(1223, 2));
        let log_nq_f = n_q.log_f64();
        let log_d_base = (cfg.d_base as f64).ln();
        let mut s2_cache = Stage2Cache::default();

        for &(w_label, w_lo_n, w_hi_n) in &[
            ("[2.10, 2.55] reg[9]",  210i128, 255i128),
            ("[2.55, 3.10] reg[10]", 255,     310),
            ("[3.10, 3.80] reg[11]", 310,     380),
        ] {
            let w_lo = r(w_lo_n, 100);
            let w_hi = r(w_hi_n, 100);
            let hw = compute_best_hw_all_ranks(n, &[5, 6], &w_lo, &w_hi, &calc, None);
            let h5 = &hw.iter().find(|e| e.r == 5).unwrap().h_val;
            let h6 = &hw.iter().find(|e| e.r == 6).unwrap().h_val;
            let m6 = n - 1 - 6;
            let fcap6: Vec<BigRat> = (1..=m6)
                .map(|j| {
                    let r_den = if j <= 3 { 100_000 } else { 10_000 };
                    let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                    four.mul(&rr.sq())
                })
                .collect();
            let m5 = n - 1 - 5;
            let fcap5: Vec<BigRat> = (1..=m5)
                .map(|j| {
                    let r_den = if j <= 3 { 100_000 } else { 10_000 };
                    let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, (j - 1).min(11), 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                    four.mul(&rr.sq())
                })
                .collect();
            println!("  W = {} (H5={:.1}, H6={:.1}):", w_label, h5.to_f64(), h6.to_f64());
            for &b_prior in &[766, 765, 764, 763, 762, 761, 760, 758, 755] {
                let bp = b_prior as f64;
                let br = bp - 1.0;
                let (bv6, _) = fast_float_stall_cell(
                    PoolMode::Vor2D, n, 6, 0, 25150, h6, &w_lo, &w_hi, &fcap6,
                    bp, br, log_nq_f, log_d_base, &pdd_losses, &cfg.subset_dmax, &mut s2_cache,
                );
                let (bh6, _) = fast_float_stall_cell(
                    PoolMode::Hkz3, n, 6, 0, 25150, h6, &w_lo, &w_hi, &fcap6,
                    bp, br, log_nq_f, log_d_base, &pdd_losses, &cfg.subset_dmax, &mut s2_cache,
                );
                let (bv5, _) = fast_float_stall_cell(
                    PoolMode::Vor2D, n, 5, 11, 199, h5, &w_lo, &w_hi, &fcap5,
                    bp, br, log_nq_f, log_d_base, &pdd_losses, &cfg.subset_dmax, &mut s2_cache,
                );
                let (bh5, _) = fast_float_stall_cell(
                    PoolMode::Hkz3, n, 5, 11, 199, h5, &w_lo, &w_hi, &fcap5,
                    bp, br, log_nq_f, log_d_base, &pdd_losses, &cfg.subset_dmax, &mut s2_cache,
                );
                println!(
                    "    B={}->{} (scen={:.1}): r6(25150) Vor={:.2}/Hkz={:.2} | r5(199,s11) Vor={:.2}/Hkz={:.2}",
                    b_prior, b_prior - 1, br - 0.1, bv6, bh6, bv5, bh5
                );
            }
        }
    }
}
