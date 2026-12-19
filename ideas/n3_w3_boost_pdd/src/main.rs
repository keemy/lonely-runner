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
    build_stage_row_mode, compute_best_hw_all_ranks, eta_for_mode, eval_pooling_log_plast_mode,
    stage0_fj_q, synthesize_calc_table_for_n, synthesize_rpp_level_tang_bounded, HKZ3_SCALE,
    VOR2D_CERT16_N3,
};
use crate::qmath::{
    check_t3w_fj_closed, q_prod_cap_w_quartic_f, t3w_boost_branch_a_sharp_f,
    t3w_boost_branch_b_range_f, th2_quartic_w,
};
use crate::stage2::{
    fast_s2_check_jk_float_n3, pdd_loss_log, smallest_valid_gp, synthesize_lagrange_coupled_cert,
    synthesize_stage2_witness_n3, Stage2Cache,
};
use crate::types::PoolMode;
use std::collections::{BTreeSet, HashMap};
use std::path::Path;

fn compute_nq_floor_exact(d_base: u64, b_target: &BigRat) -> BigUint {
    // Exact mirror of solver::compute_nq_floor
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

fn snap_clean_fj(cand_f: f64, f_prev_q: &BigRat, f_cap_q: &BigRat) -> BigRat {
    let p = ((-cand_f.max(1e-12).log10()).ceil() as i32 + 3).max(4).min(12) as u32;
    let den_f = 10i128.pow(p);
    let lo_c = BigRat::from_f64_floor(cand_f * 0.992, den_f);
    let hi_c = BigRat::from_f64_floor(cand_f, den_f).min(f_cap_q.clone());
    let lo_m = f_prev_q.clone().max(lo_c);
    if hi_c > lo_m && lo_m.is_nonneg() {
        let s = BigRat::simplest_in_interval(&lo_m, &hi_c);
        if &s > f_prev_q {
            s
        } else {
            hi_c
        }
    } else {
        hi_c
    }
}

/// Exact mirror of `synthesize_cell_chain_n3_ign` single round.
#[allow(clippy::too_many_arguments)]
fn run_n3_ign_round(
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
    verbose: bool,
) -> (f64, Vec<BigRat>, BigUint, bool) {
    let m = n - 1 - r;
    let x_q = BigRat::from_int((4 * n * n) as i128)
        .mul(&BigRat::from_int(d_cell as i128))
        .div(h_val);
    let f0_q: Vec<BigRat> = (1..=m)
        .map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j)))
        .collect();
    let mut curr =
        build_stage_row_mode(mode, n, r, d_cell, &x_q, &f0_q, Some(b_scen), true).unwrap();
    if &curr.b_stage <= b_scen {
        return (
            curr.b_stage.to_f64(),
            curr.row.fs,
            curr.row.ps_nat[m - 1].clone(),
            true,
        );
    }
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let log_nq_f = n_q.log_f64();
    let log_d_base = (d_base as f64).ln();

    for step_idx in 0..20 {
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
                        n,
                        j,
                        k_sz,
                        true,
                        w_lo_f,
                        w_hi_f,
                        fv,
                        eta_sq_f,
                        b0_f,
                        b_low_f,
                        log_nq_f,
                        log_d_base,
                        pdd_losses,
                        subset_dmax,
                        r,
                        ll_cur_f,
                        0.01,
                        true,
                        cache,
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
                        mode,
                        n,
                        k_sz,
                        r,
                        m,
                        j,
                        d_cell,
                        &p_prev,
                        w_lo,
                        w_hi,
                        cand_q,
                        &b0,
                        b_round,
                        n_q,
                        facs,
                        None,
                        &[],
                        subset_dmax,
                        true,
                        true,
                        cache,
                    )
                    .is_none()
                    {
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
                let hi_t = if target_f > f_prev_f * 1.001 {
                    target_f
                } else {
                    f_cap_f
                };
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
            if verbose {
                println!("    step {}: no progress at B={:.4}", step_idx, curr.b_stage.to_f64());
            }
            break;
        }
        let prev_b = curr.b_stage.to_f64();
        curr =
            build_stage_row_mode(mode, n, r, d_cell, &x_q, &next_fs, Some(b_scen), true).unwrap();
        if verbose {
            println!(
                "    step {}: B {:.4} -> {:.4} (delta={:.4})",
                step_idx,
                prev_b,
                curr.b_stage.to_f64(),
                prev_b - curr.b_stage.to_f64()
            );
        }
        if &curr.b_stage <= b_scen {
            return (
                curr.b_stage.to_f64(),
                curr.row.fs,
                curr.row.ps_nat[m - 1].clone(),
                true,
            );
        }
        if prev_b - curr.b_stage.to_f64() < 0.005 {
            break;
        }
    }
    (
        curr.b_stage.to_f64(),
        curr.row.fs,
        curr.row.ps_nat[m - 1].clone(),
        false,
    )
}

#[allow(clippy::too_many_arguments)]
fn dump_cell_anatomy(
    label: &str,
    mode: PoolMode,
    n: usize,
    r: usize,
    a: usize,
    s_max: usize,
    d_cell: u64,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fcap_q: &[BigRat],
    stalled_fs: &[BigRat],
    p_prev: &BigUint,
    b_stall: f64,
    b_prior: &BigRat,
    b_round: &BigRat,
    n_q: &BigUint,
    d_base: u64,
    facs: &[(u64, u32)],
    pdd_losses: &[f64],
    subset_dmax: &[u64],
    s2_cache: &mut Stage2Cache,
) {
    let m = n - 1 - r;
    let x_q = BigRat::from_int((4 * n * n) as i128)
        .mul(&BigRat::from_int(d_cell as i128))
        .div(h_val);
    let top_st = build_stage_row_mode(mode, n, r, d_cell, &x_q, fcap_q, None, true).unwrap();
    let f0_q: Vec<BigRat> = (1..=m)
        .map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j)))
        .collect();
    let init_st = build_stage_row_mode(mode, n, r, d_cell, &x_q, &f0_q, None, true).unwrap();
    let b0 = b_prior.clone().min(BigRat::from_f64_ceil(b_stall, 100));
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let ll_cur_f =
        (d_cell as f64).ln() - (p_prev.log_f64() - (m as f64) * (HKZ3_SCALE as f64).ln());
    let log_nq_f = n_q.log_f64();
    let log_d_base = (d_base as f64).ln();

    println!("\n--- ANATOMY: {} (mode={:?}, r={}, a={}, d={}, s_max={}, m={}) ---",
        label, mode, r, a, d_cell, s_max, m);
    println!(
        "  W=[{:.4}, {:.4}], H_W={:.6} (logH={:.4}), init_B={:.4}, stall_B={:.4}, top_RPP_B={:.4} (RPP headroom={:.2} nats)",
        w_lo_f, w_hi_f, h_val.to_f64(), h_val.log_abs_f64(),
        init_st.b_stage.to_f64(), b_stall, top_st.b_stage.to_f64(),
        b_round.to_f64() - top_st.b_stage.to_f64()
    );
    println!(
        "  b_prior={:.3}, b_round={:.3}, ll_cur={:.5}, log_nq={:.4}, log_D={:.4}, log_nq+log_D={:.4}",
        b_prior.to_f64(), b_round.to_f64(), ll_cur_f, log_nq_f, log_d_base, log_nq_f + log_d_base
    );

    // Check Vor2D pooling DP blocks on stalled_fs
    let fs_f: Vec<f64> = stalled_fs.iter().map(|v| v.to_f64()).collect();
    let lp_vor = eval_pooling_log_plast_mode(&fs_f, true, true);
    let lp_hkz = eval_pooling_log_plast_mode(&fs_f, false, true);
    println!(
        "  stalled pooling: lp_vor2d_n3={:.6} (B_vor={:.4}), lp_hkz3={:.6} (B_hkz={:.4})",
        lp_vor,
        0.5 * (n as f64) * ((d_cell as f64).ln() - h_val.log_abs_f64() - lp_vor),
        lp_hkz,
        0.5 * (n as f64) * ((d_cell as f64).ln() - h_val.log_abs_f64() - lp_hkz),
    );

    println!(
        "  {:>2} {:>10} {:>10} {:>6} | {:>3} {:>5} {:>13} {:>9} {:>7} | {:>8} {:>8} {:>5} {:>5} | {:>7}",
        "j", "F_stall", "F_cap", "sat%", "k*", "src", "d_eff", "rho", "x_max", "B_uncpl", "B_cpl", "brA", "brB", "pdd_ls"
    );

    for j_idx in 0..m {
        let j = j_idx + 1;
        let fj = &stalled_fs[j_idx];
        let fcap = &fcap_q[j_idx];
        let fj_f = fj.to_f64();
        let fcap_f = fcap.to_f64();
        let sat = 100.0 * fj_f / fcap_f;
        let k_max = if s_max < j { n - j - 1 } else { n - j };
        let eta_sq = eta_for_mode(mode, j);
        let eta_sq_f = eta_sq.to_f64();

        if fj >= fcap {
            println!(
                "  {:>2} {:>10.6} {:>10.6} {:>5.1}% | SATURATED (hits R++ cap!)",
                j, fj_f, fcap_f, sat
            );
            continue;
        }

        // Probe fj * 1.02 to see WHICH k blocks advancing j!
        let fj_probe_f = (fj_f * 1.02).min(fcap_f);
        let fj_probe_q = BigRat::from_f64_ceil(fj_probe_f, 1_000_000).min(fcap.clone());
        let qpc = q_prod_cap_w_quartic_f(256, w_hi_f, j);
        let th2 = qpc * (fj_probe_f / (j as f64)).powi(j as i32) / eta_sq_f;

        let mut blockers = Vec::new();
        for kk in 2..=k_max {
            if check_t3w_fj_closed(n as i32, kk as i32, &fj_probe_q) {
                continue;
            }
            let w_ok = synthesize_stage2_witness_n3(
                mode, n, kk, r, m, j, d_cell, p_prev, w_lo, w_hi, &fj_probe_q, &b0,
                b_round, n_q, facs, None, &[], subset_dmax, true, true, s2_cache,
            );
            if w_ok.is_none() {
                let e = n - kk;
                let has_d = e < subset_dmax.len();
                let gp = smallest_valid_gp(kk, n_q, facs, &b0);
                let (src, d_eff) = if has_d && (subset_dmax[e] as u128) <= gp.saturating_sub(1) {
                    ("dmax", subset_dmax[e] as u128)
                } else {
                    ("pdd", gp.saturating_sub(1))
                };
                let rho = ((d_eff as f64) * (d_eff as f64)) * th2;
                let x_max = rho * w_hi_f;
                let b_uncpl = if rho < 0.999 {
                    let lg = s2_cache.stage2_lagrange_log_f(n, kk, r, w_lo_f, w_hi_f, rho);
                    0.5 * (lg + (n as f64) * ll_cur_f)
                } else {
                    f64::INFINITY
                };
                let br_a = x_max < 0.5
                    || t3w_boost_branch_a_sharp_f(
                        n as i32, kk as i32, true, w_hi_f, x_max, fj_probe_f, &[0.2, 0.5, 1.0, 2.0],
                    );
                let br_b = t3w_boost_branch_b_range_f(
                    n as i32, kk as i32, true, w_hi_f, 0.0, x_max, fj_probe_f, &[0.05, 0.2, 1.0, 2.0],
                );
                // Compute exact coupled Lagrange bound (float optimum) for k0 notin C
                let b_cpl = if rho < 0.999 {
                    coupled_best_b_f(n, kk, r, w_lo_f, w_hi_f, rho, false, ll_cur_f)
                } else {
                    f64::INFINITY
                };
                blockers.push((kk, src, d_eff, rho, x_max, b_uncpl, b_cpl, br_a, br_b, pdd_losses[kk]));
            }
        }
        if blockers.is_empty() {
            println!(
                "  {:>2} {:>10.6} {:>10.6} {:>5.1}% | (no blocker at +2%?!)",
                j, fj_f, fcap_f, sat
            );
        } else {
            for (idx, (kk, src, d_eff, rho, x_max, b_u, b_c, ba, bb, pl)) in blockers.iter().enumerate() {
                if idx == 0 {
                    println!(
                        "  {:>2} {:>10.6} {:>10.6} {:>5.1}% | {:>3} {:>5} {:>13} {:>9.5} {:>7.4} | {:>8.3} {:>8.3} {:>5} {:>5} | {:>7.3}",
                        j, fj_f, fcap_f, sat, kk, src, d_eff, rho, x_max, b_u, b_c, ba, bb, pl
                    );
                } else {
                    println!(
                        "  {:>2} {:>10} {:>10} {:>6} | {:>3} {:>5} {:>13} {:>9.5} {:>7.4} | {:>8.3} {:>8.3} {:>5} {:>5} | {:>7.3}",
                        "", "", "", "", kk, src, d_eff, rho, x_max, b_u, b_c, ba, bb, pl
                    );
                }
            }
        }
    }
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

fn coupled_best_b_f(
    n: usize,
    k: usize,
    r: usize,
    w_lo: f64,
    w_hi: f64,
    rho: f64,
    mem_c: bool,
    ll_cur: f64,
) -> f64 {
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

    let c_vals: Vec<(f64, f64, f64)> = c_grid.into_iter().map(|m| { let (a, b) = eval_m_in_out_f(n, m); (m, a, b) }).collect();
    let e_vals: Vec<(f64, f64, f64)> = e_grid.into_iter().map(|m| { let (a, b) = eval_m_in_out_f(n, m); (m, a, b) }).collect();

    let mut best = f64::INFINITY;
    for &(mu_e, lmin_e, lmout_e) in &e_vals {
        for &(mu_c, lmin_c, lmout_c) in &c_vals {
            if mu_c < mu_e {
                continue;
            }
            let alpha_w = (mu_c - mu_e) * rho + mu_e;
            let beta_c = if mem_c { 0.5 * mu_c } else { 0.5 * mu_e };
            let end_log = (alpha_w * w_lo - beta_c - nf * lw_lo)
                .max(alpha_w * w_hi - beta_c - nf * lw_hi);
            let mut worst_rc = -1e300_f64;
            for r_c in rc_lo..=rc_hi {
                let r_e = r - r_c;
                let vf = if !mem_c {
                    let pc = end_log + (r_c as f64) * lmin_c + ((k - r_c) as f64) * lmout_c;
                    let bi = if r_e >= 1 {
                        pc + ((r_e - 1) as f64) * lmin_e + ((e - r_e) as f64) * lmout_e
                    } else { -1e300 };
                    let bo = if r_e + 1 <= e {
                        -n_log2 + pc + (r_e as f64) * lmin_e + ((e - 1 - r_e) as f64) * lmout_e
                    } else { -1e300 };
                    bi.max(bo)
                } else {
                    let pe = end_log + (r_e as f64) * lmin_e + ((e - r_e) as f64) * lmout_e;
                    let bi = if r_c >= 1 {
                        pe + ((r_c - 1) as f64) * lmin_c + ((k - r_c) as f64) * lmout_c
                    } else { -1e300 };
                    let bo = if r_c + 1 <= k {
                        -n_log2 + pe + (r_c as f64) * lmin_c + ((k - 1 - r_c) as f64) * lmout_c
                    } else { -1e300 };
                    bi.max(bo)
                };
                if vf > worst_rc {
                    worst_rc = vf;
                }
            }
            if worst_rc < best {
                best = worst_rc;
            }
        }
    }
    0.5 * (best + nf * ll_cur)
}

fn scan_case(
    title: &str,
    k_val: usize,
    preset_name: &str,
    d512: bool,
    b_target: BigRat,
    b_prior: BigRat,
    b_round: BigRat,
    w_lo: BigRat,
    w_hi: BigRat,
) {
    println!("\n================================================================================");
    println!("{}", title);
    println!("================================================================================");
    let mut cfg = KConfig::for_k(k_val).unwrap();
    if d512 {
        cfg.d_base = 7_449_361_920;
        cfg.facs[0] = (2, 9);
    }
    let preset = CapPreset::from_name(preset_name).unwrap();
    let (_, active_cells) =
        build_n2_caps(Path::new("LonelyRunner/Sieve"), cfg.n, cfg.r_hi, &preset.overrides).unwrap();
    let dedup = pareto_dedup_cells(cfg.n, &active_cells);
    let calc_table = synthesize_calc_table_for_n(cfg.n);
    let n = cfg.n;
    let mut rank_set: BTreeSet<usize> = active_cells.iter().map(|&(r, _, _)| r).collect();
    rank_set.insert(cfg.r_hi);
    let ranks: Vec<usize> = rank_set.into_iter().collect();
    let hw_table = compute_best_hw_all_ranks(n, &ranks, &w_lo, &w_hi, &calc_table, None);
    let hw_by_r: HashMap<usize, BigRat> =
        hw_table.iter().map(|e| (e.r, e.h_val.clone())).collect();
    let pdd_losses: Vec<f64> = (0..=n)
        .map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 })
        .collect();
    let n_q = compute_nq_floor_exact(cfg.d_base, &b_target);
    let b_scen = b_round.sub(&BigRat::from_i128(1, 10));
    let four = BigRat::from_int(4);

    println!(
        "k={}, n={}, D_base={}, B_target={:.3}, B_prior={:.3} -> B_round={:.3} (B_scen={:.3}), W=[{:.4}, {:.4}]",
        k_val, n, cfg.d_base, b_target.to_f64(), b_prior.to_f64(), b_round.to_f64(), b_scen.to_f64(),
        w_lo.to_f64(), w_hi.to_f64()
    );
    println!("Pareto cells: {} (plus overflow r={})", dedup.len(), cfg.r_hi);

    // Precompute ign R++ radii
    let mut ign_rpp_cache: HashMap<(usize, usize), BigRat> = HashMap::new();
    let mut get_r = |j: usize, s_max: usize| -> BigRat {
        let s_cap = (j - 1).min(s_max);
        let key = (j, s_cap);
        if let Some(v) = ign_rpp_cache.get(&key) {
            return v.clone();
        }
        let r_den = if j <= 3 { 100_000 } else { 10_000 };
        let (rr, _) = synthesize_rpp_level_tang_bounded(
            n, j, s_cap, 0, &w_lo, &w_hi, &BigRat::zero(), r_den,
        );
        ign_rpp_cache.insert(key, rr.clone());
        rr
    };

    let mut s2_cache = Stage2Cache::default();
    let mut all_cells: Vec<(usize, usize, u64, usize)> = dedup
        .iter()
        .map(|&(r, s_max, d)| (r, n - s_max, d, s_max))
        .collect();
    all_cells.push((cfg.r_hi, n, max_odd_le(n).pow(cfg.r_hi as u32), n - 1 - cfg.r_hi));

    let mut failed = Vec::new();
    let mut passed = 0usize;
    let mut worst_pass_b = -1e9_f64;

    for &(r, a, d_cell, s_max) in &all_cells {
        let m = n - 1 - r;
        let h_val = &hw_by_r[&r];
        let fcap_q: Vec<BigRat> = (1..=m)
            .map(|j| four.mul(&get_r(j, s_max).sq()))
            .collect();
        let (b_end, fs_end, p_end, ok) = run_n3_ign_round(
            PoolMode::Vor2D,
            n,
            r,
            s_max,
            d_cell,
            h_val,
            &w_lo,
            &w_hi,
            &fcap_q,
            &b_prior,
            &b_scen,
            &b_round,
            &n_q,
            cfg.d_base,
            &cfg.facs,
            &pdd_losses,
            &cfg.subset_dmax,
            &mut s2_cache,
            false,
        );
        if ok {
            passed += 1;
            if b_end > worst_pass_b {
                worst_pass_b = b_end;
            }
        } else {
            // Also check Hkz3
            let (b_hkz, _, _, ok_hkz) = run_n3_ign_round(
                PoolMode::Hkz3,
                n,
                r,
                s_max,
                d_cell,
                h_val,
                &w_lo,
                &w_hi,
                &fcap_q,
                &b_prior,
                &b_scen,
                &b_round,
                &n_q,
                cfg.d_base,
                &cfg.facs,
                &pdd_losses,
                &cfg.subset_dmax,
                &mut s2_cache,
                false,
            );
            if ok_hkz {
                passed += 1;
                println!(
                    "  [PASS via Hkz3] r={} a={} d={} s_max={}: Vor2D={:.3}, Hkz3={:.3}",
                    r, a, d_cell, s_max, b_end, b_hkz
                );
            } else {
                failed.push((r, a, d_cell, s_max, b_end, b_hkz, fcap_q, fs_end, p_end));
            }
        }
    }

    println!(
        "SUMMARY: {}/{} cells PASS (worst passing B={:.3}), {} FAIL:",
        passed,
        all_cells.len(),
        worst_pass_b,
        failed.len()
    );
    failed.sort_by(|a, b| b.4.total_cmp(&a.4));
    for (r, a, d_cell, s_max, b_vor, b_hkz, _, _, _) in &failed {
        println!(
            "  FAIL: r={} a={} d={} s_max={} | Vor2D_B={:.4} (gap {:+.4}), Hkz3_B={:.4}",
            r, a, d_cell, s_max, b_vor, b_vor - b_scen.to_f64(), b_hkz
        );
    }

    for (r, a, d_cell, s_max, b_vor, _, fcap_q, fs_end, p_end) in failed.iter().take(3) {
        let h_val = &hw_by_r[r];
        dump_cell_anatomy(
            title,
            PoolMode::Vor2D,
            n,
            *r,
            *a,
            *s_max,
            *d_cell,
            h_val,
            &w_lo,
            &w_hi,
            fcap_q,
            fs_end,
            p_end,
            *b_vor,
            &b_prior,
            &b_round,
            &n_q,
            cfg.d_base,
            &cfg.facs,
            &pdd_losses,
            &cfg.subset_dmax,
            &mut s2_cache,
        );
    }
}

fn main() {
    let r = |a: i128, b: i128| BigRat::from_i128(a, b);

    // Case 1a: k=21 (D_0, K21_V6) at B_target=699.0, B=871 -> 870.75 on [2.47, 2.51]
    scan_case(
        "CASE 1a: k=21 D_0 K21_V6 B_target=699.0 | 871 -> 870.75 | W=[2.47, 2.51]",
        21,
        "K21_V6",
        false,
        r(699, 1),
        r(871, 1),
        r(3483, 4),
        r(247, 100),
        r(251, 100),
    );

    // Case 1b: k=21 (D_0, K21_V6) at B_target=699.0, B=871 -> 870.75 on [3.40, 3.45]
    scan_case(
        "CASE 1b: k=21 D_0 K21_V6 B_target=699.0 | 871 -> 870.75 | W=[3.40, 3.45]",
        21,
        "K21_V6",
        false,
        r(699, 1),
        r(871, 1),
        r(3483, 4),
        r(340, 100),
        r(345, 100),
    );

    // Case 2a: k=20 (--d512, K20_V6) at B_target=611.5, B=763 -> 762 on reg[10]=[2.55, 3.10]
    scan_case(
        "CASE 2a: k=20 --d512 K20_V6 B_target=611.5 | 763 -> 762 | W=[2.55, 3.10]",
        20,
        "K20_V6",
        true,
        r(1223, 2),
        r(763, 1),
        r(762, 1),
        r(255, 100),
        r(310, 100),
    );

    // Case 2b: k=20 (--d512, K20_V6) narrow W=[2.80, 2.85] at B_target=611.5, B=763 -> 762
    scan_case(
        "CASE 2b: k=20 --d512 K20_V6 B_target=611.5 | 763 -> 762 | W=[2.80, 2.85]",
        20,
        "K20_V6",
        true,
        r(1223, 2),
        r(763, 1),
        r(762, 1),
        r(280, 100),
        r(285, 100),
    );
}
