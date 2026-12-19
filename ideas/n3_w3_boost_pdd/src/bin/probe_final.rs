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
    build_stage_row_mode, compute_best_hw_all_ranks, eta_for_mode, eval_pooling_log_plast_mode,
    stage0_fj_q, synthesize_calc_table_for_n, synthesize_rpp_level_tang_bounded, HKZ3_CERT_DEN16,
    HKZ3_CERT_NUM16, HKZ3_SCALE, VOR2D_CERT16_N3,
};
use crate::qmath::q_prod_cap_w_quartic_f;
use crate::stage2::{
    fast_s2_check_jk_float_n3, pdd_exp_nat, pdd_loss_log, smallest_valid_gp,
    synthesize_stage2_witness_n3, Stage2Cache,
};
use crate::types::PoolMode;
use std::collections::HashMap;
use std::path::Path;

fn r(n: i128, d: i128) -> BigRat {
    BigRat::from_i128(n, d)
}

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

/// BaseLcm local exponent e_0(p, n) = max { e : p^e <= n + 1 }.
fn base_lcm_exp(n: usize, p: u64) -> u32 {
    let mut e = 0u32;
    let mut pw = 1u64;
    while pw.saturating_mul(p) <= (n as u64) + 1 {
        pw *= p;
        e += 1;
    }
    e
}

/// Sharp BaseLcm-PDD loss using BaseDiv.exists_dvd_of_not_hasLR:
/// For each (p, vp) in facs, guaranteed exponent beyond (k-1)*v_p(d) is
/// max(pdd_exp_nat(vp, k), min(vp, base_lcm_exp(n, p))).
fn pdd_loss_log_baselcm(n: usize, facs: &[(u64, u32)], k: usize) -> f64 {
    let mut loss = 0.0_f64;
    for &(p, vp) in facs {
        let e0 = base_lcm_exp(n, p).min(vp);
        let kept = pdd_exp_nat(vp, k).max(e0);
        loss += ((vp - kept) as f64) * (p as f64).ln();
    }
    loss
}

/// Standard n2synth float stall simulator using the EXACT production `fast_s2_check_jk_float_n3`.
#[allow(clippy::too_many_arguments)]
fn sim_prod_float(
    mode: PoolMode,
    n: usize,
    r_rank: usize,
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
    let m = n - 1 - r_rank;
    let use_vor = mode == PoolMode::Vor2D;
    let log_d = (d_cell as f64).ln();
    let log_h = h_val.log_abs_f64();
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let fcap_f: Vec<f64> = fcap_q.iter().map(|v| v.to_f64()).collect();
    let mut f_cur: Vec<f64> = (1..=m)
        .map(|j| fcap_f[j - 1].min(stage0_fj_q(n, j).to_f64()))
        .collect();
    let mut lp = eval_pooling_log_plast_mode(&f_cur, use_vor, true);
    let mut b_cur = 0.5 * (n as f64) * (log_d - log_h - lp);
    let mut ll_cur = log_d - lp;
    let mut b_pdd = b_cur.min(b_prior_f);

    for _iter in 0..35 {
        let mut f_nxt = f_cur.clone();
        let mut moved = false;
        for j_idx in 0..m {
            let j = j_idx + 1;
            if f_cur[j_idx] >= fcap_f[j_idx] - 1e-12 {
                continue;
            }
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let eta_sq_f = eta_for_mode(mode, j).to_f64();
            let ok_all = |fv: f64, cache: &mut Stage2Cache| -> bool {
                for kk in 2..=k_max {
                    if !fast_s2_check_jk_float_n3(
                        n,
                        j,
                        kk,
                        true,
                        w_lo_f,
                        w_hi_f,
                        fv,
                        eta_sq_f,
                        b_pdd,
                        b_round_f,
                        log_nq_f,
                        log_d_base,
                        pdd_losses,
                        subset_dmax,
                        r_rank,
                        ll_cur,
                        0.008,
                        true,
                        cache,
                    ) {
                        return false;
                    }
                }
                true
            };
            if ok_all(fcap_f[j_idx], s2_cache) {
                f_nxt[j_idx] = fcap_f[j_idx];
                moved = true;
            } else {
                let mut lo = f_cur[j_idx];
                let mut hi = fcap_f[j_idx];
                for _ in 0..14 {
                    let mid = 0.5 * (lo + hi);
                    if ok_all(mid, s2_cache) {
                        lo = mid;
                    } else {
                        hi = mid;
                    }
                }
                if lo > f_cur[j_idx] * 1.0001 {
                    f_nxt[j_idx] = lo;
                    moved = true;
                }
            }
        }
        if !moved {
            break;
        }
        f_cur = f_nxt;
        lp = eval_pooling_log_plast_mode(&f_cur, use_vor, true);
        let b_new = 0.5 * (n as f64) * (log_d - log_h - lp);
        ll_cur = log_d - lp;
        b_pdd = b_new.min(b_prior_f);
        if b_new <= b_round_f - 0.1 {
            return (b_new, f_cur);
        }
        if b_cur - b_new < 1e-4 {
            b_cur = b_new;
            break;
        }
        b_cur = b_new;
    }
    (b_cur, f_cur)
}

/// Exact BigRat end-to-end verification using the ACTUAL production `build_stage_row_mode`
/// + `synthesize_stage2_witness_n3` (passing `n_q_eff` and `facs_eff`!).
#[allow(clippy::too_many_arguments)]
fn verify_exact_bigrat_cell(
    mode: PoolMode,
    n: usize,
    r_rank: usize,
    s_max: usize,
    d_cell: u64,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fcap_q: &[BigRat],
    b_prior_q: &BigRat,
    b_round_q: &BigRat,
    n_q_eff: &BigUint,
    d_base_eff: u64,
    facs_eff: &[(u64, u32)],
    subset_dmax: &[u64],
) -> Result<(f64, usize), String> {
    let m = n - 1 - r_rank;
    let b_scen_q = b_round_q.sub(&r(1, 10));
    let mut f_cur_q: Vec<BigRat> = (1..=m)
        .map(|j| {
            let s0 = stage0_fj_q(n, j);
            if s0.le(&fcap_q[j - 1]) {
                s0
            } else {
                fcap_q[j - 1].clone()
            }
        })
        .collect();
    let mut row = build_stage_row_mode(mode, n, r_rank, d_cell, h_val, &f_cur_q, Some(&b_scen_q), true)
        .ok_or_else(|| "init build_stage_row_mode failed".to_string())?;
    let mut s2_cache = Stage2Cache::default();
    let log_nq_f = n_q_eff.log_f64();
    let log_d_base = (d_base_eff as f64).ln();
    let pdd_losses: Vec<f64> = (0..=n)
        .map(|kk| if kk >= 2 { pdd_loss_log(facs_eff, kk) } else { 0.0 })
        .collect();

    for step in 0..35 {
        if row.b_stage.le(&b_scen_q) {
            return Ok((row.b_stage.to_f64(), step));
        }
        let b0_q = if row.b_stage.le(b_prior_q) {
            row.b_stage.clone()
        } else {
            b_prior_q.clone()
        };
        let b0_f = b0_q.to_f64();
        let b_round_f = b_round_q.to_f64();
        let p_prev = row.row.ps_nat.last().unwrap().clone();
        let ll_cur = (d_cell as f64).ln()
            - (p_prev.log_f64() - (m as f64) * (HKZ3_SCALE as f64).ln());
        let w_lo_f = w_lo.to_f64();
        let w_hi_f = w_hi.to_f64();

        let mut f_nxt_q = f_cur_q.clone();
        let mut any_adv = false;
        for j_idx in 0..m {
            let j = j_idx + 1;
            if f_cur_q[j_idx].ge(&fcap_q[j_idx]) {
                continue;
            }
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let eta_sq_f = eta_for_mode(mode, j).to_f64();

            let ok_float = |fv: f64, cache: &mut Stage2Cache| -> bool {
                for kk in 2..=k_max {
                    if !fast_s2_check_jk_float_n3(
                        n, j, kk, true, w_lo_f, w_hi_f, fv, eta_sq_f, b0_f, b_round_f,
                        log_nq_f, log_d_base, &pdd_losses, subset_dmax, r_rank, ll_cur, 0.008, true, cache,
                    ) {
                        return false;
                    }
                }
                true
            };
            let target_f = if ok_float(fcap_q[j_idx].to_f64(), &mut s2_cache) {
                fcap_q[j_idx].to_f64()
            } else {
                let mut lo = f_cur_q[j_idx].to_f64();
                let mut hi = fcap_q[j_idx].to_f64();
                for _ in 0..14 {
                    let mid = 0.5 * (lo + hi);
                    if ok_float(mid, &mut s2_cache) {
                        lo = mid;
                    } else {
                        hi = mid;
                    }
                }
                lo
            };
            if target_f <= f_cur_q[j_idx].to_f64() * 1.0005 {
                continue;
            }
            let mut try_frac = 1.0_f64;
            let mut accepted = None;
            for _attempt in 0..6 {
                let cand_f = if try_frac >= 0.9999 && target_f >= fcap_q[j_idx].to_f64() * 0.999999 {
                    fcap_q[j_idx].to_f64()
                } else {
                    f_cur_q[j_idx].to_f64() + try_frac * (target_f - f_cur_q[j_idx].to_f64())
                };
                let cand_q = if cand_f >= fcap_q[j_idx].to_f64() * 0.999999 {
                    fcap_q[j_idx].clone()
                } else {
                    let num = (cand_f * 100_000.0).floor() as i128;
                    let q = BigRat::from_i128(num, 100_000);
                    if q.gt(&fcap_q[j_idx]) { fcap_q[j_idx].clone() } else { q }
                };
                if !cand_q.gt(&f_cur_q[j_idx]) {
                    break;
                }
                let mut all_ok = true;
                for kk in 2..=k_max {
                    let w = synthesize_stage2_witness_n3(
                        mode,
                        n,
                        kk,
                        r_rank,
                        m,
                        j,
                        d_cell,
                        &p_prev,
                        w_lo,
                        w_hi,
                        &cand_q,
                        &b0_q,
                        b_round_q,
                        n_q_eff,
                        facs_eff,
                        None,
                        &[],
                        subset_dmax,
                        true,
                        true,
                        &mut s2_cache,
                    );
                    if w.is_none() {
                        all_ok = false;
                        break;
                    }
                }
                if all_ok {
                    accepted = Some(cand_q);
                    break;
                }
                try_frac *= 0.85;
            }
            if let Some(cq) = accepted {
                f_nxt_q[j_idx] = cq;
                any_adv = true;
            }
        }
        if !any_adv {
            return Err(format!("stalled at B={:.4} after {} steps", row.b_stage.to_f64(), step));
        }
        f_cur_q = f_nxt_q;
        row = build_stage_row_mode(mode, n, r_rank, d_cell, h_val, &f_cur_q, Some(&b_scen_q), true)
            .ok_or_else(|| "step build_stage_row_mode failed".to_string())?;
    }
    Err(format!("max steps, B={:.4}", row.b_stage.to_f64()))
}

// =========================================================================
// PART 2 HELPER: Coupled Q-bucket Stage-2 Lagrange (exploiting Disjoint J_cb C!)
// =========================================================================

fn eval_min_mout_qgamma(n: usize, mu: f64, gamma: f64) -> (f64, f64) {
    let nf = n as f64;
    let mut lmi = -1e300_f64;
    let mut lmo = -1e300_f64;
    for i in 1..=500 {
        let t = (i as f64) / 500.0;
        let w = t.powi(8) / (1.0 + t);
        let l1t = (1.0 + t).ln();
        let base = 8.0 * t.ln() - mu * w;
        let v1 = base + gamma * l1t;
        let v2 = base - (nf - gamma) * l1t;
        if v1 > lmi { lmi = v1; }
        if v2 > lmo { lmo = v2; }
    }
    (lmi, lmo)
}

fn eval_coupled_qbucket_b(
    n: usize,
    k: usize,
    r: usize,
    j: usize,
    w_lo: f64,
    w_hi: f64,
    rho_hi: f64,
    q_lo: f64,
    ll_cur: f64,
) -> f64 {
    let e = n - k;
    if j > e {
        return f64::INFINITY;
    }
    let rem = e - j;
    let nf = n as f64;
    let ln2 = std::f64::consts::LN_2;
    let n_ln2 = nf * ln2;
    let lw_lo = w_lo.ln();
    let lw_hi = w_hi.ln();
    let lq_lo = q_lo.max(1e-300).ln();

    let mu_c_opt = (k as f64) / (rho_hi * 0.5 * (w_lo + w_hi)).max(1e-30);
    let mut c_grid = vec![0.0];
    for i in -10..=10 {
        c_grid.push(mu_c_opt * 1.28_f64.powi(i));
    }
    let mut e_grid = vec![0.0];
    for i in 0..=14 {
        e_grid.push(0.25 * 1.40_f64.powi(i));
    }
    for &x in &e_grid {
        c_grid.push(x);
    }
    let gamma_grid: Vec<f64> = if q_lo <= 1.0 + 1e-12 {
        vec![0.0]
    } else {
        vec![0.0, 0.5, 1.0, 2.0, 4.0, 8.0, 12.0, 18.0, 25.0, 35.0, 50.0]
    };

    let c_vals: Vec<(f64, f64, f64)> = c_grid
        .iter()
        .map(|&m| {
            let (a, b) = eval_min_mout_qgamma(n, m, 0.0);
            (m, a, b)
        })
        .collect();
    let mut ej_vals: Vec<(f64, f64, f64, f64, f64, f64)> = Vec::new();
    for &me in &e_grid {
        let (li_rem, lo_rem) = eval_min_mout_qgamma(n, me, 0.0);
        for &gam in &gamma_grid {
            let (li_j, lo_j) = if gam == 0.0 {
                (li_rem, lo_rem)
            } else {
                eval_min_mout_qgamma(n, me, gam)
            };
            ej_vals.push((me, gam, li_rem, lo_rem, li_j, lo_j));
        }
    }

    let mut best_b = f64::INFINITY;
    for &(me, gam, li_rem, lo_rem, li_j, lo_j) in &ej_vals {
        for &(mc, li_c, lo_c) in &c_vals {
            if mc < me {
                continue;
            }
            let dmu = mc - me;
            let coeff = me + dmu * rho_hi;
            let end_w = (coeff * w_lo - nf * lw_lo).max(coeff * w_hi - nf * lw_hi) - 0.5 * me;
            let base_q = -gam * lq_lo;

            let mut worst_log_pi = -1e300_f64;
            for k0_in_j in [false, true] {
                if k0_in_j && j == 0 { continue; }
                if !k0_in_j && rem == 0 { continue; }
                let j_free = if k0_in_j { j - 1 } else { j };
                let rem_free = if k0_in_j { rem } else { rem - 1 };
                let k0_q_bonus = if k0_in_j { gam * ln2 } else { 0.0 };

                for k0_in_r in [false, true] {
                    if k0_in_r && r == 0 { continue; }
                    let r_free = if k0_in_r { r - 1 } else { r };
                    let k0_r_pen = if k0_in_r { 0.0 } else { -n_ln2 };

                    let rc_lo = r_free.saturating_sub(j_free + rem_free);
                    let rc_hi = r_free.min(k);
                    for rc in rc_lo..=rc_hi {
                        let r_e = r_free - rc;
                        let rj_lo = r_e.saturating_sub(rem_free);
                        let rj_hi = r_e.min(j_free);
                        for rj in rj_lo..=rj_hi {
                            let rr = r_e - rj;
                            let val = end_w
                                + base_q
                                + k0_q_bonus
                                + k0_r_pen
                                + (rc as f64) * li_c
                                + ((k - rc) as f64) * lo_c
                                + (rj as f64) * li_j
                                + ((j_free - rj) as f64) * lo_j
                                + (rr as f64) * li_rem
                                + ((rem_free - rr) as f64) * lo_rem;
                            if val > worst_log_pi {
                                worst_log_pi = val;
                            }
                        }
                    }
                }
            }
            let b_val = 0.5 * (worst_log_pi + nf * ll_cur);
            if b_val < best_b {
                best_b = b_val;
            }
        }
    }
    best_b
}

fn eval_coupled_qbucket_8(
    n: usize,
    k: usize,
    r: usize,
    j: usize,
    w_lo: f64,
    w_hi: f64,
    q_max: f64,
    d_sq_prodt: f64,
    ll_cur: f64,
) -> f64 {
    let nb = 8usize;
    let lq_max = q_max.max(1.0).ln();
    let mut worst_b = -1e300_f64;
    for b in 0..nb {
        let q_lo = ((b as f64) / (nb as f64) * lq_max).exp();
        let q_hi = (((b + 1) as f64) / (nb as f64) * lq_max).exp();
        let rho_hi = d_sq_prodt * q_hi;
        let bv = if rho_hi >= 1.0 {
            f64::INFINITY
        } else {
            eval_coupled_qbucket_b(n, k, r, j, w_lo, w_hi, rho_hi, q_lo, ll_cur)
        };
        if bv > worst_b {
            worst_b = bv;
        }
    }
    worst_b
}

fn pooling_dp_with_trace(fs: &[f64], log_c: &[f64]) -> (f64, Vec<(usize, usize)>) {
    let m = fs.len();
    let mut dp = vec![-1e300_f64; m + 1];
    let mut prev = vec![0usize; m + 1];
    dp[0] = 0.0;
    for end in 1..=m {
        for start in 0..end {
            let l = end - start;
            if l >= log_c.len() {
                continue;
            }
            let prev_f = if start == 0 { 0.0 } else { fs[start - 1] };
            let delta = fs[end - 1] - prev_f;
            if delta <= 0.0 {
                continue;
            }
            let cand = dp[start] + (l as f64) * delta.ln() - log_c[l];
            if cand > dp[end] {
                dp[end] = cand;
                prev[end] = start;
            }
        }
    }
    let mut blocks = Vec::new();
    let mut cur = m;
    while cur > 0 {
        let s = prev[cur];
        blocks.push((s, cur));
        cur = s;
    }
    blocks.reverse();
    (dp[m], blocks)
}

fn main() {
    let four = BigRat::from_int(4);
    let sieve_dir = Path::new("LonelyRunner/Sieve");

    // =========================================================================
    // TEST 1A: k=21 D_0 (K21_V6) — BaseLcm-PDD (0.000 loss vs 3.178 stock)
    // =========================================================================
    println!("=========================================================================");
    println!("TEST 1A: k=21 D_0 (K21_V6) — BaseLcm-PDD (0.000 loss vs 3.178 stock)");
    println!("=========================================================================");
    {
        let cfg = KConfig::for_k(21).unwrap();
        let n = cfg.n;
        let calc = synthesize_calc_table_for_n(n);
        let preset = CapPreset::from_name("K21_V6").unwrap();
        let (_, active) = build_n2_caps(sieve_dir, n, cfg.r_hi, &preset.overrides).unwrap();
        let all_cells = pareto_dedup_cells(n, &active);
        println!("k=21 D_0: {} Pareto cells, D_0 = {}, ln(D_0) = {:.4}", all_cells.len(), cfg.d_base, (cfg.d_base as f64).ln());
        for kk in 2..=14 {
            let old_l = pdd_loss_log(&cfg.facs, kk);
            let new_l = pdd_loss_log_baselcm(n, &cfg.facs, kk);
            if kk <= 6 || kk == 10 || kk == 14 {
                println!("  k={:2}: stock pdd_loss={:.4} -> BaseLcm pdd_loss={:.4} (gain {:+.4} nats)", kk, old_l, new_l, old_l - new_l);
            }
        }

        let pdd_base: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log_baselcm(n, &cfg.facs, kk) } else { 0.0 }).collect();
        let mut s2_cache = Stage2Cache::default();

        for &(bt_num, bt_den) in &[(699i128, 1i128), (1395, 2), (1393, 2), (696, 1)] {
            let bt_q = r(bt_num, bt_den);
            let n_q = compute_nq_floor_exact(cfg.d_base, &bt_q);
            let log_nq_f = n_q.log_f64();
            let log_d_base = (cfg.d_base as f64).ln();
            println!("\n  --- k=21 D_0 B_target = {:.2} (ALL {} cells checked on B=875..864, step 1.0!) ---", bt_q.to_f64(), all_cells.len());

            for &(w_label, w_lo_n, w_hi_n) in &[
                ("[2.10, 2.55] reg[9]",  210i128, 255i128),
                ("[2.47, 2.51]",         247,     251),
                ("[2.55, 3.10] reg[10]", 255,     310),
                ("[3.10, 3.80] reg[11]", 310,     380),
                ("[3.40, 3.45]",         340,     345),
            ] {
                let w_lo = r(w_lo_n, 100);
                let w_hi = r(w_hi_n, 100);
                let ranks: Vec<usize> = {
                    let mut rs: Vec<usize> = all_cells.iter().map(|c| c.0).collect();
                    rs.sort_unstable();
                    rs.dedup();
                    rs
                };
                let hw_list = compute_best_hw_all_ranks(n, &ranks, &w_lo, &w_hi, &calc, None);
                let hw_map: HashMap<usize, BigRat> = hw_list.into_iter().map(|e| (e.r, e.h_val)).collect();
                let mut fcap_cache: HashMap<(usize, usize), Vec<BigRat>> = HashMap::new();

                let mut worst_gap = -1e9_f64;
                let mut worst_info = String::new();
                let mut n_fail_steps = 0usize;
                for b_prior_i in (865..=875).rev() {
                    let bp = b_prior_i as f64;
                    let br = bp - 1.0;
                    let mut step_worst = -1e9_f64;
                    let mut step_cell = (0usize, 0usize, 0u64, 0.0_f64, 0.0_f64);
                    for &(rc, sm, dc) in &all_cells {
                        let m = n - 1 - rc;
                        let fcap_q = fcap_cache.entry((rc, sm)).or_insert_with(|| {
                            (1..=m)
                                .map(|j| {
                                    let r_den = if j <= 3 { 100_000 } else { 10_000 };
                                    let (rr, _) = synthesize_rpp_level_tang_bounded(
                                        n, j, (j - 1).min(sm), 0, &w_lo, &w_hi, &BigRat::zero(), r_den,
                                    );
                                    four.mul(&rr.sq())
                                })
                                .collect()
                        });
                        let hv = &hw_map[&rc];
                        let (bv, _) = sim_prod_float(
                            PoolMode::Vor2D, n, rc, sm, dc, hv, &w_lo, &w_hi, fcap_q,
                            bp, br, log_nq_f, log_d_base, &pdd_base, &cfg.subset_dmax, &mut s2_cache,
                        );
                        let (bh, _) = sim_prod_float(
                            PoolMode::Hkz3, n, rc, sm, dc, hv, &w_lo, &w_hi, fcap_q,
                            bp, br, log_nq_f, log_d_base, &pdd_base, &cfg.subset_dmax, &mut s2_cache,
                        );
                        let g = bv.min(bh) - (br - 0.1);
                        if g > step_worst {
                            step_worst = g;
                            step_cell = (rc, sm, dc, bv, bh);
                        }
                    }
                    if step_worst > 0.0 {
                        n_fail_steps += 1;
                    }
                    if step_worst > worst_gap {
                        worst_gap = step_worst;
                        worst_info = format!(
                            "B={}->{} r={} s={} d={} Vor={:.2} Hkz={:.2} gap={:+.2}",
                            b_prior_i, b_prior_i - 1, step_cell.0, step_cell.1, step_cell.2, step_cell.3, step_cell.4, step_worst
                        );
                    }
                }
                println!(
                    "    W={:<20}: {} (fail_steps={}/11, worst: {})",
                    w_label,
                    if n_fail_steps == 0 { "ALL PASS" } else { "FAIL" },
                    n_fail_steps,
                    worst_info
                );
            }
        }

        // Exact BigRat verification on k=21 D_0 @ B_target=699.0 across UNSPLIT reg[9..11] at B=875->864!
        println!("\n  --- EXACT BigRat CERTIFICATE VERIFICATION: k=21 D_0 @ B_target=699.0 (r=6, d=23105, s_max=0) ---");
        let n_q_699 = compute_nq_floor_exact(cfg.d_base, &r(699, 1));
        let n_q_eff = n_q_699.mul_u64(cfg.d_base); // EXACT equivalence for BaseLcm-PDD on D_0!
        for &(w_label, w_lo_n, w_hi_n) in &[
            ("[2.10, 2.55] reg[9]",  210i128, 255i128),
            ("[2.55, 3.10] reg[10]", 255,     310),
            ("[3.10, 3.80] reg[11]", 310,     380),
        ] {
            let w_lo = r(w_lo_n, 100);
            let w_hi = r(w_hi_n, 100);
            let hw = compute_best_hw_all_ranks(n, &[6], &w_lo, &w_hi, &calc, None);
            let hv = &hw[0].h_val;
            let m = n - 1 - 6;
            let fcap_q: Vec<BigRat> = (1..=m)
                .map(|j| {
                    let r_den = if j <= 3 { 100_000 } else { 10_000 };
                    let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                    four.mul(&rr.sq())
                })
                .collect();
            let mut ok_cnt = 0usize;
            for b_p in (865..=875).rev() {
                let bp_q = r(b_p, 1);
                let br_q = r(b_p - 1, 1);
                let res_v = verify_exact_bigrat_cell(
                    PoolMode::Vor2D, n, 6, 0, 23105, hv, &w_lo, &w_hi, &fcap_q,
                    &bp_q, &br_q, &n_q_eff, 1, &[], &cfg.subset_dmax,
                );
                let res_h = if res_v.is_ok() {
                    Err("skipped".into())
                } else {
                    verify_exact_bigrat_cell(
                        PoolMode::Hkz3, n, 6, 0, 23105, hv, &w_lo, &w_hi, &fcap_q,
                        &bp_q, &br_q, &n_q_eff, 1, &[], &cfg.subset_dmax,
                    )
                };
                match (&res_v, &res_h) {
                    (Ok((bf, st)), _) => {
                        ok_cnt += 1;
                        println!("    {} B={}->{}: EXACT BigRat PASS (Vor2D, B_final={:.2}, {} steps)", w_label, b_p, b_p - 1, bf, st);
                    }
                    (_, Ok((bf, st))) => {
                        ok_cnt += 1;
                        println!("    {} B={}->{}: EXACT BigRat PASS (Hkz3,  B_final={:.2}, {} steps)", w_label, b_p, b_p - 1, bf, st);
                    }
                    (Err(ev), Err(eh)) => {
                        println!("    {} B={}->{}: EXACT BigRat FAIL (Vor2D: {}; Hkz3: {})", w_label, b_p, b_p - 1, ev, eh);
                    }
                }
            }
            println!("    => {} summary: {}/11 steps EXACT BigRat CERTIFIED!", w_label, ok_cnt);
        }
    }

    // =========================================================================
    // TEST 1B: k=20 --d512 (K20_V6) — Stock vs BaseLcm-PDD (+3.178 nats) + Exact BigRat
    // =========================================================================
    println!("\n=========================================================================");
    println!("TEST 1B: k=20 --d512 (K20_V6) — Stock vs BaseLcm-PDD (+3.178 nats) + Exact BigRat");
    println!("=========================================================================");
    {
        let mut cfg = KConfig::for_k(20).unwrap();
        let d0 = cfg.d_base; // 232792560
        cfg.d_base = 7_449_361_920; // 32 * D_0
        cfg.facs[0] = (2, 9);
        let n = cfg.n;
        let calc = synthesize_calc_table_for_n(n);
        let preset = CapPreset::from_name("K20_V6").unwrap();
        let (_, active) = build_n2_caps(sieve_dir, n, cfg.r_hi, &preset.overrides).unwrap();
        let all_cells = pareto_dedup_cells(n, &active);
        println!("k=20 --d512: {} Pareto cells, D_512 = {}, D_0 = {}", all_cells.len(), cfg.d_base, d0);
        for kk in 2..=12 {
            let old_l = pdd_loss_log(&cfg.facs, kk);
            let new_l = pdd_loss_log_baselcm(n, &cfg.facs, kk);
            println!("  k={:2}: stock pdd_loss={:.4} -> BaseLcm pdd_loss={:.4} (gain {:+.4} nats)", kk, old_l, new_l, old_l - new_l);
        }

        let pdd_stock: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();
        let pdd_base: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log_baselcm(n, &cfg.facs, kk) } else { 0.0 }).collect();
        let mut s2_cache = Stage2Cache::default();

        println!("\n  --- k=20 --d512 B_target=611.5: STOCK vs BaseLcm-PDD (ALL {} cells!) ---", all_cells.len());
        let n_q_6115 = compute_nq_floor_exact(cfg.d_base, &r(1223, 2));
        let log_nq_f = n_q_6115.log_f64();
        let log_d_base = (cfg.d_base as f64).ln();

        for &(w_label, w_lo_n, w_hi_n) in &[
            ("[2.10, 2.55] reg[9]",  210i128, 255i128),
            ("[2.55, 3.10] reg[10]", 255,     310),
            ("[3.10, 3.80] reg[11]", 310,     380),
            ("[2.55, 2.82] reg10a",  255,     282),
            ("[2.82, 3.10] reg10b",  282,     310),
        ] {
            let w_lo = r(w_lo_n, 100);
            let w_hi = r(w_hi_n, 100);
            let ranks: Vec<usize> = {
                let mut rs: Vec<usize> = all_cells.iter().map(|c| c.0).collect();
                rs.sort_unstable();
                rs.dedup();
                rs
            };
            let hw_list = compute_best_hw_all_ranks(n, &ranks, &w_lo, &w_hi, &calc, None);
            let hw_map: HashMap<usize, BigRat> = hw_list.into_iter().map(|e| (e.r, e.h_val)).collect();
            let mut fcap_cache: HashMap<(usize, usize), Vec<BigRat>> = HashMap::new();

            println!("  W = {}:", w_label);
            for b_p in (760..=766).rev() {
                let bp = b_p as f64;
                let br = bp - 1.0;
                let mut w_stock = -1e9_f64;
                let mut w_base = -1e9_f64;
                let mut sc = (0usize, 0usize, 0u64, 0.0_f64, 0.0_f64);
                let mut bc = (0usize, 0usize, 0u64, 0.0_f64, 0.0_f64);
                for &(rc, sm, dc) in &all_cells {
                    let m = n - 1 - rc;
                    let fcap_q = fcap_cache.entry((rc, sm)).or_insert_with(|| {
                        (1..=m)
                            .map(|j| {
                                let r_den = if j <= 3 { 100_000 } else { 10_000 };
                                let (rr, _) = synthesize_rpp_level_tang_bounded(
                                    n, j, (j - 1).min(sm), 0, &w_lo, &w_hi, &BigRat::zero(), r_den,
                                );
                                four.mul(&rr.sq())
                            })
                            .collect()
                    });
                    let hv = &hw_map[&rc];
                    let (sv, _) = sim_prod_float(
                        PoolMode::Vor2D, n, rc, sm, dc, hv, &w_lo, &w_hi, fcap_q,
                        bp, br, log_nq_f, log_d_base, &pdd_stock, &cfg.subset_dmax, &mut s2_cache,
                    );
                    let (sh, _) = sim_prod_float(
                        PoolMode::Hkz3, n, rc, sm, dc, hv, &w_lo, &w_hi, fcap_q,
                        bp, br, log_nq_f, log_d_base, &pdd_stock, &cfg.subset_dmax, &mut s2_cache,
                    );
                    let gs = sv.min(sh) - (br - 0.1);
                    if gs > w_stock { w_stock = gs; sc = (rc, sm, dc, sv, sh); }

                    let (bv, _) = sim_prod_float(
                        PoolMode::Vor2D, n, rc, sm, dc, hv, &w_lo, &w_hi, fcap_q,
                        bp, br, log_nq_f, log_d_base, &pdd_base, &cfg.subset_dmax, &mut s2_cache,
                    );
                    let (bh, _) = sim_prod_float(
                        PoolMode::Hkz3, n, rc, sm, dc, hv, &w_lo, &w_hi, fcap_q,
                        bp, br, log_nq_f, log_d_base, &pdd_base, &cfg.subset_dmax, &mut s2_cache,
                    );
                    let gb = bv.min(bh) - (br - 0.1);
                    if gb > w_base { w_base = gb; bc = (rc, sm, dc, bv, bh); }
                }
                println!(
                    "    B={}->{}: STOCK {:+.2} ({}, r={} d={} V={:.2}/H={:.2}) | BaseLcm {:+.2} ({}, r={} d={} V={:.2}/H={:.2})",
                    b_p, b_p - 1,
                    w_stock, if w_stock <= 0.0 { "PASS" } else { "FAIL" }, sc.0, sc.2, sc.3, sc.4,
                    w_base,  if w_base  <= 0.0 { "PASS" } else { "FAIL" }, bc.0, bc.2, bc.3, bc.4
                );
            }
        }

        // Check how low B_target can go on k=20 --d512 with BaseLcm-PDD!
        println!("\n  --- k=20 --d512 NEW B_target FLOOR WITH BaseLcm-PDD (reg[10] & reg[11], r=6 d=25150, B=766..758) ---");
        for &(bt_num, bt_den) in &[(1223i128, 2i128), (610, 1), (609, 1), (1217, 2)] {
            let bt_q = r(bt_num, bt_den);
            let n_q = compute_nq_floor_exact(cfg.d_base, &bt_q);
            let lnq = n_q.log_f64();
            for &(w_label, w_lo_n, w_hi_n) in &[("reg[10]", 255i128, 310i128), ("reg[11]", 310, 380)] {
                let w_lo = r(w_lo_n, 100);
                let w_hi = r(w_hi_n, 100);
                let hw_list = compute_best_hw_all_ranks(n, &[6], &w_lo, &w_hi, &calc, None);
                let h6 = &hw_list[0].h_val;
                let m = n - 1 - 6;
                let fcap6: Vec<BigRat> = (1..=m)
                    .map(|j| {
                        let r_den = if j <= 3 { 100_000 } else { 10_000 };
                        let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                        four.mul(&rr.sq())
                    })
                    .collect();
                let mut worst = -1e9_f64;
                let mut worst_b = 0;
                for b_p in (758..=766).rev() {
                    let bp = b_p as f64;
                    let br = bp - 1.0;
                    let (bv, _) = sim_prod_float(PoolMode::Vor2D, n, 6, 0, 25150, h6, &w_lo, &w_hi, &fcap6, bp, br, lnq, log_d_base, &pdd_base, &cfg.subset_dmax, &mut s2_cache);
                    let (bh, _) = sim_prod_float(PoolMode::Hkz3,  n, 6, 0, 25150, h6, &w_lo, &w_hi, &fcap6, bp, br, lnq, log_d_base, &pdd_base, &cfg.subset_dmax, &mut s2_cache);
                    let g = bv.min(bh) - (br - 0.1);
                    if g > worst { worst = g; worst_b = b_p; }
                }
                println!("    B_target={:.1} {}: {} (worst gap {:+.2} at B={}->{})", bt_q.to_f64(), w_label, if worst <= 0.0 { "PASS" } else { "FAIL" }, worst, worst_b, worst_b - 1);
            }
        }

        // Exact BigRat certification on k=20 --d512 @ B_target=611.5 (using conservative n_q * D_0, facs=[]!)
        println!("\n  --- EXACT BigRat CERTIFICATE VERIFICATION: k=20 --d512 @ B_target=611.5 (r=6, d=25150, s_max=0) ---");
        let n_q_eff_d512 = n_q_6115.mul_u64(d0);
        for &(w_label, w_lo_n, w_hi_n) in &[("reg[10] [2.55,3.10]", 255i128, 310i128), ("reg[11] [3.10,3.80]", 310, 380)] {
            let w_lo = r(w_lo_n, 100);
            let w_hi = r(w_hi_n, 100);
            let hw = compute_best_hw_all_ranks(n, &[6], &w_lo, &w_hi, &calc, None);
            let hv = &hw[0].h_val;
            let m = n - 1 - 6;
            let fcap_q: Vec<BigRat> = (1..=m)
                .map(|j| {
                    let r_den = if j <= 3 { 100_000 } else { 10_000 };
                    let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                    four.mul(&rr.sq())
                })
                .collect();
            let mut ok_cnt = 0usize;
            for b_p in (760..=766).rev() {
                let bp_q = r(b_p, 1);
                let br_q = r(b_p - 1, 1);
                let res_v = verify_exact_bigrat_cell(
                    PoolMode::Vor2D, n, 6, 0, 25150, hv, &w_lo, &w_hi, &fcap_q,
                    &bp_q, &br_q, &n_q_eff_d512, 1, &[], &cfg.subset_dmax,
                );
                let res_h = if res_v.is_ok() {
                    Err("skipped".into())
                } else {
                    verify_exact_bigrat_cell(
                        PoolMode::Hkz3, n, 6, 0, 25150, hv, &w_lo, &w_hi, &fcap_q,
                        &bp_q, &br_q, &n_q_eff_d512, 1, &[], &cfg.subset_dmax,
                    )
                };
                match (&res_v, &res_h) {
                    (Ok((bf, st)), _) => {
                        ok_cnt += 1;
                        println!("    {} B={}->{}: EXACT BigRat PASS (Vor2D, B_final={:.2}, {} steps)", w_label, b_p, b_p - 1, bf, st);
                    }
                    (_, Ok((bf, st))) => {
                        ok_cnt += 1;
                        println!("    {} B={}->{}: EXACT BigRat PASS (Hkz3,  B_final={:.2}, {} steps)", w_label, b_p, b_p - 1, bf, st);
                    }
                    (Err(ev), Err(eh)) => {
                        println!("    {} B={}->{}: EXACT BigRat FAIL (Vor2D: {}; Hkz3: {})", w_label, b_p, b_p - 1, ev, eh);
                    }
                }
            }
            println!("    => {} summary: {}/7 steps EXACT BigRat CERTIFIED!", w_label, ok_cnt);
        }
    }

    // =========================================================================
    // TEST 2: COUPLED Q-BUCKET STAGE-2 LAGRANGE (using Disjoint J_cb C!)
    // =========================================================================
    println!("\n=========================================================================");
    println!("TEST 2: COUPLED Q-BUCKET STAGE-2 LAGRANGE (Disjoint J_cb C, 8 buckets)");
    println!("=========================================================================");
    {
        let test_cases: Vec<(&str, usize, usize, u64, i128, i128, f64, f64, f64, bool)> = vec![
            ("k=21 [2.47,2.51] B=869->868.75", 20, 6, 23105, 247, 251, 869.0, 868.75, 699.0, false),
            ("k=21 [3.40,3.45] B=869->868.75", 20, 6, 23105, 340, 345, 869.0, 868.75, 699.0, false),
            ("k=20 d512 reg10  B=764->763.00", 19, 6, 25150, 255, 310, 764.0, 763.0,  611.5, true),
        ];
        for (label, n, rc, dc, wlo_n, whi_n, bp, br, bt, is_d512) in test_cases {
            let mut cfg = KConfig::for_k(n + 1).unwrap();
            if is_d512 {
                cfg.d_base = 7_449_361_920;
                cfg.facs[0] = (2, 9);
            }
            let calc = synthesize_calc_table_for_n(n);
            let w_lo = r(wlo_n, 100);
            let w_hi = r(whi_n, 100);
            let hw = compute_best_hw_all_ranks(n, &[rc], &w_lo, &w_hi, &calc, None);
            let hv = &hw[0].h_val;
            let m = n - 1 - rc;
            let fcap_q: Vec<BigRat> = (1..=m)
                .map(|j| {
                    let r_den = if j <= 3 { 100_000 } else { 10_000 };
                    let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                    four.mul(&rr.sq())
                })
                .collect();
            let n_q = compute_nq_floor_exact(cfg.d_base, &r((bt * 2.0) as i128, 2));
            let pdd_stock: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();
            let mut s2_cache = Stage2Cache::default();
            for mode in [PoolMode::Vor2D, PoolMode::Hkz3] {
                let (b_stall, f_stall) = sim_prod_float(
                    mode, n, rc, 0, dc, hv, &w_lo, &w_hi, &fcap_q,
                    bp, br, n_q.log_f64(), (cfg.d_base as f64).ln(), &pdd_stock, &cfg.subset_dmax, &mut s2_cache,
                );
                let use_vor = mode == PoolMode::Vor2D;
                let lp = eval_pooling_log_plast_mode(&f_stall, use_vor, true);
                let ll_cur = (dc as f64).ln() - lp;
                let w_lo_f = w_lo.to_f64();
                let w_hi_f = w_hi.to_f64();
                let b_pdd = b_stall.min(bp);
                let b_pdd_q = BigRat::from_f64_ceil(b_pdd, 100);
                println!("  {} ({:?}, stall B={:.3}, ll={:.4}):", label, mode, b_stall, ll_cur);
                for &j in &[5usize, 7, 9, 11, m] {
                    if j > m { continue; }
                    let fv = f_stall[j - 1] * 1.01;
                    let k_max = n - j - 1;
                    let q_max = q_prod_cap_w_quartic_f(256, w_hi_f, j);
                    let eta_f = eta_for_mode(mode, j).to_f64();
                    let prodt = (fv / (j as f64)).powi(j as i32) * eta_f;
                    let mut best_gain = 0.0_f64;
                    let mut worst_stock = -1e9_f64;
                    let mut worst_qbuck = -1e9_f64;
                    let mut worst_k = 0usize;
                    for kk in 2..=k_max {
                        let gp = smallest_valid_gp(kk, &n_q, &cfg.facs, &b_pdd_q);
                        let d_cap = ((gp.saturating_sub(1)) as u64).min(cfg.subset_dmax[kk]);
                        if d_cap == 0 { continue; }
                        let d2pt = (d_cap as f64).powi(2) * prodt;
                        let rho_stock = d2pt * q_max;
                        if rho_stock >= 1.0 { continue; }
                        let b_st = eval_coupled_qbucket_b(n, kk, rc, j, w_lo_f, w_hi_f, rho_stock, 1.0, ll_cur);
                        let b_qb = eval_coupled_qbucket_8(n, kk, rc, j, w_lo_f, w_hi_f, q_max, d2pt, ll_cur);
                        if b_st > worst_stock {
                            worst_stock = b_st;
                            worst_qbuck = b_qb;
                            worst_k = kk;
                            best_gain = b_qb - b_st;
                        }
                    }
                    if worst_k > 0 {
                        println!(
                            "    j={:2} k*={:2} (Q_max={:.2e}): stock B_cpl={:.3} -> Q-8bucket B_cpl={:.3} (Δ={:+.3} nats, target={:.2})",
                            j, worst_k, q_max, worst_stock, worst_qbuck, best_gain, br
                        );
                    }
                }
            }
        }
    }

    // =========================================================================
    // TEST 3: DP BLOCK-LENGTH INSPECTION + FIXED Vor2D N4 (EXACT L=1..8!)
    // =========================================================================
    println!("\n=========================================================================");
    println!("TEST 3: DP BLOCK LENGTHS ON F_stall & FIXED Vor2D N4 (exact L=1..8)");
    println!("=========================================================================");
    {
        let mut log_c_vor_n3 = vec![0.0_f64; 17];
        for l in 1..=16 {
            log_c_vor_n3[l] = (VOR2D_CERT16_N3[l] as f64).ln();
        }
        let true_ratio_vor = [
            1.0_f64, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0,
            1.01, 1.01, 1.0315, 1.1160, 1.2165, 1.3376, 1.4713, 1.6226,
        ];
        let mut log_c_vor_n4 = vec![0.0_f64; 17];
        for l in 1..=16 {
            log_c_vor_n4[l] = if l <= 8 {
                log_c_vor_n3[l]
            } else {
                (l as f64) * (l as f64).ln() + true_ratio_vor[l - 1].ln()
            };
        }
        let mut log_c_hkz_stock = vec![0.0_f64; 17];
        for l in 1..=16 {
            log_c_hkz_stock[l] = (HKZ3_CERT_NUM16[l] as f64).ln() - (HKZ3_CERT_DEN16[l] as f64).ln();
        }
        let mut log_c_amgm = vec![0.0_f64; 17];
        for l in 1..=16 {
            log_c_amgm[l] = (l as f64) * (l as f64).ln();
        }

        for &(label, n, dc, wlo_n, whi_n, bp, br, bt, is_d512) in &[
            ("k=21 [2.47,2.51] B=869", 20usize, 23105u64, 247i128, 251i128, 869.0_f64, 868.75_f64, 699.0_f64, false),
            ("k=20 d512 reg10  B=764", 19,      25150,    255,     310,     764.0,     763.0,      611.5,     true),
        ] {
            let mut cfg = KConfig::for_k(n + 1).unwrap();
            if is_d512 { cfg.d_base = 7_449_361_920; cfg.facs[0] = (2, 9); }
            let calc = synthesize_calc_table_for_n(n);
            let w_lo = r(wlo_n, 100);
            let w_hi = r(whi_n, 100);
            let hw = compute_best_hw_all_ranks(n, &[6], &w_lo, &w_hi, &calc, None);
            let hv = &hw[0].h_val;
            let m = n - 1 - 6;
            let fcap_q: Vec<BigRat> = (1..=m)
                .map(|j| {
                    let r_den = if j <= 3 { 100_000 } else { 10_000 };
                    let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                    four.mul(&rr.sq())
                })
                .collect();
            let n_q = compute_nq_floor_exact(cfg.d_base, &r((bt * 2.0) as i128, 2));
            let pdd_stock: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();
            let mut s2_cache = Stage2Cache::default();

            let (bv, fv) = sim_prod_float(PoolMode::Vor2D, n, 6, 0, dc, hv, &w_lo, &w_hi, &fcap_q, bp, br, n_q.log_f64(), (cfg.d_base as f64).ln(), &pdd_stock, &cfg.subset_dmax, &mut s2_cache);
            let (bh, fh) = sim_prod_float(PoolMode::Hkz3,  n, 6, 0, dc, hv, &w_lo, &w_hi, &fcap_q, bp, br, n_q.log_f64(), (cfg.d_base as f64).ln(), &pdd_stock, &cfg.subset_dmax, &mut s2_cache);
            let (lp_v3, blk_v3) = pooling_dp_with_trace(&fv, &log_c_vor_n3);
            let (lp_v4, blk_v4) = pooling_dp_with_trace(&fv, &log_c_vor_n4);
            let (lp_vam, _) = pooling_dp_with_trace(&fv, &log_c_amgm);
            let (lp_h, blk_h) = pooling_dp_with_trace(&fh, &log_c_hkz_stock);
            let (lp_ham, blk_ham) = pooling_dp_with_trace(&fh, &log_c_amgm);
            let scale_b = 0.5 * (n as f64);
            println!("  {}:", label);
            println!("    Vor2D F_stall (B={:.3}): blocks(N3)={:?}, blocks(N4)={:?}", bv, blk_v3, blk_v4);
            println!("      ΔB(N3->N4) = {:+.4} nats | ΔB(N3->ideal AM-GM) = {:+.4} nats", -scale_b * (lp_v4 - lp_v3), -scale_b * (lp_vam - lp_v3));
            println!("    Hkz3  F_stall (B={:.3}): blocks(stock)={:?}, blocks(ideal)={:?}", bh, blk_h, blk_ham);
            println!("      ΔB(Hkz3->ideal AM-GM) = {:+.4} nats", -scale_b * (lp_ham - lp_h));
        }
    }
}
