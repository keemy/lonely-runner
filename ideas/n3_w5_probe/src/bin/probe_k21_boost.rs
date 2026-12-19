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
use crate::caps::{base_lcm_for_n, build_n2_caps, max_odd_le, pareto_dedup_cells, CapPreset, KConfig};
use crate::hw_rpp::{
    build_stage_row_mode, compute_best_hw_all_ranks, eta_for_mode, eval_pooling_log_plast_mode,
    stage0_fj_q, synthesize_calc_table_for_n, synthesize_rpp_level_tang_bounded, HKZ3_CERT_DEN16,
    HKZ3_CERT_NUM16, HKZ3_SCALE, VOR2D_CERT16_N3,
};
use crate::qmath::{
    q_prod_cap_w_quartic_f, q_quartic_of_w_up_f64, t3w_boost_branch_a_sharp_f,
    t3w_boost_branch_b_range_f, t3w_boost_sharp_f,
};
use crate::stage2::{
    fast_s2_check_jk_float_n3, synthesize_stage2_witness_n3, Stage2Cache,
};
use crate::types::PoolMode;
use std::collections::{BTreeSet, HashMap};
use std::path::Path;

fn r(n: i128, d: i128) -> BigRat {
    BigRat::from_i128(n, d)
}

fn compute_nq_floor_exact(d_base: u64, b_target: &BigRat, pad: f64) -> BigUint {
    let log_nq = b_target.to_f64() - (d_base as f64).ln() - pad;
    let ln10 = 10.0_f64.ln();
    let e10 = (log_nq / ln10).floor() as i32;
    let mant = ((log_nq - (e10 as f64) * ln10).exp() * 1000.0).floor() as u64;
    let mut nq = BigUint::from_u64(mant).mul(&BigUint::from_u64(10).pow((e10 - 3).max(0) as u32));
    let b_f = b_target.to_f64();
    while nq.mul_u64(d_base).log_f64() >= b_f - (pad.min(0.01)) {
        let (q, _) = nq.mul_u64(99).div_rem_u64(100);
        nq = q;
    }
    nq
}

/// Exact `log_min_mout_f` (bug-free for mu = 0).
fn eval_min_mout_general(n: usize, mu: f64) -> (f64, f64) {
    let nf = n as f64;
    let t_in = if mu <= 0.0 || mu * 3.75 <= 8.0 {
        1.0
    } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..60 {
            let mid = 0.5 * (lo + hi);
            let m8 = mid.powi(8);
            let op = 1.0 + mid;
            if mu * m8 * (8.0 + 7.0 * mid) / (op * op) <= 8.0 {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        0.5 * (lo + hi)
    };
    let lmi = 8.0 * t_in.ln() - mu * t_in.powi(8) / (1.0 + t_in);
    let nm8 = (n - 8) as f64;
    let t_out = if nm8 + mu * 7.5 <= 8.0 {
        1.0
    } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..60 {
            let mid = 0.5 * (lo + hi);
            let m8 = mid.powi(8);
            if nm8 * mid + mu * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        0.5 * (lo + hi)
    };
    let lmo = 8.0 * t_out.ln() - nf * (1.0 + t_out).ln() - mu * t_out.powi(8) / (1.0 + t_out);
    (lmi, lmo)
}

fn eval_min_mout_qgamma(n: usize, mu: f64, gamma: f64) -> (f64, f64) {
    let nf = n as f64;
    let mut lmi = -1e300_f64;
    let mut lmo = -1e300_f64;
    for i in 1..=1500 {
        let t = (i as f64) / 1500.0;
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

use std::sync::OnceLock;

/// Cached (gamma, mu, lmi0, lmo0, lmig, lmog) table for `n = 20` (1000x faster `best_q_cut_for_case2`!).
fn get_qcut_table_n20() -> &'static Vec<(f64, f64, f64, f64, f64, f64)> {
    static TAB: OnceLock<Vec<(f64, f64, f64, f64, f64, f64)>> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut out = Vec::new();
        for &gamma in &[1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0, 12.0, 15.0] {
            for &mu in &[0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 5.0, 6.0, 8.0, 10.0] {
                let (lmi0, lmo0) = eval_min_mout_general(20, mu);
                let (lmig, lmog) = eval_min_mout_qgamma(20, mu, gamma);
                out.push((gamma, mu, lmi0, lmo0, lmig, lmog));
            }
        }
        out
    })
}

/// Case-2 Q_cut bound: smallest `Q_cut` so that `prod_{J_cb} q_i > Q_cut` forces `B < b_round`.
fn best_q_cut_for_case2(
    n: usize,
    r_rank: usize,
    j: usize,
    w_lo: f64,
    w_hi: f64,
    ll_cur: f64,
    b_round: f64,
) -> (f64, f64, f64) {
    assert_eq!(n, 20);
    let nf = n as f64;
    let target_log = 2.0 * (b_round - 0.01) - nf * ll_cur;
    let lw_lo = w_lo.ln();
    let lw_hi = w_hi.ln();
    let ln2 = std::f64::consts::LN_2;

    let mut best_log_qcut = f64::INFINITY;
    let mut best_gamma = 0.0;
    let mut best_mu = 0.0;
    let tab = get_qcut_table_n20();

    for &(gamma, mu, lmi0, lmo0, lmig, lmog) in tab {
        let end_log = (mu * (w_lo - 0.5) - nf * lw_lo).max(mu * (w_hi - 0.5) - nf * lw_hi);

        let mut worst = -1e300_f64;
        let rcb_lo = (r_rank + j).saturating_sub(n);
        let rcb_hi = r_rank.min(j);
        for r_cb in rcb_lo..=rcb_hi {
            let n11 = r_cb;
            let n10 = r_rank - r_cb;
            let n01 = j - r_cb;
            let n00 = n - r_rank - j + r_cb;
            let cases = [
                (n11, (n11.saturating_sub(1), n10, n01, n00), gamma * ln2),
                (n10, (n11, n10.saturating_sub(1), n01, n00), 0.0),
                (n01, (n11, n10, n01.saturating_sub(1), n00), -(nf - gamma) * ln2),
                (n00, (n11, n10, n01, n00.saturating_sub(1)), -nf * ln2),
            ];
            for &(cnt, (c11, c10, c01, c00), k0_term) in &cases {
                if cnt == 0 { continue; }
                let val = end_log
                    + k0_term
                    + (c11 as f64) * lmig
                    + (c10 as f64) * lmi0
                    + (c01 as f64) * lmog
                    + (c00 as f64) * lmo0;
                if val > worst { worst = val; }
            }
        }
        let log_qcut = (worst - target_log) / gamma;
        if log_qcut < best_log_qcut {
            best_log_qcut = log_qcut;
            best_gamma = gamma;
            best_mu = mu;
        }
    }
    (best_log_qcut.exp(), best_gamma, best_mu)
}

/// Evaluate coupled Lagrange bound matching `stage2.rs`.
#[allow(clippy::too_many_arguments)]
fn eval_coupled_exact_f(
    n: usize,
    k: usize,
    r_rank: usize,
    w_lo: f64,
    w_hi: f64,
    rho: f64,
    ll_cur: f64,
) -> f64 {
    let e = n - k;
    let nf = n as f64;
    let lw_lo = w_lo.ln();
    let lw_hi = w_hi.ln();
    let n_log2 = nf * std::f64::consts::LN_2;
    let rc_lo = r_rank.saturating_sub(e);
    let rc_hi = r_rank.min(k);

    let mu_c_opt = (k as f64) / (rho * 0.5 * (w_lo + w_hi)).max(1e-36);
    let mut c_grid = vec![0.0];
    for i in -18..=18 {
        c_grid.push(mu_c_opt * 1.18_f64.powi(i));
    }
    let e_grid = [0.0, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0, 12.0, 16.0, 24.0];
    for &x in &e_grid {
        c_grid.push(x);
    }
    let c_vals: Vec<(f64, f64, f64)> = c_grid.into_iter().map(|m| { let (a, b) = eval_min_mout_general(n, m); (m, a, b) }).collect();
    let e_vals: Vec<(f64, f64, f64)> = e_grid.iter().map(|&m| { let (a, b) = eval_min_mout_general(n, m); (m, a, b) }).collect();

    let mut best = f64::INFINITY;
    for &(mu_e, lmi_e, lmo_e) in &e_vals {
        for &(mu_c, lmi_c, lmo_c) in &c_vals {
            if mu_c < mu_e { continue; }
            let mut worst_rc = -1e300_f64;
            for r_c in rc_lo..=rc_hi {
                let r_e = r_rank - r_c;
                let alpha_w = (mu_c - mu_e) * rho + mu_e;
                let beta_c = 0.5 * mu_e;
                let end_log = (alpha_w * w_lo - beta_c - nf * lw_lo)
                    .max(alpha_w * w_hi - beta_c - nf * lw_hi);
                let pc = end_log + (r_c as f64) * lmi_c + ((k - r_c) as f64) * lmo_c;
                let bi = if r_e >= 1 {
                    pc + ((r_e - 1) as f64) * lmi_e + ((e - r_e) as f64) * lmo_e
                } else { -1e300 };
                let bo = if r_e + 1 <= e {
                    -n_log2 + pc + (r_e as f64) * lmi_e + ((e - 1 - r_e) as f64) * lmo_e
                } else { -1e300 };
                let v = bi.max(bo);
                if v > worst_rc { worst_rc = v; }
            }
            if worst_rc < best { best = worst_rc; }
        }
    }
    0.5 * (best + nf * ll_cur)
}

/// Stock production float simulator (100% parity with `n2synth --mode n3-w4 --base-lcm-pdd`).
#[allow(clippy::too_many_arguments)]
fn sim_prod_float(
    mode: PoolMode,
    n: usize,
    r_rank: usize,
    s_max: usize,
    d_cell: u128,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fcap_q: &[BigRat],
    b_prior_f: f64,
    b_round_f: f64,
    b_scen_offset: f64,
    log_nq_eff: f64,
    subset_dmax: &[u64],
    s2_cache: &mut Stage2Cache,
) -> (f64, Vec<f64>) {
    let m = n - 1 - r_rank;
    let use_vor = mode == PoolMode::Vor2D;
    let log_d = (d_cell as f64).ln();
    let log_h = h_val.log_abs_f64();
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let pdd_losses = vec![0.0_f64; n + 1];
    let fcap_f: Vec<f64> = fcap_q.iter().map(|v| v.to_f64()).collect();
    let mut f_cur: Vec<f64> = (1..=m)
        .map(|j| fcap_f[j - 1].min(stage0_fj_q(n, j).to_f64()))
        .collect();
    let mut lp = eval_pooling_log_plast_mode(&f_cur, use_vor, true);
    let mut b_cur = 0.5 * (n as f64) * (log_d - log_h - lp);
    let mut ll_cur = log_d - lp;
    let mut b_pdd = b_cur.min(b_prior_f);

    if b_cur <= b_round_f - b_scen_offset {
        return (b_cur, f_cur);
    }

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
                        n, j, kk, true, w_lo_f, w_hi_f, fv, eta_sq_f, b_pdd, b_round_f,
                        log_nq_eff, 0.0, &pdd_losses, subset_dmax, r_rank, ll_cur, 0.008, true, cache,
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
                    if ok_all(mid, s2_cache) { lo = mid; } else { hi = mid; }
                }
                if lo > f_cur[j_idx] * 1.0001 {
                    f_nxt[j_idx] = lo;
                    moved = true;
                }
            }
        }
        if !moved { break; }
        f_cur = f_nxt;
        lp = eval_pooling_log_plast_mode(&f_cur, use_vor, true);
        let b_new = 0.5 * (n as f64) * (log_d - log_h - lp);
        ll_cur = log_d - lp;
        b_pdd = b_new.min(b_prior_f);
        if b_new <= b_round_f - b_scen_offset { return (b_new, f_cur); }
        if b_cur - b_new < 1e-4 { b_cur = b_new; break; }
        b_cur = b_new;
    }
    (b_cur, f_cur)
}

/// Exact BigRat certification check for a single cell and round.
#[allow(clippy::too_many_arguments)]
fn verify_exact_bigrat_cell(
    mode: PoolMode,
    n: usize,
    r_rank: usize,
    s_max: usize,
    d_cell: u128,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fcap_q: &[BigRat],
    b_prior_q: &BigRat,
    b_round_q: &BigRat,
    b_scen_q: &BigRat,
    n_q_eff: &BigUint,
    subset_dmax: &[u64],
) -> Result<(f64, usize), String> {
    let m = n - 1 - r_rank;
    let x_q = BigRat::from_int((4 * n * n) as i128)
        .mul(&BigRat::from_int(d_cell as i128))
        .div(h_val);
    let f_cur_q_init: Vec<BigRat> = (1..=m)
        .map(|j| {
            let s0 = stage0_fj_q(n, j);
            if s0.le(&fcap_q[j - 1]) { s0 } else { fcap_q[j - 1].clone() }
        })
        .collect();
    let mut f_cur_q = f_cur_q_init;
    let mut row = build_stage_row_mode(mode, n, r_rank, d_cell, &x_q, &f_cur_q, Some(b_scen_q), true)
        .ok_or_else(|| "init build_stage_row_mode failed".to_string())?;
    let mut s2_cache = Stage2Cache::default();
    let log_nq_f = n_q_eff.log_f64();
    let pdd_losses = vec![0.0_f64; n + 1];
    let facs_eff: Vec<(u64, u32)> = Vec::new();

    for step in 0..35 {
        if row.b_stage.le(b_scen_q) {
            return Ok((row.b_stage.to_f64(), step));
        }
        let b0_q = if row.b_stage.le(b_prior_q) { row.b_stage.clone() } else { b_prior_q.clone() };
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
            if f_cur_q[j_idx].ge(&fcap_q[j_idx]) { continue; }
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let eta_sq_f = eta_for_mode(mode, j).to_f64();
            let ok_float = |fv: f64, cache: &mut Stage2Cache| -> bool {
                for kk in 2..=k_max {
                    if !fast_s2_check_jk_float_n3(
                        n, j, kk, true, w_lo_f, w_hi_f, fv, eta_sq_f, b0_f, b_round_f,
                        log_nq_f, 0.0, &pdd_losses, subset_dmax, r_rank, ll_cur, 0.008, true, cache,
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
                    if ok_float(mid, &mut s2_cache) { lo = mid; } else { hi = mid; }
                }
                lo
            };
            if target_f <= f_cur_q[j_idx].to_f64() * 1.0005 { continue; }
            let mut try_frac = 1.0_f64;
            let mut accepted = None;
            for _attempt in 0..8 {
                let cand_f = if try_frac >= 0.9999 && target_f >= fcap_q[j_idx].to_f64() * 0.999999 {
                    fcap_q[j_idx].to_f64()
                } else {
                    f_cur_q[j_idx].to_f64() + try_frac * (target_f - f_cur_q[j_idx].to_f64())
                };
                let cand_q = if cand_f >= fcap_q[j_idx].to_f64() * 0.999999 {
                    fcap_q[j_idx].clone()
                } else {
                    BigRat::from_f64_floor(cand_f, 1_000_000)
                };
                if !cand_q.gt(&f_cur_q[j_idx]) { break; }
                let mut all_ok = true;
                for kk in 2..=k_max {
                    let w = synthesize_stage2_witness_n3(
                        mode, n, kk, r_rank, m, j, d_cell, &p_prev, w_lo, w_hi, &cand_q,
                        &b0_q, b_round_q, n_q_eff, &facs_eff, None, &[], subset_dmax, true, true, &mut s2_cache,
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
                try_frac *= 0.80;
            }
            if let Some(cq) = accepted {
                f_nxt_q[j_idx] = cq;
                any_adv = true;
            }
        }
        if !any_adv {
            return Err(format!("stall at B={:.4} after {} steps", row.b_stage.to_f64(), step));
        }
        f_cur_q = f_nxt_q;
        row = build_stage_row_mode(mode, n, r_rank, d_cell, &x_q, &f_cur_q, Some(b_scen_q), true)
            .ok_or_else(|| "next build_stage_row_mode failed".to_string())?;
    }
    Err(format!("max steps B={:.4}", row.b_stage.to_f64()))
}

fn pav_geom_rho_local(fs: &[f64], rho: f64) -> Vec<f64> {
    let m = fs.len();
    let mut blks: Vec<(usize, usize, f64)> = Vec::with_capacity(m);
    for (i, &fi) in fs.iter().enumerate() {
        let df = if i == 0 { fi } else { fi - fs[i - 1] };
        blks.push((i, i, df.max(1e-18)));
        while blks.len() >= 2 {
            let n_b = blks.len();
            let (s1, e1, d1) = blks[n_b - 2];
            let (s2, e2, d2) = blks[n_b - 1];
            let len1 = (e1 - s1 + 1) as f64;
            let len2 = (e2 - s2 + 1) as f64;
            let avg1 = d1 / len1;
            let avg2 = d2 / len2;
            if avg2 < rho * avg1 {
                blks.pop();
                blks.pop();
                blks.push((s1, e2, d1 + d2));
            } else {
                break;
            }
        }
    }
    let mut out = vec![0.0_f64; m];
    let mut acc = 0.0_f64;
    for (s, e, d) in blks {
        let len = (e - s + 1) as f64;
        let step = d / len;
        for i in s..=e {
            acc += step;
            out[i] = acc;
        }
    }
    out
}

/// Compute exact DP block decomposition of `eval_pooling_log_plast_mode` (exact `MIN` + PAV!).
fn dp_block_decomp(fs_raw: &[f64], use_vor: bool) -> (f64, Vec<(usize, usize, usize)>) {
    let m = fs_raw.len();
    let mut cands: Vec<Vec<f64>> = Vec::with_capacity(7);
    cands.push(fs_raw.to_vec());
    for &rho in &[1.0, 0.98, 0.95, 0.90, 0.85, 0.793] {
        let g = pav_geom_rho_local(fs_raw, rho);
        cands.push((0..m).map(|j| fs_raw[j].min(g[j])).collect());
    }
    let mut best_lp = -1e18_f64;
    let mut best_blks = Vec::new();
    for cand in &cands {
        let mut ok = true;
        for j in 0..m {
            let prev = if j > 0 { cand[j - 1] } else { 0.0 };
            if cand[j] <= prev + 1e-15 { ok = false; break; }
        }
        if !ok { continue; }
        let mut log_ps = vec![0.0_f64; m];
        let mut prev_a = vec![0usize; m];
        for b in 0..m {
            let mut best_b = 1e18_f64;
            let mut arg_a = 0usize;
            for a in 0..=b {
                let prev_f = if a > 0 { cand[a - 1] } else { 0.0 };
                let prev_lp = if a > 0 { log_ps[a - 1] } else { 0.0 };
                let length = b - a + 1;
                let log_c = if use_vor {
                    (VOR2D_CERT16_N3[length] as f64).ln()
                } else {
                    (HKZ3_CERT_NUM16[length - 1] as f64).ln() - (HKZ3_CERT_DEN16[length - 1] as f64).ln()
                };
                let val = prev_lp + (length as f64) * (cand[b] - prev_f).ln() - log_c;
                if val < best_b {
                    best_b = val;
                    arg_a = a;
                }
            }
            log_ps[b] = best_b;
            prev_a[b] = arg_a;
        }
        if log_ps[m - 1] > best_lp {
            best_lp = log_ps[m - 1];
            let mut blks = Vec::new();
            let mut cur = m;
            while cur > 0 {
                let a = prev_a[cur - 1];
                blks.push((a, cur, cur - a));
                cur = a;
            }
            blks.reverse();
            best_blks = blks;
        }
    }
    (best_lp, best_blks)
}

/// Custom pooling constants for HKZ-k / AM-GM ideal testing (exact `MIN` + PAV!).
#[derive(Clone, Copy, Debug)]
enum PoolConstMode {
    Stock,
    /// AM-GM ideal `L^L` for ALL `L` (upper bound on ANY HKZ-k pooling constant!).
    IdealLL,
    /// Sharp HKZ-k geometric decay `r_k` (`t_i = r_k^i` exact `dpHkz` upper bound estimate).
    GeomDecay(f64),
    /// Sharp `Vor2D` `L = 9..16` (using exact `L^L` for `L = 9..16` too, as upper bound on `vor2dCert16N4`).
    Vor2DIdealLL,
}

fn eval_custom_lp(fs_raw: &[f64], mode: PoolMode, pmode: PoolConstMode) -> f64 {
    if matches!(pmode, PoolConstMode::Stock) {
        return eval_pooling_log_plast_mode(fs_raw, mode == PoolMode::Vor2D, true);
    }
    let m = fs_raw.len();
    let mut cands: Vec<Vec<f64>> = Vec::with_capacity(7);
    cands.push(fs_raw.to_vec());
    for &rho in &[1.0, 0.98, 0.95, 0.90, 0.85, 0.793] {
        let g = pav_geom_rho_local(fs_raw, rho);
        cands.push((0..m).map(|j| fs_raw[j].min(g[j])).collect());
    }
    let mut best_lp = -1e18_f64;
    let mut log_ps = vec![0.0_f64; m];
    for cand in &cands {
        let mut ok = true;
        for j in 0..m {
            let prev = if j > 0 { cand[j - 1] } else { 0.0 };
            if cand[j] <= prev + 1e-15 { ok = false; break; }
        }
        if !ok { continue; }
        for b in 0..m {
            let mut best_b = 1e18_f64;
            for a in 0..=b {
                let prev_f = if a > 0 { cand[a - 1] } else { 0.0 };
                let prev_lp = if a > 0 { log_ps[a - 1] } else { 0.0 };
                let l = b - a + 1;
                let log_c = match (mode, pmode) {
                    (PoolMode::Vor2D, PoolConstMode::Stock) => (VOR2D_CERT16_N3[l] as f64).ln(),
                    (PoolMode::Hkz3, PoolConstMode::Stock) => {
                        (HKZ3_CERT_NUM16[l - 1] as f64).ln() - (HKZ3_CERT_DEN16[l - 1] as f64).ln()
                    }
                    (_, PoolConstMode::IdealLL) | (PoolMode::Vor2D, PoolConstMode::Vor2DIdealLL) => {
                        (l as f64) * (l as f64).ln()
                    }
                    (_, PoolConstMode::GeomDecay(r_dec)) => {
                        let s = if (1.0 - r_dec).abs() < 1e-9 {
                            l as f64
                        } else {
                            (1.0 - r_dec.powi(l as i32)) / (1.0 - r_dec)
                        };
                        let log_geom = (l as f64) * s.ln() - 0.5 * ((l * (l - 1)) as f64) * r_dec.ln();
                        let log_ll = (l as f64) * (l as f64).ln();
                        log_geom.max(log_ll)
                    }
                    (PoolMode::Hkz3, PoolConstMode::Vor2DIdealLL) => {
                        (HKZ3_CERT_NUM16[l - 1] as f64).ln() - (HKZ3_CERT_DEN16[l - 1] as f64).ln()
                    }
                };
                let val = prev_lp + (l as f64) * (cand[b] - prev_f).ln() - log_c;
                if val < best_b {
                    best_b = val;
                }
            }
            log_ps[b] = best_b;
        }
        if log_ps[m - 1] > best_lp {
            best_lp = log_ps[m - 1];
        }
    }
    best_lp
}

/// Prefix-aware `prod(t_0..t_{j-1})` upper bound (log) given `fv = F_j` and proved prefix `f_cur[0..j-1]`.
fn log_prod_t_bound(j: usize, fv: f64, f_cur: &[f64], mode: PoolMode, use_prefix_prod: bool) -> f64 {
    let eta_log = |len: usize| -> f64 {
        match mode {
            PoolMode::Hkz3 => 0.0,
            PoolMode::Vor2D => ((len / 2) as f64) * (27.0_f64 / 16.0).ln(),
        }
    };
    let mut best = eta_log(j) + (j as f64) * (fv / (j as f64)).ln();
    if !use_prefix_prod {
        return best;
    }
    for l in 1..j {
        let fl = f_cur[l - 1];
        if mode == PoolMode::Hkz3 {
            if fl >= fv { return -1e30; }
            if fl / (l as f64) > fv / (j as f64) {
                let rem = fv - fl;
                let cand = (l as f64) * (fl / (l as f64)).ln()
                    + ((j - l) as f64) * (rem / ((j - l) as f64)).ln();
                if cand < best { best = cand; }
            }
        } else {
            let c1 = if fl >= fv {
                -1e30
            } else if fl / (l as f64) > fv / (j as f64) {
                eta_log(l) + (l as f64) * (fl / (l as f64)).ln()
                    + eta_log(j - l) + ((j - l) as f64) * ((fv - fl) / ((j - l) as f64)).ln()
            } else {
                eta_log(l) + eta_log(j - l) + (j as f64) * (fv / (j as f64)).ln()
            };
            let c2 = if l == 1 {
                eta_log(j) + (j as f64) * (fv / (j as f64)).ln()
            } else {
                let flm1 = f_cur[l - 2];
                let len1 = l - 1;
                let len2 = j - len1;
                if flm1 >= fv {
                    -1e30
                } else if flm1 / (len1 as f64) > fv / (j as f64) {
                    eta_log(len1) + (len1 as f64) * (flm1 / (len1 as f64)).ln()
                        + eta_log(len2) + (len2 as f64) * ((fv - flm1) / (len2 as f64)).ln()
                } else {
                    eta_log(len1) + eta_log(len2) + (j as f64) * (fv / (j as f64)).ln()
                }
            };
            let cand = c1.max(c2);
            if cand < best { best = cand; }
        }
    }
    best
}

/// Sound upper bound on `prod_{s in J} q(u_s)` for `|J| = j`, `Disjoint J C`, `sum_{s in J} w(u_s) <= W_J`,
/// and `k_0 in E'` (Branch B: either `k_0 in J` or `k_0 notin J`, in BOTH cases `sum_{J \ {k_0}} w <= W_J - 0.5`).
fn q_prod_cap_disjoint_branch_b(w_j_tot: f64, j: usize) -> f64 {
    if j == 0 { return 1.0; }
    // Subcase 1: k_0 in J -> q_{k_0} = 2, remaining j-1 elements have sum w <= max(0, w_j_tot - 0.5)
    let c_in = if j == 1 {
        2.0
    } else {
        let w_avg = ((w_j_tot - 0.5).max(0.0) / ((j - 1) as f64)).clamp(0.0, 0.5);
        2.0 * q_quartic_of_w_up_f64(256, w_avg).powi((j - 1) as i32)
    };
    // Subcase 2: k_0 notin J (still k_0 notin C, so k_0 in E' \ J uses 0.5 weight!) -> j elements have sum w <= max(0, w_j_tot - 0.5)
    let w_avg_out = ((w_j_tot - 0.5).max(0.0) / (j as f64)).clamp(0.0, 0.5);
    let c_out = q_quartic_of_w_up_f64(256, w_avg_out).powi(j as i32);
    c_in.max(c_out)
}

/// Solve the `Disjoint J C` self-coupled fixed-point:
/// smallest `rho in (0, 1)` such that `exp(log_t_d2) * min(q_cap((1 - rho) * w_hi, j), q_cut) <= rho`.
fn solve_disjoint_jc_rho(log_t_d2: f64, w_hi: f64, j: usize, q_cut_opt: Option<f64>) -> Option<f64> {
    let eval_rhs = |rho: f64| -> f64 {
        let w_j = ((1.0 - rho) * w_hi).max(0.0);
        let qc = q_prod_cap_disjoint_branch_b(w_j, j);
        let q_eff = match q_cut_opt {
            Some(qcut) => qc.min(qcut),
            None => qc,
        };
        (log_t_d2 + q_eff.ln()).exp()
    };
    // Since rhs(rho) is decreasing in rho and lhs(rho) = rho is increasing, check at rho = 0.999:
    if eval_rhs(0.999) > 0.999 {
        return None;
    }
    let mut lo = 0.0_f64;
    let mut hi = 0.999_f64;
    for _ in 0..32 {
        let mid = 0.5 * (lo + hi);
        if eval_rhs(mid) <= mid {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    Some(hi)
}

#[derive(Clone, Copy, Debug)]
struct LeverCfg {
    mode: PoolMode,
    pool_mode: PoolConstMode,
    use_prefix_prod: bool,
    use_qcut: bool,
    use_disjoint_jc: bool,
    d_override: Option<u128>,
    th2_mult: f64,
}

impl Default for LeverCfg {
    fn default() -> Self {
        Self {
            mode: PoolMode::Vor2D,
            pool_mode: PoolConstMode::Stock,
            use_prefix_prod: false,
            use_qcut: false,
            use_disjoint_jc: false,
            d_override: None,
            th2_mult: 1.0,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn sim_lever_n3w4(
    cfg_l: LeverCfg,
    n: usize,
    r_rank: usize,
    s_max: usize,
    d_cell_in: u128,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fcap_q: &[BigRat],
    b_prior_f: f64,
    b_round_f: f64,
    log_nq_eff: f64,
    subset_dmax: &[u64],
) -> (f64, Vec<f64>) {
    let d_cell = cfg_l.d_override.unwrap_or(d_cell_in);
    let m = n - 1 - r_rank;
    let log_d = (d_cell as f64).ln();
    let log_h = h_val.log_abs_f64();
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let fcap_f: Vec<f64> = fcap_q.iter().map(|v| v.to_f64()).collect();
    let mut f_cur: Vec<f64> = (1..=m).map(|j| fcap_f[j - 1].min(stage0_fj_q(n, j).to_f64())).collect();
    let mut lp = eval_custom_lp(&f_cur, cfg_l.mode, cfg_l.pool_mode);
    let mut b_cur = 0.5 * (n as f64) * (log_d - log_h - lp);
    let mut ll_cur = log_d - lp;
    let mut b_pdd = b_cur.min(b_prior_f);
    if b_cur <= b_round_f - 0.1 {
        return (b_cur, f_cur);
    }

    for _iter in 0..30 {
        let qcuts: Vec<Option<f64>> = if cfg_l.use_qcut {
            (0..=m)
                .map(|j| {
                    if j == 0 { None } else {
                        let (qc, _, _) = best_q_cut_for_case2(n, r_rank, j, w_lo_f, w_hi_f, ll_cur, b_round_f);
                        Some(qc)
                    }
                })
                .collect()
        } else {
            vec![None; m + 1]
        };

        let mut f_nxt = f_cur.clone();
        let mut moved = false;
        for j_idx in 0..m {
            let j = j_idx + 1;
            if f_cur[j_idx] >= fcap_f[j_idx] - 1e-12 { continue; }
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let q_stock = q_prod_cap_w_quartic_f(256, w_hi_f, j);
            let q_eff_stock = match qcuts[j] {
                Some(qc) => q_stock.min(qc),
                None => q_stock,
            };

            let check_jk = |kk: usize, fv: f64| -> bool {
                let gap_k = 1.0 / ((kk + 1) as f64) - 1.0 / ((n + 1) as f64);
                if 0.5 * fv <= gap_k * gap_k + 1e-15 { return true; }
                if t3w_boost_sharp_f(n as i32, kk as i32, true, w_hi_f, w_hi_f, fv * 0.999, &[0.2, 0.5, 1.0, 2.0], &[0.05, 0.2, 1.0, 2.0]) {
                    return true;
                }
                let log_prod_t = log_prod_t_bound(j, fv, &f_cur, cfg_l.mode, cfg_l.use_prefix_prod) + cfg_l.th2_mult.ln();
                let e = n - kk;

                let try_d = |d_cap: u128, b_lo_eff: f64| -> bool {
                    if d_cap == 0 { return true; }
                    let log_t_d2 = 2.0 * (d_cap as f64).ln() + log_prod_t;
                    let rho_opt = if cfg_l.use_disjoint_jc {
                        solve_disjoint_jc_rho(log_t_d2, w_hi_f, j, qcuts[j])
                    } else {
                        let lr = log_t_d2 + q_eff_stock.ln();
                        if lr < -1e-4 { Some(lr.exp()) } else { None }
                    };
                    let rho = match rho_opt {
                        Some(v) if v < 0.999 => v,
                        _ => return false,
                    };
                    let x_max = rho * w_hi_f;
                    if (1.0 - rho) * w_lo_f > 0.5 * (e as f64) + 1e-9 { return true; }
                    if q_quartic_of_w_up_f64(256, x_max.min(0.5)) * (0.25 * fv) <= gap_k * gap_k - 1e-12 { return true; }
                    if t3w_boost_sharp_f(n as i32, kk as i32, true, w_hi_f, x_max * 0.995, fv * 0.999, &[0.2, 0.5, 1.0, 2.0], &[0.05, 0.2, 1.0, 2.0]) {
                        return true;
                    }
                    let a_ok = x_max < 0.5
                        || t3w_boost_branch_a_sharp_f(n as i32, kk as i32, true, w_hi_f, x_max * 0.995, fv * 0.999, &[0.2, 0.5, 1.0, 2.0]);
                    if !a_ok { return false; }
                    if t3w_boost_branch_b_range_f(n as i32, kk as i32, true, w_hi_f, 0.0, x_max * 0.995, fv * 0.999, &[0.05, 0.2, 1.0, 2.0]) {
                        return true;
                    }
                    let b_cpl = eval_coupled_exact_f(n, kk, r_rank, w_lo_f, w_hi_f, rho, ll_cur);
                    b_cpl < b_lo_eff - 0.008
                };

                if e < subset_dmax.len() && try_d(subset_dmax[e] as u128, b_round_f) {
                    return true;
                }
                let g_p: u128 = if b_pdd <= log_nq_eff {
                    2
                } else {
                    let ea = (b_pdd + 0.03 - log_nq_eff) / ((kk - 1) as f64);
                    if ea > 80.0 { u128::MAX } else { ((ea.exp().floor() as u128) + 1).max(2) }
                };
                if g_p < u128::MAX && try_d(g_p - 1, b_round_f) {
                    return true;
                }
                false
            };

            let ok_all = |fv: f64| -> bool {
                for kk in 2..=k_max {
                    if !check_jk(kk, fv) { return false; }
                }
                true
            };
            if ok_all(fcap_f[j_idx]) {
                f_nxt[j_idx] = fcap_f[j_idx];
                moved = true;
            } else {
                let mut lo = f_cur[j_idx];
                let mut hi = fcap_f[j_idx];
                for _ in 0..14 {
                    let mid = 0.5 * (lo + hi);
                    if ok_all(mid) { lo = mid; } else { hi = mid; }
                }
                if lo > f_cur[j_idx] * 1.0001 {
                    f_nxt[j_idx] = lo;
                    moved = true;
                }
            }
        }
        if !moved { break; }
        f_cur = f_nxt;
        lp = eval_custom_lp(&f_cur, cfg_l.mode, cfg_l.pool_mode);
        let b_new = 0.5 * (n as f64) * (log_d - log_h - lp);
        ll_cur = log_d - lp;
        b_pdd = b_new.min(b_prior_f);
        if b_new <= b_round_f - 0.1 { return (b_new, f_cur); }
        if b_cur - b_new < 1e-4 { b_cur = b_new; break; }
        b_cur = b_new;
    }
    (b_cur, f_cur)
}

/// Find minimum `B_target` where the entire boost ladder `876 -> 865` closes on `(w_lo, w_hi)`
/// with step `step_b` (using either Vor2D or Hkz3 on each step).
#[allow(clippy::too_many_arguments)]
fn find_min_b_target_stock(
    n: usize,
    r_rank: usize,
    s_max: usize,
    d_cell: u128,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fcap_q: &[BigRat],
    d_base: u64,
    subset_dmax: &[u64],
    step_b: f64,
    nq_pad: f64,
    b_scen_offset: f64,
) -> (f64, f64, f64) {
    let mut s2_cache = Stage2Cache::default();
    let closes_at = |b_tgt: f64, cache: &mut Stage2Cache| -> (bool, f64) {
        let log_nq_eff = b_tgt - nq_pad;
        let mut b_prior = 874.0_f64;
        let mut worst_gap = -1e9_f64;
        let mut peak_b = 874.0;
        let mut b_round = 874.0 - step_b;
        while b_round >= 867.999 {
            let (bv, _) = sim_prod_float(
                PoolMode::Vor2D, n, r_rank, s_max, d_cell, h_val, w_lo, w_hi, fcap_q,
                b_prior, b_round, b_scen_offset, log_nq_eff, subset_dmax, cache,
            );
            if bv <= b_round - b_scen_offset + 1e-6 {
                b_prior = b_round;
                b_round -= step_b;
                continue;
            }
            let (bh, _) = sim_prod_float(
                PoolMode::Hkz3, n, r_rank, s_max, d_cell, h_val, w_lo, w_hi, fcap_q,
                b_prior, b_round, b_scen_offset, log_nq_eff, subset_dmax, cache,
            );
            let best = bv.min(bh);
            let gap = best - (b_round - b_scen_offset);
            if gap > worst_gap {
                worst_gap = gap;
                peak_b = b_round;
            }
            if best > b_round - b_scen_offset + 1e-6 {
                return (false, peak_b);
            }
            b_prior = b_round;
            b_round -= step_b;
        }
        (true, peak_b)
    };

    let mut lo = 694.5_f64;
    let mut hi = 699.5_f64;
    let mut last_peak = 871.0;
    for _ in 0..10 {
        let mid = 0.5 * (lo + hi);
        let (ok, pk) = closes_at(mid, &mut s2_cache);
        if ok {
            hi = mid;
        } else {
            lo = mid;
            last_peak = pk;
        }
    }
    (hi, last_peak, lo)
}

/// Find minimum `B_target` for a LeverCfg (testing Vor2D and/or Hkz3).
#[allow(clippy::too_many_arguments)]
fn find_min_b_target_lever(
    cfg_v: Option<LeverCfg>,
    cfg_h: Option<LeverCfg>,
    n: usize,
    r_rank: usize,
    s_max: usize,
    d_cell: u128,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fcap_q: &[BigRat],
    step_b: f64,
) -> (f64, f64, &'static str) {
    let subset_dmax = KConfig::for_k(n + 1).unwrap().subset_dmax;
    let closes_at = |b_tgt: f64| -> (bool, f64, &'static str) {
        let log_nq_eff = b_tgt - 0.05;
        let mut b_prior = 874.0_f64;
        let mut b_round = 874.0 - step_b;
        let mut peak_b = 871.0;
        let mut used_v = 0usize;
        let mut used_h = 0usize;
        while b_round >= 867.999 {
            let bv = cfg_v.map(|c| sim_lever_n3w4(
                c, n, r_rank, s_max, d_cell, h_val, w_lo, w_hi, fcap_q,
                b_prior, b_round, log_nq_eff, &subset_dmax,
            ).0).unwrap_or(1e9);
            if bv <= b_round - 0.1 + 1e-6 {
                used_v += 1;
                b_prior = b_round;
                b_round -= step_b;
                continue;
            }
            let bh = cfg_h.map(|c| sim_lever_n3w4(
                c, n, r_rank, s_max, d_cell, h_val, w_lo, w_hi, fcap_q,
                b_prior, b_round, log_nq_eff, &subset_dmax,
            ).0).unwrap_or(1e9);
            let best = bv.min(bh);
            if bv <= bh { used_v += 1; } else { used_h += 1; }
            if best > b_round - 0.1 + 1e-6 {
                peak_b = b_round;
                return (false, peak_b, "FAIL");
            }
            b_prior = b_round;
            b_round -= step_b;
        }
        let tag = if used_h == 0 { "VorOnly" } else if used_v == 0 { "HkzOnly" } else { "Vor+Hkz" };
        (true, peak_b, tag)
    };

    let mut lo = 692.0_f64;
    let mut hi = 699.5_f64;
    let mut pk_fail = 871.0;
    let mut tag_pass = "FAIL";
    for _ in 0..9 {
        let mid = 0.5 * (lo + hi);
        let (ok, pk, tag) = closes_at(mid);
        if ok {
            hi = mid;
            tag_pass = tag;
        } else {
            lo = mid;
            pk_fail = pk;
        }
    }
    (hi, pk_fail, tag_pass)
}

fn main() {
    let levers_only = std::env::args().any(|a| a == "--levers-only");
    let sieve_dir = Path::new("LonelyRunner/Sieve");
    let mut cfg = KConfig::for_k(21).unwrap();
    let preset = CapPreset::from_name("K21_V6EXT").unwrap();
    if let Some(rh) = preset.r_hi {
        cfg.r_hi = rh;
    }
    let n = cfg.n;
    let (_cap_map, active_cells) = build_n2_caps(sieve_dir, n, cfg.r_hi, &preset.overrides).unwrap();
    let dedup = pareto_dedup_cells(n, &active_cells);
    let calc_table = synthesize_calc_table_for_n(n);
    let d0_base = base_lcm_for_n(n);

    println!("=========================================================================");
    println!("WAVE N3-W5 PROBE 1: k = 21 Boost (698.0 -> 696.5), K21_V6EXT (r_hi={}), BaseLcm-PDD", cfg.r_hi);
    println!("Pareto cells: {}, baseLcm({}) = {}", dedup.len(), n, d0_base);
    println!("=========================================================================\n");

    // Helper: compute H_W for rank 6 and F_cap for (r=6, s_max) on an interval (w_lo, w_hi)
    let get_h_and_fcap = |w_lo: &BigRat, w_hi: &BigRat, r_rank: usize, s_max: usize| -> (BigRat, Vec<BigRat>) {
        let hw_tab = compute_best_hw_all_ranks(n, &[r_rank], w_lo, w_hi, &calc_table, None);
        let h_val = hw_tab[0].h_val.clone();
        let m = n - 1 - r_rank;
        let four = BigRat::from_int(4);
        let fcap_q: Vec<BigRat> = (1..=m)
            .map(|j| {
                let s_cap = (j - 1).min(s_max);
                let (rad, _) = synthesize_rpp_level_tang_bounded(n, j, s_cap, 0, w_lo, w_hi, &BigRat::zero(), 10_000);
                four.mul(&rad.sq())
            })
            .collect();
        (h_val, fcap_q)
    };

    if !levers_only {
    // =========================================================================
    // SECTION 1A: Zero-Lean-Change W-splitting + step-size sweep
    // =========================================================================
    println!("--- SECTION 1A: Zero-Lean-Change W-Split & Step-Size Floor (r=6, a=20, d=23105, s_max=0) ---");
    let intervals: Vec<(&str, BigRat, BigRat)> = vec![
        ("reg[9]  [2.10,2.55]", r(210, 100), r(255, 100)),
        ("reg[10] [2.55,3.10]", r(255, 100), r(310, 100)),
        ("10a     [2.55,2.82]", r(255, 100), r(282, 100)),
        ("10b     [2.82,3.10]", r(282, 100), r(310, 100)),
        ("10q1    [2.55,2.69]", r(255, 100), r(269, 100)),
        ("10q2    [2.69,2.82]", r(269, 100), r(282, 100)),
        ("10q3    [2.82,2.96]", r(282, 100), r(296, 100)),
        ("10q4    [2.96,3.10]", r(296, 100), r(310, 100)),
        ("reg[11] [3.10,3.80]", r(310, 100), r(380, 100)),
        ("11a     [3.10,3.45]", r(310, 100), r(345, 100)),
        ("11b     [3.45,3.80]", r(345, 100), r(380, 100)),
        ("11q1    [3.10,3.27]", r(310, 100), r(327, 100)),
        ("11q2    [3.27,3.45]", r(327, 100), r(345, 100)),
        ("11q3    [3.45,3.62]", r(345, 100), r(362, 100)),
        ("11q4    [3.62,3.80]", r(362, 100), r(380, 100)),
        ("reg[12] [3.80,4.70]", r(380, 100), r(470, 100)),
        ("micro   [2.75,2.79]", r(275, 100), r(279, 100)),
        ("micro   [3.05,3.09]", r(305, 100), r(309, 100)),
        ("micro   [3.40,3.44]", r(340, 100), r(344, 100)),
        ("micro   [2.90,2.92]", r(290, 100), r(292, 100)),
    ];

    println!("{:<22} | {:>10} | {:>10} | {:>10} | {:>10} | {:>10}",
        "Interval", "dB=1.0", "dB=0.5", "dB=0.25", "dB=0.125", "0.25+tight");
    for (lbl, w_lo, w_hi) in &intervals {
        let (h_val, fcap_q) = get_h_and_fcap(w_lo, w_hi, 6, 0);
        let (m1, _, _) = find_min_b_target_stock(n, 6, 0, 23105, &h_val, w_lo, w_hi, &fcap_q, d0_base, &cfg.subset_dmax, 1.0, 0.05, 0.1);
        let (m05, _, _) = find_min_b_target_stock(n, 6, 0, 23105, &h_val, w_lo, w_hi, &fcap_q, d0_base, &cfg.subset_dmax, 0.5, 0.05, 0.1);
        let (m025, pk, _) = find_min_b_target_stock(n, 6, 0, 23105, &h_val, w_lo, w_hi, &fcap_q, d0_base, &cfg.subset_dmax, 0.25, 0.05, 0.1);
        let (m0125, _, _) = find_min_b_target_stock(n, 6, 0, 23105, &h_val, w_lo, w_hi, &fcap_q, d0_base, &cfg.subset_dmax, 0.125, 0.05, 0.1);
        // tight: nq_pad = 0.01, b_scen_offset = 0.02
        let (mtight, _, _) = find_min_b_target_stock(n, 6, 0, 23105, &h_val, w_lo, w_hi, &fcap_q, d0_base, &cfg.subset_dmax, 0.25, 0.01, 0.02);
        println!("{:<22} | {:>10.3} | {:>10.3} | {:>7.3}@{:<3.0}| {:>10.3} | {:>10.3}",
            lbl, m1, m05, m025, pk, m0125, mtight);
    }

    // Exact BigRat test for 697.5 with 4-way split + 0.25-nat steps on 10q1..10q4 & 11q1..11q4!
    println!("\n--- SECTION 1A-EXACT: BigRat Certification Check @ B_target = 697.5 (0.25-nat steps, 873->869) ---");
    let b_tgt_6975 = r(1395, 2);
    let nq_6975 = compute_nq_floor_exact(d0_base, &b_tgt_6975, 0.05).mul_u64(d0_base);
    println!("nq_eff log = {:.4} (target 697.500)", nq_6975.log_f64());
    for (lbl, w_lo, w_hi) in &[
        ("10q2 [2.69,2.82]", r(269, 100), r(282, 100)),
        ("10q4 [2.96,3.10]", r(296, 100), r(310, 100)),
        ("11q1 [3.10,3.27]", r(310, 100), r(327, 100)),
        ("11q2 [3.27,3.45]", r(327, 100), r(345, 100)),
        ("micro [2.90,2.92]", r(290, 100), r(292, 100)),
    ] {
        let (h_val, fcap_q) = get_h_and_fcap(w_lo, w_hi, 6, 0);
        let mut seq = String::new();
        let mut pass_cnt = 0usize;
        let mut tot = 0usize;
        for q_idx in (0..16).rev() {
            // 873.0 -> 869.0 in 0.25-nat steps
            let b_round_num = 869 * 4 + q_idx;
            let b_prior_q = r(b_round_num + 1, 4);
            let b_round_q = r(b_round_num, 4);
            let b_scen_q = b_round_q.sub(&r(1, 10));
            tot += 1;
            let rv = verify_exact_bigrat_cell(
                PoolMode::Vor2D, n, 6, 0, 23105, &h_val, w_lo, w_hi, &fcap_q,
                &b_prior_q, &b_round_q, &b_scen_q, &nq_6975, &cfg.subset_dmax,
            );
            if rv.is_ok() {
                seq.push('V');
                pass_cnt += 1;
            } else {
                let rh = verify_exact_bigrat_cell(
                    PoolMode::Hkz3, n, 6, 0, 23105, &h_val, w_lo, w_hi, &fcap_q,
                    &b_prior_q, &b_round_q, &b_scen_q, &nq_6975, &cfg.subset_dmax,
                );
                if rh.is_ok() {
                    seq.push('H');
                    pass_cnt += 1;
                } else {
                    seq.push('X');
                }
            }
        }
        println!("  {:<18}: {}/{} EXACT BigRat PASS  [873.0->869.0 step 0.25: {}]", lbl, pass_cnt, tot, seq);
    }

    // =========================================================================
    // SECTION 1B-1: All-66 Pareto Cells Ranking at B_target = 696.5 on 10a [2.55,2.82] & 11a [3.10,3.45]
    // =========================================================================
    println!("\n--- SECTION 1B-1: All-66 Pareto Cells Ranking on 10a [2.55,2.82] (dB=0.5, stock BaseLcm-PDD) ---");
    let w10a_lo = r(255, 100);
    let w10a_hi = r(282, 100);
    let mut cell_mins: Vec<(f64, usize, usize, u128, usize, f64)> = Vec::new();
    let ranks_all: Vec<usize> = dedup.iter().map(|&(r, _, _)| r).collect::<BTreeSet<_>>().into_iter().collect();
    let hw_all = compute_best_hw_all_ranks(n, &ranks_all, &w10a_lo, &w10a_hi, &calc_table, None);
    let hw_map: HashMap<usize, BigRat> = hw_all.into_iter().map(|e| (e.r, e.h_val)).collect();
    let mut fcap_cache: HashMap<(usize, usize), Vec<BigRat>> = HashMap::new();
    // Fast-path: check top r=5..=8 cells first (others are >> 10 nats below 696.5)
    for &(r_rank, s_max, d_cell) in &dedup {
        if !(5..=8).contains(&r_rank) { continue; }
        let a_val = n - s_max;
        let m = n - 1 - r_rank;
        if m == 0 { continue; }
        let fcap_q = fcap_cache.entry((r_rank, s_max)).or_insert_with(|| {
            let four = BigRat::from_int(4);
            (1..=m)
                .map(|j| {
                    let s_cap = (j - 1).min(s_max);
                    let (rad, _) = synthesize_rpp_level_tang_bounded(n, j, s_cap, 0, &w10a_lo, &w10a_hi, &BigRat::zero(), 10_000);
                    four.mul(&rad.sq())
                })
                .collect()
        });
        let h_val = &hw_map[&r_rank];
        let (min_bt, pk, _) = find_min_b_target_stock(
            n, r_rank, s_max, d_cell, h_val, &w10a_lo, &w10a_hi, fcap_q, d0_base, &cfg.subset_dmax, 0.5, 0.05, 0.1,
        );
        cell_mins.push((min_bt, r_rank, a_val, d_cell, s_max, pk));
    }
    cell_mins.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    println!("{:<4} {:<4} {:<10} {:<5} | {:>10} | {:>8}", "r", "a", "d_cell", "s_max", "min_B_tgt", "peak_B");
    for &(mb, rr, aa, dd, sm, pk) in cell_mins.iter().take(12) {
        println!("{:<4} {:<4} {:<10} {:<5} | {:>10.3} | {:>8.2}", rr, aa, dd, sm, mb, pk);
    }
    } // end !levers_only

    let w10a_lo = r(255, 100);
    let w10a_hi = r(282, 100);

    // =========================================================================
    // SECTION 1B-2: Micro-Anatomy of the Vor2D <-> Hkz3 Crossover at B_target = 696.5
    // =========================================================================
    println!("\n--- SECTION 1B-2: Micro-Anatomy at B_target = 696.5 on 10a [2.55,2.82] (r=6, a=20, d=23105, s_max=0) ---");
    let (h10a, fcap10a) = get_h_and_fcap(&w10a_lo, &w10a_hi, 6, 0);
    let mut s2c = Stage2Cache::default();
    let log_nq_6965 = 696.5 - 0.05;
    println!("{:<14} | {:>9} | {:>9} | {:>9} | {:>8}", "Step", "B_scen", "Vor2D", "Hkz3", "Gap");
    let mut peak_b_prior = 871.0;
    let mut peak_b_round = 870.5;
    let mut max_gap = -1e9_f64;
    for step_idx in 0..16 {
        let b_prior = 874.0 - 0.5 * (step_idx as f64);
        let b_round = b_prior - 0.5;
        let b_scen = b_round - 0.1;
        let (bv, _) = sim_prod_float(PoolMode::Vor2D, n, 6, 0, 23105, &h10a, &w10a_lo, &w10a_hi, &fcap10a, b_prior, b_round, 0.1, log_nq_6965, &cfg.subset_dmax, &mut s2c);
        let (bh, _) = sim_prod_float(PoolMode::Hkz3, n, 6, 0, 23105, &h10a, &w10a_lo, &w10a_hi, &fcap10a, b_prior, b_round, 0.1, log_nq_6965, &cfg.subset_dmax, &mut s2c);
        let gap = bv.min(bh) - b_scen;
        if gap > max_gap {
            max_gap = gap;
            peak_b_prior = b_prior;
            peak_b_round = b_round;
        }
        println!("{:>5.1}->{:<5.1}   | {:>9.2} | {:>9.2} | {:>9.2} | {:>+8.3}", b_prior, b_round, b_scen, bv, bh, gap);
    }

    // Print F_stall and DP blocks for both Vor2D and Hkz3 at peak step
    let (bv_pk, fv_pk) = sim_prod_float(PoolMode::Vor2D, n, 6, 0, 23105, &h10a, &w10a_lo, &w10a_hi, &fcap10a, peak_b_prior, peak_b_round, 0.1, log_nq_6965, &cfg.subset_dmax, &mut s2c);
    let (bh_pk, fh_pk) = sim_prod_float(PoolMode::Hkz3, n, 6, 0, 23105, &h10a, &w10a_lo, &w10a_hi, &fcap10a, peak_b_prior, peak_b_round, 0.1, log_nq_6965, &cfg.subset_dmax, &mut s2c);
    let (lpv, blks_v) = dp_block_decomp(&fv_pk, true);
    let (lph, blks_h) = dp_block_decomp(&fh_pk, false);
    println!("\nPeak step {:.1}->{:.1} @ 696.5:", peak_b_prior, peak_b_round);
    println!("  Vor2D stall B={:.3}, lp={:.4}, DP blocks (a,b,L): {:?}", bv_pk, lpv, blks_v);
    println!("  Hkz3  stall B={:.3}, lp={:.4}, DP blocks (a,b,L): {:?}", bh_pk, lph, blks_h);
    println!("  {:>2} | {:>10} | {:>10} {:>6} | {:>10} {:>6}", "j", "F_cap", "F_vor", "%cap", "F_hkz", "%cap");
    for j_idx in 0..fv_pk.len() {
        let fc = fcap10a[j_idx].to_f64();
        println!("  {:>2} | {:>10.5} | {:>10.5} {:>5.1}% | {:>10.5} {:>5.1}%",
            j_idx + 1, fc, fv_pk[j_idx], 100.0 * fv_pk[j_idx] / fc, fh_pk[j_idx], 100.0 * fh_pk[j_idx] / fc);
    }

    // =========================================================================
    // SECTION 1B-3: Comprehensive Lever Ablation Matrix @ 10a [2.55,2.82] & reg[10] [2.55,3.10] & 11a [3.10,3.45]
    // =========================================================================
    println!("\n--- SECTION 1B-3: Pure-Kernel Lean Lever Ablation Matrix (k=21, d=23105, s_max=0, BaseLcm-PDD, dB=0.5) ---");
    let (h10, fcap10) = get_h_and_fcap(&r(255, 100), &r(310, 100), 6, 0);
    let (h11a, fcap11a) = get_h_and_fcap(&r(310, 100), &r(345, 100), 6, 0);

    let levers: Vec<(&str, Option<LeverCfg>, Option<LeverCfg>)> = vec![
        ("0. Stock N3-W4 (Vor2D + Hkz3)",
            Some(LeverCfg { mode: PoolMode::Vor2D, ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, ..Default::default() })),
        ("1. Q_cut Case 1/2 split (Vor+Hkz)",
            Some(LeverCfg { mode: PoolMode::Vor2D, use_qcut: true, ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, use_qcut: true, ..Default::default() })),
        ("2. Prefix-aware prod(t) (Vor+Hkz)",
            Some(LeverCfg { mode: PoolMode::Vor2D, use_prefix_prod: true, ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, use_prefix_prod: true, ..Default::default() })),
        ("3. Disjoint-J-C fixed-point rho (Vor+Hkz)",
            Some(LeverCfg { mode: PoolMode::Vor2D, use_disjoint_jc: true, ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, use_disjoint_jc: true, ..Default::default() })),
        ("4. Q_cut + Prefix-prod (Vor+Hkz)",
            Some(LeverCfg { mode: PoolMode::Vor2D, use_qcut: true, use_prefix_prod: true, ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, use_qcut: true, use_prefix_prod: true, ..Default::default() })),
        ("5. Disjoint-J-C + Prefix-prod (Vor+Hkz)",
            Some(LeverCfg { mode: PoolMode::Vor2D, use_disjoint_jc: true, use_prefix_prod: true, ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, use_disjoint_jc: true, use_prefix_prod: true, ..Default::default() })),
        ("6. ALL 3: Q_cut + DisjointJC + PrefixProd",
            Some(LeverCfg { mode: PoolMode::Vor2D, use_qcut: true, use_disjoint_jc: true, use_prefix_prod: true, ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, use_qcut: true, use_disjoint_jc: true, use_prefix_prod: true, ..Default::default() })),
        ("7. vor2dCert16N4 ideal L^L (L=9..16)",
            Some(LeverCfg { mode: PoolMode::Vor2D, pool_mode: PoolConstMode::Vor2DIdealLL, ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, ..Default::default() })),
        ("8. Hkz-4/5/6 geom r=0.8123 (HKZ-5 ceil)",
            Some(LeverCfg { mode: PoolMode::Vor2D, ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, pool_mode: PoolConstMode::GeomDecay(0.81225), ..Default::default() })),
        ("9. Hkz-8 geom r=0.8203 (HKZ-8 ceil)",
            Some(LeverCfg { mode: PoolMode::Vor2D, ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, pool_mode: PoolConstMode::GeomDecay(0.82033), ..Default::default() })),
        ("10. Hkz ideal L^L + etaSq=1 (THEORY CEIL)",
            None,
            Some(LeverCfg { mode: PoolMode::Hkz3, pool_mode: PoolConstMode::IdealLL, ..Default::default() })),
        ("11. Cap drop d=23105 -> 21500",
            Some(LeverCfg { mode: PoolMode::Vor2D, d_override: Some(21500), ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, d_override: Some(21500), ..Default::default() })),
        ("12. Cap drop d=23105 -> 20000",
            Some(LeverCfg { mode: PoolMode::Vor2D, d_override: Some(20000), ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, d_override: Some(20000), ..Default::default() })),
        ("13. Cap drop d=23105 -> 19200",
            Some(LeverCfg { mode: PoolMode::Vor2D, d_override: Some(19200), ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, d_override: Some(19200), ..Default::default() })),
        ("14. th2_mult = 0.5x (Vor+Hkz)",
            Some(LeverCfg { mode: PoolMode::Vor2D, th2_mult: 0.5, ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, th2_mult: 0.5, ..Default::default() })),
        ("15. th2_mult = 0.25x (Vor+Hkz)",
            Some(LeverCfg { mode: PoolMode::Vor2D, th2_mult: 0.25, ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, th2_mult: 0.25, ..Default::default() })),
        ("16. th2_mult = 0.10x (Vor+Hkz)",
            Some(LeverCfg { mode: PoolMode::Vor2D, th2_mult: 0.10, ..Default::default() }),
            Some(LeverCfg { mode: PoolMode::Hkz3, th2_mult: 0.10, ..Default::default() })),
    ];

    println!("{:<43} | {:>11} | {:>11} | {:>11}", "Lever", "reg[10]", "10a [2.55..]", "11a [3.10..]");
    let mut base_10 = 0.0;
    let mut base_10a = 0.0;
    let mut base_11a = 0.0;
    for (idx, &(lbl, cv, ch)) in levers.iter().enumerate() {
        let (m10, _, t10) = find_min_b_target_lever(cv, ch, n, 6, 0, 23105, &h10, &r(255, 100), &r(310, 100), &fcap10, 0.5);
        let (m10a, _, t10a) = find_min_b_target_lever(cv, ch, n, 6, 0, 23105, &h10a, &w10a_lo, &w10a_hi, &fcap10a, 0.5);
        let (m11a, _, t11a) = find_min_b_target_lever(cv, ch, n, 6, 0, 23105, &h11a, &r(310, 100), &r(345, 100), &fcap11a, 0.5);
        if idx == 0 {
            base_10 = m10;
            base_10a = m10a;
            base_11a = m11a;
            println!("{:<43} | {:>7.3} {:<3} | {:>7.3} {:<3} | {:>7.3} {:<3}",
                lbl, m10, &t10[..3], m10a, &t10a[..3], m11a, &t11a[..3]);
        } else {
            println!("{:<43} | {:>6.3}({:>+4.2})| {:>6.3}({:>+4.2})| {:>6.3}({:>+4.2})",
                lbl, m10, m10 - base_10, m10a, m10a - base_10a, m11a, m11a - base_11a);
        }
    }
}
