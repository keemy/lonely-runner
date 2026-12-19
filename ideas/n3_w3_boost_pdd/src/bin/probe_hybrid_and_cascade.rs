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
use crate::caps::KConfig;
use crate::hw_rpp::{
    build_stage_row_mode, compute_best_hw_all_ranks, eval_pooling_log_plast_mode, stage0_fj_q,
    synthesize_calc_table_for_n, synthesize_rpp_level_tang_bounded, HKZ3_CERT_DEN16,
    HKZ3_CERT_NUM16, VOR2D_CERT16_N3,
};
use crate::qmath::{
    check_t3w_fj_closed, q_prod_cap_w_quartic_f, q_quartic_of_w_up_f64,
    t3w_boost_branch_a_sharp_f, t3w_boost_branch_b_range_f, t3w_boost_sharp_f,
};
use crate::stage2::{pdd_loss_log, synthesize_stage2_witness_n3, Stage2Cache};
use crate::types::PoolMode;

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

fn pav_geom_rho_f64(fs: &[f64], rho: f64) -> Vec<f64> {
    let m = fs.len();
    let mut w = vec![0.0_f64; m + 1];
    w[0] = 0.0;
    for j in 1..=m {
        w[j] = if j == 1 { 1.0 } else { w[j - 1] + rho.powi((j - 1) as i32) };
    }
    let mut hull: Vec<(usize, f64)> = vec![(0, 0.0)];
    for i in 1..=m {
        let yi = fs[i - 1];
        while hull.len() >= 2 {
            let (i1, y1) = hull[hull.len() - 2];
            let (i2, y2) = hull[hull.len() - 1];
            if (y2 - y1) * (w[i] - w[i1]) >= (yi - y1) * (w[i2] - w[i1]) {
                hull.pop();
            } else {
                break;
            }
        }
        hull.push((i, yi));
    }
    let mut g = vec![0.0_f64; m];
    for seg in hull.windows(2) {
        let (a, ya) = seg[0];
        let (b, yb) = seg[1];
        let slope = (yb - ya) / (w[b] - w[a]);
        for i in (a + 1)..=b {
            g[i - 1] = ya + slope * (w[i] - w[a]);
        }
    }
    g
}

/// 100% SOUND Hybrid pooling `lp`:
/// `T_hyb(k_vor, j) = dpVor(0..j-1)` for `j <= k_vor`, `dpVor(0..k_vor-1) + sum_{i=k_vor..j-1} t_i` for `j > k_vor`.
/// For any block `[a, b]` (0-indexed inclusive, length `b - a + 1`):
/// - If `b + 1 <= k_vor`: block cost <= `dpVor(a..b)`, so `C = VOR2D_CERT16_N3[length]`.
/// - Otherwise (`b + 1 > k_vor`): block cost <= `sum(a..b)`, so `C = HKZ3_CERT[length]`.
/// Uses EXACT `MIN` over `a <= b` and PAV smoothing identical to `eval_pooling_log_plast_mode`!
fn eval_hybrid_lp_exact(fs_raw: &[f64], k_vor: usize) -> f64 {
    let m = fs_raw.len();
    let mut cands: Vec<Vec<f64>> = Vec::with_capacity(7);
    cands.push(fs_raw.to_vec());
    for &rho in &[1.0, 0.98, 0.95, 0.90, 0.85, 0.793] {
        let g = pav_geom_rho_f64(fs_raw, rho);
        cands.push((0..m).map(|j| fs_raw[j].min(g[j])).collect());
    }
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
        if !ok { continue; }
        for b in 0..m {
            let mut best_b = 1e18_f64;
            for a in 0..=b {
                let prev_f = if a > 0 { cand[a - 1] } else { 0.0 };
                let prev_lp = if a > 0 { log_ps[a - 1] } else { 0.0 };
                let length = b - a + 1;
                let use_vor_blk = (b + 1) <= k_vor;
                let log_c = if use_vor_blk {
                    (VOR2D_CERT16_N3[length] as f64).ln()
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

/// 100% SOUND Suffix-Hybrid pooling `lp`:
/// `T_suf(k_bab, j) = sum_{i < j} t_i` for `j <= k_bab`, `sum_{i < k_bab} t_i + dpVor(k_bab..j-1)` for `j > k_bab`.
/// - For `a >= k_bab`: block cost <= `dpVor(a..b)`, so `C = VOR2D_CERT16_N3[length]`.
/// - Otherwise (`a < k_bab`): block cost <= `sum(a..b)`, so `C = HKZ3_CERT[length]`.
/// And for `prod(t_0..t_{j-1})`: `eta_log(j) = floor(max(0, j - k_bab) / 2) * ln(27/16)`!
fn eval_suffix_hybrid_lp_exact(fs_raw: &[f64], k_bab: usize) -> f64 {
    let m = fs_raw.len();
    let mut cands: Vec<Vec<f64>> = Vec::with_capacity(7);
    cands.push(fs_raw.to_vec());
    for &rho in &[1.0, 0.98, 0.95, 0.90, 0.85, 0.793] {
        let g = pav_geom_rho_f64(fs_raw, rho);
        cands.push((0..m).map(|j| fs_raw[j].min(g[j])).collect());
    }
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
        if !ok { continue; }
        for b in 0..m {
            let mut best_b = 1e18_f64;
            for a in 0..=b {
                let prev_f = if a > 0 { cand[a - 1] } else { 0.0 };
                let prev_lp = if a > 0 { log_ps[a - 1] } else { 0.0 };
                let length = b - a + 1;
                let use_vor_blk = a >= k_bab;
                let log_c = if use_vor_blk {
                    (VOR2D_CERT16_N3[length] as f64).ln()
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

fn eval_min_mout_general(n: usize, mu: f64) -> (f64, f64) {
    let nf = n as f64;
    let t_in = if mu <= 0.0 || mu * 3.75 <= 8.0 {
        1.0
    } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..50 {
            let mid = 0.5 * (lo + hi);
            let m8 = mid.powi(8);
            let op = 1.0 + mid;
            if mu * m8 * (8.0 + 7.0 * mid) / (op * op) <= 8.0 { lo = mid; } else { hi = mid; }
        }
        0.5 * (lo + hi)
    };
    let lmi = 8.0 * t_in.ln() - mu * t_in.powi(8) / (1.0 + t_in);
    let nm8 = (n - 8) as f64;
    let t_out = if nm8 + mu * 7.5 <= 8.0 {
        1.0
    } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..50 {
            let mid = 0.5 * (lo + hi);
            let m8 = mid.powi(8);
            if nm8 * mid + mu * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 { lo = mid; } else { hi = mid; }
        }
        0.5 * (lo + hi)
    };
    let lmo = 8.0 * t_out.ln() - nf * (1.0 + t_out).ln() - mu * t_out.powi(8) / (1.0 + t_out);
    (lmi, lmo)
}

fn eval_coupled_exact_f(n: usize, k: usize, r: usize, w_lo: f64, w_hi: f64, rho: f64, ll_cur: f64) -> f64 {
    let e = n - k;
    let nf = n as f64;
    let lw_lo = w_lo.ln();
    let lw_hi = w_hi.ln();
    let n_log2 = nf * std::f64::consts::LN_2;
    let rc_lo = r.saturating_sub(e);
    let rc_hi = r.min(k);
    let mu_c_opt = (k as f64) / (rho * 0.5 * (w_lo + w_hi)).max(1e-36);
    let mut c_grid = vec![0.0];
    for &fac in &[0.06, 0.12, 0.22, 0.35, 0.50, 0.70, 0.85, 1.0, 1.25, 1.60, 2.20] {
        c_grid.push(mu_c_opt * fac);
    }
    let e_grid = [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0];
    for &x in &e_grid { c_grid.push(x); }
    let c_vals: Vec<(f64, f64, f64)> = c_grid.into_iter().map(|m| { let (a, b) = eval_min_mout_general(n, m); (m, a, b) }).collect();
    let e_vals: Vec<(f64, f64, f64)> = e_grid.iter().map(|&m| { let (a, b) = eval_min_mout_general(n, m); (m, a, b) }).collect();
    let mut best = f64::INFINITY;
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
            if worst_rc < best { best = worst_rc; }
        }
    }
    0.5 * (best + nf * ll_cur)
}

#[derive(Clone, Copy)]
enum HybKind {
    PrefixVor(usize), // Vor2D on 0..k_vor, Babai on k_vor..m
    SuffixVor(usize), // Babai on 0..k_bab, Vor2D on k_bab..m
}

#[allow(clippy::too_many_arguments)]
fn sim_hybrid_exact(
    kind: HybKind,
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
) -> f64 {
    let m = n - 1 - r;
    let log_d = (d_cell as f64).ln();
    let log_h = h_val.log_abs_f64();
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let fcap_f: Vec<f64> = fcap_q.iter().map(|v| v.to_f64()).collect();
    let mut f_cur: Vec<f64> = (1..=m).map(|j| fcap_f[j - 1].min(stage0_fj_q(n, j).to_f64())).collect();
    let eval_lp = |fs: &[f64]| -> f64 {
        match kind {
            HybKind::PrefixVor(kv) => eval_hybrid_lp_exact(fs, kv),
            HybKind::SuffixVor(kb) => eval_suffix_hybrid_lp_exact(fs, kb),
        }
    };
    let eta_log = |j: usize| -> f64 {
        let pairs = match kind {
            HybKind::PrefixVor(kv) => j.min(kv) / 2,
            HybKind::SuffixVor(kb) => j.saturating_sub(kb) / 2,
        };
        (pairs as f64) * (27.0_f64 / 16.0).ln()
    };

    let mut lp = eval_lp(&f_cur);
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
            let log_qpc = q_prod_cap_w_quartic_f(256, w_hi_f, j).ln();
            let el = eta_log(j);

            let ok_f = |fv: f64| -> bool {
                for kk in (2..=k_max).rev() {
                    let gap_k = 1.0 / ((kk + 1) as f64) - 1.0 / ((n + 1) as f64);
                    if 0.5 * fv <= gap_k * gap_k + 1e-15 { continue; }
                    if t3w_boost_sharp_f(n as i32, kk as i32, true, w_hi_f, w_hi_f, fv * 0.999, &[0.2, 0.5, 1.0, 2.0], &[0.05, 0.2, 1.0, 2.0]) {
                        continue;
                    }
                    let log_th2 = log_qpc + el + (j as f64) * (fv / (j as f64)).ln();
                    let e = n - kk;
                    let try_d = |d_cap: u128| -> bool {
                        let log_rho = 2.0 * (d_cap as f64).ln() + log_th2;
                        if log_rho >= 0.0 { return false; }
                        let rho = log_rho.exp();
                        let x_max = rho * w_hi_f;
                        if (1.0 - rho) * w_lo_f > 0.5 * (e as f64) + 1e-9 { return true; }
                        if q_quartic_of_w_up_f64(256, x_max.min(0.5)) * (0.25 * fv) <= gap_k * gap_k - 1e-12 { return true; }
                        if t3w_boost_sharp_f(n as i32, kk as i32, true, w_hi_f, x_max * 0.995, fv * 0.999, &[0.2, 0.5, 1.0, 2.0], &[0.05, 0.2, 1.0, 2.0]) {
                            return true;
                        }
                        let a_ok = x_max < 0.5 || t3w_boost_branch_a_sharp_f(n as i32, kk as i32, true, w_hi_f, x_max * 0.995, fv * 0.999, &[0.2, 0.5, 1.0, 2.0]);
                        if !a_ok { return false; }
                        if t3w_boost_branch_b_range_f(n as i32, kk as i32, true, w_hi_f, 0.0, x_max * 0.995, fv * 0.999, &[0.05, 0.2, 1.0, 2.0]) {
                            return true;
                        }
                        eval_coupled_exact_f(n, kk, r, w_lo_f, w_hi_f, rho, ll_cur) < b_round_f - 0.005
                    };
                    if e < subset_dmax.len() && try_d(subset_dmax[e] as u128) { continue; }
                    let log_neff = log_nq_f + log_d_base - pdd_losses[kk];
                    let g_p: u128 = if b_pdd <= log_neff { 2 } else {
                        let ea = (b_pdd + 0.03 - log_neff) / ((kk - 1) as f64);
                        if ea > 80.0 { u128::MAX } else { ((ea.exp().floor() as u128) + 1).max(2) }
                    };
                    if g_p >= 2 && g_p < u128::MAX && try_d(g_p - 1) { continue; }
                    return false;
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
        lp = eval_lp(&f_cur);
        b_cur = 0.5 * (n as f64) * (log_d - log_h - lp);
        ll_cur = ll_cur.min(log_d - lp);
        b_pdd = b_pdd.min(b_cur);
        if b_cur <= b_round_f - 0.1 { break; }
        if prev_b - b_cur < 0.002 { break; }
    }
    b_cur
}

/// Test a TRUE telescoping WTailLayerN3 cascade (with exact BigRat certificates!)
/// using `cuts = [(s_t, w_0), (s_t, w_1), ..., (s_t, w_L)]`.
fn test_telescoping_cascade(
    label: &str,
    k_val: usize,
    d512: bool,
    b_target: BigRat,
    b_prior: BigRat,
    b_round: BigRat,
    w_lo: BigRat,
    w_hi: BigRat,
    r_rank: usize,
    d_cell: u64,
    s_max: usize,
    cuts: &[(usize, BigRat)],
) {
    println!("\n=== TRUE TELESCOPING CASCADE (EXACT BigRat): {} ===", label);
    let mut cfg = KConfig::for_k(k_val).unwrap();
    if d512 {
        cfg.d_base = 7_449_361_920;
        cfg.facs[0] = (2, 9);
    }
    let n = cfg.n;
    let calc = synthesize_calc_table_for_n(n);
    let n_q = compute_nq_floor_exact(cfg.d_base, &b_target);
    let b_scen = b_round.sub(&BigRat::from_i128(1, 10));
    let four = BigRat::from_int(4);
    let m = n - 1 - r_rank;

    let run_layer = |tail_le: Option<(usize, &BigRat)>, ge_list: &[(usize, BigRat)]| -> (f64, PoolMode, bool) {
        let hw = compute_best_hw_all_ranks(n, &[r_rank], &w_lo, &w_hi, &calc, tail_le);
        let h_val = &hw[0].h_val;
        let (s_head, w_head) = ge_list.first().map(|(a, b)| (*a, b.clone())).unwrap_or((0, BigRat::zero()));
        let fcap_q: Vec<BigRat> = (1..=m)
            .map(|j| {
                let s_cap = (j - 1).min(s_max);
                let r_den = if j <= 3 { 100_000 } else { 10_000 };
                let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, s_cap, s_head, &w_lo, &w_hi, &w_head, r_den);
                four.mul(&rr.sq())
            })
            .collect();
        let x_q = BigRat::from_int((4 * n * n) as i128).mul(&BigRat::from_int(d_cell as i128)).div(h_val);
        let f0_q: Vec<BigRat> = (1..=m).map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j))).collect();

        let mut best_b = 1e9_f64;
        let mut best_mode = PoolMode::Vor2D;
        for mode in [PoolMode::Vor2D, PoolMode::Hkz3] {
            let mut curr = build_stage_row_mode(mode, n, r_rank, d_cell, &x_q, &f0_q, Some(&b_scen), true).unwrap();
            if &curr.b_stage <= &b_scen {
                return (curr.b_stage.to_f64(), mode, true);
            }
            let mut s2_cache = Stage2Cache::default();
            for _ in 0..16 {
                let p_prev = curr.row.ps_nat[m - 1].clone();
                let b0 = b_prior.clone().min(curr.b_stage.clone());
                let mut next_fs = curr.row.fs.clone();
                let mut progressed = false;
                for j_idx in 0..m {
                    let j = j_idx + 1;
                    let f_prev = &curr.row.fs[j_idx];
                    let f_cap = &fcap_q[j_idx];
                    if f_prev >= f_cap { continue; }
                    let k_max = if s_max < j { n - j - 1 } else { n - j };
                    let try_exact = |cand_q: &BigRat, cache: &mut Stage2Cache| -> bool {
                        for k_sz in (2..=k_max).rev() {
                            if check_t3w_fj_closed(n as i32, k_sz as i32, cand_q) { continue; }
                            if synthesize_stage2_witness_n3(
                                mode, n, k_sz, r_rank, m, j, d_cell, &p_prev, &w_lo, &w_hi, cand_q,
                                &b0, &b_round, &n_q, &cfg.facs, tail_le, ge_list, &cfg.subset_dmax,
                                true, true, cache,
                            ).is_none() {
                                return false;
                            }
                        }
                        true
                    };
                    if try_exact(f_cap, &mut s2_cache) {
                        next_fs[j_idx] = f_cap.clone();
                        progressed = true;
                    } else {
                        let mut lo_f = f_prev.to_f64();
                        let mut hi_f = f_cap.to_f64();
                        let mut best_q = None;
                        for _ in 0..9 {
                            let mid_f = 0.5 * (lo_f + hi_f);
                            let mq = BigRat::from_f64_floor(mid_f, 1_000_000).min(f_cap.clone());
                            if &mq > f_prev && try_exact(&mq, &mut s2_cache) {
                                lo_f = mid_f;
                                best_q = Some(mq);
                            } else {
                                hi_f = mid_f;
                            }
                        }
                        if let Some(q) = best_q {
                            next_fs[j_idx] = q;
                            progressed = true;
                        }
                    }
                }
                if !progressed { break; }
                let prev_b = curr.b_stage.to_f64();
                curr = build_stage_row_mode(mode, n, r_rank, d_cell, &x_q, &next_fs, Some(&b_scen), true).unwrap();
                if &curr.b_stage <= &b_scen {
                    return (curr.b_stage.to_f64(), mode, true);
                }
                if prev_b - curr.b_stage.to_f64() < 0.01 { break; }
            }
            if curr.b_stage.to_f64() < best_b {
                best_b = curr.b_stage.to_f64();
                best_mode = mode;
            }
        }
        (best_b, best_mode, false)
    };

    let mut ge_accum: Vec<(usize, BigRat)> = Vec::new();
    for (idx, (s_t, w_cut)) in cuts.iter().enumerate() {
        let (b, mode, ok) = run_layer(Some((*s_t, w_cut)), &ge_accum);
        println!(
            "  Layer {:>2}: tailLe(s={}, w={}) with {} ge => B={:.3} ({:?}) {}",
            idx, s_t, w_cut, ge_accum.len(), b, mode, if ok { "PASS" } else { "FAIL" }
        );
        if ok {
            ge_accum.insert(0, (*s_t, w_cut.clone()));
            let (bt, mt, okt) = run_layer(None, &ge_accum);
            println!(
                "    -> Terminal check with {} ge => B={:.3} ({:?}) {}",
                ge_accum.len(), bt, mt, if okt { "CASCADE COMPLETE (PASS)!" } else { "not yet" }
            );
            if okt { return; }
        }
    }
}

fn main() {
    let r = |a: i128, b: i128| BigRat::from_i128(a, b);
    let four = BigRat::from_int(4);

    // 1. Verify eval_hybrid_lp_exact(fs, m) == eval_pooling_log_plast_mode(fs, true, true)
    //    and eval_hybrid_lp_exact(fs, 0) == eval_pooling_log_plast_mode(fs, false, true)!
    {
        let fs = vec![0.000248, 0.000890, 0.001761, 0.002101, 0.002926, 0.003093, 0.004773, 0.006836, 0.009405, 0.013730, 0.014580, 0.020800, 0.020800];
        let v_ref = eval_pooling_log_plast_mode(&fs, true, true);
        let h_ref = eval_pooling_log_plast_mode(&fs, false, true);
        let v_hyb = eval_hybrid_lp_exact(&fs, fs.len());
        let h_hyb = eval_hybrid_lp_exact(&fs, 0);
        let v_suf = eval_suffix_hybrid_lp_exact(&fs, 0);
        let h_suf = eval_suffix_hybrid_lp_exact(&fs, fs.len());
        println!(
            "SANITY CHECK: Vor2D ref={:.6} vs hyb(m)={:.6} vs suf(0)={:.6} | Hkz3 ref={:.6} vs hyb(0)={:.6} vs suf(m)={:.6}",
            v_ref, v_hyb, v_suf, h_ref, h_hyb, h_suf
        );
        assert!((v_ref - v_hyb).abs() < 1e-9);
        assert!((h_ref - h_hyb).abs() < 1e-9);
        assert!((v_ref - v_suf).abs() < 1e-9);
        assert!((h_ref - h_suf).abs() < 1e-9);
    }

    // 2. Test FIXED HybridVor2D (PrefixVor & SuffixVor) on BOTH k=21 AND k=20 --d512!
    let cfg21 = KConfig::for_k(21).unwrap();
    let n21 = cfg21.n;
    let calc21 = synthesize_calc_table_for_n(n21);
    let pdd21: Vec<f64> = (0..=n21).map(|kk| if kk >= 2 { pdd_loss_log(&cfg21.facs, kk) } else { 0.0 }).collect();
    let nq21 = compute_nq_floor_exact(cfg21.d_base, &r(699, 1));
    let log_nq21 = nq21.log_f64();
    let log_d21 = (cfg21.d_base as f64).ln();

    for &(w_label, w_lo_n, w_hi_n, bp_f, br_f) in &[
        ("k=21 [2.47,2.51] B=871->870.75", 247i128, 251i128, 871.0_f64, 870.75_f64),
        ("k=21 [2.47,2.51] B=869->868.75 (PEAK)", 247, 251, 869.0, 868.75),
        ("k=21 [3.40,3.45] B=869->868.75 (PEAK)", 340, 345, 869.0, 868.75),
        ("k=21 reg[10] [2.55,3.10] B=869->868.75", 255, 310, 869.0, 868.75),
    ] {
        let w_lo = r(w_lo_n, 100);
        let w_hi = r(w_hi_n, 100);
        let hw = compute_best_hw_all_ranks(n21, &[6], &w_lo, &w_hi, &calc21, None);
        let h_val = &hw[0].h_val;
        let m = n21 - 1 - 6;
        let fcap_q: Vec<BigRat> = (1..=m)
            .map(|j| {
                let r_den = if j <= 3 { 100_000 } else { 10_000 };
                let (rr, _) = synthesize_rpp_level_tang_bounded(n21, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                four.mul(&rr.sq())
            })
            .collect();
        println!("\n--- EXACT HYBRID SWEEP: {} (goal={:.2}) ---", w_label, br_f - 0.1);
        for &kv in &[0usize, 2, 4, 6, 8, 10, 12, m] {
            let b = sim_hybrid_exact(
                HybKind::PrefixVor(kv), n21, 6, 0, 23105, h_val, &w_lo, &w_hi, &fcap_q,
                bp_f, br_f, log_nq21, log_d21, &pdd21, &cfg21.subset_dmax,
            );
            let tag = if kv == 0 { " (pure Hkz3)" } else if kv == m { " (pure Vor2D)" } else { "" };
            println!("  PrefixVor(k_vor={:>2}){:<13}: B={:>7.3} (gap={:>+7.3}) {}", kv, tag, b, b - (br_f - 0.1), if b <= br_f - 0.1 { "PASS" } else { "FAIL" });
        }
        for &kb in &[2usize, 4, 6, 8, 10] {
            let b = sim_hybrid_exact(
                HybKind::SuffixVor(kb), n21, 6, 0, 23105, h_val, &w_lo, &w_hi, &fcap_q,
                bp_f, br_f, log_nq21, log_d21, &pdd21, &cfg21.subset_dmax,
            );
            println!("  SuffixVor(k_bab={:>2})             : B={:>7.3} (gap={:>+7.3}) {}", kb, b, b - (br_f - 0.1), if b <= br_f - 0.1 { "PASS" } else { "FAIL" });
        }
    }

    let mut cfg20 = KConfig::for_k(20).unwrap();
    cfg20.d_base = 7_449_361_920;
    cfg20.facs[0] = (2, 9);
    let n20 = cfg20.n;
    let calc20 = synthesize_calc_table_for_n(n20);
    let pdd20: Vec<f64> = (0..=n20).map(|kk| if kk >= 2 { pdd_loss_log(&cfg20.facs, kk) } else { 0.0 }).collect();
    let nq20 = compute_nq_floor_exact(cfg20.d_base, &r(1223, 2));
    let log_nq20 = nq20.log_f64();
    let log_d20 = (cfg20.d_base as f64).ln();

    for &(w_label, w_lo_n, w_hi_n, bp_f, br_f) in &[
        ("k=20 --d512 reg[10] [2.55,3.10] B=764->763", 255i128, 310i128, 764.0_f64, 763.0_f64),
        ("k=20 --d512 reg[11] [3.10,3.80] B=764->763 (PEAK)", 310, 380, 764.0, 763.0),
    ] {
        let w_lo = r(w_lo_n, 100);
        let w_hi = r(w_hi_n, 100);
        let hw = compute_best_hw_all_ranks(n20, &[6], &w_lo, &w_hi, &calc20, None);
        let h_val = &hw[0].h_val;
        let m = n20 - 1 - 6;
        let fcap_q: Vec<BigRat> = (1..=m)
            .map(|j| {
                let r_den = if j <= 3 { 100_000 } else { 10_000 };
                let (rr, _) = synthesize_rpp_level_tang_bounded(n20, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                four.mul(&rr.sq())
            })
            .collect();
        println!("\n--- EXACT HYBRID SWEEP: {} (goal={:.2}) ---", w_label, br_f - 0.1);
        for &kv in &[0usize, 2, 4, 6, 8, 10, m] {
            let b = sim_hybrid_exact(
                HybKind::PrefixVor(kv), n20, 6, 0, 25150, h_val, &w_lo, &w_hi, &fcap_q,
                bp_f, br_f, log_nq20, log_d20, &pdd20, &cfg20.subset_dmax,
            );
            let tag = if kv == 0 { " (pure Hkz3)" } else if kv == m { " (pure Vor2D)" } else { "" };
            println!("  PrefixVor(k_vor={:>2}){:<13}: B={:>7.3} (gap={:>+7.3}) {}", kv, tag, b, b - (br_f - 0.1), if b <= br_f - 0.1 { "PASS" } else { "FAIL" });
        }
        for &kb in &[2usize, 4, 6, 8] {
            let b = sim_hybrid_exact(
                HybKind::SuffixVor(kb), n20, 6, 0, 25150, h_val, &w_lo, &w_hi, &fcap_q,
                bp_f, br_f, log_nq20, log_d20, &pdd20, &cfg20.subset_dmax,
            );
            println!("  SuffixVor(k_bab={:>2})             : B={:>7.3} (gap={:>+7.3}) {}", kb, b, b - (br_f - 0.1), if b <= br_f - 0.1 { "PASS" } else { "FAIL" });
        }
    }

    // 3. Test TRUE TELESCOPING High-W WTailLayerN3 Cascade (ZERO Lean changes!)
    let high_w_cuts_12 = vec![
        (12, r(1, 1000)),
        (12, r(1, 300)),
        (12, r(1, 100)),
        (12, r(1, 40)),
        (12, r(1, 20)),
        (12, r(1, 10)),
    ];
    test_telescoping_cascade(
        "k=21 [2.47,2.51] B=869->868.75 (s_t=12)",
        21, false, r(699, 1), r(869, 1), r(3475, 4), r(247, 100), r(251, 100),
        6, 23105, 0, &high_w_cuts_12,
    );
    let high_w_cuts_13 = vec![
        (13, r(1, 2000)),
        (13, r(1, 500)),
        (13, r(1, 150)),
        (13, r(1, 50)),
        (13, r(1, 20)),
    ];
    test_telescoping_cascade(
        "k=21 [2.47,2.51] B=869->868.75 (s_t=13)",
        21, false, r(699, 1), r(869, 1), r(3475, 4), r(247, 100), r(251, 100),
        6, 23105, 0, &high_w_cuts_13,
    );
    let high_w_cuts_k20 = vec![
        (12, r(1, 200)),
        (12, r(1, 60)),
        (12, r(1, 20)),
        (12, r(1, 10)),
    ];
    test_telescoping_cascade(
        "k=20 --d512 reg[11] [3.10,3.80] B=764->763 (s_t=12)",
        20, true, r(1223, 2), r(764, 1), r(763, 1), r(310, 100), r(380, 100),
        6, 25150, 0, &high_w_cuts_k20,
    );
}
