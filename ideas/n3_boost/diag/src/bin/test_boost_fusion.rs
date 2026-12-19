#[path = "../../../../../tools/n2synth/src/bigint.rs"]
mod bigint;
#[path = "../../../../../tools/n2synth/src/caps.rs"]
mod caps;
#[path = "../../../../../tools/n2synth/src/codec.rs"]
mod codec;
#[path = "../../../../../tools/n2synth/src/hw_rpp.rs"]
mod hw_rpp;
#[path = "../../../../../tools/n2synth/src/qmath.rs"]
mod qmath;
#[path = "../../../../../tools/n2synth/src/solver.rs"]
mod solver;
#[path = "../../../../../tools/n2synth/src/stage2.rs"]
mod stage2;
#[path = "../../../../../tools/n2synth/src/types.rs"]
mod types;

use crate::bigint::BigRat;
use crate::caps::{build_n2_caps, pareto_dedup_cells, CapPreset, KConfig};
use crate::hw_rpp::{
    compute_best_hw_all_ranks_cached, compute_rpp_per_s_f, eta_for_mode, eval_pooling_log_plast,
    stage0_fj_q, synthesize_calc_table_for_n, RppSubCache,
};
use crate::qmath::{q_prod_cap_w_quartic_f, t3w_boost_f};
use crate::solver::{build_w_grid_for_round, compute_nq_floor};
use crate::stage2::{fast_s2_check_jk_float, pdd_loss_log, Stage2Cache};
use crate::types::PoolMode;
use std::path::Path;

fn w_of_t(t: f64) -> f64 { t.powi(8) / (1.0 + t) }
fn t_of_w(w: f64) -> f64 {
    if w <= 0.0 { return 0.0; }
    if w >= 0.5 { return 1.0; }
    let (mut lo, mut hi) = (0.0_f64, 1.0_f64);
    for _ in 0..40 {
        let mid = 0.5 * (lo + hi);
        if w_of_t(mid) <= w { lo = mid; } else { hi = mid; }
    }
    0.5 * (lo + hi)
}
fn q_of_w(w: f64) -> f64 { 1.0 + t_of_w(w) }

/// Exact quadratic Branch A (k0 in C, W_C = 1/2 + x, x in [0, x_max_rem]):
/// Uses exact (2 + (k-1)*q(x/(k-1))) * (1 - (1/2 + x)/W_hi) for Edmonds,
/// and pointwise max_{i in C} q_i * (w_i / W_C) * (1 - W_C / W_hi) <= 2*(1 - 1/(2 W_hi)) for i=k0
/// and (2*(1 - 1/(2 W_C))*(1 - W_C/W_hi)) for i != k0.
fn branch_a_sharp_f(n: usize, k: usize, allow_ed: bool, w_hi: f64, fj: f64) -> bool {
    let g = 1.0 / ((n + 1) as f64);
    let gap = 1.0 / ((k + 1) as f64) - g;
    let one_m0 = 1.0 - 0.5 / w_hi;
    if fj * one_m0 <= 2.0 * gap * gap {
        return true;
    }
    if allow_ed && 2.0 * (k as f64) * g < 1.0 {
        let rhs = (1.0 - 2.0 * (k as f64) * g).powi(2);
        let x_hi = (w_hi - 0.5).max(0.0);
        // Check max over x in [0, x_hi] of Fj * (2 + (k-1)*q(x/(k-1))) * (1 - (0.5 + x)/w_hi) <= rhs
        let mut worst = 0.0_f64;
        for s in 0..=200 {
            let x = x_hi * (s as f64) / 200.0;
            let qsum = 2.0 + ((k - 1) as f64) * q_of_w(x / ((k - 1) as f64));
            let val = fj * qsum * (1.0 - (0.5 + x) / w_hi);
            if val > worst { worst = val; }
        }
        if worst <= rhs {
            return true;
        }
    }
    false
}

/// Exact Branch B on W_C in [x_lo, x_hi] (k0 not in C):
/// Checks pointwise OR Edmonds at every W_C in [x_lo, x_hi].
fn branch_b_range_f(n: usize, k: usize, allow_ed: bool, w_hi: f64, fj: f64, x_lo: f64, x_hi: f64) -> bool {
    if x_hi <= x_lo { return true; }
    let g = 1.0 / ((n + 1) as f64);
    let gap = 1.0 / ((k + 1) as f64) - g;
    let pt_rhs = 4.0 * gap * gap;
    let ed_ok = allow_ed && 2.0 * (k as f64) * g < 1.0;
    let ed_rhs = (1.0 - 2.0 * (k as f64) * g).powi(2);
    for s in 0..=200 {
        let x = x_lo + (x_hi - x_lo) * (s as f64) / 200.0;
        let one_m = 1.0 - x / w_hi;
        // Pointwise: Fj * q(x) * one_m <= 4 * gap^2
        let pt_val = fj * q_of_w(x) * one_m;
        if pt_val <= pt_rhs {
            continue;
        }
        if ed_ok {
            let ed_val = fj * (k as f64) * q_of_w(x / (k as f64)) * one_m;
            if ed_val <= ed_rhs {
                continue;
            }
        }
        return false;
    }
    true
}

/// Find the smallest x_lo in [0, x_hi] such that branch_b_range_f(..., x_lo, x_hi) holds!
/// Then W_C >= x_lo is closed by Branch B Boost, and we ONLY need Lagrange on W_C <= x_lo (rho <= x_lo / W_lo)!
fn min_x_lo_for_branch_b(n: usize, k: usize, allow_ed: bool, w_hi: f64, fj: f64, x_hi: f64) -> f64 {
    if branch_b_range_f(n, k, allow_ed, w_hi, fj, 0.0, x_hi) {
        return 0.0;
    }
    let (mut lo, mut hi) = (0.0_f64, x_hi);
    for _ in 0..24 {
        let mid = 0.5 * (lo + hi);
        if branch_b_range_f(n, k, allow_ed, w_hi, fj, mid, x_hi) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    hi
}

fn test_case(name: &str, k_runners: usize, preset_name: &str, b_target: BigRat, b_prior: f64, b_round: f64) {
    println!("=========================================================================");
    println!("SHARP BRANCH-A + W_C-SPLIT BOOST-LAGRANGE: {}", name);
    println!("=========================================================================");
    let cfg = KConfig::for_k(k_runners).unwrap();
    let preset = CapPreset::from_name(preset_name).unwrap();
    let sieve_dir = Path::new("LonelyRunner/Sieve");
    let (_, active_cells) = build_n2_caps(sieve_dir, cfg.n, cfg.r_hi, &preset.overrides).unwrap();
    let calc_table = synthesize_calc_table_for_n(cfg.n);
    let (n_q, _) = compute_nq_floor(cfg.d_base, &b_target).unwrap();
    let pdd_losses: Vec<f64> = (0..=cfg.n).map(|s| if s == 0 { 0.0 } else { pdd_loss_log(&cfg.facs, s) }).collect();
    let grid = build_w_grid_for_round(cfg.n, true);
    let dedup = pareto_dedup_cells(cfg.n, &active_cells);
    let ranks: Vec<usize> = { let mut rs: Vec<usize> = active_cells.iter().map(|&(r, _, _)| r).collect(); rs.sort(); rs.dedup(); rs };
    let mut rpp_sc = RppSubCache::default();
    let mut s2_cache = Stage2Cache::default();
    let log_nq_f = n_q.log_f64();
    let log_d_base = (cfg.d_base as f64).ln();

    for (reg_idx, (w_lo, w_hi)) in grid.iter().enumerate() {
        let w_lo_f = w_lo.to_f64();
        let w_hi_f = w_hi.to_f64();
        let hw_all = compute_best_hw_all_ranks_cached(cfg.n, &ranks, w_lo, w_hi, &calc_table, None, &mut rpp_sc);
        let max_j = active_cells.iter().map(|&(r, _, _)| cfg.n - 1 - r).max().unwrap_or(1);
        let rpp_per_s = compute_rpp_per_s_f(cfg.n, max_j, w_lo_f, w_hi_f, 0, 0.0);

        let mut worst_old = -1e9_f64;
        let mut worst_new = -1e9_f64;
        let mut worst_c = String::new();

        for &(r, s_max, d_cell) in &dedup {
            let m = cfg.n - 1 - r;
            let hv = &hw_all.iter().find(|e| e.r == r).unwrap().h_val;
            let log_d = (d_cell as f64).ln();
            let log_h = hv.log_abs_f64();
            let mut f0_f = Vec::with_capacity(m);
            let mut fcap_f = Vec::with_capacity(m);
            for j in 1..=m {
                f0_f.push(stage0_fj_q(cfg.n, j).to_f64());
                let mut rb = f64::INFINITY;
                for s in 0..=s_max.min(j) { if s < rpp_per_s[j].len() { rb = rb.min(rpp_per_s[j][s]); } }
                fcap_f.push(4.0 * rb * rb);
            }

            let run = |sharp_boost: bool, cache: &mut Stage2Cache| -> f64 {
                let mut best_b = f64::INFINITY;
                for mode in [PoolMode::Hkz3, PoolMode::Vor2D] {
                    let use_vor = mode == PoolMode::Vor2D;
                    let mut f_cur = f0_f.clone();
                    let mut lp = eval_pooling_log_plast(&f_cur, use_vor);
                    let mut b_cur = 0.5 * (cfg.n as f64) * (log_d - log_h - lp);
                    let mut ll_cur = log_d - lp;
                    let mut b_pdd = b_cur.min(b_prior);
                    for _ in 0..16 {
                        if b_cur <= b_round { break; }
                        let mut f_nxt = f_cur.clone();
                        let mut moved = false;
                        for j in 1..=m {
                            if f_cur[j - 1] >= fcap_f[j - 1] - 1e-12 { continue; }
                            let eta_sq_f = eta_for_mode(mode, j).to_f64();
                            let k_max = if s_max < j { cfg.n - j - 1 } else { cfg.n - j };
                            let allow_ed = s_max < j;
                            let mut ok_f = |fv: f64| -> bool {
                                for kk in 2..=k_max {
                                    if !sharp_boost {
                                        if t3w_boost_f(cfg.n as i32, kk as i32, allow_ed, w_hi_f, w_hi_f, fv * 0.999, &[0.01, 0.05, 0.2, 0.4]) {
                                            continue;
                                        }
                                        let qpc = q_prod_cap_w_quartic_f(256, w_hi_f, j);
                                        let th2 = qpc * (fv / (j as f64)).powi(j as i32) / eta_sq_f;
                                        let dm = cfg.subset_dmax.get(cfg.n - kk).copied().unwrap_or(0) as f64;
                                        let lb = log_nq_f + log_d_base - pdd_losses[kk];
                                        let gp = if b_pdd <= lb { 2.0 } else { ((b_pdd - lb) / ((kk - 1) as f64)).exp().ceil().max(2.0) };
                                        let dcap = if dm > 0.0 && dm < gp - 1.0 { dm } else { gp - 1.0 };
                                        if t3w_boost_f(cfg.n as i32, kk as i32, allow_ed, w_hi_f, dcap * dcap * th2 * w_hi_f * 0.995, fv * 0.999, &[0.05, 0.2]) {
                                            continue;
                                        }
                                        if !fast_s2_check_jk_float(
                                            cfg.n, j, kk, w_lo_f, w_hi_f, fv, eta_sq_f, b_pdd, b_round,
                                            log_nq_f, log_d_base, &pdd_losses, &cfg.subset_dmax, r, ll_cur, 0.0, true, cache,
                                        ) { return false; }
                                    } else {
                                        // 1. Sharp Branch A + Branch B full [0, W_hi - 1/2]
                                        let br_a_ok = branch_a_sharp_f(cfg.n, kk, allow_ed, w_hi_f, fv);
                                        let x_max_b = (w_hi_f - 0.5).max(0.0);
                                        if br_a_ok && branch_b_range_f(cfg.n, kk, allow_ed, w_hi_f, fv, 0.0, x_max_b) {
                                            continue;
                                        }
                                        // 2. rho-capped Branch A + Branch B
                                        let qpc = q_prod_cap_w_quartic_f(256, w_hi_f, j);
                                        let th2 = qpc * (fv / (j as f64)).powi(j as i32) / eta_sq_f;
                                        let dm = cfg.subset_dmax.get(cfg.n - kk).copied().unwrap_or(0) as f64;
                                        let lb = log_nq_f + log_d_base - pdd_losses[kk];
                                        let gp = if b_pdd <= lb { 2.0 } else { ((b_pdd - lb) / ((kk - 1) as f64)).exp().ceil().max(2.0) };
                                        let dcap = if dm > 0.0 && dm < gp - 1.0 { dm } else { gp - 1.0 };
                                        let rho_hi = dcap * dcap * th2;
                                        let x_cap = (rho_hi * w_hi_f).min(x_max_b);
                                        let a_needed = rho_hi * w_hi_f >= 0.5;
                                        if (!a_needed || br_a_ok) && branch_b_range_f(cfg.n, kk, allow_ed, w_hi_f, fv, 0.0, x_cap) {
                                            continue;
                                        }
                                        // 3. W_C-split: if (!a_needed || br_a_ok), find min x_lo where Branch B closes [x_lo, x_cap],
                                        //    and close [0, x_lo] by Lagrange at rho_eff = min(rho_hi, x_lo / w_lo_f)!
                                        if !a_needed || br_a_ok {
                                            let x_lo = min_x_lo_for_branch_b(cfg.n, kk, allow_ed, w_hi_f, fv, x_cap);
                                            let rho_eff = rho_hi.min(x_lo / w_lo_f);
                                            if rho_eff < 1.0 {
                                                let lag_b = 0.5 * (cache.stage2_lagrange_log_f(cfg.n, kk, r, w_lo_f, w_hi_f, rho_eff) + (cfg.n as f64) * ll_cur);
                                                if lag_b < b_round {
                                                    continue;
                                                }
                                            }
                                        }
                                        if !fast_s2_check_jk_float(
                                            cfg.n, j, kk, w_lo_f, w_hi_f, fv, eta_sq_f, b_pdd, b_round,
                                            log_nq_f, log_d_base, &pdd_losses, &cfg.subset_dmax, r, ll_cur, 0.0, true, cache,
                                        ) { return false; }
                                    }
                                }
                                true
                            };
                            if ok_f(fcap_f[j - 1]) { f_nxt[j - 1] = fcap_f[j - 1]; moved = true; }
                            else {
                                let (mut lo, mut hi) = (f_cur[j - 1], fcap_f[j - 1]);
                                let mut bf = lo;
                                for _ in 0..10 {
                                    let mid = if lo > 0.0 { (lo * hi).sqrt() } else { 0.5 * (lo + hi) };
                                    if ok_f(mid) { bf = mid; lo = mid; } else { hi = mid; }
                                }
                                if bf > f_cur[j - 1] * 1.002 { f_nxt[j - 1] = bf; moved = true; }
                            }
                        }
                        if !moved { break; }
                        f_cur = f_nxt;
                        lp = eval_pooling_log_plast(&f_cur, use_vor);
                        b_cur = 0.5 * (cfg.n as f64) * (log_d - log_h - lp);
                        ll_cur = ll_cur.min(log_d - lp);
                        b_pdd = b_pdd.min(b_cur);
                    }
                    if b_cur < best_b { best_b = b_cur; }
                }
                best_b
            };

            let b_old = run(false, &mut s2_cache);
            let b_new = if b_old > b_round { run(true, &mut s2_cache) } else { b_old };
            if b_old > worst_old { worst_old = b_old; }
            if b_new > worst_new {
                worst_new = b_new;
                worst_c = format!("(r={},a={},d={},sMax={})", r, cfg.n - s_max, d_cell, s_max);
            }
        }
        println!(
            "  {} reg[{:2}] [{:.4}, {:.4}]: old={:.3} -> sharp={:.3} (gain={:+.3}, tgt={:.1}) {}",
            if worst_new <= b_round { "PASS!" } else { "FAIL " },
            reg_idx, w_lo_f, w_hi_f, worst_old, worst_new, worst_old - worst_new, b_round, worst_c
        );
    }
}

fn main() {
    let r = |a: i128, b: i128| BigRat::from_i128(a, b);
    test_case("k=21 Boost 876->875 @ 702.15 (K21_702)", 21, "K21_702", r(14043, 20), 876.0, 875.0);
    test_case("k=20 Boost 745->710 @ 609.5 (K20_611)", 20, "K20_611", r(1219, 2), 745.0, 710.0);
}
