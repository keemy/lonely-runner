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
use crate::stage2::{pdd_loss_log, Stage2Cache};
use crate::types::PoolMode;
use std::path::Path;

fn log_min_mout_f(n: usize, mu_f: f64) -> (f64, f64) {
    let nf = n as f64;
    let t_in = if mu_f == 0.0 {
        1.0
    } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..40 {
            let mid = 0.5 * (lo + hi);
            let m2 = mid * mid;
            let m4 = m2 * m2;
            let m8 = m4 * m4;
            let op = 1.0 + mid;
            if mu_f * m8 * (8.0 + 7.0 * mid) / (op * op) <= 8.0 {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        0.5 * (lo + hi)
    };
    let ti8 = t_in.powi(8);
    let lm_in = 8.0 * t_in.ln() - mu_f * ti8 / (1.0 + t_in);
    let nm8 = (n - 8) as f64;
    let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
    for _ in 0..40 {
        let mid = 0.5 * (lo + hi);
        let m2 = mid * mid;
        let m4 = m2 * m2;
        let m8 = m4 * m4;
        if nm8 * mid + mu_f * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let t_out = 0.5 * (lo + hi);
    let to8 = t_out.powi(8);
    let lm_out = 8.0 * t_out.ln() - nf * (1.0 + t_out).ln() - mu_f * to8 / (1.0 + t_out);
    (lm_in, lm_out)
}

/// Coupled Lagrange-(C, E') with:
/// 1) Exact partition coupling: for mu_C >= mu_E >= 0,
///    mu_C * sum_C w_i + mu_E * sum_{E'} w_i <= ((mu_C - mu_E) * rho_hi + mu_E) * W - mu_E / 2
/// 2) Explicit k0 in C vs k0 not in C branching even when rho_hi >= 1 / (2 * W_hi)!
/// 3) Single combined endpoint evaluation max_{W in {W_lo, W_hi}} (alpha * W - beta - n * ln W)
fn coupled_lagrange_log_f(
    n: usize,
    k: usize,
    r: usize,
    w_lo: f64,
    w_hi: f64,
    rho_hi: f64,
    mu_grid: &[(f64, f64, f64)],
) -> f64 {
    let e = n - k;
    let nf = n as f64;
    let ln_w_lo = w_lo.ln();
    let ln_w_hi = w_hi.ln();
    let n_ln2 = nf * std::f64::consts::LN_2;

    let rc_lo = r.saturating_sub(e);
    let rc_hi = r.min(k);
    let mut worst_split = -1e300_f64;

    for r_c in rc_lo..=rc_hi {
        let r_e = r - r_c;
        // Branch 1: k0 not in C (always possible if e >= 1; k0 in C^c, E' = C^c \ {k0})
        // Note: on k0 not in C, sum_C w_i <= min(rho_hi * W, W - 1/2), and sum_C + sum_{E'} = W - 1/2.
        let mut best_not_c = 1e300_f64;
        if e >= 1 {
            // Find best (mu_C, mu_E) with mu_C >= mu_E >= 0
            // We can scan mu_E in small subset and mu_C >= mu_E
            for &(mu_e, li_e, lo_e) in mu_grid.iter().filter(|x| x.0 <= 64.0) {
                for &(mu_c, li_c, lo_c) in mu_grid.iter() {
                    if mu_c < mu_e {
                        continue;
                    }
                    let alpha = (mu_c - mu_e) * rho_hi + mu_e;
                    let beta = 0.5 * mu_e;
                    let end = (alpha * w_lo - beta - nf * ln_w_lo)
                        .max(alpha * w_hi - beta - nf * ln_w_hi);
                    let c_part = (r_c as f64) * li_c + ((k - r_c) as f64) * lo_c;
                    let e_in = if r_e >= 1 {
                        ((r_e - 1) as f64) * li_e + ((e - r_e) as f64) * lo_e
                    } else {
                        -1e300
                    };
                    let e_out = if r_e + 1 <= e {
                        -n_ln2 + (r_e as f64) * li_e + ((e - 1 - r_e) as f64) * lo_e
                    } else {
                        -1e300
                    };
                    let val = end + c_part + e_in.max(e_out);
                    if val < best_not_c {
                        best_not_c = val;
                    }
                }
            }
        } else {
            best_not_c = -1e300;
        }

        // Branch 2: k0 in C (only possible if rho_hi * W_hi >= 0.5 and k >= 1)
        let mut best_in_c = -1e300_f64;
        if k >= 1 && rho_hi * w_hi >= 0.5 - 1e-12 {
            best_in_c = 1e300_f64;
            for &(mu_e, li_e, lo_e) in mu_grid.iter().filter(|x| x.0 <= 64.0) {
                for &(mu_c, li_c, lo_c) in mu_grid.iter() {
                    if mu_c < mu_e {
                        continue;
                    }
                    // C' = C \ {k0} has size k-1, sum_{C'} w_i <= rho_hi * W - 1/2
                    // sum_{C'} w_i + sum_{C^c} w_i = W - 1/2
                    // mu_c * sum_{C'} + mu_e * sum_{C^c} = (mu_c - mu_e)*sum_{C'} + mu_e*(W - 1/2)
                    // <= (mu_c - mu_e)*(rho_hi*W - 1/2) + mu_e*(W - 1/2)
                    //  = ((mu_c - mu_e)*rho_hi + mu_e)*W - mu_c / 2
                    let alpha = (mu_c - mu_e) * rho_hi + mu_e;
                    let beta = 0.5 * mu_c;
                    let end = (alpha * w_lo - beta - nf * ln_w_lo)
                        .max(alpha * w_hi - beta - nf * ln_w_hi);
                    let e_part = (r_e as f64) * li_e + ((e - r_e) as f64) * lo_e;
                    let c_in = if r_c >= 1 {
                        ((r_c - 1) as f64) * li_c + ((k - r_c) as f64) * lo_c
                    } else {
                        -1e300
                    };
                    let c_out = if r_c + 1 <= k {
                        -n_ln2 + (r_c as f64) * li_c + ((k - 1 - r_c) as f64) * lo_c
                    } else {
                        -1e300
                    };
                    let val = end + e_part + c_in.max(c_out);
                    if val < best_in_c {
                        best_in_c = val;
                    }
                }
            }
        }

        let br = best_not_c.max(best_in_c);
        if br > worst_split {
            worst_split = br;
        }
    }
    worst_split
}

fn build_mu_grid(n: usize) -> Vec<(f64, f64, f64)> {
    let mut g = Vec::new();
    let (li0, lo0) = log_min_mout_f(n, 0.0);
    g.push((0.0, li0, lo0));
    for p in -6..54 {
        let mu = 10.0_f64.powf((p as f64) * 0.25);
        let (li, lo) = log_min_mout_f(n, mu);
        g.push((mu, li, lo));
    }
    g
}

fn test_coupled_on_case(
    name: &str,
    k_runners: usize,
    preset_name: &str,
    b_target: BigRat,
    b_prior: f64,
    b_round: f64,
    is_coarse: bool,
    d512: bool,
    only_reg: Option<usize>,
) {
    println!("=========================================================================");
    println!("COUPLED LAGRANGE PROBE: {}", name);
    println!("=========================================================================");
    let mut cfg = KConfig::for_k(k_runners).unwrap();
    if d512 {
        cfg.d_base = 7_449_361_920;
        cfg.facs[0] = (2, 9);
    }
    let preset = CapPreset::from_name(preset_name).unwrap();
    let sieve_dir = Path::new("LonelyRunner/Sieve");
    let (_cap_map, active_cells) = build_n2_caps(sieve_dir, cfg.n, cfg.r_hi, &preset.overrides).unwrap();
    let calc_table = synthesize_calc_table_for_n(cfg.n);
    let (n_q, _) = compute_nq_floor(cfg.d_base, &b_target).unwrap();
    let pdd_losses: Vec<f64> = (0..=cfg.n)
        .map(|s| if s == 0 { 0.0 } else { pdd_loss_log(&cfg.facs, s) })
        .collect();
    let grid = build_w_grid_for_round(cfg.n, is_coarse);
    let log_nq_f = n_q.log_f64();
    let log_d_base = (cfg.d_base as f64).ln();
    let mu_grid = build_mu_grid(cfg.n);
    let dedup = pareto_dedup_cells(cfg.n, &active_cells);
    let mut rpp_sc = RppSubCache::default();
    let mut s2_cache = Stage2Cache::default();

    for (reg_idx, (w_lo, w_hi)) in grid.iter().enumerate() {
        if let Some(only) = only_reg {
            if reg_idx != only {
                continue;
            }
        }
        let w_lo_f = w_lo.to_f64();
        let w_hi_f = w_hi.to_f64();
        let ranks: Vec<usize> = {
            let mut rs: Vec<usize> = active_cells.iter().map(|&(r, _, _)| r).collect();
            rs.sort();
            rs.dedup();
            rs
        };
        let hw_all = compute_best_hw_all_ranks_cached(cfg.n, &ranks, w_lo, w_hi, &calc_table, None, &mut rpp_sc);
        let max_j = active_cells.iter().map(|&(r, _, _)| cfg.n - 1 - r).max().unwrap_or(1);
        let rpp_per_s = compute_rpp_per_s_f(cfg.n, max_j, w_lo_f, w_hi_f, 0, 0.0);

        let mut worst_old = -1e9_f64;
        let mut worst_new = -1e9_f64;
        let mut worst_cell = String::new();

        for &(r, s_max, d_cell) in &dedup {
            let a = cfg.n - s_max;
            let m = cfg.n - 1 - r;
            let h_val = match hw_all.iter().find(|e| e.r == r) {
                Some(e) => e.h_val.clone(),
                None => continue,
            };
            let log_d = (d_cell as f64).ln();
            let log_h = h_val.log_abs_f64();
            let mut f0_f = Vec::with_capacity(m);
            let mut fcap_f = Vec::with_capacity(m);
            for j in 1..=m {
                f0_f.push(stage0_fj_q(cfg.n, j).to_f64());
                let cap_s = s_max.min(j);
                let mut r_best = f64::INFINITY;
                for s in 0..=cap_s {
                    if s < rpp_per_s[j].len() {
                        r_best = r_best.min(rpp_per_s[j][s]);
                    }
                }
                fcap_f.push(4.0 * r_best * r_best);
            }

            let run_cell = |use_coupled: bool, cache: &mut Stage2Cache| -> f64 {
                let mut best_b = f64::INFINITY;
                for mode in [PoolMode::Hkz3, PoolMode::Vor2D] {
                    let use_vor = mode == PoolMode::Vor2D;
                    let mut f_cur = f0_f.clone();
                    let mut lp = eval_pooling_log_plast(&f_cur, use_vor);
                    let mut b_cur = 0.5 * (cfg.n as f64) * (log_d - log_h - lp);
                    let mut ll_cur = log_d - lp;
                    let mut b_pdd = b_cur.min(b_prior);
                    for _ in 0..16 {
                        if b_cur <= b_round {
                            break;
                        }
                        let mut f_nxt = f_cur.clone();
                        let mut moved = false;
                        for j in 1..=m {
                            if f_cur[j - 1] >= fcap_f[j - 1] - 1e-12 {
                                continue;
                            }
                            let eta_sq_f = eta_for_mode(mode, j).to_f64();
                            let k_max = if s_max < j { cfg.n - j - 1 } else { cfg.n - j };
                            let allow_ed = s_max < j;
                            let mut ok_f = |fv: f64| -> bool {
                                for kk in 2..=k_max {
                                    // 1. t3wBoost
                                    if t3w_boost_f(cfg.n as i32, kk as i32, allow_ed, w_hi_f, w_hi_f, fv * 0.999, &[0.01, 0.05, 0.2, 0.4]) {
                                        continue;
                                    }
                                    let qpc = q_prod_cap_w_quartic_f(256, w_hi_f, j);
                                    let th2 = qpc * (fv / (j as f64)).powi(j as i32) / eta_sq_f;
                                    let dm = cfg.subset_dmax.get(cfg.n - kk).copied().unwrap_or(0) as f64;
                                    let log_base = log_nq_f + log_d_base - pdd_losses[kk];
                                    let gp_f = if b_pdd <= log_base { 2.0 } else { ((b_pdd - log_base) / ((kk - 1) as f64)).exp().ceil().max(2.0) };
                                    let d_cap = if dm > 0.0 && dm < gp_f - 1.0 { dm } else { gp_f - 1.0 };
                                    let rho_hi = d_cap * d_cap * th2;
                                    if t3w_boost_f(cfg.n as i32, kk as i32, allow_ed, w_hi_f, rho_hi * w_hi_f * 0.995, fv * 0.999, &[0.05, 0.2]) {
                                        continue;
                                    }
                                    if rho_hi >= 1.0 {
                                        return false;
                                    }
                                    // WCompl
                                    if rho_hi * w_hi_f < 0.5 && (cfg.n - kk) as f64 * 0.5 < w_lo_f - rho_hi * w_hi_f {
                                        continue;
                                    }
                                    let lag_log = if use_coupled {
                                        coupled_lagrange_log_f(cfg.n, kk, r, w_lo_f, w_hi_f, rho_hi, &mu_grid)
                                    } else {
                                        cache.stage2_lagrange_log_f(cfg.n, kk, r, w_lo_f, w_hi_f, rho_hi)
                                    };
                                    if 0.5 * (lag_log + (cfg.n as f64) * ll_cur) >= b_round {
                                        return false;
                                    }
                                }
                                true
                            };
                            if ok_f(fcap_f[j - 1]) {
                                f_nxt[j - 1] = fcap_f[j - 1];
                                moved = true;
                            } else {
                                let (mut lo_f, mut hi_f) = (f_cur[j - 1], fcap_f[j - 1]);
                                let mut bf = lo_f;
                                for _ in 0..10 {
                                    let mid = if lo_f > 0.0 { (lo_f * hi_f).sqrt() } else { 0.5 * (lo_f + hi_f) };
                                    if ok_f(mid) {
                                        bf = mid;
                                        lo_f = mid;
                                    } else {
                                        hi_f = mid;
                                    }
                                }
                                if bf > f_cur[j - 1] * 1.002 {
                                    f_nxt[j - 1] = bf;
                                    moved = true;
                                }
                            }
                        }
                        if !moved {
                            break;
                        }
                        f_cur = f_nxt;
                        lp = eval_pooling_log_plast(&f_cur, use_vor);
                        b_cur = 0.5 * (cfg.n as f64) * (log_d - log_h - lp);
                        ll_cur = ll_cur.min(log_d - lp);
                        b_pdd = b_pdd.min(b_cur);
                    }
                    if b_cur < best_b {
                        best_b = b_cur;
                    }
                }
                best_b
            };

            let b_old = run_cell(false, &mut s2_cache);
            let b_new = if b_old > b_round { run_cell(true, &mut s2_cache) } else { b_old };
            if b_old > worst_old {
                worst_old = b_old;
            }
            if b_new > worst_new {
                worst_new = b_new;
                worst_cell = format!("(r={},a={},d={},sMax={})", r, a, d_cell, s_max);
            }
        }
        let status = if worst_new <= b_round { "PASS!" } else { "FAIL " };
        println!(
            "  {} reg[{:2}] [{:.4}, {:.4}]: old={:.3} -> coupled={:.3} (gain={:+.3}, tgt={:.1}) {}",
            status, reg_idx, w_lo_f, w_hi_f, worst_old, worst_new, worst_old - worst_new, b_round, worst_cell
        );
    }
}

fn main() {
    let r = |a: i128, b: i128| BigRat::from_i128(a, b);
    test_coupled_on_case(
        "k=21 Boost 876->875 @ 702.15 (K21_702)",
        21, "K21_702", r(14043, 20), 876.0, 875.0, true, false, None,
    );
    test_coupled_on_case(
        "k=20 Boost 745->710 @ 609.5 (K20_611)",
        20, "K20_611", r(1219, 2), 745.0, 710.0, true, false, None,
    );
}
