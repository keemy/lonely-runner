#[path = "../../../../tools/n2synth/src/bigint.rs"]
mod bigint;
#[path = "../../../../tools/n2synth/src/caps.rs"]
mod caps;
#[path = "../../../../tools/n2synth/src/codec.rs"]
mod codec;
#[path = "../../../../tools/n2synth/src/hw_rpp.rs"]
mod hw_rpp;
#[path = "../../../../tools/n2synth/src/qmath.rs"]
mod qmath;
#[path = "../../../../tools/n2synth/src/solver.rs"]
mod solver;
#[path = "../../../../tools/n2synth/src/stage2.rs"]
mod stage2;
#[path = "../../../../tools/n2synth/src/types.rs"]
mod types;

use crate::bigint::{BigRat, BigUint};
use crate::caps::{build_n2_caps, pareto_dedup_cells, CapPreset, KConfig};
use crate::hw_rpp::{
    compute_best_hw_all_ranks_cached, compute_rpp_per_s_f, eta_for_mode, eval_pooling_log_plast,
    stage0_fj_q, synthesize_calc_table_for_n, synthesize_rpp_n2_entry, RppSubCache,
};
use crate::qmath::{q_prod_cap_w_quartic_f, t3w_boost_f};
use crate::solver::{build_w_grid_for_round, compute_nq_floor};
use crate::stage2::{fast_s2_check_jk_float, pdd_loss_log, smallest_valid_gp, Stage2Cache};
use crate::types::PoolMode;
use std::path::Path;

#[derive(Clone, Debug)]
struct ChokeCase {
    name: &'static str,
    k: usize,
    d512: bool,
    preset: &'static str,
    b_target: BigRat,
    b_prior: BigRat,
    b_round: BigRat,
    is_boost: bool,
    is_coarse: bool,
    only_reg: Option<usize>,
}

fn s2_boost_check_f(
    n: usize,
    j: usize,
    k: usize,
    s_max: usize,
    w_lo_f: f64,
    w_hi_f: f64,
    fv: f64,
    eta_sq_f: f64,
    b_pdd: f64,
    b_lo_f: f64,
    log_nq_f: f64,
    log_d_base: f64,
    pdd_losses: &[f64],
    dmax_tab: &[u64],
    r: usize,
    ll_cur: f64,
    cache: &mut Stage2Cache,
) -> bool {
    let allow_ed = s_max < j;
    // 1. t3wBoost
    if t3w_boost_f(n as i32, k as i32, allow_ed, w_hi_f, w_hi_f, fv * 0.999, &[0.01, 0.05, 0.2, 0.4]) {
        return true;
    }
    // 2. rhoT3wBoost (dmax / pdd)
    let qpc = q_prod_cap_w_quartic_f(256, w_hi_f, j);
    let th2 = qpc * (fv / (j as f64)).powi(j as i32) / eta_sq_f;
    let e_idx = n - k;
    if e_idx < dmax_tab.len() {
        let dm = dmax_tab[e_idx] as f64;
        let x_max = dm * dm * th2 * w_hi_f * 0.995;
        if t3w_boost_f(n as i32, k as i32, allow_ed, w_hi_f, x_max, fv * 0.999, &[0.05, 0.2]) {
            return true;
        }
    }
    let log_base = log_nq_f + log_d_base - pdd_losses[k];
    let gp_f = if b_pdd <= log_base {
        2.0
    } else {
        ((b_pdd - log_base) / ((k - 1) as f64)).exp().ceil().max(2.0)
    };
    if gp_f < 1e15 {
        let d_cap = gp_f - 1.0;
        let x_max = d_cap * d_cap * th2 * w_hi_f * 0.995;
        if t3w_boost_f(n as i32, k as i32, allow_ed, w_hi_f, x_max, fv * 0.999, &[0.05, 0.2]) {
            return true;
        }
    }
    // 3. standard ign checks
    fast_s2_check_jk_float(
        n, j, k, w_lo_f, w_hi_f, fv, eta_sq_f, b_pdd, b_lo_f, log_nq_f, log_d_base,
        pdd_losses, dmax_tab, r, ll_cur, 0.0, true, cache,
    )
}

fn diagnose_case(c: &ChokeCase) {
    println!("=========================================================================");
    println!("CASE: {}", c.name);
    println!("=========================================================================");
    let mut cfg = KConfig::for_k(c.k).unwrap();
    if c.d512 {
        cfg.d_base = 7_449_361_920;
        cfg.facs[0] = (2, 9);
    }
    let preset = CapPreset::from_name(c.preset).unwrap();
    let sieve_dir = Path::new("LonelyRunner/Sieve");
    let (_cap_map, active_cells) = build_n2_caps(sieve_dir, cfg.n, cfg.r_hi, &preset.overrides).unwrap();
    let calc_table = synthesize_calc_table_for_n(cfg.n);
    let (n_q, _) = compute_nq_floor(cfg.d_base, &c.b_target).unwrap();
    let pdd_losses: Vec<f64> = (0..=cfg.n)
        .map(|s| if s == 0 { 0.0 } else { pdd_loss_log(&cfg.facs, s) })
        .collect();
    let grid = build_w_grid_for_round(cfg.n, c.is_coarse);
    let log_nq_f = n_q.log_f64();
    let log_d_base = (cfg.d_base as f64).ln();
    let bp_f = c.b_prior.to_f64();
    let b_lo_f = c.b_round.to_f64();

    let mut rpp_sc = RppSubCache::default();
    let mut s2_cache = Stage2Cache::default();

    for (reg_idx, (w_lo, w_hi)) in grid.iter().enumerate() {
        if let Some(only) = c.only_reg {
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
        let mut worst_b = -1e9_f64;
        let mut worst_info = String::new();
        let mut failing_cells = Vec::new();

        let dedup = pareto_dedup_cells(cfg.n, &active_cells);
        for &(r, s_max, d_cell) in &dedup {
            let a = cfg.n - s_max;
            let m = cfg.n - 1 - r;
            let h_val = match hw_all.iter().find(|e| e.r == r) {
                Some(e) => e.h_val.clone(),
                None => continue,
            };
            let log_d = (d_cell as f64).ln();
            let log_h = h_val.log_abs_f64();
            // Compute standard RPP caps (coloop-lambda)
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

            let mut best_cell_b = f64::INFINITY;
            let mut best_mode = PoolMode::Hkz3;
            let mut best_f_cur = Vec::new();
            let mut best_ll = 0.0;
            let mut best_bpdd = bp_f;
            for mode in [PoolMode::Hkz3, PoolMode::Vor2D] {
                let use_vor = mode == PoolMode::Vor2D;
                let mut f_cur = f0_f.clone();
                let mut lp = eval_pooling_log_plast(&f_cur, use_vor);
                let mut b_cur = 0.5 * (cfg.n as f64) * (log_d - log_h - lp);
                let mut ll_cur = log_d - lp;
                let mut b_pdd = b_cur.min(bp_f);
                for _ in 0..16 {
                    if b_cur <= b_lo_f {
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
                        let mut ok_f = |fv: f64| -> bool {
                            for kk in 2..=k_max {
                                let ok = if c.is_boost {
                                    s2_boost_check_f(
                                        cfg.n, j, kk, s_max, w_lo_f, w_hi_f, fv, eta_sq_f,
                                        b_pdd, b_lo_f, log_nq_f, log_d_base, &pdd_losses,
                                        &cfg.subset_dmax, r, ll_cur, &mut s2_cache,
                                    )
                                } else {
                                    fast_s2_check_jk_float(
                                        cfg.n, j, kk, w_lo_f, w_hi_f, fv, eta_sq_f,
                                        b_pdd, b_lo_f, log_nq_f, log_d_base, &pdd_losses,
                                        &cfg.subset_dmax, r, ll_cur, 0.0, true, &mut s2_cache,
                                    )
                                };
                                if !ok {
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
                            for _ in 0..12 {
                                let mid = if lo_f > 0.0 { (lo_f * hi_f).sqrt() } else { 0.5 * (lo_f + hi_f) };
                                if ok_f(mid) {
                                    bf = mid;
                                    lo_f = mid;
                                } else {
                                    hi_f = mid;
                                }
                            }
                            if bf > f_cur[j - 1] * 1.001 {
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
                if b_cur < best_cell_b {
                    best_cell_b = b_cur;
                    best_mode = mode;
                    best_f_cur = f_cur;
                    best_ll = ll_cur;
                    best_bpdd = b_pdd;
                }
            }

            if best_cell_b > worst_b {
                worst_b = best_cell_b;
                worst_info = format!("(r={}, a={}, d={}, sMax={}, mode={:?})", r, a, d_cell, s_max, best_mode);
            }
            if best_cell_b > b_lo_f {
                failing_cells.push((best_cell_b, r, a, d_cell, s_max, best_mode, best_f_cur, fcap_f, best_ll, best_bpdd));
            }
        }

        if !failing_cells.is_empty() {
            failing_cells.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
            println!(
                "  FAIL reg[{}] [{:.4}, {:.4}]: {} failing cells, worst B={:.3} (target {:.3}, gap={:+.3}) {}",
                reg_idx, w_lo_f, w_hi_f, failing_cells.len(), worst_b, b_lo_f, worst_b - b_lo_f, worst_info
            );
            for (b_cur, r, a, d_cell, s_max, mode, f_cur, fcap_f, ll_cur, b_pdd) in failing_cells.iter().take(3) {
                let m = cfg.n - 1 - r;
                println!(
                    "    cell (r={}, a={}, d={}, sMax={}, mode={:?}): B_cur={:.3} (gap={:+.3}), b_pdd={:.3}, ll={:.3}",
                    r, a, d_cell, s_max, mode, b_cur, b_cur - b_lo_f, b_pdd, ll_cur
                );
                for j in 1..=m {
                    let fv = f_cur[j - 1];
                    let fc = fcap_f[j - 1];
                    let ratio = fv / fc;
                    let eta_sq_f = eta_for_mode(*mode, j).to_f64();
                    let k_max = if *s_max < j { cfg.n - j - 1 } else { cfg.n - j };
                    let fv_test = (fv * 1.05).min(fc);
                    let mut blockers = Vec::new();
                    if ratio < 0.999 {
                        for kk in 2..=k_max {
                            let ok = if c.is_boost {
                                s2_boost_check_f(
                                    cfg.n, j, kk, *s_max, w_lo_f, w_hi_f, fv_test, eta_sq_f,
                                    *b_pdd, b_lo_f, log_nq_f, log_d_base, &pdd_losses,
                                    &cfg.subset_dmax, *r, *ll_cur, &mut s2_cache,
                                )
                            } else {
                                fast_s2_check_jk_float(
                                    cfg.n, j, kk, w_lo_f, w_hi_f, fv_test, eta_sq_f,
                                    *b_pdd, b_lo_f, log_nq_f, log_d_base, &pdd_losses,
                                    &cfg.subset_dmax, *r, *ll_cur, 0.0, true, &mut s2_cache,
                                )
                            };
                            if !ok {
                                // Check if t3wBoost or rhoT3wBoost would clear it!
                                let ok_boost = s2_boost_check_f(
                                    cfg.n, j, kk, *s_max, w_lo_f, w_hi_f, fv_test, eta_sq_f,
                                    *b_pdd, b_lo_f, log_nq_f, log_d_base, &pdd_losses,
                                    &cfg.subset_dmax, *r, *ll_cur, &mut s2_cache,
                                );
                                let qpc = q_prod_cap_w_quartic_f(256, w_hi_f, j);
                                let th2 = qpc * (fv_test / (j as f64)).powi(j as i32) / eta_sq_f;
                                let dm = cfg.subset_dmax.get(cfg.n - kk).copied().unwrap_or(0);
                                let gp = smallest_valid_gp(kk, &n_q, &cfg.facs, &BigRat::from_f64_ceil(*b_pdd, 10));
                                let d_eff = if dm > 0 && (dm as u128) < gp.saturating_sub(1) { dm as f64 } else { (gp.saturating_sub(1)) as f64 };
                                let rho_hi = d_eff * d_eff * th2;
                                let lag_b = if rho_hi < 1.0 {
                                    0.5 * (s2_cache.stage2_lagrange_log_f(cfg.n, kk, *r, w_lo_f, w_hi_f, rho_hi) + (cfg.n as f64) * ll_cur)
                                } else {
                                    9999.0
                                };
                                blockers.push(format!(
                                    "k={}(d_eff={:.0},rho={:.3e},lagB={:.2},boostOk={})",
                                    kk, d_eff, rho_hi, lag_b, ok_boost
                                ));
                            }
                        }
                    }
                    // Also check anisoFull RPP cap for j when ratio >= 0.999
                    let aniso_note = if ratio >= 0.999 {
                        let prev_q: Vec<BigRat> = f_cur.iter().map(|&x| BigRat::from_f64_ceil(x, 10000)).collect();
                        let (r_aniso, _ent) = synthesize_rpp_n2_entry(
                            cfg.n, j, *s_max, w_lo, w_hi, &[], &prev_q, None, 10, &mut rpp_sc,
                        );
                        let aniso_cap = 4.0 * r_aniso.to_f64().powi(2);
                        format!(" [RPP_CAP_HIT! aniso_cap={:.5} ({:+.2}%)]", aniso_cap, 100.0 * (aniso_cap / fc - 1.0))
                    } else {
                        String::new()
                    };
                    println!(
                        "      j={:2}: f={:.6} / cap={:.6} ({:5.1}%){} blockers={:?}",
                        j, fv, fc, 100.0 * ratio, aniso_note, blockers
                    );
                }
            }
        } else {
            println!("  PASS reg[{}] [{:.4}, {:.4}]: worst B={:.3} (target {:.3}) {}", reg_idx, w_lo_f, w_hi_f, worst_b, b_lo_f, worst_info);
        }
    }
}

fn main() {
    let r = |a: i128, b: i128| BigRat::from_i128(a, b);
    let cases = vec![
        ChokeCase {
            name: "k=21 Boost 876->875 @ 702.15 (K21_702)",
            k: 21,
            d512: false,
            preset: "K21_702",
            b_target: r(14043, 20),
            b_prior: r(876, 1),
            b_round: r(875, 1),
            is_boost: true,
            is_coarse: true,
            only_reg: None,
        },
        ChokeCase {
            name: "k=20 Boost 745->710 @ 609.5 (K20_611)",
            k: 20,
            d512: false,
            preset: "K20_611",
            b_target: r(1219, 2),
            b_prior: r(745, 1),
            b_round: r(710, 1),
            is_boost: true,
            is_coarse: true,
            only_reg: None,
        },
        ChokeCase {
            name: "k=19 D512 Early-N2 587.8->587.6 @ 531.5 reg[8] (K19_532)",
            k: 19,
            d512: true,
            preset: "K19_532",
            b_target: r(1063, 2),
            b_prior: r(2939, 5),
            b_round: r(2938, 5),
            is_boost: false,
            is_coarse: false,
            only_reg: Some(8),
        },
    ];
    for c in &cases {
        diagnose_case(c);
    }
}
