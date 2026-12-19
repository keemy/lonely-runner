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
    stage0_fj_q, synthesize_calc_table_for_n, synthesize_rpp_n2_entry, RppSubCache,
};
use crate::qmath::{q_prod_cap_w_quartic_f, t3w_boost_f};
use crate::solver::compute_nq_floor;
use crate::stage2::{fast_s2_check_jk_float, pdd_loss_log, smallest_valid_gp, Stage2Cache};
use crate::types::PoolMode;
use std::path::Path;

fn eval_cell_with_opts(
    n: usize,
    r: usize,
    s_max: usize,
    d_cell: u64,
    w_lo: &BigRat,
    w_hi: &BigRat,
    h_val: &BigRat,
    b_prior: f64,
    b_round: f64,
    log_nq_f: f64,
    log_d_base: f64,
    pdd_losses: &[f64],
    subset_dmax: &[u64],
    ge_list: &[(usize, BigRat)],
    tail_le: Option<(usize, &BigRat)>,
    use_boost: bool,
    use_aniso: bool,
    rpp_sc: &mut RppSubCache,
    s2_cache: &mut Stage2Cache,
) -> (f64, PoolMode, Vec<f64>, Vec<f64>, f64) {
    let m = n - 1 - r;
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let log_d = (d_cell as f64).ln();
    let log_h = h_val.log_abs_f64();

    let (s_cut_head, wf_cut_head) = ge_list
        .first()
        .map(|(a, b)| (*a, b.to_f64()))
        .unwrap_or((0, 0.0));
    let rpp_per_s = compute_rpp_per_s_f(n, m, w_lo_f, w_hi_f, s_cut_head, wf_cut_head);

    let mut f0_f = Vec::with_capacity(m);
    let mut fcap_ign = Vec::with_capacity(m);
    for j in 1..=m {
        f0_f.push(stage0_fj_q(n, j).to_f64());
        let cap_s = s_max.min(j);
        let mut r_best = f64::INFINITY;
        for s in 0..=cap_s {
            if s < rpp_per_s[j].len() {
                r_best = r_best.min(rpp_per_s[j][s]);
            }
        }
        fcap_ign.push(4.0 * r_best * r_best);
    }

    let mut best_b = f64::INFINITY;
    let mut best_mode = PoolMode::Hkz3;
    let mut best_f = Vec::new();
    let mut best_cap = fcap_ign.clone();
    let mut best_ll = 0.0;

    for mode in [PoolMode::Hkz3, PoolMode::Vor2D] {
        let use_vor = mode == PoolMode::Vor2D;
        let mut f_cur = f0_f.clone();
        let mut fcap_cur = fcap_ign.clone();
        let mut lp = eval_pooling_log_plast(&f_cur, use_vor);
        let mut b_cur = 0.5 * (n as f64) * (log_d - log_h - lp);
        let mut ll_cur = log_d - lp;
        let mut b_pdd = b_cur.min(b_prior);

        for _ in 0..16 {
            if b_cur <= b_round {
                break;
            }
            if use_aniso && mode == PoolMode::Hkz3 {
                let prev_q: Vec<BigRat> = f_cur.iter().map(|&x| BigRat::from_f64_floor(x, 10000)).collect();
                for j in 1..=m {
                    if f_cur[j - 1] >= fcap_cur[j - 1] * 0.95 {
                        let (fj_an, _) = synthesize_rpp_n2_entry(n, j, s_max, w_lo, w_hi, ge_list, &prev_q, None, 10, rpp_sc);
                        let cap_an = fj_an.to_f64();
                        if cap_an > fcap_cur[j - 1] {
                            fcap_cur[j - 1] = cap_an;
                        }
                    }
                }
            }
            let mut f_nxt = f_cur.clone();
            let mut moved = false;
            for j in 1..=m {
                if f_cur[j - 1] >= fcap_cur[j - 1] - 1e-12 {
                    continue;
                }
                let eta_sq_f = eta_for_mode(mode, j).to_f64();
                let k_max = if s_max < j { n - j - 1 } else { n - j };
                let allow_ed = s_max < j;
                let mut ok_f = |fv: f64| -> bool {
                    for kk in 2..=k_max {
                        if use_boost
                            && t3w_boost_f(n as i32, kk as i32, allow_ed, w_hi_f, w_hi_f, fv * 0.999, &[0.01, 0.05, 0.2, 0.4])
                        {
                            continue;
                        }
                        let qpc = q_prod_cap_w_quartic_f(256, w_hi_f, j);
                        let th2 = qpc * (fv / (j as f64)).powi(j as i32) / eta_sq_f;
                        let dm = subset_dmax.get(n - kk).copied().unwrap_or(0) as f64;
                        let log_base = log_nq_f + log_d_base - pdd_losses[kk];
                        let gp_f = if b_pdd <= log_base {
                            2.0
                        } else {
                            ((b_pdd - log_base) / ((kk - 1) as f64)).exp().ceil().max(2.0)
                        };
                        let d_cap = if dm > 0.0 && dm < gp_f - 1.0 { dm } else { gp_f - 1.0 };
                        let rho_hi = d_cap * d_cap * th2;
                        if use_boost
                            && t3w_boost_f(n as i32, kk as i32, allow_ed, w_hi_f, rho_hi * w_hi_f * 0.995, fv * 0.999, &[0.05, 0.2])
                        {
                            continue;
                        }
                        // Check tailGe!
                        let mut ge_killed = false;
                        for (s_t, w_cut) in ge_list {
                            if 1 <= *s_t && *s_t <= n && n - *s_t <= kk && rho_hi * w_hi_f < w_cut.to_f64() {
                                ge_killed = true;
                                break;
                            }
                        }
                        if ge_killed {
                            continue;
                        }
                        if fast_s2_check_jk_float(
                            n, j, kk, w_lo_f, w_hi_f, fv, eta_sq_f, b_pdd, b_round, log_nq_f,
                            log_d_base, pdd_losses, subset_dmax, r, ll_cur, 0.0, true, s2_cache,
                        ) {
                            continue;
                        }
                        // Also check tailLeLagrange if tail_le is Some!
                        if let Some((s_t, w_cut)) = tail_le {
                            if rho_hi < 1.0 {
                                let t_size = n - s_t;
                                let w_cut_f = w_cut.to_f64();
                                let is_sharp = rho_hi < 0.5 / w_hi_f;
                                // Quick check using optimal mu_C, mu_T, mu_E
                                let mut tl_ok = false;
                                let mu_c_opt = ((kk as f64) / (rho_hi * w_hi_f).max(1e-36)).max(0.0);
                                let mu_t_opt = ((t_size as f64) / w_cut_f.max(1e-36)).max(0.0);
                                let nf = n as f64;
                                let ln_lo = w_lo_f.ln();
                                let ln_hi = w_hi_f.ln();
                                let n_ln2 = nf * std::f64::consts::LN_2;
                                let target_log = 2.0 * b_round - nf * ll_cur;
                                'outer: for &mc_m in &[0.5, 1.0, 2.0] {
                                    let mu_c = mu_c_opt * mc_m;
                                    let (lic, loc) = log_min_mout(n, mu_c);
                                    for &mt_m in &[0.5, 1.0, 2.0] {
                                        let mu_t = mu_t_opt * mt_m;
                                        let (lit, lot) = log_min_mout(n, mu_t);
                                        for &mu_e in &[0.0, 2.0, 8.0] {
                                            let (lie, loe) = log_min_mout(n, mu_e);
                                            let alpha = mu_c * rho_hi + mu_e;
                                            let beta = (if is_sharp { 0.5 * mu_e } else { 0.0 }) - mu_t * w_cut_f;
                                            let end = (alpha * w_lo_f - beta - nf * ln_lo)
                                                .max(alpha * w_hi_f - beta - nf * ln_hi);
                                            let mut worst = -1e300_f64;
                                            let na_lo = (kk + t_size).saturating_sub(n);
                                            let na_hi = kk.min(t_size);
                                            for na in na_lo..=na_hi {
                                                let n1 = if mu_t <= mu_c { kk } else { kk - na };
                                                let n2 = if mu_t <= mu_c { t_size - na } else { t_size };
                                                let n3 = n - n1 - n2;
                                                for r1 in 0..=r.min(n1) {
                                                    for r2 in 0..=(r - r1).min(n2) {
                                                        let r3 = r - r1 - r2;
                                                        if n3 < r3 { continue; }
                                                        let p12 = end
                                                            + (r1 as f64) * lic + ((n1 - r1) as f64) * loc
                                                            + (r2 as f64) * lit + ((n2 - r2) as f64) * lot;
                                                        let v = if is_sharp {
                                                            let bi = if r3 >= 1 { p12 + ((r3 - 1) as f64) * lie + ((n3 - r3) as f64) * loe } else { -1e300 };
                                                            let bo = if r3 + 1 <= n3 { -n_ln2 + p12 + (r3 as f64) * lie + ((n3 - 1 - r3) as f64) * loe } else { -1e300 };
                                                            bi.max(bo)
                                                        } else {
                                                            p12 + (r3 as f64) * lie + ((n3 - r3) as f64) * loe
                                                        };
                                                        if v > worst { worst = v; }
                                                    }
                                                }
                                            }
                                            if worst < target_log {
                                                tl_ok = true;
                                                break 'outer;
                                            }
                                        }
                                    }
                                }
                                if tl_ok {
                                    continue;
                                }
                            }
                        }
                        return false;
                    }
                    true
                };
                if ok_f(fcap_cur[j - 1]) {
                    f_nxt[j - 1] = fcap_cur[j - 1];
                    moved = true;
                } else {
                    let (mut lo_f, mut hi_f) = (f_cur[j - 1], fcap_cur[j - 1]);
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
            b_cur = 0.5 * (n as f64) * (log_d - log_h - lp);
            ll_cur = ll_cur.min(log_d - lp);
            b_pdd = b_pdd.min(b_cur);
        }
        if b_cur < best_b {
            best_b = b_cur;
            best_mode = mode;
            best_f = f_cur;
            best_cap = fcap_cur;
            best_ll = ll_cur;
        }
    }
    (best_b, best_mode, best_f, best_cap, best_ll)
}

fn log_min_mout(n: usize, mu_f: f64) -> (f64, f64) {
    let nf = n as f64;
    let t_in = if mu_f == 0.0 {
        1.0
    } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..36 {
            let mid = 0.5 * (lo + hi);
            let m8 = mid.powi(8);
            let op = 1.0 + mid;
            if mu_f * m8 * (8.0 + 7.0 * mid) / (op * op) <= 8.0 { lo = mid; } else { hi = mid; }
        }
        0.5 * (lo + hi)
    };
    let lm_in = 8.0 * t_in.ln() - mu_f * t_in.powi(8) / (1.0 + t_in);
    let nm8 = (n - 8) as f64;
    let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
    for _ in 0..36 {
        let mid = 0.5 * (lo + hi);
        let m8 = mid.powi(8);
        if nm8 * mid + mu_f * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 { lo = mid; } else { hi = mid; }
    }
    let t_out = 0.5 * (lo + hi);
    let lm_out = 8.0 * t_out.ln() - nf * (1.0 + t_out).ln() - mu_f * t_out.powi(8) / (1.0 + t_out);
    (lm_in, lm_out)
}

fn main() {
    let r_q = |a: i128, b: i128| BigRat::from_i128(a, b);
    let sieve_dir = Path::new("LonelyRunner/Sieve");

    // 1. Deep dive on k=19 D512 reg[8] [22/25, 183/200] (0.880..0.915) 587.8->587.6 @ 531.5
    {
        println!("=== DEEP DIVE 1: k=19 D512 reg[8] [0.880, 0.915] 587.8->587.6 @ 531.5 ===");
        let mut cfg = KConfig::for_k(19).unwrap();
        cfg.d_base = 7_449_361_920;
        cfg.facs[0] = (2, 9);
        let preset = CapPreset::from_name("K19_532").unwrap();
        let (_, active_cells) = build_n2_caps(sieve_dir, cfg.n, cfg.r_hi, &preset.overrides).unwrap();
        let calc_table = synthesize_calc_table_for_n(cfg.n);
        let (n_q, _) = compute_nq_floor(cfg.d_base, &r_q(1063, 2)).unwrap();
        let pdd_losses: Vec<f64> = (0..=cfg.n).map(|s| if s == 0 { 0.0 } else { pdd_loss_log(&cfg.facs, s) }).collect();
        let w_lo = r_q(22, 25);
        let w_hi = r_q(183, 200);
        let dedup = pareto_dedup_cells(cfg.n, &active_cells);
        let ranks: Vec<usize> = { let mut rs: Vec<usize> = active_cells.iter().map(|&(r, _, _)| r).collect(); rs.sort(); rs.dedup(); rs };
        let mut rpp_sc = RppSubCache::default();
        let mut s2_cache = Stage2Cache::default();
        let hw_all = compute_best_hw_all_ranks_cached(cfg.n, &ranks, &w_lo, &w_hi, &calc_table, None, &mut rpp_sc);
        // Test the failing cell (r=6, s_max=0, d=58412) under different tailGe / tailLe / boost / aniso combos!
        let (r, s_max, d_cell) = *dedup.iter().find(|&&(r, s, _)| r == 6 && s == 0).unwrap();
        let h_val = &hw_all.iter().find(|e| e.r == r).unwrap().h_val;
        let ge_std = vec![(3usize, r_q(1, 1000)), (3, r_q(1, 200)), (4, r_q(1, 100))];
        let ge_ext = vec![(6usize, r_q(1, 100)), (6, r_q(1, 1000)), (3, r_q(1, 200))];
        for (label, ge, tl, ub, ua) in [
            ("uncut N2 (no boost)", vec![], None, false, true),
            ("uncut FUSED (boost+aniso)", vec![], None, true, true),
            ("tailGe std (no boost)", ge_std.clone(), None, false, true),
            ("tailGe std + BOOST", ge_std.clone(), None, true, true),
            ("tailGe (6,1e-2) + BOOST", ge_ext.clone(), None, true, true),
            ("tailLe(3,1e-3) no boost", vec![], Some((3usize, r_q(1, 1000))), false, true),
            ("tailLe(3,1e-3) + BOOST", vec![], Some((3usize, r_q(1, 1000))), true, true),
            ("tailLe(6,1e-3) + BOOST", vec![], Some((6usize, r_q(1, 1000))), true, true),
        ] {
            let hw_cur = if let Some((st, ref wc)) = tl {
                let hw_tl = compute_best_hw_all_ranks_cached(cfg.n, &ranks, &w_lo, &w_hi, &calc_table, Some((st, wc)), &mut rpp_sc);
                hw_tl.iter().find(|e| e.r == r).unwrap().h_val.clone()
            } else {
                h_val.clone()
            };
            let tl_ref = tl.as_ref().map(|(s, w)| (*s, w));
            let (b_cur, mode, _, _, _) = eval_cell_with_opts(
                cfg.n, r, s_max, d_cell, &w_lo, &w_hi, &hw_cur, 587.8, 587.6,
                n_q.log_f64(), (cfg.d_base as f64).ln(), &pdd_losses, &cfg.subset_dmax,
                &ge, tl_ref, ub, ua, &mut rpp_sc, &mut s2_cache,
            );
            println!("  {:30} -> B_cur={:.3} (tgt 587.6, mode={:?})", label, b_cur, mode);
        }
    }

    // 2. Deep dive on k=21 reg[11] [3.10, 3.80] 876->875 @ 702.15
    {
        println!("\n=== DEEP DIVE 2: k=21 reg[11] [3.10, 3.80] 876->875 @ 702.15 ===");
        let cfg = KConfig::for_k(21).unwrap();
        let preset = CapPreset::from_name("K21_702").unwrap();
        let (_, active_cells) = build_n2_caps(sieve_dir, cfg.n, cfg.r_hi, &preset.overrides).unwrap();
        let calc_table = synthesize_calc_table_for_n(cfg.n);
        let (n_q, _) = compute_nq_floor(cfg.d_base, &r_q(14043, 20)).unwrap();
        let pdd_losses: Vec<f64> = (0..=cfg.n).map(|s| if s == 0 { 0.0 } else { pdd_loss_log(&cfg.facs, s) }).collect();
        let w_lo = r_q(31, 10);
        let w_hi = r_q(19, 5);
        let dedup = pareto_dedup_cells(cfg.n, &active_cells);
        let ranks: Vec<usize> = { let mut rs: Vec<usize> = active_cells.iter().map(|&(r, _, _)| r).collect(); rs.sort(); rs.dedup(); rs };
        let mut rpp_sc = RppSubCache::default();
        let mut s2_cache = Stage2Cache::default();
        let hw_all = compute_best_hw_all_ranks_cached(cfg.n, &ranks, &w_lo, &w_hi, &calc_table, None, &mut rpp_sc);
        let (r, s_max, d_cell) = *dedup.iter().find(|&&(r, s, _)| r == 6 && s == 1).unwrap();
        let h_val = &hw_all.iter().find(|e| e.r == r).unwrap().h_val;
        for (label, ge, tl, ub, ua) in [
            ("Boost only (current)", vec![], None, true, false),
            ("Boost + anisoFull", vec![], None, true, true),
            ("tailGe (14, 1/10) + Boost", vec![(14usize, r_q(1, 10))], None, true, true),
            ("tailLe (14, 1/10) + Boost", vec![], Some((14usize, r_q(1, 10))), true, true),
            ("tailGe (12, 1/10) + Boost", vec![(12usize, r_q(1, 10))], None, true, true),
            ("tailLe (12, 1/10) + Boost", vec![], Some((12usize, r_q(1, 10))), true, true),
            ("tailGe (10, 1/20) + Boost", vec![(10usize, r_q(1, 20))], None, true, true),
            ("tailLe (10, 1/20) + Boost", vec![], Some((10usize, r_q(1, 20))), true, true),
            ("tailGe (14, 1/20) + Boost", vec![(14usize, r_q(1, 20))], None, true, true),
            ("tailLe (14, 1/20) + Boost", vec![], Some((14usize, r_q(1, 20))), true, true),
        ] {
            let hw_cur = if let Some((st, ref wc)) = tl {
                let hw_tl = compute_best_hw_all_ranks_cached(cfg.n, &ranks, &w_lo, &w_hi, &calc_table, Some((st, wc)), &mut rpp_sc);
                hw_tl.iter().find(|e| e.r == r).unwrap().h_val.clone()
            } else {
                h_val.clone()
            };
            let tl_ref = tl.as_ref().map(|(s, w)| (*s, w));
            let (b_cur, mode, _, _, _) = eval_cell_with_opts(
                cfg.n, r, s_max, d_cell, &w_lo, &w_hi, &hw_cur, 876.0, 875.0,
                n_q.log_f64(), (cfg.d_base as f64).ln(), &pdd_losses, &cfg.subset_dmax,
                &ge, tl_ref, ub, ua, &mut rpp_sc, &mut s2_cache,
            );
            println!("  {:30} -> B_cur={:.3} (tgt 875.0, mode={:?})", label, b_cur, mode);
        }
    }

    // 3. Deep dive on k=20 reg[11] [3.10, 3.80] 745->710 @ 609.5
    {
        println!("\n=== DEEP DIVE 3: k=20 reg[11] [3.10, 3.80] 745->710 @ 609.5 ===");
        let cfg = KConfig::for_k(20).unwrap();
        let preset = CapPreset::from_name("K20_611").unwrap();
        let (_, active_cells) = build_n2_caps(sieve_dir, cfg.n, cfg.r_hi, &preset.overrides).unwrap();
        let calc_table = synthesize_calc_table_for_n(cfg.n);
        let (n_q, _) = compute_nq_floor(cfg.d_base, &r_q(1219, 2)).unwrap();
        let pdd_losses: Vec<f64> = (0..=cfg.n).map(|s| if s == 0 { 0.0 } else { pdd_loss_log(&cfg.facs, s) }).collect();
        let w_lo = r_q(31, 10);
        let w_hi = r_q(19, 5);
        let dedup = pareto_dedup_cells(cfg.n, &active_cells);
        let ranks: Vec<usize> = { let mut rs: Vec<usize> = active_cells.iter().map(|&(r, _, _)| r).collect(); rs.sort(); rs.dedup(); rs };
        let mut rpp_sc = RppSubCache::default();
        let mut s2_cache = Stage2Cache::default();
        let hw_all = compute_best_hw_all_ranks_cached(cfg.n, &ranks, &w_lo, &w_hi, &calc_table, None, &mut rpp_sc);
        let (r, s_max, d_cell) = *dedup.iter().find(|&&(r, s, _)| r == 5 && s == 11).unwrap();
        let h_val = &hw_all.iter().find(|e| e.r == r).unwrap().h_val;
        for (label, ge, tl, ub, ua) in [
            ("Boost only (current)", vec![], None, true, false),
            ("Boost + anisoFull", vec![], None, true, true),
            ("tailGe (14, 1/5) + Boost", vec![(14usize, r_q(1, 5))], None, true, true),
            ("tailLe (14, 1/5) + Boost", vec![], Some((14usize, r_q(1, 5))), true, true),
            ("tailGe (13, 1/5) + Boost", vec![(13usize, r_q(1, 5))], None, true, true),
            ("tailLe (13, 1/5) + Boost", vec![], Some((13usize, r_q(1, 5))), true, true),
            ("tailGe (12, 1/10) + Boost", vec![(12usize, r_q(1, 10))], None, true, true),
            ("tailLe (12, 1/10) + Boost", vec![], Some((12usize, r_q(1, 10))), true, true),
        ] {
            let hw_cur = if let Some((st, ref wc)) = tl {
                let hw_tl = compute_best_hw_all_ranks_cached(cfg.n, &ranks, &w_lo, &w_hi, &calc_table, Some((st, wc)), &mut rpp_sc);
                hw_tl.iter().find(|e| e.r == r).unwrap().h_val.clone()
            } else {
                h_val.clone()
            };
            let tl_ref = tl.as_ref().map(|(s, w)| (*s, w));
            let (b_cur, mode, _, _, _) = eval_cell_with_opts(
                cfg.n, r, s_max, d_cell, &w_lo, &w_hi, &hw_cur, 745.0, 710.0,
                n_q.log_f64(), (cfg.d_base as f64).ln(), &pdd_losses, &cfg.subset_dmax,
                &ge, tl_ref, ub, ua, &mut rpp_sc, &mut s2_cache,
            );
            println!("  {:30} -> B_cur={:.3} (tgt 710.0, mode={:?})", label, b_cur, mode);
        }
    }
}
