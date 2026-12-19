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
use crate::caps::{build_n2_caps, max_odd_le, pareto_dedup_cells, CapPreset, KConfig};
use crate::hw_rpp::{
    compute_best_hw_all_ranks_cached, compute_rpp_per_s_f, eta_for_mode, eval_pooling_log_plast,
    stage0_fj_q, synthesize_calc_table_for_n, RppSubCache,
};
use crate::qmath::{q_prod_cap_w_quartic_f, t3w_boost_f};
use crate::solver::compute_nq_floor;
use crate::stage2::{fast_s2_check_jk_float, pdd_loss_log, Stage2Cache};
use crate::types::PoolMode;
use std::path::Path;

fn check_point_w(
    label: &str,
    k_runners: usize,
    preset_name: &str,
    d512: bool,
    b_target: BigRat,
    b_prior: f64,
    b_round: f64,
    w_lo: BigRat,
    w_hi: BigRat,
    target_r: usize,
    target_smax: usize,
    use_boost: bool,
) {
    let mut cfg = KConfig::for_k(k_runners).unwrap();
    if d512 {
        cfg.d_base = 7_449_361_920;
        cfg.facs[0] = (2, 9);
    }
    let preset = CapPreset::from_name(preset_name).unwrap();
    let sieve_dir = Path::new("LonelyRunner/Sieve");
    let (_, active_cells) = build_n2_caps(sieve_dir, cfg.n, cfg.r_hi, &preset.overrides).unwrap();
    let calc_table = synthesize_calc_table_for_n(cfg.n);
    let (n_q, _) = compute_nq_floor(cfg.d_base, &b_target).unwrap();
    let pdd_losses: Vec<f64> = (0..=cfg.n).map(|s| if s == 0 { 0.0 } else { pdd_loss_log(&cfg.facs, s) }).collect();
    let dedup = pareto_dedup_cells(cfg.n, &active_cells);
    let (r, s_max, d_cell) = *dedup.iter().find(|&&(r, s, _)| r == target_r && s == target_smax).unwrap();
    let m = cfg.n - 1 - r;
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let mut rpp_sc = RppSubCache::default();
    let mut s2_cache = Stage2Cache::default();
    let hw_all = compute_best_hw_all_ranks_cached(cfg.n, &[r], &w_lo, &w_hi, &calc_table, None, &mut rpp_sc);
    let h_val = &hw_all[0].h_val;
    let rpp_per_s = compute_rpp_per_s_f(cfg.n, m, w_lo_f, w_hi_f, 0, 0.0);
    let mut f0_f = Vec::with_capacity(m);
    let mut fcap_f = Vec::with_capacity(m);
    for j in 1..=m {
        f0_f.push(stage0_fj_q(cfg.n, j).to_f64());
        let cap_s = s_max.min(j);
        let mut r_best = f64::INFINITY;
        for s in 0..=cap_s {
            if s < rpp_per_s[j].len() { r_best = r_best.min(rpp_per_s[j][s]); }
        }
        fcap_f.push(4.0 * r_best * r_best);
    }
    let log_d = (d_cell as f64).ln();
    let log_h = h_val.log_abs_f64();
    let log_nq_f = n_q.log_f64();
    let log_d_base = (cfg.d_base as f64).ln();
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
                        if use_boost && t3w_boost_f(cfg.n as i32, kk as i32, allow_ed, w_hi_f, w_hi_f, fv * 0.999, &[0.01, 0.05, 0.2, 0.4]) {
                            continue;
                        }
                        if use_boost {
                            let qpc = q_prod_cap_w_quartic_f(256, w_hi_f, j);
                            let th2 = qpc * (fv / (j as f64)).powi(j as i32) / eta_sq_f;
                            let dm = cfg.subset_dmax.get(cfg.n - kk).copied().unwrap_or(0) as f64;
                            let log_base = log_nq_f + log_d_base - pdd_losses[kk];
                            let gp_f = if b_pdd <= log_base { 2.0 } else { ((b_pdd - log_base) / ((kk - 1) as f64)).exp().ceil().max(2.0) };
                            let d_cap = if dm > 0.0 && dm < gp_f - 1.0 { dm } else { gp_f - 1.0 };
                            if t3w_boost_f(cfg.n as i32, kk as i32, allow_ed, w_hi_f, d_cap * d_cap * th2 * w_hi_f * 0.995, fv * 0.999, &[0.05, 0.2]) {
                                continue;
                            }
                        }
                        if !fast_s2_check_jk_float(
                            cfg.n, j, kk, w_lo_f, w_hi_f, fv, eta_sq_f, b_pdd, b_round,
                            log_nq_f, log_d_base, &pdd_losses, &cfg.subset_dmax, r, ll_cur, 0.0, true, &mut s2_cache,
                        ) {
                            return false;
                        }
                    }
                    true
                };
                if ok_f(fcap_f[j - 1]) {
                    f_nxt[j - 1] = fcap_f[j - 1]; moved = true;
                } else {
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
    println!("  {:42}: [{:.4}, {:.4}] H_W={:.2} -> B={:.3} (tgt {:.1})", label, w_lo_f, w_hi_f, h_val.to_f64(), best_b, b_round);
}

fn main() {
    let r = |a: i128, b: i128| BigRat::from_i128(a, b);
    println!("=== POINT-W vs INTERVAL-W SENSITIVITY ===");
    check_point_w("k=21 reg[11] full [3.10, 3.80]", 21, "K21_702", false, r(14043, 20), 876.0, 875.0, r(31, 10), r(19, 5), 6, 1, true);
    check_point_w("k=21 reg[11] point W=3.45", 21, "K21_702", false, r(14043, 20), 876.0, 875.0, r(345, 100), r(345, 100), 6, 1, true);
    check_point_w("k=21 reg[11] point W=3.10", 21, "K21_702", false, r(14043, 20), 876.0, 875.0, r(31, 10), r(31, 10), 6, 1, true);
    check_point_w("k=21 reg[11] point W=3.80", 21, "K21_702", false, r(14043, 20), 876.0, 875.0, r(19, 5), r(19, 5), 6, 1, true);
    check_point_w("k=20 reg[4] full [1.00, 1.12] r=6,s=1", 20, "K20_611", false, r(1219, 2), 745.0, 710.0, r(1, 1), r(112, 100), 6, 1, true);
    check_point_w("k=20 reg[4] point W=1.06 r=6,s=1", 20, "K20_611", false, r(1219, 2), 745.0, 710.0, r(106, 100), r(106, 100), 6, 1, true);
    check_point_w("k=20 reg[4] full [1.00, 1.12] r=5,s=11", 20, "K20_611", false, r(1219, 2), 745.0, 710.0, r(1, 1), r(112, 100), 5, 11, true);
    check_point_w("k=20 reg[4] point W=1.06 r=5,s=11", 20, "K20_611", false, r(1219, 2), 745.0, 710.0, r(106, 100), r(106, 100), 5, 11, true);
    // Also check k=19 D512 reg[8] overflow cell (r=13, s_max=4, d=17^13) and all layers!
    let mut cfg19 = KConfig::for_k(19).unwrap();
    cfg19.d_base = 7_449_361_920;
    cfg19.facs[0] = (2, 9);
    let ov_d = max_odd_le(cfg19.n).pow(cfg19.r_hi as u32);
    println!("\n=== k=19 D512 reg[8] OVERFLOW CELL: r={} d={} sMax={} ===", cfg19.r_hi, ov_d, cfg19.n - 1 - cfg19.r_hi);
    // Check which layer of stage1_ge fails in k=19 reg[8]!
    let sieve_dir = Path::new("LonelyRunner/Sieve");
    let preset19 = CapPreset::from_name("K19_532").unwrap();
    let (_, active19) = build_n2_caps(sieve_dir, cfg19.n, cfg19.r_hi, &preset19.overrides).unwrap();
    let calc19 = synthesize_calc_table_for_n(cfg19.n);
    let (nq19, _) = compute_nq_floor(cfg19.d_base, &r(1063, 2)).unwrap();
    let pdd19: Vec<f64> = (0..=cfg19.n).map(|s| if s == 0 { 0.0 } else { pdd_loss_log(&cfg19.facs, s) }).collect();
    let w_lo = r(22, 25);
    let w_hi = r(183, 200);
    let ranks19: Vec<usize> = { let mut rs: Vec<usize> = active19.iter().map(|&(r, _, _)| r).collect(); rs.push(cfg19.r_hi); rs.sort(); rs.dedup(); rs };
    let mut rpp_sc = RppSubCache::default();
    let mut s2_cache = Stage2Cache::default();
    let hw_std = compute_best_hw_all_ranks_cached(cfg19.n, &ranks19, &w_lo, &w_hi, &calc19, None, &mut rpp_sc);
    // Check overflow cell H_W and B_0!
    let hv_ov = &hw_std.iter().find(|e| e.r == cfg19.r_hi).unwrap().h_val;
    let b0_ov = 0.5 * (cfg19.n as f64) * ((ov_d as f64).ln() - hv_ov.log_abs_f64());
    println!("  overflow cell initial B (no pooling) = {:.3}", b0_ov);
    // Check ALL cells (including overflow) on the 3 stage1_ge layers:
    // L1: tailLe(3, 1/1000), ge=[]
    // L2: tailLe(3, 1/200), ge=[(3, 1/1000)]
    // L3: tailLe(4, 1/100), ge=[(3, 1/200), (3, 1/1000)]
    let mut all_cells = pareto_dedup_cells(cfg19.n, &active19);
    all_cells.push((cfg19.r_hi, cfg19.n - 1 - cfg19.r_hi, ov_d));
    let layers: Vec<(&str, Option<(usize, BigRat)>, Vec<(usize, BigRat)>)> = vec![
        ("L1: tailLe(3, 1/1000)", Some((3, r(1, 1000))), vec![]),
        ("L2: tailLe(3, 1/200) | ge(3, 1e-3)", Some((3, r(1, 200))), vec![(3, r(1, 1000))]),
        ("L3: tailLe(4, 1/100) | ge(3, 5e-3)", Some((4, r(1, 100))), vec![(3, r(1, 200)), (3, r(1, 1000))]),
        ("L4: terminal ge(4, 1e-2; 3, 5e-3)", None, vec![(4, r(1, 100)), (3, r(1, 200)), (3, r(1, 1000))]),
    ];
    for (lname, tl, ge) in &layers {
        let hw_t = compute_best_hw_all_ranks_cached(
            cfg19.n, &ranks19, &w_lo, &w_hi, &calc19,
            tl.as_ref().map(|(s, w)| (*s, w)), &mut rpp_sc,
        );
        let mut worst_b = -1e9_f64;
        let mut worst_c = String::new();
        for &(rr, sm, dc) in &all_cells {
            let m = cfg19.n - 1 - rr;
            let hv = &hw_t.iter().find(|e| e.r == rr).unwrap().h_val;
            let (sc, wc) = ge.first().map(|(a, b)| (*a, b.to_f64())).unwrap_or((0, 0.0));
            let rpp_s = compute_rpp_per_s_f(cfg19.n, m, w_lo.to_f64(), w_hi.to_f64(), sc, wc);
            let mut f0 = Vec::with_capacity(m);
            let mut fcap = Vec::with_capacity(m);
            for j in 1..=m {
                f0.push(stage0_fj_q(cfg19.n, j).to_f64());
                let mut rb = f64::INFINITY;
                for s in 0..=sm.min(j) { if s < rpp_s[j].len() { rb = rb.min(rpp_s[j][s]); } }
                fcap.push(4.0 * rb * rb);
            }
            let log_d = (dc as f64).ln();
            let log_h = hv.log_abs_f64();
            let mut best_b = f64::INFINITY;
            for mode in [PoolMode::Hkz3, PoolMode::Vor2D] {
                let mut fc = f0.clone();
                let mut lp = eval_pooling_log_plast(&fc, mode == PoolMode::Vor2D);
                let mut bc = 0.5 * (cfg19.n as f64) * (log_d - log_h - lp);
                let mut ll = log_d - lp;
                let mut bp = bc.min(587.8);
                for _ in 0..12 {
                    if bc <= 587.6 { break; }
                    let mut fnxt = fc.clone();
                    let mut mv = false;
                    for j in 1..=m {
                        if fc[j - 1] >= fcap[j - 1] - 1e-12 { continue; }
                        let esq = eta_for_mode(mode, j).to_f64();
                        let kmax = if sm < j { cfg19.n - j - 1 } else { cfg19.n - j };
                        let mut ok = |fv: f64| -> bool {
                            for kk in 2..=kmax {
                                let qpc = q_prod_cap_w_quartic_f(256, w_hi.to_f64(), j);
                                let th2 = qpc * (fv / (j as f64)).powi(j as i32) / esq;
                                let dm = cfg19.subset_dmax.get(cfg19.n - kk).copied().unwrap_or(0) as f64;
                                let lb = nq19.log_f64() + (cfg19.d_base as f64).ln() - pdd19[kk];
                                let gp = if bp <= lb { 2.0 } else { ((bp - lb) / ((kk - 1) as f64)).exp().ceil().max(2.0) };
                                let dcap = if dm > 0.0 && dm < gp - 1.0 { dm } else { gp - 1.0 };
                                let rho = dcap * dcap * th2;
                                if ge.iter().any(|(st, wc)| 1 <= *st && *st <= cfg19.n && cfg19.n - *st <= kk && rho * w_hi.to_f64() < wc.to_f64()) {
                                    continue;
                                }
                                if !fast_s2_check_jk_float(
                                    cfg19.n, j, kk, w_lo.to_f64(), w_hi.to_f64(), fv, esq, bp, 587.6,
                                    nq19.log_f64(), (cfg19.d_base as f64).ln(), &pdd19, &cfg19.subset_dmax, rr, ll, 0.0, true, &mut s2_cache,
                                ) { return false; }
                            }
                            true
                        };
                        if ok(fcap[j - 1]) { fnxt[j - 1] = fcap[j - 1]; mv = true; }
                        else {
                            let (mut lo, mut hi) = (fc[j - 1], fcap[j - 1]);
                            let mut bf = lo;
                            for _ in 0..8 {
                                let mid = if lo > 0.0 { (lo * hi).sqrt() } else { 0.5 * (lo + hi) };
                                if ok(mid) { bf = mid; lo = mid; } else { hi = mid; }
                            }
                            if bf > fc[j - 1] * 1.003 { fnxt[j - 1] = bf; mv = true; }
                        }
                    }
                    if !mv { break; }
                    fc = fnxt;
                    lp = eval_pooling_log_plast(&fc, mode == PoolMode::Vor2D);
                    bc = 0.5 * (cfg19.n as f64) * (log_d - log_h - lp);
                    ll = ll.min(log_d - lp);
                    bp = bp.min(bc);
                }
                if bc < best_b { best_b = bc; }
            }
            if best_b > worst_b {
                worst_b = best_b;
                worst_c = format!("(r={},a={},d={},sMax={})", rr, cfg19.n - sm, dc, sm);
            }
        }
        println!("  {:38}: worst B={:.3} (tgt 587.6) {}", lname, worst_b, worst_c);
    }
}
