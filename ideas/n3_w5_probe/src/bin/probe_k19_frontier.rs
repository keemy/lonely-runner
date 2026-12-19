#![allow(dead_code, unused_imports, unused_variables)]

use n3_w5_probe::bigint::{BigRat, BigUint};
use n3_w5_probe::caps::{base_lcm_for_n, build_n2_caps, pareto_dedup_cells, CapPreset, KConfig};
use n3_w5_probe::hw_rpp::{
    build_stage_row_mode, compute_best_hw_all_ranks_cached, eval_pooling_log_plast_mode,
    is_pure_iso_rpp_n3_deep_hkz3, stage0_fj_q, synthesize_calc_table_for_n,
    synthesize_rpp_n3_deep_hkz3_entry, synthesize_rpp_n3_deep_hkz3_pure_iso_entry, RppSubCache,
    HKZ3_SCALE,
};
use n3_w5_probe::solver::{
    build_w_grid_for_round, compute_nq_floor, solve_region_worker, RoundContext, SynthOptions,
};
use n3_w5_probe::stage2::Stage2Cache;
use n3_w5_probe::types::{PoolMode, QuarticRppN3DeepHkz3Entry, SynthMode};
use std::collections::{BTreeSet, HashMap};
use std::path::Path;
use std::time::Instant;

fn r(n: i128, d: i128) -> BigRat {
    BigRat::from_i128(n, d)
}

fn is_prime(x: u64) -> bool {
    if x < 2 { return false; }
    let mut d = 2;
    while d * d <= x {
        if x % d == 0 { return false; }
        d += 1;
    }
    true
}

fn print_prime_thresholds() {
    println!("--- SECTION 2.0: Exact Prime-Retirement Thresholds on k = 19 (D_0 vs D_{{512,243}}) ---");
    let d0: u64 = 232_792_560; // 2^4 * 3^2 * 5 * 7 * 11 * 13 * 17 * 19
    let d_512_243: u64 = d0 * 32 * 27; // 2^9 * 3^5 * ...
    println!("  D_0         = {} (ln = {:.6})", d0, (d0 as f64).ln());
    println!("  D_{{512,243}} = {} (ln = {:.6}, delta = +{:.6} nats)",
        d_512_243, (d_512_243 as f64).ln(), (d_512_243 as f64).ln() - (d0 as f64).ln());
    println!("  {:>6} | {:>14} | {:>14} | {:>14}", "P_max", "ln(D_0*prod)", "ln(D_512_243*p)", "ln(P_max)");
    let mut log_prod = 0.0_f64;
    for p in 23..=691u64 {
        if !is_prime(p) { continue; }
        log_prod += (p as f64).ln();
        if p >= 613 {
            println!("  {:>6} | {:>14.4} | {:>14.4} | {:>14.4}",
                p, (d0 as f64).ln() + log_prod, (d_512_243 as f64).ln() + log_prod, (p as f64).ln());
        }
    }
    // Check starting from p >= 23, 211, 331? Wait: prime_mins in KConfig(19) are 23, 211, 331!
    // What about ALL primes p <= P_max coprime to D_0 (i.e. p >= 23)?
    // Wait: D_512_243 * prod_{23 <= p <= P} p: let's check what P gives ~530.5, 530.0, 529.5!
    // Wait: in Lonely Runner prime cert, N_Q = prod_{p_min <= p <= P_max} p! Let's check p_min = 23, 199, 211, 331!
    for &p_min in &[23u64, 151, 211, 331] {
        let mut lp = 0.0_f64;
        let mut p_at_5305 = 0;
        let mut p_at_5300 = 0;
        let mut p_at_5295 = 0;
        let mut lp_5305 = 0.0;
        let mut lp_5300 = 0.0;
        let mut lp_5295 = 0.0;
        for p in p_min..=900u64 {
            if !is_prime(p) { continue; }
            lp += (p as f64).ln();
            let tot = (d_512_243 as f64).ln() + lp;
            if p_at_5295 == 0 && tot >= 529.5 { p_at_5295 = p; lp_5295 = tot; }
            if p_at_5300 == 0 && tot >= 530.0 { p_at_5300 = p; lp_5300 = tot; }
            if p_at_5305 == 0 && tot >= 530.5 { p_at_5305 = p; lp_5305 = tot; }
        }
        println!("  [D_{{512,243}}, p_min={:>3}]: @529.5->P<={}({:.3}), @530.0->P<={}({:.3}), @530.5->P<={}({:.3})",
            p_min, p_at_5295, lp_5295, p_at_5300, lp_5300, p_at_5305, lp_5305);
    }
    println!();
}

/// Evaluate exact Wave N3-W4 Stage-1 `B_reached` (both Hkz3 and pure-iso Vor2D, plus hypothetical aniso Vor2D)
/// for a cell `(r, s_max, d_cell)` on `[w_lo, w_hi]` with `ge_list`.
#[allow(clippy::too_many_arguments)]
fn eval_cell_stage1_n3w4(
    n: usize,
    r_rank: usize,
    s_max: usize,
    d_cell: u128,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    rpp_steps: usize,
    rpp_sc: &mut RppSubCache,
) -> (f64, f64, f64, Vec<f64>, Vec<bool>, usize) {
    let m = n - 1 - r_rank;
    let mut prev_fs: Vec<BigRat> = Vec::with_capacity(m);
    let mut pure_iso_flags: Vec<bool> = Vec::with_capacity(m);
    let mut tag4_cnt = 0usize;
    let mut all_pure_iso = true;
    for j in 1..=m {
        let pf_floor: Vec<BigRat> = prev_fs.iter().map(|x| x.floor_sig(4)).collect();
        let (fj, ent) = synthesize_rpp_n3_deep_hkz3_entry(
            n, j, s_max, w_lo, w_hi, ge_list, &pf_floor, None, rpp_steps, rpp_sc,
        );
        let pi = is_pure_iso_rpp_n3_deep_hkz3(n, &ent);
        if matches!(ent, QuarticRppN3DeepHkz3Entry::AnisoN3DeepHkz3 { .. }) {
            tag4_cnt += 1;
        }
        if !pi { all_pure_iso = false; }
        pure_iso_flags.push(pi);
        prev_fs.push(fj);
    }
    let fs_f: Vec<f64> = prev_fs.iter().map(|x| x.to_f64()).collect();
    let log_d = (d_cell as f64).ln();
    let log_h = h_val.log_abs_f64();
    let lp_hkz = eval_pooling_log_plast_mode(&fs_f, false, true);
    let b_hkz = 0.5 * (n as f64) * (log_d - log_h - lp_hkz);
    let lp_vor_hyp = eval_pooling_log_plast_mode(&fs_f, true, true);
    let b_vor_hyp = 0.5 * (n as f64) * (log_d - log_h - lp_vor_hyp);

    // Also compute actual N3-W4 pure-iso Vor2D (using synthesize_rpp_n3_deep_hkz3_pure_iso_entry):
    let b_pure_vor = if all_pure_iso {
        b_vor_hyp
    } else {
        let mut p_fs = Vec::with_capacity(m);
        for j in 1..=m {
            let (fj_pi, _) = synthesize_rpp_n3_deep_hkz3_pure_iso_entry(
                n, j, s_max, w_lo, w_hi, ge_list, rpp_steps, rpp_sc,
            );
            p_fs.push(fj_pi.to_f64());
        }
        let lp_pi = eval_pooling_log_plast_mode(&p_fs, true, true);
        0.5 * (n as f64) * (log_d - log_h - lp_pi)
    };
    let b_n3w4 = b_hkz.min(b_pure_vor);
    (b_n3w4, b_hkz, b_vor_hyp, fs_f, pure_iso_flags, tag4_cnt)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let run_exact_split = args.iter().any(|a| a == "--run-exact-split" || a == "--only-exact-split");
    let only_exact_split = args.iter().any(|a| a == "--only-exact-split");

    let sieve_dir = Path::new("LonelyRunner/Sieve");
    let cfg = KConfig::for_k(19).unwrap();
    let preset = CapPreset::from_name("K19_V6").unwrap();
    let n = cfg.n;
    let (_cap_map, active_cells) = build_n2_caps(sieve_dir, n, cfg.r_hi, &preset.overrides).unwrap();
    let dedup = pareto_dedup_cells(n, &active_cells);
    let calc_table = synthesize_calc_table_for_n(n);

    println!("=========================================================================");
    println!("WAVE N3-W5 PROBE 2: k = 19 (530.5 -> 530.0 / 529.5), K19_V6, BaseLcm-PDD");
    println!("Pareto cells: {}, r_hi = {}, n = {}", dedup.len(), cfg.r_hi, n);
    println!("=========================================================================\n");

    if !only_exact_split {
    print_prime_thresholds();

    let ge_default = cfg.default_stage1_ge.clone();
    let mut ge_clean56 = ge_default.clone();
    ge_clean56.push((5, r(1, 100)));
    ge_clean56.push((6, r(1, 100)));
    let mut ge_clean567 = ge_clean56.clone();
    ge_clean567.push((7, r(1, 100)));

    let mut rpp_sc = RppSubCache::default();
    let w_grid = build_w_grid_for_round(n, false);
    println!("k=19 fine W-grid ({} regions):", w_grid.len());
    for (idx, (wl, wh)) in w_grid.iter().enumerate() {
        if (10..=20).contains(&idx) {
            println!("  reg[{:2}] = [{:.4}, {:.4}]", idx, wl.to_f64(), wh.to_f64());
        }
    }
    println!();

    // =========================================================================
    // SECTION 2A: All-Pareto-Cells Scan across reg[11..19] (default vs clean56)
    // =========================================================================
    println!("--- SECTION 2A: Top Binding Cells Across reg[11..19] (Exact N3-W4 Stage-1, K19_V6, clean56) ---");
    let ranks_all: Vec<usize> = dedup.iter().map(|&(rr, _, _)| rr).collect::<BTreeSet<_>>().into_iter().collect();
    for reg_idx in [11usize, 12, 14, 15, 16, 17, 18, 19] {
        let (wl, wh) = &w_grid[reg_idx];
        let hw_tab = compute_best_hw_all_ranks_cached(n, &ranks_all, wl, wh, &calc_table, None, &mut rpp_sc);
        let hw_map: HashMap<usize, BigRat> = hw_tab.into_iter().map(|e| (e.r, e.h_val)).collect();
        let mut results: Vec<(f64, f64, usize, usize, u128, usize, usize)> = Vec::new();
        for &(r_rank, s_max, d_cell) in &dedup {
            if !(4..=8).contains(&r_rank) { continue; }
            let a_val = n - s_max;
            let (b_w4, _bh, b_v_hyp, _, _, t4) = eval_cell_stage1_n3w4(
                n, r_rank, s_max, d_cell, &hw_map[&r_rank], wl, wh, &ge_clean56, 10, &mut rpp_sc,
            );
            results.push((b_w4, b_v_hyp, r_rank, a_val, d_cell, s_max, t4));
        }
        results.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
        print!("  reg[{:2}] [{:.3},{:.3}]: ", reg_idx, wl.to_f64(), wh.to_f64());
        for (i, &(bw4, bvh, rr, aa, dd, sm, t4)) in results.iter().take(4).enumerate() {
            if i > 0 { print!(" | "); }
            print!("r{}a{}(d={})={:.3}[v={:.3}]", rr, aa, dd, bw4, bvh);
        }
        println!();
    }

    // =========================================================================
    // SECTION 2B: W-Split Sweep on reg[17] & reg[18] (Unsplit, 2-way, 3-way, 4-way, micro)
    // =========================================================================
    println!("\n--- SECTION 2B: W-Split Frontier Sweep on reg[17]=[1.28,1.45] & reg[18]=[1.45,1.75] (N3-W4, K19_V6) ---");
    let top_cells: Vec<(usize, usize, u128, usize)> = vec![
        (6, 12, 22200, 6),
        (6, 10, 15999, 8),
        (6, 11, 18799, 7),
        (6, 13, 22500, 5),
        (6, 9,  8366,  9),
        (5, 8,  329,   10),
        (7, 10, 186200, 8),
        (7, 11, 300200, 7),
    ];
    let splits: Vec<(&str, BigRat, BigRat)> = vec![
        ("reg17  unsplit [1.280,1.450]", r(128, 100), r(145, 100)),
        ("reg17a 2-way   [1.280,1.365]", r(1280, 1000), r(1365, 1000)),
        ("reg17b 2-way   [1.365,1.450]", r(1365, 1000), r(1450, 1000)),
        ("reg17q1 4-way  [1.280,1.322]", r(1280, 1000), r(1322, 1000)),
        ("reg17q2 4-way  [1.322,1.365]", r(1322, 1000), r(1365, 1000)),
        ("reg17q3 4-way  [1.365,1.407]", r(1365, 1000), r(1407, 1000)),
        ("reg17q4 4-way  [1.407,1.450]", r(1407, 1000), r(1450, 1000)),
        ("reg17m micro   [1.300,1.320]", r(1300, 1000), r(1320, 1000)),
        ("reg18  unsplit [1.450,1.750]", r(145, 100), r(175, 100)),
        ("reg18a 2-way   [1.450,1.600]", r(145, 100), r(160, 100)),
        ("reg18b 2-way   [1.600,1.750]", r(160, 100), r(175, 100)),
        ("reg18q1 4-way  [1.450,1.525]", r(1450, 1000), r(1525, 1000)),
        ("reg18q2 4-way  [1.525,1.600]", r(1525, 1000), r(1600, 1000)),
        ("reg18q3 4-way  [1.600,1.675]", r(1600, 1000), r(1675, 1000)),
        ("reg18q4 4-way  [1.675,1.750]", r(1675, 1000), r(1750, 1000)),
        ("reg18m micro   [1.500,1.520]", r(1500, 1000), r(1520, 1000)),
    ];
    println!("{:<28} | {:>8} | {:>8} | {:>8} | {:>8} | {:>8} | {:>8} | {:>8}",
        "Slice", "r6a12", "r6a10", "r6a11", "r6a13", "r6a9", "r5a8", "MAX");
    for (lbl, wl, wh) in &splits {
        let hw_tab = compute_best_hw_all_ranks_cached(n, &[5, 6, 7], wl, wh, &calc_table, None, &mut rpp_sc);
        let hw_map: HashMap<usize, BigRat> = hw_tab.into_iter().map(|e| (e.r, e.h_val)).collect();
        let mut vals = Vec::new();
        let mut mx = -1e9_f64;
        for &(rr, aa, dd, sm) in &top_cells[..6] {
            let (bw4, _, _, _, _, _) = eval_cell_stage1_n3w4(
                n, rr, sm, dd, &hw_map[&rr], wl, wh, &ge_clean56, 10, &mut rpp_sc,
            );
            vals.push(bw4);
            if bw4 > mx { mx = bw4; }
        }
        println!("{:<28} | {:>8.3} | {:>8.3} | {:>8.3} | {:>8.3} | {:>8.3} | {:>8.3} | {:>8.3}",
            lbl, vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], mx);
    }

    // =========================================================================
    // SECTION 2C: Lever Comparison on reg17a [1.28,1.365] & reg18a [1.45,1.60]
    // (default vs clean56 vs clean567, hyp Vor2D on aniso, cap thresholds for 530.0 & 529.5!)
    // =========================================================================
    println!("\n--- SECTION 2C: Detailed Lever & Cap-Threshold Table on reg17a & reg18a (K19_V6) ---");
    for (slbl, wl, wh) in &[
        ("reg17  unsplit [1.280,1.450]", r(128, 100), r(145, 100)),
        ("reg17a 2-way   [1.280,1.365]", r(1280, 1000), r(1365, 1000)),
        ("reg18a 2-way   [1.450,1.600]", r(145, 100), r(160, 100)),
    ] {
        println!("\n  === {} ===", slbl);
        let hw_tab = compute_best_hw_all_ranks_cached(n, &[5, 6, 7], wl, wh, &calc_table, None, &mut rpp_sc);
        let hw_map: HashMap<usize, BigRat> = hw_tab.into_iter().map(|e| (e.r, e.h_val)).collect();
        println!("  {:<15} | {:>8} | {:>8} | {:>8} | {:>8} | {:>9} | {:>9} | {:>6}",
            "Cell (r,a,d)", "default", "clean56", "clean567", "hypVor2D", "d@530.0", "d@529.5", "tag4");
        for &(rr, aa, dd, sm) in &top_cells {
            let (b_def, _, _, _, _, _) = eval_cell_stage1_n3w4(n, rr, sm, dd, &hw_map[&rr], wl, wh, &ge_default, 10, &mut rpp_sc);
            let (b_c56, _, b_vh, fs_f, pi_flags, t4) = eval_cell_stage1_n3w4(n, rr, sm, dd, &hw_map[&rr], wl, wh, &ge_clean56, 10, &mut rpp_sc);
            let (b_c567, _, _, _, _, _) = eval_cell_stage1_n3w4(n, rr, sm, dd, &hw_map[&rr], wl, wh, &ge_clean567, 10, &mut rpp_sc);
            // B scales as (n/2) * ln(d) = 9.0 * ln(d), so required d for B_tgt (with 0.02 margin):
            let req_d = |target: f64| -> u128 {
                if b_c56 <= target - 0.02 { dd } else {
                    let delta = b_c56 - (target - 0.02);
                    ((dd as f64) * (-delta / 9.0).exp()).floor() as u128
                }
            };
            println!("  r={} a={:<2} d={:<6} | {:>8.3} | {:>8.3} | {:>8.3} | {:>8.3} | {:>9} | {:>9} | {:>2}/{}",
                rr, aa, dd, b_def, b_c56, b_c567, b_vh, req_d(530.0), req_d(529.5), t4, pi_flags.len());
        }
    }

    // =========================================================================
    // SECTION 2D: Level-by-level F_j & Pure-Iso Anatomy on reg17a for r=6 a=12, a=10 & r=5 a=8
    // =========================================================================
    println!("\n--- SECTION 2D: Level-by-Level F_j & Pure-Iso Anatomy on reg17a [1.280,1.365] ---");
    let w17a_lo = r(1280, 1000);
    let w17a_hi = r(1365, 1000);
    let hw17a = compute_best_hw_all_ranks_cached(n, &[5, 6], &w17a_lo, &w17a_hi, &calc_table, None, &mut rpp_sc);
    let hw17a_map: HashMap<usize, BigRat> = hw17a.into_iter().map(|e| (e.r, e.h_val)).collect();
    for &(rr, aa, dd, sm) in &[(6usize, 12usize, 22200u128, 6usize), (6, 10, 15999, 8), (5, 8, 329, 10)] {
        let (bw4, bhkz, bvh, fs_f, pi_flags, t4) = eval_cell_stage1_n3w4(
            n, rr, sm, dd, &hw17a_map[&rr], &w17a_lo, &w17a_hi, &ge_clean56, 10, &mut rpp_sc,
        );
        println!("  Cell r={} a={} d={} s_max={}: B_w4={:.4}, B_hkz={:.4}, B_hypVor2D={:.4} (delta={:+.4}), tag4={}",
            rr, aa, dd, sm, bw4, bhkz, bvh, bvh - bw4, t4);
        for (idx, (&fv, &pi)) in fs_f.iter().zip(pi_flags.iter()).enumerate() {
            println!("    j={:2}: F_j={:.6}, pure_iso={}", idx + 1, fv, pi);
        }
    }
    } // end !only_exact_split

    // =========================================================================
    // SECTION 2E (optional --run-exact-split): Full Production solve_region_worker (--mode n3-w4)
    // =========================================================================
    if run_exact_split {
        println!("\n--- SECTION 2E: LIVE PRODUCTION solve_region_worker (--mode n3-w4, K19_V6, BaseLcm-PDD) @ 530.0 ---");
        for &(d_label, d_base) in &[("D_0", cfg.d_base), ("D_512_243", cfg.d_base * 32 * 27)] {
            let b_target = r(530, 1);
            let b_prior = r(5305, 10);
            let b_scen = r(52999, 100);
            let (nq_floor, _) = compute_nq_floor(d_base, &b_target).unwrap();
            let d0_base = base_lcm_for_n(n);
            let pdd_n_q = nq_floor.mul_u64(d0_base);
            let pdd_facs: Vec<(u64, u32)> = Vec::new();
            let pdd_losses = vec![0.0_f64; n + 1];
            let mut opts = SynthOptions::default();
            opts.mode = SynthMode::N3W4;
            opts.stage1_ge = cfg.default_stage1_ge.clone();
            let ctx = RoundContext {
                n,
                r_hi: cfg.r_hi,
                d_base: 1,
                active_cells: &active_cells,
                b_prior: Some(&b_prior),
                b_scen: &b_scen,
                b_round: &b_target,
                n_q: &pdd_n_q,
                facs: &pdd_facs,
                subset_dmax: &cfg.subset_dmax,
                calc_table: &calc_table,
                pdd_losses: &pdd_losses,
                is_final: true,
                opts: &opts,
            };
            for (slbl, wl, wh) in &[
                ("reg16  unsplit [1.150,1.280]", r(1150, 1000), r(1280, 1000)),
                ("reg17a 2-way   [1.280,1.365]", r(1280, 1000), r(1365, 1000)),
                ("reg17b 2-way   [1.365,1.450]", r(1365, 1000), r(1450, 1000)),
                ("reg18a 2-way   [1.450,1.600]", r(1450, 1000), r(1600, 1000)),
                ("reg18b 2-way   [1.600,1.750]", r(1600, 1000), r(1750, 1000)),
            ] {
                let t0 = Instant::now();
                let res = solve_region_worker(&ctx, wl, wh);
                let dt = t0.elapsed().as_secs_f64();
                match res {
                    Ok(_) => println!("  [{}] {} -> PASS in {:.1}s!", d_label, slbl, dt),
                    Err(e) => println!("  [{}] {} -> FAIL in {:.1}s: {}", d_label, slbl, dt, e),
                }
            }
        }
    }
}
