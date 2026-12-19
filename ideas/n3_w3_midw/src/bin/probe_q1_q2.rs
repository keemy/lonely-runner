use n3_w3_midw::bigint::{BigRat, BigUint};
use n3_w3_midw::caps::{build_n2_caps, pareto_dedup_cells, CapPreset, KConfig};
use n3_w3_midw::hw_rpp::{compute_best_hw_all_ranks_cached, synthesize_calc_table_for_n};
use n3_w3_midw::s3skip_probe::{eval_cell_exact, S3ProbeCache};
use n3_w3_midw::solver::{build_w_grid_for_round, compute_nq_floor, solve_region_worker, RoundContext, SynthOptions};
use n3_w3_midw::stage2::{pdd_loss_log, Stage2Cache};
use n3_w3_midw::types::SynthMode;
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::Mutex;
use std::time::Instant;

fn repo_root() -> PathBuf {
    // Run from repo root or ideas/n3_w3_midw
    let cwd = std::env::current_dir().unwrap();
    if cwd.join("LonelyRunner").join("Sieve").exists() {
        cwd
    } else if cwd.join("..").join("..").join("LonelyRunner").join("Sieve").exists() {
        cwd.join("..").join("..")
    } else {
        PathBuf::from(".")
    }
}

fn load_cfg_and_caps(k: usize, d512: bool) -> (KConfig, Vec<(usize, usize, u64)>, HashMap<(usize, usize), u64>) {
    let mut cfg = KConfig::for_k(k).unwrap();
    if d512 {
        cfg.d_base = 7_449_361_920;
        cfg.facs[0] = (2, 9);
    }
    let preset_name = match k {
        19 => "K19_V6",
        20 => "K20_V6",
        21 => "K21_V6",
        _ => panic!("k={}", k),
    };
    let preset = CapPreset::from_name(preset_name).unwrap();
    let sieve_dir = repo_root().join("LonelyRunner").join("Sieve");
    let (cap_map, active_cells) = build_n2_caps(&sieve_dir, cfg.n, cfg.r_hi, &preset.overrides).unwrap();
    (cfg, active_cells, cap_map)
}

fn r_q(n: i128, d: i128) -> BigRat {
    BigRat::from_i128(n, d)
}

fn ge_default() -> Vec<(usize, BigRat)> {
    // Same order as solver.rs `ge_accum` after default_stage1_ge = [(3,1/1000),(3,1/200),(4,1/100)]
    vec![(4, r_q(1, 100)), (3, r_q(1, 200)), (3, r_q(1, 1000))]
}

fn ge_clean_56() -> Vec<(usize, BigRat)> {
    vec![
        (6, r_q(1, 100)),
        (5, r_q(1, 100)),
        (4, r_q(1, 100)),
        (3, r_q(1, 200)),
        (3, r_q(1, 1000)),
    ]
}

fn ge_clean_1_6() -> Vec<(usize, BigRat)> {
    vec![
        (6, r_q(1, 100)),
        (5, r_q(1, 100)),
        (4, r_q(1, 100)),
        (3, r_q(1, 200)),
        (3, r_q(1, 1000)),
        (2, r_q(1, 500)),
        (1, r_q(1, 500)),
    ]
}

fn ge_low_w_cascade_full() -> Vec<(usize, BigRat)> {
    let p10 = |e: u32| BigRat::from_big(false, BigUint::one(), BigUint::from_u64(10).pow(e));
    // Reversed as ge_accum inserts at 0: default + low_w_s2_cascade
    vec![
        (4, r_q(1, 100)),
        (3, r_q(1, 200)),
        (3, r_q(1, 1000)),
        (14, p10(18)),
        (10, p10(9)),
        (6, p10(2)),
        (6, p10(3)),
        (6, p10(5)),
        (6, p10(8)),
        (6, p10(13)),
        (6, p10(22)),
    ]
}

fn cmd_caps() {
    for k in [19usize, 20, 21] {
        let (cfg, active_cells, cap_map) = load_cfg_and_caps(k, false);
        let dedup = pareto_dedup_cells(cfg.n, &active_cells);
        println!("=== k={} (n={}) V6 Caps (r=5,6,7) ===", k, cfg.n);
        for r in [5usize, 6, 7] {
            print!("  r={} raw: ", r);
            for a in (r + 1)..=cfg.n {
                if let Some(&d) = cap_map.get(&(r, a)) {
                    print!("a={}:{} ", a, d);
                }
            }
            println!();
            let dd: Vec<(usize, usize, u64)> = dedup
                .iter()
                .filter(|&&(rr, _, _)| rr == r)
                .map(|&(rr, sm, d)| (rr, cfg.n - sm, d))
                .collect();
            print!("  r={} pareto ({}): ", r, dd.len());
            for &(_, a, d) in &dd {
                print!("a={}(s_max={}):{} ", a, cfg.n - a, d);
            }
            println!();
        }
    }
}

fn cmd_q1_cells(k: usize, reg_idx: usize, b_prior_f: f64, b_goal_f: f64, d512: bool, ge_name: &str, enable_s3skip: bool) {
    let t0 = Instant::now();
    let (cfg, active_cells, _cap_map) = load_cfg_and_caps(k, d512);
    let grid = build_w_grid_for_round(cfg.n, false);
    let (ref w_lo, ref w_hi) = grid[reg_idx];
    let b_prior = BigRat::from_i128((b_prior_f * 100.0).round() as i128, 100);
    let b_round = BigRat::from_i128((b_goal_f * 100.0).round() as i128, 100);
    let b_goal = b_round.sub(&r_q(1, 100));
    let (nq_floor, _) = compute_nq_floor(cfg.d_base, &b_round).unwrap();
    let calc_table = synthesize_calc_table_for_n(cfg.n);

    let ge_list = match ge_name {
        "none" => vec![],
        "default" => ge_default(),
        "clean56" => ge_clean_56(),
        "clean16" => ge_clean_1_6(),
        "cascade" => ge_low_w_cascade_full(),
        "clean5678" => vec![
            (8, r_q(1, 100)),
            (7, r_q(1, 100)),
            (6, r_q(1, 100)),
            (5, r_q(1, 100)),
            (4, r_q(1, 100)),
            (3, r_q(1, 200)),
            (3, r_q(1, 1000)),
        ],
        "clean56_50" => vec![
            (6, r_q(1, 50)),
            (5, r_q(1, 50)),
            (4, r_q(1, 50)),
            (3, r_q(1, 200)),
            (3, r_q(1, 1000)),
        ],
        _ => panic!("unknown ge_name {}", ge_name),
    };

    let dedup = pareto_dedup_cells(cfg.n, &active_cells);
    // Filter to r in 4..=8 (plus check highest rank)
    let mut target_cells: Vec<(usize, usize, u64)> = dedup
        .into_iter()
        .filter(|&(r, _, _)| (4..=8).contains(&r))
        .collect();
    target_cells.sort_by_key(|&(r, sm, _)| (r, sm));

    let ranks: Vec<usize> = {
        let mut rs: Vec<usize> = target_cells.iter().map(|c| c.0).collect();
        rs.sort();
        rs.dedup();
        rs
    };
    let mut tmp_sc = n3_w3_midw::hw_rpp::RppSubCache::default();
    let hw_vec = compute_best_hw_all_ranks_cached(cfg.n, &ranks, w_lo, w_hi, &calc_table, None, &mut tmp_sc);
    let hw_map: HashMap<usize, BigRat> = ranks
        .iter()
        .zip(hw_vec.iter())
        .map(|(&r, e)| (r, e.h_val.clone()))
        .collect();

    println!(
        "\n=== Q1 CELL SCAN: k={} (n={}) reg[{}]=[{:.3},{:.3}] d512={} b_prior={:.2} B={:.2} ge={} s3Skip={} ===",
        k, cfg.n, reg_idx, w_lo.to_f64(), w_hi.to_f64(), d512, b_prior_f, b_goal_f, ge_name, enable_s3skip
    );
    println!(
        "{:>2} {:>2} {:>7} {:>4} | {:>7} {:>7} | {:>7} {:>7} {:>7} | {}",
        "r", "a", "d_cell", "smax", "ign_V2D", "ign_HK3", "REACHED", "S1_only", "hyp_V2D", "s2_blks / S1_blockers(top)"
    );

    let results = Mutex::new(Vec::new());
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let n_workers = 12usize.min(target_cells.len()).max(1);

    std::thread::scope(|sc| {
        for _ in 0..n_workers {
            sc.spawn(|| {
                let mut pc = S3ProbeCache::default();
                let mut s2_cache = Stage2Cache::default();
                loop {
                    let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= target_cells.len() {
                        break;
                    }
                    let (r, sm, dc) = target_cells[idx];
                    let a = cfg.n - sm;
                    let h_val = &hw_map[&r];
                    let res = eval_cell_exact(
                        cfg.n, r, a, dc, sm, h_val, w_lo, w_hi, &b_prior, &b_goal, &b_round,
                        &nq_floor, &cfg.facs, &cfg.subset_dmax, None, &ge_list, 10, enable_s3skip,
                        &mut pc, &mut s2_cache,
                    );
                    results.lock().unwrap().push(res);
                }
            });
        }
    });

    let mut res_vec = results.into_inner().unwrap();
    res_vec.sort_by(|a, b| b.b_reached.partial_cmp(&a.b_reached).unwrap());
    for (i, res) in res_vec.iter().enumerate() {
        if i < 20 || res.b_reached >= b_goal_f - 3.5 {
            let blks: Vec<String> = res.level_blockers.iter().enumerate()
                .filter(|(_, s)| !s.is_empty())
                .map(|(idx, s)| format!("j{}:{}", idx + 1, s))
                .collect();
            println!(
                "{:>2} {:>2} {:>7} {:>4} | {:>7.3} {:>7.3} | {:>7.3} {:>7.3} {:>7.3} | s2={:?} {}",
                res.r, res.a, res.d_cell, res.s_max,
                res.b_ign_vor2d, res.b_ign_hkz3,
                res.b_reached, res.b_stage1_only, res.b_hyp_vor2d,
                res.stage2_blocked_js,
                if i < 6 { blks.join(" ") } else { String::new() }
            );
        }
    }
    let worst = &res_vec[0];
    let worst_s1 = res_vec.iter().map(|r| r.b_stage1_only).fold(f64::NEG_INFINITY, f64::max);
    let worst_v2d = res_vec.iter().map(|r| r.b_hyp_vor2d).fold(f64::NEG_INFINITY, f64::max);
    let worst_ign_v2d = res_vec.iter().map(|r| r.b_ign_vor2d).fold(f64::NEG_INFINITY, f64::max);
    println!(
        "SUMMARY [k={} reg[{}] ge={} s3Skip={}]: WORST_REACHED={:.3} (r={} a={} d={} sm={}) | worst_S1={:.3} | worst_hypV2D={:.3} | worst_ignV2D={:.3} | dt={:.2}s",
        k, reg_idx, ge_name, enable_s3skip,
        worst.b_reached, worst.r, worst.a, worst.d_cell, worst.s_max,
        worst_s1, worst_v2d, worst_ign_v2d, t0.elapsed().as_secs_f64()
    );
}

fn cmd_q2_region(k: usize, reg_idx: usize, b_prior_f: f64, b_round_f: f64, d512: bool, ge_spec: &str) {
    let t0 = Instant::now();
    let (cfg, active_cells, _) = load_cfg_and_caps(k, d512);
    let grid = build_w_grid_for_round(cfg.n, false);
    let (ref w_lo, ref w_hi) = grid[reg_idx];
    let b_prior = BigRat::from_i128((b_prior_f * 100.0).round() as i128, 100);
    let b_round = BigRat::from_i128((b_round_f * 100.0).round() as i128, 100);
    let b_scen = b_round.sub(&r_q(1, 100));
    let (nq_floor, _) = compute_nq_floor(cfg.d_base, &b_round).unwrap();
    let calc_table = synthesize_calc_table_for_n(cfg.n);
    let pdd_losses: Vec<f64> = (0..=cfg.n)
        .map(|s| if s == 0 { 0.0 } else { pdd_loss_log(&cfg.facs, s) })
        .collect();

    let stage1_ge: Vec<(usize, BigRat)> = match ge_spec {
        "default" => cfg.default_stage1_ge.clone(),
        "clean56" => vec![
            (3, r_q(1, 1000)),
            (3, r_q(1, 200)),
            (4, r_q(1, 100)),
            (5, r_q(1, 100)),
            (6, r_q(1, 100)),
        ],
        "clean16" => vec![
            (1, r_q(1, 500)),
            (2, r_q(1, 500)),
            (3, r_q(1, 1000)),
            (3, r_q(1, 200)),
            (4, r_q(1, 100)),
            (5, r_q(1, 100)),
            (6, r_q(1, 100)),
        ],
        "clean56_fine" => vec![
            (3, r_q(1, 1000)),
            (3, r_q(1, 200)),
            (4, r_q(1, 100)),
            (5, r_q(1, 500)),
            (5, r_q(1, 100)),
            (6, r_q(1, 500)),
            (6, r_q(1, 100)),
        ],
        "clean5678" => vec![
            (3, r_q(1, 1000)),
            (3, r_q(1, 200)),
            (4, r_q(1, 100)),
            (5, r_q(1, 100)),
            (6, r_q(1, 100)),
            (7, r_q(1, 100)),
            (8, r_q(1, 100)),
        ],
        _ => panic!("unknown ge_spec {}", ge_spec),
    };

    let mut opts = SynthOptions::default();
    opts.mode = SynthMode::N3Deep;
    opts.stage1_ge = stage1_ge;

    let ctx = RoundContext {
        n: cfg.n,
        r_hi: cfg.r_hi,
        d_base: cfg.d_base,
        active_cells: &active_cells,
        b_prior: Some(&b_prior),
        b_scen: &b_scen,
        b_round: &b_round,
        n_q: &nq_floor,
        facs: &cfg.facs,
        subset_dmax: &cfg.subset_dmax,
        calc_table: &calc_table,
        pdd_losses: &pdd_losses,
        is_final: true,
        opts: &opts,
    };

    match solve_region_worker(&ctx, w_lo, w_hi) {
        Ok(solved) => {
            let n_layers = match &solved {
                n3_w3_midw::types::SolvedRegion::N3Deep(r) => r.layers.len(),
                _ => 0,
            };
            println!(
                "REGION PASS: k={} reg[{}]=[{:.3},{:.3}] d512={} {:.2}->{:.2} ge={} layers={} dt={:.2}s",
                k, reg_idx, w_lo.to_f64(), w_hi.to_f64(), d512, b_prior_f, b_round_f, ge_spec, n_layers, t0.elapsed().as_secs_f64()
            );
        }
        Err(e) => {
            println!(
                "REGION FAIL: k={} reg[{}]=[{:.3},{:.3}] d512={} {:.2}->{:.2} ge={} dt={:.2}s err={}",
                k, reg_idx, w_lo.to_f64(), w_hi.to_f64(), d512, b_prior_f, b_round_f, ge_spec, t0.elapsed().as_secs_f64(), e
            );
        }
    }
}

fn cmd_s3_audit(k: usize, reg_idx: usize, r: usize, s_max: usize, ge_name: &str) {
    let (cfg, _active_cells, _) = load_cfg_and_caps(k, false);
    let grid = build_w_grid_for_round(cfg.n, false);
    let (ref w_lo, ref w_hi) = grid[reg_idx];
    let ge_list = match ge_name {
        "default" => ge_default(),
        "clean56" => ge_clean_56(),
        "none" => vec![],
        _ => panic!("ge {}", ge_name),
    };
    let n = cfg.n;
    let m = n - 1 - r;
    let g = r_q(1, (n + 1) as i128);
    let mut pc = S3ProbeCache::default();
    let mut fs_base: Vec<BigRat> = (1..=m).map(|j| n3_w3_midw::hw_rpp::stage0_fj_q(n, j)).collect();
    let mut fs_s3 = fs_base.clone();
    // Converge both 6 iterations
    for _ in 0..6 {
        let pb = fs_base.clone();
        let ps = fs_s3.clone();
        for j_idx in 0..m {
            let j = j_idx + 1;
            let rb = n3_w3_midw::s3skip_probe::synth_fj_n3_deep_variant(n, j, s_max, w_lo, w_hi, &ge_list, &pb, None, 12, false, &mut pc);
            if rb.fj > fs_base[j_idx] { fs_base[j_idx] = rb.fj; }
            let rs = n3_w3_midw::s3skip_probe::synth_fj_n3_deep_variant(n, j, s_max, w_lo, w_hi, &ge_list, &ps, None, 12, true, &mut pc);
            if rs.fj > fs_s3[j_idx] { fs_s3[j_idx] = rs.fj; }
        }
    }
    println!("\n=== S3SKIP LEVEL AUDIT: k={} n={} r={} m={} smax={} reg[{}]=[{:.3},{:.3}] ge={} ===",
        k, n, r, m, s_max, reg_idx, w_lo.to_f64(), w_hi.to_f64(), ge_name);
    for j_idx in 0..m {
        let j = j_idx + 1;
        let fb = fs_base[j_idx].to_f64();
        let fs = fs_s3[j_idx].to_f64();
        let r_try = BigRat::from_i128(((0.5 * (fs * 1.05).sqrt()) * 5000.0).ceil() as i128, 5000);
        let fj_try = BigRat::from_i128(((fs * 1.05) * 1_000_000.0).floor() as i128, 1_000_000);
        // Check parity at s3_skip = n+1
        let p_old = n3_w3_midw::qmath::check_rpp_s0_tang_skip(n as i32, j as i32, &g, &r_try, w_lo, w_hi, (n + 1) as i32);
        let p_new = n3_w3_midw::s3skip_probe::check_rpp_s0_tang_skip_s3(n as i32, j as i32, &g, &r_try, w_lo, w_hi, (n + 1) as i32, (n + 1) as i32);
        assert_eq!(p_old, p_new, "parity mismatch at j={}", j);
        // Find smallest sk2 (with sk3=n+1) and smallest (sk2,sk3) that pass s0 isotropic
        let k2_max = n - j;
        let k3_max = (n - j + 1).min(n - 1);
        let mut best_iso_no_s3 = None;
        for sk2 in (2..=(k2_max + 1)).rev() {
            let sk2e = if sk2 > k2_max { n + 1 } else { sk2 };
            if n3_w3_midw::s3skip_probe::check_rpp_s0_tang_skip_s3(n as i32, j as i32, &g, &r_try, w_lo, w_hi, sk2e as i32, (n + 1) as i32) {
                best_iso_no_s3 = Some(sk2e);
                break;
            }
        }
        let mut best_iso_with_s3 = None;
        'outer: for sk3 in (3..=(k3_max + 1)).rev() {
            let sk3e = if sk3 > k3_max { n + 1 } else { sk3 };
            for sk2 in (2..=(k2_max + 1)).rev() {
                let sk2e = if sk2 > k2_max { n + 1 } else { sk2 };
                if n3_w3_midw::s3skip_probe::check_rpp_s0_tang_skip_s3(n as i32, j as i32, &g, &r_try, w_lo, w_hi, sk2e as i32, sk3e as i32) {
                    best_iso_with_s3 = Some((sk2e, sk3e));
                    break 'outer;
                }
            }
        }
        // Check if r2 / r3 flat handoff succeeds at best_iso_with_s3 for fj_try
        let flat_ok = if let Some((sk2, sk3)) = best_iso_with_s3 {
            let r3_ok = sk3 > n - j + 1 || n3_w3_midw::hw_rpp::synthesize_rpp_n3_rank3_deep_entries(n, j, 0, n + 1, w_lo, w_hi, &ge_list, &fs_s3, sk3, &fj_try, None).is_some();
            let r2_ok = sk2 > n - j || n3_w3_midw::hw_rpp::synthesize_rpp_n3_rank2_deep_entries(n, j, 0, sk3, w_lo, w_hi, &ge_list, &fs_s3, sk2, &fj_try, None).is_some();
            format!("r3_ok={} r2_ok={}", r3_ok, r2_ok)
        } else {
            let blk = n3_w3_midw::s3skip_probe::diagnose_s0_blocker(n as i32, j as i32, &g, &r_try, w_lo, w_hi, 2, 3);
            format!("iso_blk={:?}", blk)
        };
        let rs = n3_w3_midw::s3skip_probe::synth_fj_n3_deep_variant(n, j, s_max, w_lo, w_hi, &ge_list, &fs_s3, None, 12, true, &mut pc);
        println!(
            "  j={:>2}: F_base={:.6} F_s3={:.6} (ratio={:.4}) | at +5% (r={:.4}): iso_no_s3={:?} iso_s3={:?} {} | blk={}",
            j, fb, fs, fs / fb.max(1e-12), r_try.to_f64(), best_iso_no_s3, best_iso_with_s3, flat_ok, rs.blocker
        );
    }
}

fn cmd_tail_le_scan(k: usize, reg_idx: usize, b_prior_f: f64, b_round_f: f64, d512: bool) {
    let (cfg, active_cells, _) = load_cfg_and_caps(k, d512);
    let grid = build_w_grid_for_round(cfg.n, false);
    let (ref w_lo, ref w_hi) = grid[reg_idx];
    let b_prior = BigRat::from_i128((b_prior_f * 100.0).round() as i128, 100);
    let b_round = BigRat::from_i128((b_round_f * 100.0).round() as i128, 100);
    let b_goal = b_round.sub(&r_q(1, 100));
    let (nq_floor, _) = compute_nq_floor(cfg.d_base, &b_round).unwrap();
    let calc_table = synthesize_calc_table_for_n(cfg.n);
    let dedup = pareto_dedup_cells(cfg.n, &active_cells);
    let target_cells: Vec<(usize, usize, u64)> = dedup
        .into_iter()
        .filter(|&(r, _, _)| (5..=7).contains(&r))
        .collect();
    let ranks = vec![5usize, 6, 7];
    let mut tmp_sc = n3_w3_midw::hw_rpp::RppSubCache::default();
    let hw_vec = compute_best_hw_all_ranks_cached(cfg.n, &ranks, w_lo, w_hi, &calc_table, None, &mut tmp_sc);
    let hw_map: HashMap<usize, BigRat> = ranks.iter().zip(hw_vec.iter()).map(|(&r, e)| (r, e.h_val.clone())).collect();

    let p10 = |e: u32| BigRat::from_big(false, BigUint::one(), BigUint::from_u64(10).pow(e));
    // Test clean56 sequence AND low_w_s2_cascade sequence layer by layer!
    let suites: Vec<(&str, Vec<(usize, BigRat)>)> = vec![
        ("default", cfg.default_stage1_ge.clone()),
        ("clean56", vec![(3, r_q(1, 1000)), (3, r_q(1, 200)), (4, r_q(1, 100)), (5, r_q(1, 100)), (6, r_q(1, 100))]),
        ("clean16", vec![(1, r_q(1, 500)), (2, r_q(1, 500)), (3, r_q(1, 1000)), (3, r_q(1, 200)), (4, r_q(1, 100)), (5, r_q(1, 100)), (6, r_q(1, 100))]),
        ("cascade_low", vec![(6, p10(22)), (6, p10(13)), (6, p10(8)), (6, p10(5)), (6, p10(3)), (6, p10(2)), (10, p10(9)), (14, p10(18)), (3, r_q(1, 1000)), (3, r_q(1, 200)), (4, r_q(1, 100))]),
        ("cascade_notail10", vec![(6, p10(22)), (6, p10(13)), (6, p10(8)), (6, p10(5)), (6, p10(3)), (6, p10(2)), (3, r_q(1, 1000)), (3, r_q(1, 200)), (4, r_q(1, 100)), (5, r_q(1, 100))]),
    ];
    for (name, cuts) in suites {
        println!("\n=== TAIL_LE LAYER SCAN: k={} reg[{}]=[{:.3},{:.3}] {:.2}->{:.2} suite={} ===",
            k, reg_idx, w_lo.to_f64(), w_hi.to_f64(), b_prior_f, b_round_f, name);
        let mut ge_accum: Vec<(usize, BigRat)> = Vec::new();
        for (s_t, w_cut) in &cuts {
            let eff_hi = w_hi.clone().min(r_q(*s_t as i128, 2).add(w_cut));
            if &eff_hi < w_lo {
                continue;
            }
            let hw_vec_tl = compute_best_hw_all_ranks_cached(cfg.n, &ranks, w_lo, &eff_hi, &calc_table, Some((*s_t, w_cut)), &mut tmp_sc);
            let hw_map_tl: HashMap<usize, BigRat> = ranks.iter().zip(hw_vec_tl.iter()).map(|(&r, e)| (r, e.h_val.clone())).collect();
            // Scan worst cell on this tail_le layer in parallel
            let results = Mutex::new(Vec::new());
            let next_idx = std::sync::atomic::AtomicUsize::new(0);
            std::thread::scope(|sc| {
                for _ in 0..12usize.min(target_cells.len()) {
                    sc.spawn(|| {
                        let mut pc = S3ProbeCache::default();
                        let mut s2_cache = Stage2Cache::default();
                        loop {
                            let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            if idx >= target_cells.len() { break; }
                            let (r, sm, dc) = target_cells[idx];
                            let a = cfg.n - sm;
                            let res = eval_cell_exact(
                                cfg.n, r, a, dc, sm, &hw_map_tl[&r], w_lo, &eff_hi, &b_prior, &b_goal, &b_round,
                                &nq_floor, &cfg.facs, &cfg.subset_dmax, Some((*s_t, w_cut)), &ge_accum, 10, false,
                                &mut pc, &mut s2_cache,
                            );
                            results.lock().unwrap().push(res);
                        }
                    });
                }
            });
            let mut rv = results.into_inner().unwrap();
            rv.sort_by(|a, b| b.b_reached.partial_cmp(&a.b_reached).unwrap());
            let w0 = &rv[0];
            let status = if w0.b_reached <= b_goal.to_f64() || w0.b_ign_vor2d <= b_goal.to_f64() { "OK" } else { "FAIL" };
            println!(
                "  tail_le (s={}, w={:.2e}) ge_len={}: {} | worst={:.3} ignV2D={:.3} (r={} a={} d={} sm={} s2={:?} S1={:.3} hypV2D={:.3})",
                s_t, w_cut.to_f64(), ge_accum.len(), status, w0.b_reached, w0.b_ign_vor2d, w0.r, w0.a, w0.d_cell, w0.s_max, w0.stage2_blocked_js, w0.b_stage1_only, w0.b_hyp_vor2d
            );
            if status == "OK" {
                ge_accum.insert(0, (*s_t, w_cut.clone()));
            }
        }
        // Terminal ge layer
        let results = Mutex::new(Vec::new());
        let next_idx = std::sync::atomic::AtomicUsize::new(0);
        std::thread::scope(|sc| {
            for _ in 0..12usize.min(target_cells.len()) {
                sc.spawn(|| {
                    let mut pc = S3ProbeCache::default();
                    let mut s2_cache = Stage2Cache::default();
                    loop {
                        let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= target_cells.len() { break; }
                        let (r, sm, dc) = target_cells[idx];
                        let a = cfg.n - sm;
                        let res = eval_cell_exact(
                            cfg.n, r, a, dc, sm, &hw_map[&r], w_lo, w_hi, &b_prior, &b_goal, &b_round,
                            &nq_floor, &cfg.facs, &cfg.subset_dmax, None, &ge_accum, 10, false,
                            &mut pc, &mut s2_cache,
                        );
                        results.lock().unwrap().push(res);
                    }
                });
            }
        });
        let mut rv = results.into_inner().unwrap();
        rv.sort_by(|a, b| b.b_reached.partial_cmp(&a.b_reached).unwrap());
        let w0 = &rv[0];
        println!(
            "  TERMINAL ge_len={}: worst={:.3} (r={} a={} d={} sm={} s2={:?} S1={:.3})",
            ge_accum.len(), w0.b_reached, w0.r, w0.a, w0.d_cell, w0.s_max, w0.stage2_blocked_js, w0.b_stage1_only
        );
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: probe_q1_q2 <caps | q1-cells ... | q2-region ... | s3-audit k reg r smax ge | tail-le-scan k reg bp br d512>");
        std::process::exit(1);
    }
    match args[1].as_str() {
        "caps" => cmd_caps(),
        "s3-audit" => {
            let k: usize = args[2].parse().unwrap();
            let reg: usize = args[3].parse().unwrap();
            let r: usize = args[4].parse().unwrap();
            let smax: usize = args[5].parse().unwrap();
            let ge = &args[6];
            cmd_s3_audit(k, reg, r, smax, ge);
        }
        "tail-le-scan" => {
            let k: usize = args[2].parse().unwrap();
            let reg: usize = args[3].parse().unwrap();
            let bp: f64 = args[4].parse().unwrap();
            let br: f64 = args[5].parse().unwrap();
            let d512: bool = args[6].parse().unwrap();
            cmd_tail_le_scan(k, reg, bp, br, d512);
        }
        "q1-cells" => {
            let k: usize = args[2].parse().unwrap();
            let reg: usize = args[3].parse().unwrap();
            let bp: f64 = args[4].parse().unwrap();
            let bg: f64 = args[5].parse().unwrap();
            let d512: bool = args[6].parse().unwrap();
            let ge = &args[7];
            let s3: bool = args[8].parse().unwrap();
            cmd_q1_cells(k, reg, bp, bg, d512, ge, s3);
        }
        "q2-region" => {
            let k: usize = args[2].parse().unwrap();
            let reg: usize = args[3].parse().unwrap();
            let bp: f64 = args[4].parse().unwrap();
            let br: f64 = args[5].parse().unwrap();
            let d512: bool = args[6].parse().unwrap();
            let ge = &args[7];
            cmd_q2_region(k, reg, bp, br, d512, ge);
        }
        other => panic!("unknown cmd {}", other),
    }
}
