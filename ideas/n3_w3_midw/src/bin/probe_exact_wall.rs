//! Fast all-rank (r = 1..=r_hi + overflow) diagnostic on k=21 reg[11..12] and
//! exact Q2 `--ge` comparison across k=19, 20, 21 on reg[11..12] and reg[17..18].

use n3_w3_midw::bigint::{BigRat, BigUint};
use n3_w3_midw::caps::{build_n2_caps, max_odd_le, pareto_dedup_cells, CapPreset, KConfig};
use n3_w3_midw::hw_rpp::{compute_best_hw_all_ranks_cached, synthesize_calc_table_for_n, RppSubCache};
use n3_w3_midw::s3skip_probe::{eval_cell_exact, S3ProbeCache};
use n3_w3_midw::solver::{build_w_grid_for_round, compute_nq_floor};
use n3_w3_midw::stage2::Stage2Cache;
use std::collections::{BTreeSet, HashMap};
use std::path::PathBuf;
use std::sync::Mutex;
use std::time::Instant;

fn r_q(n: i128, d: i128) -> BigRat {
    BigRat::from_i128(n, d)
}

fn repo_root() -> PathBuf {
    let cwd = std::env::current_dir().unwrap();
    if cwd.join("LonelyRunner").join("Sieve").exists() {
        cwd
    } else {
        cwd.join("..").join("..")
    }
}

fn load_k(k: usize, d512: bool) -> (KConfig, Vec<(usize, usize, u64)>) {
    let mut cfg = KConfig::for_k(k).unwrap();
    if d512 {
        cfg.d_base = 7_449_361_920;
        cfg.facs[0] = (2, 9);
    }
    let preset = match k {
        19 => CapPreset::from_name("K19_V6").unwrap(),
        20 => CapPreset::from_name("K20_V6").unwrap(),
        21 => CapPreset::from_name("K21_V6").unwrap(),
        _ => panic!(),
    };
    let sieve_dir = repo_root().join("LonelyRunner").join("Sieve");
    let (_map, active) = build_n2_caps(&sieve_dir, cfg.n, cfg.r_hi, &preset.overrides).unwrap();
    (cfg, active)
}

fn scan_all_ranks(
    label: &str,
    k: usize,
    reg_idx: usize,
    b_prior_f: f64,
    b_round_f: f64,
    d512: bool,
    tail_le: Option<(usize, BigRat)>,
    ge_list: &[(usize, BigRat)],
) {
    let t0 = Instant::now();
    let (cfg, active) = load_k(k, d512);
    let grid = build_w_grid_for_round(cfg.n, false);
    let (ref w_lo, ref w_hi_raw) = grid[reg_idx];
    let w_hi = if let Some((s_t, ref wc)) = tail_le {
        w_hi_raw.clone().min(r_q(s_t as i128, 2).add(wc))
    } else {
        w_hi_raw.clone()
    };
    let b_prior = BigRat::from_i128((b_prior_f * 100.0).round() as i128, 100);
    let b_round = BigRat::from_i128((b_round_f * 100.0).round() as i128, 100);
    let b_goal = b_round.sub(&r_q(1, 100));
    let (nq_floor, _) = compute_nq_floor(cfg.d_base, &b_round).unwrap();
    let calc_table = synthesize_calc_table_for_n(cfg.n);

    let mut dedup = pareto_dedup_cells(cfg.n, &active);
    let ov_d = max_odd_le(cfg.n).pow(cfg.r_hi as u32);
    dedup.push((cfg.r_hi, cfg.n - 1 - cfg.r_hi, ov_d));

    let ranks: Vec<usize> = {
        let mut s = BTreeSet::new();
        for &(r, _, _) in &dedup { s.insert(r); }
        s.into_iter().collect()
    };
    let mut tmp_sc = RppSubCache::default();
    let tl_ref = tail_le.as_ref().map(|(s, w)| (*s, w));
    let hw_vec = compute_best_hw_all_ranks_cached(cfg.n, &ranks, w_lo, &w_hi, &calc_table, tl_ref, &mut tmp_sc);
    let hw_map: HashMap<usize, BigRat> = ranks.iter().zip(hw_vec.iter()).map(|(&r, e)| (r, e.h_val.clone())).collect();

    let results = Mutex::new(Vec::new());
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|sc| {
        for _ in 0..12usize.min(dedup.len()) {
            sc.spawn(|| {
                let mut pc = S3ProbeCache::default();
                let mut s2_cache = Stage2Cache::default();
                loop {
                    let i = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if i >= dedup.len() { break; }
                    let (r, sm, dc) = dedup[i];
                    let a = if r == cfg.r_hi && dc == ov_d { cfg.n } else { cfg.n - sm };
                    let res = eval_cell_exact(
                        cfg.n, r, a, dc, sm, &hw_map[&r], w_lo, &w_hi, &b_prior, &b_goal, &b_round,
                        &nq_floor, &cfg.facs, &cfg.subset_dmax, tl_ref, ge_list, 10, false,
                        &mut pc, &mut s2_cache,
                    );
                    results.lock().unwrap().push(res);
                }
            });
        }
    });
    let mut rv = results.into_inner().unwrap();
    rv.sort_by(|a, b| b.b_reached.partial_cmp(&a.b_reached).unwrap());
    println!(
        "\n=== ALL-RANK [{}] k={} reg[{}]=[{:.3},{:.3}] d512={} {:.2}->{:.2} ({} cells, dt={:.2}s) ===",
        label, k, reg_idx, w_lo.to_f64(), w_hi.to_f64(), d512, b_prior_f, b_round_f, rv.len(), t0.elapsed().as_secs_f64()
    );
    for r in rv.iter().take(12) {
        println!(
            "  r={:>2} a={:>2} d={:>10} sm={:>2} | ignV2D={:>7.3} | REACHED={:>7.3} S1={:>7.3} hypV2D={:>7.3} | s2={:?}",
            r.r, r.a, r.d_cell, r.s_max, r.b_ign_vor2d, r.b_reached, r.b_stage1_only, r.b_hyp_vor2d, r.stage2_blocked_js
        );
    }
}

fn main() {
    let p10 = |e: u32| BigRat::from_big(false, BigUint::one(), BigUint::from_u64(10).pow(e));

    // 1. ALL RANKS (r=1..=14 + overflow!) on k=21 reg[11] and reg[12] under the EXACT cascade terminal ge_list!
    let ge_cas9 = vec![
        (4, r_q(1, 100)),
        (3, r_q(1, 200)),
        (3, r_q(1, 1000)),
        (14, p10(18)),
        (10, p10(9)),
        (6, p10(5)),
        (6, p10(8)),
        (6, p10(13)),
        (6, p10(22)),
    ];
    let ge_clean56_plus_low6 = vec![
        (6, r_q(1, 100)),
        (5, r_q(1, 100)),
        (4, r_q(1, 100)),
        (3, r_q(1, 200)),
        (3, r_q(1, 1000)),
        (6, p10(5)),
        (6, p10(8)),
        (6, p10(13)),
        (6, p10(22)),
    ];
    let ge_clean4_plus_low6 = vec![
        (4, r_q(1, 100)),
        (3, r_q(1, 200)),
        (3, r_q(1, 1000)),
        (6, p10(5)),
        (6, p10(8)),
        (6, p10(13)),
        (6, p10(22)),
    ];

    scan_all_ranks("cas9 D0", 21, 11, 699.5, 698.5, false, None, &ge_cas9);
    scan_all_ranks("cas9 D0", 21, 12, 699.5, 698.5, false, None, &ge_cas9);
    scan_all_ranks("cas9 d512", 21, 11, 699.5, 698.5, true, None, &ge_cas9);
    scan_all_ranks("clean4+low6 D0", 21, 11, 699.5, 698.5, false, None, &ge_clean4_plus_low6);
    scan_all_ranks("clean56+low6 D0", 21, 11, 699.5, 698.5, false, None, &ge_clean56_plus_low6);

    // 2. Q2 Exact comparison: default vs clean56 vs clean16 vs low_w_s2_cascade on k=19, 20, 21 reg[17..18] AND reg[11..12]!
    let ge_def = vec![(4, r_q(1, 100)), (3, r_q(1, 200)), (3, r_q(1, 1000))];
    let ge_c56 = vec![(6, r_q(1, 100)), (5, r_q(1, 100)), (4, r_q(1, 100)), (3, r_q(1, 200)), (3, r_q(1, 1000))];
    let ge_c16 = vec![(6, r_q(1, 100)), (5, r_q(1, 100)), (4, r_q(1, 100)), (3, r_q(1, 200)), (3, r_q(1, 1000)), (2, r_q(1, 500)), (1, r_q(1, 500))];
    let ge_cas11 = vec![
        (4, r_q(1, 100)), (3, r_q(1, 200)), (3, r_q(1, 1000)),
        (14, p10(18)), (10, p10(9)), (6, p10(2)), (6, p10(3)), (6, p10(5)), (6, p10(8)), (6, p10(13)), (6, p10(22)),
    ];

    for (gname, gl) in [("default", &ge_def), ("clean56", &ge_c56), ("clean16", &ge_c16), ("cascade11", &ge_cas11)] {
        scan_all_ranks(&format!("Q2-{}", gname), 19, 17, 531.5, 530.5, false, None, gl);
        scan_all_ranks(&format!("Q2-{}", gname), 19, 18, 532.0, 531.0, false, None, gl);
        scan_all_ranks(&format!("Q2-{}", gname), 20, 17, 611.0, 610.0, false, None, gl);
        scan_all_ranks(&format!("Q2-{}", gname), 20, 18, 611.5, 610.5, false, None, gl);
        scan_all_ranks(&format!("Q2-{}", gname), 21, 17, 699.0, 697.5, false, None, gl);
        scan_all_ranks(&format!("Q2-{}", gname), 21, 18, 699.0, 698.0, false, None, gl);
    }
}
