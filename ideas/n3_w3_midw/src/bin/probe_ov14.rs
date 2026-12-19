//! Exact probe of the `k = 21 reg[11..12]` overflow cell (`r = 14, a = 20, d = 19^14, s_max = 5`)
//! and zero-Lean-change cascade fixes across all ranks `r = 1..=14 + ov_cell`.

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

fn p10(e: u32) -> BigRat {
    BigRat::from_big(false, BigUint::one(), BigUint::from_u64(10).pow(e))
}

fn repo_root() -> PathBuf {
    let cwd = std::env::current_dir().unwrap();
    if cwd.join("LonelyRunner").join("Sieve").exists() {
        cwd
    } else {
        cwd.join("..").join("..")
    }
}

fn eval_ov_single(
    label: &str,
    cfg: &KConfig,
    r_hi: usize,
    w_lo: &BigRat,
    w_hi_raw: &BigRat,
    b_prior: &BigRat,
    b_goal: &BigRat,
    b_round: &BigRat,
    nq_floor: &BigUint,
    calc_table: &[n3_w3_midw::types::CalcEntry],
    tail_le: Option<(usize, BigRat)>,
    ge_list: &[(usize, BigRat)],
) {
    let w_hi = if let Some((s_t, ref wc)) = tail_le {
        w_hi_raw.clone().min(r_q(s_t as i128, 2).add(wc))
    } else {
        w_hi_raw.clone()
    };
    let ov_d = max_odd_le(cfg.n).pow(r_hi as u32);
    let sm = cfg.n - 1 - r_hi;
    let mut tmp_sc = RppSubCache::default();
    let tl_ref = tail_le.as_ref().map(|(s, w)| (*s, w));
    let hw_vec = compute_best_hw_all_ranks_cached(cfg.n, &[r_hi], w_lo, &w_hi, calc_table, tl_ref, &mut tmp_sc);
    let h_val = &hw_vec[0].h_val;
    let mut pc = S3ProbeCache::default();
    let mut s2_cache = Stage2Cache::default();
    let res = eval_cell_exact(
        cfg.n, r_hi, cfg.n, ov_d, sm, h_val, w_lo, &w_hi, b_prior, b_goal, b_round,
        nq_floor, &cfg.facs, &cfg.subset_dmax, tl_ref, ge_list, 10, false, &mut pc, &mut s2_cache,
    );
    println!(
        "  {:<44} | r_hi={:2} sm={} | lnH={:7.2} | ignV2D={:7.3} | REACHED={:7.3} S1={:7.3} hypV2D={:7.3} | s2={:?}",
        label, r_hi, sm, h_val.to_f64().ln(), res.b_ign_vor2d, res.b_reached, res.b_stage1_only, res.b_hyp_vor2d, res.stage2_blocked_js
    );
}

fn check_layer_all_ranks(
    label: &str,
    cfg: &KConfig,
    dedup: &[(usize, usize, u64)],
    ov_d: u64,
    w_lo: &BigRat,
    w_hi_raw: &BigRat,
    b_prior: &BigRat,
    b_goal: &BigRat,
    b_round: &BigRat,
    nq_floor: &BigUint,
    calc_table: &[n3_w3_midw::types::CalcEntry],
    tail_le: Option<(usize, BigRat)>,
    ge_list: &[(usize, BigRat)],
) {
    let t0 = Instant::now();
    let w_hi = if let Some((s_t, ref wc)) = tail_le {
        w_hi_raw.clone().min(r_q(s_t as i128, 2).add(wc))
    } else {
        w_hi_raw.clone()
    };
    let ranks: Vec<usize> = {
        let mut s = BTreeSet::new();
        for &(r, _, _) in dedup { s.insert(r); }
        s.into_iter().collect()
    };
    let mut tmp_sc = RppSubCache::default();
    let tl_ref = tail_le.as_ref().map(|(s, w)| (*s, w));
    let hw_vec = compute_best_hw_all_ranks_cached(cfg.n, &ranks, w_lo, &w_hi, calc_table, tl_ref, &mut tmp_sc);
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
                        cfg.n, r, a, dc, sm, &hw_map[&r], w_lo, &w_hi, b_prior, b_goal, b_round,
                        nq_floor, &cfg.facs, &cfg.subset_dmax, tl_ref, ge_list, 10, false,
                        &mut pc, &mut s2_cache,
                    );
                    results.lock().unwrap().push(res);
                }
            });
        }
    });
    let mut rv = results.into_inner().unwrap();
    rv.sort_by(|a, b| b.b_reached.partial_cmp(&a.b_reached).unwrap());
    let top = &rv[0];
    let ov = rv.iter().find(|x| x.r == cfg.r_hi && x.d_cell == ov_d).unwrap();
    println!(
        "  {:<46} | WORST={:7.3} (r={:2} a={:2} sm={:2} s2={:?}) | ov14={:7.3} (ignV2D={:7.3}) | dt={:.2}s",
        label, top.b_reached, top.r, top.a, top.s_max, top.stage2_blocked_js, ov.b_reached, ov.b_ign_vor2d, t0.elapsed().as_secs_f64()
    );
}

fn main() {
    let t_all = Instant::now();
    let cfg = KConfig::for_k(21).unwrap();
    let preset = CapPreset::from_name("K21_V6").unwrap();
    let sieve_dir = repo_root().join("LonelyRunner").join("Sieve");
    let (_map, active) = build_n2_caps(&sieve_dir, cfg.n, cfg.r_hi, &preset.overrides).unwrap();
    let mut dedup = pareto_dedup_cells(cfg.n, &active);
    let ov_d = max_odd_le(cfg.n).pow(cfg.r_hi as u32);
    dedup.push((cfg.r_hi, cfg.n - 1 - cfg.r_hi, ov_d));

    let grid = build_w_grid_for_round(cfg.n, false);
    let calc_table = synthesize_calc_table_for_n(cfg.n);
    let b_prior = r_q(6995, 10);
    let b_round = r_q(6985, 10);
    let b_goal = r_q(6984, 10);
    let (nq_floor, _) = compute_nq_floor(cfg.d_base, &b_round).unwrap();

    println!("=== PART 1: k=21 OVERFLOW CELL (r=14, s_max=5, d=19^14) AT 699.5 -> 698.5 ===");
    for &reg_idx in &[11usize, 12usize] {
        let (ref w_lo, ref w_hi_raw) = grid[reg_idx];
        println!("\n--- reg[{}] = [{:.3}, {:.3}] ---", reg_idx, w_lo.to_f64(), w_hi_raw.to_f64());
        // Current low_w_s2_cascade steps 0..4
        eval_ov_single("cur step0: tl=(6,1e-22) ge=[]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((6, p10(22))), &[]);
        eval_ov_single("cur step1: tl=(6,1e-13) ge=[(6,1e-22)]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((6, p10(13))), &[(6, p10(22))]);
        eval_ov_single("cur step2: tl=(6,1e-8)  ge=[(6,1e-13)]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((6, p10(8))), &[(6, p10(13))]);
        eval_ov_single("cur step3: tl=(6,1e-5)  ge=[(6,1e-8)]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((6, p10(5))), &[(6, p10(8))]);
        // FIX A: start with s_t=5 cuts (since ov_cell has s_max=5!)
        eval_ov_single("FIX-A0: tl=(5,1e-22) ge=[]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((5, p10(22))), &[]);
        eval_ov_single("FIX-A1: tl=(5,1e-13) ge=[(5,1e-22)]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((5, p10(13))), &[(5, p10(22))]);
        eval_ov_single("FIX-A2: tl=(5,1e-8)  ge=[(5,1e-13)]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((5, p10(8))), &[(5, p10(13))]);
        eval_ov_single("FIX-A3: tl=(5,1e-5)  ge=[(5,1e-8)]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((5, p10(5))), &[(5, p10(8))]);
        eval_ov_single("FIX-A4: tl=(5,1e-2)  ge=[(5,1e-5)]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((5, p10(2))), &[(5, p10(5))]);
        eval_ov_single("FIX-A5: tl=(6,1e-13) ge=[(5,1e-2)]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((6, p10(13))), &[(5, p10(2))]);
        eval_ov_single("FIX-A6: tl=(6,1e-2)  ge=[(5,1e-2)]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((6, p10(2))), &[(5, p10(2))]);
        // FIX B: start with s_t=4 cuts
        eval_ov_single("FIX-B0: tl=(4,1e-22) ge=[]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((4, p10(22))), &[]);
        eval_ov_single("FIX-B1: tl=(4,1e-5)  ge=[(4,1e-22)]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((4, p10(5))), &[(4, p10(22))]);
        eval_ov_single("FIX-B2: tl=(4,1e-2)  ge=[(4,1e-5)]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((4, p10(2))), &[(4, p10(5))]);
        eval_ov_single("FIX-B3: tl=(6,1e-13) ge=[(4,1e-2)]", &cfg, 14, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((6, p10(13))), &[(4, p10(2))]);
        // FIX C: r_hi = 15 (s_max = 4, d = 19^15)
        eval_ov_single("FIX-C0: r_hi=15 tl=(6,1e-13) ge=[(6,1e-22)]", &cfg, 15, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, Some((6, p10(13))), &[(6, p10(22))]);
        eval_ov_single("FIX-C1: r_hi=15 tl=None      ge=[(6,1e-2)]", &cfg, 15, w_lo, w_hi_raw, &b_prior, &b_goal, &b_round, &nq_floor, &calc_table, None, &[(6, p10(2))]);
    }

    println!("\n=== PART 2: ALL-RANK (67 cells + ov14) CLOSURE OF FIX-A CASCADE ON k=21 reg[11] & reg[12] AT 698.0 -> 697.0 ===");
    let b_prior2 = r_q(6980, 10);
    let b_round2 = r_q(6970, 10);
    let b_goal2 = r_q(6969, 10);
    let (nq2, _) = compute_nq_floor(cfg.d_base, &b_round2).unwrap();
    let layers: Vec<(&str, Option<(usize, BigRat)>, Vec<(usize, BigRat)>)> = vec![
        ("L0: tl=(5,1e-22) ge=[]", Some((5, p10(22))), vec![]),
        ("L1: tl=(5,1e-13) ge=[(5,1e-22)]", Some((5, p10(13))), vec![(5, p10(22))]),
        ("L2: tl=(5,1e-8)  ge=[(5,1e-13)]", Some((5, p10(8))), vec![(5, p10(13))]),
        ("L3: tl=(5,1e-5)  ge=[(5,1e-8)]", Some((5, p10(5))), vec![(5, p10(8))]),
        ("L4: tl=(5,1e-2)  ge=[(5,1e-5)]", Some((5, p10(2))), vec![(5, p10(5))]),
        ("L5: tl=(6,1e-13) ge=[(5,1e-2)]", Some((6, p10(13))), vec![(5, p10(2))]),
        ("L6: tl=(6,1e-5)  ge=[(5,1e-2),(6,1e-13)]", Some((6, p10(5))), vec![(5, p10(2)), (6, p10(13))]),
        ("L7: tl=(6,1e-2)  ge=[(5,1e-2),(6,1e-5)]", Some((6, p10(2))), vec![(5, p10(2)), (6, p10(5))]),
        ("L8: tl=(4,1e-2)  ge=[(5,1e-2),(6,1e-2)]", Some((4, p10(2))), vec![(5, p10(2)), (6, p10(2))]),
        ("L9: tl=None      ge=[(4,1e-2),(5,1e-2),(6,1e-2)]", None, vec![(4, p10(2)), (5, p10(2)), (6, p10(2))]),
    ];
    for &reg_idx in &[11usize, 12usize] {
        let (ref w_lo, ref w_hi_raw) = grid[reg_idx];
        println!("\n--- All-rank FIX-A cascade on reg[{}] = [{:.3}, {:.3}] (698.0 -> 697.0) ---", reg_idx, w_lo.to_f64(), w_hi_raw.to_f64());
        for (name, tl, ge) in &layers {
            check_layer_all_ranks(name, &cfg, &dedup, ov_d, w_lo, w_hi_raw, &b_prior2, &b_goal2, &b_round2, &nq2, &calc_table, tl.clone(), ge);
        }
    }
    println!("\nTotal dt={:.2}s", t_all.elapsed().as_secs_f64());
}
