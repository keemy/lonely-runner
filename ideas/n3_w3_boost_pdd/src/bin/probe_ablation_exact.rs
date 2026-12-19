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
    compute_best_hw_all_ranks, eta_for_mode, eval_pooling_log_plast_mode, pav_geom_rho_f64,
    stage0_fj_q, synthesize_calc_table_for_n, synthesize_rpp_level_tang_bounded, HKZ3_CERT_DEN16,
    HKZ3_CERT_NUM16, VOR2D_CERT16_N3,
};
use crate::stage2::{fast_s2_check_jk_float_n3, pdd_exp_nat, pdd_loss_log, Stage2Cache};
use crate::types::PoolMode;

fn r(n: i128, d: i128) -> BigRat {
    BigRat::from_i128(n, d)
}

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

fn base_lcm_exp(n: usize, p: u64) -> u32 {
    let mut e = 0u32;
    let mut pw = 1u64;
    while pw.saturating_mul(p) <= (n as u64) + 1 {
        pw *= p;
        e += 1;
    }
    e
}

fn pdd_loss_log_baselcm(n: usize, facs: &[(u64, u32)], k: usize) -> f64 {
    let mut loss = 0.0_f64;
    for &(p, vp) in facs {
        let e0 = base_lcm_exp(n, p).min(vp);
        let kept = pdd_exp_nat(vp, k).max(e0);
        loss += ((vp - kept) as f64) * (p as f64).ln();
    }
    loss
}

/// EXACT parity copy of `hw_rpp::eval_pooling_log_plast_mode` with custom `log_c` table (1-indexed, len 17).
fn eval_pooling_custom_exact(fs_raw: &[f64], log_c_tbl: &[f64]) -> (f64, Vec<(usize, usize)>) {
    let m = fs_raw.len();
    let mut cands: Vec<Vec<f64>> = Vec::with_capacity(7);
    cands.push(fs_raw.to_vec());
    for &rho in &[1.0, 0.98, 0.95, 0.90, 0.85, 0.793] {
        let g = pav_geom_rho_f64(fs_raw, rho);
        cands.push((0..m).map(|j| fs_raw[j].min(g[j])).collect());
    }
    let mut best_log_p = -1e18_f64;
    let mut best_blocks = Vec::new();
    let mut log_ps = vec![0.0_f64; m];
    let mut prev_a = vec![0usize; m];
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
            let mut best_a = 0usize;
            for a in 0..=b {
                let prev_f = if a > 0 { cand[a - 1] } else { 0.0 };
                let prev_lp = if a > 0 { log_ps[a - 1] } else { 0.0 };
                let length = b - a + 1;
                let val = prev_lp + (length as f64) * (cand[b] - prev_f).ln() - log_c_tbl[length];
                if val < best_b {
                    best_b = val;
                    best_a = a;
                }
            }
            log_ps[b] = best_b;
            prev_a[b] = best_a;
        }
        if log_ps[m - 1] > best_log_p {
            best_log_p = log_ps[m - 1];
            let mut blks = Vec::new();
            let mut cur = m;
            while cur > 0 {
                let a = prev_a[cur - 1];
                blks.push((a, cur));
                cur = a;
            }
            blks.reverse();
            best_blocks = blks;
        }
    }
    (best_log_p, best_blocks)
}

#[allow(clippy::too_many_arguments)]
fn sim_custom_exact(
    mode: PoolMode,
    log_c_override: Option<&[f64]>,
    n: usize, r_rank: usize, s_max: usize, d_cell: u64,
    h_val: &BigRat, w_lo: &BigRat, w_hi: &BigRat, fcap_q: &[BigRat],
    b_prior_f: f64, b_round_f: f64, log_nq_f: f64, log_d_base: f64,
    pdd_losses: &[f64], subset_dmax: &[u64], s2_cache: &mut Stage2Cache,
) -> (f64, Vec<f64>) {
    let m = n - 1 - r_rank;
    let use_vor = mode == PoolMode::Vor2D;
    let log_d = (d_cell as f64).ln();
    let log_h = h_val.log_abs_f64();
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let fcap_f: Vec<f64> = fcap_q.iter().map(|v| v.to_f64()).collect();
    let mut f_cur: Vec<f64> = (1..=m).map(|j| fcap_f[j - 1].min(stage0_fj_q(n, j).to_f64())).collect();
    let get_lp = |fs: &[f64]| -> f64 {
        if let Some(lc) = log_c_override {
            eval_pooling_custom_exact(fs, lc).0
        } else {
            eval_pooling_log_plast_mode(fs, use_vor, true)
        }
    };
    let mut lp = get_lp(&f_cur);
    let mut b_cur = 0.5 * (n as f64) * (log_d - log_h - lp);
    let mut ll_cur = log_d - lp;
    let mut b_pdd = b_cur.min(b_prior_f);
    for _iter in 0..35 {
        let mut f_nxt = f_cur.clone();
        let mut moved = false;
        for j_idx in 0..m {
            let j = j_idx + 1;
            if f_cur[j_idx] >= fcap_f[j_idx] - 1e-12 { continue; }
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let eta_sq_f = eta_for_mode(mode, j).to_f64();
            let ok_all = |fv: f64, cache: &mut Stage2Cache| -> bool {
                for kk in 2..=k_max {
                    if !fast_s2_check_jk_float_n3(
                        n, j, kk, true, w_lo_f, w_hi_f, fv, eta_sq_f, b_pdd, b_round_f,
                        log_nq_f, log_d_base, pdd_losses, subset_dmax, r_rank, ll_cur, 0.008, true, cache,
                    ) { return false; }
                }
                true
            };
            if ok_all(fcap_f[j_idx], s2_cache) { f_nxt[j_idx] = fcap_f[j_idx]; moved = true; }
            else {
                let mut lo = f_cur[j_idx];
                let mut hi = fcap_f[j_idx];
                for _ in 0..14 {
                    let mid = 0.5 * (lo + hi);
                    if ok_all(mid, s2_cache) { lo = mid; } else { hi = mid; }
                }
                if lo > f_cur[j_idx] * 1.0001 { f_nxt[j_idx] = lo; moved = true; }
            }
        }
        if !moved { break; }
        f_cur = f_nxt;
        lp = get_lp(&f_cur);
        let b_new = 0.5 * (n as f64) * (log_d - log_h - lp);
        ll_cur = log_d - lp;
        b_pdd = b_new.min(b_prior_f);
        if b_new <= b_round_f - 0.1 { return (b_new, f_cur); }
        if b_cur - b_new < 1e-4 { b_cur = b_new; break; }
        b_cur = b_new;
    }
    (b_cur, f_cur)
}

fn main() {
    let four = BigRat::from_int(4);

    // Build exact log_c tables and ASSERT 1e-9 parity with eval_pooling_log_plast_mode!
    let mut log_c_vor_n3 = vec![0.0_f64; 17];
    for l in 1..=16 { log_c_vor_n3[l] = (VOR2D_CERT16_N3[l] as f64).ln(); }
    let mut log_c_hkz_st = vec![0.0_f64; 17];
    for l in 1..=16 { log_c_hkz_st[l] = (HKZ3_CERT_NUM16[l - 1] as f64).ln() - (HKZ3_CERT_DEN16[l - 1] as f64).ln(); }

    // 1. T5 secantLogRatio (exact verified in Section 1 of probe_verify_all, taking min with N3 for L>=14)
    let t5_ratio: [f64; 17] = [0.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.1911, 1.7888, 3.1041, 6.0415, 14.1364, 36.1771, 100.0242, 320.9238];
    // 2. Coupled secantLogRatio on P_HKZ3(L)
    let cpl_ratio: [f64; 17] = [0.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0646, 1.5215, 2.4513, 4.4714, 9.3326, 22.4246, 62.4332, 202.5947];
    // 3. True direct dpVor(t)^L / prod(t) on antitone HKZ-3 (* 1.01 safety)
    let dpvor_ratio: [f64; 17] = [0.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.01, 1.01, 1.0315, 1.1160, 1.2165, 1.3376, 1.4713, 1.6226];
    // 4. Ideal AM-GM (L^L for all L=1..16, theoretical floor)
    let mut log_c_amgm = vec![0.0_f64; 17];
    let mut log_c_vor_t5 = vec![0.0_f64; 17];
    let mut log_c_vor_cpl = vec![0.0_f64; 17];
    let mut log_c_vor_dp = vec![0.0_f64; 17];
    for l in 1..=16 {
        let ll = (l as f64) * (l as f64).ln();
        log_c_amgm[l] = ll;
        log_c_vor_t5[l] = if l <= 8 { log_c_vor_n3[l] } else { (ll + (t5_ratio[l] * 1.005).ln()).min(log_c_vor_n3[l]) };
        log_c_vor_cpl[l] = if l <= 8 { log_c_vor_n3[l] } else { ll + (cpl_ratio[l] * 1.005).ln() };
        log_c_vor_dp[l] = if l <= 8 { log_c_vor_n3[l] } else { ll + dpvor_ratio[l].ln() };
    }

    // PARITY ASSERTION!
    let test_fs: Vec<f64> = (1..=13).map(|j| stage0_fj_q(20, j).to_f64()).collect();
    let lp_ref_v = eval_pooling_log_plast_mode(&test_fs, true, true);
    let (lp_my_v, blk_ref_v) = eval_pooling_custom_exact(&test_fs, &log_c_vor_n3);
    assert!((lp_ref_v - lp_my_v).abs() < 1e-9, "Vor2D parity fail: {} vs {}", lp_ref_v, lp_my_v);
    let lp_ref_h = eval_pooling_log_plast_mode(&test_fs, false, true);
    let (lp_my_h, blk_ref_h) = eval_pooling_custom_exact(&test_fs, &log_c_hkz_st);
    assert!((lp_ref_h - lp_my_h).abs() < 1e-9, "Hkz3 parity fail: {} vs {}", lp_ref_h, lp_my_h);
    println!("PARITY ASSERTION PASSED to < 1e-9! (stage0 Vor2D blocks={:?}, Hkz3 blocks={:?})", blk_ref_v, blk_ref_h);

    let mut s2_cache = Stage2Cache::default();

    // First: EXACT block decomposition on F_stall (using EXACT MIN+PAV!)
    println!("\n=== EXACT MIN+PAV BLOCK DECOMPOSITION ON F_stall ===");
    for &(label, n, dc, wlo_n, whi_n, bp, br, bt, is_d512) in &[
        ("k=21 [2.47,2.51] B=869->868.75", 20usize, 23105u64, 247i128, 251i128, 869.0_f64, 868.75_f64, 699.0_f64, false),
        ("k=20 d512 reg11  B=764->763.00", 19,      25150,    310,     380,     764.0,     763.0,      611.5,     true),
    ] {
        let mut cfg = KConfig::for_k(n + 1).unwrap();
        if is_d512 { cfg.d_base = 7_449_361_920; cfg.facs[0] = (2, 9); }
        let calc = synthesize_calc_table_for_n(n);
        let w_lo = r(wlo_n, 100);
        let w_hi = r(whi_n, 100);
        let hw = compute_best_hw_all_ranks(n, &[6], &w_lo, &w_hi, &calc, None);
        let hv = &hw[0].h_val;
        let m = n - 1 - 6;
        let fcap_q: Vec<BigRat> = (1..=m)
            .map(|j| {
                let r_den = if j <= 3 { 100_000 } else { 10_000 };
                let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                four.mul(&rr.sq())
            })
            .collect();
        let n_q = compute_nq_floor_exact(cfg.d_base, &r((bt * 2.0) as i128, 2));
        let pdd_st: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();
        let (bv, fv) = sim_custom_exact(PoolMode::Vor2D, None, n, 6, 0, dc, hv, &w_lo, &w_hi, &fcap_q, bp, br, n_q.log_f64(), (cfg.d_base as f64).ln(), &pdd_st, &cfg.subset_dmax, &mut s2_cache);
        let (bh, fh) = sim_custom_exact(PoolMode::Hkz3,  None, n, 6, 0, dc, hv, &w_lo, &w_hi, &fcap_q, bp, br, n_q.log_f64(), (cfg.d_base as f64).ln(), &pdd_st, &cfg.subset_dmax, &mut s2_cache);
        let (lp_n3, blk_n3) = eval_pooling_custom_exact(&fv, &log_c_vor_n3);
        let (lp_t5, blk_t5) = eval_pooling_custom_exact(&fv, &log_c_vor_t5);
        let (lp_cp, blk_cp) = eval_pooling_custom_exact(&fv, &log_c_vor_cpl);
        let (lp_dp, blk_dp) = eval_pooling_custom_exact(&fv, &log_c_vor_dp);
        let (lp_am, blk_am) = eval_pooling_custom_exact(&fv, &log_c_amgm);
        let (lp_h,  blk_h)  = eval_pooling_custom_exact(&fh, &log_c_hkz_st);
        let (lp_ha, blk_ha) = eval_pooling_custom_exact(&fh, &log_c_amgm);
        let sc = 0.5 * (n as f64);
        println!("  {}:", label);
        println!("    Vor2D stall B={:.3}: blocks(N3)={:?}", bv, blk_n3);
        println!("      static ΔB on F_stall: T5={:+.3} (blks={:?}) | Cpl={:+.3} | dpVor={:+.3} (blks={:?}) | ideal_AMGM={:+.3}",
            -sc * (lp_t5 - lp_n3), blk_t5, -sc * (lp_cp - lp_n3), -sc * (lp_dp - lp_n3), blk_dp, -sc * (lp_am - lp_n3));
        println!("    Hkz3  stall B={:.3}: blocks(stock)={:?}, static ΔB(->ideal_AMGM)={:+.3} (blks={:?})",
            bh, blk_h, -sc * (lp_ha - lp_h), blk_ha);
    }

    // Second: EXACT 2x2 ABLATION MATRIX (with 1e-9 verified MIN+PAV!)
    println!("\n=== EXACT 2x2 ABLATION MATRIX (1e-9 VERIFIED MIN+PAV!) ===");
    {
        let cfg = KConfig::for_k(21).unwrap();
        let n = cfg.n;
        let calc = synthesize_calc_table_for_n(n);
        let pdd_st: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();
        let pdd_bl: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log_baselcm(n, &cfg.facs, kk) } else { 0.0 }).collect();
        let log_d_base = (cfg.d_base as f64).ln();

        println!("\n  --- k=21 D_0 (r=6, d=23105, s_max=0, B=876..862 step 1.0) ---");
        for &(w_label, w_lo_n, w_hi_n) in &[("[2.47, 2.51]", 247i128, 251i128), ("reg[10] [2.55,3.10]", 255, 310), ("reg[11] [3.10,3.80]", 310, 380)] {
            let w_lo = r(w_lo_n, 100);
            let w_hi = r(w_hi_n, 100);
            let hw = compute_best_hw_all_ranks(n, &[6], &w_lo, &w_hi, &calc, None);
            let hv = &hw[0].h_val;
            let m = n - 1 - 6;
            let fcap_q: Vec<BigRat> = (1..=m)
                .map(|j| {
                    let r_den = if j <= 3 { 100_000 } else { 10_000 };
                    let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                    four.mul(&rr.sq())
                })
                .collect();
            println!("  W = {}:", w_label);
            for &(cname, lc_opt, pdd_vec) in &[
                ("Stock (N3 + stock PDD)       ", None,                     &pdd_st),
                ("BaseLcm-PDD ONLY             ", None,                     &pdd_bl),
                ("Vor2D-T5 ONLY (stock PDD)    ", Some(&log_c_vor_t5[..]),  &pdd_st),
                ("Vor2D-Cpl ONLY (stock PDD)   ", Some(&log_c_vor_cpl[..]), &pdd_st),
                ("Vor2D-dpVor ONLY (stock PDD) ", Some(&log_c_vor_dp[..]),  &pdd_st),
                ("BaseLcm + Vor2D-T5           ", Some(&log_c_vor_t5[..]),  &pdd_bl),
                ("BaseLcm + Vor2D-dpVor        ", Some(&log_c_vor_dp[..]),  &pdd_bl),
            ] {
                let passes_bt = |bt_f: f64, cache: &mut Stage2Cache| -> (bool, f64) {
                    let n_q = compute_nq_floor_exact(cfg.d_base, &r((bt_f * 4.0).round() as i128, 4));
                    let lnq = n_q.log_f64();
                    let mut worst = -1e9_f64;
                    for b_p in (862..=876).rev() {
                        let bp = b_p as f64;
                        let br = bp - 1.0;
                        let (bv, _) = sim_custom_exact(PoolMode::Vor2D, lc_opt, n, 6, 0, 23105, hv, &w_lo, &w_hi, &fcap_q, bp, br, lnq, log_d_base, pdd_vec, &cfg.subset_dmax, cache);
                        let (bh, _) = sim_custom_exact(PoolMode::Hkz3,  None,   n, 6, 0, 23105, hv, &w_lo, &w_hi, &fcap_q, bp, br, lnq, log_d_base, pdd_vec, &cfg.subset_dmax, cache);
                        let g = bv.min(bh) - (br - 0.1);
                        if g > worst { worst = g; }
                    }
                    (worst <= 0.0, worst)
                };
                let (ok699, g699) = passes_bt(699.0, &mut s2_cache);
                let mut lo = 690.0_f64;
                let mut hi = 704.0_f64;
                for _ in 0..8 {
                    let mid = 0.5 * (lo + hi);
                    if passes_bt(mid, &mut s2_cache).0 { hi = mid; } else { lo = mid; }
                }
                println!("    {}: @699.0 {} (worst {:+.2}) | min B_target ≈ {:.2}", cname, if ok699 { "PASS" } else { "FAIL" }, g699, hi);
            }
        }

        let mut cfg20 = KConfig::for_k(20).unwrap();
        cfg20.d_base = 7_449_361_920;
        cfg20.facs[0] = (2, 9);
        let n20 = cfg20.n;
        let calc20 = synthesize_calc_table_for_n(n20);
        let pdd20_st: Vec<f64> = (0..=n20).map(|kk| if kk >= 2 { pdd_loss_log(&cfg20.facs, kk) } else { 0.0 }).collect();
        let pdd20_bl: Vec<f64> = (0..=n20).map(|kk| if kk >= 2 { pdd_loss_log_baselcm(n20, &cfg20.facs, kk) } else { 0.0 }).collect();
        let log_d20 = (cfg20.d_base as f64).ln();

        println!("\n  --- k=20 --d512 (r=6, d=25150, s_max=0, B=768..756 step 1.0) ---");
        for &(w_label, w_lo_n, w_hi_n) in &[("reg[10] [2.55,3.10]", 255i128, 310i128), ("reg[11] [3.10,3.80]", 310, 380)] {
            let w_lo = r(w_lo_n, 100);
            let w_hi = r(w_hi_n, 100);
            let hw = compute_best_hw_all_ranks(n20, &[6], &w_lo, &w_hi, &calc20, None);
            let hv = &hw[0].h_val;
            let m = n20 - 1 - 6;
            let fcap_q: Vec<BigRat> = (1..=m)
                .map(|j| {
                    let r_den = if j <= 3 { 100_000 } else { 10_000 };
                    let (rr, _) = synthesize_rpp_level_tang_bounded(n20, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                    four.mul(&rr.sq())
                })
                .collect();
            println!("  W = {}:", w_label);
            for &(cname, lc_opt, pdd_vec) in &[
                ("Stock (N3 + stock PDD)       ", None,                     &pdd20_st),
                ("BaseLcm-PDD ONLY             ", None,                     &pdd20_bl),
                ("Vor2D-T5 ONLY (stock PDD)    ", Some(&log_c_vor_t5[..]),  &pdd20_st),
                ("Vor2D-Cpl ONLY (stock PDD)   ", Some(&log_c_vor_cpl[..]), &pdd20_st),
                ("Vor2D-dpVor ONLY (stock PDD) ", Some(&log_c_vor_dp[..]),  &pdd20_st),
                ("BaseLcm + Vor2D-T5           ", Some(&log_c_vor_t5[..]),  &pdd20_bl),
                ("BaseLcm + Vor2D-dpVor        ", Some(&log_c_vor_dp[..]),  &pdd20_bl),
            ] {
                let passes_bt = |bt_f: f64, cache: &mut Stage2Cache| -> (bool, f64) {
                    let n_q = compute_nq_floor_exact(cfg20.d_base, &r((bt_f * 4.0).round() as i128, 4));
                    let lnq = n_q.log_f64();
                    let mut worst = -1e9_f64;
                    for b_p in (756..=768).rev() {
                        let bp = b_p as f64;
                        let br = bp - 1.0;
                        let (bv, _) = sim_custom_exact(PoolMode::Vor2D, lc_opt, n20, 6, 0, 25150, hv, &w_lo, &w_hi, &fcap_q, bp, br, lnq, log_d20, pdd_vec, &cfg20.subset_dmax, cache);
                        let (bh, _) = sim_custom_exact(PoolMode::Hkz3,  None,   n20, 6, 0, 25150, hv, &w_lo, &w_hi, &fcap_q, bp, br, lnq, log_d20, pdd_vec, &cfg20.subset_dmax, cache);
                        let g = bv.min(bh) - (br - 0.1);
                        if g > worst { worst = g; }
                    }
                    (worst <= 0.0, worst)
                };
                let (ok6115, g6115) = passes_bt(611.5, &mut s2_cache);
                let mut lo = 602.0_f64;
                let mut hi = 616.0_f64;
                for _ in 0..8 {
                    let mid = 0.5 * (lo + hi);
                    if passes_bt(mid, &mut s2_cache).0 { hi = mid; } else { lo = mid; }
                }
                println!("    {}: @611.5 {} (worst {:+.2}) | min B_target ≈ {:.2}", cname, if ok6115 { "PASS" } else { "FAIL" }, g6115, hi);
            }
        }
    }
}
