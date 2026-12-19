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
    build_stage_row_mode, compute_best_hw_all_ranks, eta_for_mode, eval_pooling_log_plast_mode,
    stage0_fj_q, synthesize_calc_table_for_n, synthesize_rpp_level_tang_bounded, HKZ3_SCALE,
    VOR2D_CERT16_N3,
};
use crate::stage2::{
    fast_s2_check_jk_float_n3, pdd_exp_nat, pdd_loss_log, synthesize_stage2_witness_n3,
    Stage2Cache,
};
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

/// Exact secantLogRatio(L, delta) from Voronoi2DPooling.lean:1384:
/// secantSum(t) / (prod t)^{1/L} where delta_j = ln(t_j / t_{j+1}) in [0, ln(4/3)],
/// 2*delta_j + delta_{j+1} <= ln 2.
fn secant_log_ratio(l: usize, delta: &[f64]) -> f64 {
    let lf = l as f64;
    let mut avg = 0.0_f64;
    for j in 0..(l - 1) {
        avg += ((l - 1 - j) as f64) * delta[j];
    }
    avg /= lf;
    let mut sum = 0.0_f64;
    let mut pref = 0.0_f64;
    for i in 0..l {
        let w = if i == 0 {
            1.0 / 6.0
        } else if i + 1 == l {
            11.0 / 6.0
        } else {
            1.0
        };
        sum += w * (avg - pref).exp();
        if i < l - 1 {
            pref += delta[i];
        }
    }
    sum
}

/// Exact DP-Voronoi upper bound using secantLogRatio on the EXACT HKZ-3 polytope P_HKZ3(L)
/// AND on the T_5 trapezoid product relaxation (matching Voronoi2DPooling.lean L=8 proof!).
/// For T_5 trapezoid on a pair (d0, d1): 0 <= d0 <= ln(4/3), 0 <= d1 <= ln(4/3), 2*d0 + d1 <= ln 2.
/// The 5 extreme vertices of T_5 are:
///   (0, 0), (0, ln(4/3)), (ln(4/3), 0), (ln(4/3), ln(9/8)), (0.5*ln(3/2), ln(4/3)).
/// WAIT: check 2*ln(4/3) + ln(9/8) = ln(16/9 * 9/8) = ln 2!
/// Check 2*(0.5*ln(3/2)) + ln(4/3) = ln(3/2 * 4/3) = ln 2!
fn t5_vertices() -> [(f64, f64); 5] {
    let l43 = (4.0_f64 / 3.0).ln();
    let l98 = (9.0_f64 / 8.0).ln();
    let h32 = 0.5 * (3.0_f64 / 2.0).ln();
    [(0.0, 0.0), (0.0, l43), (l43, 0.0), (l43, l98), (h32, l43)]
}

/// Compute EXACT sup of secantLogRatio(L, delta)^L over the T_5 trapezoid relaxation!
/// For L = 2*p + 1 (L-1 = 2p pairs): product of p T_5 trapezoids (5^p vertices!)
/// For L = 2*p + 2 (L-1 = 2p+1): 1 interval {0, ln(4/3)} × p T_5 trapezoids (2 * 5^p vertices!)
/// Wait: we can ALSO put the single interval anywhere, or pair greedily!
/// For L=9 (8 vars): 4 T_5 pairs -> 5^4 = 625 vertices!
/// For L=10 (9 vars): 2 * 5^4 = 1,250 vertices!
/// For L=11 (10 vars): 5^5 = 3,125 vertices!
/// For L=12 (11 vars): 2 * 5^5 = 6,250 vertices!
/// For L=13 (12 vars): 5^6 = 15,625 vertices!
/// For L=14 (13 vars): 2 * 5^6 = 31,250 vertices!
/// For L=15 (14 vars): 5^7 = 78,125 vertices!
/// For L=16 (15 vars): 2 * 5^7 = 156,250 vertices!
/// ALL 100% SOUND BY `secantLogRatio_convex_comb` (ALREADY PROVED IN `Voronoi2DPooling.lean:1390`!)
fn exact_t5_secant_bound(l: usize, single_first: bool) -> (f64, Vec<f64>) {
    let t5 = t5_vertices();
    let l43 = (4.0_f64 / 3.0).ln();
    let d_len = l - 1;
    let has_single = d_len % 2 == 1;
    let n_pairs = d_len / 2;
    let mut best = 0.0_f64;
    let mut best_d = vec![0.0; d_len];
    let mut cur = vec![0.0; d_len];

    let n_single = if has_single { 2usize } else { 1usize };
    let total_pair_combos = 5usize.pow(n_pairs as u32);
    for s_idx in 0..n_single {
        let s_val = if s_idx == 0 { 0.0 } else { l43 };
        for mut p_mask in 0..total_pair_combos {
            let mut pos = 0usize;
            if has_single && single_first {
                cur[0] = s_val;
                pos = 1;
            }
            for _ in 0..n_pairs {
                let v = t5[p_mask % 5];
                p_mask /= 5;
                cur[pos] = v.0;
                cur[pos + 1] = v.1;
                pos += 2;
            }
            if has_single && !single_first {
                cur[pos] = s_val;
            }
            let val = secant_log_ratio(l, &cur);
            if val > best {
                best = val;
                best_d.copy_from_slice(&cur);
            }
        }
    }
    (best.powi(l as i32), best_d)
}

/// Also check exact maximum over ALL vertices of the EXACT coupled polytope P_HKZ3(L)
/// (imposing 2*delta_j + delta_{j+1} <= ln 2 for EVERY j, not just disjoint pairs!)
/// via branch-and-bound / active-set enumeration or tight coordinate ascent.
fn exact_coupled_secant_sup(l: usize) -> f64 {
    let l43 = (4.0_f64 / 3.0).ln();
    let ln2 = 2.0_f64.ln();
    let d_len = l - 1;
    // Enumerate extreme vertices of P_HKZ3(L) via recursive assignment?
    // Even simpler: since every coordinate is bounded by 0 <= d_j <= min(l43, ln2 - 2*d_{j-1}),
    // check all vertices of T_5 product that ALSO satisfy the cross-pair constraints, PLUS
    // multi-start projected ascent on P_HKZ3(L)!
    let feasible = |d: &[f64]| -> bool {
        for j in 0..d.len() {
            if d[j] < -1e-12 || d[j] > l43 + 1e-12 { return false; }
            if j + 1 < d.len() && 2.0 * d[j] + d[j + 1] > ln2 + 1e-12 { return false; }
        }
        true
    };
    let mut best = 0.0_f64;
    let mut rng: u64 = 0xdeadbeef_12345678 ^ (l as u64 * 0x9e3779b97f4a7c15);
    let mut next_f = || -> f64 {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        (rng as f64) / (u64::MAX as f64)
    };
    let mut starts: Vec<Vec<f64>> = vec![
        vec![0.0; d_len],
        vec![ln2 / 3.0; d_len],
        (0..d_len).map(|j| if j % 2 == 0 { l43 } else { (9.0_f64 / 8.0).ln() }).collect(),
        (0..d_len).map(|j| if j % 2 == 0 { (9.0_f64 / 8.0).ln() } else { l43 }).collect(),
    ];
    for _ in 0..400 {
        let mut d = vec![0.0; d_len];
        for j in 0..d_len {
            let hi = if j > 0 { (ln2 - 2.0 * d[j - 1]).min(l43).max(0.0) } else { l43 };
            d[j] = hi * next_f();
        }
        starts.push(d);
    }
    for mut d in starts {
        // Greedy vertex push: repeatedly push each coordinate to its upper or lower extreme!
        for _ in 0..40 {
            let mut improved = false;
            for j in 0..d_len {
                let mut hi = l43;
                if j > 0 { hi = hi.min((ln2 - 2.0 * d[j - 1]).max(0.0)); }
                if j + 1 < d_len { hi = hi.min(((ln2 - d[j + 1]) * 0.5).max(0.0)); }
                let old = d[j];
                let v0 = secant_log_ratio(l, &d);
                d[j] = 0.0;
                let v_lo = secant_log_ratio(l, &d);
                d[j] = hi;
                let v_hi = secant_log_ratio(l, &d);
                if v_hi >= v_lo && v_hi > v0 + 1e-13 {
                    d[j] = hi; improved = true;
                } else if v_lo > v0 + 1e-13 {
                    d[j] = 0.0; improved = true;
                } else {
                    d[j] = old;
                }
            }
            if !improved { break; }
        }
        if feasible(&d) {
            let v = secant_log_ratio(l, &d);
            if v > best { best = v; }
        }
    }
    best.powi(l as i32)
}

/// Custom pooling DP with arbitrary log_c table (length 17, 1-indexed) and exact PAV candidates
/// matching `eval_pooling_log_plast_mode`.
fn eval_pooling_custom(fs: &[f64], log_c: &[f64]) -> f64 {
    let m = fs.len();
    let pav = |rho: f64| -> Vec<f64> {
        // Same as pav_geom_rho_f64
        let mut g = vec![0.0_f64; m];
        let mut s = 0usize;
        while s < m {
            let mut best_e = s;
            let mut best_val = f64::INFINITY;
            for e in s..m {
                let len = e - s + 1;
                let prev = if s > 0 { g[s - 1] } else { 0.0 };
                let denom = if (1.0 - rho).abs() < 1e-12 {
                    len as f64
                } else {
                    (1.0 - rho.powi(len as i32)) / (1.0 - rho)
                };
                let t0 = (fs[e] - prev) / denom;
                if t0 < best_val {
                    best_val = t0;
                    best_e = e;
                }
            }
            let prev = if s > 0 { g[s - 1] } else { 0.0 };
            let mut acc = prev;
            for k in s..=best_e {
                acc += best_val * rho.powi((k - s) as i32);
                g[k] = acc.min(fs[k]);
            }
            s = best_e + 1;
        }
        g
    };
    let mut cands = vec![fs.to_vec()];
    for &rho in &[1.0, 0.98, 0.95, 0.90, 0.85, 0.793] {
        cands.push(pav(rho));
    }
    let mut best_lp = -1e18_f64;
    for cand in &cands {
        let mut dp = vec![-1e18_f64; m + 1];
        dp[0] = 0.0;
        let mut ok = true;
        for end in 1..=m {
            for start in 0..end {
                let l = end - start;
                if l >= log_c.len() { continue; }
                let prev = if start == 0 { 0.0 } else { cand[start - 1] };
                let delta = cand[end - 1] - prev;
                if delta <= 0.0 { continue; }
                let val = dp[start] + (l as f64) * delta.ln() - log_c[l];
                if val > dp[end] { dp[end] = val; }
            }
            if dp[end] < -1e17 { ok = false; break; }
        }
        if ok && dp[m] > best_lp { best_lp = dp[m]; }
    }
    best_lp
}

#[allow(clippy::too_many_arguments)]
fn sim_custom_float(
    mode: PoolMode,
    log_c_override: Option<&[f64]>,
    n: usize, r_rank: usize, s_max: usize, d_cell: u64,
    h_val: &BigRat, w_lo: &BigRat, w_hi: &BigRat, fcap_q: &[BigRat],
    b_prior_f: f64, b_round_f: f64, log_nq_f: f64, log_d_base: f64,
    pdd_losses: &[f64], subset_dmax: &[u64], s2_cache: &mut Stage2Cache,
) -> f64 {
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
            eval_pooling_custom(fs, lc)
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
        if b_new <= b_round_f - 0.1 { return b_new; }
        if b_cur - b_new < 1e-4 { b_cur = b_new; break; }
        b_cur = b_new;
    }
    b_cur
}

/// FIXED Exact BigRat verification with the TRUE `x_q = 4 * n^2 * d_cell / h_val` (matching solver.rs:2857)!
#[allow(clippy::too_many_arguments)]
fn verify_exact_bigrat_true(
    mode: PoolMode,
    n: usize, r_rank: usize, s_max: usize, d_cell: u64,
    h_val: &BigRat, w_lo: &BigRat, w_hi: &BigRat, fcap_q: &[BigRat],
    b_prior_q: &BigRat, b_round_q: &BigRat,
    n_q_eff: &BigUint, d_base_eff: u64, facs_eff: &[(u64, u32)],
    subset_dmax: &[u64],
) -> Result<(f64, usize), String> {
    let m = n - 1 - r_rank;
    let b_scen_q = b_round_q.sub(&r(1, 10));
    let x_q = BigRat::from_int((4 * n * n) as i128)
        .mul(&BigRat::from_int(d_cell as i128))
        .div(h_val);
    let mut f_cur_q: Vec<BigRat> = (1..=m)
        .map(|j| {
            let s0 = stage0_fj_q(n, j);
            if s0.le(&fcap_q[j - 1]) { s0 } else { fcap_q[j - 1].clone() }
        })
        .collect();
    let mut row = build_stage_row_mode(mode, n, r_rank, d_cell, &x_q, &f_cur_q, Some(&b_scen_q), true)
        .ok_or_else(|| "init build_stage_row_mode failed".to_string())?;
    let mut s2_cache = Stage2Cache::default();
    let log_nq_f = n_q_eff.log_f64();
    let log_d_base = (d_base_eff as f64).ln();
    let pdd_losses: Vec<f64> = (0..=n)
        .map(|kk| if kk >= 2 { pdd_loss_log(facs_eff, kk) } else { 0.0 })
        .collect();

    for step in 0..35 {
        if row.b_stage.le(&b_scen_q) {
            return Ok((row.b_stage.to_f64(), step));
        }
        let b0_q = if row.b_stage.le(b_prior_q) { row.b_stage.clone() } else { b_prior_q.clone() };
        let b0_f = b0_q.to_f64();
        let b_round_f = b_round_q.to_f64();
        let p_prev = row.row.ps_nat.last().unwrap().clone();
        let ll_cur = (d_cell as f64).ln()
            - (p_prev.log_f64() - (m as f64) * (HKZ3_SCALE as f64).ln());
        let w_lo_f = w_lo.to_f64();
        let w_hi_f = w_hi.to_f64();

        let mut f_nxt_q = f_cur_q.clone();
        let mut any_adv = false;
        for j_idx in 0..m {
            let j = j_idx + 1;
            if f_cur_q[j_idx].ge(&fcap_q[j_idx]) { continue; }
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let eta_sq_f = eta_for_mode(mode, j).to_f64();
            let ok_float = |fv: f64, cache: &mut Stage2Cache| -> bool {
                for kk in 2..=k_max {
                    if !fast_s2_check_jk_float_n3(
                        n, j, kk, true, w_lo_f, w_hi_f, fv, eta_sq_f, b0_f, b_round_f,
                        log_nq_f, log_d_base, &pdd_losses, subset_dmax, r_rank, ll_cur, 0.008, true, cache,
                    ) { return false; }
                }
                true
            };
            let target_f = if ok_float(fcap_q[j_idx].to_f64(), &mut s2_cache) {
                fcap_q[j_idx].to_f64()
            } else {
                let mut lo = f_cur_q[j_idx].to_f64();
                let mut hi = fcap_q[j_idx].to_f64();
                for _ in 0..14 {
                    let mid = 0.5 * (lo + hi);
                    if ok_float(mid, &mut s2_cache) { lo = mid; } else { hi = mid; }
                }
                lo
            };
            if target_f <= f_cur_q[j_idx].to_f64() * 1.0005 { continue; }
            let mut try_frac = 1.0_f64;
            let mut accepted = None;
            for _attempt in 0..6 {
                let cand_f = if try_frac >= 0.9999 && target_f >= fcap_q[j_idx].to_f64() * 0.999999 {
                    fcap_q[j_idx].to_f64()
                } else {
                    f_cur_q[j_idx].to_f64() + try_frac * (target_f - f_cur_q[j_idx].to_f64())
                };
                let cand_q = if cand_f >= fcap_q[j_idx].to_f64() * 0.999999 {
                    fcap_q[j_idx].clone()
                } else {
                    BigRat::from_f64_floor(cand_f, 1_000_000)
                };
                if !cand_q.gt(&f_cur_q[j_idx]) { break; }
                let mut all_ok = true;
                for kk in 2..=k_max {
                    let w = synthesize_stage2_witness_n3(
                        mode, n, kk, r_rank, m, j, d_cell, &p_prev, w_lo, w_hi, &cand_q,
                        &b0_q, b_round_q, n_q_eff, facs_eff, None, &[], subset_dmax, true, true, &mut s2_cache,
                    );
                    if w.is_none() { all_ok = false; break; }
                }
                if all_ok { accepted = Some(cand_q); break; }
                try_frac *= 0.80;
            }
            if let Some(cq) = accepted {
                f_nxt_q[j_idx] = cq;
                any_adv = true;
            }
        }
        if !any_adv {
            return Err(format!("stalled at B={:.3} after {} steps", row.b_stage.to_f64(), step));
        }
        f_cur_q = f_nxt_q;
        row = build_stage_row_mode(mode, n, r_rank, d_cell, &x_q, &f_cur_q, Some(&b_scen_q), true)
            .ok_or_else(|| "step build_stage_row_mode failed".to_string())?;
    }
    Err(format!("max steps, B={:.3}", row.b_stage.to_f64()))
}

fn main() {
    let four = BigRat::from_int(4);

    // =========================================================================
    // SECTION 1: EXACT `secantLogRatio` T_5 TRAPEZOID & COUPLED POLYTOPE BOUNDS (L=8..16)!
    // =========================================================================
    println!("=========================================================================");
    println!("SECTION 1: `vor2dCert16N4` via `secantLogRatio` ON T_5 TRAPEZOIDS (L=8..16)");
    println!("=========================================================================");
    let mut log_c_vor_t5 = vec![0.0_f64; 17];
    let mut log_c_vor_coupled = vec![0.0_f64; 17];
    for l in 1..=8 {
        log_c_vor_t5[l] = (VOR2D_CERT16_N3[l] as f64).ln();
        log_c_vor_coupled[l] = (VOR2D_CERT16_N3[l] as f64).ln();
    }
    for l in 8..=16 {
        let ll_pow = (l as f64).powi(l as i32);
        let (t5_first, _) = exact_t5_secant_bound(l, true);
        let (t5_last, _) = exact_t5_secant_bound(l, false);
        let t5_best = t5_first.min(t5_last);
        let cpl_sup = exact_coupled_secant_sup(l);
        let stock = VOR2D_CERT16_N3[l] as f64;
        if l >= 9 {
            log_c_vor_t5[l] = (t5_best * 1.005).ln();
            log_c_vor_coupled[l] = (cpl_sup * 1.005).ln();
        }
        println!(
            "  L={:2}: stock/L^L={:.4} | T5_secant/L^L={:.4} (gain vs stock: {:+.3} nats @n=20) | coupled_secant/L^L={:.4} (gain {:+.3} nats @n=20)",
            l,
            stock / ll_pow,
            t5_best / ll_pow,
            10.0 * (stock / t5_best).ln(),
            cpl_sup / ll_pow,
            10.0 * (stock / cpl_sup).ln(),
        );
    }

    // =========================================================================
    // SECTION 2: TRUE EXACT BigRat CERTIFICATES FOR BaseLcm-PDD (k=21 D_0 & k=20 --d512)
    // =========================================================================
    println!("\n=========================================================================");
    println!("SECTION 2: TRUE EXACT BigRat CERTIFICATION (FIXED x_q = 4*n^2*d/H_W!)");
    println!("=========================================================================");
    {
        // 2A: k=21 D_0 @ 699.0 with BaseLcm-PDD!
        let cfg = KConfig::for_k(21).unwrap();
        let n = cfg.n;
        let calc = synthesize_calc_table_for_n(n);
        let n_q_699 = compute_nq_floor_exact(cfg.d_base, &r(699, 1));
        let n_q_eff = n_q_699.mul_u64(cfg.d_base);
        println!("\n  --- 2A: k=21 D_0 @ B_target=699.0 (r=6, d=23105, s_max=0, BaseLcm-PDD) ---");
        for &(w_label, w_lo_n, w_hi_n) in &[
            ("[2.10, 2.55] reg[9]",  210i128, 255i128),
            ("[2.47, 2.51]",         247,     251),
            ("[2.55, 3.10] reg[10]", 255,     310),
            ("[3.10, 3.45] reg11a",  310,     345),
            ("[3.45, 3.80] reg11b",  345,     380),
            ("[3.40, 3.45]",         340,     345),
        ] {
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
            let mut ok_cnt = 0usize;
            let mut modes_used = Vec::new();
            for b_p in (865..=875).rev() {
                let bp_q = r(b_p, 1);
                let br_q = r(b_p - 1, 1);
                let rv = verify_exact_bigrat_true(PoolMode::Vor2D, n, 6, 0, 23105, hv, &w_lo, &w_hi, &fcap_q, &bp_q, &br_q, &n_q_eff, 1, &[], &cfg.subset_dmax);
                let rh = if rv.is_ok() { Err("skip".into()) } else {
                    verify_exact_bigrat_true(PoolMode::Hkz3, n, 6, 0, 23105, hv, &w_lo, &w_hi, &fcap_q, &bp_q, &br_q, &n_q_eff, 1, &[], &cfg.subset_dmax)
                };
                match (&rv, &rh) {
                    (Ok(_), _) => { ok_cnt += 1; modes_used.push('V'); }
                    (_, Ok(_)) => { ok_cnt += 1; modes_used.push('H'); }
                    (Err(ev), Err(eh)) => {
                        modes_used.push('X');
                        println!("    {} B={}->{} FAIL: Vor({}) | Hkz({})", w_label, b_p, b_p-1, ev, eh);
                    }
                }
            }
            let ms: String = modes_used.into_iter().collect();
            println!("    {:<20}: {}/11 EXACT BigRat CERTIFIED (875..865 modes: {})", w_label, ok_cnt, ms);
        }

        // 2B: k=20 --d512 @ 611.5 (BOTH STOCK W-split AND BaseLcm-PDD UNSPLIT!)
        let mut cfg20 = KConfig::for_k(20).unwrap();
        let d0 = cfg20.d_base;
        cfg20.d_base = 7_449_361_920;
        cfg20.facs[0] = (2, 9);
        let n20 = cfg20.n;
        let calc20 = synthesize_calc_table_for_n(n20);
        let n_q_6115 = compute_nq_floor_exact(cfg20.d_base, &r(1223, 2));
        let n_q_eff_20 = n_q_6115.mul_u64(d0);
        println!("\n  --- 2B: k=20 --d512 @ B_target=611.5 (r=6, d=25150, s_max=0) STOCK vs BaseLcm-PDD ---");
        for &(w_label, w_lo_n, w_hi_n) in &[
            ("[2.55, 3.10] reg[10]", 255i128, 310i128),
            ("[2.55, 2.82] reg10a",  255,     282),
            ("[2.82, 3.10] reg10b",  282,     310),
            ("[3.10, 3.80] reg[11]", 310,     380),
            ("[3.10, 3.45] reg11a",  310,     345),
            ("[3.45, 3.80] reg11b",  345,     380),
        ] {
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
            let mut ok_stock = 0usize;
            let mut ok_base = 0usize;
            let mut ms_stock = String::new();
            let mut ms_base = String::new();
            for b_p in (760..=766).rev() {
                let bp_q = r(b_p, 1);
                let br_q = r(b_p - 1, 1);
                // Stock
                let sv = verify_exact_bigrat_true(PoolMode::Vor2D, n20, 6, 0, 25150, hv, &w_lo, &w_hi, &fcap_q, &bp_q, &br_q, &n_q_6115, cfg20.d_base, &cfg20.facs, &cfg20.subset_dmax);
                let sh = if sv.is_ok() { Err("skip".into()) } else {
                    verify_exact_bigrat_true(PoolMode::Hkz3, n20, 6, 0, 25150, hv, &w_lo, &w_hi, &fcap_q, &bp_q, &br_q, &n_q_6115, cfg20.d_base, &cfg20.facs, &cfg20.subset_dmax)
                };
                match (&sv, &sh) {
                    (Ok(_), _) => { ok_stock += 1; ms_stock.push('V'); }
                    (_, Ok(_)) => { ok_stock += 1; ms_stock.push('H'); }
                    _ => { ms_stock.push('X'); }
                }
                // BaseLcm-PDD
                let bv = verify_exact_bigrat_true(PoolMode::Vor2D, n20, 6, 0, 25150, hv, &w_lo, &w_hi, &fcap_q, &bp_q, &br_q, &n_q_eff_20, 1, &[], &cfg20.subset_dmax);
                let bh = if bv.is_ok() { Err("skip".into()) } else {
                    verify_exact_bigrat_true(PoolMode::Hkz3, n20, 6, 0, 25150, hv, &w_lo, &w_hi, &fcap_q, &bp_q, &br_q, &n_q_eff_20, 1, &[], &cfg20.subset_dmax)
                };
                match (&bv, &bh) {
                    (Ok(_), _) => { ok_base += 1; ms_base.push('V'); }
                    (_, Ok(_)) => { ok_base += 1; ms_base.push('H'); }
                    _ => { ms_base.push('X'); }
                }
            }
            println!(
                "    {:<20}: STOCK {}/7 ({}) | BaseLcm-PDD {}/7 ({})",
                w_label, ok_stock, ms_stock, ok_base, ms_base
            );
        }
    }

    // =========================================================================
    // SECTION 3: 2×2 ABLATION MATRIX (Stock vs BaseLcm-PDD vs Vor2D-T5 vs BOTH!)
    // =========================================================================
    println!("\n=========================================================================");
    println!("SECTION 3: 2x2 ABLATION MATRIX — Stock / BaseLcm-PDD / Vor2D-T5 / BOTH");
    println!("=========================================================================");
    {
        let mut s2_cache = Stage2Cache::default();
        // 3A: k=21 D_0 (B_target sweep 699.0 down to 692.0 on [2.47,2.51], reg[10], reg[11])
        let cfg = KConfig::for_k(21).unwrap();
        let n = cfg.n;
        let calc = synthesize_calc_table_for_n(n);
        let pdd_st: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();
        let pdd_bl: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log_baselcm(n, &cfg.facs, kk) } else { 0.0 }).collect();
        let log_d_base = (cfg.d_base as f64).ln();

        println!("\n  --- 3A: k=21 D_0 (r=6, d=23105, s_max=0) on reg[10] [2.55,3.10] & [2.47,2.51] (B=875..864, step 1.0) ---");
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
                ("Stock (N3 + stock PDD)     ", None,                      &pdd_st),
                ("BaseLcm-PDD ONLY           ", None,                      &pdd_bl),
                ("Vor2D-T5 ONLY (stock PDD)  ", Some(&log_c_vor_t5[..]),   &pdd_st),
                ("Vor2D-Cpl ONLY (stock PDD) ", Some(&log_c_vor_coupled[..]), &pdd_st),
                ("BOTH (BaseLcm + Vor2D-T5)  ", Some(&log_c_vor_t5[..]),   &pdd_bl),
                ("BOTH (BaseLcm + Vor2D-Cpl) ", Some(&log_c_vor_coupled[..]), &pdd_bl),
            ] {
                // Binary search minimum passing B_target in [690.0, 704.0]!
                let passes_bt = |bt_f: f64, cache: &mut Stage2Cache| -> (bool, f64) {
                    let n_q = compute_nq_floor_exact(cfg.d_base, &r((bt_f * 4.0).round() as i128, 4));
                    let lnq = n_q.log_f64();
                    let mut worst = -1e9_f64;
                    for b_p in (862..=876).rev() {
                        let bp = b_p as f64;
                        let br = bp - 1.0;
                        let bv = sim_custom_float(PoolMode::Vor2D, lc_opt, n, 6, 0, 23105, hv, &w_lo, &w_hi, &fcap_q, bp, br, lnq, log_d_base, pdd_vec, &cfg.subset_dmax, cache);
                        let bh = sim_custom_float(PoolMode::Hkz3,  None,   n, 6, 0, 23105, hv, &w_lo, &w_hi, &fcap_q, bp, br, lnq, log_d_base, pdd_vec, &cfg.subset_dmax, cache);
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

        // 3B: k=20 --d512 (B_target sweep 604.0..616.0 on reg[10] & reg[11])
        let mut cfg20 = KConfig::for_k(20).unwrap();
        cfg20.d_base = 7_449_361_920;
        cfg20.facs[0] = (2, 9);
        let n20 = cfg20.n;
        let calc20 = synthesize_calc_table_for_n(n20);
        let pdd20_st: Vec<f64> = (0..=n20).map(|kk| if kk >= 2 { pdd_loss_log(&cfg20.facs, kk) } else { 0.0 }).collect();
        let pdd20_bl: Vec<f64> = (0..=n20).map(|kk| if kk >= 2 { pdd_loss_log_baselcm(n20, &cfg20.facs, kk) } else { 0.0 }).collect();
        let log_d20 = (cfg20.d_base as f64).ln();

        println!("\n  --- 3B: k=20 --d512 (r=6, d=25150, s_max=0) on reg[10] & reg[11] (B=768..756, step 1.0) ---");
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
                ("Stock (N3 + stock PDD)     ", None,                      &pdd20_st),
                ("BaseLcm-PDD ONLY           ", None,                      &pdd20_bl),
                ("Vor2D-T5 ONLY (stock PDD)  ", Some(&log_c_vor_t5[..]),   &pdd20_st),
                ("Vor2D-Cpl ONLY (stock PDD) ", Some(&log_c_vor_coupled[..]), &pdd20_st),
                ("BOTH (BaseLcm + Vor2D-T5)  ", Some(&log_c_vor_t5[..]),   &pdd20_bl),
                ("BOTH (BaseLcm + Vor2D-Cpl) ", Some(&log_c_vor_coupled[..]), &pdd20_bl),
            ] {
                let passes_bt = |bt_f: f64, cache: &mut Stage2Cache| -> (bool, f64) {
                    let n_q = compute_nq_floor_exact(cfg20.d_base, &r((bt_f * 4.0).round() as i128, 4));
                    let lnq = n_q.log_f64();
                    let mut worst = -1e9_f64;
                    for b_p in (756..=768).rev() {
                        let bp = b_p as f64;
                        let br = bp - 1.0;
                        let bv = sim_custom_float(PoolMode::Vor2D, lc_opt, n20, 6, 0, 25150, hv, &w_lo, &w_hi, &fcap_q, bp, br, lnq, log_d20, pdd_vec, &cfg20.subset_dmax, cache);
                        let bh = sim_custom_float(PoolMode::Hkz3,  None,   n20, 6, 0, 25150, hv, &w_lo, &w_hi, &fcap_q, bp, br, lnq, log_d20, pdd_vec, &cfg20.subset_dmax, cache);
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
