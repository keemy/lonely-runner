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
use crate::caps::{build_n2_caps, max_odd_le, pareto_dedup_cells, CapPreset, KConfig};
use crate::hw_rpp::{
    build_stage_row_mode, compute_best_hw_all_ranks, eta_for_mode, eval_pooling_log_plast_mode,
    stage0_fj_q, synthesize_calc_table_for_n, synthesize_rpp_level_tang_bounded, HKZ3_CERT_DEN16,
    HKZ3_CERT_NUM16, HKZ3_SCALE, VOR2D_CERT16_N3,
};
use crate::qmath::{
    check_t3w_fj_closed, q_prod_cap_w_quartic_f, q_quartic_of_w_up_f64,
    t3w_boost_branch_a_sharp_f, t3w_boost_branch_b_range_f, t3w_boost_sharp_f,
};
use crate::stage2::{
    fast_s2_check_jk_float_n3, pdd_loss_log, smallest_valid_gp, synthesize_stage2_witness_n3,
    Stage2Cache,
};
use crate::types::PoolMode;
use std::collections::{BTreeSet, HashMap};
use std::path::Path;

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

/// Exact `log_min_mout_f` (bug-free for mu = 0 and mu < 0 too!).
fn eval_min_mout_general(n: usize, mu: f64) -> (f64, f64) {
    let nf = n as f64;
    if mu >= 0.0 {
        let t_in = if mu == 0.0 || mu * 3.75 <= 8.0 {
            1.0
        } else {
            let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
            for _ in 0..60 {
                let mid = 0.5 * (lo + hi);
                let m8 = mid.powi(8);
                let op = 1.0 + mid;
                if mu * m8 * (8.0 + 7.0 * mid) / (op * op) <= 8.0 {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            0.5 * (lo + hi)
        };
        let lmi = 8.0 * t_in.ln() - mu * t_in.powi(8) / (1.0 + t_in);
        let nm8 = (n - 8) as f64;
        let t_out = if nm8 + mu * 7.5 <= 8.0 {
            1.0
        } else {
            let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
            for _ in 0..60 {
                let mid = 0.5 * (lo + hi);
                let m8 = mid.powi(8);
                if nm8 * mid + mu * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            0.5 * (lo + hi)
        };
        let lmo = 8.0 * t_out.ln() - nf * (1.0 + t_out).ln() - mu * t_out.powi(8) / (1.0 + t_out);
        (lmi, lmo)
    } else {
        // Negative mu: scan 1000 points
        let mut lmi = -1e300_f64;
        let mut lmo = -1e300_f64;
        for i in 1..=1000 {
            let t = (i as f64) / 1000.0;
            let w = t.powi(8) / (1.0 + t);
            let v1 = 8.0 * t.ln() - mu * w;
            let v2 = v1 - nf * (1.0 + t).ln();
            if v1 > lmi { lmi = v1; }
            if v2 > lmo { lmo = v2; }
        }
        (lmi, lmo)
    }
}

/// Evaluate generalized single-coordinate max with q^gamma factor:
/// M_in(mu, gamma)  = max_{t in (0,1]} (t^8 * (1+t)^gamma * exp(-mu * t^8/(1+t)))
/// M_out(mu, gamma) = max_{t in (0,1]} (t^8 * (1+t)^{-(n - gamma)} * exp(-mu * t^8/(1+t)))
fn eval_min_mout_qgamma(n: usize, mu: f64, gamma: f64) -> (f64, f64) {
    let nf = n as f64;
    let mut lmi = -1e300_f64;
    let mut lmo = -1e300_f64;
    // Fine grid + endpoints
    for i in 1..=1500 {
        let t = (i as f64) / 1500.0;
        let w = t.powi(8) / (1.0 + t);
        let l1t = (1.0 + t).ln();
        let base = 8.0 * t.ln() - mu * w;
        let v1 = base + gamma * l1t;
        let v2 = base - (nf - gamma) * l1t;
        if v1 > lmi { lmi = v1; }
        if v2 > lmo { lmo = v2; }
    }
    (lmi, lmo)
}

/// Lever 3 (Q_cut Case 2): Compute the smallest `Q_cut` such that
/// `∏_{i in J_cb} q_i > Q_cut` ALREADY implies `0.5 * (log Π + n * ll_cur) < b_round`!
/// Here `J_cb` has size `j`, `J_r` has size `r`, `k_0` has `u_{k_0} = 1` (`q=2, w=0.5`).
/// Note: Case 2 is COMPLETELY independent of `C` and `rho_C` (works for ANY `k`, ANY `d`)!
/// Even stronger: if we know `k_0 notin C` and `J_cb disjoint C`, `J_cb` has size `j <= n - k`.
fn best_q_cut_for_case2(
    n: usize,
    r: usize,
    j: usize,
    w_lo: f64,
    w_hi: f64,
    ll_cur: f64,
    b_round: f64,
) -> (f64, f64, f64) {
    let nf = n as f64;
    let target_log = 2.0 * (b_round - 0.01) - nf * ll_cur;
    let lw_lo = w_lo.ln();
    let lw_hi = w_hi.ln();
    let ln2 = std::f64::consts::LN_2;

    // For a given (gamma > 0, mu >= 0):
    // log Π < -gamma * log(Q_cut) + max_{W, r_cb, k0_in_Jr, k0_in_Jcb} [...]
    // So Case 2 closes whenever log(Q_cut) > (worst_rhs - target_log) / gamma.
    let mut best_log_qcut = f64::INFINITY;
    let mut best_gamma = 0.0;
    let mut best_mu = 0.0;

    for &gamma in &[1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0, 12.0, 15.0] {
        for &mu in &[0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 5.0, 6.0, 8.0, 10.0] {
            let (lmi0, lmo0) = eval_min_mout_general(n, mu);
            let (lmig, lmog) = eval_min_mout_qgamma(n, mu, gamma);
            let end_log = (mu * (w_lo - 0.5) - nf * lw_lo).max(mu * (w_hi - 0.5) - nf * lw_hi);

            let mut worst = -1e300_f64;
            // Enumerate all 4 cases for k0 in/out of Jr and k0 in/out of Jcb, and r_cb = |Jr ∩ Jcb|
            let rcb_lo = (r + j).saturating_sub(n);
            let rcb_hi = r.min(j);
            for r_cb in rcb_lo..=rcb_hi {
                let n11 = r_cb;               // Jr ∩ Jcb
                let n10 = r - r_cb;           // Jr \ Jcb
                let n01 = j - r_cb;           // Jcb \ Jr
                let n00 = n - r - j + r_cb;   // outside both
                // k0 must belong to one of the 4 buckets with count >= 1:
                // k0 contributes: u_{k0}=1, q_{k0}=2 -> in Jr∩Jcb: +gamma*ln2; Jr\Jcb: 0; Jcb\Jr: -(n-gamma)*ln2; out: -n*ln2
                let cases = [
                    (n11, (n11.saturating_sub(1), n10, n01, n00), gamma * ln2),
                    (n10, (n11, n10.saturating_sub(1), n01, n00), 0.0),
                    (n01, (n11, n10, n01.saturating_sub(1), n00), -(nf - gamma) * ln2),
                    (n00, (n11, n10, n01, n00.saturating_sub(1)), -nf * ln2),
                ];
                for &(cnt, (c11, c10, c01, c00), k0_term) in &cases {
                    if cnt == 0 { continue; }
                    let val = end_log
                        + k0_term
                        + (c11 as f64) * lmig
                        + (c10 as f64) * lmi0
                        + (c01 as f64) * lmog
                        + (c00 as f64) * lmo0;
                    if val > worst {
                        worst = val;
                    }
                }
            }
            let log_qcut = (worst - target_log) / gamma;
            if log_qcut < best_log_qcut {
                best_log_qcut = log_qcut;
                best_gamma = gamma;
                best_mu = mu;
            }
        }
    }
    (best_log_qcut.exp(), best_gamma, best_mu)
}

/// Evaluate coupled Lagrange bound (with flags for per_rc and allow_neg_mue).
#[allow(clippy::too_many_arguments)]
fn eval_coupled_exact_f(
    n: usize,
    k: usize,
    r: usize,
    w_lo: f64,
    w_hi: f64,
    rho: f64,
    ll_cur: f64,
    per_rc: bool,
    allow_neg_mue: bool,
) -> f64 {
    let e = n - k;
    let nf = n as f64;
    let lw_lo = w_lo.ln();
    let lw_hi = w_hi.ln();
    let n_log2 = nf * std::f64::consts::LN_2;
    let rc_lo = r.saturating_sub(e);
    let rc_hi = r.min(k);

    let mu_c_opt = (k as f64) / (rho * 0.5 * (w_lo + w_hi)).max(1e-36);
    let mut c_grid = vec![0.0];
    for i in -20..=20 {
        c_grid.push(mu_c_opt * 1.15_f64.powi(i));
    }
    let mut e_grid = vec![0.0, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0, 12.0, 16.0, 24.0];
    if allow_neg_mue {
        for &m in &[-4.0, -3.0, -2.0, -1.5, -1.0, -0.75, -0.5, -0.25] {
            e_grid.push(m);
        }
    }
    for &x in &e_grid {
        if x >= 0.0 { c_grid.push(x); }
    }
    let c_vals: Vec<(f64, f64, f64)> = c_grid.into_iter().map(|m| { let (a, b) = eval_min_mout_general(n, m); (m, a, b) }).collect();
    let e_vals: Vec<(f64, f64, f64)> = e_grid.into_iter().map(|m| { let (a, b) = eval_min_mout_general(n, m); (m, a, b) }).collect();

    let eval_rc = |r_c: usize, mu_c: f64, lmi_c: f64, lmo_c: f64, mu_e: f64, lmi_e: f64, lmo_e: f64| -> f64 {
        let r_e = r - r_c;
        let alpha_w = (mu_c - mu_e) * rho + mu_e;
        let beta_c = 0.5 * mu_e;
        let end_log = (alpha_w * w_lo - beta_c - nf * lw_lo)
            .max(alpha_w * w_hi - beta_c - nf * lw_hi);
        let pc = end_log + (r_c as f64) * lmi_c + ((k - r_c) as f64) * lmo_c;
        let bi = if r_e >= 1 {
            pc + ((r_e - 1) as f64) * lmi_e + ((e - r_e) as f64) * lmo_e
        } else { -1e300 };
        let bo = if r_e + 1 <= e {
            -n_log2 + pc + (r_e as f64) * lmi_e + ((e - 1 - r_e) as f64) * lmo_e
        } else { -1e300 };
        bi.max(bo)
    };

    if per_rc {
        let mut worst_over_rc = -1e300_f64;
        for r_c in rc_lo..=rc_hi {
            let mut best_for_rc = f64::INFINITY;
            for &(mu_e, lmi_e, lmo_e) in &e_vals {
                for &(mu_c, lmi_c, lmo_c) in &c_vals {
                    if mu_c < mu_e { continue; }
                    let v = eval_rc(r_c, mu_c, lmi_c, lmo_c, mu_e, lmi_e, lmo_e);
                    if v < best_for_rc { best_for_rc = v; }
                }
            }
            if best_for_rc > worst_over_rc { worst_over_rc = best_for_rc; }
        }
        0.5 * (worst_over_rc + nf * ll_cur)
    } else {
        let mut best = f64::INFINITY;
        for &(mu_e, lmi_e, lmo_e) in &e_vals {
            for &(mu_c, lmi_c, lmo_c) in &c_vals {
                if mu_c < mu_e { continue; }
                let mut worst_rc = -1e300_f64;
                for r_c in rc_lo..=rc_hi {
                    let v = eval_rc(r_c, mu_c, lmi_c, lmo_c, mu_e, lmi_e, lmo_e);
                    if v > worst_rc { worst_rc = v; }
                }
                if worst_rc < best { best = worst_rc; }
            }
        }
        0.5 * (best + nf * ll_cur)
    }
}

/// Simulator supporting custom levers!
#[derive(Clone, Copy, Debug)]
struct LeverConfig {
    mode: PoolMode,
    /// Prefix-aware `prod(t_0..t_{j-1})` bound using already-proved `F_{l < j}`!
    use_prefix_prod: bool,
    /// Coupled `Q_cut` Case1/Case2 split on `prod_{J_cb} q_i`!
    use_qcut_split: bool,
    /// Hybrid `Vor2D` cap on `eta_sq`: `max_vor_pairs` (None = full Vor2D, Some(p) = cap pairs at p, with corresponding pooling)
    hybrid_kvor: Option<usize>,
    /// Per-`r_c` Coupled Lagrange
    use_per_rc: bool,
    /// Coupled PddLadder (buckets using Coupled Lagrange instead of uncoupled!)
    use_coupled_ladder: bool,
    /// Extra PDD bonus in nats (0.0 = stock)
    pdd_bonus_nats: f64,
    /// Override d_cell (None = use cell's d)
    d_override: Option<u64>,
    /// Override stage-2 th2 multiplier (1.0 = stock)
    th2_mult: f64,
}

impl Default for LeverConfig {
    fn default() -> Self {
        Self {
            mode: PoolMode::Vor2D,
            use_prefix_prod: false,
            use_qcut_split: false,
            hybrid_kvor: None,
            use_per_rc: false,
            use_coupled_ladder: false,
            pdd_bonus_nats: 0.0,
            d_override: None,
            th2_mult: 1.0,
        }
    }
}

/// Hybrid pooling `lp`: Vor2D on `0..k_vor`, Hkz3 on `k_vor..m` (no pair crosses `k_vor`).
fn eval_hybrid_lp(fs: &[f64], k_vor: usize) -> f64 {
    let m = fs.len();
    let mut log_p = vec![0.0_f64; m + 1];
    for b in 1..=m {
        let mut best = -1e300_f64;
        for a in 0..b {
            let l = b - a;
            let diff = if a == 0 { fs[b - 1] } else { fs[b - 1] - fs[a - 1] };
            if diff <= 1e-30 { continue; }
            let use_vor_blk = b <= k_vor;
            let log_c = if use_vor_blk {
                (VOR2D_CERT16_N3[l] as f64).ln()
            } else {
                (HKZ3_CERT_NUM16[l - 1] as f64).ln() - (HKZ3_CERT_DEN16[l - 1] as f64).ln()
            };
            let cand = log_p[a] + (l as f64) * diff.ln() - log_c;
            if cand > best { best = cand; }
        }
        log_p[b] = best;
    }
    log_p[m]
}

/// Compute `prod(t_0..t_{j-1})` upper bound (log) given `fv = F_j` and proved prefix `f_cur[0..j-1]`.
fn log_prod_t_bound(
    j: usize,
    fv: f64,
    f_cur: &[f64],
    mode: PoolMode,
    hybrid_kvor: Option<usize>,
    use_prefix_prod: bool,
) -> f64 {
    let eta_log = |len: usize| -> f64 {
        match (mode, hybrid_kvor) {
            (PoolMode::Hkz3, None) => 0.0,
            (_, Some(kv)) => {
                // Only `0..kv` can use 2D-Voronoi pairs!
                let pairs = len.min(kv) / 2;
                (pairs as f64) * (27.0_f64 / 16.0).ln()
            }
            (PoolMode::Vor2D, None) => ((len / 2) as f64) * (27.0_f64 / 16.0).ln(),
        }
    };
    let mut best = eta_log(j) + (j as f64) * (fv / (j as f64)).ln();
    if !use_prefix_prod {
        return best;
    }
    // Check splitting at every `l in 1..j` where `f_cur[l-1] / l > fv / j`:
    // For Hkz3: EXACT split `S_1 >= F_l`, `S_2 <= F_j - F_l` -> `(F_l/l)^l * ((F_j - F_l)/(j-l))^(j-l)`.
    // For Vor2D: take max of non-crossing (`l`, `F_l`) and crossing (`l-1`, `F_{l-1}`):
    let is_pure_hkz = mode == PoolMode::Hkz3 && hybrid_kvor.is_none();
    for l in 1..j {
        let fl = f_cur[l - 1];
        if fl >= fv {
            // Non-crossing impossible; crossing uses l-1
            if is_pure_hkz {
                return -1e30; // impossible!
            }
        }
        if is_pure_hkz {
            if fl / (l as f64) > fv / (j as f64) && fl < fv {
                let rem = fv - fl;
                let cand = (l as f64) * (fl / (l as f64)).ln()
                    + ((j - l) as f64) * (rem / ((j - l) as f64)).ln();
                if cand < best { best = cand; }
            }
        } else {
            // Vor2D sound two-case split at cut `l`:
            // Case 1 (no pair crosses `l`): S1 >= F_l (len l), S2 <= F_j - F_l (len j-l)
            let c1 = if fl >= fv {
                -1e30
            } else if fl / (l as f64) > fv / (j as f64) {
                eta_log(l) + (l as f64) * (fl / (l as f64)).ln()
                    + eta_log(j - l) + ((j - l) as f64) * ((fv - fl) / ((j - l) as f64)).ln()
            } else {
                eta_log(l) + eta_log(j - l) + (j as f64) * (fv / (j as f64)).ln()
            };
            // Case 2 (pair `(l-1, l)` crosses `l`): S1 >= F_{l-1} (len l-1), S2 <= F_j - F_{l-1} (len j-l+1)
            let c2 = if l == 1 {
                eta_log(j) + (j as f64) * (fv / (j as f64)).ln()
            } else {
                let flm1 = f_cur[l - 2];
                let len1 = l - 1;
                let len2 = j - len1;
                if flm1 >= fv {
                    -1e30
                } else if flm1 / (len1 as f64) > fv / (j as f64) {
                    eta_log(len1) + (len1 as f64) * (flm1 / (len1 as f64)).ln()
                        + eta_log(len2) + (len2 as f64) * ((fv - flm1) / (len2 as f64)).ln()
                } else {
                    eta_log(len1) + eta_log(len2) + (j as f64) * (fv / (j as f64)).ln()
                }
            };
            let cand = c1.max(c2);
            if cand < best { best = cand; }
        }
    }
    best
}

#[allow(clippy::too_many_arguments)]
fn sim_lever(
    cfg_l: LeverConfig,
    n: usize,
    r: usize,
    s_max: usize,
    d_cell_in: u64,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fcap_q: &[BigRat],
    b_prior_f: f64,
    b_round_f: f64,
    log_nq_f: f64,
    log_d_base: f64,
    pdd_losses: &[f64],
    subset_dmax: &[u64],
    s2_cache: &mut Stage2Cache,
) -> f64 {
    let d_cell = cfg_l.d_override.unwrap_or(d_cell_in);
    let m = n - 1 - r;
    let use_vor = cfg_l.mode == PoolMode::Vor2D;
    let log_d = (d_cell as f64).ln();
    let log_h = h_val.log_abs_f64();
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let fcap_f: Vec<f64> = fcap_q.iter().map(|v| v.to_f64()).collect();
    let mut f_cur: Vec<f64> = (1..=m).map(|j| fcap_f[j - 1].min(stage0_fj_q(n, j).to_f64())).collect();
    let eval_lp = |fs: &[f64]| -> f64 {
        if let Some(kv) = cfg_l.hybrid_kvor {
            eval_hybrid_lp(fs, kv)
        } else {
            eval_pooling_log_plast_mode(fs, use_vor, true)
        }
    };
    let mut lp = eval_lp(&f_cur);
    let mut b_cur = 0.5 * (n as f64) * (log_d - log_h - lp);
    let mut ll_cur = log_d - lp;
    let mut b_pdd = b_cur.min(b_prior_f);

    for _iter in 0..25 {
        // Precompute Q_cut(j) for this ll_cur if enabled
        let qcuts: Vec<f64> = if cfg_l.use_qcut_split {
            (0..=m)
                .map(|j| {
                    if j == 0 {
                        1.0
                    } else {
                        let q_stock = q_prod_cap_w_quartic_f(256, w_hi_f, j);
                        let (qc, _, _) = best_q_cut_for_case2(n, r, j, w_lo_f, w_hi_f, ll_cur, b_round_f);
                        qc.min(q_stock)
                    }
                })
                .collect()
        } else {
            (0..=m).map(|j| q_prod_cap_w_quartic_f(256, w_hi_f, j)).collect()
        };

        let mut f_nxt = f_cur.clone();
        let mut moved = false;
        for j_idx in 0..m {
            let j = j_idx + 1;
            if f_cur[j_idx] >= fcap_f[j_idx] - 1e-12 { continue; }
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let log_qpc = qcuts[j].ln();

            let check_jk = |kk: usize, fv: f64, cache: &mut Stage2Cache| -> bool {
                let gap_k = 1.0 / ((kk + 1) as f64) - 1.0 / ((n + 1) as f64);
                if 0.5 * fv <= gap_k * gap_k + 1e-15 { return true; }
                if t3w_boost_sharp_f(n as i32, kk as i32, true, w_hi_f, w_hi_f, fv * 0.999, &[0.2, 0.5, 1.0, 2.0], &[0.05, 0.2, 1.0, 2.0]) {
                    return true;
                }
                let log_prod_t = log_prod_t_bound(j, fv, &f_cur, cfg_l.mode, cfg_l.hybrid_kvor, cfg_l.use_prefix_prod);
                let log_th2 = log_qpc + log_prod_t + cfg_l.th2_mult.ln();
                let e = n - kk;

                let try_d = |d_cap: u128, b_lo_eff: f64, cache: &mut Stage2Cache| -> bool {
                    if d_cap == 0 { return true; }
                    let log_rho = 2.0 * (d_cap as f64).ln() + log_th2;
                    if log_rho >= 0.0 { return false; }
                    let rho = log_rho.exp();
                    let x_max = rho * w_hi_f;
                    if (1.0 - rho) * w_lo_f > 0.5 * (e as f64) + 1e-9 { return true; }
                    if q_quartic_of_w_up_f64(256, x_max.min(0.5)) * (0.25 * fv) <= gap_k * gap_k - 1e-12 { return true; }
                    if t3w_boost_sharp_f(n as i32, kk as i32, true, w_hi_f, x_max * 0.995, fv * 0.999, &[0.2, 0.5, 1.0, 2.0], &[0.05, 0.2, 1.0, 2.0]) {
                        return true;
                    }
                    // Branch A
                    let a_ok = x_max < 0.5
                        || t3w_boost_branch_a_sharp_f(n as i32, kk as i32, true, w_hi_f, x_max * 0.995, fv * 0.999, &[0.2, 0.5, 1.0, 2.0]);
                    if !a_ok { return false; }
                    // Branch B: boost OR coupled Lagrange
                    if t3w_boost_branch_b_range_f(n as i32, kk as i32, true, w_hi_f, 0.0, x_max * 0.995, fv * 0.999, &[0.05, 0.2, 1.0, 2.0]) {
                        return true;
                    }
                    let b_cpl = eval_coupled_exact_f(n, kk, r, w_lo_f, w_hi_f, rho, ll_cur, cfg_l.use_per_rc, false);
                    if b_cpl < b_lo_eff - 0.005 {
                        return true;
                    }
                    false
                };

                if e < subset_dmax.len() && try_d(subset_dmax[e] as u128, b_round_f, cache) {
                    return true;
                }
                let log_neff = log_nq_f + log_d_base - (pdd_losses[kk] - cfg_l.pdd_bonus_nats).max(0.0);
                let g_p: u128 = if b_pdd <= log_neff {
                    2
                } else {
                    let ea = (b_pdd + 0.03 - log_neff) / ((kk - 1) as f64);
                    if ea > 80.0 { u128::MAX } else { ((ea.exp().floor() as u128) + 1).max(2) }
                };
                if g_p >= 2 && g_p < u128::MAX && try_d(g_p - 1, b_round_f, cache) {
                    return true;
                }
                // Coupled PddLadder!
                if cfg_l.use_coupled_ladder && g_p >= 3 && g_p < u128::MAX / 2 {
                    let g_top = if e < subset_dmax.len() { g_p.min(subset_dmax[e] as u128 + 1) } else { g_p };
                    if 2.0 * ((g_top - 1) as f64).ln() + log_th2 < -0.001 {
                        let mut cur = 1u128;
                        for _ in 0..14 {
                            let b_lo_c = if cur == 1 {
                                b_round_f
                            } else {
                                ((kk - 1) as f64) * (cur as f64).ln() + log_neff - 0.05
                            };
                            if try_d(g_top - 1, b_lo_c, cache) {
                                return true;
                            }
                            if !try_d(cur, b_lo_c, cache) {
                                break;
                            }
                            let (mut lo_l, mut hi_l) = ((cur as f64).ln(), ((g_top - 1) as f64).ln());
                            let mut best_d = cur;
                            for _ in 0..12 {
                                let mid_l = 0.5 * (lo_l + hi_l);
                                let mid_d = (mid_l.exp() as u128).clamp(cur, g_top - 1);
                                if try_d(mid_d, b_lo_c, cache) {
                                    best_d = mid_d;
                                    lo_l = mid_l;
                                } else {
                                    hi_l = mid_l;
                                }
                            }
                            cur = best_d + 1;
                            if cur >= g_top { return true; }
                        }
                    }
                }
                false
            };

            let mut ok_f = |fv: f64| -> bool {
                for kk in (2..=k_max).rev() {
                    if !check_jk(kk, fv, s2_cache) { return false; }
                }
                true
            };
            if ok_f(fcap_f[j_idx]) {
                f_nxt[j_idx] = fcap_f[j_idx];
                moved = true;
            } else {
                let (mut lo, mut hi) = (f_cur[j_idx], fcap_f[j_idx]);
                for _ in 0..14 {
                    let mid = 0.5 * (lo + hi);
                    if ok_f(mid) { lo = mid; } else { hi = mid; }
                }
                if lo > f_cur[j_idx] * 1.0005 {
                    f_nxt[j_idx] = lo;
                    moved = true;
                }
            }
        }
        if !moved { break; }
        let prev_b = b_cur;
        f_cur = f_nxt;
        lp = eval_lp(&f_cur);
        b_cur = 0.5 * (n as f64) * (log_d - log_h - lp);
        ll_cur = ll_cur.min(log_d - lp);
        b_pdd = b_pdd.min(b_cur);
        if b_cur <= b_round_f - 0.1 { break; }
        if prev_b - b_cur < 0.002 { break; }
    }
    b_cur
}

fn test_high_w_tail_cut_exact(
    label: &str,
    k_val: usize,
    d512: bool,
    b_target: BigRat,
    b_prior: BigRat,
    b_round: BigRat,
    w_lo: BigRat,
    w_hi: BigRat,
    r_rank: usize,
    d_cell: u64,
    s_max: usize,
) {
    println!("\n=== LEVER 1 (ZERO LEAN CHANGE): HIGH-W WTailLayerN3 CASCADE — {} ===", label);
    let mut cfg = KConfig::for_k(k_val).unwrap();
    if d512 {
        cfg.d_base = 7_449_361_920;
        cfg.facs[0] = (2, 9);
    }
    let n = cfg.n;
    let calc = synthesize_calc_table_for_n(n);
    let n_q = compute_nq_floor_exact(cfg.d_base, &b_target);
    let pdd_losses: Vec<f64> = (0..=n).map(|kk| if kk >= 2 { pdd_loss_log(&cfg.facs, kk) } else { 0.0 }).collect();
    let b_scen = b_round.sub(&BigRat::from_i128(1, 10));
    let four = BigRat::from_int(4);
    let m = n - 1 - r_rank;

    let run_with_ctx = |tail_le: Option<(usize, &BigRat)>, ge_list: &[(usize, BigRat)], mode: PoolMode| -> (f64, bool) {
        let hw = compute_best_hw_all_ranks(n, &[r_rank], &w_lo, &w_hi, &calc, tail_le);
        let h_val = &hw[0].h_val;
        let (s_head, w_head) = ge_list.first().map(|(a, b)| (*a, b.clone())).unwrap_or((0, BigRat::zero()));
        let fcap_q: Vec<BigRat> = (1..=m)
            .map(|j| {
                let s_cap = (j - 1).min(s_max);
                let r_den = if j <= 3 { 100_000 } else { 10_000 };
                let (rr, _) = synthesize_rpp_level_tang_bounded(n, j, s_cap, s_head, &w_lo, &w_hi, &w_head, r_den);
                four.mul(&rr.sq())
            })
            .collect();
        let x_q = BigRat::from_int((4 * n * n) as i128).mul(&BigRat::from_int(d_cell as i128)).div(h_val);
        let f0_q: Vec<BigRat> = (1..=m).map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j))).collect();
        let mut curr = build_stage_row_mode(mode, n, r_rank, d_cell, &x_q, &f0_q, Some(&b_scen), true).unwrap();
        if &curr.b_stage <= &b_scen {
            return (curr.b_stage.to_f64(), true);
        }
        let mut s2_cache = Stage2Cache::default();
        for _ in 0..16 {
            let p_prev = curr.row.ps_nat[m - 1].clone();
            let b0 = b_prior.clone().min(curr.b_stage.clone());
            let mut next_fs = curr.row.fs.clone();
            let mut progressed = false;
            for j_idx in 0..m {
                let j = j_idx + 1;
                let f_prev = &curr.row.fs[j_idx];
                let f_cap = &fcap_q[j_idx];
                if f_prev >= f_cap { continue; }
                let k_max = if s_max < j { n - j - 1 } else { n - j };
                let mut try_exact = |cand_q: &BigRat, cache: &mut Stage2Cache| -> bool {
                    for k_sz in (2..=k_max).rev() {
                        if check_t3w_fj_closed(n as i32, k_sz as i32, cand_q) { continue; }
                        if synthesize_stage2_witness_n3(
                            mode, n, k_sz, r_rank, m, j, d_cell, &p_prev, &w_lo, &w_hi, cand_q,
                            &b0, &b_round, &n_q, &cfg.facs, tail_le, ge_list, &cfg.subset_dmax,
                            true, true, cache,
                        ).is_none() {
                            return false;
                        }
                    }
                    true
                };
                if try_exact(f_cap, &mut s2_cache) {
                    next_fs[j_idx] = f_cap.clone();
                    progressed = true;
                } else {
                    // Binary search exact!
                    let mut lo_f = f_prev.to_f64();
                    let mut hi_f = f_cap.to_f64();
                    let mut best_q = None;
                    for _ in 0..8 {
                        let mid_f = 0.5 * (lo_f + hi_f);
                        let mq = BigRat::from_f64_floor(mid_f, 1_000_000).min(f_cap.clone());
                        if &mq > f_prev && try_exact(&mq, &mut s2_cache) {
                            lo_f = mid_f;
                            best_q = Some(mq);
                        } else {
                            hi_f = mid_f;
                        }
                    }
                    if let Some(q) = best_q {
                        next_fs[j_idx] = q;
                        progressed = true;
                    }
                }
            }
            if !progressed { break; }
            let prev_b = curr.b_stage.to_f64();
            curr = build_stage_row_mode(mode, n, r_rank, d_cell, &x_q, &next_fs, Some(&b_scen), true).unwrap();
            if &curr.b_stage <= &b_scen {
                return (curr.b_stage.to_f64(), true);
            }
            if prev_b - curr.b_stage.to_f64() < 0.01 { break; }
        }
        (curr.b_stage.to_f64(), false)
    };

    // Test single-cut (tailLe + tailGe) and telescoping cascade on s_t in [8, 10, 12, 13, 14]
    let p10 = |num: i128, den: i128| BigRat::from_i128(num, den);
    for &s_t in &[8usize, 10, 12, 13, 14] {
        if s_t >= n { continue; }
        println!("  --- s_t = {} (tail size n - s_t = {}, tailGe closes k >= {}) ---", s_t, n - s_t, n - s_t);
        for &(wn, wd) in &[(1i128, 10000i128), (1, 1000), (1, 200), (1, 50), (1, 20), (1, 10)] {
            let wc = p10(wn, wd);
            let (b_le_v, ok_le_v) = run_with_ctx(Some((s_t, &wc)), &[], PoolMode::Vor2D);
            let (b_ge_v, ok_ge_v) = run_with_ctx(None, &[(s_t, wc.clone())], PoolMode::Vor2D);
            let hw_le = compute_best_hw_all_ranks(n, &[r_rank], &w_lo, &w_hi, &calc, Some((s_t, &wc)));
            println!(
                "    w_cut={:>7}: H_W(le)={:>9.1} | tailLe(Vor)={:>7.3} ({}) | tailGe(Vor)={:>7.3} ({})",
                format!("{}/{}", wn, wd),
                hw_le[0].h_val.to_f64(),
                b_le_v, if ok_le_v { "PASS" } else { "FAIL" },
                b_ge_v, if ok_ge_v { "PASS" } else { "FAIL" },
            );
        }
    }
}

fn main() {
    let r = |a: i128, b: i128| BigRat::from_i128(a, b);
    let four = BigRat::from_int(4);

    // =========================================================================
    // BENCHMARK A: ALL LEVERS ON k=21 D_0 B_target=699.0 AT PEAK WALL B=869->868.75 & B=871->870.75
    // =========================================================================
    let cfg21 = KConfig::for_k(21).unwrap();
    let n21 = cfg21.n;
    let calc21 = synthesize_calc_table_for_n(n21);
    let pdd21: Vec<f64> = (0..=n21).map(|kk| if kk >= 2 { pdd_loss_log(&cfg21.facs, kk) } else { 0.0 }).collect();
    let nq21 = compute_nq_floor_exact(cfg21.d_base, &r(699, 1));
    let log_nq21 = nq21.log_f64();
    let log_d21 = (cfg21.d_base as f64).ln();

    let mut s2_cache = Stage2Cache::default();

    for &(w_label, w_lo_n, w_hi_n, bp_f, br_f) in &[
        ("k=21 [2.47,2.51] B=871->870.75", 247i128, 251i128, 871.0_f64, 870.75_f64),
        ("k=21 [2.47,2.51] B=869->868.75 (PEAK)", 247, 251, 869.0, 868.75),
        ("k=21 [3.40,3.45] B=869->868.75 (PEAK)", 340, 345, 869.0, 868.75),
        ("k=21 [2.55,3.10] B=869->868.75 (reg[10])", 255, 310, 869.0, 868.75),
    ] {
        let w_lo = r(w_lo_n, 100);
        let w_hi = r(w_hi_n, 100);
        let hw = compute_best_hw_all_ranks(n21, &[6], &w_lo, &w_hi, &calc21, None);
        let h_val = &hw[0].h_val;
        let m = n21 - 1 - 6;
        let fcap_q: Vec<BigRat> = (1..=m)
            .map(|j| {
                let r_den = if j <= 3 { 100_000 } else { 10_000 };
                let (rr, _) = synthesize_rpp_level_tang_bounded(n21, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                four.mul(&rr.sq())
            })
            .collect();

        println!("\n================================================================================");
        println!("LEVER MATRIX: {} (r=6, a=20, d=23105, s_max=0, goal={:.2})", w_label, br_f - 0.1);
        println!("================================================================================");

        let levers: Vec<(&str, LeverConfig)> = vec![
            ("0. Baseline Vor2D (exact coupled)", LeverConfig::default()),
            ("0b. Baseline Hkz3 (exact coupled)", LeverConfig { mode: PoolMode::Hkz3, ..Default::default() }),
            ("L2a. +Per-r_c Coupled Lagrange (Vor2D)", LeverConfig { use_per_rc: true, ..Default::default() }),
            ("L2b. +Coupled PddLadder (Vor2D)", LeverConfig { use_coupled_ladder: true, ..Default::default() }),
            ("L2c. +Coupled PddLadder (Hkz3)", LeverConfig { mode: PoolMode::Hkz3, use_coupled_ladder: true, ..Default::default() }),
            ("L3.  +Q_cut Case1/2 split (Vor2D)", LeverConfig { use_qcut_split: true, ..Default::default() }),
            ("L3b. +Q_cut Case1/2 split (Hkz3)", LeverConfig { mode: PoolMode::Hkz3, use_qcut_split: true, ..Default::default() }),
            ("L4.  +Prefix-aware prod(t) (Vor2D)", LeverConfig { use_prefix_prod: true, ..Default::default() }),
            ("L4b. +Prefix-aware prod(t) (Hkz3)", LeverConfig { mode: PoolMode::Hkz3, use_prefix_prod: true, ..Default::default() }),
            ("L5a. Hybrid Vor2D k_vor=4 (<=2 pairs)", LeverConfig { hybrid_kvor: Some(4), ..Default::default() }),
            ("L5b. Hybrid Vor2D k_vor=6 (<=3 pairs)", LeverConfig { hybrid_kvor: Some(6), ..Default::default() }),
            ("L5c. Hybrid Vor2D k_vor=8 (<=4 pairs)", LeverConfig { hybrid_kvor: Some(8), ..Default::default() }),
            ("L5d. Hybrid Vor2D k_vor=10 (<=5 pairs)", LeverConfig { hybrid_kvor: Some(10), ..Default::default() }),
            ("L6a. Combo: Q_cut + Prefix (Vor2D)", LeverConfig { use_qcut_split: true, use_prefix_prod: true, ..Default::default() }),
            ("L6b. Combo: Q_cut + Prefix (Hkz3)", LeverConfig { mode: PoolMode::Hkz3, use_qcut_split: true, use_prefix_prod: true, ..Default::default() }),
            ("L6c. Combo: Hybrid(k_vor=8) + Q_cut + Prefix", LeverConfig { hybrid_kvor: Some(8), use_qcut_split: true, use_prefix_prod: true, ..Default::default() }),
            ("L6d. Combo: Hybrid(k_vor=6) + Q_cut + Prefix", LeverConfig { hybrid_kvor: Some(6), use_qcut_split: true, use_prefix_prod: true, ..Default::default() }),
            ("L7a. Cap drop d=23105 -> 21500 (Vor2D)", LeverConfig { d_override: Some(21500), ..Default::default() }),
            ("L7b. Cap drop d=23105 -> 19200 (Vor2D)", LeverConfig { d_override: Some(19200), ..Default::default() }),
            ("L8a. PDD bonus +1.5 nats (Vor2D)", LeverConfig { pdd_bonus_nats: 1.5, ..Default::default() }),
            ("L8b. PDD bonus +3.178 nats (zero loss! Vor2D)", LeverConfig { pdd_bonus_nats: 3.178, ..Default::default() }),
            ("L8c. PDD bonus +3.178 nats (zero loss! Hkz3)", LeverConfig { mode: PoolMode::Hkz3, pdd_bonus_nats: 3.178, ..Default::default() }),
        ];

        let b_base = sim_lever(
            levers[0].1, n21, 6, 0, 23105, h_val, &w_lo, &w_hi, &fcap_q,
            bp_f, br_f, log_nq21, log_d21, &pdd21, &cfg21.subset_dmax, &mut s2_cache,
        );
        for (name, lc) in &levers {
            let b = sim_lever(
                *lc, n21, 6, 0, 23105, h_val, &w_lo, &w_hi, &fcap_q,
                bp_f, br_f, log_nq21, log_d21, &pdd21, &cfg21.subset_dmax, &mut s2_cache,
            );
            let status = if b <= br_f - 0.1 { "PASS" } else { "FAIL" };
            println!(
                "  {:<46} | B={:>7.3} (delta={:>+7.3}, gap={:>+7.3}) {}",
                name, b, b - b_base, b - (br_f - 0.1), status
            );
        }
    }

    // =========================================================================
    // BENCHMARK B: ALL LEVERS ON k=20 --d512 B_target=611.5 AT PEAK WALL B=764->763 reg[11] & reg[10]
    // =========================================================================
    let mut cfg20 = KConfig::for_k(20).unwrap();
    cfg20.d_base = 7_449_361_920;
    cfg20.facs[0] = (2, 9);
    let n20 = cfg20.n;
    let calc20 = synthesize_calc_table_for_n(n20);
    let pdd20: Vec<f64> = (0..=n20).map(|kk| if kk >= 2 { pdd_loss_log(&cfg20.facs, kk) } else { 0.0 }).collect();
    let nq20 = compute_nq_floor_exact(cfg20.d_base, &r(1223, 2));
    let log_nq20 = nq20.log_f64();
    let log_d20 = (cfg20.d_base as f64).ln();

    for &(w_label, w_lo_n, w_hi_n, bp_f, br_f) in &[
        ("k=20 --d512 reg[10] [2.55,3.10] B=764->763", 255i128, 310i128, 764.0_f64, 763.0_f64),
        ("k=20 --d512 reg[11] [3.10,3.80] B=764->763 (PEAK)", 310, 380, 764.0, 763.0),
    ] {
        let w_lo = r(w_lo_n, 100);
        let w_hi = r(w_hi_n, 100);
        let hw = compute_best_hw_all_ranks(n20, &[6], &w_lo, &w_hi, &calc20, None);
        let h_val = &hw[0].h_val;
        let m = n20 - 1 - 6;
        let fcap_q: Vec<BigRat> = (1..=m)
            .map(|j| {
                let r_den = if j <= 3 { 100_000 } else { 10_000 };
                let (rr, _) = synthesize_rpp_level_tang_bounded(n20, j, 0, 0, &w_lo, &w_hi, &BigRat::zero(), r_den);
                four.mul(&rr.sq())
            })
            .collect();
        println!("\n================================================================================");
        println!("LEVER MATRIX: {} (r=6, a=19, d=25150, s_max=0, goal={:.2})", w_label, br_f - 0.1);
        println!("================================================================================");
        let levers: Vec<(&str, LeverConfig)> = vec![
            ("0. Baseline Vor2D (exact coupled)", LeverConfig::default()),
            ("0b. Baseline Hkz3 (exact coupled)", LeverConfig { mode: PoolMode::Hkz3, ..Default::default() }),
            ("L2b. +Coupled PddLadder (Vor2D)", LeverConfig { use_coupled_ladder: true, ..Default::default() }),
            ("L3.  +Q_cut Case1/2 split (Vor2D)", LeverConfig { use_qcut_split: true, ..Default::default() }),
            ("L3b. +Q_cut Case1/2 split (Hkz3)", LeverConfig { mode: PoolMode::Hkz3, use_qcut_split: true, ..Default::default() }),
            ("L4.  +Prefix-aware prod(t) (Vor2D)", LeverConfig { use_prefix_prod: true, ..Default::default() }),
            ("L4b. +Prefix-aware prod(t) (Hkz3)", LeverConfig { mode: PoolMode::Hkz3, use_prefix_prod: true, ..Default::default() }),
            ("L5b. Hybrid Vor2D k_vor=6 (<=3 pairs)", LeverConfig { hybrid_kvor: Some(6), ..Default::default() }),
            ("L5c. Hybrid Vor2D k_vor=8 (<=4 pairs)", LeverConfig { hybrid_kvor: Some(8), ..Default::default() }),
            ("L6a. Combo: Q_cut + Prefix (Vor2D)", LeverConfig { use_qcut_split: true, use_prefix_prod: true, ..Default::default() }),
            ("L6b. Combo: Q_cut + Prefix (Hkz3)", LeverConfig { mode: PoolMode::Hkz3, use_qcut_split: true, use_prefix_prod: true, ..Default::default() }),
            ("L6c. Combo: Hybrid(k_vor=8) + Q_cut + Prefix", LeverConfig { hybrid_kvor: Some(8), use_qcut_split: true, use_prefix_prod: true, ..Default::default() }),
            ("L7a. Cap drop d=25150 -> 22500 (Vor2D)", LeverConfig { d_override: Some(22500), ..Default::default() }),
            ("L8a. PDD bonus +3.466 nats (D_0 equiv! Vor2D)", LeverConfig { pdd_bonus_nats: 3.466, ..Default::default() }),
        ];
        let b_base = sim_lever(
            levers[0].1, n20, 6, 0, 25150, h_val, &w_lo, &w_hi, &fcap_q,
            bp_f, br_f, log_nq20, log_d20, &pdd20, &cfg20.subset_dmax, &mut s2_cache,
        );
        for (name, lc) in &levers {
            let b = sim_lever(
                *lc, n20, 6, 0, 25150, h_val, &w_lo, &w_hi, &fcap_q,
                bp_f, br_f, log_nq20, log_d20, &pdd20, &cfg20.subset_dmax, &mut s2_cache,
            );
            let status = if b <= br_f - 0.1 { "PASS" } else { "FAIL" };
            println!(
                "  {:<46} | B={:>7.3} (delta={:>+7.3}, gap={:>+7.3}) {}",
                name, b, b - b_base, b - (br_f - 0.1), status
            );
        }
    }

    // =========================================================================
    // BENCHMARK C: LEVER 1 (ZERO LEAN CHANGE!) HIGH-W WTailLayerN3 CASCADE
    // =========================================================================
    test_high_w_tail_cut_exact(
        "k=21 [2.47,2.51] B=869->868.75",
        21, false, r(699, 1), r(869, 1), r(3475, 4), r(247, 100), r(251, 100), 6, 23105, 0,
    );
    test_high_w_tail_cut_exact(
        "k=20 --d512 reg[11] [3.10,3.80] B=764->763",
        20, true, r(1223, 2), r(764, 1), r(763, 1), r(310, 100), r(380, 100), 6, 25150, 0,
    );
}
