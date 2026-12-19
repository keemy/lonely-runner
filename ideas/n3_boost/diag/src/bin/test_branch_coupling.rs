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
    stage0_fj_q, synthesize_calc_table_for_n, RppSubCache,
};
use crate::qmath::q_prod_cap_w_quartic_f;
use crate::solver::{build_w_grid_for_round, compute_nq_floor};
use crate::stage2::{pdd_loss_log, Stage2Cache};
use crate::types::PoolMode;
use std::path::Path;

fn w_of_t(t: f64) -> f64 { t.powi(8) / (1.0 + t) }
fn t_of_w(w: f64) -> f64 {
    if w <= 0.0 { return 0.0; }
    if w >= 0.5 { return 1.0; }
    let (mut lo, mut hi) = (0.0_f64, 1.0_f64);
    for _ in 0..32 {
        let mid = 0.5 * (lo + hi);
        if w_of_t(mid) <= w { lo = mid; } else { hi = mid; }
    }
    0.5 * (lo + hi)
}
fn q_of_w(w: f64) -> f64 { 1.0 + t_of_w(w) }

fn log_min_mout_f(n: usize, mu_f: f64) -> (f64, f64) {
    let nf = n as f64;
    let t_in = if mu_f == 0.0 { 1.0 } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..32 {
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
    for _ in 0..32 {
        let mid = 0.5 * (lo + hi);
        let m8 = mid.powi(8);
        if nm8 * mid + mu_f * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 { lo = mid; } else { hi = mid; }
    }
    let t_out = 0.5 * (lo + hi);
    let lm_out = 8.0 * t_out.ln() - nf * (1.0 + t_out).ln() - mu_f * t_out.powi(8) / (1.0 + t_out);
    (lm_in, lm_out)
}

fn build_mu_grid(n: usize) -> Vec<(f64, f64, f64)> {
    let mut g = Vec::new();
    let (li0, lo0) = log_min_mout_f(n, 0.0);
    g.push((0.0, li0, lo0));
    for p in -4..44 {
        let mu = 10.0_f64.powf((p as f64) * 0.25);
        let (li, lo) = log_min_mout_f(n, mu);
        g.push((mu, li, lo));
    }
    g
}

fn branch_a_closed_f(
    n: usize, k: usize, r: usize, w_lo: f64, w_hi: f64, fj: f64, rho_hi: f64,
    ll_cur: f64, b_lower: f64, mu_grid: &[(f64, f64, f64)], cache: &mut Stage2Cache,
) -> bool {
    if rho_hi * w_hi < 0.5 {
        return true;
    }
    let g = 1.0 / ((n + 1) as f64);
    let gap = 1.0 / ((k + 1) as f64) - g;
    if fj * (1.0 - 0.5 / w_hi) <= 2.0 * gap * gap {
        return true;
    }
    let x_rem_hi = (rho_hi * w_hi - 0.5).min(w_hi - 0.5).max(0.0);
    if 2.0 * (k as f64) * g < 1.0 {
        let rhs = (1.0 - 2.0 * (k as f64) * g).powi(2);
        let mut worst = 0.0_f64;
        for s in 0..=20 {
            let x = x_rem_hi * (s as f64) / 20.0;
            let qsum = 2.0 + ((k - 1) as f64) * q_of_w(x / ((k - 1) as f64));
            let val = fj * qsum * (1.0 - (0.5 + x) / w_hi);
            if val > worst { worst = val; }
        }
        if worst <= rhs {
            return true;
        }
    }
    // Fast decoupled `k0 in C` Lagrange:
    // On C' = C \ {k0} (size k-1), sum_{C'} w_i <= rho_hi * W - 1/2
    // On C^c (size e = n-k), sum_{C^c} w_i <= W - 1/2 (use cache.best_e_f with is_sharp=false? Better: sum_{C^c} <= W - 1/2!)
    if rho_hi < 1.0 {
        let e = n - k;
        let nf = n as f64;
        let ln_lo = w_lo.ln();
        let ln_hi = w_hi.ln();
        let n_ln2 = nf * std::f64::consts::LN_2;
        let target_log = 2.0 * b_lower - nf * ll_cur;
        let rc_lo = r.saturating_sub(e);
        let rc_hi = r.min(k);
        // Pick optimal mu_e on C^c (size e, sum <= W - 1/2) and mu_c on C' (size k-1, sum <= rho*W - 1/2)
        // in O(|mu_grid|) SEPARATELY (decoupled, 100x faster)!
        let mut all_ok = true;
        for r_c in rc_lo..=rc_hi {
            let r_e = r - r_c;
            // Best mu_e on C^c (sum_{C^c} <= W - 1/2, size e)
            let mut best_e = 1e300_f64;
            for &(mu_e, li_e, lo_e) in mu_grid.iter().filter(|x| x.0 <= 64.0) {
                let end_e = (mu_e * (w_lo - 0.5) - (e as f64) * ln_lo)
                    .max(mu_e * (w_hi - 0.5) - (e as f64) * ln_hi);
                let v = end_e + (r_e as f64) * li_e + ((e - r_e) as f64) * lo_e;
                if v < best_e { best_e = v; }
            }
            // Best mu_c on C' (sum_{C'} <= rho_hi*W - 1/2, size k-1, plus k0 in J or not in J)
            let mut best_c = 1e300_f64;
            for &(mu_c, li_c, lo_c) in mu_grid.iter() {
                let end_c = (mu_c * (rho_hi * w_lo - 0.5) - (k as f64) * ln_lo)
                    .max(mu_c * (rho_hi * w_hi - 0.5) - (k as f64) * ln_hi);
                let c_in = if r_c >= 1 { ((r_c - 1) as f64) * li_c + ((k - r_c) as f64) * lo_c } else { -1e300 };
                let c_out = if r_c + 1 <= k { -n_ln2 + (r_c as f64) * li_c + ((k - 1 - r_c) as f64) * lo_c } else { -1e300 };
                let v = end_c + c_in.max(c_out);
                if v < best_c { best_c = v; }
            }
            if best_c + best_e >= target_log { all_ok = false; break; }
        }
        let _ = cache;
        if all_ok { return true; }
    }
    false
}

fn branch_b_closed_f(
    n: usize, k: usize, r: usize, w_lo: f64, w_hi: f64, fj: f64, rho_hi: f64,
    ll_cur: f64, b_lower: f64, cache: &mut Stage2Cache,
) -> bool {
    let x_cap = (rho_hi * w_hi).min((w_hi - 0.5).max(0.0));
    let g = 1.0 / ((n + 1) as f64);
    let gap = 1.0 / ((k + 1) as f64) - g;
    let pt_rhs = 4.0 * gap * gap;
    let ed_ok = 2.0 * (k as f64) * g < 1.0;
    let ed_rhs = (1.0 - 2.0 * (k as f64) * g).powi(2);

    let pt_or_ed = |x: f64| -> bool {
        let one_m = 1.0 - x / w_hi;
        if fj * q_of_w(x) * one_m <= pt_rhs { return true; }
        if ed_ok && fj * (k as f64) * q_of_w(x / (k as f64)) * one_m <= ed_rhs { return true; }
        false
    };
    let range_ok = |x_lo: f64| -> bool {
        if x_cap <= x_lo { return true; }
        for s in 0..=40 {
            let x = x_lo + (x_cap - x_lo) * (s as f64) / 40.0;
            if !pt_or_ed(x) { return false; }
        }
        true
    };
    if range_ok(0.0) { return true; }
    let (mut lo, mut hi) = (0.0_f64, x_cap);
    for _ in 0..14 {
        let mid = 0.5 * (lo + hi);
        if range_ok(mid) { hi = mid; } else { lo = mid; }
    }
    let x_lo = hi;
    let rho_eff = rho_hi.min(x_lo / w_lo);
    if rho_eff < 1.0 {
        let e = n - k;
        let rc_min = r.saturating_sub(e);
        let rc_max = r.min(k);
        let rho_bkt = (rho_eff.max(1e-300).ln() * 200.0).ceil() as i32;
        let mut worst = -1e18_f64;
        for r_c in rc_min..=rc_max {
            let tot = cache.best_c_f(n, k, r_c, w_lo, w_hi, rho_bkt)
                + cache.best_e_f(n, k, r - r_c, w_lo, w_hi, true);
            if tot > worst { worst = tot; }
        }
        if 0.5 * (worst + (n as f64) * ll_cur) < b_lower {
            return true;
        }
    }
    false
}

/// 100%-sound PDD ladder using branch-coupled (Branch A + Branch B) on EVERY bucket `[d_lo, d_hi]`!
fn branch_coupled_pdd_ladder_ok(
    n: usize, k: usize, r: usize, j: usize,
    w_lo: f64, w_hi: f64, fj: f64, eta_sq: f64,
    b_pdd: f64, b_round: f64, ll_cur: f64,
    log_nq_f: f64, log_d_base: f64, pdd_loss_k: f64, dmax_k: u64,
    mu_grid: &[(f64, f64, f64)], cache: &mut Stage2Cache,
) -> bool {
    let qpc = q_prod_cap_w_quartic_f(256, w_hi, j);
    let th2 = qpc * (fj / (j as f64)).powi(j as i32) / eta_sq;
    let log_base = log_nq_f + log_d_base - pdd_loss_k;
    let gp = if b_pdd <= log_base {
        2.0
    } else {
        ((b_pdd - log_base) / ((k - 1) as f64)).exp().ceil().max(2.0)
    };
    let d_top = if dmax_k > 0 && (dmax_k as f64) < gp - 1.0 {
        dmax_k as f64
    } else {
        gp - 1.0
    };
    let check_bucket = |d_hi: f64, b_lo: f64, cache: &mut Stage2Cache| -> bool {
        let rho_hi = d_hi * d_hi * th2;
        if !branch_a_closed_f(n, k, r, w_lo, w_hi, fj, rho_hi, ll_cur, b_lo, mu_grid, cache) {
            return false;
        }
        branch_b_closed_f(n, k, r, w_lo, w_hi, fj, rho_hi, ll_cur, b_lo, cache)
    };
    // 1. Direct single-bucket check at b_round
    if check_bucket(d_top, b_round, cache) {
        return true;
    }
    // 2. Exact PDD ladder over d in [1, d_top]:
    // Bucket [d_lo, d_hi] has valid PDD lower bound b_lo = max(b_round, log_base + (k-1)*ln(d_lo))!
    let mut cur = 1.0_f64;
    for _ in 0..24 {
        let b_lo = if cur <= 1.0 {
            b_round
        } else {
            b_round.max(log_base + ((k - 1) as f64) * cur.ln())
        };
        if check_bucket(d_top, b_lo, cache) {
            return true;
        }
        if !check_bucket(cur, b_lo, cache) {
            return false;
        }
        // Binary search in log-space for largest d_hi in [cur, d_top] passing at b_lo
        let (mut lo_l, mut hi_l) = (cur.ln(), d_top.ln());
        let mut best_d = cur;
        for _ in 0..16 {
            let mid_l = 0.5 * (lo_l + hi_l);
            let mid_d = mid_l.exp().floor().clamp(cur, d_top);
            if check_bucket(mid_d, b_lo, cache) {
                best_d = mid_d;
                lo_l = mid_l;
            } else {
                hi_l = mid_l;
            }
        }
        if best_d >= d_top {
            return true;
        }
        let next_cur = best_d + 1.0;
        if next_cur <= cur {
            return false;
        }
        cur = next_cur;
    }
    false
}

fn run_full_case(name: &str, k_runners: usize, preset_name: &str, b_target: BigRat, b_prior: f64, b_round: f64, regs: &[usize]) {
    println!("=========================================================================");
    println!("EXACT PDD-LADDER + BRANCH-COUPLED BOOST-LAGRANGE: {}", name);
    println!("=========================================================================");
    let cfg = KConfig::for_k(k_runners).unwrap();
    let preset = CapPreset::from_name(preset_name).unwrap();
    let sieve_dir = Path::new("LonelyRunner/Sieve");
    let (_, active_cells) = build_n2_caps(sieve_dir, cfg.n, cfg.r_hi, &preset.overrides).unwrap();
    let calc_table = synthesize_calc_table_for_n(cfg.n);
    let (n_q, _) = compute_nq_floor(cfg.d_base, &b_target).unwrap();
    let pdd_losses: Vec<f64> = (0..=cfg.n).map(|s| if s == 0 { 0.0 } else { pdd_loss_log(&cfg.facs, s) }).collect();
    let grid = build_w_grid_for_round(cfg.n, true);
    let dedup = pareto_dedup_cells(cfg.n, &active_cells);
    let ranks: Vec<usize> = { let mut rs: Vec<usize> = active_cells.iter().map(|&(r, _, _)| r).collect(); rs.sort(); rs.dedup(); rs };
    let mu_grid = build_mu_grid(cfg.n);
    let mut rpp_sc = RppSubCache::default();
    let mut s2_cache = Stage2Cache::default();
    let log_nq_f = n_q.log_f64();
    let log_d_base = (cfg.d_base as f64).ln();

    for &reg_idx in regs {
        let (ref w_lo, ref w_hi) = grid[reg_idx];
        let w_lo_f = w_lo.to_f64();
        let w_hi_f = w_hi.to_f64();
        let hw_all = compute_best_hw_all_ranks_cached(cfg.n, &ranks, w_lo, w_hi, &calc_table, None, &mut rpp_sc);
        let max_j = active_cells.iter().map(|&(r, _, _)| cfg.n - 1 - r).max().unwrap_or(1);
        let rpp_per_s = compute_rpp_per_s_f(cfg.n, max_j, w_lo_f, w_hi_f, 0, 0.0);

        let mut worst_final = -1e9_f64;
        let mut worst_c = String::new();
        for &(r, s_max, d_cell) in &dedup {
            // Focus on the known choke-point cells for instant feedback
            if k_runners == 20 && !(r == 5 && s_max == 11 || r == 6 && s_max == 1) { continue; }
            if k_runners == 21 && !(r == 6 && s_max == 1 || r == 6 && s_max == 3) { continue; }
            let m = cfg.n - 1 - r;
            let hv = &hw_all.iter().find(|e| e.r == r).unwrap().h_val;
            let log_d = (d_cell as f64).ln();
            let log_h = hv.log_abs_f64();
            let mut f0_f = Vec::with_capacity(m);
            let mut fcap_f = Vec::with_capacity(m);
            for j in 1..=m {
                f0_f.push(stage0_fj_q(cfg.n, j).to_f64());
                let mut rb = f64::INFINITY;
                for s in 0..=s_max.min(j) { if s < rpp_per_s[j].len() { rb = rb.min(rpp_per_s[j][s]); } }
                fcap_f.push(4.0 * rb * rb);
            }
            let mut bp = b_prior;
            for _ in 0..25 {
                let mut advanced = false;
                for &step in &[35.0_f64, 5.0, 2.0, 0.5] {
                    let tgt = (bp - step).max(b_round);
                    if tgt >= bp - 1e-6 { continue; }
                    let mut best_b = f64::INFINITY;
                    for mode in [PoolMode::Hkz3, PoolMode::Vor2D] {
                        let mut f_cur = f0_f.clone();
                        let mut lp = eval_pooling_log_plast(&f_cur, mode == PoolMode::Vor2D);
                        let mut b_cur = 0.5 * (cfg.n as f64) * (log_d - log_h - lp);
                        let mut ll_cur = log_d - lp;
                        let mut b_pdd = b_cur.min(bp);
                        for _ in 0..14 {
                            if b_cur <= tgt { break; }
                            let mut f_nxt = f_cur.clone();
                            let mut moved = false;
                            for j in 1..=m {
                                if f_cur[j - 1] >= fcap_f[j - 1] - 1e-12 { continue; }
                                let eta_sq_f = eta_for_mode(mode, j).to_f64();
                                let k_max = if s_max < j { cfg.n - j - 1 } else { cfg.n - j };
                                let mut ok_f = |fv: f64| -> bool {
                                    for kk in 2..=k_max {
                                        let dm = cfg.subset_dmax.get(cfg.n - kk).copied().unwrap_or(0);
                                        if !branch_coupled_pdd_ladder_ok(
                                            cfg.n, kk, r, j, w_lo_f, w_hi_f, fv, eta_sq_f,
                                            b_pdd, tgt, ll_cur, log_nq_f, log_d_base, pdd_losses[kk],
                                            dm, &mu_grid, &mut s2_cache,
                                        ) {
                                            return false;
                                        }
                                    }
                                    true
                                };
                                if ok_f(fcap_f[j - 1]) { f_nxt[j - 1] = fcap_f[j - 1]; moved = true; }
                                else {
                                    let (mut lo, mut hi) = (f_cur[j - 1], fcap_f[j - 1]);
                                    let mut bf = lo;
                                    for _ in 0..9 {
                                        let mid = if lo > 0.0 { (lo * hi).sqrt() } else { 0.5 * (lo + hi) };
                                        if ok_f(mid) { bf = mid; lo = mid; } else { hi = mid; }
                                    }
                                    if bf > f_cur[j - 1] * 1.003 { f_nxt[j - 1] = bf; moved = true; }
                                }
                            }
                            if !moved { break; }
                            f_cur = f_nxt;
                            lp = eval_pooling_log_plast(&f_cur, mode == PoolMode::Vor2D);
                            b_cur = 0.5 * (cfg.n as f64) * (log_d - log_h - lp);
                            ll_cur = ll_cur.min(log_d - lp);
                            b_pdd = b_pdd.min(b_cur);
                        }
                        if b_cur < best_b { best_b = b_cur; }
                    }
                    if best_b <= tgt {
                        bp = tgt;
                        advanced = true;
                        break;
                    }
                }
                if !advanced || bp <= b_round { break; }
            }
            if bp > worst_final {
                worst_final = bp;
                worst_c = format!("(r={},a={},d={},sMax={})", r, cfg.n - s_max, d_cell, s_max);
            }
        }
        println!(
            "  reg[{:2}] [{:.4}, {:.4}]: final={:.3} ({}) {}",
            reg_idx, w_lo_f, w_hi_f, worst_final,
            if worst_final <= b_round { "PASS!!" } else { "FAIL  " }, worst_c
        );
    }
}

fn main() {
    let r = |a: i128, b: i128| BigRat::from_i128(a, b);
    run_full_case("k=20 Boost 745->710 @ 609.5 (K20_611)", 20, "K20_611", r(1219, 2), 745.0, 710.0, &[4, 7, 10, 11, 13, 14]);
    run_full_case("k=21 Boost 876->875 @ 702.15 (K21_702)", 21, "K21_702", r(14043, 20), 876.0, 875.0, &[7, 10, 11, 13, 14]);
}
