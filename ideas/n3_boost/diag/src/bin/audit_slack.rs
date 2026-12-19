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

use crate::stage2::Stage2Cache;

fn w_of_t(t: f64) -> f64 { t.powi(8) / (1.0 + t) }

fn t_of_w(w: f64) -> f64 {
    if w <= 0.0 { return 0.0; }
    if w >= 0.5 { return 1.0; }
    let (mut lo, mut hi) = (0.0_f64, 1.0_f64);
    for _ in 0..50 {
        let mid = 0.5 * (lo + hi);
        if w_of_t(mid) <= w { lo = mid; } else { hi = mid; }
    }
    0.5 * (lo + hi)
}

fn f_in_of_w(w: f64) -> f64 {
    let t = t_of_w(w);
    if t <= 1e-30 { return -1e9; }
    8.0 * t.ln()
}

fn f_out_of_w(n: usize, w: f64) -> f64 {
    let t = t_of_w(w);
    if t <= 1e-30 { return -1e9; }
    8.0 * t.ln() - (n as f64) * (1.0 + t).ln()
}

/// Exact numerical max of a*f_in(w_i) + b*f_out(w_i) subject to sum w_i = B, w_i in (0, 0.5].
/// By symmetry within in-coords and out-coords, we just optimize over (w_in, w_out)
/// (plus check non-concavity split on out-coords!).
fn exact_block_max(n: usize, n_in: usize, n_out: usize, budget: f64) -> f64 {
    if n_in == 0 && n_out == 0 { return 0.0; }
    if budget <= 0.0 { return -1e9; }
    if n_in == 0 {
        let w = (budget / (n_out as f64)).min(0.5);
        return (n_out as f64) * f_out_of_w(n, w);
    }
    if n_out == 0 {
        let w = (budget / (n_in as f64)).min(0.5);
        return (n_in as f64) * f_in_of_w(w);
    }
    // 1D search over total weight allocated to n_in coordinates: b_in in [0, min(budget, 0.5*n_in)]
    let max_in = budget.min(0.5 * (n_in as f64));
    let min_in = (budget - 0.5 * (n_out as f64)).max(0.0);
    if min_in > max_in { return -1e9; }
    let mut best = -1e300_f64;
    let steps = 400;
    for s in 0..=steps {
        let frac = (s as f64) / (steps as f64);
        let b_in = min_in + frac * (max_in - min_in);
        let b_out = budget - b_in;
        let v = (n_in as f64) * f_in_of_w(b_in / (n_in as f64))
            + (n_out as f64) * f_out_of_w(n, b_out / (n_out as f64));
        if v > best { best = v; }
    }
    best
}

fn analyze(label: &str, n: usize, k: usize, r: usize, w: f64, rho: f64, cache: &mut Stage2Cache) {
    let e = n - k;
    let is_sharp = rho < 0.5 / w;
    let rc_lo = r.saturating_sub(e);
    let rc_hi = r.min(k);
    let n_ln2 = (n as f64) * std::f64::consts::LN_2;
    let n_lnw = (n as f64) * w.ln();

    println!("\n--- {} (n={}, k={}, r={}, W={:.3}, rho={:.5}, sharp={}) ---", label, n, k, r, w, rho, is_sharp);
    let mut worst_lag = -1e300_f64;
    let mut worst_exact = -1e300_f64;
    for r_c in rc_lo..=rc_hi {
        let r_e = r - r_c;
        let rho_bkt = (rho.max(1e-300).ln() * 200.0).ceil() as i32;
        let lc = cache.best_c_f(n, k, r_c, w, w, rho_bkt);
        let le = cache.best_e_f(n, k, r_e, w, w, is_sharp);
        let lag = lc + le;
        // Exact optimum over sum_C = x in [0, min(rho*W, W - 0.5)] (assuming k0 not in C if sharp)
        let x_max = (rho * w).min(w - 0.5);
        let mut ex = -1e300_f64;
        for s in 1..=100 {
            let x = x_max * (s as f64) / 100.0;
            let vc = exact_block_max(n, r_c, k - r_c, x);
            let ve_in = if r_e >= 1 {
                exact_block_max(n, r_e - 1, e - r_e, w - 0.5 - x)
            } else { -1e300 };
            let ve_out = if r_e + 1 <= e {
                -n_ln2 + exact_block_max(n, r_e, e - 1 - r_e, w - 0.5 - x)
            } else { -1e300 };
            let tot = vc + ve_in.max(ve_out) - n_lnw;
            if tot > ex { ex = tot; }
        }
        if lag > worst_lag { worst_lag = lag; }
        if ex > worst_exact { worst_exact = ex; }
        println!("  r_C={:2}, r_E={:2}: lag={:8.3}, exact={:8.3}, gap_log={:6.3} ({:5.3} nats in B)",
            r_c, r_e, lag, ex, lag - ex, 0.5 * (lag - ex));
    }
    println!("  WORST: lag={:.3}, exact={:.3}, total gap={:.3} nats in B",
        worst_lag, worst_exact, 0.5 * (worst_lag - worst_exact));
}

fn main() {
    let mut cache = Stage2Cache::default();
    analyze("k=21 j=13 k=6", 20, 6, 6, 3.45, 0.0223, &mut cache);
    analyze("k=21 j=9  k=8", 20, 8, 6, 3.45, 0.0110, &mut cache);
    analyze("k=21 j=6  k=11", 20, 11, 6, 3.45, 0.0100, &mut cache);
    analyze("k=20 reg[4] r=6 k=8", 19, 8, 6, 1.06, 0.0050, &mut cache);
    analyze("k=20 reg[4] r=5 k=10", 19, 10, 5, 1.06, 0.0100, &mut cache);
    analyze("k=20 reg[14] r=5 k=6", 19, 6, 5, 6.35, 0.360, &mut cache);
}
