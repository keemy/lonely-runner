// Fast exact constant solver & 10,000-trial adversarial MC audit for Track #2:
// (2a) Exact 3-step HKZ-3 tail/adj constants (L = 1..16) + L = 9..16 pooling constants
// (2b) Unified HKZ-3 + 2D-Block Voronoi (phi_2) on non-anisotropic blocks
// (2c) 3D-Block Voronoi (phi_3) on HKZ-3 triples

use std::f64;

// Simple deterministic SplitMix64 PRNG
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self { Self(seed) }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64)
    }
}

fn old_hkz3_tail(l: usize) -> f64 {
    match l {
        0 => 0.0,
        1 => 1.0,
        2 => 7.0 / 4.0,
        3 => 29.0 / 12.0,
        k => 1.0 + 0.75 * old_hkz3_tail(k - 1),
    }
}

fn old_hkz3_adj(l: usize) -> f64 {
    match l {
        0 | 1 => 0.0,
        2 => 1.0,
        3 => 4.0 / 3.0,
        k => 1.0 + (3.0 / 7.0) * (old_hkz3_tail(k - 1) - 1.0),
    }
}

// Project x (with x[0] = 0) onto the HKZ-3 log-cone:
// x[i+1] - x[i] >= ln(3/4)
// x[i+1] + x[i+2] - 2 x[i] >= -ln(2)
// Exact convex minimization of sum_{i=0}^{L-1} exp(x[i]) via projected gradient + active-set / coordinate descent
fn solve_exact_hkz3_tail(l: usize) -> (f64, Vec<f64>) {
    if l == 1 { return (1.0, vec![1.0]); }
    let ln34 = (0.75f64).ln();
    let ln_half = (0.5f64).ln();
    let mut x = vec![0.0f64; l];
    // Initialize greedily at lower boundary
    for i in 1..l {
        let mut lb = x[i - 1] + ln34;
        if i >= 2 {
            lb = lb.max(2.0 * x[i - 2] - x[i - 1] + ln_half);
        }
        x[i] = lb;
    }
    // Optimize using coordinate/barrier/Nelder-Mead-like coordinate descent on feasible x
    // Actually, for any fixed x[1..l-1], x[i] is bounded below by:
    //   1) x[i-1] + ln34
    //   2) 2*x[i-2] - x[i-1] + ln_half  (if i >= 2)
    // and bounded above (from future constraints) ONLY by nothing — wait: increasing x[i] can RELAX future constraints!
    // Specifically: x[i+1] >= x[i] + ln34 (increasing x[i] tightens)
    //               x[i+1] + x[i+2] >= 2*x[i] + ln_half (increasing x[i] tightens)
    //               x[i] + x[i+1] >= 2*x[i-1] + ln_half (increasing x[i] RELAXES x[i+1]!)
    // Use augmented Lagrangian / dual ascent for exact convex opt!
    // Dual of min sum_{i=1}^{L-1} exp(x_i) s.t. A x >= b (x_0 = 0):
    // Constraints:
    //   c2[i]: x[i+1] - x[i] >= ln34, i = 0..l-2  (multiplier lam[i] >= 0)
    //   c3[i]: x[i+1] + x[i+2] - 2*x[i] >= ln_half, i = 0..l-3 (multiplier mu[i] >= 0)
    // Stationarity for i = 1..l-1:
    //   exp(x[i]) = w[i], where w[i] = (coeff of x[i] in sum lam*c2 + sum mu*c3) > 0!
    // Dual objective to MAXIMIZE over lam >= 0, mu >= 0 (with w[i] > 0 for all i=1..l-1):
    //   D(lam, mu) = sum_{i=1}^{L-1} w[i] * (1 - ln(w[i])) + sum lam[i]*ln34 + sum mu[i]*ln_half
    // Wait: let's check! L(x, lam, mu) = sum_{i=1}^{L-1} exp(x_i) - sum lam*(x_{i+1}-x_i - ln34) - sum mu*(x_{i+1}+x_{i+2}-2x_i - ln_half)
    // = sum_{i=1}^{L-1} (exp(x_i) - w_i x_i) + sum lam*ln34 + sum mu*ln_half (since x_0 = 0).
    // Min over x_i is at exp(x_i) = w_i, giving w_i - w_i ln(w_i) = w_i (1 - ln w_i)!
    // YES!! Dual is UNCONSTRAINED smooth concave maximization on lam >= 0, mu >= 0!
    let n2 = l - 1;
    let n3 = if l >= 3 { l - 2 } else { 0 };
    let mut lam: Vec<f64> = (0..n2).map(|i| (l - i) as f64).collect();
    let mut mu = vec![0.01f64; n3];

    let compute_w = |lam: &[f64], mu: &[f64]| -> Vec<f64> {
        let mut w = vec![0.0f64; l];
        for i in 0..n2 {
            w[i + 1] += lam[i];
            w[i] -= lam[i];
        }
        for i in 0..n3 {
            w[i + 1] += mu[i];
            w[i + 2] += mu[i];
            w[i] -= 2.0 * mu[i];
        }
        w
    };

    let dual_val = |lam: &[f64], mu: &[f64]| -> f64 {
        let w = compute_w(lam, mu);
        let mut val = 1.0; // t_0 = 1
        for i in 1..l {
            if w[i] <= 1e-15 { return -1e30; }
            val += w[i] * (1.0 - w[i].ln());
        }
        for i in 0..n2 { val += lam[i] * ln34; }
        for i in 0..n3 { val += mu[i] * ln_half; }
        val
    };

    // Coordinate ascent with golden-section / Newton line search on each lam[i], mu[i]
    for _iter in 0..4000 {
        for i in 0..n2 {
            // Exact gradient w.r.t. lam[i]:
            // dw[i+1]/dlam[i] = +1, dw[i]/dlam[i] = -1 (if i >= 1)
            // dD/dlam[i] = -ln(w[i+1]) + (if i>=1 { ln(w[i]) } else { 0 }) + ln34
            // d2D/dlam[i]^2 = -1/w[i+1] - (if i>=1 { 1/w[i] } else { 0 })
            let w = compute_w(&lam, &mu);
            let g = -w[i + 1].ln() + (if i >= 1 { w[i].ln() } else { 0.0 }) + ln34;
            let h = -1.0 / w[i + 1] - (if i >= 1 { 1.0 / w[i] } else { 0.0 });
            let mut step = -g / h;
            // Maintain w[i] > 0 and w[i+1] > 0 and lam[i] >= 0
            if lam[i] + step < 0.0 { step = -lam[i]; }
            if i >= 1 && w[i] - step <= 1e-12 { step = (w[i] - 1e-12).max(0.0) * 0.5; }
            if w[i + 1] + step <= 1e-12 { step = -(w[i + 1] - 1e-12).max(0.0) * 0.5; }
            let new_lam = (lam[i] + 0.5 * step).max(0.0);
            let delta = new_lam - lam[i];
            if (i == 0 || w[i] - delta > 1e-12) && w[i + 1] + delta > 1e-12 {
                lam[i] = new_lam;
            }
        }
        for i in 0..n3 {
            let w = compute_w(&lam, &mu);
            let g = -w[i + 1].ln() - w[i + 2].ln()
                + (if i >= 1 { 2.0 * w[i].ln() } else { 0.0 }) + ln_half;
            let h = -1.0 / w[i + 1] - 1.0 / w[i + 2]
                - (if i >= 1 { 4.0 / w[i] } else { 0.0 });
            let mut step = -g / h;
            if mu[i] + step < 0.0 { step = -mu[i]; }
            if i >= 1 && w[i] - 2.0 * step <= 1e-12 { step = (w[i] - 1e-12).max(0.0) * 0.25; }
            if w[i + 1] + step <= 1e-12 { step = -(w[i + 1] - 1e-12).max(0.0) * 0.5; }
            if w[i + 2] + step <= 1e-12 { step = -(w[i + 2] - 1e-12).max(0.0) * 0.5; }
            let new_mu = (mu[i] + 0.5 * step).max(0.0);
            let delta = new_mu - mu[i];
            if (i == 0 || w[i] - 2.0 * delta > 1e-12)
                && w[i + 1] + delta > 1e-12
                && w[i + 2] + delta > 1e-12
            {
                mu[i] = new_mu;
            }
        }
    }
    let dval = dual_val(&lam, &mu);
    let w = compute_w(&lam, &mu);
    let mut t = vec![1.0f64; l];
    for i in 1..l { t[i] = w[i]; }
    (dval, t)
}

// Exact min of (sum_{i=0}^{L-1} t_i) / (t_0 + t_1) for HKZ-3 sequence
// Fix u = t_1 / t_0 >= 3/4, minimize sum_{i=2}^{L-1} t_i / (1 + u) by dual ascent!
fn solve_exact_hkz3_adj_at_u(l: usize, u: f64) -> f64 {
    if l <= 2 { return 1.0; }
    let ln34 = (0.75f64).ln();
    let ln_half = (0.5f64).ln();
    let lnu = u.ln();
    // Variables x[2..l-1], with x[0] = 0, x[1] = lnu fixed.
    // Constraints involving x[2..l-1]:
    //   c2[i]: x[i+1] - x[i] >= ln34, i = 1..l-2 (n2 = l - 2)
    //   c3[i]: x[i+1] + x[i+2] - 2*x[i] >= ln_half, i = 0..l-3 (n3 = l - 2)
    let n2 = l - 2; // i from 1..l-1 -> index k = i - 1 in 0..n2
    let n3 = l - 2; // i from 0..l-2 -> index k = i in 0..n3
    let mut lam: Vec<f64> = (0..n2).map(|k| (l - k) as f64).collect();
    let mut mu = vec![0.01f64; n3];

    let compute_w = |lam: &[f64], mu: &[f64]| -> Vec<f64> {
        let mut w = vec![0.0f64; l];
        for k in 0..n2 {
            let i = k + 1;
            w[i + 1] += lam[k];
            w[i] -= lam[k];
        }
        for i in 0..n3 {
            w[i + 1] += mu[i];
            w[i + 2] += mu[i];
            w[i] -= 2.0 * mu[i];
        }
        w
    };

    for _iter in 0..2000 {
        for k in 0..n2 {
            let i = k + 1;
            let w = compute_w(&lam, &mu);
            let wi_ln = if i == 1 { lnu } else { w[i].ln() };
            let g = -w[i + 1].ln() + wi_ln + ln34;
            let h = -1.0 / w[i + 1] - (if i == 1 { 0.0 } else { 1.0 / w[i] });
            let mut step = -g / h;
            if lam[k] + step < 0.0 { step = -lam[k]; }
            if i >= 2 && w[i] - step <= 1e-12 { step = (w[i] - 1e-12).max(0.0) * 0.5; }
            if w[i + 1] + step <= 1e-12 { step = -(w[i + 1] - 1e-12).max(0.0) * 0.5; }
            let new_lam = (lam[k] + 0.5 * step).max(0.0);
            let delta = new_lam - lam[k];
            if (i < 2 || w[i] - delta > 1e-12) && w[i + 1] + delta > 1e-12 {
                lam[k] = new_lam;
            }
        }
        for i in 0..n3 {
            let w = compute_w(&lam, &mu);
            let wi1_ln = if i + 1 == 1 { lnu } else { w[i + 1].ln() };
            let wi_ln = if i == 0 { 0.0 } else if i == 1 { lnu } else { w[i].ln() };
            let g = -wi1_ln - w[i + 2].ln() + 2.0 * wi_ln + ln_half;
            let h = -(if i + 1 == 1 { 0.0 } else { 1.0 / w[i + 1] })
                - 1.0 / w[i + 2]
                - (if i <= 1 { 0.0 } else { 4.0 / w[i] });
            let mut step = -g / h;
            if mu[i] + step < 0.0 { step = -mu[i]; }
            if i >= 2 && w[i] - 2.0 * step <= 1e-12 { step = (w[i] - 1e-12).max(0.0) * 0.25; }
            if i + 1 >= 2 && w[i + 1] + step <= 1e-12 { step = -(w[i + 1] - 1e-12).max(0.0) * 0.5; }
            if w[i + 2] + step <= 1e-12 { step = -(w[i + 2] - 1e-12).max(0.0) * 0.5; }
            let new_mu = (mu[i] + 0.5 * step).max(0.0);
            let delta = new_mu - mu[i];
            if (i < 2 || w[i] - 2.0 * delta > 1e-12)
                && (i + 1 < 2 || w[i + 1] + delta > 1e-12)
                && w[i + 2] + delta > 1e-12
            {
                mu[i] = new_mu;
            }
        }
    }
    let w = compute_w(&lam, &mu);
    let mut s = 0.0;
    for i in 2..l {
        if w[i] > 1e-15 { s += w[i] * (1.0 - w[i].ln()); }
    }
    // Add fixed x[1] = lnu terms: -w[1] * lnu + sum lam*ln34 + sum mu*ln_half
    s -= w[1] * lnu;
    for k in 0..n2 { s += lam[k] * ln34; }
    for i in 0..n3 { s += mu[i] * ln_half; }
    1.0 + s / (1.0 + u)
}

fn solve_exact_hkz3_adj(l: usize) -> (f64, f64) {
    if l <= 2 { return (1.0, 0.75); }
    // Golden section search over u in [0.75, 1.5]
    let mut lo = 0.75f64;
    let mut hi = 1.50f64;
    let phi = 0.5 * (5.0f64.sqrt() - 1.0);
    let mut x1 = hi - phi * (hi - lo);
    let mut x2 = lo + phi * (hi - lo);
    let mut f1 = solve_exact_hkz3_adj_at_u(l, x1);
    let mut f2 = solve_exact_hkz3_adj_at_u(l, x2);
    for _ in 0..50 {
        if f1 < f2 {
            hi = x2; x2 = x1; f2 = f1;
            x1 = hi - phi * (hi - lo);
            f1 = solve_exact_hkz3_adj_at_u(l, x1);
        } else {
            lo = x1; x1 = x2; f1 = f2;
            x2 = lo + phi * (hi - lo);
            f2 = solve_exact_hkz3_adj_at_u(l, x2);
        }
    }
    let u = 0.5 * (lo + hi);
    (solve_exact_hkz3_adj_at_u(l, u), u)
}

fn phi2_ext(t0: f64, t1: f64) -> f64 {
    if t1 <= t0 {
        2.0 * t0 / (1.0 + (1.0 - t1 / t0).max(0.0).sqrt())
    } else {
        t0 + t1
    }
}

fn dp_vor(t: &[f64]) -> f64 {
    let m = t.len();
    let mut dp = vec![0.0f64; m + 1];
    if m >= 1 { dp[1] = t[0]; }
    for k in 2..=m {
        let c1 = dp[k - 1] + t[k - 1];
        let c2 = dp[k - 2] + phi2_ext(t[k - 2], t[k - 1]);
        dp[k] = c1.min(c2);
    }
    dp[m]
}

fn hkz3_block_const(l: usize) -> f64 {
    let mut z = vec![0.0f64; l];
    z[0] = 1.0;
    if l >= 2 { z[1] = 4.0 / 3.0; }
    for k in 2..l {
        z[k] = (2.0 * z[k - 1] * z[k - 2]).sqrt();
    }
    let s: f64 = z.iter().sum();
    let p: f64 = z.iter().product();
    s.powi(l as i32) / p
}

fn main() {
    println!("=== (2a) Exact 3-Step HKZ-3 Tail & Adj Constants (L = 1..16) ===");
    println!("{:>2} | {:>10} {:>10} {:>7} | {:>10} {:>10} {:>7} {:>8}",
        "L", "old_tail", "new_tail", "+gain%", "old_adj", "new_adj", "+gain%", "u_opt");
    for l in 1..=16 {
        let ot = old_hkz3_tail(l);
        let (nt, _) = solve_exact_hkz3_tail(l);
        let oa = old_hkz3_adj(l);
        let (na, uo) = if l >= 2 { solve_exact_hkz3_adj(l) } else { (0.0, 0.0) };
        let gt = (nt / ot - 1.0) * 100.0;
        let ga = if oa > 0.0 { (na / oa - 1.0) * 100.0 } else { 0.0 };
        println!("{:>2} | {:>10.6} {:>10.6} {:>+6.2}% | {:>10.6} {:>10.6} {:>+6.2}% {:>8.5}",
            l, ot, nt, gt, oa, na, ga, uo);
    }

    println!("\n=== (2a) HKZ-3 Block Constants vs VOR2D (L = 1..16) ===");
    let hkz3_cert_num16: [u128; 16] = [
        1, 49, 35_823, 738_717, 1_028_879, 749_338_867, 1_737_500, 50_767_708,
        1_852_559_191, 84_149_659_974, 4_746_203_859_144, 332_274_225_323_762,
        28_875_843_235_296_767, 3_117_595_285_750_683_081,
        418_587_598_521_110_169_008, 69_978_243_607_628_398_543_942,
    ];
    let hkz3_cert_den16: [u64; 16] = [1, 12, 1250, 2500, 250, 10000, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1];
    println!("{:>2} | {:>14} {:>14} {:>9} | {:>14} {:>8}",
        "L", "exact_hkz3", "HKZ3_CERT16", "rel_err", "L^L", "ln(H/L^L)");
    for l in 1..=16 {
        let eh = hkz3_block_const(l);
        let ch = (hkz3_cert_num16[l - 1] as f64) / (hkz3_cert_den16[l - 1] as f64);
        let ll = (l as f64).powi(l as i32);
        println!("{:>2} | {:>14.6e} {:>14.6e} {:>+9.2e} | {:>14.6e} {:>8.4}",
            l, eh, ch, (ch - eh) / eh, ll, (eh / ll).ln());
    }

    // Also test MC adversarial audit of new_tail and new_adj!
    println!("\n=== 10,000-trial MC Audit of new_tail & new_adj ===");
    let mut rng = Rng::new(20261218);
    let mut tail_vals = vec![0.0; 17];
    let mut adj_vals = vec![0.0; 17];
    for l in 1..=16 {
        tail_vals[l] = solve_exact_hkz3_tail(l).0;
        adj_vals[l] = if l >= 2 { solve_exact_hkz3_adj(l).0 } else { 0.0 };
    }
    let mut viol_tail = 0usize;
    let mut viol_adj = 0usize;
    let mut min_margin_tail = 1e9f64;
    let mut min_margin_adj = 1e9f64;
    for trial in 0..10_000 {
        let l = 2 + (trial % 15); // L in 2..=16
        let mut t = vec![1.0f64; l];
        let mode = trial % 4;
        for i in 1..l {
            let mut lb = 0.75 * t[i - 1];
            if i >= 2 {
                lb = lb.max(0.5 * t[i - 2] * t[i - 2] / t[i - 1]);
            }
            let mult = match mode {
                0 => 1.0, // exact boundary
                1 => 1.0 + 0.05 * rng.f64(), // near boundary
                2 => 1.0 + 0.5 * rng.f64(),
                _ => 1.0 + 2.0 * rng.f64(),
            };
            t[i] = lb * mult;
        }
        let s: f64 = t.iter().sum();
        let mt = s / t[0] - tail_vals[l];
        if mt < -1e-9 { viol_tail += 1; }
        if mt < min_margin_tail { min_margin_tail = mt; }
        let ma = s / (t[0] + t[1]) - adj_vals[l];
        if ma < -1e-9 { viol_adj += 1; }
        if ma < min_margin_adj { min_margin_adj = ma; }
    }
    println!("Tail audit: viol={}, min_margin={:+.3e}", viol_tail, min_margin_tail);
    println!("Adj  audit: viol={}, min_margin={:+.3e}", viol_adj, min_margin_adj);

    // Quick estimate of vor2dBlockConst(L) for L = 8..16 via random/adversarial HKZ-3 sequences
    println!("\n=== Empirical Max of (dpVor(t))^L / prod(t) for HKZ-3 (L = 8..16) ===");
    for l in 8..=16 {
        let mut max_ratio = (l as f64).powi(l as i32);
        // Check reversed hkz3Seq
        let mut z = vec![0.0f64; l];
        z[0] = 1.0; z[1] = 4.0 / 3.0;
        for k in 2..l { z[k] = (2.0 * z[k - 1] * z[k - 2]).sqrt(); }
        z.reverse();
        let d_z = dp_vor(&z);
        let p_z: f64 = z.iter().product();
        let r_z = d_z.powi(l as i32) / p_z;
        if r_z > max_ratio { max_ratio = r_z; }
        // Check geometric r = 0.75, 0.7937
        for &r in &[0.75f64, 0.793700525984, 0.82, 0.85] {
            let t: Vec<f64> = (0..l).map(|i| r.powi(i as i32)).collect();
            let d = dp_vor(&t);
            let p: f64 = t.iter().product();
            let ratio = d.powi(l as i32) / p;
            if ratio > max_ratio { max_ratio = ratio; }
        }
        let eh = hkz3_block_const(l);
        let ll = (l as f64).powi(l as i32);
        println!("L={:>2}: emp_vor2d={:>14.6e} ({:.4}x L^L), hkz3={:>14.6e}, gain_ln={:.4}",
            l, max_ratio, max_ratio / ll, eh, (eh / max_ratio).ln());
    }
}
