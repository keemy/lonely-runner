// Standalone 10,000-trial adversarial Monte Carlo soundness audit for Wave N3 Track #2:
// 1. hkz3TailConstN3 (L = 1..16)
// 2. hkz3AdjConstN3 (L = 2..16)
// 3. vor2dCert16N3 (L = 1..16) on (dpVor t)^L <= vor2dCert16N3[L] * prod(t)
// 4. voronoi2_aniso_block_bound on random Gauss-reduced 2D blocks & subspaces E_1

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

const HKZ3_TAIL_N3: [f64; 17] = [
    0.0, 1.0, 1.75, 29.0 / 12.0,
    2.899, 3.312, 3.622, 3.878, 4.076, 4.236, 4.361, 4.461, 4.540, 4.603, 4.653, 4.693, 4.724,
];

const VOR2D_CERT16_N3: [f64; 17] = [
    0.0,
    1.0, 4.0, 27.0, 256.0, 3_125.0, 46_656.0, 823_543.0, 16_777_216.0,
    635_000_000.0,
    24_000_000_000.0,
    1_120_000_000_000.0,
    64_500_000_000_000.0,
    4_580_000_000_000_000.0,
    402_000_000_000_000_000.0,
    43_800_000_000_000_000_000.0,
    5_920_000_000_000_000_000_000.0,
];

fn hkz3_adj_n3(l: usize) -> f64 {
    match l {
        0 | 1 => 0.0,
        2 => 1.0,
        3 => 4.0 / 3.0,
        k => 1.0 + (3.0 / 7.0) * (HKZ3_TAIL_N3[k - 1] - 1.0),
    }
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

fn main() {
    let mut rng = Rng::new(20261219);
    let trials = 10_000usize;

    // Audit 1 & 2: hkz3TailConstN3 & hkz3AdjConstN3 (10,000 adversarial HKZ-3 sequences)
    let mut viol_tail = 0usize;
    let mut viol_adj = 0usize;
    let mut min_margin_tail = 1e9f64;
    let mut min_margin_adj = 1e9f64;
    for tr in 0..trials {
        let l = 2 + (tr % 15); // L in 2..=16
        let mut t = vec![1.0f64; l];
        let mode = tr % 5;
        if mode == 0 {
            // Reversed hkz3Seq
            let mut z = vec![0.0f64; l];
            z[0] = 1.0; z[1] = 4.0 / 3.0;
            for k in 2..l { z[k] = (2.0 * z[k - 1] * z[k - 2]).sqrt(); }
            z.reverse();
            t = z;
        } else {
            for i in 1..l {
                let mut lb = 0.75 * t[i - 1];
                if i >= 2 { lb = lb.max(0.5 * t[i - 2] * t[i - 2] / t[i - 1]); }
                let mult = match mode {
                    1 => 1.0,
                    2 => 1.0 + 0.02 * rng.f64(),
                    3 => 1.0 + 0.25 * rng.f64(),
                    _ => 1.0 + 1.5 * rng.f64(),
                };
                t[i] = lb * mult;
            }
        }
        let s: f64 = t.iter().sum();
        let mt = s / t[0] - HKZ3_TAIL_N3[l];
        if mt < -1e-12 { viol_tail += 1; }
        if mt < min_margin_tail { min_margin_tail = mt; }
        let ma = s / (t[0] + t[1]) - hkz3_adj_n3(l);
        if ma < -1e-12 { viol_adj += 1; }
        if ma < min_margin_adj { min_margin_adj = ma; }
    }
    println!("[Audit 1] hkz3TailConstN3 (10,000 trials, L=2..16): viol={}, min_margin={:+.6}", viol_tail, min_margin_tail);
    println!("[Audit 2] hkz3AdjConstN3  (10,000 trials, L=2..16): viol={}, min_margin={:+.6}", viol_adj, min_margin_adj);

    // Audit 3: vor2dCert16N3 (10,000 adversarial Antitone HKZ-3 sequences, L=1..16)
    let mut viol_vor = 0usize;
    let mut max_ratio_vor = 0.0f64;
    for tr in 0..trials {
        let l = 1 + (tr % 16); // L in 1..=16
        let mut t = vec![1.0f64; l];
        let mode = tr % 5;
        if l >= 2 && mode == 0 {
            // t_0 = t_1, suffix = reversed hkz3Seq(L-1) (exact secantSum maximizer!)
            let mut z = vec![0.0f64; l - 1];
            z[0] = 1.0;
            if l >= 3 { z[1] = 4.0 / 3.0; }
            for k in 2..(l - 1) { z[k] = (2.0 * z[k - 1] * z[k - 2]).sqrt(); }
            z.reverse();
            t[0] = z[0];
            for i in 1..l { t[i] = z[i - 1]; }
        } else if l >= 2 && mode == 1 {
            // Pure reversed hkz3Seq(L)
            let mut z = vec![0.0f64; l];
            z[0] = 1.0; z[1] = 4.0 / 3.0;
            for k in 2..l { z[k] = (2.0 * z[k - 1] * z[k - 2]).sqrt(); }
            z.reverse();
            t = z;
        } else if l >= 2 && mode == 2 {
            // Geometric r = 2^(-1/3)
            let r = 2.0f64.powf(-1.0 / 3.0);
            for i in 0..l { t[i] = r.powi(i as i32); }
        } else {
            for i in 1..l {
                let mut lb = 0.75 * t[i - 1];
                if i >= 2 { lb = lb.max(0.5 * t[i - 2] * t[i - 2] / t[i - 1]); }
                let ub = t[i - 1];
                t[i] = if ub <= lb { lb } else { lb + (ub - lb) * rng.f64() };
            }
        }
        let dp = dp_vor(&t);
        let prod: f64 = t.iter().product();
        let ratio = (dp.powi(l as i32) / prod) / VOR2D_CERT16_N3[l];
        if ratio > 1.0 + 1e-12 { viol_vor += 1; }
        if ratio > max_ratio_vor { max_ratio_vor = ratio; }
    }
    println!("[Audit 3] vor2dCert16N3   (10,000 trials, L=1..16): viol={}, max_ratio={:.6}", viol_vor, max_ratio_vor);

    // Audit 4: voronoi2_aniso_block_bound (10,000 random Gauss-reduced 2D blocks & 1D/2D subspaces)
    let mut viol_aniso = 0usize;
    let mut max_ratio_aniso = 0.0f64;
    for _ in 0..trials {
        let t0 = 0.5 + 2.0 * rng.f64();
        let t1 = t0 * (0.75 + 0.25 * rng.f64());
        let mu_min = (1.0 - t1 / t0).max(0.0).sqrt();
        let mu_abs = mu_min + (0.5 - mu_min) * rng.f64();
        let mu = if rng.f64() < 0.5 { mu_abs } else { -mu_abs };
        let alpha = 0.1 + 0.9 * rng.f64();
        let a2 = alpha * alpha;
        // Random unit direction e_1 in R^2 (p0 = cos^2 theta, p1 = sin^2 theta) or scaled by s in [0,1]
        let theta = std::f64::consts::TAU * rng.f64();
        let scale_e = rng.f64(); // norm of projection of e_1 onto span(g0, g1)
        let e0 = scale_e * theta.cos();
        let e1 = scale_e * theta.sin();
        let p0 = e0 * e0;
        let p1 = e1 * e1;
        let a0 = 4.0 * rng.f64() - 2.0;
        let a1 = 4.0 * rng.f64() - 2.0;
        // Exact 2D Voronoi rounding (search k0, k1 around nearest integer)
        let k1_0 = a1.round() as i64;
        let mut best_r2 = 1e30f64;
        let mut best_lhs = 1e30f64;
        for dk1 in -2..=2 {
            let k1 = (k1_0 + dk1) as f64;
            let k0_0 = (a0 - k1 * mu).round() as i64;
            for dk0 in -2..=2 {
                let k0 = (k0_0 + dk0) as f64;
                let c0 = a0 - k0 - k1 * mu;
                let c1 = a1 - k1;
                let r2 = c0 * c0 * t0 + c1 * c1 * t1;
                if r2 < best_r2 {
                    best_r2 = r2;
                    let proj = c0 * t0.sqrt() * e0 + c1 * t1.sqrt() * e1;
                    best_lhs = 4.0 * (a2 * r2 + (1.0 - a2) * proj * proj);
                }
            }
        }
        let rhs = (a2 + (1.0 - a2) * (p0 + p1)) * phi2_ext(t0, t1);
        let ratio = best_lhs / rhs;
        if ratio > 1.0 + 1e-11 { viol_aniso += 1; }
        if ratio > max_ratio_aniso { max_ratio_aniso = ratio; }
    }
    println!("[Audit 4] voronoi2_aniso_block_bound (10,000 trials): viol={}, max_ratio={:.6}", viol_aniso, max_ratio_aniso);
}
