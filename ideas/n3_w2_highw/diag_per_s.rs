// 1-second diagnostic: print row_f(j, s) for s=0..3 and exact binding (k_g, case_a, c_lo, c_hi, r1_sq, r2_sq)
// on k=19 (n=18), reg[17] W in [1.28, 1.40], j=5..11!
// Compile & run: export PATH="$HOME/.cargo/bin:$PATH" && rustc -O ideas/n3_w2_highw/diag_per_s.rs -o /tmp/diag_per_s && /tmp/diag_per_s

fn speed_weight_quartic(t: f64) -> f64 { 1.0 + t }
fn rpp_w_quartic(t: f64) -> f64 { t.powi(8) / (1.0 + t) }

fn build_tangents() -> Vec<(f64, f64)> {
    let mut out = Vec::new();
    for i in 1..=30 {
        let t = 0.25 + 0.75 * (i as f64) / 30.0;
        let w = rpp_w_quartic(t);
        let q = speed_weight_quartic(t);
        let wp = t.powi(7) * (8.0 + 7.0 * t) / ((1.0 + t) * (1.0 + t));
        let b = 1.0 / wp;
        let a = q - b * w;
        out.push((a, b));
    }
    out
}

fn max_rsq_tang(tangs: &[(f64, f64)], has_max: bool, k: usize, w_hi: f64, h_up: f64, rhs: f64) -> f64 {
    if k == 0 || h_up <= 0.0 { return 1e9; }
    if rhs <= 0.0 { return 0.0; }
    let w_eff = w_hi.min((k as f64) * 0.5);
    let mut best = 2.0 * (k as f64);
    if has_max {
        if k == 1 { best = 2.0; }
        else {
            let rem_k = (k - 1) as f64;
            let rem_w = (w_eff - 0.5).max(0.0);
            for &(a, b) in tangs {
                let qsum = 2.0 + a * rem_k + b * rem_w;
                if qsum < best { best = qsum; }
            }
        }
    } else {
        for &(a, b) in tangs {
            let qsum = a * (k as f64) + b * w_eff;
            if qsum < best { best = qsum; }
        }
    }
    (rhs * rhs) / (4.0 * best * h_up)
}

fn hkz3_tail(l: usize) -> f64 {
    match l { 0 => 0.0, 1 => 1.0, 2 => 7.0/4.0, 3 => 29.0/12.0, _ => 1.0 + 0.75 * hkz3_tail(l - 1) }
}
fn hkz3_adj(l: usize) -> f64 {
    match l { 0 | 1 => 0.0, 2 => 1.0, 3 => 4.0/3.0, _ => 1.0 + (3.0/7.0) * (hkz3_tail(l - 1) - 1.0) }
}
fn lift_aniso1(j: usize, c1: f64, a2: f64, prev_fs: &[f64]) -> f64 {
    let om = 1.0 - a2;
    let mut best = c1 / (a2 + om / hkz3_tail(j));
    for a in 1..j {
        let fa = prev_fs.get(a - 1).copied().unwrap_or(0.0);
        let ct = hkz3_tail(j - a);
        let v = (c1 + (om / ct) * fa) / (a2 + om / ct);
        if v < best { best = v; }
    }
    best
}
fn lift_aniso2(j: usize, c2: f64, a2: f64, prev_fs: &[f64]) -> f64 {
    let om = 1.0 - a2;
    let mut best = 1e30_f64;
    for a in 0..j {
        let fa = if a == 0 { 0.0 } else { prev_fs.get(a - 1).copied().unwrap_or(0.0) };
        for b in (a + 1)..j {
            let v = if b == a + 1 {
                let ca = hkz3_adj(j - a);
                (c2 + (om / ca) * fa) / (a2 + om / ca)
            } else {
                let fb = prev_fs.get(b - 1).copied().unwrap_or(0.0);
                let ca = hkz3_tail(b - a);
                let cb = hkz3_tail(j - b);
                if cb <= ca { (c2 + om * (fa / ca + fb * (1.0 / cb - 1.0 / ca))) / (a2 + om / cb) }
                else { (c2 + (om / ca) * fa) / (a2 + om / ca) }
            };
            if v < best { best = v; }
        }
    }
    best
}

fn main() {
    let tangs = build_tangents();
    let n = 18usize;
    let g = 1.0 / ((n + 1) as f64);
    let rsq_cap = (1.0 - 2.0 * g).powi(2) / 8.0;
    let w_lo = 1.28_f64;
    let w_hi = 1.40_f64;
    let prev_fs = vec![0.00035, 0.00183, 0.00452, 0.00620, 0.01335, 0.02025, 0.02982, 0.03889, 0.04482, 0.06044, 0.07338];

    // Check j=6, s=0, k_g=12 across ALL W_{G_*} bins for case_a=false
    for &(j, k_g) in &[(6usize, 12usize), (7, 11), (8, 10), (9, 9), (10, 8), (11, 7)] {
        println!("\n=== j={}, s=0, k_g={} (W in [1.28, 1.40]) ===", j, k_g);
        let pts = [0.0_f64, 1e-5, 1e-4, 5e-4, 2e-3, 8e-3, 0.025, 0.06, 0.15, 0.35, 0.60, 0.90];
        for w in pts.windows(2) {
            let (c_lo, c_hi) = (w[0], w[1]);
            // Case B (k_0 not in G_*): test lam = 0 (d1=2), lam = 0.5 (d1=2), lam = 1.0 (d1=1)
            let mut best_f = 0.0_f64;
            let mut best_desc = String::new();
            for &(lam, d1) in &[(0.0_f64, 2usize), (0.4, 2), (0.7, 2), (1.0, 1)] {
                if lam > 0.0 && c_lo <= 1e-9 { continue; }
                let h_g = 1.0 + (1.0 - lam).powi(2) * (1.0 - c_lo / w_hi).max(0.0);
                let r1 = rsq_cap.min(max_rsq_tang(&tangs, false, k_g, c_hi, h_g, 2.0 - 2.0 * (k_g as f64) * g));
                let r2 = if lam == 0.0 { rsq_cap } else { rsq_cap / (1.0 + lam * lam * 0.5 / c_lo) };
                // Also check superset rho=3 (k_a=1, k_tot=k_g+1) and non-superset rho=2 (k_a=1..=max_sd1)
                let a2 = (r1 / r2).min(1.0).max(0.02);
                let r1_eff = r1.min(a2 * r2);
                let f = if d1 == 1 { lift_aniso1(j, 4.0 * r1_eff, a2, &prev_fs) }
                        else { lift_aniso2(j, 4.0 * r1_eff, a2, &prev_fs) };
                if f > best_f {
                    best_f = f;
                    best_desc = format!("lam={:.1} d1={} 4r1={:.5} 4r2={:.5} a2={:.3}", lam, d1, 4.0*r1_eff, 4.0*r2, a2);
                }
            }
            println!("  cB [{:.5},{:.5}]: F={:.5} ({})", c_lo, c_hi, best_f, best_desc);
        }
    }
    let _ = w_lo;
}
