// 0.5-second diagnostic: print the EXACT bottleneck (s, main vs r2_cov, k_g, case_a, bin, r1_sq, r2_sq, a2)
// at j = 4..11 on k = 19, reg[17] ([1.28, 1.40]), s_max = 3!
// Compile & run: export PATH="$HOME/.cargo/bin:$PATH" && rustc -O ideas/n3_w2_highw/diag_exact.rs -o /tmp/diag_exact && /tmp/diag_exact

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

fn lift_aniso1(j: usize, c1: f64, a2: f64, prev_fs: &[f64]) -> (f64, usize) {
    let om = 1.0 - a2;
    let mut best = c1 / (a2 + om / hkz3_tail(j));
    let mut ba = 0;
    for a in 1..j {
        let fa = prev_fs.get(a - 1).copied().unwrap_or(0.0);
        let ct = hkz3_tail(j - a);
        let v = (c1 + (om / ct) * fa) / (a2 + om / ct);
        if v < best { best = v; ba = a; }
    }
    (best, ba)
}

fn lift_aniso2(j: usize, c2: f64, a2: f64, prev_fs: &[f64]) -> (f64, usize, usize) {
    let om = 1.0 - a2;
    let mut best = 1e30_f64;
    let mut ba = 0;
    let mut bb = 1;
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
                if cb <= ca {
                    (c2 + om * (fa / ca + fb * (1.0 / cb - 1.0 / ca))) / (a2 + om / cb)
                } else {
                    (c2 + (om / ca) * fa) / (a2 + om / ca)
                }
            };
            if v < best { best = v; ba = a; bb = b; }
        }
    }
    (best, ba, bb)
}

fn main() {
    let tangs = build_tangents();
    let n = 18usize;
    let g = 1.0 / ((n + 1) as f64);
    let w_hi = 1.40_f64;
    let prev_fs = vec![0.00035, 0.00183, 0.00412, 0.00539, 0.01245, 0.01874, 0.02856, 0.03881, 0.04482, 0.06044, 0.07337];

    // Inspect j = 6, s = 0, k_g = 12, case_a = false, c_lo = 0.0, c_hi = 0.09
    let j = 6usize;
    let k_g = 12usize;
    let r1_sq = max_rsq_tang(&tangs, false, k_g, 0.09, 2.0, 2.0 - 2.0 * (k_g as f64) * g);
    println!("j=6, k_g=12, cA=false, w in [0, 0.09], lam=0:");
    println!("  4*r1_sq = {:.5}", 4.0 * r1_sq);
    for &a2 in &[0.05_f64, 0.10, 0.20, 0.40, 0.60, 0.80, 1.0] {
        let (v, a, b) = lift_aniso2(j, 4.0 * r1_sq, a2, &prev_fs);
        println!("  a2={:.2}: lift_aniso2 = {:.5} (binding pair a={}, b={}, F_a={:.5}, F_b={:.5})",
            a2, v, a, b,
            if a == 0 { 0.0 } else { prev_fs[a - 1] },
            prev_fs[b - 1]);
    }

    // Also inspect j = 6, k_g = 12, case_a = true, c_lo = 0.5, c_hi = 0.6, lam = 1
    let r1_sq_a = max_rsq_tang(&tangs, true, k_g, 0.6, 1.0, 2.0 - 2.0 * (k_g as f64) * g);
    println!("\nj=6, k_g=12, cA=true, w in [0.5, 0.6], lam=1:");
    println!("  4*r1_sq = {:.5}", 4.0 * r1_sq_a);
    for &a2 in &[0.05_f64, 0.10, 0.20, 0.40, 0.60, 0.80, 1.0] {
        let (v, a) = lift_aniso1(j, 4.0 * r1_sq_a, a2, &prev_fs);
        println!("  a2={:.2}: lift_aniso1 = {:.5} (binding idx a={}, F_a={:.5})",
            a2, v, a, if a == 0 { 0.0 } else { prev_fs[a - 1] });
    }
}
