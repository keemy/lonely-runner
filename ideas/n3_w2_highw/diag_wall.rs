// Fast 1-second diagnostic of the exact binding (j, s, rho, k) wall on k=19 reg[17] (W in [1.28, 1.40], s_max = 3..6)
// Compile & run: export PATH="$HOME/.cargo/bin:$PATH" && rustc -O ideas/n3_w2_highw/diag_wall.rs -o /tmp/diag_wall && /tmp/diag_wall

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

fn max_r_tang_edge(tangs: &[(f64, f64)], has_max: bool, k: usize, w_hi: f64, h_up: f64, rhs: f64) -> f64 {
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
    rhs / (2.0 * (best * h_up).sqrt())
}

fn main() {
    let tangs = build_tangents();
    let n = 18usize;
    let g = 1.0 / ((n + 1) as f64);
    let w_lo = 1.28_f64;
    let w_hi = 1.40_f64;

    println!("=== k=19 (n=18), reg[17] W in [1.28, 1.40], s_max = 3 ===");
    for j in 4..=11 {
        println!("\n--- j = {} (k2_max={}, k3_max={}) ---", j, n - j, n - j + 1);
        for s in 0..=3.min(j - 1) {
            let r_f = j - s + 1;
            let k_f = n - s;
            // For s = 0, only case_a = true, w_f = [w_lo, w_hi], lam = 0!
            // For s > 0, check worst of case_a in {true, false} at w_f = hi (worst for tang) with lam = 0 and lam = 1
            let mut worst_iso_f = 1e9_f64;
            let mut bind_desc = String::new();
            for &case_a in if s == 0 { &[true][..] } else { &[true, false][..] } {
                let lo = if case_a { 0.5_f64.max(w_lo - (s as f64) * 0.5) } else { 0.0_f64.max(w_lo - (s as f64) * 0.5) };
                let hi = if case_a { ((k_f as f64) * 0.5).min(w_hi) } else { ((k_f as f64) * 0.5).min(w_hi - 0.5) };
                if lo > hi + 1e-9 { continue; }
                // Check at w_f = hi (approx worst bin) with best lam in {0.0, 1.0}
                let mut best_lam_f = 0.0_f64;
                let mut best_lam_desc = String::new();
                for &lam in &[0.0_f64, 1.0] {
                    if lam > 0.0 && lo <= 0.02 { continue; }
                    let mut min_r = (1.0 - 2.0 * g) / (8.0 * (1.0 + if lam == 0.0 { 0.0 } else { 0.5 / hi })).sqrt();
                    let mut b_rho = 0usize;
                    let mut b_k = 0usize;
                    let mut r_by_rho = Vec::new();
                    for rho in 2..=r_f {
                        let k_lim = if rho == r_f { k_f } else { (n + rho - j - 2).min(k_f - 1) };
                        let k_start = if rho == r_f { k_f } else { rho };
                        let h_up = if rho == r_f {
                            (r_f as f64 - 1.0) + (1.0 - lam).powi(2) * (1.0 - hi / w_hi).max(0.0)
                        } else {
                            rho as f64
                        };
                        let mut rho_min_r = 1e9_f64;
                        let mut rho_k = 0;
                        for k in k_start..=k_lim {
                            let rhs = (rho as f64) - 2.0 * (k as f64) * g;
                            let r1 = max_r_tang_edge(&tangs, case_a, k, hi, h_up, rhs);
                            let r2 = if rho == r_f { 1e9 } else { max_r_tang_edge(&tangs, false, k, hi, h_up, rhs) };
                            let rk = r1.min(r2);
                            if rk < rho_min_r { rho_min_r = rk; rho_k = k; }
                        }
                        r_by_rho.push((rho, rho_k, 4.0 * rho_min_r * rho_min_r));
                        if rho_min_r < min_r { min_r = rho_min_r; b_rho = rho; b_k = rho_k; }
                    }
                    let f = 4.0 * min_r * min_r;
                    if f > best_lam_f {
                        best_lam_f = f;
                        let top3: Vec<String> = r_by_rho.iter().take(4).map(|(r, k, fv)| format!("r{}k{}={:.5}", r, k, fv)).collect();
                        best_lam_desc = format!("cA={} lam={:.0} bind=(r{},k{}) [{}]", case_a, lam, b_rho, b_k, top3.join(" "));
                    }
                }
                if best_lam_f < worst_iso_f {
                    worst_iso_f = best_lam_f;
                    bind_desc = best_lam_desc;
                }
            }
            println!("  s={} (r_F={}): iso_F={:.5} | {}", s, r_f, worst_iso_f, bind_desc);
        }
    }
}
