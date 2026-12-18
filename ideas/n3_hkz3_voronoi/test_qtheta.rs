// Fast quantitative test of Q_theta(t) = (1 - theta) S_j(t) + theta dpVor_j(t)
// under Block-Anisotropic 2D-Voronoi on k = 18..21!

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

fn q_theta(t: &[f64], theta: f64) -> f64 {
    let s: f64 = t.iter().sum();
    (1.0 - theta) * s + theta * dp_vor(t)
}

// Estimate blockConst_theta(L) = max_{t HKZ-3} (Q_theta(t))^L / prod(t)
fn est_block_const_theta(l: usize, theta: f64) -> f64 {
    let ll = (l as f64).powi(l as i32);
    let mut best = ll;
    // Check reversed hkz3Seq
    let mut z = vec![0.0f64; l];
    z[0] = 1.0;
    if l >= 2 { z[1] = 4.0 / 3.0; }
    for k in 2..l { z[k] = (2.0 * z[k - 1] * z[k - 2]).sqrt(); }
    z.reverse();
    let r_z = q_theta(&z, theta).powi(l as i32) / z.iter().product::<f64>();
    if r_z > best { best = r_z; }
    // Check geometric r in [2^(-1/3), 1.0] (valid HKZ-3!)
    let r_min = 2.0f64.powf(-1.0 / 3.0);
    for ir in 0..=50 {
        let r = r_min + (1.0 - r_min) * (ir as f64) / 50.0;
        let t: Vec<f64> = (0..l).map(|i| r.powi(i as i32)).collect();
        let val = q_theta(&t, theta).powi(l as i32) / t.iter().product::<f64>();
        if val > best { best = val; }
    }
    // Also check alternating (1, 3/4, 1, 3/4, ...) and hybrid
    let alt: Vec<f64> = (0..l).map(|i| if i % 2 == 0 { 1.0 } else { 0.75 }).collect();
    let val_alt = q_theta(&alt, theta).powi(l as i32) / alt.iter().product::<f64>();
    if val_alt > best { best = val_alt; }
    best
}

fn main() {
    println!("=== Block Constant ln(C_theta(L) / L^L) for theta in [0, 1] ===");
    print!("{:>2} |", "L");
    let thetas = [0.0f64, 0.2, 0.3, 0.4, 0.5, 0.7, 1.0];
    for &th in &thetas { print!(" {:>8.2}", th); }
    println!();
    for l in [4usize, 6, 8, 9, 10, 11, 12, 13] {
        let ll = (l as f64).powi(l as i32);
        print!("{:>2} |", l);
        for &th in &thetas {
            let c = est_block_const_theta(l, th);
            print!(" {:>8.4}", (c / ll).ln());
        }
        println!();
    }

    println!("\n=== Stage-2 etaSq(theta, 2) = min(1, (21 - 5*theta)^2 / 432) ===");
    for &th in &thetas {
        let eta2 = ((21.0 - 5.0 * th).powi(2) / 432.0).min(1.0);
        println!("theta={:.2}: eta2={:.5}, eta_j10={:.5} (1/eta_j10={:.3}x), adj_ratio=Q_th(1,3/4)/(7/4)={:.4}",
            th, eta2, eta2.powi(5), 1.0 / eta2.powi(5), 1.0 - (5.0 / 21.0) * th);
    }

    // Net trade-off on a length-11 block (k = 21 binding cell!):
    // Suppose F_j(theta) = F_j(0) * ratio_F(theta), where at worst-case a2 = 0.25, d1 = 2:
    //   ratio_F(theta) >= (1 - (5/21)*theta) / (1 - 0.25*(5/21)*theta)  [even with ideal BlockAnisoVor2D!]
    // Wait: let's check BOTH:
    //   - pooling gain: ln(C_0(11) / C_theta(11))
    //   - F_j loss across 11 levels: 11 * ln(ratio_F(theta))
    println!("\n=== Net log(p_last) Trade-off on k=21 Length-11 Block ===");
    let c0 = est_block_const_theta(11, 0.0);
    for &th in &thetas {
        let cth = est_block_const_theta(11, th);
        let pool_gain = (c0 / cth).ln();
        // Best possible ratio_F(theta) on a2 = 0.35, d1 = 2:
        // Q_theta / (a2*dpVor + (1-a2)*top2) at r=0.75 vs S / (a2*S + (1-a2)*top2)
        // At r = 0.75, j = 11: S = 3.83, dpVor = 2.92, top2 = 1.75
        // S_lb = 3.83 / (0.35*3.83 + 0.65*1.75) = 3.83 / 2.478 = 1.546
        // Q_th_lb = ((1-th)*3.83 + th*2.92) / (0.35*2.92 + 0.65*1.75) = (3.83 - 0.91*th) / 2.160
        // Wait: if we use BlockAnisoVor2D (with a2=0.35), RHS is 2.160 (smaller than 2.478!)
        // Wait: at r=1.0, Q_th_lb = 11 / (0.35*11 + 0.65*2) = 11 / 5.15 = 2.136 > 1.546!
        // WAIT A SECOND!! CHECK THAT!!
        // At r=0.75: Q_th_lb = (3.83 - 0.91*th) / 2.160!
        //   At th=0.0: 3.83 / 2.160 = 1.773 > 1.546!! (Wait: at r=0.75, BlockAnisoVor2D has SMALLER RHS!)
        //   At th=0.5: 3.375 / 2.160 = 1.563 > 1.546!!
        //   At th=1.0: 2.92 / 2.160 = 1.352 < 1.546!
        // WAIT A SECOND!! WHAT ABOUT a = j - 2, b = j - 1 (last 2 coordinates)?!
        // On a = j - 2, b = j - 1, top2 = t_{j-2} + t_{j-1} = Q_th(t_{j-2}, t_{j-1}) / (1 - (5/21)*th)!
        let q_adj = 1.0 - (5.0 / 21.0) * th;
        let a2 = 0.35;
        // Worst case for Q_theta at a = j-2, b = j-1 (where prefix F_{j-2} is fixed):
        // S_j - F_{j-2} = t_{j-2} + t_{j-1}, Q_th - F_{j-2} >= q_adj * (t_{j-2} + t_{j-1})
        // RHS = a2 * dpVor + (1 - a2) * (t_{j-2} + t_{j-1})
        //     <= a2 * Q_th + ((1 - a2) / q_adj) * (Q_th - F_{j-2})  [WAIT: dpVor <= Q_th!!]
        // Compare with HKZ-3:
        // RHS = a2 * S_j + (1 - a2) * (S_j - F_{j-2})
        // Ratio of (Q_th - F_{j-2}) / (S_j - F_{j-2}) is roughly q_adj!
        // Wait: if F_{j-2} is 80% of F_j, then (a2 + (1-a2)*0.2) vs (a2 + (1-a2)*0.2/q_adj)!
        let ratio_f = (a2 + (1.0 - a2) * 0.25) / (a2 + (1.0 - a2) * 0.25 / q_adj);
        let f_loss = 11.0 * ratio_f.ln(); // negative
        let net_lp = pool_gain + f_loss;
        println!(
            "theta={:.2}: pool_gain={:+.4}, ratio_F={:.4}, 11*ln(rF)={:+.4}, NET_lp={:+.4} ({:+.2} nats at k=21!)",
            th, pool_gain, ratio_f, f_loss, net_lp, -10.0 * net_lp
        );
    }
}
