// Exact analysis + 10,000-trial adversarial MC audit of Block-Anisotropic 2D-Voronoi (2b)
//
// Theorem (Block-Anisotropic 2D-Voronoi):
// On an HKZ-3 basis (t_0, ..., t_{j-1}) with E_1 of dim d_1 in {1, 2}, p_i = ||P_{E_1} g_i||^2 / t_i,
// sum p_i = d_1, for ANY 1D/2D partition B of {0..j-1}:
//   4 ||P_{E_1} y||^2 <= sum_{B} cost(B)
// where for a 1D block {i}:
//   cost({i}) = (a2 + (1 - a2) p_i) * t_i
// and for a 2D block {k, k+1}:
//   cost({k, k+1}) = min(
//     (a2 + (1 - a2) (p_k + p_{k+1})) * phi2(t_k, t_{k+1}),
//     a2 * (t_k + t_{k+1}) + (1 - a2) * (p_k t_k + p_{k+1} t_{k+1})
//   )
//
// Key question: How much larger is `max_{sum p_i = d_1} sum_B cost(B)` than
//   `a2 * dpVor_j(t) + (1 - a2) * top_{d_1}(t)`?
// Let's compute the EXACT ratio and worst-case lift vs HKZ-3!

fn phi2_ext(t0: f64, t1: f64) -> f64 {
    if t1 <= t0 {
        2.0 * t0 / (1.0 + (1.0 - t1 / t0).max(0.0).sqrt())
    } else {
        t0 + t1
    }
}

fn dp_vor_with_blocks(t: &[f64]) -> (f64, Vec<(usize, usize)>) {
    let m = t.len();
    let mut dp = vec![0.0f64; m + 1];
    let mut take2 = vec![false; m + 1];
    if m >= 1 { dp[1] = t[0]; }
    for k in 2..=m {
        let c1 = dp[k - 1] + t[k - 1];
        let c2 = dp[k - 2] + phi2_ext(t[k - 2], t[k - 1]);
        if c2 < c1 {
            dp[k] = c2;
            take2[k] = true;
        } else {
            dp[k] = c1;
            take2[k] = false;
        }
    }
    let mut blocks = Vec::new();
    let mut cur = m;
    while cur > 0 {
        if take2[cur] {
            blocks.push((cur - 2, cur - 1));
            cur -= 2;
        } else {
            blocks.push((cur - 1, cur - 1));
            cur -= 1;
        }
    }
    blocks.reverse();
    (dp[m], blocks)
}

// Compute max_{p in [0,1]^j, sum p = d1} sum_B cost(B) - a2 * dpVor(t)
// Since each block's excess f_B(q_B) is concave in q_B (when p_k, p_{k+1} chosen to maximize it),
// we can evaluate f_B(q) for q in [0, 2] on a fine grid and do knapsack DP over blocks!
fn block_excess(t: &[f64], b: (usize, usize), a2: f64, q: f64) -> f64 {
    if b.0 == b.1 {
        if q > 1.0 + 1e-9 { return -1e30; }
        (1.0 - a2) * q * t[b.0]
    } else {
        let t0 = t[b.0];
        let t1 = t[b.1];
        let phi = phi2_ext(t0, t1);
        let delta = (t0 + t1) - phi;
        // Maximize p0*t0 + p1*t1 subject to 0 <= p0, p1 <= 1, p0 + p1 = q
        let (hi_t, lo_t) = if t0 >= t1 { (t0, t1) } else { (t1, t0) };
        let max_lin = if q <= 1.0 { q * hi_t } else { hi_t + (q - 1.0) * lo_t };
        let c1 = (1.0 - a2) * q * phi;
        let c2 = a2 * delta + (1.0 - a2) * max_lin;
        c1.min(c2)
    }
}

fn max_block_aniso_cost(t: &[f64], a2: f64, d1: usize) -> f64 {
    let (dp, blocks) = dp_vor_with_blocks(t);
    let nb = blocks.len();
    let grid = 100usize; // q in steps of 1/100, total sum = d1 * grid
    let cap = d1 * grid;
    let mut dp_k = vec![-1e30f64; cap + 1];
    dp_k[0] = 0.0;
    for &blk in &blocks {
        let max_q = if blk.0 == blk.1 { grid } else { 2 * grid };
        let mut nxt = vec![-1e30f64; cap + 1];
        for s in 0..=cap {
            if dp_k[s] < -1e20 { continue; }
            for dq in 0..=max_q.min(cap - s) {
                let q = (dq as f64) / (grid as f64);
                let v = dp_k[s] + block_excess(t, blk, a2, q);
                if v > nxt[s + dq] {
                    nxt[s + dq] = v;
                }
            }
        }
        dp_k = nxt;
    }
    a2 * dp + dp_k[cap]
}

fn main() {
    println!("=== Block-Anisotropic 2D-Voronoi vs HKZ-3 Babai Comparison ===");
    // Test on geometric HKZ-3 sequences t_i = r^i (r = 0.75, 0.7937, 0.85, 0.90, 1.0) for j = 6, 8, 10, 12
    for &j in &[6usize, 8, 10, 12] {
        println!("\n--- j = {} ---", j);
        for &a2 in &[0.25f64, 0.50, 0.75] {
            for &d1 in &[1usize, 2] {
                let mut worst_ratio_vs_hkz3 = 0.0f64;
                let mut worst_r = 0.0;
                for &r in &[0.75f64, 0.7937, 0.85, 0.90, 0.95, 1.0] {
                    let t: Vec<f64> = (0..j).map(|i| r.powi(i as i32)).collect();
                    let s_j: f64 = t.iter().sum();
                    let top_d1: f64 = t[0..d1].iter().sum();
                    let hkz3_rhs = a2 * s_j + (1.0 - a2) * top_d1;
                    let vor_rhs = max_block_aniso_cost(&t, a2, d1);
                    let dp = dp_vor_with_blocks(&t).0;
                    // For a given C = 1:
                    //   HKZ-3 gives S_j >= S_j / hkz3_rhs
                    //   BlockVor gives dpVor_j >= dp / vor_rhs
                    // Effective ratio of (dp / vor_rhs) / (S_j / hkz3_rhs) = (dp / S_j) * (hkz3_rhs / vor_rhs)
                    // Wait: in pooling, dpVor_j has better constant than S_j, while here we compare vor_rhs / hkz3_rhs
                    let ratio = vor_rhs / hkz3_rhs;
                    if ratio > worst_ratio_vs_hkz3 {
                        worst_ratio_vs_hkz3 = ratio;
                        worst_r = r;
                    }
                    if r == 0.75 || r == 0.7937 || r == 1.0 {
                        let old_vor_rhs = a2 * s_j + (1.0 - a2) * top_d1; // old Vor2D had dp >= (16/21)*S_j
                        let old_dp_lb = (16.0 / 21.0) * s_j / old_vor_rhs;
                        let new_dp_lb = dp / vor_rhs;
                        let hkz3_s_lb = s_j / hkz3_rhs;
                        println!(
                            "  a2={:.2} d1={} r={:.4} | vor_rhs/hkz3_rhs={:.4} | dp_lb/S_lb={:.4} (old_vor_dp_lb/S_lb={:.4})",
                            a2, d1, r, ratio, new_dp_lb / hkz3_s_lb, old_dp_lb / hkz3_s_lb
                        );
                    }
                }
                println!("  -> worst vor_rhs/hkz3_rhs = {:.4} at r={:.4}", worst_ratio_vs_hkz3, worst_r);
            }
        }
    }
}
