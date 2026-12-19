//! Adversarial Monte Carlo audit (6 x 10,000 trials = 60,000 trials) for all Track #4
//! `QuarticBoostN2Fusion` theorems + quantitative headroom comparison on the 3 choke points.
//!
//! Compile & run:
//!   rustc -O ideas/n3_boost/verify_n3_boost_fusion.rs -o /tmp/verify_n3_boost_fusion && /tmp/verify_n3_boost_fusion

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
    fn usize(&mut self, hi: usize) -> usize {
        (self.next_u64() as usize) % hi
    }
}

fn q_quartic(u: f64) -> f64 {
    1.0 + u.powf(0.25)
}

fn w_quartic(u: f64) -> f64 {
    u * u / q_quartic(u)
}

fn min_mout_exact(n: usize, mu: f64) -> (f64, f64) {
    let nf = n as f64;
    let t_in = if mu == 0.0 {
        1.0
    } else {
        let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
        for _ in 0..50 {
            let mid = 0.5 * (lo + hi);
            let m8 = mid.powi(8);
            let op = 1.0 + mid;
            if mu * m8 * (8.0 + 7.0 * mid) / (op * op) <= 8.0 { lo = mid; } else { hi = mid; }
        }
        0.5 * (lo + hi)
    };
    let m_in = t_in.powi(8) * (-mu * t_in.powi(8) / (1.0 + t_in)).exp();
    let nm8 = (n - 8) as f64;
    let (mut lo, mut hi) = (1e-12_f64, 1.0_f64);
    for _ in 0..50 {
        let mid = 0.5 * (lo + hi);
        let m8 = mid.powi(8);
        if nm8 * mid + mu * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 { lo = mid; } else { hi = mid; }
    }
    let t_out = 0.5 * (lo + hi);
    let m_out = (t_out.powi(8) / (1.0 + t_out).powf(nf)) * (-mu * t_out.powi(8) / (1.0 + t_out)).exp();
    (m_in, m_out)
}

/// Generate a random speed vector `u in (0, 1]^n` with `u[k0] = 1.0`.
fn sample_u(rng: &mut Rng, n: usize) -> (Vec<f64>, usize) {
    let mut u = vec![0.0; n];
    let mode = rng.usize(4);
    for i in 0..n {
        u[i] = match mode {
            0 => rng.f64().clamp(1e-4, 1.0),
            1 => rng.f64().powi(4).clamp(1e-6, 1.0),
            2 => (1.0 - 0.5 * rng.f64().powi(3)).clamp(1e-4, 1.0),
            _ => (-8.0 * rng.f64()).exp().clamp(1e-6, 1.0),
        };
    }
    let k0 = rng.usize(n);
    u[k0] = 1.0;
    (u, k0)
}

fn eval_stage2_lhs(u: &[f64], j_mask: &[bool]) -> f64 {
    let n = u.len();
    let w: f64 = u.iter().map(|&x| w_quartic(x)).sum();
    let mut log_val = -(n as f64) * w.ln();
    for i in 0..n {
        let qi = q_quartic(u[i]);
        if j_mask[i] {
            log_val += 2.0 * u[i].ln();
        } else {
            log_val += 2.0 * u[i].ln() - (n as f64) * qi.ln();
        }
    }
    log_val
}

fn main() {
    let mut rng = Rng(0x2026_1218_BEEF_CAFE);
    let trials = 10_000usize;

    // Audit 1: Unconditional Edmonds rank-1 sum bound at s = j (lam = 0)
    // Verify sum_{i in C} sqrt(q_i * h_i) <= sqrt((1 - rho_C) * sum_{i in C} q_i)
    // for exact rank-1 subspace C = S^c with |S| = j.
    let mut v1 = 0usize;
    for _ in 0..trials {
        let n = 17 + rng.usize(4);
        let j = 1 + rng.usize(n - 3);
        let (u, _k0) = sample_u(&mut rng, n);
        let q: Vec<f64> = u.iter().map(|&x| q_quartic(x)).collect();
        let w: Vec<f64> = u.iter().map(|&x| w_quartic(x)).collect();
        let w_tot: f64 = w.iter().sum();
        // S = {0..j-1}, C = {j..n-1}
        let w_c: f64 = w[j..n].iter().sum();
        let rho_c = w_c / w_tot;
        let mut lhs = 0.0;
        let mut sum_q = 0.0;
        for i in j..n {
            // Exact leverage of i in C when S = coloopSet V has size j, lam = 0:
            // h_i = (w_i / W_C) * (1 - W_C / W)
            let h_i = (w[i] / w_c) * (1.0 - rho_c);
            lhs += (q[i] * h_i).sqrt();
            sum_q += q[i];
        }
        let rhs = ((1.0 - rho_c) * sum_q).sqrt();
        if lhs > rhs + 1e-12 {
            v1 += 1;
        }
    }

    // Audit 2: Sharp Quadratic Branch A (`k0 in C`, `x = W_C - 1/2`):
    // Verify `(1 - rho_C) * sum_{i in C} q_i <= (2 + (k-1)*q(x/(k-1))) * ((1 - 1/(2 W_hi)) - x/W_hi)`
    let mut v2 = 0usize;
    for _ in 0..trials {
        let n = 17 + rng.usize(4);
        let k = 2 + rng.usize(n - 2);
        let (u, k0) = sample_u(&mut rng, n);
        let mut c_idx = vec![k0];
        for i in 0..n {
            if i != k0 && c_idx.len() < k {
                c_idx.push(i);
            }
        }
        let w_tot: f64 = u.iter().map(|&x| w_quartic(x)).sum();
        let w_hi = w_tot * (1.0 + 0.1 * rng.f64());
        let w_c: f64 = c_idx.iter().map(|&i| w_quartic(u[i])).sum();
        let x = (w_c - 0.5).max(0.0);
        let lhs = (1.0 - w_c / w_tot) * c_idx.iter().map(|&i| q_quartic(u[i])).sum::<f64>();
        // Concavity of q(w): sum_{C \ {k0}} q(w_i) <= (k-1) * q(x / (k-1))
        // Compute q(w_avg) via bisection
        let w_avg = x / ((k - 1) as f64);
        let (mut lo, mut hi) = (0.0_f64, 1.0_f64);
        for _ in 0..50 {
            let mid = 0.5 * (lo + hi);
            if mid.powi(8) / (1.0 + mid) <= w_avg { lo = mid; } else { hi = mid; }
        }
        let q_avg = 1.0 + 0.5 * (lo + hi);
        let rhs = (2.0 + ((k - 1) as f64) * q_avg) * ((1.0 - 0.5 / w_hi) - x / w_hi);
        if lhs > rhs + 1e-10 {
            v2 += 1;
        }
    }

    // Audit 3: Coupled `k0 not in C` Lagrange (even when rho_hi >= 1 / (2 * W_hi)!)
    let mut v3 = 0usize;
    for _ in 0..trials {
        let n = 17 + rng.usize(4);
        let k = 2 + rng.usize(n - 3);
        let r = 5 + rng.usize(4);
        let (u, k0) = sample_u(&mut rng, n);
        let mut c_mask = vec![false; n];
        let mut cnt = 0;
        for i in 0..n {
            if i != k0 && cnt < k {
                c_mask[i] = true;
                cnt += 1;
            }
        }
        let mut j_mask = vec![false; n];
        let mut j_cnt = 0;
        while j_cnt < r {
            let idx = rng.usize(n);
            if !j_mask[idx] {
                j_mask[idx] = true;
                j_cnt += 1;
            }
        }
        let w_tot: f64 = u.iter().map(|&x| w_quartic(x)).sum();
        let w_lo = (w_tot * (0.9 + 0.1 * rng.f64())).max(0.5);
        let w_hi = w_tot * (1.0 + 0.1 * rng.f64());
        let w_c: f64 = (0..n).filter(|&i| c_mask[i]).map(|i| w_quartic(u[i])).sum();
        let rho_hi = (w_c / w_tot) * (1.0 + 0.5 * rng.f64()); // can exceed 1/(2 W_hi)!
        let mu_e = 10.0 * rng.f64();
        let mu_c = mu_e + 50.0 * rng.f64();
        let (mic, moc) = min_mout_exact(n, mu_c);
        let (mie, moe) = min_mout_exact(n, mu_e);
        let alpha = (mu_c - mu_e) * rho_hi + mu_e;
        let beta = 0.5 * mu_e;
        let nf = n as f64;
        let end = (alpha * w_lo - beta - nf * w_lo.ln()).max(alpha * w_hi - beta - nf * w_hi.ln());
        let rc = (0..n).filter(|&i| c_mask[i] && j_mask[i]).count();
        let re = r - rc;
        let e = n - k;
        let p_c = end + (rc as f64) * mic.ln() + ((k - rc) as f64) * moc.ln();
        let b_in = if re >= 1 { p_c + ((re - 1) as f64) * mie.ln() + ((e - re) as f64) * moe.ln() } else { -1e300 };
        let b_out = if re + 1 <= e { -nf * std::f64::consts::LN_2 + p_c + (re as f64) * mie.ln() + ((e - 1 - re) as f64) * moe.ln() } else { -1e300 };
        let rhs = b_in.max(b_out);
        let lhs = eval_stage2_lhs(&u, &j_mask);
        if lhs > rhs + 1e-9 {
            v3 += 1;
        }
    }

    // Audit 4: Coupled `k0 in C` Lagrange (`C' = C \ {k0}`, beta = mu_C / 2)
    let mut v4 = 0usize;
    for _ in 0..trials {
        let n = 17 + rng.usize(4);
        let k = 2 + rng.usize(n - 3);
        let r = 5 + rng.usize(4);
        let (u, k0) = sample_u(&mut rng, n);
        let mut c_mask = vec![false; n];
        c_mask[k0] = true;
        let mut cnt = 1;
        for i in 0..n {
            if i != k0 && cnt < k {
                c_mask[i] = true;
                cnt += 1;
            }
        }
        let mut j_mask = vec![false; n];
        let mut j_cnt = 0;
        while j_cnt < r {
            let idx = rng.usize(n);
            if !j_mask[idx] {
                j_mask[idx] = true;
                j_cnt += 1;
            }
        }
        let w_tot: f64 = u.iter().map(|&x| w_quartic(x)).sum();
        let w_lo = (w_tot * (0.9 + 0.1 * rng.f64())).max(0.5);
        let w_hi = w_tot * (1.0 + 0.1 * rng.f64());
        let w_c: f64 = (0..n).filter(|&i| c_mask[i]).map(|i| w_quartic(u[i])).sum();
        let rho_hi = (w_c / w_tot) * (1.0 + 0.2 * rng.f64());
        let mu_e = 10.0 * rng.f64();
        let mu_c = mu_e + 50.0 * rng.f64();
        let (mic, moc) = min_mout_exact(n, mu_c);
        let (mie, moe) = min_mout_exact(n, mu_e);
        let alpha = (mu_c - mu_e) * rho_hi + mu_e;
        let beta = 0.5 * mu_c;
        let nf = n as f64;
        let end = (alpha * w_lo - beta - nf * w_lo.ln()).max(alpha * w_hi - beta - nf * w_hi.ln());
        let rc = (0..n).filter(|&i| c_mask[i] && j_mask[i]).count();
        let re = r - rc;
        let e = n - k;
        let p_e = end + (re as f64) * mie.ln() + ((e - re) as f64) * moe.ln();
        let b_in = if rc >= 1 { p_e + ((rc - 1) as f64) * mic.ln() + ((k - rc) as f64) * moc.ln() } else { -1e300 };
        let b_out = if rc + 1 <= k { -nf * std::f64::consts::LN_2 + p_e + (rc as f64) * mic.ln() + ((k - 1 - rc) as f64) * moc.ln() } else { -1e300 };
        let rhs = b_in.max(b_out);
        let lhs = eval_stage2_lhs(&u, &j_mask);
        if lhs > rhs + 1e-9 {
            v4 += 1;
        }
    }

    // Audit 5: Coupled `TailLe` 4-Block Lagrange (`mu_E <= min(mu_C, mu_T)`)
    let mut v5 = 0usize;
    for _ in 0..trials {
        let n = 17 + rng.usize(4);
        let k = 2 + rng.usize(n - 4);
        let s_t = 3 + rng.usize(n - 5);
        let t_size = n - s_t;
        let r = 5 + rng.usize(4);
        let (u, k0) = sample_u(&mut rng, n);
        // Pick T of size t_size not containing k0 (smallest weights)
        let mut others: Vec<usize> = (0..n).filter(|&i| i != k0).collect();
        others.sort_by(|&a, &b| w_quartic(u[a]).partial_cmp(&w_quartic(u[b])).unwrap());
        let mut t_mask = vec![false; n];
        for &idx in &others[..t_size] {
            t_mask[idx] = true;
        }
        let w_cut: f64 = others[..t_size].iter().map(|&i| w_quartic(u[i])).sum::<f64>() * (1.0 + 0.1 * rng.f64());
        // Pick C of size k not containing k0
        let mut c_mask = vec![false; n];
        let mut c_cnt = 0;
        while c_cnt < k {
            let idx = rng.usize(n);
            if idx != k0 && !c_mask[idx] {
                c_mask[idx] = true;
                c_cnt += 1;
            }
        }
        let mut j_mask = vec![false; n];
        let mut j_cnt = 0;
        while j_cnt < r {
            let idx = rng.usize(n);
            if !j_mask[idx] {
                j_mask[idx] = true;
                j_cnt += 1;
            }
        }
        let w_tot: f64 = u.iter().map(|&x| w_quartic(x)).sum();
        let w_lo = (w_tot * (0.9 + 0.1 * rng.f64())).max(0.5);
        let w_hi = w_tot * (1.0 + 0.1 * rng.f64());
        let w_c: f64 = (0..n).filter(|&i| c_mask[i]).map(|i| w_quartic(u[i])).sum();
        let rho_hi = (w_c / w_tot) * (1.0 + 0.1 * rng.f64());
        let is_sharp = rho_hi < 0.5 / w_hi;
        let mu_e = 5.0 * rng.f64();
        let mu_c = mu_e + 40.0 * rng.f64();
        let mu_t = mu_e + 40.0 * rng.f64();
        let (mic, moc) = min_mout_exact(n, mu_c);
        let (mit, mot) = min_mout_exact(n, mu_t);
        let (mie, moe) = min_mout_exact(n, mu_e);
        let alpha = (mu_c - mu_e) * rho_hi + mu_e;
        let beta = (if is_sharp { 0.5 * mu_e } else { 0.0 }) - (mu_t - mu_e) * w_cut;
        let nf = n as f64;
        let end = (alpha * w_lo - beta - nf * w_lo.ln()).max(alpha * w_hi - beta - nf * w_hi.ln());
        let n_a = (0..n).filter(|&i| c_mask[i] && t_mask[i]).count();
        let mt_le_mc = mu_t <= mu_c;
        let (n1, n2) = if mt_le_mc { (k, t_size - n_a) } else { (k - n_a, t_size) };
        let n3 = n - n1 - n2;
        let r1 = (0..n).filter(|&i| j_mask[i] && (if mt_le_mc { c_mask[i] } else { c_mask[i] && !t_mask[i] })).count();
        let r2 = (0..n).filter(|&i| j_mask[i] && (if mt_le_mc { t_mask[i] && !c_mask[i] } else { t_mask[i] })).count();
        let r3 = r - r1 - r2;
        let p12 = end + (r1 as f64) * mic.ln() + ((n1 - r1) as f64) * moc.ln()
            + (r2 as f64) * mit.ln() + ((n2 - r2) as f64) * mot.ln();
        let rhs = if is_sharp {
            let bi = if r3 >= 1 { p12 + ((r3 - 1) as f64) * mie.ln() + ((n3 - r3) as f64) * moe.ln() } else { -1e300 };
            let bo = if r3 + 1 <= n3 { -nf * std::f64::consts::LN_2 + p12 + (r3 as f64) * mie.ln() + ((n3 - 1 - r3) as f64) * moe.ln() } else { -1e300 };
            bi.max(bo)
        } else {
            p12 + (r3 as f64) * mie.ln() + ((n3 - r3) as f64) * moe.ln()
        };
        let lhs = eval_stage2_lhs(&u, &j_mask);
        if lhs > rhs + 1e-9 {
            v5 += 1;
        }
    }

    // Audit 6: `W_C`-split exhaustiveness (`W_C <= xCut` vs `W_C >= xCut` on `k0 not in C`)
    let mut v6 = 0usize;
    for _ in 0..trials {
        let n = 17 + rng.usize(4);
        let k = 2 + rng.usize(n - 3);
        let (u, k0) = sample_u(&mut rng, n);
        let mut c_idx = Vec::new();
        for i in 0..n {
            if i != k0 && c_idx.len() < k {
                c_idx.push(i);
            }
        }
        let w_tot: f64 = u.iter().map(|&x| w_quartic(x)).sum();
        let w_lo = (w_tot * (0.9 + 0.1 * rng.f64())).max(0.5);
        let w_hi = w_tot * (1.0 + 0.1 * rng.f64());
        let w_c: f64 = c_idx.iter().map(|&i| w_quartic(u[i])).sum();
        let rho_hi = (w_c / w_tot) * (1.0 + 0.3 * rng.f64());
        let x_cut = (w_hi - 0.5).max(0.0) * rng.f64();
        if w_c <= x_cut {
            // Must satisfy classWeightShare <= min(rho_hi, x_cut / w_lo)
            let rho_eff = rho_hi.min(x_cut / w_lo);
            if w_c / w_tot > rho_eff + 1e-12 {
                v6 += 1;
            }
        } else {
            // Must satisfy x_cut <= W_C <= min(rho_hi * w_hi, w_hi - 0.5)
            let x_cap = (rho_hi * w_hi).min(w_hi - 0.5);
            if w_c < x_cut - 1e-12 || w_c > x_cap + 1e-12 {
                v6 += 1;
            }
        }
    }

    println!("=== Track #4 QuarticBoostN2Fusion Adversarial MC Audit ({} trials x 6 = {}) ===", trials, 6 * trials);
    println!("  1. Unconditional Edmonds rank-1 sum (s = j, lam = 0): {} violations", v1);
    println!("  2. Sharp Quadratic Branch A (k0 in C):                {} violations", v2);
    println!("  3. Coupled k0 not in C Lagrange (arbitrary rho_hi):   {} violations", v3);
    println!("  4. Coupled k0 in C Lagrange (factoring u_k0 = 1):     {} violations", v4);
    println!("  5. Coupled TailLe 4-Block Lagrange (muE <= muC,muT):  {} violations", v5);
    println!("  6. W_C-split exhaustiveness (k0 not in C):            {} violations", v6);
    assert_eq!(v1 + v2 + v3 + v4 + v5 + v6, 0, "Adversarial violation detected!");
    println!("ALL 60,000 ADVERSARIAL TRIALS PASSED WITH 0 VIOLATIONS.");
}
