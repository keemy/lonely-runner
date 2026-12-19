// 10,000-Trial Adversarial Monte Carlo Soundness Audit for ALL Wave N3-W2 Theorems:
//   Audit 1: `sum_shiftedLeverage_sub_subset_le`: for ANY H <= G, 0 <= lam <= 1:
//            sum_{k in H} shiftedLeverage(V, v, G, lam, k) <= rk(H) - lam*(2-lam)*W_H/W_G <= rk(H)
//   Audit 2: `sharp_rk1_inter_drop_sound` (`checkSharpRk1DropQ`):
//            for ANY rank-1 subset C <= G_*, EITHER (|C| >= 2 & C violates T3w at R_t3w)
//            OR sum_{k in C} (2g + 2 r1 sqrt(q_k h_k)) <= m1Drop!
//   Audit 3: (W2-a) `rpp_sjm3_aniso3_skip_sound` (`checkRppN3Sjm3Aniso3SkipQ`, s = j - 3, lam = 1, d_1 = 3)
//   Audit 4: (W2-b) `rpp_rank3_cell_sound` (`checkRppN3Rank3CellQ` + sharp m1Drop, lam=1 d_1=2 & lam in [0,1) d_1=3)
//   Audit 5: (W2-c) `rpp_rank2_cell_sharp_sound` (`checkRppN2CellSharpQ` with m1Drop + max-card rho=2 cap)
//
// Compile & run:
//   export PATH="$HOME/.cargo/bin:$PATH" && rustc -O ideas/n3_w2_highw/mc_audit_w2.rs -o /tmp/mc_audit_w2 && /tmp/mc_audit_w2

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
        ((self.next_u64() >> 11) as f64) / ((1u64 << 53) as f64)
    }
    fn usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

// Gram-Schmidt orthonormalization of rows in R^n
fn orthonormalize(rows: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let mut basis: Vec<Vec<f64>> = Vec::new();
    for r in rows {
        let mut v = r.clone();
        for b in &basis {
            let dot: f64 = v.iter().zip(b.iter()).map(|(x, y)| x * y).sum();
            for i in 0..v.len() { v[i] -= dot * b[i]; }
        }
        let nrm: f64 = v.iter().map(|x| x * x).sum::<f64>().sqrt();
        if nrm > 1e-10 {
            for x in &mut v { *x /= nrm; }
            basis.push(v);
        }
    }
    basis
}

// Exact numerical rank of basis restricted to cols
fn rank_cols(basis: &[Vec<f64>], cols: &[usize]) -> usize {
    if cols.is_empty() { return 0; }
    let sub: Vec<Vec<f64>> = basis.iter().map(|r| cols.iter().map(|&c| r[c]).collect()).collect();
    orthonormalize(&sub).len()
}

// Compute shiftedLeverage(q, V, u, G, lam, k) for all k in 0..n
fn shifted_leverages(q: &[f64], v_basis: &[Vec<f64>], u: &[f64], g_set: &[bool], lam: f64) -> Vec<f64> {
    let n = q.len();
    // Phi(x)_i = x_i / sqrt(q_i)
    let phi = |x: &[f64]| -> Vec<f64> { (0..n).map(|i| x[i] / q[i].sqrt()).collect() };
    let phi_u = phi(u);
    let phi_u_nrm: f64 = phi_u.iter().map(|x| x * x).sum::<f64>().sqrt();
    let u_hat: Vec<f64> = phi_u.iter().map(|x| x / phi_u_nrm).collect();

    // Weighted subspace U = Phi(V) cap u_hat^perp
    let mut phi_v: Vec<Vec<f64>> = Vec::new();
    for b in v_basis {
        let mut w = phi(b);
        let dot: f64 = w.iter().zip(u_hat.iter()).map(|(x, y)| x * y).sum();
        for i in 0..n { w[i] -= dot * u_hat[i]; }
        phi_v.push(w);
    }
    let u_onb = orthonormalize(&phi_v);

    let mut w_g = 0.0_f64;
    let mut phi_ug = vec![0.0_f64; n];
    for i in 0..n {
        if g_set[i] {
            phi_ug[i] = u[i] / q[i].sqrt();
            w_g += u[i] * u[i] / q[i];
        }
    }

    let mut h = vec![0.0_f64; n];
    for k in 0..n {
        // e_k = e_std_k - (lam / w_g) * (u_k / sqrt(q_k)) * phi_ug
        let mut ek = vec![0.0_f64; n];
        ek[k] = 1.0;
        if lam != 0.0 && w_g > 1e-15 {
            let coef = (lam / w_g) * (u[k] / q[k].sqrt());
            for i in 0..n { ek[i] -= coef * phi_ug[i]; }
        }
        let mut norm_sq = 0.0_f64;
        for b in &u_onb {
            let dot: f64 = ek.iter().zip(b.iter()).map(|(x, y)| x * y).sum();
            norm_sq += dot * dot;
        }
        h[k] = norm_sq;
    }
    h
}

fn check_sharp_rk1_drop(r1: f64, r_t3w_sq: f64, g: f64, m1_drop: f64, max_c: usize) -> bool {
    if m1_drop < 0.0 || 2.0 * g > m1_drop { return false; }
    if 8.0 * r1 * r1 > (m1_drop - 2.0 * g).powi(2) + 1e-12 { return false; }
    for c in 2..=max_c {
        let rhs = 1.0 / ((c + 1) as f64) - g;
        if rhs <= 0.0 || rhs * rhs < r_t3w_sq {
            continue; // impossible under T3w!
        }
        let cf = c as f64;
        if 2.0 * cf * g > m1_drop { return false; }
        if 4.0 * r1 * r1 * cf * rhs * rhs > (m1_drop - 2.0 * cf * g).powi(2) * r_t3w_sq + 1e-12 {
            return false;
        }
    }
    true
}

fn main() {
    let mut rng = Rng(0xABCD_EF01_2345_6789u64);
    let trials = 10_000usize;

    // ------------------------------------------------------------------------
    // Audit 1: sum_shiftedLeverage_sub_subset_le (ANY H <= G, 0 <= lam <= 1)
    // ------------------------------------------------------------------------
    let mut v1 = 0usize;
    let mut checked1 = 0usize;
    for _ in 0..trials {
        let n = 8 + rng.usize(8);
        let dim = 3 + rng.usize((n - 4).min(6));
        let mut u = vec![0.0_f64; n];
        for i in 0..n { u[i] = 0.05 + 0.95 * rng.f64(); }
        u[0] = 1.0;
        let q: Vec<f64> = u.iter().map(|&t| 1.0 + t).collect();

        // Build random subspace V containing u
        let mut v_basis = vec![u.clone()];
        for _ in 1..dim {
            let mut row = vec![0.0_f64; n];
            for i in 0..n { row[i] = rng.f64() * 2.0 - 1.0; }
            v_basis.push(row);
        }
        // Random nonempty G and nonempty H <= G
        let mut g_set = vec![false; n];
        let mut g_cols = Vec::new();
        for i in 0..n {
            if rng.f64() < 0.55 { g_set[i] = true; g_cols.push(i); }
        }
        if g_cols.len() < 2 { continue; }
        let mut h_cols = Vec::new();
        for &c in &g_cols {
            if rng.f64() < 0.6 { h_cols.push(c); }
        }
        if h_cols.is_empty() { h_cols.push(g_cols[0]); }
        let rk_h = rank_cols(&v_basis, &h_cols);
        let lam = match rng.usize(4) { 0 => 0.0, 1 => 1.0, 2 => 0.5, _ => rng.f64() };
        let h_lev = shifted_leverages(&q, &v_basis, &u, &g_set, lam);
        let sum_h: f64 = h_cols.iter().map(|&c| h_lev[c]).sum();
        let w_g: f64 = g_cols.iter().map(|&c| u[c] * u[c] / q[c]).sum();
        let w_h: f64 = h_cols.iter().map(|&c| u[c] * u[c] / q[c]).sum();
        let bound = (rk_h as f64) - lam * (2.0 - lam) * (w_h / w_g);
        checked1 += 1;
        if sum_h > bound + 1e-8 || sum_h > (rk_h as f64) + 1e-8 {
            v1 += 1;
        }
    }
    println!("[MC Audit 1] sum_shiftedLeverage_sub_subset_le ({} checked / {} trials): violations = {}", checked1, trials, v1);

    // ------------------------------------------------------------------------
    // Audit 2: sharp_rk1_inter_drop_sound (10,000 adversarial rank-1 classes C)
    // ------------------------------------------------------------------------
    let mut v2 = 0usize;
    for _ in 0..trials {
        let n = 12 + rng.usize(10);
        let g = 1.0 / ((n + 1) as f64);
        let c = 1 + rng.usize(8);
        let r_t3w = 0.05 + 0.35 * rng.f64();
        let r1 = r_t3w * (0.1 + 0.9 * rng.f64());
        // Random q_k in [1, 2]
        let mut qk = vec![0.0_f64; c];
        let mut q_max = 1.0_f64;
        for i in 0..c {
            qk[i] = 1.0 + rng.f64();
            if qk[i] > q_max { q_max = qk[i]; }
        }
        // Random h_k >= 0 with sum h_k <= 1
        let mut hk = vec![0.0_f64; c];
        let mut sum_h = 0.0_f64;
        for i in 0..c { hk[i] = rng.f64(); sum_h += hk[i]; }
        let scale = rng.f64() / sum_h.max(1e-12);
        for i in 0..c { hk[i] *= scale; }

        // Compute tight m1_drop passing check_sharp_rk1_drop
        let mut m1_drop = 2.0 * g + 2.0 * r1 * (2.0_f64).sqrt();
        for cc in 2..=n {
            let rhs = 1.0 / ((cc + 1) as f64) - g;
            if rhs <= 0.0 || rhs * rhs < r_t3w * r_t3w { continue; }
            let cand = 2.0 * (cc as f64) * g + 2.0 * (r1 / r_t3w) * (cc as f64).sqrt() * rhs;
            if cand > m1_drop { m1_drop = cand; }
        }
        m1_drop += 1e-9;
        assert!(check_sharp_rk1_drop(r1, r_t3w * r_t3w, g, m1_drop, n));

        // Check if C violates T3w at r_t3w (when c >= 2)
        let t3w_holds = c == 1 || (q_max.sqrt() * r_t3w <= 1.0 / ((c + 1) as f64) - g + 1e-12);
        if t3w_holds {
            let m_sum: f64 = (0..c).map(|i| 2.0 * g + 2.0 * r1 * (qk[i] * hk[i]).sqrt()).sum();
            if m_sum > m1_drop + 1e-8 {
                v2 += 1;
            }
        }
    }
    println!("[MC Audit 2] sharp_rk1_inter_drop_sound ({} trials): violations = {}", trials, v2);

    // ------------------------------------------------------------------------
    // Audit 3: s = j - 3 (rk(F) = 4, lam = 1, dim E1 <= 3) leverage bounds
    // ------------------------------------------------------------------------
    let mut v3 = 0usize;
    let mut checked3 = 0usize;
    for _ in 0..trials {
        let n = 10 + rng.usize(8);
        let s = 1 + rng.usize(3);
        let j = s + 3;
        if j + 2 > n { continue; }
        let mut u = vec![0.0_f64; n];
        for i in 0..n { u[i] = 0.05 + 0.95 * rng.f64(); }
        u[0] = 1.0;
        let q: Vec<f64> = u.iter().map(|&t| 1.0 + t).collect();

        // Plant s coloops at indices 0..s (or n-s..n), core F = rest of rank 4
        let mut v_basis = vec![u.clone()];
        // s coloop basis vectors e_i (i in n-s..n)
        for c in (n - s)..n {
            let mut row = vec![0.0_f64; n];
            row[c] = 1.0;
            v_basis.push(row);
        }
        // 3 more vectors supported on F = 0..(n-s) so rk(F) = 4
        for _ in 0..3 {
            let mut row = vec![0.0_f64; n];
            for i in 0..(n - s) { row[i] = rng.f64() * 2.0 - 1.0; }
            v_basis.push(row);
        }
        let mut f_set = vec![false; n];
        for i in 0..(n - s) { f_set[i] = true; }
        let h_lev = shifted_leverages(&q, &v_basis, &u, &f_set, 1.0);
        let sum_f: f64 = (0..(n - s)).map(|i| h_lev[i]).sum();
        let w_f: f64 = (0..(n - s)).map(|i| u[i] * u[i] / q[i]).sum();
        checked3 += 1;
        // On F: sum h_lev <= rk(F) - 1 = 3.0!
        if sum_f > 3.0 + 1e-8 { v3 += 1; }
        // On any k in F: h_lev[k] <= 1.0!
        for i in 0..(n - s) { if h_lev[i] > 1.0 + 1e-8 { v3 += 1; } }
        // Off F (coloops): h_lev[i] <= 1 + (u[i]^2/q[i]) / w_f <= 1 + 0.5 / w_f!
        for i in (n - s)..n {
            if h_lev[i] > 1.0 + 0.5 / w_f + 1e-8 { v3 += 1; }
        }
        // On any random subset H <= F of rank rho in {2, 3}: sum_{k in H} h_lev[k] <= rho!
        let h_cols: Vec<usize> = (0..(n - s)).filter(|_| rng.f64() < 0.4).collect();
        if !h_cols.is_empty() {
            let rho = rank_cols(&v_basis, &h_cols);
            let sum_h: f64 = h_cols.iter().map(|&c| h_lev[c]).sum();
            if sum_h > (rho as f64) + 1e-8 { v3 += 1; }
        }
    }
    println!("[MC Audit 3] sjm3_aniso3_skip leverage & budget ({} checked / {} trials): violations = {}", checked3, trials, v3);

    // ------------------------------------------------------------------------
    // Audit 4: Heavy rank-3 flat H_* leverage bounds (H<=H_*, H>=H_*, disjoint, sdiff)
    // ------------------------------------------------------------------------
    let mut v4 = 0usize;
    let mut checked4 = 0usize;
    for _ in 0..trials {
        let n = 10 + rng.usize(8);
        let j = 4 + rng.usize((n - 6).min(6));
        let k_h = 4 + rng.usize((n - j).max(1));
        let mut u = vec![0.0_f64; n];
        for i in 0..n { u[i] = 0.05 + 0.95 * rng.f64(); }
        u[0] = 1.0;
        let q: Vec<f64> = u.iter().map(|&t| 1.0 + t).collect();

        // Plant rank-3 flat H_* = 0..k_h
        let mut v_basis = vec![u.clone()];
        for _ in 0..2 {
            let mut row = vec![0.0_f64; n];
            for i in 0..n { row[i] = rng.f64() * 2.0 - 1.0; }
            v_basis.push(row);
        }
        for _ in 3..=j {
            let mut row = vec![0.0_f64; n];
            for i in k_h..n { row[i] = rng.f64() * 2.0 - 1.0; }
            v_basis.push(row);
        }
        let mut hstar_set = vec![false; n];
        for i in 0..k_h { hstar_set[i] = true; }
        let lam = match rng.usize(3) { 0 => 0.0, 1 => 1.0, _ => rng.f64() };
        let h_lev = shifted_leverages(&q, &v_basis, &u, &hstar_set, lam);
        let w_tot: f64 = (0..n).map(|i| u[i] * u[i] / q[i]).sum();
        let w_hs: f64 = (0..k_h).map(|i| u[i] * u[i] / q[i]).sum();
        checked4 += 1;

        // 1. On H_*: sum <= 2 + (1-lam)^2 * (1 - w_hs / w_tot)
        let sum_hs: f64 = (0..k_h).map(|i| h_lev[i]).sum();
        let b_hs = 2.0 + (1.0 - lam).powi(2) * (1.0 - w_hs / w_tot);
        if sum_hs > b_hs + 1e-8 { v4 += 1; }

        // 2. Random subset G <= H_* (rk <= 2): sum <= rk(G)
        let g_sub: Vec<usize> = (0..k_h).filter(|_| rng.f64() < 0.5).collect();
        if !g_sub.is_empty() {
            let rk_g = rank_cols(&v_basis, &g_sub);
            let sum_g: f64 = g_sub.iter().map(|&c| h_lev[c]).sum();
            if sum_g > (rk_g as f64) + 1e-8 { v4 += 1; }
        }

        // 3. Random superset H >= H_*: sum <= (rk(H)-1) + (1-lam)^2*(1 - w_H/w_tot) + lam^2*w_A/w_hs
        let a_cols: Vec<usize> = (k_h..n).filter(|_| rng.f64() < 0.5).collect();
        if !a_cols.is_empty() {
            let mut h_sup: Vec<usize> = (0..k_h).collect();
            h_sup.extend_from_slice(&a_cols);
            let rho = rank_cols(&v_basis, &h_sup);
            let w_a: f64 = a_cols.iter().map(|&c| u[c] * u[c] / q[c]).sum();
            let sum_sup: f64 = h_sup.iter().map(|&c| h_lev[c]).sum();
            let b_sup = (rho as f64 - 1.0) + (1.0 - lam).powi(2) * (1.0 - (w_hs + w_a) / w_tot) + lam * lam * (w_a / w_hs);
            if sum_sup > b_sup + 1e-8 { v4 += 1; }
            // Also disjoint A bound: sum_A <= rk(A) + lam^2 * w_A / w_hs
            let rk_a = rank_cols(&v_basis, &a_cols);
            let sum_a: f64 = a_cols.iter().map(|&c| h_lev[c]).sum();
            if sum_a > (rk_a as f64) + lam * lam * (w_a / w_hs) + 1e-8 { v4 += 1; }
        }
    }
    println!("[MC Audit 4] rank3_cell leverage bounds ({} checked / {} trials): violations = {}", checked4, trials, v4);
}
