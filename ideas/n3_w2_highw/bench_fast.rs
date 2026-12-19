// Exact Closed-Form (Zero-Binary-Search, <1s) Benchmark for Wave N3-W2 on k = 19, 20, 21, reg[17..18], r = 6, s_max = 3..6!
//
// Compares:
//   Base     : Current Wave N3 (aniso1/2 at s=j-1, aniso2/3 at s=j-2, iso + rank2 cover at s <= j-3)
//   W2-a     : + s = j - 3, lam = 1, d_1 = 3 (checkRppN3Sjm3Aniso3SkipQ)
//   W2-b     : + Heavy rank-3 flat H_* (checkRppN3Rank3CellQ, lam=1 d_1=2 & lam=0 d_1=3)
//   +DNS     : + Direct Non-Superset H check + max-card G_*/H_* cap (eliminates ns_r2_sd1 / ns_r3_sd1-2 bottleneck!)
//   +N3hkz3  : + Hkz3VoronoiN3.hkz3TailConstN3 / AdjConstN3 / Adj3ConstN3 in aniso1/2/3 lifts
//
// Compile & run:
//   export PATH="$HOME/.cargo/bin:$PATH" && rustc -O ideas/n3_w2_highw/bench_fast.rs -o /tmp/bench_fast && /tmp/bench_fast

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

// Exact max r^2 such that 4 r^2 * best_qsum(has_max, k, w_hi) * h_up <= rhs^2
#[inline]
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

fn hkz3_tail(l: usize, n3: bool) -> f64 {
    if n3 {
        match l {
            0 => 0.0, 1 => 1.0, 2 => 7.0/4.0, 3 => 29.0/12.0,
            4 => 2.899, 5 => 3.312, 6 => 3.622, 7 => 3.878,
            8 => 4.076, 9 => 4.236, 10 => 4.361, 11 => 4.461,
            12 => 4.540, 13 => 4.603, 14 => 4.653, 15 => 4.693, 16 => 4.724,
            _ => 1.0 + 0.75 * hkz3_tail(l - 1, true),
        }
    } else {
        match l {
            0 => 0.0, 1 => 1.0, 2 => 7.0/4.0, 3 => 29.0/12.0,
            _ => 1.0 + 0.75 * hkz3_tail(l - 1, false),
        }
    }
}

fn hkz3_adj(l: usize, n3: bool) -> f64 {
    match l {
        0 | 1 => 0.0, 2 => 1.0, 3 => 4.0/3.0,
        _ => 1.0 + (3.0/7.0) * (hkz3_tail(l - 1, n3) - 1.0),
    }
}

fn hkz3_adj3(l: usize, n3: bool) -> f64 {
    match l {
        0 | 1 | 2 => 0.0, 3 => 1.0,
        _ => 1.0 + 0.25 * (hkz3_tail(l - 2, n3) - 1.0),
    }
}

fn lift_aniso1(j: usize, c1: f64, a2: f64, prev_fs: &[f64], n3: bool) -> f64 {
    if j == 0 { return c1; }
    let om = 1.0 - a2;
    let mut best = c1 / (a2 + om / hkz3_tail(j, n3));
    for a in 1..j {
        let fa = prev_fs.get(a - 1).copied().unwrap_or(0.0);
        let ct = hkz3_tail(j - a, n3);
        let v = (c1 + (om / ct) * fa) / (a2 + om / ct);
        if v < best { best = v; }
    }
    best
}

fn lift_aniso2(j: usize, c2: f64, a2: f64, prev_fs: &[f64], n3: bool) -> f64 {
    if j < 2 { return 0.0; }
    let om = 1.0 - a2;
    let mut best = 1e30_f64;
    for a in 0..j {
        let fa = if a == 0 { 0.0 } else { prev_fs.get(a - 1).copied().unwrap_or(0.0) };
        for b in (a + 1)..j {
            let v = if b == a + 1 {
                let ca = hkz3_adj(j - a, n3);
                (c2 + (om / ca) * fa) / (a2 + om / ca)
            } else {
                let fb = prev_fs.get(b - 1).copied().unwrap_or(0.0);
                let ca = hkz3_tail(b - a, n3);
                let cb = hkz3_tail(j - b, n3);
                if cb <= ca {
                    (c2 + om * (fa / ca + fb * (1.0 / cb - 1.0 / ca))) / (a2 + om / cb)
                } else {
                    (c2 + (om / ca) * fa) / (a2 + om / ca)
                }
            };
            if v < best { best = v; }
        }
    }
    best
}

fn lift_aniso3(j: usize, c3: f64, a2: f64, prev_fs: &[f64], n3: bool) -> f64 {
    if j < 3 { return 0.0; }
    let om = 1.0 - a2;
    let get_f = |idx: usize| -> f64 {
        if idx == 0 { 0.0 } else { prev_fs.get(idx - 1).copied().unwrap_or(0.0) }
    };
    let mut best = 1e30_f64;
    for a in 0..j {
        let fa = get_f(a);
        for b in (a + 1)..j {
            let fb = get_f(b);
            for c in (b + 1)..j {
                let fc = get_f(c);
                let v = if b == a + 1 && c == b + 1 {
                    let c3k = hkz3_adj3(j - a, n3);
                    (c3 + (om / c3k) * fa) / (a2 + om / c3k)
                } else if b == a + 1 {
                    let cab = hkz3_adj(c - a, n3);
                    let cc = hkz3_tail(j - c, n3);
                    if cc <= cab {
                        (c3 + om * (fa / cab + fc * (1.0 / cc - 1.0 / cab))) / (a2 + om / cc)
                    } else {
                        (c3 + (om / cab) * fa) / (a2 + om / cab)
                    }
                } else if c == b + 1 {
                    let ca = hkz3_tail(b - a, n3);
                    let cbc = hkz3_adj(j - b, n3);
                    if cbc <= ca {
                        (c3 + om * (fa / ca + fb * (1.0 / cbc - 1.0 / ca))) / (a2 + om / cbc)
                    } else {
                        (c3 + (om / ca) * fa) / (a2 + om / ca)
                    }
                } else {
                    let ca = hkz3_tail(b - a, n3);
                    let cb = hkz3_tail(c - b, n3);
                    let cc = hkz3_tail(j - c, n3);
                    if cb <= ca {
                        if cc <= cb {
                            (c3 + om * (fa / ca + fb * (1.0 / cb - 1.0 / ca) + fc * (1.0 / cc - 1.0 / cb)))
                                / (a2 + om / cc)
                        } else {
                            (c3 + om * (fa / ca + fb * (1.0 / cb - 1.0 / ca))) / (a2 + om / cb)
                        }
                    } else if cc <= ca {
                        (c3 + om * (fa / ca + fc * (1.0 / cc - 1.0 / ca))) / (a2 + om / cc)
                    } else {
                        (c3 + (om / ca) * fa) / (a2 + om / ca)
                    }
                };
                if v < best { best = v; }
            }
        }
    }
    best
}

// Given decoupled (r1_sq_max, r2_sq_max), optimize alpha^2 in (0, 1] with r1^2 <= min(r1_sq_max, a2 * r2_sq_max)!
fn opt_aniso_lift(j: usize, prev_fs: &[f64], d1: usize, n3: bool, r1_sq_max: f64, r2_sq_max: f64) -> f64 {
    if r1_sq_max <= 0.0 || r2_sq_max <= 0.0 { return 0.0; }
    // Optimal a2 is near min(1.0, r1_sq_max / r2_sq_max) (or slightly smaller/larger)!
    let a_bal = (r1_sq_max / r2_sq_max).min(1.0);
    let mut best = 0.0_f64;
    let grid: [f64; 14] = [0.04, 0.08, 0.12, 0.18, 0.25, 0.34, 0.45, 0.58, 0.72, 0.86, 1.0, a_bal, (0.7 * a_bal).max(0.02), (1.3 * a_bal).min(1.0)];
    for &a2 in &grid {
        if a2 <= 0.0 || a2 > 1.0 { continue; }
        let r1_sq = r1_sq_max.min(a2 * r2_sq_max);
        let c = 4.0 * r1_sq;
        let fj = match d1 {
            1 => lift_aniso1(j, c, a2, prev_fs, n3),
            2 => lift_aniso2(j, c, a2, prev_fs, n3),
            3 => lift_aniso3(j, c, a2, prev_fs, n3),
            _ => c,
        };
        if fj > best { best = fj; }
    }
    best
}

const VOR2D_CERT16_N3: [f64; 17] = [
    0.0, 1.0, 4.0, 27.0, 256.0, 3_125.0, 46_656.0, 823_543.0, 16_777_216.0,
    635_000_000.0, 24_000_000_000.0, 1_120_000_000_000.0, 64_500_000_000_000.0,
    4_580_000_000_000_000.0, 402_000_000_000_000_000.0, 43_800_000_000_000_000_000.0,
    5_920_000_000_000_000_000_000.0,
];

fn eval_vor2d_n3_log_prod(fs: &[f64]) -> f64 {
    let m = fs.len();
    let mut dp = vec![f64::NEG_INFINITY; m + 1];
    dp[0] = 0.0;
    for b in 1..=m {
        let mut best = f64::NEG_INFINITY;
        for a in 0..b {
            let l = b - a;
            let f_val = fs[b - 1];
            if f_val > 0.0 {
                let cand = dp[a] + (l as f64) * f_val.ln() - VOR2D_CERT16_N3[l].ln();
                if cand > best { best = cand; }
            }
        }
        dp[b] = best;
    }
    dp[m]
}

#[derive(Clone, Copy)]
struct Cfg {
    use_sjm3: bool,
    use_r3_flat: bool,
    use_direct_ns: bool,
    use_n3_hkz3: bool,
}

fn iso_cell_rsq(
    tangs: &[(f64, f64)], n: usize, j: usize, s: usize, w_hi: f64,
    case_a: bool, w_f_lo: f64, w_f_hi: f64, lam: f64, s2_skip: usize, s3_skip: usize,
) -> f64 {
    let g = 1.0 / ((n + 1) as f64);
    let rsq_cap = (1.0 - 2.0 * g).powi(2) / 8.0;
    let mut rsq = rsq_cap;
    if lam > 0.0 {
        if w_f_lo <= 1e-12 { return 0.0; }
        rsq = rsq.min(rsq_cap / (1.0 + lam * lam * 0.5 / w_f_lo));
    }
    let w_cell_hi = if case_a { w_f_hi.min(w_hi) } else { w_f_hi.min(w_hi - 0.5) };
    let r_f = j - s + 1;
    let k_f = n - s;
    for rho in 2..=r_f {
        let mut k_lim = if rho == r_f { k_f } else { (n + rho - j - 2).min(k_f - 1) };
        if rho == 2 { k_lim = k_lim.min(s2_skip.saturating_sub(1)); }
        if rho == 3 { k_lim = k_lim.min(s3_skip.saturating_sub(1)); }
        let k_start = if rho == r_f { k_f } else { rho };
        if k_start > k_lim { continue; }
        let h_up = if rho == r_f {
            (r_f as f64 - 1.0) + (1.0 - lam).powi(2) * (1.0 - w_f_lo / w_hi).max(0.0)
        } else { rho as f64 };
        for k in k_start..=k_lim {
            let rhs = (rho as f64) - 2.0 * (k as f64) * g;
            let w_k = w_cell_hi.min((k as f64) * 0.5);
            rsq = rsq.min(max_rsq_tang(tangs, case_a, k, w_k, h_up, rhs));
            if rho != r_f && case_a {
                rsq = rsq.min(max_rsq_tang(tangs, false, k, w_k, h_up, rhs));
            }
        }
    }
    rsq
}

fn rank2_cell_rsq(
    tangs: &[(f64, f64)], n: usize, j: usize, s: usize, k_g: usize, w_hi: f64,
    case_a: bool, w_lo_c: f64, w_hi_c: f64, lam: f64, s3_skip: usize, direct_ns: bool,
) -> (f64, f64) {
    let g = 1.0 / ((n + 1) as f64);
    let rsq_cap = (1.0 - 2.0 * g).powi(2) / 8.0;
    let h_off = if lam == 0.0 { 1.0 } else {
        if w_lo_c <= 1e-12 { return (0.0, 0.0); }
        1.0 + lam * lam * 0.5 / w_lo_c
    };
    let mut r1_sq = rsq_cap;
    let mut r2_sq = rsq_cap / h_off;
    let w_g_hi = if case_a { w_hi_c.min((k_g as f64) * 0.5).min(w_hi) }
                 else { w_hi_c.min((k_g as f64) * 0.5).min(w_hi - 0.5) };
    let w_off_hi = if case_a { (w_hi - w_lo_c.max(0.5)).max(0.0) }
                   else { (w_hi - w_lo_c).max(0.0) };
    let h_g = 1.0 + (1.0 - lam).powi(2) * (1.0 - w_lo_c / w_hi).max(0.0);
    r1_sq = r1_sq.min(max_rsq_tang(tangs, case_a, k_g, w_g_hi, h_g, 2.0 - 2.0 * (k_g as f64) * g));

    let r_f = j - s + 1;
    // Supersets
    for rho in 3..=r_f {
        let max_a = if rho <= j - s {
            let mut m_a = (n + rho).saturating_sub(j + 2 + k_g);
            if rho == 3 { m_a = m_a.min(s3_skip.saturating_sub(1 + k_g)); }
            m_a
        } else { n.saturating_sub(s + k_g) };
        for k_a in 1..=max_a {
            let k_tot = k_g + k_a;
            let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
            let tl = if lam == 0.0 { 0.0 } else { lam * lam * w_a / w_lo_c };
            let h_a = (rho as f64) + tl;
            let w_h_t = ((k_tot as f64) * 0.5).min(w_hi_c + (k_a as f64) * 0.5).min(w_hi);
            let w_h_f = ((k_tot as f64) * 0.5).min(w_hi_c + (k_a as f64) * 0.5).min(w_hi - 0.5);
            let h_h_t = (rho as f64 - 1.0) + (1.0 - lam).powi(2) * (1.0 - w_lo_c.max(0.5) / w_hi).max(0.0) + tl;
            let h_h_f = (rho as f64 - 1.0) + (1.0 - lam).powi(2) * (1.0 - w_lo_c / w_hi).max(0.0) + tl;
            let rhs_d = (rho as f64) - 2.0 * (k_tot as f64) * g;
            let mut r2_dir = max_rsq_tang(tangs, true, k_tot, w_h_t, h_h_t, rhs_d);
            if !case_a { r2_dir = r2_dir.min(max_rsq_tang(tangs, false, k_tot, w_h_f, h_h_f, rhs_d)); }
            let rhs_s = (rho as f64) - 2.0 - 2.0 * (k_a as f64) * g;
            let r2_spl = max_rsq_tang(tangs, !case_a, k_a, w_a, h_a, rhs_s)
                .min(max_rsq_tang(tangs, false, k_a, w_a, h_a, rhs_s));
            r2_sq = r2_sq.min(r2_dir.max(r2_spl));
        }
    }
    // Non-supersets
    for rho in 2..=(j - s) {
        let mut max_disj = if rho + 2 <= j - s { (n + rho + 1).saturating_sub(j + k_g) } else { n.saturating_sub(s + k_g) };
        let mut max_sd1 = if rho + 1 <= j - s { (n + rho).saturating_sub(j + k_g) } else { n.saturating_sub(s + k_g) };
        if rho == 2 && direct_ns {
            max_disj = max_disj.min(k_g);
            max_sd1 = max_sd1.min(k_g.saturating_sub(1));
        }
        if rho == 3 {
            max_disj = max_disj.min(s3_skip.saturating_sub(1));
            max_sd1 = max_sd1.min(s3_skip.saturating_sub(2));
        }
        for k_d in 1..=max_disj {
            let w_d = ((k_d as f64) * 0.5).min(w_off_hi);
            let h_d = (rho as f64) + if lam == 0.0 { 0.0 } else { lam * lam * w_d / w_lo_c };
            let rhs = (rho as f64) - 2.0 * (k_d as f64) * g;
            r2_sq = r2_sq.min(max_rsq_tang(tangs, !case_a, k_d, w_d, h_d, rhs));
            r2_sq = r2_sq.min(max_rsq_tang(tangs, false, k_d, w_d, h_d, rhs));
        }
        for k_a in 1..=max_sd1 {
            let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
            let h_a = (rho as f64) + if lam == 0.0 { 0.0 } else { lam * lam * w_a / w_lo_c };
            let rhs_s = (rho as f64) - 1.0 - 2.0 * (k_a as f64) * g;
            let r2_spl = max_rsq_tang(tangs, !case_a, k_a, w_a, h_a, rhs_s)
                .min(max_rsq_tang(tangs, false, k_a, w_a, h_a, rhs_s));
            if direct_ns {
                let k_h_max = if rho == 2 { k_g.min(n - j) }
                              else if rho == 3 { (s3_skip.saturating_sub(1)).min(n + rho - j - 2) }
                              else { (n + rho - j - 2).min(n - s - 1) };
                let k_h = k_h_max.max(k_a + 1);
                let w_ht = ((k_h as f64) * 0.5).min(w_hi);
                let w_hf = ((k_h as f64) * 0.5).min(w_hi - 0.5);
                let rhs_d = (rho as f64) - 2.0 * (k_h as f64) * g;
                let r2_dir = max_rsq_tang(tangs, true, k_h, w_ht, h_a, rhs_d)
                    .min(max_rsq_tang(tangs, false, k_h, w_hf, h_a, rhs_d));
                r2_sq = r2_sq.min(r2_spl.max(r2_dir));
            } else {
                r2_sq = r2_sq.min(r2_spl);
            }
        }
    }
    (r1_sq, r2_sq)
}

fn rank3_cell_rsq(
    tangs: &[(f64, f64)], n: usize, j: usize, s: usize, k_h: usize, skip2: usize, w_hi: f64,
    case_a: bool, w_lo_c: f64, w_hi_c: f64, lam: f64, direct_ns: bool,
) -> (f64, f64) {
    let g = 1.0 / ((n + 1) as f64);
    let rsq_cap = (1.0 - 2.0 * g).powi(2) / 8.0;
    let h_off = if lam == 0.0 { 1.0 } else {
        if w_lo_c <= 1e-12 { return (0.0, 0.0); }
        1.0 + lam * lam * 0.5 / w_lo_c
    };
    let mut r1_sq = rsq_cap;
    let mut r2_sq = rsq_cap / h_off;
    let w_h_hi = if case_a { w_hi_c.min((k_h as f64) * 0.5).min(w_hi) }
                 else { w_hi_c.min((k_h as f64) * 0.5).min(w_hi - 0.5) };
    let w_off_hi = if case_a { (w_hi - w_lo_c.max(0.5)).max(0.0) }
                   else { (w_hi - w_lo_c).max(0.0) };
    let h_h = 2.0 + (1.0 - lam).powi(2) * (1.0 - w_lo_c / w_hi).max(0.0);
    r1_sq = r1_sq.min(max_rsq_tang(tangs, case_a, k_h, w_h_hi, h_h, 3.0 - 2.0 * (k_h as f64) * g));
    let k2_sub_max = (k_h - 1).min(skip2.saturating_sub(1)).min(n - j);
    for k2 in 2..=k2_sub_max {
        let rhs2 = 2.0 - 2.0 * (k2 as f64) * g;
        let w2 = ((k2 as f64) * 0.5).min(w_h_hi);
        r1_sq = r1_sq.min(max_rsq_tang(tangs, case_a, k2, w2, 2.0, rhs2));
        r1_sq = r1_sq.min(max_rsq_tang(tangs, false, k2, w2, 2.0, rhs2));
    }
    let r_f = j - s + 1;
    for rho in 4..=r_f {
        let max_a = if rho <= j - s { (n + rho).saturating_sub(j + 2 + k_h) } else { n.saturating_sub(s + k_h) };
        for k_a in 1..=max_a {
            let k_tot = k_h + k_a;
            let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
            let tl = if lam == 0.0 { 0.0 } else { lam * lam * w_a / w_lo_c };
            let h_a = (rho as f64) + tl;
            let w_h_t = ((k_tot as f64) * 0.5).min(w_hi_c + (k_a as f64) * 0.5).min(w_hi);
            let w_h_f = ((k_tot as f64) * 0.5).min(w_hi_c + (k_a as f64) * 0.5).min(w_hi - 0.5);
            let h_h_t = (rho as f64 - 1.0) + (1.0 - lam).powi(2) * (1.0 - w_lo_c.max(0.5) / w_hi).max(0.0) + tl;
            let h_h_f = (rho as f64 - 1.0) + (1.0 - lam).powi(2) * (1.0 - w_lo_c / w_hi).max(0.0) + tl;
            let rhs_d = (rho as f64) - 2.0 * (k_tot as f64) * g;
            let mut r2_dir = max_rsq_tang(tangs, true, k_tot, w_h_t, h_h_t, rhs_d);
            if !case_a { r2_dir = r2_dir.min(max_rsq_tang(tangs, false, k_tot, w_h_f, h_h_f, rhs_d)); }
            let rhs_s = (rho as f64) - 3.0 - 2.0 * (k_a as f64) * g;
            let r2_spl = max_rsq_tang(tangs, !case_a, k_a, w_a, h_a, rhs_s)
                .min(max_rsq_tang(tangs, false, k_a, w_a, h_a, rhs_s));
            r2_sq = r2_sq.min(r2_dir.max(r2_spl));
        }
    }
    for rho in 2..=(j - s) {
        let mut max_disj = if rho + 3 <= j - s { (n + rho + 1).saturating_sub(j + k_h) } else { n.saturating_sub(s + k_h) };
        let mut max_sd1 = if rho + 2 <= j - s { (n + rho).saturating_sub(j + k_h) } else { n.saturating_sub(s + k_h) };
        let mut max_sd2 = if rho <= 2 { 0 } else if rho + 1 <= j - s { (n + rho).saturating_sub(j + 1 + k_h) } else { n.saturating_sub(s + k_h) };
        if rho == 2 {
            max_disj = max_disj.min(skip2.saturating_sub(1));
            max_sd1 = max_sd1.min(skip2.saturating_sub(2));
        }
        if rho == 3 && direct_ns {
            max_disj = max_disj.min(k_h);
            max_sd1 = max_sd1.min(k_h.saturating_sub(1));
            max_sd2 = max_sd2.min(k_h.saturating_sub(2));
        }
        for k_d in 1..=max_disj {
            let w_d = ((k_d as f64) * 0.5).min(w_off_hi);
            let h_d = (rho as f64) + if lam == 0.0 { 0.0 } else { lam * lam * w_d / w_lo_c };
            let rhs = (rho as f64) - 2.0 * (k_d as f64) * g;
            r2_sq = r2_sq.min(max_rsq_tang(tangs, !case_a, k_d, w_d, h_d, rhs));
            r2_sq = r2_sq.min(max_rsq_tang(tangs, false, k_d, w_d, h_d, rhs));
        }
        for &(max_k, drop) in &[(max_sd1, 1.0_f64), (max_sd2, 2.0_f64)] {
            for k_a in 1..=max_k {
                let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
                let h_a = (rho as f64) + if lam == 0.0 { 0.0 } else { lam * lam * w_a / w_lo_c };
                let rhs_s = (rho as f64) - drop - 2.0 * (k_a as f64) * g;
                let r2_spl = max_rsq_tang(tangs, !case_a, k_a, w_a, h_a, rhs_s)
                    .min(max_rsq_tang(tangs, false, k_a, w_a, h_a, rhs_s));
                if direct_ns {
                    let k_tot_max = if rho == 2 { (skip2.saturating_sub(1)).min(n - j) }
                                    else if rho == 3 { k_h.min(n - j + 1) }
                                    else { (n + rho - j - 2).min(n - s - 1) };
                    let k_tot = k_tot_max.max(k_a + 1);
                    let w_ht = ((k_tot as f64) * 0.5).min(w_hi);
                    let w_hf = ((k_tot as f64) * 0.5).min(w_hi - 0.5);
                    let rhs_d = (rho as f64) - 2.0 * (k_tot as f64) * g;
                    let r2_dir = max_rsq_tang(tangs, true, k_tot, w_ht, h_a, rhs_d)
                        .min(max_rsq_tang(tangs, false, k_tot, w_hf, h_a, rhs_d));
                    r2_sq = r2_sq.min(r2_spl.max(r2_dir));
                } else {
                    r2_sq = r2_sq.min(r2_spl);
                }
            }
        }
    }
    (r1_sq, r2_sq)
}

fn make_bins(lo: f64, hi: f64) -> Vec<(f64, f64)> {
    // Geometric near 0 + linear above 0.05 to avoid coarse-binning artifact at W=0!
    let mut pts = vec![lo];
    if lo < 1e-9 {
        for &p in &[1e-5_f64, 1e-4, 5e-4, 2e-3, 8e-3, 0.025, 0.06, 0.12, 0.22, 0.35, 0.50, 0.70, 0.95, 1.25] {
            if p > lo + 1e-9 && p < hi - 1e-9 { pts.push(p); }
        }
    } else {
        let steps = 8;
        for i in 1..steps {
            let p = lo + (i as f64) * (hi - lo) / (steps as f64);
            pts.push(p);
        }
    }
    pts.push(hi);
    pts.windows(2).map(|w| (w[0], w[1])).collect()
}

fn solve_rank2_cover_f(tangs: &[(f64, f64)], n: usize, j: usize, s: usize, w_lo: f64, w_hi: f64, s2_skip: usize, s3_skip: usize, prev_fs: &[f64], cfg: Cfg) -> f64 {
    let k_max = n - j;
    if s2_skip > k_max { return 1e30; }
    let mut worst_f = 1e30_f64;
    for k_g in s2_skip..=k_max {
        for &case_a in &[true, false] {
            let lo: f64 = if case_a { 0.5 } else { 0.0 };
            let hi: f64 = if case_a { ((k_g as f64) * 0.5).min(w_hi) } else { ((k_g as f64) * 0.5).min(w_hi - 0.5) };
            let lo = lo.max(w_lo - ((n - k_g) as f64) * 0.5);
            if lo > hi + 1e-9 { continue; }
            for (c_lo, c_hi) in make_bins(lo, hi) {
                let mut cell_f = 0.0_f64;
                if c_lo > 1e-6 {
                    let (r1, r2) = rank2_cell_rsq(tangs, n, j, s, k_g, w_hi, case_a, c_lo, c_hi, 1.0, s3_skip, cfg.use_direct_ns);
                    cell_f = cell_f.max(opt_aniso_lift(j, prev_fs, 1, cfg.use_n3_hkz3, r1, r2));
                }
                if j >= 2 {
                    for &lam in &[0.0_f64, 0.35, 0.65] {
                        if lam > 0.0 && c_lo <= 1e-6 { continue; }
                        let (r1, r2) = rank2_cell_rsq(tangs, n, j, s, k_g, w_hi, case_a, c_lo, c_hi, lam, s3_skip, cfg.use_direct_ns);
                        cell_f = cell_f.max(opt_aniso_lift(j, prev_fs, 2, cfg.use_n3_hkz3, r1, r2));
                    }
                }
                if cell_f < worst_f { worst_f = cell_f; }
            }
        }
    }
    worst_f
}

fn solve_rank3_cover_f(tangs: &[(f64, f64)], n: usize, j: usize, s: usize, w_lo: f64, w_hi: f64, s2_skip: usize, s3_skip: usize, prev_fs: &[f64], cfg: Cfg) -> f64 {
    let k_max = (n - j + 1).min(n - s - 1);
    if s3_skip > k_max { return 1e30; }
    let mut worst_f = 1e30_f64;
    for k_h in s3_skip..=k_max {
        for &case_a in &[true, false] {
            let lo: f64 = if case_a { 0.5 } else { 0.0 };
            let hi: f64 = if case_a { ((k_h as f64) * 0.5).min(w_hi) } else { ((k_h as f64) * 0.5).min(w_hi - 0.5) };
            let lo = lo.max(w_lo - ((n - k_h) as f64) * 0.5);
            if lo > hi + 1e-9 { continue; }
            for (c_lo, c_hi) in make_bins(lo, hi) {
                let mut cell_f = 0.0_f64;
                if c_lo > 1e-6 && j >= 2 {
                    let (r1, r2) = rank3_cell_rsq(tangs, n, j, s, k_h, s2_skip, w_hi, case_a, c_lo, c_hi, 1.0, cfg.use_direct_ns);
                    cell_f = cell_f.max(opt_aniso_lift(j, prev_fs, 2, cfg.use_n3_hkz3, r1, r2));
                }
                if j >= 3 {
                    for &lam in &[0.0_f64, 0.35, 0.65] {
                        if lam > 0.0 && c_lo <= 1e-6 { continue; }
                        let (r1, r2) = rank3_cell_rsq(tangs, n, j, s, k_h, s2_skip, w_hi, case_a, c_lo, c_hi, lam, cfg.use_direct_ns);
                        cell_f = cell_f.max(opt_aniso_lift(j, prev_fs, 3, cfg.use_n3_hkz3, r1, r2));
                    }
                }
                if cell_f < worst_f { worst_f = cell_f; }
            }
        }
    }
    worst_f
}

fn solve_row_s(tangs: &[(f64, f64)], n: usize, j: usize, s: usize, w_lo: f64, w_hi: f64, prev_fs: &[f64], cfg: Cfg) -> f64 {
    let g = 1.0 / ((n + 1) as f64);
    let rsq_cap = (1.0 - 2.0 * g).powi(2) / 8.0;
    let k_f = n - s;
    let r_f = j - s + 1;
    let n_bins = 10;

    let k2_max = n - j;
    let s2_cands: Vec<usize> = if r_f == 2 { vec![n + 1] } else {
        let mut v = vec![n + 1];
        for sk in (k2_max.saturating_sub(6).max(3))..=k2_max { v.push(sk); }
        v
    };
    let k3_max = (n - j + 1).min(k_f - 1);
    let s3_cands: Vec<usize> = if cfg.use_r3_flat && r_f >= 4 {
        let mut v = vec![n + 1];
        for sk in (k3_max.saturating_sub(4).max(4))..=k3_max { v.push(sk); }
        v
    } else { vec![n + 1] };

    let mut best_row_f = 0.0_f64;
    for &s2_skip in &s2_cands {
        for &s3_skip in &s3_cands {
            let mut main_f = 1e30_f64;
            let cases: &[bool] = if s == 0 { &[true] } else { &[true, false] };
            for &case_a in cases {
                let lo = if case_a { 0.5_f64.max(w_lo - (s as f64) * 0.5) } else { 0.0_f64.max(w_lo - (s as f64) * 0.5) };
                let hi = if case_a { ((k_f as f64) * 0.5).min(w_hi) } else { ((k_f as f64) * 0.5).min(w_hi - 0.5) };
                if lo > hi + 1e-9 { continue; }
                for (c_lo, c_hi) in make_bins(lo, hi) {
                    let mut cell_f = 0.0_f64;
                    for &lam in &[0.0_f64, 0.5, 1.0] {
                        let rsq = iso_cell_rsq(tangs, n, j, s, w_hi, case_a, c_lo, c_hi, lam, s2_skip, s3_skip);
                        cell_f = cell_f.max(4.0 * rsq);
                    }
                    let w_ch = if case_a { c_hi.min(w_hi) } else { c_hi.min(w_hi - 0.5) };
                    if s + 1 == j {
                        let wf_h = w_ch.min((k_f as f64) * 0.5);
                        if c_lo > 0.02 {
                            let r1 = rsq_cap.min(max_rsq_tang(tangs, case_a, k_f, wf_h, 1.0, 2.0 - 2.0 * (k_f as f64) * g));
                            let r2 = rsq_cap / (1.0 + 0.5 / c_lo);
                            cell_f = cell_f.max(opt_aniso_lift(j, prev_fs, 1, cfg.use_n3_hkz3, r1, r2));
                        }
                        if j >= 2 {
                            let r1 = rsq_cap.min(max_rsq_tang(tangs, case_a, k_f, wf_h, (2.0 - c_lo / w_hi).max(0.0), 2.0 - 2.0 * (k_f as f64) * g));
                            cell_f = cell_f.max(opt_aniso_lift(j, prev_fs, 2, cfg.use_n3_hkz3, r1, rsq_cap));
                        }
                    }
                    if s + 2 == j {
                        let wf_h = w_ch.min((k_f as f64) * 0.5);
                        let k_lim2 = (s2_skip.saturating_sub(1)).min(n - j);
                        let mut r1_k2 = rsq_cap;
                        for k2 in 2..=k_lim2 {
                            let rhs = 2.0 - 2.0 * (k2 as f64) * g;
                            let wk = w_ch.min((k2 as f64) * 0.5);
                            r1_k2 = r1_k2.min(max_rsq_tang(tangs, case_a, k2, wk, 2.0, rhs));
                            r1_k2 = r1_k2.min(max_rsq_tang(tangs, false, k2, wk, 2.0, rhs));
                        }
                        if c_lo > 0.02 && j >= 2 {
                            let r1 = r1_k2.min(max_rsq_tang(tangs, case_a, k_f, wf_h, 2.0, 3.0 - 2.0 * (k_f as f64) * g));
                            let r2 = rsq_cap / (1.0 + 0.5 / c_lo);
                            cell_f = cell_f.max(opt_aniso_lift(j, prev_fs, 2, cfg.use_n3_hkz3, r1, r2));
                        }
                        if j >= 3 {
                            let r1 = r1_k2.min(max_rsq_tang(tangs, case_a, k_f, wf_h, (3.0 - c_lo / w_hi).max(0.0), 3.0 - 2.0 * (k_f as f64) * g));
                            cell_f = cell_f.max(opt_aniso_lift(j, prev_fs, 3, cfg.use_n3_hkz3, r1, rsq_cap));
                        }
                    }
                    if s + 3 == j && cfg.use_sjm3 && c_lo > 0.02 && j >= 4 {
                        let wf_h = w_ch.min((k_f as f64) * 0.5);
                        let k_lim2 = (s2_skip.saturating_sub(1)).min(n - j);
                        let k_lim3 = (s3_skip.saturating_sub(1)).min(n - j + 1).min(k_f - 1);
                        let mut r1 = rsq_cap.min(max_rsq_tang(tangs, case_a, k_f, wf_h, 3.0, 4.0 - 2.0 * (k_f as f64) * g));
                        for k2 in 2..=k_lim2 {
                            let rhs = 2.0 - 2.0 * (k2 as f64) * g;
                            let wk = w_ch.min((k2 as f64) * 0.5);
                            r1 = r1.min(max_rsq_tang(tangs, case_a, k2, wk, 2.0, rhs));
                            r1 = r1.min(max_rsq_tang(tangs, false, k2, wk, 2.0, rhs));
                        }
                        for k3 in 3..=k_lim3 {
                            let rhs = 3.0 - 2.0 * (k3 as f64) * g;
                            let wk = w_ch.min((k3 as f64) * 0.5);
                            r1 = r1.min(max_rsq_tang(tangs, case_a, k3, wk, 3.0, rhs));
                            r1 = r1.min(max_rsq_tang(tangs, false, k3, wk, 3.0, rhs));
                        }
                        let r2 = rsq_cap / (1.0 + 0.5 / c_lo);
                        cell_f = cell_f.max(opt_aniso_lift(j, prev_fs, 3, cfg.use_n3_hkz3, r1, r2));
                    }
                    if cell_f < main_f { main_f = cell_f; }
                }
            }
            if main_f <= best_row_f { continue; }
            let r2_f = solve_rank2_cover_f(tangs, n, j, s, w_lo, w_hi, s2_skip, s3_skip, prev_fs, cfg);
            let mut cand = main_f.min(r2_f);
            if cand <= best_row_f { continue; }
            let r3_f = solve_rank3_cover_f(tangs, n, j, s, w_lo, w_hi, s2_skip, s3_skip, prev_fs, cfg);
            cand = cand.min(r3_f);
            if cand > best_row_f { best_row_f = cand; }
        }
    }
    best_row_f
}

fn run_cfg(tangs: &[(f64, f64)], n: usize, m: usize, s_max: usize, w_lo: f64, w_hi: f64, cfg: Cfg) -> (Vec<f64>, f64) {
    let mut fs = Vec::with_capacity(m);
    for j in 1..=m {
        let s_cap = s_max.min(j - 1);
        let mut worst = 1e30_f64;
        for s in 0..=s_cap {
            let f = solve_row_s(tangs, n, j, s, w_lo, w_hi, &fs, cfg);
            if f < worst { worst = f; }
        }
        fs.push(worst);
    }
    let lp = eval_vor2d_n3_log_prod(&fs);
    (fs, lp)
}

fn main() {
    let tangs = build_tangents();
    let base = Cfg { use_sjm3: false, use_r3_flat: false, use_direct_ns: false, use_n3_hkz3: false };
    let c_ab = Cfg { use_sjm3: true,  use_r3_flat: true,  use_direct_ns: false, use_n3_hkz3: false };
    let c_dn = Cfg { use_sjm3: false, use_r3_flat: false, use_direct_ns: true,  use_n3_hkz3: false };
    let c_all = Cfg { use_sjm3: true, use_r3_flat: true,  use_direct_ns: true,  use_n3_hkz3: false };
    let c_all_n3 = Cfg { use_sjm3: true, use_r3_flat: true, use_direct_ns: true, use_n3_hkz3: true };

    for &(k, m) in &[(19usize, 11usize), (20, 12), (21, 13)] {
        let n = k - 1;
        println!("================ k = {} (n = {}, r = 6, m = {}) ================", k, n, m);
        println!("{:<13} | {:>5} | {:>9} | {:>9} | {:>9} | {:>9}",
            "reg (W)", "s_max", "W2-a+b", "+DirectNS", "a+b+DNS", "+N3hkz3");
        println!("{}", "-".repeat(68));
        for &(rname, w_lo, w_hi) in &[("reg17 1.28-40", 1.28, 1.40), ("reg18 1.40-58", 1.40, 1.58)] {
            for &s_max in &[3usize, 4, 6] {
                let (fs0, lp0) = run_cfg(&tangs, n, m, s_max, w_lo, w_hi, base);
                let (_, lp_ab) = run_cfg(&tangs, n, m, s_max, w_lo, w_hi, c_ab);
                let (_, lp_dn) = run_cfg(&tangs, n, m, s_max, w_lo, w_hi, c_dn);
                let (_, lp_all) = run_cfg(&tangs, n, m, s_max, w_lo, w_hi, c_all);
                let (fs_n3, lp_n3) = run_cfg(&tangs, n, m, s_max, w_lo, w_hi, c_all_n3);
                let db = |lp: f64| -> f64 { -0.5 * (n as f64) * (lp - lp0) };
                println!("{:<13} | {:>5} | {:>+9.3} | {:>+9.3} | {:>+9.3} | {:>+9.3}",
                    rname, s_max, db(lp_ab), db(lp_dn), db(lp_all), db(lp_n3));
                if rname.starts_with("reg17") && s_max == 3 {
                    for j in 0..m {
                        println!("   j={:2}: base={:.5} -> +allN3={:.5} ({:+.1}%)",
                            j + 1, fs0[j], fs_n3[j], 100.0 * (fs_n3[j] / fs0[j] - 1.0));
                    }
                }
            }
        }
        println!();
    }
}
