// Diagnose exact s2_skip vs rank2_cover_f vs rank3_cover_f bottleneck on k=19 reg[17] (W in [1.28, 1.40]), s_max=3!
// Compile & run: export PATH="$HOME/.cargo/bin:$PATH" && rustc -O ideas/n3_w2_highw/diag_s2.rs -o /tmp/diag_s2 && /tmp/diag_s2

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

fn check_tang_edge(tangs: &[(f64, f64)], has_max: bool, k: usize, r: f64, w_hi: f64, h_up: f64, rhs_sq: f64) -> bool {
    if k == 0 || r <= 0.0 || h_up <= 0.0 { return true; }
    if rhs_sq <= 0.0 { return false; }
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
    4.0 * r * r * best * h_up <= rhs_sq
}

fn hkz3_tail(l: usize, n3: bool) -> f64 {
    if n3 {
        match l {
            0 => 0.0, 1 => 1.0, 2 => 7.0/4.0, 3 => 29.0/12.0,
            4 => 2.899, 5 => 3.312, 6 => 3.622, 7 => 3.878,
            8 => 4.076, 9 => 4.236, 10 => 4.361, 11 => 4.461,
            12 => 4.540, 13 => 4.603, _ => 1.0 + 0.75 * hkz3_tail(l - 1, true),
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

fn bsearch_r(mut lo: f64, mut hi: f64, f: impl Fn(f64) -> bool) -> f64 {
    for _ in 0..18 {
        let mid = 0.5 * (lo + hi);
        if f(mid) { lo = mid; } else { hi = mid; }
    }
    lo
}

fn max_r_tang(tangs: &[(f64, f64)], has_max: bool, k: usize, w_hi: f64, h_up: f64, rhs: f64) -> f64 {
    bsearch_r(0.0, 0.5, |r| check_tang_edge(tangs, has_max, k, r, w_hi, h_up, rhs * rhs))
}

fn check_r2_cell(
    tangs: &[(f64, f64)], n: usize, j: usize, s: usize, k_g: usize, w_hi: f64,
    case_a: bool, w_lo_c: f64, w_hi_c: f64, lam: f64, r1: f64, r2: f64,
    s2_cap_non_sup: usize,
) -> (bool, &'static str) {
    let g = 1.0 / ((n + 1) as f64);
    let h_off = if lam == 0.0 { 1.0 } else {
        if w_lo_c <= 1e-12 { return (false, "wlo0"); }
        1.0 + lam * lam * 0.5 / w_lo_c
    };
    if 8.0 * r2 * r2 * h_off > (1.0 - 2.0 * g).powi(2) { return (false, "bud2"); }
    if 8.0 * r1 * r1 > (1.0 - 2.0 * g).powi(2) { return (false, "bud1"); }
    let w_g_hi = if case_a { w_hi_c.min((k_g as f64) * 0.5).min(w_hi) }
                 else { w_hi_c.min((k_g as f64) * 0.5).min(w_hi - 0.5) };
    let w_off_hi = if case_a { (w_hi - w_lo_c.max(0.5)).max(0.0) }
                   else { (w_hi - w_lo_c).max(0.0) };
    let h_g = 1.0 + (1.0 - lam).powi(2) * (1.0 - w_lo_c / w_hi).max(0.0);
    let rhs_g = 2.0 - 2.0 * (k_g as f64) * g;
    if rhs_g <= 0.0 || !check_tang_edge(tangs, case_a, k_g, r1, w_g_hi, h_g, rhs_g * rhs_g) {
        return (false, "G*");
    }
    let r_f = j - s + 1;
    for rho in 3..=r_f {
        let max_a = if rho <= j - s { (n + rho).saturating_sub(j + 2 + k_g) }
                    else { n.saturating_sub(s + k_g) };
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
            let direct_ok = rhs_d > 0.0
                && check_tang_edge(tangs, true, k_tot, r2, w_h_t, h_h_t, rhs_d * rhs_d)
                && (case_a || check_tang_edge(tangs, false, k_tot, r2, w_h_f, h_h_f, rhs_d * rhs_d));
            let rhs_s = (rho as f64) - 2.0 - 2.0 * (k_a as f64) * g;
            let split_ok = rhs_s > 0.0
                && check_tang_edge(tangs, !case_a, k_a, r2, w_a, h_a, rhs_s * rhs_s)
                && check_tang_edge(tangs, false, k_a, r2, w_a, h_a, rhs_s * rhs_s);
            if !direct_ok && !split_ok {
                return (false, "sup");
            }
        }
    }
    for rho in 2..=(j - s) {
        let mut max_disj = if rho + 2 <= j - s { (n + rho + 1).saturating_sub(j + k_g) } else { n.saturating_sub(s + k_g) };
        let mut max_sd1 = if rho + 1 <= j - s { (n + rho).saturating_sub(j + k_g) } else { n.saturating_sub(s + k_g) };
        if rho == 2 {
            max_disj = max_disj.min(s2_cap_non_sup);
            max_sd1 = max_sd1.min(s2_cap_non_sup.saturating_sub(1));
        }
        for k_d in 1..=max_disj {
            let w_d = ((k_d as f64) * 0.5).min(w_off_hi);
            let h_d = (rho as f64) + if lam == 0.0 { 0.0 } else { lam * lam * w_d / w_lo_c };
            let rhs = (rho as f64) - 2.0 * (k_d as f64) * g;
            if rhs <= 0.0 || !check_tang_edge(tangs, !case_a, k_d, r2, w_d, h_d, rhs * rhs)
                || !check_tang_edge(tangs, false, k_d, r2, w_d, h_d, rhs * rhs) {
                return (false, if rho == 2 { "ns_r2_disj" } else { "ns_ge3_disj" });
            }
        }
        for k_a in 1..=max_sd1 {
            let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
            let h_a = (rho as f64) + if lam == 0.0 { 0.0 } else { lam * lam * w_a / w_lo_c };
            let rhs = (rho as f64) - 1.0 - 2.0 * (k_a as f64) * g;
            if rhs <= 0.0 || !check_tang_edge(tangs, !case_a, k_a, r2, w_a, h_a, rhs * rhs)
                || !check_tang_edge(tangs, false, k_a, r2, w_a, h_a, rhs * rhs) {
                return (false, if rho == 2 { "ns_r2_sd1" } else { "ns_ge3_sd1" });
            }
        }
    }
    (true, "ok")
}

fn main() {
    let tangs = build_tangents();
    let n = 18usize;
    let g = 1.0 / ((n + 1) as f64);
    let w_lo = 1.28_f64;
    let w_hi = 1.40_f64;
    let r_cap = (1.0 - 2.0 * g) / (8.0_f64).sqrt();
    let prev_fs = vec![0.0011, 0.0022, 0.0038, 0.0055, 0.0120, 0.020, 0.030, 0.042, 0.056, 0.072, 0.090];

    for &j in &[6usize, 8, 10] {
        let s = 0usize;
        let k2_max = n - j;
        println!("\n=== k=19 reg[17] j={} s=0 (k2_max={}, k3_max={}) ===", j, k2_max, n - j + 1);
        for s2_skip in (k2_max.saturating_sub(6).max(3))..=k2_max + 1 {
            // Iso F at s = 0 with s2_skip
            let k2_lim = (s2_skip - 1).min(k2_max);
            let r_r2 = max_r_tang(&tangs, true, k2_lim, w_hi, 2.0, 2.0 - 2.0 * (k2_lim as f64) * g);
            let k3_lim = n - j + 1;
            let r_r3 = max_r_tang(&tangs, true, k3_lim, w_hi, 3.0, 3.0 - 2.0 * (k3_lim as f64) * g);
            let f_iso = 4.0 * r_r2.min(r_r3).powi(2);

            // Rank-2 cover F for k_g = s2_skip (the smallest skipped k_g, usually hardest!)
            let mut f_r2_stock = 1e9_f64;
            let mut f_r2_maxcard = 1e9_f64;
            let mut f_r2_n3 = 1e9_f64;
            let mut worst_why = "";
            if s2_skip <= k2_max {
                for &k_g in &[s2_skip, k2_max] {
                    for &case_a in &[true, false] {
                        let lo: f64 = if case_a { 0.5 } else { 0.0 };
                        let hi: f64 = if case_a { ((k_g as f64) * 0.5).min(w_hi) } else { ((k_g as f64) * 0.5).min(w_hi - 0.5) };
                        let lo = lo.max(w_lo - ((n - k_g) as f64) * 0.5);
                        if lo > hi + 1e-9 { continue; }
                        for bi in 0..8 {
                            let c_lo = lo + (bi as f64) * (hi - lo) / 8.0;
                            let c_hi = c_lo + (hi - lo) / 8.0;
                            let eval_mode = |cap: usize, n3: bool| -> (f64, &'static str) {
                                let mut best = 0.0_f64;
                                let mut why = "";
                                for &a2 in &[0.08_f64, 0.16, 0.25, 0.36, 0.50, 0.65, 0.80, 1.0] {
                                    let inv = 1.0 / a2.sqrt();
                                    if c_lo > 0.02 {
                                        let r1 = bsearch_r(0.0, r_cap, |r| check_r2_cell(&tangs, n, j, s, k_g, w_hi, case_a, c_lo, c_hi, 1.0, r, r * inv, cap).0);
                                        let f = lift_aniso1(j, 4.0 * r1 * r1, a2, &prev_fs, n3);
                                        if f > best {
                                            best = f;
                                            why = check_r2_cell(&tangs, n, j, s, k_g, w_hi, case_a, c_lo, c_hi, 1.0, r1 + 1e-4, (r1 + 1e-4) * inv, cap).1;
                                        }
                                    }
                                    let r1 = bsearch_r(0.0, r_cap, |r| check_r2_cell(&tangs, n, j, s, k_g, w_hi, case_a, c_lo, c_hi, 0.0, r, r * inv, cap).0);
                                    let f = lift_aniso2(j, 4.0 * r1 * r1, a2, &prev_fs, n3);
                                    if f > best {
                                        best = f;
                                        why = check_r2_cell(&tangs, n, j, s, k_g, w_hi, case_a, c_lo, c_hi, 0.0, r1 + 1e-4, (r1 + 1e-4) * inv, cap).1;
                                    }
                                }
                                (best, why)
                            };
                            let (fs0, w0) = eval_mode(n + 1, false);
                            let (fs1, _)  = eval_mode(k_g, false);
                            let (fs2, _)  = eval_mode(k_g, true);
                            if fs0 < f_r2_stock { f_r2_stock = fs0; worst_why = w0; }
                            if fs1 < f_r2_maxcard { f_r2_maxcard = fs1; }
                            if fs2 < f_r2_n3 { f_r2_n3 = fs2; }
                        }
                    }
                }
            }
            println!("  s2_skip={:2}: iso(r2={:.5}, r3={:.5})={:.5} | r2_cov: stock={:.5} ({}) maxcard={:.5} +n3hkz3={:.5}",
                s2_skip, 4.0 * r_r2 * r_r2, 4.0 * r_r3 * r_r3, f_iso,
                f_r2_stock.min(0.99999), worst_why, f_r2_maxcard.min(0.99999), f_r2_n3.min(0.99999));
        }
    }
}
