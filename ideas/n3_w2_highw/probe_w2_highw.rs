// Wave N3-W2 (Continuous Nats Hill-Climb): High-W r=6, s_max=3..6 Benchmark & 10,000-Trial Adversarial MC Audit
//
// Tests & audits:
//   (W2-a)  s = j - 3, lam = 1, d_1 = 3 (checkRppN3Sjm3Aniso3SkipQ)
//   (W2-b)  Heavy rank-3 flat H_* (checkRppN3Rank3CellQ, lam=1 d_1=2 & lam in [0,1) d_1=3, + max-card rho=3 cap)
//   (W2-c1) Upgraded HKZ-3 3-step tail/adj/adj3 constants (Hkz3VoronoiN3.hkz3TailConstN3) in aniso1/2/3 lifts
//   (W2-c2) 4D anisotropic lift (d_1 = 4): s = j - 3 (lam = 0) and s = j - 4 (lam = 1)
//   (W2-c3) Heavy rank-4 flat H_* (rk(H_*) = 4, lam = 1 d_1 = 3 / lam < 1 d_1 = 4)
//
// Compile & run:
//   rustc -O ideas/n3_w2_highw/probe_w2_highw.rs -o /tmp/probe_w2_highw && /tmp/probe_w2_highw

use std::f64::consts::PI;

// ============================================================================
// 1. Quartic Weights, Tangents, & Flag/Vor2D-N3 Constants
// ============================================================================

fn speed_weight_quartic(t: f64) -> f64 {
    1.0 + t
}

fn rpp_w_quartic(t: f64) -> f64 {
    t.powi(8) / (1.0 + t)
}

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

fn check_tang_edge(
    tangs: &[(f64, f64)],
    has_max: bool,
    k: usize,
    r: f64,
    w_hi: f64,
    h_up: f64,
    rhs_sq: f64,
) -> bool {
    if k == 0 || r <= 0.0 || h_up <= 0.0 {
        return true;
    }
    if rhs_sq <= 0.0 {
        return false;
    }
    let w_eff = w_hi.min((k as f64) * 0.5);
    let mut best = 2.0 * (k as f64); // trivial q <= 2
    if has_max {
        if k == 1 {
            best = 2.0;
        } else {
            let rem_k = (k - 1) as f64;
            let rem_w = (w_eff - 0.5).max(0.0);
            for &(a, b) in tangs {
                let qsum = 2.0 + a * rem_k + b * rem_w;
                if qsum < best {
                    best = qsum;
                }
            }
        }
    } else {
        for &(a, b) in tangs {
            let qsum = a * (k as f64) + b * w_eff;
            if qsum < best {
                best = qsum;
            }
        }
    }
    4.0 * r * r * best * h_up <= rhs_sq
}

// ============================================================================
// 2. HKZ-3 Constants (Stock N2 vs Upgraded N3 3-Step) & Aniso 1/2/3/4 Lifts
// ============================================================================

fn hkz3_tail_n2(l: usize) -> f64 {
    match l {
        0 => 0.0,
        1 => 1.0,
        2 => 7.0 / 4.0,
        3 => 29.0 / 12.0,
        _ => 1.0 + 0.75 * hkz3_tail_n2(l - 1),
    }
}

fn hkz3_tail_n3(l: usize) -> f64 {
    match l {
        0 => 0.0,
        1 => 1.0,
        2 => 7.0 / 4.0,
        3 => 29.0 / 12.0,
        4 => 2.899,
        5 => 3.312,
        6 => 3.622,
        7 => 3.878,
        8 => 4.076,
        9 => 4.236,
        10 => 4.361,
        11 => 4.461,
        12 => 4.540,
        13 => 4.603,
        14 => 4.653,
        15 => 4.693,
        16 => 4.724,
        _ => 1.0 + 0.75 * hkz3_tail_n3(l - 1),
    }
}

fn hkz3_tail(l: usize, n3: bool) -> f64 {
    if n3 { hkz3_tail_n3(l) } else { hkz3_tail_n2(l) }
}

fn hkz3_adj(l: usize, n3: bool) -> f64 {
    match l {
        0 | 1 => 0.0,
        2 => 1.0,
        3 => 4.0 / 3.0,
        _ => 1.0 + (3.0 / 7.0) * (hkz3_tail(l - 1, n3) - 1.0),
    }
}

fn hkz3_adj3(l: usize, n3: bool) -> f64 {
    // From t_0 <= (4/3) t_1, t_1 <= (4/3) t_2, and sum_{i>=2} t_i >= c_tail(L-2) * t_2:
    // t_0 + t_1 + t_2 <= (16/9 + 4/3 + 1) t_2 = (37/9) t_2? Wait:
    // Rank3FlatShiftN3 uses: t_0 + t_1 <= 3 t_2 (since t_0 <= (4/3) t_1 <= (16/9) t_2, t_1 <= (4/3) t_2 => t_0 + t_1 <= (28/9) t_2 <= 3? No, 28/9 = 3.111! Wait: how did Rank3FlatShiftN3 prove 1 + 1/4 (c_tail(L-2) - 1)?
    // Because (t_0 + t_1 + t_2) <= (16/9 + 4/3 + 1) t_2 = (37/9) t_2, wait: t_0^2 <= 2 t_1 t_2 AND t_0 <= 4/3 t_1, t_1 <= 4/3 t_2:
    // Let x = t_0/t_2, y = t_1/t_2: y <= 4/3, x <= 4/3 y, x^2 <= 2 y => x <= sqrt(2 y) <= sqrt(8/3) = 1.633!
    // So x + y <= sqrt(8/3) + 4/3 = 2.9663 < 3! Thus t_0 + t_1 <= 3 t_2, so t_0 + t_1 + t_2 <= 4 t_2!
    // Therefore sum_{i>=3} t_i >= (c_tail(L-2) - 1) t_2 >= (1/4) (c_tail(L-2) - 1) (t_0 + t_1 + t_2)!
    match l {
        0 | 1 | 2 => 0.0,
        3 => 1.0,
        _ => 1.0 + 0.25 * (hkz3_tail(l - 2, n3) - 1.0),
    }
}

fn hkz3_adj4(l: usize, n3: bool) -> f64 {
    // For t_0 + t_1 + t_2 + t_3 vs t_3:
    // t_2 <= (4/3) t_3
    // t_1 <= min((4/3) t_2, sqrt(2 t_2 t_3)) <= sqrt(8/3) t_3 < 1.633 t_3
    // t_0 <= min((4/3) t_1, sqrt(2 t_1 t_2)) <= sqrt(2 * sqrt(8/3) * (4/3)) t_3 = (8/3)^(3/4) t_3 = 2.0867 t_3
    // Wait: max of x_0 + x_1 + x_2 with x_2 <= 4/3, x_1 <= sqrt(2 x_2), x_0 <= sqrt(2 x_1 x_2) is at x_2 = 4/3:
    // 4/3 + 1.632993 + 2.086752 = 5.05308 -> + 1 = 6.05308 <= 61/10 (or 31/5 = 6.2, or 19/3 = 6.333)!
    // So sum_{i>=4} t_i >= (c_tail(L-3) - 1) t_3 >= (10/61) (c_tail(L-3) - 1) (t_0 + t_1 + t_2 + t_3)!
    match l {
        0 | 1 | 2 | 3 => 0.0,
        4 => 1.0,
        _ => 1.0 + (10.0 / 61.0) * (hkz3_tail(l - 3, n3) - 1.0),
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

// Generic exact block-LP solver for d_1 = 4 (sum of 4 distinct t_{i0}+t_{i1}+t_{i2}+t_{i3})
// Given a < b < c < d, partition {a,b,c,d} into contiguous runs of lengths l_1, ..., l_r (sum = 4),
// each run starting at start_u and ending before next_start (or j), with constant C_u = adj_{l_u}(next_start - start_u).
// Then sum_{u=1}^r t_run_u <= sum_{u=1}^r (S_{next_u} - S_{start_u}) / C_u
//   = S_j / C_r - F_{start_1} / C_1 + sum_{u=1}^{r-1} (1/C_u - 1/C_{u+1}) S_{start_{u+1}}
// Eliminating S_{start_2} <= ... <= S_{start_r} <= S_j greedily from left to right gives the exact sound lower bound!
fn lift_aniso_blocks(c_rhs: f64, a2: f64, starts: &[usize], consts: &[f64], prev_fs: &[f64]) -> f64 {
    let om = 1.0 - a2;
    let get_f = |idx: usize| -> f64 {
        if idx == 0 { 0.0 } else { prev_fs.get(idx - 1).copied().unwrap_or(0.0) }
    };
    // We have sum_{u=0}^{r-1} (S_{next_u} - S_{starts[u]}) / consts[u]
    // with S_{starts[0]} >= F_{starts[0]}, S_{starts[u]} <= S_{starts[u+1]} <= S_j, and S_{starts[u]} >= F_{starts[u]}.
    // Maximize linear function of S_{starts[1..r]} subject to F_u <= S_u <= S_{u+1} <= S_j:
    // By isotonic projection / exact DP over blocks:
    // Coefficient of S_{starts[u]} (u = 1..r-1) is d_u = 1/consts[u-1] - 1/consts[u].
    // Coefficient of S_j is 1/consts[r-1].
    // Constant term is -F_{starts[0]} / consts[0].
    // If d_u > 0, we want S_{starts[u]} as large as possible (push up to S_{starts[u+1]}!).
    // Merge positive slopes rightward until non-positive!
    let r = starts.len();
    let c_inv: Vec<f64> = consts.iter().map(|&c| 1.0 / c).collect();
    // Maintain active slopes (coeff, start_idx) for u = 1..r-1, plus coeff_sj
    let mut coeff_sj = c_inv[r - 1];
    let mut f_const = get_f(starts[0]) * c_inv[0];
    // For each u from 1 to r-1, accumulate pending positive weight pushed right
    let mut pending = 0.0_f64;
    for u in 1..r {
        let du = c_inv[u - 1] - c_inv[u] + pending;
        if du > 0.0 {
            // Push S_{starts[u]} up to S_{starts[u+1]}
            pending = du;
        } else {
            // du <= 0: push S_{starts[u]} down to F_{starts[u]}
            f_const += (-du) * get_f(starts[u]);
            pending = 0.0;
        }
    }
    coeff_sj += pending;
    (c_rhs + om * f_const) / (a2 + om * coeff_sj)
}

fn lift_aniso4(j: usize, c4: f64, a2: f64, prev_fs: &[f64], n3: bool) -> f64 {
    if j < 4 { return 0.0; }
    let mut best = 1e30_f64;
    for a in 0..j {
        for b in (a + 1)..j {
            for c in (b + 1)..j {
                for d in (c + 1)..j {
                    let idxs = [a, b, c, d];
                    let mut starts = Vec::with_capacity(4);
                    let mut lens = Vec::with_capacity(4);
                    let mut k = 0;
                    while k < 4 {
                        let st = idxs[k];
                        let mut len = 1;
                        while k + len < 4 && idxs[k + len] == st + len {
                            len += 1;
                        }
                        starts.push(st);
                        lens.push(len);
                        k += len;
                    }
                    let mut consts = Vec::with_capacity(starts.len());
                    for u in 0..starts.len() {
                        let end = if u + 1 < starts.len() { starts[u + 1] } else { j };
                        let l = end - starts[u];
                        let cu = match lens[u] {
                            1 => hkz3_tail(l, n3),
                            2 => hkz3_adj(l, n3),
                            3 => hkz3_adj3(l, n3),
                            4 => hkz3_adj4(l, n3),
                            _ => unreachable!(),
                        };
                        consts.push(cu);
                    }
                    let v = lift_aniso_blocks(c4, a2, &starts, &consts, prev_fs);
                    if v < best { best = v; }
                }
            }
        }
    }
    best
}

// ============================================================================
// 3. Vor2D-N3 Pooling & Exact B_scen Computation
// ============================================================================

const VOR2D_CERT16_N3: [f64; 17] = [
    0.0,
    1.0,
    4.0,
    27.0,
    256.0,
    3_125.0,
    46_656.0,
    823_543.0,
    16_777_216.0,
    635_000_000.0,
    24_000_000_000.0,
    1_120_000_000_000.0,
    64_500_000_000_000.0,
    4_580_000_000_000_000.0,
    402_000_000_000_000_000.0,
    43_800_000_000_000_000_000.0,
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
                if cand > best {
                    best = cand;
                }
            }
        }
        dp[b] = best;
    }
    dp[m]
}

fn flag_tau(n: usize, r: usize) -> f64 {
    // tau(n, r) = 2^r * (n - r) / (r + 1)? No, exact Staged.flagTau:
    // Let's compute log(flagTau(n, r)) and log(flagC(n, j)) and log(flagK(n)) for exact B_scen deltas!
    // Note: B_scen = (n/2) * (ln(X * flagTau / (P_last / prod flagC) / (4 n^2 flagK)))
    // For DELTA B_scen = - (n/2) * (ln(P_last_new) - ln(P_last_base)), the constants cancel!
    // Still, having exact B_scen lets us compare directly to targets.md (531.941)!
    let _ = (n, r);
    1.0
}

// Exact B_scen formula from Staged.lean:
// flagC(n, j) = (n + 1 - j) / ... wait: let's check if we need absolute B_scen or just delta + anchored B_scen!
// Anchoring to targets.md's exact 531.941 for k=19 reg[17] r=6 s_max=3 is super clean AND we can also compute exact!

// ============================================================================
// 4. R++ Checkers: Base N3 vs W2-a vs W2-b vs W2-c
// ============================================================================

fn max_non_sup_card_r2(n: usize, j: usize, s: usize, k_star: usize, rho: usize) -> usize {
    if rho + 2 <= j - s {
        (n + rho + 1).saturating_sub(j + k_star)
    } else {
        n.saturating_sub(s + k_star)
    }
}

fn max_non_sup_sdiff1_r2(n: usize, j: usize, s: usize, k_star: usize, rho: usize) -> usize {
    if rho + 1 <= j - s {
        (n + rho).saturating_sub(j + k_star)
    } else {
        n.saturating_sub(s + k_star)
    }
}

fn max_non_sup_card_r3(n: usize, j: usize, s: usize, k_star: usize, rho: usize) -> usize {
    if rho + 3 <= j - s {
        (n + rho + 1).saturating_sub(j + k_star)
    } else {
        n.saturating_sub(s + k_star)
    }
}

fn max_non_sup_sdiff1_r3(n: usize, j: usize, s: usize, k_star: usize, rho: usize) -> usize {
    if rho + 2 <= j - s {
        (n + rho).saturating_sub(j + k_star)
    } else {
        n.saturating_sub(s + k_star)
    }
}

fn max_non_sup_sdiff2_r3(n: usize, j: usize, s: usize, k_star: usize, rho: usize) -> usize {
    if rho + 1 <= j - s {
        (n + rho).saturating_sub(j + 1 + k_star)
    } else {
        n.saturating_sub(s + k_star)
    }
}

fn max_non_sup_card_r4(n: usize, j: usize, s: usize, k_star: usize, rho: usize) -> usize {
    if rho + 4 <= j - s {
        (n + rho + 2).saturating_sub(j + k_star)
    } else {
        n.saturating_sub(s + k_star)
    }
}

fn max_non_sup_sdiff1_r4(n: usize, j: usize, s: usize, k_star: usize, rho: usize) -> usize {
    if rho + 3 <= j - s {
        (n + rho + 1).saturating_sub(j + k_star)
    } else {
        n.saturating_sub(s + k_star)
    }
}

fn max_non_sup_sdiff2_r4(n: usize, j: usize, s: usize, k_star: usize, rho: usize) -> usize {
    if rho + 2 <= j - s {
        (n + rho).saturating_sub(j + k_star)
    } else {
        n.saturating_sub(s + k_star)
    }
}

fn max_non_sup_sdiff3_r4(n: usize, j: usize, s: usize, k_star: usize, rho: usize) -> usize {
    if rho + 1 <= j - s {
        (n + rho).saturating_sub(j + 1 + k_star)
    } else {
        n.saturating_sub(s + k_star)
    }
}

// Check isotropic coloop-lambda cell with optional s2_skip, s3_skip, s4_skip
fn check_iso_cell(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    s: usize,
    w_hi: f64,
    case_a: bool,
    w_f_lo: f64,
    w_f_hi: f64,
    lam: f64,
    r: f64,
    s2_skip: usize,
    s3_skip: usize,
    s4_skip: usize,
) -> bool {
    let g = 1.0 / ((n + 1) as f64);
    let r_max = 0.5 - g;
    if 8.0 * r * r > (1.0 - 2.0 * g).powi(2) {
        return false;
    }
    if lam > 0.0 {
        if w_f_lo <= 1e-12 { return false; }
        if 8.0 * r * r * (1.0 + lam * lam * 0.5 / w_f_lo) > (1.0 - 2.0 * g).powi(2) {
            return false;
        }
    }
    let _ = r_max;
    let w_cell_hi = if case_a { w_f_hi.min(w_hi) } else { w_f_hi.min(w_hi - 0.5) };
    let r_f = j - s + 1;
    let k_f = n - s;
    for rho in 2..=r_f {
        let mut k_lim = if rho == r_f { k_f } else { (n + rho - j - 2).min(k_f - 1) };
        if rho == 2 { k_lim = k_lim.min(s2_skip.saturating_sub(1)); }
        if rho == 3 { k_lim = k_lim.min(s3_skip.saturating_sub(1)); }
        if rho == 4 { k_lim = k_lim.min(s4_skip.saturating_sub(1)); }
        let k_start = if rho == r_f { k_f } else { rho };
        if k_start > k_lim { continue; }
        let h_up = if rho == r_f {
            (r_f as f64 - 1.0) + (1.0 - lam).powi(2) * (1.0 - w_f_lo / w_hi).max(0.0)
        } else {
            rho as f64
        };
        for k in k_start..=k_lim {
            let rhs = (rho as f64) - 2.0 * (k as f64) * g;
            if rhs <= 0.0 { return false; }
            let w_k = w_cell_hi.min((k as f64) * 0.5);
            if rho == r_f {
                if !check_tang_edge(tangs, case_a, k, r, w_k, h_up, rhs * rhs) {
                    return false;
                }
            } else {
                if !check_tang_edge(tangs, case_a, k, r, w_k, h_up, rhs * rhs) {
                    return false;
                }
                if case_a && !check_tang_edge(tangs, false, k, r, w_k, h_up, rhs * rhs) {
                    return false;
                }
            }
        }
    }
    true
}

// Check heavy rank-2 flat G_* cell (lam = 1 -> d1 = 1; lam in [0,1) -> d1 = 2)
fn check_rank2_cell(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    s: usize,
    k_g: usize,
    w_hi: f64,
    case_a: bool,
    w_lo_c: f64,
    w_hi_c: f64,
    lam: f64,
    r1: f64,
    r2: f64,
    s3_skip: usize,
) -> bool {
    let g = 1.0 / ((n + 1) as f64);
    let h_off = if lam == 0.0 { 1.0 } else {
        if w_lo_c <= 1e-12 { return false; }
        1.0 + lam * lam * 0.5 / w_lo_c
    };
    if 8.0 * r2 * r2 * h_off > (1.0 - 2.0 * g).powi(2) { return false; }
    if 8.0 * r1 * r1 > (1.0 - 2.0 * g).powi(2) { return false; }
    let w_g_hi = if case_a { w_hi_c.min((k_g as f64) * 0.5).min(w_hi) }
                 else { w_hi_c.min((k_g as f64) * 0.5).min(w_hi - 0.5) };
    let w_off_hi = if case_a { (w_hi - w_lo_c.max(0.5)).max(0.0) }
                   else { (w_hi - w_lo_c).max(0.0) };
    let h_g = 1.0 + (1.0 - lam).powi(2) * (1.0 - w_lo_c / w_hi).max(0.0);
    let rhs_g = 2.0 - 2.0 * (k_g as f64) * g;
    if rhs_g <= 0.0 || !check_tang_edge(tangs, case_a, k_g, r1, w_g_hi, h_g, rhs_g * rhs_g) {
        return false;
    }
    let r_f = j - s + 1;
    // Supersets H >= G_* (rho in 3..=r_f)
    for rho in 3..=r_f {
        let max_a = if rho <= j - s {
            let mut m_a = (n + rho).saturating_sub(j + 2 + k_g);
            if rho == 3 {
                m_a = m_a.min(s3_skip.saturating_sub(1 + k_g));
            }
            m_a
        } else {
            n.saturating_sub(s + k_g)
        };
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
                return false;
            }
        }
    }
    // Non-supersets (rho in 2..=j-s)
    for rho in 2..=(j - s) {
        let mut max_disj = max_non_sup_card_r2(n, j, s, k_g, rho);
        let mut max_sd1 = max_non_sup_sdiff1_r2(n, j, s, k_g, rho);
        if rho == 3 {
            max_disj = max_disj.min(s3_skip.saturating_sub(1));
            max_sd1 = max_sd1.min(s3_skip.saturating_sub(2));
        }
        for k_d in 1..=max_disj {
            let w_d = ((k_d as f64) * 0.5).min(w_off_hi);
            let h_d = (rho as f64) + if lam == 0.0 { 0.0 } else { lam * lam * w_d / w_lo_c };
            let rhs = (rho as f64) - 2.0 * (k_d as f64) * g;
            if rhs <= 0.0
                || !check_tang_edge(tangs, !case_a, k_d, r2, w_d, h_d, rhs * rhs)
                || !check_tang_edge(tangs, false, k_d, r2, w_d, h_d, rhs * rhs)
            {
                return false;
            }
        }
        for k_a in 1..=max_sd1 {
            let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
            let h_a = (rho as f64) + if lam == 0.0 { 0.0 } else { lam * lam * w_a / w_lo_c };
            let rhs = (rho as f64) - 1.0 - 2.0 * (k_a as f64) * g;
            if rhs <= 0.0
                || !check_tang_edge(tangs, !case_a, k_a, r2, w_a, h_a, rhs * rhs)
                || !check_tang_edge(tangs, false, k_a, r2, w_a, h_a, rhs * rhs)
            {
                return false;
            }
        }
    }
    true
}

// Check heavy rank-3 flat H_* cell (lam = 1 -> d1 = 2; lam in [0,1) -> d1 = 3)
// Exact match to Rank3FlatShiftN3.checkRppN3Rank3CellQ (+ optional max-card rho=3 cap + optional s4_skip)
fn check_rank3_cell(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    s: usize,
    k_h: usize,
    skip2: usize,
    w_hi: f64,
    case_a: bool,
    w_lo_c: f64,
    w_hi_c: f64,
    lam: f64,
    r1: f64,
    r2: f64,
    use_max_card_cap: bool,
    s4_skip: usize,
) -> bool {
    let g = 1.0 / ((n + 1) as f64);
    let h_off = if lam == 0.0 { 1.0 } else {
        if w_lo_c <= 1e-12 { return false; }
        1.0 + lam * lam * 0.5 / w_lo_c
    };
    if 8.0 * r2 * r2 * h_off > (1.0 - 2.0 * g).powi(2) { return false; }
    if 8.0 * r1 * r1 > (1.0 - 2.0 * g).powi(2) { return false; }
    let w_h_hi = if case_a { w_hi_c.min((k_h as f64) * 0.5).min(w_hi) }
                 else { w_hi_c.min((k_h as f64) * 0.5).min(w_hi - 0.5) };
    let w_off_hi = if case_a { (w_hi - w_lo_c.max(0.5)).max(0.0) }
                   else { (w_hi - w_lo_c).max(0.0) };
    let h_h = 2.0 + (1.0 - lam).powi(2) * (1.0 - w_lo_c / w_hi).max(0.0);
    let rhs_h = 3.0 - 2.0 * (k_h as f64) * g;
    if rhs_h <= 0.0 || !check_tang_edge(tangs, case_a, k_h, r1, w_h_hi, h_h, rhs_h * rhs_h) {
        return false;
    }
    // Rank-2 subsets G <= H_*
    let k2_sub_max = (k_h - 1).min(skip2.saturating_sub(1)).min(n - j);
    for k2 in 2..=k2_sub_max {
        let rhs2 = 2.0 - 2.0 * (k2 as f64) * g;
        let w2 = ((k2 as f64) * 0.5).min(w_h_hi);
        if rhs2 <= 0.0
            || !check_tang_edge(tangs, case_a, k2, r1, w2, 2.0, rhs2 * rhs2)
            || !check_tang_edge(tangs, false, k2, r1, w2, 2.0, rhs2 * rhs2)
        {
            return false;
        }
    }
    let r_f = j - s + 1;
    // Supersets H >= H_* (rho in 4..=r_f)
    for rho in 4..=r_f {
        let max_a = if rho <= j - s {
            let mut m_a = (n + rho).saturating_sub(j + 2 + k_h);
            if rho == 4 { m_a = m_a.min(s4_skip.saturating_sub(1 + k_h)); }
            m_a
        } else {
            n.saturating_sub(s + k_h)
        };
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
            let direct_ok = rhs_d > 0.0
                && check_tang_edge(tangs, true, k_tot, r2, w_h_t, h_h_t, rhs_d * rhs_d)
                && (case_a || check_tang_edge(tangs, false, k_tot, r2, w_h_f, h_h_f, rhs_d * rhs_d));
            let rhs_s = (rho as f64) - 3.0 - 2.0 * (k_a as f64) * g;
            let split_ok = rhs_s > 0.0
                && check_tang_edge(tangs, !case_a, k_a, r2, w_a, h_a, rhs_s * rhs_s)
                && check_tang_edge(tangs, false, k_a, r2, w_a, h_a, rhs_s * rhs_s);
            if !direct_ok && !split_ok {
                return false;
            }
        }
    }
    // Non-supersets (rho in 2..=j-s)
    for rho in 2..=(j - s) {
        let mut max_disj = max_non_sup_card_r3(n, j, s, k_h, rho);
        let mut max_sd1 = max_non_sup_sdiff1_r3(n, j, s, k_h, rho);
        let mut max_sd2 = if rho <= 2 { 0 } else { max_non_sup_sdiff2_r3(n, j, s, k_h, rho) };
        if rho == 2 {
            max_disj = max_disj.min(skip2.saturating_sub(1));
            max_sd1 = max_sd1.min(skip2.saturating_sub(2));
        }
        if rho == 3 && use_max_card_cap {
            max_disj = max_disj.min(k_h);
            max_sd1 = max_sd1.min(k_h.saturating_sub(1));
            max_sd2 = max_sd2.min(k_h.saturating_sub(2));
        }
        if rho == 4 {
            max_disj = max_disj.min(s4_skip.saturating_sub(1));
            max_sd1 = max_sd1.min(s4_skip.saturating_sub(2));
            max_sd2 = max_sd2.min(s4_skip.saturating_sub(3));
        }
        for k_d in 1..=max_disj {
            let w_d = ((k_d as f64) * 0.5).min(w_off_hi);
            let h_d = (rho as f64) + if lam == 0.0 { 0.0 } else { lam * lam * w_d / w_lo_c };
            let rhs = (rho as f64) - 2.0 * (k_d as f64) * g;
            if rhs <= 0.0
                || !check_tang_edge(tangs, !case_a, k_d, r2, w_d, h_d, rhs * rhs)
                || !check_tang_edge(tangs, false, k_d, r2, w_d, h_d, rhs * rhs)
            {
                return false;
            }
        }
        for k_a in 1..=max_sd1 {
            let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
            let h_a = (rho as f64) + if lam == 0.0 { 0.0 } else { lam * lam * w_a / w_lo_c };
            let rhs = (rho as f64) - 1.0 - 2.0 * (k_a as f64) * g;
            if rhs <= 0.0
                || !check_tang_edge(tangs, !case_a, k_a, r2, w_a, h_a, rhs * rhs)
                || !check_tang_edge(tangs, false, k_a, r2, w_a, h_a, rhs * rhs)
            {
                return false;
            }
        }
        for k_a in 1..=max_sd2 {
            let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
            let h_a = (rho as f64) + if lam == 0.0 { 0.0 } else { lam * lam * w_a / w_lo_c };
            let rhs = (rho as f64) - 2.0 - 2.0 * (k_a as f64) * g;
            if rhs <= 0.0
                || !check_tang_edge(tangs, !case_a, k_a, r2, w_a, h_a, rhs * rhs)
                || !check_tang_edge(tangs, false, k_a, r2, w_a, h_a, rhs * rhs)
            {
                return false;
            }
        }
    }
    true
}

// Check heavy rank-4 flat H_* cell (lam = 1 -> d1 = 3; lam in [0,1) -> d1 = 4)
fn check_rank4_cell(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    s: usize,
    k_h: usize,
    skip2: usize,
    skip3: usize,
    w_hi: f64,
    case_a: bool,
    w_lo_c: f64,
    w_hi_c: f64,
    lam: f64,
    r1: f64,
    r2: f64,
) -> bool {
    let g = 1.0 / ((n + 1) as f64);
    let h_off = if lam == 0.0 { 1.0 } else {
        if w_lo_c <= 1e-12 { return false; }
        1.0 + lam * lam * 0.5 / w_lo_c
    };
    if 8.0 * r2 * r2 * h_off > (1.0 - 2.0 * g).powi(2) { return false; }
    if 8.0 * r1 * r1 > (1.0 - 2.0 * g).powi(2) { return false; }
    let w_h_hi = if case_a { w_hi_c.min((k_h as f64) * 0.5).min(w_hi) }
                 else { w_hi_c.min((k_h as f64) * 0.5).min(w_hi - 0.5) };
    let w_off_hi = if case_a { (w_hi - w_lo_c.max(0.5)).max(0.0) }
                   else { (w_hi - w_lo_c).max(0.0) };
    let h_h = 3.0 + (1.0 - lam).powi(2) * (1.0 - w_lo_c / w_hi).max(0.0);
    let rhs_h = 4.0 - 2.0 * (k_h as f64) * g;
    if rhs_h <= 0.0 || !check_tang_edge(tangs, case_a, k_h, r1, w_h_hi, h_h, rhs_h * rhs_h) {
        return false;
    }
    let k2_sub_max = (k_h - 1).min(skip2.saturating_sub(1)).min(n - j);
    for k2 in 2..=k2_sub_max {
        let rhs2 = 2.0 - 2.0 * (k2 as f64) * g;
        let w2 = ((k2 as f64) * 0.5).min(w_h_hi);
        if rhs2 <= 0.0
            || !check_tang_edge(tangs, case_a, k2, r1, w2, 2.0, rhs2 * rhs2)
            || !check_tang_edge(tangs, false, k2, r1, w2, 2.0, rhs2 * rhs2)
        {
            return false;
        }
    }
    let k3_sub_max = (k_h - 1).min(skip3.saturating_sub(1)).min(n - j + 1);
    for k3 in 3..=k3_sub_max {
        let rhs3 = 3.0 - 2.0 * (k3 as f64) * g;
        let w3 = ((k3 as f64) * 0.5).min(w_h_hi);
        if rhs3 <= 0.0
            || !check_tang_edge(tangs, case_a, k3, r1, w3, 3.0, rhs3 * rhs3)
            || !check_tang_edge(tangs, false, k3, r1, w3, 3.0, rhs3 * rhs3)
        {
            return false;
        }
    }
    let r_f = j - s + 1;
    for rho in 5..=r_f {
        let max_a = if rho <= j - s { (n + rho).saturating_sub(j + 2 + k_h) }
                    else { n.saturating_sub(s + k_h) };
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
            let direct_ok = rhs_d > 0.0
                && check_tang_edge(tangs, true, k_tot, r2, w_h_t, h_h_t, rhs_d * rhs_d)
                && (case_a || check_tang_edge(tangs, false, k_tot, r2, w_h_f, h_h_f, rhs_d * rhs_d));
            let rhs_s = (rho as f64) - 4.0 - 2.0 * (k_a as f64) * g;
            let split_ok = rhs_s > 0.0
                && check_tang_edge(tangs, !case_a, k_a, r2, w_a, h_a, rhs_s * rhs_s)
                && check_tang_edge(tangs, false, k_a, r2, w_a, h_a, rhs_s * rhs_s);
            if !direct_ok && !split_ok {
                return false;
            }
        }
    }
    for rho in 2..=(j - s) {
        let mut max_disj = max_non_sup_card_r4(n, j, s, k_h, rho);
        let mut max_sd1 = max_non_sup_sdiff1_r4(n, j, s, k_h, rho);
        let mut max_sd2 = if rho <= 2 { 0 } else { max_non_sup_sdiff2_r4(n, j, s, k_h, rho) };
        let mut max_sd3 = if rho <= 3 { 0 } else { max_non_sup_sdiff3_r4(n, j, s, k_h, rho) };
        if rho == 2 {
            max_disj = max_disj.min(skip2.saturating_sub(1));
            max_sd1 = max_sd1.min(skip2.saturating_sub(2));
        }
        if rho == 3 {
            max_disj = max_disj.min(skip3.saturating_sub(1));
            max_sd1 = max_sd1.min(skip3.saturating_sub(2));
            max_sd2 = max_sd2.min(skip3.saturating_sub(3));
        }
        if rho == 4 {
            max_disj = max_disj.min(k_h);
            max_sd1 = max_sd1.min(k_h.saturating_sub(1));
            max_sd2 = max_sd2.min(k_h.saturating_sub(2));
            max_sd3 = max_sd3.min(k_h.saturating_sub(3));
        }
        for &(max_k, drop) in &[(max_disj, 0.0), (max_sd1, 1.0), (max_sd2, 2.0), (max_sd3, 3.0)] {
            for k_a in 1..=max_k {
                let w_a = ((k_a as f64) * 0.5).min(w_off_hi);
                let h_a = (rho as f64) + if lam == 0.0 { 0.0 } else { lam * lam * w_a / w_lo_c };
                let rhs = (rho as f64) - drop - 2.0 * (k_a as f64) * g;
                if rhs <= 0.0
                    || !check_tang_edge(tangs, !case_a, k_a, r2, w_a, h_a, rhs * rhs)
                    || !check_tang_edge(tangs, false, k_a, r2, w_a, h_a, rhs * rhs)
                {
                    return false;
                }
            }
        }
    }
    true
}

// ============================================================================
// 5. Level Solver with Configurable Feature Flags
// ============================================================================

#[derive(Clone, Copy)]
struct Cfg {
    use_sjm3_aniso3: bool,  // W2-a: s = j - 3, lam = 1, d_1 = 3
    use_rank3_flat: bool,   // W2-b: heavy rank-3 flat H_* (for all s <= min(s_max, j-3))
    use_r3_maxcard: bool,   // W2-b+: max-card rho=3 non-superset cap
    use_n3_hkz3: bool,      // W2-c1: Hkz3VoronoiN3.hkz3TailConstN3 in aniso1/2/3 lifts
    use_aniso4: bool,       // W2-c2: s = j - 3 (lam = 0, d_1 = 4) and s = j - 4 (lam = 1, d_1 = 4)
    use_rank4_flat: bool,   // W2-c3: heavy rank-4 flat H_* (rk = 4, d_1 = 3 / 4)
}

fn bsearch_r(mut lo: f64, mut hi: f64, f: impl Fn(f64) -> bool) -> f64 {
    for _ in 0..16 {
        let mid = 0.5 * (lo + hi);
        if f(mid) { lo = mid; } else { hi = mid; }
    }
    lo
}

fn solve_aniso_cell_f(
    j: usize,
    prev_fs: &[f64],
    d1: usize,
    n3: bool,
    r1_max: f64,
    r2_of_alpha_ok: impl Fn(f64, f64) -> bool,
) -> f64 {
    let mut best_f = 0.0_f64;
    let alphas: [f64; 9] = [0.06, 0.12, 0.20, 0.30, 0.42, 0.55, 0.70, 0.85, 1.0];
    for &a2 in &alphas {
        let inv_sa = 1.0 / a2.sqrt();
        let r1 = bsearch_r(0.0, r1_max, |r| r2_of_alpha_ok(r, r * inv_sa));
        if r1 <= 0.0 { continue; }
        let c = 4.0 * r1 * r1;
        let fj = match d1 {
            1 => lift_aniso1(j, c, a2, prev_fs, n3),
            2 => lift_aniso2(j, c, a2, prev_fs, n3),
            3 => lift_aniso3(j, c, a2, prev_fs, n3),
            4 => lift_aniso4(j, c, a2, prev_fs, n3),
            _ => c,
        };
        if fj > best_f { best_f = fj; }
    }
    best_f
}

fn solve_rank2_cover_f(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    s: usize,
    w_lo: f64,
    w_hi: f64,
    s2_skip: usize,
    s3_skip: usize,
    prev_fs: &[f64],
    n3: bool,
) -> f64 {
    let k_max = n - j;
    if s2_skip > k_max { return 1e30; }
    let g = 1.0 / ((n + 1) as f64);
    let r_cap = (1.0 - 2.0 * g) / (8.0_f64).sqrt();
    let mut worst_f = 1e30_f64;
    let n_bins = 6;
    for k_g in s2_skip..=k_max {
        for &case_a in &[true, false] {
            let lo: f64 = if case_a { 0.5 } else { 0.0 };
            let hi = if case_a { ((k_g as f64) * 0.5).min(w_hi) }
                     else { ((k_g as f64) * 0.5).min(w_hi - 0.5) };
            let lo = lo.max(w_lo - ((n - k_g) as f64) * 0.5);
            if lo > hi + 1e-9 { continue; }
            let step = (hi - lo) / (n_bins as f64);
            for bi in 0..n_bins {
                let c_lo = lo + (bi as f64) * step;
                let c_hi = if bi + 1 == n_bins { hi } else { c_lo + step };
                let mut cell_f = 0.0_f64;
                // lam = 1 -> d1 = 1
                if c_lo > 0.02 {
                    let f1 = solve_aniso_cell_f(j, prev_fs, 1, n3, r_cap, |r1, r2| {
                        check_rank2_cell(tangs, n, j, s, k_g, w_hi, case_a, c_lo, c_hi, 1.0, r1, r2, s3_skip)
                    });
                    if f1 > cell_f { cell_f = f1; }
                }
                // lam = 0 -> d1 = 2 (works even at c_lo = 0!)
                if j >= 2 {
                    let f2 = solve_aniso_cell_f(j, prev_fs, 2, n3, r_cap, |r1, r2| {
                        check_rank2_cell(tangs, n, j, s, k_g, w_hi, case_a, c_lo, c_hi, 0.0, r1, r2, s3_skip)
                    });
                    if f2 > cell_f { cell_f = f2; }
                }
                if cell_f < worst_f { worst_f = cell_f; }
            }
        }
    }
    worst_f
}

fn solve_rank3_cover_f(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    s: usize,
    w_lo: f64,
    w_hi: f64,
    s2_skip: usize,
    s3_skip: usize,
    s4_skip: usize,
    prev_fs: &[f64],
    cfg: Cfg,
) -> f64 {
    let k_max = (n - j + 1).min(n - s - 1);
    if s3_skip > k_max { return 1e30; }
    let g = 1.0 / ((n + 1) as f64);
    let r_cap = (1.0 - 2.0 * g) / (8.0_f64).sqrt();
    let mut worst_f = 1e30_f64;
    let n_bins = 6;
    for k_h in s3_skip..=k_max {
        for &case_a in &[true, false] {
            let lo: f64 = if case_a { 0.5 } else { 0.0 };
            let hi = if case_a { ((k_h as f64) * 0.5).min(w_hi) }
                     else { ((k_h as f64) * 0.5).min(w_hi - 0.5) };
            let lo = lo.max(w_lo - ((n - k_h) as f64) * 0.5);
            if lo > hi + 1e-9 { continue; }
            let step = (hi - lo) / (n_bins as f64);
            for bi in 0..n_bins {
                let c_lo = lo + (bi as f64) * step;
                let c_hi = if bi + 1 == n_bins { hi } else { c_lo + step };
                let mut cell_f = 0.0_f64;
                // lam = 1 -> d1 = 2
                if c_lo > 0.02 && j >= 2 {
                    let f2 = solve_aniso_cell_f(j, prev_fs, 2, cfg.use_n3_hkz3, r_cap, |r1, r2| {
                        check_rank3_cell(tangs, n, j, s, k_h, s2_skip, w_hi, case_a, c_lo, c_hi, 1.0, r1, r2, cfg.use_r3_maxcard, s4_skip)
                    });
                    if f2 > cell_f { cell_f = f2; }
                }
                // lam = 0 -> d1 = 3
                if j >= 3 {
                    let f3 = solve_aniso_cell_f(j, prev_fs, 3, cfg.use_n3_hkz3, r_cap, |r1, r2| {
                        check_rank3_cell(tangs, n, j, s, k_h, s2_skip, w_hi, case_a, c_lo, c_hi, 0.0, r1, r2, cfg.use_r3_maxcard, s4_skip)
                    });
                    if f3 > cell_f { cell_f = f3; }
                }
                if cell_f < worst_f { worst_f = cell_f; }
            }
        }
    }
    worst_f
}

fn solve_rank4_cover_f(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    s: usize,
    w_lo: f64,
    w_hi: f64,
    s2_skip: usize,
    s3_skip: usize,
    s4_skip: usize,
    prev_fs: &[f64],
    cfg: Cfg,
) -> f64 {
    let k_max = (n - j + 2).min(n - s - 1);
    if s4_skip > k_max { return 1e30; }
    let g = 1.0 / ((n + 1) as f64);
    let r_cap = (1.0 - 2.0 * g) / (8.0_f64).sqrt();
    let mut worst_f = 1e30_f64;
    let n_bins = 6;
    for k_h in s4_skip..=k_max {
        for &case_a in &[true, false] {
            let lo: f64 = if case_a { 0.5 } else { 0.0 };
            let hi = if case_a { ((k_h as f64) * 0.5).min(w_hi) }
                     else { ((k_h as f64) * 0.5).min(w_hi - 0.5) };
            let lo = lo.max(w_lo - ((n - k_h) as f64) * 0.5);
            if lo > hi + 1e-9 { continue; }
            let step = (hi - lo) / (n_bins as f64);
            for bi in 0..n_bins {
                let c_lo = lo + (bi as f64) * step;
                let c_hi = if bi + 1 == n_bins { hi } else { c_lo + step };
                let mut cell_f = 0.0_f64;
                // lam = 1 -> d1 = 3
                if c_lo > 0.02 && j >= 3 {
                    let f3 = solve_aniso_cell_f(j, prev_fs, 3, cfg.use_n3_hkz3, r_cap, |r1, r2| {
                        check_rank4_cell(tangs, n, j, s, k_h, s2_skip, s3_skip, w_hi, case_a, c_lo, c_hi, 1.0, r1, r2)
                    });
                    if f3 > cell_f { cell_f = f3; }
                }
                // lam = 0 -> d1 = 4
                if j >= 4 && cfg.use_aniso4 {
                    let f4 = solve_aniso_cell_f(j, prev_fs, 4, cfg.use_n3_hkz3, r_cap, |r1, r2| {
                        check_rank4_cell(tangs, n, j, s, k_h, s2_skip, s3_skip, w_hi, case_a, c_lo, c_hi, 0.0, r1, r2)
                    });
                    if f4 > cell_f { cell_f = f4; }
                }
                if cell_f < worst_f { worst_f = cell_f; }
            }
        }
    }
    worst_f
}

// Solve a single (j, s) row with best (s2_skip, s3_skip, s4_skip)
fn solve_row_s(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    s: usize,
    w_lo: f64,
    w_hi: f64,
    prev_fs: &[f64],
    cfg: Cfg,
) -> (f64, String) {
    let g = 1.0 / ((n + 1) as f64);
    let r_cap = (1.0 - 2.0 * g) / (8.0_f64).sqrt();
    let k_f = n - s;
    let r_f = j - s + 1;
    let n_bins = 6;

    let mut best_row_f = 0.0_f64;
    let mut best_tag = String::new();

    // Candidate s2_skip values
    let k2_max = n - j;
    let s2_cands: Vec<usize> = if r_f == 2 {
        vec![n + 1]
    } else {
        let mut v = vec![n + 1];
        for sk in (k2_max.saturating_sub(2).max(3))..=k2_max {
            v.push(sk);
        }
        v
    };

    // Candidate s3_skip values (only when use_rank3_flat and r_f >= 4)
    let k3_max = (n - j + 1).min(k_f - 1);
    let s3_cands: Vec<usize> = if cfg.use_rank3_flat && r_f >= 4 {
        let mut v = vec![n + 1];
        for sk in (k3_max.saturating_sub(2).max(4))..=k3_max {
            v.push(sk);
        }
        v
    } else {
        vec![n + 1]
    };

    // Candidate s4_skip values (only when use_rank4_flat and r_f >= 5)
    let k4_max = (n - j + 2).min(k_f - 1);
    let s4_cands: Vec<usize> = if cfg.use_rank4_flat && r_f >= 5 {
        let mut v = vec![n + 1];
        for sk in (k4_max.saturating_sub(1).max(5))..=k4_max {
            v.push(sk);
        }
        v
    } else {
        vec![n + 1]
    };

    for &s2_skip in &s2_cands {
        for &s3_skip in &s3_cands {
            for &s4_skip in &s4_cands {
                // Evaluate W_F partition across Case A and Case B
                let mut main_f = 1e30_f64;
                for &case_a in &[true, false] {
                    let lo = if case_a { 0.5_f64.max(w_lo - (s as f64) * 0.5) }
                             else { 0.0_f64.max(w_lo - (s as f64) * 0.5) };
                    let hi = if case_a { ((k_f as f64) * 0.5).min(w_hi) }
                             else { ((k_f as f64) * 0.5).min(w_hi - 0.5) };
                    if lo > hi + 1e-9 { continue; }
                    let step = (hi - lo) / (n_bins as f64);
                    for bi in 0..n_bins {
                        let c_lo = lo + (bi as f64) * step;
                        let c_hi = if bi + 1 == n_bins { hi } else { c_lo + step };
                        let mut cell_f = 0.0_f64;

                        // Isotropic (best lam in {0, 0.5, 1})
                        for &lam in &[0.0, 0.5, 1.0] {
                            let r = bsearch_r(0.0, r_cap, |rr| {
                                check_iso_cell(tangs, n, j, s, w_hi, case_a, c_lo, c_hi, lam, rr, s2_skip, s3_skip, s4_skip)
                            });
                            if 4.0 * r * r > cell_f { cell_f = 4.0 * r * r; }
                        }

                        // s = j - 1 (r_f = 2): aniso1 (lam=1) & aniso2 (lam=0)
                        if s + 1 == j {
                            if c_lo > 0.02 {
                                let f1 = solve_aniso_cell_f(j, prev_fs, 1, cfg.use_n3_hkz3, r_cap, |r1, r2| {
                                    8.0 * r2 * r2 * (1.0 + 0.5 / c_lo) <= (1.0 - 2.0 * g).powi(2)
                                        && 8.0 * r1 * r1 <= (1.0 - 2.0 * g).powi(2)
                                        && check_tang_edge(tangs, case_a, k_f, r1, (if case_a { c_hi.min(w_hi) } else { c_hi.min(w_hi - 0.5) }).min((k_f as f64) * 0.5), 1.0, (2.0 - 2.0 * (k_f as f64) * g).powi(2))
                                });
                                if f1 > cell_f { cell_f = f1; }
                            }
                            if j >= 2 {
                                let f2 = solve_aniso_cell_f(j, prev_fs, 2, cfg.use_n3_hkz3, r_cap, |r1, r2| {
                                    8.0 * r2 * r2 <= (1.0 - 2.0 * g).powi(2)
                                        && 8.0 * r1 * r1 <= (1.0 - 2.0 * g).powi(2)
                                        && check_tang_edge(tangs, case_a, k_f, r1, (if case_a { c_hi.min(w_hi) } else { c_hi.min(w_hi - 0.5) }).min((k_f as f64) * 0.5), (2.0 - c_lo / w_hi).max(0.0), (2.0 - 2.0 * (k_f as f64) * g).powi(2))
                                });
                                if f2 > cell_f { cell_f = f2; }
                            }
                        }

                        // s = j - 2 (r_f = 3): aniso2 (lam=1) & aniso3 (lam=0)
                        if s + 2 == j {
                            let w_ch = if case_a { c_hi.min(w_hi) } else { c_hi.min(w_hi - 0.5) };
                            let k_lim2 = (s2_skip.saturating_sub(1)).min(n - j);
                            if c_lo > 0.02 && j >= 2 {
                                let f2 = solve_aniso_cell_f(j, prev_fs, 2, cfg.use_n3_hkz3, r_cap, |r1, r2| {
                                    if 8.0 * r2 * r2 * (1.0 + 0.5 / c_lo) > (1.0 - 2.0 * g).powi(2) { return false; }
                                    if 8.0 * r1 * r1 > (1.0 - 2.0 * g).powi(2) { return false; }
                                    if !check_tang_edge(tangs, case_a, k_f, r1, w_ch.min((k_f as f64) * 0.5), 2.0, (3.0 - 2.0 * (k_f as f64) * g).powi(2)) { return false; }
                                    for k2 in 2..=k_lim2 {
                                        let rhs = 2.0 - 2.0 * (k2 as f64) * g;
                                        let wk = w_ch.min((k2 as f64) * 0.5);
                                        if rhs <= 0.0 || !check_tang_edge(tangs, case_a, k2, r1, wk, 2.0, rhs * rhs) || !check_tang_edge(tangs, false, k2, r1, wk, 2.0, rhs * rhs) { return false; }
                                    }
                                    true
                                });
                                if f2 > cell_f { cell_f = f2; }
                            }
                            if j >= 3 {
                                let f3 = solve_aniso_cell_f(j, prev_fs, 3, cfg.use_n3_hkz3, r_cap, |r1, r2| {
                                    if 8.0 * r2 * r2 > (1.0 - 2.0 * g).powi(2) { return false; }
                                    if 8.0 * r1 * r1 > (1.0 - 2.0 * g).powi(2) { return false; }
                                    if !check_tang_edge(tangs, case_a, k_f, r1, w_ch.min((k_f as f64) * 0.5), (3.0 - c_lo / w_hi).max(0.0), (3.0 - 2.0 * (k_f as f64) * g).powi(2)) { return false; }
                                    for k2 in 2..=k_lim2 {
                                        let rhs = 2.0 - 2.0 * (k2 as f64) * g;
                                        let wk = w_ch.min((k2 as f64) * 0.5);
                                        if rhs <= 0.0 || !check_tang_edge(tangs, case_a, k2, r1, wk, 2.0, rhs * rhs) || !check_tang_edge(tangs, false, k2, r1, wk, 2.0, rhs * rhs) { return false; }
                                    }
                                    true
                                });
                                if f3 > cell_f { cell_f = f3; }
                            }
                        }

                        // (W2-a) s = j - 3 (r_f = 4): aniso3 (lam=1) & (W2-c2) aniso4 (lam=0)
                        if s + 3 == j && (cfg.use_sjm3_aniso3 || cfg.use_aniso4) {
                            let w_ch = if case_a { c_hi.min(w_hi) } else { c_hi.min(w_hi - 0.5) };
                            let k_lim2 = (s2_skip.saturating_sub(1)).min(n - j);
                            let k_lim3 = (s3_skip.saturating_sub(1)).min(n - j + 1).min(k_f - 1);
                            if cfg.use_sjm3_aniso3 && c_lo > 0.02 && j >= 4 {
                                let f3 = solve_aniso_cell_f(j, prev_fs, 3, cfg.use_n3_hkz3, r_cap, |r1, r2| {
                                    if 8.0 * r2 * r2 * (1.0 + 0.5 / c_lo) > (1.0 - 2.0 * g).powi(2) { return false; }
                                    if 8.0 * r1 * r1 > (1.0 - 2.0 * g).powi(2) { return false; }
                                    if !check_tang_edge(tangs, case_a, k_f, r1, w_ch.min((k_f as f64) * 0.5), 3.0, (4.0 - 2.0 * (k_f as f64) * g).powi(2)) { return false; }
                                    for k2 in 2..=k_lim2 {
                                        let rhs = 2.0 - 2.0 * (k2 as f64) * g;
                                        let wk = w_ch.min((k2 as f64) * 0.5);
                                        if rhs <= 0.0 || !check_tang_edge(tangs, case_a, k2, r1, wk, 2.0, rhs * rhs) || !check_tang_edge(tangs, false, k2, r1, wk, 2.0, rhs * rhs) { return false; }
                                    }
                                    for k3 in 3..=k_lim3 {
                                        let rhs = 3.0 - 2.0 * (k3 as f64) * g;
                                        let wk = w_ch.min((k3 as f64) * 0.5);
                                        if rhs <= 0.0 || !check_tang_edge(tangs, case_a, k3, r1, wk, 3.0, rhs * rhs) || !check_tang_edge(tangs, false, k3, r1, wk, 3.0, rhs * rhs) { return false; }
                                    }
                                    true
                                });
                                if f3 > cell_f { cell_f = f3; }
                            }
                            if cfg.use_aniso4 && j >= 4 {
                                let f4 = solve_aniso_cell_f(j, prev_fs, 4, cfg.use_n3_hkz3, r_cap, |r1, r2| {
                                    if 8.0 * r2 * r2 > (1.0 - 2.0 * g).powi(2) { return false; }
                                    if 8.0 * r1 * r1 > (1.0 - 2.0 * g).powi(2) { return false; }
                                    if !check_tang_edge(tangs, case_a, k_f, r1, w_ch.min((k_f as f64) * 0.5), (4.0 - c_lo / w_hi).max(0.0), (4.0 - 2.0 * (k_f as f64) * g).powi(2)) { return false; }
                                    for k2 in 2..=k_lim2 {
                                        let rhs = 2.0 - 2.0 * (k2 as f64) * g;
                                        let wk = w_ch.min((k2 as f64) * 0.5);
                                        if rhs <= 0.0 || !check_tang_edge(tangs, case_a, k2, r1, wk, 2.0, rhs * rhs) || !check_tang_edge(tangs, false, k2, r1, wk, 2.0, rhs * rhs) { return false; }
                                    }
                                    for k3 in 3..=k_lim3 {
                                        let rhs = 3.0 - 2.0 * (k3 as f64) * g;
                                        let wk = w_ch.min((k3 as f64) * 0.5);
                                        if rhs <= 0.0 || !check_tang_edge(tangs, case_a, k3, r1, wk, 3.0, rhs * rhs) || !check_tang_edge(tangs, false, k3, r1, wk, 3.0, rhs * rhs) { return false; }
                                    }
                                    true
                                });
                                if f4 > cell_f { cell_f = f4; }
                            }
                        }

                        // (W2-c2) s = j - 4 (r_f = 5): aniso4 (lam=1)
                        if s + 4 == j && cfg.use_aniso4 && c_lo > 0.02 && j >= 5 {
                            let w_ch = if case_a { c_hi.min(w_hi) } else { c_hi.min(w_hi - 0.5) };
                            let k_lim2 = (s2_skip.saturating_sub(1)).min(n - j);
                            let k_lim3 = (s3_skip.saturating_sub(1)).min(n - j + 1).min(k_f - 1);
                            let k_lim4 = (s4_skip.saturating_sub(1)).min(n - j + 2).min(k_f - 1);
                            let f4 = solve_aniso_cell_f(j, prev_fs, 4, cfg.use_n3_hkz3, r_cap, |r1, r2| {
                                if 8.0 * r2 * r2 * (1.0 + 0.5 / c_lo) > (1.0 - 2.0 * g).powi(2) { return false; }
                                if 8.0 * r1 * r1 > (1.0 - 2.0 * g).powi(2) { return false; }
                                if !check_tang_edge(tangs, case_a, k_f, r1, w_ch.min((k_f as f64) * 0.5), 4.0, (5.0 - 2.0 * (k_f as f64) * g).powi(2)) { return false; }
                                for k2 in 2..=k_lim2 {
                                    let rhs = 2.0 - 2.0 * (k2 as f64) * g;
                                    let wk = w_ch.min((k2 as f64) * 0.5);
                                    if rhs <= 0.0 || !check_tang_edge(tangs, case_a, k2, r1, wk, 2.0, rhs * rhs) || !check_tang_edge(tangs, false, k2, r1, wk, 2.0, rhs * rhs) { return false; }
                                }
                                for k3 in 3..=k_lim3 {
                                    let rhs = 3.0 - 2.0 * (k3 as f64) * g;
                                    let wk = w_ch.min((k3 as f64) * 0.5);
                                    if rhs <= 0.0 || !check_tang_edge(tangs, case_a, k3, r1, wk, 3.0, rhs * rhs) || !check_tang_edge(tangs, false, k3, r1, wk, 3.0, rhs * rhs) { return false; }
                                }
                                for k4 in 4..=k_lim4 {
                                    let rhs = 4.0 - 2.0 * (k4 as f64) * g;
                                    let wk = w_ch.min((k4 as f64) * 0.5);
                                    if rhs <= 0.0 || !check_tang_edge(tangs, case_a, k4, r1, wk, 4.0, rhs * rhs) || !check_tang_edge(tangs, false, k4, r1, wk, 4.0, rhs * rhs) { return false; }
                                }
                                true
                            });
                            if f4 > cell_f { cell_f = f4; }
                        }

                        if cell_f < main_f { main_f = cell_f; }
                    }
                }

                if main_f <= best_row_f { continue; }
                let r2_f = solve_rank2_cover_f(tangs, n, j, s, w_lo, w_hi, s2_skip, s3_skip, prev_fs, cfg.use_n3_hkz3);
                let mut cand = main_f.min(r2_f);
                if cand <= best_row_f { continue; }
                let r3_f = solve_rank3_cover_f(tangs, n, j, s, w_lo, w_hi, s2_skip, s3_skip, s4_skip, prev_fs, cfg);
                cand = cand.min(r3_f);
                if cand <= best_row_f { continue; }
                let r4_f = solve_rank4_cover_f(tangs, n, j, s, w_lo, w_hi, s2_skip, s3_skip, s4_skip, prev_fs, cfg);
                cand = cand.min(r4_f);
                if cand > best_row_f {
                    best_row_f = cand;
                    best_tag = format!("s2={} s3={} s4={}",
                        if s2_skip > n { 0 } else { s2_skip },
                        if s3_skip > n { 0 } else { s3_skip },
                        if s4_skip > n { 0 } else { s4_skip });
                }
            }
        }
    }

    (best_row_f, best_tag)
}

fn solve_level_f(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    s_max: usize,
    w_lo: f64,
    w_hi: f64,
    prev_fs: &[f64],
    cfg: Cfg,
) -> (f64, usize, String) {
    let s_cap = s_max.min(j - 1);
    let mut worst_f = 1e30_f64;
    let mut worst_s = 0;
    let mut worst_tag = String::new();
    for s in 0..=s_cap {
        let (fs, tag) = solve_row_s(tangs, n, j, s, w_lo, w_hi, prev_fs, cfg);
        if fs < worst_f {
            worst_f = fs;
            worst_s = s;
            worst_tag = tag;
        }
    }
    (worst_f, worst_s, worst_tag)
}

// ============================================================================
// 6. 10,000-Trial Adversarial Monte Carlo Soundness Audits
// ============================================================================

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

fn gen_adversarial_hkz3(rng: &mut Rng, j: usize) -> Vec<f64> {
    let mut t = vec![1.0; j];
    let mode = rng.usize(4);
    for i in (0..j.saturating_sub(1)).rev() {
        let max_by_kz: f64 = (4.0 / 3.0) * t[i + 1];
        let max_by_3: f64 = if i + 2 < j { (2.0 * t[i + 1] * t[i + 2]).sqrt() } else { 1e30 };
        let ub = max_by_kz.min(max_by_3);
        t[i] = match mode {
            0 => ub * (0.9999 + 0.0001 * rng.f64()), // tight HKZ-3 extremal!
            1 => ub * (0.5 + 0.5 * rng.f64()),
            2 => ub * (0.05 + 0.95 * rng.f64()),
            _ => if rng.f64() < 0.3 { ub } else { ub * rng.f64().powi(2) + 1e-6 },
        };
    }
    t
}

fn run_mc_audits() {
    let mut rng = Rng(0x5EED_0002_2026_1219u64 ^ 0xCAFE_BABE_1234_5678);
    let trials = 10_000usize;

    // Audit 1: hkz3Adj3ConstN3 & liftAniso3Hkz3N3Q
    let mut v_adj3 = 0usize;
    let mut v_lift3 = 0usize;
    for _ in 0..trials {
        let j = 3 + rng.usize(13); // j in 3..=15
        let t = gen_adversarial_hkz3(&mut rng, j);
        let sum_t: f64 = t.iter().sum();
        let c3_const = hkz3_adj3(j, true);
        if c3_const * (t[0] + t[1] + t[2]) > sum_t + 1e-9 {
            v_adj3 += 1;
        }
        // Random p_i in [0,1] with sum p_i <= 3
        let mut p = vec![0.0_f64; j];
        let mut rem = 3.0_f64;
        for _ in 0..j {
            let idx = rng.usize(j);
            let add = (1.0 - p[idx]).min(rem) * rng.f64();
            p[idx] += add;
            rem -= add;
        }
        let a2 = 0.05 + 0.9 * rng.f64();
        let pt: f64 = (0..j).map(|i| p[i] * t[i]).sum();
        let c_rhs = a2 * sum_t + (1.0 - a2) * pt;
        let mut prev_fs = Vec::with_capacity(j - 1);
        let mut pref = 0.0;
        for i in 0..(j - 1) {
            pref += t[i];
            prev_fs.push(pref * (0.7 + 0.3 * rng.f64()));
        }
        let lb = lift_aniso3(j, c_rhs, a2, &prev_fs, true);
        if lb > sum_t + 1e-9 {
            v_lift3 += 1;
        }
    }
    println!("[MC Audit 1] hkz3Adj3ConstN3 ({} trials): violations = {}", trials, v_adj3);
    println!("[MC Audit 2] liftAniso3Hkz3N3Q ({} trials): violations = {}", trials, v_lift3);

    // Audit 3: hkz3Adj4ConstN3 & liftAniso4Hkz3N3Q
    let mut v_adj4 = 0usize;
    let mut v_lift4 = 0usize;
    for _ in 0..trials {
        let j = 4 + rng.usize(12); // j in 4..=15
        let t = gen_adversarial_hkz3(&mut rng, j);
        let sum_t: f64 = t.iter().sum();
        let c4_const = hkz3_adj4(j, true);
        if c4_const * (t[0] + t[1] + t[2] + t[3]) > sum_t + 1e-9 {
            v_adj4 += 1;
        }
        let mut p = vec![0.0_f64; j];
        let mut rem = 4.0_f64;
        for _ in 0..j {
            let idx = rng.usize(j);
            let add = (1.0 - p[idx]).min(rem) * rng.f64();
            p[idx] += add;
            rem -= add;
        }
        let a2 = 0.05 + 0.9 * rng.f64();
        let pt: f64 = (0..j).map(|i| p[i] * t[i]).sum();
        let c_rhs = a2 * sum_t + (1.0 - a2) * pt;
        let mut prev_fs = Vec::with_capacity(j - 1);
        let mut pref = 0.0;
        for i in 0..(j - 1) {
            pref += t[i];
            prev_fs.push(pref * (0.7 + 0.3 * rng.f64()));
        }
        let lb = lift_aniso4(j, c_rhs, a2, &prev_fs, true);
        if lb > sum_t + 1e-9 {
            v_lift4 += 1;
        }
    }
    println!("[MC Audit 3] hkz3Adj4ConstN3 ({} trials): violations = {}", trials, v_adj4);
    println!("[MC Audit 4] liftAniso4Hkz3N3Q ({} trials): violations = {}", trials, v_lift4);

    // Audit 5: Rank-3 & Rank-4 non-superset submodular bounds + max-card cap (exact mod-p rank!)
    let p_mod: i64 = 1_000_000_007;
    let mod_pow = |mut base: i64, mut exp: i64| -> i64 {
        let mut res = 1i64;
        base %= p_mod;
        while exp > 0 {
            if exp & 1 == 1 { res = (res * base) % p_mod; }
            base = (base * base) % p_mod;
            exp >>= 1;
        }
        res
    };
    let rank_subset = |basis: &[Vec<i64>], cols: &[usize]| -> usize {
        if cols.is_empty() { return 0; }
        let rows = basis.len();
        let ncols = cols.len();
        let mut mat: Vec<Vec<i64>> = (0..rows)
            .map(|r| cols.iter().map(|&c| basis[r][c]).collect())
            .collect();
        let mut rk = 0usize;
        for col in 0..ncols {
            let mut piv = None;
            for r in rk..rows {
                if mat[r][col] != 0 { piv = Some(r); break; }
            }
            if let Some(pr) = piv {
                mat.swap(rk, pr);
                let inv = mod_pow(mat[rk][col], p_mod - 2);
                for c in col..ncols { mat[rk][c] = (mat[rk][c] * inv) % p_mod; }
                for r in (rk + 1)..rows {
                    let f = mat[r][col];
                    if f != 0 {
                        for c in col..ncols {
                            mat[r][c] = (mat[r][c] - f * mat[rk][c]).rem_euclid(p_mod);
                        }
                    }
                }
                rk += 1;
                if rk == rows { break; }
            }
        }
        rk
    };

    let mut v_r4_submod = 0usize;
    let mut checked_r4 = 0usize;
    for _ in 0..trials {
        let n = 12 + rng.usize(8);
        let j = 6 + rng.usize((n - 8).max(1));
        let k_h = 5 + rng.usize((n - j).max(1));
        let mut basis = vec![vec![1i64; n]];
        for _ in 0..3 {
            let mut row = vec![0i64; n];
            for c in 0..n { row[c] = (rng.next_u64() as i64 % (p_mod - 1)) + 1; }
            basis.push(row);
        }
        for _ in 4..=j {
            let mut row = vec![0i64; n];
            for c in k_h..n { row[c] = (rng.next_u64() as i64 % (p_mod - 1)) + 1; }
            basis.push(row);
        }
        if rank_subset(&basis, &(0..n).collect::<Vec<_>>()) != j + 1 { continue; }
        let mut s_cols = Vec::new();
        let mut f_cols = Vec::new();
        for c in 0..n {
            let others: Vec<usize> = (0..n).filter(|&x| x != c).collect();
            if rank_subset(&basis, &others) < j + 1 { s_cols.push(c); } else { f_cols.push(c); }
        }
        let s = s_cols.len();
        let h_star: Vec<usize> = (0..k_h).filter(|c| !s_cols.contains(c)).collect();
        if rank_subset(&basis, &h_star) != 4 { continue; }
        let ks = h_star.len();
        let h: Vec<usize> = f_cols.iter().copied().filter(|_| rng.f64() < 0.45).collect();
        let rho = rank_subset(&basis, &h);
        if rho < 2 || rho > j - s { continue; }
        let inter: Vec<usize> = h.iter().copied().filter(|c| h_star.contains(c)).collect();
        let sdiff: Vec<usize> = h.iter().copied().filter(|c| !h_star.contains(c)).collect();
        let rk_i = rank_subset(&basis, &inter);
        checked_r4 += 1;
        if inter.is_empty() && rho + 4 <= j - s && h.len() + ks > n + rho + 2 - j { v_r4_submod += 1; }
        if rk_i >= 1 && rho + 3 <= j - s && sdiff.len() + ks > n + rho + 1 - j { v_r4_submod += 1; }
        if rk_i >= 2 && rho + 2 <= j - s && sdiff.len() + ks > n + rho - j { v_r4_submod += 1; }
        if rk_i >= 3 && rho + 1 <= j - s && sdiff.len() + ks + 1 > n + rho - j { v_r4_submod += 1; }
    }
    println!("[MC Audit 5] non_superset_rank4_submodular ({} checked / {} trials): violations = {}",
        checked_r4, trials, v_r4_submod);
    let _ = PI;
}

fn main() {
    run_mc_audits();
    println!();

    let tangs = build_tangents();
    let base_cfg = Cfg { use_sjm3_aniso3: false, use_rank3_flat: false, use_r3_maxcard: false, use_n3_hkz3: false, use_aniso4: false, use_rank4_flat: false };
    let w2a_cfg  = Cfg { use_sjm3_aniso3: true,  ..base_cfg };
    let w2b_cfg  = Cfg { use_rank3_flat: true,   use_r3_maxcard: false, ..base_cfg };
    let w2ab_cfg = Cfg { use_sjm3_aniso3: true,  use_rank3_flat: true,  use_r3_maxcard: true, ..base_cfg };
    let w2c1_cfg = Cfg { use_n3_hkz3: true,      ..w2ab_cfg };
    let w2c2_cfg = Cfg { use_aniso4: true,       ..w2c1_cfg };
    let w2all_cfg= Cfg { use_rank4_flat: true,   ..w2c2_cfg };

    for &(k, m) in &[(19usize, 11usize), (20, 12), (21, 13)] {
        let n = k - 1;
        println!("==================== k = {} (n = {}, r = 6, m = {}) ====================", k, n, m);
        println!("{:<12} | {:>5} | {:>8} | {:>8} | {:>8} | {:>8} | {:>8} | {:>8}",
            "reg (W)", "s_max", "W2-a", "W2-b", "W2-a+b", "+N3hkz3", "+aniso4", "+rank4");
        println!("{}", "-".repeat(82));

        for &(reg_name, w_lo, w_hi) in &[("reg17 1.28-40", 1.28, 1.40), ("reg18 1.40-58", 1.40, 1.58)] {
            for &s_max in &[3usize, 4, 5, 6] {
                let run = |cfg: Cfg| -> (Vec<f64>, Vec<usize>, Vec<String>, f64) {
                    let mut fs = Vec::with_capacity(m);
                    let mut ss = Vec::with_capacity(m);
                    let mut tags = Vec::with_capacity(m);
                    for j in 1..=m {
                        let (fj, ws, tag) = solve_level_f(&tangs, n, j, s_max, w_lo, w_hi, &fs, cfg);
                        fs.push(fj);
                        ss.push(ws);
                        tags.push(tag);
                    }
                    let lp = eval_vor2d_n3_log_prod(&fs);
                    (fs, ss, tags, lp)
                };

                let (fs_base, ss_base, _, lp_base) = run(base_cfg);
                let (_, _, _, lp_a) = run(w2a_cfg);
                let (_, _, _, lp_b) = run(w2b_cfg);
                let (fs_ab, _, _, lp_ab) = run(w2ab_cfg);
                let (_, _, _, lp_c1) = run(w2c1_cfg);
                let (_, _, _, lp_c2) = run(w2c2_cfg);
                let (fs_all, ss_all, tags_all, lp_all) = run(w2all_cfg);

                let db = |lp: f64| -> f64 { -0.5 * (n as f64) * (lp - lp_base) };
                println!("{:<12} | {:>5} | {:>+8.3} | {:>+8.3} | {:>+8.3} | {:>+8.3} | {:>+8.3} | {:>+8.3}",
                    reg_name, s_max, db(lp_a), db(lp_b), db(lp_ab), db(lp_c1), db(lp_c2), db(lp_all));

                if reg_name.starts_with("reg17") && s_max == 3 {
                    println!("   Per-j F_j breakdown (k={}, reg17, s_max=3):", k);
                    for j in 0..m {
                        println!("     j={:2}: base={:.5} (s={}) -> a+b={:.5} ({:+.1}%) -> all={:.5} ({:+.1}%, s={}, {})",
                            j + 1, fs_base[j], ss_base[j],
                            fs_ab[j], 100.0 * (fs_ab[j] / fs_base[j] - 1.0),
                            fs_all[j], 100.0 * (fs_all[j] / fs_base[j] - 1.0),
                            ss_all[j], tags_all[j]);
                    }
                }
            }
        }
        println!();
    }
}
