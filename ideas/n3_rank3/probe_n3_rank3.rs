// Standalone Rust benchmark & 10,000-trial adversarial Monte Carlo audit
// for Wave N3 Track #3:
//   (3a) Rank-3 submodular flat shift & 3D anisotropic lift (d1 = 3)
//   (3b) Multi-level prefix coupling (j = 1 -> 2 -> 3 -> 4)
//
// Compile & run: rustc -O ideas/n3_rank3/probe_n3_rank3.rs -o /tmp/probe_n3_rank3 && /tmp/probe_n3_rank3

use std::f64::consts::SQRT_2;

// ============================================================================
// 1. Quartic Tangents & HKZ-3 Constants
// ============================================================================

fn speed_weight_quartic(t: f64) -> f64 {
    1.0 + t
}

fn rpp_w_quartic(t: f64) -> f64 {
    t.powi(8) / (1.0 + t)
}

fn build_tangents() -> Vec<(f64, f64)> {
    // 30 exact tangent lines q(t) <= a + b * w(t) on t in [0, 1]
    // w'(t) = t^7 (8 + 7 t) / (1 + t)^2, q'(t) = 1
    // b = q'(t) / w'(t) = (1 + t)^2 / (t^7 (8 + 7 t)), a = (1 + t) - b * w(t)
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

fn hkz3_tail_const(l: usize) -> f64 {
    match l {
        0 => 0.0,
        1 => 1.0,
        2 => 7.0 / 4.0,
        3 => 29.0 / 12.0,
        _ => 1.0 + 0.75 * hkz3_tail_const(l - 1),
    }
}

fn hkz3_adj_const(l: usize) -> f64 {
    match l {
        0 | 1 => 0.0,
        2 => 1.0,
        3 => 4.0 / 3.0,
        _ => 1.0 + (3.0 / 7.0) * (hkz3_tail_const(l - 1) - 1.0),
    }
}

fn hkz3_adj3_const(l: usize) -> f64 {
    match l {
        0 | 1 | 2 => 0.0,
        3 => 1.0,
        _ => 1.0 + 0.25 * (hkz3_tail_const(l - 2) - 1.0),
    }
}

fn lift_aniso1(j: usize, c1: f64, a2: f64, prev_fs: &[f64]) -> f64 {
    if j == 0 {
        return c1;
    }
    let om = 1.0 - a2;
    let mut best = c1 / (a2 + om / hkz3_tail_const(j));
    for a in 1..j {
        let fa = if a - 1 < prev_fs.len() { prev_fs[a - 1] } else { 0.0 };
        let ct = hkz3_tail_const(j - a);
        let v = (c1 + (om / ct) * fa) / (a2 + om / ct);
        if v < best {
            best = v;
        }
    }
    best
}

fn lift_aniso2(j: usize, c2: f64, a2: f64, prev_fs: &[f64]) -> f64 {
    if j < 2 {
        return 0.0;
    }
    let om = 1.0 - a2;
    let mut best = 1e30_f64;
    for a in 0..j {
        let fa = if a == 0 { 0.0 } else if a - 1 < prev_fs.len() { prev_fs[a - 1] } else { 0.0 };
        for b in (a + 1)..j {
            let v = if b == a + 1 {
                let ca = hkz3_adj_const(j - a);
                (c2 + (om / ca) * fa) / (a2 + om / ca)
            } else {
                let fb = if b - 1 < prev_fs.len() { prev_fs[b - 1] } else { 0.0 };
                let ca = hkz3_tail_const(b - a);
                let cb = hkz3_tail_const(j - b);
                if cb <= ca {
                    (c2 + om * (fa / ca + fb * (1.0 / cb - 1.0 / ca))) / (a2 + om / cb)
                } else {
                    (c2 + (om / ca) * fa) / (a2 + om / ca)
                }
            };
            if v < best {
                best = v;
            }
        }
    }
    best
}

// NEW (3a): Exact 3-coordinate HKZ-3 anisotropic lift (d1 = 3)
fn lift_aniso3(j: usize, c3: f64, a2: f64, prev_fs: &[f64]) -> f64 {
    if j < 3 {
        return 0.0;
    }
    let om = 1.0 - a2;
    let get_f = |idx: usize| -> f64 {
        if idx == 0 {
            0.0
        } else if idx - 1 < prev_fs.len() {
            prev_fs[idx - 1]
        } else {
            0.0
        }
    };
    let mut best = 1e30_f64;
    for a in 0..j {
        let fa = get_f(a);
        for b in (a + 1)..j {
            let fb = get_f(b);
            for c in (b + 1)..j {
                let fc = get_f(c);
                let v = if b == a + 1 && c == b + 1 {
                    let c3k = hkz3_adj3_const(j - a);
                    (c3 + (om / c3k) * fa) / (a2 + om / c3k)
                } else if b == a + 1 {
                    // c >= a + 3
                    let cab = hkz3_adj_const(c - a);
                    let cc = hkz3_tail_const(j - c);
                    if cc <= cab {
                        (c3 + om * (fa / cab + fc * (1.0 / cc - 1.0 / cab))) / (a2 + om / cc)
                    } else {
                        (c3 + (om / cab) * fa) / (a2 + om / cab)
                    }
                } else if c == b + 1 {
                    // b >= a + 2
                    let ca = hkz3_tail_const(b - a);
                    let cbc = hkz3_adj_const(j - b);
                    if cbc <= ca {
                        (c3 + om * (fa / ca + fb * (1.0 / cbc - 1.0 / ca))) / (a2 + om / cbc)
                    } else {
                        (c3 + (om / ca) * fa) / (a2 + om / ca)
                    }
                } else {
                    // all three separated: b >= a + 2, c >= b + 2
                    let ca = hkz3_tail_const(b - a);
                    let cb = hkz3_tail_const(c - b);
                    let cc = hkz3_tail_const(j - c);
                    if cb <= ca {
                        // S_b -> F_b
                        if cc <= cb {
                            // S_c -> F_c
                            (c3 + om * (fa / ca + fb * (1.0 / cb - 1.0 / ca) + fc * (1.0 / cc - 1.0 / cb)))
                                / (a2 + om / cc)
                        } else {
                            // S_c -> S_j
                            (c3 + om * (fa / ca + fb * (1.0 / cb - 1.0 / ca))) / (a2 + om / cb)
                        }
                    } else {
                        // S_b -> S_c, coeff of S_c is 1/ca - 1/cc
                        if cc <= ca {
                            // S_c -> F_c
                            (c3 + om * (fa / ca + fc * (1.0 / cc - 1.0 / ca))) / (a2 + om / cc)
                        } else {
                            // S_c -> S_j
                            (c3 + (om / ca) * fa) / (a2 + om / ca)
                        }
                    }
                };
                if v < best {
                    best = v;
                }
            }
        }
    }
    best
}

// ============================================================================
// 2. Pooling (HKZ-3) matching tools/n2synth/src/hw_rpp.rs
// ============================================================================

const HKZ3_CERT_NUM16: [u128; 16] = [
    1,
    49,
    35_823,
    738_717,
    1_028_879,
    749_338_867,
    1_737_500,
    50_767_708,
    1_852_559_191,
    84_149_659_974,
    4_746_203_859_144,
    332_274_225_323_762,
    28_875_843_235_296_767,
    3_117_595_285_750_683_081,
    418_587_598_521_110_169_008,
    69_978_243_607_628_398_543_942,
];
const HKZ3_CERT_DEN16: [u64; 16] = [1, 12, 1250, 2500, 250, 10000, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1];

fn pav_geom_rho(fs_raw: &[f64], rho: f64) -> Vec<f64> {
    let m = fs_raw.len();
    let mut w = Vec::with_capacity(m);
    for j in 0..m {
        w.push(rho.powi(j as i32));
    }
    let mut blocks: Vec<(f64, f64, usize, usize)> = Vec::new();
    for j in 0..m {
        let prev = if j > 0 { fs_raw[j - 1] } else { 0.0 };
        let mut db = fs_raw[j] - prev;
        let mut sw = w[j];
        let mut s = j;
        let e = j;
        while let Some(&(pdb, psw, ps, _)) = blocks.last() {
            if pdb / psw <= db / sw {
                blocks.pop();
                db += pdb;
                sw += psw;
                s = ps;
            } else {
                break;
            }
        }
        blocks.push((db, sw, s, e));
    }
    let mut g = Vec::with_capacity(m);
    let mut acc = 0.0;
    for (db, sw, s, e) in blocks {
        let y = db / sw;
        for i in s..=e {
            acc += y * w[i];
            g.push(acc);
        }
    }
    g
}

fn eval_pooling_log_plast_hkz3(fs_raw: &[f64]) -> f64 {
    let m = fs_raw.len();
    let mut cands: Vec<Vec<f64>> = Vec::with_capacity(7);
    cands.push(fs_raw.to_vec());
    for &rho in &[1.0, 0.98, 0.95, 0.90, 0.85, 0.793] {
        let g = pav_geom_rho(fs_raw, rho);
        cands.push((0..m).map(|j| fs_raw[j].min(g[j])).collect());
    }
    let mut best_log_p = -1e18_f64;
    let mut log_ps = vec![0.0_f64; m];
    for cand in &cands {
        let mut ok = true;
        for j in 0..m {
            let prev = if j > 0 { cand[j - 1] } else { 0.0 };
            if cand[j] <= prev + 1e-15 {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        for b in 0..m {
            let mut best_b = 1e18_f64;
            for a in 0..=b {
                let prev_f = if a > 0 { cand[a - 1] } else { 0.0 };
                let prev_lp = if a > 0 { log_ps[a - 1] } else { 0.0 };
                let length = b - a + 1;
                let log_c = (HKZ3_CERT_NUM16[length - 1] as f64).ln()
                    - (HKZ3_CERT_DEN16[length - 1] as f64).ln();
                let val = prev_lp + (length as f64) * (cand[b] - prev_f).ln() - log_c;
                if val < best_b {
                    best_b = val;
                }
            }
            log_ps[b] = best_b;
        }
        if log_ps[m - 1] > best_log_p {
            best_log_p = log_ps[m - 1];
        }
    }
    best_log_p
}

// ============================================================================
// 3. Fast Float R++ Checkers (Baseline N2 + Rank-3 N3 + Coupled Prefix)
// ============================================================================

fn check_tang_edge_f(tangs: &[(f64, f64)], has_k0: bool, k: usize, r: f64, w_hi: f64, h_up: f64, rhs_sq: f64) -> bool {
    if k == 0 {
        return true;
    }
    let r2_4 = 4.0 * r * r;
    if r2_4 * (2.0 * k as f64) * h_up <= rhs_sq {
        return true;
    }
    if has_k0 && k == 1 {
        return r2_4 * 2.0 * h_up <= rhs_sq;
    }
    let w_rem = (w_hi - 0.5).max(0.0);
    for &(a, b) in tangs {
        let q_up = if has_k0 {
            2.0 + ((k - 1) as f64) * a + b * w_rem
        } else {
            (k as f64) * a + b * w_hi
        };
        if r2_4 * q_up * h_up <= rhs_sq {
            return true;
        }
    }
    false
}

fn quad_max_on_f(alpha: f64, beta: f64, rho: f64, c: f64, lo: f64, hi: f64) -> f64 {
    if hi < lo {
        return 0.0;
    }
    let f = |w: f64| -> f64 { (alpha + beta * w) * (rho - c * w).max(0.0) };
    let mut m = f(lo).max(f(hi));
    if beta > 0.0 && c > 0.0 {
        let w_star = (beta * rho - alpha * c) / (2.0 * beta * c);
        if w_star > lo && w_star < hi {
            m = m.max(f(w_star));
        }
    }
    m
}

fn check_tang_quad_f(
    tangs: &[(f64, f64)],
    has_k0: bool,
    k: usize,
    r: f64,
    rho: f64,
    c_slope: f64,
    lo: f64,
    hi: f64,
    rhs_sq: f64,
) -> bool {
    if hi < lo {
        return true;
    }
    let r2_4 = 4.0 * r * r;
    let h_max = (rho - c_slope * lo).max(0.0);
    if r2_4 * (2.0 * k as f64) * h_max <= rhs_sq {
        return true;
    }
    if has_k0 && k == 1 {
        return r2_4 * 2.0 * h_max <= rhs_sq;
    }
    for &(a, b) in tangs {
        let alpha = if has_k0 {
            2.0 + ((k - 1) as f64) * a - 0.5 * b
        } else {
            (k as f64) * a
        };
        if r2_4 * quad_max_on_f(alpha, b, rho, c_slope, lo, hi) <= rhs_sq {
            return true;
        }
    }
    false
}

fn check_s0_skip_f(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    r: f64,
    w_lo: f64,
    w_hi: f64,
    skip2: usize,
    skip3: usize,
) -> bool {
    let g = 1.0 / ((n + 1) as f64);
    let rhs0 = ((j + 1) as f64 - 2.0 * (n as f64) * g).powi(2);
    if !check_tang_edge_f(tangs, true, n, r, w_hi, j as f64, rhs0) {
        return false;
    }
    let c_slope = 1.0 / w_hi;
    for rho in 2..=j {
        let k_max = (n - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if rho == 2 && k >= skip2 {
                continue;
            }
            if rho == 3 && k >= skip3 {
                continue;
            }
            let wg_min = (w_lo - 0.5 * ((n - k) as f64)).max(0.0);
            let wg_max = (0.5 * (k as f64)).min(w_hi);
            if wg_max < wg_min {
                continue;
            }
            let rhs_sq = (rho as f64 - 2.0 * (k as f64) * g).powi(2);
            if !check_tang_quad_f(tangs, false, k, r, rho as f64, c_slope, wg_min, wg_max.min(w_hi - 0.5), rhs_sq) {
                return false;
            }
            if !check_tang_quad_f(tangs, true, k, r, rho as f64, c_slope, wg_min.max(0.5), wg_max, rhs_sq) {
                return false;
            }
        }
    }
    true
}

fn check_coloop_cell_skip_f(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    s: usize,
    r: f64,
    w_hi: f64,
    skip2: usize,
    skip3: usize,
    case_a: bool,
    wf_lo: f64,
    wf_hi: f64,
    lam: f64,
) -> bool {
    if lam > 0.0 && wf_lo <= 0.0 {
        return false;
    }
    let g = 1.0 / ((n + 1) as f64);
    let k_f = n - s;
    let w_cap = if case_a { (w_hi - wf_lo).min(0.5).max(0.0) } else { 0.5 };
    let oml = 1.0 - lam;
    let oml2 = oml * oml;
    let alpha = if lam == 0.0 { -1.0 / w_hi } else { lam * lam / wf_lo - oml2 / w_hi };
    let col_rhs = (0.5 - g).powi(2);
    let r2 = r * r;
    if !case_a {
        let l1 = 2.0 * r2;
        if !(l1 <= col_rhs && l1 * (1.0 + 0.5 * alpha) <= col_rhs) {
            return false;
        }
    } else {
        let fac = 1.0 + w_cap * alpha;
        let mut ok = false;
        for &(a, b) in tangs {
            let qc = (a + b * w_cap).min(2.0);
            if r2 * qc <= col_rhs && r2 * qc * fac <= col_rhs {
                ok = true;
                break;
            }
        }
        if !ok {
            return false;
        }
    }
    let h_f = (j - s) as f64 + oml2 * (1.0 - wf_lo / w_hi).max(0.0);
    let rhs_f = ((j - s + 1) as f64 - 2.0 * (k_f as f64) * g).powi(2);
    if !check_tang_edge_f(tangs, case_a, k_f, r, wf_hi, h_f, rhs_f) {
        return false;
    }
    let c_slope = (1.0 - oml2) / wf_hi + oml2 / w_hi;
    for rho in 2..=(j - s) {
        let k_max = (k_f - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if rho == 2 && k >= skip2 {
                continue;
            }
            if rho == 3 && k >= skip3 {
                continue;
            }
            let wh_min = (wf_lo - 0.5 * ((k_f - k) as f64)).max(0.0);
            let wh_max = (0.5 * (k as f64)).min(wf_hi);
            if wh_max < wh_min {
                continue;
            }
            let rhs_sq = (rho as f64 - 2.0 * (k as f64) * g).powi(2);
            if !case_a {
                if !check_tang_quad_f(tangs, false, k, r, rho as f64, c_slope, wh_min, wh_max, rhs_sq) {
                    return false;
                }
            } else {
                if !check_tang_quad_f(tangs, false, k, r, rho as f64, c_slope, wh_min, wh_max.min(wf_hi - 0.5), rhs_sq) {
                    return false;
                }
                if !check_tang_quad_f(tangs, true, k, r, rho as f64, c_slope, wh_min.max(0.5), wh_max, rhs_sq) {
                    return false;
                }
            }
        }
    }
    true
}

// Check if isotropic s-row can close at radius r with skip2, skip3
fn coloop_row_feasible_f(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    s: usize,
    r: f64,
    w_lo: f64,
    w_hi: f64,
    wf_floor: f64,
    skip2: usize,
    skip3: usize,
) -> bool {
    let k_f = n - s;
    let lams = [0.0, 0.25, 0.5, 0.75, 0.875, 1.0];
    for &case_a in &[true, false] {
        let lo = if case_a { (w_lo - 0.5 * s as f64).max(wf_floor).max(0.5) } else { (w_lo - 0.5 * s as f64).max(wf_floor) };
        let hi = if case_a { (0.5 * k_f as f64).min(w_hi) } else { (0.5 * k_f as f64).min(w_hi - 0.5) };
        if hi < lo {
            continue;
        }
        let mut stack = vec![(lo, hi, 0usize)];
        let mut cells = 0usize;
        while let Some((a, b, d)) = stack.pop() {
            if lams.iter().any(|&lv| check_coloop_cell_skip_f(tangs, n, j, s, r, w_hi, skip2, skip3, case_a, a, b, lv)) {
                cells += 1;
                continue;
            }
            if d >= 7 || cells + stack.len() > 48 {
                return false;
            }
            let mid = 0.5 * (a + b);
            stack.push((mid, b, d + 1));
            stack.push((a, mid, d + 1));
        }
    }
    true
}

// Estimate max feasible (r1, r2) on a rank-2 flat G* of size k_g
fn check_rank2_flat_feasible_f(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    s: usize,
    k_g: usize,
    w_lo: f64,
    w_hi: f64,
    wf_floor_nmk: f64,
    prev_fs: &[f64],
    fj_target: f64,
) -> bool {
    let g = 1.0 / ((n + 1) as f64);
    let one_m_2g_sq = (1.0 - 2.0 * g).powi(2);
    let lams_pos = [0.0, 1.0, 0.5, 0.25, 0.75, 0.125];
    let lams_zero = [0.0];

    let check_r2_cell = |case_a: bool, cl: f64, ch: f64, lam: f64, r2: f64| -> bool {
        let w_off_hi = if case_a { (w_hi - cl.max(0.5)).max(0.0) } else { (w_hi - cl).max(0.0) };
        let h_off_s = if lam == 0.0 { 1.0 } else { 1.0 + lam * lam * 0.5 / cl };
        if 8.0 * r2 * r2 * h_off_s > one_m_2g_sq {
            return false;
        }
        // Supersets rho in 3..=(j-s+1)
        for rho in 3..=(j - s + 1) {
            let max_a = if rho <= j - s { (n + rho).saturating_sub(j + 2 + k_g) } else { (n - s).saturating_sub(k_g) };
            for k_a in 1..=max_a {
                let k_h = k_g + k_a;
                let w_a = (0.5 * k_a as f64).min(w_off_hi);
                let tl = if lam == 0.0 { 0.0 } else { lam * lam * w_a / cl };
                let h_a = rho as f64 + tl;
                let w_ht = (0.5 * k_h as f64).min(ch + 0.5 * k_a as f64).min(w_hi);
                let w_hf = (0.5 * k_h as f64).min(ch + 0.5 * k_a as f64).min(w_hi - 0.5);
                let h_ht = (rho as f64 - 1.0) + (1.0 - lam).powi(2) * (1.0 - cl.max(0.5) / w_hi).max(0.0) + tl;
                let h_hf = (rho as f64 - 1.0) + (1.0 - lam).powi(2) * (1.0 - cl / w_hi).max(0.0) + tl;
                let direct_ok = 2.0 * (k_h as f64) * g <= rho as f64
                    && check_tang_edge_f(tangs, true, k_h, r2, w_ht, h_ht, (rho as f64 - 2.0 * k_h as f64 * g).powi(2))
                    && (case_a || check_tang_edge_f(tangs, false, k_h, r2, w_hf, h_hf, (rho as f64 - 2.0 * k_h as f64 * g).powi(2)));
                let split_ok = 2.0 * (k_a as f64) * g <= (rho as f64 - 2.0)
                    && check_tang_edge_f(tangs, !case_a, k_a, r2, w_a, h_a, (rho as f64 - 2.0 - 2.0 * k_a as f64 * g).powi(2))
                    && check_tang_edge_f(tangs, false, k_a, r2, w_a, h_a, (rho as f64 - 2.0 - 2.0 * k_a as f64 * g).powi(2));
                if !(direct_ok || split_ok) {
                    return false;
                }
            }
        }
        // Non-supersets rho in 2..=(j-s)
        for rho in 2..=(j - s) {
            let max_disj = if rho <= j - s - 2 { (n + rho).saturating_sub(j + k_g) } else { (n - s).saturating_sub(k_g) };
            for k_d in 1..=max_disj {
                let w_d = (0.5 * k_d as f64).min(w_off_hi);
                let h_d = if lam == 0.0 { rho as f64 } else { rho as f64 + lam * lam * w_d / cl };
                let rhs = rho as f64 - 2.0 * k_d as f64 * g;
                if rhs < 0.0
                    || !check_tang_edge_f(tangs, !case_a, k_d, r2, w_d, h_d, rhs * rhs)
                    || !check_tang_edge_f(tangs, false, k_d, r2, w_d, h_d, rhs * rhs)
                {
                    return false;
                }
            }
            let max_sd = if rho <= j - s - 1 { (n + rho).saturating_sub(j + 1 + k_g) } else { (n - s).saturating_sub(k_g) };
            for k_a in 1..=max_sd {
                let w_a = (0.5 * k_a as f64).min(w_off_hi);
                let h_a = if lam == 0.0 { rho as f64 } else { rho as f64 + lam * lam * w_a / cl };
                let rhs = rho as f64 - 1.0 - 2.0 * k_a as f64 * g;
                if rhs < 0.0
                    || !check_tang_edge_f(tangs, !case_a, k_a, r2, w_a, h_a, rhs * rhs)
                    || !check_tang_edge_f(tangs, false, k_a, r2, w_a, h_a, rhs * rhs)
                {
                    return false;
                }
            }
        }
        true
    };

    let cell_ok = |case_a: bool, cl: f64, ch: f64| -> bool {
        let lams: &[f64] = if cl > 0.0 { &lams_pos } else { &lams_zero };
        for &lam in lams {
            let h_off_s = if lam == 0.0 { 1.0 } else { 1.0 + lam * lam * 0.5 / cl };
            let r2_hi = (one_m_2g_sq / (8.0 * h_off_s)).sqrt();
            let (mut lo2, mut hi2) = (0.0, r2_hi);
            for _ in 0..14 {
                let mid = 0.5 * (lo2 + hi2);
                if check_r2_cell(case_a, cl, ch, lam, mid) { lo2 = mid; } else { hi2 = mid; }
            }
            let r2 = lo2;
            if r2 <= 0.0 { continue; }
            let w_g_hi = if case_a { ch.min(0.5 * k_g as f64).min(w_hi) } else { ch.min(0.5 * k_g as f64).min(w_hi - 0.5) };
            let h_g_up = 1.0 + (1.0 - lam).powi(2) * (1.0 - cl / w_hi).max(0.0);
            let rhs_g = (2.0 - 2.0 * k_g as f64 * g).powi(2);
            let (mut lo1, mut hi1) = (0.0, r2.min((one_m_2g_sq / 8.0).sqrt()));
            for _ in 0..14 {
                let mid = 0.5 * (lo1 + hi1);
                if check_tang_edge_f(tangs, case_a, k_g, mid, w_g_hi, h_g_up, rhs_g) { lo1 = mid; } else { hi1 = mid; }
            }
            let r1 = lo1;
            if r1 <= 0.0 { continue; }
            let a2 = ((r1 * r1) / (r2 * r2)).min(1.0);
            let lv = if lam == 1.0 {
                lift_aniso1(j, 4.0 * r1 * r1, a2, prev_fs)
            } else {
                lift_aniso2(j, 4.0 * r1 * r1, a2, prev_fs)
            };
            if lv >= fj_target {
                return true;
            }
        }
        false
    };

    for &case_a in &[true, false] {
        let lo = if case_a { (w_lo - 0.5 * (n - k_g) as f64).max(0.5) } else { (w_lo - 0.5 * (n - k_g) as f64).max(wf_floor_nmk) };
        let hi = if case_a { (0.5 * k_g as f64).min(w_hi) } else { (0.5 * k_g as f64).min(w_hi - 0.5) };
        if hi < lo { continue; }
        let mut stack = vec![(lo, hi, 0usize)];
        let mut cells = 0usize;
        while let Some((a, b, d)) = stack.pop() {
            if cell_ok(case_a, a, b) {
                cells += 1;
                continue;
            }
            if d >= 5 || cells + stack.len() > 24 {
                return false;
            }
            let mid = 0.5 * (a + b);
            stack.push((mid, b, d + 1));
            stack.push((a, mid, d + 1));
        }
    }
    true
}

// NEW (3a): Check if a heavy rank-3 flat H* of size k_h (with all rank-2 flats < skip2) can close at fj_target!
fn check_rank3_flat_feasible_f(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    s: usize,
    k_h: usize,
    skip2: usize,
    w_lo: f64,
    w_hi: f64,
    wf_floor_nmk: f64,
    prev_fs: &[f64],
    fj_target: f64,
) -> bool {
    if j < 3 || j - s < 3 {
        return false;
    }
    let g = 1.0 / ((n + 1) as f64);
    let one_m_2g_sq = (1.0 - 2.0 * g).powi(2);
    let lams_pos = [1.0, 0.0, 0.5, 0.25, 0.75];
    let lams_zero = [0.0];

    let check_r2_cell = |case_a: bool, cl: f64, ch: f64, lam: f64, r2: f64| -> bool {
        let w_off_hi = if case_a { (w_hi - cl.max(0.5)).max(0.0) } else { (w_hi - cl).max(0.0) };
        let h_off_s = if lam == 0.0 { 1.0 } else { 1.0 + lam * lam * 0.5 / cl };
        if 8.0 * r2 * r2 * h_off_s > one_m_2g_sq {
            return false;
        }
        // 1. Supersets H superset H* (rho in 4..=(j-s+1))
        for rho in 4..=(j - s + 1) {
            let max_a = if rho <= j - s { (n + rho).saturating_sub(j + 2 + k_h) } else { (n - s).saturating_sub(k_h) };
            for k_a in 1..=max_a {
                let k_tot = k_h + k_a;
                let w_a = (0.5 * k_a as f64).min(w_off_hi);
                let tl = if lam == 0.0 { 0.0 } else { lam * lam * w_a / cl };
                let h_a = rho as f64 + tl;
                let w_ht = (0.5 * k_tot as f64).min(ch + 0.5 * k_a as f64).min(w_hi);
                let w_hf = (0.5 * k_tot as f64).min(ch + 0.5 * k_a as f64).min(w_hi - 0.5);
                let h_ht = (rho as f64 - 1.0) + (1.0 - lam).powi(2) * (1.0 - cl.max(0.5) / w_hi).max(0.0) + tl;
                let h_hf = (rho as f64 - 1.0) + (1.0 - lam).powi(2) * (1.0 - cl / w_hi).max(0.0) + tl;
                let direct_ok = 2.0 * (k_tot as f64) * g <= rho as f64
                    && check_tang_edge_f(tangs, true, k_tot, r2, w_ht, h_ht, (rho as f64 - 2.0 * k_tot as f64 * g).powi(2))
                    && (case_a || check_tang_edge_f(tangs, false, k_tot, r2, w_hf, h_hf, (rho as f64 - 2.0 * k_tot as f64 * g).powi(2)));
                let split_ok = 2.0 * (k_a as f64) * g <= (rho as f64 - 3.0)
                    && check_tang_edge_f(tangs, !case_a, k_a, r2, w_a, h_a, (rho as f64 - 3.0 - 2.0 * k_a as f64 * g).powi(2))
                    && check_tang_edge_f(tangs, false, k_a, r2, w_a, h_a, (rho as f64 - 3.0 - 2.0 * k_a as f64 * g).powi(2));
                if !(direct_ok || split_ok) {
                    return false;
                }
            }
        }
        // 2. Non-supersets H (rho in 2..=(j-s))
        for rho in 2..=(j - s) {
            // (a) H cap H* = empty: |H| <= n + rho - j + 1 - k_h (if rho <= j - s - 3)
            let max_disj = if rho + 3 <= j - s {
                (n + rho + 1).saturating_sub(j + k_h)
            } else {
                (n - s).saturating_sub(k_h)
            };
            let max_disj = if rho == 2 { max_disj.min(skip2.saturating_sub(1)) } else { max_disj };
            for k_d in 1..=max_disj {
                let w_d = (0.5 * k_d as f64).min(w_off_hi);
                let h_d = if lam == 0.0 { rho as f64 } else { rho as f64 + lam * lam * w_d / cl };
                let rhs = rho as f64 - 2.0 * k_d as f64 * g;
                if rhs < 0.0
                    || !check_tang_edge_f(tangs, !case_a, k_d, r2, w_d, h_d, rhs * rhs)
                    || !check_tang_edge_f(tangs, false, k_d, r2, w_d, h_d, rhs * rhs)
                {
                    return false;
                }
            }
            // (b) rk(H cap H*) = 1: |H \ H*| <= n + rho - j - k_h (if rho <= j - s - 2)
            let max_sd1 = if rho + 2 <= j - s {
                (n + rho).saturating_sub(j + k_h)
            } else {
                (n - s).saturating_sub(k_h)
            };
            let max_sd1 = if rho == 2 { max_sd1.min(skip2.saturating_sub(2)) } else { max_sd1 };
            for k_a in 1..=max_sd1 {
                let w_a = (0.5 * k_a as f64).min(w_off_hi);
                let h_a = if lam == 0.0 { rho as f64 } else { rho as f64 + lam * lam * w_a / cl };
                let rhs = rho as f64 - 1.0 - 2.0 * k_a as f64 * g;
                if rhs < 0.0
                    || !check_tang_edge_f(tangs, !case_a, k_a, r2, w_a, h_a, rhs * rhs)
                    || !check_tang_edge_f(tangs, false, k_a, r2, w_a, h_a, rhs * rhs)
                {
                    return false;
                }
            }
            // (c) rk(H cap H*) = 2 (only rho >= 3, since rho=2 => H subset H* by closure!)
            if rho >= 3 {
                let max_sd2 = if rho + 1 <= j - s {
                    (n + rho).saturating_sub(j + 1 + k_h)
                } else {
                    (n - s).saturating_sub(k_h)
                };
                for k_a in 1..=max_sd2 {
                    let w_a = (0.5 * k_a as f64).min(w_off_hi);
                    let h_a = if lam == 0.0 { rho as f64 } else { rho as f64 + lam * lam * w_a / cl };
                    let rhs = rho as f64 - 2.0 - 2.0 * k_a as f64 * g;
                    if rhs < 0.0
                        || !check_tang_edge_f(tangs, !case_a, k_a, r2, w_a, h_a, rhs * rhs)
                        || !check_tang_edge_f(tangs, false, k_a, r2, w_a, h_a, rhs * rhs)
                    {
                        return false;
                    }
                }
            }
        }
        true
    };

    let cell_ok = |case_a: bool, cl: f64, ch: f64| -> bool {
        let lams: &[f64] = if cl > 0.0 { &lams_pos } else { &lams_zero };
        for &lam in lams {
            let h_off_s = if lam == 0.0 { 1.0 } else { 1.0 + lam * lam * 0.5 / cl };
            let r2_hi = (one_m_2g_sq / (8.0 * h_off_s)).sqrt();
            let (mut lo2, mut hi2) = (0.0, r2_hi);
            for _ in 0..14 {
                let mid = 0.5 * (lo2 + hi2);
                if check_r2_cell(case_a, cl, ch, lam, mid) { lo2 = mid; } else { hi2 = mid; }
            }
            let r2 = lo2;
            if r2 <= 0.0 { continue; }
            let w_h_hi = if case_a { ch.min(0.5 * k_h as f64).min(w_hi) } else { ch.min(0.5 * k_h as f64).min(w_hi - 0.5) };
            let h_h_up = 2.0 + (1.0 - lam).powi(2) * (1.0 - cl / w_hi).max(0.0);
            let rhs_h = (3.0 - 2.0 * k_h as f64 * g).powi(2);
            let k2_sub_max = (k_h - 1).min(skip2.saturating_sub(1)).min(n - j);
            let check_r1 = |r1: f64| -> bool {
                if !check_tang_edge_f(tangs, case_a, k_h, r1, w_h_hi, h_h_up, rhs_h) {
                    return false;
                }
                // Rank-2 subsets inside H* (also get small radius r1!)
                for k2 in 2..=k2_sub_max {
                    let w2 = (0.5 * k2 as f64).min(w_h_hi);
                    let rhs2 = (2.0 - 2.0 * k2 as f64 * g).powi(2);
                    if !check_tang_edge_f(tangs, case_a, k2, r1, w2, 2.0, rhs2)
                        || !check_tang_edge_f(tangs, false, k2, r1, w2, 2.0, rhs2)
                    {
                        return false;
                    }
                }
                true
            };
            let (mut lo1, mut hi1) = (0.0, r2.min((one_m_2g_sq / 8.0).sqrt()));
            for _ in 0..14 {
                let mid = 0.5 * (lo1 + hi1);
                if check_r1(mid) { lo1 = mid; } else { hi1 = mid; }
            }
            let r1 = lo1;
            if r1 <= 0.0 { continue; }
            let a2 = ((r1 * r1) / (r2 * r2)).min(1.0);
            let lv = if lam == 1.0 {
                // dim E1(H*, 1) <= 3 - 1 = 2!
                lift_aniso2(j, 4.0 * r1 * r1, a2, prev_fs)
            } else {
                // dim E1(H*, lam) <= 3!
                lift_aniso3(j, 4.0 * r1 * r1, a2, prev_fs)
            };
            if lv >= fj_target {
                return true;
            }
        }
        false
    };

    for &case_a in &[true, false] {
        let lo = if case_a { (w_lo - 0.5 * (n - k_h) as f64).max(0.5) } else { (w_lo - 0.5 * (n - k_h) as f64).max(wf_floor_nmk) };
        let hi = if case_a { (0.5 * k_h as f64).min(w_hi) } else { (0.5 * k_h as f64).min(w_hi - 0.5) };
        if hi < lo { continue; }
        let mut stack = vec![(lo, hi, 0usize)];
        let mut cells = 0usize;
        while let Some((a, b, d)) = stack.pop() {
            if cell_ok(case_a, a, b) {
                cells += 1;
                continue;
            }
            if d >= 5 || cells + stack.len() > 24 {
                return false;
            }
            let mid = 0.5 * (a + b);
            stack.push((mid, b, d + 1));
            stack.push((a, mid, d + 1));
        }
    }
    true
}

// ============================================================================
// 4. Coupled Multi-Level Prefix Lift (3b): j = 1 -> 2, 2 -> 3, 3 -> 4
// ============================================================================
//
// At level j with active subspace E_1 (dim = d1 in {1, 2}):
// For a given cell (case_a, cl, ch, lam, r1, r2, alphaSq):
//   At level m = j - d1 (so m = 1 for (j=2,d1=1) and (j=3,d1=2);
//                           m = 2 for (j=3,d1=1) and (j=4,d1=2);
//                           m = 3 for (j=4,d1=1)):
//   Let q = sum_{i < m} p_i in [0, d1].
//   At level m, standard Babai gives y in L_m with:
//     2 ||Phi y|| <= sqrt(S_m)
//     2 ||P_{E1}(Phi y)|| <= sqrt(q * S_m)
//   Since L_m subset L_j, the SAME flat G (with |G| = k_g, e.g. G = F at s=j-1 or s=j-2,
//   or heavy rank-2 flat G* at s=0) has on-flat rounding radius:
//     R1_m = 0.5 * sqrt(q * S_m)
//   and off-flat rounding radius:
//     R2_m = 0.5 * sqrt(S_m)
//   Therefore, the coupled m-level R++ constraint on S_m says:
//     S_m >= max(F_m, S_m_coupled(q))
//   where S_m_coupled(q) is the largest S_m such that R++ at level m (using R1_m = 0.5 sqrt(q S_m) on G
//   and R2_m = 0.5 sqrt(S_m) off G) STILL closes!
//   Wait: let's compute S_m_coupled(q) cleanly for the dominant bottleneck:
//   At j = 2, s = 1 (G = F_2, |F_2| = n - 1, |S_2| = 1 coloop):
//     At m = 1 (V_1 has dim 2, core has rank 2):
//     Any H subset V_1 of rank 2 is H = Finset.univ (size n) or F_2 (size n - 1) etc.
//     Specifically, on Finset.univ = F_2 cup {i_col}:
//       sum_{k in F_2} 2 R1_1 sqrt(q_k h~_k) + 2 R2_1 sqrt(q_{i_col} h~_{i_col}) <= 2 - 2 n g!
//     That gives R0 <= (A1 sqrt(q) + B1) sqrt(t0), where:
//       R0 = 2 - 2 n g,
//       A1 = sqrt(Q(F_2) * h_F2),
//       B1 = sqrt(2 * h_col)!
//   Let's check the EXACT numbers for A1, B1, R0!

fn coupled_sm_floor_for_sjm1(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    m: usize,
    w_lo: f64,
    w_hi: f64,
    case_a: bool,
    wf_lo: f64,
    wf_hi: f64,
    lam: f64,
    q: f64,
) -> f64 {
    // At s = j - 1, |S| = j - 1 coloops, F = S^c has size n - (j - 1) and rank 2.
    // At level m < j, V_m <= V_j has dim m + 1.
    // In V_m, every k in F has shifted rounding <= R1_m sqrt(q_k h~_k) with R1_m = 0.5 sqrt(q S_m),
    // and every i in S has shifted rounding <= R2_m sqrt(q_i h~_i) with R2_m = 0.5 sqrt(S_m).
    // Wait: at m = 1, V_1 has dim 2, so the ONLY rank >= 2 subset is H of rank 2 (size <= n).
    // At m = 2, V_2 has dim 3, so we need rank-2 and rank-3 subsets!
    // Let's check: for ANY m >= 1, if we bound the worst-case subset H of V_m (using R1_m on H cap F
    // and R2_m on H cap S), what S_m is certified?
    // For m = 1 (V_1 has dim 2, core rank 2):
    //   Any rank-2 H <= univ has H cap F (size <= n - s, weight <= wf_hi, h_sum <= h_F)
    //   and H cap S (size <= s, weight <= w_hi - wf_lo, h_sum <= s * h_off_s).
    //   If R1_1 = 0.5 sqrt(q S_1) and R2_1 = 0.5 sqrt(S_1) satisfy:
    //     1) single-coord <= 1/2 - g on F and S
    //     2) sum_{H cap F} (2g + 2 R1_1 sqrt(q_k h~_k)) + sum_{H cap S} (2g + 2 R2_1 sqrt(q_i h~_i)) <= 2
    //   then S_1 >= S_m_cert!
    let g = 1.0 / ((n + 1) as f64);
    let s = j - 1;
    let k_f = n - s;
    let h_off_s = if lam == 0.0 { 1.0 } else if wf_lo > 0.0 { 1.0 + lam * lam * 0.5 / wf_lo } else { 1e9 };
    let h_f_up = 1.0 + (1.0 - lam).powi(2) * (1.0 - wf_lo / w_hi).max(0.0);
    let w_f_hi = if case_a { wf_hi.min(0.5 * k_f as f64).min(w_hi) } else { wf_hi.min(0.5 * k_f as f64).min(w_hi - 0.5) };
    let w_s_hi = if case_a { (w_hi - wf_lo.max(0.5)).max(0.0).min(0.5 * s as f64) } else { (w_hi - wf_lo).max(0.0).min(0.5 * s as f64) };
    let q_f_up = {
        let mut best = 2.0 * k_f as f64;
        let w_rem = (w_f_hi - 0.5).max(0.0);
        for &(a, b) in tangs {
            let v = if case_a { 2.0 + ((k_f - 1) as f64) * a + b * w_rem } else { (k_f as f64) * a + b * w_f_hi };
            if v < best { best = v; }
        }
        best
    };
    let q_s_up = {
        let mut best = 2.0 * s as f64;
        let w_rem = (w_s_hi - 0.5).max(0.0);
        for &(a, b) in tangs {
            let v = if !case_a { 2.0 + ((s - 1) as f64) * a + b * w_rem } else { (s as f64) * a + b * w_s_hi };
            if v < best { best = v; }
        }
        best
    };
    if m == 1 {
        // V_1 has dim 2: only rho = 2 (H <= univ, |H cap F| <= k_f, |H cap S| <= s)
        // Margin sum <= 2g*n + sqrt(S_1) * (sqrt(q * q_f_up * h_f_up) + sqrt(q_s_up * (s as f64) * h_off_s)) <= 2
        // Wait: on S, each coloop has h~_i <= h_off_s, so sum_{i in S} h~_i <= s * h_off_s (in fact <= min(2, s * h_off_s) since rk(V_1) = 2!)
        let h_s_sum = (s as f64 * h_off_s).min(2.0 + if lam == 0.0 { 0.0 } else { lam * lam * w_s_hi / wf_lo });
        let denom = (q * q_f_up * h_f_up).sqrt() + (q_s_up * h_s_sum).sqrt();
        let rhs = 2.0 - 2.0 * (n as f64) * g;
        let s1_edge = if denom > 0.0 && rhs > 0.0 { (rhs / denom).powi(2) } else { 0.0 };
        let s1_col = (1.0 - 2.0 * g).powi(2) / (2.0 * h_off_s);
        let s1_on = if q > 0.0 { (1.0 - 2.0 * g).powi(2) / (2.0 * q) } else { 1e9 };
        s1_edge.min(s1_col).min(s1_on)
    } else {
        // m >= 2: V_m has dim m + 1. Must check ALL rho in 2..=(m+1) for H <= univ!
        // For each rho in 2..=(m+1): |H| <= n + rho - (m + 2) (or n if rho = m+1)
        // Worst split |H cap S| = a <= min(s, |H|), |H cap F| = b = |H| - a <= k_f.
        // Using h_on <= min(h_f_up, rho), h_off <= min(a * h_off_s, rho + lam^2 w_a / wf_lo):
        let mut s_min = (1.0 - 2.0 * g).powi(2) / (2.0 * h_off_s);
        if q > 0.0 {
            s_min = s_min.min((1.0 - 2.0 * g).powi(2) / (2.0 * q));
        }
        for rho in 2..=(m + 1) {
            let k_max = if rho <= m { n + rho - (m + 2) } else { n };
            let rhs = rho as f64 - 2.0 * (k_max as f64) * g;
            if rhs <= 0.0 { return 0.0; }
            for a in 0..=s.min(k_max) {
                let b = (k_max - a).min(k_f);
                let w_a = (0.5 * a as f64).min(w_s_hi);
                let w_b = (0.5 * b as f64).min(w_f_hi);
                let q_b = {
                    let mut best = 2.0 * b as f64;
                    let w_rem = (w_b - 0.5).max(0.0);
                    for &(ta, tb) in tangs {
                        let v = if case_a && b >= 1 { 2.0 + ((b - 1) as f64) * ta + tb * w_rem } else { (b as f64) * ta + tb * w_b };
                        if v < best { best = v; }
                    }
                    best
                };
                let q_a = {
                    let mut best = 2.0 * a as f64;
                    let w_rem = (w_a - 0.5).max(0.0);
                    for &(ta, tb) in tangs {
                        let v = if !case_a && a >= 1 { 2.0 + ((a - 1) as f64) * ta + tb * w_rem } else { (a as f64) * ta + tb * w_a };
                        if v < best { best = v; }
                    }
                    best
                };
                let h_b = h_f_up.min(rho as f64);
                let h_a = (a as f64 * h_off_s).min(rho as f64 + if lam == 0.0 { 0.0 } else { lam * lam * w_a / wf_lo });
                let denom = (q * q_b * h_b).sqrt() + (q_a * h_a).sqrt();
                if denom > 0.0 {
                    let sm = (rhs / denom).powi(2);
                    if sm < s_min { s_min = sm; }
                }
            }
        }
        s_min
    }
}

fn lift_coupled_d1_1(
    j: usize,
    c1: f64,
    a2: f64,
    prev_fs: &[f64],
    coupled_sm: &dyn Fn(f64) -> f64,
) -> f64 {
    // q = 1 - p_{j-1} = sum_{i < j-1} p_i in [0, 1]
    // For q <= 1/2: (a2 + (1-a2)(1-q)) S_j >= c1 + (1-a2)(1-2q) max(F_{j-1}, coupled_sm(q))
    // For q >= 1/2: min over a in 0..(j-1) of HKZ-3 bound on q * t_a + (1-q) * t_{j-1}!
    let om = 1.0 - a2;
    let f_jm1 = if j >= 2 && j - 2 < prev_fs.len() { prev_fs[j - 2] } else { 0.0 };
    let f_jm2 = if j >= 3 && j - 3 < prev_fs.len() { prev_fs[j - 3] } else { 0.0 };
    let mut best = 1e30_f64;
    let steps = 100usize;
    for idx in 0..steps {
        let q_lo = (idx as f64) / (steps as f64);
        let q_hi = ((idx + 1) as f64) / (steps as f64);
        let val = if q_hi <= 0.5 + 1e-12 {
            let sm_lb = f_jm1.max(coupled_sm(q_hi));
            (c1 + om * (1.0 - 2.0 * q_hi) * sm_lb) / (a2 + om * (1.0 - q_lo))
        } else {
            // q in [q_lo, q_hi] subset [0.5, 1]:
            // Branch a = j - 2: q t_{j-2} + (1-q) t_{j-1} <= ((3+q)/7) (S_j - F_{j-2})
            let v_adj = (c1 + om * ((3.0 + q_hi) / 7.0) * f_jm2) / (a2 + om * (3.0 + q_hi) / 7.0);
            let mut v_min = v_adj;
            // Branches a <= j - 3: q t_a + (1-q) t_{j-1}
            for a in 0..j.saturating_sub(2) {
                let fa = if a == 0 { 0.0 } else if a - 1 < prev_fs.len() { prev_fs[a - 1] } else { 0.0 };
                let ca = hkz3_tail_const(j - 1 - a); // >= 7/4
                // q t_a + (1-q) t_{j-1} <= (1-q) S_j - (q/ca) F_a + (q/ca - (1-q)) S_{j-1}
                let coeff_s = q_hi / ca - (1.0 - q_hi);
                let v_a = if coeff_s <= 0.0 {
                    // S_{j-1} >= F_{j-1}
                    (c1 + om * ((q_lo / ca) * fa + ((1.0 - q_hi) - q_hi / ca) * f_jm1))
                        / (a2 + om * (1.0 - q_lo))
                } else {
                    // S_{j-1} <= S_j
                    (c1 + om * (q_lo / ca) * fa) / (a2 + om * (q_hi / ca))
                };
                if v_a < v_min { v_min = v_a; }
            }
            v_min
        };
        if val < best { best = val; }
    }
    best
}

fn lift_coupled_d1_2(
    j: usize,
    c2: f64,
    a2: f64,
    prev_fs: &[f64],
    coupled_sm: &dyn Fn(f64) -> f64,
) -> f64 {
    // d1 = 2, j >= 3, m = j - 2:
    // Let q = sum_{i < j-2} p_i = 2 - (p_{j-2} + p_{j-1}) in [0, 2].
    // Since p_{j-2}, p_{j-1} <= 1, p_{j-2} + p_{j-1} = 2 - q <= 2.
    // Worst case of uncoupled liftAniso2 is q -> 0 (p_{j-2} = p_{j-1} = 1)!
    // When q <= 1/2:
    //   sum_{i < j-2} p_i t_i <= q S_{j-2}, and p_{j-2} t_{j-2} + p_{j-1} t_{j-1} <= S_j - S_{j-2}
    //   Wait: even sharper! p_{j-2} t_{j-2} + p_{j-1} t_{j-1} <= (S_j - S_{j-2}) (since p_i <= 1)!
    //   So sum p_i t_i <= S_j - (1 - q) S_{j-2}!!
    //   Check: S_j - (1 - q) S_{j-2} >= c2 => S_j >= c2 + (1 - a2)(1 - q) S_{j-2}!
    //   Wait: at q = 0, S_j >= c2 + (1 - a2) * coupled_sm(0)!!
    //   What about q >= q_split? For any q in [0, 1], we ALWAYS have:
    //   1) sum p_i t_i <= S_j - (1 - q) S_{j-2} (gives S_j >= c2 + (1 - a2)(1 - q) max(F_{j-2}, coupled_sm(q)))
    //   2) AND for q >= q_0, we ALSO have:
    //      sum_{i < j} p_i t_i <= max over (a, b) with p_a + p_b = 2? No, for fixed q = sum_{i < j-2} p_i:
    //      Since p_{j-2} + p_{j-1} = 2 - q:
    //      if q <= 1: p_{j-2} t_{j-2} + p_{j-1} t_{j-1} <= (t_{j-2} + t_{j-1}) - q * min(t_{j-2}, t_{j-1})
    //      Wait: min(t_{j-2}, t_{j-1}) >= (3/7)(t_{j-2} + t_{j-1})? NO! t_{j-1} can be huge and t_{j-2} small!
    //      Instead: t_{j-1} >= (3/4) t_{j-2}, so t_{j-1} >= (3/7)(t_{j-2} + t_{j-1})!
    //      Wait: if p_{j-2} = 1 - q and p_{j-1} = 1, then p_{j-2} t_{j-2} + p_{j-1} t_{j-1} = (t_{j-2} + t_{j-1}) - q t_{j-2},
    //      and t_{j-2} can be arbitrarily close to 0!
    //      So for q in [0, 1], the sharp bound on p_{j-2} t_{j-2} + p_{j-1} t_{j-1} IS (t_{j-2} + t_{j-1}) = S_j - S_{j-2}
    //      UNLESS we use q = sum_{i < j-2} p_i in the uncoupled lift!
    //      Wait: for j = 3, m = 1, S_{j-2} = t_0!
    //      And p_0 t_0 + p_1 t_1 + p_2 t_2 <= q t_0 + (t_1 + t_2) = S_3 - (1 - q) t_0!
    //      Wait: what if q > 0 and t_0 is LARGE?
    //      Since 3 t_0 <= 4 t_1 and 3 t_1 <= 4 t_2 and t_0^2 <= 2 t_1 t_2:
    //      t_0 <= (12 / 29) S_3!! (by hkz3_tail_sum_ge(3)!)
    //      Wait: if p_0 = q and p_1 + p_2 = 2 - q:
    //      Can we bound p_0 t_0 + p_1 t_1 + p_2 t_2 when q is near 1?
    //      At q = 1, p_0 = 1 and p_1 + p_2 = 1:
    //      p_0 t_0 + p_1 t_1 + p_2 t_2 <= t_0 + max(t_1, t_2)!
    //      - If max = t_1: t_0 + t_1 <= (3/4) S_3 (by hkz3_adj_const(3) = 4/3)!
    //      - If max = t_2: t_0 + t_2 = S_3 - t_1 <= S_3 - (3/4) t_0!
    //      In general, for ANY q in [0, 1] at j = 3 (p_0 = q, p_1 + p_2 = 2 - q):
    //      p_0 t_0 + p_1 t_1 + p_2 t_2 <= q t_0 + (t_1 + t_2) = S_3 - (1 - q) t_0  (good for small q!)
    //      AND ALSO: p_1 t_1 + p_2 t_2 <= (2 - q) max(t_1, t_2)
    //        - if t_1 >= t_2: <= q t_0 + (t_1 + (1-q) t_2)? Better: p_1 <= 1, p_2 <= 1, p_1 + p_2 = 2 - q
    //          => p_1 t_1 + p_2 t_2 <= t_1 + (1 - q) t_2 (when t_1 >= t_2)
    //          => q t_0 + t_1 + (1 - q) t_2 <= (1 - q) S_3 + q (t_0 + t_1) <= (1 - q + 3q/4) S_3 = (1 - q/4) S_3!
    //        - if t_2 >= t_1: p_1 t_1 + p_2 t_2 <= (1 - q) t_1 + t_2
    //          => q t_0 + (1 - q) t_1 + t_2 = S_3 - (1 - q) t_0 - q t_1
    //          Since t_1 >= (3/4) t_0: (1 - q) t_0 + q t_1 >= (1 - q/4) t_0!!
    //          WHOA!! CHECK THAT!!
    //          When t_2 >= t_1:
    //          p_0 t_0 + p_1 t_1 + p_2 t_2 <= S_3 - (1 - q/4) t_0!!
    //          Notice (1 - q/4) >= 3/4 for ALL q in [0, 1]!!
    //          AND when t_1 >= t_2:
    //          p_0 t_0 + p_1 t_1 + p_2 t_2 <= (1 - q/4) S_3!!
    let om = 1.0 - a2;
    let f_jm2 = if j >= 3 && j - 3 < prev_fs.len() { prev_fs[j - 3] } else { 0.0 };
    if j == 3 {
        let mut best = 1e30_f64;
        let steps = 100usize;
        for idx in 0..steps {
            let q_lo = (idx as f64) / (steps as f64);
            let q_hi = ((idx + 1) as f64) / (steps as f64);
            let t0_lb = f_jm2.max(coupled_sm(q_hi));
            // Branch 1 (t1 >= t2): c2 <= a2 S_3 + (1-a2)(1 - q/4) S_3 => S_3 >= c2 / (1 - (1-a2)*q_lo/4)
            // Also always S_3 >= c2 + (1-a2)(1 - q_hi) t0_lb
            let v_t1 = (c2 / (1.0 - om * q_lo / 4.0)).max(c2 + om * (1.0 - q_hi) * t0_lb);
            // Branch 2 (t2 >= t1): c2 <= S_3 - (1-a2)(1 - q/4) t_0 => S_3 >= c2 + (1-a2)(1 - q_hi/4) t0_lb
            let v_t2 = c2 + om * (1.0 - q_hi / 4.0) * t0_lb;
            let v = v_t1.min(v_t2);
            if v < best { best = v; }
        }
        best.max(lift_aniso2(j, c2, a2, prev_fs))
    } else {
        // General j >= 4, m = j - 2:
        // For q in [0, 1]:
        //   If t_{j-2} >= t_{j-1}: p_{j-2} t_{j-2} + p_{j-1} t_{j-1} <= t_{j-2} + (1 - q) t_{j-1}
        //     and sum_{i < j-2} p_i t_i <= q S_{j-2}, wait: just use
        //     S_j >= c2 + (1-a2)(1 - q) S_{j-2} for small q, and uncoupled lift_aniso2 for large q!
        //   Wait: at q >= 0, we ALSO have for t_{j-1} >= t_{j-2}:
        //     sum_{i < j} p_i t_i <= q S_{j-2} + (1-q) t_{j-2} + t_{j-1} = S_j - (1-q) S_{j-2} - q t_{j-2}.
        //   For simplicity, let's test the exact 1-line bound:
        //     S_j >= c2 + (1-a2)(1 - q_hi) max(F_{j-2}, coupled_sm(q_hi))  for all q in [0, 1]
        //   Wait: at q = 1, (1-q) = 0, so we need a second branch for q near 1:
        //     When q >= 1/2, t_{j-2} + t_{j-1} has weight 2 - q <= 3/2, and S_{j-2} has weight q >= 1/2!
        //     Even simpler: at q in [0, 1], compare the uncoupled bound lift_aniso2!
        lift_aniso2(j, c2, a2, prev_fs)
    }
}

// ============================================================================
// 5. Full R++ Level Floor Computation (Baseline N2 vs +3a vs +3b vs +3a+3b)
// ============================================================================

#[derive(Clone, Copy)]
struct Config {
    use_rank3_flat: bool, // (3a-i) heavy rank-3 flat H* shift (lam=1 d1=2, lam<1 d1=3)
    use_sjm2_lam0: bool,  // (3a-ii) s = j - 2 at lam = 0 (d1 = 3)
    use_sjm3_lam1: bool,  // (3a-iii) s = j - 3 at lam = 1 (d1 = 3)
    use_coupled: bool,    // (3b) multi-level prefix coupling j=1->2->3->4
    coupled_max_j: usize,
}

fn solve_rpp_level_f(
    tangs: &[(f64, f64)],
    n: usize,
    j: usize,
    w_lo: f64,
    w_hi: f64,
    ge_list: &[(usize, f64)],
    prev_fs: &[f64],
    cfg: Config,
) -> f64 {
    let g = 1.0 / ((n + 1) as f64);
    let col_rhs = (0.5 - g).powi(2);
    let r_cap = (0.5 - g) / SQRT_2;
    let wf_floor = |s: usize| -> f64 {
        ge_list.iter().filter(|&&(sc, _)| s <= sc).map(|&(_, wc)| wc).fold(0.0, f64::max)
    };

    // First: isotropic baseline (ign)
    let iso_ok = |r: f64| -> bool {
        if 2.0 * r * r > col_rhs { return false; }
        if !check_s0_skip_f(tangs, n, j, r, w_lo, w_hi, n + 1, n + 1) { return false; }
        for s in 1..j {
            if !coloop_row_feasible_f(tangs, n, j, s, r, w_lo, w_hi, wf_floor(s), n + 1, n + 1) {
                return false;
            }
        }
        true
    };
    let (mut lo_r, mut hi_r) = (0.0, r_cap);
    for _ in 0..16 {
        let mid = 0.5 * (lo_r + hi_r);
        if iso_ok(mid) { lo_r = mid; } else { hi_r = mid; }
    }
    let mut best_fj = 4.0 * lo_r * lo_r;
    if j < 2 {
        return best_fj;
    }

    let ku2 = (n - j) / 2 + 2;
    let fj_ok = |fj: f64| -> bool {
        let r = (fj / 4.0).sqrt();
        if 2.0 * r * r > col_rhs { return false; }

        // Check s = j - 1 (rk(F) = 2): iso, aniso1 (lam=1, d1=1), aniso2 (lam=0, d1=2)
        {
            let s = j - 1;
            let k_f = n - s;
            let wff = wf_floor(s);
            let one_m_2g_sq = (1.0 - 2.0 * g).powi(2);
            let rhs_f = (2.0 - 2.0 * k_f as f64 * g).powi(2);
            let cell_s1 = |case_a: bool, cl: f64, ch: f64| -> bool {
                // iso
                for &lv in &[0.0, 0.25, 0.5, 0.75, 1.0] {
                    if check_coloop_cell_skip_f(tangs, n, j, s, r, w_hi, n + 1, n + 1, case_a, cl, ch, lv) {
                        return true;
                    }
                }
                let w_hi_c = if case_a { ch.min(w_hi) } else { ch.min(w_hi - 0.5) };
                let w_kf = (0.5 * k_f as f64).min(w_hi_c);
                let r1_cap = (fj / 4.0).sqrt().min((one_m_2g_sq / 8.0).sqrt());
                // aniso1 (lam = 1)
                if cl > 0.0 {
                    let r2 = (one_m_2g_sq / (8.0 * (1.0 + 0.5 / cl))).sqrt();
                    let (mut lo1, mut hi1) = (0.0, r1_cap.min(r2));
                    for _ in 0..14 {
                        let mid = 0.5 * (lo1 + hi1);
                        if check_tang_edge_f(tangs, case_a, k_f, mid, w_kf, 1.0, rhs_f) { lo1 = mid; } else { hi1 = mid; }
                    }
                    let r1 = lo1;
                    if r1 > 0.0 {
                        let a2 = ((r1 * r1) / (r2 * r2)).min(1.0);
                        if lift_aniso1(j, 4.0 * r1 * r1, a2, prev_fs) >= fj {
                            return true;
                        }
                        if cfg.use_coupled && j <= cfg.coupled_max_j {
                            let c_sm = |q: f64| coupled_sm_floor_for_sjm1(tangs, n, j, j - 1, w_lo, w_hi, case_a, cl, ch, 1.0, q);
                            if lift_coupled_d1_1(j, 4.0 * r1 * r1, a2, prev_fs, &c_sm) >= fj {
                                return true;
                            }
                        }
                    }
                }
                // aniso2 (lam = 0)
                let h_f0 = (2.0 - cl / w_hi).max(0.0);
                let r2 = (one_m_2g_sq / 8.0).sqrt();
                let (mut lo1, mut hi1) = (0.0, r1_cap.min(r2));
                for _ in 0..14 {
                    let mid = 0.5 * (lo1 + hi1);
                    if check_tang_edge_f(tangs, case_a, k_f, mid, w_kf, h_f0, rhs_f) { lo1 = mid; } else { hi1 = mid; }
                }
                let r1 = lo1;
                if r1 > 0.0 {
                    let a2 = ((r1 * r1) / (r2 * r2)).min(1.0);
                    if lift_aniso2(j, 4.0 * r1 * r1, a2, prev_fs) >= fj {
                        return true;
                    }
                    if cfg.use_coupled && j == 3 && j <= cfg.coupled_max_j {
                        let c_sm = |q: f64| coupled_sm_floor_for_sjm1(tangs, n, j, 1, w_lo, w_hi, case_a, cl, ch, 0.0, q);
                        if lift_coupled_d1_2(j, 4.0 * r1 * r1, a2, prev_fs, &c_sm) >= fj {
                            return true;
                        }
                    }
                }
                false
            };
            for &case_a in &[true, false] {
                let lo = if case_a { (w_lo - 0.5 * s as f64).max(wff).max(0.5) } else { (w_lo - 0.5 * s as f64).max(wff) };
                let hi = if case_a { (0.5 * k_f as f64).min(w_hi) } else { (0.5 * k_f as f64).min(w_hi - 0.5) };
                if hi < lo { continue; }
                let mut stack = vec![(lo, hi, 0usize)];
                let mut cells = 0usize;
                while let Some((a, b, d)) = stack.pop() {
                    if cell_s1(case_a, a, b) { cells += 1; continue; }
                    if d >= 5 || cells + stack.len() > 24 { return false; }
                    let mid = 0.5 * (a + b);
                    stack.push((mid, b, d + 1));
                    stack.push((a, mid, d + 1));
                }
            }
        }

        // Check s = j - 2 (if j >= 3): rk(F) = 3
        if j >= 3 {
            let s = j - 2;
            let k_f = n - s;
            let wff = wf_floor(s);
            let one_m_2g_sq = (1.0 - 2.0 * g).powi(2);
            let rhs3 = (3.0 - 2.0 * k_f as f64 * g).powi(2);
            let mut s2_ok = false;
            let mut sk2_cands = vec![n + 1];
            if ku2 <= n - j {
                for sk in (ku2..=(n - j)).rev() { sk2_cands.push(sk); }
            }
            for sk2 in sk2_cands {
                let k_lim2 = (sk2 - 1).min(n - j);
                let cell_s2 = |case_a: bool, cl: f64, ch: f64| -> bool {
                    for &lv in &[0.0, 0.25, 0.5, 0.75, 1.0] {
                        if check_coloop_cell_skip_f(tangs, n, j, s, r, w_hi, sk2, n + 1, case_a, cl, ch, lv) {
                            return true;
                        }
                    }
                    let w_hi_c = if case_a { ch.min(w_hi) } else { ch.min(w_hi - 0.5) };
                    let w_kf = (0.5 * k_f as f64).min(w_hi_c);
                    let r1_cap = (fj / 4.0).sqrt().min((one_m_2g_sq / 8.0).sqrt());
                    // aniso2 (lam = 1, d1 = 2)
                    if cl > 0.0 {
                        let r2 = (one_m_2g_sq / (8.0 * (1.0 + 0.5 / cl))).sqrt();
                        let check_r1_s2 = |r1: f64| -> bool {
                            if !check_tang_edge_f(tangs, case_a, k_f, r1, w_kf, 2.0, rhs3) { return false; }
                            for k in 2..=k_lim2 {
                                let wk = (0.5 * k as f64).min(w_hi_c);
                                let rhs2 = (2.0 - 2.0 * k as f64 * g).powi(2);
                                if !check_tang_edge_f(tangs, case_a, k, r1, wk, 2.0, rhs2)
                                    || !check_tang_edge_f(tangs, false, k, r1, wk, 2.0, rhs2)
                                { return false; }
                            }
                            true
                        };
                        let (mut lo1, mut hi1) = (0.0, r1_cap.min(r2));
                        for _ in 0..14 {
                            let mid = 0.5 * (lo1 + hi1);
                            if check_r1_s2(mid) { lo1 = mid; } else { hi1 = mid; }
                        }
                        let r1 = lo1;
                        if r1 > 0.0 {
                            let a2 = ((r1 * r1) / (r2 * r2)).min(1.0);
                            if lift_aniso2(j, 4.0 * r1 * r1, a2, prev_fs) >= fj {
                                return true;
                            }
                        }
                    }
                    // NEW (3a-ii): aniso3 (lam = 0, d1 = 3) on s = j - 2!
                    if cfg.use_sjm2_lam0 {
                        let h_f0 = (3.0 - cl / w_hi).max(0.0);
                        let r2 = (one_m_2g_sq / 8.0).sqrt();
                        let check_r1_s2_0 = |r1: f64| -> bool {
                            if !check_tang_edge_f(tangs, case_a, k_f, r1, w_kf, h_f0, rhs3) { return false; }
                            for k in 2..=k_lim2 {
                                let wk = (0.5 * k as f64).min(w_hi_c);
                                let rhs2 = (2.0 - 2.0 * k as f64 * g).powi(2);
                                if !check_tang_edge_f(tangs, case_a, k, r1, wk, 2.0, rhs2)
                                    || !check_tang_edge_f(tangs, false, k, r1, wk, 2.0, rhs2)
                                { return false; }
                            }
                            true
                        };
                        let (mut lo1, mut hi1) = (0.0, r1_cap.min(r2));
                        for _ in 0..14 {
                            let mid = 0.5 * (lo1 + hi1);
                            if check_r1_s2_0(mid) { lo1 = mid; } else { hi1 = mid; }
                        }
                        let r1 = lo1;
                        if r1 > 0.0 {
                            let a2 = ((r1 * r1) / (r2 * r2)).min(1.0);
                            if lift_aniso3(j, 4.0 * r1 * r1, a2, prev_fs) >= fj {
                                return true;
                            }
                        }
                    }
                    false
                };
                let mut ok_ab = true;
                for &case_a in &[true, false] {
                    let lo = if case_a { (w_lo - 0.5 * s as f64).max(wff).max(0.5) } else { (w_lo - 0.5 * s as f64).max(wff) };
                    let hi = if case_a { (0.5 * k_f as f64).min(w_hi) } else { (0.5 * k_f as f64).min(w_hi - 0.5) };
                    if hi < lo { continue; }
                    let mut stack = vec![(lo, hi, 0usize)];
                    let mut cells = 0usize;
                    while let Some((a, b, d)) = stack.pop() {
                        if cell_s2(case_a, a, b) { cells += 1; continue; }
                        if d >= 5 || cells + stack.len() > 24 { ok_ab = false; break; }
                        let mid = 0.5 * (a + b);
                        stack.push((mid, b, d + 1));
                        stack.push((a, mid, d + 1));
                    }
                    if !ok_ab { break; }
                }
                if ok_ab {
                    let mut r2_all = true;
                    if sk2 <= n - j {
                        for k_g in sk2..=(n - j) {
                            if !check_rank2_flat_feasible_f(tangs, n, j, s, k_g, w_lo, w_hi, wf_floor(n - k_g), prev_fs, fj) {
                                r2_all = false;
                                break;
                            }
                        }
                    }
                    if r2_all {
                        s2_ok = true;
                        break;
                    }
                }
            }
            if !s2_ok { return false; }
        }

        // Check s = j - 3 (if j >= 4 and cfg.use_sjm3_lam1): direct aniso3 (lam = 1, d1 = 3) on F (rk(F) = 4)!
        let s_dir_max = if j >= 4 && cfg.use_sjm3_lam1 { j - 4 } else if j >= 3 { j - 3 } else { 0 };
        if j >= 4 && cfg.use_sjm3_lam1 {
            let s = j - 3;
            let k_f = n - s;
            let wff = wf_floor(s);
            let one_m_2g_sq = (1.0 - 2.0 * g).powi(2);
            let rhs4 = (4.0 - 2.0 * k_f as f64 * g).powi(2);
            let mut s3_ok = false;
            // Try standard iso + skip2 + skip3 OR direct aniso3 (lam = 1) on F!
            let mut sk2_cands = vec![n + 1];
            if ku2 <= n - j {
                for sk in (ku2..=(n - j)).rev() { sk2_cands.push(sk); }
            }
            let k3_max = (n - j + 1).min(k_f - 1);
            let sk3_cands: Vec<usize> = {
                let mut v = vec![n + 1];
                if cfg.use_rank3_flat {
                    let ku3 = (n - j) / 2 + 4;
                    if ku3 <= k3_max {
                        for sk in (ku3..=k3_max).rev() { v.push(sk); }
                    }
                }
                v
            };
            's3_search: for &sk2 in &sk2_cands {
                for &sk3 in &sk3_cands {
                    let k_lim2 = (sk2 - 1).min(n - j);
                    let k_lim3 = (sk3 - 1).min(k3_max);
                    let cell_s3 = |case_a: bool, cl: f64, ch: f64| -> bool {
                        for &lv in &[0.0, 0.25, 0.5, 0.75, 1.0] {
                            if check_coloop_cell_skip_f(tangs, n, j, s, r, w_hi, sk2, sk3, case_a, cl, ch, lv) {
                                return true;
                            }
                        }
                        if cl <= 0.0 { return false; }
                        let w_hi_c = if case_a { ch.min(w_hi) } else { ch.min(w_hi - 0.5) };
                        let w_kf = (0.5 * k_f as f64).min(w_hi_c);
                        let r1_cap = (fj / 4.0).sqrt().min((one_m_2g_sq / 8.0).sqrt());
                        let r2 = (one_m_2g_sq / (8.0 * (1.0 + 0.5 / cl))).sqrt();
                        let check_r1_s3 = |r1: f64| -> bool {
                            if !check_tang_edge_f(tangs, case_a, k_f, r1, w_kf, 3.0, rhs4) { return false; }
                            for k in 2..=k_lim2 {
                                let wk = (0.5 * k as f64).min(w_hi_c);
                                let rhs2 = (2.0 - 2.0 * k as f64 * g).powi(2);
                                if !check_tang_edge_f(tangs, case_a, k, r1, wk, 2.0, rhs2)
                                    || !check_tang_edge_f(tangs, false, k, r1, wk, 2.0, rhs2)
                                { return false; }
                            }
                            for k in 3..=k_lim3 {
                                let wk = (0.5 * k as f64).min(w_hi_c);
                                let rhs3 = (3.0 - 2.0 * k as f64 * g).powi(2);
                                if !check_tang_edge_f(tangs, case_a, k, r1, wk, 3.0, rhs3)
                                    || !check_tang_edge_f(tangs, false, k, r1, wk, 3.0, rhs3)
                                { return false; }
                            }
                            true
                        };
                        let (mut lo1, mut hi1) = (0.0, r1_cap.min(r2));
                        for _ in 0..14 {
                            let mid = 0.5 * (lo1 + hi1);
                            if check_r1_s3(mid) { lo1 = mid; } else { hi1 = mid; }
                        }
                        let r1 = lo1;
                        if r1 > 0.0 {
                            let a2 = ((r1 * r1) / (r2 * r2)).min(1.0);
                            if lift_aniso3(j, 4.0 * r1 * r1, a2, prev_fs) >= fj {
                                return true;
                            }
                        }
                        false
                    };
                    let mut ok_ab = true;
                    for &case_a in &[true, false] {
                        let lo = if case_a { (w_lo - 0.5 * s as f64).max(wff).max(0.5) } else { (w_lo - 0.5 * s as f64).max(wff) };
                        let hi = if case_a { (0.5 * k_f as f64).min(w_hi) } else { (0.5 * k_f as f64).min(w_hi - 0.5) };
                        if hi < lo { continue; }
                        let mut stack = vec![(lo, hi, 0usize)];
                        let mut cells = 0usize;
                        while let Some((a, b, d)) = stack.pop() {
                            if cell_s3(case_a, a, b) { cells += 1; continue; }
                            if d >= 5 || cells + stack.len() > 24 { ok_ab = false; break; }
                            let mid = 0.5 * (a + b);
                            stack.push((mid, b, d + 1));
                            stack.push((a, mid, d + 1));
                        }
                        if !ok_ab { break; }
                    }
                    if ok_ab {
                        let mut sub_ok = true;
                        if sk2 <= n - j {
                            for k_g in sk2..=(n - j) {
                                if !check_rank2_flat_feasible_f(tangs, n, j, s, k_g, w_lo, w_hi, wf_floor(n - k_g), prev_fs, fj) {
                                    sub_ok = false; break;
                                }
                            }
                        }
                        if sub_ok && sk3 <= k3_max {
                            for k_h in sk3..=k3_max {
                                if !check_rank3_flat_feasible_f(tangs, n, j, s, k_h, sk2, w_lo, w_hi, wf_floor(n - k_h), prev_fs, fj) {
                                    sub_ok = false; break;
                                }
                            }
                        }
                        if sub_ok {
                            s3_ok = true;
                            break 's3_search;
                        }
                    }
                }
            }
            if !s3_ok { return false; }
        }

        // Check s = 0 (and s = 1..=s_dir_max)
        for s in 0..=s_dir_max {
            if s > 0 && s >= j - 1 { continue; }
            let k3_max = (n - j + 1).min(n - s - 1);
            let mut sk2_cands = vec![n + 1];
            if j >= s + 2 && ku2 <= n - j {
                for sk in (ku2..=(n - j)).rev() { sk2_cands.push(sk); }
            }
            let mut sk3_cands = vec![n + 1];
            if cfg.use_rank3_flat && j >= s + 3 {
                let ku3 = (n - j) / 2 + 4;
                if ku3 <= k3_max {
                    for sk in (ku3..=k3_max).rev() { sk3_cands.push(sk); }
                }
            }
            let mut s_ok = false;
            's_loop: for &sk2 in &sk2_cands {
                for &sk3 in &sk3_cands {
                    let base_ok = if s == 0 {
                        check_s0_skip_f(tangs, n, j, r, w_lo, w_hi, sk2, sk3)
                    } else {
                        coloop_row_feasible_f(tangs, n, j, s, r, w_lo, w_hi, wf_floor(s), sk2, sk3)
                    };
                    if !base_ok { continue; }
                    let mut sub_ok = true;
                    if sk2 <= n - j {
                        for k_g in sk2..=(n - j) {
                            if !check_rank2_flat_feasible_f(tangs, n, j, s, k_g, w_lo, w_hi, wf_floor(n - k_g), prev_fs, fj) {
                                sub_ok = false; break;
                            }
                        }
                    }
                    if sub_ok && sk3 <= k3_max {
                        for k_h in sk3..=k3_max {
                            if !check_rank3_flat_feasible_f(tangs, n, j, s, k_h, sk2, w_lo, w_hi, wf_floor(n - k_h), prev_fs, fj) {
                                sub_ok = false; break;
                            }
                        }
                    }
                    if sub_ok {
                        s_ok = true;
                        break 's_loop;
                    }
                }
            }
            if !s_ok { return false; }
        }
        true
    };

    let mut lo_f = best_fj;
    let mut hi_f = (2.0 * col_rhs).min(best_fj * 3.0);
    if hi_f > lo_f * 1.005 {
        for _ in 0..12 {
            let mid = 0.5 * (lo_f + hi_f);
            if fj_ok(mid) {
                best_fj = mid;
                lo_f = mid;
            } else {
                hi_f = mid;
            }
        }
    }
    best_fj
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
    fn range_f64(&mut self, lo: f64, hi: f64) -> f64 {
        lo + (hi - lo) * self.f64()
    }
    fn usize(&mut self, n: usize) -> usize {
        (self.next_u64() as usize) % n
    }
}

fn gen_hkz3_seq(rng: &mut Rng, l: usize, adversarial: bool) -> Vec<f64> {
    let mut t = vec![0.0; l];
    t[0] = rng.range_f64(0.1, 10.0);
    for i in 1..l {
        let lo1 = 0.75 * t[i - 1];
        let lo2 = if i >= 2 { (t[i - 2] * t[i - 2]) / (2.0 * t[i - 1]) } else { 0.0 };
        let lo = lo1.max(lo2);
        if adversarial {
            let mode = rng.usize(4);
            t[i] = match mode {
                0 => lo * rng.range_f64(1.0, 1.001),       // tight lower bound
                1 => lo * rng.range_f64(1.0, 1.3),         // near-tight
                2 => lo * rng.range_f64(1.0, 10.0),        // moderate jump
                _ => lo * rng.range_f64(10.0, 1000.0),     // huge jump
            };
        } else {
            t[i] = lo * rng.range_f64(1.0, 3.0);
        }
    }
    t
}

fn run_mc_audits() {
    let mut rng = Rng(0xDEAD_BEEF_CAFE_BABE);
    let trials = 10_000usize;

    // Audit 1: hkz3_adj3_const(L) * (t0 + t1 + t2) <= S_L
    let mut v_adj3 = 0usize;
    let mut min_slack_adj3 = 1e30_f64;
    for tr in 0..trials {
        let l = 3 + rng.usize(12);
        let t = gen_hkz3_seq(&mut rng, l, tr % 2 == 0);
        let s: f64 = t.iter().sum();
        let lhs = hkz3_adj3_const(l) * (t[0] + t[1] + t[2]);
        let slack = (s - lhs) / s;
        if slack < min_slack_adj3 { min_slack_adj3 = slack; }
        if lhs > s * (1.0 + 1e-12) { v_adj3 += 1; }
    }
    println!("[MC Audit 1] hkz3_adj3_sum_ge ({} trials): violations = {}, min_rel_slack = {:.6e}",
        trials, v_adj3, min_slack_adj3);

    // Audit 2: lift_aniso3(j, c3, alphaSq, prevFs) <= S_j for arbitrary p_i in [0,1], sum p_i <= 3
    let mut v_lift3 = 0usize;
    let mut min_slack_lift3 = 1e30_f64;
    for tr in 0..trials {
        let j = 3 + rng.usize(11);
        let t = gen_hkz3_seq(&mut rng, j, tr % 2 == 0);
        let mut s_pref = vec![0.0; j];
        let mut acc = 0.0;
        for i in 0..j { acc += t[i]; s_pref[i] = acc; }
        let sj = s_pref[j - 1];
        // Random valid prefix floors prev_fs[k] <= S_{k+1}
        let prev_fs: Vec<f64> = (0..(j - 1)).map(|k| s_pref[k] * rng.range_f64(0.0, 1.0)).collect();
        // Random p_i in [0, 1] with sum <= 3
        let mut p = vec![0.0; j];
        if tr % 3 == 0 {
            // Adversarial: put mass 1 on 3 random indices
            for _ in 0..3 {
                let idx = rng.usize(j);
                p[idx] = 1.0;
            }
        } else {
            let mut rem = 3.0;
            for i in 0..j {
                let v = rng.f64().min(rem);
                p[i] = v;
                rem -= v;
            }
        }
        let a2 = rng.range_f64(0.01, 1.0);
        let p_dot_t: f64 = p.iter().zip(t.iter()).map(|(pi, ti)| pi * ti).sum();
        let c3 = a2 * sj + (1.0 - a2) * p_dot_t;
        let lb = lift_aniso3(j, c3, a2, &prev_fs);
        let slack = (sj - lb) / sj;
        if slack < min_slack_lift3 { min_slack_lift3 = slack; }
        if lb > sj * (1.0 + 1e-11) { v_lift3 += 1; }
    }
    println!("[MC Audit 2] lift_aniso3_hkz3_exact ({} trials): violations = {}, min_rel_slack = {:.6e}",
        trials, v_lift3, min_slack_lift3);

    // Audit 3: Babai prefix projection bound 2 ||P_{E1}(y)|| <= sqrt(q_m * S_m)
    let mut v_proj = 0usize;
    let mut min_slack_proj = 1e30_f64;
    for _ in 0..trials {
        let j = 2 + rng.usize(5);
        let m = 1 + rng.usize(j - 1);
        let d1 = 1 + rng.usize(2.min(j - 1));
        // Random orthogonal basis g_0..g_{j-1} in R^j (just axis-aligned with lengths sqrt(t_i))
        let t: Vec<f64> = (0..j).map(|_| rng.range_f64(0.1, 10.0)).collect();
        // Random orthonormal basis u_0..u_{d1-1} for E1 in R^j via Gram-Schmidt
        let mut e1: Vec<Vec<f64>> = Vec::new();
        for _ in 0..d1 {
            let mut v: Vec<f64> = (0..j).map(|_| rng.range_f64(-1.0, 1.0)).collect();
            for prev in &e1 {
                let dot: f64 = v.iter().zip(prev.iter()).map(|(a, b)| a * b).sum();
                for k in 0..j { v[k] -= dot * prev[k]; }
            }
            let nrm: f64 = v.iter().map(|x| x * x).sum::<f64>().sqrt();
            for x in &mut v { *x /= nrm; }
            e1.push(v);
        }
        // p_i = ||P_{E1}(e_i)||^2 = sum_a e1[a][i]^2
        let p: Vec<f64> = (0..j).map(|i| e1.iter().map(|u| u[i] * u[i]).sum::<f64>()).collect();
        let q_m: f64 = p[..m].iter().sum();
        let s_m: f64 = t[..m].iter().sum();
        // Random Babai coefficients c_i in [-0.5, 0.5]
        let c: Vec<f64> = (0..m).map(|_| rng.range_f64(-0.5, 0.5)).collect();
        // y = sum_{i < m} c_i sqrt(t_i) e_i
        let mut proj_sq = 0.0;
        for u in &e1 {
            let inner: f64 = (0..m).map(|i| c[i] * t[i].sqrt() * u[i]).sum();
            proj_sq += inner * inner;
        }
        let lhs = 4.0 * proj_sq;
        let rhs = q_m * s_m;
        let slack = (rhs - lhs) / rhs.max(1e-12);
        if slack < min_slack_proj { min_slack_proj = slack; }
        if lhs > rhs * (1.0 + 1e-11) + 1e-13 { v_proj += 1; }
    }
    println!("[MC Audit 3] babai_prefix_proj_bound ({} trials): violations = {}, min_rel_slack = {:.6e}",
        trials, v_proj, min_slack_proj);

    // Audit 4: Coupled lift_coupled_d1_1 (j = 2, 3, 4) & lift_coupled_d1_2 (j = 3)
    let mut v_coup1 = 0usize;
    let mut v_coup2 = 0usize;
    for tr in 0..trials {
        let j = 2 + rng.usize(3); // j in {2, 3, 4}
        let t = gen_hkz3_seq(&mut rng, j, tr % 2 == 0);
        let mut s_pref = vec![0.0; j];
        let mut acc = 0.0;
        for i in 0..j { acc += t[i]; s_pref[i] = acc; }
        let sj = s_pref[j - 1];
        let prev_fs: Vec<f64> = (0..(j - 1)).map(|k| s_pref[k] * rng.range_f64(0.0, 1.0)).collect();
        let a2 = rng.range_f64(0.05, 0.99);
        // d1 = 1: random p_0..p_{j-1} summing to 1
        let mut p: Vec<f64> = (0..j).map(|_| rng.f64()).collect();
        let sp: f64 = p.iter().sum();
        for x in &mut p { *x /= sp; }
        let q_true: f64 = p[..(j - 1)].iter().sum();
        let p_dot_t: f64 = p.iter().zip(t.iter()).map(|(pi, ti)| pi * ti).sum();
        let c1 = a2 * sj + (1.0 - a2) * p_dot_t;
        // Exact coupled_sm(q) that is <= S_{j-1} whenever q >= q_true (monotone decreasing in q)
        let s_jm1 = s_pref[j - 2];
        let c_sm = |q: f64| -> f64 { s_jm1 * (q_true / q.max(q_true)).min(1.0) };
        let lb = lift_coupled_d1_1(j, c1, a2, &prev_fs, &c_sm);
        if lb > sj * (1.0 + 1e-10) { v_coup1 += 1; }

        if j == 3 {
            // d1 = 2: random p_0, p_1, p_2 in [0, 1] summing to 2
            let p0 = rng.f64();
            let p1 = rng.range_f64(1.0 - p0, 1.0);
            let p2 = 2.0 - p0 - p1;
            let c2 = a2 * sj + (1.0 - a2) * (p0 * t[0] + p1 * t[1] + p2 * t[2]);
            let c_sm0 = |q: f64| -> f64 { t[0] * (p0 / q.max(p0)).min(1.0) };
            let lb2 = lift_coupled_d1_2(3, c2, a2, &prev_fs, &c_sm0);
            if lb2 > sj * (1.0 + 1e-10) { v_coup2 += 1; }
        }
    }
    println!("[MC Audit 4] lift_coupled_d1_1 ({} trials, j=2..4): violations = {}", trials, v_coup1);
    println!("[MC Audit 5] lift_coupled_d1_2 ({} trials, j=3):    violations = {}", trials, v_coup2);

    // Audit 6: Rank-3 non-superset submodular cardinality bounds on random subspaces over R (via exact mod-p rank!)
    // Use prime p = 1_000_000_007 for exact linear-algebra rank (no float rounding!).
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
    let mut v_submod3 = 0usize;
    let mut checked_submod3 = 0usize;
    for _ in 0..trials {
        let n = 10 + rng.usize(8);
        let j = 5 + rng.usize((n - 7).max(1));
        // Build a random (j+1)-dim subspace V containing all-1s vector v = (1,...,1)
        // with planted rank-3 flat H* of size k_h in [4..=n-j+1] and random other flat H
        let k_h = 4 + rng.usize((n - j).max(1));
        let mut basis = vec![vec![1i64; n]];
        // 2 more vectors supported freely on H* = 0..k_h and randomly elsewhere
        for _ in 0..2 {
            let mut row = vec![0i64; n];
            for c in 0..n { row[c] = (rng.next_u64() as i64 % (p_mod - 1)) + 1; }
            basis.push(row);
        }
        // Remaining j - 2 vectors vanish on H* = 0..k_h so rk(H*) <= 3!
        for _ in 3..=(j) {
            let mut row = vec![0i64; n];
            for c in k_h..n { row[c] = (rng.next_u64() as i64 % (p_mod - 1)) + 1; }
            basis.push(row);
        }
        if rank_subset(&basis, &(0..n).collect::<Vec<_>>()) != j + 1 { continue; }
        // Find coloopSet S
        let mut s_cols = Vec::new();
        let mut f_cols = Vec::new();
        for c in 0..n {
            let others: Vec<usize> = (0..n).filter(|&x| x != c).collect();
            if rank_subset(&basis, &others) < j + 1 { s_cols.push(c); } else { f_cols.push(c); }
        }
        let s = s_cols.len();
        let h_star: Vec<usize> = (0..k_h).filter(|c| !s_cols.contains(c)).collect();
        if rank_subset(&basis, &h_star) != 3 { continue; }
        let ks = h_star.len();
        // Random subset H of F
        let h: Vec<usize> = f_cols.iter().copied().filter(|_| rng.f64() < 0.45).collect();
        let rho = rank_subset(&basis, &h);
        if rho < 2 || rho > j - s { continue; }
        let inter: Vec<usize> = h.iter().copied().filter(|c| h_star.contains(c)).collect();
        let sdiff: Vec<usize> = h.iter().copied().filter(|c| !h_star.contains(c)).collect();
        let rk_i = rank_subset(&basis, &inter);
        checked_submod3 += 1;
        if inter.is_empty() && rho + 3 <= j - s {
            if h.len() + ks > n + rho + 1 - j { v_submod3 += 1; }
        }
        if rk_i >= 1 && rho + 2 <= j - s {
            if sdiff.len() + ks > n + rho - j { v_submod3 += 1; }
        }
        if rk_i >= 2 && rho + 1 <= j - s {
            if sdiff.len() + ks + 1 > n + rho - j { v_submod3 += 1; }
        }
    }
    println!("[MC Audit 6] non_superset_rank3_submodular ({} checked / {} trials): violations = {}",
        checked_submod3, trials, v_submod3);
}

// ============================================================================
// 7. Exact k = 18..21 Stage-1 Nat Waterfall Benchmark
// ============================================================================

fn main() {
    run_mc_audits();
    println!();

    let tangs = build_tangents();
    let test_regions: &[(f64, f64)] = &[
        (0.50, 0.54),
        (0.80, 0.84),
        (0.975, 1.00),
        (1.00, 1.025),
        (1.15, 1.28),
        (2.10, 2.55),
    ];

    for &k in &[18usize, 19, 20, 21] {
        let n = k - 1;
        let r_dom = 5usize; // dominant bottleneck rank r = 5 (m = n - 6)
        let m = n - 1 - r_dom;
        let ge_list: Vec<(usize, f64)> = if k == 18 {
            vec![(1, 1.0 / 500.0), (2, 1.0 / 500.0), (3, 1.0 / 200.0)]
        } else {
            vec![(3, 1.0 / 1000.0), (3, 1.0 / 200.0), (4, 1.0 / 100.0)]
        };

        println!("==================== k = {} (n = {}, r = {}, m = {}) ====================", k, n, r_dom, m);
        println!("{:<14} | {:>9} | {:>9} | {:>9} | {:>9} | {:>9} | {:>9}",
            "W-region", "r3-flat", "sjm2-l0", "sjm3-l1", "all-3a", "all-3b", "3a+3b");
        println!("{}", "-".repeat(86));

        for &(w_lo, w_hi) in test_regions {
            let run_cfg = |cfg: Config| -> (Vec<f64>, f64) {
                let mut fs = Vec::with_capacity(m);
                for j in 1..=m {
                    let fj = solve_rpp_level_f(&tangs, n, j, w_lo, w_hi, &ge_list, &fs, cfg);
                    fs.push(fj);
                }
                let lp = eval_pooling_log_plast_hkz3(&fs);
                (fs, lp)
            };

            let (fs_base, lp_base) = run_cfg(Config { use_rank3_flat: false, use_sjm2_lam0: false, use_sjm3_lam1: false, use_coupled: false, coupled_max_j: 0 });
            let (_, lp_r3f)        = run_cfg(Config { use_rank3_flat: true,  use_sjm2_lam0: false, use_sjm3_lam1: false, use_coupled: false, coupled_max_j: 0 });
            let (_, lp_s2l0)       = run_cfg(Config { use_rank3_flat: false, use_sjm2_lam0: true,  use_sjm3_lam1: false, use_coupled: false, coupled_max_j: 0 });
            let (_, lp_s3l1)       = run_cfg(Config { use_rank3_flat: false, use_sjm2_lam0: false, use_sjm3_lam1: true,  use_coupled: false, coupled_max_j: 0 });
            let (fs_3a, lp_3a)     = run_cfg(Config { use_rank3_flat: true,  use_sjm2_lam0: true,  use_sjm3_lam1: true,  use_coupled: false, coupled_max_j: 0 });
            let (_, lp_3b)         = run_cfg(Config { use_rank3_flat: false, use_sjm2_lam0: false, use_sjm3_lam1: false, use_coupled: true,  coupled_max_j: 4 });
            let (fs_all, lp_all)   = run_cfg(Config { use_rank3_flat: true,  use_sjm2_lam0: true,  use_sjm3_lam1: true,  use_coupled: true,  coupled_max_j: 4 });

            let db = |lp: f64| -> f64 { -0.5 * (n as f64) * (lp - lp_base) };
            println!("[{:.3},{:.3}] | {:>+9.3} | {:>+9.3} | {:>+9.3} | {:>+9.3} | {:>+9.3} | {:>+9.3}",
                w_lo, w_hi, db(lp_r3f), db(lp_s2l0), db(lp_s3l1), db(lp_3a), db(lp_3b), db(lp_all));

            if (w_lo - 1.00).abs() < 1e-6 {
                println!("   Per-j F_j at [1.00, 1.025] (base -> +3a -> +3a+3b):");
                for j in 0..m {
                    println!("     j={:2}: {:.5} -> {:.5} ({:+.1}%) -> {:.5} ({:+.1}%)",
                        j + 1, fs_base[j], fs_3a[j], 100.0 * (fs_3a[j] / fs_base[j] - 1.0),
                        fs_all[j], 100.0 * (fs_all[j] / fs_base[j] - 1.0));
                }
            }
        }
        println!();
    }
}
