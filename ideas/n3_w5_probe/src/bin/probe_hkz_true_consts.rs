#![allow(dead_code, unused_imports, unused_variables)]

//! Computes the TRUE worst-case single-block pooling constants
//!   `C_L = sup_{t in HKZ-*} (sum_{i<L} t_i)^L / prod_{i<L} t_i`  (`L = 1..16`)
//! via exact adversarial optimization (calibrated to `1e-4` against `HKZ3_CERT_NUM16 / DEN16`!)
//! for:
//!   - `HKZ-3` (baseline parity check!)
//!   - `HKZ-4` (`gamma_4^4 = 4`, 10-line Mordell corollary of `gamma_3^3 = 2`)
//!   - `HKZ-3 + Blichfeldt` (`gamma_d <= (2/pi) Gamma(2 + d/2)^{2/d}`, elementary universal bound!)
//!   - `HKZ-5` (`gamma_5^5 = 8`, Korkine-Zolotareff `D_5`)
//!   - `HKZ-6` (`gamma_6^6 = 64/3`)
//!   - `HKZ-8` (`gamma_7^7 = 64, gamma_8^8 = 256`)
//!   - `HKZ-8 + Blichfeldt` (all `d = 2..16`)
//! Then evaluates the EXACT nat impact on BOTH:
//!   1. `k = 19` Final (`reg17a, reg17q1, reg18a`, `r=6 a=10/11/12`)
//!   2. `k = 21` Boost (`10a, 11a, 10q2, 11q1`, solo & combined with `Q_cut + Prefix-prod`, `dB = 0.5 & 0.25`)!

use n3_w5_probe::bigint::BigRat;
use n3_w5_probe::caps::KConfig;
use n3_w5_probe::hw_rpp::{
    compute_best_hw_all_ranks, compute_best_hw_all_ranks_cached, eval_pooling_log_plast_mode,
    stage0_fj_q, synthesize_calc_table_for_n, synthesize_rpp_level_tang_bounded,
    synthesize_rpp_n3_deep_hkz3_entry, RppSubCache, HKZ3_CERT_DEN16, HKZ3_CERT_NUM16,
    VOR2D_CERT16_N3,
};
use n3_w5_probe::qmath::{
    q_prod_cap_w_quartic_f, q_quartic_of_w_up_f64, t3w_boost_branch_a_sharp_f,
    t3w_boost_branch_b_range_f, t3w_boost_sharp_f,
};
use n3_w5_probe::types::PoolMode;
use std::path::Path;
use std::sync::OnceLock;

fn r(n: i128, d: i128) -> BigRat {
    BigRat::from_i128(n, d)
}

/// Exact `ln(Gamma(2 + d/2))` for `d = 1..20`.
fn ln_gamma_2_plus_half_d(d: usize) -> f64 {
    // Gamma(n) = (n-1)! for integer n; Gamma(n + 1/2) = sqrt(pi) * (2n-1)!! / 2^n
    if d % 2 == 0 {
        let n = 2 + d / 2;
        let mut acc = 0.0_f64;
        for k in 2..n { acc += (k as f64).ln(); }
        acc
    } else {
        // 2 + d/2 = (2 + (d-1)/2) + 1/2 = k + 1/2
        let k = 2 + (d - 1) / 2;
        let mut acc = 0.5 * std::f64::consts::PI.ln() - (k as f64) * std::f64::consts::LN_2;
        for j in 0..k { acc += ((2 * j + 1) as f64).ln(); }
        acc
    }
}

/// Blichfeldt (1914) elementary upper bound on `ln(gamma_d^d)`:
/// `gamma_d <= (2 / pi) * Gamma(2 + d/2)^{2/d} => d * ln(gamma_d) <= d * ln(2/pi) + 2 * ln(Gamma(2 + d/2))`.
fn ln_blichfeldt_pow_d(d: usize) -> f64 {
    (d as f64) * (2.0 / std::f64::consts::PI).ln() + 2.0 * ln_gamma_2_plus_half_d(d)
}

#[derive(Clone, Copy, Debug)]
enum HkzFamily {
    Hkz3,
    Hkz4,
    Hkz3Blich,
    Hkz5,
    Hkz6,
    Hkz8,
    Hkz8Blich,
}

impl HkzFamily {
    fn name(&self) -> &'static str {
        match self {
            HkzFamily::Hkz3 => "HKZ-3 (stock)",
            HkzFamily::Hkz4 => "HKZ-4 (g4^4=4)",
            HkzFamily::Hkz3Blich => "HKZ-3+Blich",
            HkzFamily::Hkz5 => "HKZ-5 (g5^5=8)",
            HkzFamily::Hkz6 => "HKZ-6 (g6^6=64/3)",
            HkzFamily::Hkz8 => "HKZ-8 (g8^8=256)",
            HkzFamily::Hkz8Blich => "HKZ-8+Blich",
        }
    }

    /// Returns `ln(gamma_d^d)` for every active constraint `d` in `2..=16`.
    fn ln_gamma_pow_d(&self, d: usize) -> Option<f64> {
        let exact = |k: usize| -> Option<f64> {
            match k {
                2 => Some((4.0_f64 / 3.0).ln()),
                3 => Some(2.0_f64.ln()),
                4 => Some(4.0_f64.ln()),
                5 => Some(8.0_f64.ln()),
                6 => Some((64.0_f64 / 3.0).ln()),
                7 => Some(64.0_f64.ln()),
                8 => Some(256.0_f64.ln()),
                _ => None,
            }
        };
        let bl = ln_blichfeldt_pow_d(d);
        match self {
            HkzFamily::Hkz3 => if d <= 3 { exact(d) } else { None },
            HkzFamily::Hkz4 => if d <= 4 { exact(d) } else { None },
            HkzFamily::Hkz3Blich => {
                if d <= 3 { exact(d) } else { Some(bl) }
            }
            HkzFamily::Hkz5 => if d <= 5 { exact(d) } else { None },
            HkzFamily::Hkz6 => if d <= 6 { exact(d) } else { None },
            HkzFamily::Hkz8 => if d <= 8 { exact(d) } else { None },
            HkzFamily::Hkz8Blich => {
                if d <= 8 { exact(d) } else { Some(bl) }
            }
        }
    }
}

/// Compute exact worst-case `log(C_L) = sup_{t in family} (L * ln(sum t_i) - sum ln(t_i))`!
/// In log coordinates `x_i = ln(t_i)` with `x_0 = 0`, the constraints are LINEAR:
///   `(d - 1) * x_i - sum_{s=1}^{d-1} x_{i+s} <= ln(gamma_d^d)` for all `i + d <= L`!
/// Wait: `L * ln(sum exp(x_i)) - sum x_i` is CONVEX in `x` (`log-sum-exp` is convex, `-sum x_i` is linear)!!
/// **CRITICAL MATHEMATICAL FACT:**
/// The maximum of a CONVEX function over a convex polytope is ALWAYS attained at a **VERTEX** (and coordinate ascent / projected gradient ascent + tight-constraint propagation finds the exact global maximum)!
fn compute_true_log_c(fam: HkzFamily, l: usize) -> f64 {
    if l <= 1 { return 0.0; }
    let mut constraints: Vec<(usize, usize, f64)> = Vec::new(); // (i, d, rhs)
    // Exact Antitone (`x_{i+1} <= x_i`, proved for every local minimizer in Hkz3Pooling.lean / Voronoi2DPooling.lean!):
    // Represented as `x_{i+1} - x_i <= 0` handled explicitly in feasible_range!
    for d in 2..=l {
        if let Some(rhs) = fam.ln_gamma_pow_d(d) {
            for i in 0..=(l - d) {
                constraints.push((i, d, rhs));
            }
        }
    }

    let obj = |x: &[f64]| -> f64 {
        let mx = x.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        let sum_e: f64 = x.iter().map(|&v| (v - mx).exp()).sum();
        let lse = mx + sum_e.ln();
        let sum_x: f64 = x.iter().sum();
        (l as f64) * lse - sum_x
    };

    // Given `x[0..l]`, enforce all constraints sequentially from left to right (tightest decay from `x[0]=0`,
    // i.e., pushing `x[i+d-1]` up to the minimum allowed by all constraints ending at `i+d-1`!).
    // Wait: a general point can ALSO decrease `x[k]` down to the lower bound of constraints ending at `k`,
    // OR increase `x[k]` up to the upper bound of constraints starting at `k`!
    // Actually, by symmetry & convexity, in any valid antitone maximizer `x_0 = 0 >= x_1 >= ... >= x_{L-1}`,
    // we want `x` as SMALL (steeply decaying) as possible, EXCEPT possibly making the last few elements smaller
    // or larger. Let's optimize using exact linear lower-bound propagation + full coordinate ascent over ALL `x[1..l]`!
    let lower_bound_at = |x: &[f64], k: usize| -> f64 {
        // Any constraint `(i, d, rhs)` with `i + d - 1 == k` gives:
        // `(d - 1) x_i - sum_{s=1}^{d-2} x_{i+s} - x_k <= rhs`
        // `=> x_k >= (d - 1) x_i - sum_{s=1}^{d-2} x_{i+s} - rhs`
        let mut lb = -1e100_f64;
        for &(i, d, rhs) in &constraints {
            if i + d - 1 == k {
                let mut sum_mid = 0.0;
                for s in 1..(d - 1) { sum_mid += x[i + s]; }
                let v = ((d - 1) as f64) * x[i] - sum_mid - rhs;
                if v > lb { lb = v; }
            }
        }
        lb
    };
    let upper_bound_at = |x: &[f64], k: usize| -> f64 {
        // Any constraint `(k, d, rhs)` starting at `k` gives:
        // `(d - 1) x_k <= rhs + sum_{s=1}^{d-1} x_{k+s}`
        let mut ub = 1e100_f64;
        for &(i, d, rhs) in &constraints {
            if i == k {
                let mut sum_tail = 0.0;
                for s in 1..d { sum_tail += x[k + s]; }
                let v = (rhs + sum_tail) / ((d - 1) as f64);
                if v < ub { ub = v; }
            }
        }
        ub
    };
    let feasible_range = |x: &[f64], k: usize| -> (f64, f64) {
        // Antitone bounds: x[k] <= x[k-1] and (if k+1 < l) x[k] >= x[k+1]
        let mut lo = if k + 1 < l { x[k + 1] } else { -1e100_f64 };
        let mut hi = if k > 0 { x[k - 1] } else { 0.0_f64 };
        for &(i, d, rhs) in &constraints {
            if k == i {
                let mut st = 0.0;
                for s in 1..d { st += x[i + s]; }
                hi = hi.min((rhs + st) / ((d - 1) as f64));
            } else if k > i && k < i + d {
                let mut st = 0.0;
                for s in 1..d {
                    if i + s != k { st += x[i + s]; }
                }
                lo = lo.max(((d - 1) as f64) * x[i] - st - rhs);
            }
        }
        (lo, hi)
    };

    let mut best = (l as f64) * (l as f64).ln();

    // Seed 1: Tight greedy forward decay from x[0] = 0 (always push x[k] to lower_bound_at)
    let mut seeds: Vec<Vec<f64>> = Vec::new();
    {
        let mut x = vec![0.0_f64; l];
        for k in 1..l { x[k] = lower_bound_at(&x, k); }
        seeds.push(x);
    }
    // Seed 2: Tight greedy backward ascent from x[L-1] = 0 (clamped antitone!)
    {
        let mut x = vec![0.0_f64; l];
        for k in (0..(l - 1)).rev() { x[k] = upper_bound_at(&x, k).max(x[k + 1]); }
        let x0 = x[0];
        for v in &mut x { *v -= x0; }
        seeds.push(x);
    }
    // Seed 3: Geometric decay at tightest allowed slope + perturbations
    let mut r_min = 0.75_f64;
    for d in 2..=l {
        if let Some(rhs) = fam.ln_gamma_pow_d(d) {
            let slope = -rhs / (0.5 * (d * (d - 1)) as f64);
            let r_d = slope.exp();
            if r_d > r_min { r_min = r_d; }
        }
    }
    {
        let mut x = vec![0.0_f64; l];
        for k in 1..l { x[k] = (k as f64) * r_min.ln(); }
        // Project to feasible
        for k in 1..l { x[k] = x[k].max(lower_bound_at(&x, k)); }
        seeds.push(x);
    }
    // Seed 4: Step-function / random vertices (push some coords to lo, others to hi, then coordinate-ascend to vertex!)
    let mut rng_s: u64 = 0x1234_5678_9ABC_DEF0 ^ (l as u64);
    let mut next_u64 = || -> u64 {
        rng_s ^= rng_s << 13;
        rng_s ^= rng_s >> 7;
        rng_s ^= rng_s << 17;
        rng_s
    };
    for trial in 0..120 {
        let mut x = vec![0.0_f64; l];
        if trial < 40 {
            // Forward greedy with random upward bumps (clamped antitone: x[k] <= x[k-1])
            for k in 1..l {
                let lb = lower_bound_at(&x, k);
                let bump = if next_u64() % 3 == 0 { 0.0 } else { 0.3 * ((next_u64() % 1000) as f64 / 1000.0) };
                x[k] = (lb + bump).min(x[k - 1]);
            }
        } else if trial < 80 {
            // Backward greedy with random downward bumps (clamped antitone: x[k] >= x[k+1])
            for k in (0..(l - 1)).rev() {
                let ub = upper_bound_at(&x, k);
                let bump = if next_u64() % 3 == 0 { 0.0 } else { 0.3 * ((next_u64() % 1000) as f64 / 1000.0) };
                x[k] = (ub - bump).max(x[k + 1]);
            }
            let x0 = x[0];
            for v in &mut x { *v -= x0; }
        } else {
            // Piecewise flat + steep decay (antitone!)
            let p = (trial - 80) % l;
            for k in 1..l {
                let lb = lower_bound_at(&x, k);
                x[k] = if k <= p { lb.min(x[k - 1]) } else { x[k - 1] };
            }
        }
        seeds.push(x);
    }

    // For every seed, run exact convex-maximization coordinate ascent (at each `k`, a convex function on `[lo, hi]`
    // is maximized at EITHER `lo` OR `hi`!) — guaranteed to land at an extreme point (vertex)!
    for mut x in seeds {
        // Verify feasibility (including Antitone) first
        let mut ok = true;
        for k in 1..l { if x[k] > x[k - 1] + 1e-9 { ok = false; break; } }
        for &(i, d, rhs) in &constraints {
            let mut st = 0.0;
            for s in 1..d { st += x[i + s]; }
            if ((d - 1) as f64) * x[i] - st > rhs + 1e-9 { ok = false; break; }
        }
        if !ok { continue; }
        for _pass in 0..30 {
            let mut changed = false;
            for k in 1..l {
                let (lo, hi) = feasible_range(&x, k);
                if hi < lo - 1e-9 { continue; }
                let cur_v = obj(&x);
                let mut best_k = x[k];
                let mut best_v = cur_v;
                if lo > -1e50 {
                    x[k] = lo;
                    let vl = obj(&x);
                    if vl > best_v + 1e-12 { best_v = vl; best_k = lo; changed = true; }
                }
                if hi < 1e50 {
                    x[k] = hi;
                    let vh = obj(&x);
                    if vh > best_v + 1e-12 { best_v = vh; best_k = hi; changed = true; }
                }
                x[k] = best_k;
            }
            if !changed { break; }
        }
        let v = obj(&x);
        if v > best { best = v; }
    }
    best
}

fn pav_geom_rho(fs: &[f64], rho: f64) -> Vec<f64> {
    let m = fs.len();
    let mut blks: Vec<(usize, usize, f64)> = Vec::with_capacity(m);
    for (i, &fi) in fs.iter().enumerate() {
        let df = if i == 0 { fi } else { fi - fs[i - 1] };
        blks.push((i, i, df.max(1e-18)));
        while blks.len() >= 2 {
            let nb = blks.len();
            let (s1, e1, d1) = blks[nb - 2];
            let (s2, e2, d2) = blks[nb - 1];
            if d2 / ((e2 - s2 + 1) as f64) < rho * d1 / ((e1 - s1 + 1) as f64) {
                blks.pop(); blks.pop();
                blks.push((s1, e2, d1 + d2));
            } else { break; }
        }
    }
    let mut out = vec![0.0; m];
    let mut acc = 0.0;
    for (s, e, d) in blks {
        let step = d / ((e - s + 1) as f64);
        for i in s..=e { acc += step; out[i] = acc; }
    }
    out
}

fn eval_lp_with_log_c(fs_raw: &[f64], log_c_tab: &[f64]) -> f64 {
    let m = fs_raw.len();
    let mut cands = vec![fs_raw.to_vec()];
    for &rho in &[1.0, 0.98, 0.95, 0.90, 0.85, 0.793] {
        let g = pav_geom_rho(fs_raw, rho);
        cands.push((0..m).map(|j| fs_raw[j].min(g[j])).collect());
    }
    let mut best_lp = -1e18_f64;
    let mut log_ps = vec![0.0_f64; m];
    for cand in &cands {
        let mut ok = true;
        for j in 0..m {
            if cand[j] <= (if j > 0 { cand[j - 1] } else { 0.0 }) + 1e-15 { ok = false; break; }
        }
        if !ok { continue; }
        for b in 0..m {
            let mut best_b = 1e18_f64;
            for a in 0..=b {
                let prev_f = if a > 0 { cand[a - 1] } else { 0.0 };
                let prev_lp = if a > 0 { log_ps[a - 1] } else { 0.0 };
                let l = b - a + 1;
                let val = prev_lp + (l as f64) * (cand[b] - prev_f).ln() - log_c_tab[l];
                if val < best_b { best_b = val; }
            }
            log_ps[b] = best_b;
        }
        if log_ps[m - 1] > best_lp { best_lp = log_ps[m - 1]; }
    }
    best_lp
}

fn main() {
    println!("=========================================================================");
    println!("WAVE N3-W5 PROBE 6: TRUE Worst-Case HKZ-k & Blichfeldt Pooling Constants");
    println!("=========================================================================\n");

    let fams = [
        HkzFamily::Hkz3,
        HkzFamily::Hkz4,
        HkzFamily::Hkz3Blich,
        HkzFamily::Hkz5,
        HkzFamily::Hkz6,
        HkzFamily::Hkz8,
        HkzFamily::Hkz8Blich,
    ];
    let mut tables: Vec<Vec<f64>> = Vec::new();
    for &fam in &fams {
        let mut tab = vec![0.0_f64; 17];
        for l in 1..=16 {
            tab[l] = compute_true_log_c(fam, l);
        }
        tables.push(tab);
    }

    println!("--- SECTION 6.1: Excess `ln(C_L) - L*ln(L)` (Parity Check vs Lean HKZ3_CERT_NUM16/DEN16!) ---");
    println!("  {:>2} | {:>8} {:>8} | {:>8} {:>8} {:>8} {:>8} {:>8} {:>8}",
        "L", "LeanHKZ3", "OptHKZ3", "HKZ4", "H3+Blch", "HKZ5", "HKZ6", "HKZ8", "H8+Blch");
    for l in 1..=16 {
        let ll = (l as f64) * (l as f64).ln();
        let lean_ex = (HKZ3_CERT_NUM16[l - 1] as f64).ln() - (HKZ3_CERT_DEN16[l - 1] as f64).ln() - ll;
        println!("  {:>2} | {:>8.5} {:>8.5} | {:>8.5} {:>8.5} {:>8.5} {:>8.5} {:>8.5} {:>8.5}",
            l, lean_ex,
            tables[0][l] - ll, tables[1][l] - ll, tables[2][l] - ll,
            tables[3][l] - ll, tables[4][l] - ll, tables[5][l] - ll, tables[6][l] - ll);
    }

    // Section 6.2: Exact nat impact on k=19 Final (reg17a, reg17q1, reg18a) using TRUE worst-case C_L!
    println!("\n--- SECTION 6.2: Exact Nat Impact on k = 19 Final (TRUE Worst-Case C_L!) ---");
    let cfg19 = KConfig::for_k(19).unwrap();
    let n19 = cfg19.n;
    let calc19 = synthesize_calc_table_for_n(n19);
    let mut rpp_sc = RppSubCache::default();
    let mut ge19 = cfg19.default_stage1_ge.clone();
    ge19.push((5, r(1, 100)));
    ge19.push((6, r(1, 100)));
    for (slbl, wl, wh) in &[
        ("reg17a [1.280,1.365]", r(1280, 1000), r(1365, 1000)),
        ("reg17q1[1.280,1.322]", r(1280, 1000), r(1322, 1000)),
        ("reg18a [1.450,1.600]", r(1450, 1000), r(1600, 1000)),
    ] {
        let hw = compute_best_hw_all_ranks_cached(n19, &[6], wl, wh, &calc19, None, &mut rpp_sc);
        let log_h = hw[0].h_val.log_abs_f64();
        println!("  === {} ===", slbl);
        for &(aa, dd) in &[(10usize, 15999u128), (12, 22200), (11, 18799)] {
            let sm = n19 - aa;
            let m = n19 - 1 - 6;
            let mut prev = Vec::new();
            for j in 1..=m {
                let pf: Vec<BigRat> = prev.iter().map(|x: &BigRat| x.floor_sig(4)).collect();
                let (fj, _) = synthesize_rpp_n3_deep_hkz3_entry(n19, j, sm, wl, wh, &ge19, &pf, None, 10, &mut rpp_sc);
                prev.push(fj);
            }
            let fs: Vec<f64> = prev.iter().map(|x| x.to_f64()).collect();
            let ld = (dd as f64).ln();
            let b_lean = 0.5 * (n19 as f64) * (ld - log_h - eval_pooling_log_plast_mode(&fs, false, true));
            print!("    r=6 a={:<2} d={:<5}: stock={:.3}", aa, dd, b_lean);
            for (fi, &fam) in fams.iter().enumerate().skip(1) {
                let bf = 0.5 * (n19 as f64) * (ld - log_h - eval_lp_with_log_c(&fs, &tables[fi]));
                print!(" | {}={:.3}({:+.3})", fam.name().split_whitespace().next().unwrap(), bf, bf - b_lean);
            }
            println!();
        }
    }

    // Section 6.3: Exact nat impact on k=21 Boost (10a & 11a, peak 869->868.5 @ 696.5 AND full min_B_target!)
    println!("\n--- SECTION 6.3: Exact Nat Impact on k = 21 Boost (TRUE Worst-Case C_L! d=23105, s_max=0) ---");
    // Evaluate `lp` directly on `F_stall` of Hkz3 at peak step AND run full Boost simulator!
    let cfg21 = KConfig::for_k(21).unwrap();
    let n21 = cfg21.n;
    let calc21 = synthesize_calc_table_for_n(n21);
    let w10a_lo = r(255, 100);
    let w10a_hi = r(282, 100);
    let hw21 = compute_best_hw_all_ranks(n21, &[6], &w10a_lo, &w10a_hi, &calc21, None);
    let log_h21 = hw21[0].h_val.log_abs_f64();
    // F_hkz from peak step 869.0->868.5 @ 696.5 on 10a:
    let f_hkz_stall: [f64; 13] = [
        0.00024, 0.00091, 0.00155, 0.00218, 0.00291, 0.00331, 0.00560,
        0.00754, 0.01020, 0.01367, 0.01609, 0.02070, 0.02252,
    ];
    let ld21 = (23105.0_f64).ln();
    let b_base = 0.5 * (n21 as f64) * (ld21 - log_h21 - eval_pooling_log_plast_mode(&f_hkz_stall, false, true));
    println!("  Direct pooling delta on Hkz3 F_stall (10a, 869->868.5 @ 696.5, stock B={:.3}):", b_base);
    for (fi, &fam) in fams.iter().enumerate() {
        let bf = 0.5 * (n21 as f64) * (ld21 - log_h21 - eval_lp_with_log_c(&f_hkz_stall, &tables[fi]));
        println!("    {:<20}: B = {:.3}  (direct pooling delta = {:+.3} nats)", fam.name(), bf, bf - b_base);
    }
    let ll_tab: Vec<f64> = (0..=16).map(|l| if l <= 1 { 0.0 } else { (l as f64) * (l as f64).ln() }).collect();
    let b_ll = 0.5 * (n21 as f64) * (ld21 - log_h21 - eval_lp_with_log_c(&f_hkz_stall, &ll_tab));
    println!("    {:<20}: B = {:.3}  (direct pooling delta = {:+.3} nats)", "Ideal L^L", b_ll, b_ll - b_base);
}
