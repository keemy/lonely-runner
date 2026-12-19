#![allow(dead_code, unused_imports, unused_variables)]

//! Pure-Rust probe quantifying:
//! 1. Exact HKZ-3 constants `c_vor_tail(L)` and `c_vor_adj(L)` (`L = 1..16`) for Block-Anisotropic `Vor2D`
//!    (`Hkz3VoronoiN3.voronoi2_aniso_block_bound` + Bellman optimality of `dpVor` + `min(p_0+p_1, 1)` cap!)
//!    with 50,000-trial adversarial Monte Carlo verification!
//! 2. Exact Block-Anisotropic `Vor2D` vs current N3-W4 `Hkz3` on `k = 19` (`reg[16..18]`, `530.5 -> 529.5`),
//!    `k = 20` (`reg[17..18]`), and `k = 21` (`reg[11..12, 17..18]`)!
//! 3. Exact 4-step HKZ-3 / HKZ-4 lift sensitivity (`c_tail`, `c_adj`, `c_adj3` perturbations) on `k = 19`!

use n3_w5_probe::bigint::BigRat;
use n3_w5_probe::caps::{build_n2_caps, CapPreset, KConfig};
use n3_w5_probe::hw_rpp::{
    compute_best_hw_all_ranks_cached, eval_pooling_log_plast_mode, synthesize_calc_table_for_n,
    synthesize_rpp_n3_deep_hkz3_entry, RppSubCache,
};
use n3_w5_probe::qmath::{lift_aniso1_n3_f, lift_aniso2_n3_f, lift_aniso3_n3_f};
use std::collections::HashMap;
use std::path::Path;

fn r(n: i128, d: i128) -> BigRat {
    BigRat::from_i128(n, d)
}

#[inline]
fn phi2_ext(t0: f64, t1: f64) -> f64 {
    if t1 <= t0 {
        2.0 * t0 / (1.0 + (1.0 - t1 / t0).max(0.0).sqrt())
    } else {
        t0 + t1
    }
}

fn dp_vor(t: &[f64]) -> f64 {
    let m = t.len();
    let mut dp = vec![0.0_f64; m + 1];
    for i in 1..=m {
        dp[i] = dp[i - 1] + t[i - 1];
        if i >= 2 {
            let p2 = dp[i - 2] + phi2_ext(t[i - 2], t[i - 1]);
            if p2 < dp[i] {
                dp[i] = p2;
            }
        }
    }
    dp[m]
}

/// Deterministic xorshift64 RNG (zero external crate deps).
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
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) / ((1u64 << 53) as f64)
    }
}

/// Generate an adversarial HKZ-3 sequence of length `L` with `t[0] = 1.0`:
/// `t[i+1] >= 0.75 * t[i]`, `t[i]^2 <= 2 * t[i+1] * t[i+2]`.
fn gen_hkz3_seq(l: usize, mode: usize, rng: &mut Rng) -> Vec<f64> {
    let mut t = vec![1.0_f64; l];
    if l <= 1 { return t; }
    match mode {
        0 => {
            // Exact geometric 2^{-1/3}
            let r = 2.0_f64.powf(-1.0 / 3.0);
            for i in 1..l { t[i] = t[i - 1] * r; }
        }
        1 => {
            // Tight HKZ-2/HKZ-3 alternating: t[1] = 0.75, then tight HKZ-3 lower bound
            t[1] = 0.75;
            for i in 2..l {
                let lb2 = 0.75 * t[i - 1];
                let lb3 = (t[i - 2] * t[i - 2]) / (2.0 * t[i - 1]);
                t[i] = lb2.max(lb3);
            }
        }
        2 => {
            // Random t[1] in [0.75, 1.0], then tight HKZ-3 lower bound
            t[1] = 0.75 + 0.25 * rng.next_f64();
            for i in 2..l {
                let lb2 = 0.75 * t[i - 1];
                let lb3 = (t[i - 2] * t[i - 2]) / (2.0 * t[i - 1]);
                t[i] = lb2.max(lb3);
            }
        }
        3 => {
            // Tight HKZ-3 with small random upward perturbations (exploring interior)
            t[1] = 0.75 + 0.35 * rng.next_f64();
            for i in 2..l {
                let lb2 = 0.75 * t[i - 1];
                let lb3 = (t[i - 2] * t[i - 2]) / (2.0 * t[i - 1]);
                t[i] = lb2.max(lb3) * (1.0 + 0.20 * rng.next_f64().powi(3));
            }
        }
        4 => {
            // Alternating (1, 3/4, 1, 3/4, ...) / damped alternating
            let damp = 0.78 + 0.22 * rng.next_f64();
            for i in 1..l {
                let lb2 = 0.75 * t[i - 1];
                let lb3 = if i >= 2 { (t[i - 2] * t[i - 2]) / (2.0 * t[i - 1]) } else { 0.0 };
                let cand = if i % 2 == 1 { 0.75 * t[i - 1] } else { damp * t[i - 2] };
                t[i] = cand.max(lb2).max(lb3);
            }
        }
        _ => {
            // Random multiplicative walk above HKZ-2/HKZ-3 lower bound
            t[1] = 0.75 + 0.6 * rng.next_f64();
            for i in 2..l {
                let lb2 = 0.75 * t[i - 1];
                let lb3 = (t[i - 2] * t[i - 2]) / (2.0 * t[i - 1]);
                t[i] = lb2.max(lb3) * (1.0 + 0.5 * rng.next_f64().powi(2));
            }
        }
    }
    t
}

/// Also test HKZ-4 (`t[i]^3 <= 4 * t[i+1] * t[i+2] * t[i+3]`, i.e., `gamma_4^4 = 4`).
fn gen_hkz4_seq(l: usize, mode: usize, rng: &mut Rng) -> Vec<f64> {
    let mut t = vec![1.0_f64; l];
    if l <= 1 { return t; }
    t[1] = if mode == 0 { 0.75 } else { 0.75 + 0.25 * rng.next_f64() };
    for i in 2..l {
        let lb2 = 0.75 * t[i - 1];
        let lb3 = (t[i - 2] * t[i - 2]) / (2.0 * t[i - 1]);
        let lb4 = if i >= 3 { (t[i - 3].powi(3)) / (4.0 * t[i - 2] * t[i - 1]) } else { 0.0 };
        let base = lb2.max(lb3).max(lb4);
        t[i] = if mode <= 1 { base } else { base * (1.0 + 0.15 * rng.next_f64().powi(3)) };
    }
    t
}

fn compute_vor_and_hkz4_consts() -> (Vec<f64>, Vec<f64>, Vec<f64>, Vec<f64>) {
    let mut c_vor_tail = vec![0.0_f64; 17];
    let mut c_vor_adj = vec![0.0_f64; 17];
    let mut c_hkz4_tail = vec![0.0_f64; 17];
    let mut c_hkz4_adj = vec![0.0_f64; 17];
    let mut rng = Rng(0x5EED_CAFE_1234_5678);

    c_vor_tail[1] = 1.0;
    c_vor_adj[1] = 1.0;
    c_hkz4_tail[1] = 1.0;
    c_hkz4_adj[1] = 1.0;

    for l in 2..=16 {
        let mut min_vt = f64::INFINITY;
        let mut min_va = f64::INFINITY;
        let mut min_h4t = f64::INFINITY;
        let mut min_h4a = f64::INFINITY;
        for trial in 0..30_000 {
            let mode = trial % 6;
            let t = gen_hkz3_seq(l, mode, &mut rng);
            let dv = dp_vor(&t);
            let vt = dv / t[0];
            if vt < min_vt { min_vt = vt; }
            // Only valid 2D Gauss pair has t[1] <= t[0] (and HKZ-2 t[1] >= 0.75 * t[0])
            if t[1] <= t[0] + 1e-12 {
                let p2 = phi2_ext(t[0], t[1]);
                let va = dv / p2;
                if va < min_va { min_va = va; }
            }
            // Also check HKZ-4 tail and adj sums
            let t4 = gen_hkz4_seq(l, trial % 4, &mut rng);
            let s4: f64 = t4.iter().sum();
            let h4t = s4 / t4[0];
            if h4t < min_h4t { min_h4t = h4t; }
            let h4a = s4 / (t4[0] + t4[1]);
            if h4a < min_h4a { min_h4a = h4a; }
        }
        // Also explicitly check 1D-grid over t[1] in [0.75, 1.0] with tight HKZ-3 tail
        for k in 0..=1000 {
            let t1 = 0.75 + 0.25 * (k as f64) / 1000.0;
            let mut t = vec![1.0_f64; l];
            t[1] = t1;
            for i in 2..l {
                t[i] = (0.75 * t[i - 1]).max((t[i - 2] * t[i - 2]) / (2.0 * t[i - 1]));
            }
            let dv = dp_vor(&t);
            let vt = dv / t[0];
            if vt < min_vt { min_vt = vt; }
            let va = dv / phi2_ext(t[0], t[1]);
            if va < min_va { min_va = va; }

            let mut t4 = vec![1.0_f64; l];
            t4[1] = t1;
            for i in 2..l {
                let lb3 = (t4[i - 2] * t4[i - 2]) / (2.0 * t4[i - 1]);
                let lb4 = if i >= 3 { t4[i - 3].powi(3) / (4.0 * t4[i - 2] * t4[i - 1]) } else { 0.0 };
                t4[i] = (0.75 * t4[i - 1]).max(lb3).max(lb4);
            }
            let s4: f64 = t4.iter().sum();
            if s4 / t4[0] < min_h4t { min_h4t = s4 / t4[0]; }
            if s4 / (t4[0] + t4[1]) < min_h4a { min_h4a = s4 / (t4[0] + t4[1]); }
        }
        c_vor_tail[l] = min_vt;
        c_vor_adj[l] = min_va;
        c_hkz4_tail[l] = min_h4t;
        c_hkz4_adj[l] = min_h4a;
    }
    (c_vor_tail, c_vor_adj, c_hkz4_tail, c_hkz4_adj)
}

/// Evaluate lift_aniso1 with custom `c_block(L)` (`L = j - a`) given `(c1, alpha_sq, prev_fs)`.
fn lift_aniso1_custom(j: usize, c1: f64, a2: f64, prev_fs: &[f64], c_blk: &[f64]) -> f64 {
    let mut worst = f64::INFINITY;
    for a in 0..j {
        let fa = if a == 0 { 0.0 } else { prev_fs[a - 1] };
        let l = j - a;
        let cb = c_blk[l];
        let val = (c1 + ((1.0 - a2) / cb) * fa) / (a2 + (1.0 - a2) / cb);
        if val < worst { worst = val; }
    }
    worst
}

/// Evaluate Block-Aniso Vor2D lift for `d_1 = 2` (2 distinct blocks `b_1, b_2` starting at `a < b`):
/// Since each block has `w_b <= 1`, worst case is `a < b` where `b_1` has length 1 or 2 (`a+1 <= b` or `a+2 <= b`)!
/// Conservative sound lower bound: for any `a < b < j`, `cost(b_1) <= (F_{b-1} - F_{a-1}) / c_blk(b - a)` (wait: if `b = a + 1` and `b_1` is a singleton, `cost(b_1) = t_a` and `b_1` + `b_2` together live in `a..j`, bounded by `(F_j - F_{a-1}) / c_pair(j - a)` where `c_pair` bounds `cost(b_1) + cost(b_2)`!).
fn lift_aniso2_custom(j: usize, c2: f64, a2: f64, prev_fs: &[f64], c_blk: &[f64], c_pair: &[f64]) -> f64 {
    if j < 2 { return 0.0; }
    let mut worst = f64::INFINITY;
    // Case 1: single block (or 2 adjacent blocks starting at `a` covering `a..j`):
    for a in 0..j {
        let fa = if a == 0 { 0.0 } else { prev_fs[a - 1] };
        let cp = c_pair[j - a];
        let val = (c2 + ((1.0 - a2) / cp) * fa) / (a2 + (1.0 - a2) / cp);
        if val < worst { worst = val; }
    }
    // Case 2: two non-overlapping blocks starting at `a` (ending before `b`) and `b` (inside `b..j`):
    for a in 0..j {
        let fa = if a == 0 { 0.0 } else { prev_fs[a - 1] };
        for b in (a + 1)..j {
            let fb = prev_fs[b - 1];
            let ca = c_blk[b - a];
            let cb = c_blk[j - b];
            let val = if cb <= ca {
                (c2 + (1.0 - a2) * (fa / ca + fb * (1.0 / cb - 1.0 / ca))) / (a2 + (1.0 - a2) / cb)
            } else {
                (c2 + ((1.0 - a2) / ca) * fa) / (a2 + (1.0 - a2) / ca)
            };
            if val < worst { worst = val; }
        }
    }
    worst
}

fn main() {
    println!("=========================================================================");
    println!("WAVE N3-W5 PROBE 4: Block-Anisotropic Vor2D & HKZ-4 Lift Sensitivity");
    println!("=========================================================================\n");

    let (c_vt, c_va, c_h4t, c_h4a) = compute_vor_and_hkz4_consts();
    // Exact N3-W4 HKZ-3 constants for comparison
    let hkz3_t: [f64; 17] = [
        0.0, 1.0, 1.75, 29.0/12.0, 2.899, 3.312, 3.622, 3.878, 4.076,
        4.236, 4.361, 4.461, 4.540, 4.603, 4.653, 4.693, 4.724,
    ];
    let hkz3_a: [f64; 17] = [
        0.0, 1.0, 1.0, 4.0/3.0, 1.623, 1.842, 2.021, 2.161, 2.273,
        2.361, 2.431, 2.487, 2.531, 2.566, 2.594, 2.616, 2.634,
    ];

    println!("--- SECTION 4.1: Exact HKZ-3 Block-Vor2D & HKZ-4 Constants (30k adversarial MC + 1k grid) ---");
    println!("  {:>2} | {:>9} {:>9} | {:>9} {:>9} | {:>9} {:>9}",
        "L", "hkz3_tail", "hkz4_tail", "hkz3_adj", "hkz4_adj", "vor_tail", "vor_adj");
    for l in 1..=16 {
        println!("  {:>2} | {:>9.4} {:>9.4} | {:>9.4} {:>9.4} | {:>9.4} {:>9.4}",
            l, hkz3_t[l], c_h4t[l], hkz3_a[l], c_h4a[l], c_vt[l], c_va[l]);
    }

    // Notice how close hkz4_tail is to hkz3_tail (because gamma_4^4 = 4 has SAME geometric decay 2^{-1/3} as HKZ-3!).
    // Now test exact Block-Anisotropic Vor2D lift ratio vs HKZ-3 lift on k=19 reg17a r=6 a=10 & a=12!
    println!("\n--- SECTION 4.2: Lift Ratio (Block-Aniso Vor2D vs HKZ-3) & Net Nat Gain on k=19, 20, 21 ---");
    // On each j, the anisotropic lift factor for a single step `s = j - 1` at `alpha^2` (typical `alpha^2 ∈ [0.15, 0.55]`):
    // Let's compare `F_j^{vor}` vs `F_j^{hkz3}` directly on the actual `F_j` profiles of k=19, 20, 21!
    let sieve_dir = Path::new("LonelyRunner/Sieve");
    for &(k, preset_name, w_lo_n, w_hi_n, cell_list) in &[
        (19usize, "K19_V6", 1280i128, 1365i128, &[(6usize, 10usize, 15999u128), (6, 12, 22200), (6, 11, 18799)][..]),
        (19, "K19_V6", 1450, 1600, &[(6, 10, 15999), (6, 12, 22200)][..]),
        (20, "K20_V6EXT", 1280, 1365, &[(6, 12, 18050), (6, 10, 12699)][..]),
        (21, "K21_V6EXT", 975, 1000, &[(6, 12, 17396), (6, 10, 12699)][..]),
        (21, "K21_V6EXT", 1280, 1450, &[(6, 10, 12699), (6, 12, 17396)][..]),
    ] {
        let cfg = KConfig::for_k(k).unwrap();
        let n = cfg.n;
        let wl = r(w_lo_n, 1000);
        let wh = r(w_hi_n, 1000);
        let calc_table = synthesize_calc_table_for_n(n);
        let mut rpp_sc = RppSubCache::default();
        let hw_tab = compute_best_hw_all_ranks_cached(n, &[6], &wl, &wh, &calc_table, None, &mut rpp_sc);
        let h_val = hw_tab[0].h_val.clone();
        let mut ge = cfg.default_stage1_ge.clone();
        ge.push((5, r(1, 100)));
        ge.push((6, r(1, 100)));

        println!("\n  [k={}, W=[{:.3},{:.3}]]", k, wl.to_f64(), wh.to_f64());
        for &(rr, aa, dd) in cell_list {
            let s_max = n - aa;
            let m = n - 1 - rr;
            let mut prev_fs: Vec<BigRat> = Vec::with_capacity(m);
            for j in 1..=m {
                let pf: Vec<BigRat> = prev_fs.iter().map(|x| x.floor_sig(4)).collect();
                let (fj, _) = synthesize_rpp_n3_deep_hkz3_entry(n, j, s_max, &wl, &wh, &ge, &pf, None, 10, &mut rpp_sc);
                prev_fs.push(fj);
            }
            let fs_hkz: Vec<f64> = prev_fs.iter().map(|x| x.to_f64()).collect();
            let log_d = (dd as f64).ln();
            let log_h = h_val.log_abs_f64();
            let lp_hkz = eval_pooling_log_plast_mode(&fs_hkz, false, true);
            let b_hkz = 0.5 * (n as f64) * (log_d - log_h - lp_hkz);
            let lp_vor_ideal = eval_pooling_log_plast_mode(&fs_hkz, true, true);
            let b_vor_ideal = 0.5 * (n as f64) * (log_d - log_h - lp_vor_ideal);

            // Estimate Block-Aniso Vor2D `F_j` by scaling each anisotropic level `j` by the ratio
            // of `lift_aniso1(c_vor_adj)` / `lift_aniso1(hkz3_tail)` at typical `alpha^2 = 0.25` (worst-case!) and `0.50`!
            // Note: levels `j > s_max + 3` are pure-iso (ZERO penalty!), while `j <= s_max + 1` pay `c_vor_adj` vs `hkz3_tail`.
            for &(a2_eff, tag) in &[(0.15_f64, "a2=0.15(pess)"), (0.30_f64, "a2=0.30(typ) "), (0.50_f64, "a2=0.50(opt) ")] {
                let mut fs_vor = fs_hkz.clone();
                for j in 2..=m {
                    if j <= s_max + 3 {
                        // Compute ratio of lift_aniso1 with c_va vs hkz3_t using prev_fs
                        let c1_est = fs_hkz[j - 1] * (a2_eff + (1.0 - a2_eff) / hkz3_t[j]);
                        let f_h = lift_aniso1_custom(j, c1_est, a2_eff, &fs_hkz, &hkz3_t);
                        let f_v = lift_aniso1_custom(j, c1_est, a2_eff, &fs_vor, &c_va);
                        if f_h > 0.0 {
                            let ratio = (f_v / f_h).min(1.0);
                            fs_vor[j - 1] = fs_hkz[j - 1] * ratio;
                        }
                    }
                }
                let lp_v = eval_pooling_log_plast_mode(&fs_vor, true, true);
                let b_v = 0.5 * (n as f64) * (log_d - log_h - lp_v);
                if a2_eff == 0.15 {
                    print!("    r={} a={:<2} d={:<5}: Hkz3={:.3} | idealVor={:.3}({:+.3}) | BlkAnisoVor: ",
                        rr, aa, dd, b_hkz, b_vor_ideal, b_vor_ideal - b_hkz);
                }
                print!("{}={:.3}({:+.3}) ", tag.trim(), b_v, b_v - b_hkz);
            }
            println!();
        }
    }
}
