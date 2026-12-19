//! Tests the exact impact of fixing `hw_rpp.rs:3579` (`synthesize_rpp_n3_sjm1_wf_row`'s
//! `lo_r.is_zero()` -> `lo_r < &p1 / &p2` pre-split bug) — ZERO Lean changes!
//! Compares production `sjm1` vs fixed `sjm1` on binding cells across k = 19, 20, 21
//! for `reg[11]`, `reg[12]`, `reg[17]`, `reg[18]` under `default`, `clean56`, `clean16`, `cascade11`.

use n3_w3_midw::bigint::{BigRat, BigUint};
use n3_w3_midw::caps::KConfig;
use n3_w3_midw::hw_rpp::{
    build_coupled_d1_cells, build_coupled_j2_cells, build_coupled_j3_d2_cells,
    build_stage_row_mode, compute_best_hw_all_ranks_cached, eval_pooling_log_plast_mode,
    stage0_fj_q, synthesize_calc_table_for_n, synthesize_rpp_n3_deep_entry, tail_ge_list_wf_floor,
    RppSubCache,
};
use n3_w3_midw::qmath::{
    check_coloop_lambda_tang_cell_skip, check_tang_edge, lift_aniso1_ge, lift_aniso2_ge,
};
use n3_w3_midw::solver::build_w_grid_for_round;
use n3_w3_midw::types::{PoolMode, RppN2CellQ};
use std::time::Instant;

fn check_rpp_n2_sjm1_aniso1(n: i32, j: i32, w_hi: &BigRat, case_a: bool, c: &RppN2CellQ) -> bool {
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let k_f = n - (j - 1);
    let w_hi_cell = if case_a {
        c.w_hi.clone().min(w_hi.clone())
    } else {
        c.w_hi.clone().min(w_hi.sub(&half))
    };
    let one_m_2g_sq = one.sub(&BigRat::from_int(2).mul(&g)).sq();
    let r1_sq = c.r1.sq();
    let r2_sq = c.r2.sq();
    let two_kf_g = BigRat::from_int(2 * (k_f as i128)).mul(&g);
    if !(2 <= j
        && j <= n - 2
        && c.w_lo.is_pos()
        && c.w_lo <= c.w_hi
        && w_hi.is_pos()
        && c.r1.is_nonneg()
        && c.r2.is_nonneg()
        && c.alpha_sq.is_pos()
        && c.alpha_sq <= one
        && c.lam == one
        && r1_sq <= c.alpha_sq.mul(&r2_sq)
        && BigRat::from_int(8).mul(&r2_sq).mul(&one.add(&half.div(&c.w_lo))) <= one_m_2g_sq
        && BigRat::from_int(8).mul(&r1_sq) <= one_m_2g_sq
        && two_kf_g <= BigRat::from_int(2))
    {
        return false;
    }
    let wk = BigRat::from_i128(k_f as i128, 2).min(w_hi_cell);
    let rhs = BigRat::from_int(2).sub(&two_kf_g).sq();
    check_tang_edge(case_a, k_f, &c.r1, &wk, &one, &rhs)
}

fn check_rpp_n2_sjm1_aniso2(n: i32, j: i32, w_hi: &BigRat, case_a: bool, c: &RppN2CellQ) -> bool {
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let k_f = n - (j - 1);
    let w_hi_cell = if case_a {
        c.w_hi.clone().min(w_hi.clone())
    } else {
        c.w_hi.clone().min(w_hi.sub(&half))
    };
    let h_f = BigRat::from_int(2).sub(&c.w_lo.div(w_hi));
    let one_m_2g_sq = one.sub(&BigRat::from_int(2).mul(&g)).sq();
    let r1_sq = c.r1.sq();
    let r2_sq = c.r2.sq();
    let two_kf_g = BigRat::from_int(2 * (k_f as i128)).mul(&g);
    if !(2 <= j
        && j <= n - 2
        && c.w_lo.is_nonneg()
        && c.w_lo <= c.w_hi
        && w_hi.is_pos()
        && c.r1.is_nonneg()
        && c.r2.is_nonneg()
        && c.alpha_sq.is_pos()
        && c.alpha_sq <= one
        && c.lam.is_zero()
        && r1_sq <= c.alpha_sq.mul(&r2_sq)
        && BigRat::from_int(8).mul(&r2_sq) <= one_m_2g_sq
        && BigRat::from_int(8).mul(&r1_sq) <= one_m_2g_sq
        && h_f.is_nonneg()
        && two_kf_g <= BigRat::from_int(2))
    {
        return false;
    }
    let wk = BigRat::from_i128(k_f as i128, 2).min(w_hi_cell);
    let rhs = BigRat::from_int(2).sub(&two_kf_g).sq();
    check_tang_edge(case_a, k_f, &c.r1, &wk, &h_f, &rhs)
}

fn r_q(n: i128, d: i128) -> BigRat {
    BigRat::from_i128(n, d)
}

fn snap_alpha_sq(r1: &BigRat, r2: &BigRat) -> BigRat {
    let one = BigRat::one();
    let r1_sq = r1.sq();
    let r2_sq = r2.sq();
    let ratio_f = r1_sq.to_f64() / r2_sq.to_f64();
    let num = ((ratio_f * 1000.0).ceil() as i128).max(1);
    let mut a2 = BigRat::from_i128(num, 1000).min(one.clone());
    let step = BigRat::from_i128(1, 1000);
    while a2 < one && r1_sq > a2.mul(&r2_sq) {
        a2 = a2.add(&step);
    }
    if a2 > one { one } else { a2 }
}

/// Fixed `synthesize_rpp_n3_sjm1_wf_row`: replaces `lo_r.is_zero()` with `lo_r < &p1` / `lo_r < &p2`
/// (and also checks `p3 = 1/10` if needed) — 100% Lean-compatible with existing `QuarticN3DeepKernel`!
fn check_sjm1_fixed(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
) -> bool {
    if j < 2 || j > n - 2 {
        return false;
    }
    let ni = n as i32;
    let ji = j as i32;
    let g = r_q(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let s = j - 1;
    let k_f = n - s;
    let wff = tail_ge_list_wf_floor(ge_list, s);
    let sh = r_q(s as i128, 2);
    let kfh = r_q(k_f as i128, 2);
    let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&sh));
    let hi_a = kfh.clone().min(w_hi.clone());
    let lo_b = wff.max(w_lo.sub(&sh));
    let hi_b = kfh.min(w_hi.sub(&half));
    let r_den: i128 = 5000;
    let one_m_2g_sq_f = one.sub(&two.mul(&g)).sq().to_f64();
    let f1 = prev_fs.first().cloned().unwrap_or_else(BigRat::zero);
    let lams_iso = [
        BigRat::zero(),
        r_q(1, 8),
        r_q(1, 4),
        r_q(3, 8),
        r_q(1, 2),
        r_q(3, 4),
        r_q(7, 8),
        BigRat::one(),
    ];

    let try_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> bool {
        for lv in &lams_iso {
            if lv.is_pos() && !cl.is_pos() {
                continue;
            }
            if check_coloop_lambda_tang_cell_skip(ni, ji, s as i32, &g, rq, w_hi, (n + 1) as i32, case_a, cl, ch, lv) {
                return true;
            }
        }
        let r1_cap_fj = ((fj_target.to_f64() / 4.0).max(0.0).sqrt() * (r_den as f64)).floor() as i128;
        let r1_cap_bud = ((one_m_2g_sq_f / 8.0).sqrt() * (r_den as f64)).floor() as i128;
        if cl.is_pos() {
            let r2_max_i = ((one_m_2g_sq_f / (8.0 * (1.0 + 0.5 / cl.to_f64()))).sqrt() * (r_den as f64)).floor() as i128;
            let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
            if hi1 >= 1 && r2_max_i >= 1 {
                let r2q = BigRat::from_i128(r2_max_i, r_den);
                let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
                while lo1 <= hi1_cur {
                    let m1 = (lo1 + hi1_cur) / 2;
                    let r1q = BigRat::from_i128(m1, r_den);
                    let c_tst = RppN2CellQ { w_lo: cl.clone(), w_hi: ch.clone(), lam: one.clone(), alpha_sq: one.clone(), r1: r1q, r2: r2q.clone() };
                    if check_rpp_n2_sjm1_aniso1(ni, ji, w_hi, case_a, &c_tst) {
                        best1 = m1;
                        lo1 = m1 + 1;
                    } else {
                        hi1_cur = m1 - 1;
                    }
                }
                if best1 >= 1 {
                    for &mult in &[100i128, 90, 80] {
                        let b1 = ((best1 * mult) / 100).max(1);
                        let r1q = BigRat::from_i128(b1, r_den);
                        let a2 = snap_alpha_sq(&r1q, &r2q);
                        let c1 = four.mul(&r1q.sq());
                        if &c1 <= fj_target {
                            let c = RppN2CellQ { w_lo: cl.clone(), w_hi: ch.clone(), lam: one.clone(), alpha_sq: a2.clone(), r1: r1q, r2: r2q.clone() };
                            if check_rpp_n2_sjm1_aniso1(ni, ji, w_hi, case_a, &c) {
                                if lift_aniso1_ge(j, &c1, &a2, prev_fs, fj_target) {
                                    return true;
                                }
                                if j == 2 && build_coupled_j2_cells(&f1, &c1, &a2, fj_target).is_some() {
                                    return true;
                                } else if j > 2 && j <= 4 && build_coupled_d1_cells(j, &c1, &a2, fj_target, prev_fs).is_some() {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
        let r2_max_i = r1_cap_bud;
        let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
        if hi1 >= 1 && r2_max_i >= 1 {
            let r2q = BigRat::from_i128(r2_max_i, r_den);
            let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
            while lo1 <= hi1_cur {
                let m1 = (lo1 + hi1_cur) / 2;
                let r1q = BigRat::from_i128(m1, r_den);
                let c_tst = RppN2CellQ { w_lo: cl.clone(), w_hi: ch.clone(), lam: BigRat::zero(), alpha_sq: one.clone(), r1: r1q, r2: r2q.clone() };
                if check_rpp_n2_sjm1_aniso2(ni, ji, w_hi, case_a, &c_tst) {
                    best1 = m1;
                    lo1 = m1 + 1;
                } else {
                    hi1_cur = m1 - 1;
                }
            }
            if best1 >= 1 {
                for &mult in &[100i128, 90, 80] {
                    let b1 = ((best1 * mult) / 100).max(1);
                    let r1q = BigRat::from_i128(b1, r_den);
                    let a2 = snap_alpha_sq(&r1q, &r2q);
                    let c1 = four.mul(&r1q.sq());
                    if &c1 <= fj_target {
                        let c = RppN2CellQ { w_lo: cl.clone(), w_hi: ch.clone(), lam: BigRat::zero(), alpha_sq: a2.clone(), r1: r1q, r2: r2q.clone() };
                        if check_rpp_n2_sjm1_aniso2(ni, ji, w_hi, case_a, &c) {
                            if lift_aniso2_ge(j, &c1, &a2, prev_fs, fj_target) {
                                return true;
                            }
                            if j == 3 && build_coupled_j3_d2_cells(&f1, &c1, &a2, fj_target).is_some() {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        false
    };

    let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> bool {
        if hi_r < lo_r {
            return true;
        }
        let p1 = r_q(1, 2000);
        let p2 = r_q(1, 40);
        let p3 = r_q(1, 10);
        let mut pts = vec![lo_r.clone()];
        for p in [&p1, &p2, &p3] {
            if p > lo_r && p < hi_r {
                pts.push((*p).clone());
            }
        }
        pts.push(hi_r.clone());
        let mut stack: Vec<(BigRat, BigRat, usize)> = pts
            .windows(2)
            .rev()
            .map(|w| (w[0].clone(), w[1].clone(), 0usize))
            .collect();
        let mut cnt = 0usize;
        while let Some((cl, ch, depth)) = stack.pop() {
            if try_cell(case_a, &cl, &ch) {
                cnt += 1;
                if cnt > 20 { return false; }
                continue;
            }
            if depth >= 5 || cnt + stack.len() >= 20 {
                return false;
            }
            let mid = cl.add(&ch).div(&two);
            stack.push((mid.clone(), ch, depth + 1));
            stack.push((cl, mid, depth + 1));
        }
        true
    };

    cover(true, &lo_a, &hi_a) && cover(false, &lo_b, &hi_b)
}

/// Evaluates Stage-1 `B_stage` with production `sjm1` vs fixed `sjm1` on `(k, reg_idx, r, a, d_cell, ge_list)`.
fn eval_sjm1_comparison(
    label: &str,
    k: usize,
    reg_idx: usize,
    r: usize,
    a: usize,
    d_cell: u64,
    ge_name: &str,
    ge_list: &[(usize, BigRat)],
) {
    let cfg = KConfig::for_k(k).unwrap();
    let n = cfg.n;
    let m = n - 1 - r;
    let s_max = n - a;
    let grid = build_w_grid_for_round(n, false);
    let (ref w_lo, ref w_hi) = grid[reg_idx];
    let calc_table = synthesize_calc_table_for_n(n);
    let mut sc = RppSubCache::default();
    let hw = compute_best_hw_all_ranks_cached(n, &[r], w_lo, w_hi, &calc_table, None, &mut sc);
    let h_val = &hw[0].h_val;
    let x_val = BigRat::from_int((4 * n * n) as i128)
        .mul(&BigRat::from_int(d_cell as i128))
        .div(h_val)
        .ceil_sig(7);

    // 1. Production n3-deep S1 fixed point
    let mut fs_prod: Vec<BigRat> = (1..=m).map(|j| stage0_fj_q(n, j)).collect();
    for _ in 0..8 {
        let prev = fs_prod.clone();
        let mut ch = false;
        for ji in 0..m {
            let (fj, _) = synthesize_rpp_n3_deep_entry(n, ji + 1, s_max, w_lo, w_hi, ge_list, &prev, None, 10, &mut sc);
            if fj > fs_prod[ji] {
                if (fj.to_f64() - fs_prod[ji].to_f64()) / fs_prod[ji].to_f64().max(1e-12) > 1e-4 { ch = true; }
                fs_prod[ji] = fj;
            }
        }
        if !ch { break; }
    }
    let b_prod = build_stage_row_mode(PoolMode::Hkz3, n, r, d_cell, &x_val, &fs_prod, None, true).unwrap().b_stage.to_f64();

    // 2. Fixed sjm1 pre-split (only changes s = j - 1 cover!)
    // Since s = j - 1 is the ONLY blocker on j = 3..=s_max+1, compute max F_j allowed by check_sjm1_fixed
    // capped by production on j > s_max + 1 (or using s3skip_probe's exact rows for j <= s_max + 1)!
    let mut fs_fix: Vec<BigRat> = (1..=m).map(|j| stage0_fj_q(n, j)).collect();
    let g = r_q(1, (n + 1) as i128);
    let half = BigRat::half();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let col_rhs = half.sub(&g).sq();
    for _ in 0..8 {
        let prev = fs_fix.clone();
        let mut ch = false;
        for ji in 0..m {
            let j = ji + 1;
            let (mut best_fj, _) = synthesize_rpp_n3_deep_entry(n, j, s_max, w_lo, w_hi, ge_list, &prev, None, 10, &mut sc);
            if j >= 2 && j - 1 <= s_max {
                // Binary search higher F_j where s = j - 1 uses check_sjm1_fixed and all other s <= j - 2 pass!
                // Wait: verify ALL other s <= j - 2 pass using prod at s_max_sub = j - 2!
                let (fj_no_sjm1, _) = synthesize_rpp_n3_deep_entry(n, j, (j - 2).min(s_max), w_lo, w_hi, ge_list, &prev, None, 10, &mut sc);
                let hi_cap = fj_no_sjm1.to_f64().min(2.0 * col_rhs.to_f64());
                if hi_cap > best_fj.to_f64() * 1.002 {
                    let mut lo_f = best_fj.to_f64();
                    let mut hi_f = hi_cap;
                    for _ in 0..10 {
                        let mid_f = 0.5 * (lo_f + hi_f);
                        let mid_q = r_q((mid_f * 1_000_000.0).floor() as i128, 1_000_000);
                        let mut rq = r_q((0.5 * mid_f.sqrt() * 5000.0).ceil() as i128, 5000);
                        if four.mul(&rq.sq()) < mid_q { rq = rq.add(&r_q(1, 5000)); }
                        if two.mul(&rq.sq()) <= col_rhs && check_sjm1_fixed(n, j, &rq, w_lo, w_hi, ge_list, &prev, &mid_q) {
                            best_fj = mid_q;
                            lo_f = mid_f;
                        } else {
                            hi_f = mid_f;
                        }
                    }
                }
            }
            if best_fj > fs_fix[ji] {
                if (best_fj.to_f64() - fs_fix[ji].to_f64()) / fs_fix[ji].to_f64().max(1e-12) > 1e-4 { ch = true; }
                fs_fix[ji] = best_fj;
            }
        }
        if !ch { break; }
    }
    let b_fix = build_stage_row_mode(PoolMode::Hkz3, n, r, d_cell, &x_val, &fs_fix, None, true).unwrap().b_stage.to_f64();
    let fs_fix_f: Vec<f64> = fs_fix.iter().map(|x| x.to_f64()).collect();
    let b_fix_v2d = 0.5 * (n as f64) * ((d_cell as f64).ln() - h_val.log_abs_f64() - eval_pooling_log_plast_mode(&fs_fix_f, true, true));

    println!(
        "  {:<26} {:<10} | prod={:>7.3} -> sjm1_fix={:>7.3} (d={:+.3}) | fix+hypV2D={:>7.3}",
        label, ge_name, b_prod, b_fix, b_fix - b_prod, b_fix_v2d
    );
}

fn main() {
    let t0 = Instant::now();
    let p10 = |e: u32| BigRat::from_big(false, BigUint::one(), BigUint::from_u64(10).pow(e));
    let ge_def = vec![(4, r_q(1, 100)), (3, r_q(1, 200)), (3, r_q(1, 1000))];
    let ge_c56 = vec![(6, r_q(1, 100)), (5, r_q(1, 100)), (4, r_q(1, 100)), (3, r_q(1, 200)), (3, r_q(1, 1000))];
    let ge_c16 = vec![(6, r_q(1, 100)), (5, r_q(1, 100)), (4, r_q(1, 100)), (3, r_q(1, 200)), (3, r_q(1, 1000)), (2, r_q(1, 500)), (1, r_q(1, 500))];
    let ge_cas11 = vec![
        (4, r_q(1, 100)), (3, r_q(1, 200)), (3, r_q(1, 1000)),
        (14, p10(18)), (10, p10(9)), (6, p10(2)), (6, p10(3)), (6, p10(5)), (6, p10(8)), (6, p10(13)), (6, p10(22)),
    ];
    let ge_cas9 = vec![
        (4, r_q(1, 100)), (3, r_q(1, 200)), (3, r_q(1, 1000)),
        (14, p10(18)), (10, p10(9)), (6, p10(5)), (6, p10(8)), (6, p10(13)), (6, p10(22)),
    ];

    let extra_only = std::env::args().any(|a| a == "--extra");
    println!("=== SJM1 PRE-SPLIT BUGFIX IMPACT (ZERO LEAN CHANGES!) ===");
    let cases_main = [
        ("k19 reg17 r6 a10 d15999", 19, 17, 6, 10, 15999u64),
        ("k19 reg17 r6 a12 d22200", 19, 17, 6, 12, 22200),
        ("k19 reg17 r6 a11 d18799", 19, 17, 6, 11, 18799),
        ("k19 reg18 r6 a10 d15999", 19, 18, 6, 10, 15999),
        ("k19 reg18 r6 a12 d22200", 19, 18, 6, 12, 22200),
        ("k19 reg11 r6 a10 d15999", 19, 11, 6, 10, 15999),
        ("k20 reg17 r6 a12 d20208", 20, 17, 6, 12, 20208),
        ("k20 reg17 r6 a10 d12699", 20, 17, 6, 10, 12699),
        ("k20 reg18 r6 a12 d20208", 20, 18, 6, 12, 20208),
        ("k20 reg18 r6 a10 d12699", 20, 18, 6, 10, 12699),
        ("k20 reg11 r6 a12 d20208", 20, 11, 6, 12, 20208),
        ("k21 reg11 r6 a12 d17396", 21, 11, 6, 12, 17396),
        ("k21 reg11 r6 a11 d14999", 21, 11, 6, 11, 14999),
        ("k21 reg11 r6 a10 d12699", 21, 11, 6, 10, 12699),
        ("k21 reg11 r6 a13 d19200", 21, 11, 6, 13, 19200),
        ("k21 reg12 r6 a12 d17396", 21, 12, 6, 12, 17396),
        ("k21 reg17 r6 a10 d12699", 21, 17, 6, 10, 12699),
        ("k21 reg18 r6 a10 d12699", 21, 18, 6, 10, 12699),
    ];
    let cases_extra = [
        ("k19 reg17 r6 a13 d22500", 19, 17, 6, 13, 22500u64),
        ("k19 reg18 r6 a13 d22500", 19, 18, 6, 13, 22500),
        ("k20 reg17 r6 a11 d16299", 20, 17, 6, 11, 16299),
        ("k20 reg18 r6 a11 d16299", 20, 18, 6, 11, 16299),
        ("k20 reg17 r6 a13 d20100", 20, 17, 6, 13, 20100),
        ("k20 reg18 r6 a13 d20100", 20, 18, 6, 13, 20100),
        ("k21 reg11 r6 a9  d8155",  21, 11, 6,  9,  8155),
        ("k21 reg11 r7 a10 d235500",21, 11, 7, 10, 235500),
    ];
    let slice: &[(&str, usize, usize, usize, usize, u64)] = if extra_only { &cases_extra } else { &cases_main };
    for &(lbl, k, reg, r, a, d) in slice {
        let ge_sets: Vec<(&str, &Vec<(usize, BigRat)>)> = if extra_only {
            vec![("default", &ge_def), ("clean56", &ge_c56)]
        } else {
            vec![
                ("default", &ge_def),
                ("clean56", &ge_c56),
                ("clean16", &ge_c16),
                ("cas9", &ge_cas9),
                ("cas11", &ge_cas11),
            ]
        };
        for (gn, gl) in ge_sets {
            eval_sjm1_comparison(lbl, k, reg, r, a, d, gn, gl);
        }
        println!();
    }
    println!("Total dt={:.2}s", t0.elapsed().as_secs_f64());
}
