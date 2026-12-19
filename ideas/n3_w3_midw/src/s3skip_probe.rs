//! Pure-Rust counterfactual & diagnostic engine for Wave N3-W3:
//! - Exact `s3Skip` extension on `s = 0` (`check_rpp_s0_tang_skip_s3`) and
//!   `1 <= s <= s_dir_f` + `s = j - 3` Iso (`check_coloop_lambda_tang_cell_skip_s3`).
//! - Exact per-cell and per-level diagnostics (`ign`, `n3`, `n3-deep`, `n3-deep+s3Skip`,
//!   and hypothetical `Vor2D` pooling on `anisoN3Deep` `F_j` vectors).

use crate::bigint::{BigRat, BigUint};
use crate::hw_rpp::{
    build_coupled_j3_d2_cells, build_stage_row_mode, compute_best_hw_all_ranks_cached,
    eval_pooling_log_plast_mode, stage0_fj_q, synthesize_rpp_n3_deep_entry, synthesize_rpp_n3_entry,
    synthesize_rpp_n3_rank2_deep_entries, synthesize_rpp_n3_rank3_deep_entries,
    synthesize_rpp_n3_sjm1_wf_row, tail_ge_list_wf_floor, t3w_lim_for_k, RppSubCache,
    check_rpp_n3_sjm2_aniso3_skip,
};
use crate::qmath::{
    check_rpp_n3_sjm3_aniso3_skip, check_tang_edge,
    check_tang_quad_pair, check_t3w_fj_closed, get_tangents, lift_aniso2_ge, lift_aniso3_f,
    lift_aniso3_ge, q_add, q_div, q_from_big, q_half, q_int, q_le, q_lt, q_max, q_min, q_mul,
    q_new, q_one, q_sq, q_sub, q_zero, Tang, Q,
};

fn check_rpp_n2_sjm2_aniso2_skip(
    n: i32,
    j: i32,
    s2_skip: i32,
    w_hi: &BigRat,
    case_a: bool,
    c: &RppN2CellQ,
) -> bool {
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let three = BigRat::from_int(3);
    let k_f = n - (j - 2);
    let k_lim2 = (s2_skip - 1).min(n - j);
    let w_hi_cell = if case_a {
        c.w_hi.clone().min(w_hi.clone())
    } else {
        c.w_hi.clone().min(w_hi.sub(&half))
    };
    let one_m_2g_sq = one.sub(&two.mul(&g)).sq();
    let r1_sq = c.r1.sq();
    let r2_sq = c.r2.sq();
    let two_kf_g = BigRat::from_int(2 * (k_f as i128)).mul(&g);
    if !(3 <= j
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
        && BigRat::from_int(2 * (k_lim2 as i128)).mul(&g) <= two
        && two_kf_g <= three)
    {
        return false;
    }
    let wkf = BigRat::from_i128(k_f as i128, 2).min(w_hi_cell.clone());
    let rhs3 = three.sub(&two_kf_g).sq();
    if !check_tang_edge(case_a, k_f, &c.r1, &wkf, &two, &rhs3) {
        return false;
    }
    for k in 2..=k_lim2 {
        let wk = BigRat::from_i128(k as i128, 2).min(w_hi_cell.clone());
        let rhs2 = two.sub(&BigRat::from_int(2 * (k as i128)).mul(&g)).sq();
        if !check_tang_edge(case_a, k, &c.r1, &wk, &two, &rhs2)
            || !check_tang_edge(false, k, &c.r1, &wk, &two, &rhs2)
        {
            return false;
        }
    }
    true
}
use crate::stage2::{synthesize_stage2_witness_n3, Stage2Cache};
use crate::types::{
    CalcEntry, PoolMode, QuarticRppN3DeepEntry, QuarticRppN3Entry, QuarticRppN2Entry, RppN2CellQ,
};
use std::collections::HashMap;

// ============================================================================
// 1. Exact `s3Skip` Isotropic Checkers (s = 0 and 1 <= s <= j - 3)
//    Directly calls `crate::qmath::check_tang_edge` & `check_tang_quad_pair`
//    for 100% bit-for-bit parity with `tools/n2synth/src/qmath.rs`!
// ============================================================================

/// Exact `s = 0` isotropic checker with BOTH `s2_skip` and `s3_skip`.
/// Matches `qmath::check_rpp_s0_tang_skip` bit-for-bit when `s3_skip > n`.
pub fn check_rpp_s0_tang_skip_s3(
    n: i32,
    j: i32,
    g: &BigRat,
    r: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    s2_skip: i32,
    s3_skip: i32,
) -> bool {
    if !(g.is_nonneg() && r.is_nonneg() && w_lo.is_pos() && w_lo <= w_hi) {
        return false;
    }
    let two_n_g = BigRat::from_int(2 * (n as i128)).mul(g);
    let jp1 = BigRat::from_int((j + 1) as i128);
    if jp1 < two_n_g {
        return false;
    }
    let rhs0 = jp1.sub(&two_n_g).sq();
    if !check_tang_edge(true, n, r, w_hi, &BigRat::from_int(j as i128), &rhs0) {
        return false;
    }
    let c_slope = w_hi.recip();
    let half = BigRat::half();
    for rho in 2..=j {
        let k_max = (n - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if rho == 2 && k >= s2_skip {
                continue;
            }
            if rho == 3 && k >= s3_skip {
                continue;
            }
            if k + j + 2 <= n + rho {
                let raw_min = w_lo.sub(&BigRat::from_i128((n - k) as i128, 2));
                let wg_min = if raw_min.is_pos() { raw_min } else { BigRat::zero() };
                let khalf = BigRat::from_i128(k as i128, 2);
                let wg_max = if &khalf < w_hi { khalf } else { w_hi.clone() };
                if wg_max < wg_min {
                    continue;
                }
                let rho_b = BigRat::from_int(rho as i128);
                let two_k_g = BigRat::from_int(2 * (k as i128)).mul(g);
                if rho_b < two_k_g {
                    return false;
                }
                let rhs_sq = rho_b.sub(&two_k_g).sq();
                let w_hi_m = w_hi.sub(&half);
                let hi1 = if wg_max < w_hi_m { wg_max.clone() } else { w_hi_m };
                if !check_tang_quad_pair(false, k, r, &rho_b, &c_slope, &wg_min, &hi1, &rhs_sq) {
                    return false;
                }
                let lo2 = if wg_min > half { wg_min } else { half.clone() };
                if !check_tang_quad_pair(true, k, r, &rho_b, &c_slope, &lo2, &wg_max, &rhs_sq) {
                    return false;
                }
            }
        }
    }
    true
}

/// Diagnostic version: returns the FIRST failing `(rho, k)` or `(0, n)` for edge failure, or `None` if passed!
pub fn diagnose_s0_blocker(
    n: i32,
    j: i32,
    g: &BigRat,
    r: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    s2_skip: i32,
    s3_skip: i32,
) -> Option<(i32, i32)> {
    let two_n_g = BigRat::from_int(2 * (n as i128)).mul(g);
    let jp1 = BigRat::from_int((j + 1) as i128);
    if jp1 < two_n_g {
        return Some((0, n));
    }
    let rhs0 = jp1.sub(&two_n_g).sq();
    if !check_tang_edge(true, n, r, w_hi, &BigRat::from_int(j as i128), &rhs0) {
        return Some((0, n));
    }
    let c_slope = w_hi.recip();
    let half = BigRat::half();
    for rho in 2..=j {
        let k_max = (n - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if rho == 2 && k >= s2_skip {
                continue;
            }
            if rho == 3 && k >= s3_skip {
                continue;
            }
            if k + j + 2 <= n + rho {
                let raw_min = w_lo.sub(&BigRat::from_i128((n - k) as i128, 2));
                let wg_min = if raw_min.is_pos() { raw_min } else { BigRat::zero() };
                let khalf = BigRat::from_i128(k as i128, 2);
                let wg_max = if &khalf < w_hi { khalf } else { w_hi.clone() };
                if wg_max < wg_min {
                    continue;
                }
                let rho_b = BigRat::from_int(rho as i128);
                let two_k_g = BigRat::from_int(2 * (k as i128)).mul(g);
                if rho_b < two_k_g {
                    return Some((rho, k));
                }
                let rhs_sq = rho_b.sub(&two_k_g).sq();
                let w_hi_m = w_hi.sub(&half);
                let hi1 = if wg_max < w_hi_m { wg_max.clone() } else { w_hi_m };
                if !check_tang_quad_pair(false, k, r, &rho_b, &c_slope, &wg_min, &hi1, &rhs_sq) {
                    return Some((rho, k));
                }
                let lo2 = if wg_min > half { wg_min } else { half.clone() };
                if !check_tang_quad_pair(true, k, r, &rho_b, &c_slope, &lo2, &wg_max, &rhs_sq) {
                    return Some((rho, k));
                }
            }
        }
    }
    None
}

/// Exact `1 <= s <= j - 3` isotropic coloop checker with BOTH `s2_skip` and `s3_skip`.
/// Matches `qmath::check_coloop_lambda_tang_cell_skip` bit-for-bit when `s3_skip > n`.
#[allow(clippy::too_many_arguments)]
pub fn check_coloop_lambda_tang_cell_skip_s3(
    n: i32,
    j: i32,
    s: i32,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    s2_skip: i32,
    s3_skip: i32,
    case_a: bool,
    wf_lo: &BigRat,
    wf_hi: &BigRat,
    lam: &BigRat,
) -> bool {
    let tangs = get_tangents();
    let one = BigRat::one();
    let half = BigRat::half();
    if !(wf_lo.is_nonneg() && wf_lo <= wf_hi && wf_hi.is_pos() && lam.is_nonneg() && lam <= &one && (lam.is_zero() || wf_lo.is_pos())) {
        return false;
    }
    let k_f = n - s;
    let w_cap = if case_a {
        BigRat::zero().max(half.clone().min(w_hi.sub(wf_lo)))
    } else {
        half.clone()
    };
    let alpha = if lam.is_zero() {
        BigRat::from_int(-1).div(w_hi)
    } else {
        lam.sq().div(wf_lo).sub(&one.sub(lam).sq().div(w_hi))
    };
    let col_rhs = half.sub(g).sq();
    let r2 = r.sq();
    if !case_a {
        let lhs1 = r2.mul(&BigRat::from_int(2));
        let lhs2 = lhs1.mul(&one.add(&half.mul(&alpha)));
        if !(lhs1 <= col_rhs && lhs2 <= col_rhs) {
            return false;
        }
    } else {
        let mut ok_col = false;
        let fac = one.add(&w_cap.mul(&alpha));
        for t in tangs {
            let q_cap = BigRat::from_int(2).min(t.a_big.add(&t.b_big.mul(&w_cap)));
            let rq = r2.mul(&q_cap);
            if rq <= col_rhs && rq.mul(&fac) <= col_rhs {
                ok_col = true;
                break;
            }
        }
        if !ok_col {
            return false;
        }
    }
    let oml = one.sub(lam);
    let oml2 = oml.sq();
    let h_f = BigRat::from_int((j - s) as i128)
        .add(&oml2.mul(&BigRat::zero().max(one.sub(&wf_lo.div(w_hi)))));
    let two_kf_g = BigRat::from_int(2 * (k_f as i128)).mul(g);
    let jms1 = BigRat::from_int((j - s + 1) as i128);
    if jms1 < two_kf_g {
        return false;
    }
    let rhs_f = jms1.sub(&two_kf_g).sq();
    if !check_tang_edge(case_a, k_f, r, wf_hi, &h_f, &rhs_f) {
        return false;
    }
    let c_slope = one.sub(&oml2).div(wf_hi).add(&oml2.div(w_hi));
    for rho in 2..=(j - s) {
        let k_max = (k_f - 1).min(n + rho - (j + 2));
        for k in 1..=k_max {
            if rho == 2 && k >= s2_skip {
                continue;
            }
            if rho == 3 && k >= s3_skip {
                continue;
            }
            if k + j + 2 <= n + rho {
                let raw_min = wf_lo.sub(&BigRat::from_i128((k_f - k) as i128, 2));
                let wh_min = if raw_min.is_pos() { raw_min } else { BigRat::zero() };
                let khalf = BigRat::from_i128(k as i128, 2);
                let wh_max = if &khalf < wf_hi { khalf } else { wf_hi.clone() };
                if wh_max < wh_min {
                    continue;
                }
                let rho_b = BigRat::from_int(rho as i128);
                let two_k_g = BigRat::from_int(2 * (k as i128)).mul(g);
                if rho_b < two_k_g {
                    return false;
                }
                let rhs_sq = rho_b.sub(&two_k_g).sq();
                if !case_a {
                    if !check_tang_quad_pair(false, k, r, &rho_b, &c_slope, &wh_min, &wh_max, &rhs_sq) {
                        return false;
                    }
                } else {
                    let wf_hi_m = wf_hi.sub(&half);
                    let hi1 = if wh_max < wf_hi_m { wh_max.clone() } else { wf_hi_m };
                    if !check_tang_quad_pair(false, k, r, &rho_b, &c_slope, &wh_min, &hi1, &rhs_sq) {
                        return false;
                    }
                    let lo2 = if wh_min > half { wh_min } else { half.clone() };
                    if !check_tang_quad_pair(true, k, r, &rho_b, &c_slope, &lo2, &wh_max, &rhs_sq) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn can_cover_wf_partition_skip_s3(
    n: i32,
    j: i32,
    s: i32,
    g: &BigRat,
    r: &BigRat,
    w_hi: &BigRat,
    s2_skip: i32,
    s3_skip: i32,
    case_a: bool,
    wf_min: &BigRat,
    wf_max: &BigRat,
    max_cells: usize,
) -> bool {
    if wf_max < wf_min {
        return true;
    }
    let lams = [
        BigRat::zero(),
        BigRat::from_i128(1, 8),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 8),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(5, 8),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
    ];
    let try_cell = |lo: &BigRat, hi: &BigRat| -> bool {
        for lv in &lams {
            if lv.is_pos() && !lo.is_pos() {
                continue;
            }
            if check_coloop_lambda_tang_cell_skip_s3(n, j, s, g, r, w_hi, s2_skip, s3_skip, case_a, lo, hi, lv) {
                return true;
            }
        }
        false
    };
    let two = BigRat::from_int(2);
    let mut stack = vec![(wf_min.clone(), wf_max.clone(), 0usize)];
    let mut n_cells = 0usize;
    while let Some((lo, hi, depth)) = stack.pop() {
        if try_cell(&lo, &hi) {
            n_cells += 1;
            if n_cells > max_cells {
                return false;
            }
            continue;
        }
        if depth >= 6 || n_cells + stack.len() >= max_cells {
            return false;
        }
        let mid = lo.add(&hi).div(&two);
        stack.push((mid.clone(), hi, depth + 1));
        stack.push((lo, mid, depth + 1));
    }
    true
}

// ============================================================================
// 2. Full `n3-deep + s3Skip(s=0..s_dir_f)` Exact `F_j` Synthesizer
// ============================================================================

#[derive(Default)]
pub struct S3ProbeCache {
    pub rpp_sc: RppSubCache,
    r2_cache: HashMap<(usize, usize, usize, usize, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>), Option<BigRat>>,
    r3_cache: HashMap<(usize, usize, usize, usize, Vec<BigRat>, BigRat, Option<BigRat>, BigRat, BigRat, Vec<(usize, BigRat)>), Option<BigRat>>,
}

impl S3ProbeCache {
    #[allow(clippy::too_many_arguments)]
    fn check_r2(
        &mut self,
        n: usize,
        j: usize,
        s: usize,
        s3_skip: usize,
        s2_skip: usize,
        w_lo: &BigRat,
        w_hi: &BigRat,
        ge_list: &[(usize, BigRat)],
        prev_fs: &[BigRat],
        fj_target: &BigRat,
        rt_cap: Option<&BigRat>,
    ) -> Option<BigRat> {
        if s2_skip > n - j {
            return Some(BigRat::zero());
        }
        let eff_s3 = if s3_skip > n - j + 1 { n + 1 } else { s3_skip };
        let key = (
            j, s, eff_s3, s2_skip, prev_fs.to_vec(), fj_target.clone(),
            rt_cap.cloned(), w_lo.clone(), w_hi.clone(), ge_list.to_vec(),
        );
        if let Some(v) = self.r2_cache.get(&key) {
            return v.clone();
        }
        let res = synthesize_rpp_n3_rank2_deep_entries(
            n, j, s, eff_s3, w_lo, w_hi, ge_list, prev_fs, s2_skip, fj_target, rt_cap,
        )
        .map(|(_, rt)| rt);
        self.r2_cache.insert(key, res.clone());
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn check_r3(
        &mut self,
        n: usize,
        j: usize,
        s: usize,
        s2_skip: usize,
        s3_skip: usize,
        w_lo: &BigRat,
        w_hi: &BigRat,
        ge_list: &[(usize, BigRat)],
        prev_fs: &[BigRat],
        fj_target: &BigRat,
        rt_cap: Option<&BigRat>,
    ) -> Option<BigRat> {
        if s3_skip > n - j + 1 {
            return Some(BigRat::zero());
        }
        let eff_s2 = if s2_skip > n - j { n + 1 } else { s2_skip };
        let key = (
            j, s, eff_s2, s3_skip, prev_fs.to_vec(), fj_target.clone(),
            rt_cap.cloned(), w_lo.clone(), w_hi.clone(), ge_list.to_vec(),
        );
        if let Some(v) = self.r3_cache.get(&key) {
            return v.clone();
        }
        let res = synthesize_rpp_n3_rank3_deep_entries(
            n, j, s, eff_s2, w_lo, w_hi, ge_list, prev_fs, s3_skip, fj_target, rt_cap,
        )
        .map(|(_, rt)| rt);
        self.r3_cache.insert(key, res.clone());
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn check_flat_cascade(
        &mut self,
        n: usize,
        j: usize,
        s: usize,
        w_lo: &BigRat,
        w_hi: &BigRat,
        ge_list: &[(usize, BigRat)],
        prev_fs: &[BigRat],
        s2_skip: usize,
        s3_skip: usize,
        fj_target: &BigRat,
        rt_cap: Option<&BigRat>,
    ) -> Option<BigRat> {
        let need2 = s2_skip <= n - j;
        let need3 = s3_skip <= n - j + 1;
        if !need2 && !need3 {
            return Some(BigRat::zero());
        }
        if need2 && !need3 {
            return self.check_r2(n, j, s, n + 1, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, rt_cap);
        }
        if !need2 && need3 {
            return self.check_r3(n, j, s, n + 1, s3_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, rt_cap);
        }
        // Try rank3First = true, then rank3First = false
        if let Some(rt3) = self.check_r3(n, j, s, n + 1, s3_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, rt_cap) {
            if let Some(rt2) = self.check_r2(n, j, s, s3_skip, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, rt_cap) {
                return Some(rt2.max(rt3));
            }
        }
        if let Some(rt2) = self.check_r2(n, j, s, n + 1, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, rt_cap) {
            if let Some(rt3) = self.check_r3(n, j, s, s2_skip, s3_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, rt_cap) {
                return Some(rt2.max(rt3));
            }
        }
        None
    }
}

fn snap_alpha_sq_local(r1: &BigRat, r2: &BigRat) -> BigRat {
    if !r2.is_pos() {
        return BigRat::one();
    }
    let ratio = r1.sq().div(&r2.sq());
    if ratio >= BigRat::one() {
        return BigRat::one();
    }
    let mut c = BigRat::from_i128((ratio.to_f64() * 1000.0).ceil() as i128, 1000);
    if c < ratio {
        c = c.add(&BigRat::from_i128(1, 1000));
    }
    if c > BigRat::one() {
        BigRat::one()
    } else if !c.is_pos() {
        BigRat::from_i128(1, 1000)
    } else {
        c
    }
}

#[allow(clippy::too_many_arguments)]
fn check_sjm2_row_ok(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    rt_cap: Option<&BigRat>,
    pc: &mut S3ProbeCache,
) -> Option<BigRat> {
    if j < 3 || j > n - 2 {
        return None;
    }
    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let s = j - 2;
    let k_f = n - s;
    let k2_max = n - j;
    let k2_min = k2_max.saturating_sub(6).max(3);
    let wff = tail_ge_list_wf_floor(ge_list, s);
    let sh = BigRat::from_i128(s as i128, 2);
    let kfh = BigRat::from_i128(k_f as i128, 2);
    let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&sh));
    let hi_a = kfh.clone().min(w_hi.clone());
    let lo_b = wff.max(w_lo.sub(&sh));
    let hi_b = kfh.min(w_hi.sub(&half));
    let r_den: i128 = 5000;
    let one_m_2g_sq_f = one.sub(&two.mul(&g)).sq().to_f64();
    let f1 = prev_fs.first().cloned().unwrap_or_else(BigRat::zero);
    let lams_iso = [
        BigRat::zero(),
        BigRat::from_i128(1, 8),
        BigRat::from_i128(1, 4),
        BigRat::from_i128(3, 8),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
    ];
    let mut sk_cands = vec![n + 1];
    if k2_min <= k2_max {
        for sk in (k2_min..=k2_max).rev() {
            sk_cands.push(sk);
        }
    }
    for s2_skip in sk_cands {
        let try_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> bool {
            for lv in &lams_iso {
                if lv.is_pos() && !cl.is_pos() {
                    continue;
                }
                if check_coloop_lambda_tang_cell_skip_s3(ni, ji, s as i32, &g, rq, w_hi, s2_skip as i32, (n + 1) as i32, case_a, cl, ch, lv) {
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
                        if check_rpp_n2_sjm2_aniso2_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c_tst) {
                            best1 = m1;
                            lo1 = m1 + 1;
                        } else {
                            hi1_cur = m1 - 1;
                        }
                    }
                    if best1 >= 1 {
                        for &mult in &[100i128, 90] {
                            let b1 = ((best1 * mult) / 100).max(1);
                            let r1q = BigRat::from_i128(b1, r_den);
                            let a2 = snap_alpha_sq_local(&r1q, &r2q);
                            let c1 = four.mul(&r1q.sq());
                            if &c1 <= fj_target {
                                let c = RppN2CellQ { w_lo: cl.clone(), w_hi: ch.clone(), lam: one.clone(), alpha_sq: a2.clone(), r1: r1q, r2: r2q.clone() };
                                if check_rpp_n2_sjm2_aniso2_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c) {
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
                    if check_rpp_n3_sjm2_aniso3_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c_tst) {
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
                        let a2 = snap_alpha_sq_local(&r1q, &r2q);
                        let c3 = four.mul(&r1q.sq());
                        if &c3 <= fj_target && lift_aniso3_ge(j, &c3, &a2, prev_fs, fj_target) {
                            let c = RppN2CellQ { w_lo: cl.clone(), w_hi: ch.clone(), lam: BigRat::zero(), alpha_sq: a2, r1: r1q, r2: r2q.clone() };
                            if check_rpp_n3_sjm2_aniso3_skip(ni, ji, s2_skip as i32, w_hi, case_a, &c) {
                                return true;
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
            let p1 = BigRat::from_i128(1, 2000);
            let p2 = BigRat::from_i128(1, 40);
            let mut stack = if lo_r < &p1 && hi_r > &p2 {
                vec![(p2.clone(), hi_r.clone(), 0usize), (p1.clone(), p2, 0), (lo_r.clone(), p1, 0)]
            } else if lo_r < &p1 && hi_r > &p1 {
                vec![(p1.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p1, 0)]
            } else if lo_r < &p2 && hi_r > &p2 {
                vec![(p2.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p2, 0)]
            } else {
                vec![(lo_r.clone(), hi_r.clone(), 0usize)]
            };
            let mut cnt = 0usize;
            while let Some((cl, ch, depth)) = stack.pop() {
                if try_cell(case_a, &cl, &ch) {
                    cnt += 1;
                    if cnt > 20 {
                        return false;
                    }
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
        if !cover(true, &lo_a, &hi_a) || !cover(false, &lo_b, &hi_b) {
            continue;
        }
        if let Some(rt) = pc.check_r2(n, j, s, n + 1, s2_skip, w_lo, w_hi, ge_list, prev_fs, fj_target, rt_cap) {
            return Some(rt);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn check_sjm3_row_ok(
    n: usize,
    j: usize,
    rq: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    fj_target: &BigRat,
    rt_cap: Option<&BigRat>,
    enable_s3skip_iso: bool,
    pc: &mut S3ProbeCache,
) -> Option<BigRat> {
    if j < 4 || j > n - 2 {
        return None;
    }
    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let one = BigRat::one();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let s = j - 3;
    let k_f = n - s;
    let k2_max = n - j;
    let k2_min = k2_max.saturating_sub(6).max(3);
    let k3_max = (n - j + 1).min(k_f - 1);
    let k3_min = k3_max.saturating_sub(5).max(4);
    let wff = tail_ge_list_wf_floor(ge_list, s);
    let sh = BigRat::from_i128(s as i128, 2);
    let kfh = BigRat::from_i128(k_f as i128, 2);
    let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&sh));
    let hi_a = kfh.clone().min(w_hi.clone());
    let lo_b = wff.max(w_lo.sub(&sh));
    let hi_b = kfh.min(w_hi.sub(&half));
    let r_den: i128 = 5000;
    let one_m_2g_sq_f = one.sub(&two.mul(&g)).sq().to_f64();
    let lams_iso = [
        BigRat::zero(),
        BigRat::from_i128(1, 2),
        BigRat::from_i128(3, 4),
        BigRat::from_i128(7, 8),
        BigRat::one(),
    ];
    let mut s2_cands = vec![n + 1];
    if k2_min <= k2_max {
        for sk in (k2_min..=k2_max).rev() {
            s2_cands.push(sk);
        }
    }
    let mut s3_cands = vec![n + 1];
    if k3_min <= k3_max {
        for sk in (k3_min..=k3_max).rev() {
            s3_cands.push(sk);
        }
    }
    for &s3_skip in &s3_cands {
        let iso_s3 = if enable_s3skip_iso { s3_skip } else { n + 1 };
        for &s2_skip in &s2_cands {
            let try_cell = |case_a: bool, cl: &BigRat, ch: &BigRat| -> bool {
                for lv in &lams_iso {
                    if lv.is_pos() && !cl.is_pos() {
                        continue;
                    }
                    if check_coloop_lambda_tang_cell_skip_s3(
                        ni, ji, s as i32, &g, rq, w_hi, s2_skip as i32, iso_s3 as i32, case_a, cl, ch, lv,
                    ) {
                        return true;
                    }
                }
                if !cl.is_pos() {
                    return false;
                }
                let r1_cap_fj = ((fj_target.to_f64() / 4.0).max(0.0).sqrt() * (r_den as f64)).floor() as i128;
                let r1_cap_bud = ((one_m_2g_sq_f / 8.0).sqrt() * (r_den as f64)).floor() as i128;
                let r2_max_i = ((one_m_2g_sq_f / (8.0 * (1.0 + 0.5 / cl.to_f64()))).sqrt() * (r_den as f64)).floor() as i128;
                let hi1 = r1_cap_fj.min(r1_cap_bud).min(r2_max_i);
                if hi1 < 1 || r2_max_i < 1 {
                    return false;
                }
                let r2q = BigRat::from_i128(r2_max_i, r_den);
                let (mut lo1, mut hi1_cur, mut best1) = (1i128, hi1, 0i128);
                while lo1 <= hi1_cur {
                    let m1 = (lo1 + hi1_cur) / 2;
                    let r1q = BigRat::from_i128(m1, r_den);
                    if check_rpp_n3_sjm3_aniso3_skip(
                        ni, ji, s2_skip as i32, s3_skip as i32, w_hi, case_a, cl, ch, &one, &one, &r1q, &r2q,
                    ) {
                        best1 = m1;
                        lo1 = m1 + 1;
                    } else {
                        hi1_cur = m1 - 1;
                    }
                }
                if best1 >= 1 {
                    let prev_fs_f: Vec<f64> = prev_fs.iter().map(|x| x.to_f64()).collect();
                    let best1_f = (best1 as f64) / (r_den as f64);
                    let r2_f = (r2_max_i as f64) / (r_den as f64);
                    let r1_sq_m = best1_f * best1_f;
                    let r2_sq_m = r2_f * r2_f;
                    let mut cands_b1: Vec<i128> = Vec::with_capacity(12);
                    for &a2_g in &[1.0_f64, 0.78, 0.60, 0.45, 0.32, 0.22, 0.14, 0.08, 0.04] {
                        let r1_c = r1_sq_m.min(a2_g * r2_sq_m).sqrt();
                        let b1 = ((r1_c * (r_den as f64)).floor() as i128).clamp(1, best1);
                        let a2_act = ((b1 as f64) / (r2_max_i as f64)).powi(2).clamp(1e-9, 1.0);
                        let c3_f = 4.0 * ((b1 as f64) / (r_den as f64)).powi(2);
                        if lift_aniso3_f(j, c3_f, a2_act, &prev_fs_f) >= fj_target.to_f64() * 0.992
                            && !cands_b1.contains(&b1)
                        {
                            cands_b1.push(b1);
                        }
                    }
                    if cands_b1.is_empty() {
                        cands_b1.push(best1);
                    }
                    for b1 in cands_b1 {
                        let r1q = BigRat::from_i128(b1, r_den);
                        let a2 = snap_alpha_sq_local(&r1q, &r2q);
                        let c3 = four.mul(&r1q.sq());
                        if &c3 <= fj_target
                            && lift_aniso3_ge(j, &c3, &a2, prev_fs, fj_target)
                            && check_rpp_n3_sjm3_aniso3_skip(
                                ni, ji, s2_skip as i32, s3_skip as i32, w_hi, case_a, cl, ch, &one, &a2, &r1q, &r2q,
                            )
                        {
                            return true;
                        }
                    }
                }
                false
            };
            let cover = |case_a: bool, lo_r: &BigRat, hi_r: &BigRat| -> bool {
                if hi_r < lo_r {
                    return true;
                }
                let p1 = BigRat::from_i128(1, 2000);
                let p2 = BigRat::from_i128(1, 40);
                let mut stack = if lo_r < &p1 && hi_r > &p2 {
                    vec![(p2.clone(), hi_r.clone(), 0usize), (p1.clone(), p2, 0), (lo_r.clone(), p1, 0)]
                } else if lo_r < &p1 && hi_r > &p1 {
                    vec![(p1.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p1, 0)]
                } else if lo_r < &p2 && hi_r > &p2 {
                    vec![(p2.clone(), hi_r.clone(), 0usize), (lo_r.clone(), p2, 0)]
                } else {
                    vec![(lo_r.clone(), hi_r.clone(), 0usize)]
                };
                let mut cnt = 0usize;
                while let Some((cl, ch, depth)) = stack.pop() {
                    if try_cell(case_a, &cl, &ch) {
                        cnt += 1;
                        if cnt > 20 {
                            return false;
                        }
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
            if !cover(true, &lo_a, &hi_a) || !cover(false, &lo_b, &hi_b) {
                continue;
            }
            if let Some(rt) = pc.check_flat_cascade(
                n, j, s, w_lo, w_hi, ge_list, prev_fs, s2_skip, s3_skip, fj_target, rt_cap,
            ) {
                return Some(rt);
            }
        }
    }
    None
}

#[derive(Clone, Debug)]
pub struct RppLevelResult {
    pub fj: BigRat,
    pub r_t3w_sq: BigRat,
    pub blocker: String,
    pub s0_sk2: usize,
    pub s0_sk3: usize,
}

/// Exact `n3-deep + s3Skip(s=0..s_dir_f)` `F_j` synthesizer.
/// When `enable_s3skip == false`, delegates directly to production `synthesize_rpp_n3_deep_entry`
/// so baseline numbers are 100% bit-for-bit identical to `tools/n2synth`.
#[allow(clippy::too_many_arguments)]
pub fn synth_fj_n3_deep_variant(
    n: usize,
    j: usize,
    s_max: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    ge_list: &[(usize, BigRat)],
    prev_fs: &[BigRat],
    k_t3w_req: Option<i32>,
    rpp_steps: usize,
    enable_s3skip: bool,
    pc: &mut S3ProbeCache,
) -> RppLevelResult {
    let (base_fj, base_ent) = synthesize_rpp_n3_deep_entry(
        n, j, s_max, w_lo, w_hi, ge_list, prev_fs, k_t3w_req, rpp_steps, &mut pc.rpp_sc,
    );
    let base_rt = match &base_ent {
        QuarticRppN3DeepEntry::AnisoN3Deep { r_t3w_sq, .. } => r_t3w_sq.clone(),
        QuarticRppN3DeepEntry::N3(QuarticRppN3Entry::AnisoN3 { r_t3w_sq, .. }) => r_t3w_sq.clone(),
        QuarticRppN3DeepEntry::N3(QuarticRppN3Entry::N2(QuarticRppN2Entry::AnisoFull { r_t3w_sq, .. })) => r_t3w_sq.clone(),
        _ => BigRat::zero(),
    };
    if !enable_s3skip || j < 3 {
        return RppLevelResult {
            fj: base_fj,
            r_t3w_sq: base_rt,
            blocker: String::new(),
            s0_sk2: n + 1,
            s0_sk3: n + 1,
        };
    }

    let ni = n as i32;
    let ji = j as i32;
    let g = BigRat::from_i128(1, (n + 1) as i128);
    let half = BigRat::half();
    let two = BigRat::from_int(2);
    let four = BigRat::from_int(4);
    let col_rhs = half.sub(&g).sq();
    let r_den: i128 = 5000;
    let k2_max = n - j;
    let k2_min = k2_max.saturating_sub(6).max(2);
    let k3_max_s0 = (n - j + 1).min(n - 1);
    let k3_min_s0 = k3_max_s0.saturating_sub(5).max(3);

    let use_s1 = 2 <= j && j - 1 <= s_max;
    let use_s2 = 3 <= j && j - 2 <= s_max;
    let use_s3 = 4 <= j && j - 3 <= s_max;
    let hi_s = s_max.min(j - 1);
    let hi1 = if hi_s == j - 1 && use_s1 { hi_s - 1 } else { hi_s };
    let hi2 = if hi1 == j - 2 && use_s2 { hi1 - 1 } else { hi1 };
    let s_dir_f = if hi2 == j - 3 && use_s3 { hi2 - 1 } else { hi2 };

    let lim_k_req = k_t3w_req.filter(|&k| k > 0).map(|k| t3w_lim_for_k(n, k as usize));

    let mut best_fj = base_fj.clone();
    let mut best_rt = base_rt;
    let mut best_s0_sk2 = n + 1;
    let mut best_s0_sk3 = n + 1;
    let mut last_blocker = String::new();

    let fj_hi_f = (2.0 * col_rhs.to_f64()).min(best_fj.to_f64() * 2.5);
    if fj_hi_f > best_fj.to_f64() * 1.002 {
        let mut lo_f = best_fj.to_f64();
        let mut hi_f = fj_hi_f;
        for _ in 0..rpp_steps {
            let mid_f = 0.5 * (lo_f + hi_f);
            let mid_q = BigRat::from_i128((mid_f * 1_000_000.0).floor() as i128, 1_000_000);
            if mid_q <= best_fj {
                lo_f = mid_f;
                continue;
            }
            let mut rq = BigRat::from_i128((0.5 * mid_q.to_f64().sqrt() * (r_den as f64)).ceil() as i128, r_den);
            if four.mul(&rq.sq()) < mid_q {
                rq = rq.add(&BigRat::from_i128(1, r_den));
            }
            if two.mul(&rq.sq()) > col_rhs {
                last_blocker = "col_rhs".to_string();
                hi_f = mid_f;
                continue;
            }
            let rt_cap: Option<BigRat> = if k_t3w_req == Some(-1) {
                Some(mid_q.mul(&BigRat::from_i128(999, 4000)))
            } else if let Some(ref lk) = lim_k_req {
                if &mid_q <= lk {
                    Some(lk.mul(&BigRat::from_i128(999, 4000)))
                } else {
                    None
                }
            } else {
                None
            };

            let mut ok_mid = true;
            let mut max_rt = BigRat::zero();
            let mut cur_s0_sk2 = n + 1;
            let mut cur_s0_sk3 = n + 1;

            // 1. s = j - 1
            if use_s1 {
                if synthesize_rpp_n3_sjm1_wf_row(n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q).is_none() {
                    last_blocker = format!("s=j-1({})", j - 1);
                    ok_mid = false;
                }
            }
            // 2. s = j - 2
            if ok_mid && use_s2 {
                if let Some(rt2) = check_sjm2_row_ok(n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q, rt_cap.as_ref(), pc) {
                    if rt2 > max_rt { max_rt = rt2; }
                } else {
                    last_blocker = format!("s=j-2({})", j - 2);
                    ok_mid = false;
                }
            }
            // 3. s = j - 3 (with s3Skip enabled on Iso too!)
            if ok_mid && use_s3 {
                if let Some(rt3) = check_sjm3_row_ok(n, j, &rq, w_lo, w_hi, ge_list, prev_fs, &mid_q, rt_cap.as_ref(), true, pc) {
                    if rt3 > max_rt { max_rt = rt3; }
                } else {
                    last_blocker = format!("s=j-3({})", j - 3);
                    ok_mid = false;
                }
            }
            // 4. s = 0 WITH BOTH s2_skip AND s3_skip!
            if ok_mid {
                let mut s3_cands = vec![n + 1];
                if k3_min_s0 <= k3_max_s0 {
                    for sk3 in (k3_min_s0..=k3_max_s0).rev() {
                        s3_cands.push(sk3);
                    }
                }
                let mut s2_cands = vec![n + 1];
                if k2_min <= k2_max {
                    for sk2 in (k2_min..=k2_max).rev() {
                        s2_cands.push(sk2);
                    }
                }
                let mut s0_ok = false;
                's0_loop: for &sk3 in &s3_cands {
                    for &sk2 in &s2_cands {
                        if check_rpp_s0_tang_skip_s3(ni, ji, &g, &rq, w_lo, w_hi, sk2 as i32, sk3 as i32) {
                            if let Some(rt0) = pc.check_flat_cascade(
                                n, j, 0, w_lo, w_hi, ge_list, prev_fs, sk2, sk3, &mid_q, rt_cap.as_ref(),
                            ) {
                                if rt0 > max_rt { max_rt = rt0; }
                                cur_s0_sk2 = sk2;
                                cur_s0_sk3 = sk3;
                                s0_ok = true;
                                break 's0_loop;
                            }
                        }
                    }
                }
                if !s0_ok {
                    let blk = diagnose_s0_blocker(ni, ji, &g, &rq, w_lo, w_hi, k2_min as i32, k3_min_s0 as i32);
                    last_blocker = format!("s=0(blk={:?})", blk);
                    ok_mid = false;
                }
            }
            // 5. 1 <= s <= s_dir_f WITH BOTH s2_skip AND s3_skip!
            if ok_mid {
                for s_v in 1..=s_dir_f {
                    let wff = tail_ge_list_wf_floor(ge_list, s_v);
                    let kf = n - s_v;
                    let svh = BigRat::from_i128(s_v as i128, 2);
                    let kfh = BigRat::from_i128(kf as i128, 2);
                    let lo_a = half.clone().max(wff.clone()).max(w_lo.sub(&svh));
                    let hi_a = kfh.clone().min(w_hi.clone());
                    let lo_b = wff.max(w_lo.sub(&svh));
                    let hi_b = kfh.min(w_hi.sub(&half));

                    let mut s2_cands = vec![n + 1];
                    if j >= s_v + 2 && k2_min <= k2_max {
                        for sk2 in (k2_min..=k2_max).rev() {
                            s2_cands.push(sk2);
                        }
                    }
                    let mut s3_cands = vec![n + 1];
                    let k3_max_s = (n - j + 1).min(kf.saturating_sub(1));
                    let k3_min_s = k3_max_s.saturating_sub(5).max(3);
                    if j >= s_v + 3 && k3_min_s <= k3_max_s {
                        for sk3 in (k3_min_s..=k3_max_s).rev() {
                            s3_cands.push(sk3);
                        }
                    }
                    let mut sv_ok = false;
                    'sv_loop: for &sk3 in &s3_cands {
                        for &sk2 in &s2_cands {
                            if can_cover_wf_partition_skip_s3(
                                ni, ji, s_v as i32, &g, &rq, w_hi, sk2 as i32, sk3 as i32, true, &lo_a, &hi_a, 24,
                            ) && can_cover_wf_partition_skip_s3(
                                ni, ji, s_v as i32, &g, &rq, w_hi, sk2 as i32, sk3 as i32, false, &lo_b, &hi_b, 24,
                            ) {
                                if let Some(rts) = pc.check_flat_cascade(
                                    n, j, s_v, w_lo, w_hi, ge_list, prev_fs, sk2, sk3, &mid_q, rt_cap.as_ref(),
                                ) {
                                    if rts > max_rt { max_rt = rts; }
                                    sv_ok = true;
                                    break 'sv_loop;
                                }
                            }
                        }
                    }
                    if !sv_ok {
                        last_blocker = format!("s={}", s_v);
                        ok_mid = false;
                        break;
                    }
                }
            }

            if ok_mid {
                best_fj = mid_q;
                best_rt = max_rt;
                best_s0_sk2 = cur_s0_sk2;
                best_s0_sk3 = cur_s0_sk3;
                lo_f = mid_f;
            } else {
                hi_f = mid_f;
            }
        }
    }

    RppLevelResult {
        fj: best_fj,
        r_t3w_sq: best_rt,
        blocker: last_blocker,
        s0_sk2: best_s0_sk2,
        s0_sk3: best_s0_sk3,
    }
}

// ============================================================================
// 3. Exact Full Cell Evaluator (Stage 1 + Exact Stage 2, configurable levers)
// ============================================================================

#[derive(Clone, Debug)]
pub struct CellEvalResult {
    pub r: usize,
    pub a: usize,
    pub d_cell: u64,
    pub s_max: usize,
    pub b_ign_hkz3: f64,
    pub b_ign_vor2d: f64,
    pub b_reached: f64,
    pub b_stage1_only: f64,
    pub b_hyp_vor2d: f64,
    pub final_fs: Vec<f64>,
    pub level_blockers: Vec<String>,
    pub stage2_blocked_js: Vec<(usize, usize)>,
}

/// Evaluates a single `(r, a, d_cell, s_max)` cell on `[w_lo, w_hi]` with exact `build_stage_row_mode`
/// and exact `synthesize_stage2_witness_n3` (matching `solve_cell_n3_deep`), returning both the
/// exact closed `B_stage` AND the Stage-1-only ceiling AND the hypothetical `Vor2D` pooling value
/// on the same `F_j` vector!
#[allow(clippy::too_many_arguments)]
pub fn eval_cell_exact(
    n: usize,
    r: usize,
    a: usize,
    d_cell: u64,
    s_max: usize,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    b_prior: &BigRat,
    b_goal: &BigRat,
    b_round: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    subset_dmax: &[u64],
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    rpp_steps: usize,
    enable_s3skip: bool,
    pc: &mut S3ProbeCache,
    s2_cache: &mut Stage2Cache,
) -> CellEvalResult {
    let m = n - 1 - r;
    let four = BigRat::from_int(4);
    let x_val = BigRat::from_int((4 * n * n) as i128)
        .mul(&BigRat::from_int(d_cell as i128))
        .div(h_val)
        .ceil_sig(7);
    let fs0: Vec<BigRat> = (1..=m).map(|j| stage0_fj_q(n, j)).collect();
    let st0 = build_stage_row_mode(PoolMode::Hkz3, n, r, d_cell, &x_val, &fs0, None, true)
        .expect("stage0 row");

    // Also compute ign ceiling (Vor2D vs Hkz3)
    let (s_cut_head, wf_cut_head) = ge_list
        .first()
        .cloned()
        .unwrap_or((0, BigRat::zero()));
    let mut fcap_ign_f = vec![0.0; m];
    for j in 1..=m {
        let rr = crate::hw_rpp::synthesize_rpp_level_tang_bounded(
            n, j, s_max, s_cut_head, w_lo, w_hi, &wf_cut_head, 5000,
        ).0;
        fcap_ign_f[j - 1] = 4.0 * rr.to_f64().powi(2);
    }
    let lp_ign_h = eval_pooling_log_plast_mode(&fcap_ign_f, false, true);
    let lp_ign_v = eval_pooling_log_plast_mode(&fcap_ign_f, true, true);
    let base_term = (d_cell as f64).ln() - h_val.log_abs_f64();
    let b_ign_hkz3 = 0.5 * (n as f64) * (base_term - lp_ign_h);
    let b_ign_vor2d = 0.5 * (n as f64) * (base_term - lp_ign_v);

    // 1. Run pure Stage-1 RPP fixed point (no Stage-2 gate) to measure pure RPP ceiling!
    let mut fs_s1 = fs0.clone();
    let mut level_blockers = vec![String::new(); m];
    for _iter in 0..8 {
        let prev = fs_s1.clone();
        let mut changed = false;
        for j_idx in 0..m {
            let j = j_idx + 1;
            let res = synth_fj_n3_deep_variant(
                n, j, s_max, w_lo, w_hi, ge_list, &prev, None, rpp_steps, enable_s3skip, pc,
            );
            level_blockers[j_idx] = res.blocker;
            if res.fj > fs_s1[j_idx] {
                if (res.fj.to_f64() - fs_s1[j_idx].to_f64()) / fs_s1[j_idx].to_f64().max(1e-12) > 1e-4 {
                    changed = true;
                }
                fs_s1[j_idx] = res.fj;
            }
        }
        if !changed {
            break;
        }
    }
    let st_s1 = build_stage_row_mode(PoolMode::Hkz3, n, r, d_cell, &x_val, &fs_s1, None, true);
    let b_stage1_only = st_s1.as_ref().map(|s| s.b_stage.to_f64()).unwrap_or(999.0);
    let fs_s1_f: Vec<f64> = fs_s1.iter().map(|v| v.to_f64()).collect();
    let lp_s1_v = eval_pooling_log_plast_mode(&fs_s1_f, true, true);
    let b_hyp_vor2d = 0.5 * (n as f64) * (base_term - lp_s1_v);

    // 2. Run EXACT Stage-1 + Stage-2 iterative loop (matching solve_cell_n3_deep!)
    let mut curr = st0;
    let b_cur = b_prior.clone().min(curr.b_stage.clone());
    let mut stage2_blocked_js = Vec::new();
    for _iter in 0..14 {
        let p_prev = curr.row.ps_nat[m - 1].clone();
        let b0 = b_cur.clone().min(curr.b_stage.clone());
        let prev_fs_t = curr.row.fs.clone();
        let mut next_fs = curr.row.fs.clone();
        let mut progressed = false;
        stage2_blocked_js.clear();

        for j_idx in 0..m {
            let j = j_idx + 1;
            let f_prev = &curr.row.fs[j_idx];
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let mut k_req: Option<i32> = None;
            let mut chosen_f = None;

            for _k_try in 0..4 {
                let res = synth_fj_n3_deep_variant(
                    n, j, s_max, w_lo, w_hi, ge_list, &prev_fs_t, k_req, rpp_steps, enable_s3skip, pc,
                );
                let f_cand = res.fj;
                let r_t3w_sq = res.r_t3w_sq;
                if &f_cand <= f_prev {
                    break;
                }
                let f_full = BigRat::from_i128((f_cand.to_f64() * 1_000_000.0).floor() as i128, 1_000_000);
                if &f_full <= f_prev {
                    break;
                }
                let try_fj = |f_val: &BigRat, s2_cache: &mut Stage2Cache| -> Option<usize> {
                    let eff_fj = f_val.clone().max(four.mul(&r_t3w_sq));
                    let allow_rho = &eff_fj <= f_val;
                    for k_sz in (2..=k_max).rev() {
                        if check_t3w_fj_closed(n as i32, k_sz as i32, &eff_fj) {
                            continue;
                        }
                        if synthesize_stage2_witness_n3(
                            PoolMode::Hkz3, n, k_sz, r, m, j, d_cell, &p_prev, w_lo, w_hi, f_val, &b0,
                            b_round, n_q, facs, tail_le_ctx, ge_list, subset_dmax,
                            false, allow_rho, s2_cache,
                        ).is_none() {
                            return Some(k_sz);
                        }
                    }
                    None
                };

                if let Some(kf) = try_fj(&f_full, s2_cache) {
                    if check_t3w_fj_closed(n as i32, kf as i32, &f_full) {
                        if k_req.is_none()
                            && !check_t3w_fj_closed(n as i32, 2, &f_full.clone().max(four.mul(&r_t3w_sq)))
                        {
                            k_req = Some(2);
                            continue;
                        }
                        if k_req.map_or(true, |kr| kr < 0 || (kf as i32) > kr) {
                            k_req = Some(kf as i32);
                            continue;
                        }
                    } else if four.mul(&r_t3w_sq) > f_full && k_req != Some(-1) {
                        k_req = Some(-1);
                        continue;
                    }
                    // Try backoff alpha
                    let lo_f = f_prev.to_f64();
                    let hi_f = f_full.to_f64();
                    for &alpha in &[0.75_f64, 0.50, 0.25, 0.12, 0.05] {
                        let cand_f = if lo_f > 0.0 {
                            lo_f.powf(1.0 - alpha) * hi_f.powf(alpha)
                        } else {
                            lo_f + alpha * (hi_f - lo_f)
                        };
                        let cand_q = BigRat::from_i128((cand_f * 1_000_000.0).floor() as i128, 1_000_000);
                        if &cand_q <= f_prev || cand_q >= f_full {
                            continue;
                        }
                        if try_fj(&cand_q, s2_cache).is_none() {
                            chosen_f = Some(cand_q);
                            break;
                        }
                    }
                    stage2_blocked_js.push((j, kf));
                    break;
                } else {
                    chosen_f = Some(f_full);
                    break;
                }
            }
            if let Some(cf) = chosen_f {
                next_fs[j_idx] = cf;
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
        let st_next = match build_stage_row_mode(PoolMode::Hkz3, n, r, d_cell, &x_val, &next_fs, Some(b_goal), true) {
            Some(s) => s,
            None => break,
        };
        let prev_b = curr.b_stage.to_f64();
        curr = st_next;
        if (prev_b - curr.b_stage.to_f64()) < 0.003 {
            break;
        }
    }

    CellEvalResult {
        r,
        a,
        d_cell,
        s_max,
        b_ign_hkz3,
        b_ign_vor2d,
        b_reached: curr.b_stage.to_f64(),
        b_stage1_only,
        b_hyp_vor2d,
        final_fs: curr.row.fs.iter().map(|x| x.to_f64()).collect(),
        level_blockers,
        stage2_blocked_js,
    }
}
