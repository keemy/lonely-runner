//! Exact rational W-parameterized Schur-shape certificate generator & verifier (`SchurShapeWCerts*`).
//!
//! Adapted with MIT attribution from David H. Silver (`github.com/silverdavi/lonely-runner`,
//! Zenodo `10.5281/zenodo.24822932`).

use std::collections::BTreeMap;
use std::fs;
use std::io::BufWriter;
use std::path::Path;
use std::thread;
use std::time::Instant;

use crate::bigint::{BigRat, BigUint};
use crate::json::{write_json_compact, JsonValue};

#[derive(Clone, Debug)]
pub struct GridPt {
    pub a_num: u64,
    pub a_den: u64,
    pub w_num: u64,
    pub w_den: u64,
    pub r_num: u64,
    pub r_den: u64,
}

#[derive(Clone, Debug)]
pub struct GridData {
    pub n: usize,
    pub ctag: String,
    pub c_num: u64,
    pub c_den: u64,
    pub cb_num: u64,
    pub cb_den: u64,
    pub grid: Vec<GridPt>,
}

#[derive(Clone, Debug)]
pub enum CertKind {
    DirectW,
    SchurWJensen {
        u0_num: u64,
        u0_den: u64,
        s2_num: u64,
        s2_den: u64,
    },
}

#[derive(Clone, Debug)]
pub struct SchurWEntry {
    pub n: usize,
    pub r: usize, // r >= 1; r=1 is also used for direct_W_cert_r0 (H0 = 2 * H_val)
    pub w_lo: BigRat,
    pub h_val: BigRat,
    pub ctag: String,
    pub r_lo_num: u64,
    pub r_lo_den: u64,
    pub kind: CertKind,
}

#[inline]
fn q_f(x: f64) -> f64 {
    1.0 + 2.0 * x - x * x
}

#[inline]
fn w_f(x: f64) -> f64 {
    (x * x) / q_f(x)
}

#[inline]
fn q_rat(x: &BigRat) -> BigRat {
    BigRat::one()
        .add(&x.mul(&BigRat::from_int(2)))
        .sub(&x.mul(x))
}

#[inline]
fn w_rat(x: &BigRat) -> BigRat {
    x.mul(x).div(&q_rat(x))
}

#[inline]
fn jensen_alpha_rat(u0: &BigRat) -> BigRat {
    let q0 = q_rat(u0);
    q0.mul(&q0).div(&BigRat::one().add(u0))
}

#[inline]
fn jensen_beta_rat(u0: &BigRat) -> BigRat {
    let one_minus = BigRat::one().sub(u0);
    u0.pow(3).mul(&one_minus).div(&BigRat::one().add(u0))
}

pub fn check_grid_pt_exp(c_num: u64, c_den: u64, g: &GridPt) -> bool {
    if !(0 < g.a_num && g.a_num <= g.a_den && 0 < g.w_den && 0 < g.r_num && 0 < g.r_den) {
        return false;
    }
    let an = g.a_num as u128;
    let ad = g.a_den as u128;
    let wn = g.w_num as u128;
    let wd = g.w_den as u128;
    if an * an * wd + wn * an * an > wn * (ad * ad + 2 * an * ad) {
        return false;
    }
    let lhs = BigUint::from_u64(c_num)
        .pow(g.w_num as u32)
        .mul(&BigUint::from_u64(g.r_den).pow(g.w_den as u32));
    let rhs = BigUint::from_u64(g.r_num)
        .pow(g.w_den as u32)
        .mul(&BigUint::from_u64(c_den).pow(g.w_num as u32));
    lhs <= rhs
}

pub fn check_bot_grid_ok(
    n: usize,
    c_num: u64,
    c_den: u64,
    cb_num: u64,
    cb_den: u64,
    grid: &[GridPt],
) -> bool {
    if !(0 < c_den && c_den <= c_num && 0 < cb_num && 0 < cb_den && !grid.is_empty()) {
        return false;
    }
    if !grid.iter().all(|g| check_grid_pt_exp(c_num, c_den, g)) {
        return false;
    }
    for i in 0..(grid.len() - 1) {
        if (grid[i].a_num as u128) * (grid[i + 1].a_den as u128)
            >= (grid[i + 1].a_num as u128) * (grid[i].a_den as u128)
        {
            return false;
        }
    }
    let last = grid.last().unwrap();
    if last.a_num != last.a_den {
        return false;
    }
    let g0 = &grid[0];
    let n32 = n as u32;
    let cb_n_num = BigUint::from_u64(cb_num).pow(n32);
    let cb_n_den = BigUint::from_u64(cb_den).pow(n32);
    let lhs0 = cb_n_num
        .mul(&BigUint::from_u64(g0.a_num).pow(2))
        .mul(&BigUint::from_u64(g0.r_num).pow(n32));
    let rhs0 = cb_n_den
        .mul(&BigUint::from_u64(g0.a_den).pow(2))
        .mul(&BigUint::from_u64(g0.r_den).pow(n32));
    if lhs0 > rhs0 {
        return false;
    }
    for i in 0..(grid.len() - 1) {
        let gk = &grid[i];
        let gk1 = &grid[i + 1];
        let q_num = (gk.a_den as u128) * (gk.a_den as u128)
            + 2 * (gk.a_num as u128) * (gk.a_den as u128)
            - (gk.a_num as u128) * (gk.a_num as u128);
        let lhs = cb_n_num
            .mul(&BigUint::from_u64(gk1.a_num).pow(2))
            .mul(&BigUint::from_u64(gk1.r_num).pow(n32))
            .mul(&BigUint::from_u64(gk.a_den).pow(2 * n32));
        let rhs = cb_n_den
            .mul(&BigUint::from_u64(gk1.a_den).pow(2))
            .mul(&BigUint::from_u64(gk1.r_den).pow(n32))
            .mul(&BigUint::from_u128(q_num).pow(n32));
        if lhs > rhs {
            return false;
        }
    }
    true
}

pub fn check_r_lo_bound(c_num: u64, c_den: u64, r_lo_num: u64, r_lo_den: u64, w_lo: &BigRat) -> bool {
    let half = BigRat::from_i128(1, 2);
    if !(0 < r_lo_num && 0 < r_lo_den && *w_lo >= half) {
        return false;
    }
    let w_diff = w_lo.sub(&half);
    let wd_num = w_diff.num.to_u64().unwrap() as u32;
    let wd_den = w_diff.den.to_u64().unwrap() as u32;
    let lhs = BigUint::from_u64(r_lo_num)
        .pow(wd_den)
        .mul(&BigUint::from_u64(c_den).pow(wd_num));
    let rhs = BigUint::from_u64(c_num)
        .pow(wd_num)
        .mul(&BigUint::from_u64(r_lo_den).pow(wd_den));
    lhs <= rhs
}

pub fn check_direct_w_tail(
    n: usize,
    r: usize,
    w_lo: &BigRat,
    h_val: &BigRat,
    c_num: u64,
    c_den: u64,
    r_lo_num: u64,
    r_lo_den: u64,
    cb_num: u64,
    cb_den: u64,
) -> bool {
    let half = BigRat::from_i128(1, 2);
    if !(3 <= n && 1 <= r && r < n && *w_lo >= half && h_val.is_pos()) {
        return false;
    }
    if !(0 < c_den && c_den <= c_num && 0 < cb_num && 0 < cb_den) {
        return false;
    }
    if !check_r_lo_bound(c_num, c_den, r_lo_num, r_lo_den, w_lo) {
        return false;
    }
    let lhs = h_val
        .num
        .pow(2)
        .mul(&BigUint::from_u64(c_num).pow((r - 1) as u32))
        .mul(&w_lo.den.pow(2))
        .mul(&BigUint::from_u64(r_lo_den).pow(2))
        .mul(&BigUint::from_u64(cb_den).pow((2 * (n - r)) as u32));
    let rhs = w_lo
        .num
        .pow(2)
        .mul(&BigUint::from_u64(r_lo_num).pow(2))
        .mul(&BigUint::from_u64(cb_num).pow((2 * (n - r)) as u32))
        .mul(&h_val.den.pow(2))
        .mul(&BigUint::from_u64(c_den).pow((r - 1) as u32));
    lhs <= rhs
}

pub fn check_schur_w_jensen_tail(
    n: usize,
    r: usize,
    w_lo: &BigRat,
    h_val: &BigRat,
    u0_num: u64,
    u0_den: u64,
    s2_num: u64,
    s2_den: u64,
    c_num: u64,
    c_den: u64,
    r_lo_num: u64,
    r_lo_den: u64,
    cb_num: u64,
    cb_den: u64,
) -> bool {
    let half = BigRat::from_i128(1, 2);
    if !(3 <= n && 1 <= r && r < n && *w_lo >= half && h_val.is_pos()) {
        return false;
    }
    if !(0 < c_den && c_den <= c_num && 0 < u0_den && 3 * u0_num * u0_num <= u0_den * u0_den) {
        return false;
    }
    if !(0 < s2_num && 0 < s2_den && 0 < cb_num && 0 < cb_den) {
        return false;
    }
    let u0 = BigRat::from_i128(u0_num as i128, u0_den as i128);
    let s2_lo = BigRat::from_i128(s2_num as i128, s2_den as i128);
    let s2_max = BigRat::one()
        .add(&jensen_alpha_rat(&u0).mul(&w_lo.sub(&half)))
        .sub(&BigRat::from_int((n - 1) as i128).mul(&jensen_beta_rat(&u0)));
    if s2_lo > s2_max {
        return false;
    }
    if !check_r_lo_bound(c_num, c_den, r_lo_num, r_lo_den, w_lo) {
        return false;
    }
    let lhs = h_val
        .num
        .pow(2)
        .mul(&BigUint::from_u64(c_num).pow(r as u32))
        .mul(&BigUint::from_u64(s2_den).pow(2))
        .mul(&BigUint::from_u64(r_lo_den).pow(2))
        .mul(&BigUint::from_u64(cb_den).pow((2 * (n - 1 - r)) as u32));
    let rhs = BigUint::from_u64(s2_num)
        .pow(2)
        .mul(&BigUint::from_u64(r_lo_num).pow(2))
        .mul(&BigUint::from_u64(cb_num).pow((2 * (n - 1 - r)) as u32))
        .mul(&h_val.den.pow(2))
        .mul(&BigUint::from_u64(c_den).pow(r as u32));
    lhs <= rhs
}

pub fn build_grid_for_base(n: usize, ctag: &str, c_rat: &BigRat, target_g: usize) -> (GridData, f64) {
    let c_num = c_rat.num.to_u64().unwrap();
    let c_den = c_rat.den.to_u64().unwrap();
    let c_flt = c_rat.to_f64();
    let lam = c_flt.ln();
    let nf = n as f64;

    let mut cbot_true = f64::INFINITY;
    for i in 1..=8000 {
        let u = (i as f64) / 8000.0;
        let v = q_f(u) * u.powf(-2.0 / nf) * (-lam * w_f(u)).exp();
        if v < cbot_true {
            cbot_true = v;
        }
    }

    let mut lo = 0.85 * cbot_true;
    let mut hi = cbot_true;
    let mut best_pts: Option<Vec<f64>> = None;
    for _ in 0..36 {
        let mid = 0.5 * (lo + hi);
        let mut a_lo = 1e-6f64;
        let mut a_hi = 1.0f64;
        for _ in 0..40 {
            let am = 0.5 * (a_lo + a_hi);
            if am.powf(-2.0 / nf) * (-lam * w_f(am)).exp() >= mid {
                a_lo = am;
            } else {
                a_hi = am;
            }
        }
        let mut pts = vec![a_lo];
        let mut cur = a_lo;
        let mut ok = false;
        for _ in 0..(target_g - 1) {
            if q_f(cur) * (-lam * 0.5).exp() >= mid {
                pts.push(1.0);
                ok = true;
                break;
            }
            let mut x_lo = cur;
            let mut x_hi = 1.0f64;
            for _ in 0..40 {
                let xm = 0.5 * (x_lo + x_hi);
                if q_f(cur) * xm.powf(-2.0 / nf) * (-lam * w_f(xm)).exp() >= mid {
                    x_lo = xm;
                } else {
                    x_hi = xm;
                }
            }
            if x_lo <= cur + 1e-9 {
                break;
            }
            pts.push(x_lo);
            cur = x_lo;
            if cur >= 1.0 - 1e-9 {
                *pts.last_mut().unwrap() = 1.0;
                ok = true;
                break;
            }
        }
        if ok {
            lo = mid;
            best_pts = Some(pts);
        } else {
            hi = mid;
        }
    }
    let best_pts = best_pts.expect("failed to build adaptive grid");

    let a_scale = 4096i128;
    let m_inner = best_pts.len() - 1;
    let mut nums: Vec<i128> = Vec::with_capacity(m_inner);
    for idx in 0..m_inner {
        let max_allowed = a_scale - (m_inner - idx) as i128;
        let min_allowed = if let Some(&prev) = nums.last() { prev + 1 } else { 1 };
        let mut num = (best_pts[idx] * a_scale as f64).round() as i128;
        num = num.clamp(min_allowed, max_allowed);
        nums.push(num);
    }
    let mut a_rats: Vec<BigRat> = nums.into_iter().map(|num| BigRat::from_i128(num, a_scale)).collect();
    a_rats.push(BigRat::one());

    let mut grid: Vec<GridPt> = Vec::with_capacity(a_rats.len());
    let w_scale = 4000u64;
    let r_scale = 50000i128;
    for a_q in &a_rats {
        let (w_q, mut r_q) = if *c_rat == BigRat::one() {
            (BigRat::from_i128(1, 2), BigRat::one())
        } else {
            let w_q = if *a_q == BigRat::one() {
                BigRat::from_i128(1, 2)
            } else {
                let w_ex = w_rat(a_q);
                let ws = BigUint::from_u64(w_scale);
                let num_ceil = w_ex.num.mul(&ws).add(&w_ex.den).sub(&BigUint::one()).div_rem(&w_ex.den).0;
                BigRat::from_big(false, num_ceil, ws)
            };
            let r_approx = c_flt.powf(w_q.to_f64());
            let mut r_q = BigRat::from_i128((r_approx * r_scale as f64).ceil() as i128, r_scale);
            let wn = w_q.num.to_u64().unwrap() as u32;
            let wd = w_q.den.to_u64().unwrap() as u32;
            loop {
                let lhs = BigUint::from_u64(c_num)
                    .pow(wn)
                    .mul(&r_q.den.pow(wd));
                let rhs = r_q
                    .num
                    .pow(wd)
                    .mul(&BigUint::from_u64(c_den).pow(wn));
                if lhs <= rhs {
                    break;
                }
                r_q = r_q.add(&BigRat::from_i128(1, r_scale));
            }
            (w_q, r_q)
        };
        if r_q == BigRat::from_i128(1, 1) {
            r_q = BigRat::one();
        }
        grid.push(GridPt {
            a_num: a_q.num.to_u64().unwrap(),
            a_den: a_q.den.to_u64().unwrap(),
            w_num: w_q.num.to_u64().unwrap(),
            w_den: w_q.den.to_u64().unwrap(),
            r_num: r_q.num.to_u64().unwrap(),
            r_den: r_q.den.to_u64().unwrap(),
        });
    }

    let g0 = &grid[0];
    let a0_f = (g0.a_num as f64) / (g0.a_den as f64);
    let r0_f = (g0.r_num as f64) / (g0.r_den as f64);
    let mut cb_lim = (1.0 / (a0_f * a0_f)).powf(1.0 / nf) / r0_f;
    for i in 0..(grid.len() - 1) {
        let gk = &grid[i];
        let gk1 = &grid[i + 1];
        let ak = (gk.a_num as f64) / (gk.a_den as f64);
        let ak1 = (gk1.a_num as f64) / (gk1.a_den as f64);
        let rk1 = (gk1.r_num as f64) / (gk1.r_den as f64);
        let val = q_f(ak) / ak1.powf(2.0 / nf) / rk1;
        if val < cb_lim {
            cb_lim = val;
        }
    }
    let cb_scale = 50000i128;
    let mut cb_q = BigRat::from_i128((cb_lim * cb_scale as f64).floor() as i128, cb_scale);
    loop {
        let cbn = cb_q.num.to_u64().unwrap();
        let cbd = cb_q.den.to_u64().unwrap();
        if check_bot_grid_ok(n, c_num, c_den, cbn, cbd, &grid) {
            break;
        }
        cb_q = cb_q.sub(&BigRat::from_i128(1, cb_scale));
        assert!(cb_q.is_pos());
    }
    let gd = GridData {
        n,
        ctag: ctag.to_string(),
        c_num,
        c_den,
        cb_num: cb_q.num.to_u64().unwrap(),
        cb_den: cb_q.den.to_u64().unwrap(),
        grid,
    };
    (gd, cbot_true)
}

pub fn solve_r_lo(c_num: u64, c_den: u64, w_lo: &BigRat) -> (u64, u64) {
    if c_num == c_den {
        return (1, 1);
    }
    let w_diff = w_lo.sub(&BigRat::from_i128(1, 2));
    let r_approx = ((c_num as f64) / (c_den as f64)).powf(w_diff.to_f64());
    let r_scale = 10000i128;
    let mut r_q = BigRat::from_i128(((r_approx * r_scale as f64).floor() as i128).max(1), r_scale);
    loop {
        let rn = r_q.num.to_u64().unwrap();
        let rd = r_q.den.to_u64().unwrap();
        if check_r_lo_bound(c_num, c_den, rn, rd, w_lo) {
            return (rn, rd);
        }
        r_q = r_q.sub(&BigRat::from_i128(1, r_scale));
        assert!(r_q.is_pos());
    }
}

pub fn c_bases_for_n(n: usize) -> Vec<(String, BigRat)> {
    let copt = match n {
        17 => BigRat::from_i128(167, 100),
        18 => BigRat::from_i128(173, 100),
        19 => BigRat::from_i128(89, 50),
        20 => BigRat::from_i128(183, 100),
        _ => {
            // Find optimal c = k / 100 in [1.15, 2.00] maximizing C_bot(n, c) * c^(1.5) (mid W_lo = 2.0)
            let mut best_k = 150i128;
            let mut best_score = -1.0f64;
            for k in (115i128..=200).step_by(5) {
                let cr = BigRat::from_i128(k, 100);
                let (gd, _) = build_grid_for_base(n, "probe", &cr, 24);
                let cb = (gd.cb_num as f64) / (gd.cb_den as f64);
                let cf = (k as f64) / 100.0;
                // Score combines medium W_lo=2.0 and lower-rank exponential weighting
                let score = cf.powf(1.5) * cb.powf((n - 2) as f64);
                if score > best_score {
                    best_score = score;
                    best_k = k;
                }
            }
            BigRat::from_i128(best_k, 100)
        }
    };
    if n >= 17 {
        vec![
            ("c1".to_string(), BigRat::one()),
            ("copt".to_string(), copt),
            ("c115".to_string(), BigRat::from_i128(23, 20)),
            ("c125".to_string(), BigRat::from_i128(5, 4)),
            ("c138".to_string(), BigRat::from_i128(69, 50)),
            ("c150".to_string(), BigRat::from_i128(3, 2)),
            ("c200".to_string(), BigRat::from_i128(2, 1)),
            ("c225".to_string(), BigRat::from_i128(9, 4)),
            ("c260".to_string(), BigRat::from_i128(13, 5)),
            ("c300".to_string(), BigRat::from_i128(3, 1)),
            ("c350".to_string(), BigRat::from_i128(7, 2)),
            ("c400".to_string(), BigRat::from_i128(4, 1)),
        ]
    } else {
        vec![
            ("c1".to_string(), BigRat::one()),
            ("copt".to_string(), copt),
        ]
    }
}

pub fn w_lo_schedule(n: usize, include_sub_5_4: bool) -> Vec<BigRat> {
    let mut pts = Vec::new();
    let lim = BigRat::from_i128(n as i128, 2);
    let start_num = if include_sub_5_4 { 5 } else { 10 };
    for num in start_num..24 {
        let q = BigRat::from_i128(num, 8);
        if q < lim {
            pts.push(q);
        }
    }
    for num in 12..17 {
        let q = BigRat::from_i128(num, 4);
        if q < lim {
            pts.push(q);
        }
    }
    let mut cur = BigRat::from_i128(9, 2);
    while cur < lim {
        pts.push(cur.clone());
        cur = cur.add(&BigRat::from_i128(1, 2));
    }
    if n >= 17 {
        for num in 43..=66i128 {
            let q = BigRat::from_i128(num, 16);
            if q < lim {
                pts.push(q);
            }
        }
        pts.sort();
        pts.dedup();
    }
    pts
}

pub fn w_lo_schedule_with(n: usize, include_sub_5_4: bool, fine_w: bool) -> Vec<BigRat> {
    let mut pts = w_lo_schedule(n, include_sub_5_4);
    if fine_w {
        let lim = BigRat::from_i128(n as i128, 2);
        let (lo16, hi16) = if n >= 15 { (24i128, 88i128) } else { (16i128, 72i128) };
        for num in lo16..=hi16 {
            let q = BigRat::from_i128(num, 16);
            if q < lim {
                pts.push(q);
            }
        }
        pts.sort();
        pts.dedup();
    }
    pts
}

pub fn h_base_for_nr(n: usize, r: usize) -> BigRat {
    // Baseline global H(n, r) bounds from StagedCellsLow / RelationRankSchur / HTAB_GLOBAL
    let num_den = match (n, r) {
        (6, 1) => (50, 1),   // 2 * 50.5 <= 101 global H0
        (7, 1) => (78, 1),   // 2 * 78.5 <= 157
        (8, 1) => (114, 1),  // 2 * 114 = 228
        (9, 1) => (158, 1),  // 2 * 158 = 316
        (10, 1) => (208, 1), // 2 * 208 = 416
        (11, 1) => (265, 1), // 2 * 265 = 530
        (11, 2) => (3789, 20),
        (11, 3) => (2953, 20),
        (11, 4) => (2273, 20),
        (11, 5) => (1725, 20),
        (11, 6) => (1292, 20),
        (11, 7) => (956, 20),
        (12, 1) => (659, 2),
        (12, 2) => (2408, 10),
        (12, 3) => (1891, 10),
        (12, 4) => (1470, 10),
        (12, 5) => (1129, 10),
        (12, 6) => (856, 10),
        (12, 7) => (642, 10),
        (12, 8) => (477, 10),
        (13, 3) => (2390, 10),
        (13, 4) => (1869, 10),
        (13, 5) => (1446, 10),
        (13, 6) => (1107, 10),
        (13, 7) => (839, 10),
        (13, 8) => (629, 10),
        (14, 3) => (3367, 10),
        (14, 4) => (2651, 10),
        (14, 5) => (2068, 10),
        (14, 6) => (1598, 10),
        (14, 7) => (1222, 10),
        (14, 8) => (924, 10),
        (14, 9) => (692, 10),
        (15, 3) => (4232, 10),
        (15, 4) => (3268, 10),
        (15, 5) => (2509, 10),
        (15, 6) => (1915, 10),
        (15, 7) => (1452, 10),
        (15, 8) => (1093, 10),
        (16, 4) => (4018, 10),
        (16, 5) => (3127, 10),
        (16, 6) => (2422, 10),
        (16, 7) => (1865, 10),
        (16, 8) => (1427, 10),
        (17, 4) => (4863, 10),
        (17, 5) => (3832, 10),
        (17, 6) => (3006, 10),
        (17, 7) => (2347, 10),
        (17, 8) => (1822, 10),
        (17, 9) => (3519, 25),
        (18, 4) => (5808, 10),
        (18, 5) => (4627, 10),
        (18, 6) => (3671, 10),
        (18, 7) => (2900, 10),
        (18, 8) => (2281, 10),
        (18, 9) => (8931, 50),
        (19, 4) => (2747, 4),
        (19, 5) => (55229, 100),
        (19, 6) => (44261, 100),
        (19, 7) => (35347, 100),
        (19, 8) => (2811, 10),
        (19, 9) => (11127, 50),
        (20, 4) => (802, 1),
        (20, 5) => (65073, 100),
        (20, 6) => (10529, 20),
        (20, 7) => (2122, 5),
        (20, 8) => (6819, 20),
        (20, 9) => (13643, 50),
        _ => (0, 1),
    };
    BigRat::from_i128(num_den.0, num_den.1)
}

pub fn active_ranks_for_n(n: usize) -> Vec<usize> {
    match n {
        6..=10 => vec![1],
        11 => vec![1, 2, 3, 4, 5, 6, 7],
        12 => vec![1, 2, 3, 4, 5, 6, 7, 8],
        13 => vec![3, 4, 5, 6, 7, 8],
        14 => vec![3, 4, 5, 6, 7, 8, 9],
        15 => vec![4, 5, 6, 7, 8, 9],
        16 => vec![4, 5, 6, 7, 8, 9],
        _ => (4..=11).collect(),
    }
}

pub fn solve_for_nr_with_cap_fine(
    n: usize,
    r: usize,
    grids_for_n: &[GridData],
    include_sub_5_4: bool,
    jensen_w_cap: BigRat,
    emit_both_at_crossover: bool,
    fine_w: bool,
) -> Vec<SchurWEntry> {
    let h_base = h_base_for_nr(n, r);
    let half = BigRat::from_i128(1, 2);
    let mut entries = Vec::new();
    let five_half = BigRat::from_i128(5, 2);
    let five_q = BigRat::from_i128(5, 4);
    let elev_q = jensen_w_cap;

    for w_lo in w_lo_schedule_with(n, include_sub_5_4, fine_w) {
        let mut best_dir: Option<SchurWEntry> = None;
        for gd in grids_for_n {
            let (r_lo_num, r_lo_den) = solve_r_lo(gd.c_num, gd.c_den, &w_lo);
            let h_approx = w_lo.to_f64()
                * (r_lo_num as f64 / r_lo_den as f64)
                * (gd.c_num as f64 / gd.c_den as f64).powf(-0.5 * (r as f64 - 1.0))
                * (gd.cb_num as f64 / gd.cb_den as f64).powi((n - r) as i32);
            let h_scale: i128 = if h_approx >= 1000.0 { 20 } else { 100 };
            let mut h_q = BigRat::from_i128((h_approx * h_scale as f64).floor() as i128, h_scale);
            if !h_q.is_pos() {
                continue;
            }
            while !check_direct_w_tail(
                n,
                r,
                &w_lo,
                &h_q,
                gd.c_num,
                gd.c_den,
                r_lo_num,
                r_lo_den,
                gd.cb_num,
                gd.cb_den,
            ) {
                h_q = h_q.sub(&BigRat::from_i128(1, h_scale));
                if !h_q.is_pos() {
                    break;
                }
            }
            if h_q.is_pos() && best_dir.as_ref().map_or(true, |b| h_q > b.h_val) {
                best_dir = Some(SchurWEntry {
                    n,
                    r,
                    w_lo: w_lo.clone(),
                    h_val: h_q,
                    ctag: gd.ctag.clone(),
                    r_lo_num,
                    r_lo_den,
                    kind: CertKind::DirectW,
                });
            }
        }

        // Schur-W Jensen for r >= 2 (note r=1 is used for direct_W_cert_r0 where r=0 uses H_0 = 2*H_1)
        let mut best_jen: Option<SchurWEntry> = None;
        if r >= 2 && (include_sub_5_4 || w_lo >= five_q) && w_lo <= elev_q {
            let mut best_u0 = BigRat::from_i128(1, 64);
            let mut best_s2_val = BigRat::zero();
            let mut found_u0 = false;
            for k in 1..38i128 {
                let u0_q = BigRat::from_i128(k, 64);
                if 3 * k * k <= 64 * 64 {
                    let s2 = BigRat::one()
                        .add(&jensen_alpha_rat(&u0_q).mul(&w_lo.sub(&half)))
                        .sub(&BigRat::from_int((n - 1) as i128).mul(&jensen_beta_rat(&u0_q)));
                    if !found_u0 || s2 > best_s2_val {
                        best_s2_val = s2;
                        best_u0 = u0_q;
                        found_u0 = true;
                    }
                }
            }
            if found_u0 && best_s2_val.is_pos() {
                let s2_scale = 10000i128;
                let mut s2_lo = BigRat::from_i128((best_s2_val.to_f64() * s2_scale as f64).floor() as i128, s2_scale);
                while s2_lo > best_s2_val {
                    s2_lo = s2_lo.sub(&BigRat::from_i128(1, s2_scale));
                }
                if s2_lo.is_pos() {
                    let u0_num = best_u0.num.to_u64().unwrap();
                    let u0_den = best_u0.den.to_u64().unwrap();
                    let s2_num = s2_lo.num.to_u64().unwrap();
                    let s2_den = s2_lo.den.to_u64().unwrap();
                    for gd in grids_for_n {
                        let (r_lo_num, r_lo_den) = solve_r_lo(gd.c_num, gd.c_den, &w_lo);
                        let h_approx = s2_lo.to_f64()
                            * (r_lo_num as f64 / r_lo_den as f64)
                            * (gd.c_num as f64 / gd.c_den as f64).powf(-0.5 * (r as f64))
                            * (gd.cb_num as f64 / gd.cb_den as f64).powi((n - 1 - r) as i32);
                        let h_scale: i128 = if h_approx >= 1000.0 { 20 } else { 100 };
                        let mut h_q = BigRat::from_i128((h_approx * h_scale as f64).floor() as i128, h_scale);
                        if !h_q.is_pos() {
                            continue;
                        }
                        while !check_schur_w_jensen_tail(
                            n,
                            r,
                            &w_lo,
                            &h_q,
                            u0_num,
                            u0_den,
                            s2_num,
                            s2_den,
                            gd.c_num,
                            gd.c_den,
                            r_lo_num,
                            r_lo_den,
                            gd.cb_num,
                            gd.cb_den,
                        ) {
                            h_q = h_q.sub(&BigRat::from_i128(1, h_scale));
                            if !h_q.is_pos() {
                                break;
                            }
                        }
                        if h_q.is_pos() && best_jen.as_ref().map_or(true, |b| h_q > b.h_val) {
                            best_jen = Some(SchurWEntry {
                                n,
                                r,
                                w_lo: w_lo.clone(),
                                h_val: h_q,
                                ctag: gd.ctag.clone(),
                                r_lo_num,
                                r_lo_den,
                                kind: CertKind::SchurWJensen {
                                    u0_num,
                                    u0_den,
                                    s2_num,
                                    s2_den,
                                },
                            });
                        }
                    }
                }
            }
        }

        let h_dir = best_dir.as_ref().map(|e| &e.h_val);
        let h_jen = best_jen.as_ref().map(|e| &e.h_val);
        if emit_both_at_crossover {
            let best_h = match (h_dir, h_jen) {
                (Some(hd), Some(hj)) => if hd >= hj { hd } else { hj },
                (Some(hd), None) => hd,
                (None, Some(hj)) => hj,
                (None, None) => continue,
            };
            if *best_h > h_base {
                if h_jen.map_or(false, |hj| hj == best_h) {
                    entries.push(best_jen.unwrap());
                } else {
                    entries.push(best_dir.unwrap());
                }
            }
        } else {
            let emit_dir = h_dir.map_or(false, |hd| {
                w_lo >= five_half || (h_jen.map_or(true, |hj| hd >= hj) && *hd > h_base)
            });
            let emit_jen = h_jen.map_or(false, |hj| {
                w_lo <= elev_q && *hj > h_base && h_dir.map_or(true, |hd| hj > hd)
            });
            if emit_dir {
                if let Some(e) = best_dir {
                    entries.push(e);
                }
            } else if emit_jen {
                if let Some(e) = best_jen {
                    entries.push(e);
                }
            }
        }
    }
    entries
}

fn fmt_rat(q: &BigRat) -> String {
    if q.den.is_one() {
        format!("({} : ℚ)", q.signed_num_string())
    } else {
        format!("({} / {} : ℚ)", q.signed_num_string(), q.den)
    }
}

fn fmt_wtag(w: &BigRat) -> String {
    format!("w{}_{}", w.num, w.den)
}

pub fn emit_schur_w_lean(
    grids: &[GridData],
    entries: &[SchurWEntry],
    module_name: &str,
    desc: &str,
    emit_r0_wrappers: bool,
) -> String {
    let mut lines = Vec::new();
    lines.push("module".to_string());
    lines.push(String::new());
    lines.push("public import LonelyRunner.Sieve.SchurShapeW".to_string());
    lines.push(String::new());
    lines.push("@[expose] public section".to_string());
    lines.push(String::new());
    lines.push("/-!".to_string());
    lines.push(format!("# Kernel-Verified W-Parameterized Schur-Shape Certificates ({})", desc));
    lines.push(String::new());
    lines.push("Generated deterministically by `tools/wbounds` (`lr-wbounds schur-w`).".to_string());
    lines.push(String::new());
    lines.push("Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`".to_string());
    lines.push("(Zenodo `10.5281/zenodo.24822932`).".to_string());
    lines.push(String::new());
    lines.push("All theorems are verified purely in the Lean kernel (`by decide +kernel`), with".to_string());
    lines.push("zero `sorry`, zero `native_decide`, zero warnings, and strictly standard axioms".to_string());
    lines.push("`[propext, Classical.choice, Quot.sound]`.".to_string());
    lines.push("-/".to_string());
    lines.push(String::new());
    lines.push(format!("namespace {}", module_name));
    lines.push(String::new());
    lines.push("open scoped BigOperators".to_string());
    lines.push("open LonelyRunner.SchurShapeW".to_string());
    lines.push(String::new());
    lines.push("/-! ## §1  Pre-Verified 1D Exponential Grids (`checkBotGridOk`) -/".to_string());
    lines.push(String::new());
    lines.push("section Grids".to_string());
    lines.push(String::new());

    for gd in grids {
        let g_name = format!("botGrid_{}_{}", gd.n, gd.ctag);
        let ok_name = format!("botGridOk_{}_{}", gd.n, gd.ctag);
        let pts: Vec<String> = gd
            .grid
            .iter()
            .map(|g| {
                format!(
                    "⟨{}, {}, {}, {}, {}, {}⟩",
                    g.a_num, g.a_den, g.w_num, g.w_den, g.r_num, g.r_den
                )
            })
            .collect();
        lines.push(format!("def {} : List GridPt := [", g_name));
        lines.push(format!("    {}", pts.join(",\n    ")));
        lines.push("  ]".to_string());
        lines.push(String::new());
        lines.push(format!(
            "theorem {} : checkBotGridOk {} {} {} {} {} {} = true := by",
            ok_name, gd.n, gd.c_num, gd.c_den, gd.cb_num, gd.cb_den, g_name
        ));
        lines.push("  decide +kernel".to_string());
        lines.push(String::new());
    }
    lines.push("end Grids".to_string());
    lines.push(String::new());

    lines.push("/-! ## §2  Active `(n, r, W_lo)` Certificates (`directW_*` & `schurWJensen_*`) -/".to_string());
    lines.push(String::new());
    lines.push("section CertTheorems".to_string());
    lines.push(String::new());

    for e in entries {
        let wtag = fmt_wtag(&e.w_lo);
        let ok_name = format!("botGridOk_{}_{}", e.n, e.ctag);
        let w_str = fmt_rat(&e.w_lo);
        let h_str = fmt_rat(&e.h_val);
        match e.kind {
            CertKind::DirectW => {
                let thm = format!("directW_{}_r{}_{}", e.n, e.r, wtag);
                lines.push(format!("theorem {} :", thm));
                lines.push(format!("    ∀ (u : Fin {} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →", e.n));
                lines.push(format!("      ({} : ℝ) ≤ totalW u →", w_str));
                lines.push(format!(
                    "      ({} : ℝ) * (∏ i : Fin {}, u i) ^ ((2 : ℝ) / {}) ≤",
                    h_str, e.n, e.n
                ));
                lines.push(format!(
                    "        totalW u * ∏ j : Fin {}, shapeQ (u ⟨{} + j.1, by omega⟩) := by",
                    e.n - e.r,
                    e.r
                ));
                lines.push("  intro u hu0 hu hW".to_string());
                lines.push(format!(
                    "  exact direct_W_cert_of_grid (n := {}) (r := {}) (by omega) (by omega) (by omega)",
                    e.n, e.r
                ));
                lines.push(format!("    (W_lo := {}) (H_val := {})", w_str, h_str));
                lines.push(format!(
                    "    (R_lo_num := {}) (R_lo_den := {})",
                    e.r_lo_num, e.r_lo_den
                ));
                lines.push(format!("    {} (by decide +kernel) u hu0 hu hW", ok_name));
                lines.push(String::new());

                if emit_r0_wrappers && e.r == 1 {
                    let h0_rat = e.h_val.mul(&BigRat::from_int(2));
                    let h0_str = fmt_rat(&h0_rat);
                    let thm0 = format!("directW_{}_r0_{}", e.n, wtag);
                    lines.push(format!("theorem {} :", thm0));
                    lines.push(format!("    ∀ (u : Fin {} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →", e.n));
                    lines.push(format!("      ({} : ℝ) ≤ totalW u →", w_str));
                    lines.push(format!(
                        "      ({} : ℝ) * (∏ i : Fin {}, u i) ^ ((2 : ℝ) / {}) ≤",
                        h0_str, e.n, e.n
                    ));
                    lines.push(format!(
                        "        totalW u * ∏ i : Fin {}, shapeQ (u i) := by",
                        e.n
                    ));
                    lines.push("  intro u hu0 hu hW".to_string());
                    lines.push(format!("  have h1 := {} u hu0 hu hW", thm));
                    lines.push(format!("  have h2 := direct_W_r0_of_r1 (n := {}) (by omega) ({} : ℝ) u hu0 h1", e.n, h_str));
                    lines.push("  push_cast at h2 ⊢; linarith".to_string());
                    lines.push(String::new());
                }
            }
            CertKind::SchurWJensen {
                u0_num,
                u0_den,
                s2_num,
                s2_den,
            } => {
                let thm = format!("schurWJensen_{}_r{}_{}", e.n, e.r, wtag);
                lines.push(format!("theorem {} :", thm));
                lines.push(format!("    ∀ (u : Fin {} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →", e.n));
                lines.push(format!("      ({} : ℝ) ≤ totalW u →", w_str));
                lines.push(format!(
                    "      ({} : ℝ) * (∏ i : Fin {}, u i) ^ ((2 : ℝ) / {}) ≤",
                    h_str, e.n, e.n
                ));
                lines.push(format!(
                    "        (∑ i : Fin {}, u i ^ 2) * ∏ j : Fin {}, shapeQ (u ⟨{} + 1 + j.1, by omega⟩) := by",
                    e.n,
                    e.n - 1 - e.r,
                    e.r
                ));
                lines.push("  intro u hu0 hu hW".to_string());
                lines.push(format!(
                    "  exact schur_W_jensen_cert_of_grid (n := {}) (r := {}) (by omega) (by omega) (by omega)",
                    e.n, e.r
                ));
                lines.push(format!("    (W_lo := {}) (H_val := {})", w_str, h_str));
                lines.push(format!("    (u0Num := {}) (u0Den := {})", u0_num, u0_den));
                lines.push(format!("    (s2_lo_num := {}) (s2_lo_den := {})", s2_num, s2_den));
                lines.push(format!(
                    "    (R_lo_num := {}) (R_lo_den := {})",
                    e.r_lo_num, e.r_lo_den
                ));
                lines.push(format!("    {} (by decide +kernel) u hu0 hu hW", ok_name));
                lines.push(String::new());
            }
        }
    }

    lines.push("end CertTheorems".to_string());
    lines.push(String::new());
    lines.push("/-! ## §3  Structured Lookup Interface (`SchurWEntry`, `schurWTable`, `bestSchurWH`) -/".to_string());
    lines.push(String::new());
    lines.push("section LookupInterface".to_string());
    lines.push(String::new());
    lines.push("inductive SchurWKind".to_string());
    lines.push("  | directW".to_string());
    lines.push("  | schurWJensen".to_string());
    lines.push("  deriving DecidableEq, Repr".to_string());
    lines.push(String::new());
    lines.push("structure SchurWEntry where".to_string());
    lines.push("  n : ℕ".to_string());
    lines.push("  r : ℕ".to_string());
    lines.push("  W_lo : ℚ".to_string());
    lines.push("  H_val : ℚ".to_string());
    lines.push("  kind : SchurWKind".to_string());
    lines.push("  deriving DecidableEq, Repr".to_string());
    lines.push(String::new());
    lines.push("def schurWTable : List SchurWEntry := [".to_string());
    let mut rows = Vec::new();
    for e in entries {
        match e.kind {
            CertKind::DirectW => {
                if emit_r0_wrappers && e.r == 1 {
                    let h0_rat = e.h_val.mul(&BigRat::from_int(2));
                    rows.push(format!(
                        "    ⟨{}, 0, {}, {}, .directW⟩",
                        e.n,
                        fmt_rat(&e.w_lo),
                        fmt_rat(&h0_rat)
                    ));
                } else {
                    rows.push(format!(
                        "    ⟨{}, {}, {}, {}, .directW⟩",
                        e.n,
                        e.r,
                        fmt_rat(&e.w_lo),
                        fmt_rat(&e.h_val)
                    ));
                }
            }
            CertKind::SchurWJensen { .. } => {
                rows.push(format!(
                    "    ⟨{}, {}, {}, {}, .schurWJensen⟩",
                    e.n,
                    e.r,
                    fmt_rat(&e.w_lo),
                    fmt_rat(&e.h_val)
                ));
            }
        }
    }
    lines.push(rows.join(",\n"));
    lines.push("  ]".to_string());
    lines.push(String::new());
    lines.push("def bestSchurWEntry (n r : ℕ) (W_lo : ℚ) : Option SchurWEntry :=".to_string());
    lines.push("  (schurWTable.filter (fun e => decide (e.n = n ∧ e.r = r ∧ e.W_lo ≤ W_lo))).foldl".to_string());
    lines.push("    (fun acc e => match acc with | none => some e | some b => if b.H_val ≤ e.H_val then some e else some b)".to_string());
    lines.push("    none".to_string());
    lines.push(String::new());
    lines.push("def bestSchurWH (n r : ℕ) (W_lo : ℚ) : ℚ :=".to_string());
    lines.push("  match bestSchurWEntry n r W_lo with".to_string());
    lines.push("  | none => 0".to_string());
    lines.push("  | some e => e.H_val".to_string());
    lines.push(String::new());
    lines.push("end LookupInterface".to_string());
    lines.push(String::new());
    lines.push(format!("end {}", module_name));
    lines.push(String::new());
    lines.join("\n")
}

pub fn run_cli(args: &[String]) {
    let mut ns = Vec::new();
    let mut workers = 6usize;
    let mut emit_lean_path: Option<String> = None;
    let mut out_json_path: Option<String> = None;
    let mut module_name = "LonelyRunner.SchurShapeWCertsLow".to_string();
    let mut include_sub_5_4 = true;
    let mut emit_r0 = true;
    let mut fine_w = false;
    let mut target_g_override: Option<usize> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--n" => {
                i += 1;
                while i < args.len() && !args[i].starts_with("--") {
                    ns.push(args[i].parse().unwrap());
                    i += 1;
                }
            }
            "--workers" => {
                workers = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--emit-lean" => {
                emit_lean_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--out-json" => {
                out_json_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--module" => {
                module_name = args[i + 1].clone();
                i += 2;
            }
            "--fine-w" => {
                fine_w = true;
                i += 1;
            }
            "--target-g" => {
                target_g_override = Some(args[i + 1].parse().unwrap());
                i += 2;
            }
            "--no-sub-5-4" => {
                include_sub_5_4 = false;
                i += 1;
            }
            "--no-r0" => {
                emit_r0 = false;
                i += 1;
            }
            other => panic!("Unknown arg for schur-w: {}", other),
        }
    }
    if ns.is_empty() {
        ns = (6..=16).collect();
    }

    let t0 = Instant::now();
    let mut grid_tasks = Vec::new();
    let mut c_bases_map: BTreeMap<usize, Vec<(String, BigRat)>> = BTreeMap::new();
    for &n in &ns {
        let cb = c_bases_for_n(n);
        for (tag, cr) in &cb {
            grid_tasks.push((n, tag.clone(), cr.clone()));
        }
        c_bases_map.insert(n, cb);
    }

    let w = workers.max(1).min(grid_tasks.len().max(1));
    let mut grid_res: Vec<Option<GridData>> = vec![None; grid_tasks.len()];
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let gmux = std::sync::Mutex::new(&mut grid_res);
    thread::scope(|s| {
        for _ in 0..w {
            s.spawn(|| loop {
                let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= grid_tasks.len() {
                    break;
                }
                let (n, ref tag, ref cr) = grid_tasks[idx];
                let target_g = target_g_override.unwrap_or_else(|| if n >= 17 { 48 } else { 24 });
                let (gd, _) = build_grid_for_base(n, tag, cr, target_g);
                assert!(check_bot_grid_ok(
                    gd.n, gd.c_num, gd.c_den, gd.cb_num, gd.cb_den, &gd.grid
                ));
                gmux.lock().unwrap()[idx] = Some(gd);
            });
        }
    });
    let mut grids_by_n: BTreeMap<usize, Vec<GridData>> = BTreeMap::new();
    let mut all_grids = Vec::new();
    for gd in grid_res.into_iter().flatten() {
        grids_by_n.entry(gd.n).or_default().push(gd.clone());
        all_grids.push(gd);
    }

    let mut nr_tasks = Vec::new();
    for &n in &ns {
        for r in active_ranks_for_n(n) {
            nr_tasks.push((n, r));
        }
    }
    let mut nr_res: Vec<Option<Vec<SchurWEntry>>> = vec![None; nr_tasks.len()];
    let next_nr = std::sync::atomic::AtomicUsize::new(0);
    let nmux = std::sync::Mutex::new(&mut nr_res);
    thread::scope(|s| {
        for _ in 0..w {
            s.spawn(|| loop {
                let idx = next_nr.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= nr_tasks.len() {
                    break;
                }
                let (n, r) = nr_tasks[idx];
                let ents = if n >= 17 {
                    solve_for_nr_with_cap_fine(
                        n,
                        r,
                        &grids_by_n[&n],
                        include_sub_5_4,
                        BigRat::from_i128(6, 1),
                        true,
                        fine_w,
                    )
                } else {
                    solve_for_nr_with_cap_fine(
                        n,
                        r,
                        &grids_by_n[&n],
                        include_sub_5_4,
                        BigRat::from_i128(11, 4),
                        false,
                        fine_w,
                    )
                };
                nmux.lock().unwrap()[idx] = Some(ents);
            });
        }
    });
    let all_entries: Vec<SchurWEntry> = nr_res.into_iter().flatten().flatten().collect();
    let n_dir = all_entries.iter().filter(|e| matches!(e.kind, CertKind::DirectW)).count();
    let n_jen = all_entries.len() - n_dir;
    eprintln!(
        "[schur-w] Computed & verified {} certs ({} directW, {} schurWJensen) across n={:?} in {:.4}s (workers={})",
        all_entries.len(),
        n_dir,
        n_jen,
        ns,
        t0.elapsed().as_secs_f64(),
        workers
    );

    if let Some(ref out_path) = emit_lean_path {
        let desc = format!("n = {}..{}", ns.iter().min().unwrap(), ns.iter().max().unwrap());
        let src = emit_schur_w_lean(&all_grids, &all_entries, &module_name, &desc, emit_r0);
        let lines = src.lines().count();
        fs::write(out_path, src).unwrap();
        eprintln!("[schur-w] Wrote {} ({} lines)", out_path, lines);
    }

    if let Some(ref json_path) = out_json_path {
        let mut ents_j = Vec::with_capacity(all_entries.len());
        for e in &all_entries {
            let (out_r, out_h) = if emit_r0 && e.r == 1 && matches!(e.kind, CertKind::DirectW) {
                (0usize, e.h_val.mul(&BigRat::from_int(2)))
            } else {
                (e.r, e.h_val.clone())
            };
            ents_j.push(JsonValue::Object(vec![
                ("n".into(), JsonValue::Int(e.n as i128)),
                ("r".into(), JsonValue::Int(out_r as i128)),
                (
                    "w_lo".into(),
                    JsonValue::Array(vec![
                        JsonValue::RawNum(e.w_lo.signed_num_string()),
                        JsonValue::RawNum(e.w_lo.den.to_string()),
                    ]),
                ),
                (
                    "h_val".into(),
                    JsonValue::Array(vec![
                        JsonValue::RawNum(out_h.signed_num_string()),
                        JsonValue::RawNum(out_h.den.to_string()),
                    ]),
                ),
            ]));
        }
        let root = JsonValue::Object(vec![("entries".into(), JsonValue::Array(ents_j))]);
        if let Some(parent) = Path::new(json_path).parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).unwrap();
            }
        }
        let f = fs::File::create(json_path).unwrap();
        let mut bw = BufWriter::new(f);
        write_json_compact(&mut bw, &root).unwrap();
        eprintln!("[schur-w] Wrote {}", json_path);
    }
}
