//! Exact BigRat generalized-metric (`Mix70_100` & `Mix70_50`) Stage-2 W-sliced PB -> PD
//! + PddWaste + Dmax builder, verifier, and Lean 4 emitter (`BudgetTablesWLin*`, `StagedCellsWLin*`).
//!
//! Implements Breakthrough #2 (`Q_max = 10/7`, `w_max = 7/10`, two-sided `λ < 0` `H_W` dual,
//! `W_lo`/`u_0 = 1` `R++` split) with 100% exact `BigRat`/`BigUint` verification.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::io::BufWriter;
use std::path::Path;
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

use crate::bigint::{BigRat, BigUint};
use crate::json::{parse_json, write_json_compact, JsonValue};
use crate::metric::Metric;
use crate::rpp_w::{
    compute_slice_metric, emit_budget_tables_wlin_lean, emit_rpp_wlin_extra_slices_section,
    parse_budget_wlin_intervals, Q128, RppRow,
};
use crate::sc_caps::g_full;
use crate::schur_w::{
    build_two_sided_grids_for_n, check_two_sided_entry_tail, check_two_sided_grid_ok,
    solve_two_sided_best, CertKindTwoSided, GridDataTwoSided, SchurWTwoSidedEntry,
};
use crate::staged_w::{
    base_lcm, build_rat_log_cert_big, check_cell_final, check_dvd_facs, check_rat_log_cert,
    effective_j_for_cell, evaluate_cell_exact, exact_d_max_table, factorize_d, flag_c_q,
    flag_fdelta_q_with, flag_k_big, flag_tau_big, forced_dn, knapsack_prime_list,
    max_surviving_prod_dp, parse_sc_caps_lean, pdd_bonus_list, pmin_lists_for_n, q_to_big,
    verify_log_bound_cert_sub, CellRecord, CellSpec, EH_DEN_RED, EH_NUM_RED,
};

// ==============================================================================
// 1. Generalized Q_max Primitives (T3w, rankPrefPowN, Dmax, PddWaste)
// ==============================================================================

#[inline]
pub fn t3w_ok_q_qmax(
    q_max: Q128,
    n: usize,
    j: usize,
    k: usize,
    a: usize,
    shift_den: usize,
) -> bool {
    if k >= n {
        return false;
    }
    let sd = shift_den as i128;
    let num = sd * (j as i128) + (a as i128);
    let den_num = sd * ((n + 1) as i128) - num;
    if den_num <= 2 * sd {
        return false;
    }
    // r = num / ((n + 1) * den_num), rhs = (n - k) / ((k + 1) * (n + 1))
    // Q_max * r^2 <= rhs^2  <=>  q_max.num * num^2 * (k + 1)^2 <= q_max.den * (n - k)^2 * den_num^2
    let kp1 = (k + 1) as i128;
    let nmk = (n - k) as i128;
    let lhs = (q_max.num as u128)
        .saturating_mul((num as u128) * (num as u128))
        .saturating_mul((kp1 as u128) * (kp1 as u128));
    let rhs = (q_max.den as u128)
        .saturating_mul((nmk as u128) * (nmk as u128))
        .saturating_mul((den_num as u128) * (den_num as u128));
    lhs <= rhs
}

pub fn rank_pref_pow_n_rat_qmax(
    q_max: &BigRat,
    n: usize,
    k: usize,
    mn: &BigRat,
    is_sharp: bool,
    r: usize,
    lam: &BigRat,
) -> BigRat {
    let e = n - k;
    let lam_n = lam.pow(n as u32);
    let e_big = BigUint::from_u64(e as u64);
    let e_pow_n = BigRat::from_big(false, e_big.pow(n as u32), BigUint::one());
    let e_pow_k = BigRat::from_big(false, e_big.pow(k as u32), BigUint::one());
    let am = if r == 0 {
        lam_n.div(&q_max.pow((n - 1) as u32).mul(&e_pow_n))
    } else {
        lam_n.mul(&q_max.pow(r as u32)).div(&e_pow_n)
    };
    if !is_sharp {
        return am;
    }
    let sh = if r == 0 {
        lam_n
            .mul(&mn.pow((e - 1) as u32))
            .div(&q_max.pow(k as u32).mul(&e_pow_k))
    } else {
        let a = r.min(e);
        lam_n
            .mul(&q_max.pow((e + r - a) as u32))
            .mul(&mn.pow((e - a) as u32))
            .div(&e_pow_k)
    };
    if sh < am { sh } else { am }
}

pub fn max_cell_pref_pow_n_rat_qmax(
    q_max: &BigRat,
    n: usize,
    k: usize,
    mn: &BigRat,
    is_sharp: bool,
    lam_list: &[(usize, BigRat)],
) -> BigRat {
    let mut acc = BigRat::zero();
    for (r, lam) in lam_list {
        let v = rank_pref_pow_n_rat_qmax(q_max, n, k, mn, is_sharp, *r, lam);
        if v > acc {
            acc = v;
        }
    }
    acc
}

pub fn log_rank_pref_pow_n_float_qmax(
    log_q: f64,
    n: usize,
    k: usize,
    m_val_f: f64,
    is_sharp: bool,
    r: usize,
    log_lam: f64,
) -> f64 {
    let e = (n - k) as f64;
    let loge = e.ln();
    let log_m = m_val_f.ln();
    let nf = n as f64;
    let kf = k as f64;
    if r == 0 {
        let am = nf * log_lam - (nf - 1.0) * log_q - nf * loge;
        if is_sharp {
            let sh = nf * log_lam + (e - 1.0) * log_m - kf * (log_q + loge);
            sh.min(am)
        } else {
            am
        }
    } else {
        let rf = r as f64;
        let am = nf * log_lam + rf * log_q - nf * loge;
        if is_sharp {
            let a = r.min(n - k) as f64;
            let sh = nf * log_lam + (e + rf - a) * log_q + (e - a) * log_m - kf * loge;
            sh.min(am)
        } else {
            am
        }
    }
}

pub fn max_cell_log_pref_pow_n_float_qmax(
    log_q: f64,
    n: usize,
    k: usize,
    m_val_f: f64,
    is_sharp: bool,
    log_lam_map: &BTreeMap<usize, f64>,
) -> f64 {
    log_lam_map
        .iter()
        .map(|(&r, &ll)| log_rank_pref_pow_n_float_qmax(log_q, n, k, m_val_f, is_sharp, r, ll))
        .fold(f64::NEG_INFINITY, f64::max)
}

#[derive(Clone, Debug)]
pub struct LinDmaxWitness {
    pub j: usize,
    pub k: usize,
    pub a: usize,
    pub dmax: u64,
    pub f_q: BigRat,
    pub eta_sq: BigRat,
    pub u_cert: (u32, u32, BigRat),
}

#[derive(Clone, Debug)]
pub struct LinPdWitness {
    pub j: usize,
    pub k: usize,
    pub a: usize,
    pub g_p: BigRat,
    pub u_cert: (u32, u32, BigRat),
    pub pd_cert: (u32, u32, u64, u64),
}

// ==============================================================================
// 1b. Certified HKZ-3 (`γ₃³ = 2`) Integer-Scaled Pooling Engine (`1 <= L <= 16`)
// ==============================================================================

pub const HKZ3_SCALE: u64 = 100_000_000;

/// Exact certified upper bounds `(C_num, C_den)` satisfying `hkz3BlockConst L <= C_num / C_den`
/// for `1 <= L <= 16`, matching `Hkz3Pooling.hkz3CertC14` (`1..14`) and `GenumCapsExtra.hkz3CertC16`.
pub fn hkz3_cert_c16(l: usize) -> (u128, u64) {
    match l {
        1 => (1, 1),
        2 => (49, 12),
        3 => (35_823, 1_250),
        4 => (738_717, 2_500),
        5 => (1_028_879, 250),
        6 => (749_338_867, 10_000),
        7 => (1_737_500, 1),
        8 => (50_767_708, 1),
        9 => (1_852_559_191, 1),
        10 => (84_149_659_974, 1),
        11 => (4_746_203_859_144, 1),
        12 => (332_274_225_323_762, 1),
        13 => (28_875_843_235_296_767, 1),
        14 => (3_117_595_285_750_683_081, 1),
        15 => (418_587_598_521_110_169_008u128, 1),
        16 => (69_978_243_607_628_398_543_942u128, 1),
        _ => panic!("hkz3_cert_c16 out of range L={}", l),
    }
}

#[derive(Clone, Debug)]
pub struct Hkz3PoolCert {
    pub fs_nat: Vec<u64>,
    pub ps_nat: Vec<BigUint>,
}

#[derive(Clone, Debug)]
pub struct LinCellRecord {
    pub cell: CellRecord,
    pub hkz3: Option<Hkz3PoolCert>,
}

pub fn hkz3_p_last_rat(m: usize, ps_nat: &[BigUint]) -> BigRat {
    let scale_pow = BigUint::from_u64(HKZ3_SCALE).pow(m as u32);
    BigRat::from_big(false, ps_nat[m - 1].clone(), scale_pow)
}

pub fn check_pool_hkz3_nat(fs_nat: &[u64], ps_nat: &[BigUint]) -> bool {
    let m = fs_nat.len();
    if m == 0 || m > 16 || ps_nat.len() != m {
        return false;
    }
    for j in 0..m {
        let prev_f = if j == 0 { 0 } else { fs_nat[j - 1] };
        if fs_nat[j] <= prev_f || ps_nat[j].is_zero() {
            return false;
        }
    }
    for b in 0..m {
        for a in 0..=b {
            let l = b - a + 1;
            let (c_num_u, c_den_u) = hkz3_cert_c16(l);
            let prev_f = if a == 0 { 0 } else { fs_nat[a - 1] };
            let df = BigUint::from_u64(fs_nat[b] - prev_f).pow(l as u32);
            let prev_p = if a == 0 {
                BigUint::one()
            } else {
                ps_nat[a - 1].clone()
            };
            let lhs = ps_nat[b].mul(&BigUint::from_u128(c_num_u));
            let rhs = prev_p.mul(&df).mul_u64(c_den_u);
            if lhs > rhs {
                return false;
            }
        }
    }
    true
}

/// Compute the sound PAV lower envelope `G <= F` with geometric ratio `1 / 0.793` (`793/1000`),
/// guaranteeing `0 < G_0 < G_1 < ... < G_{m-1}` and `G_j <= F_j` everywhere (eliminating
/// flat/clamped prefix collapses in `checkPoolHKZ3Nat` while capturing full HKZ-3 gains).
fn pav_geom_793_f64(fs_in: &[f64]) -> Vec<f64> {
    let m = fs_in.len();
    let mut f = fs_in.to_vec();
    for j in (0..m.saturating_sub(1)).rev() {
        if f[j + 1] < f[j] {
            f[j] = f[j + 1];
        }
    }
    let r = 1000.0f64 / 793.0f64;
    let w: Vec<f64> = (0..m).map(|i| r.powi(i as i32)).collect();
    let mut blocks: Vec<(f64, f64, usize, usize)> = Vec::with_capacity(m);
    for j in 0..m {
        let db = if j > 0 { f[j] - f[j - 1] } else { f[j] };
        blocks.push((db, w[j], j, j));
        while blocks.len() >= 2 {
            let len = blocks.len();
            if blocks[len - 2].0 / blocks[len - 2].1 > blocks[len - 1].0 / blocks[len - 1].1 {
                let b2 = blocks.pop().unwrap();
                let b1 = blocks.pop().unwrap();
                blocks.push((b1.0 + b2.0, b1.1 + b2.1, b1.2, b2.3));
            } else {
                break;
            }
        }
    }
    let mut g = Vec::with_capacity(m);
    let mut acc = 0.0f64;
    for &(db, sw, s, e) in &blocks {
        let y = db / sw;
        for i in s..=e {
            acc += y * w[i];
            g.push(acc);
        }
    }
    g
}

fn hkz3_dp_nat_from_fs_nat(fs_nat: Vec<u64>) -> Hkz3PoolCert {
    let m = fs_nat.len();
    let mut ps_nat: Vec<BigUint> = Vec::with_capacity(m);
    for b in 0..m {
        let mut best: Option<BigUint> = None;
        for a in 0..=b {
            let l = b - a + 1;
            let (c_num_u, c_den_u) = hkz3_cert_c16(l);
            let prev_f = if a == 0 { 0 } else { fs_nat[a - 1] };
            let df = BigUint::from_u64(fs_nat[b] - prev_f).pow(l as u32);
            let prev_p = if a == 0 {
                BigUint::one()
            } else {
                ps_nat[a - 1].clone()
            };
            let num = prev_p.mul(&df).mul_u64(c_den_u);
            let cand = num.div_rem(&BigUint::from_u128(c_num_u)).0;
            best = Some(match best {
                None => cand,
                Some(cur) => if cand < cur { cand } else { cur },
            });
        }
        let pb = best.unwrap();
        assert!(!pb.is_zero(), "ps_nat[{}] == 0", b);
        ps_nat.push(pb);
    }
    assert!(check_pool_hkz3_nat(&fs_nat, &ps_nat));
    Hkz3PoolCert { fs_nat, ps_nat }
}

pub fn hkz3_dp_nat(fs: &[BigRat]) -> Hkz3PoolCert {
    let m = fs.len();
    assert!(m >= 1 && m <= 16, "hkz3_dp_nat requires 1 <= m <= 16, got {}", m);
    let scale_rat = BigRat::from_int(HKZ3_SCALE as i128);
    let fs_raw_cap: Vec<u64> = fs
        .iter()
        .map(|f| f.mul(&scale_rat).floor_nonneg().to_u64().expect("fs_nat fits in u64"))
        .collect();

    // Candidate 1: sound PAV(0.793) lower envelope clamped to `<= fs_raw_cap`
    let fs_f: Vec<f64> = fs.iter().map(|f| f.to_f64()).collect();
    let g_pav = pav_geom_793_f64(&fs_f);
    let mut fs_nat_pav: Vec<u64> = (0..m)
        .map(|j| {
            let v = (g_pav[j] * (HKZ3_SCALE as f64)).floor().max(1.0) as u64;
            v.min(fs_raw_cap[j])
        })
        .collect();
    for j in (0..m - 1).rev() {
        if fs_nat_pav[j] >= fs_nat_pav[j + 1] {
            assert!(fs_nat_pav[j + 1] > 0, "fs_nat_pav underflow at j={}", j);
            fs_nat_pav[j] = fs_nat_pav[j + 1] - 1;
        }
    }
    assert!(fs_nat_pav[0] > 0);
    for j in 0..m {
        assert!(BigRat::from_i128(fs_nat_pav[j] as i128, HKZ3_SCALE as i128) <= fs[j]);
    }
    let cert_pav = hkz3_dp_nat_from_fs_nat(fs_nat_pav);

    // Candidate 2: raw floored `fs_raw_cap` (if strictly increasing); keep whichever yields higher `ps_nat[m-1]`
    let mut fs_nat_raw = fs_raw_cap.clone();
    let mut raw_ok = true;
    for j in (0..m - 1).rev() {
        if fs_nat_raw[j] >= fs_nat_raw[j + 1] {
            if fs_nat_raw[j + 1] <= 1 {
                raw_ok = false;
                break;
            }
            fs_nat_raw[j] = fs_nat_raw[j + 1] - 1;
        }
    }
    if raw_ok && fs_nat_raw[0] > 0 {
        let cert_raw = hkz3_dp_nat_from_fs_nat(fs_nat_raw);
        if cert_raw.ps_nat[m - 1] > cert_pav.ps_nat[m - 1] {
            return cert_raw;
        }
    }
    cert_pav
}

pub fn check_lin_cell_final(n: usize, rec: &LinCellRecord, b_scen: &BigRat) -> bool {
    let c = &rec.cell;
    match &rec.hkz3 {
        None => check_cell_final(n, c.r, c.m, &c.x, &c.fs, &c.ds, &c.b_prime, b_scen, &c.cert),
        Some(h) => {
            if c.fs.len() != c.m || h.fs_nat.len() != c.m || h.ps_nat.len() != c.m || c.b_prime > *b_scen {
                return false;
            }
            for j in 0..c.m {
                if BigRat::from_i128(h.fs_nat[j] as i128, HKZ3_SCALE as i128) > c.fs[j] {
                    return false;
                }
            }
            if !check_pool_hkz3_nat(&h.fs_nat, &h.ps_nat) {
                return false;
            }
            let p_last = hkz3_p_last_rat(c.m, &h.ps_nat);
            let mut prod_c = BigRat::one();
            for j in 1..=c.m {
                prod_c = prod_c.mul(&q_to_big(flag_c_q(n, j)));
            }
            let gamma = p_last.div(&prod_c);
            let ratio = c
                .x
                .mul(&flag_tau_big(n, c.r))
                .div(&gamma)
                .div(&BigRat::from_int((4 * n * n) as i128))
                .div(&flag_k_big(n));
            check_rat_log_cert(n, &ratio, &c.b_prime, &c.cert)
        }
    }
}

pub fn evaluate_cell_exact_lin(
    n: usize,
    spec: &CellSpec,
    avec: &[usize],
    shift_den: usize,
    use_hkz3: bool,
) -> LinCellRecord {
    if !use_hkz3 {
        return LinCellRecord {
            cell: evaluate_cell_exact(n, spec, avec, shift_den),
            hkz3: None,
        };
    }
    let m = n - 1 - spec.r;
    let x = BigRat::from_int((4 * n * n * spec.d_cell) as i128).div(&spec.h_r);
    let mut fs = Vec::with_capacity(m);
    let mut shifts_used = Vec::with_capacity(m);
    for j in 1..=m {
        let je = effective_j_for_cell(n, spec.r, spec.a_supp, j);
        let a_j = avec.get(je - 1).copied().unwrap_or(0);
        fs.push(q_to_big(flag_fdelta_q_with(n, je, a_j, shift_den)));
        shifts_used.push(a_j);
    }
    if spec.last_f_floor.is_pos() && !fs.is_empty() && fs[m - 1] < spec.last_f_floor {
        fs[m - 1] = spec.last_f_floor.clone();
    }
    let hkz3 = hkz3_dp_nat(&fs);
    let p_last = hkz3_p_last_rat(m, &hkz3.ps_nat);
    let mut prod_c = BigRat::one();
    for j in 1..=m {
        prod_c = prod_c.mul(&q_to_big(flag_c_q(n, j)));
    }
    let gamma = p_last.div(&prod_c);
    let ratio = x
        .mul(&flag_tau_big(n, spec.r))
        .div(&gamma)
        .div(&BigRat::from_int((4 * n * n) as i128))
        .div(&flag_k_big(n));
    let (b_prime, cert) = build_rat_log_cert_big(n, &ratio, 20, 512);
    let rec = LinCellRecord {
        cell: CellRecord {
            r: spec.r,
            a_supp: spec.a_supp,
            d_cell: spec.d_cell,
            h_r: spec.h_r.clone(),
            m,
            x,
            shifts_used,
            fs,
            ds: Vec::new(),
            gamma,
            cell_ratio: ratio,
            b_prime: b_prime.clone(),
            cert,
        },
        hkz3: Some(hkz3),
    };
    assert!(check_lin_cell_final(n, &rec, &b_prime));
    rec
}

pub fn compute_lam_map_from_lin_cells(cells: &[LinCellRecord]) -> Vec<(usize, BigRat)> {
    let mut by_r: BTreeMap<usize, BigRat> = BTreeMap::new();
    for rec in cells {
        let c = &rec.cell;
        if c.r == 0 {
            assert_eq!(c.d_cell, 1);
        }
        let prod_lo = match &rec.hkz3 {
            None => {
                let mut pds = BigRat::one();
                for d in &c.ds {
                    assert!(d.is_pos());
                    pds = pds.mul(d);
                }
                pds
            }
            Some(h) => hkz3_p_last_rat(c.m, &h.ps_nat),
        };
        let ratio = BigRat::from_int(c.d_cell as i128).div(&prod_lo);
        by_r.entry(c.r)
            .and_modify(|cur| {
                if ratio > *cur {
                    *cur = ratio.clone();
                }
            })
            .or_insert(ratio);
    }
    let hi_mul = BigRat::from_i128(1_000_001, 1_000_000);
    by_r.into_iter()
        .map(|(r, raw)| {
            let lam_r = BigRat::simplest_in_interval(&raw, &raw.mul(&hi_mul));
            assert!(raw <= lam_r);
            (r, lam_r)
        })
        .collect()
}

pub fn check_lin_cell_lambda(lam_list: &[(usize, BigRat)], cells: &[LinCellRecord]) -> bool {
    let lam_map: HashMap<usize, &BigRat> = lam_list.iter().map(|(r, q)| (*r, q)).collect();
    for rec in cells {
        let c = &rec.cell;
        if c.d_cell == 0 || (c.r == 0 && c.d_cell != 1) {
            return false;
        }
        let Some(&lam_r) = lam_map.get(&c.r) else {
            return false;
        };
        let prod_lo = match &rec.hkz3 {
            None => {
                if c.ds.len() != c.m {
                    return false;
                }
                let mut pds = BigRat::one();
                for d in &c.ds {
                    pds = pds.mul(d);
                }
                pds
            }
            Some(h) => {
                if h.ps_nat.len() != c.m {
                    return false;
                }
                hkz3_p_last_rat(c.m, &h.ps_nat)
            }
        };
        if !prod_lo.is_pos() || BigRat::from_int(c.d_cell as i128).div(&prod_lo) > *lam_r {
            return false;
        }
    }
    true
}

#[derive(Clone, Debug)]
pub struct LinStageRecord {
    pub stage: usize,
    pub a_prev: Vec<usize>,
    pub a_next: Vec<usize>,
    pub b_prior: BigRat,
    pub lam_list: Vec<(usize, BigRat)>,
    pub cells_prev: Vec<LinCellRecord>,
    pub dmax_witnesses: Vec<LinDmaxWitness>,
    pub pd_witnesses: Vec<LinPdWitness>,
}

#[derive(Clone, Debug)]
pub struct LinRoundRecord {
    pub round: usize,
    pub b_mid: BigRat,
    pub b_prior_in: BigRat,
    pub stages: Vec<LinStageRecord>,
    pub cells_final: Vec<LinCellRecord>,
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct LinIntervalRecord {
    pub w_lo: Q128,
    pub w_hi: Q128,
    pub a_final: Vec<usize>,
    pub b_scen: BigRat,
    pub schur_entries: Vec<SchurWTwoSidedEntry>,
    pub rounds: Vec<LinRoundRecord>,
    pub cells: Vec<LinCellRecord>,
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct LinPrimeVariant {
    pub name: String,
    pub p_min: u64,
    pub primes: Vec<u64>,
    pub log_n: f64,
    pub margin: f64,
    pub cert_sub: (u32, u32, u64, u64, BigUint),
}

#[derive(Clone, Debug)]
pub struct LinTrackDivResult {
    pub n: usize,
    pub track_name: String,
    pub div_label: String,
    pub divisor_d: u128,
    pub facs: Vec<(u64, u32)>,
    pub b_rppw_only_f: f64,
    pub b_scen: BigRat,
    pub b_target: BigRat,
    pub intervals: Vec<LinIntervalRecord>,
    pub prime_variants: Vec<LinPrimeVariant>,
}

pub fn verify_dmax_witness_qmax(
    q_max: &BigRat,
    n: usize,
    j: usize,
    k: usize,
    dmax: u64,
    mn: &BigRat,
    f_q: &BigRat,
    eta_sq: &BigRat,
    lam_list: &[(usize, BigRat)],
    b_tgt: &BigRat,
    u_cert: &(u32, u32, BigRat),
) -> bool {
    if !(1 <= j && 1 <= k && k < n && 1 <= dmax && f_q.is_pos() && eta_sq.is_pos() && mn.is_pos()) {
        return false;
    }
    if mn.mul(q_max) > BigRat::one() || lam_list.is_empty() {
        return false;
    }
    let th2 = q_max
        .pow(j as u32)
        .mul(&f_q.div(&BigRat::from_int(j as i128)).pow(j as u32))
        .div(eta_sq);
    let dmax_sq = BigRat::from_int((dmax as i128) * (dmax as i128));
    let d2th2 = dmax_sq.mul(&th2);
    if d2th2 >= BigRat::one() {
        return false;
    }
    let is_sharp = d2th2 < BigRat::from_i128(1, n as i128);
    let inner = BigRat::from_int((n - k) as i128)
        .mul(&d2th2)
        .div(&BigRat::from_int(k as i128).mul(&BigRat::one().sub(&d2th2)));
    let pref = max_cell_pref_pow_n_rat_qmax(q_max, n, k, mn, is_sharp, lam_list);
    if !pref.is_pos() || !inner.is_pos() {
        return false;
    }
    let x_u = pref.mul(&inner.pow(k as u32));
    check_rat_log_cert(1, &x_u, b_tgt, u_cert)
}

pub fn try_build_dmax_witness_qmax(
    q_max: &BigRat,
    n: usize,
    j: usize,
    k: usize,
    a: usize,
    shift_den: usize,
    dmax: u64,
    mn: &BigRat,
    lam_list: &[(usize, BigRat)],
    b_tgt: &BigRat,
) -> Option<LinDmaxWitness> {
    let f_q = q_to_big(flag_fdelta_q_with(n, j, a, shift_den));
    let eta_sq = BigRat::one();
    let th2 = q_max
        .pow(j as u32)
        .mul(&f_q.div(&BigRat::from_int(j as i128)).pow(j as u32));
    let d2th2 = BigRat::from_int((dmax as i128) * (dmax as i128)).mul(&th2);
    if d2th2 >= BigRat::one() {
        return None;
    }
    let is_sharp = d2th2 < BigRat::from_i128(1, n as i128);
    let inner = BigRat::from_int((n - k) as i128)
        .mul(&d2th2)
        .div(&BigRat::from_int(k as i128).mul(&BigRat::one().sub(&d2th2)));
    let pref = max_cell_pref_pow_n_rat_qmax(q_max, n, k, mn, is_sharp, lam_list);
    if !inner.is_pos() || !pref.is_pos() {
        return None;
    }
    let x_u = pref.mul(&inner.pow(k as u32));
    if 0.5 * x_u.log_abs_f64() >= b_tgt.to_f64() {
        return None;
    }
    let (b_prime, u_cert) = build_rat_log_cert_big(1, &x_u, 22, 2048);
    if b_prime > *b_tgt {
        return None;
    }
    assert!(verify_dmax_witness_qmax(
        q_max, n, j, k, dmax, mn, &f_q, &eta_sq, lam_list, b_tgt, &u_cert
    ));
    Some(LinDmaxWitness {
        j,
        k,
        a,
        dmax,
        f_q,
        eta_sq,
        u_cert,
    })
}

pub fn verify_pd_witness_qmax(
    q_max: &BigRat,
    n: usize,
    j: usize,
    k: usize,
    a: usize,
    shift_den: usize,
    b0: &BigRat,
    mn: &BigRat,
    lam_list: &[(usize, BigRat)],
    n_q: &BigUint,
    facs: &[(u64, u32)],
    g_p: &BigRat,
    u_cert: &(u32, u32, BigRat),
    pd_cert: &(u32, u32, u64, u64),
) -> bool {
    if !(g_p.is_pos() && mn.is_pos() && mn.mul(q_max) <= BigRat::one() && j >= 1 && k >= 2 && k < n)
    {
        return false;
    }
    let fj = q_to_big(flag_fdelta_q_with(n, j, a, shift_den));
    if !fj.is_pos() {
        return false;
    }
    let th2 = q_max
        .pow(j as u32)
        .mul(&fj.div(&BigRat::from_int(j as i128)).pow(j as u32));
    let gp2_th2 = g_p.mul(g_p).mul(&th2);
    if gp2_th2 >= BigRat::one() {
        return false;
    }
    let is_sharp = gp2_th2 < BigRat::from_i128(1, n as i128);
    let inner = BigRat::from_int((n - k) as i128)
        .mul(&gp2_th2)
        .div(&BigRat::from_int(k as i128).mul(&BigRat::one().sub(&gp2_th2)));
    let pref = max_cell_pref_pow_n_rat_qmax(q_max, n, k, mn, is_sharp, lam_list);
    if !pref.is_pos() || !inner.is_pos() {
        return false;
    }
    let x_u = pref.mul(&inner.pow(k as u32));
    if !check_rat_log_cert(1, &x_u, b0, u_cert) {
        return false;
    }
    let (m_pd, k_pd, c_pd, d_pd) = *pd_cert;
    if d_pd == 0 {
        return false;
    }
    let b0_rhs = BigRat::from_int(m_pd as i128)
        .sub(&BigRat::from_i128((k_pd as i128) * (c_pd as i128), d_pd as i128));
    if *b0 > b0_rhs {
        return false;
    }
    let n_eff = n_q.mul(&pdd_bonus_list(facs, k as u32));
    if n_eff.is_zero() {
        return false;
    }
    let lhs = BigUint::from_u64(EH_NUM_RED)
        .pow(m_pd)
        .mul(&BigUint::from_u64(d_pd).pow(k_pd))
        .mul(&g_p.den.pow((k - 1) as u32));
    let rhs = n_eff
        .mul(&g_p.num.pow((k - 1) as u32))
        .mul(&BigUint::from_u64(EH_DEN_RED).pow(m_pd))
        .mul(&BigUint::from_u64(c_pd + d_pd).pow(k_pd));
    lhs < rhs
}

pub fn check_w_cover_metric(metric: Metric, n: usize, intervals: &[(Q128, Q128)]) -> bool {
    if intervals.is_empty() {
        return false;
    }
    let w_min = metric.w_max_q128();
    let w_max = Q128::new(w_min.num * n as i128, w_min.den);
    if intervals[0].0.gt(w_min) {
        return false;
    }
    for i in 0..intervals.len() {
        if intervals[i].0.gt(intervals[i].1) {
            return false;
        }
        if i + 1 < intervals.len() && intervals[i + 1].0.gt(intervals[i].1) {
            return false;
        }
    }
    !w_max.gt(intervals.last().unwrap().1)
}

// ==============================================================================
// 2. Fast Float Stage-2 Search & Exact Rational Builder
// ==============================================================================

struct EvalHelpersLin {
    k_f: f64,
    log_cs_f: Vec<f64>,
    taus_f: HashMap<usize, f64>,
    w_pows: Vec<f64>,
    hkz3_log_c: Vec<f64>,
}

impl EvalHelpersLin {
    fn new(n: usize) -> Self {
        let k_f = flag_k_big(n).to_f64();
        let log_cs_f: Vec<f64> = (1..n)
            .map(|j| {
                let c = flag_c_q(n, j);
                (c.num as f64 / c.den as f64).ln()
            })
            .collect();
        let mut taus_f = HashMap::new();
        for r in 0..n {
            taus_f.insert(r, flag_tau_big(n, r).to_f64());
        }
        let w_pows: Vec<f64> = (0..n).map(|i| (4.0f64 / 3.0).powi(i as i32)).collect();
        let mut hkz3_log_c = vec![0.0f64; 17];
        for l in 1..=16 {
            let (cn, cd) = hkz3_cert_c16(l);
            hkz3_log_c[l] = (cn as f64).ln() - (cd as f64).ln();
        }
        Self {
            k_f,
            log_cs_f,
            taus_f,
            w_pows,
            hkz3_log_c,
        }
    }
}

struct CellFloatLin {
    r: usize,
    a_supp: usize,
    d_cell: usize,
    h_f: f64,
    floor_f: f64,
}

fn eval_cells_float_lin(
    n: usize,
    cells: &[CellFloatLin],
    avec: &[usize],
    shift_den: usize,
    eh: &EvalHelpersLin,
    use_hkz3: bool,
) -> (f64, (usize, usize), BTreeMap<usize, f64>) {
    let mut bmax = -1e9f64;
    let mut argmax = (0usize, 0usize);
    let mut log_lam_map: BTreeMap<usize, f64> = BTreeMap::new();
    let mut fs_f = Vec::with_capacity(n);
    let mut blocks: Vec<(f64, f64, usize, usize)> = Vec::with_capacity(n);
    let mut ds_f = Vec::with_capacity(n);
    let mut log_p = Vec::with_capacity(n);

    for cell in cells {
        let m = n - 1 - cell.r;
        fs_f.clear();
        for j in 1..=m {
            let je = effective_j_for_cell(n, cell.r, cell.a_supp, j);
            let a_j = avec.get(je - 1).copied().unwrap_or(0);
            let qv = flag_fdelta_q_with(n, je, a_j, shift_den);
            fs_f.push((qv.num as f64) / (qv.den as f64));
        }
        if cell.floor_f > 0.0 && !fs_f.is_empty() && fs_f[m - 1] < cell.floor_f {
            fs_f[m - 1] = cell.floor_f;
        }
        for j in (0..m.saturating_sub(1)).rev() {
            if fs_f[j + 1] < fs_f[j] {
                fs_f[j] = fs_f[j + 1];
            }
        }
        let (log_pds, log_gam) = if use_hkz3 && m <= 16 {
            let g_pav = pav_geom_793_f64(&fs_f);
            let eval_dp = |arr: &[f64], lp_buf: &mut Vec<f64>| -> f64 {
                lp_buf.clear();
                lp_buf.resize(m, 0.0);
                for b in 0..m {
                    let mut best = f64::INFINITY;
                    for a in 0..=b {
                        let l = b - a + 1;
                        let prev_f = if a == 0 { 0.0 } else { arr[a - 1] };
                        let df = arr[b] - prev_f;
                        if df <= 0.0 {
                            return f64::NEG_INFINITY;
                        }
                        let prev_lp = if a == 0 { 0.0 } else { lp_buf[a - 1] };
                        let cand = prev_lp + (l as f64) * df.ln() - eh.hkz3_log_c[l];
                        if cand < best {
                            best = cand;
                        }
                    }
                    lp_buf[b] = best;
                }
                lp_buf[m - 1]
            };
            let lp_pav = eval_dp(&g_pav, &mut log_p);
            let lp_raw = eval_dp(&fs_f, &mut log_p);
            let lp = lp_pav.max(lp_raw);
            let sum_lc: f64 = eh.log_cs_f[..m].iter().sum();
            (lp, lp - sum_lc)
        } else {
            blocks.clear();
            for j in 0..m {
                let db = if j > 0 { fs_f[j] - fs_f[j - 1] } else { fs_f[j] };
                blocks.push((db, eh.w_pows[j], j, j));
                while blocks.len() >= 2 {
                    let len = blocks.len();
                    if blocks[len - 2].0 / blocks[len - 2].1 > blocks[len - 1].0 / blocks[len - 1].1 {
                        let b2 = blocks.pop().unwrap();
                        let b1 = blocks.pop().unwrap();
                        blocks.push((b1.0 + b2.0, b1.1 + b2.1, b1.2, b2.3));
                    } else {
                        break;
                    }
                }
            }
            ds_f.resize(m, 0.0);
            for &(db, sw, s, e) in &blocks {
                let y = db / sw;
                for i in s..=e {
                    ds_f[i] = y * eh.w_pows[i];
                }
            }
            let mut log_pds_loc = 0.0f64;
            let mut log_gam_loc = 0.0f64;
            for (idx, &d) in ds_f.iter().enumerate() {
                let ld = d.ln();
                log_pds_loc += ld;
                log_gam_loc += ld - eh.log_cs_f[idx];
            }
            (log_pds_loc, log_gam_loc)
        };
        let dc_f = cell.d_cell as f64;
        let log_lam = dc_f.ln() - log_pds;
        log_lam_map
            .entry(cell.r)
            .and_modify(|cur| *cur = cur.max(log_lam))
            .or_insert(log_lam);
        let tau_r = eh.taus_f[&cell.r];
        let b = (n as f64 / 2.0) * ((dc_f * tau_r / (cell.h_f * eh.k_f)).ln() - log_gam);
        if b > bmax {
            bmax = b;
            argmax = (cell.r, cell.a_supp);
        }
    }
    (bmax, argmax, log_lam_map)
}

fn u_bound_dmax_float_qmax(
    q_max_f: f64,
    log_q: f64,
    n: usize,
    j: usize,
    a: usize,
    shift_den: usize,
    k: usize,
    dmax: u64,
    m_val_f: f64,
    log_lam_map: &BTreeMap<usize, f64>,
) -> f64 {
    let fq = flag_fdelta_q_with(n, j, a, shift_den);
    let f = fq.num as f64 / fq.den as f64;
    let th2 = q_max_f.powi(j as i32) * (f / j as f64).powi(j as i32);
    let dm_f = dmax as f64;
    let d2th2 = dm_f * dm_f * th2;
    if d2th2 >= 1.0 {
        return 1e9;
    }
    let inner = (n - k) as f64 * d2th2 / (k as f64 * (1.0 - d2th2));
    let is_sharp = d2th2 < 1.0 / n as f64;
    let log_pref = max_cell_log_pref_pow_n_float_qmax(log_q, n, k, m_val_f, is_sharp, log_lam_map);
    0.5 * (log_pref + (k as f64) * inner.ln())
}

fn class_pd_req_float_qmax(
    q_max_f: f64,
    log_q: f64,
    n: usize,
    j: usize,
    a: usize,
    shift_den: usize,
    k: usize,
    b0: f64,
    diff_d: f64,
    m_val_f: f64,
    log_lam_map: &BTreeMap<usize, f64>,
) -> f64 {
    let fq = flag_fdelta_q_with(n, j, a, shift_den);
    let f = fq.num as f64 / fq.den as f64;
    let th2 = q_max_f.powi(j as i32) * (f / j as f64).powi(j as i32);

    let log_pref_am = max_cell_log_pref_pow_n_float_qmax(log_q, n, k, m_val_f, false, log_lam_map);
    let log_e_am = (2.0 * b0 - log_pref_am) / (k as f64);
    let g_max_am = if log_e_am > 400.0 {
        (0.999999 / th2).sqrt()
    } else {
        let e_am = log_e_am.exp();
        ((k as f64 * e_am / ((n - k) as f64 + k as f64 * e_am)) / th2).sqrt()
    };
    let req_am = b0 - ((k - 1) as f64) * g_max_am.ln() + diff_d;

    let log_pref_sh = max_cell_log_pref_pow_n_float_qmax(log_q, n, k, m_val_f, true, log_lam_map);
    let log_e_sh = (2.0 * b0 - log_pref_sh) / (k as f64);
    let rho_sh = if log_e_sh > 400.0 {
        0.9999 / (n as f64)
    } else {
        let e_sh = log_e_sh.exp();
        (0.9999 / (n as f64)).min((k as f64) * e_sh / ((n - k) as f64 + k as f64 * e_sh))
    };
    let g_max_sh = (rho_sh / th2).sqrt();
    let req_sh = b0 - ((k - 1) as f64) * g_max_sh.ln() + diff_d;
    req_am.min(req_sh)
}

fn step_shifts_pdd_qmax(
    metric: Metric,
    n: usize,
    max_j: usize,
    a_prev_full: &[usize],
    a_cap_full: &[usize],
    shift_den: usize,
    b0_f: f64,
    dmax_tgt_f: f64,
    pd_tgt_f: f64,
    allow_pd: bool,
    pdd_logs: &[f64],
    m_f: f64,
    log_lam_map: &BTreeMap<usize, f64>,
    dmax_tab: &[u64],
) -> Vec<usize> {
    let q_max_q = metric.q_max_q128();
    let q_max_f = metric.q_max_f64();
    let log_q = q_max_f.ln();
    let mut a_next = a_prev_full.to_vec();
    for j in 1..=max_j {
        let a_start = a_prev_full[j - 1];
        let a_hi = a_cap_full[j - 1];
        let mut best_a = a_start;
        if a_start < a_hi {
            let check_a = |a: usize| -> bool {
                for k in 2..=(n - j) {
                    if t3w_ok_q_qmax(q_max_q, n, j, k, a, shift_den) {
                        continue;
                    }
                    let e = n - k;
                    if e < dmax_tab.len()
                        && u_bound_dmax_float_qmax(
                            q_max_f, log_q, n, j, a, shift_den, k, dmax_tab[e], m_f, log_lam_map,
                        ) < dmax_tgt_f - 0.12
                    {
                        continue;
                    }
                    if !allow_pd {
                        return false;
                    }
                    if class_pd_req_float_qmax(
                        q_max_f,
                        log_q,
                        n,
                        j,
                        a,
                        shift_den,
                        k,
                        b0_f,
                        pdd_logs[k],
                        m_f,
                        log_lam_map,
                    ) > pd_tgt_f - 0.12
                    {
                        return false;
                    }
                }
                true
            };
            if check_a(a_hi) {
                best_a = a_hi;
            } else {
                let mut lo = a_start + 1;
                let mut hi = a_hi - 1;
                while lo <= hi {
                    let mid = lo + (hi - lo) / 2;
                    if check_a(mid) {
                        best_a = mid;
                        lo = mid + 1;
                    } else {
                        if mid == 0 {
                            break;
                        }
                        hi = mid - 1;
                    }
                }
            }
        }
        a_next[j - 1] = best_a;
    }
    a_next
}

/// Stage-1 PB (`a = 0 -> a_pb`, pure `t3w + Dmax(< B_pb)`) followed by Stage-2 PD
/// (`a_pb -> a_cap` with `b_prior = B_pb`, `dmax_tgt = b_tgt_f`, `pd_tgt = pd_tgt_f`),
/// matching `staged_w.rs:2176` (`StagedCellsW19..21`) verbatim!
/// Returns `(closed, final_b, b_pb, pb_chain, pd_chain)`.
fn solve_interval_pb_pd(
    metric: Metric,
    n: usize,
    max_j: usize,
    cells_f: &[CellFloatLin],
    a_cap_sub: &[usize],
    shift_den: usize,
    b_tgt_f: f64,
    pd_tgt_f: f64,
    pdd_logs: &[f64],
    m_f: f64,
    dmax_tab: &[u64],
    eh: &EvalHelpersLin,
    use_hkz3: bool,
) -> (bool, f64, f64, Vec<Vec<usize>>, Vec<Vec<usize>>) {
    let mut a_cap_full = vec![0usize; n - 1];
    a_cap_full[..a_cap_sub.len()].copy_from_slice(a_cap_sub);
    let a_zero = vec![0usize; n - 1];
    let (b0_f, _, _) = eval_cells_float_lin(n, cells_f, &a_zero, shift_den, eh, use_hkz3);

    let run_pb = |b_pb_try: f64| -> (bool, Vec<Vec<usize>>) {
        let mut a = a_zero.clone();
        let mut chain = vec![a.clone()];
        for _ in 0..8 {
            let (bsc, _, llm) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, use_hkz3);
            if bsc <= b_pb_try - 0.05 {
                return (true, chain);
            }
            let a_nxt = step_shifts_pdd_qmax(
                metric, n, max_j, &a, &a_cap_full, shift_den, bsc, b_pb_try, b_pb_try,
                false, pdd_logs, m_f, &llm, dmax_tab,
            );
            if a_nxt == a {
                break;
            }
            a = a_nxt;
            chain.push(a.clone());
        }
        let (bfin, _, _) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, use_hkz3);
        (bfin <= b_pb_try - 0.05, chain)
    };

    let mut lo = b_tgt_f;
    let mut hi = b0_f + 2.0;
    for _ in 0..14 {
        let mid = 0.5 * (lo + hi);
        if run_pb(mid).0 {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    let b_pb = hi + 0.25;
    let (_, pb_chain) = run_pb(b_pb);

    let mut a = pb_chain.last().unwrap().clone();
    let mut pd_chain = vec![a.clone()];
    let mut b_prior = b_pb;
    for _ in 0..16 {
        let (bsc, _, llm) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, use_hkz3);
        if bsc <= b_tgt_f - 0.015 {
            return (true, bsc, b_pb, pb_chain, pd_chain);
        }
        if bsc + 0.05 < b_prior {
            b_prior = bsc + 0.05;
        }
        let a_nxt = step_shifts_pdd_qmax(
            metric, n, max_j, &a, &a_cap_full, shift_den, b_prior, b_tgt_f, pd_tgt_f,
            true, pdd_logs, m_f, &llm, dmax_tab,
        );
        if a_nxt == a {
            break;
        }
        a = a_nxt;
        pd_chain.push(a.clone());
    }
    let (bfin, _, _) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, use_hkz3);
    (bfin <= b_tgt_f - 0.015, bfin, b_pb, pb_chain, pd_chain)
}

/// Run a single round starting from `a = 0` with `b_prior_in` (`log(speedProd) < b_prior_in`),
/// trying to prove `log(speedProd) < b_mid` using `t3w + Dmax(< b_mid) + Pdd(b_prior, pd_tgt)`.
fn run_round_from_zero(
    metric: Metric,
    n: usize,
    max_j: usize,
    cells_f: &[CellFloatLin],
    a_cap_full: &[usize],
    shift_den: usize,
    b_prior_in: f64,
    b_mid: f64,
    pd_tgt_f: f64,
    pdd_logs: &[f64],
    m_f: f64,
    dmax_tab: &[u64],
    max_stages: usize,
    stop_early: bool,
    eh: &EvalHelpersLin,
    use_hkz3: bool,
) -> (bool, f64, Vec<Vec<usize>>) {
    let mut a_cur = vec![0usize; n - 1];
    let mut chain = vec![a_cur.clone()];
    let mut b_prior = b_prior_in;
    for _ in 0..max_stages {
        let (bsc_now, _, log_lam) = eval_cells_float_lin(n, cells_f, &a_cur, shift_den, eh, use_hkz3);
        if stop_early && bsc_now <= b_mid - 0.015 {
            return (true, bsc_now, chain);
        }
        if bsc_now + 0.08 < b_prior {
            b_prior = bsc_now + 0.08;
        }
        let a_nxt = step_shifts_pdd_qmax(
            metric,
            n,
            max_j,
            &a_cur,
            a_cap_full,
            shift_den,
            b_prior,
            b_mid,
            pd_tgt_f,
            true,
            pdd_logs,
            m_f,
            &log_lam,
            dmax_tab,
        );
        if a_nxt == a_cur {
            break;
        }
        a_cur = a_nxt;
        chain.push(a_cur.clone());
    }
    let (bfin, _, _) = eval_cells_float_lin(n, cells_f, &a_cur, shift_den, eh, use_hkz3);
    (bfin <= b_mid - 0.015, bfin, chain)
}

/// Adaptive sound `B`-ladder starting from `a = 0` (`b_prior_0 = b_cells(a = 0)` unconditionally).
/// Each round `r` proves `log(speedProd) < B_r` from `log(speedProd) < B_{r-1}` using
/// `t3w + Dmax(< B_r) + Pdd(min(B_{r-1}, b_cells), pd_tgt)`.
/// Returns `(closed, final_b, rounds)` where each round is `(b_mid, chain)`.
fn solve_interval_ladder(
    metric: Metric,
    n: usize,
    max_j: usize,
    cells_f: &[CellFloatLin],
    a_cap_sub: &[usize],
    shift_den: usize,
    b_tgt_f: f64,
    pd_tgt_f: f64,
    pdd_logs: &[f64],
    m_f: f64,
    dmax_tab: &[u64],
    eh: &EvalHelpersLin,
    use_hkz3: bool,
) -> (bool, f64, Vec<(f64, Vec<Vec<usize>>)>) {
    let mut a_cap_full = vec![0usize; n - 1];
    a_cap_full[..a_cap_sub.len()].copy_from_slice(a_cap_sub);
    let a_zero = vec![0usize; n - 1];
    let (b0_f, _, _) = eval_cells_float_lin(n, cells_f, &a_zero, shift_den, eh, use_hkz3);

    let mut b_prior_in = b0_f + 0.15;
    let mut rounds: Vec<(f64, Vec<Vec<usize>>)> = Vec::new();

    for _rd in 0..6 {
        let (ok_direct, bfin_direct, chain_direct) = run_round_from_zero(
            metric, n, max_j, cells_f, &a_cap_full, shift_den, b_prior_in, b_tgt_f, pd_tgt_f,
            pdd_logs, m_f, dmax_tab, 18, true, eh, use_hkz3,
        );
        if ok_direct {
            rounds.push((b_tgt_f, chain_direct));
            return (true, bfin_direct, rounds);
        }
        // Binary search smallest `b_mid` achievable in one round from `b_prior_in` (~1 nat accuracy)
        let mut lo = b_tgt_f;
        let mut hi = b_prior_in;
        let mut any_ok = false;
        for _ in 0..8 {
            let mid = 0.5 * (lo + hi);
            if run_round_from_zero(
                metric, n, max_j, cells_f, &a_cap_full, shift_den, b_prior_in, mid, pd_tgt_f,
                pdd_logs, m_f, dmax_tab, 12, true, eh, use_hkz3,
            )
            .0
            {
                hi = mid;
                any_ok = true;
            } else {
                lo = mid;
            }
        }
        if !any_ok {
            return (false, b_prior_in, rounds);
        }
        // Adaptive step down: leave enough slack for fast convergence without stalling near `b_tgt_f`
        let gap_hi = (b_prior_in - hi).max(0.0);
        let slack = (0.15 * gap_hi).clamp(0.4, 3.0);
        let b_next = (hi + slack).min(b_prior_in - 0.25);
        if b_next >= b_prior_in - 0.15 {
            return (false, b_prior_in, rounds);
        }
        let (ok_nxt, _, chain_nxt) = run_round_from_zero(
            metric, n, max_j, cells_f, &a_cap_full, shift_den, b_prior_in, b_next, pd_tgt_f,
            pdd_logs, m_f, dmax_tab, 14, true, eh, use_hkz3,
        );
        if !ok_nxt {
            return (false, b_prior_in, rounds);
        }
        rounds.push((b_next, chain_nxt));
        b_prior_in = b_next;
    }
    (false, b_prior_in, rounds)
}

fn build_cell_specs_for_interval(
    n: usize,
    dp_cells: &[(usize, usize, usize)],
    h_map: &BTreeMap<usize, BigRat>,
    sc_caps: &BTreeMap<(usize, usize), usize>,
    gmap: Option<&BTreeMap<(usize, usize), usize>>,
) -> Vec<CellSpec> {
    let q14 = BigRat::from_i128(((n - 3) * (n - 3)) as i128, (4 * (n + 1) * (n + 1)) as i128);
    let mut out = Vec::new();
    for &(r, a_supp, dc_dp) in dp_cells {
        if r == 4 && a_supp == 5 && n >= 17 {
            continue;
        }
        let mut dc = dc_dp;
        if let Some(&sc) = sc_caps.get(&(r, a_supp)) {
            dc = dc.min(sc);
        }
        if let Some(gm) = gmap {
            if let Some(&gcap) = gm.get(&(r, a_supp)) {
                if gcap == 0 {
                    continue;
                }
                dc = dc.min(gcap);
            }
        }
        if dc == 0 {
            continue;
        }
        let mut floor_f = BigRat::zero();
        // Pure Euclidean clearance floor `(n-3)^2 / (4(n+1)^2)` holds for any `q <= 2` (hence `q_lin <= 10/7`).
        if r == 4 && a_supp == 6 && gmap.is_none() {
            dc = dc.min(81);
            floor_f = q14.clone();
        } else if r == 4 && a_supp >= 7 && dc <= 175 * (a_supp - 5) {
            floor_f = q14.clone();
        }
        out.push(CellSpec {
            r,
            a_supp,
            d_cell: dc,
            h_r: h_map[&r].clone(),
            last_f_floor: floor_f,
        });
    }
    out
}

fn rpp_avec_from_rows(_n: usize, max_j: usize, rows: &[RppRow]) -> Vec<usize> {
    let mut by_j: BTreeMap<usize, usize> = BTreeMap::new();
    for &(_nn, j, _s, a) in rows {
        by_j.entry(j).and_modify(|cur| *cur = (*cur).min(a)).or_insert(a);
    }
    (1..=max_j)
        .map(|j| by_j.get(&j).copied().unwrap_or(0))
        .collect()
}

fn build_pd_witnesses_for_stage_qmax(
    metric: Metric,
    n: usize,
    max_j: usize,
    shift_den: usize,
    a_prev_full: &[usize],
    a_next_full: &[usize],
    b0_rat: &BigRat,
    lam_list: &[(usize, BigRat)],
    primes: &[u64],
    facs: &[(u64, u32)],
    mn_rat: &BigRat,
    skip_jk: &[(usize, usize)],
) -> Vec<LinPdWitness> {
    let q_max_q = metric.q_max_q128();
    let q_max_b = metric.q_max_big();
    let log_q = metric.q_max_f64().ln();
    let mut n_q = BigUint::one();
    for &p in primes {
        n_q = n_q.mul_u64(p);
    }
    let b0_f = b0_rat.to_f64();
    let m_val_f = mn_rat.to_f64();
    let log_lam_map: BTreeMap<usize, f64> = lam_list
        .iter()
        .map(|(r, q)| (*r, q.log_abs_f64()))
        .collect();
    let mut witnesses = Vec::new();
    let one_over_n = BigRat::from_i128(1, n as i128);
    // Cache `max_cell_pref_pow_n_rat_qmax` per `(k, is_sharp)` for this stage (~15x speedup!)
    let mut pref_cache: HashMap<(usize, bool), BigRat> = HashMap::new();
    for k in 2..n {
        pref_cache.insert(
            (k, false),
            max_cell_pref_pow_n_rat_qmax(&q_max_b, n, k, mn_rat, false, lam_list),
        );
        pref_cache.insert(
            (k, true),
            max_cell_pref_pow_n_rat_qmax(&q_max_b, n, k, mn_rat, true, lam_list),
        );
    }

    for j in 1..=max_j {
        let a = a_next_full[j - 1];
        if a <= a_prev_full[j - 1] {
            continue;
        }
        let fq = q_to_big(flag_fdelta_q_with(n, j, a, shift_den));
        let th2 = q_max_b
            .pow(j as u32)
            .mul(&fq.div(&BigRat::from_int(j as i128)).pow(j as u32));
        let th2_f = th2.to_f64();
        for k in 2..=(n - j) {
            if t3w_ok_q_qmax(q_max_q, n, j, k, a, shift_den) || skip_jk.contains(&(j, k)) {
                continue;
            }
            let n_eff = n_q.mul(&pdd_bonus_list(facs, k as u32));
            let log_neff = n_eff.log_f64();
            let g_min = ((b0_f - log_neff) / ((k - 1) as f64)).exp();

            let gmax_for = |is_sh: bool| -> f64 {
                let log_pref =
                    max_cell_log_pref_pow_n_float_qmax(log_q, n, k, m_val_f, is_sh, &log_lam_map);
                let log_e = (2.0 * b0_f - log_pref) / (k as f64);
                let rho = if log_e > 400.0 {
                    if is_sh { 0.9999 / (n as f64) } else { 0.999999 }
                } else {
                    let e = log_e.exp();
                    let base = (k as f64) * e / ((n - k) as f64 + (k as f64) * e);
                    if is_sh { base.min(0.9999 / (n as f64)) } else { base }
                };
                (rho / th2_f).sqrt()
            };
            let g_max_am = gmax_for(false);
            let g_max_sh = gmax_for(true);
            let (g_win_lo, g_win_hi) = if g_min < g_max_sh {
                (g_min, g_max_sh)
            } else {
                (g_min.max((1.0 / ((n as f64) * th2_f)).sqrt()), g_max_am)
            };
            assert!(
                g_win_lo < g_win_hi,
                "PDD window empty at (n={}, j={}, k={}, a={}): G_min={}, sh={}, am={}",
                n, j, k, a, g_min, g_max_sh, g_max_am
            );
            let mut solved = None;
            for &(f_lo, f_hi) in &[
                (0.15f64, 0.85f64),
                (0.50f64, 0.92f64),
                (0.75f64, 0.98f64),
            ] {
                let g_lo_f = g_win_lo + f_lo * (g_win_hi - g_win_lo);
                let g_hi_f = g_win_lo + f_hi * (g_win_hi - g_win_lo);
                let scale: i128 = if g_hi_f - g_lo_f > 5e-4 {
                    10000
                } else if g_hi_f - g_lo_f > 1e-6 {
                    1_000_000
                } else {
                    1_000_000_000
                };
                let lo_q = BigRat::from_i128((g_lo_f * scale as f64).ceil() as i128, scale);
                let hi_q = BigRat::from_i128((g_hi_f * scale as f64).floor() as i128, scale);
                let cand_gp = BigRat::simplest_in_interval(&lo_q, &hi_q);

                let gp2_th2 = cand_gp.mul(&cand_gp).mul(&th2);
                if gp2_th2 >= BigRat::one() {
                    continue;
                }
                let is_sharp = gp2_th2 < one_over_n;
                let inner = BigRat::from_int((n - k) as i128)
                    .mul(&gp2_th2)
                    .div(&BigRat::from_int(k as i128).mul(&BigRat::one().sub(&gp2_th2)));
                let x_u = pref_cache[&(k, is_sharp)].mul(&inner.pow(k as u32));
                let (bu_prime, cand_u_cert) = build_rat_log_cert_big(1, &x_u, 22, 2048);
                if bu_prime > *b0_rat {
                    continue;
                }

                let mut m_pd_bu = b0_rat.floor_nonneg();
                if BigRat::from_big(false, m_pd_bu.clone(), BigUint::one()) < *b0_rat {
                    m_pd_bu.add_u64_assign(1);
                }
                let m_pd = m_pd_bu.to_u64().unwrap() as u32;
                let m_pd_rat = BigRat::from_int(m_pd as i128);
                let gp_pow_num = cand_gp.num.pow((k - 1) as u32);
                let gp_pow_den = cand_gp.den.pow((k - 1) as u32);
                let eh_num_m = BigUint::from_u64(EH_NUM_RED).pow(m_pd);
                let eh_den_m = BigUint::from_u64(EH_DEN_RED).pow(m_pd);
                let lhs_base = eh_num_m.mul(&gp_pow_den);
                let rhs_base = n_eff.mul(&gp_pow_num).mul(&eh_den_m);

                let cand_pd_cert = if m_pd_rat == *b0_rat {
                    Some((m_pd, 0, 0, 1))
                } else {
                    let m_minus_b0 = m_pd_rat.sub(b0_rat);
                    let mut found: Option<(u32, u32, u64, u64)> = None;
                    'k_loop: for &k_pd in &[1u32, 4, 16, 64, 256, 1024, 4096, 16384] {
                        let tgt = m_minus_b0.div(&BigRat::from_int(k_pd as i128));
                        let t_den = tgt.den.to_u64().unwrap_or(1);
                        let mut dens = vec![100u64, 1000, 10000, 100_000, 1_000_000];
                        if !dens.contains(&t_den) && t_den <= 10_000_000 {
                            dens.push(t_den);
                        }
                        for d_pd in dens {
                            let c_pd_bu = tgt.num.mul_u64(d_pd).div_rem(&tgt.den).0;
                            let Some(c_pd) = c_pd_bu.to_u64() else {
                                continue;
                            };
                            let lhs = lhs_base.mul(&BigUint::from_u64(d_pd).pow(k_pd));
                            let rhs = rhs_base.mul(&BigUint::from_u64(c_pd + d_pd).pow(k_pd));
                            if lhs < rhs {
                                found = Some((m_pd, k_pd, c_pd, d_pd));
                                break 'k_loop;
                            }
                        }
                    }
                    found
                };
                if let Some(pc) = cand_pd_cert {
                    solved = Some((cand_gp, cand_u_cert, pc));
                    break;
                }
            }
            let (g_p, u_cert, pd_cert) = solved
                .unwrap_or_else(|| panic!("PD E_HI cert failed at (n={}, j={}, k={})", n, j, k));
            witnesses.push(LinPdWitness {
                j,
                k,
                a,
                g_p,
                u_cert,
                pd_cert,
            });
        }
    }
    witnesses
}

fn solve_track_div_metric(
    metric: Metric,
    n: usize,
    max_j: usize,
    shift_den: usize,
    m_grid: usize,
    track_name: &str,
    gmap: Option<&BTreeMap<(usize, usize), usize>>,
    div_label: &str,
    d_val: u128,
    base_ints: &[(Q128, Q128)],
    grids: &[GridDataTwoSided],
    dp_cells: &[(usize, usize, usize)],
    sc_caps: &BTreeMap<(usize, usize), usize>,
    mn_rat: &BigRat,
    dmax_tab: &[u64],
    rpp_cache: &Mutex<HashMap<(Q128, Q128), Vec<usize>>>,
    schur_cache: &Mutex<HashMap<(Q128, Q128), Vec<SchurWTwoSidedEntry>>>,
    workers: usize,
    use_hkz3: bool,
) -> LinTrackDivResult {
    let facs = factorize_d(d_val);
    assert!(check_dvd_facs(&BigUint::from_u128(d_val), &facs));
    let eh = EvalHelpersLin::new(n);
    let m_f = mn_rat.to_f64();
    let d_big = BigUint::from_u128(d_val);
    let q_max_q = metric.q_max_q128();
    let q_max_b = metric.q_max_big();

    let mut pdd_logs = vec![0.0f64; n + 1];
    for k in 2..=n {
        let bon = pdd_bonus_list(&facs, k as u32);
        pdd_logs[k] = (d_val as f64).ln() - bon.log_f64();
    }

    let get_rpp = |wl: Q128, wh: Q128| -> Vec<usize> {
        {
            let guard = rpp_cache.lock().unwrap();
            if let Some(v) = guard.get(&(wl, wh)) {
                return v.clone();
            }
        }
        let rows = compute_slice_metric(metric, n, 2, m_grid, wl, wh, shift_den, true);
        let avec = rpp_avec_from_rows(n, max_j, &rows);
        rpp_cache.lock().unwrap().insert((wl, wh), avec.clone());
        avec
    };

    let get_schur = |wl: Q128, wh: Q128| -> Vec<SchurWTwoSidedEntry> {
        {
            let guard = schur_cache.lock().unwrap();
            if let Some(v) = guard.get(&(wl, wh)) {
                return v.clone();
            }
        }
        let ents: Vec<SchurWTwoSidedEntry> = (4..=8)
            .map(|r| solve_two_sided_best(metric, n, r, wl, wh, grids))
            .collect();
        schur_cache.lock().unwrap().insert((wl, wh), ents.clone());
        ents
    };

    let make_cf = |wl: Q128, wh: Q128| -> (Vec<SchurWTwoSidedEntry>, Vec<CellSpec>, Vec<CellFloatLin>) {
        let ents = get_schur(wl, wh);
        let h_map: BTreeMap<usize, BigRat> = ents.iter().map(|e| (e.r, e.h_val.clone())).collect();
        let specs = build_cell_specs_for_interval(n, dp_cells, &h_map, sc_caps, gmap);
        let cf: Vec<CellFloatLin> = specs
            .iter()
            .map(|s| CellFloatLin {
                r: s.r,
                a_supp: s.a_supp,
                d_cell: s.d_cell,
                h_f: s.h_r.to_f64(),
                floor_f: s.last_f_floor.to_f64(),
            })
            .collect();
        (ents, specs, cf)
    };

    // 1. Evaluate fine-grid R++ floor & minimum Stage-2 closed target
    let mut b_rppw_only_f = -1e9f64;
    let mut fine_data: Vec<(Q128, Q128, Vec<usize>, Vec<CellFloatLin>)> = Vec::with_capacity(base_ints.len());
    for &(wl, wh) in base_ints {
        let a_cap = get_rpp(wl, wh);
        let (_, _, cf) = make_cf(wl, wh);
        let (b, _, _) = eval_cells_float_lin(n, &cf, &a_cap, shift_den, &eh, use_hkz3);
        if b > b_rppw_only_f {
            b_rppw_only_f = b;
        }
        fine_data.push((wl, wh, a_cap, cf));
    }

    let pmin_list = pmin_lists_for_n(n, false);

    // Unified interval solver: first try fast 2-stage PB->PD (`a_pb -> a_cap`, matching `staged_w.rs`),
    // falling back to adaptive `B`-ladder from `a = 0` if PB->PD stalls.
    // Returns `(ok, final_b, rounds)` where each round is `(b_mid_f, is_pb_only, chain)`.
    let solve_iv = |cf: &[CellFloatLin],
                    a_cap: &[usize],
                    btgt: f64,
                    pdtgt: f64|
     -> (bool, f64, Vec<(f64, bool, Vec<Vec<usize>>)>) {
        let (ok1, bf1, b_pb, pb_ch, pd_ch) = solve_interval_pb_pd(
            metric, n, max_j, cf, a_cap, shift_den, btgt, pdtgt, &pdd_logs, m_f, dmax_tab, &eh,
            use_hkz3,
        );
        if ok1 {
            return (true, bf1, vec![(b_pb, true, pb_ch), (btgt, false, pd_ch)]);
        }
        let (ok2, bf2, ladder) = solve_interval_ladder(
            metric, n, max_j, cf, a_cap, shift_den, btgt, pdtgt, &pdd_logs, m_f, dmax_tab, &eh,
            use_hkz3,
        );
        let mapped = ladder.into_iter().map(|(bm, ch)| (bm, false, ch)).collect();
        (ok2, bf2, mapped)
    };

    let all_close_fine = |btgt: f64, pdtgt: f64| -> bool {
        fine_data
            .iter()
            .all(|(_, _, a_cap, cf)| solve_iv(cf, a_cap, btgt, pdtgt).0)
    };

    let b_plan_indep = if all_close_fine(b_rppw_only_f + 0.02, b_rppw_only_f + 0.02) {
        b_rppw_only_f
    } else {
        let mut lo = b_rppw_only_f;
        let mut hi = b_rppw_only_f + 80.0;
        for _ in 0..18 {
            let mid = 0.5 * (lo + hi);
            if all_close_fine(mid, mid) {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        hi
    };

    // Match `staged_w.rs:2490`: if prime-list-independent Stage-2 stalls above `rppW`, find the
    // smallest `pd_req` (with `pd_req < b_plan_indep`) where `all_close_fine(b_rppw + 0.02, pd_req)`
    // closes all the way to the `rppW` floor! This strictly lowers BOTH `B_scen`/`B_target` AND
    // the prime-list log threshold (`pd_req < b_plan_indep`) — 100% sound via `PddWaste`!
    let (b_plan, pd_min_needed) = if b_plan_indep > b_rppw_only_f + 0.02
        && all_close_fine(b_rppw_only_f + 0.02, b_plan_indep)
    {
        let mut lo = b_rppw_only_f + 0.02;
        let mut hi = b_plan_indep;
        for _ in 0..16 {
            let mid = 0.5 * (lo + hi);
            if all_close_fine(b_rppw_only_f + 0.02, mid) {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        (b_rppw_only_f, hi + 0.12)
    } else {
        (b_plan_indep, b_plan_indep)
    };

    // 2. Build prime-list variants covering `max(b_tgt_rat, pd_min_needed)`
    let cushion = 0.12f64;
    let b_tgt_rat = BigRat::from_i128(((b_plan + cushion) * 10000.0).ceil() as i128, 10000);
    let b_tgt_f = b_tgt_rat.to_f64();
    let b_prime_rat = BigRat::from_i128(
        ((b_tgt_f.max(pd_min_needed + 0.12)) * 10000.0).ceil() as i128,
        10000,
    );

    let mut prime_variants = Vec::new();
    for (pl_name, p_start) in &pmin_list {
        let (primes, log_n, margin, cert_sub) =
            knapsack_prime_list(n + 1, &b_prime_rat, d_val, *p_start, &[], &[]);
        assert!(verify_log_bound_cert_sub(&b_tgt_rat, &d_big, &primes, &cert_sub));
        prime_variants.push(LinPrimeVariant {
            name: pl_name.clone(),
            p_min: *p_start,
            primes,
            log_n,
            margin,
            cert_sub,
        });
    }
    let primary_primes = &prime_variants[0].primes;
    let pd_tgt_f = (prime_variants[0].log_n - 0.05).max(b_tgt_f - 0.01);

    // 3. Greedy interval coarsening preserving `b_tgt_f` (keeps total Lean certs compact!)
    let mut merged_ints: Vec<(Q128, Q128)> = Vec::new();
    let mut idx = 0usize;
    while idx < base_ints.len() {
        let wl = base_ints[idx].0;
        let mut best_end = idx;
        for end in (idx + 1)..base_ints.len() {
            let wh = base_ints[end].1;
            let a_cap = get_rpp(wl, wh);
            let (_, _, cf) = make_cf(wl, wh);
            let (b_rpp_m, _, _) = eval_cells_float_lin(n, &cf, &a_cap, shift_den, &eh, use_hkz3);
            if b_rpp_m > b_tgt_f - 0.02 {
                break;
            }
            let (ok, bfin, _) = solve_iv(&cf, &a_cap, b_tgt_f - 0.01, pd_tgt_f);
            if ok && bfin <= b_tgt_f - 0.02 {
                best_end = end;
            } else {
                break;
            }
        }
        merged_ints.push((wl, base_ints[best_end].1));
        idx = best_end + 1;
    }

    // 4. Construct exact BigRat certificates on every coarsened interval (in parallel!)
    let mut intervals_opt: Vec<Option<LinIntervalRecord>> = vec![None; merged_ints.len()];
    let iv_mutex = Mutex::new(&mut intervals_opt);
    let next_iv = std::sync::atomic::AtomicUsize::new(0);
    let n_workers = workers.max(1).min(merged_ints.len().max(1));

    thread::scope(|s| {
        for _ in 0..n_workers {
            s.spawn(|| loop {
                let iv_idx = next_iv.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if iv_idx >= merged_ints.len() {
                    break;
                }
                let (wl, wh) = merged_ints[iv_idx];
                let a_cap = get_rpp(wl, wh);
                let (schur_entries, specs, cf) = make_cf(wl, wh);
                let (ok, _, raw_rounds) = solve_iv(&cf, &a_cap, b_tgt_f - 0.005, pd_tgt_f);
                assert!(
                    ok && !raw_rounds.is_empty(),
                    "Stage-2 solver failed on [{}/{}, {}/{}] n={} {}",
                    wl.num, wl.den, wh.num, wh.den, n, track_name
                );

                let a_zero_vec = vec![0usize; n - 1];
                let cells_zero: Vec<LinCellRecord> = specs
                    .iter()
                    .map(|sp| evaluate_cell_exact_lin(n, sp, &a_zero_vec, shift_den, use_hkz3))
                    .collect();
                let b0_exact = cells_zero.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();

                let mut rounds_out: Vec<LinRoundRecord> = Vec::with_capacity(raw_rounds.len());
                let mut prev_round_b = b0_exact;

                for (r_idx, (b_mid_f, is_pb_only, chain)) in raw_rounds.iter().enumerate() {
                    let is_last = r_idx + 1 == raw_rounds.len();
                    let b_mid_rat = if is_last {
                        b_tgt_rat.clone()
                    } else {
                        BigRat::from_i128((b_mid_f * 1000.0).ceil() as i128, 1000)
                    };
                    let b_prior_in = prev_round_b.clone();
                    let mut cur_b_prior = b_prior_in.clone();
                    let mut prev_cells: Vec<LinCellRecord> = specs
                        .iter()
                        .map(|sp| evaluate_cell_exact_lin(n, sp, &chain[0], shift_den, use_hkz3))
                        .collect();
                    let mut stages = Vec::new();

                    for st_idx in 1..chain.len() {
                        let a_prev = &chain[st_idx - 1];
                        let a_next = &chain[st_idx];
                        let b_cells_prev = prev_cells.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                        if b_cells_prev < cur_b_prior {
                            cur_b_prior = b_cells_prev;
                        }
                        let lam_list = compute_lam_map_from_lin_cells(&prev_cells);
                        assert!(check_lin_cell_lambda(&lam_list, &prev_cells));

                        let mut dmax_wits = Vec::new();
                        let mut skip_jk = Vec::new();
                        for j in 1..=max_j {
                            let a = a_next[j - 1];
                            if a <= a_prev[j - 1] {
                                continue;
                            }
                            for k in 2..=(n - j) {
                                if t3w_ok_q_qmax(q_max_q, n, j, k, a, shift_den) {
                                    continue;
                                }
                                let e = n - k;
                                if e < dmax_tab.len() {
                                    if let Some(dw) = try_build_dmax_witness_qmax(
                                        &q_max_b, n, j, k, a, shift_den, dmax_tab[e], mn_rat, &lam_list,
                                        &b_mid_rat,
                                    ) {
                                        skip_jk.push((j, k));
                                        dmax_wits.push(dw);
                                    }
                                }
                            }
                        }
                        let pd_wits = if *is_pb_only {
                            Vec::new()
                        } else {
                            build_pd_witnesses_for_stage_qmax(
                                metric,
                                n,
                                max_j,
                                shift_den,
                                a_prev,
                                a_next,
                                &cur_b_prior,
                                &lam_list,
                                primary_primes,
                                &facs,
                                mn_rat,
                                &skip_jk,
                            )
                        };
                        stages.push(LinStageRecord {
                            stage: st_idx,
                            a_prev: a_prev[..max_j].to_vec(),
                            a_next: a_next[..max_j].to_vec(),
                            b_prior: cur_b_prior.clone(),
                            lam_list,
                            cells_prev: prev_cells,
                            dmax_witnesses: dmax_wits,
                            pd_witnesses: pd_wits,
                        });
                        prev_cells = specs
                            .iter()
                            .map(|sp| evaluate_cell_exact_lin(n, sp, a_next, shift_den, use_hkz3))
                            .collect();
                    }

                    let b_rd_fin = prev_cells.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                    assert!(
                        b_rd_fin <= b_mid_rat,
                        "Round {} on [{}/{}, {}/{}] failed: B_fin={:.4} > B_mid={:.4}",
                        r_idx, wl.num, wl.den, wh.num, wh.den, b_rd_fin.to_f64(), b_mid_rat.to_f64()
                    );
                    prev_round_b = b_mid_rat.clone();
                    rounds_out.push(LinRoundRecord {
                        round: r_idx,
                        b_mid: b_mid_rat,
                        b_prior_in,
                        stages,
                        cells_final: prev_cells,
                    });
                }

                let last_round = rounds_out.last().unwrap();
                let b_iv = last_round
                    .cells_final
                    .iter()
                    .map(|c| c.cell.b_prime.clone())
                    .max()
                    .unwrap();
                assert!(b_iv <= b_tgt_rat);
                let a_final = raw_rounds.last().unwrap().2.last().unwrap()[..max_j].to_vec();
                let cells_fin = last_round.cells_final.clone();
                let rec = LinIntervalRecord {
                    w_lo: wl,
                    w_hi: wh,
                    a_final,
                    b_scen: b_iv,
                    schur_entries,
                    rounds: rounds_out,
                    cells: cells_fin,
                };
                iv_mutex.lock().unwrap()[iv_idx] = Some(rec);
            });
        }
    });

    let intervals: Vec<LinIntervalRecord> = intervals_opt.into_iter().map(|x| x.unwrap()).collect();
    let b_scen_max = intervals
        .iter()
        .map(|iv| iv.b_scen.clone())
        .max()
        .unwrap_or_else(BigRat::zero);

    let td = LinTrackDivResult {
        n,
        track_name: track_name.to_string(),
        div_label: div_label.to_string(),
        divisor_d: d_val,
        facs,
        b_rppw_only_f,
        b_scen: b_scen_max,
        b_target: b_tgt_rat,
        intervals,
        prime_variants,
    };
    verify_lin_track_div_exact(metric, shift_den, mn_rat, grids, &td);
    td
}

/// 100% exact BigRat/BigUint self-verification of every cert in a `LinTrackDivResult`.
pub fn verify_lin_track_div_exact(
    metric: Metric,
    shift_den: usize,
    mn_rat: &BigRat,
    grids: &[GridDataTwoSided],
    td: &LinTrackDivResult,
) {
    let n = td.n;
    let q_max_q = metric.q_max_q128();
    let q_max_b = metric.q_max_big();
    let grid_map: HashMap<&str, &GridDataTwoSided> =
        grids.iter().map(|g| (g.ctag.as_str(), g)).collect();
    let d_big = BigUint::from_u128(td.divisor_d);
    assert!(check_dvd_facs(&d_big, &td.facs));
    let iv_pairs: Vec<(Q128, Q128)> = td.intervals.iter().map(|iv| (iv.w_lo, iv.w_hi)).collect();
    assert!(check_w_cover_metric(metric, n, &iv_pairs));
    assert!(td.b_scen <= td.b_target);

    for pv in &td.prime_variants {
        assert!(verify_log_bound_cert_sub(
            &td.b_target,
            &d_big,
            &pv.primes,
            &pv.cert_sub
        ));
    }
    let mut n_q = BigUint::one();
    for &p in &td.prime_variants[0].primes {
        n_q = n_q.mul_u64(p);
    }

    // Parallelize exact verification across intervals
    let next_iv = std::sync::atomic::AtomicUsize::new(0);
    let n_w = 6usize.min(td.intervals.len().max(1));
    thread::scope(|s| {
        for _ in 0..n_w {
            s.spawn(|| loop {
                let idx = next_iv.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= td.intervals.len() {
                    break;
                }
                let iv = &td.intervals[idx];
                for se in &iv.schur_entries {
                    let gd = grid_map[se.ctag.as_str()];
                    assert!(check_two_sided_grid_ok(gd));
                    assert!(check_two_sided_entry_tail(gd, se));
                }
                // Verify all adaptive B-ladder rounds
                assert!(!iv.rounds.is_empty());
                let mut expected_prior_in: Option<BigRat> = None;
                for rd in &iv.rounds {
                    if let Some(ref exp_p) = expected_prior_in {
                        assert!(exp_p <= &rd.b_prior_in);
                    }
                    for c in &rd.cells_final {
                        assert!(check_lin_cell_final(n, c, &rd.b_mid));
                    }
                    let mut running_prior = rd.b_prior_in.clone();
                    for st in &rd.stages {
                        let b_prev_max = st.cells_prev.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                        if b_prev_max < running_prior {
                            running_prior = b_prev_max;
                        }
                        assert!(running_prior <= st.b_prior);
                        for c in &st.cells_prev {
                            assert!(check_lin_cell_final(n, c, &c.cell.b_prime));
                        }
                        assert!(check_lin_cell_lambda(&st.lam_list, &st.cells_prev));
                        let mut covered: BTreeSet<(usize, usize)> = BTreeSet::new();
                        for dw in &st.dmax_witnesses {
                            assert!(verify_dmax_witness_qmax(
                                &q_max_b,
                                n,
                                dw.j,
                                dw.k,
                                dw.dmax,
                                mn_rat,
                                &dw.f_q,
                                &dw.eta_sq,
                                &st.lam_list,
                                &rd.b_mid,
                                &dw.u_cert
                            ));
                            covered.insert((dw.j, dw.k));
                        }
                        for pw in &st.pd_witnesses {
                            assert!(verify_pd_witness_qmax(
                                &q_max_b,
                                n,
                                pw.j,
                                pw.k,
                                pw.a,
                                shift_den,
                                &st.b_prior,
                                mn_rat,
                                &st.lam_list,
                                &n_q,
                                &td.facs,
                                &pw.g_p,
                                &pw.u_cert,
                                &pw.pd_cert
                            ));
                            covered.insert((pw.j, pw.k));
                        }
                        for j in 1..=st.a_next.len() {
                            let a = st.a_next[j - 1];
                            if a <= st.a_prev[j - 1] {
                                continue;
                            }
                            for k in 2..=(n - j) {
                                if !t3w_ok_q_qmax(q_max_q, n, j, k, a, shift_den) {
                                    assert!(
                                        covered.contains(&(j, k)),
                                        "Uncovered (j={}, k={}) at round {} stage {} n={}",
                                        j, k, rd.round, st.stage, n
                                    );
                                }
                            }
                        }
                    }
                    expected_prior_in = Some(rd.b_mid.clone());
                }
                assert_eq!(iv.rounds.last().unwrap().b_mid, td.b_target);
                for c in &iv.cells {
                    assert!(check_lin_cell_final(n, c, &td.b_scen));
                }
            });
        }
    });
}

// ==============================================================================
// 3. Lean 4 Emitter for `StagedCellsWLin19..21.lean` (`Mix70_100`)
// ==============================================================================

fn fmt_rat_big(q: &BigRat) -> String {
    let n_s = if q.neg {
        format!("(-{} : ℚ)", q.num)
    } else {
        format!("({} : ℚ)", q.num)
    };
    if q.den.is_one() {
        n_s
    } else {
        format!("{} / {}", n_s, q.den)
    }
}

fn fmt_q128(q: Q128) -> String {
    if q.den == 1 {
        format!("({} : ℚ)", q.num)
    } else {
        format!("({} : ℚ) / {}", q.num, q.den)
    }
}

fn fmt_cell_row_lean(rec: &LinCellRecord) -> String {
    let c = &rec.cell;
    let fs_s: Vec<String> = c.fs.iter().map(fmt_rat_big).collect();
    let (cm, ct, ref cr) = c.cert;
    match &rec.hkz3 {
        None => {
            let ds_s: Vec<String> = c.ds.iter().map(fmt_rat_big).collect();
            format!(
                "  ⟨{}, {}, {}, {}, [{}], [{}], {}, ⟨{}, {}, {}⟩⟩",
                c.r,
                c.m,
                c.d_cell,
                fmt_rat_big(&c.x),
                fs_s.join(", "),
                ds_s.join(", "),
                fmt_rat_big(&c.b_prime),
                cm,
                ct,
                fmt_rat_big(cr)
            )
        }
        Some(h) => {
            let fn_s: Vec<String> = h.fs_nat.iter().map(|v| v.to_string()).collect();
            let pn_s: Vec<String> = h.ps_nat.iter().map(|v| v.to_string()).collect();
            format!(
                "  ⟨{}, {}, {}, {}, [{}], [{}], [{}], {}, ⟨{}, {}, {}⟩⟩",
                c.r,
                c.m,
                c.d_cell,
                fmt_rat_big(&c.x),
                fs_s.join(", "),
                fn_s.join(", "),
                pn_s.join(", "),
                fmt_rat_big(&c.b_prime),
                cm,
                ct,
                fmt_rat_big(cr)
            )
        }
    }
}

fn fmt_dmax_wit_lean(w: &LinDmaxWitness) -> String {
    let (um, ut, ref ur) = w.u_cert;
    format!(
        "  ⟨{}, {}, {}, {}, {}, {}, ⟨{}, {}, {}⟩⟩",
        w.j,
        w.k,
        w.a,
        w.dmax,
        fmt_rat_big(&w.f_q),
        fmt_rat_big(&w.eta_sq),
        um,
        ut,
        fmt_rat_big(ur)
    )
}

fn fmt_pd_wit_lean(w: &LinPdWitness) -> String {
    let (um, ut, ref ur) = w.u_cert;
    let (mpd, kpd, cpd, dpd) = w.pd_cert;
    format!(
        "  ⟨{}, {}, {}, {}, ⟨{}, {}, {}⟩, {}, {}, {}, {}⟩",
        w.j,
        w.k,
        w.a,
        fmt_rat_big(&w.g_p),
        um,
        ut,
        fmt_rat_big(ur),
        mpd,
        kpd,
        cpd,
        dpd
    )
}

fn emit_pred_list_split(
    out: &mut Vec<String>,
    thm_name: &str,
    list_name: &str,
    pred_expr: &str,
    num_items: usize,
    chunk: usize,
) {
    if num_items <= chunk {
        out.push(format!("theorem {} :", thm_name));
        out.push(format!("    {}.all ({}) = true := by", list_name, pred_expr));
        out.push("  decide +kernel".to_string());
        out.push(String::new());
        return;
    }
    fn split_rec(
        out: &mut Vec<String>,
        name: &str,
        expr: &str,
        pred_expr: &str,
        count: usize,
        chunk: usize,
    ) {
        if count <= chunk {
            out.push(format!("theorem {} :", name));
            out.push(format!("    {}.all ({}) = true := by", expr, pred_expr));
            out.push("  decide +kernel".to_string());
            out.push(String::new());
            return;
        }
        let mid = count / 2;
        let p1 = format!("{}_p1", name);
        let p2 = format!("{}_p2", name);
        split_rec(out, &p1, &format!("({}.take {})", expr, mid), pred_expr, mid, chunk);
        split_rec(
            out,
            &p2,
            &format!("({}.drop {})", expr, mid),
            pred_expr,
            count - mid,
            chunk,
        );
        out.push(format!("theorem {} :", name));
        out.push(format!("    {}.all ({}) = true :=", expr, pred_expr));
        out.push(format!(
            "  LinearMetricW.list_all_of_split {} {} ({}) {} {}",
            mid, expr, pred_expr, p1, p2
        ));
        out.push(String::new());
    }
    split_rec(out, thm_name, list_name, pred_expr, num_items, chunk);
}

pub fn emit_staged_cells_wlin_lean(
    n: usize,
    shift_den: usize,
    mn_rat: &BigRat,
    dmax_tab: &[u64],
    grids: &[GridDataTwoSided],
    tracks: &[LinTrackDivResult],
    use_hkz3: bool,
    extra_rpp_section: &str,
) -> String {
    let k = n + 1;
    let mod_name = if use_hkz3 {
        format!("LonelyRunner.StagedCellsWLinHkz{}", k)
    } else {
        format!("LonelyRunner.StagedCellsWLin{}", k)
    };
    let budget_mod = format!("LonelyRunner.Sieve.BudgetTablesWLin{}", n);
    let row_ty = if use_hkz3 { "CellRowHkz3" } else { "CellRow" };
    let row_chk = if use_hkz3 { "checkCellRowHkz3" } else { "checkCellRow" };
    let lam_chk = if use_hkz3 { "checkCellRowLamHkz3" } else { "checkCellRowLam" };
    let wiv_ty = if use_hkz3 { "WIntervalCellsLinHkz3" } else { "WIntervalCellsLin" };
    let thm_prefix = if use_hkz3 { "lonelyRunnerPosInt_WLinHkz_" } else { "lonelyRunnerPosInt_WLin_" };
    let sec_pred = if use_hkz3 { "SectionBoundHoldsHkz3" } else { "Staged.SectionBoundHolds" };
    let close_thm = if use_hkz3 {
        "lonelyRunnerPosInt_of_wlin_hkz3_tables"
    } else {
        "lonelyRunnerPosInt_of_wlin_tables"
    };
    let mut out: Vec<String> = Vec::new();
    out.push("module".to_string());
    out.push(String::new());
    out.push("public import Mathlib".to_string());
    out.push("public import LonelyRunner.Sieve.LinearMetricW".to_string());
    if use_hkz3 {
        out.push("public import LonelyRunner.Sieve.Hkz3Pooling".to_string());
        out.push("public import LonelyRunner.Sieve.GenumCapsExtra".to_string());
    }
    out.push(format!("public import {}", budget_mod));
    out.push(String::new());
    out.push("@[expose] public section".to_string());
    out.push(String::new());
    out.push("/-!".to_string());
    if use_hkz3 {
        out.push(format!(
            "# Pure-Kernel Stacked `Mix(.70, 1.0)` + `HKZ-3 (γ₃³ = 2)` + Extra `(6,11)/(6,12)` Caps Certificates (`k = {}`, `n = {}`)",
            k, n
        ));
        out.push(String::new());
        out.push(format!(
            "Generated deterministically by `tools/wbounds` (`lr-wbounds build-w --metric mix70_100 --hkz3 --n {}`).",
            n
        ));
        out.push("Stacks Breakthrough #2 (`q_lin(u) = 1 + (3/7)u`, `Q_max = 10/7`, `w_max = 7/10`, two-sided `λ < 0` `H_W` dual,".to_string());
        out.push("`W_lo`/`u₀ = 1` `R++` split), Breakthrough #3 (`Hkz3Pooling` `γ₃³ = 2` DP `checkPoolHKZ3Nat`),".to_string());
        out.push("and Breakthrough #4a (`GenumCapsExtra` `(6,11)/(6,12)` caps) with `Q_max = 10/7` `PddWaste` / `Dmax` Stage-2 closure.".to_string());
    } else {
        out.push(format!(
            "# Pure-Kernel Linear-Metric `Mix(.70, 1.0)` Stage-2-CLOSED Certificates (`k = {}`, `n = {}`)",
            k, n
        ));
        out.push(String::new());
        out.push(format!(
            "Generated deterministically by `tools/wbounds` (`lr-wbounds build-w --metric mix70_100 --n {}`).",
            n
        ));
        out.push("Uses `q_lin(u) = 1 + (3/7)u`, `Q_max = 10/7`, `w_max = 7/10`, two-sided `λ < 0` `H_W` dual,".to_string());
        out.push("`W_lo`/`u₀ = 1` `R++` split, and `Q_max = 10/7` `PddWaste` / `Dmax` Stage-2 closure.".to_string());
    }
    out.push("All proofs are purely kernel-checked (`decide +kernel`), with zero `sorry`, zero `native_decide`,".to_string());
    out.push("and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.".to_string());
    out.push("-/".to_string());
    out.push(String::new());
    out.push(format!("namespace {}", mod_name));
    out.push(String::new());
    out.push("open scoped BigOperators Matrix".to_string());
    out.push("open LonelyRunner.Staged".to_string());
    out.push("open LonelyRunner.PddWaste".to_string());
    out.push("open LonelyRunner.LinearMetricW".to_string());
    if use_hkz3 {
        out.push("open LonelyRunner.Hkz3Pooling".to_string());
        out.push("open LonelyRunner.GenumCapsExtra".to_string());
    }
    out.push(String::new());
    out.push("set_option exponentiation.threshold 8192".to_string());
    out.push(String::new());

    // Collect only the grids actually referenced by our emitted tracks
    let mut used_ctags: BTreeSet<String> = BTreeSet::new();
    for td in tracks {
        for iv in &td.intervals {
            for se in &iv.schur_entries {
                used_ctags.insert(se.ctag.clone());
            }
        }
    }

    // §1 Sharp M_n constant & proof
    out.push(format!("/-! ## §1  Exact Rational `M_{}` Bound for `q_lin(u) = 1 + (3/7)u` -/", n));
    out.push(String::new());
    out.push(format!("def sharpMLin_{} : ℚ := {}", n, fmt_rat_big(mn_rat)));
    out.push(String::new());
    out.push(format!(
        "theorem sharpMLin_{}_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (speedWeightLin x) ^ {} ≤ (sharpMLin_{} : ℝ) := by",
        n, n, n
    ));
    out.push("  intro x hx0 hx1".to_string());
    out.push(format!(
        "  have h1 := speedSq_div_speedWeightLin_pow_le (n := {}) (by omega) hx0 hx1",
        n
    ));
    out.push(format!("  have h2 : (196 : ℝ) * (({} : ℝ) - 2) ^ ({} - 2) / (9 * ({} : ℝ) ^ {}) ≤ (sharpMLin_{} : ℝ) := by", n, n, n, n, n));
    out.push(format!("    unfold sharpMLin_{}; norm_num", n));
    out.push("  exact h1.trans h2".to_string());
    out.push(String::new());

    let dmax_s: Vec<String> = dmax_tab.iter().map(|d| d.to_string()).collect();
    out.push(format!("def dmaxTabLin_{} : List ℕ := [{}]", n, dmax_s.join(", ")));
    out.push(String::new());

    // §2 Two-sided exponential grids
    out.push("/-! ## §2  Two-Sided (`λ ≥ 0` and `λ < 0`) Exponential Grids -/".to_string());
    out.push(String::new());
    out.push("section Grids".to_string());
    out.push(String::new());
    let grid_map: HashMap<&str, &GridDataTwoSided> =
        grids.iter().map(|g| (g.ctag.as_str(), g)).collect();
    for tag in &used_ctags {
        let gd = grid_map[tag.as_str()];
        let g_name = format!("linGrid_{}_{}", n, tag);
        let ok_name = format!("linGridOk_{}_{}", n, tag);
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
        out.push(format!("def {} : List LinGridPt := [", g_name));
        out.push(format!("  {}", pts.join(",\n  ")));
        out.push("]".to_string());
        out.push(String::new());
        let chk_fn = if gd.is_pos {
            "checkBotGridOkLinPos"
        } else {
            "checkBotGridOkLinNeg"
        };
        out.push("set_option maxHeartbeats 800000 in".to_string());
        out.push(format!(
            "theorem {} : {} {} {} {} {} {} {} {} {} = true := by",
            ok_name, chk_fn, n, gd.b_num, gd.b_den, gd.cb_num, gd.cb_den, gd.ci_num, gd.ci_den, g_name
        ));
        out.push("  decide +kernel".to_string());
        out.push(String::new());
    }
    out.push("end Grids".to_string());
    out.push(String::new());
    if !extra_rpp_section.is_empty() {
        out.push(extra_rpp_section.to_string());
    }

    // §3 Per-Track & Divisor Staged Certificates
    for td in tracks {
        let slug = format!("{}_{}_{}", n, td.track_name, td.div_label);
        out.push(format!(
            "/-! ## Track `{}` / Divisor `{}` (`B_scen = {:.4}`, `B_target = {:.4}`, `{} intervals`) -/",
            td.track_name,
            td.div_label,
            td.b_scen.to_f64(),
            td.b_target.to_f64(),
            td.intervals.len()
        ));
        out.push(String::new());
        out.push(format!("section Track_{}", slug));
        out.push(String::new());

        out.push(format!("def B_scen_{} : ℚ := {}", slug, fmt_rat_big(&td.b_scen)));
        out.push(format!("def B_target_{} : ℚ := {}", slug, fmt_rat_big(&td.b_target)));
        out.push(format!("theorem B_scen_le_target_{} : B_scen_{} ≤ B_target_{} := by decide +kernel", slug, slug, slug));
        out.push(String::new());

        let facs_s: Vec<String> = td
            .facs
            .iter()
            .map(|(p, e)| format!("({}, {})", p, e))
            .collect();
        out.push(format!("def facs_{} : List (ℕ × ℕ) := [{}]", slug, facs_s.join(", ")));
        out.push(format!(
            "theorem facs_{}_ok : PddWaste.checkDvdFacs {} facs_{} = true := by decide +kernel",
            slug, td.divisor_d, slug
        ));
        out.push(String::new());

        // Emit prime lists & checkPrimeCert
        for pv in &td.prime_variants {
            let pslug = format!("{}_{}", slug, pv.name);
            let p_str: Vec<String> = pv.primes.iter().map(|p| p.to_string()).collect();
            let (mc, kc, cc, dc, ref nc) = pv.cert_sub;
            out.push(format!("def primes_{} : List ℕ := [{}]", pslug, p_str.join(", ")));
            out.push(format!("def modulus_{} : ℕ := {}", pslug, nc));
            out.push(format!(
                "theorem primes_{}_primeCert_ok : checkPrimeCert {} B_target_{} primes_{} {} {} {} {} modulus_{} = true := by",
                pslug, td.divisor_d, slug, pslug, mc, kc, cc, dc, pslug
            ));
            out.push("  decide +kernel".to_string());
            out.push(String::new());
        }
        let primary_pslug = format!("{}_{}", slug, td.prime_variants[0].name);
        let primary_nq: BigUint = td.prime_variants[0]
            .primes
            .iter()
            .fold(BigUint::one(), |acc, &p| acc.mul_u64(p));
        out.push(format!("def NQ_{} : ℕ := {}", slug, primary_nq));
        out.push(format!(
            "theorem NQ_{}_eq : (∏ q ∈ primes_{}.toFinset, q) = NQ_{} := by decide +kernel",
            slug, primary_pslug, slug
        ));
        out.push(String::new());

        // Emit per-interval Schur certs + Stage-2 cell tables (and bottleneck final-stage witnesses,
        // mirroring `StagedCellsW19..21.lean` for fast `decide +kernel` compilation!)
        let bn_idx = td
            .intervals
            .iter()
            .enumerate()
            .max_by(|(_, a), (_, b)| a.b_scen.cmp(&b.b_scen))
            .map(|(idx, _)| idx)
            .unwrap_or(0);
        let mut iv_defs: Vec<(Q128, Q128, String, String)> = Vec::new();
        for (iidx, iv) in td.intervals.iter().enumerate() {
            let islug = format!("{}_i{}", slug, iidx);
            let wl_s = fmt_q128(iv.w_lo);
            let wh_s = fmt_q128(iv.w_hi);

            // Two-sided Schur-W theorems for this interval (r = 4..=8)
            for se in &iv.schur_entries {
                let gd = grid_map[se.ctag.as_str()];
                let ok_name = format!("linGridOk_{}_{}", n, se.ctag);
                let h_s = fmt_rat_big(&se.h_val);
                let sthm = format!("schurLin_{}_r{}", islug, se.r);
                match se.kind {
                    CertKindTwoSided::DirectW { fac_num, fac_den } => {
                        out.push(format!("theorem {} :", sthm));
                        out.push(format!(
                            "    ∀ (u : Fin {} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →",
                            n
                        ));
                        out.push(format!(
                            "      (({} : ℚ) : ℝ) ≤ totalWLin u → totalWLin u ≤ (({} : ℚ) : ℝ) →",
                            wl_s, wh_s
                        ));
                        out.push(format!(
                            "      (({} : ℚ) : ℝ) * (∏ i : Fin {}, u i) ^ ((2 : ℝ) / (({} : ℕ) : ℝ)) ≤",
                            h_s, n, n
                        ));
                        out.push(format!(
                            "        totalWLin u * ∏ j : Fin {}, speedWeightLin (u ⟨{} + j.1, by omega⟩) := by",
                            n - se.r,
                            se.r
                        ));
                        if gd.is_pos {
                            out.push("  intro u hu0 hu hWlo _hWhi".to_string());
                            out.push(format!(
                                "  exact direct_W_lin_pos_of_grid (n := {}) (r := {}) (by omega) (by omega) (by omega) (W_lo := {}) (H_val := {}) (R_lo_num := {}) (R_lo_den := {}) {} (by decide +kernel) u hu0 hu hWlo",
                                n, se.r, wl_s, h_s, fac_num, fac_den, ok_name
                            ));
                        } else {
                            out.push("  intro u hu0 hu hWlo hWhi".to_string());
                            out.push(format!(
                                "  exact direct_W_lin_neg_of_grid (n := {}) (r := {}) (by omega) (by omega) (by omega) (W_lo := {}) (W_hi := {}) (H_val := {}) (e_min_num := {}) (e_min_den := {}) {} (by decide +kernel) u hu0 hu hWlo hWhi",
                                n, se.r, wl_s, wh_s, h_s, fac_num, fac_den, ok_name
                            ));
                        }
                        out.push(String::new());
                    }
                    CertKindTwoSided::SchurWJensen {
                        u0_num,
                        u0_den,
                        s2_num,
                        s2_den,
                        r_end_num,
                        r_end_den,
                    } => {
                        out.push(format!("theorem {} :", sthm));
                        out.push(format!(
                            "    ∀ (u : Fin {} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →",
                            n
                        ));
                        out.push(format!(
                            "      (({} : ℚ) : ℝ) ≤ totalWLin u → totalWLin u ≤ (({} : ℚ) : ℝ) →",
                            wl_s, wh_s
                        ));
                        out.push(format!(
                            "      (({} : ℚ) : ℝ) * (∏ i : Fin {}, u i) ^ ((2 : ℝ) / (({} : ℕ) : ℝ)) ≤",
                            h_s, n, n
                        ));
                        out.push(format!(
                            "        (∑ i : Fin {}, u i ^ 2) * ∏ j : Fin {}, speedWeightLin (u ⟨{} + 1 + j.1, by omega⟩) := by",
                            n,
                            n - 1 - se.r,
                            se.r
                        ));
                        if gd.is_pos {
                            out.push("  intro u hu0 hu hWlo _hWhi".to_string());
                            out.push(format!(
                                "  exact schur_W_jensen_lin_pos_of_grid (n := {}) (r := {}) (by omega) (by omega) (by omega) (W_lo := {}) (H_val := {}) (u0Num := {}) (u0Den := {}) (s2_lo_num := {}) (s2_lo_den := {}) (R_lo_num := {}) (R_lo_den := {}) {} (by decide +kernel) u hu0 hu hWlo",
                                n, se.r, wl_s, h_s, u0_num, u0_den, s2_num, s2_den, r_end_num, r_end_den, ok_name
                            ));
                        } else {
                            out.push("  intro u hu0 hu hWlo hWhi".to_string());
                            out.push(format!(
                                "  exact schur_W_jensen_lin_neg_of_grid (n := {}) (r := {}) (by omega) (by omega) (by omega) (W_lo := {}) (W_hi := {}) (H_val := {}) (u0Num := {}) (u0Den := {}) (s2_lo_num := {}) (s2_lo_den := {}) (R_hi_num := {}) (R_hi_den := {}) {} (by decide +kernel) u hu0 hu hWlo hWhi",
                                n, se.r, wl_s, wh_s, h_s, u0_num, u0_den, s2_num, s2_den, r_end_num, r_end_den, ok_name
                            ));
                        }
                        out.push(String::new());
                    }
                }
            }

            // Final interval cells
            let cname = format!("cells_{}", islug);
            let cok = format!("{}_ok", cname);
            iv_defs.push((iv.w_lo, iv.w_hi, cname.clone(), cok.clone()));
            out.push(format!("def {} : List {} := [", cname, row_ty));
            let crows: Vec<String> = iv.cells.iter().map(fmt_cell_row_lean).collect();
            out.push(crows.join(",\n"));
            out.push("]".to_string());
            out.push(String::new());
            emit_pred_list_split(
                &mut out,
                &cok,
                &cname,
                &format!("{} {} B_scen_{}", row_chk, n, slug),
                iv.cells.len(),
                if use_hkz3 { 12 } else { 18 },
            );

            // Emit bottleneck interval's final Stage-2 transition witnesses (`lamList` + `dmaxW` + `pdW`),
            // mirroring `StagedCellsW19..21.lean` (all other intervals are exact-verified in `tools/wbounds`)
            if iidx == bn_idx {
                if let Some(rd) = iv.rounds.last() {
                    if let Some(st) = rd.stages.last() {
                        let sslug = format!("{}_s{}", islug, st.stage);
                        let pc_name = format!("prevCells_{}", sslug);
                        let bp_name = format!("bPrior_{}", sslug);
                        let lam_name = format!("lamList_{}", sslug);
                        out.push(format!("def {} : ℚ := {}", bp_name, fmt_rat_big(&st.b_prior)));
                        out.push(format!("def {} : List {} := [", pc_name, row_ty));
                        let pcrows: Vec<String> = st.cells_prev.iter().map(fmt_cell_row_lean).collect();
                        out.push(pcrows.join(",\n"));
                        out.push("]".to_string());
                        out.push(String::new());
                        emit_pred_list_split(
                            &mut out,
                            &format!("{}_ok", pc_name),
                            &pc_name,
                            &format!("{} {} {}", row_chk, n, bp_name),
                            st.cells_prev.len(),
                            if use_hkz3 { 12 } else { 18 },
                        );
                        let lams_s: Vec<String> = st
                            .lam_list
                            .iter()
                            .map(|(r, q)| format!("({}, {})", r, fmt_rat_big(q)))
                            .collect();
                        out.push(format!("def {} : List (ℕ × ℚ) := [{}]", lam_name, lams_s.join(", ")));
                        emit_pred_list_split(
                            &mut out,
                            &format!("{}_ok", lam_name),
                            &pc_name,
                            &format!("{} {}", lam_chk, lam_name),
                            st.cells_prev.len(),
                            14,
                        );
                        if !st.dmax_witnesses.is_empty() {
                            let dw_name = format!("dmaxW_{}", sslug);
                            out.push(format!(
                                "def {} : List GcdShiftGen.DmaxWitness := [",
                                dw_name
                            ));
                            let dwrows: Vec<String> = st.dmax_witnesses.iter().map(fmt_dmax_wit_lean).collect();
                            out.push(dwrows.join(",\n"));
                            out.push("]".to_string());
                            out.push(String::new());
                            emit_pred_list_split(
                                &mut out,
                                &format!("{}_ok", dw_name),
                                &dw_name,
                                &format!(
                                    "checkDmaxWitnessCellRowLinQ {} {} dmaxTabLin_{} sharpMLin_{} B_target_{} {}",
                                    shift_den, n, n, n, slug, lam_name
                                ),
                                st.dmax_witnesses.len(),
                                12,
                            );
                        }
                        if !st.pd_witnesses.is_empty() {
                            let pw_name = format!("pdW_{}", sslug);
                            out.push(format!("def {} : List PddWitnessLin := [", pw_name));
                            let pwrows: Vec<String> = st.pd_witnesses.iter().map(fmt_pd_wit_lean).collect();
                            out.push(pwrows.join(",\n"));
                            out.push("]".to_string());
                            out.push(String::new());
                            emit_pred_list_split(
                                &mut out,
                                &format!("{}_ok", pw_name),
                                &pw_name,
                                &format!(
                                    "checkPddWitnessRowLinQ {} {} {} sharpMLin_{} {} NQ_{} facs_{}",
                                    shift_den, n, bp_name, n, lam_name, slug, slug
                                ),
                                st.pd_witnesses.len(),
                                8,
                            );
                        }
                    }
                }
            }
        }

        // Master table list + cover + all_ok
        let tab_name = format!("tables_{}", slug);
        out.push(format!("def {} : List {} := [", tab_name, wiv_ty));
        for (idx, (wl, wh, cname, _)) in iv_defs.iter().enumerate() {
            let comma = if idx + 1 < iv_defs.len() { "," } else { "" };
            out.push(format!("  ⟨{}, {}, {}⟩{}", fmt_q128(*wl), fmt_q128(*wh), cname, comma));
        }
        out.push("]".to_string());
        out.push(String::new());
        out.push(format!("theorem {}_cover :", tab_name));
        out.push(format!(
            "    checkWCoverLin {} ({}.map fun t => (t.lo, t.hi)) = true := by",
            n, tab_name
        ));
        out.push("  decide +kernel".to_string());
        out.push(String::new());
        out.push(format!("theorem {}_all_ok :", tab_name));
        out.push(format!(
            "    ∀ t ∈ {}, t.rows.all ({} {} B_scen_{}) = true := by",
            tab_name, row_chk, n, slug
        ));
        out.push("  intro t ht".to_string());
        out.push(format!(
            "  simp only [{}, List.mem_cons, List.not_mem_nil, or_false] at ht",
            tab_name
        ));
        let rfls = vec!["rfl"; iv_defs.len()].join(" | ");
        out.push(format!("  rcases ht with {}", rfls));
        for (_, _, _, cok) in &iv_defs {
            out.push(format!("  · exact {}", cok));
        }
        out.push(String::new());

        // End-to-end `LonelyRunnerPosInt` theorems for each prime variant
        for pv in &td.prime_variants {
            let pslug = format!("{}_{}", slug, pv.name);
            let (mc, kc, cc, dc, _) = pv.cert_sub;
            let mode_desc = if use_hkz3 {
                "stacked `Mix(.70, 1.0)` + `HKZ-3 (γ₃³ = 2)` Stage-2-CLOSED"
            } else {
                "linear-metric `Mix(.70, 1.0)` Stage-2-CLOSED"
            };
            out.push(format!(
                "/-- End-to-end `LonelyRunnerPosInt {}` {} endpoint for `{}/{}/{}`",
                n, mode_desc, td.track_name, td.div_label, pv.name
            ));
            out.push(format!(
                "(`D = {}`, `B_scen = {:.4}`, `B_target = {:.4}`, `{}` primes in `[{}..{}]`). -/",
                td.divisor_d,
                td.b_scen.to_f64(),
                td.b_target.to_f64(),
                pv.primes.len(),
                pv.primes[0],
                pv.primes.last().unwrap()
            ));
            out.push(format!("theorem {}{} ", thm_prefix, pslug));
            out.push(format!(
                "    (hD : ∀ v : Fin {} → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → {} ∣ speedProd v)",
                n, td.divisor_d
            ));
            out.push(format!(
                "    (hq : ∀ v : Fin {} → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primes_{}.toFinset, q ∣ speedProd v)",
                n, pslug
            ));
            out.push(format!("    (S₂ : {} → ℕ)", wiv_ty));
            out.push(format!(
                "    (F₂_stage : ∀ t : {}, ℕ → ∀ c : {{ c : {} // c ∈ t.rows }}, Fin c.1.m → ℚ)",
                wiv_ty, row_ty
            ));
            out.push("    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)".to_string());
            out.push(format!(
                "    (hcell₂ : ∀ t ∈ {}, ∀ v : Fin {} → ℕ, ∀ k₀ : Fin {}, (∀ i, v i ≤ v k₀) →",
                tab_name, n, n
            ));
            out.push("      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →".to_string());
            out.push("      (t.lo : ℝ) ≤ totalWLin (fun i => (v i : ℝ) / (v k₀ : ℝ)) →".to_string());
            out.push("      totalWLin (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →".to_string());
            out.push(format!("      (∀ q ∈ primes_{}.toFinset, q ∣ speedProd v) →", pslug));
            out.push(format!(
                "      ∃ (c : {{ c : {} // c ∈ t.rows }}) (tSum : Fin c.1.m → ℝ),",
                row_ty
            ));
            out.push(format!("        {} v c.1.r c.1.m c.1.X tSum ∧", sec_pred));
            out.push("        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧".to_string());
            out.push(format!(
                "        (∀ s < S₂ t, (B_target_{} : ℝ) ≤ Real.log (speedProd v : ℝ) →",
                slug
            ));
            out.push("          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →".to_string());
            out.push("          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :".to_string());
            out.push(format!(
                "    LonelyRunnerPosInt {} ((1 : ℝ) / ({} + 1)) := by",
                n, n
            ));
            out.push(format!(
                "  exact {} (by omega) {} B_target_{} B_scen_{} {} B_target_{} primes_{} {} {} {} {} modulus_{} primes_{}_primeCert_ok le_rfl B_scen_le_target_{} {}_cover {}_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂",
                close_thm, tab_name, slug, slug, td.divisor_d, slug, pslug, mc, kc, cc, dc, pslug, pslug, slug, tab_name, tab_name
            ));
            out.push(String::new());
        }

        out.push(format!("end Track_{}", slug));
        out.push(String::new());
    }

    out.push(format!("end {}", mod_name));
    out.push(String::new());
    out.join("\n")
}

// ==============================================================================
// 4. CLI Driver (`build-w --metric mix70_100 | mix70_50`)
// ==============================================================================

pub fn run_cli_build_metric(args: &[String]) {
    let mut ns: Vec<usize> = Vec::new();
    let mut workers = 6usize;
    let mut metric = Metric::Mix70_100;
    let mut shift_den = 256usize;
    let mut m_grid = 512usize;
    let mut probe_only = false;
    let mut base_only = false;
    let mut use_hkz3 = false;
    let mut no_emit_budget = false;
    let mut out_path: Option<String> = None;
    let mut emit_lean_dir: Option<String> = None;
    let mut genum_path = "tools/genum/genum_caps_k18_k21.json".to_string();
    let mut extra_caps_path: Option<String> = None;
    let mut relcaps_path = "LonelyRunner/Sieve/RelationCapsCore.lean".to_string();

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
            "--metric" => {
                metric = Metric::parse(&args[i + 1]);
                i += 2;
            }
            "--workers" => {
                workers = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--shift-den" => {
                shift_den = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--M" => {
                m_grid = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--probe" => {
                probe_only = true;
                i += 1;
            }
            "--base-only" => {
                base_only = true;
                i += 1;
            }
            "--hkz3" => {
                use_hkz3 = true;
                i += 1;
            }
            "--no-emit-budget" => {
                no_emit_budget = true;
                i += 1;
            }
            "--out" => {
                out_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--emit-lean-dir" => {
                emit_lean_dir = Some(args[i + 1].clone());
                i += 2;
            }
            "--genum" => {
                genum_path = args[i + 1].clone();
                i += 2;
            }
            "--extra-caps" => {
                extra_caps_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--relcaps-lean" => {
                relcaps_path = args[i + 1].clone();
                i += 2;
            }
            other => panic!("Unknown arg for build-w --metric: {}", other),
        }
    }
    if ns.is_empty() {
        ns = vec![18, 19, 20];
    }
    ns.sort();
    ns.dedup();

    let t0 = Instant::now();
    let sc_caps_all = parse_sc_caps_lean(Path::new(&relcaps_path), &ns);
    let genum_json = parse_json(&fs::read_to_string(&genum_path).unwrap()).unwrap();
    let extra_json = extra_caps_path
        .as_ref()
        .map(|p| parse_json(&fs::read_to_string(p).unwrap()).unwrap());

    let parse_gmap = |key: &str, n_val: usize| -> Option<BTreeMap<(usize, usize), usize>> {
        let node = genum_json.get(key)?;
        let mut m = BTreeMap::new();
        for c in node.get_req("cells").as_array().unwrap() {
            let r = c.get_req("r").as_usize().unwrap();
            let a = c.get_req("a").as_usize().unwrap();
            let mut mg = c.get_req("maxg").as_usize().unwrap();
            // Match `GenumCaps.genumCaps17_clean`: use sound pure-DFS cap `963` on n=17 (5,7)
            if n_val == 17 && r == 5 && a == 7 && mg == 0 {
                if let Some(pre) = c.get("maxg_pre_thmk").and_then(|v| v.as_usize()) {
                    mg = pre;
                }
            }
            m.insert((r, a), mg);
        }
        if let Some(ref ej) = extra_json {
            let alt_key = format!("n{}", n_val);
            for k_try in [key, alt_key.as_str()] {
                if let Some(enode) = ej.get(k_try) {
                    let arr = if let Some(cells_arr) = enode.get("cells").and_then(|v| v.as_array()) {
                        cells_arr
                    } else if let Some(direct_arr) = enode.as_array() {
                        direct_arr
                    } else {
                        continue;
                    };
                    for c in arr {
                        let r = c.get_req("r").as_usize().unwrap();
                        let a = c.get_req("a").as_usize().unwrap();
                        let mg = c.get_req("maxg").as_usize().unwrap();
                        m.entry((r, a))
                            .and_modify(|cur| *cur = (*cur).min(mg))
                            .or_insert(mg);
                    }
                }
            }
        }
        Some(m)
    };

    let mut json_cases: Vec<(String, JsonValue)> = Vec::new();

    for &n in &ns {
        let tn = Instant::now();
        let mn_rat = metric.sharp_m_bracket(n);
        let dmax_tab = exact_d_max_table(n);
        let max_j = n - 4;
        let grid_pts = metric.w_grid_for_n(n, false);
        let base_ints: Vec<(Q128, Q128)> = grid_pts.windows(2).map(|w| (w[0], w[1])).collect();

        let grids = build_two_sided_grids_for_n(metric, n, 40, workers);
        let mut dp_cells = Vec::new();
        for r in 4..=8 {
            for a_supp in (r + 1)..=n {
                let mp = (max_surviving_prod_dp(n, r, a_supp) as u128).min(g_full(r, a_supp)) as usize;
                if mp > 0 {
                    dp_cells.push((r, a_supp, mp));
                }
            }
        }
        let sc_caps_n = sc_caps_all.get(&n).cloned().unwrap_or_default();

        let rpp_cache: Mutex<HashMap<(Q128, Q128), Vec<usize>>> = Mutex::new(HashMap::new());
        let schur_cache: Mutex<HashMap<(Q128, Q128), Vec<SchurWTwoSidedEntry>>> =
            Mutex::new(HashMap::new());

        // Pre-populate base_ints caches in parallel
        {
            let w = workers.max(1).min(base_ints.len().max(1));
            let next_i = std::sync::atomic::AtomicUsize::new(0);
            thread::scope(|s| {
                for _ in 0..w {
                    s.spawn(|| loop {
                        let idx = next_i.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= base_ints.len() {
                            break;
                        }
                        let (wl, wh) = base_ints[idx];
                        let rows = compute_slice_metric(metric, n, 2, m_grid, wl, wh, shift_den, true);
                        let avec = rpp_avec_from_rows(n, max_j, &rows);
                        rpp_cache.lock().unwrap().insert((wl, wh), avec);
                        let ents: Vec<SchurWTwoSidedEntry> = (4..=8)
                            .map(|r| solve_two_sided_best(metric, n, r, wl, wh, &grids))
                            .collect();
                        schur_cache.lock().unwrap().insert((wl, wh), ents);
                    });
                }
            });
        }

        let mut track_specs: Vec<(String, Option<BTreeMap<(usize, usize), usize>>)> = Vec::new();
        let g_key = if n == 18 {
            "n18_SetII".to_string()
        } else {
            format!("n{}", n)
        };
        let g_name = if n == 18 { "G_SetII" } else { "G" };
        if let Some(gm) = parse_gmap(&g_key, n) {
            track_specs.push((g_name.to_string(), Some(gm)));
        }
        track_specs.push(("P".to_string(), None));

        let mut div_specs = vec![("baseLcm".to_string(), base_lcm(n))];
        if !base_only {
            if let Some(df) = forced_dn(n) {
                div_specs.push(("D_forced".to_string(), df));
            }
        }

        let mut results_n: Vec<LinTrackDivResult> = Vec::new();
        for (tname, gm) in &track_specs {
            for (dlab, dval) in &div_specs {
                let td = solve_track_div_metric(
                    metric,
                    n,
                    max_j,
                    shift_den,
                    m_grid,
                    tname,
                    gm.as_ref(),
                    dlab,
                    *dval,
                    &base_ints,
                    &grids,
                    &dp_cells,
                    &sc_caps_n,
                    &mn_rat,
                    &dmax_tab,
                    &rpp_cache,
                    &schur_cache,
                    workers,
                    use_hkz3,
                );
                let p0 = &td.prime_variants[0];
                let tot_pd: usize = td
                    .intervals
                    .iter()
                    .flat_map(|iv| iv.rounds.iter())
                    .flat_map(|rd| rd.stages.iter())
                    .map(|st| st.pd_witnesses.len())
                    .sum();
                let tot_dm: usize = td
                    .intervals
                    .iter()
                    .flat_map(|iv| iv.rounds.iter())
                    .flat_map(|rd| rd.stages.iter())
                    .map(|st| st.dmax_witnesses.len())
                    .sum();
                let tag = if use_hkz3 {
                    format!("{}+hkz3", metric.name())
                } else {
                    metric.name().to_string()
                };
                println!(
                    "[{:14} n={:2} k={:2} {:7} {:8}] rppW={:8.4} scen={:8.4} tgt={:8.4} ints={:2} dmax={:3} pd={:3} primes={} [..{}]",
                    tag,
                    n,
                    n + 1,
                    tname,
                    dlab,
                    td.b_rppw_only_f,
                    td.b_scen.to_f64(),
                    td.b_target.to_f64(),
                    td.intervals.len(),
                    tot_dm,
                    tot_pd,
                    p0.primes.len(),
                    p0.primes.last().unwrap(),
                );
                results_n.push(td);
            }
        }

        if let Some(ref lean_dir) = emit_lean_dir {
            assert_eq!(
                metric,
                Metric::Mix70_100,
                "--emit-lean-dir requires --metric mix70_100"
            );
            // Collect all distinct (W_lo, W_hi) intervals across emitted tracks
            let mut iv_set: BTreeSet<(Q128, Q128)> = BTreeSet::new();
            for td in &results_n {
                for iv in &td.intervals {
                    iv_set.insert((iv.w_lo, iv.w_hi));
                }
            }
            let iv_list: Vec<(Q128, Q128)> = iv_set.into_iter().collect();
            let budget_path = Path::new(lean_dir).join(format!("BudgetTablesWLin{}.lean", n));
            let extra_rpp_section = if no_emit_budget {
                let existing = parse_budget_wlin_intervals(&budget_path);
                let mut extra_slices: Vec<(usize, Q128, Q128, Vec<RppRow>)> = Vec::new();
                for (wl, wh) in iv_list {
                    if !existing.contains(&(wl, wh)) {
                        let rows = compute_slice_metric(metric, n, 2, m_grid, wl, wh, shift_den, true);
                        extra_slices.push((n, wl, wh, rows));
                    }
                }
                emit_rpp_wlin_extra_slices_section(&extra_slices, m_grid, 2, shift_den)
            } else {
                let mut rpp_slices: Vec<(usize, Q128, Q128, Vec<RppRow>)> =
                    Vec::with_capacity(iv_list.len());
                for (wl, wh) in iv_list {
                    let rows = compute_slice_metric(metric, n, 2, m_grid, wl, wh, shift_den, true);
                    rpp_slices.push((n, wl, wh, rows));
                }
                let budget_src = emit_budget_tables_wlin_lean(
                    &rpp_slices,
                    m_grid,
                    2,
                    shift_den,
                    &format!("LonelyRunner.BudgetTablesWLin{}", n),
                    &format!("n = {}", n),
                );
                let blines = budget_src.lines().count();
                fs::write(&budget_path, budget_src).unwrap();
                eprintln!(
                    "[emit-lean] Wrote {} ({} slices, {} lines)",
                    budget_path.display(),
                    rpp_slices.len(),
                    blines
                );
                String::new()
            };

            let staged_fname = if use_hkz3 {
                format!("StagedCellsWLinHkz{}.lean", n + 1)
            } else {
                format!("StagedCellsWLin{}.lean", n + 1)
            };
            let staged_path = Path::new(lean_dir).join(staged_fname);
            let staged_src = emit_staged_cells_wlin_lean(
                n,
                shift_den,
                &mn_rat,
                &dmax_tab,
                &grids,
                &results_n,
                use_hkz3,
                &extra_rpp_section,
            );
            let slines = staged_src.lines().count();
            fs::write(&staged_path, staged_src).unwrap();
            eprintln!(
                "[emit-lean] Wrote {} ({} lines) in {:.2}s",
                staged_path.display(),
                slines,
                tn.elapsed().as_secs_f64()
            );
        }

        if !probe_only && out_path.is_some() {
            let mut t_entries = Vec::new();
            for td in &results_n {
                let p0 = &td.prime_variants[0];
                t_entries.push((
                    format!("{}_{}", td.track_name, td.div_label),
                    JsonValue::Object(vec![
                        ("b_rppw".into(), JsonValue::Float(td.b_rppw_only_f)),
                        ("b_scen".into(), JsonValue::Float(td.b_scen.to_f64())),
                        ("b_target".into(), JsonValue::Float(td.b_target.to_f64())),
                        ("intervals".into(), JsonValue::Int(td.intervals.len() as i128)),
                        ("primes_count".into(), JsonValue::Int(p0.primes.len() as i128)),
                        ("p_max".into(), JsonValue::Int(*p0.primes.last().unwrap() as i128)),
                    ]),
                ));
            }
            json_cases.push((n.to_string(), JsonValue::Object(t_entries)));
        }
    }

    if let Some(ref op) = out_path {
        let root = JsonValue::Object(vec![
            ("metric".into(), JsonValue::Str(metric.name().to_string())),
            ("shift_den".into(), JsonValue::Int(shift_den as i128)),
            ("m_grid".into(), JsonValue::Int(m_grid as i128)),
            ("elapsed_s".into(), JsonValue::Float(t0.elapsed().as_secs_f64())),
            ("cases".into(), JsonValue::Object(json_cases)),
        ]);
        let f = fs::File::create(op).unwrap();
        let mut bw = BufWriter::new(f);
        write_json_compact(&mut bw, &root).unwrap();
        eprintln!("[build-w --metric {}] Wrote {} in {:.2}s", metric.name(), op, t0.elapsed().as_secs_f64());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mix70_100_two_sided_grid_and_rpp_soundness() {
        let m = Metric::Mix70_100;
        let grids = build_two_sided_grids_for_n(m, 18, 24, 2);
        assert!(grids.iter().any(|g| !g.is_pos));
        for g in &grids {
            assert!(check_two_sided_grid_ok(g));
        }
        let wl = Q128::new(3, 2);
        let wh = Q128::new(8, 5);
        for r in 4..=8 {
            let ent = solve_two_sided_best(m, 18, r, wl, wh, &grids);
            let gd = grids.iter().find(|g| g.ctag == ent.ctag).unwrap();
            assert!(check_two_sided_entry_tail(gd, &ent));
        }
        let rows = compute_slice_metric(m, 18, 2, 256, wl, wh, 256, true);
        assert!(!rows.is_empty());
    }

    #[test]
    fn test_mix70_50_two_sided_grid_and_rpp_soundness() {
        let m = Metric::Mix70_50;
        let grids = build_two_sided_grids_for_n(m, 18, 24, 2);
        for g in &grids {
            assert!(check_two_sided_grid_ok(g));
        }
        let wl = Q128::new(3, 2);
        let wh = Q128::new(8, 5);
        let ent = solve_two_sided_best(m, 18, 6, wl, wh, &grids);
        let gd = grids.iter().find(|g| g.ctag == ent.ctag).unwrap();
        assert!(check_two_sided_entry_tail(gd, &ent));
        let rows = compute_slice_metric(m, 18, 2, 256, wl, wh, 256, true);
        assert!(!rows.is_empty());
    }

    #[test]
    fn test_hkz3_dp_nat_soundness_and_strict_gain() {
        // 1. Concrete binding `k = 19, m = 11` Track G shifted profile from `Hkz3Pooling.lean`
        let k19_fs_int: [i128; 11] = [30, 126, 272, 477, 755, 1141, 1660, 2330, 3193, 4297, 5736];
        let k19_fs: Vec<BigRat> = k19_fs_int
            .iter()
            .map(|&v| BigRat::from_i128(v, 100_000))
            .collect();
        let hkz3_k19 = hkz3_dp_nat(&k19_fs);
        assert!(check_pool_hkz3_nat(&hkz3_k19.fs_nat, &hkz3_k19.ps_nat));
        let p_hkz3_k19 = hkz3_p_last_rat(11, &hkz3_k19.ps_nat);
        let ds_hkz2_k19 = crate::staged_w::pav_exact_big(&k19_fs);
        let mut p_hkz2_k19 = BigRat::one();
        for d in &ds_hkz2_k19 {
            p_hkz2_k19 = p_hkz2_k19.mul(d);
        }
        assert!(
            p_hkz3_k19.to_f64() / p_hkz2_k19.to_f64() > 1.15,
            "Expected HKZ-3 / HKZ-2 > 1.15 on k19_m11_Fs, got {}",
            p_hkz3_k19.to_f64() / p_hkz2_k19.to_f64()
        );

        // 2. Real `Mix(.70, 1.0)` `R++` shifted `r = 6` profiles at `n = 18, 19, 20`
        let wl = Q128::new(3, 2);
        let wh = Q128::new(8, 5);
        for &n in &[18usize, 19, 20] {
            let r = 6usize;
            let m = n - 1 - r;
            let rows = compute_slice_metric(Metric::Mix70_100, n, 2, 256, wl, wh, 256, true);
            let avec = rpp_avec_from_rows(n, n - 4, &rows);
            let fs: Vec<BigRat> = (1..=m)
                .map(|j| {
                    let a_j = avec.get(j - 1).copied().unwrap_or(0);
                    q_to_big(flag_fdelta_q_with(n, j, a_j, 256))
                })
                .collect();
            let hkz3 = hkz3_dp_nat(&fs);
            assert!(check_pool_hkz3_nat(&hkz3.fs_nat, &hkz3.ps_nat));
            let p_hkz3 = hkz3_p_last_rat(m, &hkz3.ps_nat);
            let ds_hkz2 = crate::staged_w::pav_exact_big(&fs);
            let mut p_hkz2 = BigRat::one();
            for d in &ds_hkz2 {
                p_hkz2 = p_hkz2.mul(d);
            }
            assert!(
                p_hkz3 > p_hkz2,
                "Expected HKZ-3 product > HKZ-2 at n={} r={}: {} vs {}",
                n, r, p_hkz3.to_f64(), p_hkz2.to_f64()
            );
        }
    }
}
