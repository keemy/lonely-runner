//! Stage-2 witness synthesizers: PDD log certificates, Lagrange-(C, E') splits,
//! PDD ladders, Stage-0 Boost (`t3wBoost`, `rhoT3wBoost*`), and Wave N2 (`tailGe`, `tailLeLagrange`).

use crate::bigint::{BigRat, BigUint};
use crate::hw_rpp::{eta_for_mode, synthesize_lagrange_min_cert, synthesize_lagrange_mout_cert, HKZ3_SCALE};
use crate::qmath::{
    check_exp_div_pow, check_rho_t3w_boost_eta, check_rho_t3w_boost_sharp_eta,
    check_stage2_rho_t3w_eta, check_stage2_wcompl_eta, check_t3w_boost,
    check_t3w_boost_branch_a_sharp, check_t3w_boost_branch_b_range, check_t3w_boost_sharp,
    check_t3w_fj_closed, q_prod_cap_w_quartic_f, q_quartic_of_w_up_f64, synth_exp_div_pow_fast,
    synthesize_rat_log_cert_1, t3w_boost_branch_a_sharp_f, t3w_boost_branch_b_range_f, t3w_boost_f,
    t3w_boost_sharp_f, th2_quartic_w,
};
use crate::types::{
    BranchAClosure, ExpEndpointCert, FxHashMap, LagrangeCert, PddLogCert, PoolMode,
    QuarticStage2WitnessBoost, QuarticStage2WitnessFused, QuarticStage2WitnessIgnition,
    QuarticStage2WitnessN2, RatLogCert, Stage2BranchCoupledPddRow, Stage2BranchCoupledRow,
    Stage2LagrangeCoupledCert, Stage2LagrangeDmaxRow, Stage2LagrangePddBucket,
    Stage2LagrangePddLadderRow, Stage2LagrangePddRow, Stage2LagrangeSplitCert,
    Stage2LagrangeTailLeCert, Stage2LagrangeTailLeDmaxRow, Stage2LagrangeTailLePddRow,
    Stage2RhoT3wPddRow,
};
use std::collections::HashMap;
use std::sync::OnceLock;

// ============================================================================
// 1. PDD Arithmetic & Log Certificates
// ============================================================================

pub fn pdd_exp_nat(vp: u32, k: usize) -> u32 {
    let mut best = u32::MAX;
    let ku = k as u32;
    for a in 0..=vp {
        let v = (ku * a).max(vp) - (ku - 1) * a;
        if v < best {
            best = v;
        }
    }
    best
}

pub fn pdd_bonus_list(facs: &[(u64, u32)], k: usize) -> BigUint {
    let mut acc = BigUint::one();
    for &(p, vp) in facs {
        let e = pdd_exp_nat(vp, k);
        if e > 0 {
            acc = acc.mul(&BigUint::from_u64(p).pow(e));
        }
    }
    acc
}

pub fn pdd_loss_log(facs: &[(u64, u32)], k: usize) -> f64 {
    let mut loss = 0.0_f64;
    for &(p, vp) in facs {
        let keep = pdd_exp_nat(vp, k);
        if vp > keep {
            loss += ((vp - keep) as f64) * (p as f64).ln();
        }
    }
    loss
}

pub fn smallest_valid_gp(k: usize, n_q: &BigUint, facs: &[(u64, u32)], b0: &BigRat) -> u128 {
    let bonus = pdd_bonus_list(facs, k);
    let log_base = n_q.log_f64() + bonus.log_f64();
    let b0_f = b0.to_f64();
    if b0_f + 0.01 <= log_base {
        return 2;
    }
    let ea = (b0_f + 0.02 - log_base) / ((k - 1) as f64);
    if ea > 80.0 {
        return u128::MAX;
    }
    let mut gp = (ea.exp().ceil() as u128).max(2);
    while ((k - 1) as f64) * (gp as f64).ln() + log_base <= b0_f + 0.005 {
        gp += 1;
    }
    gp
}

// ============================================================================
// 2. Float Stage-2 Mu Tables & Per-Worker Cache
// ============================================================================

struct Stage2MuTables {
    c_tab: Vec<(f64, f64, f64)>,
    e_tab: Vec<(f64, f64, f64)>,
    e_fine_tab: Vec<(f64, f64, f64)>,
}

static MU_TABLES_BY_N: OnceLock<HashMap<usize, Stage2MuTables>> = OnceLock::new();

fn log_min_mout_f(n: usize, mu_f: f64) -> (f64, f64) {
    let nf = n as f64;
    let t_in = if mu_f == 0.0 {
        1.0
    } else {
        let (mut lo, mut hi) = (1e-10_f64, 1.0_f64);
        for _ in 0..36 {
            let mid = 0.5 * (lo + hi);
            let m2 = mid * mid;
            let m4 = m2 * m2;
            let m8 = m4 * m4;
            let op = 1.0 + mid;
            if mu_f * m8 * (8.0 + 7.0 * mid) / (op * op) <= 8.0 {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        0.5 * (lo + hi)
    };
    let ti8 = t_in.powi(8);
    let lm_in = 8.0 * t_in.ln() - mu_f * ti8 / (1.0 + t_in);
    let nm8 = (n - 8) as f64;
    let (mut lo, mut hi) = (1e-10_f64, 1.0_f64);
    for _ in 0..36 {
        let mid = 0.5 * (lo + hi);
        let m2 = mid * mid;
        let m4 = m2 * m2;
        let m8 = m4 * m4;
        if nm8 * mid + mu_f * m8 * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    let t_out = 0.5 * (lo + hi);
    let to8 = t_out.powi(8);
    let lm_out = 8.0 * t_out.ln() - nf * (1.0 + t_out).ln() - mu_f * to8 / (1.0 + t_out);
    (lm_in, lm_out)
}

fn get_mu_tables(n: usize) -> &'static Stage2MuTables {
    let mp = MU_TABLES_BY_N.get_or_init(|| {
        let mut h = HashMap::new();
        for nn in 17..=20 {
            let mut c_tab = Vec::with_capacity(60);
            c_tab.push((0.0, log_min_mout_f(nn, 0.0).0, log_min_mout_f(nn, 0.0).1));
            for p in -6..53 {
                let mu = 10.0_f64.powf((p as f64) * 0.5);
                let (li, lo) = log_min_mout_f(nn, mu);
                c_tab.push((mu, li, lo));
            }
            let mut e_tab = Vec::with_capacity(30);
            e_tab.push((0.0, log_min_mout_f(nn, 0.0).0, log_min_mout_f(nn, 0.0).1));
            for p in -6..21 {
                let mu = 2.0_f64.powf((p as f64) * 0.5);
                let (li, lo) = log_min_mout_f(nn, mu);
                e_tab.push((mu, li, lo));
            }
            let mut e_fine_tab = Vec::with_capacity(14);
            for &mu in &[0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0, 32.0] {
                let (li, lo) = log_min_mout_f(nn, mu);
                e_fine_tab.push((mu, li, lo));
            }
            h.insert(nn, Stage2MuTables { c_tab, e_tab, e_fine_tab });
        }
        h
    });
    &mp[&n]
}

#[derive(Default)]
pub struct Stage2Cache {
    pub min_cert: FxHashMap<BigRat, LagrangeCert>,
    pub mout_cert: FxHashMap<(usize, BigRat), LagrangeCert>,
    pub exp_div_pow: FxHashMap<(u32, BigRat, BigRat), (u32, BigRat)>,
    pub pow_ehi_elo: FxHashMap<u32, (BigUint, BigUint)>,
    pub pdd_log: FxHashMap<(usize, u128, BigRat), Option<PddLogCert>>,
    pub best_c: FxHashMap<(usize, usize, usize, u64, u64, i32), f64>,
    pub best_e: FxHashMap<(usize, usize, usize, u64, u64, bool), f64>,
    pub boost_dmax: FxHashMap<(PoolMode, usize, usize, bool, BigRat, BigRat, BigRat), QuarticStage2WitnessBoost>,
    pub boost_pdd: FxHashMap<(PoolMode, usize, usize, bool, BigRat, BigRat, BigRat, BigRat), QuarticStage2WitnessBoost>,
    pub n2_dmax: FxHashMap<(PoolMode, usize, usize, BigRat, BigRat, BigRat, Option<(usize, BigRat)>, Vec<(usize, BigRat)>, bool), QuarticStage2WitnessN2>,
    pub n2_pdd: FxHashMap<(PoolMode, usize, usize, BigRat, BigRat, BigRat, BigRat, Option<(usize, BigRat)>, Vec<(usize, BigRat)>, bool), QuarticStage2WitnessN2>,
    pub n3_dmax: FxHashMap<(PoolMode, usize, usize, bool, BigRat, BigRat, BigRat, Option<(usize, BigRat)>, Vec<(usize, BigRat)>, bool), QuarticStage2WitnessFused>,
    pub n3_pdd: FxHashMap<(PoolMode, usize, usize, bool, BigRat, BigRat, BigRat, BigRat, Option<(usize, BigRat)>, Vec<(usize, BigRat)>, bool), QuarticStage2WitnessFused>,
}

impl Stage2Cache {
    pub fn get_min_cert(&mut self, mu: &BigRat) -> LagrangeCert {
        if let Some(c) = self.min_cert.get(mu) {
            return c.clone();
        }
        let c = synthesize_lagrange_min_cert(mu);
        self.min_cert.insert(mu.clone(), c.clone());
        c
    }

    pub fn get_mout_cert(&mut self, n: usize, mu: &BigRat) -> LagrangeCert {
        let key = (n, mu.clone());
        if let Some(c) = self.mout_cert.get(&key) {
            return c.clone();
        }
        let c = synthesize_lagrange_mout_cert(n, mu);
        self.mout_cert.insert(key, c.clone());
        c
    }

    pub fn get_exp_div_pow(&mut self, m: u32, x: &BigRat, w: &BigRat) -> (u32, BigRat) {
        let key = (m, x.clone(), w.clone());
        if let Some(v) = self.exp_div_pow.get(&key) {
            return v.clone();
        }
        let v = synth_exp_div_pow_fast(m, x, w);
        self.exp_div_pow.insert(key, v.clone());
        v
    }

    pub fn pow_ehi_elo(&mut self, m_c: u32) -> (BigUint, BigUint) {
        if let Some(v) = self.pow_ehi_elo.get(&m_c) {
            return v.clone();
        }
        let ehi = BigUint::from_u64(13_591_409_143).pow(m_c);
        let elo = BigUint::from_u64(5_000_000_000).pow(m_c);
        self.pow_ehi_elo.insert(m_c, (ehi.clone(), elo.clone()));
        (ehi, elo)
    }

    pub fn check_pdd_log_cert(
        &mut self,
        k: usize,
        n_q: &BigUint,
        facs: &[(u64, u32)],
        g_val: u128,
        b_thresh: &BigRat,
        cert: PddLogCert,
    ) -> bool {
        if k < 2 || g_val < 1 || cert.d_c < 1 {
            return false;
        }
        let pdd_n = BigUint::from_u128(g_val)
            .pow((k - 1) as u32)
            .mul(n_q)
            .mul(&pdd_bonus_list(facs, k));
        if pdd_n.is_zero() {
            return false;
        }
        let lhs_b = b_thresh.add(&BigRat::from_i128((cert.k_c as i128) * (cert.c_c as i128), cert.d_c as i128));
        if lhs_b > BigRat::from_int(cert.m_c as i128) {
            return false;
        }
        let (ehi, elo) = self.pow_ehi_elo(cert.m_c);
        let lhs = ehi.mul(&BigUint::from_u64(cert.d_c).pow(cert.k_c));
        let rhs = pdd_n.mul(&elo).mul(&BigUint::from_u64(cert.c_c + cert.d_c).pow(cert.k_c));
        lhs < rhs
    }

    pub fn synthesize_log_gt_cert(&mut self, b_thresh: &BigRat, n_val: &BigUint) -> Option<PddLogCert> {
        let log_n = n_val.log_f64();
        let b_f = b_thresh.to_f64();
        if log_n <= b_f + 1e-7 {
            return None;
        }
        let m_ceil = b_thresh.ceil_nonneg().to_u64()? as u32;
        if (m_ceil as f64) < log_n - 1e-5 {
            let (ehi, elo) = self.pow_ehi_elo(m_ceil);
            if ehi < n_val.mul(&elo) {
                return Some(PddLogCert {
                    m_c: m_ceil,
                    k_c: 0,
                    c_c: 0,
                    d_c: 1,
                });
            }
        }
        let mut m_c = b_thresh.floor_nonneg_i64() as u32 + 1;
        let mut rem = BigRat::from_int(m_c as i128).sub(b_thresh);
        if !rem.is_pos() {
            m_c += 1;
            rem = BigRat::from_int(m_c as i128).sub(b_thresh);
        }
        let (ehi, elo) = self.pow_ehi_elo(m_c);
        let gap = (log_n - b_f).max(1e-6);
        let rem_f = rem.to_f64();
        let k_need = ((rem_f * rem_f / gap).ceil() as u32).max(1);
        let mut k_cands = Vec::new();
        for kc in [1u32, 2, 4, 8, 16, k_need, 2 * k_need, 4 * k_need] {
            if kc <= 4096 && !k_cands.contains(&kc) {
                k_cands.push(kc);
            }
        }
        let m_c_rat = BigRat::from_int(m_c as i128);
        for k_c in k_cands {
            let target = rem.div(&BigRat::from_int(k_c as i128));
            for &d_c in &[10u64, 50, 200, 1000, 10000] {
                let c_c = target.mul(&BigRat::from_int(d_c as i128)).floor_nonneg_i64();
                if c_c <= 0 {
                    continue;
                }
                let c_u = c_c as u64;
                if b_thresh.add(&BigRat::from_i128((k_c as i128) * (c_u as i128), d_c as i128)) <= m_c_rat {
                    let lhs = ehi.mul(&BigUint::from_u64(d_c).pow(k_c));
                    let rhs = n_val.mul(&elo).mul(&BigUint::from_u64(c_u + d_c).pow(k_c));
                    if lhs < rhs {
                        return Some(PddLogCert { m_c, k_c, c_c: c_u, d_c });
                    }
                }
            }
        }
        None
    }

    pub fn synthesize_fast_pdd_log_cert(
        &mut self,
        k: usize,
        n_q: &BigUint,
        facs: &[(u64, u32)],
        g_val: u128,
        b0: &BigRat,
    ) -> Option<PddLogCert> {
        let key = (k, g_val, b0.clone());
        if let Some(&v) = self.pdd_log.get(&key) {
            return v;
        }
        let pdd_n = BigUint::from_u128(g_val)
            .pow((k - 1) as u32)
            .mul(n_q)
            .mul(&pdd_bonus_list(facs, k));
        let res = self.synthesize_log_gt_cert(b0, &pdd_n).filter(|&c| {
            self.check_pdd_log_cert(k, n_q, facs, g_val, b0, c)
        });
        self.pdd_log.insert(key, res);
        res
    }

    pub fn best_c_f(&mut self, n: usize, k: usize, r_c: usize, w_lo: f64, w_hi: f64, rho_bkt: i32) -> f64 {
        let key = (n, k, r_c, w_lo.to_bits(), w_hi.to_bits(), rho_bkt);
        if let Some(&v) = self.best_c.get(&key) {
            return v;
        }
        let c_tab = &get_mu_tables(n).c_tab;
        let nc = c_tab.len();
        let rho_up = ((rho_bkt as f64) / 200.0).exp();
        let rw_lo = rho_up * w_lo;
        let rw_hi = rho_up * w_hi;
        let k_lwlo = (k as f64) * w_lo.ln();
        let k_lwhi = (k as f64) * w_hi.ln();
        let rcf = r_c as f64;
        let kr = (k - r_c) as f64;
        let (_, lmi0, lmo0) = c_tab[0];
        let v0 = (-k_lwlo).max(-k_lwhi) + rcf * lmi0 + kr * lmo0;
        let (mut lo, mut hi) = (1usize, nc - 1);
        while hi - lo > 3 {
            let m1 = lo + (hi - lo) / 3;
            let m2 = hi - (hi - lo) / 3;
            let (mu1, lmi1, lmo1) = c_tab[m1];
            let f1 = (mu1 * rw_lo - k_lwlo).max(mu1 * rw_hi - k_lwhi) + rcf * lmi1 + kr * lmo1;
            let (mu2, lmi2, lmo2) = c_tab[m2];
            let f2 = (mu2 * rw_lo - k_lwlo).max(mu2 * rw_hi - k_lwhi) + rcf * lmi2 + kr * lmo2;
            if f1 < f2 { hi = m2; } else { lo = m1; }
        }
        let mut best_c = v0;
        for idx in lo..=hi {
            let (mu, lmi, lmo) = c_tab[idx];
            let vc = (mu * rw_lo - k_lwlo).max(mu * rw_hi - k_lwhi) + rcf * lmi + kr * lmo;
            if vc < best_c {
                best_c = vc;
            }
        }
        self.best_c.insert(key, best_c);
        best_c
    }

    pub fn best_e_f(&mut self, n: usize, k: usize, r_e: usize, w_lo: f64, w_hi: f64, is_sharp: bool) -> f64 {
        let key = (n, k, r_e, w_lo.to_bits(), w_hi.to_bits(), is_sharp);
        if let Some(&v) = self.best_e.get(&key) {
            return v;
        }
        let e_tab = &get_mu_tables(n).e_tab;
        let e = n - k;
        let ef = e as f64;
        let ref_ = r_e as f64;
        let emre = (e - r_e) as f64;
        let beta = if is_sharp { 0.5 } else { 0.0 };
        let log_wlo = w_lo.ln();
        let log_whi = w_hi.ln();
        let n_log2 = (n as f64) * std::f64::consts::LN_2;
        let mut best_e = 1e18_f64;
        for &(mu, lmi, lmo) in e_tab {
            let end_e = (mu * (w_lo - beta) - ef * log_wlo).max(mu * (w_hi - beta) - ef * log_whi);
            let ve = if is_sharp {
                if r_e >= 1 && r_e + 1 <= e {
                    let v1 = end_e + ((r_e - 1) as f64) * lmi + emre * lmo;
                    let v2 = -n_log2 + end_e + ref_ * lmi + ((e - 1 - r_e) as f64) * lmo;
                    v1.max(v2)
                } else if r_e >= 1 {
                    end_e + ((r_e - 1) as f64) * lmi + emre * lmo
                } else {
                    -n_log2 + end_e + ref_ * lmi + ((e - 1 - r_e) as f64) * lmo
                }
            } else {
                end_e + ref_ * lmi + emre * lmo
            };
            if ve < best_e {
                best_e = ve;
            }
        }
        self.best_e.insert(key, best_e);
        best_e
    }

    pub fn stage2_lagrange_log_f(&mut self, n: usize, k: usize, r: usize, w_lo: f64, w_hi: f64, rho: f64) -> f64 {
        let is_sharp = rho < 0.5 / w_hi;
        let e = n - k;
        let rc_min = r.saturating_sub(e);
        let rc_max = r.min(k);
        let rho_bkt = (rho.max(1e-300).ln() * 200.0).ceil() as i32;
        let mut worst = -1e18_f64;
        for r_c in rc_min..=rc_max {
            let tot = self.best_c_f(n, k, r_c, w_lo, w_hi, rho_bkt)
                + self.best_e_f(n, k, r - r_c, w_lo, w_hi, is_sharp);
            if tot > worst {
                worst = tot;
            }
        }
        worst
    }
}

// ============================================================================
// 3. Float Stage-2 Pre-Screeners
// ============================================================================

#[allow(clippy::too_many_arguments)]
pub fn fast_s2_check_jk_float(
    n: usize,
    j: usize,
    kk: usize,
    w_lo_f: f64,
    w_hi_f: f64,
    fv: f64,
    eta_sq_f: f64,
    b_pdd_f: f64,
    b_lower_f: f64,
    log_nq_f: f64,
    log_d_base: f64,
    pdd_losses: &[f64],
    dmax_tab: &[u64],
    r: usize,
    ll_cur_f: f64,
    margin_pad: f64,
    allow_pdd_ladder: bool,
    cache: &mut Stage2Cache,
) -> bool {
    let gap_k = 1.0 / ((kk + 1) as f64) - 1.0 / ((n + 1) as f64);
    let gap_k_sq = gap_k * gap_k;
    if 0.5 * fv <= gap_k_sq + 1e-15 {
        return true;
    }
    let qpc = q_prod_cap_w_quartic_f(256, w_hi_f, j);
    let th2 = qpc * (fv / (j as f64)).powi(j as i32) / eta_sq_f;
    let e = n - kk;
    let has_dmax = e < dmax_tab.len();
    let d_max = if has_dmax { dmax_tab[e] } else { 0 };
    if has_dmax {
        let d2 = (d_max as f64) * (d_max as f64);
        if (1.0 - d2 * th2) * w_lo_f > 0.5 * (e as f64) + 1e-9 {
            return true;
        }
        let w_c = (d2 * th2 * w_hi_f).min(0.5);
        if q_quartic_of_w_up_f64(256, w_c) * (0.25 * fv) <= gap_k_sq - 1e-12 {
            return true;
        }
        let rho = d2 * th2;
        if rho < 0.999 {
            let lg = cache.stage2_lagrange_log_f(n, kk, r, w_lo_f, w_hi_f, rho);
            if 0.5 * (lg + (n as f64) * ll_cur_f) < b_lower_f - margin_pad {
                return true;
            }
        }
    }
    let log_neff = log_nq_f + log_d_base - pdd_losses[kk];
    let g_p: u128 = if b_pdd_f <= log_neff {
        2
    } else {
        let ea = (b_pdd_f + 0.03 - log_neff) / ((kk - 1) as f64);
        if ea > 80.0 {
            u128::MAX
        } else {
            ((ea.exp().floor() as u128) + 1).max(2)
        }
    };
    if g_p < u128::MAX && th2 > 0.0 {
        let log_rho_p = 2.0 * ((g_p - 1).max(1) as f64).ln() + th2.ln();
        if log_rho_p < 0.0 {
            let rho_p = log_rho_p.exp();
            if (1.0 - rho_p) * w_lo_f > 0.5 * (e as f64) + 1e-9 {
                return true;
            }
            let w_c = (rho_p * w_hi_f).min(0.5);
            if q_quartic_of_w_up_f64(256, w_c) * (0.25 * fv) <= gap_k_sq - 1e-12 {
                return true;
            }
            if rho_p < 0.999 {
                let lg_p = cache.stage2_lagrange_log_f(n, kk, r, w_lo_f, w_hi_f, rho_p);
                if 0.5 * (lg_p + (n as f64) * ll_cur_f) < b_lower_f - margin_pad {
                    return true;
                }
            }
        }
    }
    if allow_pdd_ladder && th2 > 0.0 {
        let g_top: u128 = if has_dmax { g_p.min((d_max as u128) + 1) } else { g_p };
        if g_top >= 3 && g_top < (u128::MAX / 2) {
            let log_th2 = th2.ln();
            let log_rho_top = 2.0 * ((g_top - 1) as f64).ln() + log_th2;
            if log_rho_top < -0.001 {
                let rho_top = log_rho_top.exp();
                let mut cur = 1u128;
                for _ in 0..12 {
                    let b_lo_c = if cur == 1 {
                        b_lower_f
                    } else {
                        ((kk - 1) as f64) * (cur as f64).ln() + log_neff - 0.05
                    };
                    if 0.5 * (cache.stage2_lagrange_log_f(n, kk, r, w_lo_f, w_hi_f, rho_top) + (n as f64) * ll_cur_f)
                        < b_lo_c - margin_pad
                    {
                        return true;
                    }
                    let (mut lo_l, mut hi_l) = ((cur as f64).ln(), ((g_top - 1) as f64).ln());
                    let mut best_d = 0u128;
                    let rho_cur = (2.0 * lo_l + log_th2).exp();
                    if rho_cur < 0.999
                        && 0.5 * (cache.stage2_lagrange_log_f(n, kk, r, w_lo_f, w_hi_f, rho_cur) + (n as f64) * ll_cur_f)
                            < b_lo_c - margin_pad
                    {
                        best_d = cur;
                        for _ in 0..12 {
                            let mid_l = 0.5 * (lo_l + hi_l);
                            let mid_d = (mid_l.exp() as u128).clamp(cur, g_top - 1);
                            let rho_m = (2.0 * (mid_d as f64).ln() + log_th2).exp();
                            if rho_m < 0.999
                                && 0.5 * (cache.stage2_lagrange_log_f(n, kk, r, w_lo_f, w_hi_f, rho_m) + (n as f64) * ll_cur_f)
                                    < b_lo_c - margin_pad
                            {
                                best_d = mid_d;
                                lo_l = mid_l;
                            } else {
                                hi_l = mid_l;
                            }
                        }
                    }
                    if best_d < cur {
                        return false;
                    }
                    cur = best_d + 1;
                    if cur >= g_top {
                        return true;
                    }
                }
            }
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
pub fn fast_s2_check_jk_nolag_float(
    n: usize,
    j: usize,
    kk: usize,
    w_lo_f: f64,
    w_hi_f: f64,
    fv: f64,
    eta_sq_f: f64,
    b_pdd_f: f64,
    log_nq_f: f64,
    log_d_base: f64,
    pdd_losses: &[f64],
    dmax_tab: &[u64],
) -> bool {
    let gap_k = 1.0 / ((kk + 1) as f64) - 1.0 / ((n + 1) as f64);
    let gap_k_sq = gap_k * gap_k;
    if 0.5 * fv <= gap_k_sq + 1e-15 {
        return true;
    }
    let qpc = q_prod_cap_w_quartic_f(256, w_hi_f, j);
    let th2 = qpc * (fv / (j as f64)).powi(j as i32) / eta_sq_f;
    let e = n - kk;
    if e < dmax_tab.len() {
        let d2 = (dmax_tab[e] as f64) * (dmax_tab[e] as f64);
        if (1.0 - d2 * th2) * w_lo_f > 0.5 * (e as f64) + 1e-9 {
            return true;
        }
        let w_c = (d2 * th2 * w_hi_f).min(0.5);
        if q_quartic_of_w_up_f64(256, w_c) * (0.25 * fv) <= gap_k_sq - 1e-12 {
            return true;
        }
    }
    let log_neff = log_nq_f + log_d_base - pdd_losses[kk];
    let g_p: u128 = if b_pdd_f <= log_neff {
        2
    } else {
        let ea = (b_pdd_f + 0.03 - log_neff) / ((kk - 1) as f64);
        if ea > 80.0 {
            return false;
        }
        ((ea.exp().floor() as u128) + 1).max(2)
    };
    if th2 > 0.0 {
        let log_rho_p = 2.0 * ((g_p - 1).max(1) as f64).ln() + th2.ln();
        if log_rho_p < 0.0 {
            let rho_p = log_rho_p.exp();
            if (1.0 - rho_p) * w_lo_f > 0.5 * (e as f64) + 1e-9 {
                return true;
            }
            let w_c = (rho_p * w_hi_f).min(0.5);
            if q_quartic_of_w_up_f64(256, w_c) * (0.25 * fv) <= gap_k_sq - 1e-12 {
                return true;
            }
        }
    }
    false
}

// ============================================================================
// 4. Exact Stage-2 Lagrange Split & `.ign` Witness Synthesizer
// ============================================================================

pub fn snap_clean_mu(mu_f: f64) -> BigRat {
    if mu_f < 0.05 {
        return BigRat::zero();
    }
    if mu_f < 20.0 {
        return BigRat::from_i128((mu_f * 4.0).round() as i128, 4);
    }
    if mu_f < 200.0 {
        return BigRat::from_int(mu_f.round() as i128);
    }
    let exp = (mu_f.log10().floor() as i32) - 1;
    let mant = ((mu_f / 10.0_f64.powi(exp)).round() as u64).max(1);
    if exp >= 0 {
        let p10 = BigUint::from_u64(10).pow(exp as u32);
        BigRat::from_big(false, p10.mul_u64(mant), BigUint::one())
    } else {
        let p10 = BigUint::from_u64(10).pow((-exp) as u32);
        BigRat::from_big(false, BigUint::from_u64(mant), p10)
    }
}

#[inline]
fn eval_m_in_out_f(n: usize, mu_f: f64) -> (f64, f64) {
    let nf = n as f64;
    if mu_f <= 0.0 {
        let nm8 = (n - 8) as f64;
        let t_out = if nm8 <= 8.0 { 1.0 } else { 8.0 / nm8 };
        let lm_out = 8.0 * t_out.ln() - nf * (1.0 + t_out).ln();
        return (0.0, lm_out);
    }
    let t_est = (1.0 / mu_f).powf(0.125).clamp(1e-12, 1.0);
    let t_in = if mu_f * 15.0 / 4.0 <= 8.0 {
        1.0
    } else {
        // Solve g(t) = mu * t^8 * (8 + 7t) - 8 * (1 + t)^2 = 0 on [lo_i, hi_i] via safeguarded Newton
        let mut lo_i = (t_est * 0.5).max(1e-12);
        let mut hi_i = (t_est * 2.0).min(1.0);
        let mut t = t_est.clamp(lo_i, hi_i);
        for _ in 0..7 {
            let t2 = t * t;
            let t4 = t2 * t2;
            let t7 = t4 * t2 * t;
            let t8 = t7 * t;
            let op = 1.0 + t;
            let g = mu_f * t8 * (8.0 + 7.0 * t) - 8.0 * op * op;
            if g <= 0.0 {
                lo_i = t;
            } else {
                hi_i = t;
            }
            if hi_i - lo_i <= 1e-11 * hi_i {
                break;
            }
            let gp = mu_f * t7 * (64.0 + 63.0 * t) - 16.0 * op;
            let next = if gp > 0.0 { t - g / gp } else { 0.5 * (lo_i + hi_i) };
            t = if next > lo_i && next < hi_i {
                next
            } else {
                0.5 * (lo_i + hi_i)
            };
        }
        t
    };
    let ti4 = (t_in * t_in) * (t_in * t_in);
    let lm_in = 8.0 * t_in.ln() - mu_f * (ti4 * ti4) / (1.0 + t_in);

    let nm8 = (n - 8) as f64;
    let t_out = if nm8 + mu_f * 7.5 <= 8.0 {
        1.0
    } else {
        // Solve h(t) = nm8 * t * (1 + t) + mu * t^8 * (8 + 7t) - 8 * (1 + t) = 0 on [lo_o, hi_o]
        let mut lo_o = 1e-12_f64;
        let mut hi_o = t_in.min(1.0);
        let mut t = (8.0 / (nm8 + 8.0)).min(hi_o).max(lo_o);
        for _ in 0..8 {
            let t2 = t * t;
            let t4 = t2 * t2;
            let t7 = t4 * t2 * t;
            let t8 = t7 * t;
            let op = 1.0 + t;
            let h = (nm8 * t - 8.0) * op + mu_f * t8 * (8.0 + 7.0 * t);
            if h <= 0.0 {
                lo_o = t;
            } else {
                hi_o = t;
            }
            if hi_o - lo_o <= 1e-11 * hi_o {
                break;
            }
            let hp = nm8 * (1.0 + 2.0 * t) - 8.0 + mu_f * t7 * (64.0 + 63.0 * t);
            let next = if hp > 0.0 { t - h / hp } else { 0.5 * (lo_o + hi_o) };
            t = if next > lo_o && next < hi_o {
                next
            } else {
                0.5 * (lo_o + hi_o)
            };
        }
        t
    };
    let to4 = (t_out * t_out) * (t_out * t_out);
    let lm_out = 8.0 * t_out.ln() - nf * (1.0 + t_out).ln() - mu_f * (to4 * to4) / (1.0 + t_out);
    (lm_in, lm_out)
}

#[allow(clippy::too_many_arguments)]
fn split_choose_mu_f(
    n: usize,
    k: usize,
    r_c: usize,
    r_e: usize,
    is_sharp: bool,
    w_lo_f: f64,
    w_hi_f: f64,
    rho_f: f64,
    budget_log: Option<f64>,
) -> (f64, f64) {
    let e = n - k;
    let lw_lo = w_lo_f.ln();
    let lw_hi = w_hi_f.ln();
    let beta_f = if is_sharp { 0.5 } else { 0.0 };
    let n_log2 = (n as f64) * std::f64::consts::LN_2;
    let kf = k as f64;
    let ef = e as f64;
    let rcf = r_c as f64;
    let kmrc = (k - r_c) as f64;
    let ref_ = r_e as f64;
    let emre = (e - r_e) as f64;

    let eval_c = |mu_f: f64| -> f64 {
        let (lmi, lmo) = eval_m_in_out_f(n, mu_f);
        let end_c = (mu_f * rho_f * w_lo_f - kf * lw_lo).max(mu_f * rho_f * w_hi_f - kf * lw_hi);
        end_c + rcf * lmi + kmrc * lmo
    };
    let eval_e = |mu_f: f64| -> f64 {
        let (lmi, lmo) = eval_m_in_out_f(n, mu_f);
        let end_e = (mu_f * (w_lo_f - beta_f) - ef * lw_lo).max(mu_f * (w_hi_f - beta_f) - ef * lw_hi);
        if is_sharp {
            let mut best = -1e300_f64;
            if r_e >= 1 {
                best = best.max(end_e + ((r_e - 1) as f64) * lmi + emre * lmo);
            }
            if r_e + 1 <= e {
                best = best.max(-n_log2 + end_e + ref_ * lmi + ((e - 1 - r_e) as f64) * lmo);
            }
            best
        } else {
            end_e + ref_ * lmi + emre * lmo
        }
    };

    let mu_opt_c = kf / (rho_f * 0.5 * (w_lo_f + w_hi_f)).max(1e-36);
    let m_facs = [0.04, 0.10, 0.22, 0.45, 0.70, 0.90, 1.0, 1.25, 1.6, 2.2, 3.2];
    let mut c_cands = [0.0_f64; 12];
    let mut nc = 1usize;
    c_cands[0] = 0.0;
    for &mf in &m_facs {
        let v = mu_opt_c * mf;
        if v <= 1e36 {
            c_cands[nc] = v;
            nc += 1;
        }
    }
    let e_cands = [0.0, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 256.0];

    let mut chosen_mc = None;
    let mut chosen_me = None;
    if let Some(bl) = budget_log {
        let vc0 = eval_c(0.0);
        let ve0 = eval_e(0.0);
        if vc0 + ve0 <= bl {
            chosen_mc = Some(0.0);
            chosen_me = Some(0.0);
        } else {
            for &mc in &c_cands[..nc] {
                if eval_c(mc) + ve0 <= bl {
                    chosen_mc = Some(mc);
                    chosen_me = Some(0.0);
                    break;
                }
            }
            if chosen_mc.is_none() {
                let mut best_mc_tmp = c_cands[0];
                let mut vc_best = eval_c(best_mc_tmp);
                for &mc in &c_cands[1..nc] {
                    let v = eval_c(mc);
                    if v < vc_best {
                        vc_best = v;
                        best_mc_tmp = mc;
                    }
                }
                for &me in &e_cands {
                    let ve = eval_e(me);
                    if vc_best + ve <= bl {
                        chosen_me = Some(me);
                        for &mc in &c_cands[..nc] {
                            if eval_c(mc) + ve <= bl {
                                chosen_mc = Some(mc);
                                break;
                            }
                        }
                        if chosen_mc.is_none() {
                            chosen_mc = Some(best_mc_tmp);
                        }
                        break;
                    }
                }
            }
        }
    }

    match (chosen_mc, chosen_me) {
        (Some(mc), Some(me)) => (mc, me),
        _ => {
            let mut best_mc = c_cands[0];
            let mut vc_b = eval_c(best_mc);
            for &mc in &c_cands[1..nc] {
                let v = eval_c(mc);
                if v < vc_b {
                    vc_b = v;
                    best_mc = mc;
                }
            }
            let mut best_me = e_cands[0];
            let mut ve_b = eval_e(best_me);
            for &me in &e_cands[1..] {
                let v = eval_e(me);
                if v < ve_b {
                    ve_b = v;
                    best_me = me;
                }
            }
            if best_me > 0.0 {
                let base_me = best_me;
                for &fac in &[0.65, 0.8, 1.0, 1.25, 1.55] {
                    let cand = base_me * fac;
                    let v = eval_e(cand);
                    if v < ve_b {
                        ve_b = v;
                        best_me = cand;
                    }
                }
            }
            (best_mc, best_me)
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_stage2_split_cert_fast(
    n: usize,
    k: usize,
    r_c: usize,
    r_e: usize,
    is_sharp: bool,
    w_lo: &BigRat,
    w_hi: &BigRat,
    rho_hi: &BigRat,
    budget_log: Option<f64>,
    cache: &mut Stage2Cache,
) -> (BigRat, Stage2LagrangeSplitCert) {
    let e = n - k;
    let (mc_f, me_f) = split_choose_mu_f(
        n, k, r_c, r_e, is_sharp, w_lo.to_f64(), w_hi.to_f64(), rho_hi.to_f64(), budget_log,
    );
    let mu_c = snap_clean_mu(mc_f);
    let mu_e = snap_clean_mu(me_f);
    let beta = if is_sharp { BigRat::half() } else { BigRat::zero() };

    let min_c = cache.get_min_cert(&mu_c);
    let mout_c = cache.get_mout_cert(n, &mu_c);
    let (k_lo_c, cap_lo_c) = cache.get_exp_div_pow(k as u32, &mu_c.mul(rho_hi).mul(w_lo), w_lo);
    let (k_hi_c, cap_hi_c) = cache.get_exp_div_pow(k as u32, &mu_c.mul(rho_hi).mul(w_hi), w_hi);
    let end_c = ExpEndpointCert {
        k_lo: k_lo_c,
        k_hi: k_hi_c,
        bound: if cap_lo_c >= cap_hi_c { cap_lo_c } else { cap_hi_c },
    };

    let min_e = cache.get_min_cert(&mu_e);
    let mout_e = cache.get_mout_cert(n, &mu_e);
    let (k_lo_e, cap_lo_e) = cache.get_exp_div_pow(e as u32, &mu_e.mul(&w_lo.sub(&beta)), w_lo);
    let (k_hi_e, cap_hi_e) = cache.get_exp_div_pow(e as u32, &mu_e.mul(&w_hi.sub(&beta)), w_hi);
    let end_e = ExpEndpointCert {
        k_lo: k_lo_e,
        k_hi: k_hi_e,
        bound: if cap_lo_e >= cap_hi_e { cap_lo_e } else { cap_hi_e },
    };

    let c_val = end_c
        .bound
        .mul(&min_c.bound.pow(r_c as u32))
        .mul(&mout_c.bound.pow((k - r_c) as u32));
    let e_val = if is_sharp {
        let mut ev = BigRat::zero();
        if r_e >= 1 {
            let v1 = end_e
                .bound
                .mul(&min_e.bound.pow((r_e - 1) as u32))
                .mul(&mout_e.bound.pow((e - r_e) as u32));
            if v1 > ev { ev = v1; }
        }
        if r_e + 1 <= e {
            let two_neg_n = BigRat::from_i128(1, 2).pow(n as u32);
            let v2 = two_neg_n
                .mul(&end_e.bound)
                .mul(&min_e.bound.pow(r_e as u32))
                .mul(&mout_e.bound.pow((e - 1 - r_e) as u32));
            if v2 > ev { ev = v2; }
        }
        ev
    } else {
        end_e
            .bound
            .mul(&min_e.bound.pow(r_e as u32))
            .mul(&mout_e.bound.pow((e - r_e) as u32))
    };

    (
        c_val.mul(&e_val),
        Stage2LagrangeSplitCert {
            min_c,
            mout_c,
            end_c,
            min_e,
            mout_e,
            end_e,
        },
    )
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_stage2_dmax_eta_row(
    n: usize,
    k: usize,
    r: usize,
    j: usize,
    d_max: u128,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fj: &BigRat,
    eta_sq: &BigRat,
    lam_hi: &BigRat,
    b_lower: &BigRat,
    m_grid: u64,
    cache: &mut Stage2Cache,
) -> Option<Stage2LagrangeDmaxRow> {
    let th2 = th2_quartic_w(m_grid, j as u32, w_hi, fj, eta_sq);
    let d_big = BigUint::from_u128(d_max);
    let rho_hi = BigRat::from_big(false, d_big.mul(&d_big), BigUint::one()).mul(&th2);
    if rho_hi >= BigRat::one() {
        return None;
    }
    let b_lo_f = b_lower.to_f64();
    let lam_log_f = lam_hi.log_abs_f64();
    let lg_f = cache.stage2_lagrange_log_f(n, k, r, w_lo.to_f64(), w_hi.to_f64(), rho_hi.to_f64());
    if 0.5 * (lg_f + (n as f64) * lam_log_f) >= b_lo_f - 0.005 {
        return None;
    }
    let is_sharp = rho_hi < BigRat::from_int(2).mul(w_hi).recip();
    let rc_min = r.saturating_sub(n - k);
    let rc_max = r.min(k);
    let budget_log = 2.0 * b_lo_f - (n as f64) * lam_log_f - 0.65;
    let mut split_certs = Vec::with_capacity(rc_max + 1 - rc_min);
    let mut max_lag = BigRat::zero();
    for r_c in rc_min..=rc_max {
        let r_e = r - r_c;
        let (mut bound_s, mut scert) = synthesize_stage2_split_cert_fast(
            n, k, r_c, r_e, is_sharp, w_lo, w_hi, &rho_hi, Some(budget_log), cache,
        );
        if 0.5 * (bound_s.log_abs_f64() + (n as f64) * lam_log_f) >= b_lo_f - 0.004 {
            let (b2, s2) = synthesize_stage2_split_cert_fast(
                n, k, r_c, r_e, is_sharp, w_lo, w_hi, &rho_hi, None, cache,
            );
            bound_s = b2;
            scert = s2;
            if 0.5 * (bound_s.log_abs_f64() + (n as f64) * lam_log_f) >= b_lo_f - 1e-4 {
                return None;
            }
        }
        if bound_s > max_lag {
            max_lag = bound_s;
        }
        split_certs.push(scert);
    }
    let lag_bound = BigRat::simplest_in_interval_raw(
        &max_lag.num,
        &max_lag.den,
        &max_lag.num.mul_u64(201),
        &max_lag.den.mul_u64(200),
    );
    let lam_q = BigRat::simplest_in_interval_raw(
        &lam_hi.num,
        &lam_hi.den,
        &lam_hi.num.mul_u64(1001),
        &lam_hi.den.mul_u64(1000),
    );
    let x_u = lag_bound.mul(&lam_q.pow(n as u32));
    if 0.5 * x_u.log_abs_f64() >= b_lo_f - 1e-4 {
        return None;
    }
    let (cm, ct, cr) = synthesize_rat_log_cert_1(&x_u, b_lower)?;
    Some(Stage2LagrangeDmaxRow {
        lag_bound,
        is_sharp,
        split_certs,
        lam_hi: lam_q,
        u_cert: RatLogCert { m: cm, t: ct, r_rem: cr },
    })
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_stage2_witness_ign(
    mode: PoolMode,
    n: usize,
    k: usize,
    r: usize,
    m: usize,
    j: usize,
    d_cell: u128,
    p_prev_nat: &BigUint,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fj: &BigRat,
    b0: &BigRat,
    b_lower: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    allow_pdd_ladder: bool,
    dmax_tab: &[u64],
    cache: &mut Stage2Cache,
) -> Option<QuarticStage2WitnessIgnition> {
    if check_t3w_fj_closed(n as i32, k as i32, fj) {
        return None;
    }
    let eta_sq = eta_for_mode(mode, j);
    let e = n - k;
    let has_dmax = e < dmax_tab.len();
    let d_max = if has_dmax { dmax_tab[e] } else { 0 };

    // 1. wComplDmax
    if has_dmax {
        for &m_th2 in &[16u64, 64, 256] {
            if check_stage2_wcompl_eta(n as i32, k as i32, j as u32, m_th2, d_max as u128, w_lo, w_hi, fj, &eta_sq) {
                return Some(QuarticStage2WitnessIgnition::WComplDmax { m_grid: m_th2 });
            }
        }
    }
    // 2. rhoT3wDmax
    if has_dmax {
        for &m_th2 in &[16u64, 64, 256] {
            if check_stage2_rho_t3w_eta(n as i32, k as i32, j as u32, m_th2, d_max as u128, w_hi, fj, &eta_sq) {
                return Some(QuarticStage2WitnessIgnition::RhoT3wDmax { m_grid: m_th2 });
            }
        }
    }

    let gp = smallest_valid_gp(k, n_q, facs, b0);
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let fj_div_j_pow = (fj.to_f64() / (j as f64)).powi(j as i32);
    let eta_sq_f = eta_sq.to_f64();
    let th2_approx = q_prod_cap_w_quartic_f(256, w_hi_f, j) * fj_div_j_pow / eta_sq_f;
    let gp_feasible = gp < u128::MAX
        && th2_approx > 0.0
        && (2.0 * ((gp - 1).max(1) as f64).ln() + th2_approx.ln() < 0.05);

    // 3. wComplPdd
    if gp_feasible {
        for &m_th2 in &[16u64, 64, 256] {
            if check_stage2_wcompl_eta(n as i32, k as i32, j as u32, m_th2, gp - 1, w_lo, w_hi, fj, &eta_sq) {
                if let Some(pdd_c) = cache.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0) {
                    return Some(QuarticStage2WitnessIgnition::WComplPdd {
                        m_grid: m_th2,
                        row: Stage2RhoT3wPddRow { gp, pdd: pdd_c },
                    });
                }
            }
        }
    }
    // 4. rhoT3wPdd
    if gp_feasible {
        for &m_th2 in &[16u64, 64, 256] {
            if check_stage2_rho_t3w_eta(n as i32, k as i32, j as u32, m_th2, gp - 1, w_hi, fj, &eta_sq) {
                if let Some(pdd_c) = cache.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0) {
                    return Some(QuarticStage2WitnessIgnition::RhoT3wPdd {
                        m_grid: m_th2,
                        row: Stage2RhoT3wPddRow { gp, pdd: pdd_c },
                    });
                }
            }
        }
    }

    if p_prev_nat.is_zero() {
        return None;
    }
    let scale_m = BigUint::from_u64(HKZ3_SCALE).pow(m as u32);
    let lam_exact = BigRat::from_big(false, scale_m.mul(&BigUint::from_u128(d_cell)), p_prev_nat.clone());
    let lam_log_f = lam_exact.log_abs_f64();
    let b_lo_f = b_lower.to_f64();

    // 5. Lagrange Dmax
    if has_dmax {
        let d2 = (d_max as f64) * (d_max as f64);
        for &m_th2 in &[8u64, 16, 64, 256] {
            let th2_f = q_prod_cap_w_quartic_f(m_th2, w_hi_f, j) * fj_div_j_pow / eta_sq_f;
            let rho_f = d2 * th2_f;
            if rho_f >= 0.999 {
                continue;
            }
            let lg_f = cache.stage2_lagrange_log_f(n, k, r, w_lo_f, w_hi_f, rho_f);
            let need_m = if m_th2 < 256 { 0.06 } else { 0.005 };
            if 0.5 * (lg_f + (n as f64) * lam_log_f) >= b_lo_f - need_m {
                continue;
            }
            if let Some(row) = synthesize_stage2_dmax_eta_row(
                n, k, r, j, d_max as u128, w_lo, w_hi, fj, &eta_sq, &lam_exact, b_lower, m_th2, cache,
            ) {
                return Some(QuarticStage2WitnessIgnition::Dmax { m_grid: m_th2, row });
            }
        }
    }

    // 6. Lagrange Pdd
    if gp_feasible {
        let gm1_sq = ((gp - 1) as f64) * ((gp - 1) as f64);
        for &m_th2 in &[8u64, 16, 64, 256] {
            let th2_f = q_prod_cap_w_quartic_f(m_th2, w_hi_f, j) * fj_div_j_pow / eta_sq_f;
            let rho_f = gm1_sq * th2_f;
            if rho_f >= 0.999 {
                continue;
            }
            let lg_f = cache.stage2_lagrange_log_f(n, k, r, w_lo_f, w_hi_f, rho_f);
            let need_m = if m_th2 < 256 { 0.06 } else { 0.005 };
            if 0.5 * (lg_f + (n as f64) * lam_log_f) >= b_lo_f - need_m {
                continue;
            }
            if let Some(row) = synthesize_stage2_dmax_eta_row(
                n, k, r, j, gp - 1, w_lo, w_hi, fj, &eta_sq, &lam_exact, b_lower, m_th2, cache,
            ) {
                if let Some(pdd_c) = cache.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0) {
                    return Some(QuarticStage2WitnessIgnition::Pdd {
                        m_grid: m_th2,
                        row: Stage2LagrangePddRow {
                            gp,
                            pdd: pdd_c,
                            lag_bound: row.lag_bound,
                            is_sharp: row.is_sharp,
                            split_certs: row.split_certs,
                            lam_hi: row.lam_hi,
                            u_cert: row.u_cert,
                        },
                    });
                }
            }
        }
    }

    // 7. PddLadder
    let g_top: u128 = if has_dmax { gp.min((d_max as u128) + 1) } else { gp };
    if allow_pdd_ladder && g_top >= 3 && g_top < (u128::MAX / 2) {
        let use_dmax_top = has_dmax && g_top == (d_max as u128) + 1;
        let top_pdd = if use_dmax_top {
            None
        } else {
            cache.synthesize_fast_pdd_log_cert(k, n_q, facs, g_top, b0)
        };
        if use_dmax_top || top_pdd.is_some() {
            let bonus = pdd_bonus_list(facs, k);
            let log_base_pdd = n_q.log_f64() + bonus.log_f64();
            for &m_th2 in &[64u64, 256] {
                let th2_f = q_prod_cap_w_quartic_f(m_th2, w_hi_f, j) * fj_div_j_pow / eta_sq_f;
                if th2_f <= 0.0 || 2.0 * ((g_top - 1) as f64).ln() + th2_f.ln() >= -0.001 {
                    continue;
                }
                let th2 = th2_quartic_w(m_th2, j as u32, w_hi, fj, &eta_sq);
                let gm1_big = BigUint::from_u128(g_top - 1);
                if BigRat::from_big(false, gm1_big.mul(&gm1_big), BigUint::one()).mul(&th2) >= BigRat::one() {
                    continue;
                }
                let log_th2_f = th2_f.ln();
                let rho_top_f = (2.0 * ((g_top - 1) as f64).ln() + log_th2_f).exp();
                let mut buckets = Vec::new();
                let mut cur = 1u128;
                let mut ok_lad = true;
                while cur < g_top && buckets.len() < 12 {
                    let (b_lo_q, pdd_b) = if cur == 1 {
                        (b_lower.clone(), PddLogCert { m_c: 0, k_c: 0, c_c: 0, d_c: 1 })
                    } else {
                        let log_cur = ((k - 1) as f64) * (cur as f64).ln() + log_base_pdd;
                        let bq = BigRat::from_f64_floor(log_cur - 0.05, 100);
                        match cache.synthesize_fast_pdd_log_cert(k, n_q, facs, cur, &bq) {
                            Some(pc) => (bq, pc),
                            None => {
                                ok_lad = false;
                                break;
                            }
                        }
                    };
                    let b_lo_cur_f = b_lo_q.to_f64();
                    let lg_top = cache.stage2_lagrange_log_f(n, k, r, w_lo_f, w_hi_f, rho_top_f);
                    let d_est = if 0.5 * (lg_top + (n as f64) * lam_log_f) < b_lo_cur_f - 0.03 {
                        g_top - 1
                    } else {
                        let (mut lo_l, mut hi_l) = ((cur as f64).ln(), ((g_top - 1) as f64).ln());
                        let mut de = 0u128;
                        let rho_cur = (2.0 * lo_l + log_th2_f).exp();
                        if rho_cur < 0.999
                            && 0.5 * (cache.stage2_lagrange_log_f(n, k, r, w_lo_f, w_hi_f, rho_cur) + (n as f64) * lam_log_f)
                                < b_lo_cur_f - 0.04
                        {
                            de = cur;
                            for _ in 0..18 {
                                let mid_l = 0.5 * (lo_l + hi_l);
                                let mid_d = (mid_l.exp() as u128).clamp(cur, g_top - 1);
                                let rho_m = (2.0 * (mid_d as f64).ln() + log_th2_f).exp();
                                if rho_m < 0.999
                                    && 0.5 * (cache.stage2_lagrange_log_f(n, k, r, w_lo_f, w_hi_f, rho_m) + (n as f64) * lam_log_f)
                                        < b_lo_cur_f - 0.04
                                {
                                    de = mid_d;
                                    lo_l = mid_l;
                                } else {
                                    hi_l = mid_l;
                                }
                            }
                        }
                        de
                    };
                    if d_est < cur {
                        ok_lad = false;
                        break;
                    }
                    let mut best_d: Option<(u128, Stage2LagrangeDmaxRow)> = None;
                    for &mult in &[1.0_f64, 0.96, 0.90, 0.80] {
                        let d_try = if d_est > cur {
                            (((d_est as f64) * mult) as u128).max(cur)
                        } else {
                            cur
                        };
                        if let Some(row_t) = synthesize_stage2_dmax_eta_row(
                            n, k, r, j, d_try, w_lo, w_hi, fj, &eta_sq, &lam_exact, &b_lo_q, m_th2, cache,
                        ) {
                            best_d = Some((d_try, row_t));
                            break;
                        }
                        if d_try == cur {
                            break;
                        }
                    }
                    let (d_hi_val, d_row) = match best_d {
                        Some(v) => v,
                        None => {
                            ok_lad = false;
                            break;
                        }
                    };
                    buckets.push(Stage2LagrangePddBucket {
                        d_lo: cur,
                        d_hi: d_hi_val,
                        b_lower: b_lo_q,
                        pdd: pdd_b,
                        lag_bound: d_row.lag_bound,
                        is_sharp: d_row.is_sharp,
                        split_certs: d_row.split_certs,
                        lam_hi: d_row.lam_hi,
                        u_cert: d_row.u_cert,
                    });
                    cur = d_hi_val + 1;
                }
                if ok_lad && !buckets.is_empty() && cur >= g_top {
                    return Some(QuarticStage2WitnessIgnition::PddLadder {
                        m_grid: m_th2,
                        row: Stage2LagrangePddLadderRow {
                            g_top,
                            top_pdd,
                            buckets,
                        },
                    });
                }
            }
        }
    }
    None
}

// ============================================================================
// 5. Stage-0 Boost Witness Synthesizer
// ============================================================================

fn boost_cut_candidates() -> Vec<Vec<BigRat>> {
    vec![
        vec![],
        vec![BigRat::from_i128(1, 5)],
        vec![BigRat::from_i128(1, 20), BigRat::from_i128(1, 5)],
        vec![
            BigRat::from_i128(1, 100),
            BigRat::from_i128(1, 20),
            BigRat::from_i128(1, 5),
            BigRat::from_i128(2, 5),
        ],
    ]
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_stage2_witness_boost(
    mode: PoolMode,
    n: usize,
    k: usize,
    r: usize,
    m: usize,
    j: usize,
    d_cell: u128,
    s_max: usize,
    p_prev_nat: &BigUint,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fj: &BigRat,
    b0: &BigRat,
    b_lower: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    subset_dmax: &[u64],
    cache: &mut Stage2Cache,
) -> Option<QuarticStage2WitnessBoost> {
    let allow_ed = s_max < j;
    let b0_ceil = BigRat::from_f64_ceil(b0.to_f64(), 10);
    let dmax_key = (mode, k, j, allow_ed, w_lo.clone(), w_hi.clone(), fj.clone());
    if let Some(w) = cache.boost_dmax.get(&dmax_key) {
        return Some(w.clone());
    }
    let pdd_key = (mode, k, j, allow_ed, w_lo.clone(), w_hi.clone(), fj.clone(), b0_ceil.clone());
    if let Some(w) = cache.boost_pdd.get(&pdd_key) {
        return Some(w.clone());
    }

    let cands = boost_cut_candidates();
    for cuts in &cands {
        if check_t3w_boost(n as i32, k as i32, allow_ed, w_hi, fj, cuts) {
            let res = QuarticStage2WitnessBoost::T3wBoost { cuts: cuts.clone() };
            cache.boost_dmax.insert(dmax_key, res.clone());
            return Some(res);
        }
    }

    let eta_sq = eta_for_mode(mode, j);
    let w_hi_f = w_hi.to_f64();
    let fj_f = fj.to_f64();
    let eta_sq_f = eta_sq.to_f64();
    let qpc_f = q_prod_cap_w_quartic_f(256, w_hi_f, j);
    let th2_f = qpc_f * (fj_f / (j as f64)).powi(j as i32) / eta_sq_f;
    let e_idx = n - k;

    if e_idx < subset_dmax.len() {
        let d_max = subset_dmax[e_idx];
        let x_max_dm_f = (d_max as f64) * (d_max as f64) * th2_f * w_hi_f * 0.995;
        if t3w_boost_f(n as i32, k as i32, allow_ed, w_hi_f, x_max_dm_f, fj_f * 0.999, &[0.05, 0.2]) {
            for cuts in &cands[..3] {
                for &m_th2 in &[16u64, 64, 256] {
                    if check_rho_t3w_boost_eta(
                        n as i32, k as i32, j as u32, m_th2, d_max as u128, allow_ed, w_hi, fj, &eta_sq, cuts,
                    ) {
                        let res = QuarticStage2WitnessBoost::RhoT3wBoostDmax {
                            m_grid: m_th2,
                            cuts: cuts.clone(),
                        };
                        cache.boost_dmax.insert(dmax_key, res.clone());
                        return Some(res);
                    }
                }
            }
        }
    }

    let gp = smallest_valid_gp(k, n_q, facs, b0);
    if gp >= 2 && gp < u128::MAX {
        let x_max_gp_f = ((gp - 1) as f64) * ((gp - 1) as f64) * th2_f * w_hi_f * 0.995;
        if t3w_boost_f(n as i32, k as i32, allow_ed, w_hi_f, x_max_gp_f, fj_f * 0.999, &[0.05, 0.2]) {
            for cuts in &cands[..3] {
                for &m_th2 in &[16u64, 64, 256] {
                    if check_rho_t3w_boost_eta(
                        n as i32, k as i32, j as u32, m_th2, gp - 1, allow_ed, w_hi, fj, &eta_sq, cuts,
                    ) {
                        let mut valid_at_ceil = false;
                        let mut pdd_c = None;
                        if smallest_valid_gp(k, n_q, facs, &b0_ceil) == gp {
                            pdd_c = cache.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, &b0_ceil);
                            if pdd_c.is_some() {
                                valid_at_ceil = true;
                            }
                        }
                        if pdd_c.is_none() {
                            pdd_c = cache.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0);
                        }
                        if let Some(pc) = pdd_c {
                            let res = QuarticStage2WitnessBoost::RhoT3wBoostPdd {
                                m_grid: m_th2,
                                cuts: cuts.clone(),
                                row: Stage2RhoT3wPddRow { gp, pdd: pc },
                            };
                            if valid_at_ceil {
                                cache.boost_pdd.insert(pdd_key, res.clone());
                            }
                            return Some(res);
                        }
                    }
                }
            }
        }
    }

    let w_ign = synthesize_stage2_witness_ign(
        mode, n, k, r, m, j, d_cell, p_prev_nat, w_lo, w_hi, fj, b0, b_lower, n_q, facs, true, subset_dmax, cache,
    )?;
    let res = QuarticStage2WitnessBoost::Ign(w_ign.clone());
    match &w_ign {
        QuarticStage2WitnessIgnition::WComplDmax { .. } | QuarticStage2WitnessIgnition::RhoT3wDmax { .. } => {
            cache.boost_dmax.insert(dmax_key, res.clone());
        }
        QuarticStage2WitnessIgnition::WComplPdd { row, .. } | QuarticStage2WitnessIgnition::RhoT3wPdd { row, .. } => {
            if cache.check_pdd_log_cert(k, n_q, facs, row.gp, &b0_ceil, row.pdd) {
                cache.boost_pdd.insert(pdd_key, res.clone());
            }
        }
        _ => {}
    }
    Some(res)
}

// ============================================================================
// 6. Wave N2 Stage-2 Witnesses (`tailGe`, `tailLeLagrange`, `witness_n2`)
// ============================================================================

#[allow(clippy::too_many_arguments)]
pub fn synthesize_stage2_tail_ge(
    n: usize,
    k: usize,
    j: usize,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    w_hi: &BigRat,
    fj: &BigRat,
    eta_sq: &BigRat,
    b0: &BigRat,
    ge_list: &[(usize, BigRat)],
    subset_dmax: &[u64],
    cache: &mut Stage2Cache,
) -> Option<QuarticStage2WitnessN2> {
    if ge_list.is_empty() {
        return None;
    }
    let m_grid = 256u64;
    let th2 = th2_quartic_w(m_grid, j as u32, w_hi, fj, eta_sq);
    if !th2.is_nonneg() {
        return None;
    }
    let e_idx = n - k;
    let d_max = subset_dmax.get(e_idx).copied();
    let half = BigRat::half();
    for (s_t, w_cut) in ge_list {
        if !(1 <= *s_t && *s_t <= n && n - *s_t <= k && w_cut.is_nonneg() && w_cut <= &half) {
            continue;
        }
        if let Some(dm) = d_max {
            let db = BigUint::from_u64(dm);
            let rho_hi = BigRat::from_big(false, db.mul(&db), BigUint::one()).mul(&th2);
            if &rho_hi.mul(w_hi) < w_cut {
                return Some(QuarticStage2WitnessN2::TailGeDmax {
                    m_grid,
                    s_t: *s_t,
                    w_cut: w_cut.clone(),
                });
            }
        }
        let gp = smallest_valid_gp(k, n_q, facs, b0);
        if gp >= 2 && gp < u128::MAX {
            let d_cap = gp - 1;
            let db = BigUint::from_u128(d_cap);
            let rho_hi = BigRat::from_big(false, db.mul(&db), BigUint::one()).mul(&th2);
            if &rho_hi.mul(w_hi) < w_cut {
                if let Some(pdd) = cache.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0) {
                    return Some(QuarticStage2WitnessN2::TailGePdd {
                        m_grid,
                        s_t: *s_t,
                        w_cut: w_cut.clone(),
                        row: Stage2RhoT3wPddRow { gp, pdd },
                    });
                }
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_stage2_tail_le_lagrange(
    n: usize,
    k: usize,
    r: usize,
    j: usize,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    w_lo: &BigRat,
    w_hi: &BigRat,
    fj: &BigRat,
    eta_sq: &BigRat,
    lam_hi: &BigRat,
    b0: &BigRat,
    b_lower: &BigRat,
    tail_le_ctx: (usize, &BigRat),
    subset_dmax: &[u64],
    cache: &mut Stage2Cache,
) -> Option<QuarticStage2WitnessN2> {
    let (s_t, w_cut) = tail_le_ctx;
    let t_size = n - s_t;
    let m_grid = 256u64;
    let th2 = th2_quartic_w(m_grid, j as u32, w_hi, fj, eta_sq);
    if !th2.is_nonneg() {
        return None;
    }

    let try_dcap = |d_cap: u128, cache: &mut Stage2Cache| -> Option<Stage2LagrangeTailLeDmaxRow> {
        if d_cap == 0 {
            return None;
        }
        let db = BigUint::from_u128(d_cap);
        let rho_hi = BigRat::from_big(false, db.mul(&db), BigUint::one()).mul(&th2);
        if rho_hi >= BigRat::one() {
            return None;
        }
        let is_sharp = rho_hi < BigRat::from_int(2).mul(w_hi).recip();
        let rho_f = rho_hi.to_f64();
        let w_lo_f = w_lo.to_f64();
        let w_hi_f = w_hi.to_f64();
        let w_cut_f = w_cut.to_f64();
        let mu_c_opt = ((k as f64) / (rho_f * w_hi_f).max(1e-36)).max(0.0);
        let mu_t_opt = ((t_size as f64) / w_cut_f.max(1e-36)).max(0.0);

        let ordered_cands = |opt_v: f64| -> Vec<BigRat> {
            let mut out = Vec::new();
            for x in [opt_v, opt_v * 0.5, opt_v * 2.0, opt_v * 0.25, 0.0] {
                let q = snap_clean_mu(x);
                if !out.contains(&q) {
                    out.push(q);
                }
            }
            out
        };
        let cands_c = ordered_cands(mu_c_opt);
        let cands_t = ordered_cands(mu_t_opt);
        let cands_e = vec![
            BigRat::zero(),
            BigRat::from_int(1),
            BigRat::from_int(2),
            BigRat::from_int(4),
            BigRat::from_int(8),
            BigRat::from_int(16),
        ];
        let target_log = 2.0 * b_lower.to_f64() - (n as f64) * lam_hi.log_abs_f64();

        let n_a_lo = (k + t_size).saturating_sub(n);
        let n_a_hi = k.min(t_size);
        let lw_lo = w_lo_f.ln();
        let lw_hi = w_hi_f.ln();
        let nf = n as f64;
        let n_log2 = nf * std::f64::consts::LN_2;
        let thresh = target_log + 0.05;

        let mut mu_info: HashMap<BigRat, (LagrangeCert, LagrangeCert, f64, f64)> = HashMap::new();
        for mu in cands_c.iter().chain(cands_t.iter()).chain(cands_e.iter()) {
            if !mu_info.contains_key(mu) {
                let mc = cache.get_min_cert(mu);
                let mo = cache.get_mout_cert(n, mu);
                let lmi = mc.bound.log_abs_f64();
                let lmo = mo.bound.log_abs_f64();
                mu_info.insert(mu.clone(), (mc, mo, lmi, lmo));
            }
        }

        // Fast float pre-screen
        let mut passing = Vec::new();
        for (it, mu_t) in cands_t.iter().enumerate() {
            let (_, _, lmin_t, lmout_t) = mu_info[mu_t];
            let mu_t_f = mu_t.to_f64();
            for (ic, mu_c) in cands_c.iter().enumerate() {
                let (_, _, lmin_c, lmout_c) = mu_info[mu_c];
                let mu_c_f = mu_c.to_f64();
                let mt_le_mc = mu_t <= mu_c;
                for (ie, mu_e) in cands_e.iter().enumerate() {
                    let (_, _, lmin_e, lmout_e) = mu_info[mu_e];
                    let mu_e_f = mu_e.to_f64();
                    let alpha_w = mu_c_f * rho_f + mu_e_f;
                    let beta_c = (if is_sharp { 0.5 * mu_e_f } else { 0.0 }) - mu_t_f * w_cut_f;
                    let end_log = (alpha_w * w_lo_f - beta_c - nf * lw_lo)
                        .max(alpha_w * w_hi_f - beta_c - nf * lw_hi);
                    let mut worst_f = -1e300_f64;
                    let mut rejected = false;
                    'na: for n_a in n_a_lo..=n_a_hi {
                        let n1 = if mt_le_mc { k } else { k - n_a };
                        let n2 = if mt_le_mc { t_size - n_a } else { t_size };
                        let n3 = n - n1 - n2;
                        for r1 in 0..=r.min(n1) {
                            for r2 in 0..=(r - r1).min(n2) {
                                let r3 = r - r1 - r2;
                                if n3 < r3 {
                                    continue;
                                }
                                let p12 = end_log
                                    + (r1 as f64) * lmin_c
                                    + ((n1 - r1) as f64) * lmout_c
                                    + (r2 as f64) * lmin_t
                                    + ((n2 - r2) as f64) * lmout_t;
                                let vf = if is_sharp {
                                    let bi = if r3 >= 1 {
                                        p12 + ((r3 - 1) as f64) * lmin_e + ((n3 - r3) as f64) * lmout_e
                                    } else {
                                        -1e300
                                    };
                                    let bo = if r3 + 1 <= n3 {
                                        -n_log2 + p12 + (r3 as f64) * lmin_e + ((n3 - 1 - r3) as f64) * lmout_e
                                    } else {
                                        -1e300
                                    };
                                    bi.max(bo)
                                } else {
                                    p12 + (r3 as f64) * lmin_e + ((n3 - r3) as f64) * lmout_e
                                };
                                if vf > worst_f {
                                    worst_f = vf;
                                    if worst_f >= thresh {
                                        rejected = true;
                                        break 'na;
                                    }
                                }
                            }
                        }
                    }
                    if !rejected && worst_f < thresh {
                        passing.push((it, ic, ie));
                    }
                }
            }
        }

        let half_n = BigRat::from_i128(1, 2).pow(n as u32);
        let half = BigRat::half();
        for (it, ic, ie) in passing {
            let mu_t = &cands_t[it];
            let mu_c = &cands_c[ic];
            let mu_e = &cands_e[ie];
            let (ref min_t, ref mout_t, _, _) = mu_info[mu_t];
            let (ref min_c, ref mout_c, _, _) = mu_info[mu_c];
            let (ref min_e, ref mout_e, _, _) = mu_info[mu_e];
            let alpha_w = mu_c.mul(&rho_hi).add(mu_e);
            let beta_c = (if is_sharp { mu_e.mul(&half) } else { BigRat::zero() }).sub(&mu_t.mul(w_cut));
            let (k_lo, b_lo) = cache.get_exp_div_pow(n as u32, &alpha_w.mul(w_lo).sub(&beta_c), w_lo);
            let (k_hi, b_hi) = cache.get_exp_div_pow(n as u32, &alpha_w.mul(w_hi).sub(&beta_c), w_hi);
            let end_b = if b_lo >= b_hi { b_lo } else { b_hi };
            let mt_le_mc = mu_t <= mu_c;
            let make_pows = |base: &BigRat, max_e: usize| -> Vec<BigRat> {
                let mut v = Vec::with_capacity(max_e + 1);
                v.push(BigRat::one());
                for i in 1..=max_e {
                    let next = v[i - 1].mul(base);
                    v.push(next);
                }
                v
            };
            let min_c_p = make_pows(&min_c.bound, r.min(k));
            let mout_c_p = make_pows(&mout_c.bound, k);
            let min_t_p = make_pows(&min_t.bound, r.min(t_size));
            let mout_t_p = make_pows(&mout_t.bound, t_size);
            let min_e_p = make_pows(&min_e.bound, r);
            let mout_e_p = make_pows(&mout_e.bound, n);
            let mut worst = BigRat::zero();
            for n_a in n_a_lo..=n_a_hi {
                let n1 = if mt_le_mc { k } else { k - n_a };
                let n2 = if mt_le_mc { t_size - n_a } else { t_size };
                let n3 = n - n1 - n2;
                for r1 in 0..=r.min(n1) {
                    let p1 = end_b.mul(&min_c_p[r1]).mul(&mout_c_p[n1 - r1]);
                    for r2 in 0..=(r - r1).min(n2) {
                        let r3 = r - r1 - r2;
                        if n3 < r3 {
                            continue;
                        }
                        let p12 = p1.mul(&min_t_p[r2]).mul(&mout_t_p[n2 - r2]);
                        let val = if is_sharp {
                            let bi = if r3 >= 1 {
                                p12.mul(&min_e_p[r3 - 1]).mul(&mout_e_p[n3 - r3])
                            } else {
                                BigRat::zero()
                            };
                            let bo = if r3 + 1 <= n3 {
                                half_n.mul(&p12).mul(&min_e_p[r3]).mul(&mout_e_p[n3 - 1 - r3])
                            } else {
                                BigRat::zero()
                            };
                            if bi >= bo { bi } else { bo }
                        } else {
                            p12.mul(&min_e_p[r3]).mul(&mout_e_p[n3 - r3])
                        };
                        if val > worst {
                            worst = val;
                        }
                    }
                }
            }
            if !worst.is_pos() {
                continue;
            }
            if worst.log_abs_f64() < target_log - 1e-4 {
                let lag_b = worst.ceil_sig(7);
                let x_u = lag_b.mul(&lam_hi.pow(n as u32));
                if let Some((cm, ct, cr)) = synthesize_rat_log_cert_1(&x_u, b_lower) {
                    return Some(Stage2LagrangeTailLeDmaxRow {
                        lam_hi: lam_hi.clone(),
                        lag_bound: lag_b,
                        cert: Stage2LagrangeTailLeCert {
                            s_t,
                            w_cut: w_cut.clone(),
                            min_c: min_c.clone(),
                            mout_c: mout_c.clone(),
                            min_t: min_t.clone(),
                            mout_t: mout_t.clone(),
                            min_e: min_e.clone(),
                            mout_e: mout_e.clone(),
                            end_cert: ExpEndpointCert { k_lo, k_hi, bound: end_b },
                            is_sharp,
                        },
                        u_cert: RatLogCert { m: cm, t: ct, r_rem: cr },
                    });
                }
            }
        }
        None
    };

    let e_idx = n - k;
    if e_idx < subset_dmax.len() {
        if let Some(row) = try_dcap(subset_dmax[e_idx] as u128, cache) {
            return Some(QuarticStage2WitnessN2::TailLeLagrangeDmax { m_grid, row });
        }
    }
    let gp = smallest_valid_gp(k, n_q, facs, b0);
    if gp >= 2 && gp < u128::MAX {
        if let Some(row) = try_dcap(gp - 1, cache) {
            if let Some(pdd) = cache.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0) {
                return Some(QuarticStage2WitnessN2::TailLeLagrangePdd {
                    m_grid,
                    row: Stage2LagrangeTailLePddRow {
                        gp,
                        pdd,
                        lam_hi: row.lam_hi,
                        lag_bound: row.lag_bound,
                        cert: row.cert,
                        u_cert: row.u_cert,
                    },
                });
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
pub fn synthesize_stage2_witness_n2(
    mode: PoolMode,
    n: usize,
    k: usize,
    r: usize,
    m: usize,
    j: usize,
    d_cell: u128,
    p_prev_nat: &BigUint,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fj: &BigRat,
    b0: &BigRat,
    b_lower: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    subset_dmax: &[u64],
    allow_rho_t3w: bool,
    cache: &mut Stage2Cache,
) -> Option<QuarticStage2WitnessN2> {
    let b0_ceil = BigRat::from_f64_ceil(b0.to_f64(), 10);
    let tl_owned = tail_le_ctx.map(|(s, w)| (s, w.clone()));
    let ge_vec = ge_list.to_vec();
    let dmax_key = (mode, k, j, w_lo.clone(), w_hi.clone(), fj.clone(), tl_owned.clone(), ge_vec.clone(), allow_rho_t3w);
    if let Some(w) = cache.n2_dmax.get(&dmax_key) {
        return Some(w.clone());
    }
    let pdd_key = (mode, k, j, w_lo.clone(), w_hi.clone(), fj.clone(), b0_ceil.clone(), tl_owned, ge_vec, allow_rho_t3w);
    if let Some(w) = cache.n2_pdd.get(&pdd_key) {
        return Some(w.clone());
    }

    let store_cache = |res: &QuarticStage2WitnessN2, cache: &mut Stage2Cache| {
        match res {
            QuarticStage2WitnessN2::TailGeDmax { .. } => {
                cache.n2_dmax.insert(dmax_key.clone(), res.clone());
            }
            QuarticStage2WitnessN2::TailGePdd { row, .. } => {
                if cache.check_pdd_log_cert(k, n_q, facs, row.gp, &b0_ceil, row.pdd) {
                    cache.n2_pdd.insert(pdd_key.clone(), res.clone());
                }
            }
            QuarticStage2WitnessN2::Ign(wi) => match wi {
                QuarticStage2WitnessIgnition::WComplDmax { .. } | QuarticStage2WitnessIgnition::RhoT3wDmax { .. } => {
                    cache.n2_dmax.insert(dmax_key.clone(), res.clone());
                }
                QuarticStage2WitnessIgnition::WComplPdd { row, .. } | QuarticStage2WitnessIgnition::RhoT3wPdd { row, .. } => {
                    if cache.check_pdd_log_cert(k, n_q, facs, row.gp, &b0_ceil, row.pdd) {
                        cache.n2_pdd.insert(pdd_key.clone(), res.clone());
                    }
                }
                _ => {}
            },
            _ => {}
        }
    };

    let eta_sq = eta_for_mode(mode, j);
    // 1. tailGe
    if let Some(w_tg) = synthesize_stage2_tail_ge(n, k, j, n_q, facs, w_hi, fj, &eta_sq, b0, ge_list, subset_dmax, cache) {
        store_cache(&w_tg, cache);
        return Some(w_tg);
    }

    // 2. .ign
    let w_ign = synthesize_stage2_witness_ign(
        mode, n, k, r, m, j, d_cell, p_prev_nat, w_lo, w_hi, fj, b0, b_lower, n_q, facs, true, subset_dmax, cache,
    );
    if allow_rho_t3w {
        if let Some(wi) = w_ign {
            let res = QuarticStage2WitnessN2::Ign(wi);
            store_cache(&res, cache);
            return Some(res);
        }
    } else {
        let is_rho = matches!(
            w_ign,
            Some(QuarticStage2WitnessIgnition::RhoT3wDmax { .. }) | Some(QuarticStage2WitnessIgnition::RhoT3wPdd { .. })
        );
        if let Some(wi) = w_ign {
            if !is_rho {
                let res = QuarticStage2WitnessN2::Ign(wi);
                store_cache(&res, cache);
                return Some(res);
            }
        }
        if is_rho || check_t3w_fj_closed(n as i32, k as i32, fj) {
            let e_idx = n - k;
            if e_idx < subset_dmax.len() {
                let d_max = subset_dmax[e_idx];
                for &m_th2 in &[16u64, 64, 256] {
                    if check_stage2_wcompl_eta(n as i32, k as i32, j as u32, m_th2, d_max as u128, w_lo, w_hi, fj, &eta_sq) {
                        let res = QuarticStage2WitnessN2::Ign(QuarticStage2WitnessIgnition::WComplDmax { m_grid: m_th2 });
                        store_cache(&res, cache);
                        return Some(res);
                    }
                }
            }
            let gp = smallest_valid_gp(k, n_q, facs, b0);
            if gp >= 2 && gp < u128::MAX {
                for &m_th2 in &[16u64, 64, 256] {
                    if check_stage2_wcompl_eta(n as i32, k as i32, j as u32, m_th2, gp - 1, w_lo, w_hi, fj, &eta_sq) {
                        if let Some(pdd_c) = cache.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0) {
                            let res = QuarticStage2WitnessN2::Ign(QuarticStage2WitnessIgnition::WComplPdd {
                                m_grid: m_th2,
                                row: Stage2RhoT3wPddRow { gp, pdd: pdd_c },
                            });
                            store_cache(&res, cache);
                            return Some(res);
                        }
                    }
                }
            }
            if !p_prev_nat.is_zero() {
                let scale_m = BigUint::from_u64(HKZ3_SCALE).pow(m as u32);
                let lam_hi = BigRat::from_big(false, scale_m.mul(&BigUint::from_u128(d_cell)), p_prev_nat.clone()).ceil_sig(7);
                if e_idx < subset_dmax.len() {
                    for &m_th2 in &[16u64, 64, 256] {
                        if let Some(row_dm) = synthesize_stage2_dmax_eta_row(
                            n, k, r, j, subset_dmax[e_idx] as u128, w_lo, w_hi, fj, &eta_sq, &lam_hi, b_lower, m_th2, cache,
                        ) {
                            let res = QuarticStage2WitnessN2::Ign(QuarticStage2WitnessIgnition::Dmax { m_grid: m_th2, row: row_dm });
                            store_cache(&res, cache);
                            return Some(res);
                        }
                    }
                }
                if gp >= 2 && gp < u128::MAX {
                    for &m_th2 in &[16u64, 64, 256] {
                        if let Some(row_pd) = synthesize_stage2_dmax_eta_row(
                            n, k, r, j, gp - 1, w_lo, w_hi, fj, &eta_sq, &lam_hi, b_lower, m_th2, cache,
                        ) {
                            if let Some(pdd_c) = cache.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0) {
                                let res = QuarticStage2WitnessN2::Ign(QuarticStage2WitnessIgnition::Pdd {
                                    m_grid: m_th2,
                                    row: Stage2LagrangePddRow {
                                        gp,
                                        pdd: pdd_c,
                                        lag_bound: row_pd.lag_bound,
                                        is_sharp: row_pd.is_sharp,
                                        split_certs: row_pd.split_certs,
                                        lam_hi: row_pd.lam_hi,
                                        u_cert: row_pd.u_cert,
                                    },
                                });
                                store_cache(&res, cache);
                                return Some(res);
                            }
                        }
                    }
                }
            }
        }
    }

    // 3. tailLeLagrange
    if let Some(tl) = tail_le_ctx {
        if !p_prev_nat.is_zero() {
            let scale_m = BigUint::from_u64(HKZ3_SCALE).pow(m as u32);
            let lam_hi = BigRat::from_big(false, scale_m.mul(&BigUint::from_u128(d_cell)), p_prev_nat.clone()).ceil_sig(7);
            if let Some(w_tl) = synthesize_stage2_tail_le_lagrange(
                n, k, r, j, n_q, facs, w_lo, w_hi, fj, &eta_sq, &lam_hi, b0, b_lower, tl, subset_dmax, cache,
            ) {
                store_cache(&w_tl, cache);
                return Some(w_tl);
            }
        }
    }
    None
}

// ============================================================================
// 7. Wave N3 Stage-2 Fusion (`QuarticBoostN2Fusion`: Sharp Boost, Branch-Coupled, Coupled TailLe)
// ============================================================================

fn boost_cut_a_candidates() -> Vec<Vec<BigRat>> {
    vec![
        vec![],
        vec![BigRat::from_i128(1, 2), BigRat::from_int(1)],
        vec![
            BigRat::from_i128(1, 5),
            BigRat::from_i128(1, 2),
            BigRat::from_int(1),
            BigRat::from_int(2),
        ],
    ]
}

fn boost_cut_b_candidates() -> Vec<Vec<BigRat>> {
    vec![
        vec![],
        vec![BigRat::from_i128(1, 5), BigRat::from_int(1)],
        vec![
            BigRat::from_i128(1, 20),
            BigRat::from_i128(1, 5),
            BigRat::from_int(1),
            BigRat::from_int(2),
        ],
        vec![
            BigRat::from_i128(1, 100),
            BigRat::from_i128(1, 20),
            BigRat::from_i128(1, 5),
            BigRat::from_i128(1, 2),
            BigRat::from_int(1),
            BigRat::from_int(2),
        ],
    ]
}

const COUPLED_C_FACTORS: [f64; 13] = [0.06, 0.10, 0.15, 0.22, 0.30, 0.42, 0.55, 0.70, 0.85, 1.0, 1.25, 1.60, 2.20];

#[inline]
fn build_coupled_c_fine(
    n: usize,
    k: usize,
    w_lo_f: f64,
    w_hi_f: f64,
    rho_f: f64,
) -> [(f64, f64, f64); 14] {
    let w_mid = 0.5 * (w_lo_f + w_hi_f);
    let mu_c_opt = ((k as f64) / (rho_f * w_mid).max(1e-36)).max(0.0);
    let (li0, lo0) = log_min_mout_f(n, 0.0);
    let mut out = [(0.0, li0, lo0); 14];
    for (idx, &fac) in COUPLED_C_FACTORS.iter().enumerate() {
        let mu_c = mu_c_opt * fac;
        let (li, lo) = log_min_mout_f(n, mu_c);
        out[idx + 1] = (mu_c, li, lo);
    }
    out
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn eval_coupled_pair_f(
    k: usize,
    e: usize,
    r: usize,
    rc_lo: usize,
    rc_hi: usize,
    nf: f64,
    lw_lo: f64,
    lw_hi: f64,
    n_log2: f64,
    w_lo_f: f64,
    w_hi_f: f64,
    rho_f: f64,
    mem_c: bool,
    mu_e: f64,
    lmin_e: f64,
    lmout_e: f64,
    mu_c: f64,
    lmin_c: f64,
    lmout_c: f64,
) -> f64 {
    let alpha_w = (mu_c - mu_e) * rho_f + mu_e;
    let beta_c = if mem_c { 0.5 * mu_c } else { 0.5 * mu_e };
    let end_log = (alpha_w * w_lo_f - beta_c - nf * lw_lo)
        .max(alpha_w * w_hi_f - beta_c - nf * lw_hi);
    let mut worst_rc = -1e300_f64;
    for r_c in rc_lo..=rc_hi {
        let r_e = r - r_c;
        let vf = if !mem_c {
            let pc = end_log + (r_c as f64) * lmin_c + ((k - r_c) as f64) * lmout_c;
            let bi = if r_e >= 1 {
                pc + ((r_e - 1) as f64) * lmin_e + ((e - r_e) as f64) * lmout_e
            } else {
                -1e300
            };
            let bo = if r_e + 1 <= e {
                -n_log2 + pc + (r_e as f64) * lmin_e + ((e - 1 - r_e) as f64) * lmout_e
            } else {
                -1e300
            };
            bi.max(bo)
        } else {
            let pe = end_log + (r_e as f64) * lmin_e + ((e - r_e) as f64) * lmout_e;
            let bi = if r_c >= 1 {
                pe + ((r_c - 1) as f64) * lmin_c + ((k - r_c) as f64) * lmout_c
            } else {
                -1e300
            };
            let bo = if r_c + 1 <= k {
                -n_log2 + pe + (r_c as f64) * lmin_c + ((k - 1 - r_c) as f64) * lmout_c
            } else {
                -1e300
            };
            bi.max(bo)
        };
        if vf > worst_rc {
            worst_rc = vf;
        }
    }
    worst_rc
}

/// Float check of Coupled `k_0 notin C` or `k_0 in C` Lagrange log-bound against `target_log`
/// (exact partition coupling). Checks the fast `mu_c_opt`-centered fine grid first, then falls
/// back to the full `(e_tab, c_tab)` grid only if needed.
#[allow(clippy::too_many_arguments)]
fn coupled_lagrange_closes_f(
    n: usize,
    k: usize,
    r: usize,
    w_lo_f: f64,
    w_hi_f: f64,
    rho_f: f64,
    mem_c: bool,
    target_log: f64,
) -> bool {
    let e = n - k;
    if (!mem_c && e == 0) || (mem_c && k == 0) {
        return false;
    }
    let tbl = get_mu_tables(n);
    let rc_lo = r.saturating_sub(e);
    let rc_hi = r.min(k);
    let nf = n as f64;
    let lw_lo = w_lo_f.ln();
    let lw_hi = w_hi_f.ln();
    let n_log2 = nf * std::f64::consts::LN_2;

    let c_fine = build_coupled_c_fine(n, k, w_lo_f, w_hi_f, rho_f);
    for &(mu_e, lmin_e, lmout_e) in &tbl.e_fine_tab {
        for &(mu_c, lmin_c, lmout_c) in &c_fine {
            if mu_c < mu_e {
                continue;
            }
            if eval_coupled_pair_f(
                k, e, r, rc_lo, rc_hi, nf, lw_lo, lw_hi, n_log2, w_lo_f, w_hi_f, rho_f, mem_c,
                mu_e, lmin_e, lmout_e, mu_c, lmin_c, lmout_c,
            ) < target_log
            {
                return true;
            }
        }
    }
    for &(mu_e, lmin_e, lmout_e) in &tbl.e_tab {
        for &(mu_c, lmin_c, lmout_c) in &tbl.c_tab {
            if mu_c < mu_e {
                continue;
            }
            if eval_coupled_pair_f(
                k, e, r, rc_lo, rc_hi, nf, lw_lo, lw_hi, n_log2, w_lo_f, w_hi_f, rho_f, mem_c,
                mu_e, lmin_e, lmout_e, mu_c, lmin_c, lmout_c,
            ) < target_log
            {
                return true;
            }
        }
    }
    false
}

/// Synthesize a verified `Stage2LagrangeCoupledCert` + `lag_bound` + `u_cert` for either
/// `k_0 notin C` (`mem_c = false`, `checkStage2LagrangeCoupledNotMemCQ`) or
/// `k_0 in C` (`mem_c = true`, `checkStage2LagrangeCoupledMemCQ`).
#[allow(clippy::too_many_arguments)]
pub fn synthesize_lagrange_coupled_cert(
    n: usize,
    k: usize,
    r: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    rho_hi: &BigRat,
    lam_hi: &BigRat,
    b_tgt: &BigRat,
    mem_c: bool,
    cache: &mut Stage2Cache,
) -> Option<(BigRat, Stage2LagrangeCoupledCert, RatLogCert)> {
    let e = n - k;
    if (!mem_c && e == 0) || (mem_c && k == 0) || k > n || r > n {
        return None;
    }
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let rho_f = rho_hi.to_f64();
    let target_log = 2.0 * b_tgt.to_f64() - (n as f64) * lam_hi.log_abs_f64();
    let nf = n as f64;
    let lw_lo = w_lo_f.ln();
    let lw_hi = w_hi_f.ln();
    let n_log2 = nf * std::f64::consts::LN_2;
    let rc_lo = r.saturating_sub(e);
    let rc_hi = r.min(k);

    let tbl = get_mu_tables(n);
    let half = BigRat::half();
    let half_n = half.pow(n as u32);
    let lam_n = lam_hi.pow(n as u32);

    let try_grid = |e_grid: &[(f64, f64, f64)],
                    c_grid: &[(f64, f64, f64)],
                    cache: &mut Stage2Cache|
     -> Option<(BigRat, Stage2LagrangeCoupledCert, RatLogCert)> {
        let mut cands: Vec<(f64, usize, usize)> = Vec::new();
        for (ie, &(mu_e, lmin_e, lmout_e)) in e_grid.iter().enumerate() {
            for (ic, &(mu_c, lmin_c, lmout_c)) in c_grid.iter().enumerate() {
                if mu_c < mu_e {
                    continue;
                }
                let worst_rc = eval_coupled_pair_f(
                    k, e, r, rc_lo, rc_hi, nf, lw_lo, lw_hi, n_log2, w_lo_f, w_hi_f, rho_f, mem_c,
                    mu_e, lmin_e, lmout_e, mu_c, lmin_c, lmout_c,
                );
                if worst_rc < target_log + 0.05 {
                    cands.push((worst_rc, ie, ic));
                }
            }
        }
        if cands.is_empty() {
            return None;
        }
        cands.sort_by(|a, b| a.0.total_cmp(&b.0));

        for &(_, ie, ic) in cands.iter().take(6) {
            let mu_e = snap_clean_mu(e_grid[ie].0);
            let mu_c = snap_clean_mu(c_grid[ic].0).max(mu_e.clone());
            let min_c = cache.get_min_cert(&mu_c);
            let mout_c = cache.get_mout_cert(n, &mu_c);
            let min_e = cache.get_min_cert(&mu_e);
            let mout_e = cache.get_mout_cert(n, &mu_e);
            let alpha_w = mu_c.sub(&mu_e).mul(rho_hi).add(&mu_e);
            let beta_c = if mem_c { mu_c.mul(&half) } else { mu_e.mul(&half) };
            let x_lo = alpha_w.mul(w_lo).sub(&beta_c);
            let x_hi = alpha_w.mul(w_hi).sub(&beta_c);
            let (k_lo, b_lo) = cache.get_exp_div_pow(n as u32, &x_lo, w_lo);
            let (k_hi, b_hi) = cache.get_exp_div_pow(n as u32, &x_hi, w_hi);
            let end_b = b_lo.max(b_hi);
            if !check_exp_div_pow(k_lo, n as u32, &x_lo, w_lo, &end_b)
                || !check_exp_div_pow(k_hi, n as u32, &x_hi, w_hi, &end_b)
            {
                continue;
            }
            let mut worst = BigRat::zero();
            for r_c in rc_lo..=rc_hi {
                let r_e = r - r_c;
                let val = if !mem_c {
                    let pc = end_b
                        .mul(&min_c.bound.pow(r_c as u32))
                        .mul(&mout_c.bound.pow((k - r_c) as u32));
                    let bi = if r_e >= 1 {
                        pc.mul(&min_e.bound.pow((r_e - 1) as u32))
                            .mul(&mout_e.bound.pow((e - r_e) as u32))
                    } else {
                        BigRat::zero()
                    };
                    let bo = if r_e + 1 <= e {
                        half_n
                            .mul(&pc)
                            .mul(&min_e.bound.pow(r_e as u32))
                            .mul(&mout_e.bound.pow((e - 1 - r_e) as u32))
                    } else {
                        BigRat::zero()
                    };
                    bi.max(bo)
                } else {
                    let pe = end_b
                        .mul(&min_e.bound.pow(r_e as u32))
                        .mul(&mout_e.bound.pow((e - r_e) as u32));
                    let bi = if r_c >= 1 {
                        pe.mul(&min_c.bound.pow((r_c - 1) as u32))
                            .mul(&mout_c.bound.pow((k - r_c) as u32))
                    } else {
                        BigRat::zero()
                    };
                    let bo = if r_c + 1 <= k {
                        half_n
                            .mul(&pe)
                            .mul(&min_c.bound.pow(r_c as u32))
                            .mul(&mout_c.bound.pow((k - 1 - r_c) as u32))
                    } else {
                        BigRat::zero()
                    };
                    bi.max(bo)
                };
                if val > worst {
                    worst = val;
                }
            }
            if !worst.is_pos() {
                continue;
            }
            let lag_b = worst.ceil_sig(6);
            let x_u = lag_b.mul(&lam_n);
            if let Some((um, ut, ur)) = synthesize_rat_log_cert_1(&x_u, b_tgt) {
                return Some((
                    lag_b,
                    Stage2LagrangeCoupledCert {
                        min_c,
                        mout_c,
                        min_e,
                        mout_e,
                        end_cert: ExpEndpointCert {
                            k_lo,
                            k_hi,
                            bound: end_b,
                        },
                    },
                    RatLogCert { m: um, t: ut, r_rem: ur },
                ));
            }
        }
        None
    };

    let c_fine = build_coupled_c_fine(n, k, w_lo_f, w_hi_f, rho_f);
    if let Some(res) = try_grid(&tbl.e_fine_tab, &c_fine, cache) {
        return Some(res);
    }
    try_grid(&tbl.e_tab, &tbl.c_tab, cache)
}

/// Synthesize a `Stage2BranchCoupledRow` (`checkStage2BranchCoupledDmaxEtaQ`) for a fixed `(d_cap, m_th2)`.
#[allow(clippy::too_many_arguments)]
pub fn synthesize_stage2_branch_coupled_row(
    n: usize,
    k: usize,
    r: usize,
    j: usize,
    m_th2: u64,
    d_cap: u128,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fj: &BigRat,
    eta_sq: &BigRat,
    lam_hi: &BigRat,
    b_lower: &BigRat,
    cache: &mut Stage2Cache,
) -> Option<Stage2BranchCoupledRow> {
    let half = BigRat::half();
    if !(1 <= j && 2 <= k && k <= n && r <= n && d_cap >= 1 && m_th2 > 0 && &half <= w_hi && fj.is_nonneg()) {
        return None;
    }
    let th2 = th2_quartic_w(m_th2, j as u32, w_hi, fj, eta_sq);
    if !th2.is_nonneg() {
        return None;
    }
    let db = BigUint::from_u128(d_cap);
    let rho_hi = BigRat::from_big(false, db.mul(&db), BigUint::one()).mul(&th2);
    let x_max = rho_hi.mul(w_hi);

    // 1. Branch A (k_0 in C): .rhoLtHalf, .boostSharp, or .lagMemC
    let branch_a = if x_max < half {
        BranchAClosure::RhoLtHalf
    } else {
        let mut sharp_a = None;
        for cuts_a in boost_cut_a_candidates() {
            if check_t3w_boost_branch_a_sharp(n as i32, k as i32, true, w_hi, &x_max, fj, &cuts_a) {
                sharp_a = Some(BranchAClosure::BoostSharp(cuts_a));
                break;
            }
        }
        if let Some(ba) = sharp_a {
            ba
        } else {
            let (lag_bound, cert, u_cert) = synthesize_lagrange_coupled_cert(
                n, k, r, w_lo, w_hi, &rho_hi, lam_hi, b_lower, true, cache,
            )?;
            BranchAClosure::LagMemC {
                lag_bound,
                cert,
                lam_hi: lam_hi.clone(),
                u_cert,
            }
        }
    };

    // 2. Branch B (k_0 notin C): W_C-split at x_cut
    let cuts_b_cands = boost_cut_b_candidates();
    // 2a. Try x_cut = 0 (pure Branch B Boost, zero Lagrange needed)
    for cuts_b in &cuts_b_cands {
        if check_t3w_boost_branch_b_range(n as i32, k as i32, true, w_hi, &BigRat::zero(), &x_max, fj, cuts_b) {
            return Some(Stage2BranchCoupledRow {
                branch_a,
                x_cut: BigRat::zero(),
                cuts_b: cuts_b.clone(),
                lag_not_c: None,
            });
        }
    }

    // 2b. Try pure Coupled NotMemC Lagrange (x_cut = w_hi > w_hi - 1/2, so Branch B Boost is vacuously true)
    if let Some((lag_bound, cert, u_cert)) = synthesize_lagrange_coupled_cert(
        n, k, r, w_lo, w_hi, &rho_hi, lam_hi, b_lower, false, cache,
    ) {
        return Some(Stage2BranchCoupledRow {
            branch_a,
            x_cut: w_hi.clone(),
            cuts_b: vec![],
            lag_not_c: Some((lag_bound, cert, lam_hi.clone(), u_cert)),
        });
    }

    // 2c. True W_C-split: binary-search smallest x_cut in (0, min(x_max, w_hi - 1/2)) where Branch B Boost closes [x_cut, x_max]
    let hi_cap = x_max.clone().min(w_hi.sub(&half));
    if hi_cap.is_pos() {
        let cuts_b_rich = cuts_b_cands.last().unwrap();
        let hi_f = hi_cap.to_f64();
        let mut lo_f = 0.0_f64;
        let mut hi_s = hi_f;
        let mut best_x: Option<BigRat> = None;
        for _ in 0..10 {
            let mid_f = 0.5 * (lo_f + hi_s);
            let mid_q = BigRat::from_i128((mid_f * 1000.0).ceil().max(1.0) as i128, 1000);
            if mid_q >= hi_cap {
                lo_f = mid_f;
                continue;
            }
            if check_t3w_boost_branch_b_range(n as i32, k as i32, true, w_hi, &mid_q, &x_max, fj, cuts_b_rich) {
                best_x = Some(mid_q);
                hi_s = mid_f;
            } else {
                lo_f = mid_f;
            }
        }
        if let Some(x_cut) = best_x {
            let rho_eff = rho_hi.clone().min(x_cut.div(w_lo));
            if let Some((lag_bound, cert, u_cert)) = synthesize_lagrange_coupled_cert(
                n, k, r, w_lo, w_hi, &rho_eff, lam_hi, b_lower, false, cache,
            ) {
                let mut chosen_cuts = cuts_b_rich.clone();
                for cb in &cuts_b_cands {
                    if check_t3w_boost_branch_b_range(n as i32, k as i32, true, w_hi, &x_cut, &x_max, fj, cb) {
                        chosen_cuts = cb.clone();
                        break;
                    }
                }
                return Some(Stage2BranchCoupledRow {
                    branch_a,
                    x_cut,
                    cuts_b: chosen_cuts,
                    lag_not_c: Some((lag_bound, cert, lam_hi.clone(), u_cert)),
                });
            }
        }
    }
    None
}

/// Synthesize a Coupled `TailLe` 4-Block Lagrange witness (`TailLeLagrangeCoupledDmax` / `Pdd`)
/// matching `QuarticBoostN2Fusion.checkStage2LagrangeTailLeCoupledCertQ`.
#[allow(clippy::too_many_arguments)]
pub fn synthesize_stage2_tail_le_lagrange_coupled(
    n: usize,
    k: usize,
    r: usize,
    j: usize,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    w_lo: &BigRat,
    w_hi: &BigRat,
    fj: &BigRat,
    eta_sq: &BigRat,
    lam_hi: &BigRat,
    b0: &BigRat,
    b_lower: &BigRat,
    tail_le_ctx: (usize, &BigRat),
    subset_dmax: &[u64],
    cache: &mut Stage2Cache,
) -> Option<QuarticStage2WitnessFused> {
    let (s_t, w_cut) = tail_le_ctx;
    let t_size = n - s_t;
    let m_grid = 256u64;
    let th2 = th2_quartic_w(m_grid, j as u32, w_hi, fj, eta_sq);
    if !th2.is_nonneg() {
        return None;
    }

    let try_dcap = |d_cap: u128, cache: &mut Stage2Cache| -> Option<Stage2LagrangeTailLeDmaxRow> {
        if d_cap == 0 {
            return None;
        }
        let db = BigUint::from_u128(d_cap);
        let rho_hi = BigRat::from_big(false, db.mul(&db), BigUint::one()).mul(&th2);
        if rho_hi >= BigRat::one() {
            return None;
        }
        let is_sharp = rho_hi < BigRat::from_int(2).mul(w_hi).recip();
        let rho_f = rho_hi.to_f64();
        let w_lo_f = w_lo.to_f64();
        let w_hi_f = w_hi.to_f64();
        let w_cut_f = w_cut.to_f64();
        let mu_c_opt = ((k as f64) / (rho_f * w_hi_f).max(1e-36)).max(0.0);
        let mu_t_opt = ((t_size as f64) / w_cut_f.max(1e-36)).max(0.0);

        let ordered_cands = |opt_v: f64| -> Vec<BigRat> {
            let mut out = Vec::new();
            for x in [opt_v, opt_v * 0.5, opt_v * 2.0, opt_v * 0.25, 0.0] {
                let q = snap_clean_mu(x);
                if !out.contains(&q) {
                    out.push(q);
                }
            }
            out
        };
        let cands_c = ordered_cands(mu_c_opt);
        let cands_t = ordered_cands(mu_t_opt);
        let cands_e = vec![
            BigRat::zero(),
            BigRat::from_int(1),
            BigRat::from_int(2),
            BigRat::from_int(4),
            BigRat::from_int(8),
            BigRat::from_int(16),
        ];
        let target_log = 2.0 * b_lower.to_f64() - (n as f64) * lam_hi.log_abs_f64();

        let n_a_lo = (k + t_size).saturating_sub(n);
        let n_a_hi = k.min(t_size);
        let lw_lo = w_lo_f.ln();
        let lw_hi = w_hi_f.ln();
        let nf = n as f64;
        let n_log2 = nf * std::f64::consts::LN_2;
        let thresh = target_log + 0.05;

        let mut mu_info: HashMap<BigRat, (LagrangeCert, LagrangeCert, f64, f64)> = HashMap::new();
        for mu in cands_c.iter().chain(cands_t.iter()).chain(cands_e.iter()) {
            if !mu_info.contains_key(mu) {
                let mc = cache.get_min_cert(mu);
                let mo = cache.get_mout_cert(n, mu);
                let lmi = mc.bound.log_abs_f64();
                let lmo = mo.bound.log_abs_f64();
                mu_info.insert(mu.clone(), (mc, mo, lmi, lmo));
            }
        }

        let mut passing = Vec::new();
        for (it, mu_t) in cands_t.iter().enumerate() {
            let (_, _, lmin_t, lmout_t) = mu_info[mu_t];
            let mu_t_f = mu_t.to_f64();
            for (ic, mu_c) in cands_c.iter().enumerate() {
                let (_, _, lmin_c, lmout_c) = mu_info[mu_c];
                let mu_c_f = mu_c.to_f64();
                let mt_le_mc = mu_t <= mu_c;
                for (ie, mu_e) in cands_e.iter().enumerate() {
                    if mu_e > mu_c || mu_e > mu_t {
                        continue;
                    }
                    let (_, _, lmin_e, lmout_e) = mu_info[mu_e];
                    let mu_e_f = mu_e.to_f64();
                    let alpha_w = (mu_c_f - mu_e_f) * rho_f + mu_e_f;
                    let beta_c = (if is_sharp { 0.5 * mu_e_f } else { 0.0 }) - (mu_t_f - mu_e_f) * w_cut_f;
                    let end_log = (alpha_w * w_lo_f - beta_c - nf * lw_lo)
                        .max(alpha_w * w_hi_f - beta_c - nf * lw_hi);
                    let mut worst_f = -1e300_f64;
                    let mut rejected = false;
                    'na: for n_a in n_a_lo..=n_a_hi {
                        let n1 = if mt_le_mc { k } else { k - n_a };
                        let n2 = if mt_le_mc { t_size - n_a } else { t_size };
                        let n3 = n - n1 - n2;
                        for r1 in 0..=r.min(n1) {
                            for r2 in 0..=(r - r1).min(n2) {
                                let r3 = r - r1 - r2;
                                if n3 < r3 {
                                    continue;
                                }
                                let p12 = end_log
                                    + (r1 as f64) * lmin_c
                                    + ((n1 - r1) as f64) * lmout_c
                                    + (r2 as f64) * lmin_t
                                    + ((n2 - r2) as f64) * lmout_t;
                                let vf = if is_sharp {
                                    let bi = if r3 >= 1 {
                                        p12 + ((r3 - 1) as f64) * lmin_e + ((n3 - r3) as f64) * lmout_e
                                    } else {
                                        -1e300
                                    };
                                    let bo = if r3 + 1 <= n3 {
                                        -n_log2 + p12 + (r3 as f64) * lmin_e + ((n3 - 1 - r3) as f64) * lmout_e
                                    } else {
                                        -1e300
                                    };
                                    bi.max(bo)
                                } else {
                                    p12 + (r3 as f64) * lmin_e + ((n3 - r3) as f64) * lmout_e
                                };
                                if vf > worst_f {
                                    worst_f = vf;
                                    if worst_f >= thresh {
                                        rejected = true;
                                        break 'na;
                                    }
                                }
                            }
                        }
                    }
                    if !rejected {
                        passing.push((worst_f, it, ic, ie));
                    }
                }
            }
        }
        if passing.is_empty() {
            return None;
        }
        passing.sort_by(|a, b| a.0.total_cmp(&b.0));

        let half = BigRat::half();
        let half_n = half.pow(n as u32);
        let lam_n = lam_hi.pow(n as u32);

        for &(_, it, ic, ie) in passing.iter().take(4) {
            let mu_t = &cands_t[it];
            let mu_c = &cands_c[ic];
            let mu_e = &cands_e[ie];
            let mt_le_mc = mu_t <= mu_c;
            let (ref min_c, ref mout_c, _, _) = mu_info[mu_c];
            let (ref min_t, ref mout_t, _, _) = mu_info[mu_t];
            let (ref min_e, ref mout_e, _, _) = mu_info[mu_e];
            let alpha_w = mu_c.sub(mu_e).mul(&rho_hi).add(mu_e);
            let beta_c = if is_sharp {
                mu_e.mul(&half).sub(&mu_t.sub(mu_e).mul(w_cut))
            } else {
                mu_t.sub(mu_e).mul(w_cut).neg()
            };
            let x_lo = alpha_w.mul(w_lo).sub(&beta_c);
            let x_hi = alpha_w.mul(w_hi).sub(&beta_c);
            let (k_lo, b_lo) = cache.get_exp_div_pow(n as u32, &x_lo, w_lo);
            let (k_hi, b_hi) = cache.get_exp_div_pow(n as u32, &x_hi, w_hi);
            let end_b = b_lo.max(b_hi);
            if !check_exp_div_pow(k_lo, n as u32, &x_lo, w_lo, &end_b)
                || !check_exp_div_pow(k_hi, n as u32, &x_hi, w_hi, &end_b)
            {
                continue;
            }
            let mut worst = BigRat::zero();
            for n_a in n_a_lo..=n_a_hi {
                let n1 = if mt_le_mc { k } else { k - n_a };
                let n2 = if mt_le_mc { t_size - n_a } else { t_size };
                let n3 = n - n1 - n2;
                for r1 in 0..=r.min(n1) {
                    for r2 in 0..=(r - r1).min(n2) {
                        let r3 = r - r1 - r2;
                        if n3 < r3 {
                            continue;
                        }
                        let p12 = end_b
                            .mul(&min_c.bound.pow(r1 as u32))
                            .mul(&mout_c.bound.pow((n1 - r1) as u32))
                            .mul(&min_t.bound.pow(r2 as u32))
                            .mul(&mout_t.bound.pow((n2 - r2) as u32));
                        let val = if is_sharp {
                            let bi = if r3 >= 1 {
                                p12.mul(&min_e.bound.pow((r3 - 1) as u32))
                                    .mul(&mout_e.bound.pow((n3 - r3) as u32))
                            } else {
                                BigRat::zero()
                            };
                            let bo = if r3 + 1 <= n3 {
                                half_n
                                    .mul(&p12)
                                    .mul(&min_e.bound.pow(r3 as u32))
                                    .mul(&mout_e.bound.pow((n3 - 1 - r3) as u32))
                            } else {
                                BigRat::zero()
                            };
                            bi.max(bo)
                        } else {
                            p12.mul(&min_e.bound.pow(r3 as u32))
                                .mul(&mout_e.bound.pow((n3 - r3) as u32))
                        };
                        if val > worst {
                            worst = val;
                        }
                    }
                }
            }
            if !worst.is_pos() {
                continue;
            }
            let lag_b = worst.ceil_sig(6);
            let x_u = lag_b.mul(&lam_n);
            if let Some((um, ut, ur)) = synthesize_rat_log_cert_1(&x_u, b_lower) {
                return Some(Stage2LagrangeTailLeDmaxRow {
                    lam_hi: lam_hi.clone(),
                    lag_bound: lag_b,
                    cert: Stage2LagrangeTailLeCert {
                        s_t,
                        w_cut: w_cut.clone(),
                        min_c: min_c.clone(),
                        mout_c: mout_c.clone(),
                        min_t: min_t.clone(),
                        mout_t: mout_t.clone(),
                        min_e: min_e.clone(),
                        mout_e: mout_e.clone(),
                        end_cert: ExpEndpointCert {
                            k_lo,
                            k_hi,
                            bound: end_b,
                        },
                        is_sharp,
                    },
                    u_cert: RatLogCert { m: um, t: ut, r_rem: ur },
                });
            }
        }
        None
    };

    let e_idx = n - k;
    if e_idx < subset_dmax.len() {
        if let Some(row) = try_dcap(subset_dmax[e_idx] as u128, cache) {
            return Some(QuarticStage2WitnessFused::TailLeLagrangeCoupledDmax {
                m_grid,
                row,
            });
        }
    }
    let gp = smallest_valid_gp(k, n_q, facs, b0);
    if gp >= 2 && gp < u128::MAX {
        if let Some(row) = try_dcap(gp - 1, cache) {
            if let Some(pdd_c) = cache.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0) {
                return Some(QuarticStage2WitnessFused::TailLeLagrangeCoupledPdd {
                    m_grid,
                    row: Stage2LagrangeTailLePddRow {
                        gp,
                        pdd: pdd_c,
                        lam_hi: row.lam_hi,
                        lag_bound: row.lag_bound,
                        cert: row.cert,
                        u_cert: row.u_cert,
                    },
                });
            }
        }
    }
    None
}

/// Float fast-check for Wave N3 Stage-2 (includes unconditional Edmonds Sharp Boost + Coupled Lagrange when `is_ign_rpp = true`).
#[allow(clippy::too_many_arguments)]
pub fn fast_s2_check_jk_float_n3(
    n: usize,
    j: usize,
    kk: usize,
    is_ign_rpp: bool,
    w_lo_f: f64,
    w_hi_f: f64,
    fv: f64,
    eta_sq_f: f64,
    b_pdd_f: f64,
    b_lower_f: f64,
    log_nq_f: f64,
    log_d_base: f64,
    pdd_losses: &[f64],
    dmax_tab: &[u64],
    r: usize,
    ll_cur_f: f64,
    margin_pad: f64,
    allow_pdd_ladder: bool,
    cache: &mut Stage2Cache,
) -> bool {
    if is_ign_rpp
        && t3w_boost_sharp_f(
            n as i32,
            kk as i32,
            true,
            w_hi_f,
            w_hi_f,
            fv * 0.999,
            &[0.2, 0.5, 1.0, 2.0],
            &[0.05, 0.2, 1.0, 2.0],
        )
    {
        return true;
    }
    if fast_s2_check_jk_float(
        n,
        j,
        kk,
        w_lo_f,
        w_hi_f,
        fv,
        eta_sq_f,
        b_pdd_f,
        b_lower_f,
        log_nq_f,
        log_d_base,
        pdd_losses,
        dmax_tab,
        r,
        ll_cur_f,
        margin_pad,
        allow_pdd_ladder,
        cache,
    ) {
        return true;
    }
    if !is_ign_rpp {
        return false;
    }
    let qpc = q_prod_cap_w_quartic_f(256, w_hi_f, j);
    let th2 = qpc * (fv / (j as f64)).powi(j as i32) / eta_sq_f;
    let e = n - kk;
    let try_d = |d_cap: u128| -> bool {
        let d2 = (d_cap as f64) * (d_cap as f64);
        let rho = d2 * th2;
        let x_max = rho * w_hi_f;
        if t3w_boost_sharp_f(
            n as i32,
            kk as i32,
            true,
            w_hi_f,
            x_max * 0.995,
            fv * 0.999,
            &[0.2, 0.5, 1.0, 2.0],
            &[0.05, 0.2, 1.0, 2.0],
        ) {
            return true;
        }
        if rho < 0.999 {
            let coupled_target = 2.0 * (b_lower_f - margin_pad) - (n as f64) * ll_cur_f;
            let a_ok = x_max < 0.5
                || t3w_boost_branch_a_sharp_f(n as i32, kk as i32, true, w_hi_f, x_max * 0.995, fv * 0.999, &[0.2, 0.5, 1.0, 2.0])
                || coupled_lagrange_closes_f(n, kk, r, w_lo_f, w_hi_f, rho, true, coupled_target);
            if a_ok {
                if t3w_boost_branch_b_range_f(n as i32, kk as i32, true, w_hi_f, 0.0, x_max * 0.995, fv * 0.999, &[0.05, 0.2, 1.0, 2.0]) {
                    return true;
                }
                if coupled_lagrange_closes_f(n, kk, r, w_lo_f, w_hi_f, rho, false, coupled_target) {
                    return true;
                }
                let hi_cap = x_max.min(w_hi_f - 0.5);
                if hi_cap > 0.05 {
                    for &frac in &[0.25, 0.5, 0.75] {
                        let xc = hi_cap * frac;
                        if t3w_boost_branch_b_range_f(n as i32, kk as i32, true, w_hi_f, xc, x_max * 0.995, fv * 0.999, &[0.05, 0.2, 1.0, 2.0]) {
                            let rho_eff = rho.min(xc / w_lo_f);
                            if coupled_lagrange_closes_f(n, kk, r, w_lo_f, w_hi_f, rho_eff, false, coupled_target) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        false
    };
    if e < dmax_tab.len() && try_d(dmax_tab[e] as u128) {
        return true;
    }
    let log_neff = log_nq_f + log_d_base - pdd_losses[kk];
    let g_p: u128 = if b_pdd_f <= log_neff {
        2
    } else {
        let ea = (b_pdd_f + 0.03 - log_neff) / ((kk - 1) as f64);
        if ea > 80.0 {
            u128::MAX
        } else {
            ((ea.exp().floor() as u128) + 1).max(2)
        }
    };
    if g_p >= 2 && g_p < u128::MAX && try_d(g_p - 1) {
        return true;
    }
    false
}

/// Unified Wave N3 Stage-2 witness synthesizer (`QuarticStage2WitnessFused`), fusing:
/// - Unconditional Edmonds (`allow_ed = true`) + Sharp Quadratic Branch A + Branch B (`is_ign_rpp = true`)
/// - `tailGe` (`ge_list`)
/// - All Wave N2 `.ign` witnesses (`WCompl`, `RhoT3w`, `Dmax`/`Pdd`/`PddLadder`)
/// - `RhoT3wBoostSharpDmax` / `Pdd` (`is_ign_rpp = true`)
/// - Coupled `TailLe` 4-Block Lagrange (`tail_le_ctx`)
/// - Branch-Coupled Boost–Lagrange (`BranchCoupledDmax` / `Pdd`, `is_ign_rpp = true`)!
#[allow(clippy::too_many_arguments)]
pub fn synthesize_stage2_witness_n3(
    mode: PoolMode,
    n: usize,
    k: usize,
    r: usize,
    m: usize,
    j: usize,
    d_cell: u128,
    p_prev_nat: &BigUint,
    w_lo: &BigRat,
    w_hi: &BigRat,
    fj: &BigRat,
    b0: &BigRat,
    b_lower: &BigRat,
    n_q: &BigUint,
    facs: &[(u64, u32)],
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    subset_dmax: &[u64],
    is_ign_rpp: bool,
    allow_rho_t3w: bool,
    cache: &mut Stage2Cache,
) -> Option<QuarticStage2WitnessFused> {
    let b0_ceil = BigRat::from_f64_ceil(b0.to_f64(), 10);
    let tl_owned = tail_le_ctx.map(|(s, w)| (s, w.clone()));
    let ge_vec = ge_list.to_vec();
    let dmax_key = (
        mode,
        k,
        j,
        is_ign_rpp,
        w_lo.clone(),
        w_hi.clone(),
        fj.clone(),
        tl_owned.clone(),
        ge_vec.clone(),
        allow_rho_t3w,
    );
    if let Some(w) = cache.n3_dmax.get(&dmax_key) {
        return Some(w.clone());
    }
    let pdd_key = (
        mode,
        k,
        j,
        is_ign_rpp,
        w_lo.clone(),
        w_hi.clone(),
        fj.clone(),
        b0_ceil.clone(),
        tl_owned,
        ge_vec,
        allow_rho_t3w,
    );
    if let Some(w) = cache.n3_pdd.get(&pdd_key) {
        return Some(w.clone());
    }

    let eta_sq = eta_for_mode(mode, j);

    // 1. Unconditional Boost / Sharp Boost (when RPP is .ign -> unconditional Edmonds allow_ed = true!)
    if is_ign_rpp {
        let cuts_a_cands = boost_cut_a_candidates();
        let cuts_b_cands = boost_cut_b_candidates();
        for cuts in &cuts_b_cands {
            if check_t3w_boost(n as i32, k as i32, true, w_hi, fj, cuts) {
                let res = QuarticStage2WitnessFused::T3wBoostUncond { cuts: cuts.clone() };
                cache.n3_dmax.insert(dmax_key, res.clone());
                return Some(res);
            }
        }
        for cuts_a in &cuts_a_cands {
            for cuts_b in &cuts_b_cands {
                if check_t3w_boost_sharp(n as i32, k as i32, true, w_hi, fj, cuts_a, cuts_b) {
                    let res = QuarticStage2WitnessFused::T3wBoostSharp {
                        cuts_a: cuts_a.clone(),
                        cuts_b: cuts_b.clone(),
                    };
                    cache.n3_dmax.insert(dmax_key, res.clone());
                    return Some(res);
                }
            }
        }
    }

    // 2. tailGe (cheap & universal)
    if let Some(w_tg) = synthesize_stage2_tail_ge(n, k, j, n_q, facs, w_hi, fj, &eta_sq, b0, ge_list, subset_dmax, cache) {
        let res = QuarticStage2WitnessFused::N2(w_tg.clone());
        match &w_tg {
            QuarticStage2WitnessN2::TailGeDmax { .. } => {
                cache.n3_dmax.insert(dmax_key, res.clone());
            }
            QuarticStage2WitnessN2::TailGePdd { row, .. } => {
                if cache.check_pdd_log_cert(k, n_q, facs, row.gp, &b0_ceil, row.pdd) {
                    cache.n3_pdd.insert(pdd_key, res.clone());
                }
            }
            _ => {}
        }
        return Some(res);
    }

    // 3. RhoT3wBoostSharp (when RPP is .ign) — cheap & strong!
    let e_idx = n - k;
    let w_hi_f = w_hi.to_f64();
    let fj_f = fj.to_f64();
    let eta_sq_f = eta_sq.to_f64();
    let qpc_f = q_prod_cap_w_quartic_f(256, w_hi_f, j);
    let th2_f = qpc_f * (fj_f / (j as f64)).powi(j as i32) / eta_sq_f;
    let gp = smallest_valid_gp(k, n_q, facs, b0);

    if is_ign_rpp {
        let cuts_a_cands = boost_cut_a_candidates();
        let cuts_b_cands = boost_cut_b_candidates();
        if e_idx < subset_dmax.len() {
            let d_max = subset_dmax[e_idx];
            let x_max_dm_f = (d_max as f64) * (d_max as f64) * th2_f * w_hi_f * 0.995;
            if t3w_boost_sharp_f(
                n as i32,
                k as i32,
                true,
                w_hi_f,
                x_max_dm_f,
                fj_f * 0.999,
                &[0.2, 0.5, 1.0, 2.0],
                &[0.05, 0.2, 1.0, 2.0],
            ) {
                for cuts_a in &cuts_a_cands {
                    for cuts_b in &cuts_b_cands[..3] {
                        for &m_th2 in &[16u64, 64, 256] {
                            if check_rho_t3w_boost_sharp_eta(
                                n as i32,
                                k as i32,
                                j as u32,
                                m_th2,
                                d_max as u128,
                                true,
                                w_hi,
                                fj,
                                &eta_sq,
                                cuts_a,
                                cuts_b,
                            ) {
                                let res = QuarticStage2WitnessFused::RhoT3wBoostSharpDmax {
                                    m_grid: m_th2,
                                    cuts_a: cuts_a.clone(),
                                    cuts_b: cuts_b.clone(),
                                };
                                cache.n3_dmax.insert(dmax_key, res.clone());
                                return Some(res);
                            }
                        }
                    }
                }
            }
        }
        if gp >= 2 && gp < u128::MAX {
            let x_max_gp_f = ((gp - 1) as f64) * ((gp - 1) as f64) * th2_f * w_hi_f * 0.995;
            if t3w_boost_sharp_f(
                n as i32,
                k as i32,
                true,
                w_hi_f,
                x_max_gp_f,
                fj_f * 0.999,
                &[0.2, 0.5, 1.0, 2.0],
                &[0.05, 0.2, 1.0, 2.0],
            ) {
                for cuts_a in &cuts_a_cands {
                    for cuts_b in &cuts_b_cands[..3] {
                        for &m_th2 in &[16u64, 64, 256] {
                            if check_rho_t3w_boost_sharp_eta(
                                n as i32,
                                k as i32,
                                j as u32,
                                m_th2,
                                gp - 1,
                                true,
                                w_hi,
                                fj,
                                &eta_sq,
                                cuts_a,
                                cuts_b,
                            ) {
                                let mut valid_at_ceil = false;
                                let mut pdd_c = None;
                                if smallest_valid_gp(k, n_q, facs, &b0_ceil) == gp {
                                    pdd_c = cache.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, &b0_ceil);
                                    if pdd_c.is_some() {
                                        valid_at_ceil = true;
                                    }
                                }
                                if pdd_c.is_none() {
                                    pdd_c = cache.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0);
                                }
                                if let Some(pc) = pdd_c {
                                    let res = QuarticStage2WitnessFused::RhoT3wBoostSharpPdd {
                                        m_grid: m_th2,
                                        cuts_a: cuts_a.clone(),
                                        cuts_b: cuts_b.clone(),
                                        row: Stage2RhoT3wPddRow { gp, pdd: pc },
                                    };
                                    if valid_at_ceil {
                                        cache.n3_pdd.insert(pdd_key, res.clone());
                                    }
                                    return Some(res);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // 4. Standard Wave N2 witness (WCompl, RhoT3w, Dmax/Pdd/PddLadder)
    if let Some(w_n2) = synthesize_stage2_witness_n2(
        mode,
        n,
        k,
        r,
        m,
        j,
        d_cell,
        p_prev_nat,
        w_lo,
        w_hi,
        fj,
        b0,
        b_lower,
        n_q,
        facs,
        None,
        &[],
        subset_dmax,
        allow_rho_t3w,
        cache,
    ) {
        let res = QuarticStage2WitnessFused::N2(w_n2.clone());
        match &w_n2 {
            QuarticStage2WitnessN2::Ign(QuarticStage2WitnessIgnition::WComplDmax { .. })
            | QuarticStage2WitnessN2::Ign(QuarticStage2WitnessIgnition::RhoT3wDmax { .. }) => {
                cache.n3_dmax.insert(dmax_key, res.clone());
            }
            QuarticStage2WitnessN2::Ign(QuarticStage2WitnessIgnition::WComplPdd { row, .. })
            | QuarticStage2WitnessN2::Ign(QuarticStage2WitnessIgnition::RhoT3wPdd { row, .. }) => {
                if cache.check_pdd_log_cert(k, n_q, facs, row.gp, &b0_ceil, row.pdd) {
                    cache.n3_pdd.insert(pdd_key, res.clone());
                }
            }
            _ => {}
        }
        return Some(res);
    }

    // 5. Coupled TailLe 4-Block Lagrange (then fallback to uncoupled TailLeLagrange)
    if let Some(tl) = tail_le_ctx {
        if !p_prev_nat.is_zero() {
            let scale_m = BigUint::from_u64(HKZ3_SCALE).pow(m as u32);
            let lam_hi = BigRat::from_big(false, scale_m.mul(&BigUint::from_u128(d_cell)), p_prev_nat.clone()).ceil_sig(7);
            if let Some(w_tlc) = synthesize_stage2_tail_le_lagrange_coupled(
                n, k, r, j, n_q, facs, w_lo, w_hi, fj, &eta_sq, &lam_hi, b0, b_lower, tl, subset_dmax, cache,
            ) {
                return Some(w_tlc);
            }
            if let Some(w_tl) = synthesize_stage2_tail_le_lagrange(
                n, k, r, j, n_q, facs, w_lo, w_hi, fj, &eta_sq, &lam_hi, b0, b_lower, tl, subset_dmax, cache,
            ) {
                return Some(QuarticStage2WitnessFused::N2(w_tl));
            }
        }
    }

    // 6. Branch-Coupled Boost–Lagrange (when RPP is .ign, recovers sharp u_{k_0} = 1 even when rho >= 1/(2 W_hi)!)
    if is_ign_rpp && !p_prev_nat.is_zero() {
        let scale_m = BigUint::from_u64(HKZ3_SCALE).pow(m as u32);
        let lam_hi = BigRat::from_big(false, scale_m.mul(&BigUint::from_u128(d_cell)), p_prev_nat.clone()).ceil_sig(7);
        if e_idx < subset_dmax.len() {
            let d_max = subset_dmax[e_idx] as u128;
            for &m_th2 in &[64u64, 256] {
                if let Some(row) = synthesize_stage2_branch_coupled_row(
                    n, k, r, j, m_th2, d_max, w_lo, w_hi, fj, &eta_sq, &lam_hi, b_lower, cache,
                ) {
                    return Some(QuarticStage2WitnessFused::BranchCoupledDmax { m_grid: m_th2, row });
                }
            }
        }
        if gp >= 2 && gp < u128::MAX {
            for &m_th2 in &[64u64, 256] {
                if let Some(core) = synthesize_stage2_branch_coupled_row(
                    n, k, r, j, m_th2, gp - 1, w_lo, w_hi, fj, &eta_sq, &lam_hi, b_lower, cache,
                ) {
                    if let Some(pdd_c) = cache.synthesize_fast_pdd_log_cert(k, n_q, facs, gp, b0) {
                        return Some(QuarticStage2WitnessFused::BranchCoupledPdd {
                            m_grid: m_th2,
                            row: Stage2BranchCoupledPddRow { gp, pdd: pdd_c, core },
                        });
                    }
                }
            }
        }
    }

    None
}
