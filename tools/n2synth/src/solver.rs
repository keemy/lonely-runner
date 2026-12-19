//! Per-interval and per-region Wave N2 & Stage-0 Boost solvers, adaptive micro-stepping,
//! W-grid construction, `NQ_floor` and `PrimeCert` synthesizers.

use crate::bigint::{BigRat, BigUint};
use crate::caps::{max_odd_le, pareto_dedup_cells};
use crate::hw_rpp::{
    build_stage_row, build_stage_row_mode, check_rpp_n2_entry_fj_bound,
    check_rpp_n3_deep_entry_fj_bound, check_rpp_n3_deep_hkz3_entry_fj_bound,
    check_rpp_n3_deep_w3_entry_fj_bound, check_rpp_n3_entry_fj_bound,
    compute_best_hw_all_ranks_cached, compute_rpp_per_s_f, eta_for_mode,
    eval_pooling_log_plast, eval_pooling_log_plast_mode, is_pure_iso_rpp_n3_deep_hkz3,
    stage0_fj_q, synthesize_rpp_level_tang_bounded, synthesize_rpp_n2_entry,
    synthesize_rpp_n3_deep_entry, synthesize_rpp_n3_deep_hkz3_entry,
    synthesize_rpp_n3_deep_hkz3_pure_iso_entry, synthesize_rpp_n3_deep_w3_entry_from_base,
    synthesize_rpp_n3_entry, RppSubCache, HKZ3_SCALE,
};
use crate::qmath::{
    check_stage2_rho_t3w_eta, check_stage2_wcompl_eta, check_t3w_fj_closed,
    q_prod_cap_w_quartic_f, synthesize_rat_log_cert_2, t3w_boost_f,
};
use crate::stage2::{
    fast_s2_check_jk_float, fast_s2_check_jk_float_n3, fast_s2_check_jk_nolag_float,
    smallest_valid_gp, synthesize_stage2_witness_boost, synthesize_stage2_witness_ign,
    synthesize_stage2_witness_n2, synthesize_stage2_witness_n3, Stage2Cache,
};
use crate::types::{
    CalcEntry, PoolMode, PrimeCert, QuarticCellChainBoostCert, QuarticCellChainN2Cert,
    QuarticCellChainN3Cert, QuarticLadderRoundBoost, QuarticLadderRoundN2, QuarticLadderRoundN3,
    QuarticLevelAdvanceBoost, QuarticLevelAdvanceN2, QuarticLevelAdvanceN3,
    QuarticRppEntryIgnition, QuarticRppN2Entry, QuarticRppN3DeepEntry, QuarticRppN3DeepHkz3Entry,
    QuarticRppN3DeepW3Entry, QuarticRppN3Entry,
    QuarticStage2WitnessBoost, QuarticStage2WitnessFused, QuarticStage2WitnessIgnition,
    QuarticStage2WitnessN2, QuarticStageRow, QuarticStageStepBoost, QuarticStageStepN2,
    QuarticStageStepN3, RatLogCert, SolvedRegion, Stage2RhoT3wPddRow, SynthMode,
    WIntervalChainBoost, WIntervalChainN2, WIntervalChainN3, WIntervalChainN3Deep,
    WIntervalChainN3DeepHkz3, WIntervalChainN3DeepW3, WRegionBoost,
    WRegionN2, WRegionN3, WRegionN3Deep, WRegionN3DeepHkz3, WRegionN3DeepW3, WTailLayerN2,
    WTailLayerN3, WTailLayerN3Deep, WTailLayerN3DeepHkz3, WTailLayerN3DeepW3,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::time::Instant;

#[derive(Clone, Debug)]
pub struct SynthOptions {
    pub rpp_steps: usize,
    pub prefix_sig: usize,
    pub stage1_ge: Vec<(usize, BigRat)>,
    pub mode: SynthMode,
}

impl Default for SynthOptions {
    fn default() -> Self {
        Self {
            rpp_steps: 10,
            prefix_sig: 4,
            stage1_ge: vec![
                (1, BigRat::from_i128(1, 500)),
                (2, BigRat::from_i128(1, 500)),
                (3, BigRat::from_i128(1, 200)),
            ],
            mode: SynthMode::N2,
        }
    }
}

pub struct RoundContext<'a> {
    pub n: usize,
    pub r_hi: usize,
    pub d_base: u64,
    pub active_cells: &'a [(usize, usize, u128)],
    pub b_prior: Option<&'a BigRat>,
    pub b_scen: &'a BigRat,
    pub b_round: &'a BigRat,
    pub n_q: &'a BigUint,
    pub facs: &'a [(u64, u32)],
    pub subset_dmax: &'a [u64],
    pub calc_table: &'a [CalcEntry],
    pub pdd_losses: &'a [f64],
    pub is_final: bool,
    pub opts: &'a SynthOptions,
}

fn low_w_s2_cascade() -> Vec<(usize, BigRat)> {
    let p10 = |e: u32| BigRat::from_big(false, BigUint::one(), BigUint::from_u64(10).pow(e));
    vec![
        (6, p10(22)),
        (6, p10(13)),
        (6, p10(8)),
        (6, p10(5)),
        (6, p10(3)),
        (6, p10(2)),
        (10, p10(9)),
        (14, p10(18)),
    ]
}

fn low_w_s2_cascade_dense() -> Vec<(usize, BigRat)> {
    let p10 = |e: u32| BigRat::from_big(false, BigUint::one(), BigUint::from_u64(10).pow(e));
    vec![
        (6, p10(22)),
        (6, p10(16)),
        (6, p10(11)),
        (6, p10(8)),
        (6, p10(7)),
        (6, p10(6)),
        (6, p10(5)),
        (6, p10(4)),
        (6, p10(3)),
        (6, p10(2)),
        (10, p10(9)),
        (14, p10(18)),
    ]
}

// ============================================================================
// 1. Float & Exact `.ign` Stepper (`synthesize_round_steps_rational`, `synthesize_cell_chain`)
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn float_ign_round_closes(
    mode: PoolMode,
    n: usize,
    r: usize,
    s_max: usize,
    d_cell: u128,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    f0_f: &[f64],
    fcap_f: &[f64],
    bp_f: f64,
    b_lo_f: f64,
    log_nq_f: f64,
    log_d_base: f64,
    pdd_losses: &[f64],
    dmax_tab: &[u64],
    pad_m: f64,
    use_pl: bool,
    cache: &mut Stage2Cache,
) -> (bool, f64) {
    let m = n - 1 - r;
    let use_vor = mode == PoolMode::Vor2D;
    let log_d = (d_cell as f64).ln();
    let log_h = h_val.log_abs_f64();
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let mut f_cur = f0_f.to_vec();
    let mut lp = eval_pooling_log_plast(&f_cur, use_vor);
    let mut b_cur = 0.5 * (n as f64) * (log_d - log_h - lp);
    let mut ll_cur = log_d - lp;
    let mut b_pdd = b_cur.min(bp_f);
    if b_cur <= b_lo_f {
        return (true, b_cur);
    }
    for _ in 0..16 {
        let mut f_nxt = f_cur.clone();
        let mut moved = false;
        for j in 1..=m {
            if f_cur[j - 1] >= fcap_f[j - 1] - 1e-12 {
                continue;
            }
            let eta_sq_f = eta_for_mode(mode, j).to_f64();
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let mut ok_f = |fv: f64| -> bool {
                for kk in 2..=k_max {
                    if !fast_s2_check_jk_float(
                        n, j, kk, w_lo_f, w_hi_f, fv, eta_sq_f, b_pdd, b_lo_f, log_nq_f,
                        log_d_base, pdd_losses, dmax_tab, r, ll_cur, pad_m, use_pl, cache,
                    ) {
                        return false;
                    }
                }
                true
            };
            if ok_f(fcap_f[j - 1]) {
                f_nxt[j - 1] = fcap_f[j - 1];
                moved = true;
            } else {
                let (mut lo_f, mut hi_f) = (f_cur[j - 1], fcap_f[j - 1]);
                let mut best_f = lo_f;
                for _ in 0..9 {
                    let mid_f = if lo_f > 0.0 { (lo_f * hi_f).sqrt() } else { 0.5 * (lo_f + hi_f) };
                    if ok_f(mid_f) {
                        best_f = mid_f;
                        lo_f = mid_f;
                    } else {
                        hi_f = mid_f;
                    }
                }
                if best_f > f_cur[j - 1] * 1.003 {
                    f_nxt[j - 1] = best_f;
                    moved = true;
                }
            }
        }
        if !moved {
            break;
        }
        let prev_b = b_cur;
        f_cur = f_nxt;
        lp = eval_pooling_log_plast(&f_cur, use_vor);
        b_cur = 0.5 * (n as f64) * (log_d - log_h - lp);
        ll_cur = ll_cur.min(log_d - lp);
        b_pdd = b_pdd.min(b_cur);
        if b_cur <= b_lo_f {
            return (true, b_cur);
        }
        if prev_b - b_cur < 0.02 {
            break;
        }
    }
    (b_cur <= b_lo_f, b_cur)
}

#[derive(Clone, Debug)]
struct IgnLevelAdvance {
    j_idx: usize,
    rpp_idx: usize,
    s2_certs: Vec<(usize, QuarticStage2WitnessIgnition)>,
}

#[derive(Clone, Debug)]
struct IgnStageStep {
    next: QuarticStageRow,
    advances: Vec<IgnLevelAdvance>,
}

#[derive(Clone, Debug)]
struct IgnLadderRound {
    b_mid: BigRat,
    steps: Vec<IgnStageStep>,
}

struct IgnCellChain {
    mode: PoolMode,
    r: usize,
    a: usize,
    d_cell: u128,
    s_max: usize,
    hw_idx: usize,
    init_stage: QuarticStageRow,
    rounds: Vec<IgnLadderRound>,
    steps: Vec<IgnStageStep>,
}

fn wrap_ign_steps_to_boost(sts: Vec<IgnStageStep>) -> Vec<QuarticStageStepBoost> {
    sts.into_iter()
        .map(|st| QuarticStageStepBoost {
            next: st.next,
            advances: st
                .advances
                .into_iter()
                .map(|a| QuarticLevelAdvanceBoost {
                    j_idx: a.j_idx,
                    rpp_idx: a.rpp_idx,
                    s2_certs: a
                        .s2_certs
                        .into_iter()
                        .map(|(k, w)| (k, QuarticStage2WitnessBoost::Ign(w)))
                        .collect(),
                })
                .collect(),
        })
        .collect()
}

fn wrap_ign_steps_to_n2(sts: Vec<IgnStageStep>) -> Vec<QuarticStageStepN2> {
    sts.into_iter()
        .map(|st| QuarticStageStepN2 {
            next: st.next,
            advances: st
                .advances
                .into_iter()
                .map(|a| QuarticLevelAdvanceN2 {
                    j_idx: a.j_idx,
                    rpp_idx: a.rpp_idx,
                    s2_certs: a
                        .s2_certs
                        .into_iter()
                        .map(|(k, w)| (k, QuarticStage2WitnessN2::Ign(w)))
                        .collect(),
                })
                .collect(),
        })
        .collect()
}

fn wrap_ign_cell_to_boost(c: IgnCellChain) -> QuarticCellChainBoostCert {
    QuarticCellChainBoostCert {
        mode: c.mode,
        r: c.r,
        a: c.a,
        d_cell: c.d_cell,
        s_max: c.s_max,
        hw_idx: c.hw_idx,
        init_stage: c.init_stage,
        rounds: c
            .rounds
            .into_iter()
            .map(|rd| QuarticLadderRoundBoost {
                b_mid: rd.b_mid,
                steps: wrap_ign_steps_to_boost(rd.steps),
            })
            .collect(),
        steps: wrap_ign_steps_to_boost(c.steps),
    }
}

fn wrap_ign_cell_to_n2(c: IgnCellChain) -> QuarticCellChainN2Cert {
    QuarticCellChainN2Cert {
        mode: c.mode,
        r: c.r,
        a: c.a,
        d_cell: c.d_cell,
        s_max: c.s_max,
        hw_idx: c.hw_idx,
        init_stage: c.init_stage,
        rounds: c
            .rounds
            .into_iter()
            .map(|rd| QuarticLadderRoundN2 {
                b_mid: rd.b_mid,
                steps: wrap_ign_steps_to_n2(rd.steps),
            })
            .collect(),
        steps: wrap_ign_steps_to_n2(c.steps),
    }
}

fn snap_clean_fj(cand_f: f64, f_prev_q: &BigRat, f_cap_q: &BigRat) -> BigRat {
    let p = ((-cand_f.max(1e-12).log10()).ceil() as i32 + 3).max(4).min(12) as u32;
    let den_f = 10i128.pow(p);
    let lo_c = BigRat::from_f64_floor(cand_f * 0.992, den_f);
    let hi_c = BigRat::from_f64_floor(cand_f, den_f).min(f_cap_q.clone());
    let lo_m = f_prev_q.clone().max(lo_c);
    if hi_c > lo_m && lo_m.is_nonneg() {
        let s = BigRat::simplest_in_interval(&lo_m, &hi_c);
        if &s > f_prev_q {
            s
        } else {
            hi_c
        }
    } else {
        hi_c
    }
}

#[allow(clippy::too_many_arguments)]
fn synthesize_round_steps_rational(
    mode: PoolMode,
    n: usize,
    r: usize,
    d_cell: u128,
    s_max: usize,
    x_q: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    init_stage: &QuarticStageRow,
    fcap_q: &[BigRat],
    rpp_idx_by_j: &[usize],
    b_prior_q: &BigRat,
    b_end_q: &BigRat,
    b_lower_q: &BigRat,
    n_q: &BigUint,
    d_base: u64,
    facs: &[(u64, u32)],
    pdd_losses: &[f64],
    allow_pdd_ladder: bool,
    dmax_tab: &[u64],
    cache: &mut Stage2Cache,
) -> Option<Vec<IgnStageStep>> {
    if &init_stage.b_stage <= b_end_q {
        return Some(Vec::new());
    }
    let m = n - 1 - r;
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let log_nq_f = n_q.log_f64();
    let log_d_base = (d_base as f64).ln();
    let log_d_div_h = ((4 * n * n) as f64).ln() - x_q.log_abs_f64();
    let use_vor = mode == PoolMode::Vor2D;
    let b_end_f = b_end_q.to_f64();

    let est_b_from_fs = |fs_list: &[BigRat]| -> f64 {
        let fv: Vec<f64> = fs_list.iter().map(|v| v.to_f64()).collect();
        let lp = eval_pooling_log_plast(&fv, use_vor);
        0.5 * (n as f64) * (-log_d_div_h - lp)
    };

    let mut curr_stage = init_stage.clone();
    let mut steps = Vec::new();
    for _iter in 0..18 {
        let p_prev_nat = curr_stage.row.ps_nat[m - 1].clone();
        let b0_q = if b_prior_q <= &curr_stage.b_stage {
            b_prior_q.clone()
        } else {
            curr_stage.b_stage.clone()
        };
        let b0_f = b0_q.to_f64();
        let b_lo_f = b_lower_q.to_f64();
        let ll_cur_f = (d_cell as f64).ln() + (m as f64) * (HKZ3_SCALE as f64).ln() - p_prev_nat.log_f64();
        let f_curr = curr_stage.row.fs.clone();
        let prev_b_f = curr_stage.b_stage.to_f64();

        // PASS A: Zero-Lagrange witnesses
        let mut f_a = f_curr.clone();
        let mut adv_a = Vec::new();
        let mut moved_a = false;
        for j_idx in 0..m {
            let j = j_idx + 1;
            let f_prev_q = &f_curr[j_idx];
            let f_cap_q = &fcap_q[j_idx];
            if f_prev_q >= f_cap_q {
                continue;
            }
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let eta_sq = eta_for_mode(mode, j);
            let eta_sq_f = eta_sq.to_f64();

            let float_nolag_ok = |fv: f64| -> bool {
                (2..=k_max).all(|kk| {
                    fast_s2_check_jk_nolag_float(
                        n, j, kk, w_lo_f, w_hi_f, fv, eta_sq_f, b0_f, log_nq_f, log_d_base, pdd_losses, dmax_tab,
                    )
                })
            };

            let try_exact_nolag = |fj_try: &BigRat, cache: &mut Stage2Cache| -> Option<Vec<(usize, QuarticStage2WitnessIgnition)>> {
                let mut s2_list = Vec::new();
                for kk in 2..=k_max {
                    if check_t3w_fj_closed(n as i32, kk as i32, fj_try) {
                        continue;
                    }
                    let e = n - kk;
                    let has_d = e < dmax_tab.len();
                    let dm = if has_d { dmax_tab[e] } else { 0 };
                    let mut w_found = None;
                    if has_d {
                        for &m_th2 in &[16u64, 64, 256] {
                            if check_stage2_wcompl_eta(n as i32, kk as i32, j as u32, m_th2, dm as u128, w_lo, w_hi, fj_try, &eta_sq) {
                                w_found = Some(QuarticStage2WitnessIgnition::WComplDmax { m_grid: m_th2 });
                                break;
                            }
                        }
                        if w_found.is_none() {
                            for &m_th2 in &[16u64, 64, 256] {
                                if check_stage2_rho_t3w_eta(n as i32, kk as i32, j as u32, m_th2, dm as u128, w_hi, fj_try, &eta_sq) {
                                    w_found = Some(QuarticStage2WitnessIgnition::RhoT3wDmax { m_grid: m_th2 });
                                    break;
                                }
                            }
                        }
                    }
                    if w_found.is_none() {
                        let gp = smallest_valid_gp(kk, n_q, facs, &b0_q);
                        let th2_a = q_prod_cap_w_quartic_f(256, w_hi_f, j)
                            * (fj_try.to_f64() / (j as f64)).powi(j as i32)
                            / eta_sq_f;
                        if gp < u128::MAX
                            && th2_a > 0.0
                            && 2.0 * ((gp - 1).max(1) as f64).ln() + th2_a.ln() < 0.05
                        {
                            for &m_th2 in &[16u64, 64, 256] {
                                if check_stage2_wcompl_eta(n as i32, kk as i32, j as u32, m_th2, gp - 1, w_lo, w_hi, fj_try, &eta_sq) {
                                    if let Some(pdd_c) = cache.synthesize_fast_pdd_log_cert(kk, n_q, facs, gp, &b0_q) {
                                        w_found = Some(QuarticStage2WitnessIgnition::WComplPdd {
                                            m_grid: m_th2,
                                            row: Stage2RhoT3wPddRow { gp, pdd: pdd_c },
                                        });
                                        break;
                                    }
                                }
                            }
                            if w_found.is_none() {
                                for &m_th2 in &[16u64, 64, 256] {
                                    if check_stage2_rho_t3w_eta(n as i32, kk as i32, j as u32, m_th2, gp - 1, w_hi, fj_try, &eta_sq) {
                                        if let Some(pdd_c) = cache.synthesize_fast_pdd_log_cert(kk, n_q, facs, gp, &b0_q) {
                                            w_found = Some(QuarticStage2WitnessIgnition::RhoT3wPdd {
                                                m_grid: m_th2,
                                                row: Stage2RhoT3wPddRow { gp, pdd: pdd_c },
                                            });
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    s2_list.push((kk, w_found?));
                }
                Some(s2_list)
            };

            let mut ch_fj = None;
            let mut ch_s2 = None;
            if float_nolag_ok(f_cap_q.to_f64()) {
                if let Some(s2) = try_exact_nolag(f_cap_q, cache) {
                    ch_fj = Some(f_cap_q.clone());
                    ch_s2 = Some(s2);
                }
            }
            if ch_fj.is_none() {
                let (mut lo_f, mut hi_f) = (f_prev_q.to_f64(), f_cap_q.to_f64());
                let mut best_f = lo_f;
                for _ in 0..9 {
                    let mid_f = if lo_f > 0.0 { (lo_f * hi_f).sqrt() } else { 0.5 * (lo_f + hi_f) };
                    if float_nolag_ok(mid_f) {
                        best_f = mid_f;
                        lo_f = mid_f;
                    } else {
                        hi_f = mid_f;
                    }
                }
                if best_f > f_prev_q.to_f64() * 1.04 {
                    for &sc in &[1.0_f64, 0.98, 0.94] {
                        let cq = snap_clean_fj(best_f * sc, f_prev_q, f_cap_q);
                        if &cq <= f_prev_q {
                            continue;
                        }
                        if let Some(s2) = try_exact_nolag(&cq, cache) {
                            ch_fj = Some(cq);
                            ch_s2 = Some(s2);
                            break;
                        }
                    }
                }
            }
            if let (Some(cf), Some(cs2)) = (ch_fj, ch_s2) {
                f_a[j_idx] = cf;
                adv_a.push(IgnLevelAdvance {
                    j_idx,
                    rpp_idx: rpp_idx_by_j[j],
                    s2_certs: cs2,
                });
                moved_a = true;
                if est_b_from_fs(&f_a) <= b_end_f - 0.03 {
                    break;
                }
            }
        }

        if moved_a {
            let b_est_a = est_b_from_fs(&f_a);
            if b_est_a <= b_end_f - 0.02 || (prev_b_f - b_est_a >= 0.25) {
                let next_stage = build_stage_row(mode, n, r, d_cell, x_q, &f_a, Some(b_end_q))?;
                steps.push(IgnStageStep {
                    next: next_stage.clone(),
                    advances: adv_a,
                });
                let prev_b = curr_stage.b_stage.clone();
                curr_stage = next_stage;
                if &curr_stage.b_stage <= b_end_q {
                    return Some(steps);
                }
                let _ = prev_b;
                continue;
            }
        }

        // PASS B: Include Lagrange witnesses
        let mut f_next = f_a;
        let mut adv_by_j: BTreeMap<usize, IgnLevelAdvance> =
            adv_a.into_iter().map(|a| (a.j_idx, a)).collect();
        let mut moved = moved_a;

        let mut cand_js: Vec<(usize, f64, usize, f64)> = Vec::new();
        for j_idx in 0..m {
            let j = j_idx + 1;
            let f_prev_q = &f_next[j_idx];
            let f_cap_q = &fcap_q[j_idx];
            if f_prev_q >= f_cap_q {
                continue;
            }
            let k_max = if s_max < j { n - j - 1 } else { n - j };
            let eta_sq_f = eta_for_mode(mode, j).to_f64();
            let mut float_ok = |fv: f64| -> bool {
                for kk in 2..=k_max {
                    if !fast_s2_check_jk_float(
                        n, j, kk, w_lo_f, w_hi_f, fv, eta_sq_f, b0_f, b_lo_f, log_nq_f,
                        log_d_base, pdd_losses, dmax_tab, r, ll_cur_f, 0.04, allow_pdd_ladder, cache,
                    ) {
                        return false;
                    }
                }
                true
            };
            let target_f = if float_ok(f_cap_q.to_f64()) {
                f_cap_q.to_f64()
            } else {
                let (mut lo_f, mut hi_f) = (f_prev_q.to_f64(), f_cap_q.to_f64());
                let mut tf = lo_f;
                for _ in 0..10 {
                    let mid_f = if lo_f > 0.0 { (lo_f * hi_f).sqrt() } else { 0.5 * (lo_f + hi_f) };
                    if float_ok(mid_f) {
                        tf = mid_f;
                        lo_f = mid_f;
                    } else {
                        hi_f = mid_f;
                    }
                }
                tf
            };
            if target_f <= f_prev_q.to_f64() * 1.003 && target_f < f_cap_q.to_f64() * 0.999 {
                continue;
            }
            let n_lag_est = (2..=k_max)
                .filter(|&kk| {
                    !fast_s2_check_jk_nolag_float(
                        n, j, kk, w_lo_f, w_hi_f, target_f, eta_sq_f, b0_f, log_nq_f, log_d_base, pdd_losses, dmax_tab,
                    )
                })
                .count();
            let gain_est = (target_f.max(1e-18) / f_prev_q.to_f64().max(1e-18)).ln();
            cand_js.push((n_lag_est, -gain_est, j_idx, target_f));
        }

        cand_js.sort_by(|a, b| {
            a.0.cmp(&b.0)
                .then_with(|| a.1.partial_cmp(&b.1).unwrap_or(std::cmp::Ordering::Equal))
        });
        let mut big_js = Vec::new();
        let mut small_js = Vec::new();
        for item in cand_js {
            if item.0 == 0
                || item.3 >= fcap_q[item.2].to_f64() * 0.999
                || item.3 >= f_next[item.2].to_f64() * 1.35
            {
                big_js.push(item);
            } else {
                small_js.push(item);
            }
        }
        let n_big = big_js.len();
        let has_small = !small_js.is_empty();
        let ordered_js: Vec<_> = big_js.into_iter().chain(small_js.into_iter()).collect();

        for (idx_o, (nl, _ng, j_idx, target_f)) in ordered_js.into_iter().enumerate() {
            if idx_o == n_big && n_big > 0 && has_small {
                let b_after_big = est_b_from_fs(&f_next);
                if b_after_big <= b_end_f - 0.03 || (prev_b_f - b_after_big >= 10.0) {
                    break;
                }
            }
            if moved && nl >= 4 && b_prior_q > &curr_stage.b_stage {
                let drop_so_far = prev_b_f - est_b_from_fs(&f_next);
                if drop_so_far >= 12.0 {
                    break;
                }
            }
            let j = j_idx + 1;
            let f_cap_q = &fcap_q[j_idx];
            let k_max = if s_max < j { n - j - 1 } else { n - j };

            let try_exact_fj = |fj_try: &BigRat, cache: &mut Stage2Cache| -> Option<Vec<(usize, QuarticStage2WitnessIgnition)>> {
                let mut s2_list = Vec::new();
                for kk in 2..=k_max {
                    if check_t3w_fj_closed(n as i32, kk as i32, fj_try) {
                        continue;
                    }
                    let w = synthesize_stage2_witness_ign(
                        mode, n, kk, r, m, j, d_cell, &p_prev_nat, w_lo, w_hi, fj_try, &b0_q,
                        b_lower_q, n_q, facs, allow_pdd_ladder, dmax_tab, cache,
                    )?;
                    s2_list.push((kk, w));
                }
                Some(s2_list)
            };

            let mut chosen_fj = None;
            let mut chosen_s2 = None;
            if target_f >= f_cap_q.to_f64() * 0.999 {
                if let Some(s2) = try_exact_fj(f_cap_q, cache) {
                    chosen_fj = Some(f_cap_q.clone());
                    chosen_s2 = Some(s2);
                }
            }
            if chosen_fj.is_none() {
                for &scale in &[1.0_f64, 0.985, 0.96, 0.92, 0.85] {
                    let cand_f = target_f * scale;
                    if cand_f <= f_next[j_idx].to_f64() * 1.002 {
                        break;
                    }
                    let cand_q = snap_clean_fj(cand_f, &f_next[j_idx], f_cap_q);
                    if cand_q <= f_next[j_idx] {
                        continue;
                    }
                    if let Some(s2) = try_exact_fj(&cand_q, cache) {
                        chosen_fj = Some(cand_q);
                        chosen_s2 = Some(s2);
                        break;
                    }
                }
            }
            if let (Some(cf), Some(cs2)) = (chosen_fj, chosen_s2) {
                f_next[j_idx] = cf;
                adv_by_j.insert(
                    j_idx,
                    IgnLevelAdvance {
                        j_idx,
                        rpp_idx: rpp_idx_by_j[j],
                        s2_certs: cs2,
                    },
                );
                moved = true;
                if est_b_from_fs(&f_next) <= b_end_f - 0.03 {
                    break;
                }
            }
        }

        if !moved {
            return None;
        }
        let advances: Vec<IgnLevelAdvance> = adv_by_j.into_values().collect();
        let next_stage = build_stage_row(mode, n, r, d_cell, x_q, &f_next, Some(b_end_q))?;
        steps.push(IgnStageStep {
            next: next_stage.clone(),
            advances,
        });
        let prev_b = curr_stage.b_stage.clone();
        curr_stage = next_stage;
        if &curr_stage.b_stage <= b_end_q {
            return Some(steps);
        }
        if prev_b.sub(&curr_stage.b_stage).to_f64() < 0.01 {
            return None;
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn synthesize_cell_chain_ign(
    n: usize,
    r: usize,
    s_max: usize,
    d_cell: u128,
    hw_idx: usize,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    r_rad_by_j: &[BigRat],
    rpp_idx_by_j: &[usize],
    b_scen: &BigRat,
    b_target: &BigRat,
    n_q: &BigUint,
    d_base: u64,
    facs: &[(u64, u32)],
    pdd_losses: &[f64],
    max_rounds_allowed: usize,
    b_prior_opt: Option<&BigRat>,
    dmax_tab: &[u64],
    cache: &mut Stage2Cache,
) -> Option<IgnCellChain> {
    let m = n - 1 - r;
    let x_q = BigRat::from_int((4 * n * n) as i128)
        .mul(&BigRat::from_int(d_cell as i128))
        .div(h_val);
    let four = BigRat::from_int(4);
    let fcap_q: Vec<BigRat> = (1..=m).map(|j| four.mul(&r_rad_by_j[j].sq())).collect();
    let f0_q: Vec<BigRat> = (1..=m)
        .map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j)))
        .collect();
    let fcap_f: Vec<f64> = fcap_q.iter().map(|v| v.to_f64()).collect();
    let f0_f: Vec<f64> = f0_q.iter().map(|v| v.to_f64()).collect();
    let log_nq_f = n_q.log_f64();
    let log_d_base = (d_base as f64).ln();

    struct SimInfo {
        est_rds: usize,
        tie: usize,
        mode: PoolMode,
        init: QuarticStageRow,
        trivial: bool,
        bp0: BigRat,
        use_pl: bool,
    }

    let mut cand_modes: Vec<SimInfo> = Vec::new();
    for (tie, mode) in [(0usize, PoolMode::Vor2D), (1usize, PoolMode::Hkz3)] {
        let top_stage = match build_stage_row(mode, n, r, d_cell, &x_q, &fcap_q, Some(b_scen)) {
            Some(s) if &s.b_stage <= b_scen => s,
            _ => continue,
        };
        let _ = top_stage;
        let init_stage = match build_stage_row(mode, n, r, d_cell, &x_q, &f0_q, Some(b_scen)) {
            Some(s) => s,
            None => continue,
        };
        if &init_stage.b_stage <= b_scen {
            cand_modes.push(SimInfo {
                est_rds: 0,
                tie,
                mode,
                bp0: init_stage.b_stage.clone(),
                init: init_stage,
                trivial: true,
                use_pl: false,
            });
            continue;
        }
        let bp_start_q = match b_prior_opt {
            Some(bp) if bp < &init_stage.b_stage => bp.clone(),
            _ => init_stage.b_stage.clone(),
        };
        let mut bp_sim = bp_start_q.to_f64();
        let b_tgt_f = b_target.to_f64();
        if float_ign_round_closes(
            mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f, bp_sim, b_tgt_f,
            log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.04, false, cache,
        ).0 {
            cand_modes.push(SimInfo { est_rds: 0, tie, mode, init: init_stage, trivial: false, bp0: bp_start_q, use_pl: false });
            continue;
        }
        if float_ign_round_closes(
            mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f, bp_sim, b_tgt_f,
            log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.04, true, cache,
        ).0 {
            cand_modes.push(SimInfo { est_rds: 0, tie, mode, init: init_stage, trivial: false, bp0: bp_start_q, use_pl: true });
            continue;
        }
        for n_rds in 1..=max_rounds_allowed {
            let (mut lo_s, mut hi_s) = (b_tgt_f, bp_sim - 1.0);
            if hi_s <= lo_s {
                break;
            }
            let (mut ok_hi, mut b_ach) = float_ign_round_closes(
                mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f, bp_sim, hi_s,
                log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.04, false, cache,
            );
            let mut use_pl_rd = false;
            if !ok_hi {
                (ok_hi, b_ach) = float_ign_round_closes(
                    mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f, bp_sim, hi_s,
                    log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.04, true, cache,
                );
                use_pl_rd = true;
            }
            if !ok_hi {
                break;
            }
            let mut best_s = hi_s.min((b_ach + 0.5).max(lo_s));
            hi_s = best_s;
            for _ in 0..5 {
                let mid_s = 0.5 * (lo_s + hi_s);
                if float_ign_round_closes(
                    mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f, bp_sim, mid_s,
                    log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.04, use_pl_rd, cache,
                ).0 {
                    best_s = mid_s;
                    hi_s = mid_s;
                } else {
                    lo_s = mid_s;
                }
            }
            if bp_sim - best_s < 0.3 {
                break;
            }
            bp_sim = best_s + 0.25;
            if float_ign_round_closes(
                mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f, bp_sim, b_tgt_f,
                log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.04, false, cache,
            ).0 {
                cand_modes.push(SimInfo { est_rds: n_rds, tie, mode, init: init_stage, trivial: false, bp0: bp_start_q, use_pl: false });
                break;
            }
            if float_ign_round_closes(
                mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f, bp_sim, b_tgt_f,
                log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.04, true, cache,
            ).0 {
                cand_modes.push(SimInfo { est_rds: n_rds, tie, mode, init: init_stage, trivial: false, bp0: bp_start_q, use_pl: true });
                break;
            }
        }
    }

    cand_modes.sort_by_key(|x| (x.est_rds, x.tie));
    for info in cand_modes {
        if info.trivial {
            return Some(IgnCellChain {
                mode: info.mode,
                r,
                a: n - s_max,
                d_cell,
                s_max,
                hw_idx,
                init_stage: info.init,
                rounds: Vec::new(),
                steps: Vec::new(),
            });
        }
        let mut bp_q = info.bp0;
        let mut rounds: Vec<IgnLadderRound> = Vec::new();
        if info.est_rds == 0 {
            let pls: &[bool] = if info.use_pl { &[true] } else { &[false, true] };
            for &pl_try in pls {
                if let Some(steps) = synthesize_round_steps_rational(
                    info.mode, n, r, d_cell, s_max, &x_q, w_lo, w_hi, &info.init, &fcap_q,
                    rpp_idx_by_j, &bp_q, b_scen, b_target, n_q, d_base, facs, pdd_losses, pl_try, dmax_tab, cache,
                ) {
                    return Some(IgnCellChain {
                        mode: info.mode,
                        r,
                        a: n - s_max,
                        d_cell,
                        s_max,
                        hw_idx,
                        init_stage: info.init,
                        rounds: Vec::new(),
                        steps,
                    });
                }
            }
        }
        for _rd in 0..max_rounds_allowed {
            if !rounds.is_empty() {
                for &use_pl_try in &[false, true] {
                    if float_ign_round_closes(
                        info.mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f,
                        bp_q.to_f64(), b_target.to_f64(), log_nq_f, log_d_base, pdd_losses, dmax_tab,
                        0.04, use_pl_try, cache,
                    ).0 {
                        if let Some(steps_fin) = synthesize_round_steps_rational(
                            info.mode, n, r, d_cell, s_max, &x_q, w_lo, w_hi, &info.init, &fcap_q,
                            rpp_idx_by_j, &bp_q, b_scen, b_target, n_q, d_base, facs, pdd_losses, use_pl_try, dmax_tab, cache,
                        ) {
                            return Some(IgnCellChain {
                                mode: info.mode,
                                r,
                                a: n - s_max,
                                d_cell,
                                s_max,
                                hw_idx,
                                init_stage: info.init,
                                rounds,
                                steps: steps_fin,
                            });
                        }
                    }
                }
            }
            let (mut lo_b, mut hi_b) = (b_target.to_f64(), bp_q.to_f64() - 1.0);
            if hi_b <= lo_b {
                break;
            }
            let (mut ok_hi, mut b_ach_hi) = float_ign_round_closes(
                info.mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f,
                bp_q.to_f64(), hi_b, log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.05, false, cache,
            );
            let mut use_pl_cur = false;
            if !ok_hi {
                (ok_hi, b_ach_hi) = float_ign_round_closes(
                    info.mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f,
                    bp_q.to_f64(), hi_b, log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.05, true, cache,
                );
                use_pl_cur = true;
            }
            if !ok_hi {
                break;
            }
            let mut best_b = hi_b.min((b_ach_hi + 0.5).max(lo_b));
            hi_b = best_b;
            for _ in 0..6 {
                let mid_b = 0.5 * (lo_b + hi_b);
                if float_ign_round_closes(
                    info.mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f,
                    bp_q.to_f64(), mid_b, log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.05, use_pl_cur, cache,
                ).0 {
                    best_b = mid_b;
                    hi_b = mid_b;
                } else {
                    lo_b = mid_b;
                }
            }
            let mut rd_steps = None;
            let mut chosen_b_mid = None;
            let pls: &[bool] = if use_pl_cur { &[true] } else { &[false, true] };
            'pl: for &pl_try in pls {
                for &pad in &[1.0_f64, 3.0, 8.0, 18.0] {
                    let mut b_mid_cand = BigRat::from_int((best_b + pad).ceil() as i128);
                    if b_mid_cand >= bp_q {
                        b_mid_cand = bp_q.sub(&BigRat::half());
                    }
                    if &b_mid_cand <= b_target {
                        continue;
                    }
                    if let Some(st) = synthesize_round_steps_rational(
                        info.mode, n, r, d_cell, s_max, &x_q, w_lo, w_hi, &info.init, &fcap_q,
                        rpp_idx_by_j, &bp_q, &b_mid_cand, &b_mid_cand, n_q, d_base, facs, pdd_losses,
                        pl_try, dmax_tab, cache,
                    ) {
                        rd_steps = Some(st);
                        chosen_b_mid = Some(b_mid_cand);
                        break 'pl;
                    }
                }
            }
            let (st, bm) = match (rd_steps, chosen_b_mid) {
                (Some(s), Some(b)) => (s, b),
                _ => break,
            };
            bp_q = bp_q.min(bm.clone());
            rounds.push(IgnLadderRound { b_mid: bm, steps: st });
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn synthesize_ign_adaptive_micro(
    mode: PoolMode,
    n: usize,
    r: usize,
    s_max: usize,
    d_cell: u128,
    h_val: &BigRat,
    x_q: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    init_st: &QuarticStageRow,
    fcap_q: &[BigRat],
    rpp_idx_by_j: &[usize],
    bp_start_q: &BigRat,
    b_scen: &BigRat,
    b_round: &BigRat,
    n_q: &BigUint,
    d_base: u64,
    facs: &[(u64, u32)],
    pdd_losses: &[f64],
    dmax_tab: &[u64],
    max_rounds: usize,
    cache: &mut Stage2Cache,
) -> Option<(Vec<IgnLadderRound>, Vec<IgnStageStep>)> {
    let f0_f: Vec<f64> = init_st.row.fs.iter().map(|v| v.to_f64()).collect();
    let fcap_f: Vec<f64> = fcap_q.iter().map(|v| v.to_f64()).collect();
    let log_nq_f = n_q.log_f64();
    let log_d_base = (d_base as f64).ln();
    let mut bp_cur = bp_start_q.clone();
    let mut rds_out = Vec::new();

    let try_exact_step = |bp_in: &BigRat, b_end_in: &BigRat, b_lo_in: &BigRat, cache: &mut Stage2Cache| -> Option<Vec<IgnStageStep>> {
        let (_, ba0) = float_ign_round_closes(
            mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f,
            bp_in.to_f64(), b_lo_in.to_f64(), log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.02, false, cache,
        );
        let pls: &[bool] = if ba0 <= b_end_in.to_f64() + 0.05 { &[false, true] } else { &[true] };
        for &pl_try in pls {
            if let Some(st) = synthesize_round_steps_rational(
                mode, n, r, d_cell, s_max, x_q, w_lo, w_hi, init_st, fcap_q, rpp_idx_by_j,
                bp_in, b_end_in, b_lo_in, n_q, d_base, facs, pdd_losses, pl_try, dmax_tab, cache,
            ) {
                return Some(st);
            }
        }
        None
    };

    for _rd in 0..=max_rounds {
        if float_ign_round_closes(
            mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f,
            bp_cur.to_f64(), b_round.to_f64(), log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.01, true, cache,
        ).0 {
            if let Some(st_fin) = try_exact_step(&bp_cur, b_scen, b_round, cache) {
                return Some((rds_out, st_fin));
            }
        }
        if rds_out.len() >= max_rounds {
            return None;
        }
        let mut lo_s = b_round.to_f64();
        let hi_s = bp_cur.to_f64() - 0.25;
        if hi_s <= lo_s {
            return None;
        }
        if !float_ign_round_closes(
            mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f,
            bp_cur.to_f64(), hi_s, log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.04, true, cache,
        ).0 {
            return None;
        }
        let mut best_s = hi_s;
        let mut hi_search = hi_s;
        for _ in 0..7 {
            let mid_s = 0.5 * (lo_s + hi_search);
            if float_ign_round_closes(
                mode, n, r, s_max, d_cell, h_val, w_lo, w_hi, &f0_f, &fcap_f,
                bp_cur.to_f64(), mid_s, log_nq_f, log_d_base, pdd_losses, dmax_tab, 0.04, true, cache,
            ).0 {
                best_s = mid_s;
                hi_search = mid_s;
            } else {
                lo_s = mid_s;
            }
        }
        let raw_cands = [
            BigRat::from_i128(((best_s + 0.25) * 4.0).ceil() as i128, 4),
            BigRat::from_i128(((best_s + 0.75) * 4.0).ceil() as i128, 4),
            BigRat::from_i128(((best_s + 1.50) * 4.0).ceil() as i128, 4),
            BigRat::from_i128((0.5 * (bp_cur.to_f64() + best_s) * 4.0).ceil() as i128, 4),
            bp_cur.sub(&BigRat::half()),
            bp_cur.sub(&BigRat::from_i128(1, 4)),
        ];
        let mut cand_mids = Vec::new();
        for bm in raw_cands {
            if &bm > b_round && bm < bp_cur && !cand_mids.contains(&bm) {
                cand_mids.push(bm);
            }
        }
        let mut stepped = false;
        for bm in cand_mids {
            let b_end = bm.sub(&BigRat::from_i128(1, 100));
            if let Some(st_m) = try_exact_step(&bp_cur, &b_end, &bm, cache) {
                rds_out.push(IgnLadderRound { b_mid: bm.clone(), steps: st_m });
                bp_cur = bm;
                stepped = true;
                break;
            }
        }
        if !stepped {
            return None;
        }
    }
    None
}

// ============================================================================
// 2. Per-Interval Boost & N2 Solvers
// ============================================================================

#[allow(clippy::too_many_arguments)]
const WIDE_MERGE_CAP_RATIO: f64 = 10_000.0;
const WIDE_MERGE_SM_SPREAD: usize = 20;
const NARROW_MERGE_CAP_RATIO: f64 = 1.35;
const NARROW_MERGE_SM_SPREAD: usize = 2;

/// Partition a sorted list of same-rank `(s_max, d_cell)` points into merged
/// groups `(max_sm, max_dc, members)` where every group satisfies
/// `est_b_s1(max_sm, max_dc) <= b_limit`, `max_dc <= cap_ratio * min_dc`,
/// and `max_sm - min_sm <= max_sm_spread`.
fn group_same_rank_cells<F>(
    pts: &[(usize, u128)],
    cap_ratio: f64,
    max_sm_spread: usize,
    b_limit: f64,
    est_b_s1: F,
) -> Vec<(usize, u128, Vec<(usize, u128)>)>
where
    F: Fn(usize, u128) -> f64,
{
    if pts.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let (mut cur_sm, mut cur_dc) = pts[0];
    let (mut min_sm, mut min_dc) = (cur_sm, cur_dc);
    let mut cur_grp = vec![(cur_sm, cur_dc)];
    for &(sm, dc) in &pts[1..] {
        let m_sm = cur_sm.max(sm);
        let m_dc = cur_dc.max(dc);
        let new_min_sm = min_sm.min(sm);
        let new_min_dc = min_dc.min(dc);
        if est_b_s1(m_sm, m_dc) <= b_limit
            && (m_dc as f64) <= cap_ratio * (new_min_dc as f64)
            && (m_sm - new_min_sm) <= max_sm_spread
        {
            cur_sm = m_sm;
            cur_dc = m_dc;
            min_sm = new_min_sm;
            min_dc = new_min_dc;
            cur_grp.push((sm, dc));
        } else {
            out.push((cur_sm, cur_dc, cur_grp));
            cur_sm = sm;
            cur_dc = dc;
            min_sm = sm;
            min_dc = dc;
            cur_grp = vec![(sm, dc)];
        }
    }
    out.push((cur_sm, cur_dc, cur_grp));
    out
}

/// Solve a wide-merged group of same-rank cells with 3-tier automatic fallback:
/// 1. Try the wide group jointly (with `max_rds_grp` rounds when `grp.len() > 1`, else 14).
/// 2. If that fails and `grp.len() > 1`, re-partition `grp` using the original
///    `1.35` cap-ratio / spread-2 grouping and try each narrow sub-group jointly
///    (skipping re-solving if the narrow partition is identical to `grp`).
/// 3. If a narrow sub-group fails (or `narrow_groups.len() == 1`), expand to
///    individual singletons (up to 14 rounds each).
#[allow(clippy::too_many_arguments)]
fn solve_merged_group_with_fallback<C, FEst, FSolve, FRounds>(
    sm_m: usize,
    dc_m: u128,
    grp: &[(usize, u128)],
    b_limit: f64,
    max_rds_grp: usize,
    est_b_s1: FEst,
    mut solve_cell: FSolve,
    rounds_len: FRounds,
    cells_out: &mut Vec<C>,
) -> bool
where
    FEst: Fn(usize, u128) -> f64,
    FSolve: FnMut(usize, u128, usize) -> Option<C>,
    FRounds: Fn(&C) -> usize,
{
    let m_rds = if grp.len() > 1 { max_rds_grp } else { 14 };
    if let Some(c) = solve_cell(sm_m, dc_m, m_rds) {
        if grp.len() == 1 || rounds_len(&c) <= max_rds_grp {
            cells_out.push(c);
            return true;
        }
    }
    if grp.len() == 1 {
        return false;
    }

    let narrow_groups = group_same_rank_cells(
        grp,
        NARROW_MERGE_CAP_RATIO,
        NARROW_MERGE_SM_SPREAD,
        b_limit,
        &est_b_s1,
    );

    if narrow_groups.len() == 1 {
        for &(sm_i, dc_i) in grp {
            match solve_cell(sm_i, dc_i, 14) {
                Some(ci) => cells_out.push(ci),
                None => return false,
            }
        }
        return true;
    }

    for (sub_sm, sub_dc, sub_grp) in narrow_groups {
        if sub_grp.len() > 1 {
            if let Some(c) = solve_cell(sub_sm, sub_dc, max_rds_grp) {
                if rounds_len(&c) <= max_rds_grp {
                    cells_out.push(c);
                    continue;
                }
            }
            for (sm_i, dc_i) in sub_grp {
                match solve_cell(sm_i, dc_i, 14) {
                    Some(ci) => cells_out.push(ci),
                    None => return false,
                }
            }
        } else {
            match solve_cell(sub_sm, sub_dc, 14) {
                Some(ci) => cells_out.push(ci),
                None => return false,
            }
        }
    }
    true
}

fn solve_interval_boost(
    ctx: &RoundContext<'_>,
    w_lo: &BigRat,
    w_hi: &BigRat,
    rpp_sc: &mut RppSubCache,
    s2_cache: &mut Stage2Cache,
    extended_budget: bool,
) -> Option<WIntervalChainBoost> {
    let n = ctx.n;
    let r_hi = ctx.r_hi;
    let mut rank_set: BTreeSet<usize> = ctx.active_cells.iter().map(|&(r, _, _)| r).collect();
    rank_set.insert(r_hi);
    let ranks: Vec<usize> = rank_set.into_iter().collect();
    let hw_table = compute_best_hw_all_ranks_cached(n, &ranks, w_lo, w_hi, ctx.calc_table, None, rpp_sc);
    let hw_idx_by_r: HashMap<usize, usize> = hw_table.iter().enumerate().map(|(i, e)| (e.r, i)).collect();

    let dedup = pareto_dedup_cells(n, ctx.active_cells);
    let ov_d = (max_odd_le(n) as u128).pow(r_hi as u32);
    let ov_spec = (r_hi, n, ov_d, n - 1 - r_hi);

    let mut rpp_table: Vec<QuarticRppEntryIgnition> = Vec::new();
    let mut ign_rpp_cache: HashMap<(usize, usize), (BigRat, usize)> = HashMap::new();
    let half = BigRat::half();
    let five = BigRat::from_int(5);
    let zero = BigRat::zero();

    let mut get_ign_rpp = |j: usize, s_max: usize, rpp_table: &mut Vec<QuarticRppEntryIgnition>, rpp_sc: &mut RppSubCache| -> (BigRat, usize) {
        let s_cap = (j - 1).min(s_max);
        let key = (j, s_cap);
        if let Some(v) = ign_rpp_cache.get(&key) {
            return v.clone();
        }
        let r_den = if w_lo >= &half && w_hi <= &five && j <= 3 { 100_000 } else { 10_000 };
        let sc_key = (j, s_cap, w_lo.clone(), w_hi.clone(), 0usize, zero.clone(), r_den);
        let (r_rad, rows) = if let Some(v) = rpp_sc.ign_b.get(&sc_key) {
            v.clone()
        } else {
            let v = synthesize_rpp_level_tang_bounded(n, j, s_cap, 0, w_lo, w_hi, &zero, r_den);
            rpp_sc.ign_b.insert(sc_key, v.clone());
            v
        };
        let ent_smax = if s_cap == j - 1 { n } else { s_cap };
        let idx = rpp_table.len();
        rpp_table.push(QuarticRppEntryIgnition {
            j,
            s_max: ent_smax,
            r_rad: r_rad.clone(),
            rows,
        });
        ign_rpp_cache.insert(key, (r_rad.clone(), idx));
        (r_rad, idx)
    };

    let max_j = n - 1 - *ranks.iter().min().unwrap();
    let rps_f = compute_rpp_per_s_f(n, max_j, w_lo.to_f64(), w_hi.to_f64(), 0, 0.0);

    let est_b_s1_ign = |r: usize, s_max: usize, d_cell: u128| -> f64 {
        let m_rk = n - 1 - r;
        let fcap_f: Vec<f64> = (1..=m_rk)
            .map(|j| {
                let lim = (j - 1).min(s_max);
                let mr = rps_f[j][..=lim].iter().cloned().fold(f64::INFINITY, f64::min);
                4.0 * mr * mr
            })
            .collect();
        let lp = eval_pooling_log_plast(&fcap_f, true);
        let h_val = &hw_table[hw_idx_by_r[&r]].h_val;
        0.5 * (n as f64) * ((d_cell as f64).ln() - h_val.log_abs_f64() - lp)
    };

    let mut solve_cell_boost = |r: usize, a: usize, d_cell: u128, s_max: usize, max_rounds: usize, rpp_table: &mut Vec<QuarticRppEntryIgnition>, rpp_sc: &mut RppSubCache, s2_cache: &mut Stage2Cache| -> Option<QuarticCellChainBoostCert> {
        let m = n - 1 - r;
        let hw_idx = hw_idx_by_r[&r];
        let h_val = hw_table[hw_idx].h_val.clone();
        let mut r_rad_by_j = vec![BigRat::zero(); m + 1];
        let mut rpp_idx_by_j = vec![0usize; m + 1];
        for j in 1..=m {
            let (rr, ridx) = get_ign_rpp(j, s_max, rpp_table, rpp_sc);
            r_rad_by_j[j] = rr;
            rpp_idx_by_j[j] = ridx;
        }
        // 1. Fast .ign primary path
        if let Some(c_ign) = synthesize_cell_chain_ign(
            n, r, s_max, d_cell, hw_idx, &h_val, w_lo, w_hi, &r_rad_by_j, &rpp_idx_by_j,
            ctx.b_scen, ctx.b_round, ctx.n_q, ctx.d_base, ctx.facs, ctx.pdd_losses,
            max_rounds.min(3), ctx.b_prior, ctx.subset_dmax, s2_cache,
        ) {
            return Some(wrap_ign_cell_to_boost(c_ign));
        }

        // 2. Boosted ignition fallback (`QuarticStage0Boost`)
        let x_val_b = BigRat::from_int((4 * n * n) as i128)
            .mul(&BigRat::from_int(d_cell as i128))
            .div(&h_val)
            .ceil_sig(7);
        let four = BigRat::from_int(4);
        let fs0_b: Vec<BigRat> = (1..=m).map(|j| stage0_fj_q(n, j)).collect();
        let fcap_b: Vec<BigRat> = (1..=m).map(|j| four.mul(&r_rad_by_j[j].sq())).collect();
        let fcap_b_f: Vec<f64> = fcap_b.iter().map(|x| x.to_f64()).collect();
        let fs0_b_f: Vec<f64> = fs0_b.iter().map(|x| x.to_f64()).collect();
        let w_lo_f = w_lo.to_f64();
        let w_hi_f = w_hi.to_f64();
        let log_nq_f = ctx.n_q.log_f64();
        let log_d_base = (ctx.d_base as f64).ln();
        let log_scale_m = (m as f64) * (HKZ3_SCALE as f64).ln();
        let log_d_cell = (d_cell as f64).ln();
        let log_h_b = h_val.log_abs_f64();
        let qpc_by_j: Vec<f64> = (1..=m).map(|jj| q_prod_cap_w_quartic_f(256, w_hi_f, jj)).collect();

        let screen_fj_boost_f = |jj: usize, k_max_b: usize, allow_ed_b: bool, eta_sq_f: f64, qpc_j: f64, fv: f64, b0_f: f64, blow_f: f64, ll_cur_f: f64, gp_f_map: &mut HashMap<usize, u128>, mpad: f64, s2_cache: &mut Stage2Cache| -> bool {
            let th2_f = qpc_j * (fv / (jj as f64)).powi(jj as i32) / eta_sq_f;
            let fv_pad = fv * 1.0005;
            for k_sz in 2..=k_max_b {
                let gap_k = 1.0 / ((k_sz + 1) as f64) - 1.0 / ((n + 1) as f64);
                if 0.5 * fv <= gap_k * gap_k + 1e-15 {
                    continue;
                }
                if fast_s2_check_jk_float(
                    n, jj, k_sz, w_lo_f, w_hi_f, fv, eta_sq_f, b0_f, blow_f, log_nq_f,
                    log_d_base, ctx.pdd_losses, ctx.subset_dmax, r, ll_cur_f, mpad, true, s2_cache,
                ) {
                    continue;
                }
                if t3w_boost_f(n as i32, k_sz as i32, allow_ed_b, w_hi_f, w_hi_f, fv_pad, &[0.01, 0.05, 0.2, 0.4]) {
                    continue;
                }
                let e_idx = n - k_sz;
                let mut d_eff: u128 = if e_idx < ctx.subset_dmax.len() { ctx.subset_dmax[e_idx] as u128 } else { 0 };
                let gp_k = *gp_f_map.entry(k_sz).or_insert_with(|| {
                    let log_neff_k = log_nq_f + log_d_base - ctx.pdd_losses[k_sz];
                    let lg = (b0_f + 0.03 - log_neff_k) / ((k_sz - 1) as f64);
                    if b0_f <= log_neff_k {
                        2u128
                    } else if lg < 80.0 {
                        (lg.exp() as u128) + 1
                    } else {
                        0u128
                    }
                });
                if gp_k >= 2 && (d_eff == 0 || gp_k - 1 < d_eff) {
                    d_eff = gp_k - 1;
                }
                if d_eff >= 1
                    && t3w_boost_f(
                        n as i32, k_sz as i32, allow_ed_b, w_hi_f,
                        (d_eff as f64) * (d_eff as f64) * th2_f * w_hi_f * 1.001,
                        fv_pad, &[0.05, 0.2],
                    )
                {
                    continue;
                }
                return false;
            }
            true
        };

        for mode_b in [PoolMode::Vor2D, PoolMode::Hkz3] {
            let use_vor_b = mode_b == PoolMode::Vor2D;
            let eta_by_j_f: Vec<f64> = (1..=m).map(|jj| eta_for_mode(mode_b, jj).to_f64()).collect();
            let lp0_f = eval_pooling_log_plast(&fs0_b_f, use_vor_b);
            let b0_init_f = 0.5 * (n as f64) * (log_d_cell - log_h_b - lp0_f);
            let mut b_cur_sim = ctx.b_prior.map_or(b0_init_f, |bp| bp.to_f64().min(b0_init_f));
            let b_scen_f = ctx.b_scen.to_f64();
            let b_round_f = ctx.b_round.to_f64();
            let mut sim_mids: Vec<f64> = Vec::new();
            if b0_init_f > b_scen_f {
                let lp_top_f = eval_pooling_log_plast(&fcap_b_f, use_vor_b);
                if 0.5 * (n as f64) * (log_d_cell - log_h_b - lp_top_f) > b_scen_f + 0.15 {
                    continue;
                }
                let boost_max_iters = if extended_budget { 65 } else { 18 };
                let boost_sim_mpad = if extended_budget { 0.005 } else { 0.05 };
                let boost_sim_bisect = if extended_budget { 11 } else { 7 };

                let sim_one_pass = |b_cur_p: f64, b_low_p: f64, s2_cache: &mut Stage2Cache| -> f64 {
                    let mut fs_sim = fs0_b_f.clone();
                    for _ in 0..boost_max_iters {
                        let lp_s = eval_pooling_log_plast(&fs_sim, use_vor_b);
                        let b_st_s = 0.5 * (n as f64) * (log_d_cell - log_h_b - lp_s);
                        let b0_s = b_cur_p.min(b_st_s);
                        let ll_s = log_d_cell - lp_s;
                        let mut gp_map_s = HashMap::new();
                        let mut mv = false;
                        for ji in 0..m {
                            let jj = ji + 1;
                            let fp = fs_sim[ji];
                            let ff = fcap_b_f[ji];
                            if ff <= fp + 1e-12 {
                                continue;
                            }
                            let km = if s_max < jj { n - jj - 1 } else { n - jj };
                            let aed = s_max < jj;
                            if screen_fj_boost_f(jj, km, aed, eta_by_j_f[ji], qpc_by_j[ji], ff, b0_s, b_low_p, ll_s, &mut gp_map_s, boost_sim_mpad, s2_cache) {
                                fs_sim[ji] = ff;
                                mv = true;
                            } else {
                                let (mut lo_s, mut hi_s, mut bst) = (fp, ff, fp);
                                for _ in 0..boost_sim_bisect {
                                    let mid_s = if lo_s > 0.0 { (lo_s * hi_s).sqrt() } else { 0.5 * (lo_s + hi_s) };
                                    if screen_fj_boost_f(jj, km, aed, eta_by_j_f[ji], qpc_by_j[ji], mid_s, b0_s, b_low_p, ll_s, &mut gp_map_s, boost_sim_mpad, s2_cache) {
                                        bst = mid_s;
                                        lo_s = mid_s;
                                    } else {
                                        hi_s = mid_s;
                                    }
                                }
                                if bst > fp * 1.0001 {
                                    fs_sim[ji] = bst;
                                    mv = true;
                                }
                            }
                        }
                        if !mv {
                            break;
                        }
                    }
                    0.5 * (n as f64) * (log_d_cell - log_h_b - eval_pooling_log_plast(&fs_sim, use_vor_b))
                };

                let mut sim_ok = false;
                for sr in 0..=max_rounds {
                    let b_end_sim = sim_one_pass(b_cur_sim, b_round_f, s2_cache);
                    if b_end_sim <= b_scen_f + 0.15 {
                        sim_ok = true;
                        break;
                    }
                    if sr >= max_rounds {
                        break;
                    }
                    let mut cand_mids: Vec<f64> = Vec::new();
                    if b_end_sim < b_cur_sim - 0.5 && b_end_sim + 0.25 > b_round_f {
                        cand_mids.push(b_end_sim + 0.25);
                    }
                    for &stp in &[10.0_f64, 6.0, 3.0, 1.5, 0.8] {
                        let bm_s = b_cur_sim - stp;
                        if bm_s > b_round_f + 0.25 {
                            cand_mids.push(bm_s);
                        }
                    }
                    cand_mids.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
                    let mut adv = false;
                    for bm_s in cand_mids {
                        if sim_one_pass(b_cur_sim, bm_s, s2_cache) <= bm_s + 0.10 {
                            sim_mids.push(bm_s);
                            b_cur_sim = bm_s;
                            adv = true;
                            break;
                        }
                    }
                    if !adv {
                        break;
                    }
                }
                if !sim_ok {
                    continue;
                }
            }

            let st0_b = match build_stage_row(mode_b, n, r, d_cell, &x_val_b, &fs0_b, None) {
                Some(s) => s,
                None => continue,
            };
            if &st0_b.b_stage <= ctx.b_scen {
                return Some(QuarticCellChainBoostCert {
                    mode: mode_b,
                    r,
                    a,
                    d_cell,
                    s_max,
                    hw_idx,
                    init_stage: st0_b,
                    rounds: Vec::new(),
                    steps: Vec::new(),
                });
            }
            match build_stage_row(mode_b, n, r, d_cell, &x_val_b, &fcap_b, Some(ctx.b_scen)) {
                Some(t) if &t.b_stage <= ctx.b_scen => {}
                _ => continue,
            }

            let run_one_boost_round = |b_cur_in: &BigRat, b_goal_in: &BigRat, b_low_in: &BigRat, s2_cache: &mut Stage2Cache| -> (Vec<QuarticStageStepBoost>, QuarticStageRow, bool) {
                let mut curr_b = st0_b.clone();
                let mut steps_b = Vec::new();
                let blow_f = b_low_in.to_f64();
                let mut stall_steps = 0usize;
                let mut cur_mpad = if extended_budget { 0.005 } else { 0.04 };
                let boost_max_iters_ex = if extended_budget { 65 } else { 18 };
                let boost_exact_bisect = if extended_budget { 11 } else { 8 };
                let boost_stall_limit = if extended_budget { 10 } else { 3 };

                for _ in 0..boost_max_iters_ex {
                    let p_prev_b = curr_b.row.ps_nat[m - 1].clone();
                    let b0_b = b_cur_in.clone().min(curr_b.b_stage.clone());
                    let b0_f = b0_b.to_f64();
                    let ll_cur_f = if !p_prev_b.is_zero() {
                        log_d_cell - p_prev_b.log_f64() + log_scale_m
                    } else {
                        1e9
                    };
                    let mut gp_f_map = HashMap::new();
                    let mut next_fs_b = curr_b.row.fs.clone();
                    let mut advs_b = Vec::new();
                    let mut prog_b = false;
                    for j_idx in 0..m {
                        let jj = j_idx + 1;
                        let f_prev_b = &curr_b.row.fs[j_idx];
                        let f_full_b = BigRat::from_i128((fcap_b_f[j_idx] * 1_000_000.0).floor() as i128, 1_000_000);
                        if &f_full_b <= f_prev_b {
                            continue;
                        }
                        let k_max_b = if s_max < jj { n - jj - 1 } else { n - jj };
                        let allow_ed_b = s_max < jj;
                        let eta_sq_f = eta_by_j_f[j_idx];
                        let qpc_j = qpc_by_j[j_idx];

                        let try_fj_boost = |f_cand: &BigRat, s2_cache: &mut Stage2Cache| -> Option<Vec<(usize, QuarticStage2WitnessBoost)>> {
                            let mut s2_list = Vec::new();
                            for k_sz in (2..=k_max_b).rev() {
                                if check_t3w_fj_closed(n as i32, k_sz as i32, f_cand) {
                                    continue;
                                }
                                let w_b = synthesize_stage2_witness_boost(
                                    mode_b, n, k_sz, r, m, jj, d_cell, s_max, &p_prev_b,
                                    w_lo, w_hi, f_cand, &b0_b, b_low_in, ctx.n_q, ctx.facs,
                                    ctx.subset_dmax, s2_cache,
                                )?;
                                s2_list.push((k_sz, w_b));
                            }
                            s2_list.sort_by_key(|x| x.0);
                            Some(s2_list)
                        };

                        let mut best_q: Option<BigRat> = None;
                        if screen_fj_boost_f(jj, k_max_b, allow_ed_b, eta_sq_f, qpc_j, f_full_b.to_f64(), b0_f, blow_f, ll_cur_f, &mut gp_f_map, cur_mpad, s2_cache) {
                            best_q = Some(f_full_b.clone());
                        } else {
                            let (mut lo_f, mut hi_f) = (f_prev_b.to_f64(), f_full_b.to_f64());
                            for _ in 0..boost_exact_bisect {
                                let mid_f = if lo_f > 0.0 { (lo_f * hi_f).sqrt() } else { 0.5 * (lo_f + hi_f) };
                                let mid_q = BigRat::from_i128((mid_f * 1_000_000.0).floor() as i128, 1_000_000);
                                if &mid_q <= f_prev_b {
                                    lo_f = mid_f;
                                    continue;
                                }
                                if mid_q >= f_full_b {
                                    hi_f = mid_f;
                                    continue;
                                }
                                if screen_fj_boost_f(jj, k_max_b, allow_ed_b, eta_sq_f, qpc_j, mid_q.to_f64(), b0_f, blow_f, ll_cur_f, &mut gp_f_map, cur_mpad, s2_cache) {
                                    best_q = Some(mid_q);
                                    lo_f = mid_f;
                                } else {
                                    hi_f = mid_f;
                                }
                            }
                        }

                        let mut chosen_f_b = None;
                        let mut chosen_s2_b = None;
                        if let Some(bq) = best_q {
                            if let Some(s2_try) = try_fj_boost(&bq, s2_cache) {
                                chosen_f_b = Some(bq);
                                chosen_s2_b = Some(s2_try);
                            } else {
                                let lo_f = f_prev_b.to_f64();
                                let hi_f = bq.to_f64();
                                for &alpha in &[0.95_f64, 0.88, 0.75, 0.55] {
                                    let cand_f = if lo_f > 0.0 {
                                        lo_f.powf(1.0 - alpha) * hi_f.powf(alpha)
                                    } else {
                                        lo_f + alpha * (hi_f - lo_f)
                                    };
                                    let cand_q = BigRat::from_i128((cand_f * 1_000_000.0).floor() as i128, 1_000_000);
                                    if &cand_q <= f_prev_b || cand_q >= bq {
                                        continue;
                                    }
                                    if let Some(s2_mid) = try_fj_boost(&cand_q, s2_cache) {
                                        chosen_f_b = Some(cand_q);
                                        chosen_s2_b = Some(s2_mid);
                                        break;
                                    }
                                }
                            }
                        }
                        if let (Some(cf), Some(cs2)) = (chosen_f_b, chosen_s2_b) {
                            next_fs_b[j_idx] = cf;
                            advs_b.push(QuarticLevelAdvanceBoost {
                                j_idx,
                                rpp_idx: rpp_idx_by_j[jj],
                                s2_certs: cs2,
                            });
                            prog_b = true;
                        }
                    }
                    if !prog_b {
                        if cur_mpad > 0.005 {
                            cur_mpad = 0.005;
                            continue;
                        }
                        break;
                    }
                    let st_next_b = match build_stage_row(mode_b, n, r, d_cell, &x_val_b, &next_fs_b, Some(b_goal_in)) {
                        Some(s) => s,
                        None => break,
                    };
                    steps_b.push(QuarticStageStepBoost {
                        next: st_next_b.clone(),
                        advances: advs_b,
                    });
                    let prev_bb = curr_b.b_stage.clone();
                    curr_b = st_next_b;
                    if &curr_b.b_stage <= b_goal_in {
                        return (steps_b, curr_b, true);
                    }
                    if prev_bb.sub(&curr_b.b_stage).to_f64() < 0.005 {
                        stall_steps += 1;
                        if stall_steps >= boost_stall_limit {
                            break;
                        }
                    } else {
                        stall_steps = 0;
                    }
                }
                (steps_b, curr_b, false)
            };

            let mut b_cur_b = ctx.b_prior.map_or(st0_b.b_stage.clone(), |bp| bp.clone().min(st0_b.b_stage.clone()));
            let mut rds_b = Vec::new();
            for bm_f in sim_mids {
                let mut b_mid_b = BigRat::from_i128((bm_f * 4.0).ceil() as i128, 4);
                if b_mid_b >= b_cur_b || &b_mid_b <= ctx.b_round {
                    continue;
                }
                let (mut sts_mid, _, mut ok_mid) = run_one_boost_round(&b_cur_b, &b_mid_b, &b_mid_b, s2_cache);
                if !ok_mid && b_mid_b.add(&BigRat::one()) < b_cur_b {
                    b_mid_b = b_mid_b.add(&BigRat::one());
                    let r2 = run_one_boost_round(&b_cur_b, &b_mid_b, &b_mid_b, s2_cache);
                    sts_mid = r2.0;
                    ok_mid = r2.2;
                }
                if !ok_mid {
                    break;
                }
                b_cur_b = b_cur_b.min(b_mid_b.clone());
                rds_b.push(QuarticLadderRoundBoost { b_mid: b_mid_b, steps: sts_mid });
            }
            let rem = (max_rounds + 1).saturating_sub(rds_b.len());
            for _ in 0..rem {
                let (sts_b, end_b, ok_b) = run_one_boost_round(&b_cur_b, ctx.b_scen, ctx.b_round, s2_cache);
                if ok_b {
                    return Some(QuarticCellChainBoostCert {
                        mode: mode_b,
                        r,
                        a,
                        d_cell,
                        s_max,
                        hw_idx,
                        init_stage: st0_b,
                        rounds: rds_b,
                        steps: sts_b,
                    });
                }
                if rds_b.len() >= max_rounds {
                    break;
                }
                let mut cand_q = Vec::new();
                if end_b.b_stage < b_cur_b.sub(&BigRat::half()) {
                    let bm0 = BigRat::from_i128((end_b.b_stage.to_f64() * 4.0 + 1.0).ceil() as i128, 4);
                    if &bm0 > ctx.b_round && bm0 < b_cur_b {
                        cand_q.push(bm0);
                    }
                }
                for stp_q in [
                    BigRat::from_int(8),
                    BigRat::from_int(4),
                    BigRat::from_int(2),
                    BigRat::one(),
                    BigRat::half(),
                ] {
                    let bm1 = b_cur_b.sub(&stp_q);
                    if &bm1 > ctx.b_round && bm1 < b_cur_b && !cand_q.contains(&bm1) {
                        cand_q.push(bm1);
                    }
                }
                cand_q.sort();
                let mut adv_b = false;
                for b_mid_b in cand_q {
                    let (sts_mid, _, ok_mid) = run_one_boost_round(&b_cur_b, &b_mid_b, &b_mid_b, s2_cache);
                    if ok_mid {
                        b_cur_b = b_cur_b.min(b_mid_b.clone());
                        rds_b.push(QuarticLadderRoundBoost { b_mid: b_mid_b, steps: sts_mid });
                        adv_b = true;
                        break;
                    }
                }
                if !adv_b {
                    break;
                }
            }
        }
        None
    };

    // Greedy same-rank Pareto cell merging (wide first, fallback to 1.35/spread-2 then singletons)
    let mut by_r: BTreeMap<usize, Vec<(usize, u128)>> = BTreeMap::new();
    for (r, sm, dc) in dedup {
        by_r.entry(r).or_default().push((sm, dc));
    }
    let b_limit = ctx.b_scen.to_f64() - 0.35;
    let mut merged_groups: Vec<(usize, usize, u128, Vec<(usize, u128)>)> = Vec::new();
    for (r, mut pts) in by_r {
        pts.sort_by_key(|x| x.0);
        for (sm_m, dc_m, grp) in group_same_rank_cells(
            &pts,
            WIDE_MERGE_CAP_RATIO,
            WIDE_MERGE_SM_SPREAD,
            b_limit,
            |sm, dc| est_b_s1_ign(r, sm, dc),
        ) {
            merged_groups.push((r, sm_m, dc_m, grp));
        }
    }
    merged_groups.sort_by_key(|g| (if g.0 == 5 || g.0 == 6 { 0usize } else { 1 }, g.0, std::cmp::Reverse(g.2)));

    let dbg = std::env::var("N2_DEBUG").is_ok();
    let mut cells_out = Vec::new();
    for (r, sm_m, dc_m, grp) in merged_groups {
        let ok = solve_merged_group_with_fallback(
            sm_m,
            dc_m,
            &grp,
            b_limit,
            6,
            |sm, dc| est_b_s1_ign(r, sm, dc),
            |sm, dc, max_rds| solve_cell_boost(r, n - sm, dc, sm, max_rds, &mut rpp_table, rpp_sc, s2_cache),
            |c| c.rounds.len(),
            &mut cells_out,
        );
        if !ok {
            if dbg {
                eprintln!(
                    "  [dbg boost] FAIL group r={} a={} d={} s_max={} n_grp={} w=[{},{}]",
                    r, n - sm_m, dc_m, sm_m, grp.len(), w_lo, w_hi
                );
            }
            return None;
        }
    }
    let mut ov_cell = match solve_cell_boost(ov_spec.0, ov_spec.1, ov_spec.2, ov_spec.3, 14, &mut rpp_table, rpp_sc, s2_cache) {
        Some(c) => c,
        None => {
            if dbg { eprintln!("  [dbg boost] FAIL ov_cell r={} a={} d={} s_max={} w=[{},{}]", ov_spec.0, ov_spec.1, ov_spec.2, ov_spec.3, w_lo, w_hi); }
            return None;
        }
    };

    // Prune unused rpp_table entries & remap
    let mut used = BTreeSet::new();
    for c in cells_out.iter().chain(std::iter::once(&ov_cell)) {
        for rd in &c.rounds {
            for st in &rd.steps {
                for adv in &st.advances {
                    used.insert(adv.rpp_idx);
                }
            }
        }
        for st in &c.steps {
            for adv in &st.advances {
                used.insert(adv.rpp_idx);
            }
        }
    }
    let sorted_used: Vec<usize> = used.into_iter().collect();
    let remap: HashMap<usize, usize> = sorted_used.iter().enumerate().map(|(ni, &oi)| (oi, ni)).collect();
    let pruned_rpp: Vec<QuarticRppEntryIgnition> = sorted_used.iter().map(|&i| rpp_table[i].clone()).collect();
    for c in cells_out.iter_mut().chain(std::iter::once(&mut ov_cell)) {
        for rd in &mut c.rounds {
            for st in &mut rd.steps {
                for adv in &mut st.advances {
                    adv.rpp_idx = remap[&adv.rpp_idx];
                }
            }
        }
        for st in &mut c.steps {
            for adv in &mut st.advances {
                adv.rpp_idx = remap[&adv.rpp_idx];
            }
        }
    }

    Some(WIntervalChainBoost {
        lo: w_lo.clone(),
        hi: w_hi.clone(),
        hw_table,
        rpp_table: pruned_rpp,
        cells: cells_out,
        overflow_cell: ov_cell,
    })
}

#[allow(clippy::too_many_arguments)]
fn solve_interval_n2(
    ctx: &RoundContext<'_>,
    w_lo: &BigRat,
    w_hi: &BigRat,
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    rpp_sc: &mut RppSubCache,
    s2_cache: &mut Stage2Cache,
    extended_budget: bool,
) -> Option<WIntervalChainN2> {
    let n = ctx.n;
    let r_hi = ctx.r_hi;
    let mut rank_set: BTreeSet<usize> = ctx.active_cells.iter().map(|&(r, _, _)| r).collect();
    rank_set.insert(r_hi);
    let ranks: Vec<usize> = rank_set.into_iter().collect();
    let hw_table = compute_best_hw_all_ranks_cached(n, &ranks, w_lo, w_hi, ctx.calc_table, tail_le_ctx, rpp_sc);
    let hw_idx_by_r: HashMap<usize, usize> = hw_table.iter().enumerate().map(|(i, e)| (e.r, i)).collect();

    let dedup = pareto_dedup_cells(n, ctx.active_cells);
    let ov_d = (max_odd_le(n) as u128).pow(r_hi as u32);
    let ov_spec = (r_hi, n, ov_d, n - 1 - r_hi);

    let mut rpp_table: Vec<QuarticRppN2Entry> = Vec::new();
    let mut rpp_fj_table: Vec<BigRat> = Vec::new();
    let mut ign_rpp_cache: HashMap<(usize, usize), (BigRat, usize)> = HashMap::new();
    let mut aniso_rpp_cache: HashMap<(usize, usize, Option<i32>, Vec<BigRat>), (BigRat, usize)> = HashMap::new();

    let (s_cut_head, wf_cut_head) = ge_list
        .first()
        .map(|(a, b)| (*a, b.clone()))
        .unwrap_or((0, BigRat::zero()));
    let half = BigRat::half();
    let five = BigRat::from_int(5);
    let four = BigRat::from_int(4);

    let mut get_ign_rpp = |j: usize, s_max: usize, rpp_table: &mut Vec<QuarticRppN2Entry>, rpp_fj_table: &mut Vec<BigRat>, rpp_sc: &mut RppSubCache| -> (BigRat, usize) {
        let s_cap = (j - 1).min(s_max);
        let key = (j, s_cap);
        if let Some(v) = ign_rpp_cache.get(&key) {
            return v.clone();
        }
        let r_den = if w_lo >= &half && w_hi <= &five && j <= 3 { 100_000 } else { 10_000 };
        let sc_key = (j, s_cap, w_lo.clone(), w_hi.clone(), s_cut_head, wf_cut_head.clone(), r_den);
        let (r_rad, rows) = if let Some(v) = rpp_sc.ign_b.get(&sc_key) {
            v.clone()
        } else {
            let v = synthesize_rpp_level_tang_bounded(n, j, s_cap, s_cut_head, w_lo, w_hi, &wf_cut_head, r_den);
            rpp_sc.ign_b.insert(sc_key, v.clone());
            v
        };
        let ent_smax = if s_cap == j - 1 { n } else { s_cap };
        let idx = rpp_table.len();
        let fj = four.mul(&r_rad.sq());
        rpp_table.push(QuarticRppN2Entry::Ign(QuarticRppEntryIgnition {
            j,
            s_max: ent_smax,
            r_rad: r_rad.clone(),
            rows,
        }));
        rpp_fj_table.push(fj);
        ign_rpp_cache.insert(key, (r_rad.clone(), idx));
        (r_rad, idx)
    };

    let mut get_rpp_entry = |j: usize, s_max: usize, prev_fs: &[BigRat], k_t3w_req: Option<i32>, rpp_table: &mut Vec<QuarticRppN2Entry>, rpp_fj_table: &mut Vec<BigRat>, rpp_sc: &mut RppSubCache| -> (BigRat, usize) {
        let pf_floor: Vec<BigRat> = prev_fs
            .iter()
            .take(j.saturating_sub(1))
            .map(|x| x.floor_sig(ctx.opts.prefix_sig))
            .collect();
        let key = (j, s_max, k_t3w_req, pf_floor.clone());
        if let Some(v) = aniso_rpp_cache.get(&key) {
            return v.clone();
        }
        let (fj, ent) = synthesize_rpp_n2_entry(
            n, j, s_max, w_lo, w_hi, ge_list, &pf_floor, k_t3w_req, ctx.opts.rpp_steps, rpp_sc,
        );
        let idx = rpp_table.len();
        rpp_table.push(ent);
        rpp_fj_table.push(fj.clone());
        aniso_rpp_cache.insert(key, (fj.clone(), idx));
        (fj, idx)
    };

    let max_j = n - 1 - *ranks.iter().min().unwrap();
    let rps_f = compute_rpp_per_s_f(n, max_j, w_lo.to_f64(), w_hi.to_f64(), s_cut_head, wf_cut_head.to_f64());

    let est_b_s1_ign = |r: usize, s_max: usize, d_cell: u128| -> f64 {
        let m_rk = n - 1 - r;
        let fcap_f: Vec<f64> = (1..=m_rk)
            .map(|j| {
                let lim = (j - 1).min(s_max);
                let mr = rps_f[j][..=lim].iter().cloned().fold(f64::INFINITY, f64::min);
                4.0 * mr * mr
            })
            .collect();
        let lp = eval_pooling_log_plast(&fcap_f, true);
        let h_val = &hw_table[hw_idx_by_r[&r]].h_val;
        0.5 * (n as f64) * ((d_cell as f64).ln() - h_val.log_abs_f64() - lp)
    };

    let mut solve_cell_n2 = |r: usize, a: usize, d_cell: u128, s_max: usize, max_rounds: usize, rpp_table: &mut Vec<QuarticRppN2Entry>, rpp_fj_table: &mut Vec<BigRat>, rpp_sc: &mut RppSubCache, s2_cache: &mut Stage2Cache| -> Option<QuarticCellChainN2Cert> {
        let m = n - 1 - r;
        let hw_idx = hw_idx_by_r[&r];
        let h_val = hw_table[hw_idx].h_val.clone();
        let mut r_rad_ign = vec![BigRat::zero(); m + 1];
        let mut rpp_idx_ign = vec![0usize; m + 1];
        for j in 1..=m {
            let (rr, ridx) = get_ign_rpp(j, s_max, rpp_table, rpp_fj_table, rpp_sc);
            r_rad_ign[j] = rr;
            rpp_idx_ign[j] = ridx;
        }

        // 1. Fast .ign primary path (skip if .ign ceiling is already above b_scen + 0.05)
        if est_b_s1_ign(r, s_max, d_cell) <= ctx.b_scen.to_f64() + 0.05 {
            if let Some(c_ign) = synthesize_cell_chain_ign(
                n, r, s_max, d_cell, hw_idx, &h_val, w_lo, w_hi, &r_rad_ign, &rpp_idx_ign,
                ctx.b_scen, ctx.b_round, ctx.n_q, ctx.d_base, ctx.facs, ctx.pdd_losses,
                max_rounds, ctx.b_prior, ctx.subset_dmax, s2_cache,
            ) {
                return Some(wrap_ign_cell_to_n2(c_ign));
            }
            if max_rounds > 0 {
                let x_q = BigRat::from_int((4 * n * n) as i128).mul(&BigRat::from_int(d_cell as i128)).div(&h_val);
                let fcap_q: Vec<BigRat> = (1..=m).map(|j| four.mul(&r_rad_ign[j].sq())).collect();
                let f0_q: Vec<BigRat> = (1..=m).map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j))).collect();
                for mode in [PoolMode::Hkz3, PoolMode::Vor2D] {
                    if let Some(top_st) = build_stage_row(mode, n, r, d_cell, &x_q, &fcap_q, Some(ctx.b_scen)) {
                        if &top_st.b_stage > ctx.b_scen {
                            continue;
                        }
                    } else {
                        continue;
                    }
                    let init_st = match build_stage_row(mode, n, r, d_cell, &x_q, &f0_q, Some(ctx.b_scen)) {
                        Some(s) => s,
                        None => continue,
                    };
                    if &init_st.b_stage <= ctx.b_scen {
                        return Some(QuarticCellChainN2Cert {
                            mode, r, a, d_cell, s_max, hw_idx,
                            init_stage: init_st,
                            rounds: Vec::new(),
                            steps: Vec::new(),
                        });
                    }
                    let bp_q = ctx.b_prior.map_or(init_st.b_stage.clone(), |bp| bp.clone().min(init_st.b_stage.clone()));
                    if let Some((rds_out, st_fin)) = synthesize_ign_adaptive_micro(
                        mode, n, r, s_max, d_cell, &h_val, &x_q, w_lo, w_hi, &init_st, &fcap_q,
                        &rpp_idx_ign, &bp_q, ctx.b_scen, ctx.b_round, ctx.n_q, ctx.d_base, ctx.facs,
                        ctx.pdd_losses, ctx.subset_dmax, max_rounds.min(6), s2_cache,
                    ) {
                        return Some(wrap_ign_cell_to_n2(IgnCellChain {
                            mode, r, a, d_cell, s_max, hw_idx,
                            init_stage: init_st,
                            rounds: rds_out,
                            steps: st_fin,
                        }));
                    }
                }
            }
        }

        // 2. Wave N2 .anisoFull HKZ-3 + tailGe/tailLeLagrange solver
        let x_val = BigRat::from_int((4 * n * n) as i128)
            .mul(&BigRat::from_int(d_cell as i128))
            .div(&h_val)
            .ceil_sig(7);
        let fs0: Vec<BigRat> = (1..=m).map(|j| stage0_fj_q(n, j)).collect();
        let mode = PoolMode::Hkz3;
        let st0 = build_stage_row(mode, n, r, d_cell, &x_val, &fs0, None)?;
        let mut b_cur = ctx.b_prior.map_or(st0.b_stage.clone(), |bp| bp.clone().min(st0.b_stage.clone()));
        if &st0.b_stage <= ctx.b_scen {
            return Some(QuarticCellChainN2Cert {
                mode, r, a, d_cell, s_max, hw_idx,
                init_stage: st0,
                rounds: Vec::new(),
                steps: Vec::new(),
            });
        }
        let fcap_ign: Vec<BigRat> = (1..=m).map(|j| four.mul(&r_rad_ign[j].sq())).collect();
        let st_ign_top = build_stage_row(mode, n, r, d_cell, &x_val, &fcap_ign, None);
        let f0_f: Vec<f64> = fs0.iter().map(|v| v.to_f64()).collect();
        let fcap_ign_f: Vec<f64> = fcap_ign.iter().map(|v| v.to_f64()).collect();
        let log_nq_f = ctx.n_q.log_f64();
        let log_d_base = (ctx.d_base as f64).ln();

        let mut run_one_n2_round = |b_cur_in: &BigRat, b_goal_in: &BigRat, b_low_in: &BigRat, rpp_table: &mut Vec<QuarticRppN2Entry>, rpp_fj_table: &mut Vec<BigRat>, rpp_sc: &mut RppSubCache, s2_cache: &mut Stage2Cache| -> (Vec<QuarticStageStepN2>, QuarticStageRow, bool) {
            let mut curr = st0.clone();
            let mut steps: Vec<QuarticStageStepN2> = Vec::new();

            // Phase 2A: Warm-start with .ign steps when no tail_le_ctx / ge_list
            if tail_le_ctx.is_none() && ge_list.is_empty() {
                if let Some(ref st_top) = st_ign_top {
                    if st_top.b_stage < st0.b_stage.sub(&BigRat::one()) {
                        let (_, ba_nolad) = float_ign_round_closes(
                            mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                            b_cur_in.to_f64(), b_low_in.to_f64(), log_nq_f, log_d_base,
                            ctx.pdd_losses, ctx.subset_dmax, 0.02, false, s2_cache,
                        );
                        let (_, ba_lad) = float_ign_round_closes(
                            mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                            b_cur_in.to_f64(), b_low_in.to_f64(), log_nq_f, log_d_base,
                            ctx.pdd_losses, ctx.subset_dmax, 0.02, true, s2_cache,
                        );
                        let mut ign_steps = None;
                        for add_q in [BigRat::half(), BigRat::from_int(4), BigRat::from_int(12), BigRat::from_int(30)] {
                            let b_ign_goal = b_goal_in.clone().max(st_top.b_stage.add(&add_q));
                            if b_ign_goal >= st0.b_stage {
                                continue;
                            }
                            let pl_chosen = if ba_nolad <= b_ign_goal.to_f64() + 0.05 {
                                false
                            } else if ba_lad <= b_ign_goal.to_f64() + 0.05 {
                                true
                            } else {
                                continue;
                            };
                            ign_steps = synthesize_round_steps_rational(
                                mode, n, r, d_cell, s_max, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                                &rpp_idx_ign, b_cur_in, &b_ign_goal, b_low_in, ctx.n_q, ctx.d_base,
                                ctx.facs, ctx.pdd_losses, pl_chosen, ctx.subset_dmax, s2_cache,
                            );
                            if ign_steps.is_some() {
                                break;
                            }
                        }
                        if let Some(ists) = ign_steps {
                            let wrapped = wrap_ign_steps_to_n2(ists);
                            if let Some(last) = wrapped.last() {
                                curr = last.next.clone();
                            }
                            steps.extend(wrapped);
                            if &curr.b_stage <= b_goal_in {
                                return (steps, curr, true);
                            }
                        }
                    }
                }
            }

            // Phase 2B: .anisoFull HKZ-3 lift + tailGe/tailLeLagrange steps
            let n2_step_iters = if extended_budget {
                if steps.is_empty() { 24 } else { 12 }
            } else if steps.is_empty() {
                14
            } else {
                6
            };
            let n2_stall_thresh = if extended_budget { 0.003 } else { 0.01 };

            for _ in 0..n2_step_iters {
                let p_prev = curr.row.ps_nat[m - 1].clone();
                let b0 = b_cur_in.clone().min(curr.b_stage.clone());
                let prev_fs_t = curr.row.fs.clone();
                let mut next_fs = curr.row.fs.clone();
                let mut advances = Vec::new();
                let mut progressed = false;

                for j_idx in 0..m {
                    let j = j_idx + 1;
                    let f_prev = &curr.row.fs[j_idx];
                    let k_max = if s_max < j { n - j - 1 } else { n - j };
                    let mut k_req: Option<i32> = None;
                    let mut chosen_f = None;
                    let mut chosen_s2 = None;
                    let mut chosen_rpp_idx = 0usize;

                    for _k_try in 0..4 {
                        let (f_cand, rpp_idx) = get_rpp_entry(j, s_max, &prev_fs_t, k_req, rpp_table, rpp_fj_table, rpp_sc);
                        if &f_cand <= f_prev {
                            break;
                        }
                        let r_t3w_sq = match &rpp_table[rpp_idx] {
                            QuarticRppN2Entry::AnisoFull { r_t3w_sq, .. } => r_t3w_sq.clone(),
                            QuarticRppN2Entry::Ign(_) => BigRat::zero(),
                        };

                        let try_fj = |f_val: &BigRat, rpp_table: &[QuarticRppN2Entry], s2_cache: &mut Stage2Cache| -> (Option<Vec<(usize, QuarticStage2WitnessN2)>>, Option<usize>, usize) {
                            let (use_rpp_idx, rt_sq_use) = if f_val <= &fcap_ign[j_idx] {
                                (rpp_idx_ign[j], BigRat::zero())
                            } else {
                                if !check_rpp_n2_entry_fj_bound(&rpp_table[rpp_idx], f_val, &prev_fs_t) {
                                    return (None, None, rpp_idx);
                                }
                                (rpp_idx, r_t3w_sq.clone())
                            };
                            let eff_fj = f_val.clone().max(four.mul(&rt_sq_use));
                            let allow_rho = &eff_fj <= f_val;
                            let mut s2_certs = Vec::new();
                            for k_sz in (2..=k_max).rev() {
                                if check_t3w_fj_closed(n as i32, k_sz as i32, &eff_fj) {
                                    continue;
                                }
                                match synthesize_stage2_witness_n2(
                                    mode, n, k_sz, r, m, j, d_cell, &p_prev, w_lo, w_hi, f_val, &b0,
                                    b_low_in, ctx.n_q, ctx.facs, tail_le_ctx, ge_list, ctx.subset_dmax,
                                    allow_rho, s2_cache,
                                ) {
                                    Some(wc) => s2_certs.push((k_sz, wc)),
                                    None => return (None, Some(k_sz), use_rpp_idx),
                                }
                            }
                            s2_certs.reverse();
                            (Some(s2_certs), None, use_rpp_idx)
                        };

                        let f_full = BigRat::from_i128((f_cand.to_f64() * 1_000_000.0).floor() as i128, 1_000_000);
                        if &f_full <= f_prev {
                            break;
                        }
                        let (s2_res, k_fail, use_idx) = try_fj(&f_full, rpp_table, s2_cache);
                        if let Some(s2) = s2_res {
                            chosen_f = Some(f_full);
                            chosen_s2 = Some(s2);
                            chosen_rpp_idx = use_idx;
                            break;
                        }
                        if let Some(kf) = k_fail {
                            if check_t3w_fj_closed(n as i32, kf as i32, &f_full) {
                                if k_req.is_none()
                                    && !check_t3w_fj_closed(n as i32, 2, &f_full.clone().max(four.mul(&r_t3w_sq)))
                                {
                                    k_req = Some(2);
                                    continue;
                                }
                                if k_req.map_or(true, |kr| (kf as i32) > kr) {
                                    k_req = Some(kf as i32);
                                    continue;
                                }
                            }
                        }
                        let f_ign_q = BigRat::from_i128((fcap_ign[j_idx].to_f64() * 1_000_000.0).floor() as i128, 1_000_000);
                        if f_prev < &f_ign_q && f_ign_q < f_full {
                            let (s2_ign, _, use_ign) = try_fj(&f_ign_q, rpp_table, s2_cache);
                            if let Some(s2) = s2_ign {
                                chosen_f = Some(f_ign_q);
                                chosen_s2 = Some(s2);
                                chosen_rpp_idx = use_ign;
                                break;
                            }
                        }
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
                            let (s2_mid, _, use_mid) = try_fj(&cand_q, rpp_table, s2_cache);
                            if let Some(s2) = s2_mid {
                                chosen_f = Some(cand_q);
                                chosen_s2 = Some(s2);
                                chosen_rpp_idx = use_mid;
                                break;
                            }
                        }
                        if chosen_f.is_none() && f_prev < &f_ign_q {
                            let hi_ign_f = f_ign_q.to_f64();
                            for &alpha in &[0.75_f64, 0.50, 0.25, 0.12, 0.05] {
                                let cand_f = if lo_f > 0.0 {
                                    lo_f.powf(1.0 - alpha) * hi_ign_f.powf(alpha)
                                } else {
                                    lo_f + alpha * (hi_ign_f - lo_f)
                                };
                                let cand_q = BigRat::from_i128((cand_f * 1_000_000.0).floor() as i128, 1_000_000);
                                if &cand_q <= f_prev || cand_q >= f_ign_q {
                                    continue;
                                }
                                let (s2_mid, _, use_mid) = try_fj(&cand_q, rpp_table, s2_cache);
                                if let Some(s2) = s2_mid {
                                    chosen_f = Some(cand_q);
                                    chosen_s2 = Some(s2);
                                    chosen_rpp_idx = use_mid;
                                    break;
                                }
                            }
                        }
                        break;
                    }

                    if let (Some(cf), Some(cs2)) = (chosen_f, chosen_s2) {
                        next_fs[j_idx] = cf;
                        advances.push(QuarticLevelAdvanceN2 {
                            j_idx,
                            rpp_idx: chosen_rpp_idx,
                            s2_certs: cs2,
                        });
                        progressed = true;
                    }
                }

                if !progressed {
                    break;
                }
                let st_next = match build_stage_row(mode, n, r, d_cell, &x_val, &next_fs, Some(b_goal_in)) {
                    Some(s) => s,
                    None => break,
                };
                steps.push(QuarticStageStepN2 {
                    next: st_next.clone(),
                    advances,
                });
                let prev_b = curr.b_stage.clone();
                curr = st_next;
                if &curr.b_stage <= b_goal_in {
                    return (steps, curr, true);
                }
                if prev_b.sub(&curr.b_stage).to_f64() < n2_stall_thresh {
                    break;
                }
            }
            (steps, curr, false)
        };

        // Direct .anisoFull jump FIRST
        let (d_steps, d_curr, d_ok) = run_one_n2_round(&b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache);
        if d_ok {
            return Some(QuarticCellChainN2Cert {
                mode, r, a, d_cell, s_max, hw_idx,
                init_stage: st0,
                rounds: Vec::new(),
                steps: d_steps,
            });
        }
        let mut last_reached = d_curr.b_stage;

        // Fallback: adaptive exact-verified pure-.ign hkz3 pre-stepping
        let mut rounds: Vec<QuarticLadderRoundN2> = Vec::new();
        if let Some(ref st_top) = st_ign_top {
            if max_rounds > 0 {
                let b_ign_stop = ctx
                    .b_round
                    .clone()
                    .max(BigRat::from_i128((st_top.b_stage.to_f64() * 4.0 + 3.0).ceil() as i128, 4));
                if b_cur > b_ign_stop.add(&BigRat::half()) {
                    let b_end_stop = b_ign_stop.sub(&BigRat::from_i128(1, 100));
                    if let Some((pre_rds, pre_fin)) = synthesize_ign_adaptive_micro(
                        mode, n, r, s_max, d_cell, &h_val, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                        &rpp_idx_ign, &b_cur, &b_end_stop, &b_ign_stop, ctx.n_q, ctx.d_base,
                        ctx.facs, ctx.pdd_losses, ctx.subset_dmax, max_rounds.min(6), s2_cache,
                    ) {
                        for rd_p in pre_rds {
                            b_cur = rd_p.b_mid.clone();
                            rounds.push(QuarticLadderRoundN2 {
                                b_mid: rd_p.b_mid,
                                steps: wrap_ign_steps_to_n2(rd_p.steps),
                            });
                        }
                        if &b_ign_stop > ctx.b_round {
                            b_cur = b_ign_stop.clone();
                            rounds.push(QuarticLadderRoundN2 {
                                b_mid: b_ign_stop,
                                steps: wrap_ign_steps_to_n2(pre_fin),
                            });
                        }
                    }
                }
            }
        }

        if !rounds.is_empty() {
            let (d_steps2, d_curr2, d_ok2) = run_one_n2_round(&b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache);
            if d_ok2 {
                return Some(QuarticCellChainN2Cert {
                    mode, r, a, d_cell, s_max, hw_idx,
                    init_stage: st0,
                    rounds,
                    steps: d_steps2,
                });
            }
            last_reached = d_curr2.b_stage;
        }

        let rem_rounds = (if extended_budget { 6 } else { 3 }).min(max_rounds.saturating_sub(rounds.len()));
        for rd_it in 0..rem_rounds {
            if &b_cur <= ctx.b_scen {
                break;
            }
            if rd_it > 0 {
                let (f_steps, f_curr, f_ok) = run_one_n2_round(&b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache);
                if f_ok {
                    return Some(QuarticCellChainN2Cert {
                        mode, r, a, d_cell, s_max, hw_idx,
                        init_stage: st0,
                        rounds,
                        steps: f_steps,
                    });
                }
                last_reached = f_curr.b_stage;
            }
            let q14 = BigRat::from_i128(1, 4);
            if last_reached >= b_cur.sub(&q14) {
                return None;
            }
            let b_mid = b_cur
                .sub(&q14)
                .min(BigRat::from_i128((last_reached.to_f64() * 4.0).ceil() as i128, 4).add(&q14));
            let mut cands = Vec::new();
            if &b_mid > ctx.b_round && b_mid < b_cur {
                cands.push(b_mid.clone());
            }
            let b_bak = b_mid.add(&BigRat::one());
            if &b_bak > ctx.b_round && b_bak < b_cur && !cands.contains(&b_bak) {
                cands.push(b_bak);
            }
            let mut adv_rd = false;
            for bm in cands {
                let b_end = bm.sub(&BigRat::from_i128(1, 100));
                let (r_steps, _, r_ok) = run_one_n2_round(&b_cur, &b_end, &bm, rpp_table, rpp_fj_table, rpp_sc, s2_cache);
                if r_ok {
                    b_cur = bm.clone();
                    rounds.push(QuarticLadderRoundN2 { b_mid: bm, steps: r_steps });
                    adv_rd = true;
                    break;
                }
            }
            if !adv_rd {
                return None;
            }
        }
        None
    };

    // Greedy same-rank Pareto cell merging (wide first, fallback to 1.35/spread-2 then singletons)
    let mut by_r: BTreeMap<usize, Vec<(usize, u128)>> = BTreeMap::new();
    for (r, sm, dc) in dedup {
        by_r.entry(r).or_default().push((sm, dc));
    }
    let b_limit = ctx.b_scen.to_f64() - 0.35;
    let mut merged_groups: Vec<(usize, usize, u128, Vec<(usize, u128)>)> = Vec::new();
    for (r, mut pts) in by_r {
        pts.sort_by_key(|x| x.0);
        for (sm_m, dc_m, grp) in group_same_rank_cells(
            &pts,
            WIDE_MERGE_CAP_RATIO,
            WIDE_MERGE_SM_SPREAD,
            b_limit,
            |sm, dc| est_b_s1_ign(r, sm, dc),
        ) {
            merged_groups.push((r, sm_m, dc_m, grp));
        }
    }
    merged_groups.sort_by_key(|g| (if g.0 == 5 || g.0 == 6 { 0usize } else { 1 }, g.0, std::cmp::Reverse(g.2)));

    let dbg = std::env::var("N2_DEBUG").is_ok();
    let mut cells_out = Vec::new();
    for (r, sm_m, dc_m, grp) in merged_groups {
        let t_c = Instant::now();
        let ok = solve_merged_group_with_fallback(
            sm_m,
            dc_m,
            &grp,
            b_limit,
            0,
            |sm, dc| est_b_s1_ign(r, sm, dc),
            |sm, dc, max_rds| {
                solve_cell_n2(
                    r,
                    n - sm,
                    dc,
                    sm,
                    max_rds,
                    &mut rpp_table,
                    &mut rpp_fj_table,
                    rpp_sc,
                    s2_cache,
                )
            },
            |c| c.rounds.len(),
            &mut cells_out,
        );
        if ok {
            if dbg {
                eprintln!(
                    "  [dbg n2] OK group r={} a={} d={} s_max={} n_grp={} dt={:.2}s",
                    r,
                    n - sm_m,
                    dc_m,
                    sm_m,
                    grp.len(),
                    t_c.elapsed().as_secs_f64()
                );
            }
        } else {
            if dbg {
                eprintln!(
                    "  [dbg n2] FAIL group r={} a={} d={} s_max={} n_grp={} dt={:.2}s",
                    r,
                    n - sm_m,
                    dc_m,
                    sm_m,
                    grp.len(),
                    t_c.elapsed().as_secs_f64()
                );
            }
            return None;
        }
    }
    let mut ov_cell = match solve_cell_n2(ov_spec.0, ov_spec.1, ov_spec.2, ov_spec.3, 14, &mut rpp_table, &mut rpp_fj_table, rpp_sc, s2_cache) {
        Some(c) => c,
        None => {
            if dbg { eprintln!("  [dbg n2] FAIL ov_cell r={} a={} d={} s_max={}", ov_spec.0, ov_spec.1, ov_spec.2, ov_spec.3); }
            return None;
        }
    };

    // Prune unused rpp_table entries & remap
    let mut used = BTreeSet::new();
    for c in cells_out.iter().chain(std::iter::once(&ov_cell)) {
        for rd in &c.rounds {
            for st in &rd.steps {
                for adv in &st.advances {
                    used.insert(adv.rpp_idx);
                }
            }
        }
        for st in &c.steps {
            for adv in &st.advances {
                used.insert(adv.rpp_idx);
            }
        }
    }
    let sorted_used: Vec<usize> = used.into_iter().collect();
    let remap: HashMap<usize, usize> = sorted_used.iter().enumerate().map(|(ni, &oi)| (oi, ni)).collect();
    let pruned_rpp: Vec<QuarticRppN2Entry> = sorted_used.iter().map(|&i| rpp_table[i].clone()).collect();
    for c in cells_out.iter_mut().chain(std::iter::once(&mut ov_cell)) {
        for rd in &mut c.rounds {
            for st in &mut rd.steps {
                for adv in &mut st.advances {
                    adv.rpp_idx = remap[&adv.rpp_idx];
                }
            }
        }
        for st in &mut c.steps {
            for adv in &mut st.advances {
                adv.rpp_idx = remap[&adv.rpp_idx];
            }
        }
    }

    Some(WIntervalChainN2 {
        lo: w_lo.clone(),
        hi: w_hi.clone(),
        hw_table,
        rpp_table: pruned_rpp,
        cells: cells_out,
        overflow_cell: ov_cell,
    })
}

fn solve_interval_with_bisect_boost(
    ctx: &RoundContext<'_>,
    w_lo: &BigRat,
    w_hi: &BigRat,
    depth: usize,
    max_depth: usize,
    rpp_sc: &mut RppSubCache,
    s2_cache: &mut Stage2Cache,
    ext: bool,
) -> Option<Vec<WIntervalChainBoost>> {
    if let Some(iv) = solve_interval_boost(ctx, w_lo, w_hi, rpp_sc, s2_cache, ext) {
        return Some(vec![iv]);
    }
    if depth >= max_depth {
        return None;
    }
    let mid = w_lo.add(w_hi).div(&BigRat::from_int(2));
    let mut left = solve_interval_with_bisect_boost(ctx, w_lo, &mid, depth + 1, max_depth, rpp_sc, s2_cache, ext)?;
    let right = solve_interval_with_bisect_boost(ctx, &mid, w_hi, depth + 1, max_depth, rpp_sc, s2_cache, ext)?;
    left.extend(right);
    Some(left)
}

type FailedIntervalKey = (
    BigRat,
    BigRat,
    Option<(usize, BigRat)>,
    Vec<(usize, BigRat)>,
    bool,
);

#[allow(clippy::too_many_arguments)]
fn solve_interval_with_bisect_n2(
    ctx: &RoundContext<'_>,
    w_lo: &BigRat,
    w_hi: &BigRat,
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    depth: usize,
    max_depth: usize,
    rpp_sc: &mut RppSubCache,
    s2_cache: &mut Stage2Cache,
    failed_memo: &mut HashSet<FailedIntervalKey>,
    ext: bool,
) -> Option<Vec<WIntervalChainN2>> {
    let fail_key: FailedIntervalKey = (
        w_lo.clone(),
        w_hi.clone(),
        tail_le_ctx.map(|(s, w)| (s, w.clone())),
        ge_list.to_vec(),
        ext,
    );
    if !failed_memo.contains(&fail_key) {
        if let Some(iv) = solve_interval_n2(ctx, w_lo, w_hi, tail_le_ctx, ge_list, rpp_sc, s2_cache, ext) {
            return Some(vec![iv]);
        }
        failed_memo.insert(fail_key);
    }
    if depth >= max_depth {
        return None;
    }
    let mid = w_lo.add(w_hi).div(&BigRat::from_int(2));
    let mut left = solve_interval_with_bisect_n2(ctx, w_lo, &mid, tail_le_ctx, ge_list, depth + 1, max_depth, rpp_sc, s2_cache, failed_memo, ext)?;
    let right = solve_interval_with_bisect_n2(ctx, &mid, w_hi, tail_le_ctx, ge_list, depth + 1, max_depth, rpp_sc, s2_cache, failed_memo, ext)?;
    left.extend(right);
    Some(left)
}

pub fn solve_region_worker(
    ctx: &RoundContext<'_>,
    reg_lo: &BigRat,
    reg_hi: &BigRat,
) -> Result<SolvedRegion, String> {
    if ctx.opts.mode == SynthMode::N3 {
        return solve_region_worker_n3(ctx, reg_lo, reg_hi);
    }
    if ctx.opts.mode == SynthMode::N3Deep {
        return solve_region_worker_n3_deep(ctx, reg_lo, reg_hi);
    }
    if ctx.opts.mode == SynthMode::N3W3 {
        return solve_region_worker_n3_deep_w3(ctx, reg_lo, reg_hi);
    }
    if ctx.opts.mode == SynthMode::N3W4 {
        return solve_region_worker_n3_w4(ctx, reg_lo, reg_hi);
    }
    let t_reg = Instant::now();
    let mut rpp_sc = RppSubCache::default();
    let mut s2_cache = Stage2Cache::default();
    let mut failed_memo: HashSet<FailedIntervalKey> = HashSet::new();

    let mut try_region = |ext: bool, n2_md: usize| -> Option<SolvedRegion> {
        let tag = match (ext, n2_md) {
            (false, _) => "",
            (true, 0) => " (ext)",
            (true, 1) => " (ext+md1)",
            (true, _) => " (ext+md2)",
        };
        if !ctx.is_final {
            if let Some(ivs) = solve_interval_with_bisect_boost(ctx, reg_lo, reg_hi, 0, 1, &mut rpp_sc, &mut s2_cache, ext) {
                if ext {
                    eprintln!(
                        "    [reg {:.3}..{:.3}] boost ok{} ivs={} dt={:.2}s",
                        reg_lo.to_f64(), reg_hi.to_f64(), tag, ivs.len(), t_reg.elapsed().as_secs_f64()
                    );
                }
                return Some(SolvedRegion::Boost(WRegionBoost {
                    lo: reg_lo.clone(),
                    hi: reg_hi.clone(),
                    chains: ivs,
                }));
            }
            return None;
        }

        // 1. Try uncut N2 region first
        if let Some(ivs) = solve_interval_with_bisect_n2(ctx, reg_lo, reg_hi, None, &[], 0, 0, &mut rpp_sc, &mut s2_cache, &mut failed_memo, ext) {
            eprintln!(
                "    [reg {:.3}..{:.3}] ok{} layers=1 ivs={} dt={:.2}s",
                reg_lo.to_f64(), reg_hi.to_f64(), tag, ivs.len(), t_reg.elapsed().as_secs_f64()
            );
            return Some(SolvedRegion::N2(WRegionN2 {
                lo: reg_lo.clone(),
                hi: reg_hi.clone(),
                layers: vec![WTailLayerN2 {
                    s_cut: 0,
                    w_cut: BigRat::zero(),
                    close_tail_le: false,
                    chains: ivs,
                }],
            }));
        }

        // 2. Bottom-up telescoping WTailLayerN2 cascade
        let p1e5 = BigRat::from_i128(1, 100_000);
        let try_cascade = |rpp_sc: &mut RppSubCache,
                           s2_cache: &mut Stage2Cache,
                           failed_memo: &mut HashSet<FailedIntervalKey>,
                           cuts_to_try: &[(usize, BigRat)]|
         -> Option<SolvedRegion> {
            let mut layers: Vec<WTailLayerN2> = Vec::new();
            let mut ge_accum: Vec<(usize, BigRat)> = Vec::new();
            for (c_idx, (s_t, w_cut)) in cuts_to_try.iter().enumerate() {
                let eff_hi = reg_hi.clone().min(BigRat::from_i128(*s_t as i128, 2).add(w_cut));
                if &eff_hi < reg_lo {
                    continue;
                }
                let le_ivs = match solve_interval_with_bisect_n2(
                    ctx, reg_lo, &eff_hi, Some((*s_t, w_cut)), &ge_accum, 0, n2_md, rpp_sc, s2_cache, failed_memo, ext,
                ) {
                    Some(v) => v,
                    None => continue,
                };
                layers.push(WTailLayerN2 {
                    s_cut: *s_t,
                    w_cut: w_cut.clone(),
                    close_tail_le: true,
                    chains: le_ivs,
                });
                ge_accum.insert(0, (*s_t, w_cut.clone()));
                if *s_t <= 3 || w_cut >= &p1e5 || c_idx + 1 == cuts_to_try.len() {
                    if let Some(term_ivs) = solve_interval_with_bisect_n2(
                        ctx, reg_lo, reg_hi, None, &ge_accum, 0, n2_md, rpp_sc, s2_cache, failed_memo, ext,
                    ) {
                        layers.push(WTailLayerN2 {
                            s_cut: 0,
                            w_cut: BigRat::zero(),
                            close_tail_le: false,
                            chains: term_ivs,
                        });
                        eprintln!(
                            "    [reg {:.3}..{:.3}] ok{} layers={} dt={:.2}s",
                            reg_lo.to_f64(), reg_hi.to_f64(), tag, layers.len(), t_reg.elapsed().as_secs_f64()
                        );
                        return Some(SolvedRegion::N2(WRegionN2 {
                            lo: reg_lo.clone(),
                            hi: reg_hi.clone(),
                            layers,
                        }));
                    }
                }
            }
            None
        };

        if !ctx.opts.stage1_ge.is_empty() {
            if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &ctx.opts.stage1_ge) {
                return Some(res);
            }
        }
        if reg_lo <= &BigRat::from_i128(3, 2) {
            let mut cuts = low_w_s2_cascade();
            cuts.extend(ctx.opts.stage1_ge.iter().cloned());
            if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &cuts) {
                return Some(res);
            }
            let mut dense_cuts = low_w_s2_cascade_dense();
            dense_cuts.extend(ctx.opts.stage1_ge.iter().cloned());
            if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &dense_cuts) {
                return Some(res);
            }
        }

        // 3. Last resort: 1-level uncut bisect
        if let Some(ivs2) = solve_interval_with_bisect_n2(ctx, reg_lo, reg_hi, None, &[], 0, 1, &mut rpp_sc, &mut s2_cache, &mut failed_memo, ext) {
            eprintln!(
                "    [reg {:.3}..{:.3}] ok{} layers=1 ivs={} dt={:.2}s",
                reg_lo.to_f64(), reg_hi.to_f64(), tag, ivs2.len(), t_reg.elapsed().as_secs_f64()
            );
            return Some(SolvedRegion::N2(WRegionN2 {
                lo: reg_lo.clone(),
                hi: reg_hi.clone(),
                layers: vec![WTailLayerN2 {
                    s_cut: 0,
                    w_cut: BigRat::zero(),
                    close_tail_le: false,
                    chains: ivs2,
                }],
            }));
        }
        None
    };

    if let Some(res) = try_region(false, 0) {
        return Ok(res);
    }
    eprintln!(
        "    [reg {:.3}..{:.3}] default failed (final={}, B={:.2}); retrying extended budget",
        reg_lo.to_f64(), reg_hi.to_f64(), ctx.is_final, ctx.b_round.to_f64()
    );
    if let Some(res) = try_region(true, 0) {
        return Ok(res);
    }
    if ctx.is_final {
        if let Some(res) = try_region(true, 1) {
            return Ok(res);
        }
        if let Some(res) = try_region(true, 2) {
            return Ok(res);
        }
    }
    if !ctx.is_final {
        let step = reg_hi.sub(reg_lo).div(&BigRat::from_int(4));
        let mut q_ivs = Vec::new();
        let mut q_ok = true;
        for qi in 0..4 {
            let q_lo = reg_lo.add(&step.mul(&BigRat::from_int(qi)));
            let q_hi = reg_lo.add(&step.mul(&BigRat::from_int(qi + 1)));
            if let Some(sub) = solve_interval_with_bisect_boost(ctx, &q_lo, &q_hi, 0, 2, &mut rpp_sc, &mut s2_cache, true) {
                q_ivs.extend(sub);
            } else {
                q_ok = false;
                break;
            }
        }
        if q_ok && !q_ivs.is_empty() {
            eprintln!(
                "    [reg {:.3}..{:.3}] ok (ext+quarter) ivs={} dt={:.2}s",
                reg_lo.to_f64(), reg_hi.to_f64(), q_ivs.len(), t_reg.elapsed().as_secs_f64()
            );
            return Ok(SolvedRegion::Boost(WRegionBoost {
                lo: reg_lo.clone(),
                hi: reg_hi.clone(),
                chains: q_ivs,
            }));
        }
    }
    Err(format!(
        "Failed to close region [{}, {}] at n={} B={} (bPrior={:?})",
        reg_lo, reg_hi, ctx.n, ctx.b_round, ctx.b_prior
    ))
}

// ============================================================================
// 2b. Wave N3 Solver (`vor2dCert16N3`, `aniso3` + Coupled Prefix, Boost+N2 Fusion)
// ============================================================================

fn wrap_ign_steps_to_n3(sts: Vec<IgnStageStep>) -> Vec<QuarticStageStepN3> {
    sts.into_iter()
        .map(|s| QuarticStageStepN3 {
            next: s.next,
            advances: s
                .advances
                .into_iter()
                .map(|a| QuarticLevelAdvanceN3 {
                    j_idx: a.j_idx,
                    rpp_idx: a.rpp_idx,
                    s2_certs: a
                        .s2_certs
                        .into_iter()
                        .map(|(k, w)| (k, QuarticStage2WitnessFused::N2(QuarticStage2WitnessN2::Ign(w))))
                        .collect(),
                })
                .collect(),
        })
        .collect()
}

fn wrap_ign_cell_to_n3(c: IgnCellChain) -> QuarticCellChainN3Cert {
    QuarticCellChainN3Cert {
        mode: c.mode,
        r: c.r,
        a: c.a,
        d_cell: c.d_cell,
        s_max: c.s_max,
        hw_idx: c.hw_idx,
        init_stage: c.init_stage,
        rounds: c
            .rounds
            .into_iter()
            .map(|rd| QuarticLadderRoundN3 {
                b_mid: rd.b_mid,
                steps: wrap_ign_steps_to_n3(rd.steps),
            })
            .collect(),
        steps: wrap_ign_steps_to_n3(c.steps),
    }
}

/// Fast `.ign`-only Wave N3 cell stepper using `vor2dCert16N3` (`n3_mode = true`), unconditional
/// Edmonds (`allow_ed = true`), Sharp Quadratic Branch A, Branch-Coupled Boost–Lagrange, and
/// `tailGe` / Coupled `TailLe` when inside a `WTailLayerN3` cascade!
#[allow(clippy::too_many_arguments)]
fn synthesize_cell_chain_n3_ign(
    mode: PoolMode,
    n: usize,
    r: usize,
    a: usize,
    s_max: usize,
    d_cell: u128,
    hw_idx: usize,
    h_val: &BigRat,
    w_lo: &BigRat,
    w_hi: &BigRat,
    r_rad_ign: &[BigRat],
    rpp_idx_ign: &[usize],
    b_prior: Option<&BigRat>,
    b_scen: &BigRat,
    b_round: &BigRat,
    n_q: &BigUint,
    d_base: u64,
    facs: &[(u64, u32)],
    pdd_losses: &[f64],
    subset_dmax: &[u64],
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    max_rounds: usize,
    extended_budget: bool,
    s2_cache: &mut Stage2Cache,
) -> Option<QuarticCellChainN3Cert> {
    let m = n - 1 - r;
    let four = BigRat::from_int(4);
    let x_q = BigRat::from_int((4 * n * n) as i128)
        .mul(&BigRat::from_int(d_cell as i128))
        .div(h_val);
    let fcap_q: Vec<BigRat> = (1..=m).map(|j| four.mul(&r_rad_ign[j].sq())).collect();
    let f0_q: Vec<BigRat> = (1..=m)
        .map(|j| fcap_q[j - 1].clone().min(stage0_fj_q(n, j)))
        .collect();
    let top_st = build_stage_row_mode(mode, n, r, d_cell, &x_q, &fcap_q, Some(b_scen), true)?;
    if &top_st.b_stage > b_scen {
        return None;
    }
    let init_st = build_stage_row_mode(mode, n, r, d_cell, &x_q, &f0_q, Some(b_scen), true)?;
    if &init_st.b_stage <= b_scen {
        return Some(QuarticCellChainN3Cert {
            mode,
            r,
            a,
            d_cell,
            s_max,
            hw_idx,
            init_stage: init_st,
            rounds: Vec::new(),
            steps: Vec::new(),
        });
    }
    let w_lo_f = w_lo.to_f64();
    let w_hi_f = w_hi.to_f64();
    let log_nq_f = n_q.log_f64();
    let log_d_base = (d_base as f64).ln();
    let step_iters = if extended_budget { 20 } else { 12 };
    let stall_thresh = if extended_budget { 0.005 } else { 0.015 };

    let run_one_ign_round = |b_cur_in: &BigRat,
                             b_goal_in: &BigRat,
                             b_low_in: &BigRat,
                             s2_cache: &mut Stage2Cache|
     -> (Vec<QuarticStageStepN3>, QuarticStageRow, bool) {
        let mut curr = init_st.clone();
        let mut steps = Vec::new();
        for _ in 0..step_iters {
            let p_prev = curr.row.ps_nat[m - 1].clone();
            let b0 = b_cur_in.clone().min(curr.b_stage.clone());
            let b0_f = b0.to_f64();
            let b_low_f = b_low_in.to_f64();
            let ll_cur_f = (d_cell as f64).ln()
                - (p_prev.log_f64() - (m as f64) * (HKZ3_SCALE as f64).ln());
            let mut next_fs = curr.row.fs.clone();
            let mut advances = Vec::new();
            let mut progressed = false;

            for j_idx in 0..m {
                let j = j_idx + 1;
                let f_prev = &curr.row.fs[j_idx];
                let f_cap = &fcap_q[j_idx];
                if f_prev >= f_cap {
                    continue;
                }
                let k_max = if s_max < j { n - j - 1 } else { n - j };
                let eta_sq_f = eta_for_mode(mode, j).to_f64();

                // Float binary search for largest feasible f_val in (f_prev, f_cap]
                let f_prev_f = f_prev.to_f64();
                let f_cap_f = f_cap.to_f64();
                let check_all_k_f = |fv: f64, s2_cache: &mut Stage2Cache| -> bool {
                    if tail_le_ctx.is_some() || !ge_list.is_empty() {
                        return true;
                    }
                    for k_sz in (2..=k_max).rev() {
                        if !fast_s2_check_jk_float_n3(
                            n, j, k_sz, true, w_lo_f, w_hi_f, fv, eta_sq_f, b0_f, b_low_f,
                            log_nq_f, log_d_base, pdd_losses, subset_dmax, r, ll_cur_f, 0.01,
                            true, s2_cache,
                        ) {
                            return false;
                        }
                    }
                    true
                };
                let target_f = if check_all_k_f(f_cap_f, s2_cache) {
                    f_cap_f
                } else {
                    let mut lo_f = f_prev_f;
                    let mut hi_f = f_cap_f;
                    for _ in 0..10 {
                        let mid_f = 0.5 * (lo_f + hi_f);
                        if check_all_k_f(mid_f, s2_cache) {
                            lo_f = mid_f;
                        } else {
                            hi_f = mid_f;
                        }
                    }
                    lo_f
                };

                let try_exact = |cand_q: &BigRat, s2_cache: &mut Stage2Cache| -> Option<Vec<(usize, QuarticStage2WitnessFused)>> {
                    let mut s2_certs = Vec::new();
                    for k_sz in (2..=k_max).rev() {
                        if check_t3w_fj_closed(n as i32, k_sz as i32, cand_q) {
                            continue;
                        }
                        let w = synthesize_stage2_witness_n3(
                            mode, n, k_sz, r, m, j, d_cell, &p_prev, w_lo, w_hi, cand_q, &b0,
                            b_low_in, n_q, facs, tail_le_ctx, ge_list, subset_dmax, true, true,
                            s2_cache,
                        )?;
                        s2_certs.push((k_sz, w));
                    }
                    s2_certs.reverse();
                    Some(s2_certs)
                };

                let mut chosen = None;
                let mut cand_list: Vec<BigRat> = Vec::new();
                if target_f >= f_cap_f * 0.9999 {
                    cand_list.push(f_cap.clone());
                } else if target_f > f_prev_f * 1.001 {
                    let q1 = snap_clean_fj(target_f, f_prev, f_cap);
                    if &q1 > f_prev {
                        cand_list.push(q1);
                    }
                }
                for &alpha in &[0.92_f64, 0.75, 0.50, 0.25, 0.12] {
                    let hi_t = if target_f > f_prev_f * 1.001 { target_f } else { f_cap_f };
                    let cf = if f_prev_f > 0.0 {
                        f_prev_f.powf(1.0 - alpha) * hi_t.powf(alpha)
                    } else {
                        f_prev_f + alpha * (hi_t - f_prev_f)
                    };
                    let cq = snap_clean_fj(cf, f_prev, f_cap);
                    if &cq > f_prev && !cand_list.contains(&cq) {
                        cand_list.push(cq);
                    }
                }
                for cq in &cand_list {
                    if let Some(s2) = try_exact(cq, s2_cache) {
                        chosen = Some((cq.clone(), s2));
                        break;
                    }
                }
                if let Some((cf, cs2)) = chosen {
                    next_fs[j_idx] = cf;
                    advances.push(QuarticLevelAdvanceN3 {
                        j_idx,
                        rpp_idx: rpp_idx_ign[j],
                        s2_certs: cs2,
                    });
                    progressed = true;
                }
            }

            if !progressed {
                break;
            }
            let st_next = match build_stage_row_mode(mode, n, r, d_cell, &x_q, &next_fs, Some(b_goal_in), true) {
                Some(s) => s,
                None => break,
            };
            steps.push(QuarticStageStepN3 {
                next: st_next.clone(),
                advances,
            });
            let prev_b = curr.b_stage.clone();
            curr = st_next;
            if &curr.b_stage <= b_goal_in {
                return (steps, curr, true);
            }
            if prev_b.sub(&curr.b_stage).to_f64() < stall_thresh {
                break;
            }
        }
        (steps, curr, false)
    };

    let mut b_cur = b_prior.map_or(init_st.b_stage.clone(), |bp| bp.clone().min(init_st.b_stage.clone()));
    let (d_steps, d_curr, d_ok) = run_one_ign_round(&b_cur, b_scen, b_round, s2_cache);
    if d_ok {
        return Some(QuarticCellChainN3Cert {
            mode,
            r,
            a,
            d_cell,
            s_max,
            hw_idx,
            init_stage: init_st,
            rounds: Vec::new(),
            steps: d_steps,
        });
    }
    let mut rounds: Vec<QuarticLadderRoundN3> = Vec::new();
    let mut last_reached = d_curr.b_stage;
    for _ in 0..max_rounds {
        let mut mid_cands: Vec<BigRat> = Vec::new();
        if last_reached < b_cur.sub(&BigRat::from_i128(1, 10)) {
            let bm = BigRat::from_f64_ceil(last_reached.to_f64() + 0.05, 10).max(b_scen.clone());
            if bm < b_cur {
                mid_cands.push(bm);
            }
        }
        // When direct jump to b_round stalled (e.g. b_prior=745 -> b_round=710), try descending b_mid steps
        // so Stage-2 Lagrange has b_low = b_mid close to b_cur!
        let gap_f = b_cur.to_f64() - b_scen.to_f64();
        for &frac in &[0.50_f64, 0.25, 0.12, 0.05] {
            let drop = (gap_f * frac).max(0.5);
            if drop < gap_f {
                let bm = BigRat::from_f64_ceil(b_cur.to_f64() - drop, 10).max(b_scen.clone());
                if bm < b_cur && !mid_cands.contains(&bm) {
                    mid_cands.push(bm);
                }
            }
        }
        if mid_cands.is_empty() {
            break;
        }
        let mut stepped = false;
        for b_mid in mid_cands {
            let (mid_steps, _mid_curr, mid_ok) = run_one_ign_round(&b_cur, &b_mid, &b_mid, s2_cache);
            if mid_ok {
                rounds.push(QuarticLadderRoundN3 {
                    b_mid: b_mid.clone(),
                    steps: mid_steps,
                });
                b_cur = b_cur.min(b_mid);
                stepped = true;
                break;
            }
        }
        if !stepped {
            break;
        }
        if &b_cur <= b_scen {
            // Reached b_scen directly via rounds; run final confirmation step if needed
            let (f_steps, _, f_ok) = run_one_ign_round(&b_cur, b_scen, b_round, s2_cache);
            if f_ok {
                return Some(QuarticCellChainN3Cert {
                    mode,
                    r,
                    a,
                    d_cell,
                    s_max,
                    hw_idx,
                    init_stage: init_st,
                    rounds,
                    steps: f_steps,
                });
            }
        }
        let (f_steps, f_curr, f_ok) = run_one_ign_round(&b_cur, b_scen, b_round, s2_cache);
        if f_ok {
            return Some(QuarticCellChainN3Cert {
                mode,
                r,
                a,
                d_cell,
                s_max,
                hw_idx,
                init_stage: init_st,
                rounds,
                steps: f_steps,
            });
        }
        last_reached = f_curr.b_stage;
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn solve_interval_n3(
    ctx: &RoundContext<'_>,
    w_lo: &BigRat,
    w_hi: &BigRat,
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    rpp_sc: &mut RppSubCache,
    s2_cache: &mut Stage2Cache,
    extended_budget: bool,
) -> Option<WIntervalChainN3> {
    let n = ctx.n;
    let r_hi = ctx.r_hi;
    let mut rank_set: BTreeSet<usize> = ctx.active_cells.iter().map(|&(r, _, _)| r).collect();
    rank_set.insert(r_hi);
    let ranks: Vec<usize> = rank_set.into_iter().collect();
    let hw_table = compute_best_hw_all_ranks_cached(n, &ranks, w_lo, w_hi, ctx.calc_table, tail_le_ctx, rpp_sc);
    let hw_idx_by_r: HashMap<usize, usize> = hw_table.iter().enumerate().map(|(i, e)| (e.r, i)).collect();

    let dedup = pareto_dedup_cells(n, ctx.active_cells);
    let ov_d = (max_odd_le(n) as u128).pow(r_hi as u32);
    let ov_spec = (r_hi, n, ov_d, n - 1 - r_hi);

    let mut rpp_table: Vec<QuarticRppN3Entry> = Vec::new();
    let mut rpp_fj_table: Vec<BigRat> = Vec::new();
    let mut ign_rpp_cache: HashMap<(usize, usize), (BigRat, usize)> = HashMap::new();
    let mut aniso_rpp_cache: HashMap<(usize, usize, Option<i32>, Vec<BigRat>), (BigRat, usize)> = HashMap::new();

    let (s_cut_head, wf_cut_head) = ge_list
        .first()
        .map(|(a, b)| (*a, b.clone()))
        .unwrap_or((0, BigRat::zero()));
    let half = BigRat::half();
    let five = BigRat::from_int(5);
    let four = BigRat::from_int(4);

    let mut get_ign_rpp = |j: usize,
                           s_max: usize,
                           rpp_table: &mut Vec<QuarticRppN3Entry>,
                           rpp_fj_table: &mut Vec<BigRat>,
                           rpp_sc: &mut RppSubCache|
     -> (BigRat, usize) {
        let s_cap = (j - 1).min(s_max);
        let key = (j, s_cap);
        if let Some(v) = ign_rpp_cache.get(&key) {
            return v.clone();
        }
        let r_den = if w_lo >= &half && w_hi <= &five && j <= 3 { 100_000 } else { 10_000 };
        let sc_key = (j, s_cap, w_lo.clone(), w_hi.clone(), s_cut_head, wf_cut_head.clone(), r_den);
        let (r_rad, rows) = if let Some(v) = rpp_sc.ign_b.get(&sc_key) {
            v.clone()
        } else {
            let v = synthesize_rpp_level_tang_bounded(n, j, s_cap, s_cut_head, w_lo, w_hi, &wf_cut_head, r_den);
            rpp_sc.ign_b.insert(sc_key, v.clone());
            v
        };
        let ent_smax = if s_cap == j - 1 { n } else { s_cap };
        let idx = rpp_table.len();
        let fj = four.mul(&r_rad.sq());
        rpp_table.push(QuarticRppN3Entry::Ign(QuarticRppEntryIgnition {
            j,
            s_max: ent_smax,
            r_rad: r_rad.clone(),
            rows,
        }));
        rpp_fj_table.push(fj);
        ign_rpp_cache.insert(key, (r_rad.clone(), idx));
        (r_rad, idx)
    };

    let mut get_rpp_entry = |j: usize,
                             s_max: usize,
                             prev_fs: &[BigRat],
                             k_t3w_req: Option<i32>,
                             rpp_table: &mut Vec<QuarticRppN3Entry>,
                             rpp_fj_table: &mut Vec<BigRat>,
                             rpp_sc: &mut RppSubCache|
     -> (BigRat, usize) {
        let pf_floor: Vec<BigRat> = prev_fs
            .iter()
            .take(j.saturating_sub(1))
            .map(|x| x.floor_sig(ctx.opts.prefix_sig))
            .collect();
        let key = (j, s_max, k_t3w_req, pf_floor.clone());
        if let Some(v) = aniso_rpp_cache.get(&key) {
            return v.clone();
        }
        let (fj, ent) = synthesize_rpp_n3_entry(
            n, j, s_max, w_lo, w_hi, ge_list, &pf_floor, k_t3w_req, ctx.opts.rpp_steps, rpp_sc,
        );
        let idx = rpp_table.len();
        rpp_table.push(ent);
        rpp_fj_table.push(fj.clone());
        aniso_rpp_cache.insert(key, (fj.clone(), idx));
        (fj, idx)
    };

    let max_j = n - 1 - *ranks.iter().min().unwrap();
    let rps_f = compute_rpp_per_s_f(n, max_j, w_lo.to_f64(), w_hi.to_f64(), s_cut_head, wf_cut_head.to_f64());

    let est_b_s1_ign = |r: usize, s_max: usize, d_cell: u128| -> f64 {
        let m_rk = n - 1 - r;
        let fcap_f: Vec<f64> = (1..=m_rk)
            .map(|j| {
                let lim = (j - 1).min(s_max);
                let mr = rps_f[j][..=lim].iter().cloned().fold(f64::INFINITY, f64::min);
                4.0 * mr * mr
            })
            .collect();
        let lp = eval_pooling_log_plast_mode(&fcap_f, true, true);
        let h_val = &hw_table[hw_idx_by_r[&r]].h_val;
        0.5 * (n as f64) * ((d_cell as f64).ln() - h_val.log_abs_f64() - lp)
    };

    let mut solve_cell_n3 = |r: usize,
                             a: usize,
                             d_cell: u128,
                             s_max: usize,
                             max_rounds: usize,
                             rpp_table: &mut Vec<QuarticRppN3Entry>,
                             rpp_fj_table: &mut Vec<BigRat>,
                             rpp_sc: &mut RppSubCache,
                             s2_cache: &mut Stage2Cache|
     -> Option<QuarticCellChainN3Cert> {
        let m = n - 1 - r;
        let hw_idx = hw_idx_by_r[&r];
        let h_val = hw_table[hw_idx].h_val.clone();
        let mut r_rad_ign = vec![BigRat::zero(); m + 1];
        let mut rpp_idx_ign = vec![0usize; m + 1];
        for j in 1..=m {
            let (rr, ridx) = get_ign_rpp(j, s_max, rpp_table, rpp_fj_table, rpp_sc);
            r_rad_ign[j] = rr;
            rpp_idx_ign[j] = ridx;
        }

        // 1. Fast .ign primary path (using vor2dCert16N3 + unconditional Edmonds + Sharp Boost + Branch-Coupled!)
        if est_b_s1_ign(r, s_max, d_cell) <= ctx.b_scen.to_f64() + 0.15 {
            // Try fast stock-ign first when uncut (cheapest & cleanest)
            if tail_le_ctx.is_none() && ge_list.is_empty() {
                if let Some(c_ign) = synthesize_cell_chain_ign(
                    n, r, s_max, d_cell, hw_idx, &h_val, w_lo, w_hi, &r_rad_ign, &rpp_idx_ign,
                    ctx.b_scen, ctx.b_round, ctx.n_q, ctx.d_base, ctx.facs, ctx.pdd_losses,
                    max_rounds, ctx.b_prior, ctx.subset_dmax, s2_cache,
                ) {
                    return Some(wrap_ign_cell_to_n3(c_ign));
                }
            }
            // Try upgraded N3 .ign path (vor2dCert16N3 + unconditional Edmonds + Sharp Boost + Branch-Coupled + TailLeCoupled!)
            let mode_order = if !ctx.is_final {
                [PoolMode::Vor2D, PoolMode::Hkz3]
            } else {
                [PoolMode::Hkz3, PoolMode::Vor2D]
            };
            for mode_try in mode_order {
                if let Some(c_n3) = synthesize_cell_chain_n3_ign(
                    mode_try,
                    n,
                    r,
                    a,
                    s_max,
                    d_cell,
                    hw_idx,
                    &h_val,
                    w_lo,
                    w_hi,
                    &r_rad_ign,
                    &rpp_idx_ign,
                    ctx.b_prior,
                    ctx.b_scen,
                    ctx.b_round,
                    ctx.n_q,
                    ctx.d_base,
                    ctx.facs,
                    ctx.pdd_losses,
                    ctx.subset_dmax,
                    tail_le_ctx,
                    ge_list,
                    max_rounds.max(if !ctx.is_final { 12 } else { 4 }),
                    extended_budget,
                    s2_cache,
                ) {
                    return Some(c_n3);
                }
            }
        }

        // For Boost rounds (!ctx.is_final), if .ign path failed and extended_budget is false,
        // stop here so WTailLayerN3 cascade can kick in cleanly; if extended_budget or is_final,
        // fall through to full .anisoN3 HKZ-3 solver!
        if !ctx.is_final && !extended_budget {
            return None;
        }

        // 2. Full Wave N3 .anisoN3 HKZ-3 + aniso3 + multi-level prefix coupling + Boost/N2 fusion!
        let x_val = BigRat::from_int((4 * n * n) as i128)
            .mul(&BigRat::from_int(d_cell as i128))
            .div(&h_val)
            .ceil_sig(7);
        let fs0: Vec<BigRat> = (1..=m).map(|j| stage0_fj_q(n, j)).collect();
        let mode = PoolMode::Hkz3;
        let st0 = build_stage_row_mode(mode, n, r, d_cell, &x_val, &fs0, None, true)?;
        let mut b_cur = ctx.b_prior.map_or(st0.b_stage.clone(), |bp| bp.clone().min(st0.b_stage.clone()));
        if &st0.b_stage <= ctx.b_scen {
            return Some(QuarticCellChainN3Cert {
                mode,
                r,
                a,
                d_cell,
                s_max,
                hw_idx,
                init_stage: st0,
                rounds: Vec::new(),
                steps: Vec::new(),
            });
        }
        let fcap_ign: Vec<BigRat> = (1..=m).map(|j| four.mul(&r_rad_ign[j].sq())).collect();
        let st_ign_top = build_stage_row_mode(mode, n, r, d_cell, &x_val, &fcap_ign, None, true);
        let f0_f: Vec<f64> = fs0.iter().map(|v| v.to_f64()).collect();
        let fcap_ign_f: Vec<f64> = fcap_ign.iter().map(|v| v.to_f64()).collect();
        let log_nq_f = ctx.n_q.log_f64();
        let log_d_base = (ctx.d_base as f64).ln();

        let mut run_one_n3_round = |b_cur_in: &BigRat,
                                    b_goal_in: &BigRat,
                                    b_low_in: &BigRat,
                                    rpp_table: &mut Vec<QuarticRppN3Entry>,
                                    rpp_fj_table: &mut Vec<BigRat>,
                                    rpp_sc: &mut RppSubCache,
                                    s2_cache: &mut Stage2Cache|
         -> (Vec<QuarticStageStepN3>, QuarticStageRow, bool) {
            let mut curr = st0.clone();
            let mut steps: Vec<QuarticStageStepN3> = Vec::new();

            // Phase 2A: Warm-start with .ign steps when no tail_le_ctx / ge_list
            if tail_le_ctx.is_none() && ge_list.is_empty() {
                if let Some(ref st_top) = st_ign_top {
                    if st_top.b_stage < st0.b_stage.sub(&BigRat::one()) {
                        let (_, ba_nolad) = float_ign_round_closes(
                            mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                            b_cur_in.to_f64(), b_low_in.to_f64(), log_nq_f, log_d_base,
                            ctx.pdd_losses, ctx.subset_dmax, 0.02, false, s2_cache,
                        );
                        let (_, ba_lad) = float_ign_round_closes(
                            mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                            b_cur_in.to_f64(), b_low_in.to_f64(), log_nq_f, log_d_base,
                            ctx.pdd_losses, ctx.subset_dmax, 0.02, true, s2_cache,
                        );
                        let mut ign_steps = None;
                        for add_q in [BigRat::half(), BigRat::from_int(4), BigRat::from_int(12), BigRat::from_int(30)] {
                            let b_ign_goal = b_goal_in.clone().max(st_top.b_stage.add(&add_q));
                            if b_ign_goal >= st0.b_stage {
                                continue;
                            }
                            let pl_chosen = if ba_nolad <= b_ign_goal.to_f64() + 0.05 {
                                false
                            } else if ba_lad <= b_ign_goal.to_f64() + 0.05 {
                                true
                            } else {
                                continue;
                            };
                            ign_steps = synthesize_round_steps_rational(
                                mode, n, r, d_cell, s_max, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                                &rpp_idx_ign, b_cur_in, &b_ign_goal, b_low_in, ctx.n_q, ctx.d_base,
                                ctx.facs, ctx.pdd_losses, pl_chosen, ctx.subset_dmax, s2_cache,
                            );
                            if ign_steps.is_some() {
                                break;
                            }
                        }
                        if let Some(ists) = ign_steps {
                            let wrapped = wrap_ign_steps_to_n3(ists);
                            if let Some(last) = wrapped.last() {
                                curr = last.next.clone();
                            }
                            steps.extend(wrapped);
                            if &curr.b_stage <= b_goal_in {
                                return (steps, curr, true);
                            }
                        }
                    }
                }
            }

            // Phase 2B: .anisoN3 HKZ-3 lift + Boost/N2 Fusion steps
            let n3_step_iters = if extended_budget {
                if steps.is_empty() { 24 } else { 12 }
            } else if steps.is_empty() {
                14
            } else {
                6
            };
            let n3_stall_thresh = if extended_budget { 0.003 } else { 0.01 };

            for _ in 0..n3_step_iters {
                let p_prev = curr.row.ps_nat[m - 1].clone();
                let b0 = b_cur_in.clone().min(curr.b_stage.clone());
                let prev_fs_t = curr.row.fs.clone();
                let mut next_fs = curr.row.fs.clone();
                let mut advances = Vec::new();
                let mut progressed = false;

                for j_idx in 0..m {
                    let j = j_idx + 1;
                    let f_prev = &curr.row.fs[j_idx];
                    let k_max = if s_max < j { n - j - 1 } else { n - j };
                    let mut k_req: Option<i32> = None;
                    let mut chosen_f = None;
                    let mut chosen_s2 = None;
                    let mut chosen_rpp_idx = 0usize;

                    for _k_try in 0..4 {
                        let (f_cand, rpp_idx) = get_rpp_entry(j, s_max, &prev_fs_t, k_req, rpp_table, rpp_fj_table, rpp_sc);
                        if &f_cand <= f_prev {
                            break;
                        }
                        let r_t3w_sq = match &rpp_table[rpp_idx] {
                            QuarticRppN3Entry::AnisoN3 { r_t3w_sq, .. } => r_t3w_sq.clone(),
                            QuarticRppN3Entry::N2(QuarticRppN2Entry::AnisoFull { r_t3w_sq, .. }) => r_t3w_sq.clone(),
                            _ => BigRat::zero(),
                        };

                        let try_fj = |f_val: &BigRat,
                                      rpp_table: &[QuarticRppN3Entry],
                                      s2_cache: &mut Stage2Cache|
                         -> (Option<Vec<(usize, QuarticStage2WitnessFused)>>, Option<usize>, usize) {
                            let (use_rpp_idx, rt_sq_use, is_ign_rpp) = if f_val <= &fcap_ign[j_idx] {
                                (rpp_idx_ign[j], BigRat::zero(), true)
                            } else {
                                if !check_rpp_n3_entry_fj_bound(&rpp_table[rpp_idx], f_val, &prev_fs_t) {
                                    return (None, None, rpp_idx);
                                }
                                (
                                    rpp_idx,
                                    r_t3w_sq.clone(),
                                    matches!(rpp_table[rpp_idx], QuarticRppN3Entry::Ign(_)),
                                )
                            };
                            let eff_fj = f_val.clone().max(four.mul(&rt_sq_use));
                            let allow_rho = &eff_fj <= f_val;
                            let mut s2_certs = Vec::new();
                            for k_sz in (2..=k_max).rev() {
                                if check_t3w_fj_closed(n as i32, k_sz as i32, &eff_fj) {
                                    continue;
                                }
                                match synthesize_stage2_witness_n3(
                                    mode, n, k_sz, r, m, j, d_cell, &p_prev, w_lo, w_hi, f_val, &b0,
                                    b_low_in, ctx.n_q, ctx.facs, tail_le_ctx, ge_list, ctx.subset_dmax,
                                    is_ign_rpp, allow_rho, s2_cache,
                                ) {
                                    Some(wc) => s2_certs.push((k_sz, wc)),
                                    None => return (None, Some(k_sz), use_rpp_idx),
                                }
                            }
                            s2_certs.reverse();
                            (Some(s2_certs), None, use_rpp_idx)
                        };

                        let f_full = BigRat::from_i128((f_cand.to_f64() * 1_000_000.0).floor() as i128, 1_000_000);
                        if &f_full <= f_prev {
                            break;
                        }
                        let (s2_res, k_fail, use_idx) = try_fj(&f_full, rpp_table, s2_cache);
                        if let Some(s2) = s2_res {
                            chosen_f = Some(f_full);
                            chosen_s2 = Some(s2);
                            chosen_rpp_idx = use_idx;
                            break;
                        }
                        if let Some(kf) = k_fail {
                            if check_t3w_fj_closed(n as i32, kf as i32, &f_full) {
                                if k_req.is_none()
                                    && !check_t3w_fj_closed(n as i32, 2, &f_full.clone().max(four.mul(&r_t3w_sq)))
                                {
                                    k_req = Some(2);
                                    continue;
                                }
                                if k_req.map_or(true, |kr| (kf as i32) > kr) {
                                    k_req = Some(kf as i32);
                                    continue;
                                }
                            }
                        }
                        let f_ign_q = BigRat::from_i128((fcap_ign[j_idx].to_f64() * 1_000_000.0).floor() as i128, 1_000_000);
                        if f_prev < &f_ign_q && f_ign_q < f_full {
                            let (s2_ign, _, use_ign) = try_fj(&f_ign_q, rpp_table, s2_cache);
                            if let Some(s2) = s2_ign {
                                chosen_f = Some(f_ign_q);
                                chosen_s2 = Some(s2);
                                chosen_rpp_idx = use_ign;
                                break;
                            }
                        }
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
                            let (s2_mid, _, use_mid) = try_fj(&cand_q, rpp_table, s2_cache);
                            if let Some(s2) = s2_mid {
                                chosen_f = Some(cand_q);
                                chosen_s2 = Some(s2);
                                chosen_rpp_idx = use_mid;
                                break;
                            }
                        }
                        if chosen_f.is_none() && f_prev < &f_ign_q {
                            let hi_ign_f = f_ign_q.to_f64();
                            for &alpha in &[0.75_f64, 0.50, 0.25, 0.12, 0.05] {
                                let cand_f = if lo_f > 0.0 {
                                    lo_f.powf(1.0 - alpha) * hi_ign_f.powf(alpha)
                                } else {
                                    lo_f + alpha * (hi_ign_f - lo_f)
                                };
                                let cand_q = BigRat::from_i128((cand_f * 1_000_000.0).floor() as i128, 1_000_000);
                                if &cand_q <= f_prev || cand_q >= f_ign_q {
                                    continue;
                                }
                                let (s2_mid, _, use_mid) = try_fj(&cand_q, rpp_table, s2_cache);
                                if let Some(s2) = s2_mid {
                                    chosen_f = Some(cand_q);
                                    chosen_s2 = Some(s2);
                                    chosen_rpp_idx = use_mid;
                                    break;
                                }
                            }
                        }
                        break;
                    }

                    if let (Some(cf), Some(cs2)) = (chosen_f, chosen_s2) {
                        next_fs[j_idx] = cf;
                        advances.push(QuarticLevelAdvanceN3 {
                            j_idx,
                            rpp_idx: chosen_rpp_idx,
                            s2_certs: cs2,
                        });
                        progressed = true;
                    }
                }

                if !progressed {
                    break;
                }
                let st_next = match build_stage_row_mode(mode, n, r, d_cell, &x_val, &next_fs, Some(b_goal_in), true) {
                    Some(s) => s,
                    None => break,
                };
                steps.push(QuarticStageStepN3 {
                    next: st_next.clone(),
                    advances,
                });
                let prev_b = curr.b_stage.clone();
                curr = st_next;
                if &curr.b_stage <= b_goal_in {
                    return (steps, curr, true);
                }
                if prev_b.sub(&curr.b_stage).to_f64() < n3_stall_thresh {
                    break;
                }
            }
            (steps, curr, false)
        };

        // Direct .anisoN3 jump FIRST
        let (d_steps, d_curr, d_ok) = run_one_n3_round(&b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache);
        if d_ok {
            return Some(QuarticCellChainN3Cert {
                mode,
                r,
                a,
                d_cell,
                s_max,
                hw_idx,
                init_stage: st0,
                rounds: Vec::new(),
                steps: d_steps,
            });
        }
        let mut last_reached = d_curr.b_stage;

        // Fallback: adaptive pre-stepping
        let mut rounds: Vec<QuarticLadderRoundN3> = Vec::new();
        if let Some(ref st_top) = st_ign_top {
            if tail_le_ctx.is_none() && ge_list.is_empty() && st_top.b_stage < b_cur.sub(&BigRat::from_i128(3, 2)) {
                let mut cur_bp = b_cur.clone();
                for _ in 0..10 {
                    let (_, ba_v) = float_ign_round_closes(
                        mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                        cur_bp.to_f64(), cur_bp.to_f64() - 10.0, log_nq_f, log_d_base,
                        ctx.pdd_losses, ctx.subset_dmax, 0.02, true, s2_cache,
                    );
                    let b_mid_f = (ba_v + 0.15).max(ctx.b_scen.to_f64() + 0.05);
                    if b_mid_f >= cur_bp.to_f64() - 0.15 {
                        break;
                    }
                    let b_mid = BigRat::from_f64_ceil(b_mid_f, 10);
                    let mut ps = synthesize_round_steps_rational(
                        mode, n, r, d_cell, s_max, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                        &rpp_idx_ign, &cur_bp, &b_mid, &b_mid, ctx.n_q, ctx.d_base,
                        ctx.facs, ctx.pdd_losses, false, ctx.subset_dmax, s2_cache,
                    );
                    if ps.is_none() {
                        ps = synthesize_round_steps_rational(
                            mode, n, r, d_cell, s_max, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                            &rpp_idx_ign, &cur_bp, &b_mid, &b_mid, ctx.n_q, ctx.d_base,
                            ctx.facs, ctx.pdd_losses, true, ctx.subset_dmax, s2_cache,
                        );
                    }
                    let ps = match ps {
                        Some(v) => v,
                        None => break,
                    };
                    let b_act = b_mid.clone();
                    rounds.push(QuarticLadderRoundN3 {
                        b_mid: b_act.clone(),
                        steps: wrap_ign_steps_to_n3(ps),
                    });
                    cur_bp = cur_bp.min(b_act);
                    if cur_bp <= st_top.b_stage.add(&BigRat::half()) {
                        break;
                    }
                }
                if !rounds.is_empty() {
                    b_cur = cur_bp;
                    let (f_steps, f_curr, f_ok) = run_one_n3_round(&b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache);
                    if f_ok {
                        return Some(QuarticCellChainN3Cert {
                            mode,
                            r,
                            a,
                            d_cell,
                            s_max,
                            hw_idx,
                            init_stage: st0,
                            rounds,
                            steps: f_steps,
                        });
                    }
                    last_reached = f_curr.b_stage;
                }
            }
        }

        let max_aniso_rounds = if extended_budget { 8 } else { 4 };
        for _ in 0..max_aniso_rounds {
            if last_reached >= b_cur.sub(&BigRat::from_i128(1, 20)) {
                break;
            }
            let b_mid = BigRat::from_f64_ceil(last_reached.to_f64() + 0.05, 10).max(ctx.b_scen.clone());
            if b_mid >= b_cur {
                break;
            }
            let (m_steps, _m_curr, m_ok) = run_one_n3_round(&b_cur, &b_mid, &b_mid, rpp_table, rpp_fj_table, rpp_sc, s2_cache);
            if !m_ok {
                break;
            }
            rounds.push(QuarticLadderRoundN3 {
                b_mid: b_mid.clone(),
                steps: m_steps,
            });
            b_cur = b_cur.min(b_mid);
            let (f_steps, f_curr, f_ok) = run_one_n3_round(&b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache);
            if f_ok {
                return Some(QuarticCellChainN3Cert {
                    mode,
                    r,
                    a,
                    d_cell,
                    s_max,
                    hw_idx,
                    init_stage: st0,
                    rounds,
                    steps: f_steps,
                });
            }
            last_reached = f_curr.b_stage;
        }
        if std::env::var("LR_SYNTH_DEBUG").is_ok() {
            eprintln!(
                "    [dbg n3 cell] r={} a={} d={} s_max={} w=[{:.3},{:.3}] tl={:?} ge={} last_reached={:.3} goal={:.3}",
                r, a, d_cell, s_max, w_lo.to_f64(), w_hi.to_f64(),
                tail_le_ctx.map(|(s, w)| (s, w.to_f64())), ge_list.len(),
                last_reached.to_f64(), ctx.b_scen.to_f64()
            );
        }
        None
    };

    // Greedy same-rank Pareto cell merging (wide first, fallback to 1.35/spread-2 then singletons)
    let mut by_r: BTreeMap<usize, Vec<(usize, u128)>> = BTreeMap::new();
    for (r, sm, dc) in dedup {
        by_r.entry(r).or_default().push((sm, dc));
    }
    let b_limit = ctx.b_scen.to_f64() - 0.35;
    let mut grouped_specs: Vec<(usize, usize, u128, Vec<(usize, u128)>)> = Vec::new();
    for (r, mut pts) in by_r {
        pts.sort_by_key(|x| x.0);
        for (sm_m, dc_m, grp) in group_same_rank_cells(
            &pts,
            WIDE_MERGE_CAP_RATIO,
            WIDE_MERGE_SM_SPREAD,
            b_limit,
            |sm, dc| est_b_s1_ign(r, sm, dc),
        ) {
            grouped_specs.push((r, sm_m, dc_m, grp));
        }
    }
    grouped_specs.sort_by_key(|g| (if g.0 == 5 || g.0 == 6 { 0usize } else { 1 }, g.0, std::cmp::Reverse(g.2)));

    let dbg = std::env::var("LR_SYNTH_DEBUG").is_ok() || std::env::var("N2_DEBUG").is_ok();
    let mut cells_out = Vec::new();
    for (r, sm_m, dc_m, grp) in grouped_specs {
        let t_c = Instant::now();
        let ok = solve_merged_group_with_fallback(
            sm_m,
            dc_m,
            &grp,
            b_limit,
            0,
            |sm, dc| est_b_s1_ign(r, sm, dc),
            |sm, dc, max_rds| {
                solve_cell_n3(
                    r,
                    n - sm,
                    dc,
                    sm,
                    max_rds,
                    &mut rpp_table,
                    &mut rpp_fj_table,
                    rpp_sc,
                    s2_cache,
                )
            },
            |c| c.rounds.len(),
            &mut cells_out,
        );
        if ok {
            if dbg {
                eprintln!(
                    "  [dbg n3] OK group r={} a={} d={} s_max={} n_grp={} dt={:.2}s",
                    r,
                    n - sm_m,
                    dc_m,
                    sm_m,
                    grp.len(),
                    t_c.elapsed().as_secs_f64()
                );
            }
        } else {
            if dbg {
                eprintln!(
                    "  [dbg n3] FAIL group r={} a={} d={} s_max={} n_grp={} dt={:.2}s",
                    r,
                    n - sm_m,
                    dc_m,
                    sm_m,
                    grp.len(),
                    t_c.elapsed().as_secs_f64()
                );
            }
            return None;
        }
    }
    let mut ov_cell = match solve_cell_n3(
        ov_spec.0,
        ov_spec.1,
        ov_spec.2,
        ov_spec.3,
        14,
        &mut rpp_table,
        &mut rpp_fj_table,
        rpp_sc,
        s2_cache,
    ) {
        Some(c) => c,
        None => {
            if dbg {
                eprintln!(
                    "  [dbg n3] FAIL ov_cell r={} a={} d={} s_max={}",
                    ov_spec.0, ov_spec.1, ov_spec.2, ov_spec.3
                );
            }
            return None;
        }
    };

    // Prune unused rpp_table entries & remap
    let mut used = BTreeSet::new();
    for c in cells_out.iter().chain(std::iter::once(&ov_cell)) {
        for rd in &c.rounds {
            for st in &rd.steps {
                for adv in &st.advances {
                    used.insert(adv.rpp_idx);
                }
            }
        }
        for st in &c.steps {
            for adv in &st.advances {
                used.insert(adv.rpp_idx);
            }
        }
    }
    let sorted_used: Vec<usize> = used.into_iter().collect();
    let remap: HashMap<usize, usize> = sorted_used.iter().enumerate().map(|(ni, &oi)| (oi, ni)).collect();
    let pruned_rpp: Vec<QuarticRppN3Entry> = sorted_used.iter().map(|&i| rpp_table[i].clone()).collect();
    for c in cells_out.iter_mut().chain(std::iter::once(&mut ov_cell)) {
        for rd in &mut c.rounds {
            for st in &mut rd.steps {
                for adv in &mut st.advances {
                    adv.rpp_idx = remap[&adv.rpp_idx];
                }
            }
        }
        for st in &mut c.steps {
            for adv in &mut st.advances {
                adv.rpp_idx = remap[&adv.rpp_idx];
            }
        }
    }

    Some(WIntervalChainN3 {
        lo: w_lo.clone(),
        hi: w_hi.clone(),
        hw_table,
        rpp_table: pruned_rpp,
        cells: cells_out,
        overflow_cell: ov_cell,
    })
}

#[allow(clippy::too_many_arguments)]
fn solve_interval_with_bisect_n3(
    ctx: &RoundContext<'_>,
    w_lo: &BigRat,
    w_hi: &BigRat,
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    depth: usize,
    max_depth: usize,
    rpp_sc: &mut RppSubCache,
    s2_cache: &mut Stage2Cache,
    failed_memo: &mut HashSet<FailedIntervalKey>,
    extended_budget: bool,
) -> Option<Vec<WIntervalChainN3>> {
    let fkey: FailedIntervalKey = (
        w_lo.clone(),
        w_hi.clone(),
        tail_le_ctx.map(|(s, w)| (s, w.clone())),
        ge_list.to_vec(),
        extended_budget,
    );
    if failed_memo.contains(&fkey) {
        return None;
    }
    if let Some(iv) = solve_interval_n3(ctx, w_lo, w_hi, tail_le_ctx, ge_list, rpp_sc, s2_cache, extended_budget) {
        return Some(vec![iv]);
    }
    if depth >= max_depth {
        failed_memo.insert(fkey);
        return None;
    }
    let mid = w_lo.add(w_hi).div(&BigRat::from_int(2));
    let left = solve_interval_with_bisect_n3(
        ctx, w_lo, &mid, tail_le_ctx, ge_list, depth + 1, max_depth, rpp_sc, s2_cache, failed_memo, extended_budget,
    );
    let left = match left {
        Some(v) => v,
        None => {
            failed_memo.insert(fkey);
            return None;
        }
    };
    let right = solve_interval_with_bisect_n3(
        ctx, &mid, w_hi, tail_le_ctx, ge_list, depth + 1, max_depth, rpp_sc, s2_cache, failed_memo, extended_budget,
    );
    match right {
        Some(mut rv) => {
            let mut out = left;
            out.append(&mut rv);
            Some(out)
        }
        None => {
            failed_memo.insert(fkey);
            None
        }
    }
}

fn solve_region_worker_n3(
    ctx: &RoundContext<'_>,
    reg_lo: &BigRat,
    reg_hi: &BigRat,
) -> Result<SolvedRegion, String> {
    let t_reg = Instant::now();
    let mut rpp_sc = RppSubCache::default();
    let mut s2_cache = Stage2Cache::default();
    let mut failed_memo: HashSet<FailedIntervalKey> = HashSet::new();

    let mut try_region = |ext: bool, md: usize| -> Option<SolvedRegion> {
        let tag = match (ext, md) {
            (false, _) => "",
            (true, 0) => " (ext)",
            (true, 1) => " (ext+md1)",
            (true, _) => " (ext+md2)",
        };

        // 1. Try uncut Wave N3 region first (works for BOTH Boost and Final rounds!)
        let uncut_md = if !ctx.is_final { md.max(1) } else { 0 };
        if let Some(ivs) = solve_interval_with_bisect_n3(
            ctx, reg_lo, reg_hi, None, &[], 0, uncut_md, &mut rpp_sc, &mut s2_cache, &mut failed_memo, ext,
        ) {
            eprintln!(
                "    [reg {:.3}..{:.3}] n3 ok{} layers=1 ivs={} dt={:.2}s",
                reg_lo.to_f64(),
                reg_hi.to_f64(),
                tag,
                ivs.len(),
                t_reg.elapsed().as_secs_f64()
            );
            return Some(SolvedRegion::N3(WRegionN3 {
                lo: reg_lo.clone(),
                hi: reg_hi.clone(),
                layers: vec![WTailLayerN3 {
                    s_cut: 0,
                    w_cut: BigRat::zero(),
                    close_tail_le: false,
                    chains: ivs,
                }],
            }));
        }

        // 2. Bottom-up telescoping WTailLayerN3 cascade (fused for BOTH Boost & Final rounds!)
        let p1e5 = BigRat::from_i128(1, 100_000);
        let try_cascade = |rpp_sc: &mut RppSubCache,
                           s2_cache: &mut Stage2Cache,
                           failed_memo: &mut HashSet<FailedIntervalKey>,
                           cuts_to_try: &[(usize, BigRat)]|
         -> Option<SolvedRegion> {
            let mut layers: Vec<WTailLayerN3> = Vec::new();
            let mut ge_accum: Vec<(usize, BigRat)> = Vec::new();
            for (c_idx, (s_t, w_cut)) in cuts_to_try.iter().enumerate() {
                let eff_hi = reg_hi.clone().min(BigRat::from_i128(*s_t as i128, 2).add(w_cut));
                if &eff_hi < reg_lo {
                    continue;
                }
                let le_ivs = match solve_interval_with_bisect_n3(
                    ctx, reg_lo, &eff_hi, Some((*s_t, w_cut)), &ge_accum, 0, md, rpp_sc, s2_cache, failed_memo, ext,
                ) {
                    Some(v) => v,
                    None => continue,
                };
                layers.push(WTailLayerN3 {
                    s_cut: *s_t,
                    w_cut: w_cut.clone(),
                    close_tail_le: true,
                    chains: le_ivs,
                });
                ge_accum.insert(0, (*s_t, w_cut.clone()));
                if *s_t <= 3 || w_cut >= &p1e5 || c_idx + 1 == cuts_to_try.len() {
                    if let Some(term_ivs) = solve_interval_with_bisect_n3(
                        ctx, reg_lo, reg_hi, None, &ge_accum, 0, md, rpp_sc, s2_cache, failed_memo, ext,
                    ) {
                        layers.push(WTailLayerN3 {
                            s_cut: 0,
                            w_cut: BigRat::zero(),
                            close_tail_le: false,
                            chains: term_ivs,
                        });
                        eprintln!(
                            "    [reg {:.3}..{:.3}] n3 ok{} layers={} dt={:.2}s",
                            reg_lo.to_f64(),
                            reg_hi.to_f64(),
                            tag,
                            layers.len(),
                            t_reg.elapsed().as_secs_f64()
                        );
                        return Some(SolvedRegion::N3(WRegionN3 {
                            lo: reg_lo.clone(),
                            hi: reg_hi.clone(),
                            layers,
                        }));
                    }
                }
            }
            None
        };

        if !ctx.opts.stage1_ge.is_empty() {
            if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &ctx.opts.stage1_ge) {
                return Some(res);
            }
        }
        if reg_lo <= &BigRat::from_i128(21, 10) {
            let mut cuts = low_w_s2_cascade();
            cuts.extend(ctx.opts.stage1_ge.iter().cloned());
            if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &cuts) {
                return Some(res);
            }
            if reg_lo <= &BigRat::from_i128(3, 2) {
                let mut dense_cuts = low_w_s2_cascade_dense();
                dense_cuts.extend(ctx.opts.stage1_ge.iter().cloned());
                if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &dense_cuts) {
                    return Some(res);
                }
            }
        }

        // 3. Last resort: uncut bisect (at least 1 level; up to md in extended budget)
        if let Some(ivs2) = solve_interval_with_bisect_n3(
            ctx, reg_lo, reg_hi, None, &[], 0, md.max(1), &mut rpp_sc, &mut s2_cache, &mut failed_memo, ext,
        ) {
            eprintln!(
                "    [reg {:.3}..{:.3}] n3 ok{} layers=1 ivs={} dt={:.2}s",
                reg_lo.to_f64(),
                reg_hi.to_f64(),
                tag,
                ivs2.len(),
                t_reg.elapsed().as_secs_f64()
            );
            return Some(SolvedRegion::N3(WRegionN3 {
                lo: reg_lo.clone(),
                hi: reg_hi.clone(),
                layers: vec![WTailLayerN3 {
                    s_cut: 0,
                    w_cut: BigRat::zero(),
                    close_tail_le: false,
                    chains: ivs2,
                }],
            }));
        }
        None
    };

    if let Some(res) = try_region(false, 0) {
        return Ok(res);
    }
    eprintln!(
        "    [reg {:.3}..{:.3}] n3 default failed (final={}, B={:.2}); retrying extended budget",
        reg_lo.to_f64(),
        reg_hi.to_f64(),
        ctx.is_final,
        ctx.b_round.to_f64()
    );
    if let Some(res) = try_region(true, 0) {
        return Ok(res);
    }
    if let Some(res) = try_region(true, 1) {
        return Ok(res);
    }
    if let Some(res) = try_region(true, 2) {
        return Ok(res);
    }
    Err(format!(
        "Failed to close N3 region [{}, {}] at n={} B={} (bPrior={:?})",
        reg_lo, reg_hi, ctx.n, ctx.b_round, ctx.b_prior
    ))
}

// ============================================================================
// 2c. Wave N3-W2 Deep Solver (`QuarticN3DeepKernel` — fast-path-first fallback to tag 3 `.anisoN3Deep`)
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn solve_interval_n3_deep(
    ctx: &RoundContext<'_>,
    w_lo: &BigRat,
    w_hi: &BigRat,
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    rpp_sc: &mut RppSubCache,
    s2_cache: &mut Stage2Cache,
    extended_budget: bool,
) -> Option<WIntervalChainN3Deep> {
    let n = ctx.n;
    let r_hi = ctx.r_hi;
    let mut rank_set: BTreeSet<usize> = ctx.active_cells.iter().map(|&(r, _, _)| r).collect();
    rank_set.insert(r_hi);
    let ranks: Vec<usize> = rank_set.into_iter().collect();
    let hw_table = compute_best_hw_all_ranks_cached(n, &ranks, w_lo, w_hi, ctx.calc_table, tail_le_ctx, rpp_sc);
    let hw_idx_by_r: HashMap<usize, usize> = hw_table.iter().enumerate().map(|(i, e)| (e.r, i)).collect();

    let dedup = pareto_dedup_cells(n, ctx.active_cells);
    let ov_d = (max_odd_le(n) as u128).pow(r_hi as u32);
    let ov_spec = (r_hi, n, ov_d, n - 1 - r_hi);

    let mut rpp_table: Vec<QuarticRppN3DeepEntry> = Vec::new();
    let mut rpp_fj_table: Vec<BigRat> = Vec::new();
    let mut ign_rpp_cache: HashMap<(usize, usize), (BigRat, usize)> = HashMap::new();
    let mut aniso_n3_cache: HashMap<(usize, usize, Option<i32>, Vec<BigRat>), (BigRat, usize)> = HashMap::new();
    let mut aniso_deep_cache: HashMap<(usize, usize, Option<i32>, Vec<BigRat>), (BigRat, usize)> = HashMap::new();

    let (s_cut_head, wf_cut_head) = ge_list
        .first()
        .map(|(a, b)| (*a, b.clone()))
        .unwrap_or((0, BigRat::zero()));
    let half = BigRat::half();
    let five = BigRat::from_int(5);
    let four = BigRat::from_int(4);

    let mut get_ign_rpp = |j: usize,
                           s_max: usize,
                           rpp_table: &mut Vec<QuarticRppN3DeepEntry>,
                           rpp_fj_table: &mut Vec<BigRat>,
                           rpp_sc: &mut RppSubCache|
     -> (BigRat, usize) {
        let s_cap = (j - 1).min(s_max);
        let key = (j, s_cap);
        if let Some(v) = ign_rpp_cache.get(&key) {
            return v.clone();
        }
        let r_den = if w_lo >= &half && w_hi <= &five && j <= 3 { 100_000 } else { 10_000 };
        let sc_key = (j, s_cap, w_lo.clone(), w_hi.clone(), s_cut_head, wf_cut_head.clone(), r_den);
        let (r_rad, rows) = if let Some(v) = rpp_sc.ign_b.get(&sc_key) {
            v.clone()
        } else {
            let v = synthesize_rpp_level_tang_bounded(n, j, s_cap, s_cut_head, w_lo, w_hi, &wf_cut_head, r_den);
            rpp_sc.ign_b.insert(sc_key, v.clone());
            v
        };
        let ent_smax = if s_cap == j - 1 { n } else { s_cap };
        let idx = rpp_table.len();
        let fj = four.mul(&r_rad.sq());
        rpp_table.push(QuarticRppN3DeepEntry::N3(QuarticRppN3Entry::Ign(
            QuarticRppEntryIgnition {
                j,
                s_max: ent_smax,
                r_rad: r_rad.clone(),
                rows,
            },
        )));
        rpp_fj_table.push(fj);
        ign_rpp_cache.insert(key, (r_rad.clone(), idx));
        (r_rad, idx)
    };

    let mut get_rpp_entry = |use_deep: bool,
                             j: usize,
                             s_max: usize,
                             prev_fs: &[BigRat],
                             k_t3w_req: Option<i32>,
                             rpp_table: &mut Vec<QuarticRppN3DeepEntry>,
                             rpp_fj_table: &mut Vec<BigRat>,
                             rpp_sc: &mut RppSubCache|
     -> (BigRat, usize) {
        let pf_floor: Vec<BigRat> = prev_fs
            .iter()
            .take(j.saturating_sub(1))
            .map(|x| x.floor_sig(ctx.opts.prefix_sig))
            .collect();
        let key = (j, s_max, k_t3w_req, pf_floor.clone());
        if !use_deep {
            if let Some(v) = aniso_n3_cache.get(&key) {
                return v.clone();
            }
            let (fj, ent) = synthesize_rpp_n3_entry(
                n, j, s_max, w_lo, w_hi, ge_list, &pf_floor, k_t3w_req, ctx.opts.rpp_steps, rpp_sc,
            );
            let idx = rpp_table.len();
            rpp_table.push(QuarticRppN3DeepEntry::N3(ent));
            rpp_fj_table.push(fj.clone());
            aniso_n3_cache.insert(key, (fj.clone(), idx));
            (fj, idx)
        } else {
            if let Some(v) = aniso_deep_cache.get(&key) {
                return v.clone();
            }
            let (fj, ent) = synthesize_rpp_n3_deep_entry(
                n, j, s_max, w_lo, w_hi, ge_list, &pf_floor, k_t3w_req, ctx.opts.rpp_steps, rpp_sc,
            );
            let idx = rpp_table.len();
            rpp_table.push(ent);
            rpp_fj_table.push(fj.clone());
            aniso_deep_cache.insert(key, (fj.clone(), idx));
            (fj, idx)
        }
    };

    let max_j = n - 1 - *ranks.iter().min().unwrap();
    let rps_f = compute_rpp_per_s_f(n, max_j, w_lo.to_f64(), w_hi.to_f64(), s_cut_head, wf_cut_head.to_f64());

    let est_b_s1_ign = |r: usize, s_max: usize, d_cell: u128| -> f64 {
        let m_rk = n - 1 - r;
        let fcap_f: Vec<f64> = (1..=m_rk)
            .map(|j| {
                let lim = (j - 1).min(s_max);
                let mr = rps_f[j][..=lim].iter().cloned().fold(f64::INFINITY, f64::min);
                4.0 * mr * mr
            })
            .collect();
        let lp = eval_pooling_log_plast_mode(&fcap_f, true, true);
        let h_val = &hw_table[hw_idx_by_r[&r]].h_val;
        0.5 * (n as f64) * ((d_cell as f64).ln() - h_val.log_abs_f64() - lp)
    };

    let mut solve_cell_n3_deep = |r: usize,
                                  a: usize,
                                  d_cell: u128,
                                  s_max: usize,
                                  max_rounds: usize,
                                  rpp_table: &mut Vec<QuarticRppN3DeepEntry>,
                                  rpp_fj_table: &mut Vec<BigRat>,
                                  rpp_sc: &mut RppSubCache,
                                  s2_cache: &mut Stage2Cache|
     -> Option<QuarticCellChainN3Cert> {
        let m = n - 1 - r;
        let hw_idx = hw_idx_by_r[&r];
        let h_val = hw_table[hw_idx].h_val.clone();
        let mut r_rad_ign = vec![BigRat::zero(); m + 1];
        let mut rpp_idx_ign = vec![0usize; m + 1];
        for j in 1..=m {
            let (rr, ridx) = get_ign_rpp(j, s_max, rpp_table, rpp_fj_table, rpp_sc);
            r_rad_ign[j] = rr;
            rpp_idx_ign[j] = ridx;
        }

        // 1. Fast .ign primary path (tags 0)
        if est_b_s1_ign(r, s_max, d_cell) <= ctx.b_scen.to_f64() + 0.15 {
            if tail_le_ctx.is_none() && ge_list.is_empty() {
                if let Some(c_ign) = synthesize_cell_chain_ign(
                    n, r, s_max, d_cell, hw_idx, &h_val, w_lo, w_hi, &r_rad_ign, &rpp_idx_ign,
                    ctx.b_scen, ctx.b_round, ctx.n_q, ctx.d_base, ctx.facs, ctx.pdd_losses,
                    max_rounds, ctx.b_prior, ctx.subset_dmax, s2_cache,
                ) {
                    return Some(wrap_ign_cell_to_n3(c_ign));
                }
            }
            let mode_order = if !ctx.is_final {
                [PoolMode::Vor2D, PoolMode::Hkz3]
            } else {
                [PoolMode::Hkz3, PoolMode::Vor2D]
            };
            for mode_try in mode_order {
                if let Some(c_n3) = synthesize_cell_chain_n3_ign(
                    mode_try,
                    n,
                    r,
                    a,
                    s_max,
                    d_cell,
                    hw_idx,
                    &h_val,
                    w_lo,
                    w_hi,
                    &r_rad_ign,
                    &rpp_idx_ign,
                    ctx.b_prior,
                    ctx.b_scen,
                    ctx.b_round,
                    ctx.n_q,
                    ctx.d_base,
                    ctx.facs,
                    ctx.pdd_losses,
                    ctx.subset_dmax,
                    tail_le_ctx,
                    ge_list,
                    max_rounds.max(if !ctx.is_final { 12 } else { 4 }),
                    extended_budget,
                    s2_cache,
                ) {
                    return Some(c_n3);
                }
            }
        }

        if !ctx.is_final && !extended_budget {
            return None;
        }

        // 2. Fast-path-first: try QCert3 tags 0..2 (.anisoN3) FIRST; only fall back to tag 3
        // (.anisoN3Deep) if tags 0..2 do NOT close this cell!
        let x_val = BigRat::from_int((4 * n * n) as i128)
            .mul(&BigRat::from_int(d_cell as i128))
            .div(&h_val)
            .ceil_sig(7);
        let fs0: Vec<BigRat> = (1..=m).map(|j| stage0_fj_q(n, j)).collect();
        let mode = PoolMode::Hkz3;
        let st0 = build_stage_row_mode(mode, n, r, d_cell, &x_val, &fs0, None, true)?;
        let b_cur_init = ctx.b_prior.map_or(st0.b_stage.clone(), |bp| bp.clone().min(st0.b_stage.clone()));
        if &st0.b_stage <= ctx.b_scen {
            return Some(QuarticCellChainN3Cert {
                mode,
                r,
                a,
                d_cell,
                s_max,
                hw_idx,
                init_stage: st0,
                rounds: Vec::new(),
                steps: Vec::new(),
            });
        }
        let fcap_ign: Vec<BigRat> = (1..=m).map(|j| four.mul(&r_rad_ign[j].sq())).collect();
        let st_ign_top = build_stage_row_mode(mode, n, r, d_cell, &x_val, &fcap_ign, None, true);
        let f0_f: Vec<f64> = fs0.iter().map(|v| v.to_f64()).collect();
        let fcap_ign_f: Vec<f64> = fcap_ign.iter().map(|v| v.to_f64()).collect();
        let log_nq_f = ctx.n_q.log_f64();
        let log_d_base = (ctx.d_base as f64).ln();

        let mut run_one_round = |use_deep: bool,
                                 b_cur_in: &BigRat,
                                 b_goal_in: &BigRat,
                                 b_low_in: &BigRat,
                                 rpp_table: &mut Vec<QuarticRppN3DeepEntry>,
                                 rpp_fj_table: &mut Vec<BigRat>,
                                 rpp_sc: &mut RppSubCache,
                                 s2_cache: &mut Stage2Cache|
         -> (Vec<QuarticStageStepN3>, QuarticStageRow, bool) {
            let mut curr = st0.clone();
            let mut steps: Vec<QuarticStageStepN3> = Vec::new();

            // Phase 2A: Warm-start with .ign steps when no tail_le_ctx / ge_list
            if tail_le_ctx.is_none() && ge_list.is_empty() {
                if let Some(ref st_top) = st_ign_top {
                    if st_top.b_stage < st0.b_stage.sub(&BigRat::one()) {
                        let (_, ba_nolad) = float_ign_round_closes(
                            mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                            b_cur_in.to_f64(), b_low_in.to_f64(), log_nq_f, log_d_base,
                            ctx.pdd_losses, ctx.subset_dmax, 0.02, false, s2_cache,
                        );
                        let (_, ba_lad) = float_ign_round_closes(
                            mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                            b_cur_in.to_f64(), b_low_in.to_f64(), log_nq_f, log_d_base,
                            ctx.pdd_losses, ctx.subset_dmax, 0.02, true, s2_cache,
                        );
                        let mut ign_steps = None;
                        for add_q in [BigRat::half(), BigRat::from_int(4), BigRat::from_int(12), BigRat::from_int(30)] {
                            let b_ign_goal = b_goal_in.clone().max(st_top.b_stage.add(&add_q));
                            if b_ign_goal >= st0.b_stage {
                                continue;
                            }
                            let pl_chosen = if ba_nolad <= b_ign_goal.to_f64() + 0.05 {
                                false
                            } else if ba_lad <= b_ign_goal.to_f64() + 0.05 {
                                true
                            } else {
                                continue;
                            };
                            ign_steps = synthesize_round_steps_rational(
                                mode, n, r, d_cell, s_max, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                                &rpp_idx_ign, b_cur_in, &b_ign_goal, b_low_in, ctx.n_q, ctx.d_base,
                                ctx.facs, ctx.pdd_losses, pl_chosen, ctx.subset_dmax, s2_cache,
                            );
                            if ign_steps.is_some() {
                                break;
                            }
                        }
                        if let Some(ists) = ign_steps {
                            let wrapped = wrap_ign_steps_to_n3(ists);
                            if let Some(last) = wrapped.last() {
                                curr = last.next.clone();
                            }
                            steps.extend(wrapped);
                            if &curr.b_stage <= b_goal_in {
                                return (steps, curr, true);
                            }
                        }
                    }
                }
            }

            // Phase 2B: .anisoN3 (fast path) or .anisoN3Deep (deep fallback) HKZ-3 lift steps
            let n3_step_iters = if extended_budget {
                if steps.is_empty() { 24 } else { 12 }
            } else if steps.is_empty() {
                14
            } else {
                6
            };
            let n3_stall_thresh = if extended_budget { 0.003 } else { 0.01 };

            for _ in 0..n3_step_iters {
                let p_prev = curr.row.ps_nat[m - 1].clone();
                let b0 = b_cur_in.clone().min(curr.b_stage.clone());
                let prev_fs_t = curr.row.fs.clone();
                let mut next_fs = curr.row.fs.clone();
                let mut advances = Vec::new();
                let mut progressed = false;

                for j_idx in 0..m {
                    let j = j_idx + 1;
                    let f_prev = &curr.row.fs[j_idx];
                    let k_max = if s_max < j { n - j - 1 } else { n - j };
                    let mut k_req: Option<i32> = None;
                    let mut chosen_f = None;
                    let mut chosen_s2 = None;
                    let mut chosen_rpp_idx = 0usize;

                    for _k_try in 0..4 {
                        let (f_cand, rpp_idx) =
                            get_rpp_entry(use_deep, j, s_max, &prev_fs_t, k_req, rpp_table, rpp_fj_table, rpp_sc);
                        if &f_cand <= f_prev {
                            break;
                        }
                        let r_t3w_sq = match &rpp_table[rpp_idx] {
                            QuarticRppN3DeepEntry::AnisoN3Deep { r_t3w_sq, .. } => r_t3w_sq.clone(),
                            QuarticRppN3DeepEntry::N3(QuarticRppN3Entry::AnisoN3 { r_t3w_sq, .. }) => r_t3w_sq.clone(),
                            QuarticRppN3DeepEntry::N3(QuarticRppN3Entry::N2(
                                QuarticRppN2Entry::AnisoFull { r_t3w_sq, .. },
                            )) => r_t3w_sq.clone(),
                            _ => BigRat::zero(),
                        };

                        let try_fj = |f_val: &BigRat,
                                      rpp_table: &[QuarticRppN3DeepEntry],
                                      s2_cache: &mut Stage2Cache|
                         -> (Option<Vec<(usize, QuarticStage2WitnessFused)>>, Option<usize>, usize) {
                            let (use_rpp_idx, rt_sq_use, is_ign_rpp) = if f_val <= &fcap_ign[j_idx] {
                                (rpp_idx_ign[j], BigRat::zero(), true)
                            } else {
                                if !check_rpp_n3_deep_entry_fj_bound(&rpp_table[rpp_idx], f_val, &prev_fs_t) {
                                    return (None, None, rpp_idx);
                                }
                                (
                                    rpp_idx,
                                    r_t3w_sq.clone(),
                                    matches!(
                                        rpp_table[rpp_idx],
                                        QuarticRppN3DeepEntry::N3(QuarticRppN3Entry::Ign(_))
                                    ),
                                )
                            };
                            let eff_fj = f_val.clone().max(four.mul(&rt_sq_use));
                            let allow_rho = &eff_fj <= f_val;
                            let mut s2_certs = Vec::new();
                            for k_sz in (2..=k_max).rev() {
                                if check_t3w_fj_closed(n as i32, k_sz as i32, &eff_fj) {
                                    continue;
                                }
                                match synthesize_stage2_witness_n3(
                                    mode, n, k_sz, r, m, j, d_cell, &p_prev, w_lo, w_hi, f_val, &b0,
                                    b_low_in, ctx.n_q, ctx.facs, tail_le_ctx, ge_list, ctx.subset_dmax,
                                    is_ign_rpp, allow_rho, s2_cache,
                                ) {
                                    Some(wc) => s2_certs.push((k_sz, wc)),
                                    None => return (None, Some(k_sz), use_rpp_idx),
                                }
                            }
                            s2_certs.reverse();
                            (Some(s2_certs), None, use_rpp_idx)
                        };

                        let f_full = BigRat::from_i128((f_cand.to_f64() * 1_000_000.0).floor() as i128, 1_000_000);
                        if &f_full <= f_prev {
                            break;
                        }
                        let (s2_res, k_fail, use_idx) = try_fj(&f_full, rpp_table, s2_cache);
                        if let Some(s2) = s2_res {
                            chosen_f = Some(f_full);
                            chosen_s2 = Some(s2);
                            chosen_rpp_idx = use_idx;
                            break;
                        }
                        if let Some(kf) = k_fail {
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
                        }
                        let f_ign_q = BigRat::from_i128((fcap_ign[j_idx].to_f64() * 1_000_000.0).floor() as i128, 1_000_000);
                        if f_prev < &f_ign_q && f_ign_q < f_full {
                            let (s2_ign, _, use_ign) = try_fj(&f_ign_q, rpp_table, s2_cache);
                            if let Some(s2) = s2_ign {
                                chosen_f = Some(f_ign_q);
                                chosen_s2 = Some(s2);
                                chosen_rpp_idx = use_ign;
                                break;
                            }
                        }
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
                            let (s2_mid, _, use_mid) = try_fj(&cand_q, rpp_table, s2_cache);
                            if let Some(s2) = s2_mid {
                                chosen_f = Some(cand_q);
                                chosen_s2 = Some(s2);
                                chosen_rpp_idx = use_mid;
                                break;
                            }
                        }
                        if chosen_f.is_none() && f_prev < &f_ign_q {
                            let hi_ign_f = f_ign_q.to_f64();
                            for &alpha in &[0.75_f64, 0.50, 0.25, 0.12, 0.05] {
                                let cand_f = if lo_f > 0.0 {
                                    lo_f.powf(1.0 - alpha) * hi_ign_f.powf(alpha)
                                } else {
                                    lo_f + alpha * (hi_ign_f - lo_f)
                                };
                                let cand_q = BigRat::from_i128((cand_f * 1_000_000.0).floor() as i128, 1_000_000);
                                if &cand_q <= f_prev || cand_q >= f_ign_q {
                                    continue;
                                }
                                let (s2_mid, _, use_mid) = try_fj(&cand_q, rpp_table, s2_cache);
                                if let Some(s2) = s2_mid {
                                    chosen_f = Some(cand_q);
                                    chosen_s2 = Some(s2);
                                    chosen_rpp_idx = use_mid;
                                    break;
                                }
                            }
                        }
                        break;
                    }

                    if let (Some(cf), Some(cs2)) = (chosen_f, chosen_s2) {
                        next_fs[j_idx] = cf;
                        advances.push(QuarticLevelAdvanceN3 {
                            j_idx,
                            rpp_idx: chosen_rpp_idx,
                            s2_certs: cs2,
                        });
                        progressed = true;
                    }
                }

                if !progressed {
                    break;
                }
                let st_next = match build_stage_row_mode(mode, n, r, d_cell, &x_val, &next_fs, Some(b_goal_in), true) {
                    Some(s) => s,
                    None => break,
                };
                steps.push(QuarticStageStepN3 {
                    next: st_next.clone(),
                    advances,
                });
                let prev_b = curr.b_stage.clone();
                curr = st_next;
                if &curr.b_stage <= b_goal_in {
                    return (steps, curr, true);
                }
                if prev_b.sub(&curr.b_stage).to_f64() < n3_stall_thresh {
                    break;
                }
            }
            (steps, curr, false)
        };

        let mut last_reached_final = st0.b_stage.clone();
        // Fast path first: `use_deep = false` (QCert3 tags 0..2), then `use_deep = true` (tag 3 .anisoN3Deep)
        for use_deep in [false, true] {
            let mut b_cur = b_cur_init.clone();
            let (d_steps, d_curr, d_ok) = run_one_round(
                use_deep, &b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache,
            );
            if d_ok {
                return Some(QuarticCellChainN3Cert {
                    mode,
                    r,
                    a,
                    d_cell,
                    s_max,
                    hw_idx,
                    init_stage: st0,
                    rounds: Vec::new(),
                    steps: d_steps,
                });
            }
            let mut last_reached = d_curr.b_stage;

            let mut rounds: Vec<QuarticLadderRoundN3> = Vec::new();
            if let Some(ref st_top) = st_ign_top {
                if tail_le_ctx.is_none() && ge_list.is_empty() && st_top.b_stage < b_cur.sub(&BigRat::from_i128(3, 2)) {
                    let mut cur_bp = b_cur.clone();
                    for _ in 0..10 {
                        let (_, ba_v) = float_ign_round_closes(
                            mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                            cur_bp.to_f64(), cur_bp.to_f64() - 10.0, log_nq_f, log_d_base,
                            ctx.pdd_losses, ctx.subset_dmax, 0.02, true, s2_cache,
                        );
                        let b_mid_f = (ba_v + 0.15).max(ctx.b_scen.to_f64() + 0.05);
                        if b_mid_f >= cur_bp.to_f64() - 0.15 {
                            break;
                        }
                        let b_mid = BigRat::from_f64_ceil(b_mid_f, 10);
                        let mut ps = synthesize_round_steps_rational(
                            mode, n, r, d_cell, s_max, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                            &rpp_idx_ign, &cur_bp, &b_mid, &b_mid, ctx.n_q, ctx.d_base,
                            ctx.facs, ctx.pdd_losses, false, ctx.subset_dmax, s2_cache,
                        );
                        if ps.is_none() {
                            ps = synthesize_round_steps_rational(
                                mode, n, r, d_cell, s_max, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                                &rpp_idx_ign, &cur_bp, &b_mid, &b_mid, ctx.n_q, ctx.d_base,
                                ctx.facs, ctx.pdd_losses, true, ctx.subset_dmax, s2_cache,
                            );
                        }
                        let ps = match ps {
                            Some(v) => v,
                            None => break,
                        };
                        let b_act = b_mid.clone();
                        rounds.push(QuarticLadderRoundN3 {
                            b_mid: b_act.clone(),
                            steps: wrap_ign_steps_to_n3(ps),
                        });
                        cur_bp = cur_bp.min(b_act);
                        if cur_bp <= st_top.b_stage.add(&BigRat::half()) {
                            break;
                        }
                    }
                    if !rounds.is_empty() {
                        b_cur = cur_bp;
                        let (f_steps, f_curr, f_ok) = run_one_round(
                            use_deep, &b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache,
                        );
                        if f_ok {
                            return Some(QuarticCellChainN3Cert {
                                mode,
                                r,
                                a,
                                d_cell,
                                s_max,
                                hw_idx,
                                init_stage: st0,
                                rounds,
                                steps: f_steps,
                            });
                        }
                        last_reached = f_curr.b_stage;
                    }
                }
            }

            let max_aniso_rounds = if extended_budget { 8 } else { 4 };
            for _ in 0..max_aniso_rounds {
                if last_reached >= b_cur.sub(&BigRat::from_i128(1, 20)) {
                    break;
                }
                let b_mid = BigRat::from_f64_ceil(last_reached.to_f64() + 0.05, 10).max(ctx.b_scen.clone());
                if b_mid >= b_cur {
                    break;
                }
                let (m_steps, _m_curr, m_ok) = run_one_round(
                    use_deep, &b_cur, &b_mid, &b_mid, rpp_table, rpp_fj_table, rpp_sc, s2_cache,
                );
                if !m_ok {
                    break;
                }
                rounds.push(QuarticLadderRoundN3 {
                    b_mid: b_mid.clone(),
                    steps: m_steps,
                });
                b_cur = b_cur.min(b_mid);
                let (f_steps, f_curr, f_ok) = run_one_round(
                    use_deep, &b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache,
                );
                if f_ok {
                    return Some(QuarticCellChainN3Cert {
                        mode,
                        r,
                        a,
                        d_cell,
                        s_max,
                        hw_idx,
                        init_stage: st0,
                        rounds,
                        steps: f_steps,
                    });
                }
                last_reached = f_curr.b_stage;
            }
            last_reached_final = last_reached;
        }

        if std::env::var("LR_SYNTH_DEBUG").is_ok() {
            eprintln!(
                "    [dbg n3-deep cell] r={} a={} d={} s_max={} w=[{:.3},{:.3}] tl={:?} ge={} last_reached={:.3} goal={:.3}",
                r, a, d_cell, s_max, w_lo.to_f64(), w_hi.to_f64(),
                tail_le_ctx.map(|(s, w)| (s, w.to_f64())), ge_list.len(),
                last_reached_final.to_f64(), ctx.b_scen.to_f64()
            );
        }
        None
    };

    // Greedy same-rank Pareto cell merging (wide first, fallback to 1.35/spread-2 then singletons)
    let mut by_r: BTreeMap<usize, Vec<(usize, u128)>> = BTreeMap::new();
    for (r, sm, dc) in dedup {
        by_r.entry(r).or_default().push((sm, dc));
    }
    let b_limit = ctx.b_scen.to_f64() - 0.35;
    let mut grouped_specs: Vec<(usize, usize, u128, Vec<(usize, u128)>)> = Vec::new();
    for (r, mut pts) in by_r {
        pts.sort_by_key(|x| x.0);
        for (sm_m, dc_m, grp) in group_same_rank_cells(
            &pts,
            WIDE_MERGE_CAP_RATIO,
            WIDE_MERGE_SM_SPREAD,
            b_limit,
            |sm, dc| est_b_s1_ign(r, sm, dc),
        ) {
            grouped_specs.push((r, sm_m, dc_m, grp));
        }
    }
    grouped_specs.sort_by_key(|g| (if g.0 == 5 || g.0 == 6 { 0usize } else { 1 }, g.0, std::cmp::Reverse(g.2)));

    let dbg = std::env::var("LR_SYNTH_DEBUG").is_ok() || std::env::var("N2_DEBUG").is_ok();
    let mut cells_out = Vec::new();
    for (r, sm_m, dc_m, grp) in grouped_specs {
        let t_c = Instant::now();
        let ok = solve_merged_group_with_fallback(
            sm_m,
            dc_m,
            &grp,
            b_limit,
            0,
            |sm, dc| est_b_s1_ign(r, sm, dc),
            |sm, dc, max_rds| {
                solve_cell_n3_deep(
                    r,
                    n - sm,
                    dc,
                    sm,
                    max_rds,
                    &mut rpp_table,
                    &mut rpp_fj_table,
                    rpp_sc,
                    s2_cache,
                )
            },
            |c| c.rounds.len(),
            &mut cells_out,
        );
        if ok {
            if dbg {
                eprintln!(
                    "  [dbg n3-deep] OK group r={} a={} d={} s_max={} n_grp={} dt={:.2}s",
                    r,
                    n - sm_m,
                    dc_m,
                    sm_m,
                    grp.len(),
                    t_c.elapsed().as_secs_f64()
                );
            }
        } else {
            if dbg {
                eprintln!(
                    "  [dbg n3-deep] FAIL group r={} a={} d={} s_max={} n_grp={} dt={:.2}s",
                    r,
                    n - sm_m,
                    dc_m,
                    sm_m,
                    grp.len(),
                    t_c.elapsed().as_secs_f64()
                );
            }
            return None;
        }
    }
    let mut ov_cell = match solve_cell_n3_deep(
        ov_spec.0,
        ov_spec.1,
        ov_spec.2,
        ov_spec.3,
        14,
        &mut rpp_table,
        &mut rpp_fj_table,
        rpp_sc,
        s2_cache,
    ) {
        Some(c) => c,
        None => {
            if dbg {
                eprintln!(
                    "  [dbg n3-deep] FAIL ov_cell r={} a={} d={} s_max={}",
                    ov_spec.0, ov_spec.1, ov_spec.2, ov_spec.3
                );
            }
            return None;
        }
    };

    // Prune unused rpp_table entries & remap
    let mut used = BTreeSet::new();
    for c in cells_out.iter().chain(std::iter::once(&ov_cell)) {
        for rd in &c.rounds {
            for st in &rd.steps {
                for adv in &st.advances {
                    used.insert(adv.rpp_idx);
                }
            }
        }
        for st in &c.steps {
            for adv in &st.advances {
                used.insert(adv.rpp_idx);
            }
        }
    }
    let sorted_used: Vec<usize> = used.into_iter().collect();
    let remap: HashMap<usize, usize> = sorted_used.iter().enumerate().map(|(ni, &oi)| (oi, ni)).collect();
    let pruned_rpp: Vec<QuarticRppN3DeepEntry> = sorted_used.iter().map(|&i| rpp_table[i].clone()).collect();
    for c in cells_out.iter_mut().chain(std::iter::once(&mut ov_cell)) {
        for rd in &mut c.rounds {
            for st in &mut rd.steps {
                for adv in &mut st.advances {
                    adv.rpp_idx = remap[&adv.rpp_idx];
                }
            }
        }
        for st in &mut c.steps {
            for adv in &mut st.advances {
                adv.rpp_idx = remap[&adv.rpp_idx];
            }
        }
    }

    Some(WIntervalChainN3Deep {
        lo: w_lo.clone(),
        hi: w_hi.clone(),
        hw_table,
        rpp_table: pruned_rpp,
        cells: cells_out,
        overflow_cell: ov_cell,
    })
}

fn count_deep_entries_in_layers(layers: &[WTailLayerN3Deep]) -> usize {
    layers
        .iter()
        .flat_map(|l| l.chains.iter())
        .flat_map(|iv| iv.rpp_table.iter())
        .filter(|e| matches!(e, QuarticRppN3DeepEntry::AnisoN3Deep { .. }))
        .count()
}

#[allow(clippy::too_many_arguments)]
fn solve_interval_with_bisect_n3_deep(
    ctx: &RoundContext<'_>,
    w_lo: &BigRat,
    w_hi: &BigRat,
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    depth: usize,
    max_depth: usize,
    rpp_sc: &mut RppSubCache,
    s2_cache: &mut Stage2Cache,
    failed_memo: &mut HashSet<FailedIntervalKey>,
    extended_budget: bool,
) -> Option<Vec<WIntervalChainN3Deep>> {
    let fkey: FailedIntervalKey = (
        w_lo.clone(),
        w_hi.clone(),
        tail_le_ctx.map(|(s, w)| (s, w.clone())),
        ge_list.to_vec(),
        extended_budget,
    );
    if !failed_memo.contains(&fkey) {
        if let Some(iv) = solve_interval_n3_deep(ctx, w_lo, w_hi, tail_le_ctx, ge_list, rpp_sc, s2_cache, extended_budget) {
            return Some(vec![iv]);
        }
        failed_memo.insert(fkey);
    }
    if depth >= max_depth {
        return None;
    }
    let mid = w_lo.add(w_hi).div(&BigRat::from_int(2));
    let mut left = solve_interval_with_bisect_n3_deep(
        ctx, w_lo, &mid, tail_le_ctx, ge_list, depth + 1, max_depth, rpp_sc, s2_cache, failed_memo, extended_budget,
    )?;
    let right = solve_interval_with_bisect_n3_deep(
        ctx, &mid, w_hi, tail_le_ctx, ge_list, depth + 1, max_depth, rpp_sc, s2_cache, failed_memo, extended_budget,
    )?;
    left.extend(right);
    Some(left)
}

fn solve_region_worker_n3_deep(
    ctx: &RoundContext<'_>,
    reg_lo: &BigRat,
    reg_hi: &BigRat,
) -> Result<SolvedRegion, String> {
    let t_reg = Instant::now();
    let mut rpp_sc = RppSubCache::default();
    let mut s2_cache = Stage2Cache::default();
    let mut failed_memo: HashSet<FailedIntervalKey> = HashSet::new();

    let mut try_region = |ext: bool, md: usize| -> Option<SolvedRegion> {
        let tag = match (ext, md) {
            (false, _) => "",
            (true, 0) => " (ext)",
            (true, 1) => " (ext+md1)",
            (true, _) => " (ext+md2)",
        };

        // 1. Try uncut Wave N3-W2 region first
        let uncut_md = if !ctx.is_final { md.max(1) } else { 0 };
        if let Some(ivs) = solve_interval_with_bisect_n3_deep(
            ctx, reg_lo, reg_hi, None, &[], 0, uncut_md, &mut rpp_sc, &mut s2_cache, &mut failed_memo, ext,
        ) {
            let layers = vec![WTailLayerN3Deep {
                s_cut: 0,
                w_cut: BigRat::zero(),
                close_tail_le: false,
                chains: ivs,
            }];
            let n_deep = count_deep_entries_in_layers(&layers);
            eprintln!(
                "    [reg {:.3}..{:.3}] n3-deep ok{} layers=1 ivs={} deep={} dt={:.2}s",
                reg_lo.to_f64(),
                reg_hi.to_f64(),
                tag,
                layers[0].chains.len(),
                n_deep,
                t_reg.elapsed().as_secs_f64()
            );
            return Some(SolvedRegion::N3Deep(WRegionN3Deep {
                lo: reg_lo.clone(),
                hi: reg_hi.clone(),
                layers,
            }));
        }

        // 2. Bottom-up telescoping WTailLayerN3Deep cascade
        let p1e5 = BigRat::from_i128(1, 100_000);
        let try_cascade = |rpp_sc: &mut RppSubCache,
                           s2_cache: &mut Stage2Cache,
                           failed_memo: &mut HashSet<FailedIntervalKey>,
                           cuts_to_try: &[(usize, BigRat)]|
         -> Option<SolvedRegion> {
            // Fast necessary-condition pre-check for multi-layer cascades: if the terminal
            // layer fails even with ALL applicable `ge` cuts active, no prefix can close.
            let mut ge_full: Vec<(usize, BigRat)> = Vec::new();
            for (s_t, w_cut) in cuts_to_try {
                let eff_hi = reg_hi.clone().min(BigRat::from_i128(*s_t as i128, 2).add(w_cut));
                if &eff_hi >= reg_lo {
                    ge_full.insert(0, (*s_t, w_cut.clone()));
                }
            }
            if ge_full.is_empty() {
                return None;
            }
            if ge_full.len() >= 2
                && solve_interval_with_bisect_n3_deep(
                    ctx, reg_lo, reg_hi, None, &ge_full, 0, md, rpp_sc, s2_cache, failed_memo, ext,
                )
                .is_none()
            {
                return None;
            }
            let mut layers: Vec<WTailLayerN3Deep> = Vec::new();
            let mut ge_accum: Vec<(usize, BigRat)> = Vec::new();
            for (c_idx, (s_t, w_cut)) in cuts_to_try.iter().enumerate() {
                let eff_hi = reg_hi.clone().min(BigRat::from_i128(*s_t as i128, 2).add(w_cut));
                if &eff_hi < reg_lo {
                    continue;
                }
                let le_ivs = match solve_interval_with_bisect_n3_deep(
                    ctx, reg_lo, &eff_hi, Some((*s_t, w_cut)), &ge_accum, 0, md, rpp_sc, s2_cache, failed_memo, ext,
                ) {
                    Some(v) => v,
                    None => continue,
                };
                layers.push(WTailLayerN3Deep {
                    s_cut: *s_t,
                    w_cut: w_cut.clone(),
                    close_tail_le: true,
                    chains: le_ivs,
                });
                ge_accum.insert(0, (*s_t, w_cut.clone()));
                if *s_t <= 3 || w_cut >= &p1e5 || c_idx + 1 == cuts_to_try.len() {
                    if let Some(term_ivs) = solve_interval_with_bisect_n3_deep(
                        ctx, reg_lo, reg_hi, None, &ge_accum, 0, md, rpp_sc, s2_cache, failed_memo, ext,
                    ) {
                        layers.push(WTailLayerN3Deep {
                            s_cut: 0,
                            w_cut: BigRat::zero(),
                            close_tail_le: false,
                            chains: term_ivs,
                        });
                        let n_deep = count_deep_entries_in_layers(&layers);
                        eprintln!(
                            "    [reg {:.3}..{:.3}] n3-deep ok{} layers={} deep={} dt={:.2}s",
                            reg_lo.to_f64(),
                            reg_hi.to_f64(),
                            tag,
                            layers.len(),
                            n_deep,
                            t_reg.elapsed().as_secs_f64()
                        );
                        return Some(SolvedRegion::N3Deep(WRegionN3Deep {
                            lo: reg_lo.clone(),
                            hi: reg_hi.clone(),
                            layers,
                        }));
                    }
                }
            }
            None
        };

        if !ctx.opts.stage1_ge.is_empty() {
            if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &ctx.opts.stage1_ge) {
                return Some(res);
            }
            if reg_lo <= &BigRat::from_int(3) && !ctx.opts.stage1_ge.iter().any(|(s, _)| *s >= 5) {
                let mut cuts_ge56 = ctx.opts.stage1_ge.clone();
                cuts_ge56.push((5, BigRat::from_i128(1, 100)));
                cuts_ge56.push((6, BigRat::from_i128(1, 100)));
                if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &cuts_ge56) {
                    return Some(res);
                }
            }
        }
        if reg_lo <= &BigRat::from_i128(21, 10) {
            let mut cuts = low_w_s2_cascade();
            cuts.extend(ctx.opts.stage1_ge.iter().cloned());
            if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &cuts) {
                return Some(res);
            }
            if reg_lo <= &BigRat::from_i128(3, 2) {
                let mut dense_cuts = low_w_s2_cascade_dense();
                dense_cuts.extend(ctx.opts.stage1_ge.iter().cloned());
                if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &dense_cuts) {
                    return Some(res);
                }
            }
        }

        // 3. Last resort: uncut bisect
        if let Some(ivs2) = solve_interval_with_bisect_n3_deep(
            ctx, reg_lo, reg_hi, None, &[], 0, md.max(1), &mut rpp_sc, &mut s2_cache, &mut failed_memo, ext,
        ) {
            let layers = vec![WTailLayerN3Deep {
                s_cut: 0,
                w_cut: BigRat::zero(),
                close_tail_le: false,
                chains: ivs2,
            }];
            let n_deep = count_deep_entries_in_layers(&layers);
            eprintln!(
                "    [reg {:.3}..{:.3}] n3-deep ok{} layers=1 ivs={} deep={} dt={:.2}s",
                reg_lo.to_f64(),
                reg_hi.to_f64(),
                tag,
                layers[0].chains.len(),
                n_deep,
                t_reg.elapsed().as_secs_f64()
            );
            return Some(SolvedRegion::N3Deep(WRegionN3Deep {
                lo: reg_lo.clone(),
                hi: reg_hi.clone(),
                layers,
            }));
        }
        None
    };

    if let Some(res) = try_region(false, 0) {
        return Ok(res);
    }
    eprintln!(
        "    [reg {:.3}..{:.3}] n3-deep default failed (final={}, B={:.2}); retrying extended budget",
        reg_lo.to_f64(),
        reg_hi.to_f64(),
        ctx.is_final,
        ctx.b_round.to_f64()
    );
    if let Some(res) = try_region(true, 0) {
        return Ok(res);
    }
    if let Some(res) = try_region(true, 1) {
        return Ok(res);
    }
    if let Some(res) = try_region(true, 2) {
        return Ok(res);
    }
    Err(format!(
        "Failed to close N3-Deep region [{}, {}] at n={} B={} (bPrior={:?})",
        reg_lo, reg_hi, ctx.n, ctx.b_round, ctx.b_prior
    ))
}

// ============================================================================
// 2d. Wave N3-W3 Solver (`QuarticN3DeepKernelW3` — fast-path-first tags 0..2 -> tag 3 -> tag 4 `.anisoN3DeepW3`)
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn solve_interval_n3_deep_w3(
    ctx: &RoundContext<'_>,
    w_lo: &BigRat,
    w_hi: &BigRat,
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    rpp_sc: &mut RppSubCache,
    s2_cache: &mut Stage2Cache,
    extended_budget: bool,
) -> Option<WIntervalChainN3DeepW3> {
    let n = ctx.n;
    let r_hi = ctx.r_hi;
    let mut rank_set: BTreeSet<usize> = ctx.active_cells.iter().map(|&(r, _, _)| r).collect();
    rank_set.insert(r_hi);
    let ranks: Vec<usize> = rank_set.into_iter().collect();
    let hw_table = compute_best_hw_all_ranks_cached(n, &ranks, w_lo, w_hi, ctx.calc_table, tail_le_ctx, rpp_sc);
    let hw_idx_by_r: HashMap<usize, usize> = hw_table.iter().enumerate().map(|(i, e)| (e.r, i)).collect();

    let dedup = pareto_dedup_cells(n, ctx.active_cells);
    let ov_d = (max_odd_le(n) as u128).pow(r_hi as u32);
    let ov_spec = (r_hi, n, ov_d, n - 1 - r_hi);

    let mut rpp_table: Vec<QuarticRppN3DeepW3Entry> = Vec::new();
    let mut rpp_fj_table: Vec<BigRat> = Vec::new();
    let mut ign_rpp_cache: HashMap<(usize, usize), (BigRat, usize)> = HashMap::new();
    let mut aniso_n3_cache: HashMap<(usize, usize, Option<i32>, Vec<BigRat>), (BigRat, usize)> = HashMap::new();
    let mut aniso_deep_cache: HashMap<(usize, usize, Option<i32>, Vec<BigRat>), (BigRat, usize)> = HashMap::new();
    let mut aniso_w3_cache: HashMap<(usize, usize, Option<i32>, Vec<BigRat>), (BigRat, usize)> = HashMap::new();

    let (s_cut_head, wf_cut_head) = ge_list
        .first()
        .map(|(a, b)| (*a, b.clone()))
        .unwrap_or((0, BigRat::zero()));
    let half = BigRat::half();
    let five = BigRat::from_int(5);
    let four = BigRat::from_int(4);

    let mut get_ign_rpp = |j: usize,
                           s_max: usize,
                           rpp_table: &mut Vec<QuarticRppN3DeepW3Entry>,
                           rpp_fj_table: &mut Vec<BigRat>,
                           rpp_sc: &mut RppSubCache|
     -> (BigRat, usize) {
        let s_cap = (j - 1).min(s_max);
        let key = (j, s_cap);
        if let Some(v) = ign_rpp_cache.get(&key) {
            return v.clone();
        }
        let r_den = if w_lo >= &half && w_hi <= &five && j <= 3 { 100_000 } else { 10_000 };
        let sc_key = (j, s_cap, w_lo.clone(), w_hi.clone(), s_cut_head, wf_cut_head.clone(), r_den);
        let (r_rad, rows) = if let Some(v) = rpp_sc.ign_b.get(&sc_key) {
            v.clone()
        } else {
            let v = synthesize_rpp_level_tang_bounded(n, j, s_cap, s_cut_head, w_lo, w_hi, &wf_cut_head, r_den);
            rpp_sc.ign_b.insert(sc_key, v.clone());
            v
        };
        let ent_smax = if s_cap == j - 1 { n } else { s_cap };
        let idx = rpp_table.len();
        let fj = four.mul(&r_rad.sq());
        rpp_table.push(QuarticRppN3DeepW3Entry::Deep(QuarticRppN3DeepEntry::N3(
            QuarticRppN3Entry::Ign(QuarticRppEntryIgnition {
                j,
                s_max: ent_smax,
                r_rad: r_rad.clone(),
                rows,
            }),
        )));
        rpp_fj_table.push(fj);
        ign_rpp_cache.insert(key, (r_rad.clone(), idx));
        (r_rad, idx)
    };

    // tier = 0: QCert3 tags 0..2; tier = 1: QCert3Deep tag 3; tier = 2: QCert3DeepW3 tag 4
    let mut get_rpp_entry = |tier: u8,
                             j: usize,
                             s_max: usize,
                             prev_fs: &[BigRat],
                             k_t3w_req: Option<i32>,
                             rpp_table: &mut Vec<QuarticRppN3DeepW3Entry>,
                             rpp_fj_table: &mut Vec<BigRat>,
                             rpp_sc: &mut RppSubCache|
     -> (BigRat, usize) {
        let pf_floor: Vec<BigRat> = prev_fs
            .iter()
            .take(j.saturating_sub(1))
            .map(|x| x.floor_sig(ctx.opts.prefix_sig))
            .collect();
        let key = (j, s_max, k_t3w_req, pf_floor.clone());
        match tier {
            0 => {
                if let Some(v) = aniso_n3_cache.get(&key) {
                    return v.clone();
                }
                let (fj, ent) = synthesize_rpp_n3_entry(
                    n, j, s_max, w_lo, w_hi, ge_list, &pf_floor, k_t3w_req, ctx.opts.rpp_steps, rpp_sc,
                );
                let idx = rpp_table.len();
                rpp_table.push(QuarticRppN3DeepW3Entry::Deep(QuarticRppN3DeepEntry::N3(ent)));
                rpp_fj_table.push(fj.clone());
                aniso_n3_cache.insert(key, (fj.clone(), idx));
                (fj, idx)
            }
            1 => {
                if let Some(v) = aniso_deep_cache.get(&key) {
                    return v.clone();
                }
                let (fj, ent) = synthesize_rpp_n3_deep_entry(
                    n, j, s_max, w_lo, w_hi, ge_list, &pf_floor, k_t3w_req, ctx.opts.rpp_steps, rpp_sc,
                );
                let idx = rpp_table.len();
                rpp_table.push(QuarticRppN3DeepW3Entry::Deep(ent));
                rpp_fj_table.push(fj.clone());
                aniso_deep_cache.insert(key, (fj.clone(), idx));
                (fj, idx)
            }
            _ => {
                if let Some(v) = aniso_w3_cache.get(&key) {
                    return v.clone();
                }
                // Reuse already-cached Wave N3-W2 entry if available so we never synthesize tag 3 twice.
                let (base_fj, base_deep) = if let Some((bfj, bidx)) = aniso_deep_cache.get(&key).cloned() {
                    match &rpp_table[bidx] {
                        QuarticRppN3DeepW3Entry::Deep(de) => (bfj, de.clone()),
                        _ => synthesize_rpp_n3_deep_entry(
                            n, j, s_max, w_lo, w_hi, ge_list, &pf_floor, k_t3w_req, ctx.opts.rpp_steps, rpp_sc,
                        ),
                    }
                } else {
                    let (bfj, bde) = synthesize_rpp_n3_deep_entry(
                        n, j, s_max, w_lo, w_hi, ge_list, &pf_floor, k_t3w_req, ctx.opts.rpp_steps, rpp_sc,
                    );
                    let bidx = rpp_table.len();
                    rpp_table.push(QuarticRppN3DeepW3Entry::Deep(bde.clone()));
                    rpp_fj_table.push(bfj.clone());
                    aniso_deep_cache.insert(key.clone(), (bfj.clone(), bidx));
                    (bfj, bde)
                };
                let (fj, ent) = synthesize_rpp_n3_deep_w3_entry_from_base(
                    n, j, s_max, w_lo, w_hi, ge_list, &pf_floor, k_t3w_req, ctx.opts.rpp_steps,
                    base_fj, base_deep, rpp_sc,
                );
                let idx = rpp_table.len();
                rpp_table.push(ent);
                rpp_fj_table.push(fj.clone());
                aniso_w3_cache.insert(key, (fj.clone(), idx));
                (fj, idx)
            }
        }
    };

    let max_j = n - 1 - *ranks.iter().min().unwrap();
    let rps_f = compute_rpp_per_s_f(n, max_j, w_lo.to_f64(), w_hi.to_f64(), s_cut_head, wf_cut_head.to_f64());

    let est_b_s1_ign = |r: usize, s_max: usize, d_cell: u128| -> f64 {
        let m_rk = n - 1 - r;
        let fcap_f: Vec<f64> = (1..=m_rk)
            .map(|j| {
                let lim = (j - 1).min(s_max);
                let mr = rps_f[j][..=lim].iter().cloned().fold(f64::INFINITY, f64::min);
                4.0 * mr * mr
            })
            .collect();
        let lp = eval_pooling_log_plast_mode(&fcap_f, true, true);
        let h_val = &hw_table[hw_idx_by_r[&r]].h_val;
        0.5 * (n as f64) * ((d_cell as f64).ln() - h_val.log_abs_f64() - lp)
    };

    let mut solve_cell_n3_deep_w3 = |r: usize,
                                     a: usize,
                                     d_cell: u128,
                                     s_max: usize,
                                     max_rounds: usize,
                                     rpp_table: &mut Vec<QuarticRppN3DeepW3Entry>,
                                     rpp_fj_table: &mut Vec<BigRat>,
                                     rpp_sc: &mut RppSubCache,
                                     s2_cache: &mut Stage2Cache|
     -> Option<QuarticCellChainN3Cert> {
        let m = n - 1 - r;
        let hw_idx = hw_idx_by_r[&r];
        let h_val = hw_table[hw_idx].h_val.clone();
        let mut r_rad_ign = vec![BigRat::zero(); m + 1];
        let mut rpp_idx_ign = vec![0usize; m + 1];
        for j in 1..=m {
            let (rr, ridx) = get_ign_rpp(j, s_max, rpp_table, rpp_fj_table, rpp_sc);
            r_rad_ign[j] = rr;
            rpp_idx_ign[j] = ridx;
        }

        // 1. Fast .ign primary path (tag 0)
        if est_b_s1_ign(r, s_max, d_cell) <= ctx.b_scen.to_f64() + 0.15 {
            if tail_le_ctx.is_none() && ge_list.is_empty() {
                if let Some(c_ign) = synthesize_cell_chain_ign(
                    n, r, s_max, d_cell, hw_idx, &h_val, w_lo, w_hi, &r_rad_ign, &rpp_idx_ign,
                    ctx.b_scen, ctx.b_round, ctx.n_q, ctx.d_base, ctx.facs, ctx.pdd_losses,
                    max_rounds, ctx.b_prior, ctx.subset_dmax, s2_cache,
                ) {
                    return Some(wrap_ign_cell_to_n3(c_ign));
                }
            }
            let mode_order = if !ctx.is_final {
                [PoolMode::Vor2D, PoolMode::Hkz3]
            } else {
                [PoolMode::Hkz3, PoolMode::Vor2D]
            };
            for mode_try in mode_order {
                if let Some(c_n3) = synthesize_cell_chain_n3_ign(
                    mode_try,
                    n,
                    r,
                    a,
                    s_max,
                    d_cell,
                    hw_idx,
                    &h_val,
                    w_lo,
                    w_hi,
                    &r_rad_ign,
                    &rpp_idx_ign,
                    ctx.b_prior,
                    ctx.b_scen,
                    ctx.b_round,
                    ctx.n_q,
                    ctx.d_base,
                    ctx.facs,
                    ctx.pdd_losses,
                    ctx.subset_dmax,
                    tail_le_ctx,
                    ge_list,
                    max_rounds.max(if !ctx.is_final { 12 } else { 4 }),
                    extended_budget,
                    s2_cache,
                ) {
                    return Some(c_n3);
                }
            }
        }

        if !ctx.is_final && !extended_budget {
            return None;
        }

        // 2. Fast-path-first: try tier 0 (tags 0..2), then tier 1 (tag 3), then tier 2 (tag 4 .anisoN3DeepW3)
        let x_val = BigRat::from_int((4 * n * n) as i128)
            .mul(&BigRat::from_int(d_cell as i128))
            .div(&h_val)
            .ceil_sig(7);
        let fs0: Vec<BigRat> = (1..=m).map(|j| stage0_fj_q(n, j)).collect();
        let mode = PoolMode::Hkz3;
        let st0 = build_stage_row_mode(mode, n, r, d_cell, &x_val, &fs0, None, true)?;
        let b_cur_init = ctx.b_prior.map_or(st0.b_stage.clone(), |bp| bp.clone().min(st0.b_stage.clone()));
        if &st0.b_stage <= ctx.b_scen {
            return Some(QuarticCellChainN3Cert {
                mode,
                r,
                a,
                d_cell,
                s_max,
                hw_idx,
                init_stage: st0,
                rounds: Vec::new(),
                steps: Vec::new(),
            });
        }
        let fcap_ign: Vec<BigRat> = (1..=m).map(|j| four.mul(&r_rad_ign[j].sq())).collect();
        let st_ign_top = build_stage_row_mode(mode, n, r, d_cell, &x_val, &fcap_ign, None, true);
        let f0_f: Vec<f64> = fs0.iter().map(|v| v.to_f64()).collect();
        let fcap_ign_f: Vec<f64> = fcap_ign.iter().map(|v| v.to_f64()).collect();
        let log_nq_f = ctx.n_q.log_f64();
        let log_d_base = (ctx.d_base as f64).ln();

        let mut run_one_round = |tier: u8,
                                 b_cur_in: &BigRat,
                                 b_goal_in: &BigRat,
                                 b_low_in: &BigRat,
                                 rpp_table: &mut Vec<QuarticRppN3DeepW3Entry>,
                                 rpp_fj_table: &mut Vec<BigRat>,
                                 rpp_sc: &mut RppSubCache,
                                 s2_cache: &mut Stage2Cache|
         -> (Vec<QuarticStageStepN3>, QuarticStageRow, bool) {
            let mut curr = st0.clone();
            let mut steps: Vec<QuarticStageStepN3> = Vec::new();

            // Phase 2A: Warm-start with .ign steps when no tail_le_ctx / ge_list
            if tail_le_ctx.is_none() && ge_list.is_empty() {
                if let Some(ref st_top) = st_ign_top {
                    if st_top.b_stage < st0.b_stage.sub(&BigRat::one()) {
                        let (_, ba_nolad) = float_ign_round_closes(
                            mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                            b_cur_in.to_f64(), b_low_in.to_f64(), log_nq_f, log_d_base,
                            ctx.pdd_losses, ctx.subset_dmax, 0.02, false, s2_cache,
                        );
                        let (_, ba_lad) = float_ign_round_closes(
                            mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                            b_cur_in.to_f64(), b_low_in.to_f64(), log_nq_f, log_d_base,
                            ctx.pdd_losses, ctx.subset_dmax, 0.02, true, s2_cache,
                        );
                        let mut ign_steps = None;
                        for add_q in [BigRat::half(), BigRat::from_int(4), BigRat::from_int(12), BigRat::from_int(30)] {
                            let b_ign_goal = b_goal_in.clone().max(st_top.b_stage.add(&add_q));
                            if b_ign_goal >= st0.b_stage {
                                continue;
                            }
                            let pl_chosen = if ba_nolad <= b_ign_goal.to_f64() + 0.05 {
                                false
                            } else if ba_lad <= b_ign_goal.to_f64() + 0.05 {
                                true
                            } else {
                                continue;
                            };
                            ign_steps = synthesize_round_steps_rational(
                                mode, n, r, d_cell, s_max, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                                &rpp_idx_ign, b_cur_in, &b_ign_goal, b_low_in, ctx.n_q, ctx.d_base,
                                ctx.facs, ctx.pdd_losses, pl_chosen, ctx.subset_dmax, s2_cache,
                            );
                            if ign_steps.is_some() {
                                break;
                            }
                        }
                        if let Some(ists) = ign_steps {
                            let wrapped = wrap_ign_steps_to_n3(ists);
                            if let Some(last) = wrapped.last() {
                                curr = last.next.clone();
                            }
                            steps.extend(wrapped);
                            if &curr.b_stage <= b_goal_in {
                                return (steps, curr, true);
                            }
                        }
                    }
                }
            }

            // Phase 2B: HKZ-3 lift steps at selected tier (0 = N3, 1 = N3Deep, 2 = N3DeepW3)
            let n3_step_iters = if extended_budget {
                if steps.is_empty() { 24 } else { 12 }
            } else if steps.is_empty() {
                14
            } else {
                6
            };
            let n3_stall_thresh = if extended_budget { 0.003 } else { 0.01 };

            for _ in 0..n3_step_iters {
                let p_prev = curr.row.ps_nat[m - 1].clone();
                let b0 = b_cur_in.clone().min(curr.b_stage.clone());
                let prev_fs_t = curr.row.fs.clone();
                let mut next_fs = curr.row.fs.clone();
                let mut advances = Vec::new();
                let mut progressed = false;

                for j_idx in 0..m {
                    let j = j_idx + 1;
                    let f_prev = &curr.row.fs[j_idx];
                    let k_max = if s_max < j { n - j - 1 } else { n - j };
                    let mut k_req: Option<i32> = None;
                    let mut chosen_f = None;
                    let mut chosen_s2 = None;
                    let mut chosen_rpp_idx = 0usize;

                    for _k_try in 0..4 {
                        let (f_cand, rpp_idx) =
                            get_rpp_entry(tier, j, s_max, &prev_fs_t, k_req, rpp_table, rpp_fj_table, rpp_sc);
                        if &f_cand <= f_prev {
                            break;
                        }
                        let r_t3w_sq = match &rpp_table[rpp_idx] {
                            QuarticRppN3DeepW3Entry::AnisoN3DeepW3 { r_t3w_sq, .. } => r_t3w_sq.clone(),
                            QuarticRppN3DeepW3Entry::Deep(QuarticRppN3DeepEntry::AnisoN3Deep { r_t3w_sq, .. }) => {
                                r_t3w_sq.clone()
                            }
                            QuarticRppN3DeepW3Entry::Deep(QuarticRppN3DeepEntry::N3(
                                QuarticRppN3Entry::AnisoN3 { r_t3w_sq, .. },
                            )) => r_t3w_sq.clone(),
                            QuarticRppN3DeepW3Entry::Deep(QuarticRppN3DeepEntry::N3(
                                QuarticRppN3Entry::N2(QuarticRppN2Entry::AnisoFull { r_t3w_sq, .. }),
                            )) => r_t3w_sq.clone(),
                            _ => BigRat::zero(),
                        };

                        let try_fj = |f_val: &BigRat,
                                      rpp_table: &[QuarticRppN3DeepW3Entry],
                                      s2_cache: &mut Stage2Cache|
                         -> (Option<Vec<(usize, QuarticStage2WitnessFused)>>, Option<usize>, usize) {
                            let (use_rpp_idx, rt_sq_use, is_ign_rpp) = if f_val <= &fcap_ign[j_idx] {
                                (rpp_idx_ign[j], BigRat::zero(), true)
                            } else {
                                if !check_rpp_n3_deep_w3_entry_fj_bound(&rpp_table[rpp_idx], f_val, &prev_fs_t) {
                                    return (None, None, rpp_idx);
                                }
                                (
                                    rpp_idx,
                                    r_t3w_sq.clone(),
                                    matches!(
                                        rpp_table[rpp_idx],
                                        QuarticRppN3DeepW3Entry::Deep(QuarticRppN3DeepEntry::N3(
                                            QuarticRppN3Entry::Ign(_)
                                        ))
                                    ),
                                )
                            };
                            let eff_fj = f_val.clone().max(four.mul(&rt_sq_use));
                            let allow_rho = &eff_fj <= f_val;
                            let mut s2_certs = Vec::new();
                            for k_sz in (2..=k_max).rev() {
                                if check_t3w_fj_closed(n as i32, k_sz as i32, &eff_fj) {
                                    continue;
                                }
                                match synthesize_stage2_witness_n3(
                                    mode, n, k_sz, r, m, j, d_cell, &p_prev, w_lo, w_hi, f_val, &b0,
                                    b_low_in, ctx.n_q, ctx.facs, tail_le_ctx, ge_list, ctx.subset_dmax,
                                    is_ign_rpp, allow_rho, s2_cache,
                                ) {
                                    Some(wc) => s2_certs.push((k_sz, wc)),
                                    None => return (None, Some(k_sz), use_rpp_idx),
                                }
                            }
                            s2_certs.reverse();
                            (Some(s2_certs), None, use_rpp_idx)
                        };

                        let f_full = BigRat::from_i128((f_cand.to_f64() * 1_000_000.0).floor() as i128, 1_000_000);
                        if &f_full <= f_prev {
                            break;
                        }
                        let (s2_res, k_fail, use_idx) = try_fj(&f_full, rpp_table, s2_cache);
                        if let Some(s2) = s2_res {
                            chosen_f = Some(f_full);
                            chosen_s2 = Some(s2);
                            chosen_rpp_idx = use_idx;
                            break;
                        }
                        if let Some(kf) = k_fail {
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
                        }
                        let f_ign_q = BigRat::from_i128((fcap_ign[j_idx].to_f64() * 1_000_000.0).floor() as i128, 1_000_000);
                        if f_prev < &f_ign_q && f_ign_q < f_full {
                            let (s2_ign, _, use_ign) = try_fj(&f_ign_q, rpp_table, s2_cache);
                            if let Some(s2) = s2_ign {
                                chosen_f = Some(f_ign_q);
                                chosen_s2 = Some(s2);
                                chosen_rpp_idx = use_ign;
                                break;
                            }
                        }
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
                            let (s2_mid, _, use_mid) = try_fj(&cand_q, rpp_table, s2_cache);
                            if let Some(s2) = s2_mid {
                                chosen_f = Some(cand_q);
                                chosen_s2 = Some(s2);
                                chosen_rpp_idx = use_mid;
                                break;
                            }
                        }
                        if chosen_f.is_none() && f_prev < &f_ign_q {
                            let hi_ign_f = f_ign_q.to_f64();
                            for &alpha in &[0.75_f64, 0.50, 0.25, 0.12, 0.05] {
                                let cand_f = if lo_f > 0.0 {
                                    lo_f.powf(1.0 - alpha) * hi_ign_f.powf(alpha)
                                } else {
                                    lo_f + alpha * (hi_ign_f - lo_f)
                                };
                                let cand_q = BigRat::from_i128((cand_f * 1_000_000.0).floor() as i128, 1_000_000);
                                if &cand_q <= f_prev || cand_q >= f_ign_q {
                                    continue;
                                }
                                let (s2_mid, _, use_mid) = try_fj(&cand_q, rpp_table, s2_cache);
                                if let Some(s2) = s2_mid {
                                    chosen_f = Some(cand_q);
                                    chosen_s2 = Some(s2);
                                    chosen_rpp_idx = use_mid;
                                    break;
                                }
                            }
                        }
                        break;
                    }

                    if let (Some(cf), Some(cs2)) = (chosen_f, chosen_s2) {
                        next_fs[j_idx] = cf;
                        advances.push(QuarticLevelAdvanceN3 {
                            j_idx,
                            rpp_idx: chosen_rpp_idx,
                            s2_certs: cs2,
                        });
                        progressed = true;
                    }
                }

                if !progressed {
                    break;
                }
                let st_next = match build_stage_row_mode(mode, n, r, d_cell, &x_val, &next_fs, Some(b_goal_in), true) {
                    Some(s) => s,
                    None => break,
                };
                steps.push(QuarticStageStepN3 {
                    next: st_next.clone(),
                    advances,
                });
                let prev_b = curr.b_stage.clone();
                curr = st_next;
                if &curr.b_stage <= b_goal_in {
                    return (steps, curr, true);
                }
                if prev_b.sub(&curr.b_stage).to_f64() < n3_stall_thresh {
                    break;
                }
            }
            (steps, curr, false)
        };

        let mut last_reached_final = st0.b_stage.clone();
        // Fast path first: tier 0 (tags 0..2), tier 1 (tag 3), tier 2 (tag 4 .anisoN3DeepW3)
        for tier in [0u8, 1, 2] {
            let mut b_cur = b_cur_init.clone();
            let (d_steps, d_curr, d_ok) = run_one_round(
                tier, &b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache,
            );
            if d_ok {
                return Some(QuarticCellChainN3Cert {
                    mode,
                    r,
                    a,
                    d_cell,
                    s_max,
                    hw_idx,
                    init_stage: st0,
                    rounds: Vec::new(),
                    steps: d_steps,
                });
            }
            let mut last_reached = d_curr.b_stage;

            let mut rounds: Vec<QuarticLadderRoundN3> = Vec::new();
            if let Some(ref st_top) = st_ign_top {
                if tail_le_ctx.is_none() && ge_list.is_empty() && st_top.b_stage < b_cur.sub(&BigRat::from_i128(3, 2)) {
                    let mut cur_bp = b_cur.clone();
                    for _ in 0..10 {
                        let (_, ba_v) = float_ign_round_closes(
                            mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                            cur_bp.to_f64(), cur_bp.to_f64() - 10.0, log_nq_f, log_d_base,
                            ctx.pdd_losses, ctx.subset_dmax, 0.02, true, s2_cache,
                        );
                        let b_mid_f = (ba_v + 0.15).max(ctx.b_scen.to_f64() + 0.05);
                        if b_mid_f >= cur_bp.to_f64() - 0.15 {
                            break;
                        }
                        let b_mid = BigRat::from_f64_ceil(b_mid_f, 10);
                        let mut ps = synthesize_round_steps_rational(
                            mode, n, r, d_cell, s_max, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                            &rpp_idx_ign, &cur_bp, &b_mid, &b_mid, ctx.n_q, ctx.d_base,
                            ctx.facs, ctx.pdd_losses, false, ctx.subset_dmax, s2_cache,
                        );
                        if ps.is_none() {
                            ps = synthesize_round_steps_rational(
                                mode, n, r, d_cell, s_max, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                                &rpp_idx_ign, &cur_bp, &b_mid, &b_mid, ctx.n_q, ctx.d_base,
                                ctx.facs, ctx.pdd_losses, true, ctx.subset_dmax, s2_cache,
                            );
                        }
                        let ps = match ps {
                            Some(v) => v,
                            None => break,
                        };
                        let b_act = b_mid.clone();
                        rounds.push(QuarticLadderRoundN3 {
                            b_mid: b_act.clone(),
                            steps: wrap_ign_steps_to_n3(ps),
                        });
                        cur_bp = cur_bp.min(b_act);
                        if cur_bp <= st_top.b_stage.add(&BigRat::half()) {
                            break;
                        }
                    }
                    if !rounds.is_empty() {
                        b_cur = cur_bp;
                        let (f_steps, f_curr, f_ok) = run_one_round(
                            tier, &b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache,
                        );
                        if f_ok {
                            return Some(QuarticCellChainN3Cert {
                                mode,
                                r,
                                a,
                                d_cell,
                                s_max,
                                hw_idx,
                                init_stage: st0,
                                rounds,
                                steps: f_steps,
                            });
                        }
                        last_reached = f_curr.b_stage;
                    }
                }
            }

            let max_aniso_rounds = if extended_budget { 8 } else { 4 };
            for _ in 0..max_aniso_rounds {
                if last_reached >= b_cur.sub(&BigRat::from_i128(1, 20)) {
                    break;
                }
                let b_mid = BigRat::from_f64_ceil(last_reached.to_f64() + 0.05, 10).max(ctx.b_scen.clone());
                if b_mid >= b_cur {
                    break;
                }
                let (m_steps, _m_curr, m_ok) = run_one_round(
                    tier, &b_cur, &b_mid, &b_mid, rpp_table, rpp_fj_table, rpp_sc, s2_cache,
                );
                if !m_ok {
                    break;
                }
                rounds.push(QuarticLadderRoundN3 {
                    b_mid: b_mid.clone(),
                    steps: m_steps,
                });
                b_cur = b_cur.min(b_mid);
                let (f_steps, f_curr, f_ok) = run_one_round(
                    tier, &b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache,
                );
                if f_ok {
                    return Some(QuarticCellChainN3Cert {
                        mode,
                        r,
                        a,
                        d_cell,
                        s_max,
                        hw_idx,
                        init_stage: st0,
                        rounds,
                        steps: f_steps,
                    });
                }
                last_reached = f_curr.b_stage;
            }
            last_reached_final = last_reached;
        }

        if std::env::var("LR_SYNTH_DEBUG").is_ok() {
            eprintln!(
                "    [dbg n3-w3 cell] r={} a={} d={} s_max={} w=[{:.3},{:.3}] tl={:?} ge={} last_reached={:.3} goal={:.3}",
                r, a, d_cell, s_max, w_lo.to_f64(), w_hi.to_f64(),
                tail_le_ctx.map(|(s, w)| (s, w.to_f64())), ge_list.len(),
                last_reached_final.to_f64(), ctx.b_scen.to_f64()
            );
        }
        None
    };

    // Greedy same-rank Pareto cell merging
    let mut by_r: BTreeMap<usize, Vec<(usize, u128)>> = BTreeMap::new();
    for (r, sm, dc) in dedup {
        by_r.entry(r).or_default().push((sm, dc));
    }
    let b_limit = ctx.b_scen.to_f64() - 0.35;
    let mut grouped_specs: Vec<(usize, usize, u128, Vec<(usize, u128)>)> = Vec::new();
    for (r, mut pts) in by_r {
        pts.sort_by_key(|x| x.0);
        for (sm_m, dc_m, grp) in group_same_rank_cells(
            &pts,
            WIDE_MERGE_CAP_RATIO,
            WIDE_MERGE_SM_SPREAD,
            b_limit,
            |sm, dc| est_b_s1_ign(r, sm, dc),
        ) {
            grouped_specs.push((r, sm_m, dc_m, grp));
        }
    }
    grouped_specs.sort_by_key(|g| (if g.0 == 5 || g.0 == 6 { 0usize } else { 1 }, g.0, std::cmp::Reverse(g.2)));

    let dbg = std::env::var("LR_SYNTH_DEBUG").is_ok() || std::env::var("N2_DEBUG").is_ok();
    let mut cells_out = Vec::new();
    for (r, sm_m, dc_m, grp) in grouped_specs {
        let t_c = Instant::now();
        let ok = solve_merged_group_with_fallback(
            sm_m,
            dc_m,
            &grp,
            b_limit,
            0,
            |sm, dc| est_b_s1_ign(r, sm, dc),
            |sm, dc, max_rds| {
                solve_cell_n3_deep_w3(
                    r,
                    n - sm,
                    dc,
                    sm,
                    max_rds,
                    &mut rpp_table,
                    &mut rpp_fj_table,
                    rpp_sc,
                    s2_cache,
                )
            },
            |c| c.rounds.len(),
            &mut cells_out,
        );
        if ok {
            if dbg {
                eprintln!(
                    "  [dbg n3-w3] OK group r={} a={} d={} s_max={} n_grp={} dt={:.2}s",
                    r,
                    n - sm_m,
                    dc_m,
                    sm_m,
                    grp.len(),
                    t_c.elapsed().as_secs_f64()
                );
            }
        } else {
            if dbg {
                eprintln!(
                    "  [dbg n3-w3] FAIL group r={} a={} d={} s_max={} n_grp={} dt={:.2}s",
                    r,
                    n - sm_m,
                    dc_m,
                    sm_m,
                    grp.len(),
                    t_c.elapsed().as_secs_f64()
                );
            }
            return None;
        }
    }
    let mut ov_cell = match solve_cell_n3_deep_w3(
        ov_spec.0,
        ov_spec.1,
        ov_spec.2,
        ov_spec.3,
        14,
        &mut rpp_table,
        &mut rpp_fj_table,
        rpp_sc,
        s2_cache,
    ) {
        Some(c) => c,
        None => {
            if dbg {
                eprintln!(
                    "  [dbg n3-w3] FAIL ov_cell r={} a={} d={} s_max={}",
                    ov_spec.0, ov_spec.1, ov_spec.2, ov_spec.3
                );
            }
            return None;
        }
    };

    // Prune unused rpp_table entries & remap
    let mut used = BTreeSet::new();
    for c in cells_out.iter().chain(std::iter::once(&ov_cell)) {
        for rd in &c.rounds {
            for st in &rd.steps {
                for adv in &st.advances {
                    used.insert(adv.rpp_idx);
                }
            }
        }
        for st in &c.steps {
            for adv in &st.advances {
                used.insert(adv.rpp_idx);
            }
        }
    }
    let sorted_used: Vec<usize> = used.into_iter().collect();
    let remap: HashMap<usize, usize> = sorted_used.iter().enumerate().map(|(ni, &oi)| (oi, ni)).collect();
    let pruned_rpp: Vec<QuarticRppN3DeepW3Entry> = sorted_used.iter().map(|&i| rpp_table[i].clone()).collect();
    for c in cells_out.iter_mut().chain(std::iter::once(&mut ov_cell)) {
        for rd in &mut c.rounds {
            for st in &mut rd.steps {
                for adv in &mut st.advances {
                    adv.rpp_idx = remap[&adv.rpp_idx];
                }
            }
        }
        for st in &mut c.steps {
            for adv in &mut st.advances {
                adv.rpp_idx = remap[&adv.rpp_idx];
            }
        }
    }

    Some(WIntervalChainN3DeepW3 {
        lo: w_lo.clone(),
        hi: w_hi.clone(),
        hw_table,
        rpp_table: pruned_rpp,
        cells: cells_out,
        overflow_cell: ov_cell,
    })
}

fn count_deep_and_w3_entries_in_layers(layers: &[WTailLayerN3DeepW3]) -> (usize, usize) {
    let mut n_deep = 0usize;
    let mut n_w3 = 0usize;
    for e in layers.iter().flat_map(|l| l.chains.iter()).flat_map(|iv| iv.rpp_table.iter()) {
        match e {
            QuarticRppN3DeepW3Entry::Deep(QuarticRppN3DeepEntry::AnisoN3Deep { .. }) => n_deep += 1,
            QuarticRppN3DeepW3Entry::AnisoN3DeepW3 { .. } => n_w3 += 1,
            _ => {}
        }
    }
    (n_deep, n_w3)
}

#[allow(clippy::too_many_arguments)]
fn solve_interval_with_bisect_n3_deep_w3(
    ctx: &RoundContext<'_>,
    w_lo: &BigRat,
    w_hi: &BigRat,
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    depth: usize,
    max_depth: usize,
    rpp_sc: &mut RppSubCache,
    s2_cache: &mut Stage2Cache,
    failed_memo: &mut HashSet<FailedIntervalKey>,
    extended_budget: bool,
) -> Option<Vec<WIntervalChainN3DeepW3>> {
    let fkey: FailedIntervalKey = (
        w_lo.clone(),
        w_hi.clone(),
        tail_le_ctx.map(|(s, w)| (s, w.clone())),
        ge_list.to_vec(),
        extended_budget,
    );
    if !failed_memo.contains(&fkey) {
        if let Some(iv) = solve_interval_n3_deep_w3(ctx, w_lo, w_hi, tail_le_ctx, ge_list, rpp_sc, s2_cache, extended_budget) {
            return Some(vec![iv]);
        }
        failed_memo.insert(fkey);
    }
    if depth >= max_depth {
        return None;
    }
    let mid = w_lo.add(w_hi).div(&BigRat::from_int(2));
    let mut left = solve_interval_with_bisect_n3_deep_w3(
        ctx, w_lo, &mid, tail_le_ctx, ge_list, depth + 1, max_depth, rpp_sc, s2_cache, failed_memo, extended_budget,
    )?;
    let right = solve_interval_with_bisect_n3_deep_w3(
        ctx, &mid, w_hi, tail_le_ctx, ge_list, depth + 1, max_depth, rpp_sc, s2_cache, failed_memo, extended_budget,
    )?;
    left.extend(right);
    Some(left)
}

fn solve_region_worker_n3_deep_w3(
    ctx: &RoundContext<'_>,
    reg_lo: &BigRat,
    reg_hi: &BigRat,
) -> Result<SolvedRegion, String> {
    let t_reg = Instant::now();
    let mut rpp_sc = RppSubCache::default();
    let mut s2_cache = Stage2Cache::default();
    let mut failed_memo: HashSet<FailedIntervalKey> = HashSet::new();

    let mut try_region = |ext: bool, md: usize| -> Option<SolvedRegion> {
        let tag = match (ext, md) {
            (false, _) => "",
            (true, 0) => " (ext)",
            (true, 1) => " (ext+md1)",
            (true, _) => " (ext+md2)",
        };

        // 1. Try uncut Wave N3-W3 region first
        let uncut_md = if !ctx.is_final { md.max(1) } else { 0 };
        if let Some(ivs) = solve_interval_with_bisect_n3_deep_w3(
            ctx, reg_lo, reg_hi, None, &[], 0, uncut_md, &mut rpp_sc, &mut s2_cache, &mut failed_memo, ext,
        ) {
            let layers = vec![WTailLayerN3DeepW3 {
                s_cut: 0,
                w_cut: BigRat::zero(),
                close_tail_le: false,
                chains: ivs,
            }];
            let (n_deep, n_w3) = count_deep_and_w3_entries_in_layers(&layers);
            eprintln!(
                "    [reg {:.3}..{:.3}] n3-w3 ok{} layers=1 ivs={} deep={} w3={} dt={:.2}s",
                reg_lo.to_f64(),
                reg_hi.to_f64(),
                tag,
                layers[0].chains.len(),
                n_deep,
                n_w3,
                t_reg.elapsed().as_secs_f64()
            );
            return Some(SolvedRegion::N3DeepW3(WRegionN3DeepW3 {
                lo: reg_lo.clone(),
                hi: reg_hi.clone(),
                layers,
            }));
        }

        // 2. Bottom-up telescoping WTailLayerN3DeepW3 cascade
        let p1e5 = BigRat::from_i128(1, 100_000);
        let try_cascade = |rpp_sc: &mut RppSubCache,
                           s2_cache: &mut Stage2Cache,
                           failed_memo: &mut HashSet<FailedIntervalKey>,
                           cuts_to_try: &[(usize, BigRat)]|
         -> Option<SolvedRegion> {
            let mut ge_full: Vec<(usize, BigRat)> = Vec::new();
            for (s_t, w_cut) in cuts_to_try {
                let eff_hi = reg_hi.clone().min(BigRat::from_i128(*s_t as i128, 2).add(w_cut));
                if &eff_hi >= reg_lo {
                    ge_full.insert(0, (*s_t, w_cut.clone()));
                }
            }
            if ge_full.is_empty() {
                return None;
            }
            if ge_full.len() >= 2
                && solve_interval_with_bisect_n3_deep_w3(
                    ctx, reg_lo, reg_hi, None, &ge_full, 0, md, rpp_sc, s2_cache, failed_memo, ext,
                )
                .is_none()
            {
                return None;
            }
            let mut layers: Vec<WTailLayerN3DeepW3> = Vec::new();
            let mut ge_accum: Vec<(usize, BigRat)> = Vec::new();
            for (c_idx, (s_t, w_cut)) in cuts_to_try.iter().enumerate() {
                let eff_hi = reg_hi.clone().min(BigRat::from_i128(*s_t as i128, 2).add(w_cut));
                if &eff_hi < reg_lo {
                    continue;
                }
                let le_ivs = match solve_interval_with_bisect_n3_deep_w3(
                    ctx, reg_lo, &eff_hi, Some((*s_t, w_cut)), &ge_accum, 0, md, rpp_sc, s2_cache, failed_memo, ext,
                ) {
                    Some(v) => v,
                    None => continue,
                };
                layers.push(WTailLayerN3DeepW3 {
                    s_cut: *s_t,
                    w_cut: w_cut.clone(),
                    close_tail_le: true,
                    chains: le_ivs,
                });
                ge_accum.insert(0, (*s_t, w_cut.clone()));
                if *s_t <= 3 || w_cut >= &p1e5 || c_idx + 1 == cuts_to_try.len() {
                    if let Some(term_ivs) = solve_interval_with_bisect_n3_deep_w3(
                        ctx, reg_lo, reg_hi, None, &ge_accum, 0, md, rpp_sc, s2_cache, failed_memo, ext,
                    ) {
                        layers.push(WTailLayerN3DeepW3 {
                            s_cut: 0,
                            w_cut: BigRat::zero(),
                            close_tail_le: false,
                            chains: term_ivs,
                        });
                        let (n_deep, n_w3) = count_deep_and_w3_entries_in_layers(&layers);
                        eprintln!(
                            "    [reg {:.3}..{:.3}] n3-w3 ok{} layers={} deep={} w3={} dt={:.2}s",
                            reg_lo.to_f64(),
                            reg_hi.to_f64(),
                            tag,
                            layers.len(),
                            n_deep,
                            n_w3,
                            t_reg.elapsed().as_secs_f64()
                        );
                        return Some(SolvedRegion::N3DeepW3(WRegionN3DeepW3 {
                            lo: reg_lo.clone(),
                            hi: reg_hi.clone(),
                            layers,
                        }));
                    }
                }
            }
            None
        };

        if !ctx.opts.stage1_ge.is_empty() {
            if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &ctx.opts.stage1_ge) {
                return Some(res);
            }
            if reg_lo <= &BigRat::from_int(3) && !ctx.opts.stage1_ge.iter().any(|(s, _)| *s >= 5) {
                let mut cuts_ge56 = ctx.opts.stage1_ge.clone();
                cuts_ge56.push((5, BigRat::from_i128(1, 100)));
                cuts_ge56.push((6, BigRat::from_i128(1, 100)));
                if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &cuts_ge56) {
                    return Some(res);
                }
            }
        }
        if reg_lo <= &BigRat::from_i128(21, 10) {
            let mut cuts = low_w_s2_cascade();
            cuts.extend(ctx.opts.stage1_ge.iter().cloned());
            if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &cuts) {
                return Some(res);
            }
            if reg_lo <= &BigRat::from_i128(3, 2) {
                let mut dense_cuts = low_w_s2_cascade_dense();
                dense_cuts.extend(ctx.opts.stage1_ge.iter().cloned());
                if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &dense_cuts) {
                    return Some(res);
                }
            }
        }

        // 3. Last resort: uncut bisect
        if let Some(ivs2) = solve_interval_with_bisect_n3_deep_w3(
            ctx, reg_lo, reg_hi, None, &[], 0, md.max(1), &mut rpp_sc, &mut s2_cache, &mut failed_memo, ext,
        ) {
            let layers = vec![WTailLayerN3DeepW3 {
                s_cut: 0,
                w_cut: BigRat::zero(),
                close_tail_le: false,
                chains: ivs2,
            }];
            let (n_deep, n_w3) = count_deep_and_w3_entries_in_layers(&layers);
            eprintln!(
                "    [reg {:.3}..{:.3}] n3-w3 ok{} layers=1 ivs={} deep={} w3={} dt={:.2}s",
                reg_lo.to_f64(),
                reg_hi.to_f64(),
                tag,
                layers[0].chains.len(),
                n_deep,
                n_w3,
                t_reg.elapsed().as_secs_f64()
            );
            return Some(SolvedRegion::N3DeepW3(WRegionN3DeepW3 {
                lo: reg_lo.clone(),
                hi: reg_hi.clone(),
                layers,
            }));
        }
        None
    };

    if let Some(res) = try_region(false, 0) {
        return Ok(res);
    }
    eprintln!(
        "    [reg {:.3}..{:.3}] n3-w3 default failed (final={}, B={:.2}); retrying extended budget",
        reg_lo.to_f64(),
        reg_hi.to_f64(),
        ctx.is_final,
        ctx.b_round.to_f64()
    );
    if let Some(res) = try_region(true, 0) {
        return Ok(res);
    }
    if let Some(res) = try_region(true, 1) {
        return Ok(res);
    }
    if let Some(res) = try_region(true, 2) {
        return Ok(res);
    }
    Err(format!(
        "Failed to close N3-W3 region [{}, {}] at n={} B={} (bPrior={:?})",
        reg_lo, reg_hi, ctx.n, ctx.b_round, ctx.b_prior
    ))
}

// ============================================================================
// 2e. Wave N3-W4 Solver (`QuarticN3DeepHkz3LiftKernel` — 3-step HKZ-3 lifts tag `4` + Pure-Iso Vor2D)
// ============================================================================

fn count_w4_entries_in_layers(n: usize, layers: &[WTailLayerN3DeepHkz3]) -> (usize, usize) {
    let mut n_tag4 = 0usize;
    let mut n_pure_iso = 0usize;
    for l in layers {
        for iv in &l.chains {
            for e in &iv.rpp_table {
                if matches!(e, QuarticRppN3DeepHkz3Entry::AnisoN3DeepHkz3 { .. }) {
                    n_tag4 += 1;
                    if is_pure_iso_rpp_n3_deep_hkz3(n, e) {
                        n_pure_iso += 1;
                    }
                }
            }
        }
    }
    (n_tag4, n_pure_iso)
}

#[allow(clippy::too_many_arguments)]
fn solve_interval_n3_w4(
    ctx: &RoundContext<'_>,
    w_lo: &BigRat,
    w_hi: &BigRat,
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    rpp_sc: &mut RppSubCache,
    s2_cache: &mut Stage2Cache,
    extended_budget: bool,
) -> Option<WIntervalChainN3DeepHkz3> {
    let n = ctx.n;
    let r_hi = ctx.r_hi;
    let mut rank_set: BTreeSet<usize> = ctx.active_cells.iter().map(|&(r, _, _)| r).collect();
    rank_set.insert(r_hi);
    let ranks: Vec<usize> = rank_set.into_iter().collect();
    let hw_table = compute_best_hw_all_ranks_cached(n, &ranks, w_lo, w_hi, ctx.calc_table, tail_le_ctx, rpp_sc);
    let hw_idx_by_r: HashMap<usize, usize> = hw_table.iter().enumerate().map(|(i, e)| (e.r, i)).collect();

    let dedup = pareto_dedup_cells(n, ctx.active_cells);
    let ov_d = (max_odd_le(n) as u128).pow(r_hi as u32);
    let ov_spec = (r_hi, n, ov_d, n - 1 - r_hi);

    let mut rpp_table: Vec<QuarticRppN3DeepHkz3Entry> = Vec::new();
    let mut rpp_fj_table: Vec<BigRat> = Vec::new();
    let mut ign_rpp_cache: HashMap<(usize, usize), (BigRat, usize)> = HashMap::new();
    let mut pure_iso_cache: HashMap<(usize, usize), (BigRat, usize)> = HashMap::new();
    let mut aniso_n3_cache: HashMap<(usize, usize, Option<i32>, Vec<BigRat>), (BigRat, usize)> = HashMap::new();
    let mut aniso_w4_cache: HashMap<(usize, usize, Option<i32>, Vec<BigRat>), (BigRat, usize)> = HashMap::new();

    let (s_cut_head, wf_cut_head) = ge_list
        .first()
        .map(|(a, b)| (*a, b.clone()))
        .unwrap_or((0, BigRat::zero()));
    let half = BigRat::half();
    let five = BigRat::from_int(5);
    let four = BigRat::from_int(4);

    let mut get_ign_rpp = |j: usize,
                           s_max: usize,
                           rpp_table: &mut Vec<QuarticRppN3DeepHkz3Entry>,
                           rpp_fj_table: &mut Vec<BigRat>,
                           rpp_sc: &mut RppSubCache|
     -> (BigRat, usize) {
        let s_cap = (j - 1).min(s_max);
        let key = (j, s_cap);
        if let Some(v) = ign_rpp_cache.get(&key) {
            return v.clone();
        }
        let r_den = if w_lo >= &half && w_hi <= &five && j <= 3 { 100_000 } else { 10_000 };
        let sc_key = (j, s_cap, w_lo.clone(), w_hi.clone(), s_cut_head, wf_cut_head.clone(), r_den);
        let (r_rad, rows) = if let Some(v) = rpp_sc.ign_b.get(&sc_key) {
            v.clone()
        } else {
            let v = synthesize_rpp_level_tang_bounded(n, j, s_cap, s_cut_head, w_lo, w_hi, &wf_cut_head, r_den);
            rpp_sc.ign_b.insert(sc_key, v.clone());
            v
        };
        let ent_smax = if s_cap == j - 1 { n } else { s_cap };
        let idx = rpp_table.len();
        let fj = four.mul(&r_rad.sq());
        rpp_table.push(QuarticRppN3DeepHkz3Entry::Deep(QuarticRppN3DeepEntry::N3(
            QuarticRppN3Entry::Ign(QuarticRppEntryIgnition {
                j,
                s_max: ent_smax,
                r_rad: r_rad.clone(),
                rows,
            }),
        )));
        rpp_fj_table.push(fj);
        ign_rpp_cache.insert(key, (r_rad.clone(), idx));
        (r_rad, idx)
    };

    let mut get_pure_iso_rpp = |j: usize,
                                s_max: usize,
                                rpp_table: &mut Vec<QuarticRppN3DeepHkz3Entry>,
                                rpp_fj_table: &mut Vec<BigRat>,
                                rpp_sc: &mut RppSubCache|
     -> (BigRat, usize) {
        let s_cap = (j - 1).min(s_max);
        let key = (j, s_cap);
        if let Some(v) = pure_iso_cache.get(&key) {
            return v.clone();
        }
        let ent_smax = if s_cap == j - 1 { n } else { s_cap };
        let (fj, ent) = synthesize_rpp_n3_deep_hkz3_pure_iso_entry(
            n, j, ent_smax, w_lo, w_hi, ge_list, ctx.opts.rpp_steps, rpp_sc,
        );
        let idx = rpp_table.len();
        rpp_table.push(ent);
        rpp_fj_table.push(fj.clone());
        pure_iso_cache.insert(key, (fj.clone(), idx));
        (fj, idx)
    };

    let mut get_rpp_entry = |use_w4: bool,
                             j: usize,
                             s_max: usize,
                             prev_fs: &[BigRat],
                             k_t3w_req: Option<i32>,
                             rpp_table: &mut Vec<QuarticRppN3DeepHkz3Entry>,
                             rpp_fj_table: &mut Vec<BigRat>,
                             rpp_sc: &mut RppSubCache|
     -> (BigRat, usize) {
        let pf_floor: Vec<BigRat> = prev_fs
            .iter()
            .take(j.saturating_sub(1))
            .map(|x| x.floor_sig(ctx.opts.prefix_sig))
            .collect();
        let key = (j, s_max, k_t3w_req, pf_floor.clone());
        if !use_w4 {
            if let Some(v) = aniso_n3_cache.get(&key) {
                return v.clone();
            }
            let (fj, ent) = synthesize_rpp_n3_entry(
                n, j, s_max, w_lo, w_hi, ge_list, &pf_floor, k_t3w_req, ctx.opts.rpp_steps, rpp_sc,
            );
            let idx = rpp_table.len();
            rpp_table.push(QuarticRppN3DeepHkz3Entry::Deep(QuarticRppN3DeepEntry::N3(ent)));
            rpp_fj_table.push(fj.clone());
            aniso_n3_cache.insert(key, (fj.clone(), idx));
            (fj, idx)
        } else {
            if let Some(v) = aniso_w4_cache.get(&key) {
                return v.clone();
            }
            let (fj, ent) = synthesize_rpp_n3_deep_hkz3_entry(
                n, j, s_max, w_lo, w_hi, ge_list, &pf_floor, k_t3w_req, ctx.opts.rpp_steps, rpp_sc,
            );
            let idx = rpp_table.len();
            rpp_table.push(ent);
            rpp_fj_table.push(fj.clone());
            aniso_w4_cache.insert(key, (fj.clone(), idx));
            (fj, idx)
        }
    };

    let max_j = n - 1 - *ranks.iter().min().unwrap();
    let rps_f = compute_rpp_per_s_f(n, max_j, w_lo.to_f64(), w_hi.to_f64(), s_cut_head, wf_cut_head.to_f64());

    let est_b_s1_ign = |r: usize, s_max: usize, d_cell: u128| -> f64 {
        let m_rk = n - 1 - r;
        let fcap_f: Vec<f64> = (1..=m_rk)
            .map(|j| {
                let lim = (j - 1).min(s_max);
                let mr = rps_f[j][..=lim].iter().cloned().fold(f64::INFINITY, f64::min);
                4.0 * mr * mr
            })
            .collect();
        let lp = eval_pooling_log_plast_mode(&fcap_f, true, true);
        let h_val = &hw_table[hw_idx_by_r[&r]].h_val;
        0.5 * (n as f64) * ((d_cell as f64).ln() - h_val.log_abs_f64() - lp)
    };

    let mut solve_cell_n3_w4 = |r: usize,
                                a: usize,
                                d_cell: u128,
                                s_max: usize,
                                max_rounds: usize,
                                rpp_table: &mut Vec<QuarticRppN3DeepHkz3Entry>,
                                rpp_fj_table: &mut Vec<BigRat>,
                                rpp_sc: &mut RppSubCache,
                                s2_cache: &mut Stage2Cache|
     -> Option<QuarticCellChainN3Cert> {
        let m = n - 1 - r;
        let hw_idx = hw_idx_by_r[&r];
        let h_val = hw_table[hw_idx].h_val.clone();
        let mut r_rad_ign = vec![BigRat::zero(); m + 1];
        let mut rpp_idx_ign = vec![0usize; m + 1];
        for j in 1..=m {
            let (rr, ridx) = get_ign_rpp(j, s_max, rpp_table, rpp_fj_table, rpp_sc);
            r_rad_ign[j] = rr;
            rpp_idx_ign[j] = ridx;
        }

        // 1. Fast .ign primary path (tag 0)
        if est_b_s1_ign(r, s_max, d_cell) <= ctx.b_scen.to_f64() + 0.15 {
            if tail_le_ctx.is_none() && ge_list.is_empty() {
                if let Some(c_ign) = synthesize_cell_chain_ign(
                    n, r, s_max, d_cell, hw_idx, &h_val, w_lo, w_hi, &r_rad_ign, &rpp_idx_ign,
                    ctx.b_scen, ctx.b_round, ctx.n_q, ctx.d_base, ctx.facs, ctx.pdd_losses,
                    max_rounds, ctx.b_prior, ctx.subset_dmax, s2_cache,
                ) {
                    return Some(wrap_ign_cell_to_n3(c_ign));
                }
            }
            let mode_order = if !ctx.is_final {
                [PoolMode::Vor2D, PoolMode::Hkz3]
            } else {
                [PoolMode::Hkz3, PoolMode::Vor2D]
            };
            for mode_try in mode_order {
                if let Some(c_n3) = synthesize_cell_chain_n3_ign(
                    mode_try,
                    n,
                    r,
                    a,
                    s_max,
                    d_cell,
                    hw_idx,
                    &h_val,
                    w_lo,
                    w_hi,
                    &r_rad_ign,
                    &rpp_idx_ign,
                    ctx.b_prior,
                    ctx.b_scen,
                    ctx.b_round,
                    ctx.n_q,
                    ctx.d_base,
                    ctx.facs,
                    ctx.pdd_losses,
                    ctx.subset_dmax,
                    tail_le_ctx,
                    ge_list,
                    max_rounds.max(if !ctx.is_final { 12 } else { 4 }),
                    extended_budget,
                    s2_cache,
                ) {
                    return Some(c_n3);
                }
            }
        }

        // 1b. Zero-loss Pure-Iso Vor2D upgrade when ge_list.len() >= 2!
        // Uses FULL ge_list on purely-isotropic tag-4 entries under PoolMode::Vor2D (`vor2dCert16N3`).
        let x_val = BigRat::from_int((4 * n * n) as i128)
            .mul(&BigRat::from_int(d_cell as i128))
            .div(&h_val)
            .ceil_sig(7);
        let fs0: Vec<BigRat> = (1..=m).map(|j| stage0_fj_q(n, j)).collect();
        let fcap_ign: Vec<BigRat> = (1..=m).map(|j| four.mul(&r_rad_ign[j].sq())).collect();
        if ge_list.len() >= 2 && m >= 2 && s_max >= 1 {
            let mut fcap_piso = vec![BigRat::zero(); m];
            let mut idx_piso = vec![0usize; m + 1];
            let mut any_strict_piso = false;
            for j in 1..=m {
                let (fj_p, idx_p) = get_pure_iso_rpp(j, s_max, rpp_table, rpp_fj_table, rpp_sc);
                if fj_p > fcap_ign[j - 1] {
                    fcap_piso[j - 1] = fj_p;
                    idx_piso[j] = idx_p;
                    any_strict_piso = true;
                } else {
                    fcap_piso[j - 1] = fcap_ign[j - 1].clone();
                    idx_piso[j] = rpp_idx_ign[j];
                }
            }
            if any_strict_piso {
                if let Some(st0_v) = build_stage_row_mode(PoolMode::Vor2D, n, r, d_cell, &x_val, &fs0, None, true) {
                    if let Some(st_top_v) =
                        build_stage_row_mode(PoolMode::Vor2D, n, r, d_cell, &x_val, &fcap_piso, None, true)
                    {
                        if &st_top_v.b_stage <= ctx.b_scen {
                            let mut b_cur_v = ctx
                                .b_prior
                                .map_or(st0_v.b_stage.clone(), |bp| bp.clone().min(st0_v.b_stage.clone()));
                            let mut curr_v = st0_v.clone();
                            let mut steps_v: Vec<QuarticStageStepN3> = Vec::new();
                            let mut rounds_v: Vec<QuarticLadderRoundN3> = Vec::new();
                            let max_v_iters = if extended_budget { 12 } else { 6 };
                            let mut closed_v = &curr_v.b_stage <= ctx.b_scen;
                            for _rd in 0..=max_rounds.min(4) {
                                if closed_v {
                                    break;
                                }
                                let mut rd_steps: Vec<QuarticStageStepN3> = Vec::new();
                                curr_v = st0_v.clone();
                                for _ in 0..max_v_iters {
                                    let p_prev = curr_v.row.ps_nat[m - 1].clone();
                                    let b0 = b_cur_v.clone().min(curr_v.b_stage.clone());
                                    let mut next_fs = curr_v.row.fs.clone();
                                    let mut advances = Vec::new();
                                    let mut progressed = false;
                                    for j_idx in 0..m {
                                        let j = j_idx + 1;
                                        let f_prev = &curr_v.row.fs[j_idx];
                                        let f_full = BigRat::from_i128(
                                            (fcap_piso[j_idx].to_f64() * 1_000_000.0).floor() as i128,
                                            1_000_000,
                                        );
                                        if &f_full <= f_prev {
                                            continue;
                                        }
                                        let k_max = if s_max < j { n - j - 1 } else { n - j };
                                        let try_v = |f_val: &BigRat, s2_cache: &mut Stage2Cache|
                                         -> Option<(usize, Vec<(usize, QuarticStage2WitnessFused)>)> {
                                            let (use_idx, is_ign_rpp) = if f_val <= &fcap_ign[j_idx] {
                                                (rpp_idx_ign[j], true)
                                            } else {
                                                (
                                                    idx_piso[j],
                                                    matches!(
                                                        rpp_table[idx_piso[j]],
                                                        QuarticRppN3DeepHkz3Entry::Deep(
                                                            QuarticRppN3DeepEntry::N3(QuarticRppN3Entry::Ign(_))
                                                        )
                                                    ),
                                                )
                                            };
                                            let mut s2_certs = Vec::new();
                                            for k_sz in (2..=k_max).rev() {
                                                if check_t3w_fj_closed(n as i32, k_sz as i32, f_val) {
                                                    continue;
                                                }
                                                let wc = synthesize_stage2_witness_n3(
                                                    PoolMode::Vor2D, n, k_sz, r, m, j, d_cell, &p_prev,
                                                    w_lo, w_hi, f_val, &b0, ctx.b_round, ctx.n_q, ctx.facs,
                                                    tail_le_ctx, ge_list, ctx.subset_dmax, is_ign_rpp, true,
                                                    s2_cache,
                                                )?;
                                                s2_certs.push((k_sz, wc));
                                            }
                                            s2_certs.reverse();
                                            Some((use_idx, s2_certs))
                                        };
                                        let mut chosen = None;
                                        if let Some((u_idx, cs2)) = try_v(&f_full, s2_cache) {
                                            chosen = Some((f_full, u_idx, cs2));
                                        } else {
                                            let lo_f = f_prev.to_f64();
                                            let hi_f = f_full.to_f64();
                                            for &alpha in &[0.75_f64, 0.50, 0.25, 0.10] {
                                                let cand_f = if lo_f > 0.0 {
                                                    lo_f.powf(1.0 - alpha) * hi_f.powf(alpha)
                                                } else {
                                                    lo_f + alpha * (hi_f - lo_f)
                                                };
                                                let cand_q = BigRat::from_i128(
                                                    (cand_f * 1_000_000.0).floor() as i128,
                                                    1_000_000,
                                                );
                                                if &cand_q <= f_prev || cand_q >= f_full {
                                                    continue;
                                                }
                                                if let Some((u_idx, cs2)) = try_v(&cand_q, s2_cache) {
                                                    chosen = Some((cand_q, u_idx, cs2));
                                                    break;
                                                }
                                            }
                                        }
                                        if let Some((cf, u_idx, cs2)) = chosen {
                                            next_fs[j_idx] = cf;
                                            advances.push(QuarticLevelAdvanceN3 {
                                                j_idx,
                                                rpp_idx: u_idx,
                                                s2_certs: cs2,
                                            });
                                            progressed = true;
                                        }
                                    }
                                    if !progressed {
                                        break;
                                    }
                                    let st_next = match build_stage_row_mode(
                                        PoolMode::Vor2D, n, r, d_cell, &x_val, &next_fs, Some(ctx.b_scen), true,
                                    ) {
                                        Some(s) => s,
                                        None => break,
                                    };
                                    rd_steps.push(QuarticStageStepN3 {
                                        next: st_next.clone(),
                                        advances,
                                    });
                                    let prev_b = curr_v.b_stage.clone();
                                    curr_v = st_next;
                                    if &curr_v.b_stage <= ctx.b_scen {
                                        closed_v = true;
                                        break;
                                    }
                                    if prev_b.sub(&curr_v.b_stage).to_f64() < 0.01 {
                                        break;
                                    }
                                }
                                if closed_v {
                                    steps_v = rd_steps;
                                    break;
                                }
                                if curr_v.b_stage >= b_cur_v.sub(&BigRat::from_i128(1, 20)) || rd_steps.is_empty() {
                                    break;
                                }
                                let b_mid = curr_v.b_stage.clone();
                                rounds_v.push(QuarticLadderRoundN3 {
                                    b_mid: b_mid.clone(),
                                    steps: rd_steps,
                                });
                                b_cur_v = b_cur_v.min(b_mid);
                            }
                            if closed_v {
                                return Some(QuarticCellChainN3Cert {
                                    mode: PoolMode::Vor2D,
                                    r,
                                    a,
                                    d_cell,
                                    s_max,
                                    hw_idx,
                                    init_stage: st0_v,
                                    rounds: rounds_v,
                                    steps: steps_v,
                                });
                            }
                        }
                    }
                }
            }
        }

        if !ctx.is_final && !extended_budget {
            return None;
        }

        // 2. Fast-path-first: try QCert3 tags 0..2 (.anisoN3) FIRST; then tag 4 (.anisoN3DeepHkz3,
        // 3-step HKZ-3 lifts + deep rank-3) if tags 0..2 do NOT close this cell!
        let mode = PoolMode::Hkz3;
        let st0 = build_stage_row_mode(mode, n, r, d_cell, &x_val, &fs0, None, true)?;
        let b_cur_init = ctx.b_prior.map_or(st0.b_stage.clone(), |bp| bp.clone().min(st0.b_stage.clone()));
        if &st0.b_stage <= ctx.b_scen {
            return Some(QuarticCellChainN3Cert {
                mode,
                r,
                a,
                d_cell,
                s_max,
                hw_idx,
                init_stage: st0,
                rounds: Vec::new(),
                steps: Vec::new(),
            });
        }
        let st_ign_top = build_stage_row_mode(mode, n, r, d_cell, &x_val, &fcap_ign, None, true);
        let f0_f: Vec<f64> = fs0.iter().map(|v| v.to_f64()).collect();
        let fcap_ign_f: Vec<f64> = fcap_ign.iter().map(|v| v.to_f64()).collect();
        let log_nq_f = ctx.n_q.log_f64();
        let log_d_base = (ctx.d_base as f64).ln();

        let mut run_one_round = |use_w4: bool,
                                 b_cur_in: &BigRat,
                                 b_goal_in: &BigRat,
                                 b_low_in: &BigRat,
                                 rpp_table: &mut Vec<QuarticRppN3DeepHkz3Entry>,
                                 rpp_fj_table: &mut Vec<BigRat>,
                                 rpp_sc: &mut RppSubCache,
                                 s2_cache: &mut Stage2Cache|
         -> (Vec<QuarticStageStepN3>, QuarticStageRow, bool) {
            let mut curr = st0.clone();
            let mut steps: Vec<QuarticStageStepN3> = Vec::new();

            // Phase 2A: Warm-start with .ign steps when no tail_le_ctx / ge_list
            if tail_le_ctx.is_none() && ge_list.is_empty() {
                if let Some(ref st_top) = st_ign_top {
                    if st_top.b_stage < st0.b_stage.sub(&BigRat::one()) {
                        let (_, ba_nolad) = float_ign_round_closes(
                            mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                            b_cur_in.to_f64(), b_low_in.to_f64(), log_nq_f, log_d_base,
                            ctx.pdd_losses, ctx.subset_dmax, 0.02, false, s2_cache,
                        );
                        let (_, ba_lad) = float_ign_round_closes(
                            mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                            b_cur_in.to_f64(), b_low_in.to_f64(), log_nq_f, log_d_base,
                            ctx.pdd_losses, ctx.subset_dmax, 0.02, true, s2_cache,
                        );
                        let mut ign_steps = None;
                        for add_q in [BigRat::half(), BigRat::from_int(4), BigRat::from_int(12), BigRat::from_int(30)] {
                            let b_ign_goal = b_goal_in.clone().max(st_top.b_stage.add(&add_q));
                            if b_ign_goal >= st0.b_stage {
                                continue;
                            }
                            let pl_chosen = if ba_nolad <= b_ign_goal.to_f64() + 0.05 {
                                false
                            } else if ba_lad <= b_ign_goal.to_f64() + 0.05 {
                                true
                            } else {
                                continue;
                            };
                            ign_steps = synthesize_round_steps_rational(
                                mode, n, r, d_cell, s_max, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                                &rpp_idx_ign, b_cur_in, &b_ign_goal, b_low_in, ctx.n_q, ctx.d_base,
                                ctx.facs, ctx.pdd_losses, pl_chosen, ctx.subset_dmax, s2_cache,
                            );
                            if ign_steps.is_some() {
                                break;
                            }
                        }
                        if let Some(ists) = ign_steps {
                            let wrapped = wrap_ign_steps_to_n3(ists);
                            if let Some(last) = wrapped.last() {
                                curr = last.next.clone();
                            }
                            steps.extend(wrapped);
                            if &curr.b_stage <= b_goal_in {
                                return (steps, curr, true);
                            }
                        }
                    }
                }
            }

            // Phase 2B: .anisoN3 (fast path) or .anisoN3DeepHkz3 (tag 4, 3-step HKZ-3 lifts)
            let n3_step_iters = if extended_budget {
                if steps.is_empty() { 24 } else { 12 }
            } else if steps.is_empty() {
                14
            } else {
                6
            };
            let n3_stall_thresh = if extended_budget { 0.003 } else { 0.01 };

            for _ in 0..n3_step_iters {
                let p_prev = curr.row.ps_nat[m - 1].clone();
                let b0 = b_cur_in.clone().min(curr.b_stage.clone());
                let prev_fs_t = curr.row.fs.clone();
                let mut next_fs = curr.row.fs.clone();
                let mut advances = Vec::new();
                let mut progressed = false;

                for j_idx in 0..m {
                    let j = j_idx + 1;
                    let f_prev = &curr.row.fs[j_idx];
                    let k_max = if s_max < j { n - j - 1 } else { n - j };
                    let mut k_req: Option<i32> = None;
                    let mut chosen_f = None;
                    let mut chosen_s2 = None;
                    let mut chosen_rpp_idx = 0usize;

                    for _k_try in 0..4 {
                        let (f_cand, rpp_idx) =
                            get_rpp_entry(use_w4, j, s_max, &prev_fs_t, k_req, rpp_table, rpp_fj_table, rpp_sc);
                        if &f_cand <= f_prev {
                            break;
                        }
                        let r_t3w_sq = match &rpp_table[rpp_idx] {
                            QuarticRppN3DeepHkz3Entry::AnisoN3DeepHkz3 { r_t3w_sq, .. } => r_t3w_sq.clone(),
                            QuarticRppN3DeepHkz3Entry::Deep(QuarticRppN3DeepEntry::AnisoN3Deep { r_t3w_sq, .. }) => {
                                r_t3w_sq.clone()
                            }
                            QuarticRppN3DeepHkz3Entry::Deep(QuarticRppN3DeepEntry::N3(
                                QuarticRppN3Entry::AnisoN3 { r_t3w_sq, .. },
                            )) => r_t3w_sq.clone(),
                            QuarticRppN3DeepHkz3Entry::Deep(QuarticRppN3DeepEntry::N3(
                                QuarticRppN3Entry::N2(QuarticRppN2Entry::AnisoFull { r_t3w_sq, .. }),
                            )) => r_t3w_sq.clone(),
                            _ => BigRat::zero(),
                        };

                        let try_fj = |f_val: &BigRat,
                                      rpp_table: &[QuarticRppN3DeepHkz3Entry],
                                      s2_cache: &mut Stage2Cache|
                         -> (Option<Vec<(usize, QuarticStage2WitnessFused)>>, Option<usize>, usize) {
                            let (use_rpp_idx, rt_sq_use, is_ign_rpp) = if f_val <= &fcap_ign[j_idx] {
                                (rpp_idx_ign[j], BigRat::zero(), true)
                            } else {
                                if !check_rpp_n3_deep_hkz3_entry_fj_bound(&rpp_table[rpp_idx], f_val, &prev_fs_t) {
                                    return (None, None, rpp_idx);
                                }
                                (
                                    rpp_idx,
                                    r_t3w_sq.clone(),
                                    matches!(
                                        rpp_table[rpp_idx],
                                        QuarticRppN3DeepHkz3Entry::Deep(QuarticRppN3DeepEntry::N3(
                                            QuarticRppN3Entry::Ign(_)
                                        ))
                                    ),
                                )
                            };
                            let eff_fj = f_val.clone().max(four.mul(&rt_sq_use));
                            let allow_rho = &eff_fj <= f_val;
                            let mut s2_certs = Vec::new();
                            for k_sz in (2..=k_max).rev() {
                                if check_t3w_fj_closed(n as i32, k_sz as i32, &eff_fj) {
                                    continue;
                                }
                                match synthesize_stage2_witness_n3(
                                    mode, n, k_sz, r, m, j, d_cell, &p_prev, w_lo, w_hi, f_val, &b0,
                                    b_low_in, ctx.n_q, ctx.facs, tail_le_ctx, ge_list, ctx.subset_dmax,
                                    is_ign_rpp, allow_rho, s2_cache,
                                ) {
                                    Some(wc) => s2_certs.push((k_sz, wc)),
                                    None => return (None, Some(k_sz), use_rpp_idx),
                                }
                            }
                            s2_certs.reverse();
                            (Some(s2_certs), None, use_rpp_idx)
                        };

                        let f_full = BigRat::from_i128((f_cand.to_f64() * 1_000_000.0).floor() as i128, 1_000_000);
                        if &f_full <= f_prev {
                            break;
                        }
                        let (s2_res, k_fail, use_idx) = try_fj(&f_full, rpp_table, s2_cache);
                        if let Some(s2) = s2_res {
                            chosen_f = Some(f_full);
                            chosen_s2 = Some(s2);
                            chosen_rpp_idx = use_idx;
                            break;
                        }
                        if let Some(kf) = k_fail {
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
                        }
                        let f_ign_q = BigRat::from_i128((fcap_ign[j_idx].to_f64() * 1_000_000.0).floor() as i128, 1_000_000);
                        if f_prev < &f_ign_q && f_ign_q < f_full {
                            let (s2_ign, _, use_ign) = try_fj(&f_ign_q, rpp_table, s2_cache);
                            if let Some(s2) = s2_ign {
                                chosen_f = Some(f_ign_q);
                                chosen_s2 = Some(s2);
                                chosen_rpp_idx = use_ign;
                                break;
                            }
                        }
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
                            let (s2_mid, _, use_mid) = try_fj(&cand_q, rpp_table, s2_cache);
                            if let Some(s2) = s2_mid {
                                chosen_f = Some(cand_q);
                                chosen_s2 = Some(s2);
                                chosen_rpp_idx = use_mid;
                                break;
                            }
                        }
                        if chosen_f.is_none() && f_prev < &f_ign_q {
                            let hi_ign_f = f_ign_q.to_f64();
                            for &alpha in &[0.75_f64, 0.50, 0.25, 0.12, 0.05] {
                                let cand_f = if lo_f > 0.0 {
                                    lo_f.powf(1.0 - alpha) * hi_ign_f.powf(alpha)
                                } else {
                                    lo_f + alpha * (hi_ign_f - lo_f)
                                };
                                let cand_q = BigRat::from_i128((cand_f * 1_000_000.0).floor() as i128, 1_000_000);
                                if &cand_q <= f_prev || cand_q >= f_ign_q {
                                    continue;
                                }
                                let (s2_mid, _, use_mid) = try_fj(&cand_q, rpp_table, s2_cache);
                                if let Some(s2) = s2_mid {
                                    chosen_f = Some(cand_q);
                                    chosen_s2 = Some(s2);
                                    chosen_rpp_idx = use_mid;
                                    break;
                                }
                            }
                        }
                        break;
                    }

                    if let (Some(cf), Some(cs2)) = (chosen_f, chosen_s2) {
                        next_fs[j_idx] = cf;
                        advances.push(QuarticLevelAdvanceN3 {
                            j_idx,
                            rpp_idx: chosen_rpp_idx,
                            s2_certs: cs2,
                        });
                        progressed = true;
                    }
                }

                if !progressed {
                    break;
                }
                let st_next = match build_stage_row_mode(mode, n, r, d_cell, &x_val, &next_fs, Some(b_goal_in), true) {
                    Some(s) => s,
                    None => break,
                };
                steps.push(QuarticStageStepN3 {
                    next: st_next.clone(),
                    advances,
                });
                let prev_b = curr.b_stage.clone();
                curr = st_next;
                if &curr.b_stage <= b_goal_in {
                    return (steps, curr, true);
                }
                if prev_b.sub(&curr.b_stage).to_f64() < n3_stall_thresh {
                    break;
                }
            }
            (steps, curr, false)
        };

        let mut last_reached_final = st0.b_stage.clone();
        // Fast path first: `use_w4 = false` (QCert3 tags 0..2), then `use_w4 = true` (tag 4 .anisoN3DeepHkz3)
        for use_w4 in [false, true] {
            let mut b_cur = b_cur_init.clone();
            let (d_steps, d_curr, d_ok) = run_one_round(
                use_w4, &b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache,
            );
            if d_ok {
                return Some(QuarticCellChainN3Cert {
                    mode,
                    r,
                    a,
                    d_cell,
                    s_max,
                    hw_idx,
                    init_stage: st0,
                    rounds: Vec::new(),
                    steps: d_steps,
                });
            }
            let mut last_reached = d_curr.b_stage;

            let mut rounds: Vec<QuarticLadderRoundN3> = Vec::new();
            if let Some(ref st_top) = st_ign_top {
                if tail_le_ctx.is_none() && ge_list.is_empty() && st_top.b_stage < b_cur.sub(&BigRat::from_i128(3, 2)) {
                    let mut cur_bp = b_cur.clone();
                    for _ in 0..10 {
                        let (_, ba_v) = float_ign_round_closes(
                            mode, n, r, s_max, d_cell, &h_val, w_lo, w_hi, &f0_f, &fcap_ign_f,
                            cur_bp.to_f64(), cur_bp.to_f64() - 10.0, log_nq_f, log_d_base,
                            ctx.pdd_losses, ctx.subset_dmax, 0.02, true, s2_cache,
                        );
                        let b_mid_f = (ba_v + 0.15).max(ctx.b_scen.to_f64() + 0.05);
                        if b_mid_f >= cur_bp.to_f64() - 0.15 {
                            break;
                        }
                        let b_mid = BigRat::from_f64_ceil(b_mid_f, 10);
                        let mut ps = synthesize_round_steps_rational(
                            mode, n, r, d_cell, s_max, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                            &rpp_idx_ign, &cur_bp, &b_mid, &b_mid, ctx.n_q, ctx.d_base,
                            ctx.facs, ctx.pdd_losses, false, ctx.subset_dmax, s2_cache,
                        );
                        if ps.is_none() {
                            ps = synthesize_round_steps_rational(
                                mode, n, r, d_cell, s_max, &x_val, w_lo, w_hi, &st0, &fcap_ign,
                                &rpp_idx_ign, &cur_bp, &b_mid, &b_mid, ctx.n_q, ctx.d_base,
                                ctx.facs, ctx.pdd_losses, true, ctx.subset_dmax, s2_cache,
                            );
                        }
                        let ps = match ps {
                            Some(v) => v,
                            None => break,
                        };
                        let b_act = b_mid.clone();
                        rounds.push(QuarticLadderRoundN3 {
                            b_mid: b_act.clone(),
                            steps: wrap_ign_steps_to_n3(ps),
                        });
                        cur_bp = cur_bp.min(b_act);
                        if cur_bp <= st_top.b_stage.add(&BigRat::half()) {
                            break;
                        }
                    }
                    if !rounds.is_empty() {
                        b_cur = cur_bp;
                        let (f_steps, f_curr, f_ok) = run_one_round(
                            use_w4, &b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache,
                        );
                        if f_ok {
                            return Some(QuarticCellChainN3Cert {
                                mode,
                                r,
                                a,
                                d_cell,
                                s_max,
                                hw_idx,
                                init_stage: st0,
                                rounds,
                                steps: f_steps,
                            });
                        }
                        last_reached = f_curr.b_stage;
                    }
                }
            }

            let max_aniso_rounds = if extended_budget { 8 } else { 4 };
            for _ in 0..max_aniso_rounds {
                if last_reached >= b_cur.sub(&BigRat::from_i128(1, 20)) {
                    break;
                }
                let b_mid = BigRat::from_f64_ceil(last_reached.to_f64() + 0.05, 10).max(ctx.b_scen.clone());
                if b_mid >= b_cur {
                    break;
                }
                let (m_steps, _m_curr, m_ok) = run_one_round(
                    use_w4, &b_cur, &b_mid, &b_mid, rpp_table, rpp_fj_table, rpp_sc, s2_cache,
                );
                if !m_ok {
                    break;
                }
                rounds.push(QuarticLadderRoundN3 {
                    b_mid: b_mid.clone(),
                    steps: m_steps,
                });
                b_cur = b_cur.min(b_mid);
                let (f_steps, f_curr, f_ok) = run_one_round(
                    use_w4, &b_cur, ctx.b_scen, ctx.b_round, rpp_table, rpp_fj_table, rpp_sc, s2_cache,
                );
                if f_ok {
                    return Some(QuarticCellChainN3Cert {
                        mode,
                        r,
                        a,
                        d_cell,
                        s_max,
                        hw_idx,
                        init_stage: st0,
                        rounds,
                        steps: f_steps,
                    });
                }
                last_reached = f_curr.b_stage;
            }
            last_reached_final = last_reached;
        }

        if std::env::var("LR_SYNTH_DEBUG").is_ok() {
            eprintln!(
                "    [dbg n3-w4 cell] r={} a={} d={} s_max={} w=[{:.3},{:.3}] tl={:?} ge={} last_reached={:.3} goal={:.3}",
                r, a, d_cell, s_max, w_lo.to_f64(), w_hi.to_f64(),
                tail_le_ctx.map(|(s, w)| (s, w.to_f64())), ge_list.len(),
                last_reached_final.to_f64(), ctx.b_scen.to_f64()
            );
        }
        None
    };

    // Greedy same-rank Pareto cell merging (wide first, fallback to 1.35/spread-2 then singletons)
    let mut by_r: BTreeMap<usize, Vec<(usize, u128)>> = BTreeMap::new();
    for (r, sm, dc) in dedup {
        by_r.entry(r).or_default().push((sm, dc));
    }
    let b_limit = ctx.b_scen.to_f64() - 0.35;
    let mut grouped_specs: Vec<(usize, usize, u128, Vec<(usize, u128)>)> = Vec::new();
    for (r, mut pts) in by_r {
        pts.sort_by_key(|x| x.0);
        for (sm_m, dc_m, grp) in group_same_rank_cells(
            &pts,
            WIDE_MERGE_CAP_RATIO,
            WIDE_MERGE_SM_SPREAD,
            b_limit,
            |sm, dc| est_b_s1_ign(r, sm, dc),
        ) {
            grouped_specs.push((r, sm_m, dc_m, grp));
        }
    }
    grouped_specs.sort_by_key(|g| (if g.0 == 5 || g.0 == 6 { 0usize } else { 1 }, g.0, std::cmp::Reverse(g.2)));

    let dbg = std::env::var("LR_SYNTH_DEBUG").is_ok() || std::env::var("N2_DEBUG").is_ok();
    let mut cells_out = Vec::new();
    for (r, sm_m, dc_m, grp) in grouped_specs {
        let t_c = Instant::now();
        let ok = solve_merged_group_with_fallback(
            sm_m,
            dc_m,
            &grp,
            b_limit,
            0,
            |sm, dc| est_b_s1_ign(r, sm, dc),
            |sm, dc, max_rds| {
                solve_cell_n3_w4(
                    r,
                    n - sm,
                    dc,
                    sm,
                    max_rds,
                    &mut rpp_table,
                    &mut rpp_fj_table,
                    rpp_sc,
                    s2_cache,
                )
            },
            |c: &QuarticCellChainN3Cert| c.rounds.len(),
            &mut cells_out,
        );
        if !ok {
            if dbg {
                eprintln!(
                    "    [n3-w4 fail] W=[{:.3},{:.3}] tl={:?} ge={} r={} sm={} d={} dt={:.2}s",
                    w_lo.to_f64(),
                    w_hi.to_f64(),
                    tail_le_ctx.map(|(s, w)| (s, w.to_f64())),
                    ge_list.len(),
                    r,
                    sm_m,
                    dc_m,
                    t_c.elapsed().as_secs_f64()
                );
            }
            return None;
        }
    }
    let ov_cell = match solve_cell_n3_w4(
        ov_spec.0,
        ov_spec.1,
        ov_spec.2,
        ov_spec.3,
        14,
        &mut rpp_table,
        &mut rpp_fj_table,
        rpp_sc,
        s2_cache,
    ) {
        Some(c) => c,
        None => {
            if dbg {
                eprintln!(
                    "    [n3-w4 fail ov] W=[{:.3},{:.3}] tl={:?} ge={} r={} d={}",
                    w_lo.to_f64(),
                    w_hi.to_f64(),
                    tail_le_ctx.map(|(s, w)| (s, w.to_f64())),
                    ge_list.len(),
                    ov_spec.0,
                    ov_spec.2
                );
            }
            return None;
        }
    };

    // Compact rpp_table: retain only entries referenced by emitted cells
    let mut used_rpp: HashSet<usize> = HashSet::new();
    for c in cells_out.iter().chain(std::iter::once(&ov_cell)) {
        for rd in &c.rounds {
            for st in &rd.steps {
                for adv in &st.advances {
                    used_rpp.insert(adv.rpp_idx);
                }
            }
        }
        for st in &c.steps {
            for adv in &st.advances {
                used_rpp.insert(adv.rpp_idx);
            }
        }
    }
    let mut used_sorted: Vec<usize> = used_rpp.into_iter().collect();
    used_sorted.sort_unstable();
    let mut remap: HashMap<usize, usize> = HashMap::with_capacity(used_sorted.len());
    let mut compact_rpp: Vec<QuarticRppN3DeepHkz3Entry> = Vec::with_capacity(used_sorted.len());
    for old_i in used_sorted {
        remap.insert(old_i, compact_rpp.len());
        compact_rpp.push(rpp_table[old_i].clone());
    }
    let remap_cell = |c: &mut QuarticCellChainN3Cert| {
        for rd in &mut c.rounds {
            for st in &mut rd.steps {
                for adv in &mut st.advances {
                    adv.rpp_idx = remap[&adv.rpp_idx];
                }
            }
        }
        for st in &mut c.steps {
            for adv in &mut st.advances {
                adv.rpp_idx = remap[&adv.rpp_idx];
            }
        }
    };
    for c in &mut cells_out {
        remap_cell(c);
    }
    let mut ov_cell = ov_cell;
    remap_cell(&mut ov_cell);

    Some(WIntervalChainN3DeepHkz3 {
        lo: w_lo.clone(),
        hi: w_hi.clone(),
        hw_table,
        rpp_table: compact_rpp,
        cells: cells_out,
        overflow_cell: ov_cell,
    })
}

#[allow(clippy::too_many_arguments)]
fn solve_interval_with_bisect_n3_w4(
    ctx: &RoundContext<'_>,
    w_lo: &BigRat,
    w_hi: &BigRat,
    tail_le_ctx: Option<(usize, &BigRat)>,
    ge_list: &[(usize, BigRat)],
    depth: usize,
    max_depth: usize,
    rpp_sc: &mut RppSubCache,
    s2_cache: &mut Stage2Cache,
    failed_memo: &mut HashSet<FailedIntervalKey>,
    extended_budget: bool,
) -> Option<Vec<WIntervalChainN3DeepHkz3>> {
    let fkey: FailedIntervalKey = (
        w_lo.clone(),
        w_hi.clone(),
        tail_le_ctx.map(|(s, w)| (s, w.clone())),
        ge_list.to_vec(),
        extended_budget,
    );
    if !failed_memo.contains(&fkey) {
        if let Some(iv) = solve_interval_n3_w4(ctx, w_lo, w_hi, tail_le_ctx, ge_list, rpp_sc, s2_cache, extended_budget) {
            return Some(vec![iv]);
        }
        failed_memo.insert(fkey);
    }
    if depth >= max_depth {
        return None;
    }
    let mid = w_lo.add(w_hi).div(&BigRat::from_int(2));
    let mut left = solve_interval_with_bisect_n3_w4(
        ctx, w_lo, &mid, tail_le_ctx, ge_list, depth + 1, max_depth, rpp_sc, s2_cache, failed_memo, extended_budget,
    )?;
    let right = solve_interval_with_bisect_n3_w4(
        ctx, &mid, w_hi, tail_le_ctx, ge_list, depth + 1, max_depth, rpp_sc, s2_cache, failed_memo, extended_budget,
    )?;
    left.extend(right);
    Some(left)
}

fn solve_region_worker_n3_w4(
    ctx: &RoundContext<'_>,
    reg_lo: &BigRat,
    reg_hi: &BigRat,
) -> Result<SolvedRegion, String> {
    let t_reg = Instant::now();
    let mut rpp_sc = RppSubCache::default();
    let mut s2_cache = Stage2Cache::default();
    let mut failed_memo: HashSet<FailedIntervalKey> = HashSet::new();

    let mut try_region = |ext: bool, md: usize| -> Option<SolvedRegion> {
        let tag = match (ext, md) {
            (false, _) => "",
            (true, 0) => " (ext)",
            (true, 1) => " (ext+md1)",
            (true, _) => " (ext+md2)",
        };

        // 1. Try uncut Wave N3-W4 region first
        let uncut_md = if !ctx.is_final { md.max(1) } else { 0 };
        if let Some(ivs) = solve_interval_with_bisect_n3_w4(
            ctx, reg_lo, reg_hi, None, &[], 0, uncut_md, &mut rpp_sc, &mut s2_cache, &mut failed_memo, ext,
        ) {
            let layers = vec![WTailLayerN3DeepHkz3 {
                s_cut: 0,
                w_cut: BigRat::zero(),
                close_tail_le: false,
                chains: ivs,
            }];
            let (n_tag4, n_piso) = count_w4_entries_in_layers(ctx.n, &layers);
            eprintln!(
                "    [reg {:.3}..{:.3}] n3-w4 ok{} layers=1 ivs={} hkz3w4={} pure_iso={} dt={:.2}s",
                reg_lo.to_f64(),
                reg_hi.to_f64(),
                tag,
                layers[0].chains.len(),
                n_tag4,
                n_piso,
                t_reg.elapsed().as_secs_f64()
            );
            return Some(SolvedRegion::N3DeepHkz3(WRegionN3DeepHkz3 {
                lo: reg_lo.clone(),
                hi: reg_hi.clone(),
                layers,
            }));
        }

        // 2. Bottom-up telescoping WTailLayerN3DeepHkz3 cascade
        let p1e5 = BigRat::from_i128(1, 100_000);
        let try_cascade = |rpp_sc: &mut RppSubCache,
                           s2_cache: &mut Stage2Cache,
                           failed_memo: &mut HashSet<FailedIntervalKey>,
                           cuts_to_try: &[(usize, BigRat)]|
         -> Option<SolvedRegion> {
            let mut ge_full: Vec<(usize, BigRat)> = Vec::new();
            for (s_t, w_cut) in cuts_to_try {
                let eff_hi = reg_hi.clone().min(BigRat::from_i128(*s_t as i128, 2).add(w_cut));
                if &eff_hi >= reg_lo {
                    ge_full.insert(0, (*s_t, w_cut.clone()));
                }
            }
            if ge_full.is_empty() {
                return None;
            }
            if ge_full.len() >= 2
                && solve_interval_with_bisect_n3_w4(
                    ctx, reg_lo, reg_hi, None, &ge_full, 0, md, rpp_sc, s2_cache, failed_memo, ext,
                )
                .is_none()
            {
                return None;
            }
            let mut layers: Vec<WTailLayerN3DeepHkz3> = Vec::new();
            let mut ge_accum: Vec<(usize, BigRat)> = Vec::new();
            for (c_idx, (s_t, w_cut)) in cuts_to_try.iter().enumerate() {
                let eff_hi = reg_hi.clone().min(BigRat::from_i128(*s_t as i128, 2).add(w_cut));
                if &eff_hi < reg_lo {
                    continue;
                }
                let le_ivs = match solve_interval_with_bisect_n3_w4(
                    ctx, reg_lo, &eff_hi, Some((*s_t, w_cut)), &ge_accum, 0, md, rpp_sc, s2_cache, failed_memo, ext,
                ) {
                    Some(v) => v,
                    None => continue,
                };
                layers.push(WTailLayerN3DeepHkz3 {
                    s_cut: *s_t,
                    w_cut: w_cut.clone(),
                    close_tail_le: true,
                    chains: le_ivs,
                });
                ge_accum.insert(0, (*s_t, w_cut.clone()));
                if *s_t <= 3 || w_cut >= &p1e5 || c_idx + 1 == cuts_to_try.len() {
                    if let Some(term_ivs) = solve_interval_with_bisect_n3_w4(
                        ctx, reg_lo, reg_hi, None, &ge_accum, 0, md, rpp_sc, s2_cache, failed_memo, ext,
                    ) {
                        layers.push(WTailLayerN3DeepHkz3 {
                            s_cut: 0,
                            w_cut: BigRat::zero(),
                            close_tail_le: false,
                            chains: term_ivs,
                        });
                        let (n_tag4, n_piso) = count_w4_entries_in_layers(ctx.n, &layers);
                        eprintln!(
                            "    [reg {:.3}..{:.3}] n3-w4 ok{} layers={} hkz3w4={} pure_iso={} dt={:.2}s",
                            reg_lo.to_f64(),
                            reg_hi.to_f64(),
                            tag,
                            layers.len(),
                            n_tag4,
                            n_piso,
                            t_reg.elapsed().as_secs_f64()
                        );
                        return Some(SolvedRegion::N3DeepHkz3(WRegionN3DeepHkz3 {
                            lo: reg_lo.clone(),
                            hi: reg_hi.clone(),
                            layers,
                        }));
                    }
                }
            }
            None
        };

        if !ctx.opts.stage1_ge.is_empty() {
            if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &ctx.opts.stage1_ge) {
                return Some(res);
            }
            if reg_lo <= &BigRat::from_int(3) && !ctx.opts.stage1_ge.iter().any(|(s, _)| *s >= 5) {
                let mut cuts_ge56 = ctx.opts.stage1_ge.clone();
                cuts_ge56.push((5, BigRat::from_i128(1, 100)));
                cuts_ge56.push((6, BigRat::from_i128(1, 100)));
                if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &cuts_ge56) {
                    return Some(res);
                }
            }
        }
        if reg_lo <= &BigRat::from_i128(21, 10) {
            let mut cuts = low_w_s2_cascade();
            cuts.extend(ctx.opts.stage1_ge.iter().cloned());
            if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &cuts) {
                return Some(res);
            }
            if reg_lo <= &BigRat::from_i128(3, 2) {
                let mut dense_cuts = low_w_s2_cascade_dense();
                dense_cuts.extend(ctx.opts.stage1_ge.iter().cloned());
                if let Some(res) = try_cascade(&mut rpp_sc, &mut s2_cache, &mut failed_memo, &dense_cuts) {
                    return Some(res);
                }
            }
        }

        // 3. Last resort: uncut bisect
        if let Some(ivs2) = solve_interval_with_bisect_n3_w4(
            ctx, reg_lo, reg_hi, None, &[], 0, md.max(1), &mut rpp_sc, &mut s2_cache, &mut failed_memo, ext,
        ) {
            let layers = vec![WTailLayerN3DeepHkz3 {
                s_cut: 0,
                w_cut: BigRat::zero(),
                close_tail_le: false,
                chains: ivs2,
            }];
            let (n_tag4, n_piso) = count_w4_entries_in_layers(ctx.n, &layers);
            eprintln!(
                "    [reg {:.3}..{:.3}] n3-w4 ok{} layers=1 ivs={} hkz3w4={} pure_iso={} dt={:.2}s",
                reg_lo.to_f64(),
                reg_hi.to_f64(),
                tag,
                layers[0].chains.len(),
                n_tag4,
                n_piso,
                t_reg.elapsed().as_secs_f64()
            );
            return Some(SolvedRegion::N3DeepHkz3(WRegionN3DeepHkz3 {
                lo: reg_lo.clone(),
                hi: reg_hi.clone(),
                layers,
            }));
        }
        None
    };

    if let Some(res) = try_region(false, 0) {
        return Ok(res);
    }
    eprintln!(
        "    [reg {:.3}..{:.3}] n3-w4 default failed (final={}, B={:.2}); retrying extended budget",
        reg_lo.to_f64(),
        reg_hi.to_f64(),
        ctx.is_final,
        ctx.b_round.to_f64()
    );
    if let Some(res) = try_region(true, 0) {
        return Ok(res);
    }
    if let Some(res) = try_region(true, 1) {
        return Ok(res);
    }
    if let Some(res) = try_region(true, 2) {
        return Ok(res);
    }
    Err(format!(
        "Failed to close N3-W4 region [{}, {}] at n={} B={} (bPrior={:?})",
        reg_lo, reg_hi, ctx.n, ctx.b_round, ctx.b_prior
    ))
}

// ============================================================================
// 3. W-Grid, NQ_floor, and PrimeCert Builders
// ============================================================================

pub fn build_w_grid_for_round(n: usize, is_coarse: bool) -> Vec<(BigRat, BigRat)> {
    let r = |a: i128, b: i128| BigRat::from_i128(a, b);
    let half = r(1, 2);
    let hi_end = r(n as i128, 2);
    let raw: Vec<BigRat> = if is_coarse {
        vec![
            half.clone(), r(5, 8), r(3, 4), r(88, 100), r(1, 1), r(112, 100), r(126, 100),
            r(145, 100), r(175, 100), r(210, 100), r(255, 100), r(310, 100), r(380, 100),
            r(465, 100), r(570, 100), r(700, 100), r(820, 100), hi_end.clone(),
        ]
    } else {
        vec![
            half.clone(), r(54, 100), r(59, 100), r(62, 100), r(65, 100),
            r(725, 1000), r(80, 100), r(84, 100), r(88, 100), r(915, 1000),
            r(95, 100), r(975, 1000), r(100, 100), r(1025, 1000), r(105, 100),
            r(110, 100), r(115, 100), r(128, 100), r(145, 100), r(175, 100),
            r(210, 100), r(255, 100), r(310, 100), r(380, 100), r(465, 100),
            r(570, 100), r(700, 100), r(820, 100), hi_end.clone(),
        ]
    };
    let mut cuts: Vec<BigRat> = raw.into_iter().filter(|c| c >= &half && c <= &hi_end).collect();
    if cuts.last() != Some(&hi_end) {
        cuts.push(hi_end);
    }
    let mut out = Vec::new();
    for w in cuts.windows(2) {
        if w[0] < w[1] {
            out.push((w[0].clone(), w[1].clone()));
        }
    }
    out
}

pub fn compute_nq_floor(d_base: u64, b_target: &BigRat) -> Result<(BigUint, RatLogCert), String> {
    let log_nq = b_target.to_f64() - (d_base as f64).ln() - 0.05;
    let ln10 = 10.0_f64.ln();
    let e10 = (log_nq / ln10).floor() as i32;
    let mant = ((log_nq - (e10 as f64) * ln10).exp() * 1000.0).floor() as u64;
    let mut nq = BigUint::from_u64(mant).mul(&BigUint::from_u64(10).pow((e10 - 3).max(0) as u32));
    let b_f = b_target.to_f64();
    while nq.mul_u64(d_base).log_f64() >= b_f - 0.01 {
        let (q, _) = nq.mul_u64(99).div_rem_u64(100);
        nq = q;
    }
    let ratio = BigRat::from_big(false, nq.mul_u64(d_base), BigUint::one());
    let (m, t, r_rem) = synthesize_rat_log_cert_2(&ratio, b_target)
        .ok_or_else(|| "Failed to synthesize RatLogCert 2 for NQ_floor".to_string())?;
    Ok((nq, RatLogCert { m, t, r_rem }))
}

fn primes_list(limit: usize) -> Vec<u64> {
    let mut sieve = vec![true; limit + 1];
    sieve[0] = false;
    sieve[1] = false;
    let mut i = 2;
    while i * i <= limit {
        if sieve[i] {
            let mut j = i * i;
            while j <= limit {
                sieve[j] = false;
                j += i;
            }
        }
        i += 1;
    }
    (2..=limit).filter(|&x| sieve[x]).map(|x| x as u64).collect()
}

pub fn build_prime_cert_for_pmin(
    label: &str,
    d_base: u64,
    b_target: &BigRat,
    p_min: u64,
    cache: &mut Stage2Cache,
) -> Result<PrimeCert, String> {
    let ps_all: Vec<u64> = primes_list(2500)
        .into_iter()
        .filter(|&p| p >= p_min && crate::bigint::gcd_u64(p, d_base) == 1)
        .collect();
    let mut chosen = Vec::new();
    let mut prod = BigUint::one();
    let log_d = (d_base as f64).ln();
    let mut log_p = 0.0_f64;
    let b_f = b_target.to_f64();
    for p in ps_all {
        chosen.push(p);
        prod = prod.mul_u64(p);
        log_p += (p as f64).ln();
        if log_d + log_p > b_f + 1e-4 {
            let modulus = prod.mul_u64(d_base);
            if let Some(pdd) = cache.synthesize_log_gt_cert(b_target, &modulus) {
                return Ok(PrimeCert {
                    label: label.to_string(),
                    d_base,
                    b_cert: b_target.clone(),
                    primes: chosen,
                    pdd,
                    modulus,
                });
            }
        }
    }
    Err(format!("Could not synthesize prime cert for D={} B={} p_min={}", d_base, b_target, p_min))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wide_vs_narrow_grouping_merges_across_ratio_and_spread() {
        let pts = vec![(1, 100), (2, 120), (5, 500), (8, 900)];
        let wide = group_same_rank_cells(
            &pts,
            WIDE_MERGE_CAP_RATIO,
            WIDE_MERGE_SM_SPREAD,
            100.0,
            |_, _| 50.0,
        );
        assert_eq!(wide.len(), 1);
        assert_eq!(wide[0].0, 8);
        assert_eq!(wide[0].1, 900);
        assert_eq!(wide[0].2, pts);

        let narrow = group_same_rank_cells(
            &pts,
            NARROW_MERGE_CAP_RATIO,
            NARROW_MERGE_SM_SPREAD,
            100.0,
            |_, _| 50.0,
        );
        assert_eq!(narrow.len(), 3);
        assert_eq!(narrow[0].2, vec![(1, 100), (2, 120)]);
        assert_eq!(narrow[1].2, vec![(5, 500)]);
        assert_eq!(narrow[2].2, vec![(8, 900)]);
    }

    #[test]
    fn fallback_tries_wide_then_narrow_then_singletons() {
        let pts = vec![(1, 100), (2, 120), (5, 500), (6, 600)];
        let mut calls = Vec::new();
        let mut out = Vec::new();
        // Wide (6, 600) fails; narrow sub-group 1 (2, 120) succeeds; narrow sub-group 2 (6, 600) fails -> singletons (5, 500) and (6, 600).
        let ok = solve_merged_group_with_fallback(
            6,
            600,
            &pts,
            100.0,
            0,
            |_, _| 50.0,
            |sm, dc, max_rds| {
                calls.push((sm, dc, max_rds));
                if sm == 6 && dc == 600 && max_rds == 0 {
                    None
                } else {
                    Some((sm, dc, 0usize))
                }
            },
            |c| c.2,
            &mut out,
        );
        assert!(ok);
        assert_eq!(
            calls,
            vec![
                (6, 600, 0),  // wide attempt (fails)
                (2, 120, 0),  // narrow group 1 (succeeds)
                (6, 600, 0),  // narrow group 2 (fails)
                (5, 500, 14), // singleton fallback
                (6, 600, 14), // singleton fallback
            ]
        );
        assert_eq!(out, vec![(2, 120, 0), (5, 500, 0), (6, 600, 0)]);
    }

    #[test]
    fn fallback_skips_duplicate_solve_when_narrow_equals_wide() {
        let pts = vec![(1, 100), (2, 120)];
        let mut calls = Vec::new();
        let mut out = Vec::new();
        let ok = solve_merged_group_with_fallback(
            2,
            120,
            &pts,
            100.0,
            6,
            |_, _| 50.0,
            |sm, dc, max_rds| {
                calls.push((sm, dc, max_rds));
                if max_rds == 6 {
                    None
                } else {
                    Some((sm, dc, 0usize))
                }
            },
            |c| c.2,
            &mut out,
        );
        assert!(ok);
        assert_eq!(calls, vec![(2, 120, 6), (1, 100, 14), (2, 120, 14)]);
        assert_eq!(out, vec![(1, 100, 0), (2, 120, 0)]);
    }
}
