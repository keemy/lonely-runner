//! Active-set / lazy-row packing-dual LP solver + greedy packing crash + parent active-row warm start.
//!
//! Solves the packing dual LP over uncovered times `U` (`uncov`) and allowed speed classes `V` (`!forb`):
//! ```text
//!   max  sum_{t in U} y_t
//!   s.t. sum_{t in A_v ∩ U} y_t <= 1   for all allowed v in 1..=ct.half
//!        y_t >= 0                      for all t in U
//! ```
//! Soundness is 100% independent of `f32` simplex arithmetic: every returned solution `y` is
//! extracted as `y >= 0`, verified in `f64` against ALL allowed classes `1..=ct.half`, and
//! rescaled by `(1.0 - 1e-12) / max_load`.

use crate::bitset::BitSet;
use crate::math::CoverTables;

pub type F = f32;

/// Reusable scratch buffers for [`solve_active`].
pub struct ActiveLpScratch {
    /// Verified and rescaled dual values indexed by time `t in 0..ct.half`
    /// (`y_time[t] >= 0.0` for `t in uncov`, `0.0` otherwise).
    pub y_time: Vec<f64>,
    // Tableau buffers (`m_act x n`)
    t: Vec<F>,
    b: Vec<F>,
    c: Vec<F>,
    rowlab: Vec<i32>,
    collab: Vec<i32>,
    rowk: Vec<F>,
    // Active-set and separation buffers
    cv: [u16; 641],
    allowed: [bool; 641],
    loads: [f64; 641],
    cand: Vec<(u16, u16)>,
    v_act: Vec<u16>,
    act_masks: Vec<BitSet>,
    uncov_times: Vec<u16>,
    time_pos: [u16; 640],
    y_raw: Vec<f64>,
    best_y_raw: Vec<f64>,
    nz_times: Vec<(usize, f64)>,
    viol: Vec<(f64, u16)>,
    // Crash & incremental buffers
    deg_act: Vec<u16>,
    crash_ord: Vec<usize>,
    row_used: Vec<bool>,
    a_orig: Vec<u8>,
    // Column-reduction buffers (using precomputed ct.coverer_bits)
    cov_arr: Vec<BitSet>,
    t_deg: Vec<(u16, u16)>,
    tk_cov: Vec<BitSet>,
}

impl ActiveLpScratch {
    /// Exposes the exact `f64` constraint loads computed during the final verification pass
    /// (indexed by class `v in 1..=ct.half`).
    #[inline]
    pub fn last_loads(&self) -> &[f64] {
        &self.loads
    }

    pub fn new() -> Self {
        Self {
            y_time: vec![0.0; 640],
            t: Vec::with_capacity(64 * 256),
            b: Vec::with_capacity(64),
            c: Vec::with_capacity(640),
            rowlab: Vec::with_capacity(64),
            collab: Vec::with_capacity(640),
            rowk: Vec::with_capacity(640),
            cv: [0u16; 641],
            allowed: [false; 641],
            loads: [0.0f64; 641],
            cand: Vec::with_capacity(640),
            v_act: Vec::with_capacity(64),
            act_masks: Vec::with_capacity(64),
            uncov_times: Vec::with_capacity(640),
            time_pos: [u16::MAX; 640],
            y_raw: Vec::with_capacity(640),
            best_y_raw: Vec::with_capacity(640),
            nz_times: Vec::with_capacity(64),
            viol: Vec::with_capacity(256),
            deg_act: Vec::with_capacity(640),
            crash_ord: Vec::with_capacity(640),
            row_used: Vec::with_capacity(64),
            a_orig: Vec::with_capacity(640),
            cov_arr: vec![BitSet::ZERO; 640],
            t_deg: Vec::with_capacity(640),
            tk_cov: Vec::with_capacity(640),
        }
    }
}

impl Default for ActiveLpScratch {
    fn default() -> Self {
        Self::new()
    }
}

/// Output of [`solve_active`].
#[derive(Clone, Debug, Default)]
pub struct ActiveLpResult {
    /// Verified & rescaled lower bound `(sum y) / max_load * (1.0 - 1e-12)`.
    /// Equal to `f64::INFINITY` if some `t in uncov` has 0 allowed coverers.
    pub bound: f64,
    /// True iff `bound > rem as f64 + 1e-9`.
    pub pruned: bool,
    /// True iff `max_load <= 1.0 + 1e-4` and active tableau reached optimality, OR `pruned`.
    pub optimal: bool,
    /// Total simplex pivots across all rounds (including crash pivots).
    pub iters: u32,
    /// Number of active-set cut rounds executed.
    pub rounds: u32,
    /// Maximum active row count reached across rounds.
    pub max_m_act: u32,
    /// Binding / near-binding allowed classes `v` to pass as `parent_active` to children.
    pub active_rows: Vec<u16>,
    /// If `compute_rcf && !pruned`: allowed classes `v` proven unusable at this node because
    /// `bound + (1.0 - load[v] * sc) > rem as f64 + 1e-7`.
    pub rcf_fix: Vec<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[allow(dead_code)]
enum SolveMode {
    /// Primal simplex in round 0, incremental row append + dual simplex in subsequent rounds.
    DualIncr,
    /// Primal simplex from scratch on `V_act` in every round.
    ColdResolve,
    /// Greedy independent-time crash + primal simplex in round 0, dual simplex in subsequent rounds.
    CrashDualIncr,
    /// Greedy independent-time crash + primal simplex from scratch in every round.
    CrashColdResolve,
}

const MAX_ROUNDS: u32 = 64;
const VIOL_BATCH: usize = 12;
const MAX_M_ACT: usize = 512;

#[inline(always)]
fn subset_early(a: &BitSet, b: &BitSet, nw: usize) -> bool {
    for i in 0..nw {
        if (a.w[i] & !b.w[i]) != 0 {
            return false;
        }
    }
    true
}

/// Solve the packing-dual LP using an active-set / lazy-row method.
///
/// - `uncov`: uncovered times (`0..ct.half`)
/// - `forb`: forbidden speed classes (`1..=ct.half`)
/// - `rem`: remaining speeds to choose
/// - `parent_active`: optional binding/near-binding classes from parent node
/// - `early`: if `true`, stop as soon as verified `bound > rem as f64 + 1e-9`
/// - `compute_rcf`: if `true` and `!pruned`, populate `rcf_fix`
/// - `maxit`: total simplex pivot cap across all rounds
#[allow(clippy::too_many_arguments)]
pub fn solve_active(
    ct: &CoverTables,
    uncov: &BitSet,
    forb: &BitSet,
    rem: usize,
    parent_active: Option<&[u16]>,
    early: bool,
    compute_rcf: bool,
    maxit: u32,
    s: &mut ActiveLpScratch,
) -> ActiveLpResult {
    solve_active_impl(
        ct,
        uncov,
        forb,
        rem,
        parent_active,
        early,
        compute_rcf,
        maxit,
        SolveMode::DualIncr,
        s,
    )
}

#[allow(clippy::too_many_arguments)]
fn solve_active_impl(
    ct: &CoverTables,
    uncov: &BitSet,
    forb: &BitSet,
    rem: usize,
    parent_active: Option<&[u16]>,
    early: bool,
    compute_rcf: bool,
    maxit: u32,
    mode: SolveMode,
    s: &mut ActiveLpScratch,
) -> ActiveLpResult {
    s.y_time.resize(ct.half, 0.0);
    s.y_time[..ct.half].fill(0.0);

    // 1. Collect uncovered times, compute allowed coverer bitsets via ct.coverer_bits,
    //    catch uncoverable times (deg == 0), and perform sound column dominance reduction.
    s.t_deg.clear();
    for w in 0..ct.nw {
        let mut bits = uncov.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let t = (w << 6) + b;
            let cb = ct.coverer_bits[t].and_not(forb, ct.cov_nw);
            let mut deg = 0u32;
            for cw in 0..ct.cov_nw {
                deg += cb.w[cw].count_ones();
            }
            if deg == 0 {
                return ActiveLpResult {
                    bound: f64::INFINITY,
                    pruned: true,
                    optimal: true,
                    iters: 0,
                    rounds: 0,
                    max_m_act: 0,
                    active_rows: Vec::new(),
                    rcf_fix: Vec::new(),
                };
            }
            s.cov_arr[t] = cb;
            s.t_deg.push((deg as u16, t as u16));
        }
    }
    if s.t_deg.is_empty() {
        return ActiveLpResult {
            bound: 0.0,
            pruned: false,
            optimal: true,
            iters: 0,
            rounds: 0,
            max_m_act: 0,
            active_rows: Vec::new(),
            rcf_fix: Vec::new(),
        };
    }

    s.t_deg.sort_unstable();
    s.uncov_times.clear();
    s.tk_cov.clear();
    let mut tk_mask = BitSet::ZERO;
    for &(_, t16) in &s.t_deg {
        let cb = &s.cov_arr[t16 as usize];
        if !s.tk_cov.iter().any(|u| subset_early(u, cb, ct.cov_nw)) {
            s.time_pos[t16 as usize] = s.uncov_times.len() as u16;
            s.uncov_times.push(t16);
            s.tk_cov.push(*cb);
            tk_mask.set(t16 as usize);
        }
    }
    let nu = s.uncov_times.len();

    // 2. Scan allowed classes and compute c_v = |A_v ∩ tk| on the reduced column set.
    s.cand.clear();
    s.allowed[0] = false;
    s.cv[0] = 0;
    for v in 1..=ct.half {
        if forb.test(v) {
            s.allowed[v] = false;
            s.cv[v] = 0;
            continue;
        }
        s.allowed[v] = true;
        let m = &ct.masks[v];
        let mut cnt = 0u32;
        for w in 0..ct.nw {
            cnt += (m.w[w] & tk_mask.w[w]).count_ones();
        }
        s.cv[v] = cnt as u16;
        if cnt > 0 {
            s.cand.push((cnt as u16, v as u16));
        }
    }

    // Sort candidates by c_v descending, tie-break by smaller v.
    s.cand.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

    // 3. Build initial active row set V_act (guaranteed to cover every t in tk).
    let mut in_act = BitSet::ZERO;
    let mut covered_by_act = BitSet::ZERO;
    s.v_act.clear();

    if let Some(p_rows) = parent_active {
        for &v16 in p_rows {
            let v = v16 as usize;
            if v >= 1 && v <= ct.half && s.allowed[v] && s.cv[v] > 0 && !in_act.test(v) {
                in_act.set(v);
                s.v_act.push(v16);
                for w in 0..ct.nw {
                    covered_by_act.w[w] |= ct.masks[v].w[w];
                }
            }
        }
        let top_k = (rem + 4).min(s.cand.len());
        for &(_, v16) in &s.cand[..top_k] {
            let v = v16 as usize;
            if !in_act.test(v) {
                in_act.set(v);
                s.v_act.push(v16);
                for w in 0..ct.nw {
                    covered_by_act.w[w] |= ct.masks[v].w[w];
                }
            }
        }
    } else {
        let top_k = (2 * rem + 8).min(s.cand.len());
        for &(_, v16) in &s.cand[..top_k] {
            let v = v16 as usize;
            if !in_act.test(v) {
                in_act.set(v);
                s.v_act.push(v16);
                for w in 0..ct.nw {
                    covered_by_act.w[w] |= ct.masks[v].w[w];
                }
            }
        }
    }

    // Ensure every t in tk has at least one coverer in V_act.
    let mut rem_uncov = tk_mask.and_not(&covered_by_act, ct.nw);
    while let Some(t) = rem_uncov.first_one(ct.nw) {
        let mut best_v = 0usize;
        let mut best_c = 0u16;
        for &v16 in &ct.coverers[t] {
            let v = v16 as usize;
            if s.allowed[v] && s.cv[v] > best_c {
                best_c = s.cv[v];
                best_v = v;
            }
        }
        debug_assert!(best_v != 0, "uncoverable t should have been caught earlier");
        if !in_act.test(best_v) {
            in_act.set(best_v);
            s.v_act.push(best_v as u16);
        }
        for w in 0..ct.nw {
            covered_by_act.w[w] |= ct.masks[best_v].w[w];
            rem_uncov.w[w] &= !ct.masks[best_v].w[w];
        }
    }

    // Deduplicate and drop dominated rows within V_act.
    s.v_act.sort_unstable_by(|&a, &b| {
        s.cv[b as usize]
            .cmp(&s.cv[a as usize])
            .then_with(|| a.cmp(&b))
    });
    s.act_masks.clear();
    let mut kept_n = 0usize;
    in_act = BitSet::ZERO;
    for idx in 0..s.v_act.len() {
        let v16 = s.v_act[idx];
        let v = v16 as usize;
        if in_act.test(v) {
            continue;
        }
        let mut m = BitSet::ZERO;
        for w in 0..ct.nw {
            m.w[w] = ct.masks[v].w[w] & tk_mask.w[w];
        }
        let dominated = s.act_masks.iter().any(|km| subset_early(&m, km, ct.nw));
        if !dominated {
            in_act.set(v);
            s.v_act[kept_n] = v16;
            s.act_masks.push(m);
            kept_n += 1;
        }
    }
    s.v_act.truncate(kept_n);

    // 4. Cutting-plane loop.
    let target = rem as f64;
    let use_crash = matches!(mode, SolveMode::CrashDualIncr | SolveMode::CrashColdResolve);
    let use_dual = matches!(mode, SolveMode::DualIncr | SolveMode::CrashDualIncr);

    s.best_y_raw.resize(nu, 0.0);
    s.best_y_raw[..nu].fill(0.0);
    let mut best_bound = 0.0f64;
    let mut best_sc = 0.0f64;
    let mut best_max_load = f64::INFINITY;

    let mut total_iters = 0u32;
    let mut rounds = 0u32;
    let mut max_m_act = s.v_act.len() as u32;
    let mut active_opt: bool;
    let mut tableau_valid = false;
    let mut need_cold = true;

    loop {
        rounds += 1;
        let m = s.v_act.len();
        max_m_act = max_m_act.max(m as u32);
        let budget = maxit.saturating_sub(total_iters);

        if need_cold || !use_dual || !tableau_valid {
            init_cold_tableau(ct, s);
            if use_crash && budget > 0 {
                let crash_pivots = greedy_packing_crash(s, budget);
                total_iters += crash_pivots;
            }
            let rem_budget = maxit.saturating_sub(total_iters);
            let (pivs, opt, pruned_early) = run_primal_simplex(
                ct,
                s,
                target,
                early,
                rem_budget,
                &mut best_bound,
                &mut best_sc,
                &mut best_max_load,
            );
            total_iters += pivs;
            active_opt = opt;
            tableau_valid = true;
            need_cold = false;
            if pruned_early {
                return build_pruned_result(
                    ct,
                    s,
                    nu,
                    best_bound,
                    best_sc,
                    total_iters,
                    rounds,
                    max_m_act,
                );
            }
        } else {
            let rem_budget = maxit.saturating_sub(total_iters);
            let (pivs, opt, ok) = run_dual_simplex(s, rem_budget);
            total_iters += pivs;
            if !ok {
                // Fallback to clean cold primal re-solve if f32 dual simplex lost dual feasibility/pivots.
                need_cold = true;
                rounds -= 1;
                continue;
            }
            active_opt = opt;
        }

        // Verify current active solution against ALL allowed classes and identify violated rows.
        let (bd, sc, mx, sum_y) = evaluate_and_separate(ct, s, nu);
        if bd > best_bound {
            best_bound = bd;
            best_sc = sc;
            best_max_load = mx;
            s.best_y_raw[..nu].copy_from_slice(&s.y_raw[..nu]);
        }

        if best_bound > target + 1e-9 {
            return build_pruned_result(
                ct,
                s,
                nu,
                best_bound,
                best_sc,
                total_iters,
                rounds,
                max_m_act,
            );
        }

        // Check optimality against ALL allowed classes.
        if active_opt && mx <= 1.0 + 2e-5 {
            let res = finalize_result(
                ct,
                s,
                nu,
                rem,
                best_bound,
                best_sc,
                true,
                compute_rcf,
                total_iters,
                rounds,
                max_m_act,
                sum_y,
            );
            return res;
        }

        // Collect violated inactive rows (`loads[v] > 1.0 + 2e-5`).
        s.viol.clear();
        let mut active_viol = false;
        for v in 1..=ct.half {
            if !s.allowed[v] || s.cv[v] == 0 {
                continue;
            }
            let l = s.loads[v];
            if l > 1.0 + 2e-5 {
                if in_act.test(v) {
                    active_viol = true;
                } else {
                    s.viol.push((l, v as u16));
                }
            }
        }

        if s.viol.is_empty() {
            if active_viol && use_dual {
                // Active row drifted in f32 dual simplex: clean cold re-solve.
                need_cold = true;
                continue;
            }
            // No violated inactive rows (hit iter cap or small residual drift).
            let is_opt = active_opt && best_max_load <= 1.0 + 1e-4;
            return finalize_result(
                ct,
                s,
                nu,
                rem,
                best_bound,
                best_sc,
                is_opt,
                compute_rcf,
                total_iters,
                rounds,
                max_m_act,
                sum_y,
            );
        }

        if rounds >= MAX_ROUNDS || total_iters >= maxit || s.v_act.len() >= MAX_M_ACT {
            let is_opt = active_opt && best_max_load <= 1.0 + 1e-4;
            return finalize_result(
                ct,
                s,
                nu,
                rem,
                best_bound,
                best_sc,
                is_opt,
                compute_rcf,
                total_iters,
                rounds,
                max_m_act,
                sum_y,
            );
        }

        // Sort violated rows by violation descending (tie-break by c_v descending).
        s.viol.sort_unstable_by(|a, b| {
            b.0.partial_cmp(&a.0)
                .unwrap_or(std::cmp::Ordering::Equal)
                .then_with(|| s.cv[b.1 as usize].cmp(&s.cv[a.1 as usize]))
        });
        let take = s.viol.len().min(VIOL_BATCH).min(MAX_M_ACT - s.v_act.len());
        if take == 0 {
            return finalize_result(
                ct,
                s,
                nu,
                rem,
                best_bound,
                best_sc,
                false,
                compute_rcf,
                total_iters,
                rounds,
                max_m_act,
                sum_y,
            );
        }

        let old_m = s.v_act.len();
        for i in 0..take {
            let v16 = s.viol[i].1;
            in_act.set(v16 as usize);
            s.v_act.push(v16);
        }

        if use_dual && tableau_valid {
            if !append_rows_to_tableau(ct, s, old_m) {
                need_cold = true;
            }
        } else {
            need_cold = true;
        }
    }
}

fn init_cold_tableau(ct: &CoverTables, s: &mut ActiveLpScratch) {
    let m = s.v_act.len();
    let n = s.uncov_times.len();
    s.t.clear();
    s.t.resize(m * n, 0.0);
    for (i, &v16) in s.v_act.iter().enumerate() {
        let mask = &ct.masks[v16 as usize];
        let row = &mut s.t[i * n..(i + 1) * n];
        for (j, &t16) in s.uncov_times.iter().enumerate() {
            if mask.test(t16 as usize) {
                row[j] = 1.0 as F;
            }
        }
    }
    s.b.clear();
    s.b.extend(
        (0..m).map(|i| 1.0 + 1e-7 * (((i as u64).wrapping_mul(2654435761) % 100) as F)),
    );
    s.c.clear();
    s.c.resize(n, 1.0 as F);
    s.rowlab.clear();
    s.rowlab.extend((0..m).map(|i| (n + i) as i32));
    s.collab.clear();
    s.collab.extend(0..n as i32);
    s.rowk.resize(n, 0.0);
}

/// Greedy independent-time packing crash on the initial cold `0/1` tableau.
/// Picks times `j` in ascending order of active-row degree whose covering rows are disjoint
/// from already-pivoted rows, so each pivot is exact (`z += 1.0`) with zero ratio-test work.
fn greedy_packing_crash(s: &mut ActiveLpScratch, max_pivots: u32) -> u32 {
    let m = s.v_act.len();
    let n = s.uncov_times.len();
    if m == 0 || n == 0 || max_pivots == 0 {
        return 0;
    }

    s.deg_act.clear();
    s.deg_act.resize(n, 0);
    for i in 0..m {
        let row = &s.t[i * n..(i + 1) * n];
        for j in 0..n {
            if row[j] != 0.0 {
                s.deg_act[j] += 1;
            }
        }
    }

    s.crash_ord.clear();
    s.crash_ord.extend(0..n);
    s.crash_ord.sort_unstable_by_key(|&j| s.deg_act[j]);

    s.row_used.clear();
    s.row_used.resize(m, false);

    let mut pivs = 0u32;
    for idx in 0..n {
        if pivs >= max_pivots {
            break;
        }
        let k = s.crash_ord[idx];
        if s.deg_act[k] == 0 {
            continue;
        }
        // Check if any row covering column `k` is already used, and pick pivot row `r`.
        let mut r = usize::MAX;
        let mut r_best_b = F::INFINITY;
        let mut conflict = false;
        for i in 0..m {
            if s.t[i * n + k] != 0.0 {
                if s.row_used[i] {
                    conflict = true;
                    break;
                }
                if s.b[i] < r_best_b {
                    r_best_b = s.b[i];
                    r = i;
                }
            }
        }
        if conflict || r == usize::MAX {
            continue;
        }
        // Mark all rows covering `k` as used (their RHS will drop to ~0).
        for i in 0..m {
            if s.t[i * n + k] != 0.0 {
                s.row_used[i] = true;
            }
        }
        pivot(s, m, n, r, k);
        pivs += 1;
    }
    pivs
}

#[inline]
fn pivot(s: &mut ActiveLpScratch, m: usize, n: usize, r: usize, k: usize) {
    let pv = s.t[r * n + k];
    let ip: F = 1.0 / pv;
    for j in 0..n {
        s.rowk[j] = s.t[r * n + j] * ip;
    }
    s.rowk[k] = ip;
    let br = s.b[r] * ip;

    for i in 0..m {
        if i == r {
            continue;
        }
        let f = s.t[i * n + k];
        if f == 0.0 {
            continue;
        }
        let row = &mut s.t[i * n..(i + 1) * n];
        for j in 0..n {
            row[j] -= f * s.rowk[j];
        }
        row[k] = -f * ip;
        s.b[i] -= f * br;
    }
    let ck = s.c[k];
    for j in 0..n {
        s.c[j] -= ck * s.rowk[j];
    }
    s.c[k] = -ck * ip;
    s.t[r * n..(r + 1) * n].copy_from_slice(&s.rowk[..n]);
    s.b[r] = br;
    std::mem::swap(&mut s.collab[k], &mut s.rowlab[r]);
}

/// Primal simplex on the active condensed tableau. Returns `(pivots, optimal, pruned_early)`.
fn run_primal_simplex(
    ct: &CoverTables,
    s: &mut ActiveLpScratch,
    target: f64,
    early: bool,
    max_pivots: u32,
    best_bound: &mut f64,
    best_sc: &mut f64,
    best_max_load: &mut f64,
) -> (u32, bool, bool) {
    let m = s.v_act.len();
    let n = s.uncov_times.len();
    let thr = target * (1.0 + 2e-8) + 1e-7;
    let mut it = 0u32;
    let mut next_early_check = 0u32;
    let mut z: f64 = (0..m)
        .filter(|&i| s.rowlab[i] >= 0 && (s.rowlab[i] as usize) < n)
        .map(|i| (s.b[i] as f64).max(0.0))
        .sum();

    loop {
        if early && it >= next_early_check && z > thr {
            let (bd, sc, mx, _) = evaluate_and_separate(ct, s, n);
            if bd > *best_bound {
                *best_bound = bd;
                *best_sc = sc;
                *best_max_load = mx;
                s.best_y_raw[..n].copy_from_slice(&s.y_raw[..n]);
            }
            if bd > target + 1e-9 {
                return (it, true, true);
            }
            next_early_check = it + 8;
        }
        if it >= max_pivots {
            return (it, false, false);
        }

        // Dantzig pricing
        let mut k = usize::MAX;
        let mut best: F = 1e-6;
        for j in 0..n {
            if s.c[j] > best {
                best = s.c[j];
                k = j;
            }
        }
        if k == usize::MAX {
            return (it, true, false);
        }

        // Ratio test
        let mut r = usize::MAX;
        let mut rat = F::INFINITY;
        for i in 0..m {
            let a = s.t[i * n + k];
            if a > 1e-5 {
                let q = s.b[i].max(0.0) / a;
                if q < rat {
                    rat = q;
                    r = i;
                }
            }
        }
        if r == usize::MAX {
            // Bounded LP: can only happen from f32 drift.
            return (it, false, false);
        }

        let ck = s.c[k];
        let br = s.b[r] / s.t[r * n + k];
        z += (ck * br) as f64;
        pivot(s, m, n, r, k);
        for i in 0..m {
            if s.b[i] < 0.0 as F {
                s.b[i] = 0.0;
            }
        }
        it += 1;
    }
}

/// Append newly added rows `s.v_act[old_m..]` into the current Tucker tableau.
/// Returns `false` if dual feasibility or consistency cannot be maintained cleanly.
fn append_rows_to_tableau(ct: &CoverTables, s: &mut ActiveLpScratch, old_m: usize) -> bool {
    let n = s.uncov_times.len();
    let new_m = s.v_act.len();
    if new_m <= old_m {
        return true;
    }

    // Ensure dual feasibility (`c[j] <= 0.0`) before appending violated rows.
    for j in 0..n {
        if s.c[j] > 1e-4 {
            return false;
        }
        if s.c[j] > 0.0 {
            s.c[j] = 0.0;
        }
    }

    s.t.resize(new_m * n, 0.0);
    s.a_orig.resize(n, 0);

    for row_idx in old_m..new_m {
        let v = s.v_act[row_idx] as usize;
        let mask = &ct.masks[v];
        for (j, &t16) in s.uncov_times.iter().enumerate() {
            s.a_orig[j] = u8::from(mask.test(t16 as usize));
        }

        // s_new = 1 - sum_{t in A_v} y_t
        //       = (1 - sum_{basic y_t in A_v} b[i]) - sum_j (a_nonbasic[j] - sum_{basic y_t in A_v} T[i,j]) x_N[j]
        let mut b_new: f64 = 1.0;
        let out_start = row_idx * n;
        for j in 0..n {
            let col_id = s.collab[j];
            let coeff = if col_id >= 0 && (col_id as usize) < n && s.a_orig[col_id as usize] != 0 {
                1.0 as F
            } else {
                0.0 as F
            };
            s.t[out_start + j] = coeff;
        }

        for i in 0..old_m {
            let rl = s.rowlab[i];
            if rl >= 0 && (rl as usize) < n && s.a_orig[rl as usize] != 0 {
                b_new -= s.b[i] as f64;
                let (head, tail) = s.t.split_at_mut(out_start);
                let src = &head[i * n..(i + 1) * n];
                let dst = &mut tail[..n];
                for j in 0..n {
                    dst[j] -= src[j];
                }
            }
        }

        s.b.push(b_new as F);
        s.rowlab.push((n + row_idx) as i32);
    }
    true
}

/// Dual simplex on the active condensed tableau after appending violated rows (`b[i] < 0`, `c[j] <= 0`).
/// Returns `(pivots, optimal, ok)`. If `!ok`, caller should fall back to cold primal re-solve.
fn run_dual_simplex(s: &mut ActiveLpScratch, max_pivots: u32) -> (u32, bool, bool) {
    let m = s.v_act.len();
    let n = s.uncov_times.len();
    let mut it = 0u32;

    loop {
        // Choose most negative RHS row.
        let mut r = usize::MAX;
        let mut min_b: F = -1e-6;
        for i in 0..m {
            if s.b[i] < min_b {
                min_b = s.b[i];
                r = i;
            }
        }
        if r == usize::MAX {
            for i in 0..m {
                if s.b[i] < 0.0 {
                    s.b[i] = 0.0;
                }
            }
            // Check if dual feasibility held cleanly.
            let dual_ok = (0..n).all(|j| s.c[j] <= 1e-5);
            return (it, dual_ok, dual_ok);
        }
        if it >= max_pivots {
            return (it, false, false);
        }

        // Dual ratio test: min_{j : T[r, j] < -1e-4} c[j] / T[r, j]  (both <= 0, ratio >= 0).
        // Prefer numerically healthy pivots (`< -1e-4`) so f32 rows don't blow up by 1e6x.
        let mut k = usize::MAX;
        let mut best_rat = F::INFINITY;
        let row_r = &s.t[r * n..(r + 1) * n];
        for j in 0..n {
            let a = row_r[j];
            if a < -1e-4 {
                let cj = if s.c[j] > 0.0 { 0.0 } else { s.c[j] };
                let q = cj / a; // >= 0
                if q < best_rat {
                    best_rat = q;
                    k = j;
                }
            }
        }
        if k == usize::MAX {
            // No numerically safe negative pivot -> fall back to clean cold primal re-solve.
            return (it, false, false);
        }

        pivot(s, m, n, r, k);
        for j in 0..n {
            if s.c[j] > 1e-4 {
                return (it + 1, false, false);
            }
            if s.c[j] > 0.0 {
                s.c[j] = 0.0;
            }
        }
        it += 1;
    }
}

/// Extract current `y >= 0`, compute exact `f64` loads on ALL `v in 1..=ct.half` via sparse `nz_times`,
/// and return `(verified_bound, sc, max_load, raw_sum)`.
fn evaluate_and_separate(ct: &CoverTables, s: &mut ActiveLpScratch, nu: usize) -> (f64, f64, f64, f64) {
    let m = s.v_act.len();
    s.y_raw.resize(nu, 0.0);
    s.y_raw[..nu].fill(0.0);
    s.nz_times.clear();

    let mut raw_sum = 0.0f64;
    for i in 0..m {
        let rl = s.rowlab[i];
        if rl >= 0 && (rl as usize) < nu {
            let val = (s.b[i] as f64).max(0.0);
            if val > 0.0 {
                let j = rl as usize;
                s.y_raw[j] = val;
                raw_sum += val;
                s.nz_times.push((s.uncov_times[j] as usize, val));
            }
        }
    }

    s.loads[..=ct.half].fill(0.0);
    for &(t, val) in &s.nz_times {
        for &v16 in &ct.coverers[t] {
            s.loads[v16 as usize] += val;
        }
    }

    let mut mx = 0.0f64;
    for v in 1..=ct.half {
        if s.allowed[v] && s.loads[v] > mx {
            mx = s.loads[v];
        }
    }
    if mx <= 0.0 {
        return (0.0, 0.0, 0.0, 0.0);
    }
    let sc = (1.0 - 1e-12) / mx;
    (raw_sum * sc, sc, mx, raw_sum)
}

#[allow(clippy::too_many_arguments)]
fn build_pruned_result(
    ct: &CoverTables,
    s: &mut ActiveLpScratch,
    nu: usize,
    best_bound: f64,
    best_sc: f64,
    iters: u32,
    rounds: u32,
    max_m_act: u32,
) -> ActiveLpResult {
    for j in 0..nu {
        let val = s.best_y_raw[j] * best_sc;
        if val > 0.0 {
            s.y_time[s.uncov_times[j] as usize] = val;
        }
    }
    let active_rows = collect_active_rows(ct, s, best_sc);
    ActiveLpResult {
        bound: best_bound,
        pruned: true,
        optimal: true,
        iters,
        rounds,
        max_m_act,
        active_rows,
        rcf_fix: Vec::new(),
    }
}

#[allow(clippy::too_many_arguments)]
fn finalize_result(
    ct: &CoverTables,
    s: &mut ActiveLpScratch,
    nu: usize,
    rem: usize,
    best_bound: f64,
    best_sc: f64,
    optimal: bool,
    compute_rcf: bool,
    iters: u32,
    rounds: u32,
    max_m_act: u32,
    _last_sum: f64,
) -> ActiveLpResult {
    // Write best verified/rescaled y into y_time and recompute loads on best_y_raw if needed.
    s.nz_times.clear();
    for j in 0..nu {
        let val = s.best_y_raw[j] * best_sc;
        if val > 0.0 {
            let t = s.uncov_times[j] as usize;
            s.y_time[t] = val;
            s.nz_times.push((t, s.best_y_raw[j]));
        }
    }

    if compute_rcf || !s.v_act.is_empty() {
        s.loads[..=ct.half].fill(0.0);
        for &(t, val) in &s.nz_times {
            for &v16 in &ct.coverers[t] {
                s.loads[v16 as usize] += val;
            }
        }
    }

    let pruned = best_bound > rem as f64 + 1e-9;
    let active_rows = collect_active_rows(ct, s, best_sc);

    let mut rcf_fix = Vec::new();
    if compute_rcf && !pruned && best_sc > 0.0 {
        let rem_f = rem as f64 + 1e-7;
        for v in 1..=ct.half {
            if !s.allowed[v] {
                continue;
            }
            if best_bound + (1.0 - s.loads[v] * best_sc) > rem_f {
                rcf_fix.push(v);
            }
        }
    }

    ActiveLpResult {
        bound: best_bound,
        pruned,
        optimal: optimal || pruned,
        iters,
        rounds,
        max_m_act,
        active_rows,
        rcf_fix,
    }
}

fn collect_active_rows(ct: &CoverTables, s: &ActiveLpScratch, sc: f64) -> Vec<u16> {
    let mut rows: Vec<u16> = Vec::with_capacity(s.v_act.len().min(32));
    if sc <= 0.0 {
        return rows;
    }
    let mut seen = BitSet::ZERO;
    for &v16 in &s.v_act {
        let v = v16 as usize;
        if s.allowed[v] && s.loads[v] * sc >= 0.90 && !seen.test(v) {
            seen.set(v);
            rows.push(v16);
        }
    }
    for v in 1..=ct.half {
        if s.allowed[v] && !seen.test(v) && s.loads[v] * sc >= 0.99 {
            seen.set(v);
            rows.push(v as u16);
        }
    }
    rows.sort_unstable_by(|&a, &b| {
        s.loads[b as usize]
            .partial_cmp(&s.loads[a as usize])
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| a.cmp(&b))
    });
    rows
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lp::{LpScratch, lp_bound};
    use std::time::Instant;

    /// Build a deterministic sample of realistic residual cover nodes at given `(n, p, depths)`.
    fn collect_residual_nodes(
        n: usize,
        p: u32,
        target_rems: &[usize],
        max_nodes: usize,
    ) -> Vec<(usize, BitSet, BitSet, Option<(BitSet, BitSet, usize)>)> {
        let ct = CoverTables::new(n, p);
        let mut out = Vec::new();

        fn dfs(
            ct: &CoverTables,
            rem: usize,
            covered: BitSet,
            forb: BitSet,
            parent_state: Option<(BitSet, BitSet, usize)>,
            target_rems: &[usize],
            max_nodes: usize,
            out: &mut Vec<(usize, BitSet, BitSet, Option<(BitSet, BitSet, usize)>)>,
        ) {
            if out.len() >= max_nodes || rem <= 1 {
                return;
            }
            let uncov = ct.full.and_not(&covered, ct.nw);
            if uncov.is_zero(ct.nw) {
                return;
            }
            if target_rems.contains(&rem) {
                out.push((rem, uncov, forb, parent_state));
            }
            if out.len() >= max_nodes || rem <= 2 {
                return;
            }
            // Pick MRV uncovered time
            let mut best_t = usize::MAX;
            let mut best_deg = u32::MAX;
            for w in 0..ct.nw {
                let mut bits = uncov.w[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let t = (w << 6) + b;
                    let deg = ct.coverer_bits[t].count_and_not(&forb, ct.cov_nw);
                    if deg < best_deg {
                        best_deg = deg;
                        best_t = t;
                    }
                }
            }
            if best_t == usize::MAX || best_deg == 0 {
                return;
            }
            let mut cur_forb = forb;
            let mut branches = 0usize;
            for &v16 in &ct.coverers[best_t] {
                let v = v16 as usize;
                if cur_forb.test(v) {
                    continue;
                }
                let next_cov = covered.or(&ct.masks[v], ct.nw);
                dfs(
                    ct,
                    rem - 1,
                    next_cov,
                    cur_forb,
                    Some((uncov, forb, rem)),
                    target_rems,
                    max_nodes,
                    out,
                );
                cur_forb.set(v);
                branches += 1;
                if branches >= 3 || out.len() >= max_nodes {
                    break;
                }
            }
        }

        let mut root_forb = BitSet::ZERO;
        root_forb.set(1);
        dfs(
            &ct,
            n - 1,
            ct.masks[1],
            root_forb,
            None,
            target_rems,
            max_nodes,
            &mut out,
        );
        out
    }

    fn run_dense_lp(
        ct: &CoverTables,
        uncov: &BitSet,
        forb: &BitSet,
        rem: usize,
        early: bool,
        sc: &mut LpScratch,
    ) -> (f64, bool, u32, usize, usize, Vec<usize>) {
        let mut pos = [u16::MAX; 640];
        let mut nu = 0usize;
        for w in 0..ct.nw {
            let mut bits = uncov.w[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                pos[(w << 6) + b] = nu as u16;
                nu += 1;
            }
        }
        let nwu = (nu + 63) / 64;
        let mut cols = Vec::with_capacity(ct.half);
        let mut vids = Vec::with_capacity(ct.half);
        for v in 1..=ct.half {
            if forb.test(v) {
                continue;
            }
            let mut c = vec![0u64; nwu];
            let mut any = false;
            for w in 0..ct.nw {
                let mut bits = ct.masks[v].w[w] & uncov.w[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let i = pos[(w << 6) + b] as usize;
                    c[i >> 6] |= 1u64 << (i & 63);
                    any = true;
                }
            }
            if any {
                cols.push(c);
                vids.push(v);
            }
        }
        let r = lp_bound(&cols, nu, rem as f64, early, 3000, sc);
        let mut fix = Vec::new();
        if !r.pruned && sc.y.len() == nu {
            let sumy: f64 = sc.y.iter().sum();
            for (ci, c) in cols.iter().enumerate() {
                let mut load = 0f64;
                for (w, &word) in c.iter().enumerate() {
                    let mut bits = word;
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        load += sc.y[(w << 6) + b];
                    }
                }
                if sumy + (1.0 - load) > rem as f64 + 1e-7 {
                    fix.push(vids[ci]);
                }
            }
        }
        (r.bound, r.pruned, r.iters, r.m as usize, r.nu as usize, fix)
    }

    fn verify_y_soundness(ct: &CoverTables, uncov: &BitSet, forb: &BitSet, y_time: &[f64], bound: f64) {
        if bound.is_infinite() {
            return;
        }
        assert_eq!(y_time.len(), ct.half);
        let mut sum = 0.0f64;
        for t in 0..ct.half {
            assert!(y_time[t] >= 0.0, "negative y_time[{t}]={}", y_time[t]);
            if !uncov.test(t) {
                assert_eq!(y_time[t], 0.0, "covered t={t} has nonzero y_time={}", y_time[t]);
            }
            sum += y_time[t];
        }
        assert!(
            (sum - bound).abs() <= 1e-9 * (1.0 + bound),
            "sum(y_time)={sum} != bound={bound}"
        );
        for v in 1..=ct.half {
            if forb.test(v) {
                continue;
            }
            let mut load = 0.0f64;
            for w in 0..ct.nw {
                let mut bits = ct.masks[v].w[w] & uncov.w[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    load += y_time[(w << 6) + b];
                }
            }
            assert!(
                load <= 1.0 + 1e-11,
                "constraint v={v} violated: load={load}"
            );
        }
    }

    #[test]
    fn test_active_lp_matches_dense() {
        let configs = [
            (9usize, 199u32, vec![4usize, 5, 6, 7]),
            (12, 307, vec![5, 6, 7, 8, 9]),
            (17, 701, vec![7, 8, 9, 10, 12]),
            (18, 821, vec![8, 9, 10, 12]),
        ];

        let mut dense_sc = LpScratch::new();
        let mut act_sc = ActiveLpScratch::new();
        let mut total_nodes = 0usize;
        let mut max_abs_diff = 0.0f64;

        for (n, p, rems) in &configs {
            let ct = CoverTables::new(*n, *p);
            let nodes = collect_residual_nodes(*n, *p, rems, 20);
            assert!(nodes.len() >= 15, "too few nodes for k={}", n + 1);

            for (rem, uncov, forb, parent_opt) in &nodes {
                total_nodes += 1;
                let (d_bound, _, _, _, _, _d_fix) =
                    run_dense_lp(&ct, uncov, forb, *rem, false, &mut dense_sc);

                // Cold active LP (optimality)
                let res_cold = solve_active(
                    &ct,
                    uncov,
                    forb,
                    *rem,
                    None,
                    false,
                    true,
                    3000,
                    &mut act_sc,
                );
                verify_y_soundness(&ct, uncov, forb, &act_sc.y_time, res_cold.bound);
                assert!(
                    res_cold.bound <= d_bound + 1e-4,
                    "soundness failure k={} p={} rem={rem}: active={} > dense={d_bound}",
                    n + 1,
                    p,
                    res_cold.bound
                );
                let diff = (d_bound - res_cold.bound).abs();
                if d_bound.is_finite() {
                    max_abs_diff = max_abs_diff.max(diff);
                    assert!(
                        diff <= 1e-3,
                        "accuracy gap k={} p={} rem={rem}: active={} vs dense={d_bound} (diff={diff})",
                        n + 1,
                        p,
                        res_cold.bound
                    );
                }

                // Verify RCF soundness manually on act_sc.y_time
                if !res_cold.pruned {
                    for &v in &res_cold.rcf_fix {
                        assert!(!forb.test(v));
                        let mut load = 0.0f64;
                        for w in 0..ct.nw {
                            let mut bits = ct.masks[v].w[w] & uncov.w[w];
                            while bits != 0 {
                                let b = bits.trailing_zeros() as usize;
                                bits &= bits - 1;
                                load += act_sc.y_time[(w << 6) + b];
                            }
                        }
                        assert!(
                            res_cold.bound + (1.0 - load) > *rem as f64 + 1e-8,
                            "bad RCF v={v}: bound={} load={load} rem={rem}",
                            res_cold.bound
                        );
                    }
                }

                // Warm active LP from parent
                if let Some((p_uncov, p_forb, p_rem)) = parent_opt {
                    let p_res = solve_active(
                        &ct,
                        p_uncov,
                        p_forb,
                        *p_rem,
                        None,
                        false,
                        false,
                        3000,
                        &mut act_sc,
                    );
                    let res_warm = solve_active(
                        &ct,
                        uncov,
                        forb,
                        *rem,
                        Some(&p_res.active_rows),
                        false,
                        true,
                        3000,
                        &mut act_sc,
                    );
                    verify_y_soundness(&ct, uncov, forb, &act_sc.y_time, res_warm.bound);
                    assert!(
                        (d_bound - res_warm.bound).abs() <= 1e-3,
                        "warm accuracy gap k={} p={} rem={rem}: warm={} vs dense={d_bound}",
                        n + 1,
                        p,
                        res_warm.bound
                    );
                }
            }
        }

        // Edge cases: nu == 0, uncoverable time
        let ct10 = CoverTables::new(9, 199);
        let res_empty = solve_active(&ct10, &BitSet::ZERO, &BitSet::ZERO, 4, None, true, true, 3000, &mut act_sc);
        assert_eq!(res_empty.bound, 0.0);
        assert!(!res_empty.pruned);
        assert!(res_empty.optimal);

        let all_forb = BitSet::full(ct10.half + 1);
        let mut one_uncov = BitSet::ZERO;
        one_uncov.set(0);
        let res_inf = solve_active(&ct10, &one_uncov, &all_forb, 4, None, true, true, 3000, &mut act_sc);
        assert!(res_inf.bound.is_infinite());
        assert!(res_inf.pruned);
        assert!(res_inf.optimal);

        println!(
            "test_active_lp_matches_dense OK: checked {total_nodes} residual nodes, max_abs_diff={max_abs_diff:.2e}"
        );
    }

    #[test]
    #[ignore = "benchmark sweep; run with cargo test --release -- --ignored --nocapture"]
    fn bench_active_lp_vs_dense() {
        let configs = [
            ("k=10 p=199", 9usize, 199u32, vec![4usize, 5, 6, 7]),
            ("k=13 p=307", 12, 307, vec![5, 6, 7, 8, 9]),
            ("k=18 p=701", 17, 701, vec![7, 8, 9]),
            ("k=19 p=821", 18, 821, vec![8, 9]),
        ];

        let mut dense_sc = LpScratch::new();
        let mut act_sc = ActiveLpScratch::new();

        for (label, n, p, rems) in &configs {
            let ct = CoverTables::new(*n, *p);
            let nodes = collect_residual_nodes(*n, *p, rems, 24);
            let reps = if *n >= 16 { 5 } else { 20 };

            // Precompute parent active_rows for warm-start comparison
            let mut parent_actives: Vec<Option<Vec<u16>>> = Vec::with_capacity(nodes.len());
            for (_, _, _, parent_opt) in &nodes {
                if let Some((p_uncov, p_forb, p_rem)) = parent_opt {
                    let pres = solve_active(&ct, p_uncov, p_forb, *p_rem, None, true, false, 3000, &mut act_sc);
                    parent_actives.push(Some(pres.active_rows));
                } else {
                    parent_actives.push(None);
                }
            }

            // 1. Dense lp::lp_bound (including setup of cols, matching solver.rs)
            let t0 = Instant::now();
            let mut d_iters = 0u64;
            let mut d_m = 0u64;
            let mut d_sum = 0.0f64;
            let mut d_bounds = Vec::with_capacity(nodes.len());
            for _ in 0..reps {
                d_bounds.clear();
                for (rem, uncov, forb, _) in &nodes {
                    let (bd, _, it, m, _, _) = run_dense_lp(&ct, uncov, forb, *rem, true, &mut dense_sc);
                    d_iters += it as u64;
                    d_m += m as u64;
                    d_sum += bd;
                    d_bounds.push(bd);
                }
            }
            let d_ns = t0.elapsed().as_nanos() as f64 / (reps * nodes.len()) as f64;

            println!("\n=== {label} ({} nodes x {reps} reps) ===", nodes.len());
            println!(
                "  dense lp_bound : {:7.2} us/node | avg_m={:5.1} | avg_iters={:5.1} | sum={:.3}",
                d_ns / 1e3,
                d_m as f64 / (reps * nodes.len()) as f64,
                d_iters as f64 / (reps * nodes.len()) as f64,
                d_sum / reps as f64
            );

            let modes = [
                ("DualIncr (cold)", SolveMode::DualIncr, false),
                ("ColdResolve (cold)", SolveMode::ColdResolve, false),
                ("CrashDualIncr (cold)", SolveMode::CrashDualIncr, false),
                ("CrashColdRes (cold)", SolveMode::CrashColdResolve, false),
                ("CrashDualIncr (warm)", SolveMode::CrashDualIncr, true),
                ("DualIncr (warm)", SolveMode::DualIncr, true),
            ];

            for (mname, mode, use_warm) in modes {
                let t1 = Instant::now();
                let mut a_iters = 0u64;
                let mut a_rounds = 0u64;
                let mut a_m = 0u64;
                let mut a_sum = 0.0f64;
                let mut max_diff = 0.0f64;
                for _ in 0..reps {
                    for (idx, (rem, uncov, forb, _)) in nodes.iter().enumerate() {
                        let pa = if use_warm {
                            parent_actives[idx].as_deref()
                        } else {
                            None
                        };
                        let res = solve_active_impl(
                            &ct,
                            uncov,
                            forb,
                            *rem,
                            pa,
                            true,
                            false,
                            3000,
                            mode,
                            &mut act_sc,
                        );
                        a_iters += res.iters as u64;
                        a_rounds += res.rounds as u64;
                        a_m += res.max_m_act as u64;
                        a_sum += res.bound;
                        max_diff = max_diff.max((res.bound - d_bounds[idx]).abs());
                    }
                }
                let a_ns = t1.elapsed().as_nanos() as f64 / (reps * nodes.len()) as f64;
                let speedup = d_ns / a_ns;
                println!(
                    "  {:<21}: {:7.2} us/node ({:5.2}x) | avg_m_act={:5.1} | avg_rnd={:4.2} | avg_it={:6.1} | sum={:.3} | max_diff={:.2e}",
                    mname,
                    a_ns / 1e3,
                    speedup,
                    a_m as f64 / (reps * nodes.len()) as f64,
                    a_rounds as f64 / (reps * nodes.len()) as f64,
                    a_iters as f64 / (reps * nodes.len()) as f64,
                    a_sum / reps as f64,
                    max_diff
                );
            }
        }
    }
}
