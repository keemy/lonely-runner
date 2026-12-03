//! 0-1/2 Chvatal-Gomory odd-set packing cuts and LP/Cap2 branching helpers (Track #3).
//!
//! Part A (`cg_strengthen`):
//!   Given uncovered times `U` (`0..nu`), allowed classes `V` (`cols[ci]` bitset over `0..nu`),
//!   and a base packing dual `y0 >= 0`, separates violated 0-1/2 CG odd-set cuts
//!   `sum_{v in V} ceil(|A_v ∩ S| / 2) * x_v >= (|S| + 1) / 2` for `|S| = 3` and `|S| = 5`,
//!   solves a generalized packing-dual LP with lazy active-row generation, and verifies/rescales
//!   all dual variables `(y', z')` in exact `f64` against ALL allowed classes `v in V`.
//!   Also supports cut-strengthened LP-RCF: `bound_total + (1 - L'(v)) > rem`.
//!
//! Part B (`pick_branch_time_and_order`):
//!   - Mode 1 (`DualMrv`): Dual-weighted MRV `(deg(t), -y_t)` + coverers by descending `L(v)`.
//!   - Mode 2 (`Cap2Strong`): LP-independent Cap2/Look-ahead Strong Branching over top `K = 6`
//!     lowest-degree times with exact child filtering (`need2 > sum_top`) + `cur_forb`
//!     sibling propagation, coverers ordered by descending `c_v`.
//!   - Mode 3 (`LpDualStrong`): LP-Dual Strong Branching combining `y_t`, `L(v)` RCF, and
//!     look-ahead + `cur_forb` sibling propagation across top `K = 6` candidates, coverers
//!     ordered by descending `L(v)`.

use std::cmp::Ordering;

use crate::bitset::BitSet;
use crate::math::{CoverTables, MAX_N};

pub type F = f32;

const MAX_ACTIVE_TIMES: usize = 128;
const MAX_CAND_POOL: usize = 24;
const MAX_CAND_5_POOL: usize = 12;
const MAX_INIT_ROWS: usize = 80;
const MAX_TOTAL_ROWS: usize = 160;
const SLACK_BASE: i32 = 100_000;

/// One 0-1/2 Chvatal-Gomory odd-set packing cut over local uncovered time indices `0..nu`.
#[derive(Clone, Debug, Default)]
pub struct CgCut {
    pub times: [u16; 5],
    pub len: u8,
    pub rhs: f64,
    pub z: f64,
}

impl CgCut {
    #[inline]
    pub fn from_slice(s: &[u16], z: f64) -> Self {
        debug_assert!(s.len() == 3 || s.len() == 5);
        let mut times = [0u16; 5];
        for (i, &t) in s.iter().enumerate() {
            times[i] = t;
        }
        let len = s.len() as u8;
        let rhs = ((len as usize + 1) / 2) as f64;
        Self {
            times,
            len,
            rhs,
            z,
        }
    }

    #[inline]
    pub fn slice(&self) -> &[u16] {
        &self.times[..self.len as usize]
    }

    /// Compute `ceil(|A_v ∩ S| / 2)` for a class bitset `col` over `0..nu`.
    #[inline]
    pub fn coeff_for_col(&self, col: &[u64]) -> u32 {
        let mut hits = 0u32;
        for &t in self.slice() {
            let ti = t as usize;
            if ((col[ti >> 6] >> (ti & 63)) & 1) != 0 {
                hits += 1;
            }
        }
        (hits + 1) >> 1
    }
}

/// Output of `cg_strengthen`, verified in `f64` against all allowed classes.
#[derive(Clone, Debug, Default)]
pub struct CgResult {
    pub bound: f64,
    pub base_bound: f64,
    pub pruned: bool,
    pub iters: u32,
    pub cuts_tried: usize,
    pub cuts_active: usize,
    pub base_rcf_fixed: usize,
    pub rcf_fixed: usize,
    pub y: Vec<f64>,
    pub loads: Vec<f64>,
    pub cuts: Vec<CgCut>,
}

/// Reusable scratch memory for `cg_strengthen`.
#[derive(Default)]
pub struct CgScratch {
    t: Vec<F>,
    b: Vec<F>,
    c: Vec<F>,
    rowlab: Vec<i32>,
    collab: Vec<i32>,
    rowk: Vec<F>,
    base_loads: Vec<f64>,
    y_cur: Vec<f64>,
    y_best: Vec<f64>,
    loads_best: Vec<f64>,
    raw_loads: Vec<f64>,
    y_rest: Vec<f64>,
    in_row_set: Vec<bool>,
}

impl CgScratch {
    pub fn new() -> Self {
        Self::default()
    }
}

#[inline]
fn col_has_bit(col: &[u64], bit: usize) -> bool {
    ((col[bit >> 6] >> (bit & 63)) & 1) != 0
}

/// Build `lp::lp_bound`-compatible `cols` and mappings from `CoverTables`, `covered`, `forb`.
/// Returns `(cols, vids, u_times, nu)`:
/// - `u_times[u]` = original time index in `0..ct.half` for local index `u in 0..nu`
/// - `vids[ci]` = original speed class `v in 1..=ct.half` for `cols[ci]`
pub fn build_cols_from_bitset(
    ct: &CoverTables,
    covered: &BitSet,
    forb: &BitSet,
) -> (Vec<Vec<u64>>, Vec<usize>, Vec<usize>, usize) {
    let uncov = ct.full.and_not(covered, ct.nw);
    let mut pos = [u16::MAX; 512];
    let mut u_times = Vec::new();
    for w in 0..ct.nw {
        let mut bits = uncov.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let t = (w << 6) + b;
            pos[t] = u_times.len() as u16;
            u_times.push(t);
        }
    }
    let nu = u_times.len();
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
                let idx = pos[(w << 6) + b] as usize;
                c[idx >> 6] |= 1u64 << (idx & 63);
                any = true;
            }
        }
        if any {
            cols.push(c);
            vids.push(v);
        }
    }
    (cols, vids, u_times, nu)
}

/// Evaluate exact `f64` loads on ALL `cols`, rescale `(y, z)` by `(1 - 1e-12) / M` so every
/// constraint has `L'(ci) <= 1 - 1e-12`, and return `(bound, raw_max)`.
fn verify_and_rescale_all(
    cols: &[Vec<u64>],
    y: &[f64],
    cuts: &[CgCut],
    raw_loads: &mut Vec<f64>,
) -> (f64, f64) {
    raw_loads.clear();
    raw_loads.resize(cols.len(), 0.0);
    let mut mx = 0.0f64;
    for (ci, col) in cols.iter().enumerate() {
        let mut load = 0.0f64;
        for (w, &word) in col.iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                load += y[(w << 6) + b];
            }
        }
        for cut in cuts {
            if cut.z > 0.0 {
                let c = cut.coeff_for_col(col);
                if c > 0 {
                    load += (c as f64) * cut.z;
                }
            }
        }
        raw_loads[ci] = load;
        if load > mx {
            mx = load;
        }
    }
    if mx <= 0.0 {
        return (0.0, 0.0);
    }
    let sum_y: f64 = y.iter().sum();
    let sum_z: f64 = cuts.iter().map(|c| c.rhs * c.z).sum();
    let sc = (1.0 - 1e-12) / mx;
    ((sum_y + sum_z) * sc, mx)
}

/// Continue dense Tucker-form `f32` simplex on an already-initialized tableau `(s.t, s.b, s.c, s.rowlab, s.collab)`.
/// Returns `(iters, optimal)`.
fn continue_packing_simplex(
    m: usize,
    n: usize,
    maxit: u32,
    s: &mut CgScratch,
) -> (u32, bool) {
    s.rowk.clear();
    s.rowk.resize(n, 0.0);

    let mut it = 0u32;
    let mut optimal = false;
    while it < maxit {
        let mut k = usize::MAX;
        let mut best: F = 1e-6;
        for j in 0..n {
            if s.c[j] > best {
                best = s.c[j];
                k = j;
            }
        }
        if k == usize::MAX {
            optimal = true;
            break;
        }
        let mut r = usize::MAX;
        let mut rat = F::INFINITY;
        for i in 0..m {
            let a = s.t[i * n + k];
            if a > 1e-6 {
                let q = s.b[i] / a;
                if q < rat {
                    rat = q;
                    r = i;
                }
            }
        }
        if r == usize::MAX {
            break;
        }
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
            if s.b[i] < 0.0 {
                s.b[i] = 0.0;
            }
        }
        let ck = s.c[k];
        for j in 0..n {
            s.c[j] -= ck * s.rowk[j];
        }
        s.c[k] = -ck * ip;
        s.t[r * n..(r + 1) * n].copy_from_slice(&s.rowk);
        s.b[r] = br;
        let tmp = s.collab[k];
        s.collab[k] = s.rowlab[r];
        s.rowlab[r] = tmp;
        it += 1;
    }
    (it, optimal)
}

/// Extract primal values `(y, cuts)` and primal multipliers `x*` on `rows`, then verify in `f64`
/// against ALL `cols`. Updates `best_bound`, `s.y_best`, `s.loads_best`, `best_cuts` if improved.
/// Returns `(primal_on_rows, y_active, raw_max)`.
#[allow(clippy::too_many_arguments)]
fn extract_and_verify(
    cols: &[Vec<u64>],
    active_times: &[usize],
    y_fixed_base: &[f64],
    local_cuts: &mut [CgCut],
    rows: &[usize],
    target: f64,
    best_bound: &mut f64,
    best_cuts: &mut Vec<CgCut>,
    s: &mut CgScratch,
) -> (Vec<(usize, f64)>, Vec<f64>, f64) {
    let nt = active_times.len();
    let n_act = nt + local_cuts.len();

    s.y_cur.clear();
    s.y_cur.extend_from_slice(y_fixed_base);
    for &t in active_times {
        s.y_cur[t] = 0.0;
    }
    for cut in local_cuts.iter_mut() {
        cut.z = 0.0;
    }
    for (ri, &lab) in s.rowlab.iter().enumerate() {
        if lab >= 0 && (lab as usize) < n_act {
            let val = (s.b[ri] as f64).max(0.0);
            let j = lab as usize;
            if j < nt {
                s.y_cur[active_times[j]] = val;
            } else {
                local_cuts[j - nt].z = val;
            }
        }
    }
    let y_active: Vec<f64> = active_times.iter().map(|&t| s.y_cur[t]).collect();

    let mut primal = Vec::new();
    for (j, &lab) in s.collab.iter().enumerate() {
        if lab >= SLACK_BASE {
            let ri = (lab - SLACK_BASE) as usize;
            let xv = (-s.c[j] as f64).max(0.0);
            if xv > 1e-5 {
                primal.push((rows[ri], xv));
            }
        }
    }

    let (bd, raw_mx) = verify_and_rescale_all(cols, &s.y_cur, local_cuts, &mut s.raw_loads);
    if bd > *best_bound {
        *best_bound = bd;
        let sc = if raw_mx > 0.0 {
            (1.0 - 1e-12) / raw_mx
        } else {
            0.0
        };
        s.y_best.clear();
        s.y_best.extend(s.y_cur.iter().map(|&v| v * sc));
        s.loads_best.clear();
        s.loads_best.extend(s.raw_loads.iter().map(|&v| v * sc));
        best_cuts.clear();
        for cut in local_cuts.iter() {
            if cut.z * sc > 1e-12 {
                let mut c2 = cut.clone();
                c2.z = cut.z * sc;
                best_cuts.push(c2);
            }
        }
    }
    let _ = target;
    (primal, y_active, raw_mx)
}

/// Append `new_cuts` with positive reduced cost directly into the current optimal Tucker tableau
/// using the inverse basis columns `B^{-1}` already stored at the slack positions!
/// Returns the number of cuts appended.
fn append_cuts_to_tableau(
    cols: &[Vec<u64>],
    rows: &[usize],
    nt: usize,
    cur_cuts: &mut Vec<CgCut>,
    new_cuts: &[CgCut],
    s: &mut CgScratch,
) -> usize {
    let m_act = rows.len();
    let n_cur = nt + cur_cuts.len();
    if m_act == 0 || new_cuts.is_empty() {
        return 0;
    }

    // Map each original slack `ri in 0..m_act` to its position in rowlab (<0) or collab (>=0)
    let mut slack_pos = vec![0i32; m_act];
    for (r, &lab) in s.rowlab.iter().enumerate() {
        if lab >= SLACK_BASE {
            let ri = (lab - SLACK_BASE) as usize;
            if ri < m_act {
                slack_pos[ri] = -(r as i32) - 1;
            }
        }
    }
    for (j, &lab) in s.collab.iter().enumerate() {
        if lab >= SLACK_BASE {
            let ri = (lab - SLACK_BASE) as usize;
            if ri < m_act {
                slack_pos[ri] = j as i32;
            }
        }
    }

    let c_orig_row: Vec<F> = s
        .rowlab
        .iter()
        .map(|&lab| {
            if lab >= SLACK_BASE || lab < 0 {
                0.0
            } else if (lab as usize) < nt {
                1.0
            } else {
                cur_cuts[(lab as usize) - nt].rhs as F
            }
        })
        .collect();

    let mut kept_cols: Vec<Vec<F>> = Vec::new();
    let mut kept_rc: Vec<F> = Vec::new();
    let mut kept_cuts: Vec<CgCut> = Vec::new();

    for cut in new_cuts {
        let mut col_new = vec![0.0 as F; m_act];
        for (ri, &ci) in rows.iter().enumerate() {
            let a = cut.coeff_for_col(&cols[ci]) as F;
            if a == 0.0 {
                continue;
            }
            let sp = slack_pos[ri];
            if sp < 0 {
                let r = (-sp - 1) as usize;
                col_new[r] += a;
            } else {
                let j = sp as usize;
                for r in 0..m_act {
                    col_new[r] += a * s.t[r * n_cur + j];
                }
            }
        }
        let mut rc = cut.rhs as F;
        for r in 0..m_act {
            if c_orig_row[r] != 0.0 {
                rc -= c_orig_row[r] * col_new[r];
            }
        }
        if rc > 1e-4 {
            kept_cols.push(col_new);
            kept_rc.push(rc);
            kept_cuts.push(cut.clone());
        }
    }

    let k_new = kept_cuts.len();
    if k_new == 0 {
        return 0;
    }

    // Widen s.t from width n_cur to width n_new = n_cur + k_new
    let n_new = n_cur + k_new;
    let mut t_new = vec![0.0 as F; m_act * n_new];
    for r in 0..m_act {
        t_new[r * n_new..r * n_new + n_cur].copy_from_slice(&s.t[r * n_cur..(r + 1) * n_cur]);
        for (d, kc) in kept_cols.iter().enumerate() {
            t_new[r * n_new + n_cur + d] = kc[r];
        }
    }
    s.t = t_new;
    s.c.extend_from_slice(&kept_rc);
    for d in 0..k_new {
        s.collab.push((n_cur + d) as i32);
    }
    cur_cuts.extend(kept_cuts);
    k_new
}

/// Build and solve the active-row LP on `active_times` + `cand_cuts`, dynamically adding
/// violated rows from `cols` until feasible (or up to `max_lazy_rounds`).
#[allow(clippy::too_many_arguments)]
fn solve_with_lazy_rows(
    cols: &[Vec<u64>],
    _nu: usize,
    active_times: &[usize],
    y_fixed_base: &[f64],
    cand_cuts: &mut Vec<CgCut>,
    rows: &mut Vec<usize>,
    max_lazy_rounds: usize,
    target: f64,
    best_bound: &mut f64,
    best_cuts: &mut Vec<CgCut>,
    s: &mut CgScratch,
) -> (Vec<(usize, f64)>, Vec<f64>, u32) {
    let nt = active_times.len();
    let n_act = nt + cand_cuts.len();
    let mut total_iters = 0u32;
    let mut last_y_active = vec![0.0f64; nt];
    let mut last_primal: Vec<(usize, f64)> = Vec::new();

    s.in_row_set.clear();
    s.in_row_set.resize(cols.len(), false);
    for &ci in rows.iter() {
        s.in_row_set[ci] = true;
    }

    for round in 0..max_lazy_rounds {
        let m_act = rows.len();
        if m_act == 0 || n_act == 0 {
            break;
        }
        s.t.clear();
        s.t.resize(m_act * n_act, 0.0);
        s.b.clear();
        s.b.reserve(m_act);
        for (ri, &ci) in rows.iter().enumerate() {
            let col = &cols[ci];
            let row_off = ri * n_act;
            for (j, &t) in active_times.iter().enumerate() {
                if col_has_bit(col, t) {
                    s.t[row_off + j] = 1.0;
                }
            }
            for (cj, cut) in cand_cuts.iter().enumerate() {
                let coeff = cut.coeff_for_col(col);
                if coeff > 0 {
                    s.t[row_off + nt + cj] = coeff as F;
                }
            }
            let rhs = (1.0 - s.y_rest[ci]).max(0.0);
            let pert = 1e-7 * (((ri as u64).wrapping_mul(2654435761) % 100) as F);
            s.b.push(rhs as F + pert);
        }
        s.c.clear();
        s.c.reserve(n_act);
        for _ in 0..nt {
            s.c.push(1.0);
        }
        for cut in cand_cuts.iter() {
            s.c.push(cut.rhs as F);
        }
        s.rowlab.clear();
        s.rowlab.extend((0..m_act).map(|i| SLACK_BASE + i as i32));
        s.collab.clear();
        s.collab.extend(0..n_act as i32);

        let (it, _opt) = continue_packing_simplex(m_act, n_act, 1200, s);
        total_iters += it;

        let (primal, y_act, _raw_mx) = extract_and_verify(
            cols,
            active_times,
            y_fixed_base,
            cand_cuts,
            rows,
            target,
            best_bound,
            best_cuts,
            s,
        );
        last_primal = primal;
        last_y_active = y_act;

        if *best_bound > target + 1e-9 {
            break;
        }
        if round + 1 >= max_lazy_rounds || rows.len() >= MAX_TOTAL_ROWS {
            break;
        }
        let mut viols: Vec<(f64, usize)> = Vec::new();
        for (ci, &ld) in s.raw_loads.iter().enumerate() {
            if !s.in_row_set[ci] && ld > 1.0 + 1e-4 {
                viols.push((ld, ci));
            }
        }
        if viols.is_empty() {
            break;
        }
        viols.sort_by(|a, b| b.0.total_cmp(&a.0));
        let room = MAX_TOTAL_ROWS.saturating_sub(rows.len()).min(16);
        for &(_, ci) in viols.iter().take(room) {
            s.in_row_set[ci] = true;
            rows.push(ci);
        }
    }

    (last_primal, last_y_active, total_iters)
}

/// Separate violated `|S| = 3` and `|S| = 5` 0-1/2 CG cuts using primal multipliers `primal`
/// (`(ci, x_val)`). Returns diversified cuts sorted by primal violation descending.
fn separate_cg_cuts(
    cols: &[Vec<u64>],
    active_times: &[usize],
    y_active: &[f64],
    primal: &[(usize, f64)],
    existing: &[CgCut],
    max_3: usize,
    max_5: usize,
) -> Vec<CgCut> {
    if primal.is_empty() || active_times.len() < 3 {
        return Vec::new();
    }

    // Build candidate time pool `pool` of size <= MAX_CAND_POOL (24) from `active_times`.
    // Score each t in active_times: fractionality `min(y, 1-y)` + tight primal cover indicator.
    let mut scored_t: Vec<(f64, usize)> = Vec::with_capacity(active_times.len());
    for (j, &t) in active_times.iter().enumerate() {
        let yt = y_active[j];
        let frac = if yt > 0.005 && yt < 0.995 {
            yt.min(1.0 - yt) + 1.0
        } else if yt > 1e-5 {
            yt * 0.5
        } else {
            // Degenerate t = 0: check if tightly covered in primal
            let mut cov_x = 0.0f64;
            for &(ci, xv) in primal {
                if col_has_bit(&cols[ci], t) {
                    cov_x += xv;
                }
            }
            if cov_x <= 1.05 {
                0.25
            } else {
                0.0
            }
        };
        if frac > 0.0 {
            scored_t.push((frac, t));
        }
    }
    scored_t.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let pool: Vec<usize> = scored_t
        .into_iter()
        .take(MAX_CAND_POOL)
        .map(|x| x.1)
        .collect();
    let kc = pool.len();
    if kc < 3 {
        return Vec::new();
    }

    // Build compact u32 bitmasks over `0..kc` for nonzero primal rows, sorted descending by xv.
    let mut p_masks: Vec<(u32, f64)> = Vec::with_capacity(primal.len());
    for &(ci, xv) in primal {
        let col = &cols[ci];
        let mut mask = 0u32;
        for (bi, &t) in pool.iter().enumerate() {
            if col_has_bit(col, t) {
                mask |= 1u32 << bi;
            }
        }
        if mask != 0 {
            p_masks.push((mask, xv));
        }
    }
    p_masks.sort_by(|a, b| b.1.total_cmp(&a.1));

    let is_existing = |sorted_s: &[u16]| -> bool {
        existing.iter().any(|c| c.slice() == sorted_s)
    };

    // 1. Enumerate 3-element odd sets across ALL `active_times` (`<= 36`) using the exact identity:
    //    ceil(|A_v ∩ {a,b,c}| / 2) = I_a + I_b + I_c - I_ab - I_bc - I_ac + 2*I_abc
    //    so LHS({a,b,c}) = cov_x[a] + cov_x[b] + cov_x[c] - pair_x[a][b] - pair_x[b][c] - pair_x[a][c] + 2*triple_x[a][b][c].
    //    If cov_sum - pair_sum >= 2.0 - 0.005, skip immediately without scanning `primal`!
    let na = active_times.len().min(128);
    let mut act_masks: Vec<([u64; 2], f64)> = Vec::with_capacity(primal.len());
    let mut cov_x = vec![0.0f64; na];
    let mut pair_x = vec![0.0f64; na * na];
    for &(ci, xv) in primal {
        let col = &cols[ci];
        let mut mask = [0u64; 2];
        for (j, &t) in active_times.iter().take(na).enumerate() {
            if col_has_bit(col, t) {
                mask[j >> 6] |= 1u64 << (j & 63);
                cov_x[j] += xv;
            }
        }
        if mask != [0, 0] {
            act_masks.push((mask, xv));
            // Collect set bit indices in `mask` (at most a handful per row)
            let mut bits_idx = [0usize; 128];
            let mut nb = 0usize;
            for w in 0..2 {
                let mut m = mask[w];
                while m != 0 {
                    let b = m.trailing_zeros() as usize;
                    m &= m - 1;
                    bits_idx[nb] = (w << 6) + b;
                    nb += 1;
                }
            }
            for ia in 0..nb {
                let a = bits_idx[ia];
                for ib in (ia + 1)..nb {
                    let b = bits_idx[ib];
                    pair_x[a * na + b] += xv;
                }
            }
        }
    }
    act_masks.sort_by(|a, b| b.1.total_cmp(&a.1));

    let mut cands3: Vec<(f64, [u16; 3])> = Vec::new();
    let cutoff3 = 2.0 - 0.005;
    for a in 0..na {
        for b in (a + 1)..na {
            let p_ab = pair_x[a * na + b];
            let base_ab = cov_x[a] + cov_x[b] - p_ab;
            for c in (b + 1)..na {
                let lb_tri = base_ab + cov_x[c] - pair_x[a * na + c] - pair_x[b * na + c];
                if lb_tri >= cutoff3 {
                    continue;
                }
                let mut s = [0u64; 2];
                s[a >> 6] |= 1u64 << (a & 63);
                s[b >> 6] |= 1u64 << (b & 63);
                s[c >> 6] |= 1u64 << (c & 63);
                let mut triple_x = 0.0f64;
                for &(pm, xv) in &act_masks {
                    if (pm[0] & s[0]) == s[0] && (pm[1] & s[1]) == s[1] {
                        triple_x += xv;
                        if lb_tri + 2.0 * triple_x >= cutoff3 {
                            break;
                        }
                    }
                }
                let lhs = lb_tri + 2.0 * triple_x;
                if lhs < cutoff3 {
                    let mut times = [
                        active_times[a] as u16,
                        active_times[b] as u16,
                        active_times[c] as u16,
                    ];
                    times.sort_unstable();
                    if !is_existing(&times) {
                        cands3.push((2.0 - lhs, times));
                    }
                }
            }
        }
    }
    cands3.sort_by(|a, b| b.0.total_cmp(&a.0));

    // 2. Separate 5-element odd sets: exhaustive on top MAX_CAND_5_POOL + greedy extension from top 3-sets
    let mut cands5: Vec<(f64, [u16; 5])> = Vec::new();
    if kc >= 5 && max_5 > 0 {
        let k5 = kc.min(MAX_CAND_5_POOL);
        let cutoff5 = 3.0 - 0.005;
        for a in 0..k5 {
            let ma = 1u32 << a;
            for b in (a + 1)..k5 {
                let mab = ma | (1u32 << b);
                for c in (b + 1)..k5 {
                    let mabc = mab | (1u32 << c);
                    for d in (c + 1)..k5 {
                        let mabcd = mabc | (1u32 << d);
                        for e in (d + 1)..k5 {
                            let s = mabcd | (1u32 << e);
                            let mut lhs = 0.0f64;
                            for &(pm, xv) in &p_masks {
                                let h = (pm & s).count_ones();
                                if h > 0 {
                                    lhs += (((h + 1) >> 1) as f64) * xv;
                                    if lhs >= cutoff5 {
                                        break;
                                    }
                                }
                            }
                            if lhs < cutoff5 {
                                let mut times = [
                                    pool[a] as u16,
                                    pool[b] as u16,
                                    pool[c] as u16,
                                    pool[d] as u16,
                                    pool[e] as u16,
                                ];
                                times.sort_unstable();
                                if !is_existing(&times) {
                                    cands5.push((3.0 - lhs, times));
                                }
                            }
                        }
                    }
                }
            }
        }

        // Greedy 3 -> 5 extension over full pool when kc > k5
        if kc > k5 {
            let eval5 = |s: u32| -> f64 {
                let mut lhs = 0.0f64;
                for &(pm, xv) in &p_masks {
                    let h = (pm & s).count_ones();
                    if h > 0 {
                        lhs += (((h + 1) >> 1) as f64) * xv;
                    }
                }
                lhs
            };
            // Seed from top 8 triples in cands3 (mapped back to pool bits)
            for &(_, t3) in cands3.iter().take(8) {
                let mut s_mask = 0u32;
                let mut cnt = 0usize;
                for (bi, &pt) in pool.iter().enumerate() {
                    if pt as u16 == t3[0] || pt as u16 == t3[1] || pt as u16 == t3[2] {
                        s_mask |= 1u32 << bi;
                        cnt += 1;
                    }
                }
                if cnt != 3 {
                    continue;
                }
                for _step in 0..2 {
                    let mut best_bi = usize::MAX;
                    let mut best_lhs = f64::INFINITY;
                    for bi in 0..kc {
                        if (s_mask & (1u32 << bi)) != 0 {
                            continue;
                        }
                        let l = eval5(s_mask | (1u32 << bi));
                        if l < best_lhs {
                            best_lhs = l;
                            best_bi = bi;
                        }
                    }
                    if best_bi == usize::MAX {
                        break;
                    }
                    s_mask |= 1u32 << best_bi;
                }
                let lhs = eval5(s_mask);
                if lhs < cutoff5 {
                    let mut times = [0u16; 5];
                    let mut idx = 0usize;
                    let mut m = s_mask;
                    while m != 0 {
                        let bi = m.trailing_zeros() as usize;
                        m &= m - 1;
                        times[idx] = pool[bi] as u16;
                        idx += 1;
                    }
                    times.sort_unstable();
                    if !is_existing(&times) {
                        cands5.push((3.0 - lhs, times));
                    }
                }
            }
        }
        // Greedy 2 -> 5 extension over ALL `na` active times seeded from top pairs by `pair_x`
        // (catches 5-cycles and larger odd sets even when no 3-cut is violated!)
        if na >= 5 {
            let eval5_act = |s: [u64; 2]| -> f64 {
                let mut lhs = 0.0f64;
                for &(pm, xv) in &act_masks {
                    let h = (pm[0] & s[0]).count_ones() + (pm[1] & s[1]).count_ones();
                    if h > 0 {
                        lhs += (((h + 1) >> 1) as f64) * xv;
                    }
                }
                lhs
            };
            let mut top_pairs: Vec<(f64, usize, usize)> = Vec::new();
            for a in 0..na {
                for b in (a + 1)..na {
                    let px = pair_x[a * na + b];
                    if px > 0.1 {
                        top_pairs.push((px, a, b));
                    }
                }
            }
            top_pairs.sort_by(|x, y| y.0.total_cmp(&x.0));
            for &(_, a, b) in top_pairs.iter().take(10) {
                let mut s = [0u64; 2];
                s[a >> 6] |= 1u64 << (a & 63);
                s[b >> 6] |= 1u64 << (b & 63);
                let mut sz = 2usize;
                for _step in 0..3 {
                    let mut best_j = usize::MAX;
                    let mut best_lhs = f64::INFINITY;
                    for j in 0..na {
                        if ((s[j >> 6] >> (j & 63)) & 1) != 0 {
                            continue;
                        }
                        let mut s2 = s;
                        s2[j >> 6] |= 1u64 << (j & 63);
                        let l = eval5_act(s2);
                        if l < best_lhs {
                            best_lhs = l;
                            best_j = j;
                        }
                    }
                    if best_j == usize::MAX {
                        break;
                    }
                    s[best_j >> 6] |= 1u64 << (best_j & 63);
                    sz += 1;
                }
                if sz == 5 {
                    let lhs = eval5_act(s);
                    if lhs < cutoff5 {
                        let mut times = [0u16; 5];
                        let mut idx = 0usize;
                        for w in 0..2 {
                            let mut m = s[w];
                            while m != 0 {
                                let bi = m.trailing_zeros() as usize;
                                m &= m - 1;
                                times[idx] = active_times[(w << 6) + bi] as u16;
                                idx += 1;
                            }
                        }
                        times.sort_unstable();
                        if !is_existing(&times) {
                            cands5.push((3.0 - lhs, times));
                        }
                    }
                }
            }
        }
        cands5.sort_by(|a, b| b.0.total_cmp(&a.0));
        cands5.dedup_by(|a, b| a.1 == b.1);
    }

    // Diversified selection so cuts don't all pile on one pair
    let mut selected: Vec<CgCut> = Vec::with_capacity(max_3 + max_5);
    let mut use_cnt = vec![0u8; cols.first().map(|_| 512).unwrap_or(512)];

    let mut picked3 = 0usize;
    for &(_viol, t3) in &cands3 {
        if picked3 >= max_3 {
            break;
        }
        if t3.iter().any(|&t| use_cnt[t as usize] >= 6) {
            continue;
        }
        for &t in &t3 {
            use_cnt[t as usize] += 1;
        }
        selected.push(CgCut::from_slice(&t3, 0.0));
        picked3 += 1;
    }

    use_cnt.fill(0);
    let mut picked5 = 0usize;
    for &(_viol, t5) in &cands5 {
        if picked5 >= max_5 {
            break;
        }
        if t5.iter().any(|&t| use_cnt[t as usize] >= 5) {
            continue;
        }
        for &t in &t5 {
            use_cnt[t as usize] += 1;
        }
        selected.push(CgCut::from_slice(&t5, 0.0));
        picked5 += 1;
    }

    selected
}

/// Strengthen a fractional packing dual `y0` (over `0..nu`) on `cols` using 0-1/2 Chvatal-Gomory
/// odd-set packing cuts (`|S| = 3` and `|S| = 5`).
///
/// Always returns a 100% sound bound verified and rescaled in `f64` against ALL `cols`.
/// Cut-strengthened LP-RCF holds identically for every returned load `L'(ci) = loads[ci]`:
/// if `result.bound + (1.0 - result.loads[ci]) > target + 1e-7`, class `ci` cannot be used.
pub fn cg_strengthen(
    cols: &[Vec<u64>],
    nu: usize,
    y0: &[f64],
    target: f64,
    scratch: &mut CgScratch,
) -> CgResult {
    if nu == 0 {
        return CgResult {
            bound: 0.0,
            base_bound: 0.0,
            pruned: false,
            loads: vec![0.0; cols.len()],
            ..Default::default()
        };
    }

    // Check if any uncovered time has 0 coverers in `cols`
    let nw = (nu + 63) / 64;
    let mut covered_union = vec![0u64; nw];
    for col in cols {
        for w in 0..nw {
            covered_union[w] |= col[w];
        }
    }
    for t in 0..nu {
        if ((covered_union[t >> 6] >> (t & 63)) & 1) == 0 {
            return CgResult {
                bound: f64::INFINITY,
                base_bound: f64::INFINITY,
                pruned: true,
                y: vec![0.0; nu],
                loads: vec![0.0; cols.len()],
                ..Default::default()
            };
        }
    }

    // Initialize and verify base dual `y_cur`
    scratch.y_cur.clear();
    if y0.len() == nu {
        scratch.y_cur.extend(y0.iter().map(|&v| v.max(0.0)));
    } else {
        scratch.y_cur.resize(nu, 0.0);
    }

    let (mut base_bound, base_mx) =
        verify_and_rescale_all(cols, &scratch.y_cur, &[], &mut scratch.base_loads);
    if base_mx > 0.0 {
        let sc = (1.0 - 1e-12) / base_mx;
        for v in &mut scratch.y_cur {
            *v *= sc;
        }
        for l in &mut scratch.base_loads {
            *l *= sc;
        }
    } else {
        base_bound = 0.0;
    }

    let base_rcf_fixed = scratch
        .base_loads
        .iter()
        .filter(|&&l| base_bound + (1.0 - l) > target + 1e-7)
        .count();

    scratch.y_best.clear();
    scratch.y_best.extend_from_slice(&scratch.y_cur);
    scratch.loads_best.clear();
    scratch.loads_best.extend_from_slice(&scratch.base_loads);
    let mut best_bound = base_bound;
    let mut best_cuts: Vec<CgCut> = Vec::new();

    if best_bound > target + 1e-9 {
        return CgResult {
            bound: best_bound,
            base_bound,
            pruned: true,
            iters: 0,
            cuts_tried: 0,
            cuts_active: 0,
            base_rcf_fixed,
            rcf_fixed: base_rcf_fixed,
            y: scratch.y_best.clone(),
            loads: scratch.loads_best.clone(),
            cuts: Vec::new(),
        };
    }

    // Degree of each time in `cols` for tie-breaking
    let mut deg_t = vec![0u32; nu];
    for col in cols {
        for (w, &word) in col.iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                deg_t[(w << 6) + b] += 1;
            }
        }
    }

    // Select active times T_+: all t with y_cur[t] > 1e-5 (up to MAX_ACTIVE_TIMES),
    // padded with lowest-degree y == 0 times up to min(nu, 32) so small instances keep full flexibility
    // without carrying dozens of zero-weight columns on large instances.
    let active_times: Vec<usize> = if nu <= 32 {
        (0..nu).collect()
    } else {
        let mut ord: Vec<usize> = (0..nu).collect();
        ord.sort_by(|&a, &b| {
            scratch.y_cur[b]
                .total_cmp(&scratch.y_cur[a])
                .then_with(|| deg_t[a].cmp(&deg_t[b]))
                .then_with(|| a.cmp(&b))
        });
        let pos_cnt = ord
            .iter()
            .take_while(|&&t| scratch.y_cur[t] > 1e-5)
            .count();
        let keep = pos_cnt.max(32).min(nu).min(MAX_ACTIVE_TIMES);
        ord.truncate(keep);
        ord.sort_unstable();
        ord
    };

    // Fixed y on U \ T_+, and residual row budget `y_rest[ci]`
    let mut y_fixed_base = scratch.y_cur.clone();
    for &t in &active_times {
        y_fixed_base[t] = 0.0;
    }
    scratch.y_rest.clear();
    scratch.y_rest.resize(cols.len(), 0.0);
    for (ci, col) in cols.iter().enumerate() {
        let mut active_sum = 0.0f64;
        for &t in &active_times {
            if col_has_bit(col, t) {
                active_sum += scratch.y_cur[t];
            }
        }
        scratch.y_rest[ci] = (scratch.base_loads[ci] - active_sum).clamp(0.0, 1.0);
    }

    // Select initial active rows R_act: top by base_load, plus ensure every t in active_times is covered
    let mut row_ord: Vec<usize> = (0..cols.len()).collect();
    row_ord.sort_by(|&a, &b| {
        scratch.base_loads[b]
            .total_cmp(&scratch.base_loads[a])
            .then_with(|| a.cmp(&b))
    });
    let mut rows: Vec<usize> = row_ord.iter().copied().take(MAX_INIT_ROWS).collect();
    let mut covered_act = vec![false; active_times.len()];
    for &ci in &rows {
        let col = &cols[ci];
        for (j, &t) in active_times.iter().enumerate() {
            if col_has_bit(col, t) {
                covered_act[j] = true;
            }
        }
    }
    for (j, &t) in active_times.iter().enumerate() {
        if !covered_act[j] {
            for &ci in &row_ord {
                if col_has_bit(&cols[ci], t) {
                    if !rows.contains(&ci) {
                        rows.push(ci);
                    }
                    break;
                }
            }
        }
    }

    // Solve base active LP to obtain primal x* (for exact reduced-cost separation)
    let mut active_cuts: Vec<CgCut> = Vec::new();
    let (mut cur_primal, mut cur_y_act, mut total_iters) = solve_with_lazy_rows(
        cols,
        nu,
        &active_times,
        &y_fixed_base,
        &mut active_cuts,
        &mut rows,
        2,
        target,
        &mut best_bound,
        &mut best_cuts,
        scratch,
    );
    let mut cuts_tried = 0usize;

    // Two waves of incremental cut separation & warm-started simplex!
    for wave in 0..2 {
        if best_bound > target + 1e-9 {
            break;
        }
        let (m3, m5) = if wave == 0 { (16, 8) } else { (8, 4) };
        let new_cuts = separate_cg_cuts(
            cols,
            &active_times,
            &cur_y_act,
            &cur_primal,
            &active_cuts,
            m3,
            m5,
        );
        if new_cuts.is_empty() {
            break;
        }
        cuts_tried += new_cuts.len();
        let added = append_cuts_to_tableau(
            cols,
            &rows,
            active_times.len(),
            &mut active_cuts,
            &new_cuts,
            scratch,
        );
        if added == 0 {
            break;
        }
        let m_act = rows.len();
        let n_act = active_times.len() + active_cuts.len();
        let (it_w, _opt) = continue_packing_simplex(m_act, n_act, 600, scratch);
        total_iters += it_w;

        let (p_w, y_w, raw_mx) = extract_and_verify(
            cols,
            &active_times,
            &y_fixed_base,
            &mut active_cuts,
            &rows,
            target,
            &mut best_bound,
            &mut best_cuts,
            scratch,
        );
        cur_primal = p_w;
        cur_y_act = y_w;

        // If an out-of-set row became violated, add violated rows and re-solve once
        if best_bound <= target + 1e-9 && raw_mx > 1.0 + 1e-4 && rows.len() < MAX_TOTAL_ROWS {
            let mut viols: Vec<(f64, usize)> = Vec::new();
            for (ci, &ld) in scratch.raw_loads.iter().enumerate() {
                if !scratch.in_row_set[ci] && ld > 1.0 + 1e-4 {
                    viols.push((ld, ci));
                }
            }
            if !viols.is_empty() {
                viols.sort_by(|a, b| b.0.total_cmp(&a.0));
                let room = MAX_TOTAL_ROWS.saturating_sub(rows.len()).min(16);
                for &(_, ci) in viols.iter().take(room) {
                    scratch.in_row_set[ci] = true;
                    rows.push(ci);
                }
                let (p_fix, y_fix, it_fix) = solve_with_lazy_rows(
                    cols,
                    nu,
                    &active_times,
                    &y_fixed_base,
                    &mut active_cuts,
                    &mut rows,
                    4,
                    target,
                    &mut best_bound,
                    &mut best_cuts,
                    scratch,
                );
                total_iters += it_fix;
                cur_primal = p_fix;
                cur_y_act = y_fix;
            }
        }
    }

    let rcf_fixed = scratch
        .loads_best
        .iter()
        .filter(|&&l| best_bound + (1.0 - l) > target + 1e-7)
        .count();

    CgResult {
        bound: best_bound,
        base_bound,
        pruned: best_bound > target + 1e-9,
        iters: total_iters,
        cuts_tried,
        cuts_active: best_cuts.len(),
        base_rcf_fixed,
        rcf_fixed,
        y: scratch.y_best.clone(),
        loads: scratch.loads_best.clone(),
        cuts: best_cuts,
    }
}

// ============================================================================
// Part B: Branching & Sibling-Ordering Helpers
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum BranchMode {
    /// Dual-weighted MRV `(deg(t), -y_t)` + coverers ordered by descending LP load `L(v)` (ties by `c_v`).
    DualMrv = 1,
    /// Cap2 / Look-ahead Strong Branching over top `K = 6` lowest-degree times (LP-independent).
    Cap2Strong = 2,
    /// LP-Dual Strong Branching combining `y_t`, `L(v)` RCF, and look-ahead + `cur_forb` propagation.
    LpDualStrong = 3,
}

#[derive(Clone, Debug)]
pub struct BranchDecision {
    pub time: usize,
    pub deg: u32,
    /// Exact permutation of all allowed (`!forb.test(v)`) coverers in `ct.coverers[time]`.
    pub coverers: Vec<u16>,
    /// Simulated surviving branches after look-ahead/RCF + `cur_forb` sibling propagation.
    pub est_surviving: u32,
}

const STRONG_BRANCH_K: usize = 6;

/// Choose the next branching uncovered time `t` and sibling order over allowed coverers.
///
/// - Returns `None` iff all times `0..ct.half` are already covered.
/// - If any uncovered time has `deg == 0`, returns `Some(BranchDecision { time, deg: 0, coverers: [], est_surviving: 0 })`.
/// - Otherwise `coverers` is ALWAYS a permutation of ALL allowed (`!forb.test(v)`) elements of `ct.coverers[time]`.
///
/// Optional LP inputs:
/// - `y_full`: slice of length `>= ct.half` indexed by `t in 0..ct.half`
/// - `loads_full`: slice of length `>= ct.half + 1` indexed by `v in 1..=ct.half`
/// - `lp_bound_val`: current verified LP bound (`0.0` if unavailable)
pub fn pick_branch_time_and_order(
    ct: &CoverTables,
    covered: &BitSet,
    forb: &BitSet,
    rem: usize,
    mode: BranchMode,
    y_full: Option<&[f64]>,
    loads_full: Option<&[f64]>,
    lp_bound_val: f64,
) -> Option<BranchDecision> {
    let uncov = ct.full.and_not(covered, ct.nw);
    let mut need = 0u32;
    for w in 0..ct.nw {
        need += uncov.w[w].count_ones();
    }
    if need == 0 {
        return None;
    }

    let y_at = |t: usize| -> f64 {
        match y_full {
            Some(ys) if t < ys.len() => ys[t],
            _ => 0.0,
        }
    };

    // Collect top K lowest-degree uncovered times ordered by (deg, -y_t, t).
    // Immediate exit on deg == 0 or deg == 1.
    let mut top_cands: [(u32, f64, usize); STRONG_BRANCH_K] =
        [(u32::MAX, 0.0, usize::MAX); STRONG_BRANCH_K];
    let mut n_cands = 0usize;

    for w in 0..ct.nw {
        let mut bits = uncov.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let t = (w << 6) + b;
            let deg = ct.coverer_bits[t].count_and_not(forb, ct.cov_nw);
            if deg == 0 {
                return Some(BranchDecision {
                    time: t,
                    deg: 0,
                    coverers: Vec::new(),
                    est_surviving: 0,
                });
            }
            if deg == 1 {
                let mut single = Vec::with_capacity(1);
                for &v16 in &ct.coverers[t] {
                    if !forb.test(v16 as usize) {
                        single.push(v16);
                        break;
                    }
                }
                return Some(BranchDecision {
                    time: t,
                    deg: 1,
                    coverers: single,
                    est_surviving: 1,
                });
            }
            let yt = y_at(t);
            let cand = (deg, yt, t);
            let cmp_cand = |a: &(u32, f64, usize), b: &(u32, f64, usize)| -> Ordering {
                a.0.cmp(&b.0)
                    .then_with(|| b.1.total_cmp(&a.1))
                    .then_with(|| a.2.cmp(&b.2))
            };
            if n_cands < STRONG_BRANCH_K {
                top_cands[n_cands] = cand;
                n_cands += 1;
                let mut j = n_cands - 1;
                while j > 0 && cmp_cand(&top_cands[j], &top_cands[j - 1]) == Ordering::Less {
                    top_cands.swap(j, j - 1);
                    j -= 1;
                }
            } else if cmp_cand(&cand, &top_cands[STRONG_BRANCH_K - 1]) == Ordering::Less {
                top_cands[STRONG_BRANCH_K - 1] = cand;
                let mut j = STRONG_BRANCH_K - 1;
                while j > 0 && cmp_cand(&top_cands[j], &top_cands[j - 1]) == Ordering::Less {
                    top_cands.swap(j, j - 1);
                    j -= 1;
                }
            }
        }
    }

    if n_cands == 0 {
        return None;
    }

    let load_at = |v: usize| -> f64 {
        match loads_full {
            Some(ls) if v < ls.len() => ls[v],
            _ => 0.0,
        }
    };

    // Mode 1: Dual-weighted MRV + descending L(v) (tie-break: c_v, v)
    if mode == BranchMode::DualMrv {
        let (best_deg, _yt, best_t) = top_cands[0];
        let mut cov_scored: Vec<(f64, u16, u16)> = Vec::with_capacity(best_deg as usize);
        for &v16 in &ct.coverers[best_t] {
            let v = v16 as usize;
            if forb.test(v) {
                continue;
            }
            let mut cv_v = 0u32;
            for i in 0..ct.nw {
                cv_v += (ct.masks[v].w[i] & uncov.w[i]).count_ones();
            }
            cov_scored.push((load_at(v), cv_v as u16, v16));
        }
        cov_scored.sort_by(|a, b| {
            b.0.total_cmp(&a.0)
                .then_with(|| b.1.cmp(&a.1))
                .then_with(|| a.2.cmp(&b.2))
        });
        let coverers = cov_scored.into_iter().map(|x| x.2).collect();
        return Some(BranchDecision {
            time: best_t,
            deg: best_deg,
            coverers,
            est_surviving: best_deg,
        });
    }

    // Modes 2 & 3: compute cv[v] for all allowed v in 1..=ct.half and sort descending
    let mut cv = [0u16; 513];
    let mut sorted_cv: Vec<(u16, u16)> = Vec::with_capacity(ct.half);
    for v in 1..=ct.half {
        if forb.test(v) {
            continue;
        }
        let m = &ct.masks[v];
        let mut c = 0u32;
        for i in 0..ct.nw {
            c += (m.w[i] & uncov.w[i]).count_ones();
        }
        if c > 0 {
            cv[v] = c as u16;
            sorted_cv.push((c as u16, v as u16));
        }
    }
    sorted_cv.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

    let rem_child = rem.saturating_sub(1);
    let check_rcf = mode == BranchMode::LpDualStrong && lp_bound_val > 0.0 && loads_full.is_some();

    let mut best_t = top_cands[0].2;
    let mut best_deg = top_cands[0].0;
    let mut best_coverers: Vec<u16> = Vec::new();
    let mut best_surviving = u32::MAX;
    let mut best_rem_uncov = u64::MAX;
    let mut best_yt = f64::NEG_INFINITY;
    let mut best_slack = f64::INFINITY;

    for ci in 0..n_cands {
        let (deg, yt, t) = top_cands[ci];
        let mut cands_v: Vec<u16> = ct.coverers[t]
            .iter()
            .copied()
            .filter(|&v16| !forb.test(v16 as usize))
            .collect();
        if mode == BranchMode::Cap2Strong {
            cands_v.sort_by(|&a, &b| {
                cv[b as usize]
                    .cmp(&cv[a as usize])
                    .then_with(|| a.cmp(&b))
            });
        } else {
            cands_v.sort_by(|&a, &b| {
                load_at(b as usize)
                    .total_cmp(&load_at(a as usize))
                    .then_with(|| cv[b as usize].cmp(&cv[a as usize]))
                    .then_with(|| a.cmp(&b))
            });
        }

        // Simulate look-ahead + cur_forb sibling propagation
        let mut sim_forb = *forb;
        let mut surviving = 0u32;
        let mut sum_rem_uncov = 0u64;
        let mut sum_slack = 0.0f64;

        for &v16 in &cands_v {
            let v = v16 as usize;
            if check_rcf && lp_bound_val + (1.0 - load_at(v)) > rem as f64 + 1e-7 {
                sim_forb.set(v);
                continue;
            }
            let need2 = need.saturating_sub(cv[v] as u32);
            let mut pruned = false;
            if need2 > 0 {
                if rem_child == 0 {
                    pruned = true;
                } else {
                    // Fast parent-cv upper bound excluding sim_forb and v
                    let mut ub_parent = 0u32;
                    let mut taken = 0usize;
                    for &(cu, u16) in &sorted_cv {
                        let u = u16 as usize;
                        if u == v || sim_forb.test(u) {
                            continue;
                        }
                        ub_parent += cu as u32;
                        taken += 1;
                        if taken == rem_child {
                            break;
                        }
                    }
                    if taken < rem_child && ub_parent < need2 {
                        pruned = true;
                    } else if need2 > ub_parent {
                        pruned = true;
                    } else {
                        // Exact child look-ahead on U \ masks[v] with early-exit sorted scan
                        let uncov_child = uncov.and_not(&ct.masks[v], ct.nw);
                        let cap_len = rem_child.min(MAX_N);
                        let mut top_c = [0u32; MAX_N];
                        for &(cu, u16) in &sorted_cv {
                            if (cu as u32) <= top_c[cap_len - 1] {
                                break;
                            }
                            let u = u16 as usize;
                            if u == v || sim_forb.test(u) {
                                continue;
                            }
                            let mut cc = 0u32;
                            let mu = &ct.masks[u];
                            for w in 0..ct.nw {
                                cc += (mu.w[w] & uncov_child.w[w]).count_ones();
                            }
                            if cc > top_c[cap_len - 1] {
                                let mut j = cap_len - 1;
                                while j > 0 && top_c[j - 1] < cc {
                                    top_c[j] = top_c[j - 1];
                                    j -= 1;
                                }
                                top_c[j] = cc;
                            }
                        }
                        let ub_child: u32 = top_c[..cap_len].iter().sum();
                        if need2 > ub_child {
                            pruned = true;
                        }
                    }
                }
            }

            if !pruned {
                surviving += 1;
                sum_rem_uncov += need2 as u64;
                if loads_full.is_some() {
                    sum_slack += (1.0 - load_at(v)).max(0.0);
                }
            }
            sim_forb.set(v);
        }

        let better = if ci == 0 {
            true
        } else if surviving != best_surviving {
            surviving < best_surviving
        } else if mode == BranchMode::Cap2Strong {
            if sum_rem_uncov != best_rem_uncov {
                sum_rem_uncov < best_rem_uncov
            } else if (yt - best_yt).abs() > 1e-12 {
                yt > best_yt
            } else {
                t < best_t
            }
        } else {
            // LpDualStrong tie-breaking: smaller deg, then lower sum_rem_uncov, then lower slack, then higher y_t
            if deg != best_deg {
                deg < best_deg
            } else if sum_rem_uncov != best_rem_uncov {
                sum_rem_uncov < best_rem_uncov
            } else if (sum_slack - best_slack).abs() > 1e-6 {
                sum_slack < best_slack
            } else if (yt - best_yt).abs() > 1e-6 {
                yt > best_yt
            } else {
                t < best_t
            }
        };

        if better {
            best_t = t;
            best_deg = deg;
            best_coverers = cands_v;
            best_surviving = surviving;
            best_rem_uncov = sum_rem_uncov;
            best_yt = yt;
            best_slack = sum_slack;
            if surviving == 0 {
                break;
            }
        }
    }

    Some(BranchDecision {
        time: best_t,
        deg: best_deg,
        coverers: best_coverers,
        est_surviving: best_surviving,
    })
}

// ============================================================================
// Unit Tests & Real-Node Evaluation Benchmarks
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lp::{lp_bound, LpScratch};
    use std::time::Instant;

    fn make_cols(nu: usize, sets: &[&[usize]]) -> Vec<Vec<u64>> {
        let nw = (nu + 63) / 64;
        sets.iter()
            .map(|s| {
                let mut v = vec![0u64; nw];
                for &t in *s {
                    v[t >> 6] |= 1u64 << (t & 63);
                }
                v
            })
            .collect()
    }

    fn exact_min_set_cover(cols: &[Vec<u64>], nu: usize) -> usize {
        assert!(nu <= 20);
        let target = (1u32 << nu) - 1;
        let m = cols.len();
        let masks: Vec<u32> = cols.iter().map(|c| (c[0] as u32) & target).collect();
        let mut best = m + 1;
        fn dfs(idx: usize, cur: u32, cnt: usize, target: u32, masks: &[u32], best: &mut usize) {
            if cnt >= *best {
                return;
            }
            if cur == target {
                *best = cnt;
                return;
            }
            if idx == masks.len() {
                return;
            }
            if (cur | masks[idx]) != cur {
                dfs(idx + 1, cur | masks[idx], cnt + 1, target, masks, best);
            }
            dfs(idx + 1, cur, cnt, target, masks, best);
        }
        dfs(0, 0, 0, target, &masks, &mut best);
        best
    }

    fn simple_rng(seed: &mut u64) -> u64 {
        let mut x = *seed;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        *seed = x;
        x
    }

    #[test]
    fn test_cg_cut_soundness() {
        let mut lp_scr = LpScratch::new();
        let mut cg_scr = CgScratch::new();

        // 1. Triangle 3-cycle: m=3, n=3, rows={0,1},{1,2},{0,2}
        let tri = make_cols(3, &[&[0, 1], &[1, 2], &[0, 2]]);
        let base_tri = lp_bound(&tri, 3, 10.0, false, 1000, &mut lp_scr);
        assert!(
            (base_tri.bound - 1.5).abs() < 1e-4,
            "triangle base LP expected 1.5, got {}",
            base_tri.bound
        );
        let cg_tri = cg_strengthen(&tri, 3, &lp_scr.y, 10.0, &mut cg_scr);
        assert!(
            (cg_tri.bound - 2.0).abs() < 1e-4,
            "triangle cg_strengthen expected 2.0, got {}",
            cg_tri.bound
        );
        assert_eq!(exact_min_set_cover(&tri, 3), 2);

        // 2. 5-cycle: m=5, n=5, rows={0,1},{1,2},{2,3},{3,4},{4,0}
        let c5 = make_cols(5, &[&[0, 1], &[1, 2], &[2, 3], &[3, 4], &[4, 0]]);
        let base_c5 = lp_bound(&c5, 5, 10.0, false, 1000, &mut lp_scr);
        assert!(
            (base_c5.bound - 2.5).abs() < 1e-4,
            "5-cycle base LP expected 2.5, got {}",
            base_c5.bound
        );
        let cg_c5 = cg_strengthen(&c5, 5, &lp_scr.y, 10.0, &mut cg_scr);
        assert!(
            (cg_c5.bound - 3.0).abs() < 1e-4,
            "5-cycle cg_strengthen expected 3.0, got {}",
            cg_c5.bound
        );
        assert_eq!(exact_min_set_cover(&c5, 5), 3);

        // 3. Random small binary matrices vs exact brute-force integer minimum set cover
        let mut seed = 0x9e3779b97f4a7c15u64;
        let mut improved = 0usize;
        let mut tested = 0usize;
        for case in 0..80 {
            let nu = 6 + (simple_rng(&mut seed) % 9) as usize; // 6..=14
            let m = 7 + (simple_rng(&mut seed) % 10) as usize; // 7..=16
            let nw = 1;
            let mut cols = Vec::with_capacity(m);
            for _ in 0..m {
                let mut mask = 0u64;
                let deg = 2 + (simple_rng(&mut seed) % 3) as usize;
                for _ in 0..deg {
                    let t = (simple_rng(&mut seed) as usize) % nu;
                    mask |= 1u64 << t;
                }
                if mask != 0 {
                    cols.push(vec![mask; nw]);
                }
            }
            let opt = exact_min_set_cover(&cols, nu);
            if opt > cols.len() {
                continue; // infeasible random instance
            }
            tested += 1;
            let base = lp_bound(&cols, nu, opt as f64 + 1.0, false, 2000, &mut lp_scr);
            assert!(
                base.bound <= opt as f64 + 1e-6,
                "case {case}: base LP {} > opt {}",
                base.bound,
                opt
            );
            let cg = cg_strengthen(&cols, nu, &lp_scr.y, (opt as f64) - 0.5, &mut cg_scr);
            assert!(
                cg.bound <= opt as f64 + 1e-6,
                "SOUNDNESS VIOLATION case {case}: cg.bound={} > opt={}",
                cg.bound,
                opt
            );
            assert!(
                cg.bound + 1e-9 >= base.bound,
                "case {case}: cg.bound={} < base={}",
                cg.bound,
                base.bound
            );
            // Verify every single load L'(ci) <= 1.0
            for (ci, &ld) in cg.loads.iter().enumerate() {
                assert!(
                    ld <= 1.0 + 1e-11,
                    "case {case} col {ci}: load {ld} > 1.0"
                );
            }
            // Verify RCF soundness: for any col ci that IS in an optimal cover,
            // bound + (1 - load[ci]) MUST be <= opt + 1e-6!
            for (ci, col) in cols.iter().enumerate() {
                // Solve opt on remaining cols after fixing ci
                let rem_u = (((1u64 << nu) - 1) & !col[0]).count_ones();
                if rem_u == 0 {
                    // ci alone covers everything -> opt == 1
                    assert!(
                        cg.bound + (1.0 - cg.loads[ci]) <= 1.0 + 1e-6,
                        "RCF violation on singleton coverer"
                    );
                } else {
                    // Check exact remaining min set cover when ci is chosen
                    let mut rem_cols = Vec::new();
                    let mut u_map = [usize::MAX; 20];
                    let mut rnu = 0usize;
                    for t in 0..nu {
                        if ((col[0] >> t) & 1) == 0 {
                            u_map[t] = rnu;
                            rnu += 1;
                        }
                    }
                    for (cj, c2) in cols.iter().enumerate() {
                        if cj == ci {
                            continue;
                        }
                        let mut nm = 0u64;
                        for t in 0..nu {
                            if u_map[t] != usize::MAX && ((c2[0] >> t) & 1) != 0 {
                                nm |= 1u64 << u_map[t];
                            }
                        }
                        if nm != 0 {
                            rem_cols.push(vec![nm]);
                        }
                    }
                    let rem_opt = exact_min_set_cover(&rem_cols, rnu);
                    if rem_opt <= rem_cols.len() {
                        let min_with_ci = 1 + rem_opt;
                        assert!(
                            cg.bound + (1.0 - cg.loads[ci]) <= min_with_ci as f64 + 1e-6,
                            "RCF SOUNDNESS VIOLATION case {case} ci={ci}: {} + (1 - {}) = {} > min_with_ci={}",
                            cg.bound,
                            cg.loads[ci],
                            cg.bound + (1.0 - cg.loads[ci]),
                            min_with_ci
                        );
                    }
                }
            }
            if cg.bound > base.bound + 1e-4 {
                improved += 1;
            }
        }
        println!(
            "test_cg_cut_soundness: tested={tested} random feasible instances, improved={improved}, tri={:.6}, c5={:.6}",
            cg_tri.bound, cg_c5.bound
        );
    }

    /// Helper: simple Cap1+Cap2 check matching `solver.rs` lines 797-853 (returns true if pruned).
    fn cap12_pruned(ct: &CoverTables, covered: &BitSet, forb: &BitSet, rem: usize) -> bool {
        let uncov = ct.full.and_not(covered, ct.nw);
        let mut need = 0u32;
        for i in 0..ct.nw {
            need += uncov.w[i].count_ones();
        }
        if need == 0 {
            return false;
        }
        let mut cv = [0u16; 513];
        let mut top = [0u32; MAX_N];
        for v in 1..=ct.half {
            if forb.test(v) {
                continue;
            }
            let m = &ct.masks[v];
            let mut c = 0u32;
            for i in 0..ct.nw {
                c += (m.w[i] & uncov.w[i]).count_ones();
            }
            cv[v] = c as u16;
            if c > top[rem - 1] {
                let mut j = rem - 1;
                while j > 0 && top[j - 1] < c {
                    top[j] = top[j - 1];
                    j -= 1;
                }
                top[j] = c;
            }
        }
        if top[..rem].iter().sum::<u32>() < need {
            return true;
        }
        if rem >= 3 {
            let mut lb = 0.0f64;
            for w in 0..ct.nw {
                let mut bits = uncov.w[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let t = (w << 6) + b;
                    let mut mx = 0u16;
                    for &v16 in &ct.coverers[t] {
                        let c = cv[v16 as usize];
                        if c > mx {
                            mx = c;
                        }
                    }
                    if mx == 0 {
                        return true;
                    }
                    lb += 1.0 / (mx as f64);
                }
            }
            if lb > rem as f64 + 1e-9 {
                return true;
            }
        }
        false
    }

    /// Sample realistic unpruned residual nodes by running actual DFS (collecting unpruned nodes at
    /// `target_rem`) plus randomized sibling-propagated walks, prioritizing near-threshold nodes
    /// (`base_bound in [rem - 0.5, rem]`) as well as general unpruned nodes.
    fn sample_real_nodes(
        n: usize,
        p: u32,
        target_rem: usize,
        want: usize,
        seed_init: u64,
    ) -> Vec<(BitSet, BitSet, usize)> {
        let ct = CoverTables::new(n, p);
        let mut lp_scr = LpScratch::new();
        let mut seed = seed_init;
        let mut near: Vec<(f64, BitSet, BitSet, usize)> = Vec::with_capacity(want);
        let mut general: Vec<(BitSet, BitSet, usize)> = Vec::with_capacity(want);

        // 1. Bounded DFS from root `(1)` down to `target_rem` (exploring siblings in order with `cur_forb`)
        #[allow(clippy::too_many_arguments)]
        fn dfs_collect(
            ct: &CoverTables,
            rem: usize,
            target_rem: usize,
            covered: BitSet,
            forb: BitSet,
            lp_scr: &mut LpScratch,
            near: &mut Vec<(f64, BitSet, BitSet, usize)>,
            general: &mut Vec<(BitSet, BitSet, usize)>,
            want: usize,
            visits: &mut usize,
            max_visits: usize,
        ) {
            let tight_cnt = near.iter().filter(|x| x.0 >= (target_rem as f64) - 0.20).count();
            if *visits >= max_visits || (tight_cnt >= want / 2 && general.len() >= want / 2) {
                return;
            }
            *visits += 1;
            if rem >= 2 && cap12_pruned(ct, &covered, &forb, rem) {
                return;
            }
            if rem == target_rem {
                let (cols, _vids, _ut, nu) = build_cols_from_bitset(ct, &covered, &forb);
                if nu == 0 {
                    return;
                }
                let base = lp_bound(&cols, nu, rem as f64, true, 3000, lp_scr);
                if base.pruned {
                    return;
                }
                if base.bound >= (rem as f64) - 0.5 {
                    near.push((base.bound, covered, forb, rem));
                } else if general.len() < want {
                    general.push((covered, forb, rem));
                }
                return;
            }
            let Some(dec) = pick_branch_time_and_order(
                ct,
                &covered,
                &forb,
                rem,
                BranchMode::Cap2Strong,
                None,
                None,
                0.0,
            ) else {
                return;
            };
            if dec.deg == 0 {
                return;
            }
            let mut cur_forb = forb;
            for &v16 in &dec.coverers {
                if *visits >= max_visits {
                    return;
                }
                let v = v16 as usize;
                let next_cov = covered.or(&ct.masks[v], ct.nw);
                dfs_collect(
                    ct,
                    rem - 1,
                    target_rem,
                    next_cov,
                    cur_forb,
                    lp_scr,
                    near,
                    general,
                    want,
                    visits,
                    max_visits,
                );
                cur_forb.set(v);
            }
        }

        let mut visits = 0usize;
        let max_visits = (want * 80).min(4000);
        dfs_collect(
            &ct,
            n - 1,
            target_rem,
            ct.masks[1],
            BitSet::ZERO,
            &mut lp_scr,
            &mut near,
            &mut general,
            want,
            &mut visits,
            max_visits,
        );

        // 2. Also do randomized sibling-propagated dives (biasing toward mid/late siblings so
        // `cur_forb` builds up realistically and hits near-threshold nodes at higher `k`)
        let mut attempts = 0usize;
        while (near.len() + general.len()) < want && attempts < 200 {
            attempts += 1;
            let mut rem = n - 1;
            let mut covered = ct.masks[1];
            let mut forb = BitSet::ZERO;
            let mut ok = true;
            while rem > target_rem {
                let Some(d) = pick_branch_time_and_order(
                    &ct,
                    &covered,
                    &forb,
                    rem,
                    BranchMode::Cap2Strong,
                    None,
                    None,
                    0.0,
                ) else {
                    ok = false;
                    break;
                };
                if d.deg == 0 || d.coverers.is_empty() {
                    ok = false;
                    break;
                }
                let len = d.coverers.len();
                let pick_idx = if (simple_rng(&mut seed) & 1) == 0 {
                    (simple_rng(&mut seed) as usize) % len
                } else {
                    (simple_rng(&mut seed) as usize) % len.min(4)
                };
                for &skipped in &d.coverers[..pick_idx] {
                    forb.set(skipped as usize);
                }
                let v = d.coverers[pick_idx] as usize;
                covered = covered.or(&ct.masks[v], ct.nw);
                rem -= 1;
                if rem >= 2 && cap12_pruned(&ct, &covered, &forb, rem) {
                    ok = false;
                    break;
                }
            }
            if !ok || rem != target_rem || cap12_pruned(&ct, &covered, &forb, rem) {
                continue;
            }
            let (cols, _vids, _ut, nu) = build_cols_from_bitset(&ct, &covered, &forb);
            if nu == 0 {
                continue;
            }
            let base = lp_bound(&cols, nu, rem as f64, true, 3000, &mut lp_scr);
            if base.pruned {
                continue;
            }
            if base.bound >= (rem as f64) - 0.5 {
                near.push((base.bound, covered, forb, rem));
            } else if general.len() < want {
                general.push((covered, forb, rem));
            }
        }

        // Keep top near-threshold nodes (prioritizing the tightest unpruned nodes in [rem - 0.5, rem])
        near.sort_by(|a, b| b.0.total_cmp(&a.0));
        let mut out: Vec<(BitSet, BitSet, usize)> =
            near.into_iter().take(want / 2).map(|x| (x.1, x.2, x.3)).collect();
        for g in general {
            if out.len() >= want {
                break;
            }
            out.push(g);
        }
        out.truncate(want);
        out
    }

    fn run_cg_real_nodes(configs: &[(&str, usize, u32, usize, usize)]) {
        let mut lp_scr = LpScratch::new();
        let mut cg_scr = CgScratch::new();

        println!("\n=== test_cg_real_nodes ===");
        for &(label, n, p, target_rem, want) in configs {
            let nodes = sample_real_nodes(n, p, target_rem, want, 0x1234_5678_9abc_def0 ^ (p as u64));
            let ct = CoverTables::new(n, p);
            let mut sum_delta = 0.0f64;
            let mut max_delta = 0.0f64;
            let mut sum_base = 0.0f64;
            let mut sum_nu = 0usize;
            let mut sum_m = 0usize;
            let mut sum_tried = 0usize;
            let mut sum_active = 0usize;
            let mut near_thresh = 0usize;
            let mut near_pruned = 0usize;
            let mut total_pruned = 0usize;
            let mut extra_rcf = 0usize;
            let mut total_us = 0.0f64;

            for &(covered, forb, rem) in &nodes {
                let (cols, _vids, _ut, nu) = build_cols_from_bitset(&ct, &covered, &forb);
                let base = lp_bound(&cols, nu, rem as f64, false, 3000, &mut lp_scr);
                assert!(!base.pruned);
                let is_near = base.bound >= (rem as f64) - 0.5 && base.bound <= (rem as f64);
                if is_near {
                    near_thresh += 1;
                }
                let t0 = Instant::now();
                let res = cg_strengthen(&cols, nu, &lp_scr.y, rem as f64, &mut cg_scr);
                total_us += t0.elapsed().as_secs_f64() * 1e6;

                assert!(
                    res.bound >= res.base_bound - 1e-6,
                    "{label}: cg_strengthen regressed bound ({} < {})",
                    res.bound,
                    res.base_bound
                );
                for &ld in &res.loads {
                    assert!(ld <= 1.0 + 1e-6, "{label}: invalid rescaled CG load {ld} > 1");
                }

                sum_base += res.base_bound;
                sum_nu += nu;
                sum_m += cols.len();
                sum_tried += res.cuts_tried;
                sum_active += res.cuts_active;
                let delta = res.bound - res.base_bound;
                sum_delta += delta;
                if delta > max_delta {
                    max_delta = delta;
                }
                if res.pruned {
                    total_pruned += 1;
                    if is_near {
                        near_pruned += 1;
                    }
                }
                if res.rcf_fixed > res.base_rcf_fixed {
                    extra_rcf += res.rcf_fixed - res.base_rcf_fixed;
                }
            }

            let cnt = nodes.len().max(1);
            let near_frac = if near_thresh > 0 {
                format!("{near_pruned}/{near_thresh} ({:.1}%)", 100.0 * near_pruned as f64 / near_thresh as f64)
            } else {
                "0/0 (n/a)".to_string()
            };
            println!(
                "{label:<18}: n={:>2} nu={:>5.1} m={:>5.1} base={:>4.2} dlt={:.4} max={:.4} pr={:>2} near={:<15} rcf+={:>3} ct={:>4.1}/{:>3.1} us={:.1}",
                nodes.len(),
                sum_nu as f64 / cnt as f64,
                sum_m as f64 / cnt as f64,
                sum_base / cnt as f64,
                sum_delta / cnt as f64,
                max_delta,
                total_pruned,
                near_frac,
                extra_rcf,
                sum_tried as f64 / cnt as f64,
                sum_active as f64 / cnt as f64,
                total_us / cnt as f64
            );
            assert!(!nodes.is_empty(), "failed to sample nodes for {label}");
        }
    }

    #[test]
    fn test_cg_real_nodes() {
        let configs: &[(&str, usize, u32, usize, usize)] = &[
            ("k=11 p=199 rem=5", 10, 199, 5, 4),
            ("k=13 p=307 rem=6", 12, 307, 6, 4),
        ];
        run_cg_real_nodes(configs);
    }

    #[test]
    #[ignore = "full 400-node k=11..19 CG benchmark; run with cargo test --release -- --ignored --nocapture"]
    fn bench_cg_real_nodes_full() {
        let configs: &[(&str, usize, u32, usize, usize)] = &[
            ("k=11 p=199 rem=6", 10, 199, 6, 50),
            ("k=11 p=199 rem=5", 10, 199, 5, 50),
            ("k=13 p=307 rem=7", 12, 307, 7, 50),
            ("k=13 p=307 rem=6", 12, 307, 6, 50),
            ("k=18 p=701 rem=9", 17, 701, 9, 50),
            ("k=18 p=701 rem=8", 17, 701, 8, 50),
            ("k=19 p=821 rem=9", 18, 821, 9, 50),
            ("k=19 p=821 rem=8", 18, 821, 8, 50),
        ];
        run_cg_real_nodes(configs);
    }

    #[test]
    fn test_branch_helpers_unit() {
        let ct = CoverTables::new(10, 199);

        // 1. Fully covered -> None across all 3 modes
        for mode in [
            BranchMode::DualMrv,
            BranchMode::Cap2Strong,
            BranchMode::LpDualStrong,
        ] {
            assert!(
                pick_branch_time_and_order(&ct, &ct.full, &BitSet::ZERO, 2, mode, None, None, 0.0)
                    .is_none()
            );
        }

        // 2. deg == 0 handling: forbid ALL coverers of time 0
        let mut forb_all_t0 = BitSet::ZERO;
        for &v16 in &ct.coverers[0] {
            forb_all_t0.set(v16 as usize);
        }
        for mode in [
            BranchMode::DualMrv,
            BranchMode::Cap2Strong,
            BranchMode::LpDualStrong,
        ] {
            let dec = pick_branch_time_and_order(
                &ct,
                &BitSet::ZERO,
                &forb_all_t0,
                5,
                mode,
                None,
                None,
                0.0,
            )
            .expect("expected Some with deg == 0");
            assert_eq!(dec.deg, 0);
            assert!(dec.coverers.is_empty());
        }

        // 3. Verify exact allowed coverer permutation and set agreement across modes
        let mut covered = ct.masks[1];
        let mut forb = BitSet::ZERO;
        // Take 3 steps to get an interesting residual state
        for v in [2usize, 5, 11] {
            covered = covered.or(&ct.masks[v], ct.nw);
            forb.set(v);
        }
        let rem = 6usize;

        let (cols, vids, u_times, nu) = build_cols_from_bitset(&ct, &covered, &forb);
        let mut lp_scr = LpScratch::new();
        let _lp_res = lp_bound(&cols, nu, rem as f64, false, 3000, &mut lp_scr);
        let mut cg_scr = CgScratch::new();
        let cg_res = cg_strengthen(&cols, nu, &lp_scr.y, rem as f64, &mut cg_scr);

        let mut y_full = vec![0.0f64; ct.half];
        for (u, &t) in u_times.iter().enumerate() {
            y_full[t] = cg_res.y[u];
        }
        let mut loads_full = vec![0.0f64; ct.half + 1];
        for (ci, &v) in vids.iter().enumerate() {
            loads_full[v] = cg_res.loads[ci];
        }

        for mode in [
            BranchMode::DualMrv,
            BranchMode::Cap2Strong,
            BranchMode::LpDualStrong,
        ] {
            let dec = pick_branch_time_and_order(
                &ct,
                &covered,
                &forb,
                rem,
                mode,
                Some(&y_full),
                Some(&loads_full),
                cg_res.bound,
            )
            .expect("expected branching decision");
            assert!(!covered.test(dec.time), "chosen time must be uncovered");
            let mut expected: Vec<u16> = ct.coverers[dec.time]
                .iter()
                .copied()
                .filter(|&v16| !forb.test(v16 as usize))
                .collect();
            let mut got = dec.coverers.clone();
            expected.sort_unstable();
            got.sort_unstable();
            assert_eq!(got, expected, "mode {:?} must return exact allowed permutation", mode);
            assert_eq!(dec.coverers.len() as u32, dec.deg);
        }

        // 4. Verify Mode 2 Cap2Strong picks a branch with fewer surviving children on a tight state
        // Construct a tight state where rem=3 and one time has look-ahead prunable children
        let ct7 = CoverTables::new(8, 131);
        let cov7 = ct7.masks[1].or(&ct7.masks[2], ct7.nw).or(&ct7.masks[3], ct7.nw);
        let mut forb7 = BitSet::ZERO;
        forb7.set(2);
        forb7.set(3);
        let d1 = pick_branch_time_and_order(&ct7, &cov7, &forb7, 5, BranchMode::DualMrv, None, None, 0.0).unwrap();
        let d2 = pick_branch_time_and_order(&ct7, &cov7, &forb7, 5, BranchMode::Cap2Strong, None, None, 0.0).unwrap();
        assert!(d2.est_surviving <= d2.deg);
        assert_eq!(d1.coverers.len() as u32, d1.deg);
        assert_eq!(d2.coverers.len() as u32, d2.deg);
    }

    #[derive(Clone, Copy)]
    enum BenchMode {
        BaselineMrv,
        BaselineMrvLp,
        DualMrv,
        Cap2Strong,
        LpDualStrong,
    }

    /// Mini level-1 cover DFS to compare Baseline MRV vs Mode 1 (DualMrv) vs Mode 2 (Cap2Strong)
    /// vs Mode 3 (LpDualStrong) on exact cover counts, DFS node counts, and wall time.
    fn mini_cover_dfs(
        ct: &CoverTables,
        rem: usize,
        covered: BitSet,
        forb: BitSet,
        mode: BenchMode,
        nodes: &mut u64,
        leaves: &mut u64,
        lp_scr: &mut LpScratch,
    ) {
        *nodes += 1;
        if rem == 0 {
            if ct.full.is_subset_of(&covered, ct.nw) {
                *leaves += 1;
            }
            return;
        }
        if rem == 1 {
            if let Some(t) = ct.full.first_diff(&covered, ct.nw) {
                let uncov = ct.full.and_not(&covered, ct.nw);
                for &v16 in &ct.coverers[t] {
                    let v = v16 as usize;
                    if !forb.test(v) && uncov.is_subset_of(&ct.masks[v], ct.nw) {
                        *leaves += 1;
                    }
                }
            }
            return;
        }
        if cap12_pruned(ct, &covered, &forb, rem) {
            return;
        }

        // Compute cv + top for look-ahead filtering
        let uncov = ct.full.and_not(&covered, ct.nw);
        let mut need = 0u32;
        for w in 0..ct.nw {
            need += uncov.w[w].count_ones();
        }
        let mut cv = [0u16; 513];
        let mut top = [0u32; MAX_N];
        for v in 1..=ct.half {
            if forb.test(v) {
                continue;
            }
            let m = &ct.masks[v];
            let mut c = 0u32;
            for i in 0..ct.nw {
                c += (m.w[i] & uncov.w[i]).count_ones();
            }
            cv[v] = c as u16;
            if c > top[rem - 1] {
                let mut j = rem - 1;
                while j > 0 && top[j - 1] < c {
                    top[j] = top[j - 1];
                    j -= 1;
                }
                top[j] = c;
            }
        }
        let ub: u32 = top[..rem - 1].iter().sum();

        let pick_baseline_mrv = || -> Option<(usize, Vec<u16>)> {
            let mut best_t = usize::MAX;
            let mut best_deg = u32::MAX;
            for w in 0..ct.nw {
                let mut bits = uncov.w[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let tt = (w << 6) + b;
                    let deg = ct.coverer_bits[tt].count_and_not(&forb, ct.cov_nw);
                    if deg < best_deg {
                        best_deg = deg;
                        best_t = tt;
                        if deg <= 1 {
                            break;
                        }
                    }
                }
                if best_deg <= 1 {
                    break;
                }
            }
            if best_t == usize::MAX || best_deg == 0 {
                return None;
            }
            let covs: Vec<u16> = ct.coverers[best_t]
                .iter()
                .copied()
                .filter(|&v16| !forb.test(v16 as usize))
                .collect();
            Some((best_t, covs))
        };

        let (t, coverers) = match mode {
            BenchMode::BaselineMrv => {
                let Some(res) = pick_baseline_mrv() else {
                    return;
                };
                res
            }
            BenchMode::Cap2Strong => {
                let Some(d) = pick_branch_time_and_order(
                    ct,
                    &covered,
                    &forb,
                    rem,
                    BranchMode::Cap2Strong,
                    None,
                    None,
                    0.0,
                ) else {
                    return;
                };
                if d.deg == 0 {
                    return;
                }
                (d.time, d.coverers)
            }
            BenchMode::BaselineMrvLp | BenchMode::DualMrv | BenchMode::LpDualStrong => {
                let (cols, vids, u_times, nu) = build_cols_from_bitset(ct, &covered, &forb);
                if nu == 0 {
                    return;
                }
                let lp = lp_bound(&cols, nu, rem as f64, true, 1500, lp_scr);
                if lp.pruned {
                    return;
                }
                let sumy: f64 = lp_scr.y.iter().sum();
                let mut loads_full = vec![0.0f64; ct.half + 1];
                let mut lp_forb = forb;
                for (ci, col) in cols.iter().enumerate() {
                    let mut ld = 0.0f64;
                    for (w, &word) in col.iter().enumerate() {
                        let mut bits = word;
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let u = (w << 6) + b;
                            if u < lp_scr.y.len() {
                                ld += lp_scr.y[u];
                            }
                        }
                    }
                    let v = vids[ci];
                    loads_full[v] = ld;
                    if sumy + (1.0 - ld) > rem as f64 + 1e-7 {
                        lp_forb.set(v);
                    }
                }
                if matches!(mode, BenchMode::BaselineMrvLp) {
                    let Some(res) = pick_baseline_mrv() else {
                        return;
                    };
                    let filtered: Vec<u16> = res
                        .1
                        .into_iter()
                        .filter(|&v16| !lp_forb.test(v16 as usize))
                        .collect();
                    if filtered.is_empty() {
                        return;
                    }
                    (res.0, filtered)
                } else {
                    let mut y_full = vec![0.0f64; ct.half];
                    for (u, &tt) in u_times.iter().enumerate() {
                        if u < lp_scr.y.len() {
                            y_full[tt] = lp_scr.y[u];
                        }
                    }
                    let bm = if matches!(mode, BenchMode::DualMrv) {
                        BranchMode::DualMrv
                    } else {
                        BranchMode::LpDualStrong
                    };
                    let Some(d) = pick_branch_time_and_order(
                        ct,
                        &covered,
                        &lp_forb,
                        rem,
                        bm,
                        Some(&y_full),
                        Some(&loads_full),
                        sumy,
                    ) else {
                        return;
                    };
                    if d.deg == 0 {
                        return;
                    }
                    (d.time, d.coverers)
                }
            }
        };

        let _ = t;
        let mut cur_forb = forb;
        for &v16 in &coverers {
            let v = v16 as usize;
            let need2 = need.saturating_sub(cv[v] as u32);
            if need2 > ub {
                cur_forb.set(v);
                continue;
            }
            let next_cov = covered.or(&ct.masks[v], ct.nw);
            mini_cover_dfs(ct, rem - 1, next_cov, cur_forb, mode, nodes, leaves, lp_scr);
            cur_forb.set(v);
        }
    }

    #[test]
    #[ignore = "branching benchmark; run with cargo test --release -- --ignored --nocapture"]
    fn test_branch_helpers_bench() {
        println!("\n=== test_branch_helpers_bench ===");
        let cases: &[(&str, usize, u32)] = &[
            ("k=7 p=47", 6, 47),
            ("k=8 p=71", 7, 71),
            ("k=9 p=101", 8, 101),
        ];
        let mut lp_scr = LpScratch::new();
        for &(label, n, p) in cases {
            let ct = CoverTables::new(n, p);
            let mut ref_leaves = None;
            let modes: &[(&str, BenchMode)] = &[
                ("BaselineMRV", BenchMode::BaselineMrv),
                ("Mode2-Cap2Strong", BenchMode::Cap2Strong),
                ("BaselineMRV+LP", BenchMode::BaselineMrvLp),
                ("Mode1-DualMrv", BenchMode::DualMrv),
                ("Mode3-LpDualStrong", BenchMode::LpDualStrong),
            ];
            for &(mname, mode) in modes {
                let mut nodes = 0u64;
                let mut leaves = 0u64;
                let t0 = Instant::now();
                mini_cover_dfs(
                    &ct,
                    n - 1,
                    ct.masks[1],
                    BitSet::ZERO,
                    mode,
                    &mut nodes,
                    &mut leaves,
                    &mut lp_scr,
                );
                let ms = t0.elapsed().as_secs_f64() * 1e3;
                if let Some(rl) = ref_leaves {
                    assert_eq!(
                        leaves, rl,
                        "{label} {mname}: leaf count mismatch {leaves} != {rl}"
                    );
                } else {
                    ref_leaves = Some(leaves);
                }
                println!(
                    "{label:<10} {mname:<20}: nodes={:>7} leaves={:>6} time={:.2}ms",
                    nodes, leaves, ms
                );
            }
        }
    }
}
