//! Parallel branch-and-bound enumerator for canonical greedy odd-ternary relation lattices.
//! Zero-allocation DFS hot path using precomputed candidate tables and stack-allocated matrices.

use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;

use crate::lattice::{
    check_ternary_span, check_ternary_span_fast, gram_det_fast, orbit_signature, saturate_basis,
    SaturatedLattice,
};
use crate::riesz::surviving_profiles;

pub const MAX_R: usize = 12;
pub const MAX_A: usize = 24;

#[derive(Clone, Debug)]
pub struct EnumConfig {
    pub n: usize,
    pub r: usize,
    pub a: usize,
    pub g_min: u64,
    pub threads: usize,
    pub use_g_rowsym: bool,
    pub use_b0_sym: bool,
    /// Optional explicit profile list (overrides surviving_profiles if Some)
    pub explicit_profiles: Option<Vec<Vec<usize>>>,
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub struct AdmittedLattice {
    pub sat: SaturatedLattice,
    pub sample_basis: Vec<Vec<i8>>,
    pub profile: Vec<usize>,
    pub odd_vecs: Vec<Vec<i8>>,
    pub even_vecs: Vec<Vec<i8>>,
    pub orbit_sig: Vec<i128>,
}

#[derive(Debug)]
pub struct EnumResult {
    pub n: usize,
    pub r: usize,
    pub a: usize,
    pub g_min: u64,
    pub profiles_count: usize,
    pub leaves_explored: u64,
    pub admitted_bases: u64,
    pub distinct_lattices: Vec<AdmittedLattice>,
    pub num_orbits: usize,
    pub max_g_found: i128,
}

#[derive(Clone, Copy, Default)]
struct BitRow {
    pos: u32,
    neg: u32,
    wt: usize,
}

impl BitRow {
    #[inline]
    fn from_slice(v: &[i8], a: usize) -> Self {
        let mut pos = 0u32;
        let mut neg = 0u32;
        let mut wt = 0usize;
        for i in 0..a {
            let x = v[i];
            if x > 0 {
                pos |= 1u32 << i;
                wt += 1;
            } else if x < 0 {
                neg |= 1u32 << i;
                wt += 1;
            }
        }
        BitRow { pos, neg, wt }
    }

    #[inline]
    fn dot(&self, other: &BitRow) -> i32 {
        let same = ((self.pos & other.pos) | (self.neg & other.neg)).count_ones() as i32;
        let opp = ((self.pos & other.neg) | (self.neg & other.pos)).count_ones() as i32;
        same - opp
    }

    /// Fast pairwise check: ensures `self ± other` does not have weight `<= 2`.
    #[inline(always)]
    fn pair_ok(&self, other: &BitRow) -> bool {
        let opp = (self.pos & other.neg) | (self.neg & other.pos);
        if opp == 0 {
            let same = ((self.pos & other.pos) | (self.neg & other.neg)).count_ones() as usize;
            if self.wt + other.wt <= 2 + 2 * same {
                return false;
            }
        }
        let same = (self.pos & other.pos) | (self.neg & other.neg);
        if same == 0 {
            let opp_cnt = ((self.pos & other.neg) | (self.neg & other.pos)).count_ones() as usize;
            if self.wt + other.wt <= 2 + 2 * opp_cnt {
                return false;
            }
        }
        true
    }

    /// If `self + sign * other` is ternary, returns its `BitRow`.
    #[inline(always)]
    fn ternary_sum_signed(&self, other: &BitRow, neg_other: bool) -> Option<BitRow> {
        let (op, on) = if neg_other {
            (other.neg, other.pos)
        } else {
            (other.pos, other.neg)
        };
        if ((self.pos & op) | (self.neg & on)) != 0 {
            return None;
        }
        let pos = (self.pos & !on) | (op & !self.neg);
        let neg = (self.neg & !op) | (on & !self.pos);
        let wt = (pos | neg).count_ones() as usize;
        Some(BitRow { pos, neg, wt })
    }

    /// Checks `self ± other` has neither weight `<= 2` nor odd weight `< w_min`.
    #[inline(always)]
    fn pair_ok_odd_min(&self, other: &BitRow, w_min: usize) -> bool {
        // Check self + other: ternary iff (self.pos & other.pos) | (self.neg & other.neg) == 0
        if ((self.pos & other.pos) | (self.neg & other.neg)) == 0 {
            let cancel = ((self.pos & other.neg) | (self.neg & other.pos)).count_ones() as usize;
            let wt = self.wt + other.wt - 2 * cancel;
            if wt <= 2 || (wt & 1 == 1 && wt < w_min) {
                return false;
            }
        }
        // Check self - other: ternary iff (self.pos & other.neg) | (self.neg & other.pos) == 0
        if ((self.pos & other.neg) | (self.neg & other.pos)) == 0 {
            let cancel = ((self.pos & other.pos) | (self.neg & other.neg)).count_ones() as usize;
            let wt = self.wt + other.wt - 2 * cancel;
            if wt <= 2 || (wt & 1 == 1 && wt < w_min) {
                return false;
            }
        }
        true
    }

    /// Checks whether on coordinates in `mask`, entries are nonincreasing (`+1 >= 0 >= -1`).
    #[inline(always)]
    fn sorted_desc_on_mask(&self, mask: u32) -> bool {
        let p = self.pos & mask;
        let zn = mask & !p;
        if p != 0 && zn != 0 && (31 - p.leading_zeros()) > zn.trailing_zeros() {
            return false;
        }
        let n = self.neg & mask;
        let z = zn & !n;
        if z != 0 && n != 0 && (31 - z.leading_zeros()) > n.trailing_zeros() {
            return false;
        }
        true
    }
}

#[derive(Clone, Copy)]
struct CandRow {
    row: [i8; MAX_A],
    br: BitRow,
}

/// Precomputed candidates for a single weight profile, indexed by `(ell, u, k_new)`.
struct CandTable {
    a_plus_1: usize,
    buckets: Vec<Vec<CandRow>>,
}

impl CandTable {
    fn build(profile: &[usize], a: usize, use_b0_sym: bool) -> Self {
        let r = profile.len();
        let ap1 = a + 1;
        let mut buckets = vec![Vec::new(); r * ap1 * ap1];
        for ell in 1..r {
            let w = profile[ell];
            let min_u: usize = profile[0];
            let max_u: usize = profile[0..ell].iter().sum::<usize>().min(a);
            let rem_max_sum: usize = profile[(ell + 1)..].iter().sum();
            for u in min_u..=max_u {
                let min_knew = (a - u).saturating_sub(rem_max_sum);
                let max_knew = w.min(a - u);
                for k_new in min_knew..=max_knew {
                    let idx = (ell * ap1 + u) * ap1 + k_new;
                    buckets[idx] = generate_rows(ell, u, w, k_new, a, use_b0_sym);
                }
            }
        }
        CandTable {
            a_plus_1: ap1,
            buckets,
        }
    }

    #[inline]
    fn get(&self, ell: usize, u: usize, k_new: usize) -> &[CandRow] {
        let idx = (ell * self.a_plus_1 + u) * self.a_plus_1 + k_new;
        &self.buckets[idx]
    }
}

/// Generate all canonical rows of weight `w` introducing `k_new` coordinates in `{u..u+k_new}`,
/// and `k_old = w - k_new` nonzeros in `{0..u}`.
fn generate_rows(
    ell: usize,
    u: usize,
    w: usize,
    k_new: usize,
    a: usize,
    use_b0_sym: bool,
) -> Vec<CandRow> {
    let k_old = w - k_new;
    let mut out = Vec::new();
    if k_old == 0 {
        let mut row = [0i8; MAX_A];
        for c in u..(u + k_new) {
            row[c] = 1;
        }
        let br = BitRow::from_slice(&row, a);
        out.push(CandRow { row, br });
        return out;
    }

    if ell == 1 && use_b0_sym {
        for m in 0..=(k_old / 2) {
            let p = k_old - m;
            let mut row = [0i8; MAX_A];
            for c in 0..p {
                row[c] = 1;
            }
            for c in p..(p + m) {
                row[c] = -1;
            }
            for c in u..(u + k_new) {
                row[c] = 1;
            }
            let br = BitRow::from_slice(&row, a);
            out.push(CandRow { row, br });
        }
        return out;
    }

    let mut row = [0i8; MAX_A];
    for c in u..(u + k_new) {
        row[c] = 1;
    }
    fn rec(
        pos: usize,
        rem: usize,
        first_nz: bool,
        u: usize,
        a: usize,
        row: &mut [i8; MAX_A],
        out: &mut Vec<CandRow>,
    ) {
        if rem == 0 {
            let br = BitRow::from_slice(row, a);
            out.push(CandRow { row: *row, br });
            return;
        }
        if u - pos < rem {
            return;
        }
        if u - pos > rem {
            rec(pos + 1, rem, first_nz, u, a, row, out);
        }
        if !first_nz {
            row[pos] = 1;
            rec(pos + 1, rem - 1, true, u, a, row, out);
            row[pos] = 0;
        } else {
            row[pos] = 1;
            rec(pos + 1, rem - 1, true, u, a, row, out);
            row[pos] = -1;
            rec(pos + 1, rem - 1, true, u, a, row, out);
            row[pos] = 0;
        }
    }
    rec(0, k_old, false, u, a, &mut row, &mut out);
    out
}

/// Strict descending lexicographic comparison (`r1 > r2`) of two rows of length `a`.
#[inline]
fn row_gt(r1: &[i8], r2: &[i8], a: usize) -> bool {
    for c in 0..a {
        if r1[c] != r2[c] {
            return r1[c] > r2[c];
        }
    }
    false
}

#[derive(Clone)]
struct DfsState {
    rows: [[i8; MAX_A]; MAX_R],
    brows: [BitRow; MAX_R],
    k_news: [usize; MAX_R],
    u_curr: usize,
    ldl_l: [[f64; MAX_R]; MAX_R],
    ldl_d: [f64; MAX_R],
    det_f64: f64,
    blocks: [u32; 12],
    n_blocks: usize,
}

struct ProfileShared {
    profile: Vec<usize>,
    rem_prods: Vec<f64>,
    cands: CandTable,
}

struct WorkTask {
    shared: Arc<ProfileShared>,
    state: DfsState,
    start_ell: usize,
}

fn search_rec(
    ell: usize,
    cfg: &EnumConfig,
    shared: &ProfileShared,
    st: &mut DfsState,
    leaves: &mut u64,
    admitted_cnt: &mut u64,
    found: &mut HashMap<Vec<Vec<i128>>, AdmittedLattice>,
) {
    let r = cfg.r;
    let a = cfg.a;
    let profile = &shared.profile;
    if ell == r {
        *leaves += 1;
        if st.u_curr != a {
            return;
        }
        if st.det_f64 < (cfg.g_min as f64) + 0.5 {
            let det_exact = gram_det_fast(&st.rows, r, a);
            if det_exact < cfg.g_min as i128 {
                return;
            }
        }
        if !check_ternary_span_fast(&st.rows, profile, r, a, Some(cfg.n)) {
            return;
        }
        let rows_vec: Vec<Vec<i8>> = (0..r).map(|i| st.rows[i][0..a].to_vec()).collect();
        let Some(tc) = check_ternary_span(&rows_vec, profile, a, Some(cfg.n)) else {
            return;
        };
        let sat = saturate_basis(&rows_vec, a);
        if sat.g_sat < cfg.g_min as i128 {
            return;
        }
        *admitted_cnt += 1;
        found.entry(sat.hnf_rows.clone()).or_insert_with(|| {
            let sig = orbit_signature(&sat, &tc.odd_vecs);
            AdmittedLattice {
                sat,
                sample_basis: rows_vec,
                profile: profile.clone(),
                odd_vecs: tc.odd_vecs,
                even_vecs: tc.even_vecs,
                orbit_sig: sig,
            }
        });
        return;
    }

    let w = profile[ell];
    let u = st.u_curr;
    let rem_max_sum: usize = profile[(ell + 1)..].iter().sum();
    let min_knew = (a - u).saturating_sub(rem_max_sum);
    let max_knew = w.min(a - u);
    let g_min_f = (cfg.g_min as f64) - 0.5;
    let rem_prod = shared.rem_prods[ell];
    let d_thresh = (g_min_f / (st.det_f64 * rem_prod)).max(1e-9);
    let mut inv_d = [0.0f64; MAX_R];
    for i in 0..ell {
        inv_d[i] = 1.0 / st.ldl_d[i];
    }
    let mut pairs_2 = [BitRow::default(); 128];
    let mut n_p2 = 0usize;
    if ell >= 2 {
        for i in 0..ell {
            for j in (i + 1)..ell {
                if let Some(s) = st.brows[i].ternary_sum_signed(&st.brows[j], false) {
                    pairs_2[n_p2] = s;
                    n_p2 += 1;
                }
                if let Some(s) = st.brows[i].ternary_sum_signed(&st.brows[j], true) {
                    pairs_2[n_p2] = s;
                    n_p2 += 1;
                }
            }
        }
    }
    // Also add 3-row ternary combinations (±h_i ± h_j ± h_k) when ell >= 3 and ell == r - 1
    if ell >= 3 && ell == r - 1 {
        let base_p2 = n_p2;
        for i in 0..ell {
            for j in (i + 1)..ell {
                for k in (j + 1)..ell {
                    let s01p = st.brows[i].ternary_sum_signed(&st.brows[j], false);
                    let s01m = st.brows[i].ternary_sum_signed(&st.brows[j], true);
                    for s01_opt in [s01p, s01m] {
                        if let Some(s01) = s01_opt {
                            if let Some(s3) = s01.ternary_sum_signed(&st.brows[k], false) {
                                if s3.wt > 0 && n_p2 < 128 {
                                    pairs_2[n_p2] = s3;
                                    n_p2 += 1;
                                }
                            }
                            if let Some(s3) = s01.ternary_sum_signed(&st.brows[k], true) {
                                if s3.wt > 0 && n_p2 < 128 {
                                    pairs_2[n_p2] = s3;
                                    n_p2 += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
        let _ = base_p2;
    }
    let do_prefix_check = ell == 1 || ell == 2 || (ell == 3 && r >= 5);

    for k_new in min_knew..=max_knew {
        let enforce_lex = cfg.use_g_rowsym
            && ell >= 3
            && profile[ell] == profile[ell - 1]
            && k_new == 0
            && st.k_news[ell - 1] == 0;

        let cands = shared.cands.get(ell, u, k_new);
        'cands: for cand in cands {
            if enforce_lex && !row_gt(&st.rows[ell - 1], &cand.row, a) {
                continue;
            }
            let br = cand.br;
            if cfg.use_b0_sym && ell >= 2 {
                for b in 0..st.n_blocks {
                    if !br.sorted_desc_on_mask(st.blocks[b]) {
                        continue 'cands;
                    }
                }
            }
            let mut l_row = [0.0f64; MAX_R];
            let mut d_new = w as f64;
            for i in 0..ell {
                let mut s = br.dot(&st.brows[i]) as f64;
                for m in 0..i {
                    s -= l_row[m] * st.ldl_l[i][m] * st.ldl_d[m];
                }
                let l_val = s * inv_d[i];
                l_row[i] = l_val;
                d_new -= l_val * l_val * st.ldl_d[i];
                if d_new < d_thresh {
                    continue 'cands;
                }
            }
            for j in 0..ell {
                if !br.pair_ok(&st.brows[j]) {
                    continue 'cands;
                }
            }
            for p in 0..n_p2 {
                if !br.pair_ok_odd_min(&pairs_2[p], w) {
                    continue 'cands;
                }
            }
            let det_new = st.det_f64 * d_new;

            let u_next = u + k_new;
            st.rows[ell] = cand.row;
            st.brows[ell] = br;
            st.k_news[ell] = k_new;
            st.ldl_l[ell] = l_row;
            st.ldl_d[ell] = d_new;
            let old_det = st.det_f64;
            let old_blocks = st.blocks;
            let old_n_blocks = st.n_blocks;
            st.det_f64 = det_new;
            st.u_curr = u_next;

            if cfg.use_b0_sym && ell + 1 < r {
                let mut nb = 0usize;
                for b in 0..old_n_blocks {
                    let m = old_blocks[b];
                    let bp = m & br.pos;
                    if bp.count_ones() >= 2 {
                        st.blocks[nb] = bp;
                        nb += 1;
                    }
                    let bn = m & br.neg;
                    if bn.count_ones() >= 2 {
                        st.blocks[nb] = bn;
                        nb += 1;
                    }
                    let bz = m & !(br.pos | br.neg);
                    if bz.count_ones() >= 2 {
                        st.blocks[nb] = bz;
                        nb += 1;
                    }
                }
                if k_new >= 2 {
                    st.blocks[nb] = ((1u32 << k_new) - 1) << u;
                    nb += 1;
                }
                st.n_blocks = nb;
            }

            let prefix_valid = if do_prefix_check {
                check_ternary_span_fast(&st.rows, &profile[0..=ell], ell + 1, u_next, None)
            } else {
                true
            };

            if prefix_valid {
                search_rec(ell + 1, cfg, shared, st, leaves, admitted_cnt, found);
            }

            st.u_curr = u;
            st.det_f64 = old_det;
            st.blocks = old_blocks;
            st.n_blocks = old_n_blocks;
        }
    }
}

pub fn run_cell(cfg: &EnumConfig) -> EnumResult {
    assert!(cfg.r <= MAX_R && cfg.a <= MAX_A, "exceeded MAX_R/MAX_A");
    let profiles = match &cfg.explicit_profiles {
        Some(p) => p.clone(),
        None => surviving_profiles(cfg.n, cfg.r, cfg.a, cfg.g_min),
    };
    let profiles_count = profiles.len();
    if profiles.is_empty() {
        return EnumResult {
            n: cfg.n,
            r: cfg.r,
            a: cfg.a,
            g_min: cfg.g_min,
            profiles_count: 0,
            leaves_explored: 0,
            admitted_bases: 0,
            distinct_lattices: Vec::new(),
            num_orbits: 0,
            max_g_found: 0,
        };
    }

    let split_ell = if cfg.r >= 5 { 3 } else { 2 };
    let log_prof = std::env::var("LR_PROFILE_LOG").is_ok();
    let leaves_pre = AtomicU64::new(0);
    let total_admitted = AtomicU64::new(0);
    let admitted_pre = Mutex::new(HashMap::<Vec<Vec<i128>>, AdmittedLattice>::new());

    for profile in profiles {
        let p_t0 = std::time::Instant::now();
        let mut tasks: Vec<WorkTask> = Vec::new();
        let r = cfg.r;
        let a = cfg.a;
        let mut rem_prods = vec![1.0f64; r];
        for ell in 0..r {
            let mut p = 1.0f64;
            for &w in &profile[(ell + 1)..] {
                p *= w as f64;
            }
            rem_prods[ell] = p;
        }
        let cands = CandTable::build(&profile, a, cfg.use_b0_sym);
        let shared = Arc::new(ProfileShared {
            profile: profile.clone(),
            rem_prods,
            cands,
        });

        let w0 = profile[0];
        let mut h0 = [0i8; MAX_A];
        for c in 0..w0 {
            h0[c] = 1;
        }
        let br0 = BitRow::from_slice(&h0, a);
        let mut st0 = DfsState {
            rows: [[0i8; MAX_A]; MAX_R],
            brows: [BitRow::default(); MAX_R],
            k_news: [0usize; MAX_R],
            u_curr: w0,
            ldl_l: [[0.0; MAX_R]; MAX_R],
            ldl_d: [0.0; MAX_R],
            det_f64: w0 as f64,
            blocks: [0u32; 12],
            n_blocks: if cfg.use_b0_sym && w0 >= 2 { 1 } else { 0 },
        };
        if cfg.use_b0_sym && w0 >= 2 {
            st0.blocks[0] = (1u32 << w0) - 1;
        }
        st0.rows[0] = h0;
        st0.brows[0] = br0;
        st0.k_news[0] = w0;
        st0.ldl_d[0] = w0 as f64;

        fn expand_tasks(
            ell: usize,
            split_ell: usize,
            cfg: &EnumConfig,
            shared: &Arc<ProfileShared>,
            st: &mut DfsState,
            tasks: &mut Vec<WorkTask>,
        ) {
            if ell == split_ell || ell == cfg.r {
                tasks.push(WorkTask {
                    shared: Arc::clone(shared),
                    state: st.clone(),
                    start_ell: ell,
                });
                return;
            }
            let profile = &shared.profile;
            let w = profile[ell];
            let u = st.u_curr;
            let rem_max_sum: usize = profile[(ell + 1)..].iter().sum();
            let min_knew = (cfg.a - u).saturating_sub(rem_max_sum);
            let max_knew = w.min(cfg.a - u);
            let g_min_f = (cfg.g_min as f64) - 0.5;
            let rem_prod = shared.rem_prods[ell];

            for k_new in min_knew..=max_knew {
                'exp_cands: for cand in shared.cands.get(ell, u, k_new) {
                    let br = cand.br;
                    if cfg.use_b0_sym && ell >= 2 {
                        for b in 0..st.n_blocks {
                            if !br.sorted_desc_on_mask(st.blocks[b]) {
                                continue 'exp_cands;
                            }
                        }
                    }
                    let mut p_ok = true;
                    for j in 0..ell {
                        if !br.pair_ok(&st.brows[j]) {
                            p_ok = false;
                            break;
                        }
                    }
                    if !p_ok {
                        continue;
                    }
                    let mut l_row = [0.0f64; MAX_R];
                    let mut d_new = w as f64;
                    for i in 0..ell {
                        let mut s = br.dot(&st.brows[i]) as f64;
                        for m in 0..i {
                            s -= l_row[m] * st.ldl_l[i][m] * st.ldl_d[m];
                        }
                        let l_val = s / st.ldl_d[i];
                        l_row[i] = l_val;
                        d_new -= l_val * l_val * st.ldl_d[i];
                    }
                    if d_new <= 1e-9 {
                        continue;
                    }
                    let det_new = st.det_f64 * d_new;
                    if det_new * rem_prod < g_min_f {
                        continue;
                    }
                    let u_next = u + k_new;
                    st.rows[ell] = cand.row;
                    st.brows[ell] = br;
                    st.k_news[ell] = k_new;
                    st.ldl_l[ell] = l_row;
                    st.ldl_d[ell] = d_new;
                    let old_det = st.det_f64;
                    let old_blocks = st.blocks;
                    let old_n_blocks = st.n_blocks;
                    st.det_f64 = det_new;
                    st.u_curr = u_next;

                    if cfg.use_b0_sym && ell + 1 < cfg.r {
                        let mut nb = 0usize;
                        for b in 0..old_n_blocks {
                            let m = old_blocks[b];
                            let bp = m & br.pos;
                            if bp.count_ones() >= 2 {
                                st.blocks[nb] = bp;
                                nb += 1;
                            }
                            let bn = m & br.neg;
                            if bn.count_ones() >= 2 {
                                st.blocks[nb] = bn;
                                nb += 1;
                            }
                            let bz = m & !(br.pos | br.neg);
                            if bz.count_ones() >= 2 {
                                st.blocks[nb] = bz;
                                nb += 1;
                            }
                        }
                        if k_new >= 2 {
                            st.blocks[nb] = ((1u32 << k_new) - 1) << u;
                            nb += 1;
                        }
                        st.n_blocks = nb;
                    }

                    let prefix_valid =
                        check_ternary_span_fast(&st.rows, &profile[0..=ell], ell + 1, u_next, None);
                    if prefix_valid {
                        expand_tasks(ell + 1, split_ell, cfg, shared, st, tasks);
                    }

                    st.u_curr = u;
                    st.det_f64 = old_det;
                    st.blocks = old_blocks;
                    st.n_blocks = old_n_blocks;
                }
            }
        }

        expand_tasks(1, split_ell, cfg, &shared, &mut st0, &mut tasks);
        let p_leaves_before = leaves_pre.load(Ordering::Relaxed);
        let p_adm_before = total_admitted.load(Ordering::Relaxed);
        if log_prof {
            eprintln!("  starting profile {:?}: tasks={}", profile, tasks.len());
        }
        let n_threads = cfg.threads.max(1).min(tasks.len().max(1));
        let next_idx = AtomicUsize::new(0);
        let next_report = AtomicUsize::new(100);
        let total_tasks = tasks.len();

        thread::scope(|s| {
            for _ in 0..n_threads {
                s.spawn(|| {
                    let mut local_leaves = 0u64;
                    let mut local_admitted = 0u64;
                    let mut local_found: HashMap<Vec<Vec<i128>>, AdmittedLattice> = HashMap::new();
                    loop {
                        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                        if idx >= total_tasks {
                            break;
                        }
                        if log_prof && idx >= next_report.load(Ordering::Relaxed) {
                            let prev = next_report.fetch_add(500, Ordering::Relaxed);
                            if idx >= prev && idx < prev + 500 {
                                let cur_leaves = leaves_pre.load(Ordering::Relaxed) + local_leaves * (n_threads as u64);
                                eprintln!(
                                    "    progress {}/{} ({:.1}%), est_leaves~{}, elapsed={:.1}s",
                                    idx,
                                    total_tasks,
                                    100.0 * idx as f64 / total_tasks as f64,
                                    cur_leaves,
                                    p_t0.elapsed().as_secs_f64()
                                );
                            }
                        }
                        let t = &tasks[idx];
                        let mut st = t.state.clone();
                        search_rec(
                            t.start_ell,
                            cfg,
                            &t.shared,
                            &mut st,
                            &mut local_leaves,
                            &mut local_admitted,
                            &mut local_found,
                        );
                    }
                    leaves_pre.fetch_add(local_leaves, Ordering::Relaxed);
                    total_admitted.fetch_add(local_admitted, Ordering::Relaxed);
                    if !local_found.is_empty() {
                        let mut guard = admitted_pre.lock().unwrap();
                        for (k, v) in local_found {
                            guard.entry(k).or_insert(v);
                        }
                    }
                });
            }
        });
        if log_prof {
            let dl = leaves_pre.load(Ordering::Relaxed) - p_leaves_before;
            let da = total_admitted.load(Ordering::Relaxed) - p_adm_before;
            eprintln!(
                "  profile {:?}: tasks={}, leaves={}, adm={}, {:.3}s",
                profile,
                tasks.len(),
                dl,
                da,
                p_t0.elapsed().as_secs_f64()
            );
        }
    }

    let map = admitted_pre.into_inner().unwrap();
    let mut distinct_lattices: Vec<AdmittedLattice> = map.into_values().collect();
    distinct_lattices.sort_by(|x, y| {
        x.sat
            .g_sat
            .cmp(&y.sat.g_sat)
            .then_with(|| x.orbit_sig.cmp(&y.orbit_sig))
            .then_with(|| x.sat.hnf_rows.cmp(&y.sat.hnf_rows))
    });
    let max_g_found = distinct_lattices
        .iter()
        .map(|l| l.sat.g_sat)
        .max()
        .unwrap_or(0);
    let orbits: HashSet<&Vec<i128>> = distinct_lattices.iter().map(|l| &l.orbit_sig).collect();
    let num_orbits = orbits.len();

    EnumResult {
        n: cfg.n,
        r: cfg.r,
        a: cfg.a,
        g_min: cfg.g_min,
        profiles_count,
        leaves_explored: leaves_pre.into_inner(),
        admitted_bases: total_admitted.into_inner(),
        distinct_lattices,
        num_orbits,
        max_g_found,
    }
}
