//! Exact integer `sbdd4`-style weighted-gain `(B)/(E)` pruning (Task S7, `LR_WGAIN`).
//!
//! Pure `u64` fixed-point arithmetic (`SCALE = 1 << 20`, zero float rounding risk) with
//! zero-allocation per-node hot path via reusable `WGainScratch`.
//!
//! Soundness matches `LonelyRunner/Sieve/WeightedGain.lean` (`bound_B`, `bound_E`,
//! `topSum_delete_sound`, `prune_E_batch`):
//! - `(B)`: if `sum(top[0..rem]) < sum_{t in U} w[t]`, no valid completion exists -> prune.
//! - `(E)`: for any allowed `v` with `gain[v] < top[rem - 1]` and
//!   `gain[v] + sum(top[0..rem - 1]) < sum_{t in U} w[t]`, `v` cannot belong to any
//!   valid completion -> forbid `v` in `forb`.

use crate::bitset::{BitSet, SmallBitSet};
use crate::math::{CoverTables, MAX_N};

pub const SCALE: u64 = 1 << 20;
const MAX_W: u64 = 1 << 26;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WGainMode {
    InvDeg = 1,
    InvDegSq = 2,
    IterDual = 3,
    Subgrad = 4,
    SubgradCap2 = 5,
}

pub struct WGainScratch {
    deg: [u16; 640],
    w: [u64; 640],
    gains: [u64; 641],
    cv: [u16; 641],
    max_c: [u16; 640],
    best_gain: [u64; 640],
    c_star: [u16; 640],
    allowed_v: Vec<u16>,
    uncov_t: Vec<u16>,
    uncov_arr: [u16; 640],
    allowed_arr: [u16; 640],
    top: [u64; MAX_N],
    top_v: [u16; MAX_N],
    w_u16: [u16; 640],
    gains_u16: [u16; 656],
    lut_lo: [[u8; 16]; 160],
    lut_hi: [[u8; 16]; 160],
    lut_u8: [[u8; 16]; 160],
    active_nibs: [u16; 160],
    active_nib_masks: [u8; 160],
    active_row_offs: [usize; 160],
    nib_is_u16: [bool; 160],
    u8_row_offs: [usize; 160],
    u8_lut_idx: [u8; 160],
    u16_row_offs: [usize; 160],
    u16_lut_idx: [u8; 160],
    pre_n_act: usize,
    active_blks: [u16; 41],
    active_blk_masks: [u16; 41],
}

impl WGainScratch {
    pub fn new() -> Self {
        Self {
            deg: [0; 640],
            w: [0; 640],
            gains: [0; 641],
            cv: [0; 641],
            max_c: [0; 640],
            best_gain: [0; 640],
            c_star: [0; 640],
            allowed_v: Vec::with_capacity(640),
            uncov_t: Vec::with_capacity(640),
            uncov_arr: [0; 640],
            allowed_arr: [0; 640],
            top: [0; MAX_N],
            top_v: [0; MAX_N],
            w_u16: [0; 640],
            gains_u16: [0; 656],
            lut_lo: [[0; 16]; 160],
            lut_hi: [[0; 16]; 160],
            lut_u8: [[0; 16]; 160],
            active_nibs: [0; 160],
            active_nib_masks: [0; 160],
            active_row_offs: [0; 160],
            nib_is_u16: [false; 160],
            u8_row_offs: [0; 160],
            u8_lut_idx: [0; 160],
            u16_row_offs: [0; 160],
            u16_lut_idx: [0; 160],
            pre_n_act: 0,
            active_blks: [0; 41],
            active_blk_masks: [0; 41],
        }
    }

    #[inline(always)]
    pub fn weights(&self) -> &[u64; 640] {
        &self.w
    }

    #[inline(always)]
    pub fn gains(&self) -> &[u64; 641] {
        &self.gains
    }

    #[inline(always)]
    pub fn weights_u16(&self) -> &[u16; 640] {
        &self.w_u16
    }

    #[inline(always)]
    pub fn gains_u16(&self) -> &[u16; 656] {
        &self.gains_u16
    }
}

impl Default for WGainScratch {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WGainStats {
    pub pruned: bool,
    pub hw_pruned: bool,
    pub deletions: u32,
    pub rounds: u32,
}

#[inline(always)]
fn collect_uncov(ct: &CoverTables, uncov: &BitSet, out: &mut Vec<u16>) {
    out.clear();
    for w in 0..ct.nw {
        let mut bits = uncov.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            out.push(((w << 6) + b) as u16);
        }
    }
}

#[inline(always)]
fn collect_allowed(ct: &CoverTables, forb: &BitSet, out: &mut Vec<u16>) {
    out.clear();
    for v in 1..=ct.half {
        if !forb.test(v) {
            out.push(v as u16);
        }
    }
}

#[inline(always)]
fn compute_top_rem(
    gains: &[u64; 641],
    allowed_v: &[u16],
    rem: usize,
    top: &mut [u64; MAX_N],
    top_v: &mut [u16; MAX_N],
) -> u64 {
    top[..rem].fill(0);
    top_v[..rem].fill(0);
    let mut kth = 0u64;
    for &v16 in allowed_v {
        let g = gains[v16 as usize];
        if g > kth {
            let mut j = rem - 1;
            while j > 0 && top[j - 1] < g {
                top[j] = top[j - 1];
                top_v[j] = top_v[j - 1];
                j -= 1;
            }
            top[j] = g;
            top_v[j] = v16;
            kth = top[rem - 1];
        }
    }
    let mut sum = 0u64;
    for i in 0..rem {
        sum += top[i];
    }
    sum
}

#[inline(always)]
fn dec_deg_for_v(ct: &CoverTables, v: usize, uncov: &BitSet, deg: &mut [u16; 640]) {
    let mv = &ct.masks[v];
    for mw in 0..ct.nw {
        let mut tbits = mv.w[mw] & uncov.w[mw];
        while tbits != 0 {
            let tb = tbits.trailing_zeros() as usize;
            tbits &= tbits - 1;
            deg[(mw << 6) + tb] -= 1;
        }
    }
}

/// Core weighted-gain `(B)/(E)` pruning loop.
///
/// `use_cap2_init` selects whether `IterDual` initializes round 0 with `Cap2` weights
/// (`SCALE / max_{v ∋ t} c_v`) vs `InvDegSq` (`SCALE / deg[t]^2`).
#[inline]
pub fn wgain_prune_with_schedule(
    ct: &CoverTables,
    uncov: &BitSet,
    forb: &mut BitSet,
    rem: usize,
    mode: WGainMode,
    use_cap2_init: bool,
    scratch: &mut WGainScratch,
) -> WGainStats {
    wgain_prune_core(
        ct,
        uncov,
        forb,
        rem,
        mode,
        use_cap2_init,
        false,
        3,
        None,
        None,
        None,
        scratch,
    )
}

/// Incremental-state version of `wgain_prune_with_schedule` using pre-maintained
/// `cv[v] = |masks[v] ∩ uncov|` and `deg[t] = |coverers[t] \ forb|` (updating `deg`
/// in-place whenever `(E)` forbids speeds).
#[inline]
#[allow(clippy::too_many_arguments)]
pub fn wgain_prune_inc(
    ct: &CoverTables,
    uncov: &BitSet,
    forb: &mut BitSet,
    rem: usize,
    mode: WGainMode,
    use_cap2_init: bool,
    hw_weighted: bool,
    cv: &[u16; 641],
    deg: &mut [u16; 640],
    scratch: &mut WGainScratch,
) -> WGainStats {
    wgain_prune_inc_ex(
        ct,
        uncov,
        forb,
        rem,
        mode,
        use_cap2_init,
        hw_weighted,
        3,
        None,
        cv,
        deg,
        scratch,
    )
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub fn wgain_prune_inc_ex(
    ct: &CoverTables,
    uncov: &BitSet,
    forb: &mut BitSet,
    rem: usize,
    mode: WGainMode,
    use_cap2_init: bool,
    hw_weighted: bool,
    max_rounds: u32,
    warm_w: Option<&mut [u64; 640]>,
    cv: &[u16; 641],
    deg: &mut [u16; 640],
    scratch: &mut WGainScratch,
) -> WGainStats {
    wgain_prune_core(
        ct,
        uncov,
        forb,
        rem,
        mode,
        use_cap2_init,
        hw_weighted,
        max_rounds,
        warm_w,
        Some(cv),
        Some(deg),
        scratch,
    )
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn wgain_prune_core(
    ct: &CoverTables,
    uncov: &BitSet,
    forb: &mut BitSet,
    rem: usize,
    mode: WGainMode,
    use_cap2_init: bool,
    hw_weighted: bool,
    max_rounds: u32,
    mut warm_w: Option<&mut [u64; 640]>,
    inc_cv: Option<&[u16; 641]>,
    mut inc_deg: Option<&mut [u16; 640]>,
    scratch: &mut WGainScratch,
) -> WGainStats {
    if uncov.is_zero(ct.nw) {
        return WGainStats::default();
    }
    if rem == 0 {
        return WGainStats {
            pruned: true,
            hw_pruned: false,
            deletions: 0,
            rounds: 1,
        };
    }

    debug_assert!(rem <= MAX_N);
    collect_uncov(ct, uncov, &mut scratch.uncov_t);
    collect_allowed(ct, forb, &mut scratch.allowed_v);

    if scratch.allowed_v.is_empty() {
        return WGainStats {
            pruned: true,
            hw_pruned: false,
            deletions: 0,
            rounds: 1,
        };
    }

    let max_rounds = max_rounds.clamp(1, 32);
    let mut total_deletions = 0u32;
    let mut rounds = 0u32;
    let mut last_sum_w = 0u64;
    let mut last_top_sum = 0u64;

    for round in 0..max_rounds {
        rounds = round + 1;

        // 1. Check/compute live degree deg[t] for each t in uncov_t; prune immediately if deg[t] == 0.
        if let Some(ref deg_ext) = inc_deg {
            for &t16 in &scratch.uncov_t {
                let t = t16 as usize;
                let d = deg_ext[t];
                debug_assert_eq!(
                    d as u32,
                    ct.coverer_bits[t].count_and_not(forb, ct.cov_nw),
                    "incremental deg mismatch in wgain at t={t}"
                );
                if d == 0 {
                    return WGainStats {
                        pruned: true,
                        hw_pruned: false,
                        deletions: total_deletions,
                        rounds,
                    };
                }
                scratch.deg[t] = d;
            }
        } else {
            for &t16 in &scratch.uncov_t {
                let t = t16 as usize;
                let d = ct.coverer_bits[t].count_and_not(forb, ct.cov_nw) as u16;
                if d == 0 {
                    return WGainStats {
                        pruned: true,
                        hw_pruned: false,
                        deletions: total_deletions,
                        rounds,
                    };
                }
                scratch.deg[t] = d;
            }
        }

        // 2. Assign integer weights w[t] and accumulate sum_w.
        let mut sum_w = 0u64;
        let mut gains_incremental = false;
        match mode {
            WGainMode::InvDeg => {
                for &t16 in &scratch.uncov_t {
                    let t = t16 as usize;
                    let wt = SCALE / (scratch.deg[t] as u64);
                    scratch.w[t] = wt;
                    sum_w += wt;
                }
            }
            WGainMode::InvDegSq => {
                for &t16 in &scratch.uncov_t {
                    let t = t16 as usize;
                    let d = scratch.deg[t] as u64;
                    let wt = (SCALE / (d * d)).max(1);
                    scratch.w[t] = wt;
                    sum_w += wt;
                }
            }
            WGainMode::IterDual => {
                if round == 0 {
                    if let Some(ref ww) = warm_w {
                        for &t16 in &scratch.uncov_t {
                            let t = t16 as usize;
                            let d = scratch.deg[t] as u64;
                            let w_init = if ww[t] > 0 {
                                ww[t].clamp(1, MAX_W)
                            } else {
                                (SCALE / (d * d)).max(1)
                            };
                            scratch.w[t] = w_init;
                            sum_w += w_init;
                        }
                    } else if use_cap2_init {
                        let cv_ref: &[u16; 641] = if let Some(ext_cv) = inc_cv {
                            ext_cv
                        } else {
                            for &v16 in &scratch.allowed_v {
                                let v = v16 as usize;
                                let m = &ct.masks[v];
                                let mut c = 0u32;
                                for i in 0..ct.nw {
                                    c += (m.w[i] & uncov.w[i]).count_ones();
                                }
                                scratch.cv[v] = c as u16;
                            }
                            &scratch.cv
                        };
                        for &t16 in &scratch.uncov_t {
                            let t = t16 as usize;
                            let mut mx = 0u16;
                            for &v16 in &ct.coverers[t] {
                                let v = v16 as usize;
                                if !forb.test(v) {
                                    let c = cv_ref[v];
                                    if c > mx {
                                        mx = c;
                                    }
                                }
                            }
                            scratch.max_c[t] = mx;
                            let wt = (SCALE / (mx as u64)).max(1);
                            scratch.w[t] = wt;
                            sum_w += wt;
                        }
                    } else {
                        for &t16 in &scratch.uncov_t {
                            let t = t16 as usize;
                            let d = scratch.deg[t] as u64;
                            let wt = (SCALE / (d * d)).max(1);
                            scratch.w[t] = wt;
                            sum_w += wt;
                        }
                    }
                } else {
                    // Multiplicative dual-slack update: times whose best covering class has
                    // smaller gain than top[0] are bottlenecks -> boost their weight.
                    let top_max = scratch.top[0].max(1);
                    for &t16 in &scratch.uncov_t {
                        let t = t16 as usize;
                        let mut bg = 1u64;
                        for &v16 in &ct.coverers[t] {
                            let v = v16 as usize;
                            if !forb.test(v) {
                                let g = scratch.gains[v];
                                if g > bg {
                                    bg = g;
                                }
                            }
                        }
                        scratch.best_gain[t] = bg;
                        let boosted = ((scratch.w[t].saturating_mul(top_max)) / bg)
                            .clamp(1, MAX_W);
                        scratch.w[t] = boosted;
                        sum_w += boosted;
                    }
                }
            }
            WGainMode::Subgrad | WGainMode::SubgradCap2 => {
                if round == 0 {
                    let cap2 = mode == WGainMode::SubgradCap2 || use_cap2_init;
                    if let Some(ref ww) = warm_w {
                        for &t16 in &scratch.uncov_t {
                            let t = t16 as usize;
                            let d = scratch.deg[t] as u64;
                            let wt = if ww[t] > 0 {
                                ww[t].clamp(1, MAX_W)
                            } else {
                                (SCALE / (d * d)).max(1)
                            };
                            scratch.w[t] = wt;
                            sum_w += wt;
                        }
                    } else if cap2 {
                        let cv_ref: &[u16; 641] = if let Some(ext_cv) = inc_cv {
                            ext_cv
                        } else {
                            for &v16 in &scratch.allowed_v {
                                let v = v16 as usize;
                                let m = &ct.masks[v];
                                let mut c = 0u32;
                                for i in 0..ct.nw {
                                    c += (m.w[i] & uncov.w[i]).count_ones();
                                }
                                scratch.cv[v] = c as u16;
                            }
                            &scratch.cv
                        };
                        for &t16 in &scratch.uncov_t {
                            let t = t16 as usize;
                            let mut mx = 0u16;
                            for &v16 in &ct.coverers[t] {
                                let v = v16 as usize;
                                if !forb.test(v) {
                                    let c = cv_ref[v];
                                    if c > mx {
                                        mx = c;
                                    }
                                }
                            }
                            let wt = (SCALE / (mx.max(1) as u64)).max(1);
                            scratch.w[t] = wt;
                            sum_w += wt;
                        }
                    } else {
                        for &t16 in &scratch.uncov_t {
                            let t = t16 as usize;
                            let d = scratch.deg[t] as u64;
                            let wt = (SCALE / (d * d)).max(1);
                            scratch.w[t] = wt;
                            sum_w += wt;
                        }
                    }
                } else {
                    for &t16 in &scratch.uncov_t {
                        scratch.c_star[t16 as usize] = 0;
                    }
                    for r_idx in 0..rem {
                        let tv = scratch.top_v[r_idx] as usize;
                        if tv > 0 {
                            let mv = &ct.masks[tv];
                            for mw in 0..ct.nw {
                                let mut bits = mv.w[mw] & uncov.w[mw];
                                while bits != 0 {
                                    let b = bits.trailing_zeros() as usize;
                                    bits &= bits - 1;
                                    scratch.c_star[(mw << 6) + b] += 1;
                                }
                            }
                        }
                    }
                    gains_incremental = true;
                    let sh = (1 + (round >> 1)).min(4);
                    for &t16 in &scratch.uncov_t {
                        let t = t16 as usize;
                        let c = scratch.c_star[t];
                        let old_wt = scratch.w[t];
                        if c == 0 {
                            let new_wt = (old_wt + (old_wt >> sh).max(1)).min(MAX_W);
                            let inc = new_wt - old_wt;
                            if inc > 0 {
                                for &v16 in &ct.coverers[t] {
                                    scratch.gains[v16 as usize] += inc;
                                }
                            }
                            scratch.w[t] = new_wt;
                            sum_w += new_wt;
                        } else if c >= 2 {
                            let dec = ((old_wt >> (sh + 1)) * (c as u64 - 1))
                                .min(old_wt.saturating_sub(1));
                            if dec > 0 {
                                for &v16 in &ct.coverers[t] {
                                    scratch.gains[v16 as usize] -= dec;
                                }
                            }
                            let new_wt = old_wt - dec;
                            scratch.w[t] = new_wt;
                            sum_w += new_wt;
                        } else {
                            sum_w += old_wt;
                        }
                    }
                }
            }
        }

        // 3. Accumulate gain[v] = sum_{t in uncov ∩ masks[v]} w[t] in O(sum_t deg_orig(t)).
        if !gains_incremental {
            scratch.gains[..=ct.half].fill(0);
            for &t16 in &scratch.uncov_t {
                let t = t16 as usize;
                let wt = scratch.w[t];
                for &v16 in &ct.coverers[t] {
                    scratch.gains[v16 as usize] += wt;
                }
            }
        }

        // 4. Compute top[0..rem] largest gains over allowed_v and check (B).
        let top_rem_sum = compute_top_rem(
            &scratch.gains,
            &scratch.allowed_v,
            rem,
            &mut scratch.top,
            &mut scratch.top_v,
        );
        if top_rem_sum < sum_w {
            return WGainStats {
                pruned: true,
                hw_pruned: false,
                deletions: total_deletions,
                rounds,
            };
        }
        last_sum_w = sum_w;
        last_top_sum = top_rem_sum;

        // 5. O(1)-per-class (E) sibling deletion:
        //    ub(R \ {v}, rem - 1) <= ub_rem_m1 = sum(top[0..rem - 1]).
        //    If gain[v] < top[rem - 1] and gain[v] + ub_rem_m1 < sum_w, forbid v.
        let kth = scratch.top[rem - 1];
        let ub_rem_m1 = top_rem_sum - kth;
        let mut round_del = 0u32;
        for &v16 in &scratch.allowed_v {
            let v = v16 as usize;
            let g = scratch.gains[v];
            if g < kth && g + ub_rem_m1 < sum_w {
                forb.set(v);
                if let Some(ref mut deg_ext) = inc_deg {
                    dec_deg_for_v(ct, v, uncov, deg_ext);
                }
                round_del += 1;
            }
        }
        total_deletions += round_del;

        if round_del > 0 {
            scratch.allowed_v.retain(|&v16| !forb.test(v16 as usize));
            if scratch.allowed_v.is_empty() {
                return WGainStats {
                    pruned: true,
                    hw_pruned: false,
                    deletions: total_deletions,
                    rounds,
                };
            }
        }

        let should_continue = match mode {
            WGainMode::InvDeg | WGainMode::InvDegSq => {
                round + 1 < max_rounds && round_del > 0
            }
            WGainMode::IterDual => {
                round + 1 < max_rounds
                    && (round_del > 0
                        || (round < 2 && top_rem_sum.saturating_mul(2) <= sum_w.saturating_mul(3)))
            }
            WGainMode::Subgrad | WGainMode::SubgradCap2 => {
                round + 1 < max_rounds
                    && (round_del > 0 || top_rem_sum.saturating_mul(5) <= sum_w.saturating_mul(7))
            }
        };
        if !should_continue {
            break;
        }
    }

    if let Some(ww) = warm_w.as_deref_mut() {
        for &t16 in &scratch.uncov_t {
            let t = t16 as usize;
            ww[t] = scratch.w[t];
        }
    }

    // 6. Optional weighted Hunter–Worsley star overlap tightening + HW-(E) prefix deletion.
    if hw_weighted && rem >= 2 && last_top_sum >= last_sum_w {
        let m = scratch.allowed_v.len();
        if m < rem {
            return WGainStats {
                pruned: true,
                hw_pruned: true,
                deletions: total_deletions,
                rounds,
            };
        }
        let slack = last_top_sum - last_sum_w;
        if m <= 64 && slack <= scratch.top[0] {
            let mut sorted = [(0u64, 0u16); 64];
            for (idx, &v16) in scratch.allowed_v.iter().enumerate() {
                sorted[idx] = (scratch.gains[v16 as usize], v16);
            }
            sorted[..m].sort_unstable_by(|a, b| b.0.cmp(&a.0));
            let mut feasible = false;
            let mut feas_i = 0usize;
            for i in 0..=(m - rem) {
                let (g0, v0_16) = sorted[i];
                if g0 >= last_sum_w {
                    feasible = true;
                    feas_i = i;
                    break;
                }
                if g0 + ((rem as u64 - 1).saturating_mul(sorted[i + 1].0)) < last_sum_w {
                    break;
                }
                let rem_need = last_sum_w - g0;
                let v0 = v0_16 as usize;
                let m0 = &ct.masks[v0];
                let mut top_res = [0u64; MAX_N];
                let mut kth_res = 0u64;
                for j in (i + 1)..m {
                    let (gj, vj16) = sorted[j];
                    if gj <= kth_res {
                        break;
                    }
                    let vj = vj16 as usize;
                    let mv = &ct.masks[vj];
                    let mut ov_w = 0u64;
                    for nw_i in 0..ct.nw {
                        let mut bits = m0.w[nw_i] & mv.w[nw_i] & uncov.w[nw_i];
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            ov_w += scratch.w[(nw_i << 6) + b];
                        }
                    }
                    let rg = gj - ov_w;
                    if rg > kth_res {
                        let mut pos = rem - 2;
                        while pos > 0 && top_res[pos - 1] < rg {
                            top_res[pos] = top_res[pos - 1];
                            pos -= 1;
                        }
                        top_res[pos] = rg;
                        kth_res = top_res[rem - 2];
                    }
                }
                let res_sum: u64 = top_res[..rem - 1].iter().sum();
                if res_sum >= rem_need {
                    feasible = true;
                    feas_i = i;
                    break;
                }
            }
            if !feasible {
                return WGainStats {
                    pruned: true,
                    hw_pruned: true,
                    deletions: total_deletions,
                    rounds,
                };
            }
            // Sound HW-(E) prefix deletion: every sorted[k] with k < feas_i failed residual HW
            // against all sorted[j > k], so none can belong to any valid completion.
            if feas_i > 0 {
                for &(_, vk16) in &sorted[..feas_i] {
                    let vk = vk16 as usize;
                    if !forb.test(vk) {
                        forb.set(vk);
                        if let Some(ref mut deg_ext) = inc_deg {
                            dec_deg_for_v(ct, vk, uncov, deg_ext);
                        }
                        total_deletions += 1;
                    }
                }
            }
        }
    }

    WGainStats {
        pruned: false,
        hw_pruned: false,
        deletions: total_deletions,
        rounds,
    }
}

#[inline]
pub fn wgain_prune(
    ct: &CoverTables,
    uncov: &BitSet,
    forb: &mut BitSet,
    rem: usize,
    mode: WGainMode,
    scratch: &mut WGainScratch,
) -> WGainStats {
    wgain_prune_with_schedule(ct, uncov, forb, rem, mode, false, scratch)
}

#[inline(always)]
pub fn dec_deg_for_v_small<const NW: usize>(
    ct: &CoverTables,
    v: usize,
    uncov: &SmallBitSet<NW>,
    deg: &mut [u16],
) {
    let mv = &ct.masks[v];
    let mut mw = 0;
    while mw < NW {
        let mut tbits = mv.w[mw] & uncov.w[mw];
        while tbits != 0 {
            let tb = tbits.trailing_zeros() as usize;
            tbits &= tbits - 1;
            deg[(mw << 6) + tb] -= 1;
        }
        mw += 1;
    }
}

/// Register-resident `SmallBitSet<NW>` version of `wgain_prune_inc`:
/// zero `Vec` churn, unrolled `0..NW` word loops, fused degree check + weight assignment,
/// and in-place `allowed_arr` compaction on `(E)` deletions.
#[inline]
#[allow(clippy::too_many_arguments)]
pub fn wgain_prune_small<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    allowed_full: &BitSet,
    rem: usize,
    mode: WGainMode,
    use_cap2_init: bool,
    hw_weighted: bool,
    cv: &[u16],
    deg: &mut [u16],
    scratch: &mut WGainScratch,
) -> WGainStats {
    wgain_prune_small_ex::<NW>(
        ct,
        uncov,
        forb,
        allowed_full,
        rem,
        mode,
        use_cap2_init,
        hw_weighted,
        3,
        None,
        cv,
        deg,
        scratch,
    )
}

#[inline]
#[allow(dead_code)]
fn eval_gains_pattab_scalar(
    mask_nibs: &[u8],
    n_v_pad: usize,
    active_nibs: &[u16],
    lut_lo: &[[u8; 16]],
    lut_hi: &[[u8; 16]],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    gains_u16: &mut [u16; 656],
) {
    for (bi, &blk) in active_blks.iter().enumerate() {
        let base = (blk as usize) << 4;
        let avail16 = active_blk_masks[bi];
        let mut acc = [0u16; 16];
        for (a, &nb16) in active_nibs.iter().enumerate() {
            let row = &mask_nibs[(nb16 as usize) * n_v_pad + base..(nb16 as usize) * n_v_pad + base + 16];
            let lo = &lut_lo[a];
            let hi = &lut_hi[a];
            for r in 0..16 {
                let idx = row[r] as usize;
                acc[r] = acc[r].wrapping_add(((hi[idx] as u16) << 8) | (lo[idx] as u16));
            }
        }
        for r in 0..16 {
            gains_u16[base + r] = if ((avail16 >> r) & 1) != 0 { acc[r] } else { 0 };
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline]
unsafe fn eval_gains_pattab_neon(
    mask_nibs: &[u8],
    n_v_pad: usize,
    active_nibs: &[u16],
    lut_lo: &[[u8; 16]],
    lut_hi: &[[u8; 16]],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    gains_u16: &mut [u16; 656],
) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let n_act = active_nibs.len();
        let mut row_offs = [0usize; 160];
        for a in 0..n_act {
            *row_offs.get_unchecked_mut(a) = (*active_nibs.get_unchecked(a) as usize) * n_v_pad;
        }
        let nb = active_blks.len();
        let mask_ptr = mask_nibs.as_ptr();
        let out_ptr = gains_u16.as_mut_ptr();
        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
        let mut bi = 0usize;
        while bi + 3 < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let base1 = (*active_blks.get_unchecked(bi + 1) as usize) << 4;
            let base2 = (*active_blks.get_unchecked(bi + 2) as usize) << 4;
            let base3 = (*active_blks.get_unchecked(bi + 3) as usize) << 4;
            let mut acc0_lo = vdupq_n_u16(0);
            let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0);
            let mut acc1_hi = vdupq_n_u16(0);
            let mut acc2_lo = vdupq_n_u16(0);
            let mut acc2_hi = vdupq_n_u16(0);
            let mut acc3_lo = vdupq_n_u16(0);
            let mut acc3_hi = vdupq_n_u16(0);
            for a in 0..n_act {
                let tlo = vld1q_u8(lut_lo.get_unchecked(a).as_ptr());
                let thi = vld1q_u8(lut_hi.get_unchecked(a).as_ptr());
                let row = mask_ptr.add(*row_offs.get_unchecked(a));
                let idx0 = vld1q_u8(row.add(base0));
                let idx1 = vld1q_u8(row.add(base1));
                let idx2 = vld1q_u8(row.add(base2));
                let idx3 = vld1q_u8(row.add(base3));
                let lo0 = vqtbl1q_u8(tlo, idx0);
                let hi0 = vqtbl1q_u8(thi, idx0);
                let lo1 = vqtbl1q_u8(tlo, idx1);
                let hi1 = vqtbl1q_u8(thi, idx1);
                let lo2 = vqtbl1q_u8(tlo, idx2);
                let hi2 = vqtbl1q_u8(thi, idx2);
                let lo3 = vqtbl1q_u8(tlo, idx3);
                let hi3 = vqtbl1q_u8(thi, idx3);
                acc0_lo = vaddq_u16(acc0_lo, vreinterpretq_u16_u8(vzip1q_u8(lo0, hi0)));
                acc0_hi = vaddq_u16(acc0_hi, vreinterpretq_u16_u8(vzip2q_u8(lo0, hi0)));
                acc1_lo = vaddq_u16(acc1_lo, vreinterpretq_u16_u8(vzip1q_u8(lo1, hi1)));
                acc1_hi = vaddq_u16(acc1_hi, vreinterpretq_u16_u8(vzip2q_u8(lo1, hi1)));
                acc2_lo = vaddq_u16(acc2_lo, vreinterpretq_u16_u8(vzip1q_u8(lo2, hi2)));
                acc2_hi = vaddq_u16(acc2_hi, vreinterpretq_u16_u8(vzip2q_u8(lo2, hi2)));
                acc3_lo = vaddq_u16(acc3_lo, vreinterpretq_u16_u8(vzip1q_u8(lo3, hi3)));
                acc3_hi = vaddq_u16(acc3_hi, vreinterpretq_u16_u8(vzip2q_u8(lo3, hi3)));
            }
            let a0 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi));
            let a1 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 1));
            let a2 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 2));
            let a3 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 3));
            vst1q_u16(out_ptr.add(base0), vandq_u16(acc0_lo, vtstq_u16(a0, v_pow_lo)));
            vst1q_u16(out_ptr.add(base0 + 8), vandq_u16(acc0_hi, vtstq_u16(a0, v_pow_hi)));
            vst1q_u16(out_ptr.add(base1), vandq_u16(acc1_lo, vtstq_u16(a1, v_pow_lo)));
            vst1q_u16(out_ptr.add(base1 + 8), vandq_u16(acc1_hi, vtstq_u16(a1, v_pow_hi)));
            vst1q_u16(out_ptr.add(base2), vandq_u16(acc2_lo, vtstq_u16(a2, v_pow_lo)));
            vst1q_u16(out_ptr.add(base2 + 8), vandq_u16(acc2_hi, vtstq_u16(a2, v_pow_hi)));
            vst1q_u16(out_ptr.add(base3), vandq_u16(acc3_lo, vtstq_u16(a3, v_pow_lo)));
            vst1q_u16(out_ptr.add(base3 + 8), vandq_u16(acc3_hi, vtstq_u16(a3, v_pow_hi)));
            bi += 4;
        }
        while bi + 1 < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let base1 = (*active_blks.get_unchecked(bi + 1) as usize) << 4;
            let mut acc0_lo = vdupq_n_u16(0);
            let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0);
            let mut acc1_hi = vdupq_n_u16(0);
            for a in 0..n_act {
                let tlo = vld1q_u8(lut_lo.get_unchecked(a).as_ptr());
                let thi = vld1q_u8(lut_hi.get_unchecked(a).as_ptr());
                let row = mask_ptr.add(*row_offs.get_unchecked(a));
                let idx0 = vld1q_u8(row.add(base0));
                let idx1 = vld1q_u8(row.add(base1));
                let lo0 = vqtbl1q_u8(tlo, idx0);
                let hi0 = vqtbl1q_u8(thi, idx0);
                let lo1 = vqtbl1q_u8(tlo, idx1);
                let hi1 = vqtbl1q_u8(thi, idx1);
                acc0_lo = vaddq_u16(acc0_lo, vreinterpretq_u16_u8(vzip1q_u8(lo0, hi0)));
                acc0_hi = vaddq_u16(acc0_hi, vreinterpretq_u16_u8(vzip2q_u8(lo0, hi0)));
                acc1_lo = vaddq_u16(acc1_lo, vreinterpretq_u16_u8(vzip1q_u8(lo1, hi1)));
                acc1_hi = vaddq_u16(acc1_hi, vreinterpretq_u16_u8(vzip2q_u8(lo1, hi1)));
            }
            let a0 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi));
            let a1 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 1));
            vst1q_u16(out_ptr.add(base0), vandq_u16(acc0_lo, vtstq_u16(a0, v_pow_lo)));
            vst1q_u16(out_ptr.add(base0 + 8), vandq_u16(acc0_hi, vtstq_u16(a0, v_pow_hi)));
            vst1q_u16(out_ptr.add(base1), vandq_u16(acc1_lo, vtstq_u16(a1, v_pow_lo)));
            vst1q_u16(out_ptr.add(base1 + 8), vandq_u16(acc1_hi, vtstq_u16(a1, v_pow_hi)));
            bi += 2;
        }
        if bi < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let mut acc0_lo = vdupq_n_u16(0);
            let mut acc0_hi = vdupq_n_u16(0);
            for a in 0..n_act {
                let tlo = vld1q_u8(lut_lo.get_unchecked(a).as_ptr());
                let thi = vld1q_u8(lut_hi.get_unchecked(a).as_ptr());
                let row = mask_ptr.add(*row_offs.get_unchecked(a));
                let idx0 = vld1q_u8(row.add(base0));
                let lo0 = vqtbl1q_u8(tlo, idx0);
                let hi0 = vqtbl1q_u8(thi, idx0);
                acc0_lo = vaddq_u16(acc0_lo, vreinterpretq_u16_u8(vzip1q_u8(lo0, hi0)));
                acc0_hi = vaddq_u16(acc0_hi, vreinterpretq_u16_u8(vzip2q_u8(lo0, hi0)));
            }
            let a0 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi));
            vst1q_u16(out_ptr.add(base0), vandq_u16(acc0_lo, vtstq_u16(a0, v_pow_lo)));
            vst1q_u16(out_ptr.add(base0 + 8), vandq_u16(acc0_hi, vtstq_u16(a0, v_pow_hi)));
        }
    }
}

#[inline]
fn eval_gains_pattab(
    mask_nibs: &[u8],
    n_v_pad: usize,
    active_nibs: &[u16],
    lut_lo: &[[u8; 16]],
    lut_hi: &[[u8; 16]],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    gains_u16: &mut [u16; 656],
) {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    unsafe {
        eval_gains_pattab_neon(
            mask_nibs,
            n_v_pad,
            active_nibs,
            lut_lo,
            lut_hi,
            active_blks,
            active_blk_masks,
            gains_u16,
        );
    }
    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    {
        eval_gains_pattab_scalar(
            mask_nibs,
            n_v_pad,
            active_nibs,
            lut_lo,
            lut_hi,
            active_blks,
            active_blk_masks,
            gains_u16,
        );
    }
}

#[inline]
#[allow(dead_code)]
fn eval_gains_pattab_u8_scalar(
    mask_nibs: &[u8],
    n_v_pad: usize,
    active_nibs: &[u16],
    lut_u8: &[[u8; 16]],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    gains_u16: &mut [u16; 656],
) {
    for (bi, &blk) in active_blks.iter().enumerate() {
        let base = (blk as usize) << 4;
        let avail16 = active_blk_masks[bi];
        let mut acc = [0u16; 16];
        for (a, &nb16) in active_nibs.iter().enumerate() {
            let row = &mask_nibs[(nb16 as usize) * n_v_pad + base..(nb16 as usize) * n_v_pad + base + 16];
            let lut = &lut_u8[a];
            for r in 0..16 {
                acc[r] = acc[r].wrapping_add(lut[row[r] as usize] as u16);
            }
        }
        for r in 0..16 {
            gains_u16[base + r] = if ((avail16 >> r) & 1) != 0 { acc[r] } else { 0 };
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline]
unsafe fn eval_gains_pattab_u8_neon(
    mask_nibs: &[u8],
    n_v_pad: usize,
    active_nibs: &[u16],
    lut_u8: &[[u8; 16]],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    gains_u16: &mut [u16; 656],
) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let n_act = active_nibs.len();
        let mut row_offs = [0usize; 160];
        for a in 0..n_act {
            *row_offs.get_unchecked_mut(a) = (*active_nibs.get_unchecked(a) as usize) * n_v_pad;
        }
        let nb = active_blks.len();
        let mask_ptr = mask_nibs.as_ptr();
        let out_ptr = gains_u16.as_mut_ptr();
        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
        let mut bi = 0usize;
        while bi + 3 < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let base1 = (*active_blks.get_unchecked(bi + 1) as usize) << 4;
            let base2 = (*active_blks.get_unchecked(bi + 2) as usize) << 4;
            let base3 = (*active_blks.get_unchecked(bi + 3) as usize) << 4;
            let mut acc0_lo = vdupq_n_u16(0);
            let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0);
            let mut acc1_hi = vdupq_n_u16(0);
            let mut acc2_lo = vdupq_n_u16(0);
            let mut acc2_hi = vdupq_n_u16(0);
            let mut acc3_lo = vdupq_n_u16(0);
            let mut acc3_hi = vdupq_n_u16(0);
            for a in 0..n_act {
                let tlut = vld1q_u8(lut_u8.get_unchecked(a).as_ptr());
                let row = mask_ptr.add(*row_offs.get_unchecked(a));
                let idx0 = vld1q_u8(row.add(base0));
                let idx1 = vld1q_u8(row.add(base1));
                let idx2 = vld1q_u8(row.add(base2));
                let idx3 = vld1q_u8(row.add(base3));
                let g0 = vqtbl1q_u8(tlut, idx0);
                let g1 = vqtbl1q_u8(tlut, idx1);
                let g2 = vqtbl1q_u8(tlut, idx2);
                let g3 = vqtbl1q_u8(tlut, idx3);
                acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(g0));
                acc0_hi = vaddw_high_u8(acc0_hi, g0);
                acc1_lo = vaddw_u8(acc1_lo, vget_low_u8(g1));
                acc1_hi = vaddw_high_u8(acc1_hi, g1);
                acc2_lo = vaddw_u8(acc2_lo, vget_low_u8(g2));
                acc2_hi = vaddw_high_u8(acc2_hi, g2);
                acc3_lo = vaddw_u8(acc3_lo, vget_low_u8(g3));
                acc3_hi = vaddw_high_u8(acc3_hi, g3);
            }
            let a0 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi));
            let a1 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 1));
            let a2 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 2));
            let a3 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 3));
            vst1q_u16(out_ptr.add(base0), vandq_u16(acc0_lo, vtstq_u16(a0, v_pow_lo)));
            vst1q_u16(out_ptr.add(base0 + 8), vandq_u16(acc0_hi, vtstq_u16(a0, v_pow_hi)));
            vst1q_u16(out_ptr.add(base1), vandq_u16(acc1_lo, vtstq_u16(a1, v_pow_lo)));
            vst1q_u16(out_ptr.add(base1 + 8), vandq_u16(acc1_hi, vtstq_u16(a1, v_pow_hi)));
            vst1q_u16(out_ptr.add(base2), vandq_u16(acc2_lo, vtstq_u16(a2, v_pow_lo)));
            vst1q_u16(out_ptr.add(base2 + 8), vandq_u16(acc2_hi, vtstq_u16(a2, v_pow_hi)));
            vst1q_u16(out_ptr.add(base3), vandq_u16(acc3_lo, vtstq_u16(a3, v_pow_lo)));
            vst1q_u16(out_ptr.add(base3 + 8), vandq_u16(acc3_hi, vtstq_u16(a3, v_pow_hi)));
            bi += 4;
        }
        while bi + 1 < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let base1 = (*active_blks.get_unchecked(bi + 1) as usize) << 4;
            let mut acc0_lo = vdupq_n_u16(0);
            let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0);
            let mut acc1_hi = vdupq_n_u16(0);
            for a in 0..n_act {
                let tlut = vld1q_u8(lut_u8.get_unchecked(a).as_ptr());
                let row = mask_ptr.add(*row_offs.get_unchecked(a));
                let idx0 = vld1q_u8(row.add(base0));
                let idx1 = vld1q_u8(row.add(base1));
                let g0 = vqtbl1q_u8(tlut, idx0);
                let g1 = vqtbl1q_u8(tlut, idx1);
                acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(g0));
                acc0_hi = vaddw_high_u8(acc0_hi, g0);
                acc1_lo = vaddw_u8(acc1_lo, vget_low_u8(g1));
                acc1_hi = vaddw_high_u8(acc1_hi, g1);
            }
            let a0 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi));
            let a1 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 1));
            vst1q_u16(out_ptr.add(base0), vandq_u16(acc0_lo, vtstq_u16(a0, v_pow_lo)));
            vst1q_u16(out_ptr.add(base0 + 8), vandq_u16(acc0_hi, vtstq_u16(a0, v_pow_hi)));
            vst1q_u16(out_ptr.add(base1), vandq_u16(acc1_lo, vtstq_u16(a1, v_pow_lo)));
            vst1q_u16(out_ptr.add(base1 + 8), vandq_u16(acc1_hi, vtstq_u16(a1, v_pow_hi)));
            bi += 2;
        }
        if bi < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let mut acc0_lo = vdupq_n_u16(0);
            let mut acc0_hi = vdupq_n_u16(0);
            for a in 0..n_act {
                let tlut = vld1q_u8(lut_u8.get_unchecked(a).as_ptr());
                let row = mask_ptr.add(*row_offs.get_unchecked(a));
                let idx0 = vld1q_u8(row.add(base0));
                let g0 = vqtbl1q_u8(tlut, idx0);
                acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(g0));
                acc0_hi = vaddw_high_u8(acc0_hi, g0);
            }
            let a0 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi));
            vst1q_u16(out_ptr.add(base0), vandq_u16(acc0_lo, vtstq_u16(a0, v_pow_lo)));
            vst1q_u16(out_ptr.add(base0 + 8), vandq_u16(acc0_hi, vtstq_u16(a0, v_pow_hi)));
        }
    }
}

#[inline]
fn eval_gains_pattab_u8(
    mask_nibs: &[u8],
    n_v_pad: usize,
    active_nibs: &[u16],
    lut_u8: &[[u8; 16]],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    gains_u16: &mut [u16; 656],
) {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    unsafe {
        eval_gains_pattab_u8_neon(
            mask_nibs,
            n_v_pad,
            active_nibs,
            lut_u8,
            active_blks,
            active_blk_masks,
            gains_u16,
        );
    }
    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    {
        eval_gains_pattab_u8_scalar(
            mask_nibs,
            n_v_pad,
            active_nibs,
            lut_u8,
            active_blks,
            active_blk_masks,
            gains_u16,
        );
    }
}

#[inline]
fn has_clique_lb(cand: u32, need: u32, adj: &[u32; 32], budget: &mut u32) -> Option<bool> {
    if need == 0 {
        return Some(true);
    }
    if cand.count_ones() < need {
        return Some(false);
    }
    if need == 1 {
        return Some(cand != 0);
    }
    if need == 2 {
        let mut rem = cand;
        while rem != 0 {
            let v = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            if (adj[v] & cand) != 0 {
                return Some(true);
            }
        }
        return Some(false);
    }
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    let v = cand.trailing_zeros() as usize;
    if has_clique_lb(cand & adj[v], need - 1, adj, budget)? {
        return Some(true);
    }
    has_clique_lb(cand & !(1u32 << v), need, adj, budget)
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn ovlcore_prune_small<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    uncov_arr: &[u16],
    forb: &mut SmallBitSet<NW>,
    deg: &mut [u16],
    rem: usize,
    sum_w: u64,
    top_sum: u64,
    top0: u64,
    allowed_arr: &[u16],
    gains_fn: impl Fn(usize) -> u64,
    w_fn: impl Fn(usize) -> u64,
) -> (bool, u32) {
    let m = allowed_arr.len();
    if rem < 2 || m < 2 || m > 32 || top_sum < sum_w || (top_sum - sum_w) > top0 {
        return (false, 0);
    }
    let mut sorted = [(0u64, 0u16); 32];
    for (idx, &v16) in allowed_arr.iter().enumerate() {
        sorted[idx] = (gains_fn(v16 as usize), v16);
    }
    sorted[..m].sort_unstable_by(|a, b| b.0.cmp(&a.0));

    let mut lb = usize::MAX;
    let mut pfx = 0u64;
    for i in 0..m {
        pfx += sorted[i].0;
        if pfx >= sum_w {
            lb = i + 1;
            break;
        }
    }
    if lb > rem || lb > m {
        return (true, 0);
    }
    if lb <= 1 {
        return (false, 0);
    }

    let q_eff = m.min(rem);
    let p_rem2 = q_eff - 2;
    let s0: u64 = sorted[..p_rem2].iter().map(|x| x.0).sum();
    let g_p = if p_rem2 < m { sorted[p_rem2].0 } else { 0 };
    let g_p1 = if p_rem2 + 1 < m { sorted[p_rem2 + 1].0 } else { 0 };

    let mut adj = [0u32; 32];
    for i in 0..(m - 1) {
        let (gi, vi16) = sorted[i];
        let vi = vi16 as usize;
        let mi = &ct.masks[vi];
        let mut mi_uncov = [0u64; NW];
        let mut wi = 0;
        while wi < NW {
            mi_uncov[wi] = mi.w[wi] & uncov.w[wi];
            wi += 1;
        }
        for j in (i + 1)..m {
            let (gj, vj16) = sorted[j];
            let top_rem2 = if i >= p_rem2 {
                s0
            } else if j > p_rem2 {
                s0 - gi + g_p
            } else if j == p_rem2 {
                s0 - gi + g_p1
            } else {
                s0 - gi - gj + g_p + g_p1
            };
            let compat = if gi + top_rem2 >= sum_w {
                true
            } else {
                let mv = &ct.masks[vj16 as usize];
                let mut ov_w = 0u64;
                let mut wj = 0;
                while wj < NW {
                    let mut bits = mi_uncov[wj] & mv.w[wj];
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        ov_w += w_fn((wj << 6) + b);
                    }
                    wj += 1;
                }
                gi + gj + top_rem2 >= sum_w + ov_w
            };
            if compat {
                adj[i] |= 1u32 << j;
                adj[j] |= 1u32 << i;
            }
        }
    }

    let init_alive = if m == 32 { u32::MAX } else { (1u32 << m) - 1 };
    let mut alive = init_alive;
    let need_deg = (lb - 1) as u32;
    loop {
        let mut rem_mask = alive;
        let mut changed = false;
        while rem_mask != 0 {
            let i = rem_mask.trailing_zeros() as usize;
            rem_mask &= rem_mask - 1;
            if (adj[i] & alive).count_ones() < need_deg {
                alive &= !(1u32 << i);
                changed = true;
            }
        }
        if alive.count_ones() < lb as u32 {
            return (true, 0);
        }
        if !changed {
            break;
        }
    }

    let mut is_complete = true;
    let mut chk = alive;
    while chk != 0 {
        let i = chk.trailing_zeros() as usize;
        chk &= chk - 1;
        if (adj[i] & alive) != (alive ^ (1u32 << i)) {
            is_complete = false;
            break;
        }
    }
    if !is_complete {
        let mut budget = 256u32;
        if has_clique_lb(alive, lb as u32, &adj, &mut budget) == Some(false) {
            return (true, 0);
        }
    }

    let mut peeled = init_alive & !alive;
    let mut dels = 0u32;
    while peeled != 0 {
        let i = peeled.trailing_zeros() as usize;
        peeled &= peeled - 1;
        let vk = sorted[i].1 as usize;
        if !forb.test(vk) {
            forb.set(vk);
            dec_deg_for_v_small::<NW>(ct, vk, uncov, deg);
            dels += 1;
        }
    }
    if dels > 0 {
        if m - (dels as usize) < rem {
            return (true, dels);
        }
        for &t16 in uncov_arr {
            if deg[t16 as usize] == 0 {
                return (true, dels);
            }
        }
    }
    (false, dels)
}

#[inline(always)]
fn build_nib_lut(w0: u16, w1: u16, w2: u16, w3: u16, lo: &mut [u8; 16], hi: &mut [u8; 16]) {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    unsafe {
        use std::arch::aarch64::*;
        let w01 = w0 + w1;
        let v_base: [u16; 8] = [0, w0, w1, w01, w2, w0 + w2, w1 + w2, w01 + w2];
        let v_lo = vld1q_u16(v_base.as_ptr());
        let v_hi = vaddq_u16(v_lo, vdupq_n_u16(w3));
        let b_lo = vreinterpretq_u8_u16(v_lo);
        let b_hi = vreinterpretq_u8_u16(v_hi);
        vst1q_u8(lo.as_mut_ptr(), vuzp1q_u8(b_lo, b_hi));
        vst1q_u8(hi.as_mut_ptr(), vuzp2q_u8(b_lo, b_hi));
    }
    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    {
        let w01 = w0 + w1;
        let w23 = w2 + w3;
        let vals: [u16; 16] = [
            0,
            w0,
            w1,
            w01,
            w2,
            w0 + w2,
            w1 + w2,
            w01 + w2,
            w3,
            w0 + w3,
            w1 + w3,
            w01 + w3,
            w23,
            w0 + w23,
            w1 + w23,
            w01 + w23,
        ];
        for p in 0..16 {
            lo[p] = vals[p] as u8;
            hi[p] = (vals[p] >> 8) as u8;
        }
    }
}

#[inline(always)]
fn build_nib_lut_u8(w0: u8, w1: u8, w2: u8, w3: u8, dst: &mut [u8; 16]) {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    unsafe {
        use std::arch::aarch64::*;
        let w01 = w0.wrapping_add(w1);
        let base: [u8; 8] = [
            0,
            w0,
            w1,
            w01,
            w2,
            w0.wrapping_add(w2),
            w1.wrapping_add(w2),
            w01.wrapping_add(w2),
        ];
        let v_lo = vld1_u8(base.as_ptr());
        let v_hi = vadd_u8(v_lo, vdup_n_u8(w3));
        vst1q_u8(dst.as_mut_ptr(), vcombine_u8(v_lo, v_hi));
    }
    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    {
        let w01 = w0.wrapping_add(w1);
        let w23 = w2.wrapping_add(w3);
        let vals: [u8; 16] = [
            0,
            w0,
            w1,
            w01,
            w2,
            w0.wrapping_add(w2),
            w1.wrapping_add(w2),
            w01.wrapping_add(w2),
            w3,
            w0.wrapping_add(w3),
            w1.wrapping_add(w3),
            w01.wrapping_add(w3),
            w23,
            w0.wrapping_add(w23),
            w1.wrapping_add(w23),
            w01.wrapping_add(w23),
        ];
        *dst = vals;
    }
}

#[inline(always)]
fn build_nib_lut_auto(
    w0: u16,
    w1: u16,
    w2: u16,
    w3: u16,
    lo: &mut [u8; 16],
    hi: &mut [u8; 16],
) -> bool {
    if (w0 as u32) + (w1 as u32) + (w2 as u32) + (w3 as u32) <= 255 {
        build_nib_lut_u8(w0 as u8, w1 as u8, w2 as u8, w3 as u8, lo);
        false
    } else {
        build_nib_lut(w0, w1, w2, w3, lo, hi);
        true
    }
}

#[inline]
#[allow(dead_code, clippy::too_many_arguments)]
fn eval_gains_pattab_split_scalar(
    mask_nibs: &[u8],
    u8_row_offs: &[usize],
    u8_lut_idx: &[u8],
    u16_row_offs: &[usize],
    u16_lut_idx: &[u8],
    lut_lo: &[[u8; 16]],
    lut_hi: &[[u8; 16]],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    gains_u16: &mut [u16; 656],
) {
    let n_u8 = u8_row_offs.len();
    let n_u16 = u16_row_offs.len();
    for (bi, &blk) in active_blks.iter().enumerate() {
        let base = (blk as usize) << 4;
        let avail16 = active_blk_masks[bi];
        let mut acc = [0u16; 16];
        for i in 0..n_u8 {
            let roff = u8_row_offs[i] + base;
            let row = &mask_nibs[roff..roff + 16];
            let lut = &lut_lo[u8_lut_idx[i] as usize];
            for r in 0..16 {
                acc[r] = acc[r].wrapping_add(lut[row[r] as usize] as u16);
            }
        }
        for i in 0..n_u16 {
            let roff = u16_row_offs[i] + base;
            let row = &mask_nibs[roff..roff + 16];
            let a = u16_lut_idx[i] as usize;
            let lo = &lut_lo[a];
            let hi = &lut_hi[a];
            for r in 0..16 {
                let idx = row[r] as usize;
                acc[r] = acc[r].wrapping_add(((hi[idx] as u16) << 8) | (lo[idx] as u16));
            }
        }
        for r in 0..16 {
            gains_u16[base + r] = if ((avail16 >> r) & 1) != 0 { acc[r] } else { 0 };
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline]
#[allow(clippy::too_many_arguments)]
unsafe fn eval_gains_pattab_split_neon(
    mask_nibs: &[u8],
    u8_row_offs: &[usize],
    u8_lut_idx: &[u8],
    u16_row_offs: &[usize],
    u16_lut_idx: &[u8],
    lut_lo: &[[u8; 16]],
    lut_hi: &[[u8; 16]],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    gains_u16: &mut [u16; 656],
) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let n_u8 = u8_row_offs.len();
        let n_u16 = u16_row_offs.len();
        let nb = active_blks.len();
        let mask_ptr = mask_nibs.as_ptr();
        let out_ptr = gains_u16.as_mut_ptr();
        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
        let mut bi = 0usize;
        while bi + 5 < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let base1 = (*active_blks.get_unchecked(bi + 1) as usize) << 4;
            let base2 = (*active_blks.get_unchecked(bi + 2) as usize) << 4;
            let base3 = (*active_blks.get_unchecked(bi + 3) as usize) << 4;
            let base4 = (*active_blks.get_unchecked(bi + 4) as usize) << 4;
            let base5 = (*active_blks.get_unchecked(bi + 5) as usize) << 4;
            let mut acc0_lo = vdupq_n_u16(0);
            let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0);
            let mut acc1_hi = vdupq_n_u16(0);
            let mut acc2_lo = vdupq_n_u16(0);
            let mut acc2_hi = vdupq_n_u16(0);
            let mut acc3_lo = vdupq_n_u16(0);
            let mut acc3_hi = vdupq_n_u16(0);
            let mut acc4_lo = vdupq_n_u16(0);
            let mut acc4_hi = vdupq_n_u16(0);
            let mut acc5_lo = vdupq_n_u16(0);
            let mut acc5_hi = vdupq_n_u16(0);
            for i in 0..n_u8 {
                let tlut = vld1q_u8(lut_lo.get_unchecked(*u8_lut_idx.get_unchecked(i) as usize).as_ptr());
                let row = mask_ptr.add(*u8_row_offs.get_unchecked(i));
                let idx0 = vld1q_u8(row.add(base0));
                let idx1 = vld1q_u8(row.add(base1));
                let idx2 = vld1q_u8(row.add(base2));
                let idx3 = vld1q_u8(row.add(base3));
                let idx4 = vld1q_u8(row.add(base4));
                let idx5 = vld1q_u8(row.add(base5));
                let g0 = vqtbl1q_u8(tlut, idx0);
                let g1 = vqtbl1q_u8(tlut, idx1);
                let g2 = vqtbl1q_u8(tlut, idx2);
                let g3 = vqtbl1q_u8(tlut, idx3);
                let g4 = vqtbl1q_u8(tlut, idx4);
                let g5 = vqtbl1q_u8(tlut, idx5);
                acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(g0));
                acc0_hi = vaddw_high_u8(acc0_hi, g0);
                acc1_lo = vaddw_u8(acc1_lo, vget_low_u8(g1));
                acc1_hi = vaddw_high_u8(acc1_hi, g1);
                acc2_lo = vaddw_u8(acc2_lo, vget_low_u8(g2));
                acc2_hi = vaddw_high_u8(acc2_hi, g2);
                acc3_lo = vaddw_u8(acc3_lo, vget_low_u8(g3));
                acc3_hi = vaddw_high_u8(acc3_hi, g3);
                acc4_lo = vaddw_u8(acc4_lo, vget_low_u8(g4));
                acc4_hi = vaddw_high_u8(acc4_hi, g4);
                acc5_lo = vaddw_u8(acc5_lo, vget_low_u8(g5));
                acc5_hi = vaddw_high_u8(acc5_hi, g5);
            }
            if n_u16 > 0 {
                for i in 0..n_u16 {
                    let a = *u16_lut_idx.get_unchecked(i) as usize;
                    let tlo = vld1q_u8(lut_lo.get_unchecked(a).as_ptr());
                    let thi = vld1q_u8(lut_hi.get_unchecked(a).as_ptr());
                    let row = mask_ptr.add(*u16_row_offs.get_unchecked(i));
                    let idx0 = vld1q_u8(row.add(base0));
                    let idx1 = vld1q_u8(row.add(base1));
                    let idx2 = vld1q_u8(row.add(base2));
                    let lo0 = vqtbl1q_u8(tlo, idx0);
                    let hi0 = vqtbl1q_u8(thi, idx0);
                    let lo1 = vqtbl1q_u8(tlo, idx1);
                    let hi1 = vqtbl1q_u8(thi, idx1);
                    let lo2 = vqtbl1q_u8(tlo, idx2);
                    let hi2 = vqtbl1q_u8(thi, idx2);
                    acc0_lo = vaddq_u16(acc0_lo, vreinterpretq_u16_u8(vzip1q_u8(lo0, hi0)));
                    acc0_hi = vaddq_u16(acc0_hi, vreinterpretq_u16_u8(vzip2q_u8(lo0, hi0)));
                    acc1_lo = vaddq_u16(acc1_lo, vreinterpretq_u16_u8(vzip1q_u8(lo1, hi1)));
                    acc1_hi = vaddq_u16(acc1_hi, vreinterpretq_u16_u8(vzip2q_u8(lo1, hi1)));
                    acc2_lo = vaddq_u16(acc2_lo, vreinterpretq_u16_u8(vzip1q_u8(lo2, hi2)));
                    acc2_hi = vaddq_u16(acc2_hi, vreinterpretq_u16_u8(vzip2q_u8(lo2, hi2)));
                    let idx3 = vld1q_u8(row.add(base3));
                    let idx4 = vld1q_u8(row.add(base4));
                    let idx5 = vld1q_u8(row.add(base5));
                    let lo3 = vqtbl1q_u8(tlo, idx3);
                    let hi3 = vqtbl1q_u8(thi, idx3);
                    let lo4 = vqtbl1q_u8(tlo, idx4);
                    let hi4 = vqtbl1q_u8(thi, idx4);
                    let lo5 = vqtbl1q_u8(tlo, idx5);
                    let hi5 = vqtbl1q_u8(thi, idx5);
                    acc3_lo = vaddq_u16(acc3_lo, vreinterpretq_u16_u8(vzip1q_u8(lo3, hi3)));
                    acc3_hi = vaddq_u16(acc3_hi, vreinterpretq_u16_u8(vzip2q_u8(lo3, hi3)));
                    acc4_lo = vaddq_u16(acc4_lo, vreinterpretq_u16_u8(vzip1q_u8(lo4, hi4)));
                    acc4_hi = vaddq_u16(acc4_hi, vreinterpretq_u16_u8(vzip2q_u8(lo4, hi4)));
                    acc5_lo = vaddq_u16(acc5_lo, vreinterpretq_u16_u8(vzip1q_u8(lo5, hi5)));
                    acc5_hi = vaddq_u16(acc5_hi, vreinterpretq_u16_u8(vzip2q_u8(lo5, hi5)));
                }
            }
            let a0 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi));
            let a1 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 1));
            let a2 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 2));
            let a3 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 3));
            let a4 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 4));
            let a5 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 5));
            vst1q_u16(out_ptr.add(base0), vandq_u16(acc0_lo, vtstq_u16(a0, v_pow_lo)));
            vst1q_u16(out_ptr.add(base0 + 8), vandq_u16(acc0_hi, vtstq_u16(a0, v_pow_hi)));
            vst1q_u16(out_ptr.add(base1), vandq_u16(acc1_lo, vtstq_u16(a1, v_pow_lo)));
            vst1q_u16(out_ptr.add(base1 + 8), vandq_u16(acc1_hi, vtstq_u16(a1, v_pow_hi)));
            vst1q_u16(out_ptr.add(base2), vandq_u16(acc2_lo, vtstq_u16(a2, v_pow_lo)));
            vst1q_u16(out_ptr.add(base2 + 8), vandq_u16(acc2_hi, vtstq_u16(a2, v_pow_hi)));
            vst1q_u16(out_ptr.add(base3), vandq_u16(acc3_lo, vtstq_u16(a3, v_pow_lo)));
            vst1q_u16(out_ptr.add(base3 + 8), vandq_u16(acc3_hi, vtstq_u16(a3, v_pow_hi)));
            vst1q_u16(out_ptr.add(base4), vandq_u16(acc4_lo, vtstq_u16(a4, v_pow_lo)));
            vst1q_u16(out_ptr.add(base4 + 8), vandq_u16(acc4_hi, vtstq_u16(a4, v_pow_hi)));
            vst1q_u16(out_ptr.add(base5), vandq_u16(acc5_lo, vtstq_u16(a5, v_pow_lo)));
            vst1q_u16(out_ptr.add(base5 + 8), vandq_u16(acc5_hi, vtstq_u16(a5, v_pow_hi)));
            bi += 6;
        }
        while bi + 3 < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let base1 = (*active_blks.get_unchecked(bi + 1) as usize) << 4;
            let base2 = (*active_blks.get_unchecked(bi + 2) as usize) << 4;
            let base3 = (*active_blks.get_unchecked(bi + 3) as usize) << 4;
            let mut acc0_lo = vdupq_n_u16(0);
            let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0);
            let mut acc1_hi = vdupq_n_u16(0);
            let mut acc2_lo = vdupq_n_u16(0);
            let mut acc2_hi = vdupq_n_u16(0);
            let mut acc3_lo = vdupq_n_u16(0);
            let mut acc3_hi = vdupq_n_u16(0);
            for i in 0..n_u8 {
                let tlut = vld1q_u8(lut_lo.get_unchecked(*u8_lut_idx.get_unchecked(i) as usize).as_ptr());
                let row = mask_ptr.add(*u8_row_offs.get_unchecked(i));
                let idx0 = vld1q_u8(row.add(base0));
                let idx1 = vld1q_u8(row.add(base1));
                let idx2 = vld1q_u8(row.add(base2));
                let idx3 = vld1q_u8(row.add(base3));
                let g0 = vqtbl1q_u8(tlut, idx0);
                let g1 = vqtbl1q_u8(tlut, idx1);
                let g2 = vqtbl1q_u8(tlut, idx2);
                let g3 = vqtbl1q_u8(tlut, idx3);
                acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(g0));
                acc0_hi = vaddw_high_u8(acc0_hi, g0);
                acc1_lo = vaddw_u8(acc1_lo, vget_low_u8(g1));
                acc1_hi = vaddw_high_u8(acc1_hi, g1);
                acc2_lo = vaddw_u8(acc2_lo, vget_low_u8(g2));
                acc2_hi = vaddw_high_u8(acc2_hi, g2);
                acc3_lo = vaddw_u8(acc3_lo, vget_low_u8(g3));
                acc3_hi = vaddw_high_u8(acc3_hi, g3);
            }
            for i in 0..n_u16 {
                let a = *u16_lut_idx.get_unchecked(i) as usize;
                let tlo = vld1q_u8(lut_lo.get_unchecked(a).as_ptr());
                let thi = vld1q_u8(lut_hi.get_unchecked(a).as_ptr());
                let row = mask_ptr.add(*u16_row_offs.get_unchecked(i));
                let idx0 = vld1q_u8(row.add(base0));
                let idx1 = vld1q_u8(row.add(base1));
                let idx2 = vld1q_u8(row.add(base2));
                let idx3 = vld1q_u8(row.add(base3));
                let lo0 = vqtbl1q_u8(tlo, idx0);
                let hi0 = vqtbl1q_u8(thi, idx0);
                let lo1 = vqtbl1q_u8(tlo, idx1);
                let hi1 = vqtbl1q_u8(thi, idx1);
                let lo2 = vqtbl1q_u8(tlo, idx2);
                let hi2 = vqtbl1q_u8(thi, idx2);
                let lo3 = vqtbl1q_u8(tlo, idx3);
                let hi3 = vqtbl1q_u8(thi, idx3);
                acc0_lo = vaddq_u16(acc0_lo, vreinterpretq_u16_u8(vzip1q_u8(lo0, hi0)));
                acc0_hi = vaddq_u16(acc0_hi, vreinterpretq_u16_u8(vzip2q_u8(lo0, hi0)));
                acc1_lo = vaddq_u16(acc1_lo, vreinterpretq_u16_u8(vzip1q_u8(lo1, hi1)));
                acc1_hi = vaddq_u16(acc1_hi, vreinterpretq_u16_u8(vzip2q_u8(lo1, hi1)));
                acc2_lo = vaddq_u16(acc2_lo, vreinterpretq_u16_u8(vzip1q_u8(lo2, hi2)));
                acc2_hi = vaddq_u16(acc2_hi, vreinterpretq_u16_u8(vzip2q_u8(lo2, hi2)));
                acc3_lo = vaddq_u16(acc3_lo, vreinterpretq_u16_u8(vzip1q_u8(lo3, hi3)));
                acc3_hi = vaddq_u16(acc3_hi, vreinterpretq_u16_u8(vzip2q_u8(lo3, hi3)));
            }
            let a0 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi));
            let a1 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 1));
            let a2 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 2));
            let a3 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 3));
            vst1q_u16(out_ptr.add(base0), vandq_u16(acc0_lo, vtstq_u16(a0, v_pow_lo)));
            vst1q_u16(out_ptr.add(base0 + 8), vandq_u16(acc0_hi, vtstq_u16(a0, v_pow_hi)));
            vst1q_u16(out_ptr.add(base1), vandq_u16(acc1_lo, vtstq_u16(a1, v_pow_lo)));
            vst1q_u16(out_ptr.add(base1 + 8), vandq_u16(acc1_hi, vtstq_u16(a1, v_pow_hi)));
            vst1q_u16(out_ptr.add(base2), vandq_u16(acc2_lo, vtstq_u16(a2, v_pow_lo)));
            vst1q_u16(out_ptr.add(base2 + 8), vandq_u16(acc2_hi, vtstq_u16(a2, v_pow_hi)));
            vst1q_u16(out_ptr.add(base3), vandq_u16(acc3_lo, vtstq_u16(a3, v_pow_lo)));
            vst1q_u16(out_ptr.add(base3 + 8), vandq_u16(acc3_hi, vtstq_u16(a3, v_pow_hi)));
            bi += 4;
        }
        while bi + 1 < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let base1 = (*active_blks.get_unchecked(bi + 1) as usize) << 4;
            let mut acc0_lo = vdupq_n_u16(0);
            let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0);
            let mut acc1_hi = vdupq_n_u16(0);
            for i in 0..n_u8 {
                let tlut = vld1q_u8(lut_lo.get_unchecked(*u8_lut_idx.get_unchecked(i) as usize).as_ptr());
                let row = mask_ptr.add(*u8_row_offs.get_unchecked(i));
                let idx0 = vld1q_u8(row.add(base0));
                let idx1 = vld1q_u8(row.add(base1));
                let g0 = vqtbl1q_u8(tlut, idx0);
                let g1 = vqtbl1q_u8(tlut, idx1);
                acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(g0));
                acc0_hi = vaddw_high_u8(acc0_hi, g0);
                acc1_lo = vaddw_u8(acc1_lo, vget_low_u8(g1));
                acc1_hi = vaddw_high_u8(acc1_hi, g1);
            }
            for i in 0..n_u16 {
                let a = *u16_lut_idx.get_unchecked(i) as usize;
                let tlo = vld1q_u8(lut_lo.get_unchecked(a).as_ptr());
                let thi = vld1q_u8(lut_hi.get_unchecked(a).as_ptr());
                let row = mask_ptr.add(*u16_row_offs.get_unchecked(i));
                let idx0 = vld1q_u8(row.add(base0));
                let idx1 = vld1q_u8(row.add(base1));
                let lo0 = vqtbl1q_u8(tlo, idx0);
                let hi0 = vqtbl1q_u8(thi, idx0);
                let lo1 = vqtbl1q_u8(tlo, idx1);
                let hi1 = vqtbl1q_u8(thi, idx1);
                acc0_lo = vaddq_u16(acc0_lo, vreinterpretq_u16_u8(vzip1q_u8(lo0, hi0)));
                acc0_hi = vaddq_u16(acc0_hi, vreinterpretq_u16_u8(vzip2q_u8(lo0, hi0)));
                acc1_lo = vaddq_u16(acc1_lo, vreinterpretq_u16_u8(vzip1q_u8(lo1, hi1)));
                acc1_hi = vaddq_u16(acc1_hi, vreinterpretq_u16_u8(vzip2q_u8(lo1, hi1)));
            }
            let a0 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi));
            let a1 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi + 1));
            vst1q_u16(out_ptr.add(base0), vandq_u16(acc0_lo, vtstq_u16(a0, v_pow_lo)));
            vst1q_u16(out_ptr.add(base0 + 8), vandq_u16(acc0_hi, vtstq_u16(a0, v_pow_hi)));
            vst1q_u16(out_ptr.add(base1), vandq_u16(acc1_lo, vtstq_u16(a1, v_pow_lo)));
            vst1q_u16(out_ptr.add(base1 + 8), vandq_u16(acc1_hi, vtstq_u16(a1, v_pow_hi)));
            bi += 2;
        }
        if bi < nb {
            let base0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let mut acc0_lo = vdupq_n_u16(0);
            let mut acc0_hi = vdupq_n_u16(0);
            for i in 0..n_u8 {
                let tlut = vld1q_u8(lut_lo.get_unchecked(*u8_lut_idx.get_unchecked(i) as usize).as_ptr());
                let row = mask_ptr.add(*u8_row_offs.get_unchecked(i));
                let idx0 = vld1q_u8(row.add(base0));
                let g0 = vqtbl1q_u8(tlut, idx0);
                acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(g0));
                acc0_hi = vaddw_high_u8(acc0_hi, g0);
            }
            for i in 0..n_u16 {
                let a = *u16_lut_idx.get_unchecked(i) as usize;
                let tlo = vld1q_u8(lut_lo.get_unchecked(a).as_ptr());
                let thi = vld1q_u8(lut_hi.get_unchecked(a).as_ptr());
                let row = mask_ptr.add(*u16_row_offs.get_unchecked(i));
                let idx0 = vld1q_u8(row.add(base0));
                let lo0 = vqtbl1q_u8(tlo, idx0);
                let hi0 = vqtbl1q_u8(thi, idx0);
                acc0_lo = vaddq_u16(acc0_lo, vreinterpretq_u16_u8(vzip1q_u8(lo0, hi0)));
                acc0_hi = vaddq_u16(acc0_hi, vreinterpretq_u16_u8(vzip2q_u8(lo0, hi0)));
            }
            let a0 = vdupq_n_u16(*active_blk_masks.get_unchecked(bi));
            vst1q_u16(out_ptr.add(base0), vandq_u16(acc0_lo, vtstq_u16(a0, v_pow_lo)));
            vst1q_u16(out_ptr.add(base0 + 8), vandq_u16(acc0_hi, vtstq_u16(a0, v_pow_hi)));
        }
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn eval_gains_pattab_split(
    mask_nibs: &[u8],
    u8_row_offs: &[usize],
    u8_lut_idx: &[u8],
    u16_row_offs: &[usize],
    u16_lut_idx: &[u8],
    lut_lo: &[[u8; 16]],
    lut_hi: &[[u8; 16]],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    gains_u16: &mut [u16; 656],
) {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    unsafe {
        eval_gains_pattab_split_neon(
            mask_nibs,
            u8_row_offs,
            u8_lut_idx,
            u16_row_offs,
            u16_lut_idx,
            lut_lo,
            lut_hi,
            active_blks,
            active_blk_masks,
            gains_u16,
        );
    }
    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    {
        eval_gains_pattab_split_scalar(
            mask_nibs,
            u8_row_offs,
            u8_lut_idx,
            u16_row_offs,
            u16_lut_idx,
            lut_lo,
            lut_hi,
            active_blks,
            active_blk_masks,
            gains_u16,
        );
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn probe_ge_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    t_val: u16,
) -> (usize, u64, u16, u16, u16) {
    use std::arch::aarch64::*;
    debug_assert!(t_val >= 1);
    unsafe {
        let vt = vdupq_n_u16(t_val);
        let v_ffff = vdupq_n_u16(u16::MAX);
        let mut cnt0 = vdupq_n_u16(0);
        let mut cnt1 = vdupq_n_u16(0);
        let mut sum0 = vdupq_n_u32(0);
        let mut sum1 = vdupq_n_u32(0);
        let mut min_ge = v_ffff;
        let mut max_lt = vdupq_n_u16(0);
        let mut max_all = vdupq_n_u16(0);
        let g_ptr = gains_u16.as_ptr();
        for &blk in active_blks {
            let base = (blk as usize) << 4;
            let g0 = vld1q_u16(g_ptr.add(base));
            let g1 = vld1q_u16(g_ptr.add(base + 8));
            let m0 = vcgeq_u16(g0, vt);
            let m1 = vcgeq_u16(g1, vt);
            cnt0 = vsubq_u16(cnt0, m0);
            cnt1 = vsubq_u16(cnt1, m1);
            sum0 = vpadalq_u16(sum0, vandq_u16(g0, m0));
            sum1 = vpadalq_u16(sum1, vandq_u16(g1, m1));
            min_ge = vminq_u16(min_ge, vminq_u16(vbslq_u16(m0, g0, v_ffff), vbslq_u16(m1, g1, v_ffff)));
            max_lt = vmaxq_u16(max_lt, vmaxq_u16(vbicq_u16(g0, m0), vbicq_u16(g1, m1)));
            max_all = vmaxq_u16(max_all, vmaxq_u16(g0, g1));
        }
        (
            vaddvq_u16(vaddq_u16(cnt0, cnt1)) as usize,
            vaddvq_u32(vaddq_u32(sum0, sum1)) as u64,
            vminvq_u16(min_ge),
            vmaxvq_u16(max_lt),
            vmaxvq_u16(max_all),
        )
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn collect_ge_packed_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    t_val: u16,
    out: &mut [u32; 48],
) -> usize {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    debug_assert!(t_val >= 1);
    unsafe {
        let vt = vdupq_n_u16(t_val);
        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
        let g_ptr = gains_u16.as_ptr();
        let mut n = 0usize;
        for &blk in active_blks {
            let base = (blk as usize) << 4;
            let g0 = vld1q_u16(g_ptr.add(base));
            let g1 = vld1q_u16(g_ptr.add(base + 8));
            let m0 = vcgeq_u16(g0, vt);
            let m1 = vcgeq_u16(g1, vt);
            let mut hit = (vaddvq_u16(vandq_u16(m0, v_pow_lo))
                | vaddvq_u16(vandq_u16(m1, v_pow_hi))) as u32;
            while hit != 0 {
                let lane = hit.trailing_zeros() as usize;
                hit &= hit - 1;
                let v = base + lane;
                let g = *g_ptr.add(v);
                debug_assert!(n < 48);
                *out.get_unchecked_mut(n) = ((g as u32) << 10) | (v as u32);
                n += 1;
            }
        }
        n
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn collect_ge_indices_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    t_val: u16,
    top_v: &mut [u16; MAX_N],
    limit: usize,
) -> usize {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    debug_assert!(t_val >= 1);
    unsafe {
        let vt = vdupq_n_u16(t_val);
        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
        let g_ptr = gains_u16.as_ptr();
        let mut n = 0usize;
        for &blk in active_blks {
            let base = (blk as usize) << 4;
            let g0 = vld1q_u16(g_ptr.add(base));
            let g1 = vld1q_u16(g_ptr.add(base + 8));
            let m0 = vcgeq_u16(g0, vt);
            let m1 = vcgeq_u16(g1, vt);
            let mut hit = (vaddvq_u16(vandq_u16(m0, v_pow_lo))
                | vaddvq_u16(vandq_u16(m1, v_pow_hi))) as u32;
            while hit != 0 {
                let lane = hit.trailing_zeros() as usize;
                hit &= hit - 1;
                *top_v.get_unchecked_mut(n) = (base + lane) as u16;
                n += 1;
                if n >= limit {
                    return n;
                }
            }
        }
        n
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn collect_eq_indices_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    eq_val: u16,
    top_v: &mut [u16; MAX_N],
    start: usize,
    end: usize,
) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    debug_assert!(eq_val >= 1);
    if start >= end {
        return;
    }
    unsafe {
        let ve = vdupq_n_u16(eq_val);
        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
        let g_ptr = gains_u16.as_ptr();
        let mut n = start;
        for &blk in active_blks {
            let base = (blk as usize) << 4;
            let g0 = vld1q_u16(g_ptr.add(base));
            let g1 = vld1q_u16(g_ptr.add(base + 8));
            let m0 = vceqq_u16(g0, ve);
            let m1 = vceqq_u16(g1, ve);
            let mut hit = (vaddvq_u16(vandq_u16(m0, v_pow_lo))
                | vaddvq_u16(vandq_u16(m1, v_pow_hi))) as u32;
            while hit != 0 {
                let lane = hit.trailing_zeros() as usize;
                hit &= hit - 1;
                *top_v.get_unchecked_mut(n) = (base + lane) as u16;
                n += 1;
                if n >= end {
                    return;
                }
            }
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn extract_top_rem_fast_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    rem: usize,
    prune_sum_w: u64,
    hint_kth: u16,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16) {
    debug_assert!((1..=MAX_N).contains(&rem));
    unsafe {
        let finish_from_cand = |n_cand: usize, cand: &mut [u32; 48], top_v: &mut [u16; MAX_N], max_all: u16| -> (u64, u16, u16) {
            cand.get_unchecked_mut(..n_cand).select_nth_unstable_by(rem - 1, |a, b| b.cmp(a));
            let mut top_sum = 0u64;
            for r in 0..rem {
                let pk = *cand.get_unchecked(r);
                *top_v.get_unchecked_mut(r) = (pk & 0x3FF) as u16;
                top_sum += (pk >> 10) as u64;
            }
            let kth = (*cand.get_unchecked(rem - 1) >> 10) as u16;
            (top_sum, kth, max_all)
        };

        let mut cand = [0u32; 48];
        let t0 = if prune_sum_w > 0 {
            ((prune_sum_w + rem as u64 - 1) / rem as u64).clamp(1, 65535) as u16
        } else if hint_kth > 0 {
            hint_kth
        } else {
            1
        };

        let (cnt_ge, sum_ge, min_ge, max_lt, max_all) = probe_ge_neon(gains_u16, active_blks, t0);
        if max_all == 0 {
            top_v.get_unchecked_mut(..rem).fill(0);
            return (0, 0, 0);
        }
        let max_ub = (max_all as u64) * (rem as u64);
        if max_ub < prune_sum_w {
            return (max_ub, max_all, max_all);
        }
        if rem == 1 {
            collect_eq_indices_neon(gains_u16, active_blks, max_all, top_v, 0, 1);
            return (max_all as u64, max_all, max_all);
        }

        let mut lo: u16;
        let mut hi: u16;
        let mut from_below = false;
        if cnt_ge == rem {
            if sum_ge < prune_sum_w {
                return (sum_ge, min_ge, max_all);
            }
            let written = collect_ge_indices_neon(gains_u16, active_blks, t0, top_v, rem);
            debug_assert_eq!(written, rem);
            return (sum_ge, min_ge, max_all);
        } else if cnt_ge > rem && cnt_ge <= 48 {
            let n_cand = collect_ge_packed_neon(gains_u16, active_blks, t0, &mut cand);
            return finish_from_cand(n_cand, &mut cand, top_v, max_all);
        } else if cnt_ge < rem {
            let ub = sum_ge + ((rem - cnt_ge) as u64) * (max_lt as u64);
            if ub < prune_sum_w {
                return (ub, max_lt, max_all);
            }
            if max_lt == 0 {
                let written = if cnt_ge > 0 {
                    collect_ge_indices_neon(gains_u16, active_blks, t0, top_v, cnt_ge)
                } else {
                    0
                };
                top_v.get_unchecked_mut(written..rem).fill(0);
                return (sum_ge, 0, max_all);
            }
            lo = 1;
            hi = max_lt.min(t0.saturating_sub(1));
            from_below = true;
        } else {
            lo = min_ge.max(t0);
            hi = max_all;
        }

        let mut iter = 0u32;
        while lo < hi {
            let mid = if iter == 0 {
                if hint_kth > lo && hint_kth <= hi {
                    hint_kth
                } else if from_below && hi - lo >= 2 {
                    hi.saturating_sub(((hi - lo) >> 4).max(1)).max(lo + 1)
                } else {
                    lo + ((hi - lo + 1) >> 1)
                }
            } else {
                lo + ((hi - lo + 1) >> 1)
            };
            iter += 1;
            let (c, s, mge, mlt, _) = probe_ge_neon(gains_u16, active_blks, mid);
            if c == rem {
                if s < prune_sum_w {
                    return (s, mge, max_all);
                }
                let written = collect_ge_indices_neon(gains_u16, active_blks, mid, top_v, rem);
                debug_assert_eq!(written, rem);
                return (s, mge, max_all);
            } else if c > rem && c <= 48 {
                let n_cand = collect_ge_packed_neon(gains_u16, active_blks, mid, &mut cand);
                return finish_from_cand(n_cand, &mut cand, top_v, max_all);
            } else if c < rem {
                let ub = s + ((rem - c) as u64) * (mlt as u64);
                if ub < prune_sum_w {
                    return (ub, mlt, max_all);
                }
                if mlt == 0 {
                    let written = if c > 0 {
                        collect_ge_indices_neon(gains_u16, active_blks, mid, top_v, c)
                    } else {
                        0
                    };
                    top_v.get_unchecked_mut(written..rem).fill(0);
                    return (s, 0, max_all);
                }
                hi = mlt.min(mid.saturating_sub(1));
            } else {
                lo = mge.max(mid);
            }
        }

        if lo == 1 {
            let (c1, s1, _, _, _) = probe_ge_neon(gains_u16, active_blks, 1);
            if c1 < rem {
                let written = if c1 > 0 {
                    collect_ge_indices_neon(gains_u16, active_blks, 1, top_v, c1)
                } else {
                    0
                };
                top_v.get_unchecked_mut(written..rem).fill(0);
                return (s1, 0, max_all);
            }
        }

        let kth = lo;
        let (cnt_gt, sum_gt) = if kth == u16::MAX {
            (0usize, 0u64)
        } else {
            let (cg, sg, _, _, _) = probe_ge_neon(gains_u16, active_blks, kth + 1);
            (cg, sg)
        };
        debug_assert!(cnt_gt < rem);
        let top_sum = sum_gt + ((rem - cnt_gt) as u64) * (kth as u64);
        if top_sum < prune_sum_w {
            return (top_sum, kth, max_all);
        }
        let written = if cnt_gt > 0 {
            collect_ge_indices_neon(gains_u16, active_blks, kth + 1, top_v, cnt_gt)
        } else {
            0
        };
        collect_eq_indices_neon(gains_u16, active_blks, kth, top_v, written, rem);
        (top_sum, kth, max_all)
    }
}

#[inline(always)]
fn extract_top_rem_fast(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    rem: usize,
    prune_sum_w: u64,
    hint_kth: u16,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16) {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        let _ = active_blk_masks;
        unsafe { extract_top_rem_fast_neon(gains_u16, active_blks, rem, prune_sum_w, hint_kth, top_v) }
    }
    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    {
        let _ = (prune_sum_w, hint_kth);
        extract_top_rem_scalar(gains_u16, active_blks, active_blk_masks, rem, top_v)
    }
}

#[inline(always)]
#[allow(dead_code)]
fn extract_top_rem_scalar(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    rem: usize,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16) {
    debug_assert!((1..=MAX_N).contains(&rem));
    let mut top_pk = [0u32; MAX_N];
    let mut kth = 0u16;
    for (bi, &blk) in active_blks.iter().enumerate() {
        let base = (blk as usize) << 4;
        let mut mask = active_blk_masks[bi];
        while mask != 0 {
            let lane = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            let v = base + lane;
            let g = gains_u16[v];
            if g > kth {
                let pk = ((g as u32) << 10) | (v as u32);
                let mut j = rem - 1;
                while j > 0 && (top_pk[j - 1] >> 10) < (g as u32) {
                    top_pk[j] = top_pk[j - 1];
                    j -= 1;
                }
                top_pk[j] = pk;
                kth = (top_pk[rem - 1] >> 10) as u16;
            }
        }
    }
    let mut top_sum = 0u64;
    for r in 0..rem {
        let pk = top_pk[r];
        top_v[r] = (pk & 0x3FF) as u16;
        top_sum += (pk >> 10) as u64;
    }
    (top_sum, kth, (top_pk[0] >> 10) as u16)
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn extract_top_rem_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    rem: usize,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    debug_assert!((1..=MAX_N).contains(&rem));
    unsafe {
        let mut top_pk = [0u32; MAX_N];
        let mut kth = 0u16;
        let mut vkth = vdupq_n_u16(0);
        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
        let g_ptr = gains_u16.as_ptr();
        for &blk in active_blks {
            let base = (blk as usize) << 4;
            let g_lo = vld1q_u16(g_ptr.add(base));
            let g_hi = vld1q_u16(g_ptr.add(base + 8));
            if vmaxvq_u16(vmaxq_u16(g_lo, g_hi)) > kth {
                let m_lo = vcgtq_u16(g_lo, vkth);
                let m_hi = vcgtq_u16(g_hi, vkth);
                let mut hit = (vaddvq_u16(vandq_u16(m_lo, v_pow_lo))
                    | vaddvq_u16(vandq_u16(m_hi, v_pow_hi))) as u32;
                while hit != 0 {
                    let lane = hit.trailing_zeros() as usize;
                    hit &= hit - 1;
                    let v = base + lane;
                    let g = *g_ptr.add(v);
                    if g > kth {
                        let pk = ((g as u32) << 10) | (v as u32);
                        let mut j = rem - 1;
                        while j > 0 && (*top_pk.get_unchecked(j - 1) >> 10) < (g as u32) {
                            *top_pk.get_unchecked_mut(j) = *top_pk.get_unchecked(j - 1);
                            j -= 1;
                        }
                        *top_pk.get_unchecked_mut(j) = pk;
                        kth = (*top_pk.get_unchecked(rem - 1) >> 10) as u16;
                    }
                }
                vkth = vdupq_n_u16(kth);
            }
        }
        let mut top_sum = 0u64;
        for r in 0..rem {
            let pk = *top_pk.get_unchecked(r);
            *top_v.get_unchecked_mut(r) = (pk & 0x3FF) as u16;
            top_sum += (pk >> 10) as u64;
        }
        (top_sum, kth, (*top_pk.get_unchecked(0) >> 10) as u16)
    }
}

#[inline(always)]
fn extract_top_rem(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    rem: usize,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16) {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        let _ = active_blk_masks;
        unsafe { extract_top_rem_neon(gains_u16, active_blks, rem, top_v) }
    }
    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    {
        extract_top_rem_scalar(gains_u16, active_blks, active_blk_masks, rem, top_v)
    }
}

#[inline(always)]
#[allow(dead_code)]
fn prune_e_blocks_scalar<const NW: usize>(
    gains_u16: &[u16; 656],
    active_blks: &mut [u16; 41],
    active_blk_masks: &mut [u16; 41],
    n_blks: &mut usize,
    forb_w: &mut [u64; NW],
    avail_w: &mut [u64; NW],
    sum_w: u64,
    top_rem_sum: u64,
    kth: u16,
) -> u32 {
    let ub_rem_m1 = top_rem_sum - (kth as u64);
    if sum_w <= ub_rem_m1 {
        return 0;
    }
    let del_thresh = (sum_w - ub_rem_m1) as u16;
    let mut round_del = 0u32;
    let mut write_bi = 0usize;
    let nb = *n_blks;
    for bi in 0..nb {
        let blk = active_blks[bi];
        let avail16 = active_blk_masks[bi];
        let base = (blk as usize) << 4;
        let mut del16 = 0u16;
        let mut m = avail16;
        while m != 0 {
            let lane = m.trailing_zeros() as usize;
            m &= m - 1;
            if gains_u16[base + lane] < del_thresh {
                del16 |= 1u16 << lane;
            }
        }
        if del16 != 0 {
            let wi = (blk as usize) >> 2;
            let s = (blk as usize) & 3;
            let del64 = (del16 as u64) << (s << 4);
            forb_w[wi] |= del64;
            avail_w[wi] &= !del64;
            round_del += del16.count_ones();
            let rem16 = avail16 & !del16;
            if rem16 != 0 {
                active_blks[write_bi] = blk;
                active_blk_masks[write_bi] = rem16;
                write_bi += 1;
            }
        } else {
            active_blks[write_bi] = blk;
            active_blk_masks[write_bi] = avail16;
            write_bi += 1;
        }
    }
    *n_blks = write_bi;
    round_del
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn prune_e_blocks_neon<const NW: usize>(
    gains_u16: &[u16; 656],
    active_blks: &mut [u16; 41],
    active_blk_masks: &mut [u16; 41],
    n_blks: &mut usize,
    forb_w: &mut [u64; NW],
    avail_w: &mut [u64; NW],
    sum_w: u64,
    top_rem_sum: u64,
    kth: u16,
) -> u32 {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    let ub_rem_m1 = top_rem_sum - (kth as u64);
    if sum_w <= ub_rem_m1 {
        return 0;
    }
    let del_thresh = (sum_w - ub_rem_m1) as u16;
    unsafe {
        let vthresh = vdupq_n_u16(del_thresh);
        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
        let g_ptr = gains_u16.as_ptr();
        let mut round_del = 0u32;
        let mut write_bi = 0usize;
        let nb = *n_blks;
        for bi in 0..nb {
            let blk = *active_blks.get_unchecked(bi);
            let avail16 = *active_blk_masks.get_unchecked(bi);
            let base = (blk as usize) << 4;
            let g_lo = vld1q_u16(g_ptr.add(base));
            let g_hi = vld1q_u16(g_ptr.add(base + 8));
            let d_lo = vcltq_u16(g_lo, vthresh);
            let d_hi = vcltq_u16(g_hi, vthresh);
            let del16 = (vaddvq_u16(vandq_u16(d_lo, v_pow_lo))
                | vaddvq_u16(vandq_u16(d_hi, v_pow_hi)))
                & avail16;
            if del16 != 0 {
                let wi = (blk as usize) >> 2;
                let s = (blk as usize) & 3;
                let del64 = (del16 as u64) << (s << 4);
                *forb_w.get_unchecked_mut(wi) |= del64;
                *avail_w.get_unchecked_mut(wi) &= !del64;
                round_del += del16.count_ones();
                let rem16 = avail16 & !del16;
                if rem16 != 0 {
                    *active_blks.get_unchecked_mut(write_bi) = blk;
                    *active_blk_masks.get_unchecked_mut(write_bi) = rem16;
                    write_bi += 1;
                }
            } else {
                if write_bi != bi {
                    *active_blks.get_unchecked_mut(write_bi) = blk;
                    *active_blk_masks.get_unchecked_mut(write_bi) = avail16;
                }
                write_bi += 1;
            }
        }
        *n_blks = write_bi;
        round_del
    }
}

#[inline(always)]
fn prune_e_blocks<const NW: usize>(
    gains_u16: &[u16; 656],
    active_blks: &mut [u16; 41],
    active_blk_masks: &mut [u16; 41],
    n_blks: &mut usize,
    forb_w: &mut [u64; NW],
    avail_w: &mut [u64; NW],
    sum_w: u64,
    top_rem_sum: u64,
    kth: u16,
) -> u32 {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    unsafe {
        prune_e_blocks_neon(
            gains_u16,
            active_blks,
            active_blk_masks,
            n_blks,
            forb_w,
            avail_w,
            sum_w,
            top_rem_sum,
            kth,
        )
    }
    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    {
        prune_e_blocks_scalar(
            gains_u16,
            active_blks,
            active_blk_masks,
            n_blks,
            forb_w,
            avail_w,
            sum_w,
            top_rem_sum,
            kth,
        )
    }
}

#[derive(Clone, Copy, Debug)]
pub struct QuickCheckSurvived {
    pub sum_w: u64,
    pub top_sum: u64,
    pub kth: u64,
    pub top0: u64,
    pub any_del: bool,
}

#[derive(Clone, Copy, Debug)]
pub enum QuickCheckResult {
    Pruned,
    Uninit,
    Survived(QuickCheckSurvived),
}

#[inline(never)]
pub fn wgain_quick_check_pattab<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    allowed_full: &BitSet,
    rem: usize,
    parent_w: &[u16],
    scratch: &mut WGainScratch,
) -> QuickCheckResult {
    if uncov.is_zero() {
        return QuickCheckResult::Uninit;
    }
    if rem == 0 {
        return QuickCheckResult::Pruned;
    }

    let mut avail_w = [0u64; NW];
    let mut na = 0usize;
    let mut n_blks = 0usize;
    let mut w_i = 0;
    while w_i < NW {
        let avail = allowed_full.w[w_i] & !forb.w[w_i];
        avail_w[w_i] = avail;
        if avail != 0 {
            na += avail.count_ones() as usize;
            for s in 0..4usize {
                let m16 = ((avail >> (s << 4)) & 0xFFFF) as u16;
                if m16 != 0 {
                    scratch.active_blks[n_blks] = ((w_i << 2) + s) as u16;
                    scratch.active_blk_masks[n_blks] = m16;
                    n_blks += 1;
                }
            }
        }
        w_i += 1;
    }
    if na < rem {
        return QuickCheckResult::Pruned;
    }

    let mut n_act = 0usize;
    let mut sum_w = 0u64;
    let mut nw_i = 0;
    while nw_i < NW {
        let mut uw = uncov.w[nw_i];
        while uw != 0 {
            let s = (uw.trailing_zeros() >> 2) as usize;
            let nib_mask = ((uw >> (s << 2)) & 0xF) as u8;
            uw &= !(0xFu64 << (s << 2));
            let nb = (nw_i << 4) + s;
            let t0 = (nw_i << 6) + (s << 2);
            let w0 = if (nib_mask & 1) != 0 {
                let wt = parent_w[t0];
                if wt == 0 {
                    return QuickCheckResult::Uninit;
                }
                scratch.w_u16[t0] = wt;
                wt
            } else {
                0
            };
            let w1 = if (nib_mask & 2) != 0 {
                let wt = parent_w[t0 + 1];
                if wt == 0 {
                    return QuickCheckResult::Uninit;
                }
                scratch.w_u16[t0 + 1] = wt;
                wt
            } else {
                0
            };
            let w2 = if (nib_mask & 4) != 0 {
                let wt = parent_w[t0 + 2];
                if wt == 0 {
                    return QuickCheckResult::Uninit;
                }
                scratch.w_u16[t0 + 2] = wt;
                wt
            } else {
                0
            };
            let w3 = if (nib_mask & 8) != 0 {
                let wt = parent_w[t0 + 3];
                if wt == 0 {
                    return QuickCheckResult::Uninit;
                }
                scratch.w_u16[t0 + 3] = wt;
                wt
            } else {
                0
            };
            sum_w += (w0 + w1 + w2 + w3) as u64;
            build_nib_lut(w0, w1, w2, w3, &mut scratch.lut_lo[n_act], &mut scratch.lut_hi[n_act]);
            scratch.active_nibs[n_act] = nb as u16;
            scratch.active_nib_masks[n_act] = nib_mask;
            n_act += 1;
        }
        nw_i += 1;
    }
    scratch.pre_n_act = n_act;

    eval_gains_pattab(
        &ct.mask_nibs,
        ct.n_v_pad,
        &scratch.active_nibs[..n_act],
        &scratch.lut_lo[..n_act],
        &scratch.lut_hi[..n_act],
        &scratch.active_blks[..n_blks],
        &scratch.active_blk_masks[..n_blks],
        &mut scratch.gains_u16,
    );

    let (top_sum, kth, top0) = extract_top_rem(
        &scratch.gains_u16,
        &scratch.active_blks[..n_blks],
        &scratch.active_blk_masks[..n_blks],
        rem,
        &mut scratch.top_v,
    );
    if top_sum < sum_w {
        return QuickCheckResult::Pruned;
    }
    let round_del = prune_e_blocks::<NW>(
        &scratch.gains_u16,
        &mut scratch.active_blks,
        &mut scratch.active_blk_masks,
        &mut n_blks,
        &mut forb.w,
        &mut avail_w,
        sum_w,
        top_sum,
        kth,
    );
    let any_del = round_del > 0;
    if any_del && na - (round_del as usize) < rem {
        return QuickCheckResult::Pruned;
    }
    QuickCheckResult::Survived(QuickCheckSurvived {
        sum_w,
        top_sum,
        kth: kth as u64,
        top0: top0 as u64,
        any_del,
    })
}

#[derive(Clone, Copy, Debug)]
pub struct WarmR0State {
    pub sum_w: u64,
    pub top_sum: u64,
    pub kth: u64,
    pub top0: u64,
    pub n_act: usize,
    pub n_u8: usize,
    pub n_u16: usize,
    pub n_blks: usize,
    pub na: usize,
    pub dels: u32,
}

#[derive(Clone, Copy, Debug)]
pub enum WarmR0Result {
    Pruned,
    Uninit,
    Survived(WarmR0State),
}

#[inline(never)]
pub fn wgain_warm_r0_pattab<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    allowed_full: &BitSet,
    rem: usize,
    pattab_mode: u8,
    parent_w: &[u16],
    scratch: &mut WGainScratch,
) -> WarmR0Result {
    if uncov.is_zero() {
        return WarmR0Result::Uninit;
    }
    if rem == 0 {
        return WarmR0Result::Pruned;
    }

    assert!(NW <= 10);
    assert!(parent_w.len() >= ct.half);
    let u8_mode = pattab_mode == 3;
    let w_cap_hard: u16 = if u8_mode {
        (65535usize / ct.max_mask_pop.max(1)).min(63) as u16
    } else {
        (65535usize / ct.max_mask_pop.max(1)).min(1024) as u16
    };

    let mut avail_w = [0u64; NW];
    let mut na = 0usize;
    let mut n_blks = 0usize;
    let mut w_i = 0;
    while w_i < NW {
        let avail = allowed_full.w[w_i] & !forb.w[w_i];
        avail_w[w_i] = avail;
        if avail != 0 {
            na += avail.count_ones() as usize;
            for s in 0..4usize {
                let m16 = ((avail >> (s << 4)) & 0xFFFF) as u16;
                if m16 != 0 {
                    unsafe {
                        *scratch.active_blks.get_unchecked_mut(n_blks) = ((w_i << 2) + s) as u16;
                        *scratch.active_blk_masks.get_unchecked_mut(n_blks) = m16;
                    }
                    n_blks += 1;
                }
            }
        }
        w_i += 1;
    }
    if na < rem {
        return WarmR0Result::Pruned;
    }

    let mut n_act = 0usize;
    let mut n_u8 = 0usize;
    let mut n_u16 = 0usize;
    let mut sum_w = 0u64;
    let mut nw_i = 0;
    while nw_i < NW {
        let mut uw = uncov.w[nw_i];
        while uw != 0 {
            let s = (uw.trailing_zeros() >> 2) as usize;
            let nib_mask = ((uw >> (s << 2)) & 0xF) as u8;
            uw &= !(0xFu64 << (s << 2));
            let nb = (nw_i << 4) + s;
            let t0 = (nw_i << 6) + (s << 2);
            let w0 = if (nib_mask & 1) != 0 {
                let wt = unsafe { *parent_w.get_unchecked(t0) }.min(w_cap_hard);
                if wt == 0 {
                    return WarmR0Result::Uninit;
                }
                unsafe { *scratch.w_u16.get_unchecked_mut(t0) = wt };
                wt
            } else {
                0
            };
            let w1 = if (nib_mask & 2) != 0 {
                let wt = unsafe { *parent_w.get_unchecked(t0 + 1) }.min(w_cap_hard);
                if wt == 0 {
                    return WarmR0Result::Uninit;
                }
                unsafe { *scratch.w_u16.get_unchecked_mut(t0 + 1) = wt };
                wt
            } else {
                0
            };
            let w2 = if (nib_mask & 4) != 0 {
                let wt = unsafe { *parent_w.get_unchecked(t0 + 2) }.min(w_cap_hard);
                if wt == 0 {
                    return WarmR0Result::Uninit;
                }
                unsafe { *scratch.w_u16.get_unchecked_mut(t0 + 2) = wt };
                wt
            } else {
                0
            };
            let w3 = if (nib_mask & 8) != 0 {
                let wt = unsafe { *parent_w.get_unchecked(t0 + 3) }.min(w_cap_hard);
                if wt == 0 {
                    return WarmR0Result::Uninit;
                }
                unsafe { *scratch.w_u16.get_unchecked_mut(t0 + 3) = wt };
                wt
            } else {
                0
            };
            sum_w += (w0 + w1 + w2 + w3) as u64;
            let roff = nb * ct.n_v_pad;
            unsafe {
                let is_u16 = build_nib_lut_auto(
                    w0,
                    w1,
                    w2,
                    w3,
                    scratch.lut_lo.get_unchecked_mut(n_act),
                    scratch.lut_hi.get_unchecked_mut(n_act),
                );
                *scratch.active_nibs.get_unchecked_mut(n_act) = nb as u16;
                *scratch.active_nib_masks.get_unchecked_mut(n_act) = nib_mask;
                *scratch.active_row_offs.get_unchecked_mut(n_act) = roff;
                *scratch.nib_is_u16.get_unchecked_mut(n_act) = is_u16;
                if is_u16 {
                    *scratch.u16_row_offs.get_unchecked_mut(n_u16) = roff;
                    *scratch.u16_lut_idx.get_unchecked_mut(n_u16) = n_act as u8;
                    n_u16 += 1;
                } else {
                    *scratch.u8_row_offs.get_unchecked_mut(n_u8) = roff;
                    *scratch.u8_lut_idx.get_unchecked_mut(n_u8) = n_act as u8;
                    n_u8 += 1;
                }
            }
            n_act += 1;
        }
        nw_i += 1;
    }

    unsafe {
        eval_gains_pattab_split(
            &ct.mask_nibs,
            scratch.u8_row_offs.get_unchecked(..n_u8),
            scratch.u8_lut_idx.get_unchecked(..n_u8),
            scratch.u16_row_offs.get_unchecked(..n_u16),
            scratch.u16_lut_idx.get_unchecked(..n_u16),
            scratch.lut_lo.get_unchecked(..n_act),
            scratch.lut_hi.get_unchecked(..n_act),
            scratch.active_blks.get_unchecked(..n_blks),
            scratch.active_blk_masks.get_unchecked(..n_blks),
            &mut scratch.gains_u16,
        );
    }

    let (top_sum, kth, top0) = extract_top_rem_fast(
        &scratch.gains_u16,
        unsafe { scratch.active_blks.get_unchecked(..n_blks) },
        unsafe { scratch.active_blk_masks.get_unchecked(..n_blks) },
        rem,
        sum_w,
        0,
        &mut scratch.top_v,
    );
    if top_sum < sum_w {
        return WarmR0Result::Pruned;
    }
    let dels = prune_e_blocks::<NW>(
        &scratch.gains_u16,
        &mut scratch.active_blks,
        &mut scratch.active_blk_masks,
        &mut n_blks,
        &mut forb.w,
        &mut avail_w,
        sum_w,
        top_sum,
        kth,
    );
    na -= dels as usize;
    if na < rem {
        return WarmR0Result::Pruned;
    }
    WarmR0Result::Survived(WarmR0State {
        sum_w,
        top_sum,
        kth: kth as u64,
        top0: top0 as u64,
        n_act,
        n_u8,
        n_u16,
        n_blks,
        na,
        dels,
    })
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub fn wgain_finish_pattab<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    allowed_full: &BitSet,
    rem: usize,
    pattab_mode: u8,
    hw_weighted: bool,
    use_ovlcore: bool,
    fast_exit: u8,
    max_rounds: u32,
    mut warm_w_u16: Option<&mut [u16]>,
    pre_r0: Option<WarmR0State>,
    deg: &mut [u16],
    scratch: &mut WGainScratch,
) -> WGainStats {
    if uncov.is_zero() {
        return WGainStats::default();
    }
    if rem == 0 {
        return WGainStats {
            pruned: true,
            hw_pruned: false,
            deletions: 0,
            rounds: 1,
        };
    }

    assert!(NW <= 10);
    let orig_forb = *forb;
    let mut avail_w = [0u64; NW];
    let mut na = 0usize;
    let mut n_blks = 0usize;
    let mut w_i = 0;
    while w_i < NW {
        let avail = allowed_full.w[w_i] & !forb.w[w_i];
        avail_w[w_i] = avail;
        if avail != 0 {
            na += avail.count_ones() as usize;
            if pre_r0.is_none() {
                for s in 0..4usize {
                    let m16 = ((avail >> (s << 4)) & 0xFFFF) as u16;
                    if m16 != 0 {
                        unsafe {
                            *scratch.active_blks.get_unchecked_mut(n_blks) = ((w_i << 2) + s) as u16;
                            *scratch.active_blk_masks.get_unchecked_mut(n_blks) = m16;
                        }
                        n_blks += 1;
                    }
                }
            }
        }
        w_i += 1;
    }

    if na < rem {
        return WGainStats {
            pruned: true,
            hw_pruned: false,
            deletions: 0,
            rounds: 1,
        };
    }

    if let Some(ref ww) = warm_w_u16 {
        assert!(ww.len() >= ct.half);
    }
    let u8_mode = pattab_mode == 3;
    let tight255_mode = pattab_mode == 4;
    let w_cap_hard: u16 = if u8_mode {
        (65535usize / ct.max_mask_pop.max(1)).min(63) as u16
    } else if tight255_mode {
        (65535usize / ct.max_mask_pop.max(1)).min(512) as u16
    } else {
        (65535usize / ct.max_mask_pop.max(1)).min(1024) as u16
    };
    let w_rescale_thresh: u16 = if u8_mode {
        ((w_cap_hard as u32 * 3) / 4).clamp(16, 48) as u16
    } else if tight255_mode {
        (w_cap_hard / 2).clamp(64, 255)
    } else {
        (w_cap_hard / 2).clamp(64, 512)
    };
    let w0_cold: u16 = if u8_mode {
        24u16.min(w_rescale_thresh)
    } else if tight255_mode {
        48u16.min(w_rescale_thresh)
    } else {
        64u16.min(w_rescale_thresh)
    };
    let max_sh = if u8_mode { 3u32 } else { 4u32 };
    let base_max_rounds = max_rounds.clamp(1, 32);
    let eff_max_rounds = if fast_exit >= 2 {
        if rem <= 3 {
            base_max_rounds.min(2)
        } else if rem == 4 {
            base_max_rounds.min(4)
        } else {
            base_max_rounds
        }
    } else {
        base_max_rounds
    };

    let mut total_deletions = 0u32;
    let mut rounds = 0u32;
    let mut last_sum_w = 0u64;
    let mut last_top_sum = 0u64;
    let mut n_act = 0usize;
    let mut n_u8 = 0usize;
    let mut n_u16 = 0usize;
    let mut prev_kth = 0u16;
    let mut best_gap = u64::MAX;
    let mut stall_cnt = 0u32;
    let mut start_round = 0u32;
    let mut reset_cold_next = false;
    let mut reset_done = false;
    let mut used_warm_r0 = false;

    if let Some(pre) = pre_r0 {
        rounds = 1;
        last_sum_w = pre.sum_w;
        last_top_sum = pre.top_sum;
        scratch.top[0] = pre.top0;
        prev_kth = pre.kth as u16;
        n_act = pre.n_act;
        n_u8 = pre.n_u8;
        n_u16 = pre.n_u16;
        n_blks = pre.n_blks;
        used_warm_r0 = true;
        if pre.dels > 0 {
            best_gap = ((pre.top_sum - pre.sum_w) << 10) / pre.sum_w.max(1);
            start_round = if eff_max_rounds > 1 { 1 } else { eff_max_rounds };
        } else if pre.top_sum.saturating_mul(2) <= pre.sum_w.saturating_mul(3) {
            best_gap = ((pre.top_sum - pre.sum_w) << 10) / pre.sum_w.max(1);
            start_round = if eff_max_rounds > 1 { 1 } else { eff_max_rounds };
        } else if eff_max_rounds > 1 {
            reset_cold_next = true;
            reset_done = true;
            start_round = 1;
        } else {
            start_round = eff_max_rounds;
        }
    }

    for round in start_round..eff_max_rounds {
        rounds = round + 1;
        let mut sum_w = 0u64;

        if reset_cold_next {
            reset_cold_next = false;
            prev_kth = 0;
            n_u8 = 0;
            n_u16 = 0;
            let mut nw_i = 0;
            while nw_i < NW {
                let mut uw = uncov.w[nw_i];
                while uw != 0 {
                    let b = uw.trailing_zeros() as usize;
                    uw &= uw - 1;
                    unsafe { *scratch.w_u16.get_unchecked_mut((nw_i << 6) + b) = w0_cold };
                    sum_w += w0_cold as u64;
                }
                nw_i += 1;
            }
            for a in 0..n_act {
                unsafe {
                    let nb = *scratch.active_nibs.get_unchecked(a) as usize;
                    let nib_mask = *scratch.active_nib_masks.get_unchecked(a);
                    let t0 = nb << 2;
                    let w0 = if (nib_mask & 1) != 0 { *scratch.w_u16.get_unchecked(t0) } else { 0 };
                    let w1 = if (nib_mask & 2) != 0 { *scratch.w_u16.get_unchecked(t0 + 1) } else { 0 };
                    let w2 = if (nib_mask & 4) != 0 { *scratch.w_u16.get_unchecked(t0 + 2) } else { 0 };
                    let w3 = if (nib_mask & 8) != 0 { *scratch.w_u16.get_unchecked(t0 + 3) } else { 0 };
                    let is_u16 = build_nib_lut_auto(
                        w0,
                        w1,
                        w2,
                        w3,
                        scratch.lut_lo.get_unchecked_mut(a),
                        scratch.lut_hi.get_unchecked_mut(a),
                    );
                    *scratch.nib_is_u16.get_unchecked_mut(a) = is_u16;
                    let roff = *scratch.active_row_offs.get_unchecked(a);
                    if is_u16 {
                        *scratch.u16_row_offs.get_unchecked_mut(n_u16) = roff;
                        *scratch.u16_lut_idx.get_unchecked_mut(n_u16) = a as u8;
                        n_u16 += 1;
                    } else {
                        *scratch.u8_row_offs.get_unchecked_mut(n_u8) = roff;
                        *scratch.u8_lut_idx.get_unchecked_mut(n_u8) = a as u8;
                        n_u8 += 1;
                    }
                }
            }
        } else if round == 0 {
            n_act = 0;
            n_u8 = 0;
            n_u16 = 0;
            let mut nw_i = 0;
            if let Some(ref ww) = warm_w_u16 {
                while nw_i < NW {
                    let mut uw = uncov.w[nw_i];
                    while uw != 0 {
                        let s = (uw.trailing_zeros() >> 2) as usize;
                        let nib_mask = ((uw >> (s << 2)) & 0xF) as u8;
                        uw &= !(0xFu64 << (s << 2));
                        let nb = (nw_i << 4) + s;
                        let t0 = (nw_i << 6) + (s << 2);
                        let w0 = if (nib_mask & 1) != 0 {
                            let wv = unsafe { *ww.get_unchecked(t0) };
                            let wt = if wv > 0 { used_warm_r0 = true; wv.clamp(1, w_cap_hard) } else { w0_cold };
                            unsafe { *scratch.w_u16.get_unchecked_mut(t0) = wt };
                            wt
                        } else {
                            0
                        };
                        let w1 = if (nib_mask & 2) != 0 {
                            let wv = unsafe { *ww.get_unchecked(t0 + 1) };
                            let wt = if wv > 0 { used_warm_r0 = true; wv.clamp(1, w_cap_hard) } else { w0_cold };
                            unsafe { *scratch.w_u16.get_unchecked_mut(t0 + 1) = wt };
                            wt
                        } else {
                            0
                        };
                        let w2 = if (nib_mask & 4) != 0 {
                            let wv = unsafe { *ww.get_unchecked(t0 + 2) };
                            let wt = if wv > 0 { used_warm_r0 = true; wv.clamp(1, w_cap_hard) } else { w0_cold };
                            unsafe { *scratch.w_u16.get_unchecked_mut(t0 + 2) = wt };
                            wt
                        } else {
                            0
                        };
                        let w3 = if (nib_mask & 8) != 0 {
                            let wv = unsafe { *ww.get_unchecked(t0 + 3) };
                            let wt = if wv > 0 { used_warm_r0 = true; wv.clamp(1, w_cap_hard) } else { w0_cold };
                            unsafe { *scratch.w_u16.get_unchecked_mut(t0 + 3) = wt };
                            wt
                        } else {
                            0
                        };
                        sum_w += (w0 + w1 + w2 + w3) as u64;
                        let roff = nb * ct.n_v_pad;
                        unsafe {
                            let is_u16 = build_nib_lut_auto(
                                w0,
                                w1,
                                w2,
                                w3,
                                scratch.lut_lo.get_unchecked_mut(n_act),
                                scratch.lut_hi.get_unchecked_mut(n_act),
                            );
                            *scratch.active_nibs.get_unchecked_mut(n_act) = nb as u16;
                            *scratch.active_nib_masks.get_unchecked_mut(n_act) = nib_mask;
                            *scratch.active_row_offs.get_unchecked_mut(n_act) = roff;
                            *scratch.nib_is_u16.get_unchecked_mut(n_act) = is_u16;
                            if is_u16 {
                                *scratch.u16_row_offs.get_unchecked_mut(n_u16) = roff;
                                *scratch.u16_lut_idx.get_unchecked_mut(n_u16) = n_act as u8;
                                n_u16 += 1;
                            } else {
                                *scratch.u8_row_offs.get_unchecked_mut(n_u8) = roff;
                                *scratch.u8_lut_idx.get_unchecked_mut(n_u8) = n_act as u8;
                                n_u8 += 1;
                            }
                        }
                        n_act += 1;
                    }
                    nw_i += 1;
                }
            } else {
                while nw_i < NW {
                    let mut uw = uncov.w[nw_i];
                    while uw != 0 {
                        let s = (uw.trailing_zeros() >> 2) as usize;
                        let nib_mask = ((uw >> (s << 2)) & 0xF) as u8;
                        uw &= !(0xFu64 << (s << 2));
                        let nb = (nw_i << 4) + s;
                        let t0 = (nw_i << 6) + (s << 2);
                        let w0 = if (nib_mask & 1) != 0 { unsafe { *scratch.w_u16.get_unchecked_mut(t0) = w0_cold }; w0_cold } else { 0 };
                        let w1 = if (nib_mask & 2) != 0 { unsafe { *scratch.w_u16.get_unchecked_mut(t0 + 1) = w0_cold }; w0_cold } else { 0 };
                        let w2 = if (nib_mask & 4) != 0 { unsafe { *scratch.w_u16.get_unchecked_mut(t0 + 2) = w0_cold }; w0_cold } else { 0 };
                        let w3 = if (nib_mask & 8) != 0 { unsafe { *scratch.w_u16.get_unchecked_mut(t0 + 3) = w0_cold }; w0_cold } else { 0 };
                        sum_w += (w0 + w1 + w2 + w3) as u64;
                        let roff = nb * ct.n_v_pad;
                        unsafe {
                            let is_u16 = build_nib_lut_auto(
                                w0,
                                w1,
                                w2,
                                w3,
                                scratch.lut_lo.get_unchecked_mut(n_act),
                                scratch.lut_hi.get_unchecked_mut(n_act),
                            );
                            *scratch.active_nibs.get_unchecked_mut(n_act) = nb as u16;
                            *scratch.active_nib_masks.get_unchecked_mut(n_act) = nib_mask;
                            *scratch.active_row_offs.get_unchecked_mut(n_act) = roff;
                            *scratch.nib_is_u16.get_unchecked_mut(n_act) = is_u16;
                            if is_u16 {
                                *scratch.u16_row_offs.get_unchecked_mut(n_u16) = roff;
                                *scratch.u16_lut_idx.get_unchecked_mut(n_u16) = n_act as u8;
                                n_u16 += 1;
                            } else {
                                *scratch.u8_row_offs.get_unchecked_mut(n_u8) = roff;
                                *scratch.u8_lut_idx.get_unchecked_mut(n_u8) = n_act as u8;
                                n_u8 += 1;
                            }
                        }
                        n_act += 1;
                    }
                    nw_i += 1;
                }
            }
        } else {
            let mut once = [0u64; NW];
            let mut multi = [0u64; NW];
            let mut ge3 = [0u64; NW];
            for r_idx in 0..rem {
                let tv = unsafe { *scratch.top_v.get_unchecked(r_idx) } as usize;
                if tv > 0 {
                    debug_assert!(tv <= ct.half);
                    let mv = &unsafe { ct.masks.get_unchecked(tv) }.w;
                    let mut mw = 0;
                    while mw < NW {
                        let m = mv[mw];
                        ge3[mw] |= multi[mw] & m;
                        multi[mw] |= once[mw] & m;
                        once[mw] |= m;
                        mw += 1;
                    }
                }
            }
            let sh = (1 + (round >> 1)).min(max_sh);
            sum_w = last_sum_w;
            let mut max_w = 0u16;
            let mut changed_w = [0u64; NW];
            let mut mw = 0;
            while mw < NW {
                let uw = uncov.w[mw];
                if uw != 0 {
                    let mut zbits = uw & !once[mw];
                    let mut mbits = uw & multi[mw];
                    changed_w[mw] = zbits | mbits;
                    let base = mw << 6;
                    while zbits != 0 {
                        let b = zbits.trailing_zeros() as usize;
                        zbits &= zbits - 1;
                        let t = base + b;
                        let old_wt = unsafe { *scratch.w_u16.get_unchecked(t) };
                        let new_wt = (old_wt + (old_wt >> sh).max(1)).min(w_cap_hard);
                        unsafe { *scratch.w_u16.get_unchecked_mut(t) = new_wt };
                        sum_w += (new_wt - old_wt) as u64;
                        if new_wt > max_w {
                            max_w = new_wt;
                        }
                    }
                    let g3 = ge3[mw];
                    while mbits != 0 {
                        let b = mbits.trailing_zeros() as usize;
                        mbits &= mbits - 1;
                        let t = base + b;
                        let old_wt = unsafe { *scratch.w_u16.get_unchecked(t) } as u32;
                        let mult = 1 + (((g3 >> b) & 1) as u32);
                        let dec = ((old_wt >> (sh + 1)) * mult).min(old_wt.saturating_sub(1));
                        let new_wt = (old_wt - dec) as u16;
                        unsafe { *scratch.w_u16.get_unchecked_mut(t) = new_wt };
                        sum_w -= dec as u64;
                    }
                }
                mw += 1;
            }
            let rebuild_all_luts = max_w > w_rescale_thresh;
            if rebuild_all_luts {
                prev_kth >>= 1;
                sum_w = 0;
                let mut nw_i = 0;
                while nw_i < NW {
                    let mut uw = uncov.w[nw_i];
                    while uw != 0 {
                        let b = uw.trailing_zeros() as usize;
                        uw &= uw - 1;
                        let t = (nw_i << 6) + b;
                        let wt = (unsafe { *scratch.w_u16.get_unchecked(t) } >> 1).max(1);
                        unsafe { *scratch.w_u16.get_unchecked_mut(t) = wt };
                        sum_w += wt as u64;
                    }
                    nw_i += 1;
                }
            }
            let mut lists_dirty = false;
            for a in 0..n_act {
                unsafe {
                    let nb = *scratch.active_nibs.get_unchecked(a) as usize;
                    let nw_i = nb >> 4;
                    let s = nb & 15;
                    if rebuild_all_luts || ((changed_w[nw_i] >> (s << 2)) & 0xF) != 0 {
                        let nib_mask = *scratch.active_nib_masks.get_unchecked(a);
                        let t0 = (nw_i << 6) + (s << 2);
                        let w0 = if (nib_mask & 1) != 0 { *scratch.w_u16.get_unchecked(t0) } else { 0 };
                        let w1 = if (nib_mask & 2) != 0 { *scratch.w_u16.get_unchecked(t0 + 1) } else { 0 };
                        let w2 = if (nib_mask & 4) != 0 { *scratch.w_u16.get_unchecked(t0 + 2) } else { 0 };
                        let w3 = if (nib_mask & 8) != 0 { *scratch.w_u16.get_unchecked(t0 + 3) } else { 0 };
                        let flag = build_nib_lut_auto(
                            w0,
                            w1,
                            w2,
                            w3,
                            scratch.lut_lo.get_unchecked_mut(a),
                            scratch.lut_hi.get_unchecked_mut(a),
                        );
                        if flag != *scratch.nib_is_u16.get_unchecked(a) {
                            *scratch.nib_is_u16.get_unchecked_mut(a) = flag;
                            lists_dirty = true;
                        }
                    }
                }
            }
            if lists_dirty {
                n_u8 = 0;
                n_u16 = 0;
                for a in 0..n_act {
                    unsafe {
                        let roff = *scratch.active_row_offs.get_unchecked(a);
                        if *scratch.nib_is_u16.get_unchecked(a) {
                            *scratch.u16_row_offs.get_unchecked_mut(n_u16) = roff;
                            *scratch.u16_lut_idx.get_unchecked_mut(n_u16) = a as u8;
                            n_u16 += 1;
                        } else {
                            *scratch.u8_row_offs.get_unchecked_mut(n_u8) = roff;
                            *scratch.u8_lut_idx.get_unchecked_mut(n_u8) = a as u8;
                            n_u8 += 1;
                        }
                    }
                }
            }
        }

        unsafe {
            eval_gains_pattab_split(
                &ct.mask_nibs,
                scratch.u8_row_offs.get_unchecked(..n_u8),
                scratch.u8_lut_idx.get_unchecked(..n_u8),
                scratch.u16_row_offs.get_unchecked(..n_u16),
                scratch.u16_lut_idx.get_unchecked(..n_u16),
                scratch.lut_lo.get_unchecked(..n_act),
                scratch.lut_hi.get_unchecked(..n_act),
                scratch.active_blks.get_unchecked(..n_blks),
                scratch.active_blk_masks.get_unchecked(..n_blks),
                &mut scratch.gains_u16,
            );
        }

        let (top_rem_sum, kth, top0) = extract_top_rem_fast(
            &scratch.gains_u16,
            unsafe { scratch.active_blks.get_unchecked(..n_blks) },
            unsafe { scratch.active_blk_masks.get_unchecked(..n_blks) },
            rem,
            sum_w,
            prev_kth,
            &mut scratch.top_v,
        );
        prev_kth = kth;
        scratch.top[0] = top0 as u64;
        if top_rem_sum < sum_w {
            return WGainStats {
                pruned: true,
                hw_pruned: false,
                deletions: total_deletions,
                rounds,
            };
        }
        last_sum_w = sum_w;
        last_top_sum = top_rem_sum;

        let round_del = prune_e_blocks::<NW>(
            &scratch.gains_u16,
            &mut scratch.active_blks,
            &mut scratch.active_blk_masks,
            &mut n_blks,
            &mut forb.w,
            &mut avail_w,
            sum_w,
            top_rem_sum,
            kth,
        );
        na -= round_del as usize;
        total_deletions += round_del;

        if round_del > 0 && na < rem {
            return WGainStats {
                pruned: true,
                hw_pruned: false,
                deletions: total_deletions,
                rounds,
            };
        }

        if round == 0
            && !reset_done
            && used_warm_r0
            && round_del == 0
            && top_rem_sum.saturating_mul(2) > sum_w.saturating_mul(3)
            && round + 1 < eff_max_rounds
        {
            reset_cold_next = true;
            reset_done = true;
            best_gap = u64::MAX;
            stall_cnt = 0;
            continue;
        }

        if fast_exit >= 1 {
            let gap = ((top_rem_sum - sum_w) << 10) / sum_w.max(1);
            if round_del > 0 || gap + 4 < best_gap {
                best_gap = gap;
                stall_cnt = 0;
            } else {
                stall_cnt += 1;
                if stall_cnt >= 3 {
                    break;
                }
            }
        }

        let should_continue = round + 1 < eff_max_rounds
            && (round_del > 0 || top_rem_sum.saturating_mul(2) <= sum_w.saturating_mul(3));
        if !should_continue {
            break;
        }
    }

    if hw_weighted && rem >= 2 && last_top_sum >= last_sum_w {
        let slack = last_top_sum - last_sum_w;
        if na <= 64 && slack <= scratch.top[0] {
            let m = na;
            let mut sorted = [(0u64, 0u16); 64];
            let mut si = 0usize;
            for wi in 0..NW {
                let mut bits = avail_w[wi];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let v = (wi << 6) + b;
                    sorted[si] = (scratch.gains_u16[v] as u64, v as u16);
                    si += 1;
                }
            }
            sorted[..m].sort_unstable_by(|a, b| b.0.cmp(&a.0));
            let mut feasible = false;
            let mut feas_i = 0usize;
            for i in 0..=(m - rem) {
                let (g0, v0_16) = sorted[i];
                if g0 >= last_sum_w {
                    feasible = true;
                    feas_i = i;
                    break;
                }
                if g0 + ((rem as u64 - 1).saturating_mul(sorted[i + 1].0)) < last_sum_w {
                    break;
                }
                let rem_need = last_sum_w - g0;
                let v0 = v0_16 as usize;
                let m0 = &ct.masks[v0];
                let mut m0_uncov = [0u64; NW];
                let mut nw_i = 0;
                while nw_i < NW {
                    m0_uncov[nw_i] = m0.w[nw_i] & uncov.w[nw_i];
                    nw_i += 1;
                }
                let mut top_res = [0u64; MAX_N];
                let mut kth_res = 0u64;
                for j in (i + 1)..m {
                    let (gj, vj16) = sorted[j];
                    if gj <= kth_res {
                        break;
                    }
                    let mv = &ct.masks[vj16 as usize];
                    let mut ov_w = 0u64;
                    let mut nw_j = 0;
                    while nw_j < NW {
                        let mut bits = m0_uncov[nw_j] & mv.w[nw_j];
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            ov_w += scratch.w_u16[(nw_j << 6) + b] as u64;
                        }
                        nw_j += 1;
                    }
                    let rg = gj - ov_w;
                    if rg > kth_res {
                        let mut pos = rem - 2;
                        while pos > 0 && top_res[pos - 1] < rg {
                            top_res[pos] = top_res[pos - 1];
                            pos -= 1;
                        }
                        top_res[pos] = rg;
                        kth_res = top_res[rem - 2];
                    }
                }
                let res_sum: u64 = top_res[..rem - 1].iter().sum();
                if res_sum >= rem_need {
                    feasible = true;
                    feas_i = i;
                    break;
                }
            }
            if !feasible {
                return WGainStats {
                    pruned: true,
                    hw_pruned: true,
                    deletions: total_deletions,
                    rounds,
                };
            }
            if feas_i > 0 {
                for &(_, vk16) in &sorted[..feas_i] {
                    let vk = vk16 as usize;
                    if !forb.test(vk) {
                        forb.set(vk);
                        avail_w[vk >> 6] &= !(1u64 << (vk & 63));
                        total_deletions += 1;
                        na -= 1;
                    }
                }
                if na < rem {
                    return WGainStats {
                        pruned: true,
                        hw_pruned: true,
                        deletions: total_deletions,
                        rounds,
                    };
                }
                scratch.top[..rem].fill(0);
                scratch.top_v[..rem].fill(0);
                let mut kth2 = 0u64;
                for &(_, v16) in &sorted[feas_i..m] {
                    let g = scratch.gains_u16[v16 as usize] as u64;
                    if g > kth2 {
                        let mut j = rem - 1;
                        while j > 0 && scratch.top[j - 1] < g {
                            scratch.top[j] = scratch.top[j - 1];
                            scratch.top_v[j] = scratch.top_v[j - 1];
                            j -= 1;
                        }
                        scratch.top[j] = g;
                        scratch.top_v[j] = v16;
                        kth2 = scratch.top[rem - 1];
                    }
                }
                last_top_sum = scratch.top[..rem].iter().sum();
                if last_top_sum < last_sum_w {
                    return WGainStats {
                        pruned: true,
                        hw_pruned: true,
                        deletions: total_deletions,
                        rounds,
                    };
                }
            }
        }
    }

    if use_ovlcore && rem >= 2 && na >= 2 && na <= 32 {
        let mut nu = 0usize;
        let mut w_idx = 0;
        while w_idx < NW {
            let mut bits = uncov.w[w_idx];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                scratch.uncov_arr[nu] = ((w_idx << 6) + b) as u16;
                nu += 1;
            }
            w_idx += 1;
        }
        let mut a_arr = [0u16; 32];
        let mut ai = 0usize;
        for wi in 0..NW {
            let mut bits = avail_w[wi];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                a_arr[ai] = ((wi << 6) + b) as u16;
                ai += 1;
            }
        }
        let newly_forb = forb.and_not(&orig_forb);
        for wi in 0..NW {
            let mut bits = newly_forb.w[wi];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                dec_deg_for_v_small::<NW>(ct, (wi << 6) + b, uncov, deg);
            }
        }
        let (opruned, odels) = ovlcore_prune_small::<NW>(
            ct,
            uncov,
            &scratch.uncov_arr[..nu],
            forb,
            deg,
            rem,
            last_sum_w,
            last_top_sum,
            scratch.top[0],
            &a_arr[..ai],
            |v| scratch.gains_u16[v] as u64,
            |t| scratch.w_u16[t] as u64,
        );
        total_deletions += odels;
        if opruned {
            return WGainStats {
                pruned: true,
                hw_pruned: true,
                deletions: total_deletions,
                rounds,
            };
        }
    }

    if let Some(ww) = warm_w_u16.as_deref_mut() {
        let mut nw_i = 0;
        while nw_i < NW {
            let mut uw = uncov.w[nw_i];
            while uw != 0 {
                let b = uw.trailing_zeros() as usize;
                uw &= uw - 1;
                let t = (nw_i << 6) + b;
                ww[t] = scratch.w_u16[t];
            }
            nw_i += 1;
        }
    }

    WGainStats {
        pruned: false,
        hw_pruned: false,
        deletions: total_deletions,
        rounds,
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn wgain_prune_small_pattab<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    allowed_full: &BitSet,
    rem: usize,
    mode: WGainMode,
    pattab_mode: u8,
    use_cap2_init: bool,
    hw_weighted: bool,
    use_ovlcore: bool,
    fast_exit: u8,
    max_rounds: u32,
    mut warm_w_u16: Option<&mut [u16]>,
    pre_r0: Option<QuickCheckSurvived>,
    cv: &[u16],
    deg: &mut [u16],
    scratch: &mut WGainScratch,
) -> WGainStats {
    if uncov.is_zero() {
        return WGainStats::default();
    }
    if rem == 0 {
        return WGainStats {
            pruned: true,
            hw_pruned: false,
            deletions: 0,
            rounds: 1,
        };
    }

    let orig_forb = *forb;
    let defer_deg = matches!(mode, WGainMode::Subgrad | WGainMode::SubgradCap2);

    let mut nu = 0usize;
    let mut w_idx = 0;
    while w_idx < NW {
        let mut bits = uncov.w[w_idx];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            scratch.uncov_arr[nu] = ((w_idx << 6) + b) as u16;
            nu += 1;
        }
        w_idx += 1;
    }

    let mut avail_w = [0u64; NW];
    let mut na = 0usize;
    let mut n_blks = 0usize;
    let mut w_idx = 0;
    while w_idx < NW {
        let avail = allowed_full.w[w_idx] & !forb.w[w_idx];
        avail_w[w_idx] = avail;
        if avail != 0 {
            na += avail.count_ones() as usize;
            if pre_r0.is_none() || matches!(mode, WGainMode::InvDeg | WGainMode::InvDegSq) || pattab_mode == 3 {
                for s in 0..4usize {
                    let m16 = ((avail >> (s << 4)) & 0xFFFF) as u16;
                    if m16 != 0 {
                        scratch.active_blks[n_blks] = ((w_idx << 2) + s) as u16;
                        scratch.active_blk_masks[n_blks] = m16;
                        n_blks += 1;
                    }
                }
            }
        }
        w_idx += 1;
    }

    if na == 0 || na < rem {
        return WGainStats {
            pruned: true,
            hw_pruned: false,
            deletions: 0,
            rounds: 1,
        };
    }

    let silver_uniform = pattab_mode >= 2;
    let u8_mode = pattab_mode == 3;
    let tight255_mode = pattab_mode == 4;
    let w_cap_hard: u16 = if u8_mode {
        (65535usize / ct.max_mask_pop.max(1)).min(63) as u16
    } else if tight255_mode {
        (65535usize / ct.max_mask_pop.max(1)).min(512) as u16
    } else if silver_uniform {
        (65535usize / ct.max_mask_pop.max(1)).min(1024) as u16
    } else {
        (65535usize / ct.max_mask_pop.max(1)).min(2048) as u16
    };
    let w_rescale_thresh: u16 = if u8_mode {
        ((w_cap_hard as u32 * 3) / 4).clamp(16, 48) as u16
    } else if tight255_mode {
        (w_cap_hard / 2).clamp(64, 255)
    } else if silver_uniform {
        (w_cap_hard / 2).clamp(64, 512)
    } else {
        ((w_cap_hard as u32 * 2) / 3).max(64) as u16
    };
    let w0_cold: u16 = if u8_mode {
        24u16.min(w_rescale_thresh)
    } else if tight255_mode {
        48u16.min(w_rescale_thresh)
    } else {
        64u16.min(w_rescale_thresh)
    };
    let w_init_max: u32 = (w_rescale_thresh as u32 / 2).max(32);
    let max_sh = if u8_mode { 3u32 } else { 4u32 };
    let base_max_rounds = max_rounds.clamp(1, 32);
    let eff_max_rounds = if fast_exit >= 2 {
        if rem <= 3 {
            base_max_rounds.min(2)
        } else if rem == 4 {
            base_max_rounds.min(4)
        } else {
            base_max_rounds
        }
    } else {
        base_max_rounds
    };
    let sq_init = matches!(mode, WGainMode::InvDegSq | WGainMode::Subgrad);
    let use_cap2 = mode == WGainMode::SubgradCap2 || use_cap2_init;

    let mut total_deletions = 0u32;
    let mut rounds = 0u32;
    let mut last_sum_w = 0u64;
    let mut last_top_sum = 0u64;
    let mut n_act = 0usize;
    let mut best_gap = u64::MAX;
    let mut stall_cnt = 0u32;
    let mut start_round = 0u32;
    let mut reset_cold_next = false;
    let mut reset_done = false;
    let mut used_warm_r0 = false;

    if let Some(pre) = pre_r0.filter(|_| !u8_mode) {
        rounds = 1;
        last_sum_w = pre.sum_w;
        last_top_sum = pre.top_sum;
        scratch.top[0] = pre.top0;
        n_act = scratch.pre_n_act;
        used_warm_r0 = true;
        // Build active_blks cleanly matching current avail_w
        n_blks = 0;
        let mut wi = 0;
        while wi < NW {
            let av = avail_w[wi];
            if av != 0 {
                for s in 0..4usize {
                    let m16 = ((av >> (s << 4)) & 0xFFFF) as u16;
                    if m16 != 0 {
                        scratch.active_blks[n_blks] = ((wi << 2) + s) as u16;
                        scratch.active_blk_masks[n_blks] = m16;
                        n_blks += 1;
                    }
                }
            }
            wi += 1;
        }
        best_gap = ((pre.top_sum - pre.sum_w) << 10) / pre.sum_w.max(1);
        let cont0 = eff_max_rounds > 1
            && !matches!(mode, WGainMode::InvDeg | WGainMode::InvDegSq)
            && (pre.any_del
                || if silver_uniform {
                    pre.top_sum.saturating_mul(2) <= pre.sum_w.saturating_mul(3)
                } else {
                    pre.top_sum.saturating_mul(5) <= pre.sum_w.saturating_mul(7)
                });
        if cont0 {
            start_round = 1;
        } else if silver_uniform
            && eff_max_rounds > 1
            && !matches!(mode, WGainMode::InvDeg | WGainMode::InvDegSq)
            && !pre.any_del
            && pre.top_sum.saturating_mul(2) > pre.sum_w.saturating_mul(3)
        {
            reset_cold_next = true;
            reset_done = true;
            start_round = 1;
        } else {
            start_round = eff_max_rounds;
        }
    }

    for round in start_round..eff_max_rounds {
        rounds = round + 1;
        let mut sum_w = 0u64;

        if reset_cold_next {
            reset_cold_next = false;
            for &t16 in &scratch.uncov_arr[..nu] {
                let t = t16 as usize;
                scratch.w_u16[t] = w0_cold;
                sum_w += w0_cold as u64;
            }
            for a in 0..n_act {
                let nb = scratch.active_nibs[a] as usize;
                let nib_mask = scratch.active_nib_masks[a];
                let t0 = nb << 2;
                let w0 = if (nib_mask & 1) != 0 { scratch.w_u16[t0] } else { 0 };
                let w1 = if (nib_mask & 2) != 0 { scratch.w_u16[t0 + 1] } else { 0 };
                let w2 = if (nib_mask & 4) != 0 { scratch.w_u16[t0 + 2] } else { 0 };
                let w3 = if (nib_mask & 8) != 0 { scratch.w_u16[t0 + 3] } else { 0 };
                if u8_mode {
                    build_nib_lut_u8(
                        w0 as u8,
                        w1 as u8,
                        w2 as u8,
                        w3 as u8,
                        &mut scratch.lut_u8[a],
                    );
                } else {
                    build_nib_lut(w0, w1, w2, w3, &mut scratch.lut_lo[a], &mut scratch.lut_hi[a]);
                }
            }
        } else if round == 0 || matches!(mode, WGainMode::InvDeg | WGainMode::InvDegSq) {
            if let Some(ref ww) = warm_w_u16 {
                for &t16 in &scratch.uncov_arr[..nu] {
                    let t = t16 as usize;
                    let d = deg[t] as u32;
                    if d == 0 {
                        return WGainStats {
                            pruned: true,
                            hw_pruned: false,
                            deletions: total_deletions,
                            rounds,
                        };
                    }
                    let wt = if ww[t] > 0 {
                        used_warm_r0 = true;
                        ww[t].clamp(1, w_cap_hard)
                    } else if silver_uniform {
                        w0_cold
                    } else if sq_init {
                        ((w_init_max * 4) / (d * d)).clamp(1, w_init_max) as u16
                    } else {
                        ((w_init_max * 2) / d).clamp(1, w_init_max) as u16
                    };
                    scratch.w_u16[t] = wt;
                    sum_w += wt as u64;
                }
            } else if silver_uniform {
                for &t16 in &scratch.uncov_arr[..nu] {
                    let t = t16 as usize;
                    if deg[t] == 0 {
                        return WGainStats {
                            pruned: true,
                            hw_pruned: false,
                            deletions: total_deletions,
                            rounds,
                        };
                    }
                    scratch.w_u16[t] = w0_cold;
                    sum_w += w0_cold as u64;
                }
            } else if use_cap2 {
                for &t16 in &scratch.uncov_arr[..nu] {
                    let t = t16 as usize;
                    if deg[t] == 0 {
                        return WGainStats {
                            pruned: true,
                            hw_pruned: false,
                            deletions: total_deletions,
                            rounds,
                        };
                    }
                    let mut mx = 0u16;
                    for &v16 in &ct.coverers[t] {
                        let v = v16 as usize;
                        if !forb.test(v) {
                            let c = cv[v];
                            if c > mx {
                                mx = c;
                            }
                        }
                    }
                    let wt = ((w_init_max * 2) / (mx.max(1) as u32)).clamp(1, w_init_max) as u16;
                    scratch.w_u16[t] = wt;
                    sum_w += wt as u64;
                }
            } else {
                for &t16 in &scratch.uncov_arr[..nu] {
                    let t = t16 as usize;
                    let d = deg[t] as u32;
                    if d == 0 {
                        return WGainStats {
                            pruned: true,
                            hw_pruned: false,
                            deletions: total_deletions,
                            rounds,
                        };
                    }
                    let wt = if sq_init {
                        ((w_init_max * 4) / (d * d)).clamp(1, w_init_max) as u16
                    } else {
                        ((w_init_max * 2) / d).clamp(1, w_init_max) as u16
                    };
                    scratch.w_u16[t] = wt;
                    sum_w += wt as u64;
                }
            }

            n_act = 0;
            let mut nw_i = 0;
            while nw_i < NW {
                let mut uw = uncov.w[nw_i];
                while uw != 0 {
                    let s = (uw.trailing_zeros() >> 2) as usize;
                    let nib_mask = ((uw >> (s << 2)) & 0xF) as u8;
                    uw &= !(0xFu64 << (s << 2));
                    let nb = (nw_i << 4) + s;
                    let t0 = (nw_i << 6) + (s << 2);
                    let w0 = if (nib_mask & 1) != 0 { scratch.w_u16[t0] } else { 0 };
                    let w1 = if (nib_mask & 2) != 0 { scratch.w_u16[t0 + 1] } else { 0 };
                    let w2 = if (nib_mask & 4) != 0 { scratch.w_u16[t0 + 2] } else { 0 };
                    let w3 = if (nib_mask & 8) != 0 { scratch.w_u16[t0 + 3] } else { 0 };
                    if u8_mode {
                        build_nib_lut_u8(
                            w0 as u8,
                            w1 as u8,
                            w2 as u8,
                            w3 as u8,
                            &mut scratch.lut_u8[n_act],
                        );
                    } else {
                        build_nib_lut(w0, w1, w2, w3, &mut scratch.lut_lo[n_act], &mut scratch.lut_hi[n_act]);
                    }
                    scratch.active_nibs[n_act] = nb as u16;
                    scratch.active_nib_masks[n_act] = nib_mask;
                    n_act += 1;
                }
                nw_i += 1;
            }
        } else {
            let mut once = [0u64; NW];
            let mut multi = [0u64; NW];
            let mut ge3 = [0u64; NW];
            for r_idx in 0..rem {
                let tv = scratch.top_v[r_idx] as usize;
                if tv > 0 {
                    let mv = &ct.masks[tv].w;
                    let mut mw = 0;
                    while mw < NW {
                        let m = mv[mw];
                        ge3[mw] |= multi[mw] & m;
                        multi[mw] |= once[mw] & m;
                        once[mw] |= m;
                        mw += 1;
                    }
                }
            }
            let sh = (1 + (round >> 1)).min(max_sh);
            sum_w = last_sum_w;
            let mut max_w = 0u16;
            let mut changed_w = [0u64; NW];
            let mut mw = 0;
            while mw < NW {
                let uw = uncov.w[mw];
                if uw != 0 {
                    let mut zbits = uw & !once[mw];
                    let mut mbits = uw & multi[mw];
                    changed_w[mw] = zbits | mbits;
                    let base = mw << 6;
                    while zbits != 0 {
                        let b = zbits.trailing_zeros() as usize;
                        zbits &= zbits - 1;
                        let t = base + b;
                        let old_wt = scratch.w_u16[t];
                        let new_wt = (old_wt + (old_wt >> sh).max(1)).min(w_cap_hard);
                        scratch.w_u16[t] = new_wt;
                        sum_w += (new_wt - old_wt) as u64;
                        if new_wt > max_w {
                            max_w = new_wt;
                        }
                    }
                    let g3 = ge3[mw];
                    while mbits != 0 {
                        let b = mbits.trailing_zeros() as usize;
                        mbits &= mbits - 1;
                        let t = base + b;
                        let old_wt = scratch.w_u16[t] as u32;
                        let mult = 1 + (((g3 >> b) & 1) as u32);
                        let dec = ((old_wt >> (sh + 1)) * mult).min(old_wt.saturating_sub(1));
                        let new_wt = (old_wt - dec) as u16;
                        scratch.w_u16[t] = new_wt;
                        sum_w -= dec as u64;
                    }
                }
                mw += 1;
            }
            let rebuild_all_luts = max_w > w_rescale_thresh;
            if rebuild_all_luts {
                sum_w = 0;
                for &t16 in &scratch.uncov_arr[..nu] {
                    let t = t16 as usize;
                    let wt = (scratch.w_u16[t] >> 1).max(1);
                    scratch.w_u16[t] = wt;
                    sum_w += wt as u64;
                }
            }
            for a in 0..n_act {
                let nb = scratch.active_nibs[a] as usize;
                let nw_i = nb >> 4;
                let s = nb & 15;
                if rebuild_all_luts || ((changed_w[nw_i] >> (s << 2)) & 0xF) != 0 {
                    let nib_mask = scratch.active_nib_masks[a];
                    let t0 = (nw_i << 6) + (s << 2);
                    let w0 = if (nib_mask & 1) != 0 { scratch.w_u16[t0] } else { 0 };
                    let w1 = if (nib_mask & 2) != 0 { scratch.w_u16[t0 + 1] } else { 0 };
                    let w2 = if (nib_mask & 4) != 0 { scratch.w_u16[t0 + 2] } else { 0 };
                    let w3 = if (nib_mask & 8) != 0 { scratch.w_u16[t0 + 3] } else { 0 };
                    if u8_mode {
                        build_nib_lut_u8(
                            w0 as u8,
                            w1 as u8,
                            w2 as u8,
                            w3 as u8,
                            &mut scratch.lut_u8[a],
                        );
                    } else {
                        build_nib_lut(w0, w1, w2, w3, &mut scratch.lut_lo[a], &mut scratch.lut_hi[a]);
                    }
                }
            }
        }

        if u8_mode {
            eval_gains_pattab_u8(
                &ct.mask_nibs,
                ct.n_v_pad,
                &scratch.active_nibs[..n_act],
                &scratch.lut_u8[..n_act],
                &scratch.active_blks[..n_blks],
                &scratch.active_blk_masks[..n_blks],
                &mut scratch.gains_u16,
            );
        } else {
            eval_gains_pattab(
                &ct.mask_nibs,
                ct.n_v_pad,
                &scratch.active_nibs[..n_act],
                &scratch.lut_lo[..n_act],
                &scratch.lut_hi[..n_act],
                &scratch.active_blks[..n_blks],
                &scratch.active_blk_masks[..n_blks],
                &mut scratch.gains_u16,
            );
        }

        let (top_rem_sum, kth, top0) = extract_top_rem(
            &scratch.gains_u16,
            &scratch.active_blks[..n_blks],
            &scratch.active_blk_masks[..n_blks],
            rem,
            &mut scratch.top_v,
        );
        scratch.top[0] = top0 as u64;
        if top_rem_sum < sum_w {
            return WGainStats {
                pruned: true,
                hw_pruned: false,
                deletions: total_deletions,
                rounds,
            };
        }
        last_sum_w = sum_w;
        last_top_sum = top_rem_sum;

        let prev_forb_opt = if !defer_deg { Some(*forb) } else { None };
        let round_del = prune_e_blocks::<NW>(
            &scratch.gains_u16,
            &mut scratch.active_blks,
            &mut scratch.active_blk_masks,
            &mut n_blks,
            &mut forb.w,
            &mut avail_w,
            sum_w,
            top_rem_sum,
            kth,
        );
        na -= round_del as usize;
        total_deletions += round_del;

        if round_del > 0 {
            if let Some(prev_f) = prev_forb_opt {
                let df = forb.and_not(&prev_f);
                let mut wi = 0;
                while wi < NW {
                    let mut bits = df.w[wi];
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        dec_deg_for_v_small::<NW>(ct, (wi << 6) + b, uncov, deg);
                    }
                    wi += 1;
                }
            }
            if na < rem {
                return WGainStats {
                    pruned: true,
                    hw_pruned: false,
                    deletions: total_deletions,
                    rounds,
                };
            }
        }

        if silver_uniform
            && round == 0
            && !reset_done
            && used_warm_r0
            && !matches!(mode, WGainMode::InvDeg | WGainMode::InvDegSq)
            && round_del == 0
            && top_rem_sum.saturating_mul(2) > sum_w.saturating_mul(3)
            && round + 1 < eff_max_rounds
        {
            reset_cold_next = true;
            reset_done = true;
            best_gap = u64::MAX;
            stall_cnt = 0;
            continue;
        }

        if fast_exit >= 1 && matches!(mode, WGainMode::Subgrad | WGainMode::SubgradCap2) {
            let gap = ((top_rem_sum - sum_w) << 10) / sum_w.max(1);
            if round_del > 0 || gap + 4 < best_gap {
                best_gap = gap;
                stall_cnt = 0;
            } else {
                stall_cnt += 1;
                if stall_cnt >= 3 {
                    break;
                }
            }
        }

        let should_continue = match mode {
            WGainMode::InvDeg | WGainMode::InvDegSq => {
                round + 1 < eff_max_rounds && round_del > 0
            }
            WGainMode::IterDual | WGainMode::Subgrad | WGainMode::SubgradCap2 => {
                round + 1 < eff_max_rounds
                    && (round_del > 0
                        || if silver_uniform {
                            top_rem_sum.saturating_mul(2) <= sum_w.saturating_mul(3)
                        } else {
                            top_rem_sum.saturating_mul(5) <= sum_w.saturating_mul(7)
                        })
            }
        };
        if !should_continue {
            break;
        }
    }

    if defer_deg && total_deletions > 0 {
        let newly_forb = forb.and_not(&orig_forb);
        let mut wi = 0;
        while wi < NW {
            let mut bits = newly_forb.w[wi];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                dec_deg_for_v_small::<NW>(ct, (wi << 6) + b, uncov, deg);
            }
            wi += 1;
        }
        for &t16 in &scratch.uncov_arr[..nu] {
            if deg[t16 as usize] == 0 {
                return WGainStats {
                    pruned: true,
                    hw_pruned: false,
                    deletions: total_deletions,
                    rounds,
                };
            }
        }
    }

    for &t16 in &scratch.uncov_arr[..nu] {
        let t = t16 as usize;
        scratch.w[t] = scratch.w_u16[t] as u64;
    }
    let mut wi = 0;
    while wi < NW {
        let mut bits = avail_w[wi];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let v = (wi << 6) + b;
            scratch.gains[v] = scratch.gains_u16[v] as u64;
        }
        wi += 1;
    }

    // 6. Optional weighted Hunter–Worsley star overlap tightening + HW-(E) prefix deletion.
    if hw_weighted && rem >= 2 && last_top_sum >= last_sum_w {
        if na < rem {
            return WGainStats {
                pruned: true,
                hw_pruned: true,
                deletions: total_deletions,
                rounds,
            };
        }
        let slack = last_top_sum - last_sum_w;
        if na <= 64 && slack <= scratch.top[0] {
            let m = na;
            let mut sorted = [(0u64, 0u16); 64];
            let mut si = 0usize;
            for wi in 0..NW {
                let mut bits = avail_w[wi];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let v = (wi << 6) + b;
                    sorted[si] = (scratch.gains_u16[v] as u64, v as u16);
                    si += 1;
                }
            }
            sorted[..m].sort_unstable_by(|a, b| b.0.cmp(&a.0));
            let mut feasible = false;
            let mut feas_i = 0usize;
            for i in 0..=(m - rem) {
                let (g0, v0_16) = sorted[i];
                if g0 >= last_sum_w {
                    feasible = true;
                    feas_i = i;
                    break;
                }
                if g0 + ((rem as u64 - 1).saturating_mul(sorted[i + 1].0)) < last_sum_w {
                    break;
                }
                let rem_need = last_sum_w - g0;
                let v0 = v0_16 as usize;
                let m0 = &ct.masks[v0];
                let mut m0_uncov = [0u64; NW];
                let mut nw_i = 0;
                while nw_i < NW {
                    m0_uncov[nw_i] = m0.w[nw_i] & uncov.w[nw_i];
                    nw_i += 1;
                }
                let mut top_res = [0u64; MAX_N];
                let mut kth_res = 0u64;
                for j in (i + 1)..m {
                    let (gj, vj16) = sorted[j];
                    if gj <= kth_res {
                        break;
                    }
                    let mv = &ct.masks[vj16 as usize];
                    let mut ov_w = 0u64;
                    let mut nw_j = 0;
                    while nw_j < NW {
                        let mut bits = m0_uncov[nw_j] & mv.w[nw_j];
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            ov_w += scratch.w_u16[(nw_j << 6) + b] as u64;
                        }
                        nw_j += 1;
                    }
                    let rg = gj - ov_w;
                    if rg > kth_res {
                        let mut pos = rem - 2;
                        while pos > 0 && top_res[pos - 1] < rg {
                            top_res[pos] = top_res[pos - 1];
                            pos -= 1;
                        }
                        top_res[pos] = rg;
                        kth_res = top_res[rem - 2];
                    }
                }
                let res_sum: u64 = top_res[..rem - 1].iter().sum();
                if res_sum >= rem_need {
                    feasible = true;
                    feas_i = i;
                    break;
                }
            }
            if !feasible {
                return WGainStats {
                    pruned: true,
                    hw_pruned: true,
                    deletions: total_deletions,
                    rounds,
                };
            }
            if feas_i > 0 {
                for &(_, vk16) in &sorted[..feas_i] {
                    let vk = vk16 as usize;
                    if !forb.test(vk) {
                        forb.set(vk);
                        avail_w[vk >> 6] &= !(1u64 << (vk & 63));
                        dec_deg_for_v_small::<NW>(ct, vk, uncov, deg);
                        total_deletions += 1;
                        na -= 1;
                    }
                }
                if na < rem {
                    return WGainStats {
                        pruned: true,
                        hw_pruned: true,
                        deletions: total_deletions,
                        rounds,
                    };
                }
                for &t16 in &scratch.uncov_arr[..nu] {
                    if deg[t16 as usize] == 0 {
                        return WGainStats {
                            pruned: true,
                            hw_pruned: true,
                            deletions: total_deletions,
                            rounds,
                        };
                    }
                }
                scratch.top[..rem].fill(0);
                scratch.top_v[..rem].fill(0);
                let mut kth2 = 0u64;
                for &(_, v16) in &sorted[feas_i..m] {
                    let g = scratch.gains_u16[v16 as usize] as u64;
                    if g > kth2 {
                        let mut j = rem - 1;
                        while j > 0 && scratch.top[j - 1] < g {
                            scratch.top[j] = scratch.top[j - 1];
                            scratch.top_v[j] = scratch.top_v[j - 1];
                            j -= 1;
                        }
                        scratch.top[j] = g;
                        scratch.top_v[j] = v16;
                        kth2 = scratch.top[rem - 1];
                    }
                }
                last_top_sum = scratch.top[..rem].iter().sum();
                if last_top_sum < last_sum_w {
                    return WGainStats {
                        pruned: true,
                        hw_pruned: true,
                        deletions: total_deletions,
                        rounds,
                    };
                }
            }
        }
    }

    if use_ovlcore && rem >= 2 && na >= 2 && na <= 32 {
        let mut a_arr = [0u16; 32];
        let mut ai = 0usize;
        for wi in 0..NW {
            let mut bits = avail_w[wi];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                a_arr[ai] = ((wi << 6) + b) as u16;
                ai += 1;
            }
        }
        let (opruned, odels) = ovlcore_prune_small::<NW>(
            ct,
            uncov,
            &scratch.uncov_arr[..nu],
            forb,
            deg,
            rem,
            last_sum_w,
            last_top_sum,
            scratch.top[0],
            &a_arr[..ai],
            |v| scratch.gains_u16[v] as u64,
            |t| scratch.w_u16[t] as u64,
        );
        total_deletions += odels;
        if opruned {
            return WGainStats {
                pruned: true,
                hw_pruned: true,
                deletions: total_deletions,
                rounds,
            };
        }
    }

    if let Some(ww) = warm_w_u16.as_deref_mut() {
        for &t16 in &scratch.uncov_arr[..nu] {
            let t = t16 as usize;
            ww[t] = scratch.w_u16[t];
        }
    }

    WGainStats {
        pruned: false,
        hw_pruned: false,
        deletions: total_deletions,
        rounds,
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub fn wgain_prune_small_ex<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    allowed_full: &BitSet,
    rem: usize,
    mode: WGainMode,
    use_cap2_init: bool,
    hw_weighted: bool,
    max_rounds: u32,
    warm_w: Option<&mut [u64]>,
    cv: &[u16],
    deg: &mut [u16],
    scratch: &mut WGainScratch,
) -> WGainStats {
    wgain_prune_small_ex2::<NW>(
        ct,
        uncov,
        forb,
        allowed_full,
        rem,
        mode,
        use_cap2_init,
        hw_weighted,
        0,
        false,
        0,
        max_rounds,
        warm_w,
        None,
        None,
        cv,
        deg,
        scratch,
    )
}

#[inline]
#[allow(clippy::too_many_arguments)]
pub fn wgain_prune_small_ex2<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    allowed_full: &BitSet,
    rem: usize,
    mode: WGainMode,
    use_cap2_init: bool,
    hw_weighted: bool,
    pattab_mode: u8,
    use_ovlcore: bool,
    fast_exit: u8,
    max_rounds: u32,
    mut warm_w: Option<&mut [u64]>,
    warm_w_u16: Option<&mut [u16]>,
    pre_r0: Option<QuickCheckSurvived>,
    cv: &[u16],
    deg: &mut [u16],
    scratch: &mut WGainScratch,
) -> WGainStats {
    if pattab_mode > 0 && mode != WGainMode::IterDual {
        return wgain_prune_small_pattab::<NW>(
            ct,
            uncov,
            forb,
            allowed_full,
            rem,
            mode,
            pattab_mode,
            use_cap2_init,
            hw_weighted,
            use_ovlcore,
            fast_exit,
            max_rounds,
            warm_w_u16,
            pre_r0,
            cv,
            deg,
            scratch,
        );
    }
    if uncov.is_zero() {
        return WGainStats::default();
    }
    if rem == 0 {
        return WGainStats {
            pruned: true,
            hw_pruned: false,
            deletions: 0,
            rounds: 1,
        };
    }

    debug_assert!(rem <= MAX_N);
    let mut nu = 0usize;
    let mut w_idx = 0;
    while w_idx < NW {
        let mut bits = uncov.w[w_idx];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            scratch.uncov_arr[nu] = ((w_idx << 6) + b) as u16;
            nu += 1;
        }
        w_idx += 1;
    }

    let mut na = 0usize;
    let mut w_idx = 0;
    while w_idx < NW {
        let mut bits = allowed_full.w[w_idx] & !forb.w[w_idx];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            scratch.allowed_arr[na] = ((w_idx << 6) + b) as u16;
            na += 1;
        }
        w_idx += 1;
    }

    if na == 0 {
        return WGainStats {
            pruned: true,
            hw_pruned: false,
            deletions: 0,
            rounds: 1,
        };
    }

    let max_rounds = max_rounds.clamp(1, 32);
    let mut total_deletions = 0u32;
    let mut rounds = 0u32;
    let mut last_sum_w = 0u64;
    let mut last_top_sum = 0u64;

    for round in 0..max_rounds {
        rounds = round + 1;

        // 1+2. Fused live degree check (deg[t] == 0 -> prune) and weight assignment.
        let mut sum_w = 0u64;
        let mut gains_incremental = false;
        match mode {
            WGainMode::InvDeg => {
                for &t16 in &scratch.uncov_arr[..nu] {
                    let t = t16 as usize;
                    let d = deg[t] as u64;
                    debug_assert_eq!(
                        d as u32,
                        SmallBitSet::<NW>::count_bitset_and_not(&ct.coverer_bits[t], forb),
                        "incremental deg mismatch in wgain_small at t={t}"
                    );
                    if d == 0 {
                        return WGainStats {
                            pruned: true,
                            hw_pruned: false,
                            deletions: total_deletions,
                            rounds,
                        };
                    }
                    let wt = SCALE / d;
                    scratch.w[t] = wt;
                    sum_w += wt;
                }
            }
            WGainMode::InvDegSq => {
                for &t16 in &scratch.uncov_arr[..nu] {
                    let t = t16 as usize;
                    let d = deg[t] as u64;
                    debug_assert_eq!(
                        d as u32,
                        SmallBitSet::<NW>::count_bitset_and_not(&ct.coverer_bits[t], forb),
                        "incremental deg mismatch in wgain_small at t={t}"
                    );
                    if d == 0 {
                        return WGainStats {
                            pruned: true,
                            hw_pruned: false,
                            deletions: total_deletions,
                            rounds,
                        };
                    }
                    let wt = (SCALE / (d * d)).max(1);
                    scratch.w[t] = wt;
                    sum_w += wt;
                }
            }
            WGainMode::IterDual => {
                if round == 0 {
                    if let Some(ref ww) = warm_w {
                        for &t16 in &scratch.uncov_arr[..nu] {
                            let t = t16 as usize;
                            let d = deg[t] as u64;
                            if d == 0 {
                                return WGainStats {
                                    pruned: true,
                                    hw_pruned: false,
                                    deletions: total_deletions,
                                    rounds,
                                };
                            }
                            let wt = if ww[t] > 0 {
                                ww[t].clamp(1, MAX_W)
                            } else {
                                (SCALE / (d * d)).max(1)
                            };
                            scratch.w[t] = wt;
                            sum_w += wt;
                        }
                    } else if use_cap2_init {
                        for &t16 in &scratch.uncov_arr[..nu] {
                            let t = t16 as usize;
                            let d = deg[t];
                            debug_assert_eq!(
                                d as u32,
                                SmallBitSet::<NW>::count_bitset_and_not(&ct.coverer_bits[t], forb),
                                "incremental deg mismatch in wgain_small at t={t}"
                            );
                            if d == 0 {
                                return WGainStats {
                                    pruned: true,
                                    hw_pruned: false,
                                    deletions: total_deletions,
                                    rounds,
                                };
                            }
                            let mut mx = 0u16;
                            for &v16 in &ct.coverers[t] {
                                let v = v16 as usize;
                                if !forb.test(v) {
                                    let c = cv[v];
                                    if c > mx {
                                        mx = c;
                                    }
                                }
                            }
                            let wt = (SCALE / (mx as u64)).max(1);
                            scratch.w[t] = wt;
                            sum_w += wt;
                        }
                    } else {
                        for &t16 in &scratch.uncov_arr[..nu] {
                            let t = t16 as usize;
                            let d = deg[t] as u64;
                            debug_assert_eq!(
                                d as u32,
                                SmallBitSet::<NW>::count_bitset_and_not(&ct.coverer_bits[t], forb),
                                "incremental deg mismatch in wgain_small at t={t}"
                            );
                            if d == 0 {
                                return WGainStats {
                                    pruned: true,
                                    hw_pruned: false,
                                    deletions: total_deletions,
                                    rounds,
                                };
                            }
                            let wt = (SCALE / (d * d)).max(1);
                            scratch.w[t] = wt;
                            sum_w += wt;
                        }
                    }
                } else {
                    let top_max = scratch.top[0].max(1);
                    for &t16 in &scratch.uncov_arr[..nu] {
                        let t = t16 as usize;
                        let d = deg[t];
                        debug_assert_eq!(
                            d as u32,
                            SmallBitSet::<NW>::count_bitset_and_not(&ct.coverer_bits[t], forb),
                            "incremental deg mismatch in wgain_small at t={t}"
                        );
                        if d == 0 {
                            return WGainStats {
                                pruned: true,
                                hw_pruned: false,
                                deletions: total_deletions,
                                rounds,
                            };
                        }
                        let mut bg = 1u64;
                        for &v16 in &ct.coverers[t] {
                            let v = v16 as usize;
                            if !forb.test(v) {
                                let g = scratch.gains[v];
                                if g > bg {
                                    bg = g;
                                }
                            }
                        }
                        let boosted = ((scratch.w[t].saturating_mul(top_max)) / bg)
                            .clamp(1, MAX_W);
                        scratch.w[t] = boosted;
                        sum_w += boosted;
                    }
                }
            }
            WGainMode::Subgrad | WGainMode::SubgradCap2 => {
                if round == 0 {
                    let cap2 = mode == WGainMode::SubgradCap2 || use_cap2_init;
                    if let Some(ref ww) = warm_w {
                        for &t16 in &scratch.uncov_arr[..nu] {
                            let t = t16 as usize;
                            let d = deg[t] as u64;
                            if d == 0 {
                                return WGainStats {
                                    pruned: true,
                                    hw_pruned: false,
                                    deletions: total_deletions,
                                    rounds,
                                };
                            }
                            let wt = if ww[t] > 0 {
                                ww[t].clamp(1, MAX_W)
                            } else {
                                (SCALE / (d * d)).max(1)
                            };
                            scratch.w[t] = wt;
                            sum_w += wt;
                        }
                    } else if cap2 {
                        for &t16 in &scratch.uncov_arr[..nu] {
                            let t = t16 as usize;
                            if deg[t] == 0 {
                                return WGainStats {
                                    pruned: true,
                                    hw_pruned: false,
                                    deletions: total_deletions,
                                    rounds,
                                };
                            }
                            let mut mx = 0u16;
                            for &v16 in &ct.coverers[t] {
                                let v = v16 as usize;
                                if !forb.test(v) {
                                    let c = cv[v];
                                    if c > mx {
                                        mx = c;
                                    }
                                }
                            }
                            let wt = (SCALE / (mx.max(1) as u64)).max(1);
                            scratch.w[t] = wt;
                            sum_w += wt;
                        }
                    } else {
                        for &t16 in &scratch.uncov_arr[..nu] {
                            let t = t16 as usize;
                            let d = deg[t] as u64;
                            if d == 0 {
                                return WGainStats {
                                    pruned: true,
                                    hw_pruned: false,
                                    deletions: total_deletions,
                                    rounds,
                                };
                            }
                            let wt = (SCALE / (d * d)).max(1);
                            scratch.w[t] = wt;
                            sum_w += wt;
                        }
                    }
                } else {
                    for &t16 in &scratch.uncov_arr[..nu] {
                        let t = t16 as usize;
                        if deg[t] == 0 {
                            return WGainStats {
                                pruned: true,
                                hw_pruned: false,
                                deletions: total_deletions,
                                rounds,
                            };
                        }
                        scratch.c_star[t] = 0;
                    }
                    for r_idx in 0..rem {
                        let tv = scratch.top_v[r_idx] as usize;
                        if tv > 0 {
                            let mv = &ct.masks[tv];
                            let mut mw = 0;
                            while mw < NW {
                                let mut bits = mv.w[mw] & uncov.w[mw];
                                while bits != 0 {
                                    let b = bits.trailing_zeros() as usize;
                                    bits &= bits - 1;
                                    scratch.c_star[(mw << 6) + b] += 1;
                                }
                                mw += 1;
                            }
                        }
                    }
                    gains_incremental = true;
                    let sh = (1 + (round >> 1)).min(4);
                    for &t16 in &scratch.uncov_arr[..nu] {
                        let t = t16 as usize;
                        let c = scratch.c_star[t];
                        let old_wt = scratch.w[t];
                        if c == 0 {
                            let new_wt = (old_wt + (old_wt >> sh).max(1)).min(MAX_W);
                            let inc = new_wt - old_wt;
                            if inc > 0 {
                                for &v16 in &ct.coverers[t] {
                                    scratch.gains[v16 as usize] += inc;
                                }
                            }
                            scratch.w[t] = new_wt;
                            sum_w += new_wt;
                        } else if c >= 2 {
                            let dec = ((old_wt >> (sh + 1)) * (c as u64 - 1))
                                .min(old_wt.saturating_sub(1));
                            if dec > 0 {
                                for &v16 in &ct.coverers[t] {
                                    scratch.gains[v16 as usize] -= dec;
                                }
                            }
                            let new_wt = old_wt - dec;
                            scratch.w[t] = new_wt;
                            sum_w += new_wt;
                        } else {
                            sum_w += old_wt;
                        }
                    }
                }
            }
        }

        // 3. Accumulate gain[v] = sum_{t in uncov ∩ masks[v]} w[t].
        if !gains_incremental {
            scratch.gains[..=ct.half].fill(0);
            for &t16 in &scratch.uncov_arr[..nu] {
                let t = t16 as usize;
                let wt = scratch.w[t];
                for &v16 in &ct.coverers[t] {
                    scratch.gains[v16 as usize] += wt;
                }
            }
        }

        // 4. Compute top[0..rem] largest gains over allowed_arr[..na] and check (B).
        let top_rem_sum = compute_top_rem(
            &scratch.gains,
            &scratch.allowed_arr[..na],
            rem,
            &mut scratch.top,
            &mut scratch.top_v,
        );
        if top_rem_sum < sum_w {
            return WGainStats {
                pruned: true,
                hw_pruned: false,
                deletions: total_deletions,
                rounds,
            };
        }
        last_sum_w = sum_w;
        last_top_sum = top_rem_sum;

        // 5. O(1)-per-class (E) sibling deletion + in-place compaction of allowed_arr[..na].
        let kth = scratch.top[rem - 1];
        let ub_rem_m1 = top_rem_sum - kth;
        let mut round_del = 0u32;
        let mut new_na = 0usize;
        for idx in 0..na {
            let v16 = scratch.allowed_arr[idx];
            let v = v16 as usize;
            let g = scratch.gains[v];
            if g < kth && g + ub_rem_m1 < sum_w {
                forb.set(v);
                dec_deg_for_v_small::<NW>(ct, v, uncov, deg);
                round_del += 1;
            } else {
                scratch.allowed_arr[new_na] = v16;
                new_na += 1;
            }
        }
        na = new_na;
        total_deletions += round_del;

        if round_del > 0 && na == 0 {
            return WGainStats {
                pruned: true,
                hw_pruned: false,
                deletions: total_deletions,
                rounds,
            };
        }

        let should_continue = match mode {
            WGainMode::InvDeg | WGainMode::InvDegSq => {
                round + 1 < max_rounds && round_del > 0
            }
            WGainMode::IterDual => {
                round + 1 < max_rounds
                    && (round_del > 0
                        || (round < 2 && top_rem_sum.saturating_mul(2) <= sum_w.saturating_mul(3)))
            }
            WGainMode::Subgrad | WGainMode::SubgradCap2 => {
                round + 1 < max_rounds
                    && (round_del > 0 || top_rem_sum.saturating_mul(5) <= sum_w.saturating_mul(7))
            }
        };
        if !should_continue {
            break;
        }
    }

    if let Some(ww) = warm_w.as_deref_mut() {
        for &t16 in &scratch.uncov_arr[..nu] {
            let t = t16 as usize;
            ww[t] = scratch.w[t];
        }
    }

    // 6. Optional weighted Hunter–Worsley star overlap tightening + HW-(E) prefix deletion.
    if hw_weighted && rem >= 2 && last_top_sum >= last_sum_w {
        let m = na;
        if m < rem {
            return WGainStats {
                pruned: true,
                hw_pruned: true,
                deletions: total_deletions,
                rounds,
            };
        }
        let slack = last_top_sum - last_sum_w;
        if m <= 64 && slack <= scratch.top[0] {
            let mut sorted = [(0u64, 0u16); 64];
            for (idx, &v16) in scratch.allowed_arr[..m].iter().enumerate() {
                sorted[idx] = (scratch.gains[v16 as usize], v16);
            }
            sorted[..m].sort_unstable_by(|a, b| b.0.cmp(&a.0));
            let mut feasible = false;
            let mut feas_i = 0usize;
            for i in 0..=(m - rem) {
                let (g0, v0_16) = sorted[i];
                if g0 >= last_sum_w {
                    feasible = true;
                    feas_i = i;
                    break;
                }
                if g0 + ((rem as u64 - 1).saturating_mul(sorted[i + 1].0)) < last_sum_w {
                    break;
                }
                let rem_need = last_sum_w - g0;
                let v0 = v0_16 as usize;
                let m0 = &ct.masks[v0];
                let mut m0_uncov = [0u64; NW];
                let mut nw_i = 0;
                while nw_i < NW {
                    m0_uncov[nw_i] = m0.w[nw_i] & uncov.w[nw_i];
                    nw_i += 1;
                }
                let mut top_res = [0u64; MAX_N];
                let mut kth_res = 0u64;
                for j in (i + 1)..m {
                    let (gj, vj16) = sorted[j];
                    if gj <= kth_res {
                        break;
                    }
                    let vj = vj16 as usize;
                    let mv = &ct.masks[vj];
                    let mut ov_w = 0u64;
                    let mut nw_j = 0;
                    while nw_j < NW {
                        let mut bits = m0_uncov[nw_j] & mv.w[nw_j];
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            ov_w += scratch.w[(nw_j << 6) + b];
                        }
                        nw_j += 1;
                    }
                    let rg = gj - ov_w;
                    if rg > kth_res {
                        let mut pos = rem - 2;
                        while pos > 0 && top_res[pos - 1] < rg {
                            top_res[pos] = top_res[pos - 1];
                            pos -= 1;
                        }
                        top_res[pos] = rg;
                        kth_res = top_res[rem - 2];
                    }
                }
                let res_sum: u64 = top_res[..rem - 1].iter().sum();
                if res_sum >= rem_need {
                    feasible = true;
                    feas_i = i;
                    break;
                }
            }
            if !feasible {
                return WGainStats {
                    pruned: true,
                    hw_pruned: true,
                    deletions: total_deletions,
                    rounds,
                };
            }
            if feas_i > 0 {
                for &(_, vk16) in &sorted[..feas_i] {
                    let vk = vk16 as usize;
                    if !forb.test(vk) {
                        forb.set(vk);
                        dec_deg_for_v_small::<NW>(ct, vk, uncov, deg);
                        total_deletions += 1;
                    }
                }
                if use_ovlcore {
                    let mut new_na = 0usize;
                    for idx in 0..na {
                        let v16 = scratch.allowed_arr[idx];
                        if !forb.test(v16 as usize) {
                            scratch.allowed_arr[new_na] = v16;
                            new_na += 1;
                        }
                    }
                    na = new_na;
                    if na < rem {
                        return WGainStats {
                            pruned: true,
                            hw_pruned: true,
                            deletions: total_deletions,
                            rounds,
                        };
                    }
                    for &t16 in &scratch.uncov_arr[..nu] {
                        if deg[t16 as usize] == 0 {
                            return WGainStats {
                                pruned: true,
                                hw_pruned: true,
                                deletions: total_deletions,
                                rounds,
                            };
                        }
                    }
                    last_top_sum = compute_top_rem(
                        &scratch.gains,
                        &scratch.allowed_arr[..na],
                        rem,
                        &mut scratch.top,
                        &mut scratch.top_v,
                    );
                    if last_top_sum < last_sum_w {
                        return WGainStats {
                            pruned: true,
                            hw_pruned: true,
                            deletions: total_deletions,
                            rounds,
                        };
                    }
                }
            }
        }
    }

    if use_ovlcore && rem >= 2 && na >= 2 && na <= 32 {
        let (opruned, odels) = ovlcore_prune_small::<NW>(
            ct,
            uncov,
            &scratch.uncov_arr[..nu],
            forb,
            deg,
            rem,
            last_sum_w,
            last_top_sum,
            scratch.top[0],
            &scratch.allowed_arr[..na],
            |v| scratch.gains[v],
            |t| scratch.w[t],
        );
        total_deletions += odels;
        if opruned {
            return WGainStats {
                pruned: true,
                hw_pruned: true,
                deletions: total_deletions,
                rounds,
            };
        }
    }

    WGainStats {
        pruned: false,
        hw_pruned: false,
        deletions: total_deletions,
        rounds,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;
    use std::time::Instant;

    /// Exact MRV time selection matching `solver::pick_mrv_time`.
    fn pick_mrv_time(ct: &CoverTables, covered: &BitSet, forb: &BitSet) -> Option<(usize, u32)> {
        let mut best_t = usize::MAX;
        let mut best_deg = u32::MAX;
        for w in 0..ct.nw {
            let mut uncov_w = ct.full.w[w] & !covered.w[w];
            while uncov_w != 0 {
                let b = uncov_w.trailing_zeros() as usize;
                uncov_w &= uncov_w - 1;
                let t = (w << 6) + b;
                let deg = ct.coverer_bits[t].count_and_not(forb, ct.cov_nw);
                if deg == 0 {
                    return Some((t, 0));
                }
                if deg < best_deg {
                    best_deg = deg;
                    best_t = t;
                }
            }
        }
        if best_t == usize::MAX {
            None
        } else {
            Some((best_t, best_deg))
        }
    }

    fn dfs_collect_l1(
        ct: &CoverTables,
        rem: usize,
        covered: BitSet,
        mut forb: BitSet,
        acc: &mut Vec<u32>,
        wgain_mode: Option<WGainMode>,
        scratch: &mut WGainScratch,
        raw_count: &mut u64,
        cover_sets: &mut BTreeSet<Vec<u32>>,
    ) {
        if rem == 0 {
            if covered.is_subset_of(&ct.full, ct.nw) && ct.full.is_subset_of(&covered, ct.nw) {
                *raw_count += 1;
                let mut key = acc.clone();
                key.sort_unstable();
                cover_sets.insert(key);
            }
            return;
        }

        if let Some(mode) = wgain_mode {
            let uncov = ct.full.and_not(&covered, ct.nw);
            let st = wgain_prune(ct, &uncov, &mut forb, rem, mode, scratch);
            if st.pruned {
                return;
            }
        }

        if rem == 1 {
            if let Some(t) = ct.full.first_diff(&covered, ct.nw) {
                let uncov = ct.full.and_not(&covered, ct.nw);
                for &v16 in &ct.coverers[t] {
                    let v = v16 as usize;
                    if forb.test(v) {
                        continue;
                    }
                    if uncov.is_subset_of(&ct.masks[v], ct.nw) {
                        acc.push(v as u32);
                        *raw_count += 1;
                        let mut key = acc.clone();
                        key.sort_unstable();
                        cover_sets.insert(key);
                        acc.pop();
                    }
                }
            } else {
                for v in 1..=ct.half {
                    if forb.test(v) {
                        continue;
                    }
                    acc.push(v as u32);
                    *raw_count += 1;
                    let mut key = acc.clone();
                    key.sort_unstable();
                    cover_sets.insert(key);
                    acc.pop();
                }
            }
            return;
        }

        match pick_mrv_time(ct, &covered, &forb) {
            Some((t, deg)) => {
                if deg == 0 {
                    return;
                }
                let mut cur_forb = forb;
                for &v16 in &ct.coverers[t] {
                    let v = v16 as usize;
                    if cur_forb.test(v) {
                        continue;
                    }
                    let next_cov = covered.or(&ct.masks[v], ct.nw);
                    acc.push(v as u32);
                    dfs_collect_l1(
                        ct,
                        rem - 1,
                        next_cov,
                        cur_forb,
                        acc,
                        wgain_mode,
                        scratch,
                        raw_count,
                        cover_sets,
                    );
                    acc.pop();
                    cur_forb.set(v);
                }
            }
            None => {
                let mut cur_forb = forb;
                for v in 1..=ct.half {
                    if cur_forb.test(v) {
                        continue;
                    }
                    acc.push(v as u32);
                    dfs_collect_l1(
                        ct,
                        rem - 1,
                        covered,
                        cur_forb,
                        acc,
                        wgain_mode,
                        scratch,
                        raw_count,
                        cover_sets,
                    );
                    acc.pop();
                    cur_forb.set(v);
                }
            }
        }
    }

    #[test]
    fn test_wgain_soundness() {
        let cases: &[(usize, u32)] = &[(6, 47), (6, 71), (7, 71), (7, 89)];
        let modes = [
            WGainMode::InvDeg,
            WGainMode::InvDegSq,
            WGainMode::IterDual,
            WGainMode::Subgrad,
            WGainMode::SubgradCap2,
        ];

        for &(n, p) in cases {
            let ct = CoverTables::new(n, p);
            let mut scratch = WGainScratch::new();
            let mut acc = vec![1u32];
            let mut base_count = 0u64;
            let mut base_sets = BTreeSet::new();
            dfs_collect_l1(
                &ct,
                n - 1,
                ct.masks[1],
                BitSet::ZERO,
                &mut acc,
                None,
                &mut scratch,
                &mut base_count,
                &mut base_sets,
            );

            for &mode in &modes {
                let mut acc_m = vec![1u32];
                let mut m_count = 0u64;
                let mut m_sets = BTreeSet::new();
                dfs_collect_l1(
                    &ct,
                    n - 1,
                    ct.masks[1],
                    BitSet::ZERO,
                    &mut acc_m,
                    Some(mode),
                    &mut scratch,
                    &mut m_count,
                    &mut m_sets,
                );
                assert_eq!(
                    m_count, base_count,
                    "l1_covers mismatch for k={}, p={p}, mode={mode:?}",
                    n + 1
                );
                assert_eq!(
                    m_sets, base_sets,
                    "cover sets mismatch for k={}, p={p}, mode={mode:?}",
                    n + 1
                );
            }
            eprintln!(
                "[soundness PASS] k={} (n={n}, p={p}): l1_covers={base_count}, unique_sets={}",
                n + 1,
                base_sets.len()
            );
        }
    }

    /// Reference `capOK` (cut 1 + cut 2) matching `solver.rs` lines 846-901.
    fn cap_ok_pruned(ct: &CoverTables, uncov: &BitSet, forb: &BitSet, rem: usize) -> bool {
        if uncov.is_zero(ct.nw) {
            return false;
        }
        if rem == 0 {
            return true;
        }
        let mut need = 0u32;
        for i in 0..ct.nw {
            need += uncov.w[i].count_ones();
        }
        let mut cv = [0u16; 641];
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
        let tot: u32 = top[..rem].iter().sum();
        if tot < need {
            return true;
        }
        if rem >= 3 {
            let mut lb = 0f64;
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

    #[derive(Clone)]
    struct ResidualNode {
        uncov: BitSet,
        forb: BitSet,
        rem: usize,
    }

    /// Collect `target` realistic residual DFS nodes at `rem_lo..=rem_hi` via authentic
    /// MRV + progressive-forbidding DFS trajectories.
    fn sample_residual_nodes(
        ct: &CoverTables,
        n: usize,
        rem_lo: usize,
        rem_hi: usize,
        target: usize,
    ) -> Vec<ResidualNode> {
        let mut out = Vec::with_capacity(target);
        let mut rng: u64 = 0x9E37_79B9_7F4A_7C15 ^ ((ct.p as u64) << 16) ^ (n as u64);

        let mut attempts = 0usize;
        while out.len() < target && attempts < target * 40 {
            attempts += 1;
            rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let target_rem = rem_lo + ((rng >> 32) as usize) % (rem_hi - rem_lo + 1);

            let mut rem = n - 1;
            let mut covered = ct.masks[1];
            let mut forb = BitSet::ZERO;

            while rem > target_rem {
                let Some((t, deg)) = pick_mrv_time(ct, &covered, &forb) else {
                    break;
                };
                if deg == 0 {
                    break;
                }
                // Pick the j-th allowed coverer of `t`, forbidding earlier siblings 0..j
                rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                // Bias slightly toward earlier/middle siblings as in real DFS traversal
                let pick_idx = ((rng >> 32) as usize) % (deg as usize);
                let mut seen = 0usize;
                let mut chosen = 0usize;
                for &v16 in &ct.coverers[t] {
                    let v = v16 as usize;
                    if forb.test(v) {
                        continue;
                    }
                    if seen == pick_idx {
                        chosen = v;
                        break;
                    }
                    forb.set(v);
                    seen += 1;
                }
                if chosen == 0 {
                    break;
                }
                covered = covered.or(&ct.masks[chosen], ct.nw);
                rem -= 1;
            }

            if rem == target_rem {
                let uncov = ct.full.and_not(&covered, ct.nw);
                if !uncov.is_zero(ct.nw) {
                    out.push(ResidualNode { uncov, forb, rem });
                }
            }
        }
        out
    }

    #[test]
    fn bench_wgain_nodes() {
        let suites: &[(&str, usize, u32, usize, usize)] = &[
            ("k=10 mid", 9, 199, 4, 7),
            ("k=10 tight", 9, 199, 2, 4),
            ("k=13 mid", 12, 307, 6, 9),
            ("k=13 tight", 12, 307, 3, 5),
            ("k=18 mid", 17, 701, 8, 11),
            ("k=18 tight", 17, 701, 4, 7),
            ("k=19 mid", 18, 821, 9, 12),
            ("k=19 tight", 18, 821, 5, 8),
        ];

        for &(sname, n, p, rem_lo, rem_hi) in suites {
            let ct = CoverTables::new(n, p);
            let nodes = sample_residual_nodes(&ct, n, rem_lo, rem_hi, 100);
            assert!(
                !nodes.is_empty(),
                "failed to sample residual nodes for k={}, p={p}",
                n + 1
            );
            let mut scratch = WGainScratch::new();

            // Measure capOK baseline
            let t_cap = Instant::now();
            let mut cap_pruned = 0u32;
            let reps = 100usize;
            for _ in 0..reps {
                for nd in &nodes {
                    if cap_ok_pruned(&ct, &nd.uncov, &nd.forb, nd.rem) {
                        cap_pruned += 1;
                    }
                }
            }
            let cap_us = t_cap.elapsed().as_secs_f64() * 1e6 / ((nodes.len() * reps) as f64);
            let cap_prune_pct = 100.0 * (cap_pruned as f64) / ((nodes.len() * reps) as f64);

            eprintln!(
                "\n=== {sname} (n={n}, p={p}, nodes={}, rem={rem_lo}..={rem_hi}) ===",
                nodes.len()
            );
            eprintln!(
                "  capOK          : prune={:5.1}% | del/node= 0.00 | {:6.3} us/node",
                cap_prune_pct, cap_us
            );

            let configs: &[(&str, WGainMode, bool)] = &[
                ("InvDeg", WGainMode::InvDeg, false),
                ("InvDegSq", WGainMode::InvDegSq, false),
                ("IterDual(DegSq)", WGainMode::IterDual, false),
                ("IterDual(Cap2)", WGainMode::IterDual, true),
                ("Subgrad(DegSq)", WGainMode::Subgrad, false),
                ("Subgrad(Cap2)", WGainMode::SubgradCap2, true),
            ];

            for &(label, mode, cap2_init) in configs {
                let mut pruned = 0u64;
                let mut dels = 0u64;
                let t0 = Instant::now();
                for _ in 0..reps {
                    for nd in &nodes {
                        let mut f = nd.forb;
                        let st = wgain_prune_with_schedule(
                            &ct,
                            &nd.uncov,
                            &mut f,
                            nd.rem,
                            mode,
                            cap2_init,
                            &mut scratch,
                        );
                        if st.pruned {
                            pruned += 1;
                        }
                        dels += st.deletions as u64;
                    }
                }
                let tot_calls = (nodes.len() * reps) as f64;
                let us_per_node = t0.elapsed().as_secs_f64() * 1e6 / tot_calls;
                eprintln!(
                    "  {:15}: prune={:5.1}% | del/node={:5.2} | {:6.3} us/node",
                    label,
                    100.0 * (pruned as f64) / tot_calls,
                    (dels as f64) / tot_calls,
                    us_per_node
                );
            }
        }
    }

    #[test]
    fn test_lower_k_multi_lever_equivalence() {
        use std::collections::HashSet;
        use crate::solver::{
            SolveConfig, SolverOpts, canonical_orbit_key_pub, solve_prime_with_full_opts,
        };

        let cases: &[(usize, u32, &[u32])] = &[
            (6, 71, &[2, 2]),
            (6, 47, &[2, 2, 2]),
            (6, 41, &[2, 2, 2, 7]),
            (7, 71, &[2, 2]),
        ];

        for &(n, p, steps) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 2,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };

            let mut orbit_sets: Vec<(bool, Vec<Vec<u32>>)> = Vec::new();
            for &(ord_lvl, ord_leaf) in &[(0u32, false), (4u32, true)] {
                let norm = |sv: &mut Vec<Vec<u32>>| {
                    for v in sv.iter_mut() {
                        if ord_lvl == 0 {
                            v[1..].sort_unstable();
                        } else {
                            v.sort_unstable();
                        }
                    }
                    sv.sort();
                };

                for &wshift in &[false, true] {
                    let mut base = solve_prime_with_full_opts(
                        &cfg,
                        SolverOpts {
                            orderly_lvl: Some(ord_lvl),
                            orderly_leaf: Some(ord_leaf),
                            wshift: Some(wshift),
                            wgain_mode: Some(0),
                            lpcut: Some(0),
                            lpactive: Some(false),
                            lpwarm: Some(false),
                            lprcf: Some(false),
                            ..SolverOpts::default()
                        },
                    );
                    norm(&mut base.survivors);

                    let wmodes: &[usize] = if wshift { &[1, 2, 3] } else { &[2] };
                    for &wmode in wmodes {
                        let mut stacked = solve_prime_with_full_opts(
                            &cfg,
                            SolverOpts {
                                orderly_lvl: Some(ord_lvl),
                                orderly_leaf: Some(ord_leaf),
                                wshift: Some(wshift),
                                wgain_mode: Some(wmode),
                                lpcut: Some(3),
                                lpcut_max: Some(20),
                                lpactive: Some(true),
                                lprcf: Some(true),
                                ..SolverOpts::default()
                            },
                        );
                        norm(&mut stacked.survivors);
                        assert_eq!(
                            stacked.empty, base.empty,
                            "empty mismatch n={n} p={p} ord={ord_lvl} wshift={wshift} wgain={wmode}"
                        );
                        assert_eq!(
                            stacked.level1_covers, base.level1_covers,
                            "l1_covers mismatch n={n} p={p} ord={ord_lvl} wshift={wshift} wgain={wmode}"
                        );
                        assert_eq!(
                            stacked.survivors, base.survivors,
                            "survivors mismatch n={n} p={p} ord={ord_lvl} wshift={wshift} wgain={wmode}"
                        );
                        assert!(
                            stacked.lp_calls > 0,
                            "expected lp_calls > 0 for n={n} p={p} ord={ord_lvl}"
                        );
                        assert!(
                            stacked.wgain_prunes > 0 || stacked.wgain_dels > 0,
                            "expected wgain activity for n={n} p={p} ord={ord_lvl} wgain={wmode}"
                        );
                        if wshift && wmode == 2 {
                            orbit_sets.push((stacked.empty, stacked.survivors));
                        }
                    }
                }
            }

            // Cross-check orderly=0 vs orderly=4 orbit equivalence with all levers active.
            assert_eq!(orbit_sets.len(), 2);
            assert_eq!(orbit_sets[0].0, orbit_sets[1].0);
            let q = steps.iter().product::<u32>() * p;
            let orb0: HashSet<Vec<u32>> = orbit_sets[0]
                .1
                .iter()
                .map(|v| canonical_orbit_key_pub(v, q))
                .collect();
            let orb4: HashSet<Vec<u32>> = orbit_sets[1]
                .1
                .iter()
                .map(|v| canonical_orbit_key_pub(v, q))
                .collect();
            assert_eq!(orb0, orb4, "orbit mismatch n={n} p={p}");
        }
    }

    #[test]
    fn test_wgain_inc_matches_exact() {
        for &(n, p, rem_lo, rem_hi) in &[(9usize, 199u32, 3usize, 7usize), (12, 307, 3, 8)] {
            let ct = CoverTables::new(n, p);
            let nodes = sample_residual_nodes(&ct, n, rem_lo, rem_hi, 100);
            let mut scr1 = WGainScratch::new();
            let mut scr2 = WGainScratch::new();
            for nd in &nodes {
                let mut cv = [0u16; 641];
                for v in 1..=ct.half {
                    let mut c = 0u32;
                    for i in 0..ct.nw {
                        c += (ct.masks[v].w[i] & nd.uncov.w[i]).count_ones();
                    }
                    cv[v] = c as u16;
                }
                let mut deg0 = [0u16; 640];
                for t in 0..ct.half {
                    if nd.uncov.test(t) {
                        deg0[t] = ct.coverer_bits[t].count_and_not(&nd.forb, ct.cov_nw) as u16;
                    }
                }
                for &mode in &[
                    WGainMode::InvDeg,
                    WGainMode::InvDegSq,
                    WGainMode::IterDual,
                    WGainMode::Subgrad,
                    WGainMode::SubgradCap2,
                ] {
                    for &cap2_init in &[false, true] {
                        let mut f1 = nd.forb;
                        let mut f2 = nd.forb;
                        let mut d2 = deg0;
                        let st1 = wgain_prune_with_schedule(
                            &ct, &nd.uncov, &mut f1, nd.rem, mode, cap2_init, &mut scr1,
                        );
                        let st2 = wgain_prune_inc(
                            &ct, &nd.uncov, &mut f2, nd.rem, mode, cap2_init, false, &cv, &mut d2, &mut scr2,
                        );
                        assert_eq!(st1, st2);
                        assert_eq!(f1, f2);
                        if !st2.pruned {
                            for t in 0..ct.half {
                                if nd.uncov.test(t) {
                                    assert_eq!(
                                        d2[t] as u32,
                                        ct.coverer_bits[t].count_and_not(&f2, ct.cov_nw),
                                        "deg mismatch at t={t}"
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn test_pattab_neon_matches_scalar() {
        for &(n, p) in &[(7usize, 43u32), (11, 199), (17, 719)] {
            let ct = CoverTables::new(n, p);
            let mut scr = WGainScratch::new();
            let nw = ct.nw;
            let mut seed = 0x9e37_79b9_7f4a_7c15u64 ^ ((n as u64) << 16) ^ (p as u64);
            let mut next_u64 = || {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed
            };
            let w_cap_hard: u16 = (65535usize / ct.max_mask_pop.max(1)).min(1024) as u16;
            let mut allowed_full = BitSet::ZERO;
            for v in 1..=ct.half {
                allowed_full.set(v);
            }

            for _trial in 0..8 {
                let mut uncov = BitSet::ZERO;
                let mut forb = BitSet::ZERO;
                for w in 0..nw {
                    uncov.w[w] = ct.full.w[w] & next_u64();
                }
                for w in 0..ct.cov_nw {
                    forb.w[w] = allowed_full.w[w] & (next_u64() & next_u64());
                }
                forb.set(0);
                for t in 0..ct.half {
                    scr.w_u16[t] = if uncov.test(t) {
                        ((next_u64() % w_cap_hard as u64) + 1) as u16
                    } else {
                        0
                    };
                }
                let mut n_act = 0usize;
                for w_i in 0..nw {
                    let mut uw = uncov.w[w_i];
                    while uw != 0 {
                        let s = (uw.trailing_zeros() >> 2) as usize;
                        let nib_mask = ((uw >> (s << 2)) & 0xF) as usize;
                        uw &= !(0xFu64 << (s << 2));
                        let nb = (w_i << 4) + s;
                        let t0 = (w_i << 6) + (s << 2);
                        let w0 = if (nib_mask & 1) != 0 { scr.w_u16[t0] } else { 0 };
                        let w1 = if (nib_mask & 2) != 0 { scr.w_u16[t0 + 1] } else { 0 };
                        let w2 = if (nib_mask & 4) != 0 { scr.w_u16[t0 + 2] } else { 0 };
                        let w3 = if (nib_mask & 8) != 0 { scr.w_u16[t0 + 3] } else { 0 };
                        let w01 = w0 + w1;
                        let w23 = w2 + w3;
                        let vals: [u16; 16] = [
                            0,
                            w0,
                            w1,
                            w01,
                            w2,
                            w0 + w2,
                            w1 + w2,
                            w01 + w2,
                            w3,
                            w0 + w3,
                            w1 + w3,
                            w01 + w3,
                            w23,
                            w0 + w23,
                            w1 + w23,
                            w01 + w23,
                        ];
                        for q in 0..16 {
                            scr.lut_lo[n_act][q] = vals[q] as u8;
                            scr.lut_hi[n_act][q] = (vals[q] >> 8) as u8;
                        }
                        scr.active_nibs[n_act] = nb as u16;
                        n_act += 1;
                    }
                }
                let mut n_blks = 0usize;
                for w_i in 0..ct.cov_nw {
                    let word = allowed_full.w[w_i] & !forb.w[w_i];
                    if word != 0 {
                        for s in 0..4usize {
                            let m16 = ((word >> (s << 4)) & 0xFFFF) as u16;
                            if m16 != 0 {
                                scr.active_blks[n_blks] = ((w_i << 2) + s) as u16;
                                scr.active_blk_masks[n_blks] = m16;
                                n_blks += 1;
                            }
                        }
                    }
                }
                scr.gains_u16.fill(0xFFFF);
                eval_gains_pattab(
                    &ct.mask_nibs,
                    ct.n_v_pad,
                    &scr.active_nibs[..n_act],
                    &scr.lut_lo[..n_act],
                    &scr.lut_hi[..n_act],
                    &scr.active_blks[..n_blks],
                    &scr.active_blk_masks[..n_blks],
                    &mut scr.gains_u16,
                );
                for bi in 0..n_blks {
                    let base = (scr.active_blks[bi] as usize) << 4;
                    let m16 = scr.active_blk_masks[bi];
                    for r in 0..16 {
                        let v = base + r;
                        if ((m16 >> r) & 1) == 0 {
                            assert_eq!(scr.gains_u16[v], 0, "masked lane not zero n={n} p={p} v={v}");
                        }
                    }
                }
                for v in 1..=ct.half {
                    if !forb.test(v) {
                        let mut expected = 0u32;
                        for w_i in 0..nw {
                            let mut bits = ct.masks[v].w[w_i] & uncov.w[w_i];
                            while bits != 0 {
                                let b = bits.trailing_zeros() as usize;
                                bits &= bits - 1;
                                expected += scr.w_u16[(w_i << 6) + b] as u32;
                            }
                        }
                        assert_eq!(
                            scr.gains_u16[v] as u32, expected,
                            "pattab mismatch n={n} p={p} v={v}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn test_pattab_u8_top_and_prune_e_neon() {
        for &(n, p) in &[(7usize, 43u32), (11, 199), (14, 379), (17, 719)] {
            let ct = CoverTables::new(n, p);
            let nw = ct.nw;
            let mut scr = WGainScratch::new();
            let mut seed = 0x5A17_C0DE_9911_2233u64 ^ ((n as u64) << 16) ^ (p as u64);
            let mut next_u64 = || {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed
            };
            let w_cap_hard: u16 = (65535usize / ct.max_mask_pop.max(1)).min(63) as u16;
            let mut allowed_full = BitSet::ZERO;
            for v in 1..=ct.half {
                allowed_full.set(v);
            }
            for trial in 0..8 {
                let mut uncov = BitSet::ZERO;
                let mut forb = BitSet::ZERO;
                for w in 0..nw {
                    uncov.w[w] = ct.full.w[w] & next_u64();
                }
                for w in 0..ct.cov_nw {
                    forb.w[w] = allowed_full.w[w] & (next_u64() & next_u64());
                }
                forb.set(0);
                let mut sum_w = 0u64;
                for t in 0..ct.half {
                    if uncov.test(t) {
                        let wt = ((next_u64() % w_cap_hard as u64) + 1) as u16;
                        scr.w_u16[t] = wt;
                        sum_w += wt as u64;
                    } else {
                        scr.w_u16[t] = 0;
                    }
                }
                let mut n_act = 0usize;
                for w_i in 0..nw {
                    let mut uw = uncov.w[w_i];
                    while uw != 0 {
                        let s = (uw.trailing_zeros() >> 2) as usize;
                        let nib_mask = ((uw >> (s << 2)) & 0xF) as usize;
                        uw &= !(0xFu64 << (s << 2));
                        let nb = (w_i << 4) + s;
                        let t0 = (w_i << 6) + (s << 2);
                        let w0 = if (nib_mask & 1) != 0 { scr.w_u16[t0] as u8 } else { 0 };
                        let w1 = if (nib_mask & 2) != 0 { scr.w_u16[t0 + 1] as u8 } else { 0 };
                        let w2 = if (nib_mask & 4) != 0 { scr.w_u16[t0 + 2] as u8 } else { 0 };
                        let w3 = if (nib_mask & 8) != 0 { scr.w_u16[t0 + 3] as u8 } else { 0 };
                        build_nib_lut_u8(w0, w1, w2, w3, &mut scr.lut_u8[n_act]);
                        scr.active_nibs[n_act] = nb as u16;
                        n_act += 1;
                    }
                }
                let mut avail = [0u64; 10];
                let mut n_blks = 0usize;
                let mut na = 0usize;
                for w_i in 0..ct.cov_nw {
                    let word = allowed_full.w[w_i] & !forb.w[w_i];
                    avail[w_i] = word;
                    if word != 0 {
                        na += word.count_ones() as usize;
                        for s in 0..4usize {
                            let m16 = ((word >> (s << 4)) & 0xFFFF) as u16;
                            if m16 != 0 {
                                scr.active_blks[n_blks] = ((w_i << 2) + s) as u16;
                                scr.active_blk_masks[n_blks] = m16;
                                n_blks += 1;
                            }
                        }
                    }
                }
                if na < 4 {
                    continue;
                }
                scr.gains_u16.fill(0xFFFF);
                eval_gains_pattab_u8(
                    &ct.mask_nibs,
                    ct.n_v_pad,
                    &scr.active_nibs[..n_act],
                    &scr.lut_u8[..n_act],
                    &scr.active_blks[..n_blks],
                    &scr.active_blk_masks[..n_blks],
                    &mut scr.gains_u16,
                );
                let mut g_ref = scr.gains_u16;
                eval_gains_pattab_u8_scalar(
                    &ct.mask_nibs,
                    ct.n_v_pad,
                    &scr.active_nibs[..n_act],
                    &scr.lut_u8[..n_act],
                    &scr.active_blks[..n_blks],
                    &scr.active_blk_masks[..n_blks],
                    &mut g_ref,
                );
                assert_eq!(scr.gains_u16, g_ref, "u8 LUT mismatch n={n} p={p}");

                for rem in [1usize, 2, 3, (n - 2).min(na)] {
                    let mut tv_neon = [0u16; MAX_N];
                    let mut tv_scal = [0u16; MAX_N];
                    let r_neon = extract_top_rem(
                        &scr.gains_u16,
                        &scr.active_blks[..n_blks],
                        &scr.active_blk_masks[..n_blks],
                        rem,
                        &mut tv_neon,
                    );
                    let r_scal = extract_top_rem_scalar(
                        &scr.gains_u16,
                        &scr.active_blks[..n_blks],
                        &scr.active_blk_masks[..n_blks],
                        rem,
                        &mut tv_scal,
                    );
                    assert_eq!(r_neon, r_scal, "top_rem mismatch n={n} p={p} rem={rem}");
                    assert_eq!(tv_neon[..rem], tv_scal[..rem], "top_v mismatch n={n} p={p} rem={rem}");

                    let top_sum = r_neon.0;
                    let kth = r_neon.1;
                    let test_sum_w = if trial % 2 == 0 && top_sum > kth as u64 {
                        top_sum.saturating_sub((kth as u64) / 2).max(1)
                    } else {
                        sum_w.min(top_sum)
                    };
                    let mut b1 = scr.active_blks;
                    let mut m1 = scr.active_blk_masks;
                    let mut nb1 = n_blks;
                    let mut forb1 = forb.w[..10].try_into().unwrap();
                    let mut av1: [u64; 10] = avail;
                    let mut b2 = scr.active_blks;
                    let mut m2 = scr.active_blk_masks;
                    let mut nb2 = n_blks;
                    let mut forb2 = forb1;
                    let mut av2: [u64; 10] = avail;
                    let d1 = prune_e_blocks::<10>(
                        &scr.gains_u16,
                        &mut b1,
                        &mut m1,
                        &mut nb1,
                        &mut forb1,
                        &mut av1,
                        test_sum_w,
                        top_sum,
                        kth,
                    );
                    let d2 = prune_e_blocks_scalar::<10>(
                        &scr.gains_u16,
                        &mut b2,
                        &mut m2,
                        &mut nb2,
                        &mut forb2,
                        &mut av2,
                        test_sum_w,
                        top_sum,
                        kth,
                    );
                    assert_eq!(d1, d2);
                    assert_eq!(nb1, nb2);
                    assert_eq!(b1[..nb1], b2[..nb2]);
                    assert_eq!(m1[..nb1], m2[..nb2]);
                    assert_eq!(forb1, forb2);
                    assert_eq!(av1, av2);
                }
            }
        }
    }

    #[test]
    fn test_pattab_split_neon() {
        for &(n, p) in &[(7usize, 43u32), (11, 199), (14, 379), (17, 719)] {
            let ct = CoverTables::new(n, p);
            let nw = ct.nw;
            let mut scr = WGainScratch::new();
            let mut seed = 0xD00D_BEEF_1234_5678u64 ^ ((n as u64) << 16) ^ (p as u64);
            let mut next_u64 = || {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed
            };
            let w_cap_hard: u16 = (65535usize / ct.max_mask_pop.max(1)).min(1024) as u16;
            let mut allowed_full = BitSet::ZERO;
            for v in 1..=ct.half {
                allowed_full.set(v);
            }
            for mode in 0..4usize {
                let mut uncov = BitSet::ZERO;
                let mut forb = BitSet::ZERO;
                for w in 0..nw {
                    uncov.w[w] = ct.full.w[w] & next_u64();
                }
                for w in 0..ct.cov_nw {
                    forb.w[w] = allowed_full.w[w] & (next_u64() & next_u64());
                }
                forb.set(0);
                for t in 0..ct.half {
                    if uncov.test(t) {
                        // mode 0/1: all weights <= 63 so sum <= 252 (exercises n_u16 == 0 6-block fast path);
                        // mode 2/3: mixed up to w_cap_hard (exercises mixed u8 + u16 path).
                        let lim = if mode < 2 { 63u64.min(w_cap_hard as u64) } else { w_cap_hard as u64 };
                        scr.w_u16[t] = ((next_u64() % lim) + 1) as u16;
                    } else {
                        scr.w_u16[t] = 0;
                    }
                }
                let mut n_act = 0usize;
                let mut n_u8 = 0usize;
                let mut n_u16 = 0usize;
                for w_i in 0..nw {
                    let mut uw = uncov.w[w_i];
                    while uw != 0 {
                        let s = (uw.trailing_zeros() >> 2) as usize;
                        let nib_mask = ((uw >> (s << 2)) & 0xF) as usize;
                        uw &= !(0xFu64 << (s << 2));
                        let nb = (w_i << 4) + s;
                        let t0 = (w_i << 6) + (s << 2);
                        let w0 = if (nib_mask & 1) != 0 { scr.w_u16[t0] } else { 0 };
                        let w1 = if (nib_mask & 2) != 0 { scr.w_u16[t0 + 1] } else { 0 };
                        let w2 = if (nib_mask & 4) != 0 { scr.w_u16[t0 + 2] } else { 0 };
                        let w3 = if (nib_mask & 8) != 0 { scr.w_u16[t0 + 3] } else { 0 };
                        let roff = nb * ct.n_v_pad;
                        let is_u16 = build_nib_lut_auto(
                            w0,
                            w1,
                            w2,
                            w3,
                            &mut scr.lut_lo[n_act],
                            &mut scr.lut_hi[n_act],
                        );
                        scr.active_nibs[n_act] = nb as u16;
                        scr.active_row_offs[n_act] = roff;
                        scr.nib_is_u16[n_act] = is_u16;
                        if is_u16 {
                            scr.u16_row_offs[n_u16] = roff;
                            scr.u16_lut_idx[n_u16] = n_act as u8;
                            n_u16 += 1;
                        } else {
                            scr.u8_row_offs[n_u8] = roff;
                            scr.u8_lut_idx[n_u8] = n_act as u8;
                            n_u8 += 1;
                        }
                        n_act += 1;
                    }
                }
                if mode < 2 {
                    assert_eq!(n_u16, 0);
                }
                let mut n_blks = 0usize;
                let mut na = 0usize;
                for w_i in 0..ct.cov_nw {
                    let word = allowed_full.w[w_i] & !forb.w[w_i];
                    if word != 0 {
                        na += word.count_ones() as usize;
                        for s in 0..4usize {
                            let m16 = ((word >> (s << 4)) & 0xFFFF) as u16;
                            if m16 != 0 {
                                scr.active_blks[n_blks] = ((w_i << 2) + s) as u16;
                                scr.active_blk_masks[n_blks] = m16;
                                n_blks += 1;
                            }
                        }
                    }
                }
                if na < 4 {
                    continue;
                }
                scr.gains_u16.fill(0xFFFF);
                eval_gains_pattab_split(
                    &ct.mask_nibs,
                    &scr.u8_row_offs[..n_u8],
                    &scr.u8_lut_idx[..n_u8],
                    &scr.u16_row_offs[..n_u16],
                    &scr.u16_lut_idx[..n_u16],
                    &scr.lut_lo[..n_act],
                    &scr.lut_hi[..n_act],
                    &scr.active_blks[..n_blks],
                    &scr.active_blk_masks[..n_blks],
                    &mut scr.gains_u16,
                );
                let mut g_ref = [0xFFFFu16; 656];
                eval_gains_pattab_split_scalar(
                    &ct.mask_nibs,
                    &scr.u8_row_offs[..n_u8],
                    &scr.u8_lut_idx[..n_u8],
                    &scr.u16_row_offs[..n_u16],
                    &scr.u16_lut_idx[..n_u16],
                    &scr.lut_lo[..n_act],
                    &scr.lut_hi[..n_act],
                    &scr.active_blks[..n_blks],
                    &scr.active_blk_masks[..n_blks],
                    &mut g_ref,
                );
                assert_eq!(scr.gains_u16, g_ref, "split eval mismatch n={n} p={p} mode={mode}");
            }
        }
    }

    #[test]
    fn test_pattab_fast_top_neon() {
        for &(n, p) in &[(7usize, 43u32), (11, 199), (14, 379), (17, 719)] {
            let ct = CoverTables::new(n, p);
            let nw = ct.nw;
            let mut scr = WGainScratch::new();
            let mut seed = 0xFA57_7091_CAFE_BEEFu64 ^ ((n as u64) << 16) ^ (p as u64);
            let mut next_u64 = || {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                seed
            };
            let mut allowed_full = BitSet::ZERO;
            for v in 1..=ct.half {
                allowed_full.set(v);
            }
            for case_kind in 0..7usize {
                let mut forb = BitSet::ZERO;
                for w in 0..ct.cov_nw {
                    forb.w[w] = if case_kind == 4 || case_kind == 5 {
                        0
                    } else {
                        allowed_full.w[w] & (next_u64() & next_u64())
                    };
                }
                forb.set(0);
                let mut n_blks = 0usize;
                let mut na = 0usize;
                for w_i in 0..ct.cov_nw {
                    let word = allowed_full.w[w_i] & !forb.w[w_i];
                    if word != 0 {
                        na += word.count_ones() as usize;
                        for s in 0..4usize {
                            let m16 = ((word >> (s << 4)) & 0xFFFF) as u16;
                            if m16 != 0 {
                                scr.active_blks[n_blks] = ((w_i << 2) + s) as u16;
                                scr.active_blk_masks[n_blks] = m16;
                                n_blks += 1;
                            }
                        }
                    }
                }
                if na == 0 {
                    continue;
                }
                assert!(n_blks >= 6 || n < 11, "unexpected small n_blks={n_blks}");
                scr.gains_u16.fill(0);
                let mut nz_placed = 0usize;
                for bi in 0..n_blks {
                    let base = (scr.active_blks[bi] as usize) << 4;
                    let m16 = scr.active_blk_masks[bi];
                    for r in 0..16 {
                        if ((m16 >> r) & 1) != 0 {
                            scr.gains_u16[base + r] = match case_kind {
                                0 => 0, // all zeros
                                1 => 17, // all tied
                                2 => {
                                    // < rem nonzero
                                    if nz_placed < 2 && (next_u64() & 1) == 0 {
                                        nz_placed += 1;
                                        ((next_u64() % 500) + 1) as u16
                                    } else {
                                        0
                                    }
                                }
                                3 => ((next_u64() % 65535) + 1) as u16, // full range
                                4 => 42, // >48 tied at 42
                                5 => u16::MAX, // >48 tied at u16::MAX
                                _ => {
                                    // mixed + u8_row + u16_row exercise via eval_gains
                                    ((next_u64() % 300) + 1) as u16
                                }
                            };
                        }
                    }
                }
                // Exercise eval_gains_pattab_split with n_u16 > 0 and n_blks >= 6 too
                if case_kind == 6 && nw > 0 {
                    let mut n_act = 0usize;
                    let mut n_u8 = 0usize;
                    let mut n_u16 = 0usize;
                    let mut uncov = BitSet::ZERO;
                    for w in 0..nw {
                        uncov.w[w] = ct.full.w[w] & next_u64();
                    }
                    for t in 0..ct.half {
                        scr.w_u16[t] = if uncov.test(t) {
                            ((next_u64() % 400) + 1) as u16
                        } else {
                            0
                        };
                    }
                    for w_i in 0..nw {
                        let mut uw = uncov.w[w_i];
                        while uw != 0 {
                            let s = (uw.trailing_zeros() >> 2) as usize;
                            let nib_mask = ((uw >> (s << 2)) & 0xF) as usize;
                            uw &= !(0xFu64 << (s << 2));
                            let nb = (w_i << 4) + s;
                            let t0 = (w_i << 6) + (s << 2);
                            let w0 = if (nib_mask & 1) != 0 { scr.w_u16[t0] } else { 0 };
                            let w1 = if (nib_mask & 2) != 0 { scr.w_u16[t0 + 1] } else { 0 };
                            let w2 = if (nib_mask & 4) != 0 { scr.w_u16[t0 + 2] } else { 0 };
                            let w3 = if (nib_mask & 8) != 0 { scr.w_u16[t0 + 3] } else { 0 };
                            let roff = nb * ct.n_v_pad;
                            let is_u16 = build_nib_lut_auto(
                                w0, w1, w2, w3, &mut scr.lut_lo[n_act], &mut scr.lut_hi[n_act],
                            );
                            if is_u16 {
                                scr.u16_row_offs[n_u16] = roff;
                                scr.u16_lut_idx[n_u16] = n_act as u8;
                                n_u16 += 1;
                            } else {
                                scr.u8_row_offs[n_u8] = roff;
                                scr.u8_lut_idx[n_u8] = n_act as u8;
                                n_u8 += 1;
                            }
                            n_act += 1;
                        }
                    }
                    scr.gains_u16.fill(0xFFFF);
                    eval_gains_pattab_split(
                        &ct.mask_nibs,
                        &scr.u8_row_offs[..n_u8],
                        &scr.u8_lut_idx[..n_u8],
                        &scr.u16_row_offs[..n_u16],
                        &scr.u16_lut_idx[..n_u16],
                        &scr.lut_lo[..n_act],
                        &scr.lut_hi[..n_act],
                        &scr.active_blks[..n_blks],
                        &scr.active_blk_masks[..n_blks],
                        &mut scr.gains_u16,
                    );
                    let mut g_ref = [0xFFFFu16; 656];
                    eval_gains_pattab_split_scalar(
                        &ct.mask_nibs,
                        &scr.u8_row_offs[..n_u8],
                        &scr.u8_lut_idx[..n_u8],
                        &scr.u16_row_offs[..n_u16],
                        &scr.u16_lut_idx[..n_u16],
                        &scr.lut_lo[..n_act],
                        &scr.lut_hi[..n_act],
                        &scr.active_blks[..n_blks],
                        &scr.active_blk_masks[..n_blks],
                        &mut g_ref,
                    );
                    assert_eq!(scr.gains_u16, g_ref, "split 6-blk eval mismatch case=6 n={n} p={p}");
                    // Zero out unused positions so gains_u16 matches extract_top_rem invariant
                    for v in 0..656 {
                        if v == 0 || v > ct.half || forb.test(v) {
                            scr.gains_u16[v] = 0;
                        }
                    }
                }

                for rem in [1usize, 2, 3, 5.min(na), (n.min(17)).min(na)] {
                    let mut tv_ref = [0u16; MAX_N];
                    let r_ref = extract_top_rem_scalar(
                        &scr.gains_u16,
                        &scr.active_blks[..n_blks],
                        &scr.active_blk_masks[..n_blks],
                        rem,
                        &mut tv_ref,
                    );
                    // Exact mode (prune_sum_w = 0) with various hints
                    for &hint in &[0u16, r_ref.1, r_ref.1.saturating_add(50), r_ref.2.saturating_add(100)] {
                        let mut tv_fast = [0u16; MAX_N];
                        let r_fast = extract_top_rem_fast(
                            &scr.gains_u16,
                            &scr.active_blks[..n_blks],
                            &scr.active_blk_masks[..n_blks],
                            rem,
                            0,
                            hint,
                            &mut tv_fast,
                        );
                        assert_eq!(r_fast, r_ref, "fast_top exact mismatch n={n} p={p} case={case_kind} rem={rem} hint={hint}");
                        let mut seen_sum = 0u64;
                        let mut seen_v = std::collections::HashSet::new();
                        for r in 0..rem {
                            let v = tv_fast[r] as usize;
                            if v > 0 {
                                assert!(seen_v.insert(v), "duplicate v={v} in fast top_v");
                                assert!(!forb.test(v), "forbidden v={v} in fast top_v");
                                seen_sum += scr.gains_u16[v] as u64;
                            }
                        }
                        assert_eq!(seen_sum, r_ref.0, "sum mismatch in fast top_v");
                    }
                    // Prune-soundness mode (prune_sum_w > 0)
                    for &prune_sum_w in &[
                        1u64,
                        r_ref.0.max(1),
                        r_ref.0.saturating_add(1),
                        r_ref.0.saturating_add(10_000),
                        (r_ref.2 as u64).saturating_mul(rem as u64).saturating_add(100),
                    ] {
                        let mut tv_fast = [0u16; MAX_N];
                        let r_fast = extract_top_rem_fast(
                            &scr.gains_u16,
                            &scr.active_blks[..n_blks],
                            &scr.active_blk_masks[..n_blks],
                            rem,
                            prune_sum_w,
                            r_ref.1,
                            &mut tv_fast,
                        );
                        if r_ref.0 < prune_sum_w {
                            assert!(r_fast.0 < prune_sum_w, "prune soundness lost: {} >= {prune_sum_w}", r_fast.0);
                        } else {
                            assert_eq!(r_fast, r_ref, "fast_top survive mismatch n={n} p={p} case={case_kind} rem={rem}");
                            let mut seen_sum = 0u64;
                            let mut seen_v = std::collections::HashSet::new();
                            for r in 0..rem {
                                let v = tv_fast[r] as usize;
                                if v > 0 {
                                    assert!(seen_v.insert(v), "duplicate v={v}");
                                    assert!(!forb.test(v), "forbidden v={v}");
                                    seen_sum += scr.gains_u16[v] as u64;
                                }
                            }
                            assert_eq!(seen_sum, r_ref.0);
                        }
                    }
                }
            }
        }
    }
}
