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
}

pub struct WGainScratch {
    deg: [u16; 512],
    w: [u64; 512],
    gains: [u64; 513],
    cv: [u16; 513],
    max_c: [u16; 512],
    best_gain: [u64; 512],
    allowed_v: Vec<u16>,
    uncov_t: Vec<u16>,
    uncov_arr: [u16; 512],
    allowed_arr: [u16; 512],
    top: [u64; MAX_N],
}

impl WGainScratch {
    pub fn new() -> Self {
        Self {
            deg: [0; 512],
            w: [0; 512],
            gains: [0; 513],
            cv: [0; 513],
            max_c: [0; 512],
            best_gain: [0; 512],
            allowed_v: Vec::with_capacity(512),
            uncov_t: Vec::with_capacity(512),
            uncov_arr: [0; 512],
            allowed_arr: [0; 512],
            top: [0; MAX_N],
        }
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
    gains: &[u64; 513],
    allowed_v: &[u16],
    rem: usize,
    top: &mut [u64; MAX_N],
) -> u64 {
    top[..rem].fill(0);
    let mut kth = 0u64;
    for &v16 in allowed_v {
        let g = gains[v16 as usize];
        if g > kth {
            let mut j = rem - 1;
            while j > 0 && top[j - 1] < g {
                top[j] = top[j - 1];
                j -= 1;
            }
            top[j] = g;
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
fn dec_deg_for_v(ct: &CoverTables, v: usize, uncov: &BitSet, deg: &mut [u16; 512]) {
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
    wgain_prune_core(ct, uncov, forb, rem, mode, use_cap2_init, false, None, None, scratch)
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
    cv: &[u16; 513],
    deg: &mut [u16; 512],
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
    inc_cv: Option<&[u16; 513]>,
    mut inc_deg: Option<&mut [u16; 512]>,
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

    let max_rounds: u32 = 3;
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
                    if use_cap2_init {
                        let cv_ref: &[u16; 513] = if let Some(ext_cv) = inc_cv {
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
        }

        // 3. Accumulate gain[v] = sum_{t in uncov ∩ masks[v]} w[t] in O(sum_t deg_orig(t)).
        scratch.gains[..=ct.half].fill(0);
        for &t16 in &scratch.uncov_t {
            let t = t16 as usize;
            let wt = scratch.w[t];
            for &v16 in &ct.coverers[t] {
                scratch.gains[v16 as usize] += wt;
            }
        }

        // 4. Compute top[0..rem] largest gains over allowed_v and check (B).
        let top_rem_sum =
            compute_top_rem(&scratch.gains, &scratch.allowed_v, rem, &mut scratch.top);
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
            WGainMode::InvDeg | WGainMode::InvDegSq => round_del > 0,
            WGainMode::IterDual => {
                round_del > 0 || (round < 1 && top_rem_sum.saturating_mul(3) <= sum_w.saturating_mul(4))
            }
        };
        if !should_continue {
            break;
        }
    }

    // 6. Optional weighted Hunter–Worsley star overlap tightening on tight slack.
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
        if m <= 48 && slack <= scratch.top[0] {
            let mut sorted = [(0u64, 0u16); 48];
            for (idx, &v16) in scratch.allowed_v.iter().enumerate() {
                sorted[idx] = (scratch.gains[v16 as usize], v16);
            }
            sorted[..m].sort_unstable_by(|a, b| b.0.cmp(&a.0));
            let mut feasible = false;
            for i in 0..=(m - rem) {
                let (g0, v0_16) = sorted[i];
                if g0 >= last_sum_w {
                    feasible = true;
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

    let max_rounds: u32 = 3;
    let mut total_deletions = 0u32;
    let mut rounds = 0u32;
    let mut last_sum_w = 0u64;
    let mut last_top_sum = 0u64;

    for round in 0..max_rounds {
        rounds = round + 1;

        // 1+2. Fused live degree check (deg[t] == 0 -> prune) and weight assignment.
        let mut sum_w = 0u64;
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
                    if use_cap2_init {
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
        }

        // 3. Accumulate gain[v] = sum_{t in uncov ∩ masks[v]} w[t].
        scratch.gains[..=ct.half].fill(0);
        for &t16 in &scratch.uncov_arr[..nu] {
            let t = t16 as usize;
            let wt = scratch.w[t];
            for &v16 in &ct.coverers[t] {
                scratch.gains[v16 as usize] += wt;
            }
        }

        // 4. Compute top[0..rem] largest gains over allowed_arr[..na] and check (B).
        let top_rem_sum = compute_top_rem(
            &scratch.gains,
            &scratch.allowed_arr[..na],
            rem,
            &mut scratch.top,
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
            WGainMode::InvDeg | WGainMode::InvDegSq => round_del > 0,
            WGainMode::IterDual => {
                round_del > 0
                    || (round < 1 && top_rem_sum.saturating_mul(3) <= sum_w.saturating_mul(4))
            }
        };
        if !should_continue {
            break;
        }
    }

    // 6. Optional weighted Hunter–Worsley star overlap tightening on tight slack.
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
        if m <= 48 && slack <= scratch.top[0] {
            let mut sorted = [(0u64, 0u16); 48];
            for (idx, &v16) in scratch.allowed_arr[..m].iter().enumerate() {
                sorted[idx] = (scratch.gains[v16 as usize], v16);
            }
            sorted[..m].sort_unstable_by(|a, b| b.0.cmp(&a.0));
            let mut feasible = false;
            for i in 0..=(m - rem) {
                let (g0, v0_16) = sorted[i];
                if g0 >= last_sum_w {
                    feasible = true;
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
        let modes = [WGainMode::InvDeg, WGainMode::InvDegSq, WGainMode::IterDual];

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
                let mut cv = [0u16; 513];
                for v in 1..=ct.half {
                    let mut c = 0u32;
                    for i in 0..ct.nw {
                        c += (ct.masks[v].w[i] & nd.uncov.w[i]).count_ones();
                    }
                    cv[v] = c as u16;
                }
                let mut deg0 = [0u16; 512];
                for t in 0..ct.half {
                    if nd.uncov.test(t) {
                        deg0[t] = ct.coverer_bits[t].count_and_not(&nd.forb, ct.cov_nw) as u16;
                    }
                }
                for &mode in &[WGainMode::InvDeg, WGainMode::InvDegSq, WGainMode::IterDual] {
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
}
