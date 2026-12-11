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

use std::sync::atomic::{AtomicU8, Ordering};

use crate::bitset::{BitSet, SmallBitSet};
use crate::math::{CoverTables, MAX_N};

#[cfg(target_arch = "x86_64")]
#[path = "wgain_avx2.rs"]
mod wgain_avx2;

pub static WGAIN_ADAPTIVE: AtomicU8 = AtomicU8::new(0);
pub static WGAIN_STEP_MODE: AtomicU8 = AtomicU8::new(1);
pub static WGAIN_DEAD_CHK: AtomicU8 = AtomicU8::new(0);
pub static WGAIN_B2: AtomicU8 = AtomicU8::new(0);

pub const SCALE: u64 = 1 << 20;
const MAX_W: u64 = 1 << 26;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum DeltaKind {
    S31 = 0,
    S63 = 1,
    D8 = 2,
    Mixed = 3,
}

#[cfg(any(all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64"))]
#[repr(align(64))]
struct CompressU16x8Table([[u8; 16]; 256]);

#[cfg(any(all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64"))]
const COMPRESS_U16X8_TBL: CompressU16x8Table = {
    let mut tbl = [[0xFFu8; 16]; 256];
    let mut m = 0usize;
    while m < 256 {
        let mut out = 0usize;
        let mut k = 0usize;
        while k < 8 {
            if ((m >> k) & 1) != 0 {
                tbl[m][out] = (k * 2) as u8;
                tbl[m][out + 1] = (k * 2 + 1) as u8;
                out += 2;
            }
            k += 1;
        }
        m += 1;
    }
    CompressU16x8Table(tbl)
};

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
    d_row_addrs: [usize; 162],
    d_luts: [[u8; 16]; 162],
    d16_row_addrs: [usize; 162],
    d16_luts_lo: [[u8; 16]; 162],
    d16_luts_hi: [[u8; 16]; 162],
    pre_n_act: usize,
    active_blks: [u16; 41],
    active_blk_masks: [u16; 41],
    blk_max: [u16; 48],
    last_n_blks: usize,
    last_g_next: u16,
    last_kth: u16,
    last_max_w: u16,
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
            d_row_addrs: [0; 162],
            d_luts: [[0; 16]; 162],
            d16_row_addrs: [0; 162],
            d16_luts_lo: [[0; 16]; 162],
            d16_luts_hi: [[0; 16]; 162],
            pre_n_act: 0,
            active_blks: [0; 41],
            active_blk_masks: [0; 41],
            blk_max: [0; 48],
            last_n_blks: 0,
            last_g_next: 0,
            last_kth: 0,
            last_max_w: 0,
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

    #[inline(always)]
    pub fn top_v(&self) -> &[u16; MAX_N] {
        &self.top_v
    }

    #[inline(always)]
    pub fn last_g_next(&self) -> u16 {
        self.last_g_next
    }

    #[inline(always)]
    pub fn last_kth(&self) -> u16 {
        self.last_kth
    }

    #[inline(always)]
    pub fn last_n_blks(&self) -> usize {
        self.last_n_blks
    }

    #[inline(always)]
    pub fn last_max_w(&self) -> u16 {
        self.last_max_w
    }

    #[inline(always)]
    pub fn extract_sib_top_bmax(
        &self,
        k_cap: usize,
        parent_kth: u16,
        out: &mut [(u16, u16); 64],
    ) -> usize {
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        unsafe {
            extract_sib_top_bmax_neon(
                &self.gains_u16,
                self.active_blks.get_unchecked(..self.last_n_blks),
                self.active_blk_masks.get_unchecked(..self.last_n_blks),
                &self.blk_max,
                k_cap,
                parent_kth,
                out,
            )
        }
        #[cfg(target_arch = "x86_64")]
        {
            #[cfg(target_feature = "avx2")]
            return unsafe {
                wgain_avx2::extract_sib_top_bmax_avx2(
                    &self.gains_u16,
                    self.active_blks.get_unchecked(..self.last_n_blks),
                    self.active_blk_masks.get_unchecked(..self.last_n_blks),
                    &self.blk_max,
                    k_cap,
                    parent_kth,
                    out,
                )
            };
            #[cfg(not(target_feature = "avx2"))]
            if std::arch::is_x86_feature_detected!("avx2") {
                return unsafe {
                    wgain_avx2::extract_sib_top_bmax_avx2(
                        &self.gains_u16,
                        self.active_blks.get_unchecked(..self.last_n_blks),
                        self.active_blk_masks.get_unchecked(..self.last_n_blks),
                        &self.blk_max,
                        k_cap,
                        parent_kth,
                        out,
                    )
                };
            }
        }
        #[cfg(not(any(
            all(target_arch = "aarch64", target_endian = "little"),
            all(target_arch = "x86_64", target_feature = "avx2")
        )))]
        {
            let _ = parent_kth;
            let mut sib_k = 0usize;
            let mut kth_cap = 0u16;
            for bi in 0..self.last_n_blks {
                if sib_k == k_cap && self.blk_max[bi] <= kth_cap {
                    continue;
                }
                let base = (self.active_blks[bi] as usize) << 4;
                let mut m = self.active_blk_masks[bi];
                while m != 0 {
                    let lane = m.trailing_zeros() as usize;
                    m &= m - 1;
                    let v = base + lane;
                    let gv = self.gains_u16[v];
                    if sib_k < k_cap {
                        let mut j = sib_k;
                        while j > 0 && out[j - 1].0 < gv {
                            out[j] = out[j - 1];
                            j -= 1;
                        }
                        out[j] = (gv, v as u16);
                        sib_k += 1;
                        if sib_k == k_cap {
                            kth_cap = out[k_cap - 1].0;
                        }
                    } else if gv > kth_cap {
                        let mut j = k_cap - 1;
                        while j > 0 && out[j - 1].0 < gv {
                            out[j] = out[j - 1];
                            j -= 1;
                        }
                        out[j] = (gv, v as u16);
                        kth_cap = out[k_cap - 1].0;
                    }
                }
            }
            sib_k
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
    pub sum_w: u64,
    pub top_sum: u64,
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
            sum_w: 0,
            top_sum: 0,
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
            sum_w: 0,
            top_sum: 0,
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
                        sum_w: 0,
                        top_sum: 0,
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
                        sum_w: 0,
                        top_sum: 0,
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
                sum_w,
                top_sum: top_rem_sum,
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
                    sum_w: 0,
                    top_sum: 0,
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
                sum_w: 0,
                top_sum: 0,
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
                    sum_w: last_sum_w,
                    top_sum: last_top_sum,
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
        sum_w: last_sum_w,
        top_sum: last_top_sum,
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
    #[cfg(target_arch = "x86_64")]
    {
        #[cfg(target_feature = "avx2")]
        return unsafe {
            wgain_avx2::eval_gains_pattab_avx2(
                mask_nibs,
                n_v_pad,
                active_nibs,
                lut_lo,
                lut_hi,
                active_blks,
                active_blk_masks,
                gains_u16,
            );
        };
        #[cfg(not(target_feature = "avx2"))]
        if std::arch::is_x86_feature_detected!("avx2") {
            return unsafe {
                wgain_avx2::eval_gains_pattab_avx2(
                    mask_nibs,
                    n_v_pad,
                    active_nibs,
                    lut_lo,
                    lut_hi,
                    active_blks,
                    active_blk_masks,
                    gains_u16,
                );
            };
        }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "avx2")
    )))]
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
    #[cfg(target_arch = "x86_64")]
    {
        #[cfg(target_feature = "avx2")]
        return unsafe {
            wgain_avx2::eval_gains_pattab_u8_avx2(
                mask_nibs,
                n_v_pad,
                active_nibs,
                lut_u8,
                active_blks,
                active_blk_masks,
                gains_u16,
            );
        };
        #[cfg(not(target_feature = "avx2"))]
        if std::arch::is_x86_feature_detected!("avx2") {
            return unsafe {
                wgain_avx2::eval_gains_pattab_u8_avx2(
                    mask_nibs,
                    n_v_pad,
                    active_nibs,
                    lut_u8,
                    active_blks,
                    active_blk_masks,
                    gains_u16,
                );
            };
        }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "avx2")
    )))]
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

#[inline(never)]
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
    #[cfg(target_arch = "x86_64")]
    {
        #[cfg(target_feature = "avx2")]
        return unsafe { wgain_avx2::build_nib_lut_avx2(w0, w1, w2, w3, lo, hi) };
        #[cfg(not(target_feature = "avx2"))]
        if std::arch::is_x86_feature_detected!("avx2") {
            return unsafe { wgain_avx2::build_nib_lut_avx2(w0, w1, w2, w3, lo, hi) };
        }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "avx2")
    )))]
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
    #[cfg(target_arch = "x86_64")]
    {
        #[cfg(target_feature = "avx2")]
        return unsafe { wgain_avx2::build_nib_lut_u8_avx2(w0, w1, w2, w3, dst) };
        #[cfg(not(target_feature = "avx2"))]
        if std::arch::is_x86_feature_detected!("avx2") {
            return unsafe { wgain_avx2::build_nib_lut_u8_avx2(w0, w1, w2, w3, dst) };
        }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "avx2")
    )))]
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

const fn make_byte_to_u16_mask() -> [[u16; 8]; 256] {
    let mut tbl = [[0u16; 8]; 256];
    let mut b = 0usize;
    while b < 256 {
        let mut i = 0usize;
        while i < 8 {
            tbl[b][i] = if ((b >> i) & 1) != 0 { 0xFFFF } else { 0 };
            i += 1;
        }
        b += 1;
    }
    tbl
}

static BYTE_TO_U16_MASK: [[u16; 8]; 256] = make_byte_to_u16_mask();

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn build_nib_lut_from_v4_neon(
    v4: std::arch::aarch64::uint16x4_t,
    lo: &mut [u8; 16],
    hi: &mut [u8; 16],
) -> bool {
    use std::arch::aarch64::*;
    const MASK0: [u16; 4] = [0, 0xFFFF, 0, 0xFFFF];
    const MASK1: [u16; 4] = [0, 0, 0xFFFF, 0xFFFF];
    unsafe {
        let m0 = vld1_u16(MASK0.as_ptr());
        let m1 = vld1_u16(MASK1.as_ptr());
        let v0 = vdup_lane_u16::<0>(v4);
        let v1 = vdup_lane_u16::<1>(v4);
        let s01 = vadd_u16(vand_u16(v0, m0), vand_u16(v1, m1));
        let v2 = vdup_lane_u16::<2>(v4);
        let s012 = vcombine_u16(s01, vadd_u16(s01, v2));
        let v3 = vdupq_lane_u16::<3>(v4);
        let s_hi = vaddq_u16(s012, v3);
        let b_lo = vreinterpretq_u8_u16(s012);
        let b_hi = vreinterpretq_u8_u16(s_hi);
        vst1q_u8(lo.as_mut_ptr(), vuzp1q_u8(b_lo, b_hi));
        let sum4 = vaddv_u16(v4);
        if sum4 > 255 {
            vst1q_u8(hi.as_mut_ptr(), vuzp2q_u8(b_lo, b_hi));
            true
        } else {
            false
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[allow(dead_code)]
#[inline(always)]
unsafe fn build_nib_lut_from_v4_3way_neon(
    v4: std::arch::aarch64::uint16x4_t,
    lo: &mut [u8; 16],
    hi: &mut [u8; 16],
) -> u8 {
    use std::arch::aarch64::*;
    const MASK0: [u16; 4] = [0, 0xFFFF, 0, 0xFFFF];
    const MASK1: [u16; 4] = [0, 0, 0xFFFF, 0xFFFF];
    unsafe {
        let m0 = vld1_u16(MASK0.as_ptr());
        let m1 = vld1_u16(MASK1.as_ptr());
        let v0 = vdup_lane_u16::<0>(v4);
        let v1 = vdup_lane_u16::<1>(v4);
        let s01 = vadd_u16(vand_u16(v0, m0), vand_u16(v1, m1));
        let v2 = vdup_lane_u16::<2>(v4);
        let s012 = vcombine_u16(s01, vadd_u16(s01, v2));
        let v3 = vdupq_lane_u16::<3>(v4);
        let s_hi = vaddq_u16(s012, v3);
        let b_lo = vreinterpretq_u8_u16(s012);
        let b_hi = vreinterpretq_u8_u16(s_hi);
        vst1q_u8(lo.as_mut_ptr(), vuzp1q_u8(b_lo, b_hi));
        let sum4 = vaddv_u16(v4);
        if sum4 <= 127 {
            0
        } else if sum4 <= 255 {
            1
        } else {
            vst1q_u8(hi.as_mut_ptr(), vuzp2q_u8(b_lo, b_hi));
            2
        }
    }
}

#[allow(dead_code)]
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

#[cfg(any(all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64"))]
const NIB_TBL_0: [u8; 16] = [0xFF, 0, 0xFF, 0, 0xFF, 0, 0xFF, 0, 0xFF, 0, 0xFF, 0, 0xFF, 0, 0xFF, 0];
#[cfg(any(all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64"))]
const NIB_TBL_1: [u8; 16] = [0xFF, 0xFF, 1, 1, 0xFF, 0xFF, 1, 1, 0xFF, 0xFF, 1, 1, 0xFF, 0xFF, 1, 1];
#[cfg(any(all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64"))]
const NIB_TBL_2: [u8; 16] = [0xFF, 0xFF, 0xFF, 0xFF, 2, 2, 2, 2, 0xFF, 0xFF, 0xFF, 0xFF, 2, 2, 2, 2];
#[cfg(any(all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64"))]
const NIB_TBL_3: [u8; 16] = [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 3, 3, 3, 3, 3, 3, 3, 3];

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn build_luts_pair_8bit_neon(
    v8: std::arch::aarch64::uint16x8_t,
    t0: std::arch::aarch64::uint8x16_t,
    t1: std::arch::aarch64::uint8x16_t,
    t2: std::arch::aarch64::uint8x16_t,
    t3: std::arch::aarch64::uint8x16_t,
) -> (std::arch::aarch64::uint8x16_t, std::arch::aarch64::uint8x16_t) {
    use std::arch::aarch64::*;
    unsafe {
        let b8 = vmovn_u16(v8);
        let b_lo = vcombine_u8(b8, b8);
        let b_hi = vextq_u8::<4>(b_lo, b_lo);
        let lut0 = vaddq_u8(
            vaddq_u8(vqtbl1q_u8(b_lo, t0), vqtbl1q_u8(b_lo, t1)),
            vaddq_u8(vqtbl1q_u8(b_lo, t2), vqtbl1q_u8(b_lo, t3)),
        );
        let lut1 = vaddq_u8(
            vaddq_u8(vqtbl1q_u8(b_hi, t0), vqtbl1q_u8(b_hi, t1)),
            vaddq_u8(vqtbl1q_u8(b_hi, t2), vqtbl1q_u8(b_hi, t3)),
        );
        (lut0, lut1)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[allow(dead_code)]
#[inline(always)]
unsafe fn build_nib_lut_u8_only_neon(
    v4: std::arch::aarch64::uint16x4_t,
    dst: *mut u8,
) {
    use std::arch::aarch64::*;
    const MASK0: [u16; 4] = [0, 0xFFFF, 0, 0xFFFF];
    const MASK1: [u16; 4] = [0, 0, 0xFFFF, 0xFFFF];
    unsafe {
        let m0 = vld1_u16(MASK0.as_ptr());
        let m1 = vld1_u16(MASK1.as_ptr());
        let v0 = vdup_lane_u16::<0>(v4);
        let v1 = vdup_lane_u16::<1>(v4);
        let s01 = vadd_u16(vand_u16(v0, m0), vand_u16(v1, m1));
        let v2 = vdup_lane_u16::<2>(v4);
        let s012 = vcombine_u16(s01, vadd_u16(s01, v2));
        let v3 = vdupq_lane_u16::<3>(v4);
        let s_hi = vaddq_u16(s012, v3);
        let b_lo = vreinterpretq_u8_u16(s012);
        let b_hi = vreinterpretq_u8_u16(s_hi);
        vst1q_u8(dst, vuzp1q_u8(b_lo, b_hi));
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn build_nib_lut_2way_neon(
    v4: std::arch::aarch64::uint16x4_t,
    lo_u8: *mut u8,
    lo_u16: *mut u8,
    hi_u16: *mut u8,
) -> bool {
    use std::arch::aarch64::*;
    const MASK0: [u16; 4] = [0, 0xFFFF, 0, 0xFFFF];
    const MASK1: [u16; 4] = [0, 0, 0xFFFF, 0xFFFF];
    unsafe {
        let m0 = vld1_u16(MASK0.as_ptr());
        let m1 = vld1_u16(MASK1.as_ptr());
        let v0 = vdup_lane_u16::<0>(v4);
        let v1 = vdup_lane_u16::<1>(v4);
        let s01 = vadd_u16(vand_u16(v0, m0), vand_u16(v1, m1));
        let v2 = vdup_lane_u16::<2>(v4);
        let s012 = vcombine_u16(s01, vadd_u16(s01, v2));
        let v3 = vdupq_lane_u16::<3>(v4);
        let s_hi = vaddq_u16(s012, v3);
        let b_lo = vreinterpretq_u8_u16(s012);
        let b_hi = vreinterpretq_u8_u16(s_hi);
        let lo_vec = vuzp1q_u8(b_lo, b_hi);
        if vaddv_u16(v4) <= 255 {
            vst1q_u8(lo_u8, lo_vec);
            false
        } else {
            vst1q_u8(lo_u16, lo_vec);
            vst1q_u8(hi_u16, vuzp2q_u8(b_lo, b_hi));
            true
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[allow(dead_code)]
#[inline(always)]
unsafe fn build_delta_lut_i8_only_neon(
    d4: std::arch::aarch64::int16x4_t,
    dst: *mut u8,
) {
    use std::arch::aarch64::*;
    const MASK0: [i16; 4] = [0, -1, 0, -1];
    const MASK1: [i16; 4] = [0, 0, -1, -1];
    unsafe {
        let m0 = vld1_s16(MASK0.as_ptr());
        let m1 = vld1_s16(MASK1.as_ptr());
        let v0 = vdup_lane_s16::<0>(d4);
        let v1 = vdup_lane_s16::<1>(d4);
        let s01 = vadd_s16(vand_s16(v0, m0), vand_s16(v1, m1));
        let v2 = vdup_lane_s16::<2>(d4);
        let s012 = vcombine_s16(s01, vadd_s16(s01, v2));
        let v3 = vdupq_lane_s16::<3>(d4);
        let s_hi = vaddq_s16(s012, v3);
        let b_lo = vreinterpretq_u8_s16(s012);
        let b_hi = vreinterpretq_u8_s16(s_hi);
        vst1q_u8(dst, vuzp1q_u8(b_lo, b_hi));
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn build_delta_lut_2way_neon(
    d4: std::arch::aarch64::int16x4_t,
    lo_d8: *mut u8,
    lo_d16: *mut u8,
    hi_d16: *mut u8,
) -> bool {
    use std::arch::aarch64::*;
    const MASK0: [i16; 4] = [0, -1, 0, -1];
    const MASK1: [i16; 4] = [0, 0, -1, -1];
    unsafe {
        let m0 = vld1_s16(MASK0.as_ptr());
        let m1 = vld1_s16(MASK1.as_ptr());
        let v0 = vdup_lane_s16::<0>(d4);
        let v1 = vdup_lane_s16::<1>(d4);
        let s01 = vadd_s16(vand_s16(v0, m0), vand_s16(v1, m1));
        let v2 = vdup_lane_s16::<2>(d4);
        let s012 = vcombine_s16(s01, vadd_s16(s01, v2));
        let v3 = vdupq_lane_s16::<3>(d4);
        let s_hi = vaddq_s16(s012, v3);
        let b_lo = vreinterpretq_u8_s16(s012);
        let b_hi = vreinterpretq_u8_s16(s_hi);
        let lo_vec = vuzp1q_u8(b_lo, b_hi);
        let abs_sum = vaddv_u16(vreinterpret_u16_s16(vabs_s16(d4)));
        if abs_sum <= 127 {
            vst1q_u8(lo_d8, lo_vec);
            false
        } else {
            vst1q_u8(lo_d16, lo_vec);
            vst1q_u8(hi_d16, vuzp2q_u8(b_lo, b_hi));
            true
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[allow(dead_code)]
#[inline(always)]
unsafe fn build_delta_lut_neon(
    d4: std::arch::aarch64::int16x4_t,
    lo: &mut [u8; 16],
    hi: &mut [u8; 16],
) -> u8 {
    use std::arch::aarch64::*;
    const MASK0: [i16; 4] = [0, -1, 0, -1];
    const MASK1: [i16; 4] = [0, 0, -1, -1];
    unsafe {
        let m0 = vld1_s16(MASK0.as_ptr());
        let m1 = vld1_s16(MASK1.as_ptr());
        let v0 = vdup_lane_s16::<0>(d4);
        let v1 = vdup_lane_s16::<1>(d4);
        let s01 = vadd_s16(vand_s16(v0, m0), vand_s16(v1, m1));
        let v2 = vdup_lane_s16::<2>(d4);
        let s012 = vcombine_s16(s01, vadd_s16(s01, v2));
        let v3 = vdupq_lane_s16::<3>(d4);
        let s_hi = vaddq_s16(s012, v3);
        let b_lo = vreinterpretq_u8_s16(s012);
        let b_hi = vreinterpretq_u8_s16(s_hi);
        vst1q_u8(lo.as_mut_ptr(), vuzp1q_u8(b_lo, b_hi));
        let abs_sum = vaddv_u16(vreinterpret_u16_s16(vabs_s16(d4)));
        if abs_sum <= 31 {
            0
        } else if abs_sum <= 63 {
            1
        } else if abs_sum <= 127 {
            2
        } else {
            vst1q_u8(hi.as_mut_ptr(), vuzp2q_u8(b_lo, b_hi));
            3
        }
    }
}

#[allow(dead_code)]
#[inline(always)]
fn build_delta_lut_scalar(d0: i16, d1: i16, d2: i16, d3: i16, lo: &mut [u8; 16], hi: &mut [u8; 16]) -> u8 {
    let abs_sum = (d0.unsigned_abs() as u32)
        + (d1.unsigned_abs() as u32)
        + (d2.unsigned_abs() as u32)
        + (d3.unsigned_abs() as u32);
    let s0 = 0i16;
    let s1 = d0;
    let s2 = d1;
    let s3 = d0 + d1;
    let s4 = d2;
    let s5 = s1 + d2;
    let s6 = s2 + d2;
    let s7 = s3 + d2;
    let vals: [i16; 16] = [
        s0, s1, s2, s3, s4, s5, s6, s7,
        s0 + d3, s1 + d3, s2 + d3, s3 + d3, s4 + d3, s5 + d3, s6 + d3, s7 + d3,
    ];
    for i in 0..16 {
        let u = vals[i] as u16;
        lo[i] = (u & 0xFF) as u8;
    }
    if abs_sum <= 31 {
        0
    } else if abs_sum <= 63 {
        1
    } else if abs_sum <= 127 {
        2
    } else {
        for i in 0..16 {
            let u = vals[i] as u16;
            hi[i] = (u >> 8) as u8;
        }
        3
    }
}

#[inline(always)]
fn compute_probe0_t0(rem: usize, prune_sum_w: u64, hint_kth: u16) -> u16 {
    if hint_kth > 0 {
        hint_kth
    } else if prune_sum_w > 0 {
        ((prune_sum_w + rem as u64 - 1) / rem as u64).clamp(1, 65535) as u16
    } else {
        1
    }
}

#[inline]
#[allow(dead_code, clippy::too_many_arguments)]
fn eval_gains_pattab_split_scalar(
    mask_nibs: &[u8],
    scratch: &mut WGainScratch,
    n_u8: usize,
    n_u16: usize,
    n_blks: usize,
) {
    for bi in 0..n_blks {
        let base = (scratch.active_blks[bi] as usize) << 4;
        let avail16 = scratch.active_blk_masks[bi];
        let mut acc = [0u16; 16];
        for i in 0..n_u8 {
            let roff = scratch.u8_row_offs[i] + base;
            let row = &mask_nibs[roff..roff + 16];
            let lut = &scratch.lut_lo[scratch.u8_lut_idx[i] as usize];
            for r in 0..16 {
                acc[r] = acc[r].wrapping_add(lut[row[r] as usize] as u16);
            }
        }
        for i in 0..n_u16 {
            let roff = scratch.u16_row_offs[i] + base;
            let row = &mask_nibs[roff..roff + 16];
            let a = scratch.u16_lut_idx[i] as usize;
            let lo = &scratch.lut_lo[a];
            let hi = &scratch.lut_hi[a];
            for r in 0..16 {
                let idx = row[r] as usize;
                acc[r] = acc[r].wrapping_add(((hi[idx] as u16) << 8) | (lo[idx] as u16));
            }
        }
        let mut bmax = 0u16;
        for r in 0..16 {
            let g = if ((avail16 >> r) & 1) != 0 { acc[r] } else { 0 };
            scratch.gains_u16[base + r] = g;
            if g > bmax {
                bmax = g;
            }
        }
        scratch.blk_max[bi] = bmax;
    }
    let pad_end = (n_blks + 7) & !7;
    for bi in n_blks..pad_end {
        scratch.blk_max[bi] = 0;
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
unsafe fn eval_gains_pattab_split_neon(
    mask_nibs: &[u8],
    scratch: &mut WGainScratch,
    n_u8: usize,
    n_u16: usize,
    n_blks: usize,
) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let mask_ptr = mask_nibs.as_ptr();
        let u8_row_offs = scratch.u8_row_offs.as_ptr();
        let u8_lut_idx = scratch.u8_lut_idx.as_ptr();
        let u16_row_offs = scratch.u16_row_offs.as_ptr();
        let u16_lut_idx = scratch.u16_lut_idx.as_ptr();
        let lut_lo = scratch.lut_lo.as_ptr();
        let lut_hi = scratch.lut_hi.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();

        macro_rules! store_and_bmax {
            ($bi_idx:expr, $base:expr, $acc_lo:expr, $acc_hi:expr, $amask:expr, $vpl:expr, $vph:expr) => {{
                let g_lo = vandq_u16($acc_lo, vtstq_u16($amask, $vpl));
                let g_hi = vandq_u16($acc_hi, vtstq_u16($amask, $vph));
                vst1q_u16(out_ptr.add($base), g_lo);
                vst1q_u16(out_ptr.add($base + 8), g_hi);
                *bmax_ptr.add($bi_idx) = vmaxvq_u16(vmaxq_u16(g_lo, g_hi));
            }};
        }

        let mut bi = 0usize;
        while bi + 5 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let base2 = (*active_blks.add(bi + 2) as usize) << 4;
            let base3 = (*active_blks.add(bi + 3) as usize) << 4;
            let base4 = (*active_blks.add(bi + 4) as usize) << 4;
            let base5 = (*active_blks.add(bi + 5) as usize) << 4;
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
                let tlut = vld1q_u8((*lut_lo.add(*u8_lut_idx.add(i) as usize)).as_ptr());
                let row = mask_ptr.add(*u8_row_offs.add(i));
                let g0 = vqtbl1q_u8(tlut, vld1q_u8(row.add(base0)));
                let g1 = vqtbl1q_u8(tlut, vld1q_u8(row.add(base1)));
                let g2 = vqtbl1q_u8(tlut, vld1q_u8(row.add(base2)));
                let g3 = vqtbl1q_u8(tlut, vld1q_u8(row.add(base3)));
                let g4 = vqtbl1q_u8(tlut, vld1q_u8(row.add(base4)));
                let g5 = vqtbl1q_u8(tlut, vld1q_u8(row.add(base5)));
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
                let mut hi0_b = vdupq_n_u8(0);
                let mut hi1_b = vdupq_n_u8(0);
                let mut hi2_b = vdupq_n_u8(0);
                let mut hi3_b = vdupq_n_u8(0);
                let mut hi4_b = vdupq_n_u8(0);
                let mut hi5_b = vdupq_n_u8(0);
                for i in 0..n_u16 {
                    let a = *u16_lut_idx.add(i) as usize;
                    let tlo = vld1q_u8((*lut_lo.add(a)).as_ptr());
                    let thi = vld1q_u8((*lut_hi.add(a)).as_ptr());
                    let row = mask_ptr.add(*u16_row_offs.add(i));
                    let idx0 = vld1q_u8(row.add(base0));
                    let idx1 = vld1q_u8(row.add(base1));
                    let idx2 = vld1q_u8(row.add(base2));
                    let lo0 = vqtbl1q_u8(tlo, idx0);
                    let lo1 = vqtbl1q_u8(tlo, idx1);
                    let lo2 = vqtbl1q_u8(tlo, idx2);
                    acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(lo0));
                    acc0_hi = vaddw_high_u8(acc0_hi, lo0);
                    acc1_lo = vaddw_u8(acc1_lo, vget_low_u8(lo1));
                    acc1_hi = vaddw_high_u8(acc1_hi, lo1);
                    acc2_lo = vaddw_u8(acc2_lo, vget_low_u8(lo2));
                    acc2_hi = vaddw_high_u8(acc2_hi, lo2);
                    hi0_b = vaddq_u8(hi0_b, vqtbl1q_u8(thi, idx0));
                    hi1_b = vaddq_u8(hi1_b, vqtbl1q_u8(thi, idx1));
                    hi2_b = vaddq_u8(hi2_b, vqtbl1q_u8(thi, idx2));
                    let idx3 = vld1q_u8(row.add(base3));
                    let idx4 = vld1q_u8(row.add(base4));
                    let idx5 = vld1q_u8(row.add(base5));
                    let lo3 = vqtbl1q_u8(tlo, idx3);
                    let lo4 = vqtbl1q_u8(tlo, idx4);
                    let lo5 = vqtbl1q_u8(tlo, idx5);
                    acc3_lo = vaddw_u8(acc3_lo, vget_low_u8(lo3));
                    acc3_hi = vaddw_high_u8(acc3_hi, lo3);
                    acc4_lo = vaddw_u8(acc4_lo, vget_low_u8(lo4));
                    acc4_hi = vaddw_high_u8(acc4_hi, lo4);
                    acc5_lo = vaddw_u8(acc5_lo, vget_low_u8(lo5));
                    acc5_hi = vaddw_high_u8(acc5_hi, lo5);
                    hi3_b = vaddq_u8(hi3_b, vqtbl1q_u8(thi, idx3));
                    hi4_b = vaddq_u8(hi4_b, vqtbl1q_u8(thi, idx4));
                    hi5_b = vaddq_u8(hi5_b, vqtbl1q_u8(thi, idx5));
                }
                acc0_lo = vaddq_u16(acc0_lo, vshll_n_u8::<8>(vget_low_u8(hi0_b)));
                acc0_hi = vaddq_u16(acc0_hi, vshll_high_n_u8::<8>(hi0_b));
                acc1_lo = vaddq_u16(acc1_lo, vshll_n_u8::<8>(vget_low_u8(hi1_b)));
                acc1_hi = vaddq_u16(acc1_hi, vshll_high_n_u8::<8>(hi1_b));
                acc2_lo = vaddq_u16(acc2_lo, vshll_n_u8::<8>(vget_low_u8(hi2_b)));
                acc2_hi = vaddq_u16(acc2_hi, vshll_high_n_u8::<8>(hi2_b));
                acc3_lo = vaddq_u16(acc3_lo, vshll_n_u8::<8>(vget_low_u8(hi3_b)));
                acc3_hi = vaddq_u16(acc3_hi, vshll_high_n_u8::<8>(hi3_b));
                acc4_lo = vaddq_u16(acc4_lo, vshll_n_u8::<8>(vget_low_u8(hi4_b)));
                acc4_hi = vaddq_u16(acc4_hi, vshll_high_n_u8::<8>(hi4_b));
                acc5_lo = vaddq_u16(acc5_lo, vshll_n_u8::<8>(vget_low_u8(hi5_b)));
                acc5_hi = vaddq_u16(acc5_hi, vshll_high_n_u8::<8>(hi5_b));
            }
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            store_and_bmax!(bi, base0, acc0_lo, acc0_hi, vdupq_n_u16(*active_blk_masks.add(bi)), v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 1, base1, acc1_lo, acc1_hi, vdupq_n_u16(*active_blk_masks.add(bi + 1)), v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 2, base2, acc2_lo, acc2_hi, vdupq_n_u16(*active_blk_masks.add(bi + 2)), v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 3, base3, acc3_lo, acc3_hi, vdupq_n_u16(*active_blk_masks.add(bi + 3)), v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 4, base4, acc4_lo, acc4_hi, vdupq_n_u16(*active_blk_masks.add(bi + 4)), v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 5, base5, acc5_lo, acc5_hi, vdupq_n_u16(*active_blk_masks.add(bi + 5)), v_pow_lo, v_pow_hi);
            bi += 6;
        }
        while bi + 3 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let base2 = (*active_blks.add(bi + 2) as usize) << 4;
            let base3 = (*active_blks.add(bi + 3) as usize) << 4;
            let mut acc0_lo = vdupq_n_u16(0);
            let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0);
            let mut acc1_hi = vdupq_n_u16(0);
            let mut acc2_lo = vdupq_n_u16(0);
            let mut acc2_hi = vdupq_n_u16(0);
            let mut acc3_lo = vdupq_n_u16(0);
            let mut acc3_hi = vdupq_n_u16(0);
            for i in 0..n_u8 {
                let tlut = vld1q_u8((*lut_lo.add(*u8_lut_idx.add(i) as usize)).as_ptr());
                let row = mask_ptr.add(*u8_row_offs.add(i));
                let g0 = vqtbl1q_u8(tlut, vld1q_u8(row.add(base0)));
                let g1 = vqtbl1q_u8(tlut, vld1q_u8(row.add(base1)));
                let g2 = vqtbl1q_u8(tlut, vld1q_u8(row.add(base2)));
                let g3 = vqtbl1q_u8(tlut, vld1q_u8(row.add(base3)));
                acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(g0));
                acc0_hi = vaddw_high_u8(acc0_hi, g0);
                acc1_lo = vaddw_u8(acc1_lo, vget_low_u8(g1));
                acc1_hi = vaddw_high_u8(acc1_hi, g1);
                acc2_lo = vaddw_u8(acc2_lo, vget_low_u8(g2));
                acc2_hi = vaddw_high_u8(acc2_hi, g2);
                acc3_lo = vaddw_u8(acc3_lo, vget_low_u8(g3));
                acc3_hi = vaddw_high_u8(acc3_hi, g3);
            }
            if n_u16 > 0 {
                let mut hi0_b = vdupq_n_u8(0);
                let mut hi1_b = vdupq_n_u8(0);
                let mut hi2_b = vdupq_n_u8(0);
                let mut hi3_b = vdupq_n_u8(0);
                for i in 0..n_u16 {
                    let a = *u16_lut_idx.add(i) as usize;
                    let tlo = vld1q_u8((*lut_lo.add(a)).as_ptr());
                    let thi = vld1q_u8((*lut_hi.add(a)).as_ptr());
                    let row = mask_ptr.add(*u16_row_offs.add(i));
                    let idx0 = vld1q_u8(row.add(base0));
                    let idx1 = vld1q_u8(row.add(base1));
                    let idx2 = vld1q_u8(row.add(base2));
                    let idx3 = vld1q_u8(row.add(base3));
                    let lo0 = vqtbl1q_u8(tlo, idx0);
                    let lo1 = vqtbl1q_u8(tlo, idx1);
                    let lo2 = vqtbl1q_u8(tlo, idx2);
                    let lo3 = vqtbl1q_u8(tlo, idx3);
                    acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(lo0));
                    acc0_hi = vaddw_high_u8(acc0_hi, lo0);
                    acc1_lo = vaddw_u8(acc1_lo, vget_low_u8(lo1));
                    acc1_hi = vaddw_high_u8(acc1_hi, lo1);
                    acc2_lo = vaddw_u8(acc2_lo, vget_low_u8(lo2));
                    acc2_hi = vaddw_high_u8(acc2_hi, lo2);
                    acc3_lo = vaddw_u8(acc3_lo, vget_low_u8(lo3));
                    acc3_hi = vaddw_high_u8(acc3_hi, lo3);
                    hi0_b = vaddq_u8(hi0_b, vqtbl1q_u8(thi, idx0));
                    hi1_b = vaddq_u8(hi1_b, vqtbl1q_u8(thi, idx1));
                    hi2_b = vaddq_u8(hi2_b, vqtbl1q_u8(thi, idx2));
                    hi3_b = vaddq_u8(hi3_b, vqtbl1q_u8(thi, idx3));
                }
                acc0_lo = vaddq_u16(acc0_lo, vshll_n_u8::<8>(vget_low_u8(hi0_b)));
                acc0_hi = vaddq_u16(acc0_hi, vshll_high_n_u8::<8>(hi0_b));
                acc1_lo = vaddq_u16(acc1_lo, vshll_n_u8::<8>(vget_low_u8(hi1_b)));
                acc1_hi = vaddq_u16(acc1_hi, vshll_high_n_u8::<8>(hi1_b));
                acc2_lo = vaddq_u16(acc2_lo, vshll_n_u8::<8>(vget_low_u8(hi2_b)));
                acc2_hi = vaddq_u16(acc2_hi, vshll_high_n_u8::<8>(hi2_b));
                acc3_lo = vaddq_u16(acc3_lo, vshll_n_u8::<8>(vget_low_u8(hi3_b)));
                acc3_hi = vaddq_u16(acc3_hi, vshll_high_n_u8::<8>(hi3_b));
            }
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            store_and_bmax!(bi, base0, acc0_lo, acc0_hi, vdupq_n_u16(*active_blk_masks.add(bi)), v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 1, base1, acc1_lo, acc1_hi, vdupq_n_u16(*active_blk_masks.add(bi + 1)), v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 2, base2, acc2_lo, acc2_hi, vdupq_n_u16(*active_blk_masks.add(bi + 2)), v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 3, base3, acc3_lo, acc3_hi, vdupq_n_u16(*active_blk_masks.add(bi + 3)), v_pow_lo, v_pow_hi);
            bi += 4;
        }
        while bi + 1 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let mut acc0_lo = vdupq_n_u16(0);
            let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0);
            let mut acc1_hi = vdupq_n_u16(0);
            for i in 0..n_u8 {
                let tlut = vld1q_u8((*lut_lo.add(*u8_lut_idx.add(i) as usize)).as_ptr());
                let row = mask_ptr.add(*u8_row_offs.add(i));
                let g0 = vqtbl1q_u8(tlut, vld1q_u8(row.add(base0)));
                let g1 = vqtbl1q_u8(tlut, vld1q_u8(row.add(base1)));
                acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(g0));
                acc0_hi = vaddw_high_u8(acc0_hi, g0);
                acc1_lo = vaddw_u8(acc1_lo, vget_low_u8(g1));
                acc1_hi = vaddw_high_u8(acc1_hi, g1);
            }
            for i in 0..n_u16 {
                let a = *u16_lut_idx.add(i) as usize;
                let tlo = vld1q_u8((*lut_lo.add(a)).as_ptr());
                let thi = vld1q_u8((*lut_hi.add(a)).as_ptr());
                let row = mask_ptr.add(*u16_row_offs.add(i));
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
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            store_and_bmax!(bi, base0, acc0_lo, acc0_hi, vdupq_n_u16(*active_blk_masks.add(bi)), v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 1, base1, acc1_lo, acc1_hi, vdupq_n_u16(*active_blk_masks.add(bi + 1)), v_pow_lo, v_pow_hi);
            bi += 2;
        }
        if bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let mut acc0_lo = vdupq_n_u16(0);
            let mut acc0_hi = vdupq_n_u16(0);
            for i in 0..n_u8 {
                let tlut = vld1q_u8((*lut_lo.add(*u8_lut_idx.add(i) as usize)).as_ptr());
                let row = mask_ptr.add(*u8_row_offs.add(i));
                let g0 = vqtbl1q_u8(tlut, vld1q_u8(row.add(base0)));
                acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(g0));
                acc0_hi = vaddw_high_u8(acc0_hi, g0);
            }
            for i in 0..n_u16 {
                let a = *u16_lut_idx.add(i) as usize;
                let tlo = vld1q_u8((*lut_lo.add(a)).as_ptr());
                let thi = vld1q_u8((*lut_hi.add(a)).as_ptr());
                let row = mask_ptr.add(*u16_row_offs.add(i));
                let idx0 = vld1q_u8(row.add(base0));
                let lo0 = vqtbl1q_u8(tlo, idx0);
                let hi0 = vqtbl1q_u8(thi, idx0);
                acc0_lo = vaddq_u16(acc0_lo, vreinterpretq_u16_u8(vzip1q_u8(lo0, hi0)));
                acc0_hi = vaddq_u16(acc0_hi, vreinterpretq_u16_u8(vzip2q_u8(lo0, hi0)));
            }
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            store_and_bmax!(bi, base0, acc0_lo, acc0_hi, vdupq_n_u16(*active_blk_masks.add(bi)), v_pow_lo, v_pow_hi);
        }
        vst1q_u16(bmax_ptr.add(n_blks), vdupq_n_u16(0));
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn eval_gains_pattab_split(
    mask_nibs: &[u8],
    scratch: &mut WGainScratch,
    n_u8: usize,
    n_u16: usize,
    n_blks: usize,
) {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    unsafe {
        eval_gains_pattab_split_neon(mask_nibs, scratch, n_u8, n_u16, n_blks)
    }
    #[cfg(target_arch = "x86_64")]
    {
        #[cfg(target_feature = "avx2")]
        return unsafe { wgain_avx2::eval_gains_pattab_split_avx2(mask_nibs, scratch, n_u8, n_u16, n_blks) };
        #[cfg(not(target_feature = "avx2"))]
        if std::arch::is_x86_feature_detected!("avx2") {
            return unsafe { wgain_avx2::eval_gains_pattab_split_avx2(mask_nibs, scratch, n_u8, n_u16, n_blks) };
        }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "avx2")
    )))]
    {
        eval_gains_pattab_split_scalar(mask_nibs, scratch, n_u8, n_u16, n_blks)
    }
}

#[inline]
#[allow(dead_code, clippy::too_many_arguments)]
fn eval_gains_pattab_delta_scalar(
    _mask_nibs: &[u8],
    scratch: &mut WGainScratch,
    _kind: DeltaKind,
    n_d8: usize,
    n_d16: usize,
    n_blks: usize,
) {
    for bi in 0..n_blks {
        let base = (scratch.active_blks[bi] as usize) << 4;
        let avail16 = scratch.active_blk_masks[bi];
        let mut acc = [0u16; 16];
        for r in 0..16 {
            acc[r] = scratch.gains_u16[base + r];
        }
        for i in 0..n_d8 {
            let row_ptr = scratch.d_row_addrs[i] as *const u8;
            let lut = &scratch.d_luts[i];
            for r in 0..16 {
                let idx = unsafe { *row_ptr.add(base + r) as usize };
                let d = lut[idx] as i8 as i16 as u16;
                acc[r] = acc[r].wrapping_add(d);
            }
        }
        for i in 0..n_d16 {
            let row_ptr = scratch.d16_row_addrs[i] as *const u8;
            let lo = &scratch.d16_luts_lo[i];
            let hi = &scratch.d16_luts_hi[i];
            for r in 0..16 {
                let idx = unsafe { *row_ptr.add(base + r) as usize };
                let d = ((hi[idx] as u16) << 8) | (lo[idx] as u16);
                acc[r] = acc[r].wrapping_add(d);
            }
        }
        let mut bmax = 0u16;
        for r in 0..16 {
            let g = if ((avail16 >> r) & 1) != 0 { acc[r] } else { 0 };
            scratch.gains_u16[base + r] = g;
            if g > bmax {
                bmax = g;
            }
        }
        scratch.blk_max[bi] = bmax;
    }
    let pad_end = (n_blks + 7) & !7;
    for bi in n_blks..pad_end {
        scratch.blk_max[bi] = 0;
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
unsafe fn eval_gains_delta_s31_neon(scratch: &mut WGainScratch, n_d8: usize, n_blks: usize) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let d_addrs = scratch.d_row_addrs.as_ptr();
        let d_luts = scratch.d_luts.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        macro_rules! store_and_bmax {
            ($bi_idx:expr, $base:expr, $acc_lo:expr, $acc_hi:expr, $vpl:expr, $vph:expr) => {{
                let amask = vdupq_n_u16(*active_blk_masks.add($bi_idx));
                let g_lo = vandq_u16($acc_lo, vtstq_u16(amask, $vpl));
                let g_hi = vandq_u16($acc_hi, vtstq_u16(amask, $vph));
                vst1q_u16(out_ptr.add($base), g_lo);
                vst1q_u16(out_ptr.add($base + 8), g_hi);
                *bmax_ptr.add($bi_idx) = vmaxvq_u16(vmaxq_u16(g_lo, g_hi));
            }};
        }
        macro_rules! s31_body {
            ($(($base:ident, $alo:ident, $ahi:ident)),+) => {{
                let mut i = 0usize;
                while i + 3 < n_d8 {
                    let t0 = vld1q_s8((*d_luts.add(i)).as_ptr() as *const i8);
                    let t1 = vld1q_s8((*d_luts.add(i + 1)).as_ptr() as *const i8);
                    let t2 = vld1q_s8((*d_luts.add(i + 2)).as_ptr() as *const i8);
                    let t3 = vld1q_s8((*d_luts.add(i + 3)).as_ptr() as *const i8);
                    let r0 = *d_addrs.add(i) as *const u8;
                    let r1 = *d_addrs.add(i + 1) as *const u8;
                    let r2 = *d_addrs.add(i + 2) as *const u8;
                    let r3 = *d_addrs.add(i + 3) as *const u8;
                    $(
                        let s01 = vaddq_s8(
                            vqtbl1q_s8(t0, vld1q_u8(r0.add($base))),
                            vqtbl1q_s8(t1, vld1q_u8(r1.add($base))),
                        );
                        let s23 = vaddq_s8(
                            vqtbl1q_s8(t2, vld1q_u8(r2.add($base))),
                            vqtbl1q_s8(t3, vld1q_u8(r3.add($base))),
                        );
                        let s = vaddq_s8(s01, s23);
                        $alo = vreinterpretq_u16_s16(vaddw_s8(vreinterpretq_s16_u16($alo), vget_low_s8(s)));
                        $ahi = vreinterpretq_u16_s16(vaddw_high_s8(vreinterpretq_s16_u16($ahi), s));
                    )+
                    i += 4;
                }
                if i + 1 < n_d8 {
                    let t0 = vld1q_s8((*d_luts.add(i)).as_ptr() as *const i8);
                    let t1 = vld1q_s8((*d_luts.add(i + 1)).as_ptr() as *const i8);
                    let r0 = *d_addrs.add(i) as *const u8;
                    let r1 = *d_addrs.add(i + 1) as *const u8;
                    $(
                        let s = vaddq_s8(
                            vqtbl1q_s8(t0, vld1q_u8(r0.add($base))),
                            vqtbl1q_s8(t1, vld1q_u8(r1.add($base))),
                        );
                        $alo = vreinterpretq_u16_s16(vaddw_s8(vreinterpretq_s16_u16($alo), vget_low_s8(s)));
                        $ahi = vreinterpretq_u16_s16(vaddw_high_s8(vreinterpretq_s16_u16($ahi), s));
                    )+
                    i += 2;
                }
                if i < n_d8 {
                    let t0 = vld1q_s8((*d_luts.add(i)).as_ptr() as *const i8);
                    let r0 = *d_addrs.add(i) as *const u8;
                    $(
                        let s = vqtbl1q_s8(t0, vld1q_u8(r0.add($base)));
                        $alo = vreinterpretq_u16_s16(vaddw_s8(vreinterpretq_s16_u16($alo), vget_low_s8(s)));
                        $ahi = vreinterpretq_u16_s16(vaddw_high_s8(vreinterpretq_s16_u16($ahi), s));
                    )+
                }
            }};
        }
        let mut bi = 0usize;
        while bi + 4 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let base2 = (*active_blks.add(bi + 2) as usize) << 4;
            let base3 = (*active_blks.add(bi + 3) as usize) << 4;
            let base4 = (*active_blks.add(bi + 4) as usize) << 4;
            let base5 = if bi + 5 < n_blks { (*active_blks.add(bi + 5) as usize) << 4 } else { base0 };
            let base6 = if bi + 6 < n_blks { (*active_blks.add(bi + 6) as usize) << 4 } else { base0 };
            let base7 = if bi + 7 < n_blks { (*active_blks.add(bi + 7) as usize) << 4 } else { base0 };
            let mut acc0_lo = vld1q_u16(out_ptr.add(base0));
            let mut acc0_hi = vld1q_u16(out_ptr.add(base0 + 8));
            let mut acc1_lo = vld1q_u16(out_ptr.add(base1));
            let mut acc1_hi = vld1q_u16(out_ptr.add(base1 + 8));
            let mut acc2_lo = vld1q_u16(out_ptr.add(base2));
            let mut acc2_hi = vld1q_u16(out_ptr.add(base2 + 8));
            let mut acc3_lo = vld1q_u16(out_ptr.add(base3));
            let mut acc3_hi = vld1q_u16(out_ptr.add(base3 + 8));
            let mut acc4_lo = vld1q_u16(out_ptr.add(base4));
            let mut acc4_hi = vld1q_u16(out_ptr.add(base4 + 8));
            let mut acc5_lo = vld1q_u16(out_ptr.add(base5));
            let mut acc5_hi = vld1q_u16(out_ptr.add(base5 + 8));
            let mut acc6_lo = vld1q_u16(out_ptr.add(base6));
            let mut acc6_hi = vld1q_u16(out_ptr.add(base6 + 8));
            let mut acc7_lo = vld1q_u16(out_ptr.add(base7));
            let mut acc7_hi = vld1q_u16(out_ptr.add(base7 + 8));
            s31_body!(
                (base0, acc0_lo, acc0_hi),
                (base1, acc1_lo, acc1_hi),
                (base2, acc2_lo, acc2_hi),
                (base3, acc3_lo, acc3_hi),
                (base4, acc4_lo, acc4_hi),
                (base5, acc5_lo, acc5_hi),
                (base6, acc6_lo, acc6_hi),
                (base7, acc7_lo, acc7_hi)
            );
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            store_and_bmax!(bi, base0, acc0_lo, acc0_hi, v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 1, base1, acc1_lo, acc1_hi, v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 2, base2, acc2_lo, acc2_hi, v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 3, base3, acc3_lo, acc3_hi, v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 4, base4, acc4_lo, acc4_hi, v_pow_lo, v_pow_hi);
            if bi + 5 < n_blks { store_and_bmax!(bi + 5, base5, acc5_lo, acc5_hi, v_pow_lo, v_pow_hi); }
            if bi + 6 < n_blks { store_and_bmax!(bi + 6, base6, acc6_lo, acc6_hi, v_pow_lo, v_pow_hi); }
            if bi + 7 < n_blks { store_and_bmax!(bi + 7, base7, acc7_lo, acc7_hi, v_pow_lo, v_pow_hi); }
            bi += 8;
        }
        if bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = if bi + 1 < n_blks { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let base2 = if bi + 2 < n_blks { (*active_blks.add(bi + 2) as usize) << 4 } else { base0 };
            let base3 = if bi + 3 < n_blks { (*active_blks.add(bi + 3) as usize) << 4 } else { base0 };
            let mut acc0_lo = vld1q_u16(out_ptr.add(base0));
            let mut acc0_hi = vld1q_u16(out_ptr.add(base0 + 8));
            let mut acc1_lo = vld1q_u16(out_ptr.add(base1));
            let mut acc1_hi = vld1q_u16(out_ptr.add(base1 + 8));
            let mut acc2_lo = vld1q_u16(out_ptr.add(base2));
            let mut acc2_hi = vld1q_u16(out_ptr.add(base2 + 8));
            let mut acc3_lo = vld1q_u16(out_ptr.add(base3));
            let mut acc3_hi = vld1q_u16(out_ptr.add(base3 + 8));
            s31_body!(
                (base0, acc0_lo, acc0_hi),
                (base1, acc1_lo, acc1_hi),
                (base2, acc2_lo, acc2_hi),
                (base3, acc3_lo, acc3_hi)
            );
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            store_and_bmax!(bi, base0, acc0_lo, acc0_hi, v_pow_lo, v_pow_hi);
            if bi + 1 < n_blks { store_and_bmax!(bi + 1, base1, acc1_lo, acc1_hi, v_pow_lo, v_pow_hi); }
            if bi + 2 < n_blks { store_and_bmax!(bi + 2, base2, acc2_lo, acc2_hi, v_pow_lo, v_pow_hi); }
            if bi + 3 < n_blks { store_and_bmax!(bi + 3, base3, acc3_lo, acc3_hi, v_pow_lo, v_pow_hi); }
        }
        vst1q_u16(bmax_ptr.add(n_blks), vdupq_n_u16(0));
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
unsafe fn eval_gains_delta_s63_neon(scratch: &mut WGainScratch, n_d8: usize, n_blks: usize) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let d_addrs = scratch.d_row_addrs.as_ptr();
        let d_luts = scratch.d_luts.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        macro_rules! store_and_bmax {
            ($bi_idx:expr, $base:expr, $acc_lo:expr, $acc_hi:expr, $vpl:expr, $vph:expr) => {{
                let amask = vdupq_n_u16(*active_blk_masks.add($bi_idx));
                let g_lo = vandq_u16($acc_lo, vtstq_u16(amask, $vpl));
                let g_hi = vandq_u16($acc_hi, vtstq_u16(amask, $vph));
                vst1q_u16(out_ptr.add($base), g_lo);
                vst1q_u16(out_ptr.add($base + 8), g_hi);
                *bmax_ptr.add($bi_idx) = vmaxvq_u16(vmaxq_u16(g_lo, g_hi));
            }};
        }
        macro_rules! s63_body {
            ($(($base:ident, $alo:ident, $ahi:ident)),+) => {{
                let mut i = 0usize;
                while i + 1 < n_d8 {
                    let t0 = vld1q_s8((*d_luts.add(i)).as_ptr() as *const i8);
                    let t1 = vld1q_s8((*d_luts.add(i + 1)).as_ptr() as *const i8);
                    let r0 = *d_addrs.add(i) as *const u8;
                    let r1 = *d_addrs.add(i + 1) as *const u8;
                    $(
                        let s = vaddq_s8(
                            vqtbl1q_s8(t0, vld1q_u8(r0.add($base))),
                            vqtbl1q_s8(t1, vld1q_u8(r1.add($base))),
                        );
                        $alo = vreinterpretq_u16_s16(vaddw_s8(vreinterpretq_s16_u16($alo), vget_low_s8(s)));
                        $ahi = vreinterpretq_u16_s16(vaddw_high_s8(vreinterpretq_s16_u16($ahi), s));
                    )+
                    i += 2;
                }
                if i < n_d8 {
                    let t0 = vld1q_s8((*d_luts.add(i)).as_ptr() as *const i8);
                    let r0 = *d_addrs.add(i) as *const u8;
                    $(
                        let s = vqtbl1q_s8(t0, vld1q_u8(r0.add($base)));
                        $alo = vreinterpretq_u16_s16(vaddw_s8(vreinterpretq_s16_u16($alo), vget_low_s8(s)));
                        $ahi = vreinterpretq_u16_s16(vaddw_high_s8(vreinterpretq_s16_u16($ahi), s));
                    )+
                }
            }};
        }
        let mut bi = 0usize;
        while bi + 4 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let base2 = (*active_blks.add(bi + 2) as usize) << 4;
            let base3 = (*active_blks.add(bi + 3) as usize) << 4;
            let base4 = (*active_blks.add(bi + 4) as usize) << 4;
            let base5 = if bi + 5 < n_blks { (*active_blks.add(bi + 5) as usize) << 4 } else { base0 };
            let base6 = if bi + 6 < n_blks { (*active_blks.add(bi + 6) as usize) << 4 } else { base0 };
            let base7 = if bi + 7 < n_blks { (*active_blks.add(bi + 7) as usize) << 4 } else { base0 };
            let mut acc0_lo = vld1q_u16(out_ptr.add(base0));
            let mut acc0_hi = vld1q_u16(out_ptr.add(base0 + 8));
            let mut acc1_lo = vld1q_u16(out_ptr.add(base1));
            let mut acc1_hi = vld1q_u16(out_ptr.add(base1 + 8));
            let mut acc2_lo = vld1q_u16(out_ptr.add(base2));
            let mut acc2_hi = vld1q_u16(out_ptr.add(base2 + 8));
            let mut acc3_lo = vld1q_u16(out_ptr.add(base3));
            let mut acc3_hi = vld1q_u16(out_ptr.add(base3 + 8));
            let mut acc4_lo = vld1q_u16(out_ptr.add(base4));
            let mut acc4_hi = vld1q_u16(out_ptr.add(base4 + 8));
            let mut acc5_lo = vld1q_u16(out_ptr.add(base5));
            let mut acc5_hi = vld1q_u16(out_ptr.add(base5 + 8));
            let mut acc6_lo = vld1q_u16(out_ptr.add(base6));
            let mut acc6_hi = vld1q_u16(out_ptr.add(base6 + 8));
            let mut acc7_lo = vld1q_u16(out_ptr.add(base7));
            let mut acc7_hi = vld1q_u16(out_ptr.add(base7 + 8));
            s63_body!(
                (base0, acc0_lo, acc0_hi),
                (base1, acc1_lo, acc1_hi),
                (base2, acc2_lo, acc2_hi),
                (base3, acc3_lo, acc3_hi),
                (base4, acc4_lo, acc4_hi),
                (base5, acc5_lo, acc5_hi),
                (base6, acc6_lo, acc6_hi),
                (base7, acc7_lo, acc7_hi)
            );
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            store_and_bmax!(bi, base0, acc0_lo, acc0_hi, v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 1, base1, acc1_lo, acc1_hi, v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 2, base2, acc2_lo, acc2_hi, v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 3, base3, acc3_lo, acc3_hi, v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 4, base4, acc4_lo, acc4_hi, v_pow_lo, v_pow_hi);
            if bi + 5 < n_blks { store_and_bmax!(bi + 5, base5, acc5_lo, acc5_hi, v_pow_lo, v_pow_hi); }
            if bi + 6 < n_blks { store_and_bmax!(bi + 6, base6, acc6_lo, acc6_hi, v_pow_lo, v_pow_hi); }
            if bi + 7 < n_blks { store_and_bmax!(bi + 7, base7, acc7_lo, acc7_hi, v_pow_lo, v_pow_hi); }
            bi += 8;
        }
        if bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = if bi + 1 < n_blks { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let base2 = if bi + 2 < n_blks { (*active_blks.add(bi + 2) as usize) << 4 } else { base0 };
            let base3 = if bi + 3 < n_blks { (*active_blks.add(bi + 3) as usize) << 4 } else { base0 };
            let mut acc0_lo = vld1q_u16(out_ptr.add(base0));
            let mut acc0_hi = vld1q_u16(out_ptr.add(base0 + 8));
            let mut acc1_lo = vld1q_u16(out_ptr.add(base1));
            let mut acc1_hi = vld1q_u16(out_ptr.add(base1 + 8));
            let mut acc2_lo = vld1q_u16(out_ptr.add(base2));
            let mut acc2_hi = vld1q_u16(out_ptr.add(base2 + 8));
            let mut acc3_lo = vld1q_u16(out_ptr.add(base3));
            let mut acc3_hi = vld1q_u16(out_ptr.add(base3 + 8));
            s63_body!(
                (base0, acc0_lo, acc0_hi),
                (base1, acc1_lo, acc1_hi),
                (base2, acc2_lo, acc2_hi),
                (base3, acc3_lo, acc3_hi)
            );
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            store_and_bmax!(bi, base0, acc0_lo, acc0_hi, v_pow_lo, v_pow_hi);
            if bi + 1 < n_blks { store_and_bmax!(bi + 1, base1, acc1_lo, acc1_hi, v_pow_lo, v_pow_hi); }
            if bi + 2 < n_blks { store_and_bmax!(bi + 2, base2, acc2_lo, acc2_hi, v_pow_lo, v_pow_hi); }
            if bi + 3 < n_blks { store_and_bmax!(bi + 3, base3, acc3_lo, acc3_hi, v_pow_lo, v_pow_hi); }
        }
        vst1q_u16(bmax_ptr.add(n_blks), vdupq_n_u16(0));
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
unsafe fn eval_gains_delta_d8_neon(scratch: &mut WGainScratch, n_d8: usize, n_blks: usize) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let d_addrs = scratch.d_row_addrs.as_ptr();
        let d_luts = scratch.d_luts.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        macro_rules! store_and_bmax {
            ($bi_idx:expr, $base:expr, $acc_lo:expr, $acc_hi:expr, $vpl:expr, $vph:expr) => {{
                let amask = vdupq_n_u16(*active_blk_masks.add($bi_idx));
                let g_lo = vandq_u16($acc_lo, vtstq_u16(amask, $vpl));
                let g_hi = vandq_u16($acc_hi, vtstq_u16(amask, $vph));
                vst1q_u16(out_ptr.add($base), g_lo);
                vst1q_u16(out_ptr.add($base + 8), g_hi);
                *bmax_ptr.add($bi_idx) = vmaxvq_u16(vmaxq_u16(g_lo, g_hi));
            }};
        }
        macro_rules! d8_body {
            ($(($base:ident, $alo:ident, $ahi:ident)),+) => {{
                let mut i = 0usize;
                while i + 1 < n_d8 {
                    let t0 = vld1q_s8((*d_luts.add(i)).as_ptr() as *const i8);
                    let t1 = vld1q_s8((*d_luts.add(i + 1)).as_ptr() as *const i8);
                    let r0 = *d_addrs.add(i) as *const u8;
                    let r1 = *d_addrs.add(i + 1) as *const u8;
                    $(
                        let s0 = vqtbl1q_s8(t0, vld1q_u8(r0.add($base)));
                        let s1 = vqtbl1q_s8(t1, vld1q_u8(r1.add($base)));
                        $alo = vreinterpretq_u16_s16(vaddw_s8(vreinterpretq_s16_u16($alo), vget_low_s8(s0)));
                        $ahi = vreinterpretq_u16_s16(vaddw_high_s8(vreinterpretq_s16_u16($ahi), s0));
                        $alo = vreinterpretq_u16_s16(vaddw_s8(vreinterpretq_s16_u16($alo), vget_low_s8(s1)));
                        $ahi = vreinterpretq_u16_s16(vaddw_high_s8(vreinterpretq_s16_u16($ahi), s1));
                    )+
                    i += 2;
                }
                if i < n_d8 {
                    let t0 = vld1q_s8((*d_luts.add(i)).as_ptr() as *const i8);
                    let r0 = *d_addrs.add(i) as *const u8;
                    $(
                        let s = vqtbl1q_s8(t0, vld1q_u8(r0.add($base)));
                        $alo = vreinterpretq_u16_s16(vaddw_s8(vreinterpretq_s16_u16($alo), vget_low_s8(s)));
                        $ahi = vreinterpretq_u16_s16(vaddw_high_s8(vreinterpretq_s16_u16($ahi), s));
                    )+
                }
            }};
        }
        let mut bi = 0usize;
        while bi + 4 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let base2 = (*active_blks.add(bi + 2) as usize) << 4;
            let base3 = (*active_blks.add(bi + 3) as usize) << 4;
            let base4 = (*active_blks.add(bi + 4) as usize) << 4;
            let base5 = if bi + 5 < n_blks { (*active_blks.add(bi + 5) as usize) << 4 } else { base0 };
            let base6 = if bi + 6 < n_blks { (*active_blks.add(bi + 6) as usize) << 4 } else { base0 };
            let base7 = if bi + 7 < n_blks { (*active_blks.add(bi + 7) as usize) << 4 } else { base0 };
            let mut acc0_lo = vld1q_u16(out_ptr.add(base0));
            let mut acc0_hi = vld1q_u16(out_ptr.add(base0 + 8));
            let mut acc1_lo = vld1q_u16(out_ptr.add(base1));
            let mut acc1_hi = vld1q_u16(out_ptr.add(base1 + 8));
            let mut acc2_lo = vld1q_u16(out_ptr.add(base2));
            let mut acc2_hi = vld1q_u16(out_ptr.add(base2 + 8));
            let mut acc3_lo = vld1q_u16(out_ptr.add(base3));
            let mut acc3_hi = vld1q_u16(out_ptr.add(base3 + 8));
            let mut acc4_lo = vld1q_u16(out_ptr.add(base4));
            let mut acc4_hi = vld1q_u16(out_ptr.add(base4 + 8));
            let mut acc5_lo = vld1q_u16(out_ptr.add(base5));
            let mut acc5_hi = vld1q_u16(out_ptr.add(base5 + 8));
            let mut acc6_lo = vld1q_u16(out_ptr.add(base6));
            let mut acc6_hi = vld1q_u16(out_ptr.add(base6 + 8));
            let mut acc7_lo = vld1q_u16(out_ptr.add(base7));
            let mut acc7_hi = vld1q_u16(out_ptr.add(base7 + 8));
            d8_body!(
                (base0, acc0_lo, acc0_hi),
                (base1, acc1_lo, acc1_hi),
                (base2, acc2_lo, acc2_hi),
                (base3, acc3_lo, acc3_hi),
                (base4, acc4_lo, acc4_hi),
                (base5, acc5_lo, acc5_hi),
                (base6, acc6_lo, acc6_hi),
                (base7, acc7_lo, acc7_hi)
            );
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            store_and_bmax!(bi, base0, acc0_lo, acc0_hi, v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 1, base1, acc1_lo, acc1_hi, v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 2, base2, acc2_lo, acc2_hi, v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 3, base3, acc3_lo, acc3_hi, v_pow_lo, v_pow_hi);
            store_and_bmax!(bi + 4, base4, acc4_lo, acc4_hi, v_pow_lo, v_pow_hi);
            if bi + 5 < n_blks { store_and_bmax!(bi + 5, base5, acc5_lo, acc5_hi, v_pow_lo, v_pow_hi); }
            if bi + 6 < n_blks { store_and_bmax!(bi + 6, base6, acc6_lo, acc6_hi, v_pow_lo, v_pow_hi); }
            if bi + 7 < n_blks { store_and_bmax!(bi + 7, base7, acc7_lo, acc7_hi, v_pow_lo, v_pow_hi); }
            bi += 8;
        }
        if bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = if bi + 1 < n_blks { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let base2 = if bi + 2 < n_blks { (*active_blks.add(bi + 2) as usize) << 4 } else { base0 };
            let base3 = if bi + 3 < n_blks { (*active_blks.add(bi + 3) as usize) << 4 } else { base0 };
            let mut acc0_lo = vld1q_u16(out_ptr.add(base0));
            let mut acc0_hi = vld1q_u16(out_ptr.add(base0 + 8));
            let mut acc1_lo = vld1q_u16(out_ptr.add(base1));
            let mut acc1_hi = vld1q_u16(out_ptr.add(base1 + 8));
            let mut acc2_lo = vld1q_u16(out_ptr.add(base2));
            let mut acc2_hi = vld1q_u16(out_ptr.add(base2 + 8));
            let mut acc3_lo = vld1q_u16(out_ptr.add(base3));
            let mut acc3_hi = vld1q_u16(out_ptr.add(base3 + 8));
            d8_body!(
                (base0, acc0_lo, acc0_hi),
                (base1, acc1_lo, acc1_hi),
                (base2, acc2_lo, acc2_hi),
                (base3, acc3_lo, acc3_hi)
            );
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            store_and_bmax!(bi, base0, acc0_lo, acc0_hi, v_pow_lo, v_pow_hi);
            if bi + 1 < n_blks { store_and_bmax!(bi + 1, base1, acc1_lo, acc1_hi, v_pow_lo, v_pow_hi); }
            if bi + 2 < n_blks { store_and_bmax!(bi + 2, base2, acc2_lo, acc2_hi, v_pow_lo, v_pow_hi); }
            if bi + 3 < n_blks { store_and_bmax!(bi + 3, base3, acc3_lo, acc3_hi, v_pow_lo, v_pow_hi); }
        }
        vst1q_u16(bmax_ptr.add(n_blks), vdupq_n_u16(0));
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
unsafe fn eval_gains_delta_d16_tail_neon(scratch: &mut WGainScratch, n_d16: usize, n_blks: usize) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let d16_addrs = scratch.d16_row_addrs.as_ptr();
        let d16_lo = scratch.d16_luts_lo.as_ptr();
        let d16_hi = scratch.d16_luts_hi.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
        let mut bi = 0usize;
        while bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = if bi + 1 < n_blks { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let base2 = if bi + 2 < n_blks { (*active_blks.add(bi + 2) as usize) << 4 } else { base0 };
            let base3 = if bi + 3 < n_blks { (*active_blks.add(bi + 3) as usize) << 4 } else { base0 };
            let mut acc0_lo = vld1q_u16(out_ptr.add(base0));
            let mut acc0_hi = vld1q_u16(out_ptr.add(base0 + 8));
            let mut acc1_lo = vld1q_u16(out_ptr.add(base1));
            let mut acc1_hi = vld1q_u16(out_ptr.add(base1 + 8));
            let mut acc2_lo = vld1q_u16(out_ptr.add(base2));
            let mut acc2_hi = vld1q_u16(out_ptr.add(base2 + 8));
            let mut acc3_lo = vld1q_u16(out_ptr.add(base3));
            let mut acc3_hi = vld1q_u16(out_ptr.add(base3 + 8));
            let mut hi0_b = vdupq_n_u8(0);
            let mut hi1_b = vdupq_n_u8(0);
            let mut hi2_b = vdupq_n_u8(0);
            let mut hi3_b = vdupq_n_u8(0);
            for j in 0..n_d16 {
                let tlo = vld1q_u8((*d16_lo.add(j)).as_ptr());
                let thi = vld1q_u8((*d16_hi.add(j)).as_ptr());
                let row = *d16_addrs.add(j) as *const u8;
                let idx0 = vld1q_u8(row.add(base0));
                let idx1 = vld1q_u8(row.add(base1));
                let idx2 = vld1q_u8(row.add(base2));
                let idx3 = vld1q_u8(row.add(base3));
                let lo0 = vqtbl1q_u8(tlo, idx0);
                let lo1 = vqtbl1q_u8(tlo, idx1);
                let lo2 = vqtbl1q_u8(tlo, idx2);
                let lo3 = vqtbl1q_u8(tlo, idx3);
                acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(lo0));
                acc0_hi = vaddw_high_u8(acc0_hi, lo0);
                acc1_lo = vaddw_u8(acc1_lo, vget_low_u8(lo1));
                acc1_hi = vaddw_high_u8(acc1_hi, lo1);
                acc2_lo = vaddw_u8(acc2_lo, vget_low_u8(lo2));
                acc2_hi = vaddw_high_u8(acc2_hi, lo2);
                acc3_lo = vaddw_u8(acc3_lo, vget_low_u8(lo3));
                acc3_hi = vaddw_high_u8(acc3_hi, lo3);
                hi0_b = vaddq_u8(hi0_b, vqtbl1q_u8(thi, idx0));
                hi1_b = vaddq_u8(hi1_b, vqtbl1q_u8(thi, idx1));
                hi2_b = vaddq_u8(hi2_b, vqtbl1q_u8(thi, idx2));
                hi3_b = vaddq_u8(hi3_b, vqtbl1q_u8(thi, idx3));
            }
            acc0_lo = vaddq_u16(acc0_lo, vshll_n_u8::<8>(vget_low_u8(hi0_b)));
            acc0_hi = vaddq_u16(acc0_hi, vshll_high_n_u8::<8>(hi0_b));
            acc1_lo = vaddq_u16(acc1_lo, vshll_n_u8::<8>(vget_low_u8(hi1_b)));
            acc1_hi = vaddq_u16(acc1_hi, vshll_high_n_u8::<8>(hi1_b));
            acc2_lo = vaddq_u16(acc2_lo, vshll_n_u8::<8>(vget_low_u8(hi2_b)));
            acc2_hi = vaddq_u16(acc2_hi, vshll_high_n_u8::<8>(hi2_b));
            acc3_lo = vaddq_u16(acc3_lo, vshll_n_u8::<8>(vget_low_u8(hi3_b)));
            acc3_hi = vaddq_u16(acc3_hi, vshll_high_n_u8::<8>(hi3_b));
            macro_rules! sm {
                ($idx:expr, $b:expr, $al:expr, $ah:expr) => {{
                    let amask = vdupq_n_u16(*active_blk_masks.add($idx));
                    let gl = vandq_u16($al, vtstq_u16(amask, v_pow_lo));
                    let gh = vandq_u16($ah, vtstq_u16(amask, v_pow_hi));
                    vst1q_u16(out_ptr.add($b), gl);
                    vst1q_u16(out_ptr.add($b + 8), gh);
                    *bmax_ptr.add($idx) = vmaxvq_u16(vmaxq_u16(gl, gh));
                }};
            }
            sm!(bi, base0, acc0_lo, acc0_hi);
            if bi + 1 < n_blks { sm!(bi + 1, base1, acc1_lo, acc1_hi); }
            if bi + 2 < n_blks { sm!(bi + 2, base2, acc2_lo, acc2_hi); }
            if bi + 3 < n_blks { sm!(bi + 3, base3, acc3_lo, acc3_hi); }
            bi += 4;
        }
        vst1q_u16(bmax_ptr.add(n_blks), vdupq_n_u16(0));
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
unsafe fn eval_gains_pattab_delta_neon(
    _mask_nibs: &[u8],
    scratch: &mut WGainScratch,
    kind: DeltaKind,
    n_d8: usize,
    n_d16: usize,
    n_blks: usize,
) {
    unsafe {
        if n_d8 > 0 || n_d16 == 0 {
            match kind {
                DeltaKind::S31 => eval_gains_delta_s31_neon(scratch, n_d8, n_blks),
                DeltaKind::S63 => eval_gains_delta_s63_neon(scratch, n_d8, n_blks),
                DeltaKind::D8 | DeltaKind::Mixed => eval_gains_delta_d8_neon(scratch, n_d8, n_blks),
            }
        }
        if n_d16 > 0 {
            eval_gains_delta_d16_tail_neon(scratch, n_d16, n_blks);
        }
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn eval_gains_pattab_delta(
    mask_nibs: &[u8],
    scratch: &mut WGainScratch,
    kind: DeltaKind,
    n_d8: usize,
    n_d16: usize,
    n_blks: usize,
) {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    unsafe {
        eval_gains_pattab_delta_neon(mask_nibs, scratch, kind, n_d8, n_d16, n_blks)
    }
    #[cfg(target_arch = "x86_64")]
    {
        #[cfg(target_feature = "avx2")]
        return unsafe { wgain_avx2::eval_gains_pattab_delta_avx2(mask_nibs, scratch, kind, n_d8, n_d16, n_blks) };
        #[cfg(not(target_feature = "avx2"))]
        if std::arch::is_x86_feature_detected!("avx2") {
            return unsafe { wgain_avx2::eval_gains_pattab_delta_avx2(mask_nibs, scratch, kind, n_d8, n_d16, n_blks) };
        }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "avx2")
    )))]
    {
        eval_gains_pattab_delta_scalar(mask_nibs, scratch, kind, n_d8, n_d16, n_blks)
    }
}

#[cfg(all(test, target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn cmpswap_intra1_u32(
    v: std::arch::aarch64::uint32x4_t,
    mask: std::arch::aarch64::uint32x4_t,
) -> std::arch::aarch64::uint32x4_t {
    use std::arch::aarch64::*;
    unsafe {
        let p = vrev64q_u32(v);
        vbslq_u32(mask, vminq_u32(v, p), vmaxq_u32(v, p))
    }
}

#[cfg(all(test, target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn cmpswap_intra2_u32(
    v: std::arch::aarch64::uint32x4_t,
    mask: std::arch::aarch64::uint32x4_t,
) -> std::arch::aarch64::uint32x4_t {
    use std::arch::aarch64::*;
    unsafe {
        let p = vextq_u32::<2>(v, v);
        vbslq_u32(mask, vminq_u32(v, p), vmaxq_u32(v, p))
    }
}

#[cfg(all(test, target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn bitonic_sort8_asc_u32(
    mut x0: std::arch::aarch64::uint32x4_t,
    mut x1: std::arch::aarch64::uint32x4_t,
    m_1a: std::arch::aarch64::uint32x4_t,
    m_1d: std::arch::aarch64::uint32x4_t,
    m_1ad: std::arch::aarch64::uint32x4_t,
    m_1da: std::arch::aarch64::uint32x4_t,
    m_2a: std::arch::aarch64::uint32x4_t,
    m_2d: std::arch::aarch64::uint32x4_t,
) -> (std::arch::aarch64::uint32x4_t, std::arch::aarch64::uint32x4_t) {
    use std::arch::aarch64::*;
    unsafe {
        x0 = cmpswap_intra1_u32(x0, m_1ad);
        x1 = cmpswap_intra1_u32(x1, m_1da);
        x0 = cmpswap_intra2_u32(x0, m_2a);
        x1 = cmpswap_intra2_u32(x1, m_2d);
        x0 = cmpswap_intra1_u32(x0, m_1a);
        x1 = cmpswap_intra1_u32(x1, m_1d);
        let lo = vminq_u32(x0, x1);
        let hi = vmaxq_u32(x0, x1);
        let lo = cmpswap_intra1_u32(cmpswap_intra2_u32(lo, m_2a), m_1a);
        let hi = cmpswap_intra1_u32(cmpswap_intra2_u32(hi, m_2a), m_1a);
        (lo, hi)
    }
}

#[cfg(all(test, target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn bitonic_merge8_desc_u32(
    b0: std::arch::aarch64::uint32x4_t,
    b1: std::arch::aarch64::uint32x4_t,
    m_1d: std::arch::aarch64::uint32x4_t,
    m_2d: std::arch::aarch64::uint32x4_t,
) -> (std::arch::aarch64::uint32x4_t, std::arch::aarch64::uint32x4_t) {
    use std::arch::aarch64::*;
    unsafe {
        let hi = vmaxq_u32(b0, b1);
        let lo = vminq_u32(b0, b1);
        let hi = cmpswap_intra1_u32(cmpswap_intra2_u32(hi, m_2d), m_1d);
        let lo = cmpswap_intra1_u32(cmpswap_intra2_u32(lo, m_2d), m_1d);
        (hi, lo)
    }
}

#[cfg(all(test, target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn bitonic_merge8_asc_u32(
    b0: std::arch::aarch64::uint32x4_t,
    b1: std::arch::aarch64::uint32x4_t,
    m_1a: std::arch::aarch64::uint32x4_t,
    m_2a: std::arch::aarch64::uint32x4_t,
) -> (std::arch::aarch64::uint32x4_t, std::arch::aarch64::uint32x4_t) {
    use std::arch::aarch64::*;
    unsafe {
        let lo = vminq_u32(b0, b1);
        let hi = vmaxq_u32(b0, b1);
        let lo = cmpswap_intra1_u32(cmpswap_intra2_u32(lo, m_2a), m_1a);
        let hi = cmpswap_intra1_u32(cmpswap_intra2_u32(hi, m_2a), m_1a);
        (lo, hi)
    }
}

/// Candidate A1/A2: Pure-NEON Bitonic Top-8 (`rem <= 7`) / Top-16 (`rem <= 15`).
/// Returns `(top_sum, kth, max_all, g_next)` where `g_next` is the `(rem + 1)`-th largest gain.
#[cfg(all(test, target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn extract_top_rem_bitonic_neon<const COARSE_SKIP: bool>(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    rem: usize,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16, u16) {
    use std::arch::aarch64::*;
    const M_1A: [u32; 4] = [u32::MAX, 0, u32::MAX, 0];
    const M_1D: [u32; 4] = [0, u32::MAX, 0, u32::MAX];
    const M_1AD: [u32; 4] = [u32::MAX, 0, 0, u32::MAX];
    const M_1DA: [u32; 4] = [0, u32::MAX, u32::MAX, 0];
    const M_2A: [u32; 4] = [u32::MAX, u32::MAX, 0, 0];
    const M_2D: [u32; 4] = [0, 0, u32::MAX, u32::MAX];
    const IDX0: [u32; 4] = [0, 1, 2, 3];
    const IDX4: [u32; 4] = [4, 5, 6, 7];
    const IDX8: [u32; 4] = [8, 9, 10, 11];
    const IDX12: [u32; 4] = [12, 13, 14, 15];
    debug_assert!((1..=15).contains(&rem));
    unsafe {
        let m_1a = vld1q_u32(M_1A.as_ptr());
        let m_1d = vld1q_u32(M_1D.as_ptr());
        let m_1ad = vld1q_u32(M_1AD.as_ptr());
        let m_1da = vld1q_u32(M_1DA.as_ptr());
        let m_2a = vld1q_u32(M_2A.as_ptr());
        let m_2d = vld1q_u32(M_2D.as_ptr());
        let i0 = vld1q_u32(IDX0.as_ptr());
        let i4 = vld1q_u32(IDX4.as_ptr());
        let i8 = vld1q_u32(IDX8.as_ptr());
        let i12 = vld1q_u32(IDX12.as_ptr());
        let g_ptr = gains_u16.as_ptr();
        if rem <= 7 {
            let mut t0 = vdupq_n_u32(0);
            let mut t1 = vdupq_n_u32(0);
            let mut kth_g = 0u16;
            for &blk in active_blks {
                let base = (blk as usize) << 4;
                let g0 = vld1q_u16(g_ptr.add(base));
                let g1 = vld1q_u16(g_ptr.add(base + 8));
                if COARSE_SKIP && vmaxvq_u16(vmaxq_u16(g0, g1)) <= kth_g {
                    continue;
                }
                let vb = vdupq_n_u32(base as u32);
                if !COARSE_SKIP || vmaxvq_u16(g0) > kth_g {
                    let x0 = vorrq_u32(vshll_n_u16::<10>(vget_low_u16(g0)), vaddq_u32(vb, i0));
                    let x1 = vorrq_u32(vshll_high_n_u16::<10>(g0), vaddq_u32(vb, i4));
                    let (a0, a1) = bitonic_sort8_asc_u32(x0, x1, m_1a, m_1d, m_1ad, m_1da, m_2a, m_2d);
                    let (n0, n1) = bitonic_merge8_desc_u32(vmaxq_u32(t0, a0), vmaxq_u32(t1, a1), m_1d, m_2d);
                    t0 = n0;
                    t1 = n1;
                    if COARSE_SKIP {
                        kth_g = (vgetq_lane_u32::<3>(t1) >> 10) as u16;
                    }
                }
                if !COARSE_SKIP || vmaxvq_u16(g1) > kth_g {
                    let x0 = vorrq_u32(vshll_n_u16::<10>(vget_low_u16(g1)), vaddq_u32(vb, i8));
                    let x1 = vorrq_u32(vshll_high_n_u16::<10>(g1), vaddq_u32(vb, i12));
                    let (a0, a1) = bitonic_sort8_asc_u32(x0, x1, m_1a, m_1d, m_1ad, m_1da, m_2a, m_2d);
                    let (n0, n1) = bitonic_merge8_desc_u32(vmaxq_u32(t0, a0), vmaxq_u32(t1, a1), m_1d, m_2d);
                    t0 = n0;
                    t1 = n1;
                    if COARSE_SKIP {
                        kth_g = (vgetq_lane_u32::<3>(t1) >> 10) as u16;
                    }
                }
            }
            let mut arr = [0u32; 8];
            vst1q_u32(arr.as_mut_ptr(), t0);
            vst1q_u32(arr.as_mut_ptr().add(4), t1);
            let mut top_sum = 0u64;
            for r in 0..rem {
                let pk = *arr.get_unchecked(r);
                let g = (pk >> 10) as u16;
                top_sum += g as u64;
                *top_v.get_unchecked_mut(r) = if g > 0 { (pk & 0x3FF) as u16 } else { 0 };
            }
            let kth = (*arr.get_unchecked(rem - 1) >> 10) as u16;
            let top0 = (*arr.get_unchecked(0) >> 10) as u16;
            let g_next = (*arr.get_unchecked(rem) >> 10) as u16;
            (top_sum, kth, top0, g_next)
        } else {
            let mut t0 = vdupq_n_u32(0);
            let mut t1 = vdupq_n_u32(0);
            let mut t2 = vdupq_n_u32(0);
            let mut t3 = vdupq_n_u32(0);
            let mut kth_g = 0u16;
            for &blk in active_blks {
                let base = (blk as usize) << 4;
                let g0 = vld1q_u16(g_ptr.add(base));
                let g1 = vld1q_u16(g_ptr.add(base + 8));
                if COARSE_SKIP && vmaxvq_u16(vmaxq_u16(g0, g1)) <= kth_g {
                    continue;
                }
                let vb = vdupq_n_u32(base as u32);
                if !COARSE_SKIP || vmaxvq_u16(g0) > kth_g {
                    let x0 = vorrq_u32(vshll_n_u16::<10>(vget_low_u16(g0)), vaddq_u32(vb, i0));
                    let x1 = vorrq_u32(vshll_high_n_u16::<10>(g0), vaddq_u32(vb, i4));
                    let (a0, a1) = bitonic_sort8_asc_u32(x0, x1, m_1a, m_1d, m_1ad, m_1da, m_2a, m_2d);
                    let (a2, a3) = bitonic_merge8_asc_u32(vmaxq_u32(t2, a0), vmaxq_u32(t3, a1), m_1a, m_2a);
                    let u0 = vmaxq_u32(t0, a2);
                    let u2 = vminq_u32(t0, a2);
                    let u1 = vmaxq_u32(t1, a3);
                    let u3 = vminq_u32(t1, a3);
                    let (n0, n1) = bitonic_merge8_desc_u32(u0, u1, m_1d, m_2d);
                    let (n2, n3) = bitonic_merge8_desc_u32(u2, u3, m_1d, m_2d);
                    t0 = n0;
                    t1 = n1;
                    t2 = n2;
                    t3 = n3;
                    if COARSE_SKIP {
                        kth_g = (vgetq_lane_u32::<3>(t3) >> 10) as u16;
                    }
                }
                if !COARSE_SKIP || vmaxvq_u16(g1) > kth_g {
                    let x0 = vorrq_u32(vshll_n_u16::<10>(vget_low_u16(g1)), vaddq_u32(vb, i8));
                    let x1 = vorrq_u32(vshll_high_n_u16::<10>(g1), vaddq_u32(vb, i12));
                    let (a0, a1) = bitonic_sort8_asc_u32(x0, x1, m_1a, m_1d, m_1ad, m_1da, m_2a, m_2d);
                    let (a2, a3) = bitonic_merge8_asc_u32(vmaxq_u32(t2, a0), vmaxq_u32(t3, a1), m_1a, m_2a);
                    let u0 = vmaxq_u32(t0, a2);
                    let u2 = vminq_u32(t0, a2);
                    let u1 = vmaxq_u32(t1, a3);
                    let u3 = vminq_u32(t1, a3);
                    let (n0, n1) = bitonic_merge8_desc_u32(u0, u1, m_1d, m_2d);
                    let (n2, n3) = bitonic_merge8_desc_u32(u2, u3, m_1d, m_2d);
                    t0 = n0;
                    t1 = n1;
                    t2 = n2;
                    t3 = n3;
                    if COARSE_SKIP {
                        kth_g = (vgetq_lane_u32::<3>(t3) >> 10) as u16;
                    }
                }
            }
            let mut arr = [0u32; 16];
            vst1q_u32(arr.as_mut_ptr(), t0);
            vst1q_u32(arr.as_mut_ptr().add(4), t1);
            vst1q_u32(arr.as_mut_ptr().add(8), t2);
            vst1q_u32(arr.as_mut_ptr().add(12), t3);
            let mut top_sum = 0u64;
            for r in 0..rem {
                let pk = *arr.get_unchecked(r);
                let g = (pk >> 10) as u16;
                top_sum += g as u64;
                *top_v.get_unchecked_mut(r) = if g > 0 { (pk & 0x3FF) as u16 } else { 0 };
            }
            let kth = (*arr.get_unchecked(rem - 1) >> 10) as u16;
            let top0 = (*arr.get_unchecked(0) >> 10) as u16;
            let g_next = (*arr.get_unchecked(rem) >> 10) as u16;
            (top_sum, kth, top0, g_next)
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn probe_ge_inner_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    t_val: u16,
) -> (usize, u64, u16, u16) {
    use std::arch::aarch64::*;
    debug_assert!(t_val >= 1);
    unsafe {
        let vt = vdupq_n_u16(t_val);
        let v_ffff = vdupq_n_u16(u16::MAX);
        let mut cnt0 = vdupq_n_u16(0);
        let mut cnt1 = vdupq_n_u16(0);
        let mut sum0 = vdupq_n_u32(0);
        let mut sum1 = vdupq_n_u32(0);
        let mut min_ge0 = v_ffff;
        let mut min_ge1 = v_ffff;
        let mut max_lt0 = vdupq_n_u16(0);
        let mut max_lt1 = vdupq_n_u16(0);
        let g_ptr = gains_u16.as_ptr();
        let nb = active_blks.len();
        let mut bi = 0usize;
        while bi + 1 < nb {
            let b0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let b1 = (*active_blks.get_unchecked(bi + 1) as usize) << 4;
            let g0 = vld1q_u16(g_ptr.add(b0));
            let g1 = vld1q_u16(g_ptr.add(b0 + 8));
            let g2 = vld1q_u16(g_ptr.add(b1));
            let g3 = vld1q_u16(g_ptr.add(b1 + 8));
            let m0 = vcgeq_u16(g0, vt);
            let m1 = vcgeq_u16(g1, vt);
            let m2 = vcgeq_u16(g2, vt);
            let m3 = vcgeq_u16(g3, vt);
            cnt0 = vsubq_u16(vsubq_u16(cnt0, m0), m2);
            cnt1 = vsubq_u16(vsubq_u16(cnt1, m1), m3);
            sum0 = vpadalq_u16(vpadalq_u16(sum0, vandq_u16(g0, m0)), vandq_u16(g2, m2));
            sum1 = vpadalq_u16(vpadalq_u16(sum1, vandq_u16(g1, m1)), vandq_u16(g3, m3));
            min_ge0 = vminq_u16(min_ge0, vminq_u16(vbslq_u16(m0, g0, v_ffff), vbslq_u16(m1, g1, v_ffff)));
            min_ge1 = vminq_u16(min_ge1, vminq_u16(vbslq_u16(m2, g2, v_ffff), vbslq_u16(m3, g3, v_ffff)));
            max_lt0 = vmaxq_u16(max_lt0, vmaxq_u16(vbicq_u16(g0, m0), vbicq_u16(g1, m1)));
            max_lt1 = vmaxq_u16(max_lt1, vmaxq_u16(vbicq_u16(g2, m2), vbicq_u16(g3, m3)));
            bi += 2;
        }
        if bi < nb {
            let b0 = (*active_blks.get_unchecked(bi) as usize) << 4;
            let g0 = vld1q_u16(g_ptr.add(b0));
            let g1 = vld1q_u16(g_ptr.add(b0 + 8));
            let m0 = vcgeq_u16(g0, vt);
            let m1 = vcgeq_u16(g1, vt);
            cnt0 = vsubq_u16(cnt0, m0);
            cnt1 = vsubq_u16(cnt1, m1);
            sum0 = vpadalq_u16(sum0, vandq_u16(g0, m0));
            sum1 = vpadalq_u16(sum1, vandq_u16(g1, m1));
            min_ge0 = vminq_u16(min_ge0, vminq_u16(vbslq_u16(m0, g0, v_ffff), vbslq_u16(m1, g1, v_ffff)));
            max_lt0 = vmaxq_u16(max_lt0, vmaxq_u16(vbicq_u16(g0, m0), vbicq_u16(g1, m1)));
        }
        (
            vaddvq_u16(vaddq_u16(cnt0, cnt1)) as usize,
            vaddvq_u32(vaddq_u32(sum0, sum1)) as u64,
            vminvq_u16(vminq_u16(min_ge0, min_ge1)),
            vmaxvq_u16(vmaxq_u16(max_lt0, max_lt1)),
        )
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
const COMPRESS_4X32: [[u8; 16]; 16] = {
    let mut tbl = [[0u8; 16]; 16];
    let mut m = 0usize;
    while m < 16 {
        let mut out = 0usize;
        let mut lane = 0usize;
        while lane < 4 {
            if ((m >> lane) & 1) != 0 {
                let b = (lane * 4) as u8;
                tbl[m][out * 4] = b;
                tbl[m][out * 4 + 1] = b + 1;
                tbl[m][out * 4 + 2] = b + 2;
                tbl[m][out * 4 + 3] = b + 3;
                out += 1;
            }
            lane += 1;
        }
        m += 1;
    }
    tbl
};

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
const POPCNT4: [u8; 16] = [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4];

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
const COMPRESS_8X16: [[u8; 16]; 256] = {
    let mut tbl = [[0u8; 16]; 256];
    let mut m = 0usize;
    while m < 256 {
        let mut out = 0usize;
        let mut lane = 0usize;
        while lane < 8 {
            if ((m >> lane) & 1) != 0 {
                let b = (lane * 2) as u8;
                tbl[m][out * 2] = b;
                tbl[m][out * 2 + 1] = b + 1;
                out += 1;
            }
            lane += 1;
        }
        m += 1;
    }
    tbl
};

#[cfg(any(all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64"))]
const POPCNT8: [u8; 256] = {
    let mut tbl = [0u8; 256];
    let mut m = 0usize;
    while m < 256 {
        tbl[m] = (m as u8).count_ones() as u8;
        m += 1;
    }
    tbl
};

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn collect_ge_packed_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    t_val: u16,
    out_ptr: *mut u32,
) -> usize {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    const IDX0: [u32; 4] = [0, 1, 2, 3];
    const IDX4: [u32; 4] = [4, 5, 6, 7];
    const IDX8: [u32; 4] = [8, 9, 10, 11];
    const IDX12: [u32; 4] = [12, 13, 14, 15];
    debug_assert!(t_val >= 1);
    unsafe {
        let vt = vdupq_n_u16(t_val);
        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
        let i0 = vld1q_u32(IDX0.as_ptr());
        let i4 = vld1q_u32(IDX4.as_ptr());
        let i8 = vld1q_u32(IDX8.as_ptr());
        let i12 = vld1q_u32(IDX12.as_ptr());
        let g_ptr = gains_u16.as_ptr();
        let mut n = 0usize;
        for &blk in active_blks {
            let base = (blk as usize) << 4;
            let g0 = vld1q_u16(g_ptr.add(base));
            let g1 = vld1q_u16(g_ptr.add(base + 8));
            let m0 = vcgeq_u16(g0, vt);
            let m1 = vcgeq_u16(g1, vt);
            let hit = vaddvq_u16(vorrq_u16(
                vandq_u16(m0, v_pow_lo),
                vandq_u16(m1, v_pow_hi),
            )) as usize;
            if hit == 0 {
                continue;
            }
            let vb = vdupq_n_u32(base as u32);
            if (hit & 0xFF) != 0 {
                let m_0 = hit & 0xF;
                if m_0 != 0 {
                    let c0 = vorrq_u32(vshll_n_u16::<10>(vget_low_u16(g0)), vaddq_u32(vb, i0));
                    let p0 = vqtbl1q_u8(vreinterpretq_u8_u32(c0), vld1q_u8(COMPRESS_4X32.get_unchecked(m_0).as_ptr()));
                    vst1q_u32(out_ptr.add(n), vreinterpretq_u32_u8(p0));
                    n += *POPCNT4.get_unchecked(m_0) as usize;
                }
                let m_1 = (hit >> 4) & 0xF;
                if m_1 != 0 {
                    let c1 = vorrq_u32(vshll_high_n_u16::<10>(g0), vaddq_u32(vb, i4));
                    let p1 = vqtbl1q_u8(vreinterpretq_u8_u32(c1), vld1q_u8(COMPRESS_4X32.get_unchecked(m_1).as_ptr()));
                    vst1q_u32(out_ptr.add(n), vreinterpretq_u32_u8(p1));
                    n += *POPCNT4.get_unchecked(m_1) as usize;
                }
            }
            if (hit >> 8) != 0 {
                let m_2 = (hit >> 8) & 0xF;
                if m_2 != 0 {
                    let c2 = vorrq_u32(vshll_n_u16::<10>(vget_low_u16(g1)), vaddq_u32(vb, i8));
                    let p2 = vqtbl1q_u8(vreinterpretq_u8_u32(c2), vld1q_u8(COMPRESS_4X32.get_unchecked(m_2).as_ptr()));
                    vst1q_u32(out_ptr.add(n), vreinterpretq_u32_u8(p2));
                    n += *POPCNT4.get_unchecked(m_2) as usize;
                }
                let m_3 = (hit >> 12) & 0xF;
                if m_3 != 0 {
                    let c3 = vorrq_u32(vshll_high_n_u16::<10>(g1), vaddq_u32(vb, i12));
                    let p3 = vqtbl1q_u8(vreinterpretq_u8_u32(c3), vld1q_u8(COMPRESS_4X32.get_unchecked(m_3).as_ptr()));
                    vst1q_u32(out_ptr.add(n), vreinterpretq_u32_u8(p3));
                    n += *POPCNT4.get_unchecked(m_3) as usize;
                }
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
    const IDX_LO: [u16; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
    const IDX_HI: [u16; 8] = [8, 9, 10, 11, 12, 13, 14, 15];
    debug_assert!(t_val >= 1);
    debug_assert!(limit <= MAX_N);
    unsafe {
        let vt = vdupq_n_u16(t_val);
        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
        let v_ilo = vld1q_u16(IDX_LO.as_ptr());
        let v_ihi = vld1q_u16(IDX_HI.as_ptr());
        let g_ptr = gains_u16.as_ptr();
        let mut buf = [std::mem::MaybeUninit::<u16>::uninit(); MAX_N + 16];
        let buf_ptr = buf.as_mut_ptr() as *mut u16;
        let mut n = 0usize;
        for &blk in active_blks {
            let base = (blk as usize) << 4;
            let g0 = vld1q_u16(g_ptr.add(base));
            let g1 = vld1q_u16(g_ptr.add(base + 8));
            let m0 = vcgeq_u16(g0, vt);
            let m1 = vcgeq_u16(g1, vt);
            let hit = vaddvq_u16(vorrq_u16(
                vandq_u16(m0, v_pow_lo),
                vandq_u16(m1, v_pow_hi),
            )) as usize;
            if hit == 0 {
                continue;
            }
            let vb = vdupq_n_u16(base as u16);
            let h_lo = hit & 0xFF;
            if h_lo != 0 {
                let p0 = vqtbl1q_u8(
                    vreinterpretq_u8_u16(vaddq_u16(vb, v_ilo)),
                    vld1q_u8(COMPRESS_8X16.get_unchecked(h_lo).as_ptr()),
                );
                vst1q_u16(buf_ptr.add(n), vreinterpretq_u16_u8(p0));
                n += *POPCNT8.get_unchecked(h_lo) as usize;
            }
            let h_hi = hit >> 8;
            if h_hi != 0 {
                let p1 = vqtbl1q_u8(
                    vreinterpretq_u8_u16(vaddq_u16(vb, v_ihi)),
                    vld1q_u8(COMPRESS_8X16.get_unchecked(h_hi).as_ptr()),
                );
                vst1q_u16(buf_ptr.add(n), vreinterpretq_u16_u8(p1));
                n += *POPCNT8.get_unchecked(h_hi) as usize;
            }
            if n >= limit {
                n = limit;
                break;
            }
        }
        std::ptr::copy_nonoverlapping(buf_ptr, top_v.as_mut_ptr(), n);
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
    const IDX_LO: [u16; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
    const IDX_HI: [u16; 8] = [8, 9, 10, 11, 12, 13, 14, 15];
    debug_assert!(eq_val >= 1);
    if start >= end {
        return;
    }
    let need = end - start;
    debug_assert!(need <= MAX_N);
    unsafe {
        let ve = vdupq_n_u16(eq_val);
        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
        let v_ilo = vld1q_u16(IDX_LO.as_ptr());
        let v_ihi = vld1q_u16(IDX_HI.as_ptr());
        let g_ptr = gains_u16.as_ptr();
        let mut buf = [std::mem::MaybeUninit::<u16>::uninit(); MAX_N + 16];
        let buf_ptr = buf.as_mut_ptr() as *mut u16;
        let mut n = 0usize;
        for &blk in active_blks {
            let base = (blk as usize) << 4;
            let g0 = vld1q_u16(g_ptr.add(base));
            let g1 = vld1q_u16(g_ptr.add(base + 8));
            let m0 = vceqq_u16(g0, ve);
            let m1 = vceqq_u16(g1, ve);
            let hit = vaddvq_u16(vorrq_u16(
                vandq_u16(m0, v_pow_lo),
                vandq_u16(m1, v_pow_hi),
            )) as usize;
            if hit == 0 {
                continue;
            }
            let vb = vdupq_n_u16(base as u16);
            let h_lo = hit & 0xFF;
            if h_lo != 0 {
                let p0 = vqtbl1q_u8(
                    vreinterpretq_u8_u16(vaddq_u16(vb, v_ilo)),
                    vld1q_u8(COMPRESS_8X16.get_unchecked(h_lo).as_ptr()),
                );
                vst1q_u16(buf_ptr.add(n), vreinterpretq_u16_u8(p0));
                n += *POPCNT8.get_unchecked(h_lo) as usize;
            }
            let h_hi = hit >> 8;
            if h_hi != 0 {
                let p1 = vqtbl1q_u8(
                    vreinterpretq_u8_u16(vaddq_u16(vb, v_ihi)),
                    vld1q_u8(COMPRESS_8X16.get_unchecked(h_hi).as_ptr()),
                );
                vst1q_u16(buf_ptr.add(n), vreinterpretq_u16_u8(p1));
                n += *POPCNT8.get_unchecked(h_hi) as usize;
            }
            if n >= need {
                n = need;
                break;
            }
        }
        std::ptr::copy_nonoverlapping(buf_ptr, top_v.as_mut_ptr().add(start), n);
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn finish_top_from_cand_u32(
    n_cand: usize,
    cand_ptr: *const u32,
    rem: usize,
    top_v: &mut [u16; MAX_N],
    max_all: u16,
) -> (u64, u16, u16, u16) {
    unsafe {
        let mut top_pk = [0u32; MAX_N + 1];
        let need_k = rem + 1;
        let mut k_lim = 0u32;
        for i in 0..n_cand {
            let pk = *cand_ptr.add(i);
            if pk > k_lim {
                let mut j = need_k - 1;
                while j > 0 && *top_pk.get_unchecked(j - 1) < pk {
                    *top_pk.get_unchecked_mut(j) = *top_pk.get_unchecked(j - 1);
                    j -= 1;
                }
                *top_pk.get_unchecked_mut(j) = pk;
                k_lim = *top_pk.get_unchecked(need_k - 1);
            }
        }
        let mut top_sum = 0u64;
        for r in 0..rem {
            let pk = *top_pk.get_unchecked(r);
            *top_v.get_unchecked_mut(r) = (pk & 0x3FF) as u16;
            top_sum += (pk >> 10) as u64;
        }
        let kth = (*top_pk.get_unchecked(rem - 1) >> 10) as u16;
        let g_next = (*top_pk.get_unchecked(rem) >> 10) as u16;
        (top_sum, kth, max_all, g_next)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn extract_top_rem_from_probe0_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    rem: usize,
    prune_sum_w: u64,
    t0: u16,
    probe0: (usize, u64, u16, u16, u16),
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16, u16) {
    debug_assert!((1..=MAX_N).contains(&rem));
    unsafe {
        let mut cand = [std::mem::MaybeUninit::<u32>::uninit(); 56];
        let cand_ptr = cand.as_mut_ptr() as *mut u32;
        let cand_cap = (rem + 24).min(48);
        let (cnt_ge, sum_ge, min_ge, max_lt, max_all) = probe0;
        if max_all == 0 {
            top_v.get_unchecked_mut(..rem).fill(0);
            return (0, 0, 0, 0);
        }
        let max_ub = (max_all as u64) * (rem as u64);
        if max_ub < prune_sum_w {
            return (max_ub, max_all, max_all, max_all);
        }
        if rem == 1 {
            collect_eq_indices_neon(gains_u16, active_blks, max_all, top_v, 0, 1);
            let gn = if cnt_ge == 1 { max_lt } else { max_all };
            return (max_all as u64, max_all, max_all, gn);
        }

        let mut lo: u16;
        let mut hi: u16;
        let mut from_below = false;
        let mut mean_hint = 0u16;
        if cnt_ge == rem {
            if sum_ge < prune_sum_w {
                return (sum_ge, min_ge, max_all, max_lt);
            }
            let written = collect_ge_indices_neon(gains_u16, active_blks, t0, top_v, rem);
            debug_assert_eq!(written, rem);
            return (sum_ge, min_ge, max_all, max_lt);
        } else if cnt_ge > rem && cnt_ge <= cand_cap {
            let n_cand = collect_ge_packed_neon(gains_u16, active_blks, t0, cand_ptr);
            return finish_top_from_cand_u32(n_cand, cand_ptr, rem, top_v, max_all);
        } else if cnt_ge < rem {
            let ub = sum_ge + ((rem - cnt_ge) as u64) * (max_lt as u64);
            if ub < prune_sum_w {
                return (ub, max_lt, max_all, max_lt);
            }
            if max_lt == 0 {
                let written = if cnt_ge > 0 {
                    collect_ge_indices_neon(gains_u16, active_blks, t0, top_v, cnt_ge)
                } else {
                    0
                };
                top_v.get_unchecked_mut(written..rem).fill(0);
                return (sum_ge, 0, max_all, 0);
            }
            lo = 1;
            hi = max_lt.min(t0.saturating_sub(1));
            from_below = true;
        } else {
            lo = min_ge.max(t0);
            hi = max_all;
            mean_hint = (sum_ge / (cnt_ge as u64)) as u16;
        }

        let mut iter = 0u32;
        while lo < hi {
            let mid = if iter == 0 {
                if mean_hint > lo && mean_hint <= hi {
                    mean_hint
                } else if from_below && hi - lo >= 2 {
                    hi.saturating_sub(((hi - lo) >> 4).max(1)).max(lo + 1)
                } else {
                    lo + ((hi - lo + 1) >> 1)
                }
            } else {
                lo + ((hi - lo + 1) >> 1)
            };
            iter += 1;
            let (c, s, mge, mlt) = probe_ge_inner_neon(gains_u16, active_blks, mid);
            if c == rem {
                if s < prune_sum_w {
                    return (s, mge, max_all, mlt);
                }
                let written = collect_ge_indices_neon(gains_u16, active_blks, mid, top_v, rem);
                debug_assert_eq!(written, rem);
                return (s, mge, max_all, mlt);
            } else if c > rem && c <= cand_cap {
                let n_cand = collect_ge_packed_neon(gains_u16, active_blks, mid, cand_ptr);
                return finish_top_from_cand_u32(n_cand, cand_ptr, rem, top_v, max_all);
            } else if c < rem {
                let ub = s + ((rem - c) as u64) * (mlt as u64);
                if ub < prune_sum_w {
                    return (ub, mlt, max_all, mlt);
                }
                if mlt == 0 {
                    let written = if c > 0 {
                        collect_ge_indices_neon(gains_u16, active_blks, mid, top_v, c)
                    } else {
                        0
                    };
                    top_v.get_unchecked_mut(written..rem).fill(0);
                    return (s, 0, max_all, 0);
                }
                hi = mlt.min(mid.saturating_sub(1));
            } else {
                lo = mge.max(mid);
            }
        }

        if lo == 1 {
            let (c1, s1, _, _) = probe_ge_inner_neon(gains_u16, active_blks, 1);
            if c1 < rem {
                let written = if c1 > 0 {
                    collect_ge_indices_neon(gains_u16, active_blks, 1, top_v, c1)
                } else {
                    0
                };
                top_v.get_unchecked_mut(written..rem).fill(0);
                return (s1, 0, max_all, 0);
            }
        }

        let kth = lo;
        let (cnt_gt, sum_gt) = if kth == u16::MAX {
            (0usize, 0u64)
        } else {
            let (cg, sg, _, _) = probe_ge_inner_neon(gains_u16, active_blks, kth + 1);
            (cg, sg)
        };
        debug_assert!(cnt_gt < rem);
        let top_sum = sum_gt + ((rem - cnt_gt) as u64) * (kth as u64);
        if top_sum < prune_sum_w {
            return (top_sum, kth, max_all, kth);
        }
        let written = if cnt_gt > 0 {
            collect_ge_indices_neon(gains_u16, active_blks, kth + 1, top_v, cnt_gt)
        } else {
            0
        };
        collect_eq_indices_neon(gains_u16, active_blks, kth, top_v, written, rem);
        (top_sum, kth, max_all, kth)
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
) -> (u64, u16, u16, u16) {
    let t0 = compute_probe0_t0(rem, prune_sum_w, hint_kth);
    unsafe {
        let probe0 = probe_ge_neon(gains_u16, active_blks, t0);
        extract_top_rem_from_probe0_neon(gains_u16, active_blks, rem, prune_sum_w, t0, probe0, top_v)
    }
}

#[allow(dead_code, clippy::too_many_arguments)]
#[inline(always)]
fn extract_top_rem_from_probe0(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    rem: usize,
    prune_sum_w: u64,
    t0: u16,
    probe0: (usize, u64, u16, u16, u16),
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16, u16) {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        let _ = active_blk_masks;
        unsafe { extract_top_rem_from_probe0_neon(gains_u16, active_blks, rem, prune_sum_w, t0, probe0, top_v) }
    }
    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    {
        let _ = (prune_sum_w, t0, probe0);
        let (s, k, m) = extract_top_rem_scalar(gains_u16, active_blks, active_blk_masks, rem, top_v);
        (s, k, m, k)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn blk_hit_mask_and_skipped_max_neon(
    bmax_ptr: *const u16,
    n_blks: usize,
    t_val: u16,
) -> (u64, u16) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    debug_assert!(t_val >= 1);
    unsafe {
        if n_blks == 0 {
            return (0, 0);
        }
        let vt = vdupq_n_u16(t_val);
        let p_lo = vld1q_u16(POW_LO.as_ptr());
        if n_blks <= 8 {
            let bm0 = vld1q_u16(bmax_ptr);
            let m0 = vcgeq_u16(bm0, vt);
            let hb = vaddvq_u16(vandq_u16(m0, p_lo)) as u64;
            let sk = vmaxvq_u16(vbicq_u16(bm0, m0));
            return (hb, sk);
        }
        let p_hi = vld1q_u16(POW_HI.as_ptr());
        if n_blks <= 16 {
            let bm0 = vld1q_u16(bmax_ptr);
            let bm1 = vld1q_u16(bmax_ptr.add(8));
            let m0 = vcgeq_u16(bm0, vt);
            let m1 = vcgeq_u16(bm1, vt);
            let hb = vaddvq_u16(vorrq_u16(vandq_u16(m0, p_lo), vandq_u16(m1, p_hi))) as u64;
            let sk = vmaxvq_u16(vmaxq_u16(vbicq_u16(bm0, m0), vbicq_u16(bm1, m1)));
            return (hb, sk);
        }
        if n_blks <= 24 {
            let bm0 = vld1q_u16(bmax_ptr);
            let bm1 = vld1q_u16(bmax_ptr.add(8));
            let bm2 = vld1q_u16(bmax_ptr.add(16));
            let m0 = vcgeq_u16(bm0, vt);
            let m1 = vcgeq_u16(bm1, vt);
            let m2 = vcgeq_u16(bm2, vt);
            let hb01 = vaddvq_u16(vorrq_u16(vandq_u16(m0, p_lo), vandq_u16(m1, p_hi))) as u64;
            let hb2 = vaddvq_u16(vandq_u16(m2, p_lo)) as u64;
            let sk = vmaxvq_u16(vmaxq_u16(
                vbicq_u16(bm0, m0),
                vmaxq_u16(vbicq_u16(bm1, m1), vbicq_u16(bm2, m2)),
            ));
            return (hb01 | (hb2 << 16), sk);
        }
        let mut hb = 0u64;
        let mut sk_v = vdupq_n_u16(0);
        let mut chunk = 0usize;
        while chunk < n_blks {
            let bmc = vld1q_u16(bmax_ptr.add(chunk));
            let mc = vcgeq_u16(bmc, vt);
            hb |= (vaddvq_u16(vandq_u16(mc, p_lo)) as u64) << chunk;
            sk_v = vmaxq_u16(sk_v, vbicq_u16(bmc, mc));
            chunk += 8;
        }
        (hb, vmaxvq_u16(sk_v))
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn rev4_u32(v: std::arch::aarch64::uint32x4_t) -> std::arch::aarch64::uint32x4_t {
    use std::arch::aarch64::*;
    unsafe {
        let r = vrev64q_u32(v);
        vextq_u32::<2>(r, r)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn bitonic_merge4_u32_desc(v: std::arch::aarch64::uint32x4_t) -> std::arch::aarch64::uint32x4_t {
    use std::arch::aarch64::*;
    unsafe {
        let h = vextq_u32::<2>(v, v);
        let mx = vmaxq_u32(v, h);
        let mn = vminq_u32(v, h);
        let v2 = vcombine_u32(vget_low_u32(mx), vget_low_u32(mn));
        let p = vrev64q_u32(v2);
        let mx2 = vmaxq_u32(v2, p);
        let mn2 = vminq_u32(v2, p);
        vtrn1q_u32(mx2, mn2)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn sort4_u32_desc(v: std::arch::aarch64::uint32x4_t) -> std::arch::aarch64::uint32x4_t {
    use std::arch::aarch64::*;
    const MASK_1001: [u32; 4] = [u32::MAX, 0, 0, u32::MAX];
    unsafe {
        let p = vrev64q_u32(v);
        let mx = vmaxq_u32(v, p);
        let mn = vminq_u32(v, p);
        let m = vld1q_u32(MASK_1001.as_ptr());
        let b = vbslq_u32(m, mx, mn);
        bitonic_merge4_u32_desc(b)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn bitonic_merge8_u32_desc(
    a: std::arch::aarch64::uint32x4_t,
    b: std::arch::aarch64::uint32x4_t,
) -> (std::arch::aarch64::uint32x4_t, std::arch::aarch64::uint32x4_t) {
    use std::arch::aarch64::*;
    unsafe {
        let hi = vmaxq_u32(a, b);
        let lo = vminq_u32(a, b);
        (bitonic_merge4_u32_desc(hi), bitonic_merge4_u32_desc(lo))
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn sort8_u32_desc(
    a: std::arch::aarch64::uint32x4_t,
    b: std::arch::aarch64::uint32x4_t,
) -> (std::arch::aarch64::uint32x4_t, std::arch::aarch64::uint32x4_t) {
    unsafe {
        let sa = sort4_u32_desc(a);
        let sb = sort4_u32_desc(b);
        bitonic_merge8_u32_desc(sa, rev4_u32(sb))
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn sort16_u32_desc(
    mut v0: std::arch::aarch64::uint32x4_t,
    mut v1: std::arch::aarch64::uint32x4_t,
    mut v2: std::arch::aarch64::uint32x4_t,
    mut v3: std::arch::aarch64::uint32x4_t,
    top8_only: bool,
) -> (
    std::arch::aarch64::uint32x4_t,
    std::arch::aarch64::uint32x4_t,
    std::arch::aarch64::uint32x4_t,
    std::arch::aarch64::uint32x4_t,
) {
    use std::arch::aarch64::*;
    unsafe {
        let (a, b) = (vmaxq_u32(v0, v1), vminq_u32(v0, v1));
        v0 = a;
        v1 = b;
        let (a, b) = (vmaxq_u32(v2, v3), vminq_u32(v2, v3));
        v2 = a;
        v3 = b;
        let (a, b) = (vmaxq_u32(v0, v2), vminq_u32(v0, v2));
        v0 = a;
        v2 = b;
        let (a, b) = (vmaxq_u32(v1, v3), vminq_u32(v1, v3));
        v1 = a;
        v3 = b;
        let (a, b) = (vmaxq_u32(v1, v2), vminq_u32(v1, v2));
        v1 = a;
        v2 = b;

        let t0 = vreinterpretq_u64_u32(vtrn1q_u32(v0, v1));
        let t1 = vreinterpretq_u64_u32(vtrn2q_u32(v0, v1));
        let t2 = vreinterpretq_u64_u32(vtrn1q_u32(v2, v3));
        let t3 = vreinterpretq_u64_u32(vtrn2q_u32(v2, v3));
        let a0 = vreinterpretq_u32_u64(vtrn1q_u64(t0, t2));
        let a1 = vreinterpretq_u32_u64(vtrn1q_u64(t1, t3));
        let a2 = vreinterpretq_u32_u64(vtrn2q_u64(t0, t2));
        let a3 = vreinterpretq_u32_u64(vtrn2q_u64(t1, t3));

        let (b0, b1) = bitonic_merge8_u32_desc(a0, rev4_u32(a1));
        let (b2, b3) = bitonic_merge8_u32_desc(a2, rev4_u32(a3));

        let rb0 = rev4_u32(b3);
        let rb1 = rev4_u32(b2);
        let h0 = vmaxq_u32(b0, rb0);
        let h1 = vmaxq_u32(b1, rb1);
        let (r0, r1) = bitonic_merge8_u32_desc(h0, h1);
        if top8_only {
            let z = vdupq_n_u32(0);
            (r0, r1, z, z)
        } else {
            let l0 = vminq_u32(b0, rb0);
            let l1 = vminq_u32(b1, rb1);
            let (r2, r3) = bitonic_merge8_u32_desc(l0, l1);
            (r0, r1, r2, r3)
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn top16_of_32_u32_desc(
    cand_ptr: *const u32,
    top8_only: bool,
) -> (
    std::arch::aarch64::uint32x4_t,
    std::arch::aarch64::uint32x4_t,
    std::arch::aarch64::uint32x4_t,
    std::arch::aarch64::uint32x4_t,
) {
    use std::arch::aarch64::*;
    unsafe {
        let (a0, a1, a2, a3) = sort16_u32_desc(
            vld1q_u32(cand_ptr),
            vld1q_u32(cand_ptr.add(4)),
            vld1q_u32(cand_ptr.add(8)),
            vld1q_u32(cand_ptr.add(12)),
            false,
        );
        let (b0, b1, b2, b3) = sort16_u32_desc(
            vld1q_u32(cand_ptr.add(16)),
            vld1q_u32(cand_ptr.add(20)),
            vld1q_u32(cand_ptr.add(24)),
            vld1q_u32(cand_ptr.add(28)),
            false,
        );
        let m0 = vmaxq_u32(a0, rev4_u32(b3));
        let m1 = vmaxq_u32(a1, rev4_u32(b2));
        let m2 = vmaxq_u32(a2, rev4_u32(b1));
        let m3 = vmaxq_u32(a3, rev4_u32(b0));
        let h0 = vmaxq_u32(m0, m2);
        let h1 = vmaxq_u32(m1, m3);
        let (r0, r1) = bitonic_merge8_u32_desc(h0, h1);
        if top8_only {
            let z = vdupq_n_u32(0);
            (r0, r1, z, z)
        } else {
            let l0 = vminq_u32(m0, m2);
            let l1 = vminq_u32(m1, m3);
            let (r2, r3) = bitonic_merge8_u32_desc(l0, l1);
            (r0, r1, r2, r3)
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn probe_ge_bmax_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    blk_max: &[u16; 48],
    t_val: u16,
) -> (usize, u64, u16, u16, u64) {
    use std::arch::aarch64::*;
    debug_assert!(t_val >= 1);
    unsafe {
        let n_blks = active_blks.len();
        let (hit_blks, sk_max) = blk_hit_mask_and_skipped_max_neon(blk_max.as_ptr(), n_blks, t_val);
        if hit_blks == 0 {
            return (0, 0, u16::MAX, sk_max, 0);
        }
        let vt = vdupq_n_u16(t_val);
        let mut cnt = vdupq_n_u16(0);
        let mut sum = vdupq_n_u32(0);
        let mut min_ge = vdupq_n_u16(u16::MAX);
        let mut max_lt = vdupq_n_u16(sk_max);
        let g_ptr = gains_u16.as_ptr();
        let mut hb = hit_blks;
        while (hb & hb.wrapping_sub(1)) != 0 {
            let bi0 = hb.trailing_zeros() as usize;
            hb &= hb - 1;
            let bi1 = hb.trailing_zeros() as usize;
            hb &= hb - 1;
            let base0 = (*active_blks.get_unchecked(bi0) as usize) << 4;
            let base1 = (*active_blks.get_unchecked(bi1) as usize) << 4;
            let g00 = vld1q_u16(g_ptr.add(base0));
            let g01 = vld1q_u16(g_ptr.add(base0 + 8));
            let g10 = vld1q_u16(g_ptr.add(base1));
            let g11 = vld1q_u16(g_ptr.add(base1 + 8));
            let m00 = vcgeq_u16(g00, vt);
            let m01 = vcgeq_u16(g01, vt);
            let m10 = vcgeq_u16(g10, vt);
            let m11 = vcgeq_u16(g11, vt);
            cnt = vsubq_u16(vsubq_u16(cnt, m00), m01);
            cnt = vsubq_u16(vsubq_u16(cnt, m10), m11);
            sum = vpadalq_u16(vpadalq_u16(sum, vandq_u16(g00, m00)), vandq_u16(g01, m01));
            sum = vpadalq_u16(vpadalq_u16(sum, vandq_u16(g10, m10)), vandq_u16(g11, m11));
            let mn0 = vminq_u16(vornq_u16(g00, m00), vornq_u16(g01, m01));
            let mn1 = vminq_u16(vornq_u16(g10, m10), vornq_u16(g11, m11));
            min_ge = vminq_u16(min_ge, vminq_u16(mn0, mn1));
            let mx0 = vmaxq_u16(vbicq_u16(g00, m00), vbicq_u16(g01, m01));
            let mx1 = vmaxq_u16(vbicq_u16(g10, m10), vbicq_u16(g11, m11));
            max_lt = vmaxq_u16(max_lt, vmaxq_u16(mx0, mx1));
        }
        if hb != 0 {
            let bi = hb.trailing_zeros() as usize;
            let base = (*active_blks.get_unchecked(bi) as usize) << 4;
            let g0 = vld1q_u16(g_ptr.add(base));
            let g1 = vld1q_u16(g_ptr.add(base + 8));
            let m0 = vcgeq_u16(g0, vt);
            let m1 = vcgeq_u16(g1, vt);
            cnt = vsubq_u16(vsubq_u16(cnt, m0), m1);
            sum = vpadalq_u16(vpadalq_u16(sum, vandq_u16(g0, m0)), vandq_u16(g1, m1));
            min_ge = vminq_u16(min_ge, vminq_u16(vornq_u16(g0, m0), vornq_u16(g1, m1)));
            max_lt = vmaxq_u16(max_lt, vmaxq_u16(vbicq_u16(g0, m0), vbicq_u16(g1, m1)));
        }
        (
            vaddvq_u16(cnt) as usize,
            vaddvq_u32(sum) as u64,
            vminvq_u16(min_ge),
            vmaxvq_u16(max_lt),
            hit_blks,
        )
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn collect_ge_bmax_indices_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    mut hit_blks: u64,
    t_val: u16,
    top_v: &mut [u16; MAX_N],
    limit: usize,
) -> usize {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let vt = vdupq_n_u16(t_val);
        let p_lo = vld1q_u16(POW_LO.as_ptr());
        let p_hi = vld1q_u16(POW_HI.as_ptr());
        let g_ptr = gains_u16.as_ptr();
        let mut written = 0usize;
        while hit_blks != 0 {
            let bi = hit_blks.trailing_zeros() as usize;
            hit_blks &= hit_blks - 1;
            let base = (*active_blks.get_unchecked(bi) as usize) << 4;
            let g0 = vld1q_u16(g_ptr.add(base));
            let g1 = vld1q_u16(g_ptr.add(base + 8));
            let m0 = vcgeq_u16(g0, vt);
            let m1 = vcgeq_u16(g1, vt);
            let mut m16 = vaddvq_u16(vorrq_u16(vandq_u16(m0, p_lo), vandq_u16(m1, p_hi)));
            while m16 != 0 {
                let lane = m16.trailing_zeros() as usize;
                m16 &= m16 - 1;
                *top_v.get_unchecked_mut(written) = (base + lane) as u16;
                written += 1;
                if written == limit {
                    return written;
                }
            }
        }
        written
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn collect_eq_bmax_indices_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    mut hit_blks: u64,
    eq_val: u16,
    top_v: &mut [u16; MAX_N],
    start: usize,
    end: usize,
) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    if start >= end {
        return;
    }
    unsafe {
        let ve = vdupq_n_u16(eq_val);
        let p_lo = vld1q_u16(POW_LO.as_ptr());
        let p_hi = vld1q_u16(POW_HI.as_ptr());
        let g_ptr = gains_u16.as_ptr();
        let mut written = start;
        while hit_blks != 0 {
            let bi = hit_blks.trailing_zeros() as usize;
            hit_blks &= hit_blks - 1;
            let base = (*active_blks.get_unchecked(bi) as usize) << 4;
            let g0 = vld1q_u16(g_ptr.add(base));
            let g1 = vld1q_u16(g_ptr.add(base + 8));
            let m0 = vceqq_u16(g0, ve);
            let m1 = vceqq_u16(g1, ve);
            let mut m16 = vaddvq_u16(vorrq_u16(vandq_u16(m0, p_lo), vandq_u16(m1, p_hi)));
            while m16 != 0 {
                let lane = m16.trailing_zeros() as usize;
                m16 &= m16 - 1;
                *top_v.get_unchecked_mut(written) = (base + lane) as u16;
                written += 1;
                if written == end {
                    return;
                }
            }
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
unsafe fn collect_and_finish_top_bmax_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    mut hit_blks: u64,
    t_val: u16,
    rem: usize,
    prune_sum_w: u64,
    max_all: u16,
    need_top_v: bool,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16, u16) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let vt = vdupq_n_u16(t_val);
        let p_lo = vld1q_u16(POW_LO.as_ptr());
        let p_hi = vld1q_u16(POW_HI.as_ptr());
        let g_ptr = gains_u16.as_ptr();
        if rem <= 15 {
            const LANE_LO: [u16; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
            const LANE_HI: [u16; 8] = [8, 9, 10, 11, 12, 13, 14, 15];
            let lane_lo = vld1q_u16(LANE_LO.as_ptr());
            let lane_hi = vld1q_u16(LANE_HI.as_ptr());
            let mut cand = [0u32; 48];
            let cand_ptr = cand.as_mut_ptr();
            let mut n = 0usize;
            while hit_blks != 0 {
                let bi = hit_blks.trailing_zeros() as usize;
                hit_blks &= hit_blks - 1;
                let base = (*active_blks.get_unchecked(bi) as usize) << 4;
                let g0 = vld1q_u16(g_ptr.add(base));
                let g1 = vld1q_u16(g_ptr.add(base + 8));
                let m0 = vcgeq_u16(g0, vt);
                let m1 = vcgeq_u16(g1, vt);
                let m16 = vaddvq_u16(vorrq_u16(vandq_u16(m0, p_lo), vandq_u16(m1, p_hi)));
                let lo8 = (m16 & 0xFF) as usize;
                let hi8 = (m16 >> 8) as usize;
                let v_base = vdupq_n_u16(base as u16);
                let tbl0 = vld1q_u8(COMPRESS_U16X8_TBL.0.get_unchecked(lo8).as_ptr());
                let cg0 = vreinterpretq_u16_u8(vqtbl1q_u8(vreinterpretq_u8_u16(g0), tbl0));
                let cv0 = vreinterpretq_u16_u8(vqtbl1q_u8(vreinterpretq_u8_u16(vaddq_u16(v_base, lane_lo)), tbl0));
                vst1q_u32(cand_ptr.add(n), vreinterpretq_u32_u16(vzip1q_u16(cv0, cg0)));
                vst1q_u32(cand_ptr.add(n + 4), vreinterpretq_u32_u16(vzip2q_u16(cv0, cg0)));
                n += *POPCNT8.get_unchecked(lo8) as usize;
                let tbl1 = vld1q_u8(COMPRESS_U16X8_TBL.0.get_unchecked(hi8).as_ptr());
                let cg1 = vreinterpretq_u16_u8(vqtbl1q_u8(vreinterpretq_u8_u16(g1), tbl1));
                let cv1 = vreinterpretq_u16_u8(vqtbl1q_u8(vreinterpretq_u8_u16(vaddq_u16(v_base, lane_hi)), tbl1));
                vst1q_u32(cand_ptr.add(n), vreinterpretq_u32_u16(vzip1q_u16(cv1, cg1)));
                vst1q_u32(cand_ptr.add(n + 4), vreinterpretq_u32_u16(vzip2q_u16(cv1, cg1)));
                n += *POPCNT8.get_unchecked(hi8) as usize;
            }
            let top8_only = rem <= 7;
            let mut out = [0u32; 16];
            let out_ptr = out.as_mut_ptr();
            if top8_only && n <= 8 {
                let (r0, r1) = sort8_u32_desc(vld1q_u32(cand_ptr), vld1q_u32(cand_ptr.add(4)));
                vst1q_u32(out_ptr, r0);
                vst1q_u32(out_ptr.add(4), r1);
            } else if n <= 16 {
                let (r0, r1, r2, r3) = sort16_u32_desc(
                    vld1q_u32(cand_ptr),
                    vld1q_u32(cand_ptr.add(4)),
                    vld1q_u32(cand_ptr.add(8)),
                    vld1q_u32(cand_ptr.add(12)),
                    top8_only,
                );
                vst1q_u32(out_ptr, r0);
                vst1q_u32(out_ptr.add(4), r1);
                if !top8_only {
                    vst1q_u32(out_ptr.add(8), r2);
                    vst1q_u32(out_ptr.add(12), r3);
                }
            } else {
                let (r0, r1, r2, r3) = top16_of_32_u32_desc(cand_ptr, top8_only);
                vst1q_u32(out_ptr, r0);
                vst1q_u32(out_ptr.add(4), r1);
                if !top8_only {
                    vst1q_u32(out_ptr.add(8), r2);
                    vst1q_u32(out_ptr.add(12), r3);
                }
            }
            let mut top_sum = 0u64;
            for r in 0..rem {
                top_sum += (*out_ptr.add(r) >> 16) as u64;
            }
            let kth = (*out_ptr.add(rem - 1) >> 16) as u16;
            let g_next = (*out_ptr.add(rem) >> 16) as u16;
            if need_top_v && top_sum >= prune_sum_w {
                for r in 0..rem {
                    *top_v.get_unchecked_mut(r) = (*out_ptr.add(r) & 0xFFFF) as u16;
                }
            }
            return (top_sum, kth, max_all, g_next);
        }

        let mut top_pk = [0u32; MAX_N + 1];
        let need_k = rem + 1;
        let mut k_lim = 0u32;
        while hit_blks != 0 {
            let bi = hit_blks.trailing_zeros() as usize;
            hit_blks &= hit_blks - 1;
            let base = (*active_blks.get_unchecked(bi) as usize) << 4;
            let g0 = vld1q_u16(g_ptr.add(base));
            let g1 = vld1q_u16(g_ptr.add(base + 8));
            let m0 = vcgeq_u16(g0, vt);
            let m1 = vcgeq_u16(g1, vt);
            let mut m16 = vaddvq_u16(vorrq_u16(vandq_u16(m0, p_lo), vandq_u16(m1, p_hi)));
            while m16 != 0 {
                let lane = m16.trailing_zeros() as usize;
                m16 &= m16 - 1;
                let v = base + lane;
                let pk = ((*g_ptr.add(v) as u32) << 10) | (v as u32);
                if pk > k_lim {
                    let mut j = need_k - 1;
                    while j > 0 && *top_pk.get_unchecked(j - 1) < pk {
                        *top_pk.get_unchecked_mut(j) = *top_pk.get_unchecked(j - 1);
                        j -= 1;
                    }
                    *top_pk.get_unchecked_mut(j) = pk;
                    k_lim = if j == need_k - 1 { pk } else { *top_pk.get_unchecked(need_k - 1) };
                }
            }
        }
        let mut top_sum = 0u64;
        for r in 0..rem {
            top_sum += (*top_pk.get_unchecked(r) >> 10) as u64;
        }
        let kth = (*top_pk.get_unchecked(rem - 1) >> 10) as u16;
        let g_next = (*top_pk.get_unchecked(rem) >> 10) as u16;
        if need_top_v && top_sum >= prune_sum_w {
            for r in 0..rem {
                *top_v.get_unchecked_mut(r) = (*top_pk.get_unchecked(r) & 0x3FF) as u16;
            }
        }
        (top_sum, kth, max_all, g_next)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn rev8_u16(v: std::arch::aarch64::uint16x8_t) -> std::arch::aarch64::uint16x8_t {
    use std::arch::aarch64::*;
    unsafe {
        let r = vrev64q_u16(v);
        vextq_u16::<4>(r, r)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn bitonic_merge8_u16_desc(v: std::arch::aarch64::uint16x8_t) -> std::arch::aarch64::uint16x8_t {
    use std::arch::aarch64::*;
    const M4: [u16; 8] = [0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF, 0, 0, 0, 0];
    const M2: [u16; 8] = [0xFFFF, 0xFFFF, 0, 0, 0xFFFF, 0xFFFF, 0, 0];
    const M1: [u16; 8] = [0xFFFF, 0, 0xFFFF, 0, 0xFFFF, 0, 0xFFFF, 0];
    unsafe {
        let p4 = vextq_u16::<4>(v, v);
        let v = vbslq_u16(vld1q_u16(M4.as_ptr()), vmaxq_u16(v, p4), vminq_u16(v, p4));
        let p2 = vrev32q_u16(vrev64q_u16(v));
        let v = vbslq_u16(vld1q_u16(M2.as_ptr()), vmaxq_u16(v, p2), vminq_u16(v, p2));
        let p1 = vrev32q_u16(v);
        vbslq_u16(vld1q_u16(M1.as_ptr()), vmaxq_u16(v, p1), vminq_u16(v, p1))
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn sort8_u16_desc(v: std::arch::aarch64::uint16x8_t) -> std::arch::aarch64::uint16x8_t {
    use std::arch::aarch64::*;
    const M_S1: [u16; 8] = [0xFFFF, 0, 0, 0xFFFF, 0xFFFF, 0, 0, 0xFFFF];
    const M_S2A: [u16; 8] = [0xFFFF, 0xFFFF, 0, 0, 0, 0, 0xFFFF, 0xFFFF];
    const M_S2B: [u16; 8] = [0xFFFF, 0, 0xFFFF, 0, 0, 0xFFFF, 0, 0xFFFF];
    unsafe {
        let p1 = vrev32q_u16(v);
        let v = vbslq_u16(vld1q_u16(M_S1.as_ptr()), vmaxq_u16(v, p1), vminq_u16(v, p1));
        let p2 = vrev32q_u16(vrev64q_u16(v));
        let v = vbslq_u16(vld1q_u16(M_S2A.as_ptr()), vmaxq_u16(v, p2), vminq_u16(v, p2));
        let p3 = vrev32q_u16(v);
        let v = vbslq_u16(vld1q_u16(M_S2B.as_ptr()), vmaxq_u16(v, p3), vminq_u16(v, p3));
        bitonic_merge8_u16_desc(v)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn merge16_with_8_u16_desc(
    a0: std::arch::aarch64::uint16x8_t,
    a1: std::arch::aarch64::uint16x8_t,
    c_sorted: std::arch::aarch64::uint16x8_t,
) -> (std::arch::aarch64::uint16x8_t, std::arch::aarch64::uint16x8_t) {
    use std::arch::aarch64::*;
    unsafe {
        let m1 = bitonic_merge8_u16_desc(vmaxq_u16(a1, rev8_u16(c_sorted)));
        let rm1 = rev8_u16(m1);
        (
            bitonic_merge8_u16_desc(vmaxq_u16(a0, rm1)),
            bitonic_merge8_u16_desc(vminq_u16(a0, rm1)),
        )
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn top16_bmax_neon(
    bmax_ptr: *const u16,
    n_blks: usize,
) -> (std::arch::aarch64::uint16x8_t, std::arch::aarch64::uint16x8_t) {
    use std::arch::aarch64::*;
    unsafe {
        let z = vdupq_n_u16(0);
        if n_blks == 0 {
            return (z, z);
        }
        let s0 = sort8_u16_desc(vld1q_u16(bmax_ptr));
        if n_blks <= 8 {
            return (s0, z);
        }
        let s1 = sort8_u16_desc(vld1q_u16(bmax_ptr.add(8)));
        let rs1 = rev8_u16(s1);
        let mut a0 = bitonic_merge8_u16_desc(vmaxq_u16(s0, rs1));
        let mut a1 = bitonic_merge8_u16_desc(vminq_u16(s0, rs1));
        if n_blks <= 16 {
            return (a0, a1);
        }
        let s2 = sort8_u16_desc(vld1q_u16(bmax_ptr.add(16)));
        (a0, a1) = merge16_with_8_u16_desc(a0, a1, s2);
        if n_blks <= 24 {
            return (a0, a1);
        }
        let mut c = 24usize;
        while c < n_blks {
            let sc = sort8_u16_desc(vld1q_u16(bmax_ptr.add(c)));
            (a0, a1) = merge16_with_8_u16_desc(a0, a1, sc);
            c += 8;
        }
        (a0, a1)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
unsafe fn blk_hit_mask_only_neon(
    bmax_ptr: *const u16,
    n_blks: usize,
    t_val: u16,
) -> u64 {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let vt = vdupq_n_u16(t_val);
        let p_lo = vld1q_u16(POW_LO.as_ptr());
        if n_blks <= 8 {
            return vaddvq_u16(vandq_u16(vcgeq_u16(vld1q_u16(bmax_ptr), vt), p_lo)) as u64;
        }
        let p_hi = vld1q_u16(POW_HI.as_ptr());
        if n_blks <= 16 {
            let m0 = vcgeq_u16(vld1q_u16(bmax_ptr), vt);
            let m1 = vcgeq_u16(vld1q_u16(bmax_ptr.add(8)), vt);
            return vaddvq_u16(vorrq_u16(vandq_u16(m0, p_lo), vandq_u16(m1, p_hi))) as u64;
        }
        if n_blks <= 24 {
            let m0 = vcgeq_u16(vld1q_u16(bmax_ptr), vt);
            let m1 = vcgeq_u16(vld1q_u16(bmax_ptr.add(8)), vt);
            let m2 = vcgeq_u16(vld1q_u16(bmax_ptr.add(16)), vt);
            let hb01 = vaddvq_u16(vorrq_u16(vandq_u16(m0, p_lo), vandq_u16(m1, p_hi))) as u64;
            let hb2 = vaddvq_u16(vandq_u16(m2, p_lo)) as u64;
            return hb01 | (hb2 << 16);
        }
        let mut hb = 0u64;
        let mut c = 0usize;
        while c < n_blks {
            let m = vcgeq_u16(vld1q_u16(bmax_ptr.add(c)), vt);
            let bits = vaddvq_u16(vandq_u16(m, p_lo)) as u64;
            hb |= bits << c;
            c += 8;
        }
        hb
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
unsafe fn extract_top_rem_bmax_fallback_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    blk_max: &[u16; 48],
    rem: usize,
    prune_sum_w: u64,
    hint_kth: u16,
    max_all: u16,
    need_top_v: bool,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16, u16) {
    unsafe {
        let n_blks = active_blks.len();
        let bmax_ptr = blk_max.as_ptr();
        let cand_cap = if rem <= 15 { 32 } else { (rem + 12).min(28) };
        let t0 = compute_probe0_t0(rem, prune_sum_w, hint_kth).min(max_all).max(1);
        let (cnt_ge, sum_ge, min_ge, max_lt, hb0) = probe_ge_bmax_neon(gains_u16, active_blks, blk_max, t0);

        let mut lo: u16;
        let mut hi: u16;
        let mut from_below = false;
        let mut jump_hint = 0u16;
        if cnt_ge == rem {
            if sum_ge < prune_sum_w || !need_top_v {
                return (sum_ge, min_ge, max_all, max_lt);
            }
            let written = collect_ge_bmax_indices_neon(gains_u16, active_blks, hb0, t0, top_v, rem);
            debug_assert_eq!(written, rem);
            return (sum_ge, min_ge, max_all, max_lt);
        } else if cnt_ge > rem {
            let ub_hi = sum_ge.saturating_sub(((cnt_ge - rem) as u64) * (min_ge as u64));
            if ub_hi < prune_sum_w {
                return (ub_hi, min_ge, max_all, min_ge);
            }
            if cnt_ge <= cand_cap {
                return collect_and_finish_top_bmax_neon(
                    gains_u16, active_blks, hb0, t0, rem, prune_sum_w, max_all, need_top_v, top_v,
                );
            }
            lo = min_ge.max(t0);
            hi = max_all;
            let mean = (sum_ge / (cnt_ge as u64)) as u16;
            if cnt_ge > (rem << 1) && max_all > mean {
                let span = (max_all - mean) as u64;
                jump_hint = max_all.saturating_sub(((span * (rem as u64)) / ((cnt_ge >> 1) as u64)) as u16);
            } else {
                jump_hint = mean;
            }
        } else {
            let ub = sum_ge + ((rem - cnt_ge) as u64) * (max_lt as u64);
            if ub < prune_sum_w {
                return (ub, max_lt, max_all, max_lt);
            }
            if max_lt == 0 {
                if need_top_v {
                    let written = if cnt_ge > 0 {
                        collect_ge_bmax_indices_neon(gains_u16, active_blks, hb0, t0, top_v, cnt_ge)
                    } else {
                        0
                    };
                    top_v.get_unchecked_mut(written..rem).fill(0);
                }
                return (sum_ge, 0, max_all, 0);
            }
            lo = 1;
            hi = max_lt.min(t0.saturating_sub(1));
            from_below = true;
        }

        let mut iter = 0u32;
        while lo < hi {
            let mid = if iter == 0 {
                if jump_hint > lo && jump_hint <= hi {
                    jump_hint
                } else if from_below && hi - lo >= 2 {
                    hi.saturating_sub(((hi - lo) >> 4).max(1)).max(lo + 1)
                } else {
                    lo + ((hi - lo + 1) >> 1)
                }
            } else {
                lo + ((hi - lo + 1) >> 1)
            };
            iter += 1;
            let (c, s, mge, mlt, hb) = probe_ge_bmax_neon(gains_u16, active_blks, blk_max, mid);
            if c == rem {
                if s < prune_sum_w || !need_top_v {
                    return (s, mge, max_all, mlt);
                }
                let written = collect_ge_bmax_indices_neon(gains_u16, active_blks, hb, mid, top_v, rem);
                debug_assert_eq!(written, rem);
                return (s, mge, max_all, mlt);
            } else if c > rem {
                let ub_hi = s.saturating_sub(((c - rem) as u64) * (mge as u64));
                if ub_hi < prune_sum_w {
                    return (ub_hi, mge, max_all, mge);
                }
                if c <= cand_cap {
                    return collect_and_finish_top_bmax_neon(
                        gains_u16, active_blks, hb, mid, rem, prune_sum_w, max_all, need_top_v, top_v,
                    );
                }
                lo = mge.max(mid);
            } else {
                let ub = s + ((rem - c) as u64) * (mlt as u64);
                if ub < prune_sum_w {
                    return (ub, mlt, max_all, mlt);
                }
                if mlt == 0 {
                    if need_top_v {
                        let written = if c > 0 {
                            collect_ge_bmax_indices_neon(gains_u16, active_blks, hb, mid, top_v, c)
                        } else {
                            0
                        };
                        top_v.get_unchecked_mut(written..rem).fill(0);
                    }
                    return (s, 0, max_all, 0);
                }
                hi = mlt.min(mid.saturating_sub(1));
            }
        }

        if lo == 1 {
            let (c1, s1, _, _, hb1) = probe_ge_bmax_neon(gains_u16, active_blks, blk_max, 1);
            if c1 < rem {
                if need_top_v {
                    let written = if c1 > 0 {
                        collect_ge_bmax_indices_neon(gains_u16, active_blks, hb1, 1, top_v, c1)
                    } else {
                        0
                    };
                    top_v.get_unchecked_mut(written..rem).fill(0);
                }
                return (s1, 0, max_all, 0);
            }
        }

        let kth = lo;
        let (cnt_gt, sum_gt, hb_gt) = if kth == u16::MAX {
            (0usize, 0u64, 0u64)
        } else {
            let (cg, sg, _, _, hb) = probe_ge_bmax_neon(gains_u16, active_blks, blk_max, kth + 1);
            (cg, sg, hb)
        };
        debug_assert!(cnt_gt < rem);
        let top_sum = sum_gt + ((rem - cnt_gt) as u64) * (kth as u64);
        if top_sum < prune_sum_w || !need_top_v {
            return (top_sum, kth, max_all, kth);
        }
        let written = if cnt_gt > 0 {
            collect_ge_bmax_indices_neon(gains_u16, active_blks, hb_gt, kth + 1, top_v, cnt_gt)
        } else {
            0
        };
        let (hb_eq, _) = blk_hit_mask_and_skipped_max_neon(bmax_ptr, n_blks, kth);
        collect_eq_bmax_indices_neon(gains_u16, active_blks, hb_eq, kth, top_v, written, rem);
        (top_sum, kth, max_all, kth)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
unsafe fn extract_top_rem_bmax_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    blk_max: &[u16; 48],
    rem: usize,
    prune_sum_w: u64,
    hint_kth: u16,
    need_top_v: bool,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16, u16) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    const LANE_LO: [u16; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
    const LANE_HI: [u16; 8] = [8, 9, 10, 11, 12, 13, 14, 15];
    debug_assert!((1..=MAX_N).contains(&rem));
    unsafe {
        let n_blks = active_blks.len();
        let bmax_ptr = blk_max.as_ptr();
        let (bm0, bm1) = top16_bmax_neon(bmax_ptr, n_blks);
        let mut top_bm = [0u16; 16];
        vst1q_u16(top_bm.as_mut_ptr(), bm0);
        vst1q_u16(top_bm.as_mut_ptr().add(8), bm1);
        let max_all = *top_bm.get_unchecked(0);
        if max_all == 0 {
            if need_top_v {
                top_v.get_unchecked_mut(..rem).fill(0);
            }
            return (0, 0, 0, 0);
        }
        let max_ub = (max_all as u64) * (rem as u64);
        if max_ub < prune_sum_w {
            return (max_ub, max_all, max_all, max_all);
        }
        if rem == 1 {
            let (c_max, _, _, mlt_max, hb_max) = probe_ge_bmax_neon(gains_u16, active_blks, blk_max, max_all);
            let gn = if c_max == 1 { mlt_max } else { max_all };
            if need_top_v {
                collect_eq_bmax_indices_neon(gains_u16, active_blks, hb_max, max_all, top_v, 0, 1);
            }
            return (max_all as u64, max_all, max_all, gn);
        }

        if rem <= 15 && n_blks > rem {
            let b_rem = *top_bm.get_unchecked(rem);
            if b_rem >= 1 {
                let mut hb = blk_hit_mask_only_neon(bmax_ptr, n_blks, b_rem);
                let vt = vdupq_n_u16(b_rem);
                let p_lo = vld1q_u16(POW_LO.as_ptr());
                let p_hi = vld1q_u16(POW_HI.as_ptr());
                let lane_lo = vld1q_u16(LANE_LO.as_ptr());
                let lane_hi = vld1q_u16(LANE_HI.as_ptr());
                let g_ptr = gains_u16.as_ptr();
                let mut cand = [0u32; 56];
                let cand_ptr = cand.as_mut_ptr();
                let mut n = 0usize;
                let mut overflow = false;
                while hb != 0 {
                    let bi = hb.trailing_zeros() as usize;
                    hb &= hb - 1;
                    let base = (*active_blks.get_unchecked(bi) as usize) << 4;
                    let g0 = vld1q_u16(g_ptr.add(base));
                    let g1 = vld1q_u16(g_ptr.add(base + 8));
                    let m0 = vcgeq_u16(g0, vt);
                    let m1 = vcgeq_u16(g1, vt);
                    let m16 = vaddvq_u16(vorrq_u16(vandq_u16(m0, p_lo), vandq_u16(m1, p_hi)));
                    let lo8 = (m16 & 0xFF) as usize;
                    let hi8 = (m16 >> 8) as usize;
                    let v_base = vdupq_n_u16(base as u16);
                    let tbl0 = vld1q_u8(COMPRESS_U16X8_TBL.0.get_unchecked(lo8).as_ptr());
                    let cg0 = vreinterpretq_u16_u8(vqtbl1q_u8(vreinterpretq_u8_u16(g0), tbl0));
                    let cv0 = vreinterpretq_u16_u8(vqtbl1q_u8(vreinterpretq_u8_u16(vaddq_u16(v_base, lane_lo)), tbl0));
                    vst1q_u32(cand_ptr.add(n), vreinterpretq_u32_u16(vzip1q_u16(cv0, cg0)));
                    vst1q_u32(cand_ptr.add(n + 4), vreinterpretq_u32_u16(vzip2q_u16(cv0, cg0)));
                    n += *POPCNT8.get_unchecked(lo8) as usize;
                    let tbl1 = vld1q_u8(COMPRESS_U16X8_TBL.0.get_unchecked(hi8).as_ptr());
                    let cg1 = vreinterpretq_u16_u8(vqtbl1q_u8(vreinterpretq_u8_u16(g1), tbl1));
                    let cv1 = vreinterpretq_u16_u8(vqtbl1q_u8(vreinterpretq_u8_u16(vaddq_u16(v_base, lane_hi)), tbl1));
                    vst1q_u32(cand_ptr.add(n), vreinterpretq_u32_u16(vzip1q_u16(cv1, cg1)));
                    vst1q_u32(cand_ptr.add(n + 4), vreinterpretq_u32_u16(vzip2q_u16(cv1, cg1)));
                    n += *POPCNT8.get_unchecked(hi8) as usize;
                    if n > 32 {
                        overflow = true;
                        break;
                    }
                }
                if !overflow {
                    let top8_only = rem <= 7;
                    let mut out = [0u32; 16];
                    let out_ptr = out.as_mut_ptr();
                    if top8_only && n <= 8 {
                        let (r0, r1) = sort8_u32_desc(vld1q_u32(cand_ptr), vld1q_u32(cand_ptr.add(4)));
                        vst1q_u32(out_ptr, r0);
                        vst1q_u32(out_ptr.add(4), r1);
                    } else if n <= 16 {
                        let (r0, r1, r2, r3) = sort16_u32_desc(
                            vld1q_u32(cand_ptr),
                            vld1q_u32(cand_ptr.add(4)),
                            vld1q_u32(cand_ptr.add(8)),
                            vld1q_u32(cand_ptr.add(12)),
                            top8_only,
                        );
                        vst1q_u32(out_ptr, r0);
                        vst1q_u32(out_ptr.add(4), r1);
                        if !top8_only {
                            vst1q_u32(out_ptr.add(8), r2);
                            vst1q_u32(out_ptr.add(12), r3);
                        }
                    } else {
                        let (r0, r1, r2, r3) = top16_of_32_u32_desc(cand_ptr, top8_only);
                        vst1q_u32(out_ptr, r0);
                        vst1q_u32(out_ptr.add(4), r1);
                        if !top8_only {
                            vst1q_u32(out_ptr.add(8), r2);
                            vst1q_u32(out_ptr.add(12), r3);
                        }
                    }
                    let mut top_sum = 0u64;
                    for r in 0..rem {
                        top_sum += (*out_ptr.add(r) >> 16) as u64;
                    }
                    let kth = (*out_ptr.add(rem - 1) >> 16) as u16;
                    let g_next = (*out_ptr.add(rem) >> 16) as u16;
                    if need_top_v && top_sum >= prune_sum_w {
                        for r in 0..rem {
                            *top_v.get_unchecked_mut(r) = (*out_ptr.add(r) & 0xFFFF) as u16;
                        }
                    }
                    return (top_sum, kth, max_all, g_next);
                }
            }
        }

        extract_top_rem_bmax_fallback_neon(
            gains_u16, active_blks, blk_max, rem, prune_sum_w, hint_kth, max_all, need_top_v, top_v,
        )
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
unsafe fn extract_sib_top_bmax_neon(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    blk_max: &[u16; 48],
    k_cap: usize,
    parent_kth: u16,
    out: &mut [(u16, u16); 64],
) -> usize {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    let n_blks = active_blks.len();
    if n_blks == 0 || k_cap == 0 {
        return 0;
    }
    unsafe {
        let g_ptr = gains_u16.as_ptr();
        let p_lo = vld1q_u16(POW_LO.as_ptr());
        let p_hi = vld1q_u16(POW_HI.as_ptr());

        if parent_kth > 1 {
            const LANE_LO: [u16; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
            const LANE_HI: [u16; 8] = [8, 9, 10, 11, 12, 13, 14, 15];
            let t0 = parent_kth.saturating_sub(parent_kth >> 3).max(1);
            let (mut hb, _) = blk_hit_mask_and_skipped_max_neon(blk_max.as_ptr(), n_blks, t0);
            if hb != 0 {
                let vt = vdupq_n_u16(t0);
                let lane_lo = vld1q_u16(LANE_LO.as_ptr());
                let lane_hi = vld1q_u16(LANE_HI.as_ptr());
                let mut cand = [0u32; 80];
                let cand_ptr = cand.as_mut_ptr();
                let mut n = 0usize;
                let mut overflow = false;
                while hb != 0 {
                    let bi = hb.trailing_zeros() as usize;
                    hb &= hb - 1;
                    let base = (*active_blks.get_unchecked(bi) as usize) << 4;
                    let amask = vdupq_n_u16(*active_blk_masks.get_unchecked(bi));
                    let g0 = vandq_u16(vld1q_u16(g_ptr.add(base)), vtstq_u16(amask, p_lo));
                    let g1 = vandq_u16(vld1q_u16(g_ptr.add(base + 8)), vtstq_u16(amask, p_hi));
                    let m0 = vcgeq_u16(g0, vt);
                    let m1 = vcgeq_u16(g1, vt);
                    let m16 = vaddvq_u16(vorrq_u16(vandq_u16(m0, p_lo), vandq_u16(m1, p_hi)));
                    let lo8 = (m16 & 0xFF) as usize;
                    let hi8 = (m16 >> 8) as usize;
                    let v_base = vdupq_n_u16(base as u16);
                    let tbl0 = vld1q_u8(COMPRESS_U16X8_TBL.0.get_unchecked(lo8).as_ptr());
                    let cg0 = vreinterpretq_u16_u8(vqtbl1q_u8(vreinterpretq_u8_u16(g0), tbl0));
                    let cv0 = vreinterpretq_u16_u8(vqtbl1q_u8(vreinterpretq_u8_u16(vaddq_u16(v_base, lane_lo)), tbl0));
                    vst1q_u32(cand_ptr.add(n), vreinterpretq_u32_u16(vzip1q_u16(cv0, cg0)));
                    vst1q_u32(cand_ptr.add(n + 4), vreinterpretq_u32_u16(vzip2q_u16(cv0, cg0)));
                    n += *POPCNT8.get_unchecked(lo8) as usize;
                    let tbl1 = vld1q_u8(COMPRESS_U16X8_TBL.0.get_unchecked(hi8).as_ptr());
                    let cg1 = vreinterpretq_u16_u8(vqtbl1q_u8(vreinterpretq_u8_u16(g1), tbl1));
                    let cv1 = vreinterpretq_u16_u8(vqtbl1q_u8(vreinterpretq_u8_u16(vaddq_u16(v_base, lane_hi)), tbl1));
                    vst1q_u32(cand_ptr.add(n), vreinterpretq_u32_u16(vzip1q_u16(cv1, cg1)));
                    vst1q_u32(cand_ptr.add(n + 4), vreinterpretq_u32_u16(vzip2q_u16(cv1, cg1)));
                    n += *POPCNT8.get_unchecked(hi8) as usize;
                    if n > 64 {
                        overflow = true;
                        break;
                    }
                }
                if !overflow && n >= k_cap {
                    if n <= 16 {
                        let (r0, r1, r2, r3) = sort16_u32_desc(
                            vld1q_u32(cand_ptr),
                            vld1q_u32(cand_ptr.add(4)),
                            vld1q_u32(cand_ptr.add(8)),
                            vld1q_u32(cand_ptr.add(12)),
                            k_cap <= 8,
                        );
                        vst1q_u32(cand_ptr, r0);
                        vst1q_u32(cand_ptr.add(4), r1);
                        if k_cap > 8 {
                            vst1q_u32(cand_ptr.add(8), r2);
                            vst1q_u32(cand_ptr.add(12), r3);
                        }
                    } else if n <= 32 && k_cap <= 16 {
                        let (r0, r1, r2, r3) = top16_of_32_u32_desc(cand_ptr, k_cap <= 8);
                        vst1q_u32(cand_ptr, r0);
                        vst1q_u32(cand_ptr.add(4), r1);
                        if k_cap > 8 {
                            vst1q_u32(cand_ptr.add(8), r2);
                            vst1q_u32(cand_ptr.add(12), r3);
                        }
                    } else {
                        cand[..n].sort_unstable_by(|a, b| b.cmp(a));
                    }
                    for i in 0..k_cap {
                        let pk = *cand_ptr.add(i);
                        *out.get_unchecked_mut(i) = ((pk >> 16) as u16, (pk & 0xFFFF) as u16);
                    }
                    return k_cap;
                }
            }
        }

        let mut sib_k = 0usize;
        let mut kth_cap = 0u16;
        let mut vkth = vdupq_n_u16(0);
        for bi in 0..n_blks {
            if sib_k == k_cap && *blk_max.get_unchecked(bi) <= kth_cap {
                continue;
            }
            let base = (*active_blks.get_unchecked(bi) as usize) << 4;
            let amask_u16 = *active_blk_masks.get_unchecked(bi);
            if sib_k < k_cap {
                let mut m16 = amask_u16;
                while m16 != 0 {
                    let lane = m16.trailing_zeros() as usize;
                    m16 &= m16 - 1;
                    let v = base + lane;
                    let gv = *g_ptr.add(v);
                    if sib_k < k_cap {
                        let mut j = sib_k;
                        while j > 0 && out.get_unchecked(j - 1).0 < gv {
                            *out.get_unchecked_mut(j) = *out.get_unchecked(j - 1);
                            j -= 1;
                        }
                        *out.get_unchecked_mut(j) = (gv, v as u16);
                        sib_k += 1;
                        if sib_k == k_cap {
                            kth_cap = out.get_unchecked(k_cap - 1).0;
                            vkth = vdupq_n_u16(kth_cap);
                        }
                    } else if gv > kth_cap {
                        let mut j = k_cap - 1;
                        while j > 0 && out.get_unchecked(j - 1).0 < gv {
                            *out.get_unchecked_mut(j) = *out.get_unchecked(j - 1);
                            j -= 1;
                        }
                        *out.get_unchecked_mut(j) = (gv, v as u16);
                        kth_cap = out.get_unchecked(k_cap - 1).0;
                        vkth = vdupq_n_u16(kth_cap);
                    }
                }
            } else {
                let amask = vdupq_n_u16(amask_u16);
                let g0 = vandq_u16(vld1q_u16(g_ptr.add(base)), vtstq_u16(amask, p_lo));
                let g1 = vandq_u16(vld1q_u16(g_ptr.add(base + 8)), vtstq_u16(amask, p_hi));
                let m0 = vcgtq_u16(g0, vkth);
                let m1 = vcgtq_u16(g1, vkth);
                let mut hit = vaddvq_u16(vorrq_u16(vandq_u16(m0, p_lo), vandq_u16(m1, p_hi)));
                while hit != 0 {
                    let lane = hit.trailing_zeros() as usize;
                    hit &= hit - 1;
                    let v = base + lane;
                    let gv = *g_ptr.add(v);
                    if gv > kth_cap {
                        let mut j = k_cap - 1;
                        while j > 0 && out.get_unchecked(j - 1).0 < gv {
                            *out.get_unchecked_mut(j) = *out.get_unchecked(j - 1);
                            j -= 1;
                        }
                        *out.get_unchecked_mut(j) = (gv, v as u16);
                        kth_cap = out.get_unchecked(k_cap - 1).0;
                    }
                }
                vkth = vdupq_n_u16(kth_cap);
            }
        }
        sib_k
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn extract_top_rem_bmax(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    blk_max: &[u16; 48],
    rem: usize,
    prune_sum_w: u64,
    hint_kth: u16,
    need_top_v: bool,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16, u16) {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        let _ = active_blk_masks;
        unsafe {
            extract_top_rem_bmax_neon(gains_u16, active_blks, blk_max, rem, prune_sum_w, hint_kth, need_top_v, top_v)
        }
    }
    #[cfg(target_arch = "x86_64")]
    {
        let _ = active_blk_masks;
        #[cfg(target_feature = "avx2")]
        return unsafe {
            wgain_avx2::extract_top_rem_bmax_avx2(gains_u16, active_blks, blk_max, rem, prune_sum_w, hint_kth, need_top_v, top_v)
        };
        #[cfg(not(target_feature = "avx2"))]
        if std::arch::is_x86_feature_detected!("avx2") {
            return unsafe {
                wgain_avx2::extract_top_rem_bmax_avx2(gains_u16, active_blks, blk_max, rem, prune_sum_w, hint_kth, need_top_v, top_v)
            };
        }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "avx2")
    )))]
    {
        let _ = (blk_max, prune_sum_w, hint_kth, need_top_v);
        let (s, k, m) = extract_top_rem_scalar(gains_u16, active_blks, active_blk_masks, rem, top_v);
        (s, k, m, k)
    }
}

#[cfg(test)]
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
        let (s, k, m, _) = unsafe { extract_top_rem_fast_neon(gains_u16, active_blks, rem, prune_sum_w, hint_kth, top_v) };
        (s, k, m)
    }
    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    {
        let _ = (prune_sum_w, hint_kth);
        extract_top_rem_scalar(gains_u16, active_blks, active_blk_masks, rem, top_v)
    }
}

#[allow(dead_code)]
#[inline(always)]
fn extract_top_rem_fast_gnext(
    gains_u16: &[u16; 656],
    active_blks: &[u16],
    active_blk_masks: &[u16],
    rem: usize,
    prune_sum_w: u64,
    hint_kth: u16,
    top_v: &mut [u16; MAX_N],
) -> (u64, u16, u16, u16) {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        let _ = active_blk_masks;
        unsafe { extract_top_rem_fast_neon(gains_u16, active_blks, rem, prune_sum_w, hint_kth, top_v) }
    }
    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    {
        let _ = (prune_sum_w, hint_kth);
        let (s, k, m) = extract_top_rem_scalar(gains_u16, active_blks, active_blk_masks, rem, top_v);
        (s, k, m, k)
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
    #[cfg(target_arch = "x86_64")]
    {
        let _ = active_blk_masks;
        #[cfg(target_feature = "avx2")]
        return unsafe { wgain_avx2::extract_top_rem_avx2(gains_u16, active_blks, rem, top_v) };
        #[cfg(not(target_feature = "avx2"))]
        if std::arch::is_x86_feature_detected!("avx2") {
            return unsafe { wgain_avx2::extract_top_rem_avx2(gains_u16, active_blks, rem, top_v) };
        }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "avx2")
    )))]
    {
        extract_top_rem_scalar(gains_u16, active_blks, active_blk_masks, rem, top_v)
    }
}

#[inline(always)]
#[allow(dead_code, clippy::too_many_arguments)]
fn prune_e_blocks_scalar<const NW: usize>(
    gains_u16: &[u16; 656],
    active_blks: &mut [u16; 41],
    active_blk_masks: &mut [u16; 41],
    blk_max: &mut [u16; 48],
    n_blks: &mut usize,
    forb_w: &mut [u64; NW],
    sum_w: u64,
    top_rem_sum: u64,
    kth: u16,
) -> u32 {
    let ub_rem_m1 = top_rem_sum - (kth as u64);
    if sum_w <= ub_rem_m1 {
        return 0;
    }
    let del_thresh = (sum_w - ub_rem_m1) as u16;
    let mut del_w = [0u64; NW];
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
        let wi = (blk as usize) >> 2;
        let s = (blk as usize) & 3;
        del_w[wi] |= (del16 as u64) << (s << 4);
        let rem16 = avail16 & !del16;
        active_blks[write_bi] = blk;
        active_blk_masks[write_bi] = rem16;
        blk_max[write_bi] = blk_max[bi];
        write_bi += (rem16 != 0) as usize;
    }
    let mut round_del = 0u32;
    for wi in 0..NW {
        let dw = del_w[wi];
        if dw != 0 {
            forb_w[wi] |= dw;
            round_del += dw.count_ones();
        }
    }
    let pad_end = (write_bi + 7) & !7;
    for pj in write_bi..pad_end {
        blk_max[pj] = 0;
    }
    *n_blks = write_bi;
    round_del
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
unsafe fn prune_e_blocks_neon<const NW: usize>(
    gains_u16: &[u16; 656],
    active_blks: &mut [u16; 41],
    active_blk_masks: &mut [u16; 41],
    blk_max: &mut [u16; 48],
    n_blks: &mut usize,
    forb_w: &mut [u64; NW],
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
        let mut del_w = [0u64; NW];
        let mut write_bi = 0usize;
        let nb = *n_blks;
        let mut bi = 0usize;
        while bi + 1 < nb {
            let blk0 = *active_blks.get_unchecked(bi);
            let blk1 = *active_blks.get_unchecked(bi + 1);
            let avail0 = *active_blk_masks.get_unchecked(bi);
            let avail1 = *active_blk_masks.get_unchecked(bi + 1);
            let bm0 = *blk_max.get_unchecked(bi);
            let bm1 = *blk_max.get_unchecked(bi + 1);
            let base0 = (blk0 as usize) << 4;
            let base1 = (blk1 as usize) << 4;
            let d0_lo = vcltq_u16(vld1q_u16(g_ptr.add(base0)), vthresh);
            let d0_hi = vcltq_u16(vld1q_u16(g_ptr.add(base0 + 8)), vthresh);
            let d1_lo = vcltq_u16(vld1q_u16(g_ptr.add(base1)), vthresh);
            let d1_hi = vcltq_u16(vld1q_u16(g_ptr.add(base1 + 8)), vthresh);
            let del0 = vaddvq_u16(vorrq_u16(vandq_u16(d0_lo, v_pow_lo), vandq_u16(d0_hi, v_pow_hi))) & avail0;
            let del1 = vaddvq_u16(vorrq_u16(vandq_u16(d1_lo, v_pow_lo), vandq_u16(d1_hi, v_pow_hi))) & avail1;
            let wi0 = (blk0 as usize) >> 2;
            let s0 = (blk0 as usize) & 3;
            *del_w.get_unchecked_mut(wi0) |= (del0 as u64) << (s0 << 4);
            let wi1 = (blk1 as usize) >> 2;
            let s1 = (blk1 as usize) & 3;
            *del_w.get_unchecked_mut(wi1) |= (del1 as u64) << (s1 << 4);
            let rem0 = avail0 & !del0;
            *active_blks.get_unchecked_mut(write_bi) = blk0;
            *active_blk_masks.get_unchecked_mut(write_bi) = rem0;
            *blk_max.get_unchecked_mut(write_bi) = bm0;
            write_bi += (rem0 != 0) as usize;
            let rem1 = avail1 & !del1;
            *active_blks.get_unchecked_mut(write_bi) = blk1;
            *active_blk_masks.get_unchecked_mut(write_bi) = rem1;
            *blk_max.get_unchecked_mut(write_bi) = bm1;
            write_bi += (rem1 != 0) as usize;
            bi += 2;
        }
        if bi < nb {
            let blk = *active_blks.get_unchecked(bi);
            let avail16 = *active_blk_masks.get_unchecked(bi);
            let base = (blk as usize) << 4;
            let g_lo = vld1q_u16(g_ptr.add(base));
            let g_hi = vld1q_u16(g_ptr.add(base + 8));
            let d_lo = vcltq_u16(g_lo, vthresh);
            let d_hi = vcltq_u16(g_hi, vthresh);
            let del16 = vaddvq_u16(vorrq_u16(
                vandq_u16(d_lo, v_pow_lo),
                vandq_u16(d_hi, v_pow_hi),
            )) & avail16;
            let wi = (blk as usize) >> 2;
            let s = (blk as usize) & 3;
            *del_w.get_unchecked_mut(wi) |= (del16 as u64) << (s << 4);
            let rem16 = avail16 & !del16;
            *active_blks.get_unchecked_mut(write_bi) = blk;
            *active_blk_masks.get_unchecked_mut(write_bi) = rem16;
            *blk_max.get_unchecked_mut(write_bi) = *blk_max.get_unchecked(bi);
            write_bi += (rem16 != 0) as usize;
        }
        let mut round_del = 0u32;
        let mut wi = 0;
        while wi < NW {
            let dw = *del_w.get_unchecked(wi);
            if dw != 0 {
                *forb_w.get_unchecked_mut(wi) |= dw;
                round_del += dw.count_ones();
            }
            wi += 1;
        }
        vst1q_u16(blk_max.as_mut_ptr().add(write_bi), vdupq_n_u16(0));
        *n_blks = write_bi;
        round_del
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn prune_e_blocks<const NW: usize>(
    gains_u16: &[u16; 656],
    active_blks: &mut [u16; 41],
    active_blk_masks: &mut [u16; 41],
    blk_max: &mut [u16; 48],
    n_blks: &mut usize,
    forb_w: &mut [u64; NW],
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
            blk_max,
            n_blks,
            forb_w,
            sum_w,
            top_rem_sum,
            kth,
        )
    }
    #[cfg(target_arch = "x86_64")]
    {
        #[cfg(target_feature = "avx2")]
        return unsafe {
            wgain_avx2::prune_e_blocks_avx2(
                gains_u16,
                active_blks,
                active_blk_masks,
                blk_max,
                n_blks,
                forb_w,
                sum_w,
                top_rem_sum,
                kth,
            )
        };
        #[cfg(not(target_feature = "avx2"))]
        if std::arch::is_x86_feature_detected!("avx2") {
            return unsafe {
                wgain_avx2::prune_e_blocks_avx2(
                    gains_u16,
                    active_blks,
                    active_blk_masks,
                    blk_max,
                    n_blks,
                    forb_w,
                    sum_w,
                    top_rem_sum,
                    kth,
                )
            };
        }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        all(target_arch = "x86_64", target_feature = "avx2")
    )))]
    {
        prune_e_blocks_scalar(
            gains_u16,
            active_blks,
            active_blk_masks,
            blk_max,
            n_blks,
            forb_w,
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

    let mut na = 0usize;
    let mut n_blks = 0usize;
    let mut w_i = 0;
    while w_i < NW {
        let avail = allowed_full.w[w_i] & !forb.w[w_i];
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
        &mut scratch.blk_max,
        &mut n_blks,
        &mut forb.w,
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
    pub g_next: u16,
    pub n_act: usize,
    pub n_u8: usize,
    pub n_u16: usize,
    pub n_blks: usize,
    pub na: usize,
    pub dels: u32,
    pub luts_ready: bool,
    pub max_w: u16,
}

#[allow(dead_code, clippy::too_many_arguments)]
fn eval_gains_pattab_sub_scalar(
    _mask_nibs: &[u8],
    scratch: &mut WGainScratch,
    _is_u7: bool,
    n_d8: usize,
    n_d16: usize,
    n_blks: usize,
    parent_gains: &[u16],
) {
    for bi in 0..n_blks {
        let base = (scratch.active_blks[bi] as usize) << 4;
        let avail16 = scratch.active_blk_masks[bi];
        let mut acc = [0u16; 16];
        for i in 0..n_d8 {
            let row_ptr = scratch.d_row_addrs[i] as *const u8;
            let lut = &scratch.d_luts[i];
            for r in 0..16 {
                let idx = unsafe { *row_ptr.add(base + r) as usize };
                acc[r] = acc[r].wrapping_add(lut[idx] as u16);
            }
        }
        for i in 0..n_d16 {
            let row_ptr = scratch.d16_row_addrs[i] as *const u8;
            let lo = &scratch.d16_luts_lo[i];
            let hi = &scratch.d16_luts_hi[i];
            for r in 0..16 {
                let idx = unsafe { *row_ptr.add(base + r) as usize };
                acc[r] = acc[r].wrapping_add(((hi[idx] as u16) << 8) | (lo[idx] as u16));
            }
        }
        let mut bmax = 0u16;
        for r in 0..16 {
            let g = if ((avail16 >> r) & 1) != 0 {
                parent_gains[base + r].wrapping_sub(acc[r])
            } else {
                0
            };
            scratch.gains_u16[base + r] = g;
            if g > bmax {
                bmax = g;
            }
        }
        scratch.blk_max[bi] = bmax;
    }
    let pad_end = (n_blks + 7) & !7;
    for bi in n_blks..pad_end {
        scratch.blk_max[bi] = 0;
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
unsafe fn eval_gains_sub_u7_neon(scratch: &mut WGainScratch, n_d8: usize, n_blks: usize, parent_gains: &[u16]) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let d_addrs = scratch.d_row_addrs.as_ptr();
        let d_luts = scratch.d_luts.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let par_ptr = parent_gains.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        macro_rules! sub_sm {
            ($bi_idx:expr, $base:expr, $alo:expr, $ahi:expr, $vpl:expr, $vph:expr) => {{
                let amask = vdupq_n_u16(*active_blk_masks.add($bi_idx));
                let g_lo = vandq_u16(vsubq_u16(vld1q_u16(par_ptr.add($base)), $alo), vtstq_u16(amask, $vpl));
                let g_hi = vandq_u16(vsubq_u16(vld1q_u16(par_ptr.add($base + 8)), $ahi), vtstq_u16(amask, $vph));
                vst1q_u16(out_ptr.add($base), g_lo);
                vst1q_u16(out_ptr.add($base + 8), g_hi);
                *bmax_ptr.add($bi_idx) = vmaxvq_u16(vmaxq_u16(g_lo, g_hi));
            }};
        }
        macro_rules! u7_body {
            ($(($base:ident, $alo:ident, $ahi:ident)),+) => {{
                let mut i = 0usize;
                while i + 1 < n_d8 {
                    let t0 = vld1q_u8((*d_luts.add(i)).as_ptr());
                    let t1 = vld1q_u8((*d_luts.add(i + 1)).as_ptr());
                    let r0 = *d_addrs.add(i) as *const u8;
                    let r1 = *d_addrs.add(i + 1) as *const u8;
                    $(
                        let s = vaddq_u8(
                            vqtbl1q_u8(t0, vld1q_u8(r0.add($base))),
                            vqtbl1q_u8(t1, vld1q_u8(r1.add($base))),
                        );
                        $alo = vaddw_u8($alo, vget_low_u8(s));
                        $ahi = vaddw_high_u8($ahi, s);
                    )+
                    i += 2;
                }
                if i < n_d8 {
                    let t0 = vld1q_u8((*d_luts.add(i)).as_ptr());
                    let r0 = *d_addrs.add(i) as *const u8;
                    $(
                        let s = vqtbl1q_u8(t0, vld1q_u8(r0.add($base)));
                        $alo = vaddw_u8($alo, vget_low_u8(s));
                        $ahi = vaddw_high_u8($ahi, s);
                    )+
                }
            }};
        }
        let mut bi = 0usize;
        while bi + 4 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let base2 = (*active_blks.add(bi + 2) as usize) << 4;
            let base3 = (*active_blks.add(bi + 3) as usize) << 4;
            let base4 = (*active_blks.add(bi + 4) as usize) << 4;
            let base5 = if bi + 5 < n_blks { (*active_blks.add(bi + 5) as usize) << 4 } else { base0 };
            let base6 = if bi + 6 < n_blks { (*active_blks.add(bi + 6) as usize) << 4 } else { base0 };
            let base7 = if bi + 7 < n_blks { (*active_blks.add(bi + 7) as usize) << 4 } else { base0 };
            let mut acc0_lo = vdupq_n_u16(0); let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0); let mut acc1_hi = vdupq_n_u16(0);
            let mut acc2_lo = vdupq_n_u16(0); let mut acc2_hi = vdupq_n_u16(0);
            let mut acc3_lo = vdupq_n_u16(0); let mut acc3_hi = vdupq_n_u16(0);
            let mut acc4_lo = vdupq_n_u16(0); let mut acc4_hi = vdupq_n_u16(0);
            let mut acc5_lo = vdupq_n_u16(0); let mut acc5_hi = vdupq_n_u16(0);
            let mut acc6_lo = vdupq_n_u16(0); let mut acc6_hi = vdupq_n_u16(0);
            let mut acc7_lo = vdupq_n_u16(0); let mut acc7_hi = vdupq_n_u16(0);
            u7_body!(
                (base0, acc0_lo, acc0_hi), (base1, acc1_lo, acc1_hi),
                (base2, acc2_lo, acc2_hi), (base3, acc3_lo, acc3_hi),
                (base4, acc4_lo, acc4_hi), (base5, acc5_lo, acc5_hi),
                (base6, acc6_lo, acc6_hi), (base7, acc7_lo, acc7_hi)
            );
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            sub_sm!(bi, base0, acc0_lo, acc0_hi, v_pow_lo, v_pow_hi);
            sub_sm!(bi + 1, base1, acc1_lo, acc1_hi, v_pow_lo, v_pow_hi);
            sub_sm!(bi + 2, base2, acc2_lo, acc2_hi, v_pow_lo, v_pow_hi);
            sub_sm!(bi + 3, base3, acc3_lo, acc3_hi, v_pow_lo, v_pow_hi);
            sub_sm!(bi + 4, base4, acc4_lo, acc4_hi, v_pow_lo, v_pow_hi);
            if bi + 5 < n_blks { sub_sm!(bi + 5, base5, acc5_lo, acc5_hi, v_pow_lo, v_pow_hi); }
            if bi + 6 < n_blks { sub_sm!(bi + 6, base6, acc6_lo, acc6_hi, v_pow_lo, v_pow_hi); }
            if bi + 7 < n_blks { sub_sm!(bi + 7, base7, acc7_lo, acc7_hi, v_pow_lo, v_pow_hi); }
            bi += 8;
        }
        if bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = if bi + 1 < n_blks { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let base2 = if bi + 2 < n_blks { (*active_blks.add(bi + 2) as usize) << 4 } else { base0 };
            let base3 = if bi + 3 < n_blks { (*active_blks.add(bi + 3) as usize) << 4 } else { base0 };
            let mut acc0_lo = vdupq_n_u16(0); let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0); let mut acc1_hi = vdupq_n_u16(0);
            let mut acc2_lo = vdupq_n_u16(0); let mut acc2_hi = vdupq_n_u16(0);
            let mut acc3_lo = vdupq_n_u16(0); let mut acc3_hi = vdupq_n_u16(0);
            u7_body!(
                (base0, acc0_lo, acc0_hi), (base1, acc1_lo, acc1_hi),
                (base2, acc2_lo, acc2_hi), (base3, acc3_lo, acc3_hi)
            );
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            sub_sm!(bi, base0, acc0_lo, acc0_hi, v_pow_lo, v_pow_hi);
            if bi + 1 < n_blks { sub_sm!(bi + 1, base1, acc1_lo, acc1_hi, v_pow_lo, v_pow_hi); }
            if bi + 2 < n_blks { sub_sm!(bi + 2, base2, acc2_lo, acc2_hi, v_pow_lo, v_pow_hi); }
            if bi + 3 < n_blks { sub_sm!(bi + 3, base3, acc3_lo, acc3_hi, v_pow_lo, v_pow_hi); }
        }
        vst1q_u16(bmax_ptr.add(n_blks), vdupq_n_u16(0));
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
unsafe fn eval_gains_sub_u8_neon(scratch: &mut WGainScratch, n_d8: usize, n_blks: usize, parent_gains: &[u16]) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let d_addrs = scratch.d_row_addrs.as_ptr();
        let d_luts = scratch.d_luts.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let par_ptr = parent_gains.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        macro_rules! sub_sm {
            ($bi_idx:expr, $base:expr, $alo:expr, $ahi:expr, $vpl:expr, $vph:expr) => {{
                let amask = vdupq_n_u16(*active_blk_masks.add($bi_idx));
                let g_lo = vandq_u16(vsubq_u16(vld1q_u16(par_ptr.add($base)), $alo), vtstq_u16(amask, $vpl));
                let g_hi = vandq_u16(vsubq_u16(vld1q_u16(par_ptr.add($base + 8)), $ahi), vtstq_u16(amask, $vph));
                vst1q_u16(out_ptr.add($base), g_lo);
                vst1q_u16(out_ptr.add($base + 8), g_hi);
                *bmax_ptr.add($bi_idx) = vmaxvq_u16(vmaxq_u16(g_lo, g_hi));
            }};
        }
        macro_rules! u8_body {
            ($(($base:ident, $alo:ident, $ahi:ident)),+) => {{
                let mut i = 0usize;
                while i + 1 < n_d8 {
                    let t0 = vld1q_u8((*d_luts.add(i)).as_ptr());
                    let t1 = vld1q_u8((*d_luts.add(i + 1)).as_ptr());
                    let r0 = *d_addrs.add(i) as *const u8;
                    let r1 = *d_addrs.add(i + 1) as *const u8;
                    $(
                        let g0 = vqtbl1q_u8(t0, vld1q_u8(r0.add($base)));
                        let g1 = vqtbl1q_u8(t1, vld1q_u8(r1.add($base)));
                        $alo = vaddw_u8($alo, vget_low_u8(g0));
                        $ahi = vaddw_high_u8($ahi, g0);
                        $alo = vaddw_u8($alo, vget_low_u8(g1));
                        $ahi = vaddw_high_u8($ahi, g1);
                    )+
                    i += 2;
                }
                if i < n_d8 {
                    let t0 = vld1q_u8((*d_luts.add(i)).as_ptr());
                    let r0 = *d_addrs.add(i) as *const u8;
                    $(
                        let g0 = vqtbl1q_u8(t0, vld1q_u8(r0.add($base)));
                        $alo = vaddw_u8($alo, vget_low_u8(g0));
                        $ahi = vaddw_high_u8($ahi, g0);
                    )+
                }
            }};
        }
        let mut bi = 0usize;
        while bi + 4 < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = (*active_blks.add(bi + 1) as usize) << 4;
            let base2 = (*active_blks.add(bi + 2) as usize) << 4;
            let base3 = (*active_blks.add(bi + 3) as usize) << 4;
            let base4 = (*active_blks.add(bi + 4) as usize) << 4;
            let base5 = if bi + 5 < n_blks { (*active_blks.add(bi + 5) as usize) << 4 } else { base0 };
            let base6 = if bi + 6 < n_blks { (*active_blks.add(bi + 6) as usize) << 4 } else { base0 };
            let base7 = if bi + 7 < n_blks { (*active_blks.add(bi + 7) as usize) << 4 } else { base0 };
            let mut acc0_lo = vdupq_n_u16(0); let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0); let mut acc1_hi = vdupq_n_u16(0);
            let mut acc2_lo = vdupq_n_u16(0); let mut acc2_hi = vdupq_n_u16(0);
            let mut acc3_lo = vdupq_n_u16(0); let mut acc3_hi = vdupq_n_u16(0);
            let mut acc4_lo = vdupq_n_u16(0); let mut acc4_hi = vdupq_n_u16(0);
            let mut acc5_lo = vdupq_n_u16(0); let mut acc5_hi = vdupq_n_u16(0);
            let mut acc6_lo = vdupq_n_u16(0); let mut acc6_hi = vdupq_n_u16(0);
            let mut acc7_lo = vdupq_n_u16(0); let mut acc7_hi = vdupq_n_u16(0);
            u8_body!(
                (base0, acc0_lo, acc0_hi), (base1, acc1_lo, acc1_hi),
                (base2, acc2_lo, acc2_hi), (base3, acc3_lo, acc3_hi),
                (base4, acc4_lo, acc4_hi), (base5, acc5_lo, acc5_hi),
                (base6, acc6_lo, acc6_hi), (base7, acc7_lo, acc7_hi)
            );
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            sub_sm!(bi, base0, acc0_lo, acc0_hi, v_pow_lo, v_pow_hi);
            sub_sm!(bi + 1, base1, acc1_lo, acc1_hi, v_pow_lo, v_pow_hi);
            sub_sm!(bi + 2, base2, acc2_lo, acc2_hi, v_pow_lo, v_pow_hi);
            sub_sm!(bi + 3, base3, acc3_lo, acc3_hi, v_pow_lo, v_pow_hi);
            sub_sm!(bi + 4, base4, acc4_lo, acc4_hi, v_pow_lo, v_pow_hi);
            if bi + 5 < n_blks { sub_sm!(bi + 5, base5, acc5_lo, acc5_hi, v_pow_lo, v_pow_hi); }
            if bi + 6 < n_blks { sub_sm!(bi + 6, base6, acc6_lo, acc6_hi, v_pow_lo, v_pow_hi); }
            if bi + 7 < n_blks { sub_sm!(bi + 7, base7, acc7_lo, acc7_hi, v_pow_lo, v_pow_hi); }
            bi += 8;
        }
        if bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = if bi + 1 < n_blks { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let base2 = if bi + 2 < n_blks { (*active_blks.add(bi + 2) as usize) << 4 } else { base0 };
            let base3 = if bi + 3 < n_blks { (*active_blks.add(bi + 3) as usize) << 4 } else { base0 };
            let mut acc0_lo = vdupq_n_u16(0); let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0); let mut acc1_hi = vdupq_n_u16(0);
            let mut acc2_lo = vdupq_n_u16(0); let mut acc2_hi = vdupq_n_u16(0);
            let mut acc3_lo = vdupq_n_u16(0); let mut acc3_hi = vdupq_n_u16(0);
            u8_body!(
                (base0, acc0_lo, acc0_hi), (base1, acc1_lo, acc1_hi),
                (base2, acc2_lo, acc2_hi), (base3, acc3_lo, acc3_hi)
            );
            let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
            let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
            sub_sm!(bi, base0, acc0_lo, acc0_hi, v_pow_lo, v_pow_hi);
            if bi + 1 < n_blks { sub_sm!(bi + 1, base1, acc1_lo, acc1_hi, v_pow_lo, v_pow_hi); }
            if bi + 2 < n_blks { sub_sm!(bi + 2, base2, acc2_lo, acc2_hi, v_pow_lo, v_pow_hi); }
            if bi + 3 < n_blks { sub_sm!(bi + 3, base3, acc3_lo, acc3_hi, v_pow_lo, v_pow_hi); }
        }
        vst1q_u16(bmax_ptr.add(n_blks), vdupq_n_u16(0));
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
unsafe fn eval_gains_sub_d16_tail_neon(
    scratch: &mut WGainScratch,
    n_d16: usize,
    n_blks: usize,
    parent_gains: &[u16],
    from_parent: bool,
) {
    use std::arch::aarch64::*;
    const POW_LO: [u16; 8] = [1, 2, 4, 8, 16, 32, 64, 128];
    const POW_HI: [u16; 8] = [256, 512, 1024, 2048, 4096, 8192, 16384, 32768];
    unsafe {
        let d16_addrs = scratch.d16_row_addrs.as_ptr();
        let d16_lo = scratch.d16_luts_lo.as_ptr();
        let d16_hi = scratch.d16_luts_hi.as_ptr();
        let active_blks = scratch.active_blks.as_ptr();
        let active_blk_masks = scratch.active_blk_masks.as_ptr();
        let out_ptr = scratch.gains_u16.as_mut_ptr();
        let src_ptr = if from_parent { parent_gains.as_ptr() } else { out_ptr as *const u16 };
        let bmax_ptr = scratch.blk_max.as_mut_ptr();
        let v_pow_lo = vld1q_u16(POW_LO.as_ptr());
        let v_pow_hi = vld1q_u16(POW_HI.as_ptr());
        let mut bi = 0usize;
        while bi < n_blks {
            let base0 = (*active_blks.add(bi) as usize) << 4;
            let base1 = if bi + 1 < n_blks { (*active_blks.add(bi + 1) as usize) << 4 } else { base0 };
            let base2 = if bi + 2 < n_blks { (*active_blks.add(bi + 2) as usize) << 4 } else { base0 };
            let base3 = if bi + 3 < n_blks { (*active_blks.add(bi + 3) as usize) << 4 } else { base0 };
            let mut acc0_lo = vdupq_n_u16(0); let mut acc0_hi = vdupq_n_u16(0);
            let mut acc1_lo = vdupq_n_u16(0); let mut acc1_hi = vdupq_n_u16(0);
            let mut acc2_lo = vdupq_n_u16(0); let mut acc2_hi = vdupq_n_u16(0);
            let mut acc3_lo = vdupq_n_u16(0); let mut acc3_hi = vdupq_n_u16(0);
            let mut hi0_b = vdupq_n_u8(0);
            let mut hi1_b = vdupq_n_u8(0);
            let mut hi2_b = vdupq_n_u8(0);
            let mut hi3_b = vdupq_n_u8(0);
            for j in 0..n_d16 {
                let tlo = vld1q_u8((*d16_lo.add(j)).as_ptr());
                let thi = vld1q_u8((*d16_hi.add(j)).as_ptr());
                let row = *d16_addrs.add(j) as *const u8;
                let idx0 = vld1q_u8(row.add(base0));
                let idx1 = vld1q_u8(row.add(base1));
                let idx2 = vld1q_u8(row.add(base2));
                let idx3 = vld1q_u8(row.add(base3));
                let lo0 = vqtbl1q_u8(tlo, idx0);
                let lo1 = vqtbl1q_u8(tlo, idx1);
                let lo2 = vqtbl1q_u8(tlo, idx2);
                let lo3 = vqtbl1q_u8(tlo, idx3);
                acc0_lo = vaddw_u8(acc0_lo, vget_low_u8(lo0));
                acc0_hi = vaddw_high_u8(acc0_hi, lo0);
                acc1_lo = vaddw_u8(acc1_lo, vget_low_u8(lo1));
                acc1_hi = vaddw_high_u8(acc1_hi, lo1);
                acc2_lo = vaddw_u8(acc2_lo, vget_low_u8(lo2));
                acc2_hi = vaddw_high_u8(acc2_hi, lo2);
                acc3_lo = vaddw_u8(acc3_lo, vget_low_u8(lo3));
                acc3_hi = vaddw_high_u8(acc3_hi, lo3);
                hi0_b = vaddq_u8(hi0_b, vqtbl1q_u8(thi, idx0));
                hi1_b = vaddq_u8(hi1_b, vqtbl1q_u8(thi, idx1));
                hi2_b = vaddq_u8(hi2_b, vqtbl1q_u8(thi, idx2));
                hi3_b = vaddq_u8(hi3_b, vqtbl1q_u8(thi, idx3));
            }
            acc0_lo = vaddq_u16(acc0_lo, vshll_n_u8::<8>(vget_low_u8(hi0_b)));
            acc0_hi = vaddq_u16(acc0_hi, vshll_high_n_u8::<8>(hi0_b));
            acc1_lo = vaddq_u16(acc1_lo, vshll_n_u8::<8>(vget_low_u8(hi1_b)));
            acc1_hi = vaddq_u16(acc1_hi, vshll_high_n_u8::<8>(hi1_b));
            acc2_lo = vaddq_u16(acc2_lo, vshll_n_u8::<8>(vget_low_u8(hi2_b)));
            acc2_hi = vaddq_u16(acc2_hi, vshll_high_n_u8::<8>(hi2_b));
            acc3_lo = vaddq_u16(acc3_lo, vshll_n_u8::<8>(vget_low_u8(hi3_b)));
            acc3_hi = vaddq_u16(acc3_hi, vshll_high_n_u8::<8>(hi3_b));
            macro_rules! sub_sm {
                ($idx:expr, $b:expr, $al:expr, $ah:expr) => {{
                    let amask = vdupq_n_u16(*active_blk_masks.add($idx));
                    let gl = vandq_u16(vsubq_u16(vld1q_u16(src_ptr.add($b)), $al), vtstq_u16(amask, v_pow_lo));
                    let gh = vandq_u16(vsubq_u16(vld1q_u16(src_ptr.add($b + 8)), $ah), vtstq_u16(amask, v_pow_hi));
                    vst1q_u16(out_ptr.add($b), gl);
                    vst1q_u16(out_ptr.add($b + 8), gh);
                    *bmax_ptr.add($idx) = vmaxvq_u16(vmaxq_u16(gl, gh));
                }};
            }
            sub_sm!(bi, base0, acc0_lo, acc0_hi);
            if bi + 1 < n_blks { sub_sm!(bi + 1, base1, acc1_lo, acc1_hi); }
            if bi + 2 < n_blks { sub_sm!(bi + 2, base2, acc2_lo, acc2_hi); }
            if bi + 3 < n_blks { sub_sm!(bi + 3, base3, acc3_lo, acc3_hi); }
            bi += 4;
        }
        vst1q_u16(bmax_ptr.add(n_blks), vdupq_n_u16(0));
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
unsafe fn eval_gains_pattab_sub_neon(
    _mask_nibs: &[u8],
    scratch: &mut WGainScratch,
    is_u7: bool,
    n_d8: usize,
    n_d16: usize,
    n_blks: usize,
    parent_gains: &[u16],
) {
    unsafe {
        if n_d8 > 0 || n_d16 == 0 {
            if is_u7 {
                eval_gains_sub_u7_neon(scratch, n_d8, n_blks, parent_gains);
            } else {
                eval_gains_sub_u8_neon(scratch, n_d8, n_blks, parent_gains);
            }
            if n_d16 > 0 {
                eval_gains_sub_d16_tail_neon(scratch, n_d16, n_blks, parent_gains, false);
            }
        } else {
            eval_gains_sub_d16_tail_neon(scratch, n_d16, n_blks, parent_gains, true);
        }
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub fn wgain_delta_r0_pattab<const NW: usize>(
    ct: &CoverTables,
    delta_uncov: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    allowed_full: &BitSet,
    rem: usize,
    parent_w: &[u16],
    parent_gains: &[u16],
    parent_sum_w: u64,
    parent_kth: u16,
    parent_max_w: u16,
    scratch: &mut WGainScratch,
) -> WarmR0Result {
    if rem == 0 {
        return WarmR0Result::Pruned;
    }
    let mut na = 0usize;
    let mut n_blks = 0usize;
    let mut w_i = 0;
    while w_i < NW {
        let avail = allowed_full.w[w_i] & !forb.w[w_i];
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

    let pmw = if parent_max_w > 0 { parent_max_w } else { 1024 };
    let u8_guaranteed = pmw <= 63;
    let is_u7: bool;
    #[allow(unused_assignments)]
    let mut n_d8 = 0usize;
    #[allow(unused_assignments)]
    let mut n_d16 = 0usize;
    let delta_sum_w: u64;
    let mask_base = ct.mask_nibs.as_ptr() as usize;
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    unsafe {
        use std::arch::aarch64::*;
        let mut v_sum = vdupq_n_u32(0);
        let t0 = vld1q_u8(NIB_TBL_0.as_ptr());
        let t1 = vld1q_u8(NIB_TBL_1.as_ptr());
        let t2 = vld1q_u8(NIB_TBL_2.as_ptr());
        let t3 = vld1q_u8(NIB_TBL_3.as_ptr());
        let mut v_max_u8_nib = vdupq_n_u16(0);
        let mut max_u8_scalar = 0u16;
        let d_addrs = scratch.d_row_addrs.as_mut_ptr();
        let d_luts = scratch.d_luts.as_mut_ptr();
        let d16_addrs = scratch.d16_row_addrs.as_mut_ptr();
        let d16_lo = scratch.d16_luts_lo.as_mut_ptr();
        let d16_hi = scratch.d16_luts_hi.as_mut_ptr();
        let n_v_pad = ct.n_v_pad;
        if u8_guaranteed {
            let mut nw_i = 0;
            while nw_i < NW {
                let mut uw = delta_uncov.w[nw_i];
                while uw != 0 {
                    let k = (uw.trailing_zeros() >> 3) as usize;
                    let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                    uw &= !(0xFFu64 << (k << 3));
                    let t8 = (nw_i << 6) + (k << 3);
                    let um = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr());
                    let vw = vandq_u16(vld1q_u16(parent_w.as_ptr().add(t8)), um);
                    v_sum = vpadalq_u16(v_sum, vw);
                    let p2 = vpaddq_u16(vw, vw);
                    let p4 = vpaddq_u16(p2, p2);
                    v_max_u8_nib = vmaxq_u16(v_max_u8_nib, p4);
                    let (lut0, lut1) = build_luts_pair_8bit_neon(vw, t0, t1, t2, t3);
                    let nb0 = (nw_i << 4) + (k << 1);
                    *d_addrs.add(n_d8) = mask_base + nb0 * n_v_pad;
                    vst1q_u8((*d_luts.add(n_d8)).as_mut_ptr(), lut0);
                    n_d8 += ((ub & 0x0F) != 0) as usize;
                    *d_addrs.add(n_d8) = mask_base + (nb0 + 1) * n_v_pad;
                    vst1q_u8((*d_luts.add(n_d8)).as_mut_ptr(), lut1);
                    n_d8 += ((ub & 0xF0) != 0) as usize;
                }
                nw_i += 1;
            }
        } else {
            let mut nw_i = 0;
            while nw_i < NW {
                let mut uw = delta_uncov.w[nw_i];
                while uw != 0 {
                    let k = (uw.trailing_zeros() >> 3) as usize;
                    let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                    uw &= !(0xFFu64 << (k << 3));
                    let t8 = (nw_i << 6) + (k << 3);
                    let um = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr());
                    let vw = vandq_u16(vld1q_u16(parent_w.as_ptr().add(t8)), um);
                    v_sum = vpadalq_u16(v_sum, vw);
                    let p2 = vpaddq_u16(vw, vw);
                    let p4 = vpaddq_u16(p2, p2);
                    let sum_pair = vgetq_lane_u32::<0>(vreinterpretq_u32_u16(p4));
                    let nb0 = (nw_i << 4) + (k << 1);
                    if (sum_pair & 0xFF00_FF00) == 0 {
                        v_max_u8_nib = vmaxq_u16(v_max_u8_nib, p4);
                        let (lut0, lut1) = build_luts_pair_8bit_neon(vw, t0, t1, t2, t3);
                        *d_addrs.add(n_d8) = mask_base + nb0 * n_v_pad;
                        vst1q_u8((*d_luts.add(n_d8)).as_mut_ptr(), lut0);
                        n_d8 += ((ub & 0x0F) != 0) as usize;
                        *d_addrs.add(n_d8) = mask_base + (nb0 + 1) * n_v_pad;
                        vst1q_u8((*d_luts.add(n_d8)).as_mut_ptr(), lut1);
                        n_d8 += ((ub & 0xF0) != 0) as usize;
                    } else {
                        if (ub & 0x0F) != 0 {
                            let addr = mask_base + nb0 * n_v_pad;
                            if build_nib_lut_2way_neon(
                                vget_low_u16(vw),
                                (*d_luts.add(n_d8)).as_mut_ptr(),
                                (*d16_lo.add(n_d16)).as_mut_ptr(),
                                (*d16_hi.add(n_d16)).as_mut_ptr(),
                            ) {
                                *d16_addrs.add(n_d16) = addr;
                                n_d16 += 1;
                            } else {
                                *d_addrs.add(n_d8) = addr;
                                n_d8 += 1;
                                max_u8_scalar = max_u8_scalar.max((sum_pair & 0xFFFF) as u16);
                            }
                        }
                        if (ub & 0xF0) != 0 {
                            let addr = mask_base + (nb0 + 1) * n_v_pad;
                            if build_nib_lut_2way_neon(
                                vget_high_u16(vw),
                                (*d_luts.add(n_d8)).as_mut_ptr(),
                                (*d16_lo.add(n_d16)).as_mut_ptr(),
                                (*d16_hi.add(n_d16)).as_mut_ptr(),
                            ) {
                                *d16_addrs.add(n_d16) = addr;
                                n_d16 += 1;
                            } else {
                                *d_addrs.add(n_d8) = addr;
                                n_d8 += 1;
                                max_u8_scalar = max_u8_scalar.max((sum_pair >> 16) as u16);
                            }
                        }
                    }
                }
                nw_i += 1;
            }
        }
        delta_sum_w = vaddvq_u32(v_sum) as u64;
        is_u7 = vmaxvq_u16(v_max_u8_nib).max(max_u8_scalar) <= 127;
    }
    #[cfg(target_arch = "x86_64")]
    {
        let _ = mask_base;
        #[cfg(target_feature = "avx2")]
        let (ds, u7, cd8, cd16) = unsafe {
            wgain_avx2::build_delta_r0_luts_avx2::<NW>(ct, delta_uncov, parent_w, u8_guaranteed, scratch)
        };
        #[cfg(not(target_feature = "avx2"))]
        let (ds, u7, cd8, cd16) = if std::arch::is_x86_feature_detected!("avx2") {
            unsafe {
                wgain_avx2::build_delta_r0_luts_avx2::<NW>(ct, delta_uncov, parent_w, u8_guaranteed, scratch)
            }
        } else {
            let mut dsum = 0u64;
            let mut l_d8 = 0usize;
            let mut l_d16 = 0usize;
            let mut nw_i = 0;
            while nw_i < NW {
                let mut uw = delta_uncov.w[nw_i];
                while uw != 0 {
                    let s = (uw.trailing_zeros() >> 2) as usize;
                    let nib_mask = ((uw >> (s << 2)) & 0xF) as u8;
                    uw &= !(0xFu64 << (s << 2));
                    let nb = (nw_i << 4) + s;
                    let t0 = (nw_i << 6) + (s << 2);
                    let w0 = if (nib_mask & 1) != 0 { unsafe { *parent_w.get_unchecked(t0) } } else { 0 };
                    let w1 = if (nib_mask & 2) != 0 { unsafe { *parent_w.get_unchecked(t0 + 1) } } else { 0 };
                    let w2 = if (nib_mask & 4) != 0 { unsafe { *parent_w.get_unchecked(t0 + 2) } } else { 0 };
                    let w3 = if (nib_mask & 8) != 0 { unsafe { *parent_w.get_unchecked(t0 + 3) } } else { 0 };
                    dsum += (w0 + w1 + w2 + w3) as u64;
                    let addr = mask_base + nb * ct.n_v_pad;
                    let mut lo_tmp = [0u8; 16];
                    let mut hi_tmp = [0u8; 16];
                    let is_u16 = build_nib_lut_auto(w0, w1, w2, w3, &mut lo_tmp, &mut hi_tmp);
                    if is_u16 {
                        scratch.d16_row_addrs[l_d16] = addr;
                        scratch.d16_luts_lo[l_d16] = lo_tmp;
                        scratch.d16_luts_hi[l_d16] = hi_tmp;
                        l_d16 += 1;
                    } else {
                        scratch.d_row_addrs[l_d8] = addr;
                        scratch.d_luts[l_d8] = lo_tmp;
                        l_d8 += 1;
                    }
                }
                nw_i += 1;
            }
            (dsum, pmw <= 31, l_d8, l_d16)
        };
        delta_sum_w = ds;
        is_u7 = u7;
        n_d8 = cd8;
        n_d16 = cd16;
    }
    #[cfg(not(any(all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64")))]
    {
        is_u7 = pmw <= 31;
        let mut dsum = 0u64;
        let mut nw_i = 0;
        while nw_i < NW {
            let mut uw = delta_uncov.w[nw_i];
            while uw != 0 {
                let s = (uw.trailing_zeros() >> 2) as usize;
                let nib_mask = ((uw >> (s << 2)) & 0xF) as u8;
                uw &= !(0xFu64 << (s << 2));
                let nb = (nw_i << 4) + s;
                let t0 = (nw_i << 6) + (s << 2);
                let w0 = if (nib_mask & 1) != 0 { unsafe { *parent_w.get_unchecked(t0) } } else { 0 };
                let w1 = if (nib_mask & 2) != 0 { unsafe { *parent_w.get_unchecked(t0 + 1) } } else { 0 };
                let w2 = if (nib_mask & 4) != 0 { unsafe { *parent_w.get_unchecked(t0 + 2) } } else { 0 };
                let w3 = if (nib_mask & 8) != 0 { unsafe { *parent_w.get_unchecked(t0 + 3) } } else { 0 };
                dsum += (w0 + w1 + w2 + w3) as u64;
                let addr = mask_base + nb * ct.n_v_pad;
                let mut lo_tmp = [0u8; 16];
                let mut hi_tmp = [0u8; 16];
                let is_u16 = build_nib_lut_auto(w0, w1, w2, w3, &mut lo_tmp, &mut hi_tmp);
                if is_u16 {
                    scratch.d16_row_addrs[n_d16] = addr;
                    scratch.d16_luts_lo[n_d16] = lo_tmp;
                    scratch.d16_luts_hi[n_d16] = hi_tmp;
                    n_d16 += 1;
                } else {
                    scratch.d_row_addrs[n_d8] = addr;
                    scratch.d_luts[n_d8] = lo_tmp;
                    n_d8 += 1;
                }
            }
            nw_i += 1;
        }
        delta_sum_w = dsum;
    }

    let sum_w = parent_sum_w.saturating_sub(delta_sum_w);
    if sum_w == 0 {
        return WarmR0Result::Uninit;
    }

    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    unsafe {
        eval_gains_pattab_sub_neon(&ct.mask_nibs, scratch, is_u7, n_d8, n_d16, n_blks, parent_gains);
    }
    #[cfg(target_arch = "x86_64")]
    {
        #[cfg(target_feature = "avx2")]
        unsafe {
            wgain_avx2::eval_gains_pattab_sub_avx2(&ct.mask_nibs, scratch, is_u7, n_d8, n_d16, n_blks, parent_gains);
        }
        #[cfg(not(target_feature = "avx2"))]
        if std::arch::is_x86_feature_detected!("avx2") {
            unsafe {
                wgain_avx2::eval_gains_pattab_sub_avx2(&ct.mask_nibs, scratch, is_u7, n_d8, n_d16, n_blks, parent_gains);
            }
        } else {
            eval_gains_pattab_sub_scalar(&ct.mask_nibs, scratch, is_u7, n_d8, n_d16, n_blks, parent_gains);
        }
    }
    #[cfg(not(any(all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64")))]
    eval_gains_pattab_sub_scalar(&ct.mask_nibs, scratch, is_u7, n_d8, n_d16, n_blks, parent_gains);

    let hint_kth = if parent_kth > 0 && parent_sum_w > 0 {
        let num = (parent_kth as u64).saturating_mul(sum_w).saturating_mul((rem + 1) as u64);
        let den = parent_sum_w.saturating_mul(rem as u64);
        ((num + (den >> 1)) / den.max(1)).clamp(1, 65535) as u16
    } else {
        0
    };
    let (top_sum, kth, top0, g_next) = extract_top_rem_bmax(
        &scratch.gains_u16,
        unsafe { scratch.active_blks.get_unchecked(..n_blks) },
        unsafe { scratch.active_blk_masks.get_unchecked(..n_blks) },
        &scratch.blk_max,
        rem,
        sum_w,
        hint_kth,
        true,
        &mut scratch.top_v,
    );
    scratch.last_kth = kth;
    if top_sum < sum_w {
        return WarmR0Result::Pruned;
    }
    let dels = prune_e_blocks::<NW>(
        &scratch.gains_u16,
        &mut scratch.active_blks,
        &mut scratch.active_blk_masks,
        &mut scratch.blk_max,
        &mut n_blks,
        &mut forb.w,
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
        g_next,
        n_act: 0,
        n_u8: 0,
        n_u16: 0,
        n_blks,
        na,
        dels,
        luts_ready: false,
        max_w: pmw,
    })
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

    let mut na = 0usize;
    let mut n_blks = 0usize;
    let mut w_i = 0;
    while w_i < NW {
        let avail = allowed_full.w[w_i] & !forb.w[w_i];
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

    #[allow(unused_assignments)]
    let mut n_act = 0usize;
    #[allow(unused_assignments)]
    let mut n_u8 = 0usize;
    #[allow(unused_assignments)]
    let mut n_u16 = 0usize;
    let sum_w: u64;
    let max_w: u16;
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    unsafe {
        use std::arch::aarch64::*;
        let v_cap = vdupq_n_u16(w_cap_hard);
        let mut v_sum = vdupq_n_u32(0);
        let mut v_max = vdupq_n_u16(0);
        let w_ptr = scratch.w_u16.as_mut_ptr();
        let mut nw_i = 0;
        while nw_i < NW {
            let uw = uncov.w[nw_i];
            let base_t = nw_i << 6;
            if uw != 0 {
                for k in 0..8usize {
                    let t8 = base_t + (k << 3);
                    if t8 >= ct.half {
                        break;
                    }
                    let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                    if ub == 0 {
                        vst1q_u16(w_ptr.add(t8), vdupq_n_u16(0));
                        continue;
                    }
                    let um = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr());
                    let vw_raw = vandq_u16(vld1q_u16(parent_w.as_ptr().add(t8)), um);
                    if vmaxvq_u16(vandq_u16(vceqzq_u16(vw_raw), um)) != 0 {
                        return WarmR0Result::Uninit;
                    }
                    let vw = vminq_u16(vw_raw, v_cap);
                    vst1q_u16(w_ptr.add(t8), vw);
                    v_sum = vpadalq_u16(v_sum, vw);
                    v_max = vmaxq_u16(v_max, vw);
                    if (ub & 0x0F) != 0 {
                        let nb = (nw_i << 4) + (k << 1);
                        let roff = nb * ct.n_v_pad;
                        let is_u16 = build_nib_lut_from_v4_neon(
                            vget_low_u16(vw),
                            scratch.lut_lo.get_unchecked_mut(nb),
                            scratch.lut_hi.get_unchecked_mut(nb),
                        );
                        *scratch.active_nibs.get_unchecked_mut(n_act) = nb as u16;
                        *scratch.active_nib_masks.get_unchecked_mut(n_act) = (ub & 0x0F) as u8;
                        *scratch.active_row_offs.get_unchecked_mut(n_act) = roff;
                        *scratch.nib_is_u16.get_unchecked_mut(nb) = is_u16;
                        if is_u16 {
                            *scratch.u16_row_offs.get_unchecked_mut(n_u16) = roff;
                            *scratch.u16_lut_idx.get_unchecked_mut(n_u16) = nb as u8;
                            n_u16 += 1;
                        } else {
                            *scratch.u8_row_offs.get_unchecked_mut(n_u8) = roff;
                            *scratch.u8_lut_idx.get_unchecked_mut(n_u8) = nb as u8;
                            n_u8 += 1;
                        }
                        n_act += 1;
                    }
                    if (ub & 0xF0) != 0 {
                        let nb = (nw_i << 4) + (k << 1) + 1;
                        let roff = nb * ct.n_v_pad;
                        let is_u16 = build_nib_lut_from_v4_neon(
                            vget_high_u16(vw),
                            scratch.lut_lo.get_unchecked_mut(nb),
                            scratch.lut_hi.get_unchecked_mut(nb),
                        );
                        *scratch.active_nibs.get_unchecked_mut(n_act) = nb as u16;
                        *scratch.active_nib_masks.get_unchecked_mut(n_act) = (ub >> 4) as u8;
                        *scratch.active_row_offs.get_unchecked_mut(n_act) = roff;
                        *scratch.nib_is_u16.get_unchecked_mut(nb) = is_u16;
                        if is_u16 {
                            *scratch.u16_row_offs.get_unchecked_mut(n_u16) = roff;
                            *scratch.u16_lut_idx.get_unchecked_mut(n_u16) = nb as u8;
                            n_u16 += 1;
                        } else {
                            *scratch.u8_row_offs.get_unchecked_mut(n_u8) = roff;
                            *scratch.u8_lut_idx.get_unchecked_mut(n_u8) = nb as u8;
                            n_u8 += 1;
                        }
                        n_act += 1;
                    }
                }
            }
            nw_i += 1;
        }
        sum_w = vaddvq_u32(v_sum) as u64;
        max_w = vmaxvq_u16(v_max);
    }
    #[cfg(target_arch = "x86_64")]
    {
        #[cfg(target_feature = "avx2")]
        let res = unsafe {
            wgain_avx2::build_warm_r0_luts_avx2::<NW>(ct, uncov, parent_w, w_cap_hard, scratch)
        };
        #[cfg(not(target_feature = "avx2"))]
        let res = if std::arch::is_x86_feature_detected!("avx2") {
            unsafe {
                wgain_avx2::build_warm_r0_luts_avx2::<NW>(ct, uncov, parent_w, w_cap_hard, scratch)
            }
        } else {
            let mut s_acc = 0u64;
            let mut l_act = 0usize;
            let mut l_u8 = 0usize;
            let mut l_u16 = 0usize;
            let mut nw_i = 0;
            while nw_i < NW {
                let mut uw = uncov.w[nw_i];
                while uw != 0 {
                    let s = (uw.trailing_zeros() >> 2) as usize;
                    let nib_mask = ((uw >> (s << 2)) & 0xF) as u8;
                    uw &= !(0xFu64 << (s << 2));
                    let nb = (nw_i << 4) + s;
                    let t0 = (nw_i << 6) + (s << 2);
                    let mut ws = [0u16; 4];
                    for lane in 0..4usize {
                        if ((nib_mask >> lane) & 1) != 0 {
                            let wt = unsafe { *parent_w.get_unchecked(t0 + lane) }.min(w_cap_hard);
                            if wt == 0 {
                                return WarmR0Result::Uninit;
                            }
                            unsafe { *scratch.w_u16.get_unchecked_mut(t0 + lane) = wt };
                            ws[lane] = wt;
                        }
                    }
                    s_acc += (ws[0] + ws[1] + ws[2] + ws[3]) as u64;
                    let roff = nb * ct.n_v_pad;
                    unsafe {
                        let is_u16 = build_nib_lut_auto(
                            ws[0], ws[1], ws[2], ws[3],
                            scratch.lut_lo.get_unchecked_mut(nb),
                            scratch.lut_hi.get_unchecked_mut(nb),
                        );
                        *scratch.active_nibs.get_unchecked_mut(l_act) = nb as u16;
                        *scratch.active_nib_masks.get_unchecked_mut(l_act) = nib_mask;
                        *scratch.active_row_offs.get_unchecked_mut(l_act) = roff;
                        *scratch.nib_is_u16.get_unchecked_mut(nb) = is_u16;
                        if is_u16 {
                            *scratch.u16_row_offs.get_unchecked_mut(l_u16) = roff;
                            *scratch.u16_lut_idx.get_unchecked_mut(l_u16) = nb as u8;
                            l_u16 += 1;
                        } else {
                            *scratch.u8_row_offs.get_unchecked_mut(l_u8) = roff;
                            *scratch.u8_lut_idx.get_unchecked_mut(l_u8) = nb as u8;
                            l_u8 += 1;
                        }
                    }
                    l_act += 1;
                }
                nw_i += 1;
            }
            Some((s_acc, w_cap_hard, l_act, l_u8, l_u16))
        };
        let Some((sw, mw, na_c, nu8_c, nu16_c)) = res else {
            return WarmR0Result::Uninit;
        };
        sum_w = sw;
        max_w = mw;
        n_act = na_c;
        n_u8 = nu8_c;
        n_u16 = nu16_c;
    }
    #[cfg(not(any(all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64")))]
    {
        let mut s_acc = 0u64;
        max_w = w_cap_hard;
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
                s_acc += (w0 + w1 + w2 + w3) as u64;
                let roff = nb * ct.n_v_pad;
                unsafe {
                    let is_u16 = build_nib_lut_auto(
                        w0,
                        w1,
                        w2,
                        w3,
                        scratch.lut_lo.get_unchecked_mut(nb),
                        scratch.lut_hi.get_unchecked_mut(nb),
                    );
                    *scratch.active_nibs.get_unchecked_mut(n_act) = nb as u16;
                    *scratch.active_nib_masks.get_unchecked_mut(n_act) = nib_mask;
                    *scratch.active_row_offs.get_unchecked_mut(n_act) = roff;
                    *scratch.nib_is_u16.get_unchecked_mut(nb) = is_u16;
                    if is_u16 {
                        *scratch.u16_row_offs.get_unchecked_mut(n_u16) = roff;
                        *scratch.u16_lut_idx.get_unchecked_mut(n_u16) = nb as u8;
                        n_u16 += 1;
                    } else {
                        *scratch.u8_row_offs.get_unchecked_mut(n_u8) = roff;
                        *scratch.u8_lut_idx.get_unchecked_mut(n_u8) = nb as u8;
                        n_u8 += 1;
                    }
                }
                n_act += 1;
            }
            nw_i += 1;
        }
        sum_w = s_acc;
    }

    eval_gains_pattab_split(&ct.mask_nibs, scratch, n_u8, n_u16, n_blks);

    let (top_sum, kth, top0, g_next) = extract_top_rem_bmax(
        &scratch.gains_u16,
        unsafe { scratch.active_blks.get_unchecked(..n_blks) },
        unsafe { scratch.active_blk_masks.get_unchecked(..n_blks) },
        &scratch.blk_max,
        rem,
        sum_w,
        0,
        true,
        &mut scratch.top_v,
    );
    scratch.last_kth = kth;
    if top_sum < sum_w {
        return WarmR0Result::Pruned;
    }
    let dels = prune_e_blocks::<NW>(
        &scratch.gains_u16,
        &mut scratch.active_blks,
        &mut scratch.active_blk_masks,
        &mut scratch.blk_max,
        &mut n_blks,
        &mut forb.w,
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
        g_next,
        n_act,
        n_u8,
        n_u16,
        n_blks,
        na,
        dels,
        luts_ready: true,
        max_w,
    })
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
unsafe fn init_weights_and_luts_neon<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    warm_w: Option<&[u16]>,
    w0_cold: u16,
    w_cap_hard: u16,
    scratch: &mut WGainScratch,
) -> (u64, bool, usize, usize, u16) {
    use std::arch::aarch64::*;
    let mut n_u8 = 0usize;
    let mut n_u16 = 0usize;
    let mut used_warm = false;
    let max_w: u16;
    unsafe {
        let v_w0 = vdupq_n_u16(w0_cold);
        let mut v_sum = vdupq_n_u32(0);
        let w_ptr = scratch.w_u16.as_mut_ptr();
        let lut_lo_ptr = scratch.lut_lo.as_mut_ptr();
        let lut_hi_ptr = scratch.lut_hi.as_mut_ptr();
        let u8_offs = scratch.u8_row_offs.as_mut_ptr();
        let u8_idx = scratch.u8_lut_idx.as_mut_ptr();
        let u16_offs = scratch.u16_row_offs.as_mut_ptr();
        let u16_idx = scratch.u16_lut_idx.as_mut_ptr();
        let n_v_pad = ct.n_v_pad;
        let half = ct.half;
        if let Some(ww) = warm_w {
            let ww_ptr = ww.as_ptr();
            let v_cap = vdupq_n_u16(w_cap_hard);
            let mut v_any_warm = vdupq_n_u16(0);
            let mut v_max = vdupq_n_u16(0);
            let mut nw_i = 0;
            while nw_i < NW {
                let uw = uncov.w[nw_i];
                let base_t = nw_i << 6;
                if uw == 0 {
                    let z = vdupq_n_u16(0);
                    for k in 0..8usize {
                        if base_t + (k << 3) + 8 <= 640 {
                            vst1q_u16(w_ptr.add(base_t + (k << 3)), z);
                        }
                    }
                } else {
                    for k in 0..8usize {
                        let t8 = base_t + (k << 3);
                        if t8 >= half {
                            break;
                        }
                        let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                        let vw = if ub == 0 {
                            vdupq_n_u16(0)
                        } else {
                            let um = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr());
                            let vw_raw = vandq_u16(vld1q_u16(ww_ptr.add(t8)), um);
                            v_any_warm = vorrq_u16(v_any_warm, vw_raw);
                            vandq_u16(
                                vbslq_u16(vceqzq_u16(vw_raw), v_w0, vminq_u16(vw_raw, v_cap)),
                                um,
                            )
                        };
                        vst1q_u16(w_ptr.add(t8), vw);
                        v_sum = vpadalq_u16(v_sum, vw);
                        v_max = vmaxq_u16(v_max, vw);
                        if (ub & 0x0F) != 0 {
                            let nb = (nw_i << 4) + (k << 1);
                            let roff = nb * n_v_pad;
                            let is_u16 = build_nib_lut_from_v4_neon(
                                vget_low_u16(vw),
                                &mut *lut_lo_ptr.add(nb),
                                &mut *lut_hi_ptr.add(nb),
                            );
                            if is_u16 {
                                *u16_offs.add(n_u16) = roff;
                                *u16_idx.add(n_u16) = nb as u8;
                                n_u16 += 1;
                            } else {
                                *u8_offs.add(n_u8) = roff;
                                *u8_idx.add(n_u8) = nb as u8;
                                n_u8 += 1;
                            }
                        }
                        if (ub & 0xF0) != 0 {
                            let nb = (nw_i << 4) + (k << 1) + 1;
                            let roff = nb * n_v_pad;
                            let is_u16 = build_nib_lut_from_v4_neon(
                                vget_high_u16(vw),
                                &mut *lut_lo_ptr.add(nb),
                                &mut *lut_hi_ptr.add(nb),
                            );
                            if is_u16 {
                                *u16_offs.add(n_u16) = roff;
                                *u16_idx.add(n_u16) = nb as u8;
                                n_u16 += 1;
                            } else {
                                *u8_offs.add(n_u8) = roff;
                                *u8_idx.add(n_u8) = nb as u8;
                                n_u8 += 1;
                            }
                        }
                    }
                }
                nw_i += 1;
            }
            if vmaxvq_u16(v_any_warm) != 0 {
                used_warm = true;
            }
            max_w = vmaxvq_u16(v_max);
        } else {
            max_w = w0_cold;
            let mut nw_i = 0;
            while nw_i < NW {
                let uw = uncov.w[nw_i];
                let base_t = nw_i << 6;
                if uw == 0 {
                    let z = vdupq_n_u16(0);
                    for k in 0..8usize {
                        if base_t + (k << 3) + 8 <= 640 {
                            vst1q_u16(w_ptr.add(base_t + (k << 3)), z);
                        }
                    }
                } else {
                    for k in 0..8usize {
                        let t8 = base_t + (k << 3);
                        if t8 >= half {
                            break;
                        }
                        let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                        let vw = if ub == 0 {
                            vdupq_n_u16(0)
                        } else {
                            let um = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr());
                            vandq_u16(v_w0, um)
                        };
                        vst1q_u16(w_ptr.add(t8), vw);
                        v_sum = vpadalq_u16(v_sum, vw);
                        if (ub & 0x0F) != 0 {
                            let nb = (nw_i << 4) + (k << 1);
                            let roff = nb * n_v_pad;
                            let is_u16 = build_nib_lut_from_v4_neon(
                                vget_low_u16(vw),
                                &mut *lut_lo_ptr.add(nb),
                                &mut *lut_hi_ptr.add(nb),
                            );
                            if is_u16 {
                                *u16_offs.add(n_u16) = roff;
                                *u16_idx.add(n_u16) = nb as u8;
                                n_u16 += 1;
                            } else {
                                *u8_offs.add(n_u8) = roff;
                                *u8_idx.add(n_u8) = nb as u8;
                                n_u8 += 1;
                            }
                        }
                        if (ub & 0xF0) != 0 {
                            let nb = (nw_i << 4) + (k << 1) + 1;
                            let roff = nb * n_v_pad;
                            let is_u16 = build_nib_lut_from_v4_neon(
                                vget_high_u16(vw),
                                &mut *lut_lo_ptr.add(nb),
                                &mut *lut_hi_ptr.add(nb),
                            );
                            if is_u16 {
                                *u16_offs.add(n_u16) = roff;
                                *u16_idx.add(n_u16) = nb as u8;
                                n_u16 += 1;
                            } else {
                                *u8_offs.add(n_u8) = roff;
                                *u8_idx.add(n_u8) = nb as u8;
                                n_u8 += 1;
                            }
                        }
                    }
                }
                nw_i += 1;
            }
        }
        (vaddvq_u32(v_sum) as u64, used_warm, n_u8, n_u16, max_w)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
unsafe fn update_weights_delta_from_warm_neon<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    once: &[u64; NW],
    multi: &[u64; NW],
    ge3: &[u64; NW],
    ww: &[u16],
    last_sum_w: u64,
    sh: u32,
    w_cap_hard: u16,
    prev_max_w: u16,
    scratch: &mut WGainScratch,
) -> (u64, u16, DeltaKind, usize, usize) {
    use std::arch::aarch64::*;
    let eff_prev_max = if prev_max_w > 0 { prev_max_w.min(w_cap_hard) } else { w_cap_hard };
    let d8_guaranteed = (eff_prev_max >> sh) <= 31;
    let mut n_d8 = 0usize;
    let mut n_d16 = 0usize;
    unsafe {
        let v_one = vdupq_n_u16(1);
        let v_cap = vdupq_n_u16(w_cap_hard);
        let v_neg_sh = vdupq_n_s16(-(sh as i16));
        let v_neg_sh1 = vdupq_n_s16(-((sh + 1) as i16));
        let t0 = vld1q_u8(NIB_TBL_0.as_ptr());
        let t1 = vld1q_u8(NIB_TBL_1.as_ptr());
        let t2 = vld1q_u8(NIB_TBL_2.as_ptr());
        let t3 = vld1q_u8(NIB_TBL_3.as_ptr());
        let z = vdupq_n_u16(0);
        let mut v_max = z;
        let mut v_max_d8_nib = z;
        let mut max_d8_scalar = 0u16;
        let mut v_old_sum = vdupq_n_u32(0);
        let mut v_new_sum = vdupq_n_u32(0);
        let w_ptr = scratch.w_u16.as_mut_ptr();
        let ww_ptr = ww.as_ptr();
        let d_addrs = scratch.d_row_addrs.as_mut_ptr();
        let d_luts = scratch.d_luts.as_mut_ptr();
        let mask_base = ct.mask_nibs.as_ptr() as usize;
        let n_v_pad = ct.n_v_pad;
        let half = ct.half;
        if d8_guaranteed {
            let mut nw_i = 0;
            while nw_i < NW {
                let uw = uncov.w[nw_i];
                let base_t = nw_i << 6;
                if uw == 0 {
                    for k in 0..8usize {
                        if base_t + (k << 3) + 8 <= 640 {
                            vst1q_u16(w_ptr.add(base_t + (k << 3)), z);
                        }
                    }
                } else {
                    let zw = uw & !once[nw_i];
                    let mw_bits = uw & multi[nw_i];
                    let g3w = ge3[nw_i];
                    for k in 0..8usize {
                        let t8 = base_t + (k << 3);
                        if t8 >= half {
                            break;
                        }
                        let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                        if ub == 0 {
                            vst1q_u16(w_ptr.add(t8), z);
                            continue;
                        }
                        let um = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr());
                        let vw_old = vandq_u16(vld1q_u16(ww_ptr.add(t8)), um);
                        debug_assert!(vmaxvq_u16(vw_old) <= eff_prev_max);
                        let zb = ((zw >> (k << 3)) & 0xFF) as usize;
                        let mb = ((mw_bits >> (k << 3)) & 0xFF) as usize;
                        let ch = zb | mb;
                        if ch == 0 {
                            vst1q_u16(w_ptr.add(t8), vw_old);
                            v_max = vmaxq_u16(v_max, vw_old);
                            continue;
                        }
                        let g3b = ((g3w >> (k << 3)) & 0xFF) as usize;
                        let zm = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(zb).as_ptr());
                        let mm = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(mb).as_ptr());
                        let g3m = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(g3b).as_ptr());
                        let inc = vmaxq_u16(vshlq_u16(vw_old, v_neg_sh), v_one);
                        let vw_z = vminq_u16(vaddq_u16(vw_old, inc), v_cap);
                        let d1 = vshlq_u16(vw_old, v_neg_sh1);
                        let dec = vaddq_u16(d1, vandq_u16(d1, g3m));
                        let vw_m = vmaxq_u16(vqsubq_u16(vw_old, dec), v_one);
                        let vw = vbslq_u16(zm, vw_z, vbslq_u16(mm, vw_m, vw_old));
                        vst1q_u16(w_ptr.add(t8), vw);
                        v_old_sum = vpadalq_u16(v_old_sum, vw_old);
                        v_new_sum = vpadalq_u16(v_new_sum, vw);
                        v_max = vmaxq_u16(v_max, vw);
                        let vd = vsubq_s16(vreinterpretq_s16_u16(vw), vreinterpretq_s16_u16(vw_old));
                        let abs_vd = vreinterpretq_u16_s16(vabsq_s16(vd));
                        let p2 = vpaddq_u16(abs_vd, abs_vd);
                        let p4 = vpaddq_u16(p2, p2);
                        v_max_d8_nib = vmaxq_u16(v_max_d8_nib, p4);
                        let (lut0, lut1) = build_luts_pair_8bit_neon(vreinterpretq_u16_s16(vd), t0, t1, t2, t3);
                        let nb0 = (nw_i << 4) + (k << 1);
                        *d_addrs.add(n_d8) = mask_base + nb0 * n_v_pad;
                        vst1q_u8((*d_luts.add(n_d8)).as_mut_ptr(), lut0);
                        n_d8 += ((ch & 0x0F) != 0) as usize;
                        *d_addrs.add(n_d8) = mask_base + (nb0 + 1) * n_v_pad;
                        vst1q_u8((*d_luts.add(n_d8)).as_mut_ptr(), lut1);
                        n_d8 += ((ch & 0xF0) != 0) as usize;
                    }
                }
                nw_i += 1;
            }
        } else {
            let d16_addrs = scratch.d16_row_addrs.as_mut_ptr();
            let d16_lo = scratch.d16_luts_lo.as_mut_ptr();
            let d16_hi = scratch.d16_luts_hi.as_mut_ptr();
            let mut nw_i = 0;
            while nw_i < NW {
                let uw = uncov.w[nw_i];
                let base_t = nw_i << 6;
                if uw == 0 {
                    for k in 0..8usize {
                        if base_t + (k << 3) + 8 <= 640 {
                            vst1q_u16(w_ptr.add(base_t + (k << 3)), z);
                        }
                    }
                } else {
                    let zw = uw & !once[nw_i];
                    let mw_bits = uw & multi[nw_i];
                    let g3w = ge3[nw_i];
                    for k in 0..8usize {
                        let t8 = base_t + (k << 3);
                        if t8 >= half {
                            break;
                        }
                        let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                        if ub == 0 {
                            vst1q_u16(w_ptr.add(t8), z);
                            continue;
                        }
                        let um = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr());
                        let vw_old = vandq_u16(vld1q_u16(ww_ptr.add(t8)), um);
                        let zb = ((zw >> (k << 3)) & 0xFF) as usize;
                        let mb = ((mw_bits >> (k << 3)) & 0xFF) as usize;
                        let ch = zb | mb;
                        if ch == 0 {
                            vst1q_u16(w_ptr.add(t8), vw_old);
                            v_max = vmaxq_u16(v_max, vw_old);
                            continue;
                        }
                        let g3b = ((g3w >> (k << 3)) & 0xFF) as usize;
                        let zm = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(zb).as_ptr());
                        let mm = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(mb).as_ptr());
                        let g3m = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(g3b).as_ptr());
                        let inc = vmaxq_u16(vshlq_u16(vw_old, v_neg_sh), v_one);
                        let vw_z = vminq_u16(vaddq_u16(vw_old, inc), v_cap);
                        let d1 = vshlq_u16(vw_old, v_neg_sh1);
                        let dec = vaddq_u16(d1, vandq_u16(d1, g3m));
                        let vw_m = vmaxq_u16(vqsubq_u16(vw_old, dec), v_one);
                        let vw = vbslq_u16(zm, vw_z, vbslq_u16(mm, vw_m, vw_old));
                        vst1q_u16(w_ptr.add(t8), vw);
                        v_old_sum = vpadalq_u16(v_old_sum, vw_old);
                        v_new_sum = vpadalq_u16(v_new_sum, vw);
                        v_max = vmaxq_u16(v_max, vw);
                        let vd = vsubq_s16(vreinterpretq_s16_u16(vw), vreinterpretq_s16_u16(vw_old));
                        let abs_vd = vreinterpretq_u16_s16(vabsq_s16(vd));
                        let p2 = vpaddq_u16(abs_vd, abs_vd);
                        let p4 = vpaddq_u16(p2, p2);
                        let sum_pair = vgetq_lane_u32::<0>(vreinterpretq_u32_u16(p4));
                        let nb0 = (nw_i << 4) + (k << 1);
                        if (sum_pair & 0xFF80_FF80) == 0 {
                            v_max_d8_nib = vmaxq_u16(v_max_d8_nib, p4);
                            let (lut0, lut1) = build_luts_pair_8bit_neon(vreinterpretq_u16_s16(vd), t0, t1, t2, t3);
                            *d_addrs.add(n_d8) = mask_base + nb0 * n_v_pad;
                            vst1q_u8((*d_luts.add(n_d8)).as_mut_ptr(), lut0);
                            n_d8 += ((ch & 0x0F) != 0) as usize;
                            *d_addrs.add(n_d8) = mask_base + (nb0 + 1) * n_v_pad;
                            vst1q_u8((*d_luts.add(n_d8)).as_mut_ptr(), lut1);
                            n_d8 += ((ch & 0xF0) != 0) as usize;
                        } else {
                            if (ch & 0x0F) != 0 {
                                let addr = mask_base + nb0 * n_v_pad;
                                if build_delta_lut_2way_neon(
                                    vget_low_s16(vd),
                                    (*d_luts.add(n_d8)).as_mut_ptr(),
                                    (*d16_lo.add(n_d16)).as_mut_ptr(),
                                    (*d16_hi.add(n_d16)).as_mut_ptr(),
                                ) {
                                    *d16_addrs.add(n_d16) = addr;
                                    n_d16 += 1;
                                } else {
                                    *d_addrs.add(n_d8) = addr;
                                    n_d8 += 1;
                                    max_d8_scalar = max_d8_scalar.max((sum_pair & 0xFFFF) as u16);
                                }
                            }
                            if (ch & 0xF0) != 0 {
                                let addr = mask_base + (nb0 + 1) * n_v_pad;
                                if build_delta_lut_2way_neon(
                                    vget_high_s16(vd),
                                    (*d_luts.add(n_d8)).as_mut_ptr(),
                                    (*d16_lo.add(n_d16)).as_mut_ptr(),
                                    (*d16_hi.add(n_d16)).as_mut_ptr(),
                                ) {
                                    *d16_addrs.add(n_d16) = addr;
                                    n_d16 += 1;
                                } else {
                                    *d_addrs.add(n_d8) = addr;
                                    n_d8 += 1;
                                    max_d8_scalar = max_d8_scalar.max((sum_pair >> 16) as u16);
                                }
                            }
                        }
                    }
                }
                nw_i += 1;
            }
        }
        let sum_w = (last_sum_w + vaddvq_u32(v_new_sum) as u64).wrapping_sub(vaddvq_u32(v_old_sum) as u64);
        let max_w = vmaxvq_u16(v_max);
        let max_nib = vmaxvq_u16(v_max_d8_nib).max(max_d8_scalar);
        let kind = if max_nib <= 31 {
            DeltaKind::S31
        } else if max_nib <= 63 {
            DeltaKind::S63
        } else {
            DeltaKind::D8
        };
        (sum_w, max_w, kind, n_d8, n_d16)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
unsafe fn update_weights_delta_inplace_neon<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    once: &[u64; NW],
    multi: &[u64; NW],
    ge3: &[u64; NW],
    last_sum_w: u64,
    sh: u32,
    w_cap_hard: u16,
    prev_max_w: u16,
    scratch: &mut WGainScratch,
) -> (u64, u16, DeltaKind, usize, usize) {
    use std::arch::aarch64::*;
    let eff_prev_max = if prev_max_w > 0 { prev_max_w.min(w_cap_hard) } else { w_cap_hard };
    let d8_guaranteed = (eff_prev_max >> sh) <= 31;
    let mut n_d8 = 0usize;
    let mut n_d16 = 0usize;
    unsafe {
        let v_one = vdupq_n_u16(1);
        let v_cap = vdupq_n_u16(w_cap_hard);
        let v_neg_sh = vdupq_n_s16(-(sh as i16));
        let v_neg_sh1 = vdupq_n_s16(-((sh + 1) as i16));
        let t0 = vld1q_u8(NIB_TBL_0.as_ptr());
        let t1 = vld1q_u8(NIB_TBL_1.as_ptr());
        let t2 = vld1q_u8(NIB_TBL_2.as_ptr());
        let t3 = vld1q_u8(NIB_TBL_3.as_ptr());
        let mut v_max = vdupq_n_u16(0);
        let mut v_max_d8_nib = vdupq_n_u16(0);
        let mut max_d8_scalar = 0u16;
        let mut v_old_sum = vdupq_n_u32(0);
        let mut v_new_sum = vdupq_n_u32(0);
        let w_ptr = scratch.w_u16.as_mut_ptr();
        let d_addrs = scratch.d_row_addrs.as_mut_ptr();
        let d_luts = scratch.d_luts.as_mut_ptr();
        let mask_base = ct.mask_nibs.as_ptr() as usize;
        let n_v_pad = ct.n_v_pad;
        if d8_guaranteed {
            let mut nw_i = 0;
            while nw_i < NW {
                let uw = uncov.w[nw_i];
                if uw != 0 {
                    let zw = uw & !once[nw_i];
                    let mw_bits = uw & multi[nw_i];
                    let mut ch_w = zw | mw_bits;
                    if ch_w != 0 {
                        let g3w = ge3[nw_i];
                        let base_t = nw_i << 6;
                        while ch_w != 0 {
                            let k = (ch_w.trailing_zeros() >> 3) as usize;
                            let ch = ((ch_w >> (k << 3)) & 0xFF) as usize;
                            ch_w &= !(0xFFu64 << (k << 3));
                            let t8 = base_t + (k << 3);
                            let zb = ((zw >> (k << 3)) & 0xFF) as usize;
                            let mb = ((mw_bits >> (k << 3)) & 0xFF) as usize;
                            let g3b = ((g3w >> (k << 3)) & 0xFF) as usize;
                            let vw_old = vld1q_u16(w_ptr.add(t8));
                            debug_assert!(vmaxvq_u16(vw_old) <= eff_prev_max);
                            let zm = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(zb).as_ptr());
                            let mm = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(mb).as_ptr());
                            let g3m = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(g3b).as_ptr());
                            let inc = vmaxq_u16(vshlq_u16(vw_old, v_neg_sh), v_one);
                            let vw_z = vminq_u16(vaddq_u16(vw_old, inc), v_cap);
                            let d1 = vshlq_u16(vw_old, v_neg_sh1);
                            let dec = vaddq_u16(d1, vandq_u16(d1, g3m));
                            let vw_m = vmaxq_u16(vqsubq_u16(vw_old, dec), v_one);
                            let vw = vbslq_u16(zm, vw_z, vbslq_u16(mm, vw_m, vw_old));
                            vst1q_u16(w_ptr.add(t8), vw);
                            v_old_sum = vpadalq_u16(v_old_sum, vw_old);
                            v_new_sum = vpadalq_u16(v_new_sum, vw);
                            v_max = vmaxq_u16(v_max, vw);
                            let vd = vsubq_s16(vreinterpretq_s16_u16(vw), vreinterpretq_s16_u16(vw_old));
                            let abs_vd = vreinterpretq_u16_s16(vabsq_s16(vd));
                            let p2 = vpaddq_u16(abs_vd, abs_vd);
                            let p4 = vpaddq_u16(p2, p2);
                            v_max_d8_nib = vmaxq_u16(v_max_d8_nib, p4);
                            let (lut0, lut1) = build_luts_pair_8bit_neon(vreinterpretq_u16_s16(vd), t0, t1, t2, t3);
                            let nb0 = (nw_i << 4) + (k << 1);
                            *d_addrs.add(n_d8) = mask_base + nb0 * n_v_pad;
                            vst1q_u8((*d_luts.add(n_d8)).as_mut_ptr(), lut0);
                            n_d8 += ((ch & 0x0F) != 0) as usize;
                            *d_addrs.add(n_d8) = mask_base + (nb0 + 1) * n_v_pad;
                            vst1q_u8((*d_luts.add(n_d8)).as_mut_ptr(), lut1);
                            n_d8 += ((ch & 0xF0) != 0) as usize;
                        }
                    }
                }
                nw_i += 1;
            }
        } else {
            let d16_addrs = scratch.d16_row_addrs.as_mut_ptr();
            let d16_lo = scratch.d16_luts_lo.as_mut_ptr();
            let d16_hi = scratch.d16_luts_hi.as_mut_ptr();
            let mut nw_i = 0;
            while nw_i < NW {
                let uw = uncov.w[nw_i];
                if uw != 0 {
                    let zw = uw & !once[nw_i];
                    let mw_bits = uw & multi[nw_i];
                    let mut ch_w = zw | mw_bits;
                    if ch_w != 0 {
                        let g3w = ge3[nw_i];
                        let base_t = nw_i << 6;
                        while ch_w != 0 {
                            let k = (ch_w.trailing_zeros() >> 3) as usize;
                            let ch = ((ch_w >> (k << 3)) & 0xFF) as usize;
                            ch_w &= !(0xFFu64 << (k << 3));
                            let t8 = base_t + (k << 3);
                            let zb = ((zw >> (k << 3)) & 0xFF) as usize;
                            let mb = ((mw_bits >> (k << 3)) & 0xFF) as usize;
                            let g3b = ((g3w >> (k << 3)) & 0xFF) as usize;
                            let vw_old = vld1q_u16(w_ptr.add(t8));
                            let zm = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(zb).as_ptr());
                            let mm = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(mb).as_ptr());
                            let g3m = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(g3b).as_ptr());
                            let inc = vmaxq_u16(vshlq_u16(vw_old, v_neg_sh), v_one);
                            let vw_z = vminq_u16(vaddq_u16(vw_old, inc), v_cap);
                            let d1 = vshlq_u16(vw_old, v_neg_sh1);
                            let dec = vaddq_u16(d1, vandq_u16(d1, g3m));
                            let vw_m = vmaxq_u16(vqsubq_u16(vw_old, dec), v_one);
                            let vw = vbslq_u16(zm, vw_z, vbslq_u16(mm, vw_m, vw_old));
                            vst1q_u16(w_ptr.add(t8), vw);
                            v_old_sum = vpadalq_u16(v_old_sum, vw_old);
                            v_new_sum = vpadalq_u16(v_new_sum, vw);
                            v_max = vmaxq_u16(v_max, vw);
                            let vd = vsubq_s16(vreinterpretq_s16_u16(vw), vreinterpretq_s16_u16(vw_old));
                            let abs_vd = vreinterpretq_u16_s16(vabsq_s16(vd));
                            let p2 = vpaddq_u16(abs_vd, abs_vd);
                            let p4 = vpaddq_u16(p2, p2);
                            let sum_pair = vgetq_lane_u32::<0>(vreinterpretq_u32_u16(p4));
                            let nb0 = (nw_i << 4) + (k << 1);
                            if (sum_pair & 0xFF80_FF80) == 0 {
                                v_max_d8_nib = vmaxq_u16(v_max_d8_nib, p4);
                                let (lut0, lut1) = build_luts_pair_8bit_neon(vreinterpretq_u16_s16(vd), t0, t1, t2, t3);
                                *d_addrs.add(n_d8) = mask_base + nb0 * n_v_pad;
                                vst1q_u8((*d_luts.add(n_d8)).as_mut_ptr(), lut0);
                                n_d8 += ((ch & 0x0F) != 0) as usize;
                                *d_addrs.add(n_d8) = mask_base + (nb0 + 1) * n_v_pad;
                                vst1q_u8((*d_luts.add(n_d8)).as_mut_ptr(), lut1);
                                n_d8 += ((ch & 0xF0) != 0) as usize;
                            } else {
                                if (ch & 0x0F) != 0 {
                                    let addr = mask_base + nb0 * n_v_pad;
                                    if build_delta_lut_2way_neon(
                                        vget_low_s16(vd),
                                        (*d_luts.add(n_d8)).as_mut_ptr(),
                                        (*d16_lo.add(n_d16)).as_mut_ptr(),
                                        (*d16_hi.add(n_d16)).as_mut_ptr(),
                                    ) {
                                        *d16_addrs.add(n_d16) = addr;
                                        n_d16 += 1;
                                    } else {
                                        *d_addrs.add(n_d8) = addr;
                                        n_d8 += 1;
                                        max_d8_scalar = max_d8_scalar.max((sum_pair & 0xFFFF) as u16);
                                    }
                                }
                                if (ch & 0xF0) != 0 {
                                    let addr = mask_base + (nb0 + 1) * n_v_pad;
                                    if build_delta_lut_2way_neon(
                                        vget_high_s16(vd),
                                        (*d_luts.add(n_d8)).as_mut_ptr(),
                                        (*d16_lo.add(n_d16)).as_mut_ptr(),
                                        (*d16_hi.add(n_d16)).as_mut_ptr(),
                                    ) {
                                        *d16_addrs.add(n_d16) = addr;
                                        n_d16 += 1;
                                    } else {
                                        *d_addrs.add(n_d8) = addr;
                                        n_d8 += 1;
                                        max_d8_scalar = max_d8_scalar.max((sum_pair >> 16) as u16);
                                    }
                                }
                            }
                        }
                    }
                }
                nw_i += 1;
            }
        }
        let sum_w = (last_sum_w + vaddvq_u32(v_new_sum) as u64).wrapping_sub(vaddvq_u32(v_old_sum) as u64);
        let max_w = vmaxvq_u16(v_max);
        let max_nib = vmaxvq_u16(v_max_d8_nib).max(max_d8_scalar);
        let kind = if max_nib <= 31 {
            DeltaKind::S31
        } else if max_nib <= 63 {
            DeltaKind::S63
        } else {
            DeltaKind::D8
        };
        (sum_w, max_w, kind, n_d8, n_d16)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
unsafe fn rescale_weights_and_luts_neon<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    scratch: &mut WGainScratch,
) -> (u64, usize, usize) {
    use std::arch::aarch64::*;
    let mut n_u8 = 0usize;
    let mut n_u16 = 0usize;
    unsafe {
        let v_one = vdupq_n_u16(1);
        let mut v_sum2 = vdupq_n_u32(0);
        let w_ptr = scratch.w_u16.as_mut_ptr();
        let lut_lo_ptr = scratch.lut_lo.as_mut_ptr();
        let lut_hi_ptr = scratch.lut_hi.as_mut_ptr();
        let u8_offs = scratch.u8_row_offs.as_mut_ptr();
        let u8_idx = scratch.u8_lut_idx.as_mut_ptr();
        let u16_offs = scratch.u16_row_offs.as_mut_ptr();
        let u16_idx = scratch.u16_lut_idx.as_mut_ptr();
        let n_v_pad = ct.n_v_pad;
        let mut nw2 = 0;
        while nw2 < NW {
            let uw = uncov.w[nw2];
            if uw != 0 {
                let base_t = nw2 << 6;
                for k in 0..8usize {
                    let ub = ((uw >> (k << 3)) & 0xFF) as usize;
                    if ub == 0 {
                        continue;
                    }
                    let t8 = base_t + (k << 3);
                    let um = vld1q_u16(BYTE_TO_U16_MASK.get_unchecked(ub).as_ptr());
                    let vw = vandq_u16(vmaxq_u16(vshrq_n_u16::<1>(vld1q_u16(w_ptr.add(t8))), v_one), um);
                    vst1q_u16(w_ptr.add(t8), vw);
                    v_sum2 = vpadalq_u16(v_sum2, vw);
                    if (ub & 0x0F) != 0 {
                        let nb = (nw2 << 4) + (k << 1);
                        let roff = nb * n_v_pad;
                        let is_u16 = build_nib_lut_from_v4_neon(
                            vget_low_u16(vw),
                            &mut *lut_lo_ptr.add(nb),
                            &mut *lut_hi_ptr.add(nb),
                        );
                        if is_u16 {
                            *u16_offs.add(n_u16) = roff;
                            *u16_idx.add(n_u16) = nb as u8;
                            n_u16 += 1;
                        } else {
                            *u8_offs.add(n_u8) = roff;
                            *u8_idx.add(n_u8) = nb as u8;
                            n_u8 += 1;
                        }
                    }
                    if (ub & 0xF0) != 0 {
                        let nb = (nw2 << 4) + (k << 1) + 1;
                        let roff = nb * n_v_pad;
                        let is_u16 = build_nib_lut_from_v4_neon(
                            vget_high_u16(vw),
                            &mut *lut_lo_ptr.add(nb),
                            &mut *lut_hi_ptr.add(nb),
                        );
                        if is_u16 {
                            *u16_offs.add(n_u16) = roff;
                            *u16_idx.add(n_u16) = nb as u8;
                            n_u16 += 1;
                        } else {
                            *u8_offs.add(n_u8) = roff;
                            *u8_idx.add(n_u8) = nb as u8;
                            n_u8 += 1;
                        }
                    }
                }
            }
            nw2 += 1;
        }
        (vaddvq_u32(v_sum2) as u64, n_u8, n_u16)
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn hw_weighted_check_pattab<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    allowed_full: &BitSet,
    rem: usize,
    na: &mut usize,
    total_deletions: &mut u32,
    rounds: u32,
    last_sum_w: u64,
    last_top_sum: &mut u64,
    scratch: &mut WGainScratch,
) -> Option<WGainStats> {
    let slack = *last_top_sum - last_sum_w;
    if *na > 64 || slack > scratch.top[0] {
        return None;
    }
    let m = *na;
    let mut sorted = [(0u64, 0u16); 64];
    let mut si = 0usize;
    for wi in 0..NW {
        let mut bits = allowed_full.w[wi] & !forb.w[wi];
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
        return Some(WGainStats {
            pruned: true,
            hw_pruned: true,
            deletions: *total_deletions,
            rounds,
            sum_w: last_sum_w,
            top_sum: *last_top_sum,
        });
    }
    if feas_i > 0 {
        scratch.last_n_blks = 0;
        for &(_, vk16) in &sorted[..feas_i] {
            let vk = vk16 as usize;
            if !forb.test(vk) {
                forb.set(vk);
                *total_deletions += 1;
                *na -= 1;
            }
        }
        if *na < rem {
            return Some(WGainStats {
                pruned: true,
                hw_pruned: true,
                deletions: *total_deletions,
                rounds,
                sum_w: last_sum_w,
                top_sum: *last_top_sum,
            });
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
        *last_top_sum = scratch.top[..rem].iter().sum();
        scratch.last_g_next = u16::MAX;
        if *last_top_sum < last_sum_w {
            return Some(WGainStats {
                pruned: true,
                hw_pruned: true,
                deletions: *total_deletions,
                rounds,
                sum_w: last_sum_w,
                top_sum: *last_top_sum,
            });
        }
    }
    None
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn ovlcore_finish_pattab<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    orig_forb: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    allowed_full: &BitSet,
    rem: usize,
    total_deletions: &mut u32,
    rounds: u32,
    last_sum_w: u64,
    last_top_sum: u64,
    deg: &mut [u16],
    scratch: &mut WGainScratch,
) -> Option<WGainStats> {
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
        let mut bits = allowed_full.w[wi] & !forb.w[wi];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            a_arr[ai] = ((wi << 6) + b) as u16;
            ai += 1;
        }
    }
    let newly_forb = forb.and_not(orig_forb);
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
    if odels > 0 {
        scratch.last_n_blks = 0;
    }
    *total_deletions += odels;
    if opruned {
        return Some(WGainStats {
            pruned: true,
            hw_pruned: true,
            deletions: *total_deletions,
            rounds,
            sum_w: last_sum_w,
            top_sum: last_top_sum,
        });
    }
    None
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn b2_disjoint_cut_pattab<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    forb: &SmallBitSet<NW>,
    allowed_full: &BitSet,
    rem: usize,
    sum_w: u64,
    top_sum: u64,
    scratch: &WGainScratch,
) -> bool {
    if rem < 2 || sum_w == 0 || top_sum < sum_w {
        return false;
    }
    let gains = &scratch.gains_u16;
    let mut once = [0u64; NW];
    let mut g_min1 = u16::MAX;
    let mut g_min2 = u16::MAX;
    for r_idx in 0..rem {
        let tv = unsafe { *scratch.top_v.get_unchecked(r_idx) } as usize;
        let gv = if tv > 0 {
            let mv = &unsafe { ct.masks.get_unchecked(tv) }.w;
            let mut mw = 0;
            while mw < NW {
                once[mw] |= mv[mw];
                mw += 1;
            }
            unsafe { *gains.get_unchecked(tv) }
        } else {
            0
        };
        if gv <= g_min1 {
            g_min2 = g_min1;
            g_min1 = gv;
        } else if gv < g_min2 {
            g_min2 = gv;
        }
    }
    let top_rem_m2 = top_sum.saturating_sub((g_min1 as u64) + (g_min2 as u64));
    let mut avail_w = [0u64; NW];
    let mut wi = 0;
    while wi < NW {
        avail_w[wi] = allowed_full.w[wi] & !forb.w[wi];
        wi += 1;
    }
    const CAP: usize = 12;
    let mut cand_m = [0u16; CAP];
    let mut cand_cov = [[0u64; NW]; CAP];
    let mut n_cand = 0usize;
    let mut nw_i = 0;
    while nw_i < NW {
        let mut zw = uncov.w[nw_i] & !once[nw_i];
        while zw != 0 {
            let b = zw.trailing_zeros() as usize;
            zw &= zw - 1;
            let t = (nw_i << 6) + b;
            let cov_bits = &unsafe { ct.coverer_bits.get_unchecked(t) }.w;
            let mut ct_w = [0u64; NW];
            let mut any = 0u64;
            let mut m_t = 0u16;
            let mut k = 0;
            while k < NW {
                let mut bits = avail_w[k] & cov_bits[k];
                ct_w[k] = bits;
                any |= bits;
                while bits != 0 {
                    let bit = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let v = (k << 6) + bit;
                    let gv = unsafe { *gains.get_unchecked(v) };
                    if gv > m_t {
                        m_t = gv;
                    }
                }
                k += 1;
            }
            if any == 0 {
                return true;
            }
            if n_cand < CAP {
                let mut pos = n_cand;
                while pos > 0 && cand_m[pos - 1] > m_t {
                    cand_m[pos] = cand_m[pos - 1];
                    cand_cov[pos] = cand_cov[pos - 1];
                    pos -= 1;
                }
                cand_m[pos] = m_t;
                cand_cov[pos] = ct_w;
                n_cand += 1;
            } else if m_t < cand_m[CAP - 1] {
                let mut pos = CAP - 1;
                while pos > 0 && cand_m[pos - 1] > m_t {
                    cand_m[pos] = cand_m[pos - 1];
                    cand_cov[pos] = cand_cov[pos - 1];
                    pos -= 1;
                }
                cand_m[pos] = m_t;
                cand_cov[pos] = ct_w;
            }
        }
        nw_i += 1;
    }
    for i in 0..n_cand {
        let mi = cand_m[i] as u64;
        if mi + mi + top_rem_m2 >= sum_w {
            break;
        }
        for j in (i + 1)..n_cand {
            let mj = cand_m[j] as u64;
            if mi + mj + top_rem_m2 >= sum_w {
                break;
            }
            let mut inter = 0u64;
            let mut k = 0;
            while k < NW {
                inter |= cand_cov[i][k] & cand_cov[j][k];
                k += 1;
            }
            if inter == 0 {
                return true;
            }
        }
    }
    false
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
    warm_is_private: bool,
    need_final_top_v: bool,
    prefer_s6_steal_step: bool,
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
            sum_w: 0,
            top_sum: 0,
        };
    }

    assert!(NW <= 10);
    let orig_forb = if use_ovlcore { Some(*forb) } else { None };
    let mut na = 0usize;
    let mut n_blks = 0usize;
    if let Some(pre) = pre_r0 {
        na = pre.na;
        n_blks = pre.n_blks;
    } else {
        let mut w_i = 0;
        while w_i < NW {
            let avail = allowed_full.w[w_i] & !forb.w[w_i];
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
    }

    if na < rem {
        return WGainStats {
            pruned: true,
            hw_pruned: false,
            deletions: 0,
            rounds: 1,
            sum_w: 0,
            top_sum: 0,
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
    static C1_WGAIN_ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let c1_wgain = *C1_WGAIN_ON.get_or_init(|| {
        std::env::var("LR_C1_WGAIN")
            .map(|v| v != "0" && !v.is_empty())
            .unwrap_or(false)
    });
    let w0_cold: u16 = if u8_mode {
        24u16.min(w_rescale_thresh)
    } else if tight255_mode {
        48u16.min(w_rescale_thresh)
    } else if c1_wgain {
        256u16.min(w_rescale_thresh)
    } else {
        64u16.min(w_rescale_thresh)
    };
    let max_sh = if u8_mode { 3u32 } else { 4u32 };
    let base_max_rounds = if max_rounds == 0 { 4 } else { max_rounds.clamp(1, 32) };
    let raw_adaptive = WGAIN_ADAPTIVE.load(Ordering::Relaxed);
    let adaptive_mode = if raw_adaptive > 0 {
        raw_adaptive
    } else if max_rounds == 0 {
        1
    } else if prefer_s6_steal_step {
        #[cfg(feature = "cuda")]
        {
            static C3_STEAL_ADAPT: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
            *C3_STEAL_ADAPT.get_or_init(|| {
                std::env::var("LR_C3_STEAL_ADAPT")
                    .ok()
                    .and_then(|v| v.parse::<u8>().ok())
                    .unwrap_or(2)
            })
        }
        #[cfg(not(feature = "cuda"))]
        {
            0
        }
    } else {
        0
    };
    let eff_max_rounds = if adaptive_mode == 1 {
        match rem {
            0..=2 => 4,
            3 => 6,
            4 => 8,
            5..=6 => 10,
            7..=8 => 14,
            _ => 20,
        }
    } else if adaptive_mode == 2 {
        match rem {
            0..=2 => 3,
            3 => 5,
            4 => 7,
            5..=6 => 9,
            7..=8 => 12,
            _ => 16,
        }
    } else if adaptive_mode == 3 {
        match rem {
            0..=2 => 3,
            3 => 5,
            4 => 8,
            5..=6 => 11,
            7..=8 => 16,
            _ => 24,
        }
    } else if fast_exit >= 2 {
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
    let raw_step_mode = WGAIN_STEP_MODE.load(Ordering::Relaxed);
    let step_mode = if prefer_s6_steal_step && raw_step_mode == 1 {
        7
    } else {
        raw_step_mode
    };
    let dead_chk = WGAIN_DEAD_CHK.load(Ordering::Relaxed);
    let b2_mode = WGAIN_B2.load(Ordering::Relaxed);
    let ext_extra: u32 = match step_mode {
        4 | 5 => 5,
        6 => 4,
        _ => 0,
    };
    let max_possible_rounds = (eff_max_rounds + ext_extra).min(32);
    let mut cur_max_rounds = eff_max_rounds;

    let mut total_deletions = 0u32;
    let mut rounds = 0u32;
    let mut last_sum_w = 0u64;
    let mut last_top_sum = 0u64;
    let mut n_u8 = 0usize;
    let mut n_u16 = 0usize;
    let mut prev_kth = 0u16;
    let mut best_gap = u64::MAX;
    let mut stall_cnt = 0u32;
    let mut start_round = 0u32;
    let mut reset_cold_next = false;
    let mut reset_done = false;
    let mut used_warm_r0 = false;
    let mut w_u16_ready = false;
    let mut gains_valid = false;
    let mut prev_round_del = 0u32;
    let mut cur_max_w: u16 = 0;

    if let Some(pre) = pre_r0 {
        rounds = 1;
        last_sum_w = pre.sum_w;
        last_top_sum = pre.top_sum;
        cur_max_w = pre.max_w;
        scratch.top[0] = pre.top0;
        scratch.last_g_next = pre.g_next;
        scratch.last_kth = pre.kth as u16;
        prev_kth = pre.kth as u16;
        prev_round_del = pre.dels;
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
        if pre.luts_ready {
            n_u8 = pre.n_u8;
            n_u16 = pre.n_u16;
            w_u16_ready = true;
        }
        gains_valid = !reset_cold_next;
    }

    let mut round = start_round;
    while round < cur_max_rounds {
        rounds = round + 1;
        let sum_w: u64;
        let mut use_delta_eval = false;
        let mut delta_kind = DeltaKind::Mixed;
        let mut n_d8 = 0usize;
        let mut n_d16 = 0usize;

        if reset_cold_next {
            reset_cold_next = false;
            w_u16_ready = true;
            prev_kth = 0;
            #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
            {
                let (sw, _, u8c, u16c, mw) = unsafe {
                    init_weights_and_luts_neon::<NW>(ct, uncov, None, w0_cold, w_cap_hard, scratch)
                };
                sum_w = sw;
                n_u8 = u8c;
                n_u16 = u16c;
                cur_max_w = mw;
            }
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            {
                let (sw, _, u8c, u16c, mw) = unsafe {
                    wgain_avx2::init_weights_and_luts_avx2::<NW>(ct, uncov, None, w0_cold, w_cap_hard, scratch)
                };
                sum_w = sw;
                n_u8 = u8c;
                n_u16 = u16c;
                cur_max_w = mw;
            }
            #[cfg(not(any(
                all(target_arch = "aarch64", target_endian = "little"),
                all(target_arch = "x86_64", target_feature = "avx2")
            )))]
            {
                #[cfg(target_arch = "x86_64")]
                let avx2_res = if std::arch::is_x86_feature_detected!("avx2") {
                    Some(unsafe {
                        wgain_avx2::init_weights_and_luts_avx2::<NW>(ct, uncov, None, w0_cold, w_cap_hard, scratch)
                    })
                } else {
                    None
                };
                #[cfg(not(target_arch = "x86_64"))]
                let avx2_res: Option<(u64, bool, usize, usize, u16)> = None;
                if let Some((sw, _, u8c, u16c, mw)) = avx2_res {
                    sum_w = sw;
                    n_u8 = u8c;
                    n_u16 = u16c;
                    cur_max_w = mw;
                } else {
                    let mut sw = 0u64;
                    n_u8 = 0;
                    n_u16 = 0;
                    cur_max_w = w0_cold;
                    let mut nw_i = 0;
                    while nw_i < NW {
                        let mut uw = uncov.w[nw_i];
                        while uw != 0 {
                            let s = (uw.trailing_zeros() >> 2) as usize;
                            let nib_mask = ((uw >> (s << 2)) & 0xF) as u8;
                            uw &= !(0xFu64 << (s << 2));
                            let nb = (nw_i << 4) + s;
                            let t0 = (nw_i << 6) + (s << 2);
                            let w0 = if (nib_mask & 1) != 0 { scratch.w_u16[t0] = w0_cold; w0_cold } else { 0 };
                            let w1 = if (nib_mask & 2) != 0 { scratch.w_u16[t0 + 1] = w0_cold; w0_cold } else { 0 };
                            let w2 = if (nib_mask & 4) != 0 { scratch.w_u16[t0 + 2] = w0_cold; w0_cold } else { 0 };
                            let w3 = if (nib_mask & 8) != 0 { scratch.w_u16[t0 + 3] = w0_cold; w0_cold } else { 0 };
                            sw += (w0 + w1 + w2 + w3) as u64;
                            let roff = nb * ct.n_v_pad;
                            let is_u16 = build_nib_lut_auto(w0, w1, w2, w3, &mut scratch.lut_lo[nb], &mut scratch.lut_hi[nb]);
                            if is_u16 {
                                scratch.u16_row_offs[n_u16] = roff;
                                scratch.u16_lut_idx[n_u16] = nb as u8;
                                n_u16 += 1;
                            } else {
                                scratch.u8_row_offs[n_u8] = roff;
                                scratch.u8_lut_idx[n_u8] = nb as u8;
                                n_u8 += 1;
                            }
                        }
                        nw_i += 1;
                    }
                    sum_w = sw;
                }
            }
        } else if round == 0 {
            w_u16_ready = true;
            #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
            {
                let (sw, uw_flag, u8c, u16c, mw) = unsafe {
                    init_weights_and_luts_neon::<NW>(ct, uncov, warm_w_u16.as_deref(), w0_cold, w_cap_hard, scratch)
                };
                sum_w = sw;
                if uw_flag {
                    used_warm_r0 = true;
                }
                n_u8 = u8c;
                n_u16 = u16c;
                cur_max_w = mw;
            }
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            {
                let (sw, uw_flag, u8c, u16c, mw) = unsafe {
                    wgain_avx2::init_weights_and_luts_avx2::<NW>(ct, uncov, warm_w_u16.as_deref(), w0_cold, w_cap_hard, scratch)
                };
                sum_w = sw;
                if uw_flag {
                    used_warm_r0 = true;
                }
                n_u8 = u8c;
                n_u16 = u16c;
                cur_max_w = mw;
            }
            #[cfg(not(any(
                all(target_arch = "aarch64", target_endian = "little"),
                all(target_arch = "x86_64", target_feature = "avx2")
            )))]
            {
                #[cfg(target_arch = "x86_64")]
                let avx2_res = if std::arch::is_x86_feature_detected!("avx2") {
                    Some(unsafe {
                        wgain_avx2::init_weights_and_luts_avx2::<NW>(ct, uncov, warm_w_u16.as_deref(), w0_cold, w_cap_hard, scratch)
                    })
                } else {
                    None
                };
                #[cfg(not(target_arch = "x86_64"))]
                let avx2_res: Option<(u64, bool, usize, usize, u16)> = None;
                if let Some((sw, uw_flag, u8c, u16c, mw)) = avx2_res {
                    sum_w = sw;
                    if uw_flag {
                        used_warm_r0 = true;
                    }
                    n_u8 = u8c;
                    n_u16 = u16c;
                    cur_max_w = mw;
                } else {
                    let mut sw = 0u64;
                    let mut mw_acc = 0u16;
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
                                    mw_acc = mw_acc.max(wt);
                                    wt
                                } else {
                                    0
                                };
                                let w1 = if (nib_mask & 2) != 0 {
                                    let wv = unsafe { *ww.get_unchecked(t0 + 1) };
                                    let wt = if wv > 0 { used_warm_r0 = true; wv.clamp(1, w_cap_hard) } else { w0_cold };
                                    unsafe { *scratch.w_u16.get_unchecked_mut(t0 + 1) = wt };
                                    mw_acc = mw_acc.max(wt);
                                    wt
                                } else {
                                    0
                                };
                                let w2 = if (nib_mask & 4) != 0 {
                                    let wv = unsafe { *ww.get_unchecked(t0 + 2) };
                                    let wt = if wv > 0 { used_warm_r0 = true; wv.clamp(1, w_cap_hard) } else { w0_cold };
                                    unsafe { *scratch.w_u16.get_unchecked_mut(t0 + 2) = wt };
                                    mw_acc = mw_acc.max(wt);
                                    wt
                                } else {
                                    0
                                };
                                let w3 = if (nib_mask & 8) != 0 {
                                    let wv = unsafe { *ww.get_unchecked(t0 + 3) };
                                    let wt = if wv > 0 { used_warm_r0 = true; wv.clamp(1, w_cap_hard) } else { w0_cold };
                                    unsafe { *scratch.w_u16.get_unchecked_mut(t0 + 3) = wt };
                                    mw_acc = mw_acc.max(wt);
                                    wt
                                } else {
                                    0
                                };
                                sw += (w0 + w1 + w2 + w3) as u64;
                                let roff = nb * ct.n_v_pad;
                                let is_u16 = build_nib_lut_auto(w0, w1, w2, w3, &mut scratch.lut_lo[nb], &mut scratch.lut_hi[nb]);
                                if is_u16 {
                                    scratch.u16_row_offs[n_u16] = roff;
                                    scratch.u16_lut_idx[n_u16] = nb as u8;
                                    n_u16 += 1;
                                } else {
                                    scratch.u8_row_offs[n_u8] = roff;
                                    scratch.u8_lut_idx[n_u8] = nb as u8;
                                    n_u8 += 1;
                                }
                            }
                            nw_i += 1;
                        }
                        cur_max_w = mw_acc;
                    } else {
                        cur_max_w = w0_cold;
                        while nw_i < NW {
                            let mut uw = uncov.w[nw_i];
                            while uw != 0 {
                                let s = (uw.trailing_zeros() >> 2) as usize;
                                let nib_mask = ((uw >> (s << 2)) & 0xF) as u8;
                                uw &= !(0xFu64 << (s << 2));
                                let nb = (nw_i << 4) + s;
                                let t0 = (nw_i << 6) + (s << 2);
                                let w0 = if (nib_mask & 1) != 0 { scratch.w_u16[t0] = w0_cold; w0_cold } else { 0 };
                                let w1 = if (nib_mask & 2) != 0 { scratch.w_u16[t0 + 1] = w0_cold; w0_cold } else { 0 };
                                let w2 = if (nib_mask & 4) != 0 { scratch.w_u16[t0 + 2] = w0_cold; w0_cold } else { 0 };
                                let w3 = if (nib_mask & 8) != 0 { scratch.w_u16[t0 + 3] = w0_cold; w0_cold } else { 0 };
                                sw += (w0 + w1 + w2 + w3) as u64;
                                let roff = nb * ct.n_v_pad;
                                let is_u16 = build_nib_lut_auto(w0, w1, w2, w3, &mut scratch.lut_lo[nb], &mut scratch.lut_hi[nb]);
                                if is_u16 {
                                    scratch.u16_row_offs[n_u16] = roff;
                                    scratch.u16_lut_idx[n_u16] = nb as u8;
                                    n_u16 += 1;
                                } else {
                                    scratch.u8_row_offs[n_u8] = roff;
                                    scratch.u8_lut_idx[n_u8] = nb as u8;
                                    n_u8 += 1;
                                }
                            }
                            nw_i += 1;
                        }
                    }
                    sum_w = sw;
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
            if dead_chk > 0 && prev_round_del > 0 {
                let mut avail_w = [0u64; NW];
                let mut wi = 0;
                while wi < NW {
                    avail_w[wi] = allowed_full.w[wi] & !forb.w[wi];
                    wi += 1;
                }
                let mut hit_unit = false;
                let mut nw_i = 0;
                while nw_i < NW {
                    let mut zw = uncov.w[nw_i] & !once[nw_i];
                    while zw != 0 {
                        let b = zw.trailing_zeros() as usize;
                        zw &= zw - 1;
                        let t = (nw_i << 6) + b;
                        let cov_bits = &unsafe { ct.coverer_bits.get_unchecked(t) }.w;
                        if dead_chk == 1 {
                            let mut any = 0u64;
                            let mut k = 0;
                            while k < NW {
                                any |= avail_w[k] & cov_bits[k];
                                k += 1;
                            }
                            if any == 0 {
                                scratch.last_n_blks = n_blks;
                                scratch.last_max_w = cur_max_w;
                                return WGainStats {
                                    pruned: true,
                                    hw_pruned: false,
                                    deletions: total_deletions,
                                    rounds,
                                    sum_w: last_sum_w,
                                    top_sum: last_top_sum,
                                };
                            }
                        } else {
                            let mut cnt = 0u32;
                            let mut k = 0;
                            while k < NW {
                                cnt += (avail_w[k] & cov_bits[k]).count_ones();
                                if cnt >= 2 {
                                    break;
                                }
                                k += 1;
                            }
                            if cnt == 0 {
                                scratch.last_n_blks = n_blks;
                                scratch.last_max_w = cur_max_w;
                                return WGainStats {
                                    pruned: true,
                                    hw_pruned: false,
                                    deletions: total_deletions,
                                    rounds,
                                    sum_w: last_sum_w,
                                    top_sum: last_top_sum,
                                };
                            }
                            if cnt == 1 {
                                hit_unit = true;
                            }
                        }
                    }
                    nw_i += 1;
                }
                if hit_unit {
                    break;
                }
            }
            let base_sh = if step_mode == 2 && used_warm_r0 {
                2 + (round >> 1)
            } else if step_mode == 7 {
                2 + (round >> 2)
            } else {
                1 + (round >> 1)
            };
            let sh = if step_mode == 3 || step_mode == 4 || step_mode == 6 {
                let eff_max_sh = if u8_mode { 3u32 } else { 5u32 };
                if best_gap < 24 {
                    (base_sh + 2).min(eff_max_sh)
                } else if best_gap < 80 {
                    (base_sh + 1).min(eff_max_sh)
                } else {
                    base_sh.min(max_sh)
                }
            } else if step_mode == 7 && c1_wgain && !u8_mode {
                let bonus = (if best_gap < 64 { 1u32 } else { 0u32 })
                    + (if best_gap < 20 { 1u32 } else { 0u32 });
                (base_sh + bonus).min(6u32)
            } else if step_mode >= 1 && best_gap < 64 {
                (base_sh + 1).min(max_sh)
            } else {
                base_sh.min(max_sh)
            };
            #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
            {
                let (sw, max_w, dk, cd8, cd16) = if !w_u16_ready {
                    let ww = warm_w_u16.as_deref().expect("delta pre_r0 requires warm_w_u16");
                    w_u16_ready = true;
                    let res = unsafe {
                        update_weights_delta_from_warm_neon::<NW>(
                            ct, uncov, &once, &multi, &ge3, ww, last_sum_w, sh, w_cap_hard, cur_max_w, scratch,
                        )
                    };
                    cur_max_w = res.1;
                    res
                } else {
                    let res = unsafe {
                        update_weights_delta_inplace_neon::<NW>(
                            ct, uncov, &once, &multi, &ge3, last_sum_w, sh, w_cap_hard, cur_max_w, scratch,
                        )
                    };
                    cur_max_w = cur_max_w.max(res.1);
                    res
                };
                if max_w > w_rescale_thresh {
                    prev_kth >>= 1;
                    let (sw2, u8c, u16c) = unsafe { rescale_weights_and_luts_neon::<NW>(ct, uncov, scratch) };
                    sum_w = sw2;
                    n_u8 = u8c;
                    n_u16 = u16c;
                    cur_max_w = (cur_max_w >> 1).max(1);
                    use_delta_eval = false;
                } else {
                    sum_w = sw;
                    delta_kind = dk;
                    n_d8 = cd8;
                    n_d16 = cd16;
                    use_delta_eval = gains_valid;
                }
            }
            #[cfg(target_arch = "x86_64")]
            {
                #[cfg(target_feature = "avx2")]
                let use_avx2 = true;
                #[cfg(not(target_feature = "avx2"))]
                let use_avx2 = std::arch::is_x86_feature_detected!("avx2");
                if use_avx2 {
                    let (sw, max_w, dk, cd8, cd16) = if !w_u16_ready {
                        let ww = warm_w_u16.as_deref().expect("delta pre_r0 requires warm_w_u16");
                        w_u16_ready = true;
                        let res = unsafe {
                            wgain_avx2::update_weights_delta_from_warm_avx2::<NW>(
                                ct, uncov, &once, &multi, &ge3, ww, last_sum_w, sh, w_cap_hard, cur_max_w, scratch,
                            )
                        };
                        cur_max_w = res.1;
                        res
                    } else {
                        let res = unsafe {
                            wgain_avx2::update_weights_delta_inplace_avx2::<NW>(
                                ct, uncov, &once, &multi, &ge3, last_sum_w, sh, w_cap_hard, cur_max_w, scratch,
                            )
                        };
                        cur_max_w = cur_max_w.max(res.1);
                        res
                    };
                    if max_w > w_rescale_thresh {
                        prev_kth >>= 1;
                        let (sw2, u8c, u16c) = unsafe {
                            wgain_avx2::rescale_weights_and_luts_avx2::<NW>(ct, uncov, scratch)
                        };
                        sum_w = sw2;
                        n_u8 = u8c;
                        n_u16 = u16c;
                        cur_max_w = (cur_max_w >> 1).max(1);
                        use_delta_eval = false;
                    } else {
                        sum_w = sw;
                        delta_kind = dk;
                        n_d8 = cd8;
                        n_d16 = cd16;
                        use_delta_eval = gains_valid;
                    }
                } else {
                    if !w_u16_ready {
                        let ww = warm_w_u16.as_deref().expect("delta pre_r0 requires warm_w_u16");
                        for t in 0..ct.half {
                            scratch.w_u16[t] = if uncov.test(t) { ww[t] } else { 0 };
                        }
                        w_u16_ready = true;
                    }
                    let mask_base = ct.mask_nibs.as_ptr() as usize;
                    let mut sw = last_sum_w;
                    let mut max_w = 0u16;
                    let mut mw = 0;
                    while mw < NW {
                        let uw = uncov.w[mw];
                        if uw != 0 {
                            let zw = uw & !once[mw];
                            let mw_bits = uw & multi[mw];
                            let mut ch_w = zw | mw_bits;
                            let g3 = ge3[mw];
                            let base = mw << 6;
                            while ch_w != 0 {
                                let s = (ch_w.trailing_zeros() >> 2) as usize;
                                ch_w &= !(0xFu64 << (s << 2));
                                let nb = (mw << 4) + s;
                                let t0 = base + (s << 2);
                                let mut d = [0i16; 4];
                                for lane in 0..4usize {
                                    let t = t0 + lane;
                                    let bit = (s << 2) + lane;
                                    if ((uw >> bit) & 1) != 0 {
                                        let old_wt = unsafe { *scratch.w_u16.get_unchecked(t) };
                                        let new_wt = if ((zw >> bit) & 1) != 0 {
                                            (old_wt + (old_wt >> sh).max(1)).min(w_cap_hard)
                                        } else if ((mw_bits >> bit) & 1) != 0 {
                                            let mult = 1 + (((g3 >> bit) & 1) as u32);
                                            let dec = (((old_wt as u32) >> (sh + 1)) * mult)
                                                .min((old_wt as u32).saturating_sub(1));
                                            (old_wt as u32 - dec) as u16
                                        } else {
                                            old_wt
                                        };
                                        unsafe { *scratch.w_u16.get_unchecked_mut(t) = new_wt };
                                        d[lane] = (new_wt as i16) - (old_wt as i16);
                                        sw = (sw as i64 + d[lane] as i64) as u64;
                                        if new_wt > max_w {
                                            max_w = new_wt;
                                        }
                                    }
                                }
                                if d[0] != 0 || d[1] != 0 || d[2] != 0 || d[3] != 0 {
                                    let addr = mask_base + nb * ct.n_v_pad;
                                    let mut lo_tmp = [0u8; 16];
                                    let mut hi_tmp = [0u8; 16];
                                    let k = build_delta_lut_scalar(d[0], d[1], d[2], d[3], &mut lo_tmp, &mut hi_tmp);
                                    if k <= 2 {
                                        scratch.d_row_addrs[n_d8] = addr;
                                        scratch.d_luts[n_d8] = lo_tmp;
                                        n_d8 += 1;
                                    } else {
                                        scratch.d16_row_addrs[n_d16] = addr;
                                        scratch.d16_luts_lo[n_d16] = lo_tmp;
                                        scratch.d16_luts_hi[n_d16] = hi_tmp;
                                        n_d16 += 1;
                                    }
                                }
                            }
                        }
                        mw += 1;
                    }
                    cur_max_w = cur_max_w.max(max_w);
                    if max_w > w_rescale_thresh {
                        prev_kth >>= 1;
                        let mut sw2 = 0u64;
                        n_u8 = 0;
                        n_u16 = 0;
                        let mut nw2 = 0;
                        while nw2 < NW {
                            let mut uw = uncov.w[nw2];
                            while uw != 0 {
                                let s = (uw.trailing_zeros() >> 2) as usize;
                                let nib_mask = ((uw >> (s << 2)) & 0xF) as u8;
                                uw &= !(0xFu64 << (s << 2));
                                let nb = (nw2 << 4) + s;
                                let t0 = (nw2 << 6) + (s << 2);
                                let mut ws = [0u16; 4];
                                for lane in 0..4usize {
                                    if ((nib_mask >> lane) & 1) != 0 {
                                        let wt = (scratch.w_u16[t0 + lane] >> 1).max(1);
                                        scratch.w_u16[t0 + lane] = wt;
                                        ws[lane] = wt;
                                    }
                                }
                                sw2 += (ws[0] + ws[1] + ws[2] + ws[3]) as u64;
                                let roff = nb * ct.n_v_pad;
                                let is_u16 = build_nib_lut_auto(
                                    ws[0], ws[1], ws[2], ws[3],
                                    &mut scratch.lut_lo[nb],
                                    &mut scratch.lut_hi[nb],
                                );
                                if is_u16 {
                                    scratch.u16_row_offs[n_u16] = roff;
                                    scratch.u16_lut_idx[n_u16] = nb as u8;
                                    n_u16 += 1;
                                } else {
                                    scratch.u8_row_offs[n_u8] = roff;
                                    scratch.u8_lut_idx[n_u8] = nb as u8;
                                    n_u8 += 1;
                                }
                            }
                            nw2 += 1;
                        }
                        sum_w = sw2;
                        cur_max_w = (cur_max_w >> 1).max(1);
                        use_delta_eval = false;
                    } else {
                        sum_w = sw;
                        delta_kind = DeltaKind::D8;
                        use_delta_eval = gains_valid;
                    }
                }
            }
            #[cfg(not(any(all(target_arch = "aarch64", target_endian = "little"), target_arch = "x86_64")))]
            {
                if !w_u16_ready {
                    let ww = warm_w_u16.as_deref().expect("delta pre_r0 requires warm_w_u16");
                    for t in 0..ct.half {
                        scratch.w_u16[t] = if uncov.test(t) { ww[t] } else { 0 };
                    }
                    w_u16_ready = true;
                }
                let mask_base = ct.mask_nibs.as_ptr() as usize;
                let mut sw = last_sum_w;
                let mut max_w = 0u16;
                let mut mw = 0;
                while mw < NW {
                    let uw = uncov.w[mw];
                    if uw != 0 {
                        let zw = uw & !once[mw];
                        let mw_bits = uw & multi[mw];
                        let mut ch_w = zw | mw_bits;
                        let g3 = ge3[mw];
                        let base = mw << 6;
                        while ch_w != 0 {
                            let s = (ch_w.trailing_zeros() >> 2) as usize;
                            ch_w &= !(0xFu64 << (s << 2));
                            let nb = (mw << 4) + s;
                            let t0 = base + (s << 2);
                            let mut d = [0i16; 4];
                            for lane in 0..4usize {
                                let t = t0 + lane;
                                let bit = (s << 2) + lane;
                                if ((uw >> bit) & 1) != 0 {
                                    let old_wt = unsafe { *scratch.w_u16.get_unchecked(t) };
                                    let new_wt = if ((zw >> bit) & 1) != 0 {
                                        (old_wt + (old_wt >> sh).max(1)).min(w_cap_hard)
                                    } else if ((mw_bits >> bit) & 1) != 0 {
                                        let mult = 1 + (((g3 >> bit) & 1) as u32);
                                        let dec = (((old_wt as u32) >> (sh + 1)) * mult)
                                            .min((old_wt as u32).saturating_sub(1));
                                        (old_wt as u32 - dec) as u16
                                    } else {
                                        old_wt
                                    };
                                    unsafe { *scratch.w_u16.get_unchecked_mut(t) = new_wt };
                                    d[lane] = (new_wt as i16) - (old_wt as i16);
                                    sw = (sw as i64 + d[lane] as i64) as u64;
                                    if new_wt > max_w {
                                        max_w = new_wt;
                                    }
                                }
                            }
                            if d[0] != 0 || d[1] != 0 || d[2] != 0 || d[3] != 0 {
                                let addr = mask_base + nb * ct.n_v_pad;
                                let mut lo_tmp = [0u8; 16];
                                let mut hi_tmp = [0u8; 16];
                                let kind = build_delta_lut_scalar(d[0], d[1], d[2], d[3], &mut lo_tmp, &mut hi_tmp);
                                if kind <= 2 {
                                    scratch.d_row_addrs[n_d8] = addr;
                                    scratch.d_luts[n_d8] = lo_tmp;
                                    n_d8 += 1;
                                } else {
                                    scratch.d16_row_addrs[n_d16] = addr;
                                    scratch.d16_luts_lo[n_d16] = lo_tmp;
                                    scratch.d16_luts_hi[n_d16] = hi_tmp;
                                    n_d16 += 1;
                                }
                            }
                        }
                    }
                    mw += 1;
                }
                cur_max_w = cur_max_w.max(max_w);
                if max_w > w_rescale_thresh {
                    prev_kth >>= 1;
                    let mut sw2 = 0u64;
                    n_u8 = 0;
                    n_u16 = 0;
                    let mut nw_i = 0;
                    while nw_i < NW {
                        let mut uw = uncov.w[nw_i];
                        while uw != 0 {
                            let s = (uw.trailing_zeros() >> 2) as usize;
                            let nib_mask = ((uw >> (s << 2)) & 0xF) as u8;
                            uw &= !(0xFu64 << (s << 2));
                            let nb = (nw_i << 4) + s;
                            let t0 = (nw_i << 6) + (s << 2);
                            let mut wv = [0u16; 4];
                            for lane in 0..4usize {
                                if ((nib_mask >> lane) & 1) != 0 {
                                    let wt = (scratch.w_u16[t0 + lane] >> 1).max(1);
                                    scratch.w_u16[t0 + lane] = wt;
                                    wv[lane] = wt;
                                    sw2 += wt as u64;
                                }
                            }
                            let roff = nb * ct.n_v_pad;
                            let is_u16 = build_nib_lut_auto(
                                wv[0], wv[1], wv[2], wv[3], &mut scratch.lut_lo[nb], &mut scratch.lut_hi[nb],
                            );
                            if is_u16 {
                                scratch.u16_row_offs[n_u16] = roff;
                                scratch.u16_lut_idx[n_u16] = nb as u8;
                                n_u16 += 1;
                            } else {
                                scratch.u8_row_offs[n_u8] = roff;
                                scratch.u8_lut_idx[n_u8] = nb as u8;
                                n_u8 += 1;
                            }
                        }
                        nw_i += 1;
                    }
                    sum_w = sw2;
                    cur_max_w = (cur_max_w >> 1).max(1);
                    use_delta_eval = false;
                } else {
                    sum_w = sw;
                    delta_kind = DeltaKind::Mixed;
                    use_delta_eval = gains_valid;
                }
            }
        }

        if use_delta_eval && (n_d8 + n_d16) == 0 && prev_round_del == 0 {
            break;
        }

        if use_delta_eval {
            eval_gains_pattab_delta(&ct.mask_nibs, scratch, delta_kind, n_d8, n_d16, n_blks);
        } else {
            eval_gains_pattab_split(&ct.mask_nibs, scratch, n_u8, n_u16, n_blks);
        }
        gains_valid = true;

        let scaled_hint = if prev_kth > 0 && last_sum_w > 0 {
            ((prev_kth as u64 * sum_w + (last_sum_w >> 1)) / last_sum_w).clamp(1, 65535) as u16
        } else {
            prev_kth
        };
        let need_top_v = (round + 1 < max_possible_rounds) || hw_weighted || use_ovlcore || need_final_top_v || b2_mode > 0;
        let (top_rem_sum, kth, top0, g_next) = extract_top_rem_bmax(
            &scratch.gains_u16,
            unsafe { scratch.active_blks.get_unchecked(..n_blks) },
            unsafe { scratch.active_blk_masks.get_unchecked(..n_blks) },
            &scratch.blk_max,
            rem,
            sum_w,
            scaled_hint,
            need_top_v,
            &mut scratch.top_v,
        );
        prev_kth = kth;
        scratch.last_kth = kth;
        scratch.top[0] = top0 as u64;
        scratch.last_g_next = g_next;
        if top_rem_sum < sum_w {
            return WGainStats {
                pruned: true,
                hw_pruned: false,
                deletions: total_deletions,
                rounds,
                sum_w,
                top_sum: top_rem_sum,
            };
        }
        last_sum_w = sum_w;
        last_top_sum = top_rem_sum;

        let round_del = prune_e_blocks::<NW>(
            &scratch.gains_u16,
            &mut scratch.active_blks,
            &mut scratch.active_blk_masks,
            &mut scratch.blk_max,
            &mut n_blks,
            &mut forb.w,
            sum_w,
            top_rem_sum,
            kth,
        );
        prev_round_del = round_del;
        na -= round_del as usize;
        total_deletions += round_del;

        if round_del > 0 && na < rem {
            return WGainStats {
                pruned: true,
                hw_pruned: false,
                deletions: total_deletions,
                rounds,
                sum_w,
                top_sum: top_rem_sum,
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
            round += 1;
            continue;
        }

        let cur_gap = ((top_rem_sum - sum_w) << 10) / sum_w.max(1);
        if fast_exit >= 1 {
            let sthr = if step_mode == 7 && c1_wgain {
                if best_gap < 24 {
                    1u64
                } else if best_gap < 64 {
                    4u64
                } else {
                    8u64
                }
            } else {
                5u64
            };
            if round_del > 0 || cur_gap + sthr <= best_gap {
                best_gap = cur_gap;
                stall_cnt = 0;
            } else {
                if c1_wgain && cur_gap < best_gap {
                    best_gap = cur_gap;
                }
                stall_cnt += 1;
                if stall_cnt >= 3 {
                    break;
                }
            }
        } else if cur_gap < best_gap {
            best_gap = cur_gap;
        }

        if (step_mode == 4 || step_mode == 5) && round >= 3 && round_del == 0 && cur_gap > 220 {
            break;
        }
        if step_mode == 6 && round >= 2 && round_del == 0 && cur_gap > 240 {
            break;
        }
        if ext_extra > 0
            && round + 1 == cur_max_rounds
            && cur_max_rounds < max_possible_rounds
        {
            let ext_gap_lim = if step_mode == 6 { 32 } else { 40 };
            if cur_gap < ext_gap_lim || round_del > 0 {
                cur_max_rounds += 1;
            }
        }

        let should_continue = round + 1 < cur_max_rounds
            && (round_del > 0 || top_rem_sum.saturating_mul(2) <= sum_w.saturating_mul(3));
        if !should_continue {
            break;
        }
        round += 1;
    }

    scratch.last_n_blks = n_blks;
    scratch.last_max_w = cur_max_w;

    if b2_mode > 0
        && rem >= 2
        && last_sum_w > 0
        && last_top_sum >= last_sum_w
        && ((last_top_sum - last_sum_w) << 10) < last_sum_w.saturating_mul(80)
        && b2_disjoint_cut_pattab::<NW>(ct, uncov, forb, allowed_full, rem, last_sum_w, last_top_sum, scratch)
    {
        return WGainStats {
            pruned: true,
            hw_pruned: false,
            deletions: total_deletions,
            rounds,
            sum_w: last_sum_w,
            top_sum: last_top_sum,
        };
    }

    if hw_weighted && rem >= 2 && last_top_sum >= last_sum_w {
        if let Some(st) = hw_weighted_check_pattab::<NW>(
            ct,
            uncov,
            forb,
            allowed_full,
            rem,
            &mut na,
            &mut total_deletions,
            rounds,
            last_sum_w,
            &mut last_top_sum,
            scratch,
        ) {
            return st;
        }
    }

    if use_ovlcore && rem >= 2 && na >= 2 && na <= 32 {
        if let Some(ref oforb) = orig_forb {
            if let Some(st) = ovlcore_finish_pattab::<NW>(
                ct,
                uncov,
                oforb,
                forb,
                allowed_full,
                rem,
                &mut total_deletions,
                rounds,
                last_sum_w,
                last_top_sum,
                deg,
                scratch,
            ) {
                return st;
            }
        }
    }

    if w_u16_ready {
        if let Some(ww) = warm_w_u16.as_deref_mut() {
            if warm_is_private {
                ww[..ct.half].copy_from_slice(&scratch.w_u16[..ct.half]);
            } else {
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
        }
    }

    WGainStats {
        pruned: false,
        hw_pruned: false,
        deletions: total_deletions,
        rounds,
        sum_w: last_sum_w,
        top_sum: last_top_sum,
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
            sum_w: 0,
            top_sum: 0,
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
            sum_w: 0,
            top_sum: 0,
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
    let base_max_rounds = if max_rounds == 0 { 4 } else { max_rounds.clamp(1, 32) };
    let raw_adaptive = WGAIN_ADAPTIVE.load(Ordering::Relaxed);
    let adaptive_mode = if raw_adaptive > 0 {
        raw_adaptive
    } else if max_rounds == 0 {
        1
    } else {
        0
    };
    let eff_max_rounds = if adaptive_mode == 1 {
        match rem {
            0..=2 => 4,
            3 => 6,
            4 => 8,
            5..=6 => 10,
            7..=8 => 14,
            _ => 20,
        }
    } else if adaptive_mode == 2 {
        match rem {
            0..=2 => 3,
            3 => 5,
            4 => 7,
            5..=6 => 9,
            7..=8 => 12,
            _ => 16,
        }
    } else if adaptive_mode == 3 {
        match rem {
            0..=2 => 3,
            3 => 5,
            4 => 8,
            5..=6 => 11,
            7..=8 => 16,
            _ => 24,
        }
    } else if fast_exit >= 2 {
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
                            sum_w: 0,
                            top_sum: 0,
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
                            sum_w: 0,
                            top_sum: 0,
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
                            sum_w: 0,
                            top_sum: 0,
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
                            sum_w: 0,
                            top_sum: 0,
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
                sum_w,
                top_sum: top_rem_sum,
            };
        }
        last_sum_w = sum_w;
        last_top_sum = top_rem_sum;

        let prev_forb_opt = if !defer_deg { Some(*forb) } else { None };
        let round_del = prune_e_blocks::<NW>(
            &scratch.gains_u16,
            &mut scratch.active_blks,
            &mut scratch.active_blk_masks,
            &mut scratch.blk_max,
            &mut n_blks,
            &mut forb.w,
            sum_w,
            top_rem_sum,
            kth,
        );
        if round_del > 0 {
            let mut wi = 0;
            while wi < NW {
                avail_w[wi] &= !forb.w[wi];
                wi += 1;
            }
        }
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
                    sum_w: 0,
                    top_sum: 0,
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
                    sum_w: 0,
                    top_sum: 0,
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
                sum_w: 0,
                top_sum: 0,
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
                    sum_w: last_sum_w,
                    top_sum: last_top_sum,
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
                        sum_w: last_sum_w,
                        top_sum: last_top_sum,
                    };
                }
                for &t16 in &scratch.uncov_arr[..nu] {
                    if deg[t16 as usize] == 0 {
                        return WGainStats {
                            pruned: true,
                            hw_pruned: true,
                            deletions: total_deletions,
                            rounds,
                            sum_w: 0,
                            top_sum: 0,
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
                scratch.last_g_next = u16::MAX;
                if last_top_sum < last_sum_w {
                    return WGainStats {
                        pruned: true,
                        hw_pruned: true,
                        deletions: total_deletions,
                        rounds,
                        sum_w: last_sum_w,
                        top_sum: last_top_sum,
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
                sum_w: last_sum_w,
                top_sum: last_top_sum,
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
        sum_w: last_sum_w,
        top_sum: last_top_sum,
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
            sum_w: 0,
            top_sum: 0,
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
            sum_w: 0,
            top_sum: 0,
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
                            sum_w: 0,
                            top_sum: 0,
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
                            sum_w: 0,
                            top_sum: 0,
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
                                    sum_w: 0,
                                    top_sum: 0,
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
                                    sum_w: 0,
                                    top_sum: 0,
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
                                    sum_w: 0,
                                    top_sum: 0,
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
                                sum_w: 0,
                                top_sum: 0,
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
                                    sum_w: 0,
                                    top_sum: 0,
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
                                    sum_w: 0,
                                    top_sum: 0,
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
                                    sum_w: 0,
                                    top_sum: 0,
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
                                sum_w: 0,
                                top_sum: 0,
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
                sum_w,
                top_sum: top_rem_sum,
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
                sum_w: 0,
                top_sum: 0,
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
                sum_w: 0,
                top_sum: 0,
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
                    sum_w: last_sum_w,
                    top_sum: last_top_sum,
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
                            sum_w: 0,
                            top_sum: 0,
                        };
                    }
                    for &t16 in &scratch.uncov_arr[..nu] {
                        if deg[t16 as usize] == 0 {
                            return WGainStats {
                                pruned: true,
                                hw_pruned: true,
                                deletions: total_deletions,
                                rounds,
                                sum_w: 0,
                                top_sum: 0,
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
                            sum_w: 0,
                            top_sum: 0,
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
                sum_w: last_sum_w,
                top_sum: last_top_sum,
            };
        }
    }

    WGainStats {
        pruned: false,
        hw_pruned: false,
        deletions: total_deletions,
        rounds,
        sum_w: last_sum_w,
        top_sum: last_top_sum,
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
                    let mut bm1 = scr.blk_max;
                    let mut nb1 = n_blks;
                    let mut forb1: [u64; 10] = forb.w[..10].try_into().unwrap();
                    let mut b2 = scr.active_blks;
                    let mut m2 = scr.active_blk_masks;
                    let mut bm2 = scr.blk_max;
                    let mut nb2 = n_blks;
                    let mut forb2 = forb1;
                    let d1 = prune_e_blocks::<10>(
                        &scr.gains_u16,
                        &mut b1,
                        &mut m1,
                        &mut bm1,
                        &mut nb1,
                        &mut forb1,
                        test_sum_w,
                        top_sum,
                        kth,
                    );
                    let d2 = prune_e_blocks_scalar::<10>(
                        &scr.gains_u16,
                        &mut b2,
                        &mut m2,
                        &mut bm2,
                        &mut nb2,
                        &mut forb2,
                        test_sum_w,
                        top_sum,
                        kth,
                    );
                    assert_eq!(d1, d2);
                    assert_eq!(nb1, nb2);
                    assert_eq!(b1[..nb1], b2[..nb2]);
                    assert_eq!(m1[..nb1], m2[..nb2]);
                    assert_eq!(bm1[..nb1], bm2[..nb2]);
                    assert_eq!(forb1, forb2);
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
                            &mut scr.lut_lo[nb],
                            &mut scr.lut_hi[nb],
                        );
                        scr.active_nibs[n_act] = nb as u16;
                        scr.active_row_offs[n_act] = roff;
                        scr.nib_is_u16[nb] = is_u16;
                        if is_u16 {
                            scr.u16_row_offs[n_u16] = roff;
                            scr.u16_lut_idx[n_u16] = nb as u8;
                            n_u16 += 1;
                        } else {
                            scr.u8_row_offs[n_u8] = roff;
                            scr.u8_lut_idx[n_u8] = nb as u8;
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
                eval_gains_pattab_split(&ct.mask_nibs, &mut scr, n_u8, n_u16, n_blks);
                let g_fast = scr.gains_u16;
                let bm_fast = scr.blk_max;
                scr.gains_u16.fill(0xFFFF);
                eval_gains_pattab_split_scalar(&ct.mask_nibs, &mut scr, n_u8, n_u16, n_blks);
                assert_eq!(g_fast, scr.gains_u16, "split eval mismatch n={n} p={p} mode={mode}");
                assert_eq!(bm_fast[..n_blks], scr.blk_max[..n_blks], "split blk_max mismatch n={n} p={p} mode={mode}");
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
                // Exercise eval_gains_pattab_split with n_u8 + n_u16 > 0 and n_blks >= 6 too
                if case_kind == 6 && nw > 0 {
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
                                w0, w1, w2, w3, &mut scr.lut_lo[nb], &mut scr.lut_hi[nb],
                            );
                            if is_u16 {
                                scr.u16_row_offs[n_u16] = roff;
                                scr.u16_lut_idx[n_u16] = nb as u8;
                                n_u16 += 1;
                            } else {
                                scr.u8_row_offs[n_u8] = roff;
                                scr.u8_lut_idx[n_u8] = nb as u8;
                                n_u8 += 1;
                            }
                        }
                    }
                    scr.gains_u16.fill(0xFFFF);
                    eval_gains_pattab_split(&ct.mask_nibs, &mut scr, n_u8, n_u16, n_blks);
                    let g_fast = scr.gains_u16;
                    let bm_fast = scr.blk_max;
                    scr.gains_u16.fill(0xFFFF);
                    eval_gains_pattab_split_scalar(&ct.mask_nibs, &mut scr, n_u8, n_u16, n_blks);
                    assert_eq!(g_fast, scr.gains_u16, "split 6-blk eval mismatch case=6 n={n} p={p}");
                    assert_eq!(bm_fast[..n_blks], scr.blk_max[..n_blks], "split 6-blk blk_max mismatch case=6 n={n} p={p}");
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

    #[test]
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    fn test_and_bench_bitonic_top_neon() {
        let mut seed = 0x1234_5678_9ABC_DEF1u64;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let blks: Vec<u16> = (0..22).collect();
        let masks: Vec<u16> = vec![0xFFFFu16; 22];
        for trial in 0..5000usize {
            let mut g = [0u16; 656];
            let mode = trial % 5;
            for i in 1..352 {
                g[i] = match mode {
                    0 => (next_u64() % 4000) as u16,
                    1 => ((next_u64() % 10) * 100) as u16,
                    2 => if next_u64() % 20 == 0 { 5000 } else { 0 },
                    3 => (i as u16) * 7,
                    _ => (400 - i as u16) * 7,
                };
            }
            let rem = (trial % 15) + 1;
            let mut tv_ref = [0u16; MAX_N];
            let (s_ref, k_ref, m_ref) = extract_top_rem_scalar(&g, &blks, &masks, rem, &mut tv_ref);
            let mut sorted: Vec<u16> = g[1..352].to_vec();
            sorted.sort_unstable_by(|a, b| b.cmp(a));
            let gn_ref = sorted[rem];

            let mut tv_a1 = [0u16; MAX_N];
            let (s1, k1, m1, gn1) = unsafe { extract_top_rem_bitonic_neon::<false>(&g, &blks, rem, &mut tv_a1) };
            assert_eq!((s1, k1, m1, gn1), (s_ref, k_ref, m_ref, gn_ref), "A1 mismatch trial={trial} rem={rem}");
            let mut tv_a2 = [0u16; MAX_N];
            let (s2, k2, m2, gn2) = unsafe { extract_top_rem_bitonic_neon::<true>(&g, &blks, rem, &mut tv_a2) };
            assert_eq!((s2, k2, m2, gn2), (s_ref, k_ref, m_ref, gn_ref), "A2 mismatch trial={trial} rem={rem}");
            let mut sum_v = 0u64;
            for r in 0..rem {
                let v = tv_a2[r] as usize;
                if v > 0 { sum_v += g[v] as u64; }
            }
            assert_eq!(sum_v, s_ref);
        }
        // Microbenchmark on 22 blocks (p=719)
        let mut g = [0u16; 656];
        for i in 1..352 {
            g[i] = (next_u64() % 4000) as u16;
        }
        let iters = 200_000usize;
        for &rem in &[3usize, 5, 7, 10] {
            let mut tv = [0u16; MAX_N];
            let mut sink = 0u64;
            let (_, k_true, _, _) = unsafe { extract_top_rem_bitonic_neon::<true>(&g, &blks, rem, &mut tv) };
            let t0 = std::time::Instant::now();
            for _ in 0..iters {
                let (s, _, _, _) = unsafe { extract_top_rem_fast_neon(&g, &blks, rem, 15000, 0, &mut tv) };
                sink = sink.wrapping_add(s);
            }
            let ns_b0 = t0.elapsed().as_nanos() as f64 / iters as f64;
            let t0h = std::time::Instant::now();
            for _ in 0..iters {
                let (s, _, _, _) = unsafe { extract_top_rem_fast_neon(&g, &blks, rem, 15000, k_true.saturating_sub(20), &mut tv) };
                sink = sink.wrapping_add(s);
            }
            let ns_bh = t0h.elapsed().as_nanos() as f64 / iters as f64;
            let t1 = std::time::Instant::now();
            for _ in 0..iters {
                let (s, _, _, _) = unsafe { extract_top_rem_bitonic_neon::<false>(&g, &blks, rem, &mut tv) };
                sink = sink.wrapping_add(s);
            }
            let ns_a1 = t1.elapsed().as_nanos() as f64 / iters as f64;
            let t2 = std::time::Instant::now();
            for _ in 0..iters {
                let (s, _, _, _) = unsafe { extract_top_rem_bitonic_neon::<true>(&g, &blks, rem, &mut tv) };
                sink = sink.wrapping_add(s);
            }
            let ns_a2 = t2.elapsed().as_nanos() as f64 / iters as f64;
            eprintln!("BENCH top_rem(rem={rem:2}, 22 blks): B(hint=0)={ns_b0:6.1}ns | B(hint~k)={ns_bh:6.1}ns | A1(branchless)={ns_a1:6.1}ns | A2(coarse_skip)={ns_a2:6.1}ns (sink={sink})");
        }
    }

    #[test]
    fn test_pattab_delta_neon() {
        let ct = CoverTables::new(17, 719);
        let mut scr = WGainScratch::new();
        let mut scr_ref = WGainScratch::new();
        let mut seed = 0xD317_A001_CAFE_BABEu64;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut allowed_full = BitSet::ZERO;
        for v in 1..=ct.half {
            allowed_full.set(v);
        }
        for trial in 0..1000usize {
            let mut forb = BitSet::ZERO;
            for w in 0..ct.cov_nw {
                forb.w[w] = allowed_full.w[w] & (next_u64() & next_u64());
            }
            forb.set(0);
            let mut n_blks = 0usize;
            for w_i in 0..ct.cov_nw {
                let word = allowed_full.w[w_i] & !forb.w[w_i];
                if word != 0 {
                    for s in 0..4usize {
                        let m16 = ((word >> (s << 4)) & 0xFFFF) as u16;
                        if m16 != 0 {
                            scr.active_blks[n_blks] = ((w_i << 2) + s) as u16;
                            scr.active_blk_masks[n_blks] = m16;
                            scr_ref.active_blks[n_blks] = ((w_i << 2) + s) as u16;
                            scr_ref.active_blk_masks[n_blks] = m16;
                            n_blks += 1;
                        }
                    }
                }
            }
            if n_blks == 0 {
                continue;
            }
            let mut w_old = [0u16; 640];
            let mut w_new = [0u16; 640];
            let mut n_u8_old = 0usize;
            let mut n_u16_old = 0usize;
            let mut n_u8_new = 0usize;
            let mut n_u16_new = 0usize;
            let mut n_d8 = 0usize;
            let mut n_d16 = 0usize;
            let mode_idx = trial % 6;
            let mode = match mode_idx {
                0 | 4 => DeltaKind::S31,
                1 => DeltaKind::S63,
                2 => DeltaKind::D8,
                _ => DeltaKind::Mixed,
            };
            let max_step: u64 = match mode_idx {
                0 => 7,
                1 => 15,
                2 => 31,
                3 => 180,
                4 => 7,   // S31 for d8 + injected d16 rows!
                _ => 220, // d16-only (skip d8)
            };
            let mask_base = ct.mask_nibs.as_ptr() as usize;
            let n_nibs = (ct.half + 3) / 4;
            for nb in 0..n_nibs {
                let t0 = nb * 4;
                let mut d = [0i16; 4];
                let mut any_old = false;
                let mut any_new = false;
                let mut any_ch = false;
                let force_d16 = (mode_idx == 4 && (nb % 7) == 0) || mode_idx == 5;
                for lane in 0..4 {
                    let t = t0 + lane;
                    if t >= ct.half {
                        continue;
                    }
                    if (next_u64() % 3) != 0 || force_d16 {
                        let wo = if force_d16 {
                            ((next_u64() % 200) + 1) as u16
                        } else {
                            ((next_u64() % 260) + 1) as u16
                        };
                        let step = if force_d16 {
                            ((next_u64() % 100) + 60) as u16
                        } else {
                            ((next_u64() % (max_step + 1)) as u16).max(1)
                        };
                        let wn = if !force_d16 && (next_u64() % 4) == 0 {
                            wo
                        } else if (next_u64() & 1) == 0 || force_d16 {
                            (wo + step).min(512)
                        } else {
                            wo.saturating_sub(step).max(1)
                        };
                        w_old[t] = wo;
                        w_new[t] = wn;
                        d[lane] = (wn as i16) - (wo as i16);
                        any_old = true;
                        any_new = true;
                        if d[lane] != 0 {
                            any_ch = true;
                        }
                    }
                }
                let roff = nb * ct.n_v_pad;
                if any_old {
                    let is_u16 = build_nib_lut_auto(
                        w_old[t0], w_old[t0 + 1], w_old[t0 + 2], w_old[t0 + 3],
                        &mut scr.lut_lo[nb], &mut scr.lut_hi[nb],
                    );
                    if is_u16 {
                        scr.u16_row_offs[n_u16_old] = roff;
                        scr.u16_lut_idx[n_u16_old] = nb as u8;
                        n_u16_old += 1;
                    } else {
                        scr.u8_row_offs[n_u8_old] = roff;
                        scr.u8_lut_idx[n_u8_old] = nb as u8;
                        n_u8_old += 1;
                    }
                }
                if any_new {
                    let is_u16 = build_nib_lut_auto(
                        w_new[t0], w_new[t0 + 1], w_new[t0 + 2], w_new[t0 + 3],
                        &mut scr_ref.lut_lo[nb], &mut scr_ref.lut_hi[nb],
                    );
                    if is_u16 {
                        scr_ref.u16_row_offs[n_u16_new] = roff;
                        scr_ref.u16_lut_idx[n_u16_new] = nb as u8;
                        n_u16_new += 1;
                    } else {
                        scr_ref.u8_row_offs[n_u8_new] = roff;
                        scr_ref.u8_lut_idx[n_u8_new] = nb as u8;
                        n_u8_new += 1;
                    }
                }
                if any_ch {
                    let addr = mask_base + roff;
                    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
                    unsafe {
                        use std::arch::aarch64::*;
                        let d4 = vld1_s16(d.as_ptr());
                        if mode_idx <= 2 {
                            scr.d_row_addrs[n_d8] = addr;
                            build_delta_lut_i8_only_neon(d4, scr.d_luts[n_d8].as_mut_ptr());
                            n_d8 += 1;
                        } else if mode_idx == 5 || build_delta_lut_2way_neon(
                            d4,
                            scr.d_luts[n_d8].as_mut_ptr(),
                            scr.d16_luts_lo[n_d16].as_mut_ptr(),
                            scr.d16_luts_hi[n_d16].as_mut_ptr(),
                        ) {
                            if mode_idx == 5 {
                                let mut lo_tmp = [0u8; 16];
                                let mut hi_tmp = [0u8; 16];
                                let _ = build_delta_lut_scalar(d[0], d[1], d[2], d[3], &mut lo_tmp, &mut hi_tmp);
                                scr.d16_luts_lo[n_d16] = lo_tmp;
                                scr.d16_luts_hi[n_d16] = hi_tmp;
                            }
                            scr.d16_row_addrs[n_d16] = addr;
                            n_d16 += 1;
                        } else {
                            scr.d_row_addrs[n_d8] = addr;
                            n_d8 += 1;
                        }
                    }
                    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
                    {
                        let mut lo_tmp = [0u8; 16];
                        let mut hi_tmp = [0u8; 16];
                        let k = build_delta_lut_scalar(d[0], d[1], d[2], d[3], &mut lo_tmp, &mut hi_tmp);
                        if k <= 2 {
                            scr.d_row_addrs[n_d8] = addr;
                            scr.d_luts[n_d8] = lo_tmp;
                            n_d8 += 1;
                        } else {
                            scr.d16_row_addrs[n_d16] = addr;
                            scr.d16_luts_lo[n_d16] = lo_tmp;
                            scr.d16_luts_hi[n_d16] = hi_tmp;
                            n_d16 += 1;
                        }
                    }
                }
            }
            // Compute baseline old gains into scr.gains_u16 using scalar split (fresh LUTs for w_old)
            scr_ref.gains_u16.fill(0);
            for nb in 0..n_nibs {
                let t0 = nb * 4;
                let _ = build_nib_lut_auto(
                    w_old[t0], w_old[t0 + 1], w_old[t0 + 2], w_old[t0 + 3],
                    &mut scr_ref.lut_lo[nb], &mut scr_ref.lut_hi[nb],
                );
            }
            scr_ref.u8_row_offs[..n_u8_old].copy_from_slice(&scr.u8_row_offs[..n_u8_old]);
            scr_ref.u8_lut_idx[..n_u8_old].copy_from_slice(&scr.u8_lut_idx[..n_u8_old]);
            scr_ref.u16_row_offs[..n_u16_old].copy_from_slice(&scr.u16_row_offs[..n_u16_old]);
            scr_ref.u16_lut_idx[..n_u16_old].copy_from_slice(&scr.u16_lut_idx[..n_u16_old]);
            eval_gains_pattab_split_scalar(&ct.mask_nibs, &mut scr_ref, n_u8_old, n_u16_old, n_blks);
            scr.gains_u16 = scr_ref.gains_u16;

            // Optionally clear some bits in active_blk_masks to test masking after prune_e
            if (trial & 1) == 1 {
                for bi in 0..n_blks {
                    let drop = (next_u64() & 0xFFFF) as u16;
                    let m = scr.active_blk_masks[bi] & !drop;
                    if m != 0 {
                        scr.active_blk_masks[bi] = m;
                        scr_ref.active_blk_masks[bi] = m;
                    }
                }
            }

            // Rebuild scr_ref LUTs for w_new and run exact scalar reference
            for nb in 0..n_nibs {
                let t0 = nb * 4;
                let _ = build_nib_lut_auto(
                    w_new[t0], w_new[t0 + 1], w_new[t0 + 2], w_new[t0 + 3],
                    &mut scr_ref.lut_lo[nb], &mut scr_ref.lut_hi[nb],
                );
            }
            let mut n_u8_r = 0usize;
            let mut n_u16_r = 0usize;
            for nb in 0..n_nibs {
                let t0 = nb * 4;
                if w_new[t0] > 0 || w_new[t0 + 1] > 0 || w_new[t0 + 2] > 0 || w_new[t0 + 3] > 0 {
                    let roff = nb * ct.n_v_pad;
                    let sum4 = w_new[t0] as u32 + w_new[t0 + 1] as u32 + w_new[t0 + 2] as u32 + w_new[t0 + 3] as u32;
                    if sum4 > 255 {
                        scr_ref.u16_row_offs[n_u16_r] = roff;
                        scr_ref.u16_lut_idx[n_u16_r] = nb as u8;
                        n_u16_r += 1;
                    } else {
                        scr_ref.u8_row_offs[n_u8_r] = roff;
                        scr_ref.u8_lut_idx[n_u8_r] = nb as u8;
                        n_u8_r += 1;
                    }
                }
            }
            eval_gains_pattab_split_scalar(&ct.mask_nibs, &mut scr_ref, n_u8_r, n_u16_r, n_blks);
            eval_gains_pattab_delta(&ct.mask_nibs, &mut scr, mode, n_d8, n_d16, n_blks);

            for bi in 0..n_blks {
                let base = (scr.active_blks[bi] as usize) << 4;
                assert_eq!(
                    scr.gains_u16[base..base + 16],
                    scr_ref.gains_u16[base..base + 16],
                    "delta gains mismatch trial={trial} mode={mode:?} bi={bi}"
                );
                assert_eq!(scr.blk_max[bi], scr_ref.blk_max[bi], "delta blk_max mismatch trial={trial} mode={mode:?} bi={bi}");
            }
        }
    }

    #[test]
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    fn test_compress_collect_neon() {
        let mut seed = 0xC0DE_1234_5678_9ABCu64;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for trial in 0..10_000usize {
            let n_blks = (trial % 40) + 1;
            let rem = (trial % 17) + 1;
            let mut blks = [0u16; 40];
            let mut masks = [0u16; 40];
            let mut g = [0u16; 656];
            let mut bmax = [0u16; 48];
            let mut all_vals: Vec<(u16, u16)> = Vec::new();
            let mode = trial % 5;
            for bi in 0..n_blks {
                blks[bi] = bi as u16;
                let base = bi << 4;
                let m16 = if mode == 4 { 0xFFFFu16 } else { ((next_u64() & 0xFFFF) as u16).max(1) };
                masks[bi] = m16;
                let mut mx = 0u16;
                for lane in 0..16 {
                    let v = base + lane;
                    if ((m16 >> lane) & 1) != 0 {
                        let val = match mode {
                            0 => (next_u64() % 20) as u16, // heavy ties
                            1 => if (next_u64() % 16) == 0 { u16::MAX } else { (next_u64() % 4096) as u16 },
                            2 => if (next_u64() % 12) == 0 { 1000 + (next_u64() % 50) as u16 } else { (next_u64() % 900) as u16 },
                            3 => 0u16, // all zeros
                            _ => (next_u64() % 65536) as u16,
                        };
                        g[v] = val;
                        if val > mx {
                            mx = val;
                        }
                        if val > 0 {
                            all_vals.push((val, v as u16));
                        }
                    }
                }
                bmax[bi] = mx;
            }
            all_vals.sort_unstable_by(|a, b| b.cmp(a));
            let ref_sum: u64 = all_vals.iter().take(rem).map(|&(gv, _)| gv as u64).sum();
            let ref_kth: u16 = if all_vals.len() >= rem { all_vals[rem - 1].0 } else { 0 };
            let ref_max: u16 = all_vals.first().map(|&(gv, _)| gv).unwrap_or(0);
            let ref_gnext: u16 = if all_vals.len() > rem { all_vals[rem].0 } else { 0 };

            let hint = if (trial & 1) == 0 { ref_kth } else { ref_kth.saturating_sub((next_u64() % 30) as u16) };
            let mut tv = [0u16; MAX_N];
            let (s_got, k_got, mx_got, gn_got) = unsafe {
                extract_top_rem_bmax_neon(&g, &blks[..n_blks], &bmax, rem, 0, hint, true, &mut tv)
            };
            assert_eq!(s_got, ref_sum, "sum mismatch trial={trial} rem={rem} n_blks={n_blks}");
            assert_eq!(k_got, ref_kth, "kth mismatch trial={trial} rem={rem} n_blks={n_blks}");
            assert_eq!(mx_got, ref_max, "max mismatch trial={trial} rem={rem} n_blks={n_blks}");
            if rem <= 15 && all_vals.len() >= rem {
                // Verify returned top_v indices are distinct and sum to ref_sum
                let mut seen = [false; 656];
                let mut tv_sum = 0u64;
                for r in 0..rem {
                    let v = tv[r] as usize;
                    assert!(!seen[v], "duplicate top_v={v} trial={trial}");
                    seen[v] = true;
                    tv_sum += g[v] as u64;
                }
                assert_eq!(tv_sum, ref_sum, "top_v sum mismatch trial={trial} rem={rem}");
            }
            if ref_kth > 0 && gn_got != ref_gnext && gn_got != ref_kth {
                panic!("g_next mismatch trial={trial}: got={gn_got} ref={ref_gnext} kth={ref_kth}");
            }

            // Also verify extract_sib_top_bmax_neon
            let k_cap = ((trial % 24) + 1).min(all_vals.len().max(1));
            let mut out = [(0u16, 0u16); 64];
            let got_k = unsafe {
                extract_sib_top_bmax_neon(&g, &blks[..n_blks], &masks[..n_blks], &bmax, k_cap, ref_kth, &mut out)
            };
            let mut all_active: Vec<(u16, u16)> = Vec::new();
            for bi in 0..n_blks {
                let base = bi << 4;
                for lane in 0..16 {
                    if ((masks[bi] >> lane) & 1) != 0 {
                        let v = base + lane;
                        all_active.push((g[v], v as u16));
                    }
                }
            }
            all_active.sort_unstable_by(|a, b| b.cmp(a));
            let exp_k = k_cap.min(all_active.len());
            assert_eq!(got_k, exp_k, "sib k mismatch trial={trial}");
            let got_gains: Vec<u16> = out[..got_k].iter().map(|&(gv, _)| gv).collect();
            let exp_gains: Vec<u16> = all_active[..exp_k].iter().map(|&(gv, _)| gv).collect();
            assert_eq!(got_gains, exp_gains, "sib gains mismatch trial={trial}");
            let mut seen_sib = [false; 656];
            for i in 0..got_k {
                let (gv, v) = out[i];
                assert_eq!(g[v as usize], gv, "sib g[v] mismatch trial={trial}");
                assert!(!seen_sib[v as usize], "sib dup v={v} trial={trial}");
                seen_sib[v as usize] = true;
            }
        }
    }

    #[test]
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    fn test_extract_top_rem_bmax_neon() {
        let mut seed = 0xB00B_5432_1098_7654u64;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for trial in 0..5000usize {
            let n_blks = (trial % 41) + 1;
            let blks: Vec<u16> = (0..n_blks as u16).collect();
            let masks: Vec<u16> = vec![0xFFFFu16; n_blks];
            let mut g = [0u16; 656];
            let mut bmax = [0u16; 48];
            let mode = trial % 6;
            for bi in 0..n_blks {
                let base = bi << 4;
                let mut bm = 0u16;
                for r in 0..16 {
                    let v = base + r;
                    if v == 0 {
                        continue;
                    }
                    let val = match mode {
                        0 => (next_u64() % 4000) as u16,
                        1 => ((next_u64() % 10) * 100) as u16,
                        2 => if next_u64() % 25 == 0 { 5000 } else { 0 },
                        3 => 0,
                        4 => 42,
                        _ => u16::MAX,
                    };
                    g[v] = val;
                    if val > bm {
                        bm = val;
                    }
                }
                bmax[bi] = bm;
            }
            let rem = ((trial % 15) + 1).min(n_blks * 16 - 1).max(1);
            let mut tv_ref = [0u16; MAX_N];
            let (s_ref, k_ref, m_ref) = extract_top_rem_scalar(&g, &blks, &masks, rem, &mut tv_ref);
            let mut sorted: Vec<u16> = g[1..n_blks * 16].to_vec();
            sorted.sort_unstable_by(|a, b| b.cmp(a));
            let gn_ref = if rem < sorted.len() { sorted[rem] } else { 0 };
            for &need_tv in &[true, false] {
                for &hint in &[0u16, k_ref, k_ref.saturating_sub(15), k_ref.saturating_add(30)] {
                    let mut tv = [0u16; MAX_N];
                    let (s, k, m, gn) = unsafe {
                        extract_top_rem_bmax_neon(&g, &blks, &bmax, rem, 0, hint, need_tv, &mut tv)
                    };
                    assert_eq!((s, k, m, gn), (s_ref, k_ref, m_ref, gn_ref),
                        "bmax exact mismatch trial={trial} n_blks={n_blks} rem={rem} mode={mode} hint={hint}");
                    if need_tv {
                        let mut sum_v = 0u64;
                        for r in 0..rem {
                            let v = tv[r] as usize;
                            if v > 0 {
                                sum_v += g[v] as u64;
                                for r2 in 0..r {
                                    assert_ne!(tv[r2], tv[r], "duplicate v in top_v");
                                }
                            }
                        }
                        assert_eq!(sum_v, s_ref);
                    }
                }
                // Prune mode test
                if s_ref > 0 {
                    let mut tv = [0u16; MAX_N];
                    let (sp, _, _, _) = unsafe {
                        extract_top_rem_bmax_neon(&g, &blks, &bmax, rem, s_ref + 1, k_ref, need_tv, &mut tv)
                    };
                    assert!(sp < s_ref + 1, "bmax failed to prune trial={trial}");
                }
            }
        }

        // 64-array rotating microbenchmark (prevents branch predictor memorization!)
        let blks: Vec<u16> = (0..22).collect();
        let mut gs = vec![[0u16; 656]; 64];
        let mut bms = vec![[0u16; 48]; 64];
        let mut hints = [0u16; 64];
        for k in 0..64 {
            for bi in 0..22 {
                let base = bi << 4;
                let mut bm = 0u16;
                for r in 0..16 {
                    let v = base + r;
                    if v == 0 {
                        continue;
                    }
                    let val = ((next_u64() % 2000) + 1000) as u16;
                    gs[k][v] = val;
                    if val > bm {
                        bm = val;
                    }
                }
                bms[k][bi] = bm;
            }
            let mut tv = [0u16; MAX_N];
            let (_, kth, _, _) = unsafe { extract_top_rem_bmax_neon(&gs[k], &blks, &bms[k], 7, 0, 0, false, &mut tv) };
            hints[k] = kth.saturating_sub(25);
        }
        let iters = 200_000usize;
        let mut tv = [0u16; MAX_N];
        let mut sink = 0u64;
        let t_old = std::time::Instant::now();
        for it in 0..iters {
            let idx = it & 63;
            let (s, _, _, _) = unsafe { extract_top_rem_fast_neon(&gs[idx], &blks, 7, 15000, hints[idx], &mut tv) };
            sink = sink.wrapping_add(s);
        }
        let ns_old = t_old.elapsed().as_nanos() as f64 / iters as f64;
        let t_new = std::time::Instant::now();
        for it in 0..iters {
            let idx = it & 63;
            let (s, _, _, _) = unsafe {
                extract_top_rem_bmax_neon(&gs[idx], &blks, &bms[idx], 7, 15000, hints[idx], true, &mut tv)
            };
            sink = sink.wrapping_add(s);
        }
        let ns_new = t_new.elapsed().as_nanos() as f64 / iters as f64;
        let t_notv = std::time::Instant::now();
        for it in 0..iters {
            let idx = it & 63;
            let (s, _, _, _) = unsafe {
                extract_top_rem_bmax_neon(&gs[idx], &blks, &bms[idx], 7, 15000, hints[idx], false, &mut tv)
            };
            sink = sink.wrapping_add(s);
        }
        let ns_notv = t_notv.elapsed().as_nanos() as f64 / iters as f64;
        eprintln!(
            "BENCH 64-array rotating top_rem(rem=7, 22 blks): old_fast={ns_old:6.1}ns | new_bmax(tv=1)={ns_new:6.1}ns | new_bmax(tv=0)={ns_notv:6.1}ns (sink={sink})"
        );
    }

    #[test]
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    fn test_bitonic_sort_neon() {
        use std::arch::aarch64::*;
        let mut seed = 0x5017_B170_C0DE_1234u64;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for trial in 0..10_000usize {
            let mode = trial % 5;
            let mut a32 = [0u32; 32];
            for x in &mut a32 {
                *x = match mode {
                    0 => next_u64() as u32,
                    1 => ((next_u64() % 12) * 1024) as u32,
                    2 => if next_u64() % 3 == 0 { 0 } else { u32::MAX },
                    3 => (next_u64() % 5) as u32,
                    _ => ((next_u64() % 4096) << 10) as u32 | (next_u64() & 0x3FF) as u32,
                };
            }
            // Test sort8_u32_desc
            let mut ref8 = a32[..8].to_vec();
            ref8.sort_unstable_by(|a, b| b.cmp(a));
            let mut out8 = [0u32; 8];
            unsafe {
                let (r0, r1) = sort8_u32_desc(vld1q_u32(a32.as_ptr()), vld1q_u32(a32.as_ptr().add(4)));
                vst1q_u32(out8.as_mut_ptr(), r0);
                vst1q_u32(out8.as_mut_ptr().add(4), r1);
            }
            assert_eq!(&out8[..], &ref8[..], "sort8 mismatch trial={trial}");

            // Test sort16_u32_desc (top8_only = false and true)
            let mut ref16 = a32[..16].to_vec();
            ref16.sort_unstable_by(|a, b| b.cmp(a));
            let mut out16 = [0u32; 16];
            unsafe {
                let (r0, r1, r2, r3) = sort16_u32_desc(
                    vld1q_u32(a32.as_ptr()),
                    vld1q_u32(a32.as_ptr().add(4)),
                    vld1q_u32(a32.as_ptr().add(8)),
                    vld1q_u32(a32.as_ptr().add(12)),
                    false,
                );
                vst1q_u32(out16.as_mut_ptr(), r0);
                vst1q_u32(out16.as_mut_ptr().add(4), r1);
                vst1q_u32(out16.as_mut_ptr().add(8), r2);
                vst1q_u32(out16.as_mut_ptr().add(12), r3);
            }
            assert_eq!(&out16[..], &ref16[..], "sort16 full mismatch trial={trial}");
            unsafe {
                let (r0, r1, _, _) = sort16_u32_desc(
                    vld1q_u32(a32.as_ptr()),
                    vld1q_u32(a32.as_ptr().add(4)),
                    vld1q_u32(a32.as_ptr().add(8)),
                    vld1q_u32(a32.as_ptr().add(12)),
                    true,
                );
                vst1q_u32(out8.as_mut_ptr(), r0);
                vst1q_u32(out8.as_mut_ptr().add(4), r1);
            }
            assert_eq!(&out8[..], &ref16[..8], "sort16 top8 mismatch trial={trial}");

            // Test top16_of_32_u32_desc (top8_only = false and true)
            let mut ref32 = a32.to_vec();
            ref32.sort_unstable_by(|a, b| b.cmp(a));
            unsafe {
                let (r0, r1, r2, r3) = top16_of_32_u32_desc(a32.as_ptr(), false);
                vst1q_u32(out16.as_mut_ptr(), r0);
                vst1q_u32(out16.as_mut_ptr().add(4), r1);
                vst1q_u32(out16.as_mut_ptr().add(8), r2);
                vst1q_u32(out16.as_mut_ptr().add(12), r3);
            }
            assert_eq!(&out16[..], &ref32[..16], "top16_of_32 full mismatch trial={trial}");
            unsafe {
                let (r0, r1, _, _) = top16_of_32_u32_desc(a32.as_ptr(), true);
                vst1q_u32(out8.as_mut_ptr(), r0);
                vst1q_u32(out8.as_mut_ptr().add(4), r1);
            }
            assert_eq!(&out8[..], &ref32[..8], "top16_of_32 top8 mismatch trial={trial}");
        }
    }

    #[test]
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    fn test_extract_sib_top_bmax_neon() {
        let mut seed = 0x51B7_0987_6543_210Fu64;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut scr = WGainScratch::new();
        for trial in 0..2000usize {
            let n_blks = (trial % 25) + 1;
            scr.gains_u16.fill(0);
            scr.blk_max.fill(0);
            let mut all = Vec::new();
            for bi in 0..n_blks {
                let blk = (bi + (trial % 3)) as u16;
                scr.active_blks[bi] = blk;
                let amask = ((next_u64() & 0xFFFF) as u16) | 1;
                scr.active_blk_masks[bi] = amask;
                let base = (blk as usize) << 4;
                let mut bm = 0u16;
                for lane in 0..16 {
                    let v = base + lane;
                    let val = if trial % 5 == 0 {
                        ((next_u64() % 10) * 50) as u16
                    } else {
                        (next_u64() % 3000) as u16
                    };
                    // Write val even on masked-out lanes to test stale gain masking!
                    scr.gains_u16[v] = val;
                    if ((amask >> lane) & 1) != 0 {
                        all.push((val, v as u16));
                        if val > bm {
                            bm = val;
                        }
                    } else if val > bm && (trial & 1) == 1 {
                        // Also allow blk_max to be an upper bound (stale from before prune_e)
                        bm = val;
                    }
                }
                scr.blk_max[bi] = bm;
            }
            scr.last_n_blks = n_blks;
            all.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)));
            let k_cap = ((trial % 63) + 2).min(64);
            let exp_k = k_cap.min(all.len());
            let parent_kth = if all.len() >= 7 { all[6].0 } else { all.last().map(|x| x.0).unwrap_or(0) };
            let mut out = [(0u16, 0u16); 64];
            let got_k = scr.extract_sib_top_bmax(k_cap, parent_kth, &mut out);
            assert_eq!(got_k, exp_k, "sib_top count mismatch trial={trial}");
            // Verify sorted descending by gain and exact multiset of top-k gains + valid active indices
            for i in 0..got_k {
                let (gv, vv) = out[i];
                assert_eq!(gv, all[i].0, "sib_top gain mismatch trial={trial} i={i} k_cap={k_cap}");
                assert_eq!(scr.gains_u16[vv as usize], gv, "sib_top idx gain mismatch");
                let blk_v = (vv >> 4) as u16;
                let lane_v = (vv & 15) as usize;
                let pos = scr.active_blks[..n_blks].iter().position(|&b| b == blk_v).expect("blk missing");
                assert_ne!((scr.active_blk_masks[pos] >> lane_v) & 1, 0, "masked-out runner leaked!");
                for j in 0..i {
                    assert_ne!(out[j].1, vv, "duplicate runner in sib_top");
                }
            }
        }
    }

    #[test]
    fn test_wgain_b2_soundness() {
        let ct = CoverTables::new(7, 47);
        let mut scr = WGainScratch::new();
        let mut seed = 0xB2_500D_1234_5678u64;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let mut allowed_full = BitSet::ZERO;
        for v in 1..=ct.half {
            allowed_full.set(v);
        }
        // Test 2,000 random coverable instances: pick `rem` runners as a known cover of their union U,
        // add arbitrary other runners to R and arbitrary positive weights w on U -> B2 must NEVER prune!
        for trial in 0..2000usize {
            let rem = (trial % 5) + 2;
            let mut chosen = Vec::with_capacity(rem);
            let mut uncov = SmallBitSet::<1>::ZERO;
            let mut forb = SmallBitSet::<1>::ZERO;
            for v in 1..=ct.half {
                if (next_u64() % 3) == 0 {
                    forb.set(v);
                }
            }
            forb.set(0);
            while chosen.len() < rem {
                let v = ((next_u64() as usize) % ct.half) + 1;
                if !chosen.contains(&v) {
                    chosen.push(v);
                    forb.w[0] &= !(1u64 << v);
                    uncov.w[0] |= ct.masks[v].w[0];
                }
            }
            if uncov.is_zero() {
                continue;
            }
            let mut w_arr = [0u16; 640];
            let mut sum_w = 0u64;
            for t in 0..ct.half {
                if uncov.test(t) {
                    let wt = ((next_u64() % 64) + 1) as u16;
                    w_arr[t] = wt;
                    sum_w += wt as u64;
                }
            }
            let mut gains = [0u16; 656];
            let mut vals: Vec<(u16, u16)> = Vec::new();
            for v in 1..=ct.half {
                if !forb.test(v) {
                    let mut g = 0u32;
                    let mut bits = uncov.w[0] & ct.masks[v].w[0];
                    while bits != 0 {
                        let t = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        g += w_arr[t] as u32;
                    }
                    gains[v] = g as u16;
                    vals.push((g as u16, v as u16));
                }
            }
            vals.sort_unstable_by(|a, b| b.cmp(a));
            if vals.len() < rem {
                continue;
            }
            let top_sum: u64 = vals[..rem].iter().map(|&(g, _)| g as u64).sum();
            scr.gains_u16 = gains;
            for r in 0..rem {
                scr.top_v[r] = vals[r].1;
            }
            assert!(
                !b2_disjoint_cut_pattab::<1>(&ct, &uncov, &forb, &allowed_full, rem, sum_w, top_sum, &scr),
                "B2 falsely pruned a coverable instance at trial={trial} rem={rem}"
            );
        }
    }

    #[test]
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    fn test_top16_bmax_neon() {
        let mut seed = 0x7091_6B1A_5678_1234u64;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for trial in 0..10_000usize {
            let n_blks = (trial % 40) + 1;
            let mut bmax = [0u16; 48];
            let mode = trial % 5;
            for bi in 0..n_blks {
                bmax[bi] = match mode {
                    0 => (next_u64() % 65536) as u16,
                    1 => (next_u64() % 8) as u16,
                    2 => 0,
                    3 => u16::MAX,
                    _ => ((next_u64() % 2000) + 100) as u16,
                };
            }
            let mut ref_vals: Vec<u16> = bmax[..n_blks].to_vec();
            ref_vals.sort_unstable_by(|a, b| b.cmp(a));
            while ref_vals.len() < 16 {
                ref_vals.push(0);
            }
            let mut got = [0u16; 16];
            unsafe {
                use std::arch::aarch64::vst1q_u16;
                let (v0, v1) = top16_bmax_neon(bmax.as_ptr(), n_blks);
                vst1q_u16(got.as_mut_ptr(), v0);
                vst1q_u16(got.as_mut_ptr().add(8), v1);
            }
            assert_eq!(&got[..], &ref_vals[..16], "top16_bmax_neon mismatch trial={trial} n_blks={n_blks}");
        }
    }

    #[test]
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    fn test_luts_pair_8bit_neon() {
        use std::arch::aarch64::*;
        let mut seed = 0x1075_9A18_8B17_4321u64;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        unsafe {
            let t0 = vld1q_u8(NIB_TBL_0.as_ptr());
            let t1 = vld1q_u8(NIB_TBL_1.as_ptr());
            let t2 = vld1q_u8(NIB_TBL_2.as_ptr());
            let t3 = vld1q_u8(NIB_TBL_3.as_ptr());
            for trial in 0..5000usize {
                // Unsigned u8 sums (each 4-lane sum <= 255)
                let mut u8_lanes = [0u16; 8];
                for x in &mut u8_lanes {
                    *x = (next_u64() % 64) as u16;
                }
                let v_u = vld1q_u16(u8_lanes.as_ptr());
                let (lut0, lut1) = build_luts_pair_8bit_neon(v_u, t0, t1, t2, t3);
                let mut out0 = [0u8; 16];
                let mut out1 = [0u8; 16];
                vst1q_u8(out0.as_mut_ptr(), lut0);
                vst1q_u8(out1.as_mut_ptr(), lut1);
                for pat in 0..16usize {
                    let mut s0 = 0u16;
                    let mut s1 = 0u16;
                    for b in 0..4 {
                        if ((pat >> b) & 1) != 0 {
                            s0 += u8_lanes[b];
                            s1 += u8_lanes[4 + b];
                        }
                    }
                    assert_eq!(out0[pat] as u16, s0, "u8 lut0 mismatch trial={trial} pat={pat}");
                    assert_eq!(out1[pat] as u16, s1, "u8 lut1 mismatch trial={trial} pat={pat}");
                }

                // Signed i8 deltas (each 4-lane abs sum <= 127)
                let mut i8_lanes = [0i16; 8];
                for x in &mut i8_lanes {
                    *x = ((next_u64() % 63) as i16) - 31;
                }
                let v_s = vld1q_s16(i8_lanes.as_ptr());
                let (dlut0, dlut1) = build_luts_pair_8bit_neon(vreinterpretq_u16_s16(v_s), t0, t1, t2, t3);
                vst1q_u8(out0.as_mut_ptr(), dlut0);
                vst1q_u8(out1.as_mut_ptr(), dlut1);
                for pat in 0..16usize {
                    let mut s0 = 0i16;
                    let mut s1 = 0i16;
                    for b in 0..4 {
                        if ((pat >> b) & 1) != 0 {
                            s0 += i8_lanes[b];
                            s1 += i8_lanes[4 + b];
                        }
                    }
                    assert_eq!((out0[pat] as i8) as i16, s0, "i8 lut0 mismatch trial={trial} pat={pat}");
                    assert_eq!((out1[pat] as i8) as i16, s1, "i8 lut1 mismatch trial={trial} pat={pat}");
                }
            }
        }
    }

    #[test]
    #[cfg(target_arch = "x86_64")]
    fn test_avx2_kernels_parity_against_scalar() {
        if !std::arch::is_x86_feature_detected!("avx2") {
            return;
        }
        unsafe { wgain_avx2::test_helpers::test_sort_networks_avx2() };

        // Exhaustive parity of extract_top_rem_bmax_avx2 & extract_sib_top_bmax_avx2 & eval_gains_pattab_sub_avx2
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };

        for trial in 0..1000usize {
            let n_blks = (trial % 40) + 1;
            let mut gains = [0u16; 656];
            let mut blks = [0u16; 40];
            let mut masks = [0u16; 40];
            // Fill tail past n_blks with non-zero garbage to verify AVX2 never reads stale tail lanes
            let mut bmax = [0xFFFFu16; 48];
            for bi in 0..n_blks {
                blks[bi] = bi as u16;
                let mut m = ((next_u64() & 0xFFFF) as u16).max(1);
                if bi == 0 {
                    // Solver invariant: runner v=0 is never allowed (0 is the empty sentinel in top_v)
                    m &= !1u16;
                    if m == 0 {
                        m = 2u16;
                    }
                }
                masks[bi] = m;
                let base = bi << 4;
                let mut bm = 0u16;
                for lane in 0..16 {
                    if ((m >> lane) & 1) != 0 {
                        let g = if trial % 5 == 0 {
                            (next_u64() % 20) as u16
                        } else {
                            (next_u64() % 65536) as u16
                        };
                        gains[base + lane] = g;
                        if g > bm {
                            bm = g;
                        }
                    }
                }
                bmax[bi] = bm;
            }
            for &rem in &[1usize, 2, 5, 7, 8, 12, 16] {
                let mut tv_ref = [0u16; MAX_N];
                let mut tv_got = [0u16; MAX_N];
                let (s_ref, k_ref, m_ref) = extract_top_rem_scalar(
                    &gains,
                    &blks[..n_blks],
                    &masks[..n_blks],
                    rem,
                    &mut tv_ref,
                );
                let hint = if trial % 3 == 0 { k_ref } else { 0 };
                let (s_got, k_got, m_got, gn_got) = unsafe {
                    wgain_avx2::extract_top_rem_bmax_avx2(
                        &gains,
                        &blks[..n_blks],
                        &bmax,
                        rem,
                        0,
                        hint,
                        true,
                        &mut tv_got,
                    )
                };
                assert_eq!((s_got, k_got, m_got), (s_ref, k_ref, m_ref), "top_rem_bmax mismatch trial={trial} rem={rem}");
                let mut sum_tv = 0u64;
                for r in 0..rem {
                    if tv_got[r] > 0 {
                        sum_tv += gains[tv_got[r] as usize] as u64;
                    }
                }
                assert_eq!(sum_tv, s_ref, "top_v sum mismatch trial={trial} rem={rem}");
                assert!(gn_got <= k_got, "g_next > kth trial={trial} rem={rem}");

                // Also verify extract_top_rem_avx2
                let mut tv_got2 = [0u16; MAX_N];
                let (s2, k2, m2) = unsafe {
                    wgain_avx2::extract_top_rem_avx2(&gains, &blks[..n_blks], rem, &mut tv_got2)
                };
                assert_eq!((s2, k2, m2), (s_ref, k_ref, m_ref), "extract_top_rem_avx2 mismatch trial={trial} rem={rem}");
            }

            // Verify prune_e_blocks_avx2 against prune_e_blocks_scalar (including dirty blk_max tail)
            {
                let mut blks_a = [0u16; 41];
                let mut masks_a = [0u16; 41];
                let mut bmax_a = [0xBEEFu16; 48];
                blks_a[..n_blks].copy_from_slice(&blks[..n_blks]);
                masks_a[..n_blks].copy_from_slice(&masks[..n_blks]);
                bmax_a[..n_blks].copy_from_slice(&bmax[..n_blks]);
                let mut blks_s = blks_a;
                let mut masks_s = masks_a;
                let mut bmax_s = bmax_a;
                let mut nb_a = n_blks;
                let mut nb_s = n_blks;
                let mut forb_a = [0u64; 10];
                let mut forb_s = [0u64; 10];
                let mut tv_tmp = [0u16; MAX_N];
                let (top_s, kth_s, _) = extract_top_rem_scalar(&gains, &blks[..n_blks], &masks[..n_blks], 5, &mut tv_tmp);
                let sum_w = top_s.saturating_sub((kth_s as u64) / 2);
                let del_s = prune_e_blocks_scalar::<10>(
                    &gains, &mut blks_s, &mut masks_s, &mut bmax_s, &mut nb_s, &mut forb_s, sum_w, top_s, kth_s,
                );
                let del_a = unsafe {
                    wgain_avx2::prune_e_blocks_avx2::<10>(
                        &gains, &mut blks_a, &mut masks_a, &mut bmax_a, &mut nb_a, &mut forb_a, sum_w, top_s, kth_s,
                    )
                };
                assert_eq!(del_a, del_s, "prune_e_blocks del mismatch trial={trial}");
                assert_eq!(nb_a, nb_s, "prune_e_blocks n_blks mismatch trial={trial}");
                assert_eq!(forb_a, forb_s, "prune_e_blocks forb mismatch trial={trial}");
                assert_eq!(&blks_a[..nb_a], &blks_s[..nb_s]);
                assert_eq!(&masks_a[..nb_a], &masks_s[..nb_s]);
                assert_eq!(&bmax_a[..nb_a], &bmax_s[..nb_s]);
            }

            // Verify extract_sib_top_bmax_avx2 against scalar insertion sort
            let k_cap = ((trial % 20) + 1).min(32);
            let mut out_got = [(0u16, 0u16); 64];
            let got_n = unsafe {
                wgain_avx2::extract_sib_top_bmax_avx2(
                    &gains,
                    &blks[..n_blks],
                    &masks[..n_blks],
                    &bmax,
                    k_cap,
                    bmax[0].saturating_sub(10),
                    &mut out_got,
                )
            };
            let mut all_pairs: Vec<(u16, u16)> = Vec::new();
            for bi in 0..n_blks {
                let base = bi << 4;
                let mut m = masks[bi];
                while m != 0 {
                    let lane = m.trailing_zeros() as usize;
                    m &= m - 1;
                    let v = base + lane;
                    all_pairs.push((gains[v], v as u16));
                }
            }
            all_pairs.sort_unstable_by(|a, b| b.0.cmp(&a.0));
            let exp_n = all_pairs.len().min(k_cap);
            assert_eq!(got_n, exp_n);
            for i in 0..exp_n {
                assert_eq!(out_got[i].0, all_pairs[i].0, "sib_top gain mismatch trial={trial} i={i}");
                assert_eq!(gains[out_got[i].1 as usize], out_got[i].0);
            }
        }

        // Verify eval_gains_pattab_sub_avx2 (u7, u8, mixed d8+d16, and d16-only) & eval_gains_pattab_delta_avx2
        let ct = CoverTables::new(12, 191);
        let n_nibs = (ct.half + 3) / 4;
        let mask_base = ct.mask_nibs.as_ptr() as usize;
        for &(is_u7, d16_only) in &[(true, false), (false, false), (false, true)] {
            let mut scr = WGainScratch::new();
            let mut scr_ref = WGainScratch::new();
            scr.blk_max.fill(0xBEEF);
            scr_ref.blk_max.fill(0xBEEF);
            let n_blks = (ct.half + 1 + 15) / 16;
            for bi in 0..n_blks {
                scr.active_blks[bi] = bi as u16;
                scr_ref.active_blks[bi] = bi as u16;
                let mut m = ((next_u64() & 0xFFFF) as u16).max(1);
                if bi == 0 {
                    m &= !1u16;
                    if m == 0 { m = 2; }
                }
                scr.active_blk_masks[bi] = m;
                scr_ref.active_blk_masks[bi] = m;
            }
            let mut parent_gains = [0u16; 656];
            for g in &mut parent_gains {
                *g = 40000 + (next_u64() % 10000) as u16;
            }
            let mut n_d8 = 0usize;
            let mut n_d16 = 0usize;
            for nb in 0..n_nibs.min(16) {
                let addr = mask_base + nb * ct.n_v_pad;
                let w = if d16_only {
                    [100u16, 100, 100, 100]
                } else if is_u7 {
                    [(next_u64() % 30) as u16, (next_u64() % 30) as u16, (next_u64() % 30) as u16, (next_u64() % 30) as u16]
                } else {
                    [(next_u64() % 100) as u16, (next_u64() % 100) as u16, (next_u64() % 100) as u16, (next_u64() % 100) as u16]
                };
                let mut lo = [0u8; 16];
                let mut hi = [0u8; 16];
                let is_u16 = build_nib_lut_auto(w[0], w[1], w[2], w[3], &mut lo, &mut hi);
                if is_u16 {
                    scr.d16_row_addrs[n_d16] = addr;
                    scr.d16_luts_lo[n_d16] = lo;
                    scr.d16_luts_hi[n_d16] = hi;
                    scr_ref.d16_row_addrs[n_d16] = addr;
                    scr_ref.d16_luts_lo[n_d16] = lo;
                    scr_ref.d16_luts_hi[n_d16] = hi;
                    n_d16 += 1;
                } else {
                    scr.d_row_addrs[n_d8] = addr;
                    scr.d_luts[n_d8] = lo;
                    scr_ref.d_row_addrs[n_d8] = addr;
                    scr_ref.d_luts[n_d8] = lo;
                    n_d8 += 1;
                }
            }
            eval_gains_pattab_sub_scalar(&ct.mask_nibs, &mut scr_ref, is_u7, n_d8, n_d16, n_blks, &parent_gains);
            unsafe {
                wgain_avx2::eval_gains_pattab_sub_avx2(&ct.mask_nibs, &mut scr, is_u7, n_d8, n_d16, n_blks, &parent_gains);
            }
            for bi in 0..n_blks {
                let base = bi << 4;
                assert_eq!(scr.gains_u16[base..base + 16], scr_ref.gains_u16[base..base + 16]);
                assert_eq!(scr.blk_max[bi], scr_ref.blk_max[bi]);
            }
            // Verify blk_max tail up to next multiple of 16 is zeroed
            let tail_end = ((n_blks + 15) & !15).min(48);
            for bi in n_blks..tail_end {
                assert_eq!(scr.blk_max[bi], 0, "blk_max tail not zeroed at bi={bi}");
            }
        }

        // Verify eval_gains_pattab_delta_avx2 across S31 / S63 / D8 + D16 signed deltas
        for &kind in &[DeltaKind::S31, DeltaKind::S63, DeltaKind::D8] {
            let mut scr = WGainScratch::new();
            let mut scr_ref = WGainScratch::new();
            let n_blks = (ct.half + 1 + 15) / 16;
            for bi in 0..n_blks {
                scr.active_blks[bi] = bi as u16;
                scr_ref.active_blks[bi] = bi as u16;
                let mut m = ((next_u64() & 0xFFFF) as u16).max(1);
                if bi == 0 { m &= !1u16; if m == 0 { m = 2; } }
                scr.active_blk_masks[bi] = m;
                scr_ref.active_blk_masks[bi] = m;
            }
            for i in 0..656 {
                let v = 30000 + (next_u64() % 5000) as u16;
                scr.gains_u16[i] = v;
                scr_ref.gains_u16[i] = v;
            }
            let max_abs: i16 = match kind {
                DeltaKind::S31 => 7,
                DeltaKind::S63 => 15,
                _ => 30,
            };
            let mut n_d8 = 0usize;
            let mut n_d16 = 0usize;
            for nb in 0..n_nibs.min(18) {
                let addr = mask_base + nb * ct.n_v_pad;
                let d: [i16; 4] = if nb >= 15 {
                    [200, -180, 150, -190]
                } else {
                    let span = (2 * max_abs + 1) as u64;
                    [
                        (next_u64() % span) as i16 - max_abs,
                        (next_u64() % span) as i16 - max_abs,
                        (next_u64() % span) as i16 - max_abs,
                        (next_u64() % span) as i16 - max_abs,
                    ]
                };
                let abs_sum: i32 = d.iter().map(|&x| (x as i32).abs()).sum();
                let mut lo = [0u8; 16];
                let mut hi = [0u8; 16];
                for pat in 0..16usize {
                    let mut s: i16 = 0;
                    for b in 0..4 {
                        if ((pat >> b) & 1) != 0 {
                            s = s.wrapping_add(d[b]);
                        }
                    }
                    lo[pat] = (s as u16 & 0xFF) as u8;
                    hi[pat] = ((s as u16) >> 8) as u8;
                }
                if abs_sum <= 127 {
                    scr.d_row_addrs[n_d8] = addr;
                    scr.d_luts[n_d8] = lo;
                    scr_ref.d_row_addrs[n_d8] = addr;
                    scr_ref.d_luts[n_d8] = lo;
                    n_d8 += 1;
                } else {
                    scr.d16_row_addrs[n_d16] = addr;
                    scr.d16_luts_lo[n_d16] = lo;
                    scr.d16_luts_hi[n_d16] = hi;
                    scr_ref.d16_row_addrs[n_d16] = addr;
                    scr_ref.d16_luts_lo[n_d16] = lo;
                    scr_ref.d16_luts_hi[n_d16] = hi;
                    n_d16 += 1;
                }
            }
            eval_gains_pattab_delta_scalar(&ct.mask_nibs, &mut scr_ref, kind, n_d8, n_d16, n_blks);
            unsafe {
                wgain_avx2::eval_gains_pattab_delta_avx2(&ct.mask_nibs, &mut scr, kind, n_d8, n_d16, n_blks);
            }
            for bi in 0..n_blks {
                let base = bi << 4;
                assert_eq!(scr.gains_u16[base..base + 16], scr_ref.gains_u16[base..base + 16], "delta mismatch kind={kind:?} bi={bi}");
                assert_eq!(scr.blk_max[bi], scr_ref.blk_max[bi], "delta bmax mismatch kind={kind:?} bi={bi}");
            }
        }
    }

    /// LogCDFS (B1) CPU gate: footprint-only microbenchmark of the Hankel nibble row.
    /// The production NEON gain kernel is run twice on identical work: once over a full
    /// transposed `mask_nibs` table (`n_nibs x n_v_pad` bytes, 28-69 KB at k=18..21) and once with
    /// `n_v_pad = 4` over a `~2m`-byte array, which reproduces exactly the Hankel access pattern
    /// `H[4*nib + v]` (one contiguous 16-byte load per (nibble, speed block)). Any difference is
    /// pure cache-footprint effect = the upper bound of the CPU Hankel-row lever on this host.
    /// Run: `cargo test --release --bin lr-solver logc_hankel_nibble_footprint -- --ignored --nocapture`
    #[test]
    #[ignore]
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    fn logc_hankel_nibble_footprint_bench() {
        for &(p, n_act, n_blk) in &[(661usize, 24usize, 14usize), (887, 30, 19), (1049, 40, 23)] {
            let half = (p - 1) / 2;
            let n_v_pad = (half + 1).div_ceil(16) * 16;
            let n_nibs = half.div_ceil(4);
            let mut rng = 0x9e37_79b9_7f4a_7c15u64;
            let mut next = || {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                rng
            };
            let table: Vec<u8> = (0..n_nibs * n_v_pad).map(|_| (next() & 15) as u8).collect();
            let hrow: Vec<u8> = (0..4 * n_nibs + n_v_pad + 64).map(|_| (next() & 15) as u8).collect();
            let lut_lo: Vec<[u8; 16]> = (0..n_act).map(|_| std::array::from_fn(|_| (next() & 31) as u8)).collect();
            let lut_hi: Vec<[u8; 16]> = (0..n_act).map(|_| std::array::from_fn(|_| (next() & 1) as u8)).collect();
            let blk_masks: Vec<u16> = vec![0xFFFF; n_blk];
            let reps = 20_000usize;
            let mut gains = [0u16; 656];
            let mut sink = 0u64;
            let mut t_tab = f64::MAX;
            let mut t_hk = f64::MAX;
            for _round in 0..5 {
                // fresh random nibble / block subsets each call (like successive DFS nodes)
                let sets: Vec<(Vec<u16>, Vec<u16>)> = (0..64)
                    .map(|_| {
                        let mut nibs: Vec<u16> = (0..n_act).map(|_| (next() % n_nibs as u64) as u16).collect();
                        nibs.sort_unstable();
                        let mut blks: Vec<u16> = (0..n_blk).map(|_| (next() % (n_v_pad / 16) as u64) as u16).collect();
                        blks.sort_unstable();
                        (nibs, blks)
                    })
                    .collect();
                let t0 = std::time::Instant::now();
                for r in 0..reps {
                    let (nibs, blks) = &sets[r & 63];
                    unsafe { eval_gains_pattab_neon(&table, n_v_pad, nibs, &lut_lo, &lut_hi, blks, &blk_masks, &mut gains) };
                    sink = sink.wrapping_add(gains[(r * 7) % 640] as u64);
                }
                t_tab = t_tab.min(t0.elapsed().as_secs_f64());
                let t1 = std::time::Instant::now();
                for r in 0..reps {
                    let (nibs, blks) = &sets[r & 63];
                    unsafe { eval_gains_pattab_neon(&hrow, 4, nibs, &lut_lo, &lut_hi, blks, &blk_masks, &mut gains) };
                    sink = sink.wrapping_add(gains[(r * 7) % 640] as u64);
                }
                t_hk = t_hk.min(t1.elapsed().as_secs_f64());
            }
            eprintln!(
                "LOGC_CPU p={p} table={}B hankel_row={}B  table={:.1}ns/call hankel={:.1}ns/call speedup={:.3}x (sink={sink})",
                table.len(),
                hrow.len(),
                t_tab * 1e9 / reps as f64,
                t_hk * 1e9 / reps as f64,
                t_tab / t_hk
            );
        }
    }
}
