//! Double-buffered GPU bridge (`LR_GPU=1`) for Metal (macOS / Apple Silicon)
//! and CUDA (`--features cuda`, Windows/Linux NVIDIA)
//! warp/SIMD-group-cooperative level-1 cover DFS (`p ≤ 1280`, up to `20 × u32` bitsets).

#[cfg(any(target_os = "macos", feature = "cuda"))]
use std::ffi::{CStr, CString};
#[cfg(any(target_os = "macos", feature = "cuda"))]
use std::os::raw::{c_char, c_int};
use std::os::raw::c_void;

use crate::bitset::BitSet;
use crate::math::{CoverTables, MAX_N};

#[cfg(all(target_os = "macos", not(feature = "cuda")))]
const MSL_SOURCE: &str = include_str!("../metal/cover_dfs.metal");
#[cfg(feature = "cuda")]
const MSL_SOURCE: &str = "";
pub const ITEM_WORDS: usize = 20;
pub const DEFAULT_MAX_LEAVES: u32 = 524_288;
const HARD_MAX_BUF: u32 = 4_194_304;

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct GpuParams {
    pub n: u32,
    pub half: u32,
    pub nw32: u32,
    pub cov_nw32: u32,
    pub unit_prop: u32,
    pub use_wgain: u32,
    pub use_branch4: u32,
    pub use_hw: u32,
    pub step_budget: u32,
    pub max_leaves: u32,
    pub max_overflow: u32,
    pub num_items: u32,
    pub p: u32,
    pub o3_len: u32,
    pub rank1_stride: u32,
    pub num_rho: u32,
    pub wgain_rounds: u32,
    pub wgain_min_rem: u32,
    pub gpu_flags: u32,
    pub p_barrett: u32,
    pub max_cov_deg: u32,
    pub cov_uniform_deg: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct GpuWorkItem {
    pub covered: [u32; ITEM_WORDS],
    pub forb: [u32; ITEM_WORDS],
    pub acc: [u16; 22],
    pub tau: u16,
    pub t2: u16,
    pub rem: u16,
    pub depth: u16,
    pub branch_t: u16,
    pub cand_pos: u16,
    pub rho: u16,
    pub sigma: u16,
    pub t1: u16,
    pub _pad: u16,
    pub warm_w_id: u32,
}

impl GpuWorkItem {
    #[inline]
    pub fn with_rho(mut self, rho: u16) -> Self {
        self.rho = rho;
        self.sigma = 0xFFFF;
        self.t1 = 0xFFFF;
        self.tau = 0xFFFF;
        self.t2 = 0xFFFF;
        self
    }

    #[inline]
    pub fn with_o4(mut self, rho: u16, sigma: u16, t1: u16) -> Self {
        self.rho = rho;
        self.sigma = sigma;
        self.t1 = t1;
        self.tau = 0xFFFF;
        self.t2 = 0xFFFF;
        self
    }

    #[inline]
    pub fn with_o5(mut self, rho: u16, sigma: u16, t1: u16, tau: u16, t2: u16) -> Self {
        self.rho = rho;
        self.sigma = sigma;
        self.t1 = t1;
        self.tau = tau;
        self.t2 = t2;
        self
    }

    pub fn from_state(
        rem: usize,
        covered: &BitSet,
        forb: &BitSet,
        acc: &[u32; MAX_N],
        depth: usize,
    ) -> Self {
        let mut cov32 = [0u32; ITEM_WORDS];
        let mut forb32 = [0u32; ITEM_WORDS];
        for i in 0..10 {
            cov32[2 * i] = covered.w[i] as u32;
            cov32[2 * i + 1] = (covered.w[i] >> 32) as u32;
            forb32[2 * i] = forb.w[i] as u32;
            forb32[2 * i + 1] = (forb.w[i] >> 32) as u32;
        }
        let mut acc16 = [0u16; 22];
        for i in 0..depth.min(22) {
            acc16[i] = acc[i] as u16;
        }
        Self {
            covered: cov32,
            forb: forb32,
            acc: acc16,
            tau: 0xFFFF,
            t2: 0xFFFF,
            rem: rem as u16,
            depth: depth as u16,
            branch_t: 0xFFFF,
            cand_pos: 0,
            rho: 0,
            sigma: 0xFFFF,
            t1: 0xFFFF,
            _pad: 0xFFFF,
            warm_w_id: u32::MAX,
        }
    }

    pub fn from_state_small<const NW: usize>(
        rem: usize,
        covered: &crate::bitset::SmallBitSet<NW>,
        forb: &crate::bitset::SmallBitSet<NW>,
        acc: &[u32; MAX_N],
        depth: usize,
    ) -> Self {
        let mut cov32 = [0u32; ITEM_WORDS];
        let mut forb32 = [0u32; ITEM_WORDS];
        for i in 0..NW.min(10) {
            cov32[2 * i] = covered.w[i] as u32;
            cov32[2 * i + 1] = (covered.w[i] >> 32) as u32;
            forb32[2 * i] = forb.w[i] as u32;
            forb32[2 * i + 1] = (forb.w[i] >> 32) as u32;
        }
        let mut acc16 = [0u16; 22];
        for i in 0..depth.min(22) {
            acc16[i] = acc[i] as u16;
        }
        Self {
            covered: cov32,
            forb: forb32,
            acc: acc16,
            tau: 0xFFFF,
            t2: 0xFFFF,
            rem: rem as u16,
            depth: depth as u16,
            branch_t: 0xFFFF,
            cand_pos: 0,
            rho: 0,
            sigma: 0xFFFF,
            t1: 0xFFFF,
            _pad: 0xFFFF,
            warm_w_id: u32::MAX,
        }
    }

    /// Converts a Metal `GpuWorkItem` back to CPU BitSets for hybrid CPU work-stealing.
    /// Note: only safe to steal fresh (`branch_t == 0xFFFF`) items cleanly as new subtrees.
    #[inline]
    pub fn to_bitsets(&self) -> (BitSet, BitSet) {
        let mut cov = BitSet::ZERO;
        let mut fb = BitSet::ZERO;
        for i in 0..10 {
            cov.w[i] = (self.covered[2 * i] as u64) | ((self.covered[2 * i + 1] as u64) << 32);
            fb.w[i] = (self.forb[2 * i] as u64) | ((self.forb[2 * i + 1] as u64) << 32);
        }
        (cov, fb)
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct GpuLeaf {
    pub acc: [u16; 24],
}

#[cfg(any(target_os = "macos", feature = "cuda"))]
unsafe extern "C" {
    fn lr_metal_init(
        msl_source: *const c_char,
        kernel_nw: u32,
        masks: *const u32,
        masks_len: usize,
        coverer_bits: *const u32,
        coverer_bits_len: usize,
        coverers_flat: *const u16,
        coverers_flat_len: usize,
        coverers_off: *const u32,
        coverers_off_len: usize,
        o3_rfwd: *const u16,
        o3_len: usize,
        o3_rinv: *const u16,
        inv4096: *const u16,
        inv4096_len: usize,
        inv_mod_p: *const u16,
        inv_mod_p_len: usize,
        rank1_flat: *const u16,
        rank1_flat_len: usize,
        coverer_bits_soa: *const u32,
        coverer_bits_soa_len: usize,
        masks_soa: *const u32,
        masks_soa_len: usize,
        coverers_soa: *const u16,
        coverers_soa_len: usize,
        err_buf: *mut c_char,
        err_len: usize,
        dev_name_out: *mut c_char,
        dev_name_len: usize,
        gpu_util: u32,
    ) -> *mut c_void;

    fn lr_metal_slot_prepare(
        ctx: *mut c_void,
        slot: u32,
        num_items: u32,
        max_leaves: u32,
        max_overflow: u32,
        items_ptr_out: *mut *mut u8,
        err_buf: *mut c_char,
        err_len: usize,
    ) -> c_int;

    fn lr_metal_slot_commit(
        ctx: *mut c_void,
        slot: u32,
        params_in: *const GpuParams,
        err_buf: *mut c_char,
        err_len: usize,
    ) -> c_int;

    fn lr_metal_slot_wait(
        ctx: *mut c_void,
        slot: u32,
        leaves_ptr_out: *mut *const GpuLeaf,
        raw_leaves_out: *mut u32,
        ov_ptr_out: *mut *const u8,
        raw_ov_out: *mut u32,
        nodes_out: *mut u64,
        prunes_out: *mut u64,
        err_buf: *mut c_char,
        err_len: usize,
    ) -> c_int;

    fn lr_metal_destroy(ctx: *mut c_void);

    fn lr_metal_slot_set_warm_w(
        ctx: *mut c_void,
        slot: u32,
        data: *const u8,
        len: usize,
    ) -> c_int;

    fn lr_metal_set_logc(
        ctx: *mut c_void,
        ld: *const u32,
        ld_len: usize,
        exp_tab: *const u16,
        exp_len: usize,
        log_tab: *const u16,
        log_len: usize,
        l_tab: *const u16,
        l_len: usize,
        o3_log: *const u16,
        o3_log_len: usize,
        err_buf: *mut c_char,
        err_len: usize,
    ) -> c_int;
}

/// LogCDFS (B1) host tables: discrete-log Hankel coordinates for prime `p`.
///
/// With a generator `g` of `X_p = (Z/p)^* / {±1}` (order `m = half`), speed/time `x ∈ 1..=m` gets
/// `log(x) ∈ [0, m)`, and speed `v` covers time `t` iff `log v + log t ∈ L (mod m)`. All per-prime
/// GPU cover tables collapse into one periodic bit-row `ld` plus the sorted list `l`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogcTables {
    pub g: u32,
    /// `exp[j] = fold(g^j)` for `j ∈ [0, m)` (raw value in `1..=m`).
    pub exp: Vec<u16>,
    /// `log[x]` for `x ∈ 1..=m` (`log[0] = 0`, unused).
    pub log: Vec<u16>,
    /// `L = log(B)`, sorted ascending (`|L|` = uniform coverer degree).
    pub l: Vec<u16>,
    /// Periodic bit-row: bit `x` = `[(x mod m) ∈ L]`, long enough for any `NW`-word window at
    /// offset `< 2m + 32`.
    pub ld: Vec<u32>,
}

fn fold_u64(x: u64, p: u64) -> u64 {
    let r = x % p;
    if r <= p / 2 { r } else { p - r }
}

/// Builds and fully verifies the LogCDFS tables (`None` if `p` is not prime, the Hankel identity
/// fails, or the coverer degree is not uniform). `kernel_nw` sizes the `ld` window padding.
pub fn build_logc_tables(ct: &CoverTables, kernel_nw: usize) -> Option<LogcTables> {
    let p = ct.p as u64;
    let m = ct.half;
    if m < 2 || p != 2 * m as u64 + 1 || !crate::math::is_prime(ct.p) || ct.masks.len() <= m || ct.coverers.len() < m {
        return None;
    }
    // Smallest g whose folded powers enumerate 1..=m exactly once.
    let mut exp = vec![0u16; m];
    let mut log = vec![u16::MAX; m + 1];
    let mut g_found = 0u32;
    'gsearch: for g in 2..p {
        for x in log.iter_mut() {
            *x = u16::MAX;
        }
        let mut cur = 1u64;
        for (j, e) in exp.iter_mut().enumerate() {
            let f = fold_u64(cur, p) as usize;
            if f == 0 || log[f] != u16::MAX {
                continue 'gsearch;
            }
            log[f] = j as u16;
            *e = f as u16;
            cur = cur * g % p;
        }
        g_found = g as u32;
        break;
    }
    if g_found == 0 {
        return None;
    }
    log[0] = 0;
    let bit = |bs: &BitSet, i: usize| (bs.w[i >> 6] >> (i & 63)) & 1 != 0;
    // L from speed 1 (log 0): time j covered iff j ∈ L.
    let mut in_l = vec![false; m];
    for j in 0..m {
        in_l[j] = bit(&ct.masks[1], exp[j] as usize - 1);
    }
    let l: Vec<u16> = (0..m).filter(|&j| in_l[j]).map(|j| j as u16).collect();
    if l.is_empty() {
        return None;
    }
    // Exact verification of the Hankel identity on every (speed, time) pair and every coverer list.
    for v in 1..=m {
        let lv = log[v] as usize;
        for t in 0..m {
            let lt = log[t + 1] as usize;
            if bit(&ct.masks[v], t) != in_l[(lv + lt) % m] {
                return None;
            }
        }
    }
    for t in 0..m {
        let lt = log[t + 1] as usize;
        if ct.coverers[t].len() != l.len() {
            return None;
        }
        for &v in &ct.coverers[t] {
            let v = v as usize;
            if v == 0 || v > m || !in_l[(log[v] as usize + lt) % m] {
                return None;
            }
        }
    }
    let ld_bits = 2 * m + 32 * kernel_nw.max(1) + 128;
    let ld_words = ld_bits.div_ceil(32);
    let mut ld = vec![0u32; ld_words];
    for x in 0..ld_words * 32 {
        if in_l[x % m] {
            ld[x >> 5] |= 1u32 << (x & 31);
        }
    }
    Some(LogcTables { g: g_found, exp, log, l, ld })
}

/// `log(fold(r))` for each O3 multiplier (`0xFFFF` if `r ≡ 0 mod p`): `[log rfwd..., log rinv...]`.
pub fn logc_o3_table(lt: &LogcTables, p: u32, o3_rfwd: &[u16], o3_rinv: &[u16]) -> Vec<u16> {
    let map = |r: u16| -> u16 {
        let f = fold_u64(r as u64, p as u64) as usize;
        if f == 0 || f >= lt.log.len() { 0xFFFF } else { lt.log[f] }
    };
    o3_rfwd.iter().map(|&r| map(r)).chain(o3_rinv.iter().map(|&r| map(r))).collect()
}

/// `LR_GPU_LOGC=0` disables the LogCDFS fast kernel (default on for prime `p`).
pub fn logc_enabled_env() -> bool {
    std::env::var("LR_GPU_LOGC").map(|v| v.trim() != "0").unwrap_or(true)
}

/// `LR_GPU_LC_WINTAB=0` uploads the packed bit-row (funnel-shift windows) instead of the default
/// sliding-window table. Must agree with the bridge's `LR_LC_WINTAB` macro (same env var).
pub fn logc_wintab_env() -> bool {
    std::env::var("LR_GPU_LC_WINTAB").map(|v| v.trim() != "0").unwrap_or(true)
}

/// Sliding-window table `T[o]` = bits `[o, o + 32)` of the periodic row (one word per bit offset).
pub fn logc_window_table(ld: &[u32]) -> Vec<u32> {
    let n_off = (ld.len().saturating_sub(1)) * 32;
    (0..n_off)
        .map(|o| {
            let q = o >> 5;
            let s = (o & 31) as u32;
            let lo = ld[q] as u64 | ((ld[q + 1] as u64) << 32);
            (lo >> s) as u32
        })
        .collect()
}

pub struct MetalDfsContext {
    raw: *mut c_void,
    pub device_name: String,
    pub nw32: u32,
    pub cov_nw32: u32,
    pub kernel_nw: usize,
    pub item_bytes: usize,
    pub half: u32,
    pub n: u32,
    pub p: u32,
    pub o3_len: u32,
    pub rank1_stride: u32,
    pub num_rho: u32,
    pub max_cov_deg: u32,
    pub cov_uniform_deg: u32,
    /// LogCDFS fast kernel armed (prime `p`, Hankel verified, `LR_GPU_LOGC != 0`).
    pub logc: bool,
}

// Objective-C Metal objects and slot mutexes inside LrMetalCtx are thread-safe.
unsafe impl Send for MetalDfsContext {}
unsafe impl Sync for MetalDfsContext {}

impl Drop for MetalDfsContext {
    fn drop(&mut self) {
        #[cfg(any(target_os = "macos", feature = "cuda"))]
        if !self.raw.is_null() {
            unsafe { lr_metal_destroy(self.raw) };
            self.raw = std::ptr::null_mut();
        }
    }
}

pub struct GpuBatchOutput {
    pub leaves: Vec<GpuLeaf>,
    pub overflow: Vec<GpuWorkItem>,
    pub nodes: u64,
    pub prunes: u64,
}

#[derive(Clone, Copy, Debug)]
pub struct SlotTicket {
    pub slot: usize,
    pub num_items: u32,
    pub max_leaves: u32,
    pub max_overflow: u32,
}

pub enum SlotCollectStatus {
    Ok { nodes: u64, prunes: u64 },
    Truncated { raw_leaves: u32, raw_ov: u32 },
}

#[derive(Clone, Copy, Debug)]
pub struct GpuLaunchConfig {
    pub unit_prop: bool,
    pub use_wgain: u32,
    pub use_branch4: bool,
    pub use_hw: u32,
    pub step_budget: u32,
    pub wgain_rounds: u32,
    pub wgain_min_rem: u32,
    pub gpu_flags: u32,
}

#[cfg(any(target_os = "macos", feature = "cuda"))]
fn bitset_to_u32_20(bs: &BitSet) -> [u32; ITEM_WORDS] {
    let mut out = [0u32; ITEM_WORDS];
    for i in 0..10 {
        out[2 * i] = bs.w[i] as u32;
        out[2 * i + 1] = (bs.w[i] >> 32) as u32;
    }
    out
}

pub fn select_kernel_nw(half: usize, cov_nw32: u32) -> usize {
    let mut natural = 20;
    for &nw in &[4usize, 5, 7, 8, 10, 12, 14, 16, 20] {
        if cov_nw32 <= nw as u32 && half < 32 * nw {
            natural = nw;
            break;
        }
    }
    // B2 gate instrument: `LR_GPU_FORCE_NW=K` runs the same tree with a wider kernel (K >= natural)
    // to measure the NW-proportional share of GPU time (an upper bound on U-compression gains).
    if let Some(forced) = std::env::var("LR_GPU_FORCE_NW").ok().and_then(|v| v.trim().parse::<usize>().ok()) {
        for &nw in &[4usize, 5, 7, 8, 10, 12, 14, 16, 20] {
            if nw >= natural && nw >= forced {
                return nw;
            }
        }
    }
    natural
}

impl MetalDfsContext {
    pub fn new(ct: &CoverTables) -> Result<Self, String> {
        Self::new_with_orderly(ct, &[], &[], &[], &[], 0, 0)
    }

    pub fn new_with_o3(ct: &CoverTables, o3_rfwd: &[u16], o3_rinv: &[u16]) -> Result<Self, String> {
        Self::new_with_orderly(ct, o3_rfwd, o3_rinv, &[], &[], 0, 0)
    }

    pub fn new_with_orderly(
        ct: &CoverTables,
        o3_rfwd: &[u16],
        o3_rinv: &[u16],
        inv_mod_p: &[u16],
        rank1_flat: &[u16],
        rank1_stride: usize,
        num_rho: usize,
    ) -> Result<Self, String> {
        let gpu_util = crate::solver::GPU_UTIL.load(std::sync::atomic::Ordering::Relaxed);
        Self::new_with_orderly_util(
            ct,
            o3_rfwd,
            o3_rinv,
            inv_mod_p,
            rank1_flat,
            rank1_stride,
            num_rho,
            gpu_util,
        )
    }

    pub fn new_with_orderly_util(
        ct: &CoverTables,
        o3_rfwd: &[u16],
        o3_rinv: &[u16],
        inv_mod_p: &[u16],
        rank1_flat: &[u16],
        rank1_stride: usize,
        num_rho: usize,
        gpu_util: usize,
    ) -> Result<Self, String> {
        Self::new_with_orderly_util_fast(
            ct,
            o3_rfwd,
            o3_rinv,
            inv_mod_p,
            rank1_flat,
            rank1_stride,
            num_rho,
            gpu_util,
            false,
        )
    }

    pub fn new_with_orderly_util_fast(
        ct: &CoverTables,
        o3_rfwd: &[u16],
        o3_rinv: &[u16],
        inv_mod_p: &[u16],
        rank1_flat: &[u16],
        rank1_stride: usize,
        num_rho: usize,
        gpu_util: usize,
        logc_only: bool,
    ) -> Result<Self, String> {
        #[cfg(not(any(target_os = "macos", feature = "cuda")))]
        {
            let _ = (ct, o3_rfwd, o3_rinv, inv_mod_p, rank1_flat, rank1_stride, num_rho, gpu_util, logc_only);
            Err("GPU DFS requires macOS (Metal) or --features cuda".to_string())
        }
        #[cfg(any(target_os = "macos", feature = "cuda"))]
        {
            debug_assert_eq!(o3_rfwd.len(), o3_rinv.len());
            let nw32 = ((ct.half + 31) / 32).max(1) as u32;
            let cov_nw32 = ((ct.half + 1 + 31) / 32).max(1) as u32;
            let kernel_nw = select_kernel_nw(ct.half, cov_nw32);
            let item_bytes = 8 * kernel_nw + 64;
            let max_cov_deg = ct.coverers.iter().map(|c| c.len()).max().unwrap_or(0);
            let min_cov_deg = ct.coverers.iter().map(|c| c.len()).min().unwrap_or(0);
            let cov_uniform_deg = if max_cov_deg > 0 && min_cov_deg == max_cov_deg { 1u32 } else { 0u32 };
            let pre_logc = if cfg!(feature = "cuda") && logc_only && logc_enabled_env() && cov_uniform_deg == 1 {
                build_logc_tables(ct, kernel_nw).filter(|lt| lt.l.len() == max_cov_deg)
            } else {
                None
            };
            let skip_legacy = cfg!(feature = "cuda") && pre_logc.is_some();
            let (masks, masks_soa, coverers_soa, coverer_bits, coverer_bits_soa, coverers_flat, coverers_off, inv4096) = if skip_legacy {
                (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new())
            } else {
                let mut masks = vec![0u32; (ct.half + 1) * kernel_nw];
                let max_h = 32 * kernel_nw;
                let mut masks_soa = vec![0u32; kernel_nw * max_h];
                for v in 0..=ct.half {
                    let words = bitset_to_u32_20(&ct.masks[v]);
                    masks[v * kernel_nw..(v + 1) * kernel_nw].copy_from_slice(&words[..kernel_nw]);
                    if v >= 1 {
                        for w in 0..kernel_nw {
                            masks_soa[w * max_h + v] = words[w];
                        }
                    }
                }
                let mut coverers_soa = vec![0u16; max_cov_deg.max(1) * max_h];
                let p_u64 = ct.p as u64;
                let half_u64 = (ct.p / 2) as u64;
                let mut tmp_cov: Vec<(u32, u16)> = Vec::with_capacity(max_cov_deg);
                for t in 0..ct.half {
                    tmp_cov.clear();
                    let s = (t + 1) as u64;
                    for &v in &ct.coverers[t] {
                        let prod = ((v as u64) * s) % p_u64;
                        let r = if prod <= half_u64 { prod } else { p_u64 - prod } as u32;
                        tmp_cov.push((r, v));
                    }
                    tmp_cov.sort_unstable();
                    for (pos, &(_, v)) in tmp_cov.iter().enumerate() {
                        coverers_soa[pos * max_h + t] = v;
                    }
                }
                let mut coverer_bits = vec![0u32; ct.half * kernel_nw];
                let mut coverer_bits_soa = vec![0u32; kernel_nw * max_h];
                for t in 0..ct.half {
                    let words = bitset_to_u32_20(&ct.coverer_bits[t]);
                    coverer_bits[t * kernel_nw..(t + 1) * kernel_nw].copy_from_slice(&words[..kernel_nw]);
                    for w in 0..kernel_nw {
                        coverer_bits_soa[w * max_h + t] = words[w];
                    }
                }
                let mut coverers_flat = Vec::new();
                let mut coverers_off = Vec::with_capacity(ct.half + 1);
                for t in 0..ct.half {
                    coverers_off.push(coverers_flat.len() as u32);
                    coverers_flat.extend_from_slice(&ct.coverers[t]);
                }
                coverers_off.push(coverers_flat.len() as u32);

                let mut inv4096 = Vec::with_capacity(ct.half + 2);
                inv4096.push(4096u16);
                for d in 1..=(ct.half + 1) {
                    inv4096.push((4096 / d).max(1) as u16);
                }
                (masks, masks_soa, coverers_soa, coverer_bits, coverer_bits_soa, coverers_flat, coverers_off, inv4096)
            };

            let c_src = if cfg!(feature = "cuda") {
                CString::new("").unwrap()
            } else {
                CString::new(MSL_SOURCE).map_err(|e| e.to_string())?
            };
            let mut err_buf = [0 as c_char; 512];
            let mut dev_buf = [0 as c_char; 128];

            let raw = unsafe {
                lr_metal_init(
                    c_src.as_ptr(),
                    kernel_nw as u32,
                    masks.as_ptr(),
                    masks.len(),
                    coverer_bits.as_ptr(),
                    coverer_bits.len(),
                    coverers_flat.as_ptr(),
                    coverers_flat.len(),
                    coverers_off.as_ptr(),
                    coverers_off.len(),
                    o3_rfwd.as_ptr(),
                    o3_rfwd.len(),
                    o3_rinv.as_ptr(),
                    inv4096.as_ptr(),
                    inv4096.len(),
                    inv_mod_p.as_ptr(),
                    inv_mod_p.len(),
                    rank1_flat.as_ptr(),
                    rank1_flat.len(),
                    coverer_bits_soa.as_ptr(),
                    coverer_bits_soa.len(),
                    masks_soa.as_ptr(),
                    masks_soa.len(),
                    coverers_soa.as_ptr(),
                    coverers_soa.len(),
                    err_buf.as_mut_ptr(),
                    err_buf.len(),
                    dev_buf.as_mut_ptr(),
                    dev_buf.len(),
                    gpu_util.min(100) as u32,
                )
            };
            if raw.is_null() {
                let msg = unsafe { CStr::from_ptr(err_buf.as_ptr()) }
                    .to_string_lossy()
                    .into_owned();
                return Err(msg);
            }
            let device_name = unsafe { CStr::from_ptr(dev_buf.as_ptr()) }
                .to_string_lossy()
                .into_owned();
            let mut logc = false;
            if logc_enabled_env() && cov_uniform_deg == 1 {
                if let Some(lt) = pre_logc.or_else(|| build_logc_tables(ct, kernel_nw)) {
                    if lt.l.len() == max_cov_deg {
                        let o3_log = logc_o3_table(&lt, ct.p, o3_rfwd, o3_rinv);
                        let ld_up = if logc_wintab_env() { logc_window_table(&lt.ld) } else { lt.ld.clone() };
                        let mut lerr = [0 as c_char; 512];
                        let rc = unsafe {
                            lr_metal_set_logc(
                                raw,
                                ld_up.as_ptr(),
                                ld_up.len(),
                                lt.exp.as_ptr(),
                                lt.exp.len(),
                                lt.log.as_ptr(),
                                lt.log.len(),
                                lt.l.as_ptr(),
                                lt.l.len(),
                                o3_log.as_ptr(),
                                o3_log.len(),
                                lerr.as_mut_ptr(),
                                lerr.len(),
                            )
                        };
                        logc = rc == 0;
                        if !logc && std::env::var("LR_GPU_DEBUG").is_ok() {
                            let msg = unsafe { CStr::from_ptr(lerr.as_ptr()) }.to_string_lossy().into_owned();
                            eprintln!("GPUDBG logc disabled: {msg}");
                        }
                    }
                }
            }
            Ok(Self {
                raw,
                device_name,
                nw32,
                cov_nw32,
                kernel_nw,
                item_bytes,
                half: ct.half as u32,
                n: ct.n as u32,
                p: ct.p,
                o3_len: o3_rfwd.len() as u32,
                rank1_stride: rank1_stride as u32,
                num_rho: num_rho as u32,
                max_cov_deg: max_cov_deg as u32,
                cov_uniform_deg,
                logc,
            })
        }
    }

    pub fn set_slot_warm_w(&self, slot: usize, data: &[u8]) {
        #[cfg(any(target_os = "macos", feature = "cuda"))]
        unsafe {
            let _ = lr_metal_slot_set_warm_w(self.raw, slot as u32, data.as_ptr(), data.len());
        }
        #[cfg(not(any(target_os = "macos", feature = "cuda")))]
        let _ = (slot, data);
    }

    pub fn launch_slot(
        &self,
        slot: usize,
        items: &[GpuWorkItem],
        cfg: GpuLaunchConfig,
        max_leaves: u32,
        max_overflow: u32,
    ) -> Result<SlotTicket, String> {
        #[cfg(not(any(target_os = "macos", feature = "cuda")))]
        {
            let _ = (slot, items, cfg, max_leaves, max_overflow);
            Err("GPU DFS requires macOS (Metal) or --features cuda".to_string())
        }
        #[cfg(any(target_os = "macos", feature = "cuda"))]
        {
            let num_items = items.len() as u32;
            if num_items == 0 {
                return Ok(SlotTicket {
                    slot,
                    num_items: 0,
                    max_leaves,
                    max_overflow,
                });
            }
            let mut items_ptr: *mut u8 = std::ptr::null_mut();
            let mut err_buf = [0 as c_char; 512];
            let rc = unsafe {
                lr_metal_slot_prepare(
                    self.raw,
                    slot as u32,
                    num_items,
                    max_leaves,
                    max_overflow,
                    &mut items_ptr,
                    err_buf.as_mut_ptr(),
                    err_buf.len(),
                )
            };
            if rc != 0 {
                let msg = unsafe { CStr::from_ptr(err_buf.as_ptr()) }
                    .to_string_lossy()
                    .into_owned();
                return Err(msg);
            }
            let knw = self.kernel_nw;
            let stride = self.item_bytes;
            let knw4 = knw * 4;
            let knw8 = knw * 8;
            unsafe {
                let mut tmp = [0u8; 256];
                if stride <= tmp.len() {
                    let tp = tmp.as_mut_ptr();
                    for (idx, it) in items.iter().enumerate() {
                        std::ptr::copy_nonoverlapping(it.covered.as_ptr() as *const u8, tp, knw4);
                        std::ptr::copy_nonoverlapping(it.forb.as_ptr() as *const u8, tp.add(knw4), knw4);
                        std::ptr::copy_nonoverlapping(it.acc.as_ptr() as *const u8, tp.add(knw8), 44);
                        let tail: [u16; 10] = [
                            it.tau, it.t2, it.rem, it.depth, it.branch_t,
                            it.cand_pos, it.rho, it.sigma, it.t1, it._pad,
                        ];
                        std::ptr::copy_nonoverlapping(tail.as_ptr() as *const u8, tp.add(knw8 + 44), 20);
                        std::ptr::copy_nonoverlapping(tp, items_ptr.add(idx * stride), stride);
                    }
                } else {
                    for (idx, it) in items.iter().enumerate() {
                        let base = items_ptr.add(idx * stride);
                        std::ptr::copy_nonoverlapping(it.covered.as_ptr() as *const u8, base, knw4);
                        std::ptr::copy_nonoverlapping(it.forb.as_ptr() as *const u8, base.add(knw4), knw4);
                        std::ptr::copy_nonoverlapping(it.acc.as_ptr() as *const u8, base.add(knw8), 44);
                        let tail: [u16; 10] = [
                            it.tau, it.t2, it.rem, it.depth, it.branch_t,
                            it.cand_pos, it.rho, it.sigma, it.t1, it._pad,
                        ];
                        std::ptr::copy_nonoverlapping(tail.as_ptr() as *const u8, base.add(knw8 + 44), 20);
                    }
                }
            }
            let params = GpuParams {
                n: self.n,
                half: self.half,
                nw32: self.nw32,
                cov_nw32: self.cov_nw32,
                unit_prop: u32::from(cfg.unit_prop),
                use_wgain: cfg.use_wgain,
                use_branch4: u32::from(cfg.use_branch4),
                use_hw: cfg.use_hw,
                step_budget: cfg.step_budget,
                max_leaves,
                max_overflow,
                num_items,
                p: self.p,
                o3_len: self.o3_len,
                rank1_stride: self.rank1_stride,
                num_rho: self.num_rho,
                wgain_rounds: cfg.wgain_rounds,
                wgain_min_rem: cfg.wgain_min_rem,
                gpu_flags: cfg.gpu_flags,
                p_barrett: if self.p > 0 { ((1u64 << 32) / self.p as u64) as u32 } else { 0 },
                max_cov_deg: self.max_cov_deg,
                cov_uniform_deg: self.cov_uniform_deg,
            };
            let rc2 = unsafe {
                lr_metal_slot_commit(
                    self.raw,
                    slot as u32,
                    &params,
                    err_buf.as_mut_ptr(),
                    err_buf.len(),
                )
            };
            if rc2 != 0 {
                let msg = unsafe { CStr::from_ptr(err_buf.as_ptr()) }
                    .to_string_lossy()
                    .into_owned();
                return Err(msg);
            }
            Ok(SlotTicket {
                slot,
                num_items,
                max_leaves,
                max_overflow,
            })
        }
    }

    pub fn collect_slot(
        &self,
        ticket: SlotTicket,
        leaves_out: &mut Vec<GpuLeaf>,
        ov_out: &mut Vec<GpuWorkItem>,
    ) -> Result<SlotCollectStatus, String> {
        #[cfg(not(any(target_os = "macos", feature = "cuda")))]
        {
            let _ = (ticket, leaves_out, ov_out);
            Err("GPU DFS requires macOS (Metal) or --features cuda".to_string())
        }
        #[cfg(any(target_os = "macos", feature = "cuda"))]
        {
            if ticket.num_items == 0 {
                return Ok(SlotCollectStatus::Ok {
                    nodes: 0,
                    prunes: 0,
                });
            }
            let mut leaves_ptr: *const GpuLeaf = std::ptr::null();
            let mut ov_ptr: *const u8 = std::ptr::null();
            let mut raw_leaves = 0u32;
            let mut raw_ov = 0u32;
            let mut nodes = 0u64;
            let mut prunes = 0u64;
            let mut err_buf = [0 as c_char; 512];
            let rc = unsafe {
                lr_metal_slot_wait(
                    self.raw,
                    ticket.slot as u32,
                    &mut leaves_ptr,
                    &mut raw_leaves,
                    &mut ov_ptr,
                    &mut raw_ov,
                    &mut nodes,
                    &mut prunes,
                    err_buf.as_mut_ptr(),
                    err_buf.len(),
                )
            };
            if rc != 0 {
                let msg = unsafe { CStr::from_ptr(err_buf.as_ptr()) }
                    .to_string_lossy()
                    .into_owned();
                return Err(msg);
            }
            if raw_leaves > ticket.max_leaves || raw_ov > ticket.max_overflow {
                return Ok(SlotCollectStatus::Truncated { raw_leaves, raw_ov });
            }
            if raw_leaves > 0 && !leaves_ptr.is_null() {
                let sl = unsafe { std::slice::from_raw_parts(leaves_ptr, raw_leaves as usize) };
                leaves_out.extend_from_slice(sl);
            }
            if raw_ov > 0 && !ov_ptr.is_null() {
                let knw = self.kernel_nw;
                let stride = self.item_bytes;
                ov_out.reserve(raw_ov as usize);
                unsafe {
                    for idx in 0..(raw_ov as usize) {
                        let base = ov_ptr.add(idx * stride);
                        let mut covered = [0u32; ITEM_WORDS];
                        let mut forb = [0u32; ITEM_WORDS];
                        let mut acc = [0u16; 22];
                        let mut tail = [0u16; 10];
                        std::ptr::copy_nonoverlapping(
                            base,
                            covered.as_mut_ptr() as *mut u8,
                            knw * 4,
                        );
                        std::ptr::copy_nonoverlapping(
                            base.add(knw * 4),
                            forb.as_mut_ptr() as *mut u8,
                            knw * 4,
                        );
                        std::ptr::copy_nonoverlapping(
                            base.add(knw * 8),
                            acc.as_mut_ptr() as *mut u8,
                            44,
                        );
                        std::ptr::copy_nonoverlapping(
                            base.add(knw * 8 + 44),
                            tail.as_mut_ptr() as *mut u8,
                            20,
                        );
                        ov_out.push(GpuWorkItem {
                            covered,
                            forb,
                            acc,
                            tau: tail[0],
                            t2: tail[1],
                            rem: tail[2],
                            depth: tail[3],
                            branch_t: tail[4],
                            cand_pos: tail[5],
                            rho: tail[6],
                            sigma: tail[7],
                            t1: tail[8],
                            _pad: 0xFFFF,
                            warm_w_id: u32::MAX,
                        });
                    }
                }
            }
            Ok(SlotCollectStatus::Ok { nodes, prunes })
        }
    }

    /// Safely recovers a truncated slot execution by splitting `items` or growing buffer limits
    /// so no emitted leaves or overflow frames can ever be dropped.
    pub fn recover_truncated_batch(
        &self,
        slot: usize,
        items: &[GpuWorkItem],
        cfg: GpuLaunchConfig,
        cur_max_leaves: u32,
        cur_max_ov: u32,
        raw_leaves: u32,
        raw_ov: u32,
        leaves_out: &mut Vec<GpuLeaf>,
        ov_out: &mut Vec<GpuWorkItem>,
    ) -> Result<(u64, u64), String> {
        // First, try halving the input slice whenever there are >= 2 items
        if items.len() >= 2 {
            let mid = items.len() / 2;
            let (n1, p1) = self.run_batch_zero_drop(
                slot,
                &items[..mid],
                cfg,
                cur_max_leaves,
                cur_max_ov.max((mid as u32).saturating_mul(16).saturating_add(8192)),
                leaves_out,
                ov_out,
            )?;
            let (n2, p2) = self.run_batch_zero_drop(
                slot,
                &items[mid..],
                cfg,
                cur_max_leaves,
                cur_max_ov.max(((items.len() - mid) as u32).saturating_mul(16).saturating_add(8192)),
                leaves_out,
                ov_out,
            )?;
            return Ok((n1 + n2, p1 + p2));
        }

        // Single-item burst: grow buffer bounds cleanly up to HARD_MAX_BUF
        let next_leaves = raw_leaves.max(cur_max_leaves.saturating_mul(2)).min(HARD_MAX_BUF);
        let next_ov = raw_ov.max(cur_max_ov.saturating_mul(2)).min(HARD_MAX_BUF);
        if next_leaves <= cur_max_leaves && next_ov <= cur_max_ov {
            return Err(format!(
                "Metal GPU batch exceeded HARD_MAX_BUF ({HARD_MAX_BUF}): raw_leaves={raw_leaves}, raw_ov={raw_ov}"
            ));
        }
        self.run_batch_zero_drop(slot, items, cfg, next_leaves, next_ov, leaves_out, ov_out)
    }

    pub fn run_batch_zero_drop(
        &self,
        slot: usize,
        items: &[GpuWorkItem],
        cfg: GpuLaunchConfig,
        max_leaves: u32,
        max_overflow: u32,
        leaves_out: &mut Vec<GpuLeaf>,
        ov_out: &mut Vec<GpuWorkItem>,
    ) -> Result<(u64, u64), String> {
        if items.is_empty() {
            return Ok((0, 0));
        }
        let ticket = self.launch_slot(slot, items, cfg, max_leaves, max_overflow)?;
        match self.collect_slot(ticket, leaves_out, ov_out)? {
            SlotCollectStatus::Ok { nodes, prunes } => Ok((nodes, prunes)),
            SlotCollectStatus::Truncated { raw_leaves, raw_ov } => {
                self.recover_truncated_batch(
                    slot,
                    items,
                    cfg,
                    max_leaves,
                    max_overflow,
                    raw_leaves,
                    raw_ov,
                    leaves_out,
                    ov_out,
                )
            }
        }
    }

    pub fn run_batch_with_limits(
        &self,
        items: &[GpuWorkItem],
        cfg: GpuLaunchConfig,
        max_leaves: u32,
        max_overflow: u32,
    ) -> Result<GpuBatchOutput, String> {
        let mut leaves = Vec::new();
        let mut overflow = Vec::new();
        let (nodes, prunes) = self.run_batch_zero_drop(
            0,
            items,
            cfg,
            max_leaves,
            max_overflow,
            &mut leaves,
            &mut overflow,
        )?;
        Ok(GpuBatchOutput {
            leaves,
            overflow,
            nodes,
            prunes,
        })
    }

    pub fn run_batch(
        &self,
        items: &[GpuWorkItem],
        unit_prop: bool,
        use_wgain: u32,
        use_branch4: bool,
        use_hw: u32,
        step_budget: u32,
    ) -> Result<GpuBatchOutput, String> {
        let max_ov = (items.len() * 16 + 8192).min(HARD_MAX_BUF as usize) as u32;
        self.run_batch_with_limits(
            items,
            GpuLaunchConfig {
                unit_prop,
                use_wgain,
                use_branch4,
                use_hw,
                step_budget,
                wgain_rounds: if use_wgain >= 3 { 4 } else { 1 },
                wgain_min_rem: 3,
                gpu_flags: 7,
            },
            DEFAULT_MAX_LEAVES,
            max_ov,
        )
    }
}

#[cfg(test)]
mod logc_tests {
    use super::*;

    fn bit(bs: &BitSet, i: usize) -> bool {
        (bs.w[i >> 6] >> (i & 63)) & 1 != 0
    }

    /// LogCDFS host tables reproduce every legacy GPU table exactly (masks, coverer_bits,
    /// coverer lists) through the kernel's own window / coverer formulas, for all kernel widths.
    #[test]
    fn logc_tables_reproduce_legacy_cover_tables() {
        for &(n, p) in &[(11usize, 163u32), (13, 139), (17, 661), (19, 887), (20, 1049)] {
            let ct = CoverTables::new(n, p);
            let m = ct.half;
            let cov_nw32 = ((m + 1 + 31) / 32).max(1) as u32;
            let knw = select_kernel_nw(m, cov_nw32);
            let lt = build_logc_tables(&ct, knw).expect("prime p must give LogCDFS tables");
            assert_eq!(lt.exp.len(), m);
            assert_eq!(lt.l.len(), ct.coverers[0].len());
            let tab = logc_window_table(&lt.ld);
            let win = |a: usize, w: usize| -> u32 { tab[a + m - 1 + 32 * w] };
            let exp = |x: usize| lt.exp[x] as usize;
            // masks(v) at speed position sp = log(v)+1, time position j = log(t+1).
            for sp in 1..=m {
                let v = exp(sp - 1);
                for j in 0..m {
                    let t = exp(j) - 1;
                    let got = (win(sp, j >> 5) >> (j & 31)) & 1 != 0;
                    assert_eq!(got, bit(&ct.masks[v], t), "p={p} masks v={v} t={t}");
                }
            }
            // coverer_bits(t) as a speed bitset, and the coverer list formula.
            for j in 0..m {
                let t = exp(j) - 1;
                for sp in 1..=m {
                    let v = exp(sp - 1);
                    let got = (win(j, sp >> 5) >> (sp & 31)) & 1 != 0;
                    assert_eq!(got, bit(&ct.coverer_bits[t], v), "p={p} coverer_bits t={t} v={v}");
                }
                let mut via_l: Vec<u16> = lt
                    .l
                    .iter()
                    .map(|&l| {
                        let x = (l as usize + m - j) % m;
                        exp(x) as u16
                    })
                    .collect();
                via_l.sort_unstable();
                let mut legacy = ct.coverers[t].clone();
                legacy.sort_unstable();
                assert_eq!(via_l, legacy, "p={p} coverers t={t}");
            }
            // Window table must cover the largest offset the kernel can request.
            assert!(2 * m - 1 + 32 * (knw - 1) < tab.len());
        }
    }

    #[test]
    fn logc_tables_reject_composite_moduli() {
        for &(n, q) in &[(11usize, 121u32), (12, 125), (11, 169)] {
            let ct = CoverTables::new(n, q);
            assert!(build_logc_tables(&ct, 20).is_none(), "q={q} must keep the legacy kernel");
        }
    }

    #[test]
    fn logc_o3_table_matches_modular_products() {
        let ct = CoverTables::new(17, 661);
        let lt = build_logc_tables(&ct, 12).unwrap();
        let m = ct.half;
        let rf: Vec<u16> = ct.coverers[5].clone();
        let ri: Vec<u16> = rf.iter().map(|&r| crate::math::mod_inv(r as u32, 661).unwrap() as u16).collect();
        let o3 = logc_o3_table(&lt, 661, &rf, &ri);
        for (idx, &r) in rf.iter().enumerate() {
            for v in 1..=m {
                let prod = fold_u64(v as u64 * r as u64, 661) as usize;
                let lpos = (lt.log[v] as usize + o3[idx] as usize) % m;
                assert_eq!(lt.exp[lpos] as usize, prod);
            }
        }
    }
}
