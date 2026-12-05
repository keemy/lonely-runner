//! Zero-copy double-buffered Metal GPU bridge (`LR_GPU=1`) for M5 Max / Apple Silicon
//! SIMD-group-cooperative level-1 cover DFS (`p ≤ 1280`, up to `20 × u32` bitsets).

use std::ffi::{CStr, CString};
use std::os::raw::{c_char, c_int, c_void};

use crate::bitset::BitSet;
use crate::math::{CoverTables, MAX_N};

const MSL_SOURCE: &str = include_str!("../metal/cover_dfs.metal");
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
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct GpuWorkItem {
    pub covered: [u32; ITEM_WORDS],
    pub forb: [u32; ITEM_WORDS],
    pub acc: [u16; 24],
    pub rem: u16,
    pub depth: u16,
    pub branch_t: u16,
    pub cand_pos: u16,
}

impl GpuWorkItem {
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
        let mut acc16 = [0u16; 24];
        for i in 0..depth.min(24) {
            acc16[i] = acc[i] as u16;
        }
        Self {
            covered: cov32,
            forb: forb32,
            acc: acc16,
            rem: rem as u16,
            depth: depth as u16,
            branch_t: 0xFFFF,
            cand_pos: 0,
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
        let mut acc16 = [0u16; 24];
        for i in 0..depth.min(24) {
            acc16[i] = acc[i] as u16;
        }
        Self {
            covered: cov32,
            forb: forb32,
            acc: acc16,
            rem: rem as u16,
            depth: depth as u16,
            branch_t: 0xFFFF,
            cand_pos: 0,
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

#[cfg(target_os = "macos")]
unsafe extern "C" {
    fn lr_metal_init(
        msl_source: *const c_char,
        half_p: u32,
        cov_nw32: u32,
        masks: *const u32,
        masks_len: usize,
        coverer_bits: *const u32,
        coverer_bits_len: usize,
        coverers_flat: *const u16,
        coverers_flat_len: usize,
        coverers_off: *const u32,
        coverers_off_len: usize,
        err_buf: *mut c_char,
        err_len: usize,
        dev_name_out: *mut c_char,
        dev_name_len: usize,
    ) -> *mut c_void;

    fn lr_metal_slot_prepare(
        ctx: *mut c_void,
        slot: u32,
        num_items: u32,
        max_leaves: u32,
        max_overflow: u32,
        items_ptr_out: *mut *mut GpuWorkItem,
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
        ov_ptr_out: *mut *const GpuWorkItem,
        raw_ov_out: *mut u32,
        nodes_out: *mut u64,
        prunes_out: *mut u64,
        err_buf: *mut c_char,
        err_len: usize,
    ) -> c_int;

    fn lr_metal_destroy(ctx: *mut c_void);
}

pub struct MetalDfsContext {
    raw: *mut c_void,
    pub device_name: String,
    pub nw32: u32,
    pub cov_nw32: u32,
    pub half: u32,
    pub n: u32,
}

// Objective-C Metal objects and slot mutexes inside LrMetalCtx are thread-safe.
unsafe impl Send for MetalDfsContext {}
unsafe impl Sync for MetalDfsContext {}

impl Drop for MetalDfsContext {
    fn drop(&mut self) {
        #[cfg(target_os = "macos")]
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
    pub use_wgain: bool,
    pub use_branch4: bool,
    pub use_hw: u32,
    pub step_budget: u32,
}

fn bitset_to_u32_20(bs: &BitSet) -> [u32; ITEM_WORDS] {
    let mut out = [0u32; ITEM_WORDS];
    for i in 0..10 {
        out[2 * i] = bs.w[i] as u32;
        out[2 * i + 1] = (bs.w[i] >> 32) as u32;
    }
    out
}

impl MetalDfsContext {
    pub fn new(ct: &CoverTables) -> Result<Self, String> {
        #[cfg(not(target_os = "macos"))]
        {
            let _ = ct;
            Err("Metal GPU DFS is only supported on macOS".to_string())
        }
        #[cfg(target_os = "macos")]
        {
            let nw32 = ((ct.half + 31) / 32).max(1) as u32;
            let cov_nw32 = ((ct.half + 1 + 31) / 32).max(1) as u32;
            let mut masks = vec![0u32; (ct.half + 1) * ITEM_WORDS];
            for v in 0..=ct.half {
                let words = bitset_to_u32_20(&ct.masks[v]);
                masks[v * ITEM_WORDS..(v + 1) * ITEM_WORDS].copy_from_slice(&words);
            }
            let mut coverer_bits = vec![0u32; ct.half * ITEM_WORDS];
            for t in 0..ct.half {
                let words = bitset_to_u32_20(&ct.coverer_bits[t]);
                coverer_bits[t * ITEM_WORDS..(t + 1) * ITEM_WORDS].copy_from_slice(&words);
            }
            let mut coverers_flat = Vec::new();
            let mut coverers_off = Vec::with_capacity(ct.half + 1);
            for t in 0..ct.half {
                coverers_off.push(coverers_flat.len() as u32);
                coverers_flat.extend_from_slice(&ct.coverers[t]);
            }
            coverers_off.push(coverers_flat.len() as u32);

            let c_src = CString::new(MSL_SOURCE).map_err(|e| e.to_string())?;
            let mut err_buf = [0 as c_char; 512];
            let mut dev_buf = [0 as c_char; 128];

            let raw = unsafe {
                lr_metal_init(
                    c_src.as_ptr(),
                    ct.half as u32,
                    cov_nw32,
                    masks.as_ptr(),
                    masks.len(),
                    coverer_bits.as_ptr(),
                    coverer_bits.len(),
                    coverers_flat.as_ptr(),
                    coverers_flat.len(),
                    coverers_off.as_ptr(),
                    coverers_off.len(),
                    err_buf.as_mut_ptr(),
                    err_buf.len(),
                    dev_buf.as_mut_ptr(),
                    dev_buf.len(),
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
            Ok(Self {
                raw,
                device_name,
                nw32,
                cov_nw32,
                half: ct.half as u32,
                n: ct.n as u32,
            })
        }
    }

    pub fn launch_slot(
        &self,
        slot: usize,
        items: &[GpuWorkItem],
        cfg: GpuLaunchConfig,
        max_leaves: u32,
        max_overflow: u32,
    ) -> Result<SlotTicket, String> {
        #[cfg(not(target_os = "macos"))]
        {
            let _ = (slot, items, cfg, max_leaves, max_overflow);
            Err("Metal GPU DFS is only supported on macOS".to_string())
        }
        #[cfg(target_os = "macos")]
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
            let mut items_ptr: *mut GpuWorkItem = std::ptr::null_mut();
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
            unsafe {
                std::ptr::copy_nonoverlapping(items.as_ptr(), items_ptr, items.len());
            }
            let params = GpuParams {
                n: self.n,
                half: self.half,
                nw32: self.nw32,
                cov_nw32: self.cov_nw32,
                unit_prop: u32::from(cfg.unit_prop),
                use_wgain: u32::from(cfg.use_wgain),
                use_branch4: u32::from(cfg.use_branch4),
                use_hw: cfg.use_hw,
                step_budget: cfg.step_budget,
                max_leaves,
                max_overflow,
                num_items,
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
        #[cfg(not(target_os = "macos"))]
        {
            let _ = (ticket, leaves_out, ov_out);
            Err("Metal GPU DFS is only supported on macOS".to_string())
        }
        #[cfg(target_os = "macos")]
        {
            if ticket.num_items == 0 {
                return Ok(SlotCollectStatus::Ok {
                    nodes: 0,
                    prunes: 0,
                });
            }
            let mut leaves_ptr: *const GpuLeaf = std::ptr::null();
            let mut ov_ptr: *const GpuWorkItem = std::ptr::null();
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
                let so = unsafe { std::slice::from_raw_parts(ov_ptr, raw_ov as usize) };
                ov_out.extend_from_slice(so);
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
        use_wgain: bool,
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
            },
            DEFAULT_MAX_LEAVES,
            max_ov,
        )
    }
}
