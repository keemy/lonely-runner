//! Zero-dependency Metal GPU bridge (`LR_GPU=1`) for M5 Max / Apple Silicon SIMD-group-cooperative
//! level-1 cover DFS.

use std::ffi::{CStr, CString};
use std::os::raw::{c_char, c_int, c_void};

use crate::bitset::BitSet;
use crate::math::{CoverTables, MAX_N};

const MSL_SOURCE: &str = include_str!("../metal/cover_dfs.metal");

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
    pub step_budget: u32,
    pub max_leaves: u32,
    pub max_overflow: u32,
    pub num_items: u32,
    pub _pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct GpuWorkItem {
    pub covered: [u32; 16],
    pub forb: [u32; 16],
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
        let mut cov32 = [0u32; 16];
        let mut forb32 = [0u32; 16];
        for i in 0..8 {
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
        let mut cov32 = [0u32; 16];
        let mut forb32 = [0u32; 16];
        for i in 0..NW.min(8) {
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

    fn lr_metal_run_batch(
        ctx_ptr: *mut c_void,
        params_in: *const GpuParams,
        items: *const GpuWorkItem,
        num_items: u32,
        overflow_out: *mut GpuWorkItem,
        max_overflow: u32,
        out_overflow_cnt: *mut u32,
        leaves_out: *mut GpuLeaf,
        max_leaves: u32,
        out_leaf_cnt: *mut u32,
        out_nodes: *mut u64,
        out_prunes: *mut u64,
        err_buf: *mut c_char,
        err_len: usize,
    ) -> c_int;

    fn lr_metal_destroy(ctx_ptr: *mut c_void);
}

pub struct MetalDfsContext {
    raw: *mut c_void,
    pub device_name: String,
    pub nw32: u32,
    pub cov_nw32: u32,
    pub half: u32,
    pub n: u32,
}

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

fn bitset_to_u32_16(bs: &BitSet) -> [u32; 16] {
    let mut out = [0u32; 16];
    for i in 0..8 {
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
            let mut masks = vec![0u32; (ct.half + 1) * 16];
            for v in 0..=ct.half {
                let words = bitset_to_u32_16(&ct.masks[v]);
                masks[v * 16..(v + 1) * 16].copy_from_slice(&words);
            }
            let mut coverer_bits = vec![0u32; ct.half * 16];
            for t in 0..ct.half {
                let words = bitset_to_u32_16(&ct.coverer_bits[t]);
                coverer_bits[t * 16..(t + 1) * 16].copy_from_slice(&words);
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
            let nw32 = ((ct.half + 31) / 32).max(1) as u32;
            let cov_nw32 = ((ct.half + 1 + 31) / 32).max(1) as u32;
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

    pub fn run_batch(
        &self,
        items: &[GpuWorkItem],
        unit_prop: bool,
        use_wgain: bool,
        use_branch4: bool,
        step_budget: u32,
    ) -> Result<GpuBatchOutput, String> {
        #[cfg(not(target_os = "macos"))]
        {
            let _ = (items, unit_prop, use_wgain, use_branch4, step_budget);
            Err("Metal GPU DFS is only supported on macOS".to_string())
        }
        #[cfg(target_os = "macos")]
        {
            if items.is_empty() {
                return Ok(GpuBatchOutput {
                    leaves: Vec::new(),
                    overflow: Vec::new(),
                    nodes: 0,
                    prunes: 0,
                });
            }
            let num_items = items.len() as u32;
            let max_overflow = (items.len() * 14 + 4096) as u32;
            let max_leaves = 262_144u32;

            let params = GpuParams {
                n: self.n,
                half: self.half,
                nw32: self.nw32,
                cov_nw32: self.cov_nw32,
                unit_prop: u32::from(unit_prop),
                use_wgain: u32::from(use_wgain),
                use_branch4: u32::from(use_branch4),
                step_budget,
                max_leaves,
                max_overflow,
                num_items,
                _pad: 0,
            };

            let mut overflow_out = vec![
                GpuWorkItem {
                    covered: [0; 16],
                    forb: [0; 16],
                    acc: [0; 24],
                    rem: 0,
                    depth: 0,
                    branch_t: 0,
                    cand_pos: 0,
                };
                max_overflow as usize
            ];
            let mut leaves_out = vec![GpuLeaf { acc: [0; 24] }; max_leaves as usize];
            let mut out_ov_cnt = 0u32;
            let mut out_leaf_cnt = 0u32;
            let mut out_nodes = 0u64;
            let mut out_prunes = 0u64;
            let mut err_buf = [0 as c_char; 512];

            let rc = unsafe {
                lr_metal_run_batch(
                    self.raw,
                    &params,
                    items.as_ptr(),
                    num_items,
                    overflow_out.as_mut_ptr(),
                    max_overflow,
                    &mut out_ov_cnt,
                    leaves_out.as_mut_ptr(),
                    max_leaves,
                    &mut out_leaf_cnt,
                    &mut out_nodes,
                    &mut out_prunes,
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
            leaves_out.truncate(out_leaf_cnt as usize);
            overflow_out.truncate(out_ov_cnt as usize);
            Ok(GpuBatchOutput {
                leaves: leaves_out,
                overflow: overflow_out,
                nodes: out_nodes,
                prunes: out_prunes,
            })
        }
    }
}
