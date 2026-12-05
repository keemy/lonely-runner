//! 18-core multithreaded modular sieve solver, CRT splitter, prime surveyor,
//! and verified `CoverCert` / `LiftCert` generator.

use std::collections::{HashSet, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant};

use crate::bitset::{BitSet, SmallBitSet};
use crate::cert::{CoverCert, LiftCert};
use crate::math::{CoverTables, LevelTables, MAX_N, compute_fix0_schedule, gcd};

/// Precomputed reciprocals `1.0 / (i as f64)` for `1 <= i <= 640` (exact IEEE-754 parity with `1.0 / (mx as f64)`).
const INV_F64: [f64; 641] = {
    let mut t = [0.0f64; 641];
    let mut i = 1usize;
    while i <= 640 {
        t[i] = 1.0 / (i as f64);
        i += 1;
    }
    t
};

/// Capacity pruning level for `cover_dfs` (0 = off, 1 = top-`rem` capacity cut,
/// 2 = additionally the weighted-dual cut). Overridden by env `LR_CAP` in `main.rs`.
pub static CAP_PRUNE: AtomicUsize = AtomicUsize::new(2);
/// Apply the capacity cuts only at nodes with at least this many speeds still to choose
/// (env `LR_CAP_MIN_REM`, default 2 = everywhere it can help).
pub static CAP_MIN_REM: AtomicUsize = AtomicUsize::new(2);
/// Lift-subtree prune (default on; env `LR_LIFT_PRUNE=0` disables).
pub static LIFT_PRUNE: AtomicBool = AtomicBool::new(true);
/// R24 packing-dual LP cut minimum `rem` (0 = off; env `LR_LPCUT`).
pub static LPCUT: AtomicUsize = AtomicUsize::new(0);
/// R24 packing-dual LP cut maximum `rem` (default 20; env `LR_LPCUT_MAX`).
pub static LPCUT_MAX: AtomicUsize = AtomicUsize::new(20);
/// R24 warm-start LP from parent tableau (0 = off; env `LR_LPWARM=1`).
pub static LPWARM: AtomicUsize = AtomicUsize::new(0);
/// R24 LP reduced-cost fixing (0 = off; env `LR_LPRCF=1`).
pub static LPRCF: AtomicUsize = AtomicUsize::new(0);
/// Track #1 active-set / lazy-row LP solver (0 = off; env `LR_LPACTIVE=1`).
pub static LPACTIVE: AtomicUsize = AtomicUsize::new(0);
/// Track #3A 0-1/2 Chvatal-Gomory packing cuts (0 = off, 1 = near-threshold rem-bound<=0.5, 2 = always; env `LR_LPCUTS`).
pub static LPCUTS: AtomicUsize = AtomicUsize::new(0);
/// Track #3B branching & sibling ordering (0 = MRV default, 1 = DualMrv, 2 = Cap2Strong, 3 = LpDualStrong; env `LR_BRANCH`).
pub static BRANCH_MODE: AtomicUsize = AtomicUsize::new(0);
/// Task S7 sbdd4-style weighted-gain `(B)/(E)` pruning (0 = off, 1 = InvDeg, 2 = InvDegSq, 3 = IterDual; env `LR_WGAIN`).
pub static WGAIN: AtomicUsize = AtomicUsize::new(0);
/// Minimum `rem` at which `wgain` runs (default 3; env `LR_WGAIN_MIN_REM`).
pub static WGAIN_MIN_REM: AtomicUsize = AtomicUsize::new(3);
/// Forced-speed unit propagation (`deg[t] == 1`) in `cover_dfs`: 0 = off, 1 = on, 2 = auto (on when `wgain > 0 || cap >= 2`; env `LR_UNIT_PROP`).
pub static UNIT_PROP: AtomicUsize = AtomicUsize::new(2);
/// Adaptive `LR_ORDERLY=auto` / `LR_ORDERLY_AUTO=1` mode.
pub static ORDERLY_AUTO: AtomicBool = AtomicBool::new(false);
/// Algebraic Cayley disjointness clique packing pruning (`0=off`, `1=static Cayley`, `2=dynamic + |K|==rem fixing`; env `LR_CLIQUE`).
pub static CLIQUE_MODE: AtomicUsize = AtomicUsize::new(0);
/// Hunter-Worsley star overlap tightening (`0=off`, `1=unweighted`, `2=unweighted + weighted inside wgain`; env `LR_HW`).
pub static HW_MODE: AtomicUsize = AtomicUsize::new(0);
/// Metal GPU hybrid cover DFS offload (`0=off`, `1=on`; env `LR_GPU`).
pub static GPU_MODE: AtomicUsize = AtomicUsize::new(0);
/// Remaining depth `rem` cutoff for handing subtrees from CPU to Metal GPU (`0=auto`; env `LR_GPU_REM`).
pub static GPU_REM: AtomicUsize = AtomicUsize::new(0);
/// Max queued GPU work items per thread flush / batch size (`env LR_GPU_BATCH`, default `65536`).
pub static GPU_BATCH: AtomicUsize = AtomicUsize::new(65_536);
/// Step budget per GPU work item before overflow-splitting (`env LR_GPU_STEPS`, default `4096`).
pub static GPU_STEPS: AtomicUsize = AtomicUsize::new(4_096);
/// Allow idle CPU threads to steal fresh frontier items concurrently with GPU (`env LR_GPU_CPU_STEAL`, default `1`).
pub static GPU_CPU_STEAL: AtomicUsize = AtomicUsize::new(1);
/// Targeted x5 follow-up lift check on `n == 19` `u* = (1..17, 19, 36)` survivors when `5 ∤ ell` (`env LR_U19_LIFT5`, default `0`).
pub static U19_LIFT5: AtomicUsize = AtomicUsize::new(0);
/// Exact witness-MRV domain partitioning (`dom_dfs`) for final prime-step lifts `5 <= c <= 7` (`env LR_DOM_LIFT`, default `1`).
pub static DOM_LIFT: AtomicUsize = AtomicUsize::new(1);

struct LpwBufs {
    stack: Vec<crate::lpw::LpState>,
    y: Vec<f64>,
    d: Vec<crate::lpw::F>,
    rk: Vec<crate::lpw::F>,
    yt: Vec<f64>,
}

struct ActiveLpBufs {
    scratch: crate::lp_active::ActiveLpScratch,
    rows: Vec<Vec<u16>>,
    valid: Vec<bool>,
}

thread_local! {
    static LPW: std::cell::RefCell<LpwBufs> = std::cell::RefCell::new(LpwBufs {
        stack: vec![crate::lpw::LpState::default(); MAX_N + 2],
        y: Vec::new(),
        d: Vec::new(),
        rk: Vec::new(),
        yt: vec![0.0; 648],
    });
    static LP_SCR: std::cell::RefCell<crate::lp::LpScratch> = std::cell::RefCell::new(crate::lp::LpScratch::new());
    static LP_ACTIVE: std::cell::RefCell<ActiveLpBufs> = std::cell::RefCell::new(ActiveLpBufs {
        scratch: crate::lp_active::ActiveLpScratch::new(),
        rows: vec![Vec::new(); MAX_N + 2],
        valid: vec![false; MAX_N + 2],
    });
    static LP_CG: std::cell::RefCell<crate::lp_cuts::CgScratch> = std::cell::RefCell::new(crate::lp_cuts::CgScratch::default());
    static WGAIN_SCR: std::cell::RefCell<crate::wgain::WGainScratch> = std::cell::RefCell::new(crate::wgain::WGainScratch::new());
}

fn lpw_reset(active: bool) {
    if active {
        LPW.with(|c| {
            for st in c.borrow_mut().stack.iter_mut() {
                st.valid = false;
            }
        });
    }
}

fn lp_active_reset(active: bool) {
    if active {
        LP_ACTIVE.with(|c| {
            c.borrow_mut().valid.fill(false);
        });
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct SolverOpts {
    pub orderly_lvl: Option<u32>,
    pub orderly_leaf: Option<bool>,
    pub shard: Option<(usize, usize)>,
    pub wshift: Option<bool>,
    pub lpcut: Option<usize>,
    pub lpcut_max: Option<usize>,
    pub lpwarm: Option<bool>,
    pub lprcf: Option<bool>,
    pub lpactive: Option<bool>,
    pub lpcuts: Option<usize>,
    pub branch_mode: Option<usize>,
    pub wgain_mode: Option<usize>,
    pub wgain_min_rem: Option<usize>,
    pub unit_prop: Option<bool>,
    pub clique_mode: Option<usize>,
    pub hw_mode: Option<usize>,
    pub gpu_mode: Option<usize>,
    pub gpu_rem: Option<usize>,
    pub gpu_cpu_steal: Option<usize>,
    pub u19_lift5: Option<bool>,
    pub dom_lift: Option<bool>,
}

#[derive(Clone, Debug)]
pub struct SolveConfig {
    pub n: usize,
    pub p: u32,
    pub steps: Vec<u32>,
    pub use_ext: bool,
    pub threads: usize,
    /// Stop once this many survivors are collected (`1` = fast emptiness check).
    pub max_survivors: usize,
    /// Optional time budget (returns `timed_out = true` if exceeded).
    pub timeout: Option<Duration>,
    /// Optional work-splitting depth for multi-core parallelism (default 2).
    pub split_depth: usize,
}

#[derive(Clone, Debug, Default)]
pub struct SolveStats {
    pub empty: bool,
    pub timed_out: bool,
    pub cover_nodes: u64,
    pub cap_prunes: u64,
    pub lift_prunes: u64,
    pub level1_covers: u64,
    pub lift_checks: u64,
    pub fast_witness_hits: u64,
    pub full_witness_hits: u64,
    pub gcd_hits: u64,
    pub few_except_hits: u64,
    pub survivors: Vec<Vec<u32>>,
    pub elapsed: Duration,
    pub ell: u32,
    pub ell_fix: u32,
    pub lp_calls: u64,
    pub lp_prunes: u64,
    pub lp_fixed: u64,
    pub lp_iters: u64,
    pub lp_warms: u64,
    pub lp_setup_ns: u64,
    pub lp_solve_ns: u64,
    pub lp_rcf_ns: u64,
    pub lp_cg_calls: u64,
    pub lp_cg_prunes: u64,
    pub lp_cg_ns: u64,
    pub wgain_prunes: u64,
    pub wgain_dels: u64,
    pub clique_prunes: u64,
    pub clique_fixed: u64,
    pub hw_prunes: u64,
    pub gpu_nodes: u64,
    pub gpu_prunes: u64,
    pub gpu_batches: u64,
    pub gpu_items: u64,
    pub gpu_device: String,
}

#[derive(Clone)]
struct DfsNodeState {
    cv: [u16; 641],
    deg: [u16; 640],
}

impl DfsNodeState {
    fn new() -> Self {
        Self {
            cv: [0u16; 641],
            deg: [0u16; 640],
        }
    }
}

#[derive(Default)]
struct LocalStats {
    cap_prunes: u64,
    lift_prunes: u64,
    cover_nodes: u64,
    level1_covers: u64,
    lift_checks: u64,
    fast_witness_hits: u64,
    full_witness_hits: u64,
    gcd_hits: u64,
    few_except_hits: u64,
    survivors: Vec<Vec<u32>>,
    // O3 per-root-subtree forbid tables (cached per thread)
    of_valid: bool,
    of_rho: u16,
    of: Vec<BitSet>,
    // O5 lazy per-(rho, sigma) depth-3 MRV rank tables (cached per thread)
    o5_valid: bool,
    o5_rho: u16,
    o5_sigma: u16,
    o5_t2: usize,
    o5_rank2: Vec<u16>,
    leaf_dups: u64,
    lp_calls: u64,
    lp_prunes: u64,
    lp_fixed: u64,
    lp_iters: u64,
    lp_warms: u64,
    lp_setup_ns: u64,
    lp_solve_ns: u64,
    lp_rcf_ns: u64,
    lp_cg_calls: u64,
    lp_cg_prunes: u64,
    lp_cg_ns: u64,
    wgain_prunes: u64,
    wgain_dels: u64,
    clique_prunes: u64,
    clique_fixed: u64,
    hw_prunes: u64,
    gpu_queue: Vec<crate::metal_gpu::GpuWorkItem>,
    gpu_nodes: u64,
    gpu_prunes: u64,
    gpu_batches: u64,
    gpu_items: u64,
    in_gpu_steal: bool,
    tmp_y: Vec<f64>,
    tmp_loads: Vec<f64>,
    cg_cols: Vec<Vec<u64>>,
    cg_vids: Vec<usize>,
    cg_y0: Vec<f64>,
}

struct GpuHubState {
    frontier: VecDeque<crate::metal_gpu::GpuWorkItem>,
    leaves: VecDeque<Vec<crate::metal_gpu::GpuLeaf>>,
    active_top_workers: usize,
    active_gpu_batches: usize,
    active_cpu_stealers: usize,
    top_done: bool,
}

struct GpuWorkHub {
    mu: Mutex<GpuHubState>,
    cv: Condvar,
}

impl GpuWorkHub {
    fn new(top_workers: usize) -> Self {
        Self {
            mu: Mutex::new(GpuHubState {
                frontier: VecDeque::with_capacity(65_536),
                leaves: VecDeque::with_capacity(64),
                active_top_workers: top_workers,
                active_gpu_batches: 0,
                active_cpu_stealers: 0,
                top_done: top_workers == 0,
            }),
            cv: Condvar::new(),
        }
    }

    fn reset(&self, top_workers: usize) {
        let mut st = self.mu.lock().unwrap();
        st.frontier.clear();
        st.leaves.clear();
        st.active_top_workers = top_workers;
        st.active_gpu_batches = 0;
        st.active_cpu_stealers = 0;
        st.top_done = top_workers == 0;
        self.cv.notify_all();
    }

    fn push_frontier(&self, buf: &mut Vec<crate::metal_gpu::GpuWorkItem>) {
        if buf.is_empty() {
            return;
        }
        let mut st = self.mu.lock().unwrap();
        st.frontier.extend(buf.drain(..));
        self.cv.notify_all();
    }
}

struct ChainContext {
    ct: CoverTables,
    allowed_full: BitSet,
    steps: Vec<u32>,
    fix0: Vec<bool>,
    levels: Vec<LevelTables>,
    use_ext: bool,
    use_wshift: bool,
    lpcut: usize,
    lpcut_max: usize,
    lpwarm: bool,
    lprcf: bool,
    lpactive: bool,
    lpcuts: usize,
    branch_mode: usize,
    wgain_mode: usize,
    wgain_min_rem: usize,
    unit_prop: bool,
    clique_mode: usize,
    hw_mode: usize,
    gpu_rem: usize,
    gpu_batch: usize,
    gpu_steps: u32,
    gpu_cpu_steal: usize,
    gpu_ctx: Option<crate::metal_gpu::MetalDfsContext>,
    gpu_hub: Option<Arc<GpuWorkHub>>,
    u19_lift5: bool,
    u19_lvl5_cache: OnceLock<LevelTables>,
    u19_lift5_closed: OnceLock<bool>,
    dom_lift: bool,
    t13_lift7_closed: OnceLock<bool>,
    u13_lift7_closed: OnceLock<bool>,
    ell: u32,
    ell_fix: u32,
    // Orderly root rule (Toner 2026, Appendix B). Enabled with LR_ORDERLY=1.
    orderly: bool,
    root_rank: Vec<u16>,
    inv: Vec<u32>,
    // Round 8 (LR_ORDERLY=3: + forbid propagation, =4: + second-level tie-break, =5: + depth-3 tie-break; LR_ORDERLY_LEAF=1: exact leaf dedupe)
    orderly_lvl: u32,
    orderly_leaf: bool,
    root_t0: usize,
    tau1_time: Vec<usize>,
    rank1: Vec<Vec<u16>>,
    ratio: Vec<u16>,
    hp1: usize,
}

fn resolve_orderly_env(n: usize, p: u32, steps: &[u32], opts: &SolverOpts) -> (u32, bool) {
    if let Some(lvl) = opts.orderly_lvl {
        let leaf = lvl >= 1
            && opts.orderly_leaf.unwrap_or_else(|| {
                std::env::var("LR_ORDERLY_LEAF")
                    .map(|x| x != "0" && !x.is_empty())
                    .unwrap_or(false)
            });
        return (lvl, leaf);
    }
    let raw = std::env::var("LR_ORDERLY").ok();
    let auto_env = std::env::var("LR_ORDERLY_AUTO")
        .map(|x| x != "0" && !x.is_empty())
        .unwrap_or(false);
    let is_auto = auto_env
        || ORDERLY_AUTO.load(Ordering::Relaxed)
        || raw
            .as_deref()
            .is_some_and(|s| s.eq_ignore_ascii_case("auto"));
    if is_auto {
        let ell: u32 = steps.iter().product();
        if !crate::math::is_prime(p) || (ell > 1 && (p as usize) <= 8 * n) {
            return (0, false);
        }
        let leaf = opts.orderly_leaf.unwrap_or_else(|| {
            std::env::var("LR_ORDERLY_LEAF")
                .map(|x| x != "0" && !x.is_empty())
                .unwrap_or(true)
        });
        return (if n <= 14 { 4 } else { 5 }, leaf);
    }
    let lvl = raw.and_then(|x| x.parse::<u32>().ok()).unwrap_or(0);
    let leaf = lvl >= 1
        && opts.orderly_leaf.unwrap_or_else(|| {
            std::env::var("LR_ORDERLY_LEAF")
                .map(|x| x != "0" && !x.is_empty())
                .unwrap_or(false)
        });
    (lvl, leaf)
}

impl ChainContext {
    fn new(n: usize, p: u32, steps: &[u32], use_ext: bool) -> Self {
        Self::new_with_opts(n, p, steps, use_ext, SolverOpts::default())
    }

    #[inline(always)]
    fn min_prop_depth(&self) -> usize {
        match self.orderly_lvl {
            0 => 1,
            1..=3 => 2,
            4 => 3,
            _ => 4,
        }
    }

    fn new_with_opts(
        n: usize,
        p: u32,
        steps: &[u32],
        use_ext: bool,
        opts: SolverOpts,
    ) -> Self {
        let (orderly_lvl, orderly_leaf) = resolve_orderly_env(n, p, steps, &opts);
        let use_wshift = use_ext
            && opts.wshift.unwrap_or_else(|| {
                std::env::var("LR_WSHIFT")
                    .map(|x| x != "0" && !x.is_empty())
                    .unwrap_or(false)
            });
        let lpcut = opts.lpcut.unwrap_or_else(|| LPCUT.load(Ordering::Relaxed));
        let lpcut_max = opts.lpcut_max.unwrap_or_else(|| LPCUT_MAX.load(Ordering::Relaxed));
        let lpwarm = opts.lpwarm.unwrap_or_else(|| LPWARM.load(Ordering::Relaxed) > 0);
        let lprcf = opts.lprcf.unwrap_or_else(|| LPRCF.load(Ordering::Relaxed) > 0);
        let lpactive = opts.lpactive.unwrap_or_else(|| LPACTIVE.load(Ordering::Relaxed) > 0);
        let lpcuts = opts.lpcuts.unwrap_or_else(|| LPCUTS.load(Ordering::Relaxed));
        let branch_mode = opts.branch_mode.unwrap_or_else(|| BRANCH_MODE.load(Ordering::Relaxed));
        let wgain_mode = opts.wgain_mode.unwrap_or_else(|| WGAIN.load(Ordering::Relaxed));
        let wgain_min_rem = opts
            .wgain_min_rem
            .unwrap_or_else(|| WGAIN_MIN_REM.load(Ordering::Relaxed))
            .max(1);
        let unit_prop = opts.unit_prop.unwrap_or_else(|| match UNIT_PROP.load(Ordering::Relaxed) {
            0 => false,
            1 => true,
            _ => wgain_mode > 0 || lpcut > 0,
        });
        let clique_mode = opts.clique_mode.unwrap_or_else(|| CLIQUE_MODE.load(Ordering::Relaxed));
        let hw_mode = opts.hw_mode.unwrap_or_else(|| HW_MODE.load(Ordering::Relaxed));
        let gpu_mode = opts.gpu_mode.unwrap_or_else(|| GPU_MODE.load(Ordering::Relaxed));
        let gpu_batch = GPU_BATCH.load(Ordering::Relaxed).max(256);
        let gpu_steps = GPU_STEPS.load(Ordering::Relaxed).max(256) as u32;
        let gpu_cpu_steal = opts
            .gpu_cpu_steal
            .unwrap_or_else(|| GPU_CPU_STEAL.load(Ordering::Relaxed));
        let u19_lift5 = n == 19
            && use_ext
            && !steps.iter().product::<u32>().is_multiple_of(5)
            && opts.u19_lift5.unwrap_or_else(|| U19_LIFT5.load(Ordering::Relaxed) > 0);
        let dom_lift = opts.dom_lift.unwrap_or_else(|| DOM_LIFT.load(Ordering::Relaxed) > 0);
        let ct = CoverTables::new(n, p);
        let mut allowed_full = BitSet::full(ct.half + 1);
        allowed_full.w[0] &= !1u64;
        let orderly = orderly_lvl >= 1;
        if orderly {
            assert!(
                crate::math::is_prime(p),
                "LR_ORDERLY requires prime modulus p (got composite p={p})"
            );
        }
        let (_q, _k, mut ell_fix, _ell_rem, mut fix0) = compute_fix0_schedule(p, steps);
        // The orderly rule picks, per unit-orbit, the copy s^{-1}T with the smallest root rank. fix0 instead requires
        // the coordinate scaled to 1 to be a unit mod q^k, which an arbitrary s need not be, so the two
        // normalisations are incompatible (round 8: survivor orbits are lost with both on). Orderly => no fix0.
        if orderly {
            fix0 = vec![false; steps.len()];
            ell_fix = 1;
        }
        let mut levels = Vec::with_capacity(steps.len() + 1);
        let mut cur_ell = 1u32;
        levels.push(LevelTables::new(n, 1, p));
        for &c in steps {
            cur_ell *= c;
            levels.push(LevelTables::new(n, cur_ell, p));
        }
        let mut root_t0 = usize::MAX;
        let half = ct.half;
        let mut root_rank = vec![u16::MAX; half + 1];
        let mut inv = vec![0u32; half + 1];
        if orderly {
            // rank of each speed among the coverers of the root MRV time (same choice cover_dfs makes at depth 1)
            if let Some((t0, _)) = pick_mrv_time(&ct, &ct.masks[1], &BitSet::ZERO) {
                root_t0 = t0;
                for (i, &v16) in ct.coverers[t0].iter().enumerate() {
                    root_rank[v16 as usize] = i as u16;
                }
            }
            for v in 1..=half as u64 {
                let (mut b, mut e, mut r) = (v % p as u64, p as u64 - 2, 1u64);
                while e > 0 {
                    if e & 1 == 1 { r = r * b % p as u64; }
                    b = b * b % p as u64;
                    e >>= 1;
                }
                inv[v as usize] = r as u32;
            }
        }
        let mut tau1_time = Vec::new();
        let mut rank1 = Vec::new();
        if orderly_lvl >= 4 && root_t0 != usize::MAX {
            // depth-2 MRV time of each root subtree rho (state depends only on rho: covered = m1|m_r, forb = R_<rho)
            let mut f = BitSet::ZERO;
            for &r16 in ct.coverers[root_t0].iter() {
                let r = r16 as usize;
                let cov = ct.masks[1].or(&ct.masks[r], ct.nw);
                let mut rk = vec![u16::MAX; half + 1];
                let mut t1 = usize::MAX;
                if let Some((t, _)) = pick_mrv_time(&ct, &cov, &f) {
                    t1 = t;
                    for (i, &v16) in ct.coverers[t].iter().enumerate() { rk[v16 as usize] = i as u16; }
                }
                tau1_time.push(t1);
                rank1.push(rk);
                f.set(r);
            }
        }
        let hp1 = half + 1;
        let mut gpu_rem = 0usize;
        let mut gpu_ctx = None;
        if gpu_mode > 0 && n >= 5 {
            let raw_rem = opts.gpu_rem.unwrap_or_else(|| GPU_REM.load(Ordering::Relaxed));
            let target_rem = if raw_rem == 0 {
                n.saturating_sub(6).clamp(5, 9)
            } else {
                raw_rem.clamp(2, 11)
            };
            let (o3_rfwd, o3_rinv, inv_mod_p): (Vec<u16>, Vec<u16>, Vec<u16>) =
                if orderly_lvl >= 3 && root_t0 != usize::MAX {
                    let rf = ct.coverers[root_t0].clone();
                    let ri = rf.iter().map(|&r| inv[r as usize] as u16).collect();
                    let imp = inv.iter().map(|&x| x as u16).collect();
                    (rf, ri, imp)
                } else {
                    (Vec::new(), Vec::new(), Vec::new())
                };
            let (rank1_flat, rank1_stride, num_rho) = if orderly_lvl >= 4 && !rank1.is_empty() {
                let mut flat = Vec::with_capacity(rank1.len() * hp1);
                for rk in &rank1 {
                    flat.extend_from_slice(rk);
                }
                (flat, hp1, rank1.len())
            } else {
                (Vec::new(), 0, 0)
            };
            match crate::metal_gpu::MetalDfsContext::new_with_orderly(
                &ct,
                &o3_rfwd,
                &o3_rinv,
                &inv_mod_p,
                &rank1_flat,
                rank1_stride,
                num_rho,
            ) {
                Ok(gctx) => {
                    gpu_rem = target_rem;
                    gpu_ctx = Some(gctx);
                }
                Err(err) => {
                    eprintln!("LR_GPU warning: Metal init failed ({err}); running on CPU");
                }
            }
        }
        let gpu_hub = if gpu_ctx.is_some() {
            Some(Arc::new(GpuWorkHub::new(0)))
        } else {
            None
        };
        let mut ratio = Vec::new();
        if orderly {
            ratio = vec![0u16; hp1 * hp1];
            for a in 1..=half { for b in 1..=half {
                ratio[a * hp1 + b] = fold_mod(a as u64 * inv[b] as u64, p as u64) as u16;
            } }
        }
        Self {
            orderly_lvl,
            orderly_leaf,
            root_t0,
            tau1_time,
            rank1,
            ratio,
            hp1,
            orderly,
            root_rank,
            inv,
            ct,
            allowed_full,
            steps: steps.to_vec(),
            fix0,
            levels,
            use_ext,
            use_wshift,
            lpcut,
            lpcut_max,
            lpwarm,
            lprcf,
            lpactive,
            lpcuts,
            branch_mode,
            wgain_mode,
            wgain_min_rem,
            unit_prop,
            clique_mode,
            hw_mode,
            gpu_rem,
            gpu_batch,
            gpu_steps,
            gpu_cpu_steal,
            gpu_ctx,
            gpu_hub,
            u19_lift5,
            u19_lvl5_cache: OnceLock::new(),
            u19_lift5_closed: OnceLock::new(),
            dom_lift,
            t13_lift7_closed: OnceLock::new(),
            u13_lift7_closed: OnceLock::new(),
            ell: cur_ell,
            ell_fix,
        }
    }
}

/// Choose MRV uncovered time `t < half` minimizing non-forbidden coverers.
/// Returns `Some((best_t, best_deg))`, or `None` if all `half` bits are covered.
#[inline(always)]
fn pick_mrv_time(ct: &CoverTables, covered: &BitSet, forb: &BitSet) -> Option<(usize, u32)> {
    let mut best_t = usize::MAX;
    let mut best_deg = u32::MAX;
    for w in 0..ct.nw {
        let mut uncov_w = ct.full.w[w] & !covered.w[w];
        while uncov_w != 0 {
            let bit = uncov_w.trailing_zeros() as usize;
            uncov_w &= uncov_w - 1;
            let t = (w << 6) + bit;
            let deg = ct.coverer_bits[t].count_and_not(forb, ct.cov_nw);
            if deg < best_deg {
                best_deg = deg;
                best_t = t;
                if deg <= 1 {
                    return Some((best_t, best_deg));
                }
            }
        }
    }
    if best_t == usize::MAX {
        None
    } else {
        Some((best_t, best_deg))
    }
}

/// Suffix masks for idea L: `suf[j]` is the set of fast-filter times good for every lift
/// of every parent coordinate `≥ j`. All-zero when `LIFT_PRUNE` is off.
#[inline(always)]
fn lift_suffix_masks(
    n: usize,
    c: u32,
    q_old: u32,
    v_parent: &[u32; MAX_N],
    lvl: &LevelTables,
) -> [[u64; 4]; MAX_N + 1] {
    let mut suf = [[0u64; 4]; MAX_N + 1];
    if !LIFT_PRUNE.load(Ordering::Relaxed) {
        return suf;
    }
    suf[n] = [u64::MAX; 4];
    for j in (0..n).rev() {
        let mut ag = [u64::MAX; 4];
        for a in 0..c {
            let g = unsafe { *lvl.good4.get_unchecked((v_parent[j] + a * q_old) as usize) };
            ag[0] &= g[0];
            ag[1] &= g[1];
            ag[2] &= g[2];
            ag[3] &= g[3];
        }
        suf[j][0] = suf[j + 1][0] & ag[0];
        suf[j][1] = suf[j + 1][1] & ag[1];
        suf[j][2] = suf[j + 1][2] & ag[2];
        suf[j][3] = suf[j + 1][3] & ag[3];
    }
    suf
}

/// Core recursive fiber-lift check with 256-bit (`[u64; 4]`) incremental witness filtering
/// and specialized innermost-coordinate loop for maximum ARM64 throughput.
#[inline(always)]
fn lift_step_search(
    ctx: &ChainContext,
    step_idx: usize,
    v_parent: &[u32; MAX_N],
    u_buf: &mut [u32; MAX_N],
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    let n = ctx.ct.n;
    let c = ctx.steps[step_idx];
    let fix0 = ctx.fix0[step_idx];
    let q_old = ctx.levels[step_idx].q;
    let lvl = &ctx.levels[step_idx + 1];
    let is_last_step = step_idx + 1 == ctx.steps.len();

    if ctx.dom_lift && is_last_step && (5..=8).contains(&c) && crate::math::is_prime(c) && !q_old.is_multiple_of(c) && !fix0 {
        if n == 13 && c == 7 && ctx.use_ext {
            if is_tight_lift_mod_q(&v_parent[..13], q_old as u64) {
                match ctx.t13_lift7_closed.get() {
                    Some(&true) => return true,
                    Some(&false) => {}
                    None => {
                        let mut canon = [0u32; 13];
                        for i in 0..13 {
                            canon[i] = ((i as u32) + 1) % q_old;
                        }
                        let mut dummy_stats = LocalStats::default();
                        match dom_dfs_prime_lift(ctx, lvl, c, q_old, &canon, &mut dummy_stats, stop, 1, deadline) {
                            Ok(true) => {
                                let _ = ctx.t13_lift7_closed.set(true);
                                stats.lift_checks += dummy_stats.lift_checks;
                                stats.fast_witness_hits += dummy_stats.fast_witness_hits;
                                stats.full_witness_hits += dummy_stats.full_witness_hits;
                                stats.few_except_hits += dummy_stats.few_except_hits;
                                stats.gcd_hits += dummy_stats.gcd_hits;
                                return true;
                            }
                            Ok(false) => {
                                let _ = ctx.t13_lift7_closed.set(false);
                            }
                            Err(()) => return false,
                        }
                    }
                }
            } else if is_tight_variant_u13_mod_q(&v_parent[..13], q_old as u64) {
                match ctx.u13_lift7_closed.get() {
                    Some(&true) => return true,
                    Some(&false) => {}
                    None => {
                        let mut canon = [0u32; 13];
                        for i in 0..13 {
                            canon[i] = (U13_TIGHT_BASE[i] as u32) % q_old;
                        }
                        let mut dummy_stats = LocalStats::default();
                        match dom_dfs_prime_lift(ctx, lvl, c, q_old, &canon, &mut dummy_stats, stop, 1, deadline) {
                            Ok(true) => {
                                let _ = ctx.u13_lift7_closed.set(true);
                                stats.lift_checks += dummy_stats.lift_checks;
                                stats.fast_witness_hits += dummy_stats.fast_witness_hits;
                                stats.full_witness_hits += dummy_stats.full_witness_hits;
                                stats.few_except_hits += dummy_stats.few_except_hits;
                                stats.gcd_hits += dummy_stats.gcd_hits;
                                return true;
                            }
                            Ok(false) => {
                                let _ = ctx.u13_lift7_closed.set(false);
                            }
                            Err(()) => return false,
                        }
                    }
                }
            }
        }
        return match dom_dfs_prime_lift(ctx, lvl, c, q_old, &v_parent[..n], stats, stop, max_surv, deadline) {
            Ok(true) => true,
            Ok(false) => !(max_surv == 1 || stats.survivors.len() >= max_surv || stop.load(Ordering::Relaxed)),
            Err(()) => false,
        };
    }

    #[allow(clippy::too_many_arguments)]
    fn coord_rec(
        ctx: &ChainContext,
        step_idx: usize,
        lvl: &LevelTables,
        c: u32,
        q_old: u32,
        is_last_step: bool,
        coord: usize,
        v_parent: &[u32; MAX_N],
        u_buf: &mut [u32; MAX_N],
        m0: u64,
        m1: u64,
        m2: u64,
        m3: u64,
        suf: &[[u64; 4]; MAX_N + 1],
        stats: &mut LocalStats,
        stop: &AtomicBool,
        max_surv: usize,
        deadline: Option<Instant>,
    ) -> bool {
        let n = ctx.ct.n;
        let base = v_parent[coord];
        // Lift-subtree prune: a witness time good for the chosen coordinates and for every
        // lift of every remaining coordinate makes all completions proper.
        if LIFT_PRUNE.load(Ordering::Relaxed) {
            let sf = &suf[coord];
            if ((m0 & sf[0]) | (m1 & sf[1]) | (m2 & sf[2]) | (m3 & sf[3])) != 0 {
                stats.lift_prunes += 1;
                return true;
            }
        }
        if coord + 1 == n {
            // Specialized innermost coordinate loop (no recursion overhead)
            if (stats.lift_checks & 0x3FFF) == 0 {
                if stop.load(Ordering::Relaxed) {
                    return false;
                }
                if let Some(dl) = deadline {
                    if Instant::now() >= dl {
                        stop.store(true, Ordering::Relaxed);
                        return false;
                    }
                }
            }
            let any_hot = (m0 | m1 | m2 | m3) != 0;
            for a in 0..c {
                let ui = base + a * q_old;
                u_buf[coord] = ui;
                stats.lift_checks += 1;
                if any_hot {
                    let g = unsafe { *lvl.good4.get_unchecked(ui as usize) };
                    if ((m0 & g[0]) | (m1 & g[1]) | (m2 & g[2]) | (m3 & g[3])) != 0 {
                        stats.fast_witness_hits += 1;
                        continue;
                    }
                }
                if let Some((is_few, _, _)) = lvl.check_div_obstruction(&u_buf[..n], ctx.use_ext, ctx.use_wshift) {
                    if is_few {
                        stats.few_except_hits += 1;
                    } else {
                        stats.gcd_hits += 1;
                    }
                    continue;
                }
                if lvl.n_chunks > 4 && lvl.find_witness_from_chunk(&u_buf[..n], 4).is_some() {
                    stats.full_witness_hits += 1;
                    continue;
                }
                // Survived this level!
                if is_last_step {
                    if ctx.u19_lift5
                        && n == 19
                        && is_tight_variant_u19_mod_q(&u_buf[..19], lvl.q as u64)
                        && check_u19_lift5_closes(ctx, &u_buf[..19], stats, stop, deadline)
                    {
                        continue;
                    }
                    stats.survivors.push(u_buf[..n].to_vec());
                    if max_surv == 1 || stats.survivors.len() >= max_surv {
                        stop.store(true, Ordering::Relaxed);
                        return false;
                    }
                } else {
                    let next_parent = *u_buf;
                    let mut child_buf = [0u32; MAX_N];
                    if !lift_step_search(
                        ctx,
                        step_idx + 1,
                        &next_parent,
                        &mut child_buf,
                        stats,
                        stop,
                        max_surv,
                        deadline,
                    ) {
                        return false;
                    }
                }
            }
            return true;
        }

        for a in 0..c {
            if stop.load(Ordering::Relaxed) {
                return false;
            }
            let ui = base + a * q_old;
            u_buf[coord] = ui;
            let g = unsafe { *lvl.good4.get_unchecked(ui as usize) };
            if !coord_rec(
                ctx,
                step_idx,
                lvl,
                c,
                q_old,
                is_last_step,
                coord + 1,
                v_parent,
                u_buf,
                m0 & g[0],
                m1 & g[1],
                m2 & g[2],
                m3 & g[3],
                suf,
                stats,
                stop,
                max_surv,
                deadline,
            ) {
                return false;
            }
        }
        true
    }

    let suf = lift_suffix_masks(n, c, q_old, v_parent, lvl);
    if fix0 {
        let ui = v_parent[0];
        u_buf[0] = ui;
        let g = unsafe { *lvl.good4.get_unchecked(ui as usize) };
        if n == 1 {
            // Degenerate n=1 (not used in practice, n >= 2)
            return true;
        }
        coord_rec(
            ctx,
            step_idx,
            lvl,
            c,
            q_old,
            is_last_step,
            1,
            v_parent,
            u_buf,
            g[0],
            g[1],
            g[2],
            g[3],
            &suf,
            stats,
            stop,
            max_surv,
            deadline,
        )
    } else {
        coord_rec(
            ctx,
            step_idx,
            lvl,
            c,
            q_old,
            is_last_step,
            0,
            v_parent,
            u_buf,
            u64::MAX,
            u64::MAX,
            u64::MAX,
            u64::MAX,
            &suf,
            stats,
            stop,
            max_surv,
            deadline,
        )
    }
}

/// Check a completed level-1 cover tuple `acc[..n]` through the entire lift chain.
#[inline(always)]
fn check_level1_tuple(
    ctx: &ChainContext,
    acc: &[u32; MAX_N],
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    let n = ctx.ct.n;
    if ctx.orderly_leaf && !leaf_is_canonical(ctx, acc, n, stats) {
        stats.leaf_dups += 1;
        return true;
    }
    stats.level1_covers += 1;
    if ctx.steps.is_empty() {
        // Check level-1 witness / obstruction directly
        let lvl = &ctx.levels[0];
        if lvl.find_witness(&acc[..n]).is_some() {
            stats.fast_witness_hits += 1;
            return true;
        }
        if let Some((is_few, _, _)) = lvl.check_div_obstruction(&acc[..n], ctx.use_ext, ctx.use_wshift) {
            if is_few {
                stats.few_except_hits += 1;
            } else {
                stats.gcd_hits += 1;
            }
            return true;
        }
        if ctx.u19_lift5
            && n == 19
            && is_tight_variant_u19_mod_q(&acc[..19], lvl.q as u64)
            && check_u19_lift5_closes(ctx, &acc[..19], stats, stop, deadline)
        {
            return true;
        }
        stats.survivors.push(acc[..n].to_vec());
        if max_surv == 1 || stats.survivors.len() >= max_surv {
            stop.store(true, Ordering::Relaxed);
            return false;
        }
        return true;
    }
    let mut u_buf = [0u32; MAX_N];
    lift_step_search(ctx, 0, acc, &mut u_buf, stats, stop, max_surv, deadline)
}

#[inline(always)]
fn fold_mod(x: u64, p: u64) -> usize {
    let r = (x % p) as usize;
    let p = p as usize;
    if r * 2 > p { p - r } else { r }
}

/// Orderly root rule: the partial cover acc[0..depth] (acc[0] = 1, acc[1] = root choice r_rho) can be cut if some
/// ratio acc[i]/acc[j] (mod p, up to sign) is a root coverer r_i with i < rho: scaling by acc[j]^{-1} maps the
/// tuple to a unit-equivalent one containing 1 and r_i, which is enumerated in the earlier root subtree.
/// full = check all pairs; otherwise only pairs involving the newest element acc[depth-1].
#[inline(always)]
fn orderly_cut(ctx: &ChainContext, acc: &[u32; MAX_N], depth: usize, full: bool) -> bool {
    if depth < 2 { return false; }
    let rho = ctx.root_rank[acc[1] as usize];
    let lo = if full { 1 } else { depth - 1 };
    let hp1 = ctx.hp1;
    let rr = &ctx.root_rank;
    let ra = &ctx.ratio;
    for j in lo..depth {
        let b = acc[j] as usize;
        for i in 0..j {
            let a = acc[i] as usize;
            if rr[ra[a * hp1 + b] as usize] < rho || rr[ra[b * hp1 + a] as usize] < rho { return true; }
        }
    }
    false
}

/// O3: a canonical cover T avoids F_s = s*R_<rho ∪ s*R_<rho^{-1} for every s in T (else x/s or s/x would be a root
/// coverer of rank < rho and the copy s^{-1}T or x^{-1}T would sit in an earlier root subtree). So choosing s may add
/// F_s to the forbidden set of its own subtree (never to its siblings).
fn ensure_of(ctx: &ChainContext, rho: u16, stats: &mut LocalStats) {
    if stats.of_valid && stats.of_rho == rho { return; }
    let ct = &ctx.ct;
    let p = ct.p as u64;
    let r = &ct.coverers[ctx.root_t0][..rho as usize];
    let mut of = std::mem::take(&mut stats.of);
    of.clear();
    of.resize(ct.half + 1, BitSet::ZERO);
    for v in 1..=ct.half {
        let mut f = BitSet::ZERO;
        for &r16 in r {
            f.set(fold_mod(v as u64 * r16 as u64, p));
            f.set(fold_mod(v as u64 * ctx.inv[r16 as usize] as u64, p));
        }
        of[v] = f;
    }
    stats.of = of;
    stats.of_valid = true;
    stats.of_rho = rho;
}

/// Lazily compute `tau2(rho, sigma)` and `rank2(rho, sigma)` on `LocalStats`.
fn ensure_o5(ctx: &ChainContext, rho: u16, sigma: u16, stats: &mut LocalStats) {
    if stats.o5_valid && stats.o5_rho == rho && stats.o5_sigma == sigma {
        return;
    }
    let ct = &ctx.ct;
    let half = ct.half;
    stats.o5_rho = rho;
    stats.o5_sigma = sigma;
    stats.o5_valid = true;
    stats.o5_t2 = usize::MAX;
    if stats.o5_rank2.len() != half + 1 {
        stats.o5_rank2.resize(half + 1, u16::MAX);
    } else {
        stats.o5_rank2.fill(u16::MAX);
    }
    if ctx.root_t0 == usize::MAX
        || (rho as usize) >= ctx.tau1_time.len()
        || sigma == u16::MAX
    {
        return;
    }
    let t1 = ctx.tau1_time[rho as usize];
    if t1 == usize::MAX || (sigma as usize) >= ct.coverers[t1].len() {
        return;
    }
    let r_rho = ct.coverers[ctx.root_t0][rho as usize] as usize;
    let s_sigma = ct.coverers[t1][sigma as usize] as usize;
    let cov = ct.masks[1]
        .or(&ct.masks[r_rho], ct.nw)
        .or(&ct.masks[s_sigma], ct.nw);
    let mut f = BitSet::ZERO;
    for &v16 in &ct.coverers[ctx.root_t0][..rho as usize] {
        f.set(v16 as usize);
    }
    for &v16 in &ct.coverers[t1][..sigma as usize] {
        f.set(v16 as usize);
    }
    if let Some((t2, _)) = pick_mrv_time(ct, &cov, &f) {
        stats.o5_t2 = t2;
        for (i, &v16) in ct.coverers[t2].iter().enumerate() {
            stats.o5_rank2[v16 as usize] = i as u16;
        }
    }
}

/// O4: canonical key (rho, sigma), sigma = min rank of the cover among coverers of tau1(rho), the depth-2 MRV time of
/// root subtree rho. A copy U = s^{-1}T ties at the root iff fold(s*r_rho) is in T; if that element is in the prefix and
/// some prefix a has rank1(a/s) < sigma(T) = rank1(acc[2]), U has a smaller key: cut. Requires split depth >= 2.
#[inline(always)]
fn o4_cut(ctx: &ChainContext, acc: &[u32; MAX_N], depth: usize, full: bool) -> bool {
    if depth < 3 { return false; }
    let rho = ctx.root_rank[acc[1] as usize] as usize;
    if rho >= ctx.rank1.len() { return false; }
    let rk = &ctx.rank1[rho];
    let sigma = rk[acc[2] as usize];
    if sigma == u16::MAX { return false; }
    let hp1 = ctx.hp1;
    let ra = &ctx.ratio;
    let ir = fold_mod(ctx.inv[acc[1] as usize] as u64, ctx.ct.p as u64);
    let lo = if full { 0 } else { depth - 1 };
    let mut pre = BitSet::ZERO;
    for i in 0..depth { pre.set(acc[i] as usize); }
    for si in 0..depth {
        let s = acc[si] as usize;
        if s == 1 { continue; }
        let b = ra[s * hp1 + ir] as usize; // fold(s * r_rho)
        if !pre.test(b) { continue; }
        let mut bnew = false;
        if !full && si < lo { for i in lo..depth { if acc[i] as usize == b { bnew = true; } } }
        let a_lo = if full || si >= lo || bnew { 0 } else { lo };
        for ai in a_lo..depth {
            if rk[ra[acc[ai] as usize * hp1 + s] as usize] < sigma { return true; }
        }
    }
    false
}

/// O5: canonical key (rho, sigma, tau, sorted_tuple), where tau = min rank among coverers of tau2(rho, sigma).
/// Requires split depth >= 3 so acc[3] is fixed at root work item.
#[inline(always)]
fn o5_cut(
    ctx: &ChainContext,
    acc: &[u32; MAX_N],
    depth: usize,
    full: bool,
    stats: &mut LocalStats,
) -> bool {
    if depth < 4 {
        return false;
    }
    let rho = ctx.root_rank[acc[1] as usize] as usize;
    if rho >= ctx.rank1.len() {
        return false;
    }
    let sigma = ctx.rank1[rho][acc[2] as usize];
    if sigma == u16::MAX {
        return false;
    }
    ensure_o5(ctx, rho as u16, sigma, stats);
    let rk2 = &stats.o5_rank2;
    let tau = rk2[acc[3] as usize];
    if tau == u16::MAX {
        return false;
    }
    let hp1 = ctx.hp1;
    let ra = &ctx.ratio;
    let p64 = ctx.ct.p as u64;
    let ir = fold_mod(ctx.inv[acc[1] as usize] as u64, p64);
    let is = fold_mod(ctx.inv[acc[2] as usize] as u64, p64);
    let lo = if full { 0 } else { depth - 1 };
    let mut pre = BitSet::ZERO;
    for i in 0..depth {
        pre.set(acc[i] as usize);
    }
    for si in 0..depth {
        let s = acc[si] as usize;
        if s == 1 {
            continue;
        }
        let b1 = ra[s * hp1 + ir] as usize;
        if !pre.test(b1) {
            continue;
        }
        let b2 = ra[s * hp1 + is] as usize;
        if !pre.test(b2) {
            continue;
        }
        let mut bnew = false;
        if !full && si < lo {
            let new_v = acc[lo] as usize;
            if b1 == new_v || b2 == new_v {
                bnew = true;
            }
        }
        let a_lo = if full || si >= lo || bnew { 0 } else { lo };
        for ai in a_lo..depth {
            if rk2[ra[acc[ai] as usize * hp1 + s] as usize] < tau {
                return true;
            }
        }
    }
    false
}

/// Sound O4 forbid propagation for prefix `acc[0..depth]` (`depth >= 3`).
/// `full = true` checks all elements; `full = false` checks only updates involving `acc[depth - 1]`.
#[inline(always)]
fn collect_o4_forb_words(
    ctx: &ChainContext,
    acc: &[u32; MAX_N],
    depth: usize,
    full: bool,
    out_w: &mut [u64],
) {
    if depth < 3 {
        return;
    }
    let rho = ctx.root_rank[acc[1] as usize] as usize;
    if rho >= ctx.rank1.len() || rho >= ctx.tau1_time.len() {
        return;
    }
    let t1 = ctx.tau1_time[rho];
    if t1 == usize::MAX {
        return;
    }
    let rk1 = &ctx.rank1[rho];
    let sigma = rk1[acc[2] as usize];
    if sigma == 0 || sigma == u16::MAX {
        return;
    }
    let s_less = &ctx.ct.coverers[t1][..sigma as usize];
    let hp1 = ctx.hp1;
    let ra = &ctx.ratio;
    let p64 = ctx.ct.p as u64;
    let r_rho = acc[1] as usize;
    let ir = fold_mod(ctx.inv[r_rho] as u64, p64);
    let lo = if full { 0 } else { depth - 1 };
    let new_v = acc[lo] as usize;
    let mut pre = BitSet::ZERO;
    for i in 0..depth {
        pre.set(acc[i] as usize);
    }
    #[inline(always)]
    fn set_word_bit(w: &mut [u64], bit: usize) {
        w[bit >> 6] |= 1u64 << (bit & 63);
    }
    for si in 0..depth {
        let s = acc[si] as usize;
        if s == 1 {
            continue;
        }
        let b1 = ra[s * hp1 + ir] as usize;
        if pre.test(b1) {
            if full || si >= lo || b1 == new_v {
                for &w16 in s_less {
                    set_word_bit(out_w, fold_mod(s as u64 * w16 as u64, p64));
                }
            }
        } else if full || si >= lo {
            if (0..depth).any(|ai| rk1[ra[acc[ai] as usize * hp1 + s] as usize] < sigma) {
                set_word_bit(out_w, b1);
            }
        } else if rk1[ra[new_v * hp1 + s] as usize] < sigma {
            set_word_bit(out_w, b1);
        }
    }
    if full {
        for bi in 0..depth {
            let x = ra[acc[bi] as usize * hp1 + r_rho] as usize;
            if x != 1 && (0..depth).any(|ai| rk1[ra[acc[ai] as usize * hp1 + x] as usize] < sigma) {
                set_word_bit(out_w, x);
            }
        }
    } else {
        let x_new = ra[new_v * hp1 + r_rho] as usize;
        if x_new != 1
            && (0..depth).any(|ai| rk1[ra[acc[ai] as usize * hp1 + x_new] as usize] < sigma)
        {
            set_word_bit(out_w, x_new);
        }
        for bi in 0..lo {
            let x = ra[acc[bi] as usize * hp1 + r_rho] as usize;
            if x != 1 && rk1[ra[new_v * hp1 + x] as usize] < sigma {
                set_word_bit(out_w, x);
            }
        }
    }
}

#[inline(always)]
fn collect_o4_forb(
    ctx: &ChainContext,
    acc: &[u32; MAX_N],
    depth: usize,
    full: bool,
    out_forb: &mut BitSet,
) {
    collect_o4_forb_words(ctx, acc, depth, full, &mut out_forb.w);
}

/// Sound O5 forbid propagation for prefix `acc[0..depth]` (`depth >= 4`).
fn collect_o5_forb_words(
    ctx: &ChainContext,
    acc: &[u32; MAX_N],
    depth: usize,
    full: bool,
    stats: &mut LocalStats,
    out_w: &mut [u64],
) {
    if depth < 4 {
        return;
    }
    let rho = ctx.root_rank[acc[1] as usize] as usize;
    if rho >= ctx.rank1.len() {
        return;
    }
    let sigma = ctx.rank1[rho][acc[2] as usize];
    if sigma == u16::MAX {
        return;
    }
    ensure_o5(ctx, rho as u16, sigma, stats);
    if stats.o5_t2 == usize::MAX {
        return;
    }
    let rk2 = &stats.o5_rank2;
    let tau = rk2[acc[3] as usize];
    if tau == 0 || tau == u16::MAX {
        return;
    }
    let t_less = &ctx.ct.coverers[stats.o5_t2][..tau as usize];
    let hp1 = ctx.hp1;
    let ra = &ctx.ratio;
    let p64 = ctx.ct.p as u64;
    let r_rho = acc[1] as usize;
    let s_sigma = acc[2] as usize;
    let ir = fold_mod(ctx.inv[r_rho] as u64, p64);
    let is = fold_mod(ctx.inv[s_sigma] as u64, p64);
    let lo = if full { 0 } else { depth - 1 };
    let new_v = acc[lo] as usize;
    let mut pre = BitSet::ZERO;
    for i in 0..depth {
        pre.set(acc[i] as usize);
    }
    #[inline(always)]
    fn set_word_bit(w: &mut [u64], bit: usize) {
        w[bit >> 6] |= 1u64 << (bit & 63);
    }
    for si in 0..depth {
        let s = acc[si] as usize;
        if s == 1 {
            continue;
        }
        let b1 = ra[s * hp1 + ir] as usize;
        let b2 = ra[s * hp1 + is] as usize;
        let hb1 = pre.test(b1);
        let hb2 = pre.test(b2);
        if hb1 && hb2 {
            if full || si >= lo || b1 == new_v || b2 == new_v {
                for &w16 in t_less {
                    set_word_bit(out_w, fold_mod(s as u64 * w16 as u64, p64));
                }
            }
        } else if hb1 {
            if full || si >= lo || b1 == new_v {
                if (0..depth).any(|ai| rk2[ra[acc[ai] as usize * hp1 + s] as usize] < tau) {
                    set_word_bit(out_w, b2);
                }
            } else if rk2[ra[new_v * hp1 + s] as usize] < tau {
                set_word_bit(out_w, b2);
            }
        } else if hb2 {
            if full || si >= lo || b2 == new_v {
                if (0..depth).any(|ai| rk2[ra[acc[ai] as usize * hp1 + s] as usize] < tau) {
                    set_word_bit(out_w, b1);
                }
            } else if rk2[ra[new_v * hp1 + s] as usize] < tau {
                set_word_bit(out_w, b1);
            }
        }
    }
    for bi in 0..depth {
        let x = ra[acc[bi] as usize * hp1 + r_rho] as usize;
        if x == 1 {
            continue;
        }
        let b2 = ra[x * hp1 + is] as usize;
        if pre.test(b2) {
            if full || bi >= lo || b2 == new_v {
                if (0..depth).any(|ai| rk2[ra[acc[ai] as usize * hp1 + x] as usize] < tau) {
                    set_word_bit(out_w, x);
                }
            } else if rk2[ra[new_v * hp1 + x] as usize] < tau {
                set_word_bit(out_w, x);
            }
        }
    }
}

#[inline(always)]
fn collect_o5_forb(
    ctx: &ChainContext,
    acc: &[u32; MAX_N],
    depth: usize,
    full: bool,
    stats: &mut LocalStats,
    out_forb: &mut BitSet,
) {
    collect_o5_forb_words(ctx, acc, depth, full, stats, &mut out_forb.w);
}

/// Exact leaf dedupe: keep the cover T only if its key (rho, sigma [if O4], tau [if O5], sorted tuple) is minimal
/// among the copies s^{-1}T, s in T. Exactly one leaf per unit-orbit.
fn leaf_is_canonical(ctx: &ChainContext, acc: &[u32; MAX_N], n: usize, stats: &mut LocalStats) -> bool {
    let hp1 = ctx.hp1;
    let rho = ctx.root_rank[acc[1] as usize];
    let mut key_t: [u32; MAX_N] = [0; MAX_N];
    key_t[..n].copy_from_slice(&acc[..n]);
    key_t[..n].sort_unstable();
    let mut st = u16::MAX;
    let mut tt = u16::MAX;
    if ctx.orderly_lvl >= 4 && (rho as usize) < ctx.rank1.len() {
        let rk = &ctx.rank1[rho as usize];
        for i in 0..n {
            st = st.min(rk[acc[i] as usize]);
        }
        if ctx.orderly_lvl >= 5 && st != u16::MAX {
            ensure_o5(ctx, rho, st, stats);
            let rk2 = &stats.o5_rank2;
            for i in 0..n {
                tt = tt.min(rk2[acc[i] as usize]);
            }
        }
    }
    for j in 1..n {
        if acc[j] == 1 { continue; }
        let s = acc[j] as usize;
        let mut u: [u32; MAX_N] = [0; MAX_N];
        let mut ru = u16::MAX;
        for i in 0..n {
            let y = ctx.ratio[acc[i] as usize * hp1 + s];
            u[i] = y as u32;
            ru = ru.min(ctx.root_rank[y as usize]);
        }
        if ru < rho { return false; }
        if ru == rho {
            if ctx.orderly_lvl >= 4 && (rho as usize) < ctx.rank1.len() {
                let rk = &ctx.rank1[rho as usize];
                let mut su = u16::MAX;
                for i in 0..n { su = su.min(rk[u[i] as usize]); }
                if su < st { return false; }
                if su > st { continue; }
                if ctx.orderly_lvl >= 5 && st != u16::MAX {
                    let rk2 = &stats.o5_rank2;
                    let mut tu = u16::MAX;
                    for i in 0..n { tu = tu.min(rk2[u[i] as usize]); }
                    if tu < tt { return false; }
                    if tu > tt { continue; }
                }
            }
            u[..n].sort_unstable();
            if u[..n] < key_t[..n] { return false; }
        }
    }
    true
}

#[inline(always)]
fn init_dfs_node_state(ct: &CoverTables, uncov: &BitSet, forb: &BitSet, st: &mut DfsNodeState) {
    for v in 1..=ct.half {
        let m = &ct.masks[v];
        let mut c = 0u32;
        for i in 0..ct.nw {
            c += (m.w[i] & uncov.w[i]).count_ones();
        }
        st.cv[v] = c as u16;
    }
    for w in 0..ct.nw {
        let mut bits = uncov.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let t = (w << 6) + b;
            st.deg[t] = ct.coverer_bits[t].count_and_not(forb, ct.cov_nw) as u16;
        }
    }
}

#[inline(always)]
fn dec_cv_for_newly_cov(ct: &CoverTables, newly_cov: &BitSet, cv: &mut [u16; 641]) {
    for w in 0..ct.nw {
        let mut bits = newly_cov.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let t = (w << 6) + b;
            for &v16 in &ct.coverers[t] {
                cv[v16 as usize] -= 1;
            }
        }
    }
}

#[inline(always)]
fn dec_deg_for_one_v(ct: &CoverTables, v: usize, uncov: &BitSet, deg: &mut [u16; 640]) {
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

#[inline(always)]
fn dec_deg_for_new_forb(ct: &CoverTables, new_forb: &BitSet, uncov: &BitSet, deg: &mut [u16; 640]) {
    for w in 0..ct.cov_nw {
        let mut bits = new_forb.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let v = (w << 6) + b;
            if v >= 1 && v <= ct.half {
                dec_deg_for_one_v(ct, v, uncov, deg);
            }
        }
    }
}

#[inline(always)]
fn pick_mrv_time_from_deg(ct: &CoverTables, uncov: &BitSet, deg: &[u16; 640]) -> Option<(usize, u32)> {
    let mut best_t = usize::MAX;
    let mut best_deg = u32::MAX;
    for w in 0..ct.nw {
        let mut u = uncov.w[w];
        while u != 0 {
            let bit = u.trailing_zeros() as usize;
            u &= u - 1;
            let t = (w << 6) + bit;
            let d = deg[t] as u32;
            if d < best_deg {
                best_deg = d;
                best_t = t;
                if d <= 1 {
                    return Some((best_t, best_deg));
                }
            }
        }
    }
    if best_t == usize::MAX {
        None
    } else {
        Some((best_t, best_deg))
    }
}

#[inline(always)]
fn handle_rem1(
    ctx: &ChainContext,
    covered: &BitSet,
    forb: &BitSet,
    acc: &mut [u32; MAX_N],
    depth: usize,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    let ct = &ctx.ct;
    if let Some(t) = ct.full.first_diff(covered, ct.nw) {
        let uncov = ct.full.and_not(covered, ct.nw);
        for &v16 in &ct.coverers[t] {
            let v = v16 as usize;
            if forb.test(v) {
                continue;
            }
            if uncov.is_subset_of(&ct.masks[v], ct.nw) {
                acc[depth] = v as u32;
                if !check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline) {
                    return false;
                }
            }
        }
        return true;
    }
    for v in 1..=ct.half {
        if forb.test(v) {
            continue;
        }
        acc[depth] = v as u32;
        if !check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline) {
            return false;
        }
    }
    true
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn unit_propagate(
    ctx: &ChainContext,
    rem: &mut usize,
    covered: &mut BitSet,
    uncov: &mut BitSet,
    forb: &mut BitSet,
    acc: &mut [u32; MAX_N],
    depth: &mut usize,
    st: &mut DfsNodeState,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> Result<u32, bool> {
    let ct = &ctx.ct;
    let min_d = ctx.min_prop_depth();
    let mut forced = 0u32;
    loop {
        if *rem <= 1 {
            return Ok(forced);
        }
        let mut t_unit = usize::MAX;
        for w in 0..ct.nw {
            let mut bits = uncov.w[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let t = (w << 6) + b;
                let d = st.deg[t];
                if d == 0 {
                    stats.cap_prunes += 1;
                    return Err(true);
                }
                if d == 1 && t_unit == usize::MAX {
                    t_unit = t;
                }
            }
        }
        if t_unit == usize::MAX || !ctx.unit_prop || *depth < min_d {
            return Ok(forced);
        }
        let mut chosen_v = 0usize;
        for &v16 in &ct.coverers[t_unit] {
            let v = v16 as usize;
            if !forb.test(v) {
                chosen_v = v;
                break;
            }
        }
        if chosen_v == 0 {
            stats.cap_prunes += 1;
            return Err(true);
        }
        acc[*depth] = chosen_v as u32;
        *depth += 1;
        *rem -= 1;
        forced += 1;
        let newly_cov = ct.masks[chosen_v].and_not(covered, ct.nw);
        *covered = covered.or(&ct.masks[chosen_v], ct.nw);
        *uncov = ct.full.and_not(covered, ct.nw);
        dec_cv_for_newly_cov(ct, &newly_cov, &mut st.cv);

        if ctx.orderly && orderly_cut(ctx, acc, *depth, false) {
            return Err(true);
        }
        if ctx.orderly_lvl >= 4 && o4_cut(ctx, acc, *depth, false) {
            return Err(true);
        }
        if ctx.orderly_lvl >= 5 && o5_cut(ctx, acc, *depth, false, stats) {
            return Err(true);
        }

        if ctx.orderly_lvl >= 3 {
            let mut add_forb = stats.of[chosen_v];
            if ctx.orderly_lvl >= 4 && *depth >= 3 {
                collect_o4_forb(ctx, acc, *depth, false, &mut add_forb);
            }
            if ctx.orderly_lvl >= 5 && *depth >= 4 {
                collect_o5_forb(ctx, acc, *depth, false, stats, &mut add_forb);
            }
            let new_forb = add_forb.and_not(forb, ct.cov_nw);
            if !new_forb.is_zero(ct.cov_nw) {
                *forb = forb.or(&new_forb, ct.cov_nw);
                dec_deg_for_new_forb(ct, &new_forb, uncov, &mut st.deg);
            }
        }

        if *rem == 0 {
            if uncov.is_zero(ct.nw) {
                return Err(check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline));
            }
            return Err(true);
        }
    }
}

#[inline(always)]
fn eval_cap_prune(
    ctx: &ChainContext,
    rem: usize,
    uncov: &BitSet,
    forb: &BitSet,
    cv: &[u16; 641],
    need_out: &mut u32,
    top_out: &mut [u32; MAX_N],
    have_cap_out: &mut bool,
    stats: &mut LocalStats,
) -> bool {
    let ct = &ctx.ct;
    let cap = CAP_PRUNE.load(Ordering::Relaxed);
    *need_out = 0;
    *top_out = [0u32; MAX_N];
    *have_cap_out = false;
    if cap >= 1 && rem >= CAP_MIN_REM.load(Ordering::Relaxed).max(2) {
        *have_cap_out = true;
        let mut need = 0u32;
        for i in 0..ct.nw {
            need += uncov.w[i].count_ones();
        }
        *need_out = need;
        for w in 0..ct.cov_nw {
            let mut bits = ctx.allowed_full.w[w] & !forb.w[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let v = (w << 6) + b;
                let c = cv[v] as u32;
                if c > top_out[rem - 1] {
                    let mut j = rem - 1;
                    while j > 0 && top_out[j - 1] < c {
                        top_out[j] = top_out[j - 1];
                        j -= 1;
                    }
                    top_out[j] = c;
                }
            }
        }
        let tot: u32 = top_out[..rem].iter().sum();
        if tot < need {
            stats.cap_prunes += 1;
            return true;
        }
        if cap >= 2 && rem >= 3 {
            let mut lb = 0f64;
            for w in 0..ct.nw {
                let mut bits = uncov.w[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let t = (w << 6) + b;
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
                    if mx == 0 {
                        stats.cap_prunes += 1;
                        return true;
                    }
                    lb += INV_F64[mx as usize];
                }
            }
            if lb > rem as f64 + 1e-9 {
                stats.cap_prunes += 1;
                return true;
            }
        }
    }
    false
}

/// Greedy Cayley/dynamic disjointness clique lower bound on `uncov` (`LR_CLIQUE=1|2`).
/// Returns `(pruned, fixed_any)`.
/// - Mode 1: static `ct.disjoint_times` Cayley clique (fast exit when `!ct.has_disjoint_pairs`).
/// - Mode 2: dynamic `forb`-aware clique + exact `|K| == rem` fixing (forbids any `v` outside the `K` coverer sets).
#[inline]
fn eval_clique_prune(
    ctx: &ChainContext,
    rem: usize,
    uncov: &BitSet,
    forb: &mut BitSet,
    st: &mut DfsNodeState,
    stats: &mut LocalStats,
) -> (bool, bool) {
    let ct = &ctx.ct;
    if ctx.clique_mode == 1 {
        if !ct.has_disjoint_pairs {
            return (false, false);
        }
        let mut cand = *uncov;
        let mut k = 0usize;
        while !cand.is_zero(ct.nw) {
            let mut best_t = usize::MAX;
            let mut best_d = u16::MAX;
            for w in 0..ct.nw {
                let mut bits = cand.w[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let t = (w << 6) + b;
                    let d = st.deg[t];
                    if d < best_d {
                        best_d = d;
                        best_t = t;
                    }
                }
            }
            if best_t == usize::MAX {
                break;
            }
            k += 1;
            if k > rem {
                stats.clique_prunes += 1;
                stats.cap_prunes += 1;
                return (true, false);
            }
            for w in 0..ct.nw {
                cand.w[w] &= ct.disjoint_times[best_t].w[w];
            }
        }
        return (false, false);
    }

    // Mode 2: dynamic forb-aware greedy clique + exact |K| == rem fixing.
    let mut times = [0u32; 640];
    let mut nu = 0usize;
    for w in 0..ct.nw {
        let mut bits = uncov.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let t = (w << 6) + b;
            let d = st.deg[t];
            if d == 0 {
                stats.clique_prunes += 1;
                stats.cap_prunes += 1;
                return (true, false);
            }
            times[nu] = ((d as u32) << 16) | (t as u32);
            nu += 1;
        }
    }
    if nu <= rem {
        return (false, false);
    }
    times[..nu].sort_unstable();

    let mut used_cov = BitSet::ZERO;
    let mut k = 0usize;
    for &packed in &times[..nu] {
        let t = (packed & 0xFFFF) as usize;
        let cov_t = &ct.coverer_bits[t];
        let mut overlap = 0u64;
        for w in 0..ct.cov_nw {
            overlap |= cov_t.w[w] & !forb.w[w] & used_cov.w[w];
        }
        if overlap == 0 {
            k += 1;
            if k > rem {
                stats.clique_prunes += 1;
                stats.cap_prunes += 1;
                return (true, false);
            }
            for w in 0..ct.cov_nw {
                used_cov.w[w] |= cov_t.w[w] & !forb.w[w];
            }
        }
    }

    if k == rem {
        let mut new_forb = BitSet::ZERO;
        for w in 0..ct.cov_nw {
            new_forb.w[w] = ctx.allowed_full.w[w] & !forb.w[w] & !used_cov.w[w];
        }
        if !new_forb.is_zero(ct.cov_nw) {
            *forb = forb.or(&new_forb, ct.cov_nw);
            dec_deg_for_new_forb(ct, &new_forb, uncov, &mut st.deg);
            stats.clique_fixed += new_forb.count_ones(ct.cov_nw) as u64;
            return (false, true);
        }
    }
    (false, false)
}

/// Unweighted Hunter-Worsley star overlap tightening (`LR_HW >= 1`).
/// Checks residual coverage conditioned on the first (largest-`cv`) chosen candidate among `T_slack`.
#[inline]
fn eval_hw_unweighted(
    ctx: &ChainContext,
    rem: usize,
    uncov: &BitSet,
    forb: &BitSet,
    cv: &[u16; 641],
    need: u32,
    top: &[u32; MAX_N],
    stats: &mut LocalStats,
) -> bool {
    let ct = &ctx.ct;
    let tot: u32 = top[..rem].iter().sum();
    if tot < need {
        return false;
    }
    let slack = tot - need;
    if slack > top[0] {
        return false;
    }
    let min_c = top[rem - 1].saturating_sub(slack);
    let mut cand = [(0u16, 0u16); 49];
    let mut m = 0usize;
    for w in 0..ct.cov_nw {
        let mut bits = ctx.allowed_full.w[w] & !forb.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let v = (w << 6) + b;
            let c = cv[v] as u32;
            if c >= min_c {
                cand[m] = (c as u16, v as u16);
                m += 1;
                if m > 48 {
                    return false;
                }
            }
        }
    }
    if m < rem {
        stats.hw_prunes += 1;
        stats.cap_prunes += 1;
        return true;
    }
    cand[..m].sort_unstable_by(|a, b| b.0.cmp(&a.0));
    for i in 0..=(m - rem) {
        let (c0_16, v0_16) = cand[i];
        let c0 = c0_16 as u32;
        if c0 >= need {
            return false;
        }
        if c0 + (rem as u32 - 1) * (cand[i + 1].0 as u32) < need {
            break;
        }
        let rem_need = need - c0;
        let v0 = v0_16 as usize;
        let uncov_not_v0 = uncov.and_not(&ct.masks[v0], ct.nw);
        let mut top_res = [0u32; MAX_N];
        let mut kth_res = 0u32;
        for j in (i + 1)..m {
            let (cj_16, vj_16) = cand[j];
            if (cj_16 as u32) <= kth_res {
                break;
            }
            let mv = &ct.masks[vj_16 as usize];
            let mut rc = 0u32;
            for nw_i in 0..ct.nw {
                rc += (mv.w[nw_i] & uncov_not_v0.w[nw_i]).count_ones();
            }
            if rc > kth_res {
                let mut pos = rem - 2;
                while pos > 0 && top_res[pos - 1] < rc {
                    top_res[pos] = top_res[pos - 1];
                    pos -= 1;
                }
                top_res[pos] = rc;
                kth_res = top_res[rem - 2];
            }
        }
        let res_sum: u32 = top_res[..rem - 1].iter().sum();
        if res_sum >= rem_need {
            return false;
        }
    }
    stats.hw_prunes += 1;
    stats.cap_prunes += 1;
    true
}

/// Fast register-resident `SmallBitSet<NW>` version of `handle_rem1` (zero heap/stack bloat).
#[inline(always)]
fn handle_rem1_small<const NW: usize>(
    ctx: &ChainContext,
    covered: &SmallBitSet<NW>,
    forb: &SmallBitSet<NW>,
    acc: &mut [u32; MAX_N],
    depth: usize,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    let ct = &ctx.ct;
    if let Some(t) = SmallBitSet::<NW>::first_diff_from_bitset(&ct.full, covered) {
        let uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, covered);
        for &v16 in &ct.coverers[t] {
            let v = v16 as usize;
            if forb.test(v) {
                continue;
            }
            if uncov.is_subset_of_bitset(&ct.masks[v]) {
                acc[depth] = v as u32;
                if !check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline) {
                    return false;
                }
            }
        }
        return true;
    }
    for v in 1..=ct.half {
        if forb.test(v) {
            continue;
        }
        acc[depth] = v as u32;
        if !check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline) {
            return false;
        }
    }
    true
}

/// Fast register-resident `SmallBitSet<NW>` MRV picker using `ct.coverer_bits[t]`.
#[inline(always)]
fn pick_mrv_time_small<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    forb: &SmallBitSet<NW>,
) -> Option<(usize, u32)> {
    let mut best_t = usize::MAX;
    let mut best_deg = u32::MAX;
    for w in 0..NW {
        let mut uw = uncov.w[w];
        while uw != 0 {
            let bit = uw.trailing_zeros() as usize;
            uw &= uw - 1;
            let t = (w << 6) + bit;
            let deg = SmallBitSet::<NW>::count_bitset_and_not(&ct.coverer_bits[t], forb);
            if deg < best_deg {
                best_deg = deg;
                best_t = t;
                if deg <= 1 {
                    return Some((best_t, best_deg));
                }
            }
        }
    }
    if best_t == usize::MAX {
        None
    } else {
        Some((best_t, best_deg))
    }
}

/// Fast zero-allocation DFS (`wgain == 0 && !unit_prop && lpcut == 0 && branch == 0 && orderly_lvl <= 4`).
/// Keeps `covered`, `forb`, `uncov` completely in `SmallBitSet<NW>` registers without `DfsNodeState`.
#[allow(clippy::too_many_arguments)]
fn cover_dfs_fast<const NW: usize>(
    ctx: &ChainContext,
    rem: usize,
    covered: SmallBitSet<NW>,
    forb: SmallBitSet<NW>,
    acc: &mut [u32; MAX_N],
    depth: usize,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    stats.cover_nodes += 1;
    if (stats.cover_nodes & 0xFFF) == 0 {
        if stop.load(Ordering::Relaxed) {
            return false;
        }
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                stop.store(true, Ordering::Relaxed);
                return false;
            }
        }
    }
    if ctx.orderly && orderly_cut(ctx, acc, depth, false) {
        return true;
    }
    if ctx.orderly_lvl >= 4 && o4_cut(ctx, acc, depth, false) {
        return true;
    }
    if ctx.gpu_rem > 0
        && !stats.in_gpu_steal
        && rem >= 2
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
    {
        let (item_rho, item_sigma, item_t1) = if ctx.orderly_lvl >= 3 && depth >= 2 {
            let r = ctx.root_rank[acc[1] as usize];
            if ctx.root_t0 != usize::MAX && (r as usize) < ctx.ct.coverers[ctx.root_t0].len() {
                if ctx.orderly_lvl >= 4 && depth >= 3 && (r as usize) < ctx.tau1_time.len() {
                    let t1_val = ctx.tau1_time[r as usize];
                    let t1_u16 = if t1_val == usize::MAX { 0xFFFF } else { t1_val as u16 };
                    let sig = ctx.rank1[r as usize][acc[2] as usize];
                    (r, sig, t1_u16)
                } else {
                    (r, 0, 0xFFFF)
                }
            } else {
                (0, 0, 0xFFFF)
            }
        } else {
            (0, 0, 0xFFFF)
        };
        stats
            .gpu_queue
            .push(crate::metal_gpu::GpuWorkItem::from_state_small::<NW>(
                rem, &covered, &forb, acc, depth,
            ).with_o4(item_rho, item_sigma, item_t1));
        stats.gpu_items += 1;
        if stats.gpu_queue.len() >= 1024 {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier(&mut stats.gpu_queue);
            }
        }
        return true;
    }
    let ct = &ctx.ct;
    if rem == 0 {
        if covered.is_eq_bitset(&ct.full) {
            return check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline);
        }
        return true;
    }
    if rem == 1 {
        return handle_rem1_small(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
    }

    let uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, &covered);
    let cap = CAP_PRUNE.load(Ordering::Relaxed);
    let mut need = 0u32;
    let mut cv = [0u16; 641];
    let mut top = [0u32; MAX_N];
    let mut have_cap = false;
    if cap >= 1 && rem >= CAP_MIN_REM.load(Ordering::Relaxed).max(2) {
        have_cap = true;
        need = uncov.count_ones();
        for w in 0..NW {
            let mut bits = ctx.allowed_full.w[w] & !forb.w[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let v = (w << 6) + b;
                let c = uncov.count_and_bitset(&ct.masks[v]);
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
        }
        let tot: u32 = top[..rem].iter().sum();
        if tot < need {
            stats.cap_prunes += 1;
            return true;
        }
        if cap >= 2 && rem >= 3 {
            let mut lb = 0f64;
            for w in 0..NW {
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
                        stats.cap_prunes += 1;
                        return true;
                    }
                    lb += INV_F64[mx as usize];
                }
            }
            if lb > rem as f64 + 1e-9 {
                stats.cap_prunes += 1;
                return true;
            }
        }
    }

    match pick_mrv_time_small(ct, &uncov, &forb) {
        Some((t, deg)) => {
            if deg == 0 {
                return true;
            }
            let mut cur_forb = forb;
            for &v16 in &ct.coverers[t] {
                let v = v16 as usize;
                if cur_forb.test(v) {
                    continue;
                }
                if have_cap {
                    let need2 = need.saturating_sub(cv[v] as u32);
                    let ub: u32 = top[..rem - 1].iter().sum();
                    if need2 > ub {
                        stats.cap_prunes += 1;
                        cur_forb.set(v);
                        continue;
                    }
                }
                let next_cov = covered.or_bitset(&ct.masks[v]);
                acc[depth] = v as u32;
                let mut child_forb = cur_forb;
                if ctx.orderly_lvl >= 3 {
                    child_forb = child_forb.or_bitset(&stats.of[v]);
                    if ctx.orderly_lvl >= 4 && depth + 1 >= 3 {
                        collect_o4_forb_words(ctx, acc, depth + 1, false, &mut child_forb.w);
                    }
                }
                if !cover_dfs_fast::<NW>(
                    ctx,
                    rem - 1,
                    next_cov,
                    child_forb,
                    acc,
                    depth + 1,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                ) {
                    return false;
                }
                cur_forb.set(v);
            }
            true
        }
        None => {
            let mut cur_forb = forb;
            for v in 1..=ct.half {
                if cur_forb.test(v) {
                    continue;
                }
                acc[depth] = v as u32;
                if !cover_dfs_fast::<NW>(
                    ctx,
                    rem - 1,
                    covered,
                    cur_forb,
                    acc,
                    depth + 1,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                ) {
                    return false;
                }
                cur_forb.set(v);
            }
            true
        }
    }
}

/// Compact per-thread DFS stack storing strictly `half + 1` `cv` entries and `half` `deg` entries
/// per depth level in two contiguous buffers for L1 cache locality.
struct SmallDfsStack {
    cv: Vec<u16>,
    deg: Vec<u16>,
    cv_stride: usize,
    deg_stride: usize,
}

impl SmallDfsStack {
    fn new(half: usize) -> Self {
        let cv_stride = half + 1;
        let deg_stride = half;
        Self {
            cv: vec![0u16; (MAX_N + 2) * cv_stride],
            deg: vec![0u16; (MAX_N + 2) * deg_stride],
            cv_stride,
            deg_stride,
        }
    }

    #[inline(always)]
    fn node_mut(&mut self, d: usize) -> (&mut [u16], &mut [u16]) {
        let cs = self.cv_stride;
        let ds = self.deg_stride;
        let c0 = d * cs;
        let d0 = d * ds;
        (&mut self.cv[c0..c0 + cs], &mut self.deg[d0..d0 + ds])
    }

    #[inline(always)]
    fn cv_at(&self, d: usize) -> &[u16] {
        let c0 = d * self.cv_stride;
        &self.cv[c0..c0 + self.cv_stride]
    }

    #[inline(always)]
    fn deg_at(&self, d: usize) -> &[u16] {
        let d0 = d * self.deg_stride;
        &self.deg[d0..d0 + self.deg_stride]
    }

    #[inline(always)]
    fn deg_at_mut(&mut self, d: usize) -> &mut [u16] {
        let d0 = d * self.deg_stride;
        &mut self.deg[d0..d0 + self.deg_stride]
    }

    #[inline(always)]
    fn copy_to_child(&mut self, par_d: usize, ch_d: usize) -> (&mut [u16], &mut [u16]) {
        debug_assert!(par_d < ch_d);
        let cs = self.cv_stride;
        let ds = self.deg_stride;
        let (lo_cv, hi_cv) = self.cv.split_at_mut(ch_d * cs);
        let par_cv = &lo_cv[par_d * cs..par_d * cs + cs];
        let ch_cv = &mut hi_cv[..cs];
        ch_cv[1..].copy_from_slice(&par_cv[1..]);

        let (lo_deg, hi_deg) = self.deg.split_at_mut(ch_d * ds);
        let par_deg = &lo_deg[par_d * ds..par_d * ds + ds];
        let ch_deg = &mut hi_deg[..ds];
        ch_deg.copy_from_slice(par_deg);
        (ch_cv, ch_deg)
    }
}

#[inline(always)]
fn init_dfs_node_state_small<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    forb: &SmallBitSet<NW>,
    cv: &mut [u16],
    deg: &mut [u16],
) {
    for v in 1..=ct.half {
        cv[v] = uncov.count_and_bitset(&ct.masks[v]) as u16;
    }
    let mut w = 0;
    while w < NW {
        let mut bits = uncov.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let t = (w << 6) + b;
            deg[t] = SmallBitSet::<NW>::count_bitset_and_not(&ct.coverer_bits[t], forb) as u16;
        }
        w += 1;
    }
}

#[inline(always)]
fn dec_cv_for_newly_cov_small<const NW: usize>(
    ct: &CoverTables,
    newly_cov: &SmallBitSet<NW>,
    cv: &mut [u16],
) {
    let mut w = 0;
    while w < NW {
        let mut bits = newly_cov.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let t = (w << 6) + b;
            for &v16 in &ct.coverers[t] {
                cv[v16 as usize] -= 1;
            }
        }
        w += 1;
    }
}

#[inline(always)]
fn dec_deg_for_new_forb_small<const NW: usize>(
    ct: &CoverTables,
    new_forb: &SmallBitSet<NW>,
    uncov: &SmallBitSet<NW>,
    deg: &mut [u16],
) {
    let mut w = 0;
    while w < NW {
        let mut bits = new_forb.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let v = (w << 6) + b;
            if v >= 1 && v <= ct.half {
                crate::wgain::dec_deg_for_v_small::<NW>(ct, v, uncov, deg);
            }
        }
        w += 1;
    }
}

#[inline(always)]
fn pick_mrv_time_from_deg_small<const NW: usize>(
    uncov: &SmallBitSet<NW>,
    deg: &[u16],
) -> Option<(usize, u32)> {
    let mut best_t = usize::MAX;
    let mut best_deg = u32::MAX;
    let mut w = 0;
    while w < NW {
        let mut u = uncov.w[w];
        while u != 0 {
            let bit = u.trailing_zeros() as usize;
            u &= u - 1;
            let t = (w << 6) + bit;
            let d = deg[t] as u32;
            if d < best_deg {
                best_deg = d;
                best_t = t;
                if d <= 1 {
                    return Some((best_t, best_deg));
                }
            }
        }
        w += 1;
    }
    if best_t == usize::MAX {
        None
    } else {
        Some((best_t, best_deg))
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn unit_propagate_small<const NW: usize>(
    ctx: &ChainContext,
    rem: &mut usize,
    covered: &mut SmallBitSet<NW>,
    uncov: &mut SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    acc: &mut [u32; MAX_N],
    depth: &mut usize,
    cv: &mut [u16],
    deg: &mut [u16],
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> Result<(u32, u32), bool> {
    let ct = &ctx.ct;
    let min_d = ctx.min_prop_depth();
    let mut forced = 0u32;
    loop {
        if *rem <= 1 {
            return Ok((forced, 0));
        }
        let mut t_unit = usize::MAX;
        let mut need = 0u32;
        let mut w = 0;
        while w < NW {
            let word = uncov.w[w];
            need += word.count_ones();
            let mut bits = word;
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let t = (w << 6) + b;
                let d = deg[t];
                if d == 0 {
                    stats.cap_prunes += 1;
                    return Err(true);
                }
                if d == 1 && t_unit == usize::MAX {
                    t_unit = t;
                }
            }
            w += 1;
        }
        if t_unit == usize::MAX || !ctx.unit_prop || *depth < min_d {
            return Ok((forced, need));
        }
        let mut chosen_v = 0usize;
        for &v16 in &ct.coverers[t_unit] {
            let v = v16 as usize;
            if !forb.test(v) {
                chosen_v = v;
                break;
            }
        }
        if chosen_v == 0 {
            stats.cap_prunes += 1;
            return Err(true);
        }
        acc[*depth] = chosen_v as u32;
        *depth += 1;
        *rem -= 1;
        forced += 1;
        let newly_cov = SmallBitSet::<NW>::and_not_from_bitset(&ct.masks[chosen_v], covered);
        *covered = covered.or_bitset(&ct.masks[chosen_v]);
        *uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, covered);
        dec_cv_for_newly_cov_small::<NW>(ct, &newly_cov, cv);

        if ctx.orderly && orderly_cut(ctx, acc, *depth, false) {
            return Err(true);
        }
        if ctx.orderly_lvl >= 4 && o4_cut(ctx, acc, *depth, false) {
            return Err(true);
        }
        if ctx.orderly_lvl >= 5 && o5_cut(ctx, acc, *depth, false, stats) {
            return Err(true);
        }

        if ctx.orderly_lvl >= 3 {
            let mut add_forb = SmallBitSet::<NW>::from_bitset(&stats.of[chosen_v]);
            if ctx.orderly_lvl >= 4 && *depth >= 3 {
                collect_o4_forb_words(ctx, acc, *depth, false, &mut add_forb.w);
            }
            if ctx.orderly_lvl >= 5 && *depth >= 4 {
                collect_o5_forb_words(ctx, acc, *depth, false, stats, &mut add_forb.w);
            }
            let new_forb = add_forb.and_not(forb);
            if !new_forb.is_zero() {
                *forb = forb.or(&new_forb);
                dec_deg_for_new_forb_small::<NW>(ct, &new_forb, uncov, deg);
            }
        }

        if *rem == 0 {
            if uncov.is_zero() {
                return Err(check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline));
            }
            return Err(true);
        }
    }
}

#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn eval_cap_prune_small<const NW: usize>(
    ctx: &ChainContext,
    rem: usize,
    uncov: &SmallBitSet<NW>,
    forb: &SmallBitSet<NW>,
    cv: &[u16],
    need: u32,
    skip_cap2: bool,
    top_out: &mut [u32; MAX_N],
    have_cap_out: &mut bool,
    stats: &mut LocalStats,
) -> bool {
    let ct = &ctx.ct;
    let cap = CAP_PRUNE.load(Ordering::Relaxed);
    *top_out = [0u32; MAX_N];
    *have_cap_out = false;
    if cap >= 1 && rem >= CAP_MIN_REM.load(Ordering::Relaxed).max(2) {
        *have_cap_out = true;
        let mut w = 0;
        while w < NW {
            let mut bits = ctx.allowed_full.w[w] & !forb.w[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let v = (w << 6) + b;
                let c = cv[v] as u32;
                if c > top_out[rem - 1] {
                    let mut j = rem - 1;
                    while j > 0 && top_out[j - 1] < c {
                        top_out[j] = top_out[j - 1];
                        j -= 1;
                    }
                    top_out[j] = c;
                }
            }
            w += 1;
        }
        let tot: u32 = top_out[..rem].iter().sum();
        if tot < need {
            stats.cap_prunes += 1;
            return true;
        }
        if !skip_cap2 && cap >= 2 && rem >= 3 {
            let mut lb = 0f64;
            let mut w = 0;
            while w < NW {
                let mut bits = uncov.w[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let t = (w << 6) + b;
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
                    if mx == 0 {
                        stats.cap_prunes += 1;
                        return true;
                    }
                    lb += INV_F64[mx as usize];
                }
                w += 1;
            }
            if lb > rem as f64 + 1e-9 {
                stats.cap_prunes += 1;
                return true;
            }
        }
    }
    false
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn eval_hw_unweighted_small<const NW: usize>(
    ctx: &ChainContext,
    rem: usize,
    uncov: &SmallBitSet<NW>,
    forb: &SmallBitSet<NW>,
    cv: &[u16],
    need: u32,
    top: &[u32; MAX_N],
    stats: &mut LocalStats,
) -> bool {
    let ct = &ctx.ct;
    let tot: u32 = top[..rem].iter().sum();
    if tot < need {
        return false;
    }
    let slack = tot - need;
    if slack > top[0] {
        return false;
    }
    let min_c = top[rem - 1].saturating_sub(slack);
    let mut cand = [(0u16, 0u16); 49];
    let mut m = 0usize;
    let mut w = 0;
    while w < NW {
        let mut bits = ctx.allowed_full.w[w] & !forb.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let v = (w << 6) + b;
            let c = cv[v] as u32;
            if c >= min_c {
                cand[m] = (c as u16, v as u16);
                m += 1;
                if m > 48 {
                    return false;
                }
            }
        }
        w += 1;
    }
    if m < rem {
        stats.hw_prunes += 1;
        stats.cap_prunes += 1;
        return true;
    }
    cand[..m].sort_unstable_by(|a, b| b.0.cmp(&a.0));
    for i in 0..=(m - rem) {
        let (c0_16, v0_16) = cand[i];
        let c0 = c0_16 as u32;
        if c0 >= need {
            return false;
        }
        if c0 + (rem as u32 - 1) * (cand[i + 1].0 as u32) < need {
            break;
        }
        let rem_need = need - c0;
        let v0 = v0_16 as usize;
        let uncov_not_v0 = uncov.and_not_bitset(&ct.masks[v0]);
        let mut top_res = [0u32; MAX_N];
        let mut kth_res = 0u32;
        for j in (i + 1)..m {
            let (cj_16, vj_16) = cand[j];
            if (cj_16 as u32) <= kth_res {
                break;
            }
            let rc = uncov_not_v0.count_and_bitset(&ct.masks[vj_16 as usize]);
            if rc > kth_res {
                let mut pos = rem - 2;
                while pos > 0 && top_res[pos - 1] < rc {
                    top_res[pos] = top_res[pos - 1];
                    pos -= 1;
                }
                top_res[pos] = rc;
                kth_res = top_res[rem - 2];
            }
        }
        let res_sum: u32 = top_res[..rem - 1].iter().sum();
        if res_sum >= rem_need {
            return false;
        }
    }
    stats.hw_prunes += 1;
    stats.cap_prunes += 1;
    true
}

#[inline]
fn eval_clique_prune_small<const NW: usize>(
    ctx: &ChainContext,
    rem: usize,
    uncov: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    deg: &mut [u16],
    stats: &mut LocalStats,
) -> (bool, bool) {
    let ct = &ctx.ct;
    if ctx.clique_mode == 1 {
        if !ct.has_disjoint_pairs {
            return (false, false);
        }
        let mut cand = *uncov;
        let mut k = 0usize;
        while !cand.is_zero() {
            let mut best_t = usize::MAX;
            let mut best_d = u16::MAX;
            let mut w = 0;
            while w < NW {
                let mut bits = cand.w[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let t = (w << 6) + b;
                    let d = deg[t];
                    if d < best_d {
                        best_d = d;
                        best_t = t;
                    }
                }
                w += 1;
            }
            if best_t == usize::MAX {
                break;
            }
            k += 1;
            if k > rem {
                stats.clique_prunes += 1;
                stats.cap_prunes += 1;
                return (true, false);
            }
            let dt = &ct.disjoint_times[best_t];
            let mut w = 0;
            while w < NW {
                cand.w[w] &= dt.w[w];
                w += 1;
            }
        }
        return (false, false);
    }

    let mut times = [0u32; 640];
    let mut nu = 0usize;
    let mut w = 0;
    while w < NW {
        let mut bits = uncov.w[w];
        while bits != 0 {
            let b = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let t = (w << 6) + b;
            let d = deg[t];
            if d == 0 {
                stats.clique_prunes += 1;
                stats.cap_prunes += 1;
                return (true, false);
            }
            times[nu] = ((d as u32) << 16) | (t as u32);
            nu += 1;
        }
        w += 1;
    }
    if nu <= rem {
        return (false, false);
    }
    times[..nu].sort_unstable();

    let mut used_cov = SmallBitSet::<NW>::ZERO;
    let mut k = 0usize;
    for &packed in &times[..nu] {
        let t = (packed & 0xFFFF) as usize;
        let cov_t = &ct.coverer_bits[t];
        let mut overlap = 0u64;
        let mut w = 0;
        while w < NW {
            overlap |= cov_t.w[w] & !forb.w[w] & used_cov.w[w];
            w += 1;
        }
        if overlap == 0 {
            k += 1;
            if k > rem {
                stats.clique_prunes += 1;
                stats.cap_prunes += 1;
                return (true, false);
            }
            let mut w = 0;
            while w < NW {
                used_cov.w[w] |= cov_t.w[w] & !forb.w[w];
                w += 1;
            }
        }
    }

    if k == rem {
        let mut new_forb = SmallBitSet::<NW>::ZERO;
        let mut w = 0;
        while w < NW {
            new_forb.w[w] = ctx.allowed_full.w[w] & !forb.w[w] & !used_cov.w[w];
            w += 1;
        }
        if !new_forb.is_zero() {
            *forb = forb.or(&new_forb);
            dec_deg_for_new_forb_small::<NW>(ct, &new_forb, uncov, deg);
            stats.clique_fixed += new_forb.count_ones() as u64;
            return (false, true);
        }
    }
    (false, false)
}

/// Fast register-resident `SmallBitSet<NW>` DFS for algebraic pruning/branching
/// (`wgain`, `clique`, `unit_prop`, `hw`, `branch_mode == 4`, `orderly_lvl <= 5`, `lpcut == 0`).
#[allow(clippy::too_many_arguments)]
fn cover_dfs_fast_alg<const NW: usize>(
    ctx: &ChainContext,
    mut rem: usize,
    mut covered: SmallBitSet<NW>,
    mut forb: SmallBitSet<NW>,
    acc: &mut [u32; MAX_N],
    mut depth: usize,
    small_stack: &mut SmallDfsStack,
    wgain_scr: &mut crate::wgain::WGainScratch,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    let orig_depth = depth;
    stats.cover_nodes += 1;
    if (stats.cover_nodes & 0xFFF) == 0 {
        if stop.load(Ordering::Relaxed) {
            return false;
        }
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                stop.store(true, Ordering::Relaxed);
                return false;
            }
        }
    }
    if ctx.orderly && orderly_cut(ctx, acc, depth, false) {
        return true;
    }
    if ctx.orderly_lvl >= 4 && o4_cut(ctx, acc, depth, false) {
        return true;
    }
    if ctx.orderly_lvl >= 5 && o5_cut(ctx, acc, depth, false, stats) {
        return true;
    }
    if ctx.gpu_rem > 0
        && !stats.in_gpu_steal
        && rem >= 2
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
    {
        let (item_rho, item_sigma, item_t1) = if ctx.orderly_lvl >= 3 && depth >= 2 {
            let r = ctx.root_rank[acc[1] as usize];
            if ctx.root_t0 != usize::MAX && (r as usize) < ctx.ct.coverers[ctx.root_t0].len() {
                if ctx.orderly_lvl >= 4 && depth >= 3 && (r as usize) < ctx.tau1_time.len() {
                    let t1_val = ctx.tau1_time[r as usize];
                    let t1_u16 = if t1_val == usize::MAX { 0xFFFF } else { t1_val as u16 };
                    let sig = ctx.rank1[r as usize][acc[2] as usize];
                    (r, sig, t1_u16)
                } else {
                    (r, 0, 0xFFFF)
                }
            } else {
                (0, 0, 0xFFFF)
            }
        } else {
            (0, 0, 0xFFFF)
        };
        stats
            .gpu_queue
            .push(crate::metal_gpu::GpuWorkItem::from_state_small::<NW>(
                rem, &covered, &forb, acc, depth,
            ).with_o4(item_rho, item_sigma, item_t1));
        stats.gpu_items += 1;
        if stats.gpu_queue.len() >= 1024 {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier(&mut stats.gpu_queue);
            }
        }
        return true;
    }
    let ct = &ctx.ct;
    if rem == 0 {
        if covered.is_eq_bitset(&ct.full) {
            return check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline);
        }
        return true;
    }
    if rem == 1 {
        return handle_rem1_small(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
    }

    let mut uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, &covered);
    #[cfg(debug_assertions)]
    {
        let cv_dbg = small_stack.cv_at(orig_depth);
        let deg_dbg = small_stack.deg_at(orig_depth);
        for v in 1..=ct.half {
            let c = uncov.count_and_bitset(&ct.masks[v]);
            debug_assert_eq!(cv_dbg[v] as u32, c, "small inc cv mismatch at v={v} depth={orig_depth}");
        }
        for w in 0..ct.nw {
            let mut bits = uncov.w[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let t = (w << 6) + b;
                debug_assert_eq!(
                    deg_dbg[t] as u32,
                    SmallBitSet::<NW>::count_bitset_and_not(&ct.coverer_bits[t], &forb),
                    "small inc deg mismatch at t={t} depth={orig_depth}"
                );
            }
        }
    }

    let mut need = {
        let (cv_s, deg_s) = small_stack.node_mut(orig_depth);
        match unit_propagate_small::<NW>(
            ctx,
            &mut rem,
            &mut covered,
            &mut uncov,
            &mut forb,
            acc,
            &mut depth,
            cv_s,
            deg_s,
            stats,
            stop,
            max_surv,
            deadline,
        ) {
            Ok((_forced, n)) => n,
            Err(ret) => return ret,
        }
    };
    if rem == 1 {
        return handle_rem1_small(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
    }

    let mut top = [0u32; MAX_N];
    let mut have_cap = false;
    let skip_cap2 = ctx.wgain_mode > 0 && rem >= ctx.wgain_min_rem;
    if eval_cap_prune_small::<NW>(
        ctx,
        rem,
        &uncov,
        &forb,
        small_stack.cv_at(orig_depth),
        need,
        skip_cap2,
        &mut top,
        &mut have_cap,
        stats,
    ) {
        return true;
    }

    if ctx.clique_mode > 0 && rem >= 2 {
        let (pruned, fixed_any) = {
            let deg_s = small_stack.deg_at_mut(orig_depth);
            eval_clique_prune_small::<NW>(ctx, rem, &uncov, &mut forb, deg_s, stats)
        };
        if pruned {
            return true;
        }
        if fixed_any {
            let (forced_after, new_need) = {
                let (cv_s, deg_s) = small_stack.node_mut(orig_depth);
                match unit_propagate_small::<NW>(
                    ctx,
                    &mut rem,
                    &mut covered,
                    &mut uncov,
                    &mut forb,
                    acc,
                    &mut depth,
                    cv_s,
                    deg_s,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                ) {
                    Ok(res) => res,
                    Err(ret) => return ret,
                }
            };
            need = new_need;
            if rem == 1 {
                return handle_rem1_small(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
            }
            if forced_after > 0
                && eval_cap_prune_small::<NW>(
                    ctx,
                    rem,
                    &uncov,
                    &forb,
                    small_stack.cv_at(orig_depth),
                    need,
                    skip_cap2,
                    &mut top,
                    &mut have_cap,
                    stats,
                )
            {
                return true;
            }
        }
    }

    if ctx.hw_mode >= 1
        && have_cap
        && rem >= 2
        && eval_hw_unweighted_small::<NW>(
            ctx,
            rem,
            &uncov,
            &forb,
            small_stack.cv_at(orig_depth),
            need,
            &top,
            stats,
        )
    {
        return true;
    }

    if ctx.wgain_mode > 0 && rem >= ctx.wgain_min_rem && rem >= 2 {
        let wmode = match ctx.wgain_mode {
            1 => crate::wgain::WGainMode::InvDeg,
            2 => crate::wgain::WGainMode::InvDegSq,
            _ => crate::wgain::WGainMode::IterDual,
        };
        let hw_weighted = ctx.hw_mode >= 2;
        let wst = {
            let (cv_s, deg_s) = small_stack.node_mut(orig_depth);
            crate::wgain::wgain_prune_small::<NW>(
                ct,
                &uncov,
                &mut forb,
                &ctx.allowed_full,
                rem,
                wmode,
                false,
                hw_weighted,
                cv_s,
                deg_s,
                wgain_scr,
            )
        };
        stats.wgain_dels += wst.deletions as u64;
        if wst.pruned {
            if wst.hw_pruned {
                stats.hw_prunes += 1;
            } else {
                stats.wgain_prunes += 1;
            }
            stats.cap_prunes += 1;
            return true;
        }
        if wst.deletions > 0 {
            let (forced_after, new_need) = {
                let (cv_s, deg_s) = small_stack.node_mut(orig_depth);
                match unit_propagate_small::<NW>(
                    ctx,
                    &mut rem,
                    &mut covered,
                    &mut uncov,
                    &mut forb,
                    acc,
                    &mut depth,
                    cv_s,
                    deg_s,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                ) {
                    Ok(res) => res,
                    Err(ret) => return ret,
                }
            };
            need = new_need;
            if rem == 1 {
                return handle_rem1_small(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
            }
            if forced_after > 0 {
                let skip_cap2_after = ctx.wgain_mode > 0 && rem >= ctx.wgain_min_rem;
                if eval_cap_prune_small::<NW>(
                    ctx,
                    rem,
                    &uncov,
                    &forb,
                    small_stack.cv_at(orig_depth),
                    need,
                    skip_cap2_after,
                    &mut top,
                    &mut have_cap,
                    stats,
                ) {
                    return true;
                }
            }
        }
    }

    let ub_rem_m1: u32 = if have_cap { top[..rem - 1].iter().sum() } else { 0 };

    // Fast 2-step A A^T correlation MRV branching (LR_BRANCH=4).
    if ctx.branch_mode == 4 && (!ctx.orderly || depth >= ctx.min_prop_depth()) {
        let mut min_deg = u16::MAX;
        {
            let deg_s = small_stack.deg_at(orig_depth);
            let mut w = 0;
            while w < NW {
                let mut u = uncov.w[w];
                while u != 0 {
                    let bit = u.trailing_zeros() as usize;
                    u &= u - 1;
                    let t = (w << 6) + bit;
                    let d = deg_s[t];
                    if d == 0 {
                        return true;
                    }
                    if d < min_deg {
                        min_deg = d;
                    }
                }
                w += 1;
            }
        }
        if min_deg != u16::MAX {
            let mut best_t = usize::MAX;
            let mut best_score = u32::MAX;
            {
                let cv_s = small_stack.cv_at(orig_depth);
                let deg_s = small_stack.deg_at(orig_depth);
                let mut w = 0;
                while w < NW {
                    let mut u = uncov.w[w];
                    while u != 0 {
                        let bit = u.trailing_zeros() as usize;
                        u &= u - 1;
                        let t = (w << 6) + bit;
                        if deg_s[t] == min_deg {
                            let mut score = 0u32;
                            for &v16 in &ct.coverers[t] {
                                let v = v16 as usize;
                                if !forb.test(v) {
                                    score += cv_s[v] as u32;
                                }
                            }
                            if (score, t) < (best_score, best_t) {
                                best_score = score;
                                best_t = t;
                            }
                        }
                    }
                    w += 1;
                }
            }
            if best_t != usize::MAX {
                let mut cand = [0u32; 640];
                let mut m = 0usize;
                {
                    let cv_s = small_stack.cv_at(orig_depth);
                    for &v16 in &ct.coverers[best_t] {
                        let v = v16 as usize;
                        if !forb.test(v) {
                            cand[m] = ((cv_s[v] as u32) << 16) | (v as u32);
                            m += 1;
                        }
                    }
                }
                cand[..m].sort_unstable_by(|a, b| b.cmp(a));
                let mut cur_forb = forb;
                for &packed in &cand[..m] {
                    let v = (packed & 0xFFFF) as usize;
                    if cur_forb.test(v) {
                        continue;
                    }
                    if have_cap {
                        let need2 = need.saturating_sub(small_stack.cv_at(orig_depth)[v] as u32);
                        if need2 > ub_rem_m1 {
                            stats.cap_prunes += 1;
                            cur_forb.set(v);
                            crate::wgain::dec_deg_for_v_small::<NW>(
                                ct,
                                v,
                                &uncov,
                                small_stack.deg_at_mut(orig_depth),
                            );
                            continue;
                        }
                    }
                    let newly_cov = SmallBitSet::<NW>::and_not_from_bitset(&ct.masks[v], &covered);
                    let next_cov = covered.or_bitset(&ct.masks[v]);
                    acc[depth] = v as u32;
                    let mut child_forb = cur_forb;
                    if ctx.orderly_lvl >= 3 {
                        child_forb = child_forb.or_bitset(&stats.of[v]);
                        if ctx.orderly_lvl >= 4 && depth + 1 >= 3 {
                            collect_o4_forb_words(ctx, acc, depth + 1, false, &mut child_forb.w);
                        }
                        if ctx.orderly_lvl >= 5 && depth + 1 >= 4 {
                            collect_o5_forb_words(ctx, acc, depth + 1, false, stats, &mut child_forb.w);
                        }
                    }
                    if rem > 2 {
                        let (ch_cv, ch_deg) = small_stack.copy_to_child(orig_depth, depth + 1);
                        if !newly_cov.is_zero() {
                            dec_cv_for_newly_cov_small::<NW>(ct, &newly_cov, ch_cv);
                        }
                        if ctx.orderly_lvl >= 3 {
                            let new_forb = child_forb.and_not(&cur_forb);
                            if !new_forb.is_zero() {
                                let child_uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, &next_cov);
                                dec_deg_for_new_forb_small::<NW>(ct, &new_forb, &child_uncov, ch_deg);
                            }
                        }
                    }
                    if !cover_dfs_fast_alg::<NW>(
                        ctx,
                        rem - 1,
                        next_cov,
                        child_forb,
                        acc,
                        depth + 1,
                        small_stack,
                        wgain_scr,
                        stats,
                        stop,
                        max_surv,
                        deadline,
                    ) {
                        return false;
                    }
                    cur_forb.set(v);
                    crate::wgain::dec_deg_for_v_small::<NW>(
                        ct,
                        v,
                        &uncov,
                        small_stack.deg_at_mut(orig_depth),
                    );
                }
                return true;
            }
        }
    }

    match pick_mrv_time_from_deg_small::<NW>(&uncov, small_stack.deg_at(orig_depth)) {
        Some((t, deg)) => {
            if deg == 0 {
                return true;
            }
            let mut cur_forb = forb;
            for &v16 in &ct.coverers[t] {
                let v = v16 as usize;
                if cur_forb.test(v) {
                    continue;
                }
                if have_cap {
                    let need2 = need.saturating_sub(small_stack.cv_at(orig_depth)[v] as u32);
                    if need2 > ub_rem_m1 {
                        stats.cap_prunes += 1;
                        cur_forb.set(v);
                        crate::wgain::dec_deg_for_v_small::<NW>(
                            ct,
                            v,
                            &uncov,
                            small_stack.deg_at_mut(orig_depth),
                        );
                        continue;
                    }
                }
                let newly_cov = SmallBitSet::<NW>::and_not_from_bitset(&ct.masks[v], &covered);
                let next_cov = covered.or_bitset(&ct.masks[v]);
                acc[depth] = v as u32;
                let mut child_forb = cur_forb;
                if ctx.orderly_lvl >= 3 {
                    child_forb = child_forb.or_bitset(&stats.of[v]);
                    if ctx.orderly_lvl >= 4 && depth + 1 >= 3 {
                        collect_o4_forb_words(ctx, acc, depth + 1, false, &mut child_forb.w);
                    }
                    if ctx.orderly_lvl >= 5 && depth + 1 >= 4 {
                        collect_o5_forb_words(ctx, acc, depth + 1, false, stats, &mut child_forb.w);
                    }
                }
                if rem > 2 {
                    let (ch_cv, ch_deg) = small_stack.copy_to_child(orig_depth, depth + 1);
                    if !newly_cov.is_zero() {
                        dec_cv_for_newly_cov_small::<NW>(ct, &newly_cov, ch_cv);
                    }
                    if ctx.orderly_lvl >= 3 {
                        let new_forb = child_forb.and_not(&cur_forb);
                        if !new_forb.is_zero() {
                            let child_uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, &next_cov);
                            dec_deg_for_new_forb_small::<NW>(ct, &new_forb, &child_uncov, ch_deg);
                        }
                    }
                }
                if !cover_dfs_fast_alg::<NW>(
                    ctx,
                    rem - 1,
                    next_cov,
                    child_forb,
                    acc,
                    depth + 1,
                    small_stack,
                    wgain_scr,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                ) {
                    return false;
                }
                cur_forb.set(v);
                crate::wgain::dec_deg_for_v_small::<NW>(
                    ct,
                    v,
                    &uncov,
                    small_stack.deg_at_mut(orig_depth),
                );
            }
            true
        }
        None => {
            let mut cur_forb = forb;
            for v in 1..=ct.half {
                if cur_forb.test(v) {
                    continue;
                }
                acc[depth] = v as u32;
                if rem > 2 {
                    small_stack.copy_to_child(orig_depth, depth + 1);
                }
                if !cover_dfs_fast_alg::<NW>(
                    ctx,
                    rem - 1,
                    covered,
                    cur_forb,
                    acc,
                    depth + 1,
                    small_stack,
                    wgain_scr,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                ) {
                    return false;
                }
                cur_forb.set(v);
            }
            true
        }
    }
}

/// Level-1 cover search (recursive DFS on a worker thread).
#[allow(clippy::too_many_arguments)]
fn cover_dfs(
    ctx: &ChainContext,
    mut rem: usize,
    mut covered: BitSet,
    mut forb: BitSet,
    acc: &mut [u32; MAX_N],
    mut depth: usize,
    dfs_stack: &mut [DfsNodeState],
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    let orig_depth = depth;
    stats.cover_nodes += 1;
    if (stats.cover_nodes & 0xFFF) == 0 {
        if stop.load(Ordering::Relaxed) {
            return false;
        }
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                stop.store(true, Ordering::Relaxed);
                return false;
            }
        }
    }
    if ctx.orderly && orderly_cut(ctx, acc, depth, false) {
        return true;
    }
    if ctx.orderly_lvl >= 4 && o4_cut(ctx, acc, depth, false) {
        return true;
    }
    if ctx.orderly_lvl >= 5 && o5_cut(ctx, acc, depth, false, stats) {
        return true;
    }
    if ctx.gpu_rem > 0
        && !stats.in_gpu_steal
        && rem >= 2
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
    {
        let (item_rho, item_sigma, item_t1) = if ctx.orderly_lvl >= 3 && depth >= 2 {
            let r = ctx.root_rank[acc[1] as usize];
            if ctx.root_t0 != usize::MAX && (r as usize) < ctx.ct.coverers[ctx.root_t0].len() {
                if ctx.orderly_lvl >= 4 && depth >= 3 && (r as usize) < ctx.tau1_time.len() {
                    let t1_val = ctx.tau1_time[r as usize];
                    let t1_u16 = if t1_val == usize::MAX { 0xFFFF } else { t1_val as u16 };
                    let sig = ctx.rank1[r as usize][acc[2] as usize];
                    (r, sig, t1_u16)
                } else {
                    (r, 0, 0xFFFF)
                }
            } else {
                (0, 0, 0xFFFF)
            }
        } else {
            (0, 0, 0xFFFF)
        };
        stats
            .gpu_queue
            .push(crate::metal_gpu::GpuWorkItem::from_state(
                rem, &covered, &forb, acc, depth,
            ).with_o4(item_rho, item_sigma, item_t1));
        stats.gpu_items += 1;
        if stats.gpu_queue.len() >= 1024 {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier(&mut stats.gpu_queue);
            }
        }
        return true;
    }
    let ct = &ctx.ct;
    if rem == 0 {
        if covered.is_subset_of(&ct.full, ct.nw) && ct.full.is_subset_of(&covered, ct.nw) {
            return check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline);
        }
        return true;
    }
    if rem == 1 {
        return handle_rem1(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
    }

    let mut uncov = ct.full.and_not(&covered, ct.nw);
    #[cfg(debug_assertions)]
    {
        let st = &dfs_stack[orig_depth];
        for v in 1..=ct.half {
            let mut c = 0u32;
            for i in 0..ct.nw {
                c += (ct.masks[v].w[i] & uncov.w[i]).count_ones();
            }
            debug_assert_eq!(st.cv[v] as u32, c, "inc cv mismatch at v={v} depth={orig_depth}");
        }
        for w in 0..ct.nw {
            let mut bits = uncov.w[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let t = (w << 6) + b;
                debug_assert_eq!(
                    st.deg[t] as u32,
                    ct.coverer_bits[t].count_and_not(&forb, ct.cov_nw),
                    "inc deg mismatch at t={t} depth={orig_depth}"
                );
            }
        }
    }

    match unit_propagate(
        ctx,
        &mut rem,
        &mut covered,
        &mut uncov,
        &mut forb,
        acc,
        &mut depth,
        &mut dfs_stack[orig_depth],
        stats,
        stop,
        max_surv,
        deadline,
    ) {
        Ok(_) => {}
        Err(ret) => return ret,
    }
    if rem == 1 {
        return handle_rem1(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
    }

    // Capacity pruning (sound relaxation; never removes a level-1 cover).
    let mut need = 0u32;
    let mut top = [0u32; MAX_N];
    let mut have_cap = false;
    if eval_cap_prune(
        ctx,
        rem,
        &uncov,
        &forb,
        &dfs_stack[orig_depth].cv,
        &mut need,
        &mut top,
        &mut have_cap,
        stats,
    ) {
        return true;
    }

    if ctx.clique_mode > 0 && rem >= 2 {
        let (pruned, fixed_any) = eval_clique_prune(
            ctx,
            rem,
            &uncov,
            &mut forb,
            &mut dfs_stack[orig_depth],
            stats,
        );
        if pruned {
            return true;
        }
        if fixed_any {
            let forced_after = match unit_propagate(
                ctx,
                &mut rem,
                &mut covered,
                &mut uncov,
                &mut forb,
                acc,
                &mut depth,
                &mut dfs_stack[orig_depth],
                stats,
                stop,
                max_surv,
                deadline,
            ) {
                Ok(f) => f,
                Err(ret) => return ret,
            };
            if rem == 1 {
                return handle_rem1(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
            }
            if forced_after > 0
                && eval_cap_prune(
                    ctx,
                    rem,
                    &uncov,
                    &forb,
                    &dfs_stack[orig_depth].cv,
                    &mut need,
                    &mut top,
                    &mut have_cap,
                    stats,
                )
            {
                return true;
            }
        }
    }

    if ctx.hw_mode >= 1
        && have_cap
        && rem >= 2
        && eval_hw_unweighted(
            ctx,
            rem,
            &uncov,
            &forb,
            &dfs_stack[orig_depth].cv,
            need,
            &top,
            stats,
        )
    {
        return true;
    }

    // Task S7: sbdd4-style weighted-gain `(B)/(E)` pruning (env LR_WGAIN=1|2|3).
    // Runs right after fast cap2 and BEFORE the LP block so `(E)` deletions also shrink the LP.
    if ctx.wgain_mode > 0 && rem >= ctx.wgain_min_rem && rem >= 2 {
        let wmode = match ctx.wgain_mode {
            1 => crate::wgain::WGainMode::InvDeg,
            2 => crate::wgain::WGainMode::InvDegSq,
            _ => crate::wgain::WGainMode::IterDual,
        };
        let hw_weighted = ctx.hw_mode >= 2;
        let wst = WGAIN_SCR.with(|cell| {
            let mut scr = cell.borrow_mut();
            let st = &mut dfs_stack[orig_depth];
            crate::wgain::wgain_prune_inc(
                ct,
                &uncov,
                &mut forb,
                rem,
                wmode,
                false,
                hw_weighted,
                &st.cv,
                &mut st.deg,
                &mut scr,
            )
        });
        stats.wgain_dels += wst.deletions as u64;
        if wst.pruned {
            if wst.hw_pruned {
                stats.hw_prunes += 1;
            } else {
                stats.wgain_prunes += 1;
            }
            stats.cap_prunes += 1;
            return true;
        }
        if wst.deletions > 0 {
            let forced_after = match unit_propagate(
                ctx,
                &mut rem,
                &mut covered,
                &mut uncov,
                &mut forb,
                acc,
                &mut depth,
                &mut dfs_stack[orig_depth],
                stats,
                stop,
                max_surv,
                deadline,
            ) {
                Ok(f) => f,
                Err(ret) => return ret,
            };
            if rem == 1 {
                return handle_rem1(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
            }
            if forced_after > 0
                && eval_cap_prune(
                    ctx,
                    rem,
                    &uncov,
                    &forb,
                    &dfs_stack[orig_depth].cv,
                    &mut need,
                    &mut top,
                    &mut have_cap,
                    stats,
                )
            {
                return true;
            }
        }
    }

    // R24 packing-dual LP cut (env LR_LPCUT=min rem, LR_LPCUT_MAX=max rem, LR_LPWARM=1, LR_LPRCF=1).
    // Any dual-feasible y (sum_{t in A_v ∩ U} y_t <= 1 for every allowed v) gives #further speeds >= sum y.
    // LP bound returns a re-verified, rescaled feasible y; prune iff sum y > rem. LP-RCF forbids allowed v
    // when sum y + (1 - y(A_v ∩ U)) > rem.
    let lpmin = ctx.lpcut;
    let lpmax = ctx.lpcut_max;
    let mut has_lp_y = false;
    let mut has_lp_loads = false;
    let mut lp_bound_val = 0.0f64;
    let want_lp_vectors = ctx.branch_mode == 1 || ctx.branch_mode == 3;
    if lpmin > 0 && rem >= lpmin && rem >= 2 && rem <= lpmax {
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
        let mut lp_fixed_any = false;
        if nu > 0 && ctx.lpactive {
            stats.lp_calls += 1;
            let lprcf = ctx.lprcf;
            let (pruned, bd, fix_vec, warms, iters, dt_solve) = LP_ACTIVE.with(|cell| {
                let mut ab = cell.borrow_mut();
                let t0 = Instant::now();
                let use_warm = orig_depth >= 1 && rem + 1 <= lpmax && ab.valid[orig_depth - 1];
                let r = if use_warm {
                    let parent_rows = std::mem::take(&mut ab.rows[orig_depth - 1]);
                    let res = crate::lp_active::solve_active(
                        ct,
                        &uncov,
                        &forb,
                        rem,
                        Some(&parent_rows),
                        true,
                        lprcf,
                        3000,
                        &mut ab.scratch,
                    );
                    ab.rows[orig_depth - 1] = parent_rows;
                    res
                } else {
                    crate::lp_active::solve_active(
                        ct,
                        &uncov,
                        &forb,
                        rem,
                        None,
                        true,
                        lprcf,
                        3000,
                        &mut ab.scratch,
                    )
                };
                let dt = t0.elapsed().as_nanos() as u64;
                if r.pruned {
                    ab.valid[depth] = false;
                    return (true, r.bound, Vec::new(), u64::from(use_warm), r.iters as u64, dt);
                }
                ab.rows[depth] = r.active_rows;
                ab.valid[depth] = r.bound.is_finite();
                let need_cg_vec =
                    ctx.lpcuts >= 2 || (ctx.lpcuts == 1 && (rem as f64 - r.bound) <= 0.50);
                if want_lp_vectors || need_cg_vec {
                    if stats.tmp_y.len() < ct.half {
                        stats.tmp_y.resize(ct.half, 0.0);
                    }
                    stats.tmp_y[..ct.half].copy_from_slice(&ab.scratch.y_time[..ct.half]);
                    if stats.tmp_loads.len() <= ct.half {
                        stats.tmp_loads.resize(ct.half + 1, 0.0);
                    }
                    stats.tmp_loads[..=ct.half].copy_from_slice(&ab.scratch.last_loads()[..=ct.half]);
                }
                (false, r.bound, r.rcf_fix, u64::from(use_warm), r.iters as u64, dt)
            });
            stats.lp_warms += warms;
            stats.lp_iters += iters;
            stats.lp_solve_ns += dt_solve;
            if pruned {
                stats.lp_prunes += 1;
                stats.cap_prunes += 1;
                return true;
            }
            let fix_len = fix_vec.len();
            if fix_len > 0 {
                let deg = &mut dfs_stack[orig_depth].deg;
                for v in fix_vec {
                    if !forb.test(v) {
                        forb.set(v);
                        dec_deg_for_one_v(ct, v, &uncov, deg);
                        lp_fixed_any = true;
                    }
                }
            }
            stats.lp_fixed += fix_len as u64;
            lp_bound_val = bd;
            has_lp_y = true;
            has_lp_loads = true;
        } else if nu == 0 && ctx.lpactive {
            LP_ACTIVE.with(|cell| cell.borrow_mut().valid[depth] = false);
        } else if nu > 0 && ctx.lpwarm {
            stats.lp_calls += 1;
            let lprcf = ctx.lprcf;
            let need_y_snap = want_lp_vectors || ctx.lpcuts > 0;
            let (pruned, bd, fix, warms, iters, dt_setup, dt_solve, dt_rcf) = LPW.with(|cell| {
                let mut bb = cell.borrow_mut();
                let LpwBufs { stack, y, d, rk, yt } = &mut *bb;
                let t0 = Instant::now();
                let use_warm = orig_depth >= 1 && rem + 1 <= lpmax && stack[orig_depth - 1].valid;
                let (lo, hi) = stack.split_at_mut(depth);
                let st = &mut hi[0];
                let mut warm_hit = 0u64;
                if use_warm {
                    crate::lpw::derive(st, &lo[orig_depth - 1], &|t| uncov.test(t), &|v| !forb.test(v));
                    warm_hit = 1;
                } else {
                    let mut classes: Vec<(u32, u16)> = (1..=ct.half)
                        .filter(|&v| !forb.test(v))
                        .map(|v| {
                            let cnt: u32 = (0..ct.nw)
                                .map(|w| (ct.masks[v].w[w] & uncov.w[w]).count_ones())
                                .sum();
                            (cnt, v as u16)
                        })
                        .filter(|x| x.0 > 0)
                        .collect();
                    classes.sort_by(|a, b| b.0.cmp(&a.0));
                    let mut times: Vec<(u32, u16)> = (0..ct.half)
                        .filter(|&t| uncov.test(t))
                        .map(|t| {
                            let cnt = classes.iter().filter(|c| ct.masks[c.1 as usize].test(t)).count() as u32;
                            (cnt, t as u16)
                        })
                        .collect();
                    times.sort();
                    let classes: Vec<u16> = classes.into_iter().map(|x| x.1).collect();
                    let times: Vec<u16> = times.into_iter().map(|x| x.1).collect();
                    crate::lpw::cold(st, &times, &classes, &|v, t| ct.masks[v].test(t));
                }
                let t1 = Instant::now();
                let live = |t: usize| uncov.test(t);
                let allowed = |v: usize| !forb.test(v);
                let mut verify = |times: &[u16], yy: &[f64]| -> f64 {
                    let mut sum = 0f64;
                    for (j, &t) in times.iter().enumerate() {
                        yt[t as usize] = yy[j];
                        sum += yy[j];
                    }
                    let mut mx = 0f64;
                    for v in 1..=ct.half {
                        if forb.test(v) {
                            continue;
                        }
                        let mut l = 0f64;
                        for w in 0..ct.nw {
                            let mut bits = ct.masks[v].w[w] & uncov.w[w];
                            while bits != 0 {
                                let b = bits.trailing_zeros() as usize;
                                bits &= bits - 1;
                                l += yt[(w << 6) + b];
                            }
                        }
                        if l > mx {
                            mx = l;
                        }
                    }
                    for &t in times.iter() {
                        yt[t as usize] = 0.0;
                    }
                    if mx <= 0.0 {
                        0.0
                    } else {
                        sum / mx * (1.0 - 1e-12)
                    }
                };
                let r = crate::lpw::solve(st, &live, &allowed, rem as f64, 3000, &mut verify, y, d, rk);
                let t2 = Instant::now();
                if r.pruned {
                    st.valid = false;
                    return (
                        true,
                        r.bound,
                        Vec::new(),
                        warm_hit,
                        r.iters as u64,
                        t1.duration_since(t0).as_nanos() as u64,
                        t2.duration_since(t1).as_nanos() as u64,
                        0u64,
                    );
                }
                let mut fix = Vec::new();
                let mut out_bd = r.bound;
                if (lprcf || need_y_snap) && st.valid && y.len() == st.times.len() {
                    let mut sum = 0f64;
                    for (j, &t) in st.times.iter().enumerate() {
                        if uncov.test(t as usize) {
                            yt[t as usize] = y[j];
                            sum += y[j];
                        }
                    }
                    let mut loads: Vec<(usize, f64)> = Vec::new();
                    let mut mx = 0f64;
                    for v in 1..=ct.half {
                        if forb.test(v) {
                            continue;
                        }
                        let mut l = 0f64;
                        let mut any = false;
                        for w in 0..ct.nw {
                            let mut bits = ct.masks[v].w[w] & uncov.w[w];
                            while bits != 0 {
                                any = true;
                                let b = bits.trailing_zeros() as usize;
                                bits &= bits - 1;
                                l += yt[(w << 6) + b];
                            }
                        }
                        if any {
                            loads.push((v, l));
                            if l > mx {
                                mx = l;
                            }
                        }
                    }
                    if mx > 0.0 {
                        let sc = (1.0 - 1e-12) / mx;
                        let bound = sum * sc;
                        out_bd = out_bd.max(bound);
                        if need_y_snap {
                            if stats.tmp_y.len() < ct.half {
                                stats.tmp_y.resize(ct.half, 0.0);
                            }
                            for t in 0..ct.half {
                                stats.tmp_y[t] = yt[t] * sc;
                            }
                            if stats.tmp_loads.len() <= ct.half {
                                stats.tmp_loads.resize(ct.half + 1, 0.0);
                            }
                            stats.tmp_loads[..=ct.half].fill(0.0);
                            for &(v, l) in &loads {
                                stats.tmp_loads[v] = l * sc;
                            }
                            has_lp_y = true;
                            has_lp_loads = true;
                        }
                        if lprcf {
                            for (v, l) in loads {
                                if bound + (1.0 - l * sc) > rem as f64 + 1e-7 {
                                    fix.push(v);
                                }
                            }
                        }
                    }
                    for &t in st.times.iter() {
                        yt[t as usize] = 0.0;
                    }
                }
                let t3 = Instant::now();
                (
                    false,
                    out_bd,
                    fix,
                    warm_hit,
                    r.iters as u64,
                    t1.duration_since(t0).as_nanos() as u64,
                    t2.duration_since(t1).as_nanos() as u64,
                    t3.duration_since(t2).as_nanos() as u64,
                )
            });
            stats.lp_warms += warms;
            stats.lp_iters += iters;
            stats.lp_setup_ns += dt_setup;
            stats.lp_solve_ns += dt_solve;
            stats.lp_rcf_ns += dt_rcf;
            if pruned {
                stats.lp_prunes += 1;
                stats.cap_prunes += 1;
                return true;
            }
            let fix_len = fix.len();
            if fix_len > 0 {
                let deg = &mut dfs_stack[orig_depth].deg;
                for v in fix {
                    if !forb.test(v) {
                        forb.set(v);
                        dec_deg_for_one_v(ct, v, &uncov, deg);
                        lp_fixed_any = true;
                    }
                }
            }
            stats.lp_fixed += fix_len as u64;
            lp_bound_val = bd;
        } else if nu == 0 && ctx.lpwarm {
            LPW.with(|cell| cell.borrow_mut().stack[depth].valid = false);
        } else if nu > 0 {
            let t0 = Instant::now();
            let nwu = (nu + 63) / 64;
            let mut cols: Vec<Vec<u64>> = Vec::with_capacity(ct.half);
            let mut vids: Vec<usize> = Vec::with_capacity(ct.half);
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
            let t1 = Instant::now();
            stats.lp_calls += 1;
            let lprcf = ctx.lprcf;
            let need_y_snap = want_lp_vectors || ctx.lpcuts > 0;
            let (pruned, bd, fix, iters, dt_solve, dt_rcf) = LP_SCR.with(|cell| {
                let mut sc = cell.borrow_mut();
                let r = crate::lp::lp_bound(&cols, nu, rem as f64, true, 3000, &mut sc);
                let t2 = Instant::now();
                if r.pruned {
                    return (
                        true,
                        r.bound,
                        Vec::new(),
                        r.iters as u64,
                        t2.duration_since(t1).as_nanos() as u64,
                        0u64,
                    );
                }
                let mut out_bd = r.bound;
                let mut fix = Vec::new();
                if (lprcf || need_y_snap) && sc.y.len() == nu {
                    let sumy: f64 = sc.y.iter().sum();
                    out_bd = out_bd.max(sumy);
                    if need_y_snap {
                        if stats.tmp_y.len() < ct.half {
                            stats.tmp_y.resize(ct.half, 0.0);
                        }
                        stats.tmp_y[..ct.half].fill(0.0);
                        for w in 0..ct.nw {
                            let mut bits = uncov.w[w];
                            while bits != 0 {
                                let b = bits.trailing_zeros() as usize;
                                bits &= bits - 1;
                                let t = (w << 6) + b;
                                let ti = pos[t] as usize;
                                stats.tmp_y[t] = sc.y[ti];
                            }
                        }
                        if stats.tmp_loads.len() <= ct.half {
                            stats.tmp_loads.resize(ct.half + 1, 0.0);
                        }
                        stats.tmp_loads[..=ct.half].fill(0.0);
                        has_lp_y = true;
                        has_lp_loads = true;
                    }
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
                        if need_y_snap {
                            stats.tmp_loads[vids[ci]] = load;
                        }
                        if lprcf && sumy + (1.0 - load) > rem as f64 + 1e-7 {
                            fix.push(vids[ci]);
                        }
                    }
                }
                let t3 = Instant::now();
                (
                    false,
                    out_bd,
                    fix,
                    r.iters as u64,
                    t2.duration_since(t1).as_nanos() as u64,
                    t3.duration_since(t2).as_nanos() as u64,
                )
            });
            stats.lp_setup_ns += t1.duration_since(t0).as_nanos() as u64;
            stats.lp_solve_ns += dt_solve;
            stats.lp_rcf_ns += dt_rcf;
            stats.lp_iters += iters;
            if pruned {
                stats.lp_prunes += 1;
                stats.cap_prunes += 1;
                return true;
            }
            let fix_len = fix.len();
            if fix_len > 0 {
                let deg = &mut dfs_stack[orig_depth].deg;
                for v in fix {
                    if !forb.test(v) {
                        forb.set(v);
                        dec_deg_for_one_v(ct, v, &uncov, deg);
                        lp_fixed_any = true;
                    }
                }
            }
            stats.lp_fixed += fix_len as u64;
            lp_bound_val = bd;
        }

        // Track #3A: optional 0-1/2 CG odd-set cut strengthening on unpruned LP nodes.
        let run_cg = nu > 0
            && has_lp_y
            && (ctx.lpcuts >= 2 || (ctx.lpcuts == 1 && (rem as f64 - lp_bound_val) <= 0.50));
        if run_cg {
            let t0 = Instant::now();
            let nwu = (nu + 63) / 64;
            stats.cg_cols.clear();
            stats.cg_vids.clear();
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
                    stats.cg_cols.push(c);
                    stats.cg_vids.push(v);
                }
            }
            stats.cg_y0.resize(nu, 0.0);
            stats.cg_y0[..nu].fill(0.0);
            for w in 0..ct.nw {
                let mut bits = uncov.w[w];
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let t = (w << 6) + b;
                    stats.cg_y0[pos[t] as usize] = stats.tmp_y[t];
                }
            }
            let cg_res = LP_CG.with(|cell| {
                let mut cg_scr = cell.borrow_mut();
                crate::lp_cuts::cg_strengthen(
                    &stats.cg_cols,
                    nu,
                    &stats.cg_y0,
                    rem as f64,
                    &mut cg_scr,
                )
            });
            stats.lp_cg_calls += 1;
            stats.lp_cg_ns += t0.elapsed().as_nanos() as u64;
            stats.lp_iters += cg_res.iters as u64;
            if cg_res.pruned {
                stats.lp_cg_prunes += 1;
                stats.lp_prunes += 1;
                stats.cap_prunes += 1;
                return true;
            }
            if cg_res.bound > lp_bound_val {
                lp_bound_val = cg_res.bound;
                if ctx.lprcf {
                    let mut fixed_now = 0u64;
                    let deg = &mut dfs_stack[orig_depth].deg;
                    for (ci, &v) in stats.cg_vids.iter().enumerate() {
                        if cg_res.bound + (1.0 - cg_res.loads[ci]) > rem as f64 + 1e-7 && !forb.test(v) {
                            forb.set(v);
                            dec_deg_for_one_v(ct, v, &uncov, deg);
                            fixed_now += 1;
                            lp_fixed_any = true;
                        }
                    }
                    stats.lp_fixed += fixed_now;
                }
                if want_lp_vectors && cg_res.y.len() == nu {
                    stats.tmp_y[..ct.half].fill(0.0);
                    for w in 0..ct.nw {
                        let mut bits = uncov.w[w];
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let t = (w << 6) + b;
                            stats.tmp_y[t] = cg_res.y[pos[t] as usize];
                        }
                    }
                    stats.tmp_loads[..=ct.half].fill(0.0);
                    for (ci, &v) in stats.cg_vids.iter().enumerate() {
                        stats.tmp_loads[v] = cg_res.loads[ci];
                    }
                    has_lp_loads = true;
                }
            }
        }
        if lp_fixed_any {
            let forced_after = match unit_propagate(
                ctx,
                &mut rem,
                &mut covered,
                &mut uncov,
                &mut forb,
                acc,
                &mut depth,
                &mut dfs_stack[orig_depth],
                stats,
                stop,
                max_surv,
                deadline,
            ) {
                Ok(f) => f,
                Err(ret) => return ret,
            };
            if rem == 1 {
                return handle_rem1(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
            }
            if forced_after > 0
                && eval_cap_prune(
                    ctx,
                    rem,
                    &uncov,
                    &forb,
                    &dfs_stack[orig_depth].cv,
                    &mut need,
                    &mut top,
                    &mut have_cap,
                    stats,
                )
            {
                return true;
            }
        }
    } else if ctx.lpactive {
        LP_ACTIVE.with(|cell| cell.borrow_mut().valid[depth] = false);
    }

    // Fast 2-step A A^T correlation MRV branching (LR_BRANCH=4: strict min_deg, 5: min_deg + 1).
    if (ctx.branch_mode == 4 || ctx.branch_mode == 5) && (!ctx.orderly || depth >= ctx.min_prop_depth()) {
        let mut min_deg = u16::MAX;
        for w in 0..ct.nw {
            let mut u = uncov.w[w];
            while u != 0 {
                let bit = u.trailing_zeros() as usize;
                u &= u - 1;
                let t = (w << 6) + bit;
                let d = dfs_stack[orig_depth].deg[t];
                if d == 0 {
                    return true;
                }
                if d < min_deg {
                    min_deg = d;
                }
            }
        }
        if min_deg != u16::MAX {
            let deg_cap = if ctx.branch_mode == 4 { min_deg } else { min_deg + 1 };
            let mut best_t = usize::MAX;
            let mut best_score = u32::MAX;
            let mut best_d = u16::MAX;
            {
                let st = &dfs_stack[orig_depth];
                for w in 0..ct.nw {
                    let mut u = uncov.w[w];
                    while u != 0 {
                        let bit = u.trailing_zeros() as usize;
                        u &= u - 1;
                        let t = (w << 6) + bit;
                        let d = st.deg[t];
                        if d <= deg_cap {
                            let mut score = 0u32;
                            for &v16 in &ct.coverers[t] {
                                let v = v16 as usize;
                                if !forb.test(v) {
                                    score += st.cv[v] as u32;
                                }
                            }
                            if (score, d, t) < (best_score, best_d, best_t) {
                                best_score = score;
                                best_d = d;
                                best_t = t;
                            }
                        }
                    }
                }
            }
            if best_t != usize::MAX {
                let mut cand = [0u32; 640];
                let mut m = 0usize;
                for &v16 in &ct.coverers[best_t] {
                    let v = v16 as usize;
                    if !forb.test(v) {
                        cand[m] = ((dfs_stack[orig_depth].cv[v] as u32) << 16) | (v as u32);
                        m += 1;
                    }
                }
                cand[..m].sort_unstable_by(|a, b| b.cmp(a));
                let mut cur_forb = forb;
                for &packed in &cand[..m] {
                    let v = (packed & 0xFFFF) as usize;
                    if cur_forb.test(v) {
                        continue;
                    }
                    if have_cap {
                        let need2 = need.saturating_sub(dfs_stack[orig_depth].cv[v] as u32);
                        let ub: u32 = top[..rem - 1].iter().sum();
                        if need2 > ub {
                            stats.cap_prunes += 1;
                            cur_forb.set(v);
                            dec_deg_for_one_v(ct, v, &uncov, &mut dfs_stack[orig_depth].deg);
                            continue;
                        }
                    }
                    let newly_cov = ct.masks[v].and_not(&covered, ct.nw);
                    let next_cov = covered.or(&ct.masks[v], ct.nw);
                    acc[depth] = v as u32;
                    let mut child_forb = cur_forb;
                    if ctx.orderly_lvl >= 3 {
                        child_forb = child_forb.or(&stats.of[v], ct.cov_nw);
                        if ctx.orderly_lvl >= 4 && depth + 1 >= 3 {
                            collect_o4_forb(ctx, acc, depth + 1, false, &mut child_forb);
                        }
                        if ctx.orderly_lvl >= 5 && depth + 1 >= 4 {
                            collect_o5_forb(ctx, acc, depth + 1, false, stats, &mut child_forb);
                        }
                    }
                    if rem > 2 {
                        let (lo_st, hi_st) = dfs_stack.split_at_mut(depth + 1);
                        let par = &lo_st[orig_depth];
                        let ch = &mut hi_st[0];
                        ch.cv[1..=ct.half].copy_from_slice(&par.cv[1..=ct.half]);
                        ch.deg[..ct.half].copy_from_slice(&par.deg[..ct.half]);
                        if !newly_cov.is_zero(ct.nw) {
                            dec_cv_for_newly_cov(ct, &newly_cov, &mut ch.cv);
                        }
                        if ctx.orderly_lvl >= 3 {
                            let new_forb = child_forb.and_not(&cur_forb, ct.cov_nw);
                            if !new_forb.is_zero(ct.cov_nw) {
                                let child_uncov = ct.full.and_not(&next_cov, ct.nw);
                                dec_deg_for_new_forb(ct, &new_forb, &child_uncov, &mut ch.deg);
                            }
                        }
                    }
                    if !cover_dfs(
                        ctx,
                        rem - 1,
                        next_cov,
                        child_forb,
                        acc,
                        depth + 1,
                        dfs_stack,
                        stats,
                        stop,
                        max_surv,
                        deadline,
                    ) {
                        return false;
                    }
                    cur_forb.set(v);
                    dec_deg_for_one_v(ct, v, &uncov, &mut dfs_stack[orig_depth].deg);
                }
                return true;
            }
        }
    }

    // Track #3B: optional branching & sibling ordering (never alters orderly canonical keys).
    if ctx.branch_mode > 0 && (!ctx.orderly || depth >= ctx.min_prop_depth()) {
        let bmode = match ctx.branch_mode {
            1 => crate::lp_cuts::BranchMode::DualMrv,
            2 => crate::lp_cuts::BranchMode::Cap2Strong,
            _ => crate::lp_cuts::BranchMode::LpDualStrong,
        };
        let y_opt = if has_lp_y {
            Some(&stats.tmp_y[..ct.half])
        } else {
            None
        };
        let loads_opt = if has_lp_loads {
            Some(&stats.tmp_loads[..=ct.half])
        } else {
            None
        };
        return match crate::lp_cuts::pick_branch_time_and_order(
            ct,
            &covered,
            &forb,
            rem,
            bmode,
            y_opt,
            loads_opt,
            lp_bound_val,
        ) {
            Some(dec) => {
                if dec.deg == 0 {
                    return true;
                }
                let mut cur_forb = forb;
                for &v16 in &dec.coverers {
                    let v = v16 as usize;
                    if cur_forb.test(v) {
                        continue;
                    }
                    if have_cap {
                        let need2 = need.saturating_sub(dfs_stack[orig_depth].cv[v] as u32);
                        let ub: u32 = top[..rem - 1].iter().sum();
                        if need2 > ub {
                            stats.cap_prunes += 1;
                            cur_forb.set(v);
                            dec_deg_for_one_v(ct, v, &uncov, &mut dfs_stack[orig_depth].deg);
                            continue;
                        }
                    }
                    let newly_cov = ct.masks[v].and_not(&covered, ct.nw);
                    let next_cov = covered.or(&ct.masks[v], ct.nw);
                    acc[depth] = v as u32;
                    let mut child_forb = cur_forb;
                    if ctx.orderly_lvl >= 3 {
                        child_forb = child_forb.or(&stats.of[v], ct.cov_nw);
                        if ctx.orderly_lvl >= 4 && depth + 1 >= 3 {
                            collect_o4_forb(ctx, acc, depth + 1, false, &mut child_forb);
                        }
                        if ctx.orderly_lvl >= 5 && depth + 1 >= 4 {
                            collect_o5_forb(ctx, acc, depth + 1, false, stats, &mut child_forb);
                        }
                    }
                    {
                        let (lo_st, hi_st) = dfs_stack.split_at_mut(depth + 1);
                        let par = &lo_st[orig_depth];
                        let ch = &mut hi_st[0];
                        ch.cv[1..=ct.half].copy_from_slice(&par.cv[1..=ct.half]);
                        ch.deg[..ct.half].copy_from_slice(&par.deg[..ct.half]);
                        if !newly_cov.is_zero(ct.nw) {
                            dec_cv_for_newly_cov(ct, &newly_cov, &mut ch.cv);
                        }
                        if ctx.orderly_lvl >= 3 {
                            let new_forb = child_forb.and_not(&cur_forb, ct.cov_nw);
                            if !new_forb.is_zero(ct.cov_nw) {
                                let child_uncov = ct.full.and_not(&next_cov, ct.nw);
                                dec_deg_for_new_forb(ct, &new_forb, &child_uncov, &mut ch.deg);
                            }
                        }
                    }
                    if !cover_dfs(
                        ctx,
                        rem - 1,
                        next_cov,
                        child_forb,
                        acc,
                        depth + 1,
                        dfs_stack,
                        stats,
                        stop,
                        max_surv,
                        deadline,
                    ) {
                        return false;
                    }
                    cur_forb.set(v);
                    dec_deg_for_one_v(ct, v, &uncov, &mut dfs_stack[orig_depth].deg);
                }
                true
            }
            None => {
                let mut cur_forb = forb;
                for v in 1..=ct.half {
                    if cur_forb.test(v) {
                        continue;
                    }
                    acc[depth] = v as u32;
                    {
                        let (lo_st, hi_st) = dfs_stack.split_at_mut(depth + 1);
                        let par = &lo_st[orig_depth];
                        let ch = &mut hi_st[0];
                        ch.cv[1..=ct.half].copy_from_slice(&par.cv[1..=ct.half]);
                        ch.deg[..ct.half].copy_from_slice(&par.deg[..ct.half]);
                    }
                    if !cover_dfs(
                        ctx,
                        rem - 1,
                        covered,
                        cur_forb,
                        acc,
                        depth + 1,
                        dfs_stack,
                        stats,
                        stop,
                        max_surv,
                        deadline,
                    ) {
                        return false;
                    }
                    cur_forb.set(v);
                }
                true
            }
        };
    }

    match pick_mrv_time_from_deg(ct, &uncov, &dfs_stack[orig_depth].deg) {
        Some((t, deg)) => {
            if deg == 0 {
                return true;
            }
            let mut cur_forb = forb;
            for &v16 in &ct.coverers[t] {
                let v = v16 as usize;
                if cur_forb.test(v) {
                    continue;
                }
                if have_cap {
                    // Look-ahead (cut 1 for the child, from the parent's counts): the child's
                    // uncovered set is U \ mask_v, its allowed set is a subset of ours and its
                    // counts are ≤ ours, so it needs (rem-1) speeds covering need - c_v times
                    // with at most top[0..rem-1].
                    let need2 = need.saturating_sub(dfs_stack[orig_depth].cv[v] as u32);
                    let ub: u32 = top[..rem - 1].iter().sum();
                    if need2 > ub {
                        stats.cap_prunes += 1;
                        cur_forb.set(v);
                        dec_deg_for_one_v(ct, v, &uncov, &mut dfs_stack[orig_depth].deg);
                        continue;
                    }
                }
                let newly_cov = ct.masks[v].and_not(&covered, ct.nw);
                let next_cov = covered.or(&ct.masks[v], ct.nw);
                acc[depth] = v as u32;
                let mut child_forb = cur_forb;
                if ctx.orderly_lvl >= 3 {
                    child_forb = child_forb.or(&stats.of[v], ct.cov_nw);
                    if ctx.orderly_lvl >= 4 && depth + 1 >= 3 {
                        collect_o4_forb(ctx, acc, depth + 1, false, &mut child_forb);
                    }
                    if ctx.orderly_lvl >= 5 && depth + 1 >= 4 {
                        collect_o5_forb(ctx, acc, depth + 1, false, stats, &mut child_forb);
                    }
                }
                if rem > 2 {
                    let (lo_st, hi_st) = dfs_stack.split_at_mut(depth + 1);
                    let par = &lo_st[orig_depth];
                    let ch = &mut hi_st[0];
                    ch.cv[1..=ct.half].copy_from_slice(&par.cv[1..=ct.half]);
                    ch.deg[..ct.half].copy_from_slice(&par.deg[..ct.half]);
                    if !newly_cov.is_zero(ct.nw) {
                        dec_cv_for_newly_cov(ct, &newly_cov, &mut ch.cv);
                    }
                    if ctx.orderly_lvl >= 3 {
                        let new_forb = child_forb.and_not(&cur_forb, ct.cov_nw);
                        if !new_forb.is_zero(ct.cov_nw) {
                            let child_uncov = ct.full.and_not(&next_cov, ct.nw);
                            dec_deg_for_new_forb(ct, &new_forb, &child_uncov, &mut ch.deg);
                        }
                    }
                }
                if !cover_dfs(
                    ctx,
                    rem - 1,
                    next_cov,
                    child_forb,
                    acc,
                    depth + 1,
                    dfs_stack,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                ) {
                    return false;
                }
                cur_forb.set(v);
                dec_deg_for_one_v(ct, v, &uncov, &mut dfs_stack[orig_depth].deg);
            }
            true
        }
        None => {
            // All times already covered with `rem >= 2`: non-strict extension
            let mut cur_forb = forb;
            for v in 1..=ct.half {
                if cur_forb.test(v) {
                    continue;
                }
                acc[depth] = v as u32;
                if rem > 2 {
                    let (lo_st, hi_st) = dfs_stack.split_at_mut(depth + 1);
                    let par = &lo_st[orig_depth];
                    let ch = &mut hi_st[0];
                    ch.cv[1..=ct.half].copy_from_slice(&par.cv[1..=ct.half]);
                    ch.deg[..ct.half].copy_from_slice(&par.deg[..ct.half]);
                }
                if !cover_dfs(
                    ctx,
                    rem - 1,
                    covered,
                    cur_forb,
                    acc,
                    depth + 1,
                    dfs_stack,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                ) {
                    return false;
                }
                cur_forb.set(v);
            }
            true
        }
    }
}

#[derive(Clone)]
struct WorkItem {
    rem: usize,
    covered: BitSet,
    forb: BitSet,
    acc: [u32; MAX_N],
    depth: usize,
}

fn check_gpu_leaves_slice(
    ctx: &ChainContext,
    leaves: &[crate::metal_gpu::GpuLeaf],
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    let n = ctx.ct.n;
    for lf in leaves {
        if stop.load(Ordering::Relaxed) {
            return false;
        }
        let mut acc = [0u32; MAX_N];
        for i in 0..n {
            acc[i] = lf.acc[i] as u32;
        }
        if !check_level1_tuple(ctx, &acc, stats, stop, max_surv, deadline) {
            return false;
        }
    }
    true
}

#[allow(dead_code)]
fn dispatch_gpu_items_list(
    ctx: &ChainContext,
    mut pending: Vec<crate::metal_gpu::GpuWorkItem>,
    threads: usize,
    stats_out: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    let Some(gctx) = ctx.gpu_ctx.as_ref() else {
        return true;
    };
    let use_wgain = ctx.wgain_mode > 0;
    let use_branch4 = ctx.branch_mode == 4;
    while !pending.is_empty() && !stop.load(Ordering::Relaxed) {
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                stop.store(true, Ordering::Relaxed);
                return false;
            }
        }
        let mut next_overflow = Vec::new();
        for chunk in pending.chunks(ctx.gpu_batch) {
            if stop.load(Ordering::Relaxed) {
                break;
            }
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    stop.store(true, Ordering::Relaxed);
                    break;
                }
            }
            let out = gctx
                .run_batch(
                    chunk,
                    ctx.unit_prop,
                    use_wgain,
                    use_branch4,
                    ctx.hw_mode.min(2) as u32,
                    ctx.gpu_steps,
                )
                .expect("Metal GPU run_batch failed");
            stats_out.gpu_batches += 1;
            stats_out.gpu_nodes += out.nodes;
            stats_out.gpu_prunes += out.prunes;
            next_overflow.extend(out.overflow);
            if !out.leaves.is_empty() && !stop.load(Ordering::Relaxed) {
                let batch_leaves = out.leaves;
                if threads > 1 && batch_leaves.len() >= 128 && max_surv > 1 {
                    let leaf_ref = &batch_leaves;
                    let idx = AtomicUsize::new(0);
                    let per_t: Vec<LocalStats> = std::thread::scope(|s| {
                        let mut hs = Vec::with_capacity(threads);
                        for _ in 0..threads {
                            let ir = &idx;
                            hs.push(s.spawn(move || {
                                let mut ls = LocalStats::default();
                                while !stop.load(Ordering::Relaxed) {
                                    let p0 = ir.fetch_add(64, Ordering::Relaxed);
                                    if p0 >= leaf_ref.len() {
                                        break;
                                    }
                                    let p1 = (p0 + 64).min(leaf_ref.len());
                                    if !check_gpu_leaves_slice(ctx, &leaf_ref[p0..p1], &mut ls, stop, max_surv, deadline) {
                                        break;
                                    }
                                }
                                ls
                            }));
                        }
                        hs.into_iter().map(|h| h.join().unwrap()).collect()
                    });
                    for ls in per_t {
                        stats_out.level1_covers += ls.level1_covers;
                        stats_out.lift_checks += ls.lift_checks;
                        stats_out.fast_witness_hits += ls.fast_witness_hits;
                        stats_out.full_witness_hits += ls.full_witness_hits;
                        stats_out.gcd_hits += ls.gcd_hits;
                        stats_out.few_except_hits += ls.few_except_hits;
                        stats_out.lift_prunes += ls.lift_prunes;
                        stats_out.leaf_dups += ls.leaf_dups;
                        stats_out.survivors.extend(ls.survivors);
                    }
                } else if !check_gpu_leaves_slice(ctx, &batch_leaves, stats_out, stop, max_surv, deadline) {
                    return false;
                }
            }
        }
        pending = next_overflow;
    }
    !stop.load(Ordering::Relaxed)
}

#[allow(dead_code)]
fn flush_gpu_queue(
    ctx: &ChainContext,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
    threads: usize,
) -> bool {
    if stats.gpu_queue.is_empty() {
        return true;
    }
    let items = std::mem::take(&mut stats.gpu_queue);
    dispatch_gpu_items_list(ctx, items, threads, stats, stop, max_surv, deadline)
}

fn collect_work_items(
    ct: &CoverTables,
    rem: usize,
    covered: BitSet,
    forb: BitSet,
    acc: &mut [u32; MAX_N],
    depth: usize,
    target_depth: usize,
    out: &mut Vec<WorkItem>,
) {
    if depth >= target_depth || rem <= 1 {
        out.push(WorkItem {
            rem,
            covered,
            forb,
            acc: *acc,
            depth,
        });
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
                acc[depth] = v as u32;
                collect_work_items(
                    ct,
                    rem - 1,
                    next_cov,
                    cur_forb,
                    acc,
                    depth + 1,
                    target_depth,
                    out,
                );
                cur_forb.set(v);
            }
        }
        None => {
            let mut cur_forb = forb;
            for v in 1..=ct.half {
                if cur_forb.test(v) {
                    continue;
                }
                acc[depth] = v as u32;
                collect_work_items(
                    ct,
                    rem - 1,
                    covered,
                    cur_forb,
                    acc,
                    depth + 1,
                    target_depth,
                    out,
                );
                cur_forb.set(v);
            }
        }
    }
}

/// Multithreaded search for `I_ext(n, ell, p)` (or `I(n, ell, p)` when `use_ext == false`).
pub fn solve_prime(cfg: &SolveConfig) -> SolveStats {
    solve_prime_with_opts(cfg, None, None, None)
}

/// Multithreaded search with explicit orderly / shard overrides (when `None`, falls back to env vars).
pub fn solve_prime_with_opts(
    cfg: &SolveConfig,
    orderly_lvl_opt: Option<u32>,
    orderly_leaf_opt: Option<bool>,
    shard_opt: Option<(usize, usize)>,
) -> SolveStats {
    solve_prime_with_full_opts(
        cfg,
        SolverOpts {
            orderly_lvl: orderly_lvl_opt,
            orderly_leaf: orderly_leaf_opt,
            shard: shard_opt,
            ..SolverOpts::default()
        },
    )
}

/// Multithreaded search with explicit overrides for orderly, sharding, weighted shift, and LP cut.
pub fn solve_prime_with_full_opts(cfg: &SolveConfig, mut opts: SolverOpts) -> SolveStats {
    let start = Instant::now();
    let deadline = cfg.timeout.map(|d| start + d);

    // Cluster sharding (env LR_SPLIT_DEPTH=d, LR_SHARD=i/N): the work-item list is deterministic,
    // so shard i keeps items with index % N == i. The union of all N shards is exactly the unsharded search.
    let split_env: Option<usize> = std::env::var("LR_SPLIT_DEPTH").ok().and_then(|x| x.parse().ok());
    let mut split_depth = split_env.unwrap_or(cfg.split_depth).min(cfg.n.saturating_sub(1)).max(1);

    let (mut orderly_lvl, mut orderly_leaf) = resolve_orderly_env(cfg.n, cfg.p, &cfg.steps, &opts);
    // O5 requires split_depth >= 3 so acc[3] is fixed in the work item; O4 requires split_depth >= 2.
    if orderly_lvl >= 5 && split_depth < 3 {
        if split_env.is_none() && cfg.n >= 4 {
            split_depth = 3usize.min(cfg.n.saturating_sub(1)).max(1);
        }
        if split_depth < 3 {
            orderly_lvl = if split_depth >= 2 { 4 } else { 3 };
        }
    }
    if orderly_lvl >= 4 && split_depth < 2 {
        orderly_lvl = 3;
    }
    if orderly_lvl == 0 {
        orderly_leaf = false;
    }
    opts.orderly_lvl = Some(orderly_lvl);
    opts.orderly_leaf = Some(orderly_leaf);

    let ctx = ChainContext::new_with_opts(cfg.n, cfg.p, &cfg.steps, cfg.use_ext, opts);
    let mut root_acc = [0u32; MAX_N];
    root_acc[0] = 1;

    let mut work = Vec::new();
    collect_work_items(
        &ctx.ct,
        cfg.n - 1,
        ctx.ct.masks[1],
        BitSet::ZERO,
        &mut root_acc,
        1,
        1 + split_depth,
        &mut work,
    );
    let shard = opts.shard.or_else(|| {
        std::env::var("LR_SHARD").ok().map(|sh| {
            let mut it = sh.split('/');
            let si: usize = it.next().and_then(|x| x.parse().ok()).expect("LR_SHARD=i/N");
            let sn: usize = it.next().and_then(|x| x.parse().ok()).expect("LR_SHARD=i/N");
            (si, sn)
        })
    });
    if let Some((si, sn)) = shard {
        assert!(sn >= 1 && si < sn, "LR_SHARD=i/N needs 0 <= i < N");
        let total = work.len();
        work = work.into_iter().enumerate().filter(|(k, _)| k % sn == si).map(|(_, w)| w).collect();
        if std::env::var("LR_SHARD_INFO").is_ok() {
            eprintln!("SHARD {si}/{sn}: {} of {total} work items (split_depth={split_depth})", work.len());
        }
    }

    let threads = cfg.threads.max(1).min(work.len().max(1));
    if let Some(hub) = ctx.gpu_hub.as_ref() {
        hub.reset(threads);
    }
    let next_idx = AtomicUsize::new(0);
    let stop = AtomicBool::new(false);
    let total_cover = AtomicU64::new(0);
    let total_l1 = AtomicU64::new(0);
    let total_lifts = AtomicU64::new(0);
    let total_fast = AtomicU64::new(0);
    let total_full = AtomicU64::new(0);
    let total_gcd = AtomicU64::new(0);
    let total_few = AtomicU64::new(0);
    let total_cap = AtomicU64::new(0);
    let total_lift_prunes = AtomicU64::new(0);
    let total_lp_calls = AtomicU64::new(0);
    let total_lp_prunes = AtomicU64::new(0);
    let total_lp_fixed = AtomicU64::new(0);
    let total_lp_iters = AtomicU64::new(0);
    let total_lp_warms = AtomicU64::new(0);
    let total_lp_setup_ns = AtomicU64::new(0);
    let total_lp_solve_ns = AtomicU64::new(0);
    let total_lp_rcf_ns = AtomicU64::new(0);
    let total_lp_cg_calls = AtomicU64::new(0);
    let total_lp_cg_prunes = AtomicU64::new(0);
    let total_lp_cg_ns = AtomicU64::new(0);
    let total_wgain_prunes = AtomicU64::new(0);
    let total_wgain_dels = AtomicU64::new(0);
    let total_clique_prunes = AtomicU64::new(0);
    let total_clique_fixed = AtomicU64::new(0);
    let total_hw_prunes = AtomicU64::new(0);
    let total_gpu_nodes = AtomicU64::new(0);
    let total_gpu_prunes = AtomicU64::new(0);
    let total_gpu_batches = AtomicU64::new(0);
    let total_gpu_items = AtomicU64::new(0);

    let per_thread_out: Vec<Vec<Vec<u32>>> = std::thread::scope(|s| {
        let mut gpu_coord_handle = None;
        if let (Some(gctx), Some(hub_arc)) = (ctx.gpu_ctx.as_ref(), ctx.gpu_hub.as_ref()) {
            let ctx_ref = &ctx;
            let stop_ref = &stop;
            let tgn = &total_gpu_nodes;
            let tgp = &total_gpu_prunes;
            let tgb = &total_gpu_batches;
            let hub = Arc::clone(hub_arc);
            let base_step_budget = ctx_ref.gpu_steps;
            let mut launch_cfg = crate::metal_gpu::GpuLaunchConfig {
                unit_prop: ctx_ref.unit_prop,
                use_wgain: ctx_ref.wgain_mode > 0,
                use_branch4: ctx_ref.branch_mode == 4,
                use_hw: ctx_ref.hw_mode.min(2) as u32,
                step_budget: base_step_budget,
            };
            gpu_coord_handle = Some(s.spawn(move || {
                use crate::metal_gpu::{DEFAULT_MAX_LEAVES, SlotCollectStatus, SlotTicket};
                let mut in_flight: [Option<(SlotTicket, Vec<crate::metal_gpu::GpuWorkItem>)>; 2] =
                    [None, None];
                let mut next_collect_slot: usize = 0;
                let mut tmp_leaves = Vec::with_capacity(65_536);
                let mut tmp_ov = Vec::with_capacity(16_384);

                loop {
                    if let Some(dl) = deadline {
                        let now = Instant::now();
                        if now >= dl {
                            stop_ref.store(true, Ordering::Relaxed);
                            hub.cv.notify_all();
                        } else if dl.saturating_duration_since(now) < Duration::from_millis(1500) {
                            launch_cfg.step_budget = base_step_budget.min(2048);
                        } else {
                            launch_cfg.step_budget = base_step_budget;
                        }
                    }

                    // Fill any idle GPU slots directly from the front of hub.frontier
                    if !stop_ref.load(Ordering::Relaxed) {
                        for slot in 0..2usize {
                            if in_flight[slot].is_some() || stop_ref.load(Ordering::Relaxed) {
                                continue;
                            }
                            let batch: Vec<crate::metal_gpu::GpuWorkItem> = {
                                let mut st = hub.mu.lock().unwrap();
                                if st.frontier.is_empty() {
                                    Vec::new()
                                } else {
                                    let take_n = st.frontier.len().min(ctx_ref.gpu_batch);
                                    st.active_gpu_batches += 1;
                                    let mut b = Vec::with_capacity(take_n);
                                    for _ in 0..take_n {
                                        if let Some(it) = st.frontier.pop_front() {
                                            b.push(it);
                                        }
                                    }
                                    b
                                }
                            };
                            if !batch.is_empty() {
                                let max_ov = (batch.len() * 16 + 8192).min(4_194_304) as u32;
                                let ticket = gctx
                                    .launch_slot(
                                        slot,
                                        &batch,
                                        launch_cfg,
                                        DEFAULT_MAX_LEAVES,
                                        max_ov,
                                    )
                                    .expect("Metal GPU launch_slot failed");
                                in_flight[slot] = Some((ticket, batch));
                            }
                        }
                    }

                    // Collect one in-flight slot (while the other slot continues running on Metal)
                    let collect_slot = if in_flight[next_collect_slot].is_some() {
                        Some(next_collect_slot)
                    } else if in_flight[1 - next_collect_slot].is_some() {
                        Some(1 - next_collect_slot)
                    } else {
                        None
                    };

                    if let Some(cs) = collect_slot {
                        next_collect_slot = 1 - cs;
                        let (ticket, batch) = in_flight[cs].take().unwrap();
                        tmp_leaves.clear();
                        tmp_ov.clear();
                        let (bnodes, bprunes) = match gctx
                            .collect_slot(ticket, &mut tmp_leaves, &mut tmp_ov)
                            .expect("Metal GPU collect_slot failed")
                        {
                            SlotCollectStatus::Ok { nodes, prunes } => (nodes, prunes),
                            SlotCollectStatus::Truncated { raw_leaves, raw_ov } => gctx
                                .recover_truncated_batch(
                                    cs,
                                    &batch,
                                    launch_cfg,
                                    ticket.max_leaves,
                                    ticket.max_overflow,
                                    raw_leaves,
                                    raw_ov,
                                    &mut tmp_leaves,
                                    &mut tmp_ov,
                                )
                                .expect("Metal GPU recover_truncated_batch failed"),
                        };
                        tgb.fetch_add(1, Ordering::Relaxed);
                        tgn.fetch_add(bnodes, Ordering::Relaxed);
                        tgp.fetch_add(bprunes, Ordering::Relaxed);
                        {
                            let mut st = hub.mu.lock().unwrap();
                            if !tmp_leaves.is_empty() && !stop_ref.load(Ordering::Relaxed) {
                                st.leaves.push_back(std::mem::take(&mut tmp_leaves));
                            }
                            if !tmp_ov.is_empty() && !stop_ref.load(Ordering::Relaxed) {
                                for it in tmp_ov.drain(..).rev() {
                                    st.frontier.push_front(it);
                                }
                            }
                            st.active_gpu_batches -= 1;
                            hub.cv.notify_all();
                        }
                        continue;
                    }

                    if stop_ref.load(Ordering::Relaxed) {
                        hub.cv.notify_all();
                        break;
                    }

                    let st = hub.mu.lock().unwrap();
                    if st.frontier.is_empty()
                        && st.top_done
                        && st.active_gpu_batches == 0
                        && st.active_cpu_stealers == 0
                    {
                        hub.cv.notify_all();
                        break;
                    }
                    let _ = hub.cv.wait_timeout(st, Duration::from_millis(2)).unwrap();
                }

                // Ensure no Metal slot remains in flight if aborted early via stop/deadline
                for slot in 0..2usize {
                    if let Some((ticket, _)) = in_flight[slot].take() {
                        tmp_leaves.clear();
                        tmp_ov.clear();
                        let _ = gctx.collect_slot(ticket, &mut tmp_leaves, &mut tmp_ov);
                        let mut st = hub.mu.lock().unwrap();
                        if st.active_gpu_batches > 0 {
                            st.active_gpu_batches -= 1;
                        }
                        hub.cv.notify_all();
                    }
                }
            }));
        }

        let mut handles = Vec::with_capacity(threads);
        for _ in 0..threads {
            let ctx_ref = &ctx;
            let work_ref = &work;
            let next_ref = &next_idx;
            let stop_ref = &stop;
            let tc = &total_cover;
            let tl1 = &total_l1;
            let tli = &total_lifts;
            let tfa = &total_fast;
            let tfu = &total_full;
            let tgc = &total_gcd;
            let tfe = &total_few;
            let tcap = &total_cap;
            let tlp = &total_lift_prunes;
            let tlpc = &total_lp_calls;
            let tlpp = &total_lp_prunes;
            let tlpf = &total_lp_fixed;
            let tlpi = &total_lp_iters;
            let tlpw = &total_lp_warms;
            let tlps = &total_lp_setup_ns;
            let tlpv = &total_lp_solve_ns;
            let tlpr = &total_lp_rcf_ns;
            let tlpcgc = &total_lp_cg_calls;
            let tlpcgp = &total_lp_cg_prunes;
            let tlpcgn = &total_lp_cg_ns;
            let twgp = &total_wgain_prunes;
            let twgd = &total_wgain_dels;
            let tclp = &total_clique_prunes;
            let tclf = &total_clique_fixed;
            let thwp = &total_hw_prunes;
            let tgi = &total_gpu_items;
            let hub_opt = ctx_ref.gpu_hub.as_ref().map(Arc::clone);
            let max_s = cfg.max_survivors;
            let use_fast = ctx_ref.wgain_mode == 0
                && !ctx_ref.unit_prop
                && ctx_ref.lpcut == 0
                && ctx_ref.branch_mode == 0
                && ctx_ref.clique_mode == 0
                && ctx_ref.hw_mode == 0
                && ctx_ref.orderly_lvl <= 4;
            let use_fast_alg = !use_fast
                && ctx_ref.lpcut == 0
                && (ctx_ref.branch_mode == 0 || ctx_ref.branch_mode == 4)
                && ctx_ref.orderly_lvl <= 5
                && (ctx_ref.wgain_mode > 0
                    || ctx_ref.clique_mode > 0
                    || ctx_ref.hw_mode > 0
                    || ctx_ref.branch_mode == 4
                    || ctx_ref.unit_prop);
            handles.push(s.spawn(move || {
                let mut ls = LocalStats::default();
                let mut dfs_stack = if use_fast || use_fast_alg {
                    Vec::new()
                } else {
                    vec![DfsNodeState::new(); MAX_N + 2]
                };
                let mut small_stack = if use_fast_alg {
                    Some(SmallDfsStack::new(ctx_ref.ct.half))
                } else {
                    None
                };
                let mut wgain_scr = if use_fast_alg {
                    Some(crate::wgain::WGainScratch::new())
                } else {
                    None
                };

                macro_rules! run_cpu_subproblem {
                    ($rem:expr, $cov:expr, $forb:expr, $acc:expr, $depth:expr) => {{
                        if use_fast {
                            macro_rules! go_fast {
                                ($nw:expr) => {{
                                    cover_dfs_fast::<$nw>(
                                        ctx_ref,
                                        $rem,
                                        SmallBitSet::from_bitset(&$cov),
                                        SmallBitSet::from_bitset(&$forb),
                                        $acc,
                                        $depth,
                                        &mut ls,
                                        stop_ref,
                                        max_s,
                                        deadline,
                                    );
                                }};
                            }
                            match ctx_ref.ct.cov_nw {
                                1 => go_fast!(1),
                                2 => go_fast!(2),
                                3 => go_fast!(3),
                                4 => go_fast!(4),
                                5 => go_fast!(5),
                                6 => go_fast!(6),
                                7 => go_fast!(7),
                                8 => go_fast!(8),
                                9 => go_fast!(9),
                                _ => go_fast!(10),
                            }
                        } else if use_fast_alg {
                            let s_stack = small_stack.as_mut().unwrap();
                            let wg_scr = wgain_scr.as_mut().unwrap();
                            macro_rules! go_fast_alg {
                                ($nw:expr) => {{
                                    let cov_s = SmallBitSet::<$nw>::from_bitset(&$cov);
                                    let forb_s = SmallBitSet::<$nw>::from_bitset(&$forb);
                                    let uncov_s = SmallBitSet::<$nw>::and_not_from_bitset(
                                        &ctx_ref.ct.full,
                                        &cov_s,
                                    );
                                    let (cv_s, deg_s) = s_stack.node_mut($depth);
                                    init_dfs_node_state_small::<$nw>(
                                        &ctx_ref.ct,
                                        &uncov_s,
                                        &forb_s,
                                        cv_s,
                                        deg_s,
                                    );
                                    cover_dfs_fast_alg::<$nw>(
                                        ctx_ref,
                                        $rem,
                                        cov_s,
                                        forb_s,
                                        $acc,
                                        $depth,
                                        s_stack,
                                        wg_scr,
                                        &mut ls,
                                        stop_ref,
                                        max_s,
                                        deadline,
                                    );
                                }};
                            }
                            match ctx_ref.ct.cov_nw {
                                1 => go_fast_alg!(1),
                                2 => go_fast_alg!(2),
                                3 => go_fast_alg!(3),
                                4 => go_fast_alg!(4),
                                5 => go_fast_alg!(5),
                                6 => go_fast_alg!(6),
                                7 => go_fast_alg!(7),
                                8 => go_fast_alg!(8),
                                9 => go_fast_alg!(9),
                                _ => go_fast_alg!(10),
                            }
                        } else {
                            let init_uncov = ctx_ref.ct.full.and_not(&$cov, ctx_ref.ct.nw);
                            init_dfs_node_state(
                                &ctx_ref.ct,
                                &init_uncov,
                                &$forb,
                                &mut dfs_stack[$depth],
                            );
                            lpw_reset(ctx_ref.lpwarm);
                            lp_active_reset(ctx_ref.lpactive);
                            cover_dfs(
                                ctx_ref,
                                $rem,
                                $cov,
                                $forb,
                                $acc,
                                $depth,
                                &mut dfs_stack,
                                &mut ls,
                                stop_ref,
                                max_s,
                                deadline,
                            );
                        }
                    }};
                }

                // Phase 1: top-of-tree CPU search
                while !stop_ref.load(Ordering::Relaxed) {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= work_ref.len() {
                        break;
                    }
                    let mut item = work_ref[idx].clone();
                    if ctx_ref.orderly && orderly_cut(ctx_ref, &item.acc, item.depth, true) {
                        continue;
                    }
                    if ctx_ref.orderly_lvl >= 4 && o4_cut(ctx_ref, &item.acc, item.depth, true) {
                        continue;
                    }
                    if ctx_ref.orderly_lvl >= 5 && o5_cut(ctx_ref, &item.acc, item.depth, true, &mut ls) {
                        continue;
                    }
                    if ctx_ref.orderly_lvl >= 3 && item.depth >= 2 {
                        ensure_of(ctx_ref, ctx_ref.root_rank[item.acc[1] as usize], &mut ls);
                        let nw = ctx_ref.ct.cov_nw;
                        for j in 0..item.depth {
                            item.forb = item.forb.or(&ls.of[item.acc[j] as usize], nw);
                        }
                        if ctx_ref.orderly_lvl >= 4 && item.depth >= 3 {
                            collect_o4_forb(ctx_ref, &item.acc, item.depth, true, &mut item.forb);
                        }
                        if ctx_ref.orderly_lvl >= 5 && item.depth >= 4 {
                            collect_o5_forb(ctx_ref, &item.acc, item.depth, true, &mut ls, &mut item.forb);
                        }
                    }
                    run_cpu_subproblem!(item.rem, item.covered, item.forb, &mut item.acc, item.depth);
                }

                // Phase 2: concurrent GPU leaf lifting + CPU frontier stealing
                if let Some(hub) = hub_opt.as_ref() {
                    {
                        let mut st = hub.mu.lock().unwrap();
                        if !ls.gpu_queue.is_empty() && !stop_ref.load(Ordering::Relaxed) {
                            st.frontier.extend(ls.gpu_queue.drain(..));
                        } else {
                            ls.gpu_queue.clear();
                        }
                        st.active_top_workers -= 1;
                        if st.active_top_workers == 0 {
                            st.top_done = true;
                        }
                        hub.cv.notify_all();
                    }

                    loop {
                        if stop_ref.load(Ordering::Relaxed) {
                            break;
                        }
                        if let Some(dl) = deadline {
                            if Instant::now() >= dl {
                                stop_ref.store(true, Ordering::Relaxed);
                                hub.cv.notify_all();
                                break;
                            }
                        }

                        let mut stolen_batch: Vec<crate::metal_gpu::GpuWorkItem> = Vec::new();
                        let mut leaf_batch: Option<Vec<crate::metal_gpu::GpuLeaf>> = None;
                        let mut should_exit = false;

                        {
                            let mut st = hub.mu.lock().unwrap();
                            if let Some(lf) = st.leaves.pop_front() {
                                leaf_batch = Some(lf);
                            } else if ctx_ref.gpu_cpu_steal > 0
                                && st.frontier.len() >= 128
                                && st.frontier.back().is_some_and(|it| it.branch_t == 0xFFFF)
                            {
                                let take_n = st.frontier.len().min(16);
                                for _ in 0..take_n {
                                    if st.frontier.back().is_some_and(|it| it.branch_t == 0xFFFF) {
                                        if let Some(it) = st.frontier.pop_back() {
                                            stolen_batch.push(it);
                                        }
                                    } else {
                                        break;
                                    }
                                }
                                if !stolen_batch.is_empty() {
                                    st.active_cpu_stealers += 1;
                                }
                            } else if st.top_done
                                && st.frontier.is_empty()
                                && st.active_gpu_batches == 0
                                && st.active_cpu_stealers == 0
                                && st.leaves.is_empty()
                            {
                                hub.cv.notify_all();
                                should_exit = true;
                            } else {
                                let _ = hub.cv.wait_timeout(st, Duration::from_millis(2)).unwrap();
                                continue;
                            }
                        }

                        if should_exit {
                            break;
                        }
                        if let Some(lf_vec) = leaf_batch {
                            if !check_gpu_leaves_slice(ctx_ref, &lf_vec, &mut ls, stop_ref, max_s, deadline) {
                                hub.cv.notify_all();
                                break;
                            }
                            continue;
                        }
                        if !stolen_batch.is_empty() {
                            ls.in_gpu_steal = true;
                            for gitem in &stolen_batch {
                                if stop_ref.load(Ordering::Relaxed) {
                                    break;
                                }
                                if ctx_ref.orderly_lvl >= 3 && gitem.depth >= 2 {
                                    ensure_of(ctx_ref, ctx_ref.root_rank[gitem.acc[1] as usize], &mut ls);
                                }
                                let (cov_b, forb_b) = gitem.to_bitsets();
                                let mut acc_b = [0u32; MAX_N];
                                for i in 0..(gitem.depth as usize).min(MAX_N) {
                                    acc_b[i] = gitem.acc[i] as u32;
                                }
                                run_cpu_subproblem!(
                                    gitem.rem as usize,
                                    cov_b,
                                    forb_b,
                                    &mut acc_b,
                                    gitem.depth as usize
                                );
                            }
                            ls.in_gpu_steal = false;
                            {
                                let mut st = hub.mu.lock().unwrap();
                                st.active_cpu_stealers -= 1;
                                hub.cv.notify_all();
                            }
                        }
                    }
                }

                tc.fetch_add(ls.cover_nodes, Ordering::Relaxed);
                tl1.fetch_add(ls.level1_covers, Ordering::Relaxed);
                tli.fetch_add(ls.lift_checks, Ordering::Relaxed);
                tfa.fetch_add(ls.fast_witness_hits, Ordering::Relaxed);
                tfu.fetch_add(ls.full_witness_hits, Ordering::Relaxed);
                tgc.fetch_add(ls.gcd_hits, Ordering::Relaxed);
                tfe.fetch_add(ls.few_except_hits, Ordering::Relaxed);
                tcap.fetch_add(ls.cap_prunes, Ordering::Relaxed);
                tlp.fetch_add(ls.lift_prunes, Ordering::Relaxed);
                tlpc.fetch_add(ls.lp_calls, Ordering::Relaxed);
                tlpp.fetch_add(ls.lp_prunes, Ordering::Relaxed);
                tlpf.fetch_add(ls.lp_fixed, Ordering::Relaxed);
                tlpi.fetch_add(ls.lp_iters, Ordering::Relaxed);
                tlpw.fetch_add(ls.lp_warms, Ordering::Relaxed);
                tlps.fetch_add(ls.lp_setup_ns, Ordering::Relaxed);
                tlpv.fetch_add(ls.lp_solve_ns, Ordering::Relaxed);
                tlpr.fetch_add(ls.lp_rcf_ns, Ordering::Relaxed);
                tlpcgc.fetch_add(ls.lp_cg_calls, Ordering::Relaxed);
                tlpcgp.fetch_add(ls.lp_cg_prunes, Ordering::Relaxed);
                tlpcgn.fetch_add(ls.lp_cg_ns, Ordering::Relaxed);
                twgp.fetch_add(ls.wgain_prunes, Ordering::Relaxed);
                twgd.fetch_add(ls.wgain_dels, Ordering::Relaxed);
                tclp.fetch_add(ls.clique_prunes, Ordering::Relaxed);
                tclf.fetch_add(ls.clique_fixed, Ordering::Relaxed);
                thwp.fetch_add(ls.hw_prunes, Ordering::Relaxed);
                tgi.fetch_add(ls.gpu_items, Ordering::Relaxed);
                ls.survivors
            }));
        }
        let res: Vec<Vec<Vec<u32>>> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        if let Some(gh) = gpu_coord_handle {
            gh.join().unwrap();
        }
        res
    });

    let mut survivors = Vec::new();
    for sv in per_thread_out {
        survivors.extend(sv);
    }
    if survivors.len() >= cfg.max_survivors {
        survivors.truncate(cfg.max_survivors);
    }

    let elapsed = start.elapsed();
    let timed_out =
        survivors.is_empty() && deadline.is_some_and(|dl| Instant::now() >= dl) && stop.load(Ordering::Relaxed);

    SolveStats {
        empty: survivors.is_empty() && !timed_out,
        timed_out,
        cover_nodes: total_cover.load(Ordering::Relaxed),
        cap_prunes: total_cap.load(Ordering::Relaxed),
        lift_prunes: total_lift_prunes.load(Ordering::Relaxed),
        level1_covers: total_l1.load(Ordering::Relaxed),
        lift_checks: total_lifts.load(Ordering::Relaxed),
        fast_witness_hits: total_fast.load(Ordering::Relaxed),
        full_witness_hits: total_full.load(Ordering::Relaxed),
        gcd_hits: total_gcd.load(Ordering::Relaxed),
        few_except_hits: total_few.load(Ordering::Relaxed),
        survivors,
        elapsed,
        ell: ctx.ell,
        ell_fix: ctx.ell_fix,
        lp_calls: total_lp_calls.load(Ordering::Relaxed),
        lp_prunes: total_lp_prunes.load(Ordering::Relaxed),
        lp_fixed: total_lp_fixed.load(Ordering::Relaxed),
        lp_iters: total_lp_iters.load(Ordering::Relaxed),
        lp_warms: total_lp_warms.load(Ordering::Relaxed),
        lp_setup_ns: total_lp_setup_ns.load(Ordering::Relaxed),
        lp_solve_ns: total_lp_solve_ns.load(Ordering::Relaxed),
        lp_rcf_ns: total_lp_rcf_ns.load(Ordering::Relaxed),
        lp_cg_calls: total_lp_cg_calls.load(Ordering::Relaxed),
        lp_cg_prunes: total_lp_cg_prunes.load(Ordering::Relaxed),
        lp_cg_ns: total_lp_cg_ns.load(Ordering::Relaxed),
        wgain_prunes: total_wgain_prunes.load(Ordering::Relaxed),
        wgain_dels: total_wgain_dels.load(Ordering::Relaxed),
        clique_prunes: total_clique_prunes.load(Ordering::Relaxed),
        clique_fixed: total_clique_fixed.load(Ordering::Relaxed),
        hw_prunes: total_hw_prunes.load(Ordering::Relaxed),
        gpu_nodes: total_gpu_nodes.load(Ordering::Relaxed),
        gpu_prunes: total_gpu_prunes.load(Ordering::Relaxed),
        gpu_batches: total_gpu_batches.load(Ordering::Relaxed),
        gpu_items: total_gpu_items.load(Ordering::Relaxed),
        gpu_device: ctx.gpu_ctx.as_ref().map(|g| g.device_name.clone()).unwrap_or_default(),
    }
}

// ============================================================================
// CRT Factoring Solver (Allikvere Lemma 4.5 / `CompositeElim.crt_lift_factors_extImproper`)
// ============================================================================

#[allow(dead_code)]
#[derive(Debug)]
pub struct CrtResult {
    pub empty: bool,
    pub f1: u32,
    pub f2: u32,
    pub stats1: SolveStats,
    pub stats2: Option<SolveStats>,
    pub modp_f1: usize,
    pub modp_f2: usize,
    pub modp_intersection: usize,
    pub combined_survivors: Vec<Vec<u32>>,
    pub elapsed: Duration,
}

fn canonical_modp_key(v: &[u32], p: u32) -> Vec<u32> {
    let mut k: Vec<u32> = v
        .iter()
        .map(|&x| {
            let r = x % p;
            r.min(p - r)
        })
        .collect();
    k.sort_unstable();
    k
}

/// Solve `I_ext(n, f1 * f2, p)` by CRT factoring (`gcd(f1, f2) == 1`):
/// 1. Collect all surviving tuples at `f1`; if empty, done!
/// 2. Collect all surviving tuples at `f2`; if empty, done!
/// 3. Intersect their canonical folded mod-`p` signatures!
/// 4. If intersection is empty → `I_ext(n, f1 * f2, p) = ∅` by `crt_lift_factors_extImproper`!
/// 5. Otherwise lift only the matching `(f1, f2)` survivors via CRT to `f1 * f2` and check!
pub fn solve_crt(
    n: usize,
    p: u32,
    steps1: &[u32],
    steps2: &[u32],
    use_ext: bool,
    threads: usize,
) -> CrtResult {
    let start = Instant::now();
    let f1: u32 = steps1.iter().product();
    let f2: u32 = steps2.iter().product();
    assert!(gcd(f1, f2) == 1, "CRT factors must be coprime: f1={f1}, f2={f2}");

    let max_collect = 200_000;
    let stats1 = solve_prime(&SolveConfig {
        n,
        p,
        steps: steps1.to_vec(),
        use_ext,
        threads,
        max_survivors: max_collect,
        timeout: None,
        split_depth: 2,
    });
    if stats1.empty {
        return CrtResult {
            empty: true,
            f1,
            f2,
            stats1,
            stats2: None,
            modp_f1: 0,
            modp_f2: 0,
            modp_intersection: 0,
            combined_survivors: Vec::new(),
            elapsed: start.elapsed(),
        };
    }

    let keys1: HashSet<Vec<u32>> = stats1
        .survivors
        .iter()
        .map(|v| canonical_modp_key(v, p))
        .collect();

    let stats2 = solve_prime(&SolveConfig {
        n,
        p,
        steps: steps2.to_vec(),
        use_ext,
        threads,
        max_survivors: max_collect,
        timeout: None,
        split_depth: 2,
    });
    if stats2.empty {
        return CrtResult {
            empty: true,
            f1,
            f2,
            stats1,
            stats2: Some(stats2),
            modp_f1: keys1.len(),
            modp_f2: 0,
            modp_intersection: 0,
            combined_survivors: Vec::new(),
            elapsed: start.elapsed(),
        };
    }

    let keys2: HashSet<Vec<u32>> = stats2
        .survivors
        .iter()
        .map(|v| canonical_modp_key(v, p))
        .collect();

    let inter: HashSet<Vec<u32>> = keys1.intersection(&keys2).cloned().collect();
    if inter.is_empty() {
        return CrtResult {
            empty: true,
            f1,
            f2,
            stats1,
            stats2: Some(stats2),
            modp_f1: keys1.len(),
            modp_f2: keys2.len(),
            modp_intersection: 0,
            combined_survivors: Vec::new(),
            elapsed: start.elapsed(),
        };
    }

    // Lift whichever side has smaller estimated remaining lift work (`survivors * f_other^n`)
    let est1 = (stats1.survivors.len() as f64) * (f2 as f64).powi(n as i32);
    let est2 = (stats2.survivors.len() as f64) * (f1 as f64).powi(n as i32);
    let (base_steps, rem_steps, base_survivors) = if est2 < est1 {
        (steps2, steps1, &stats2.survivors)
    } else {
        (steps1, steps2, &stats1.survivors)
    };
    let mut combined_steps = base_steps.to_vec();
    combined_steps.extend_from_slice(rem_steps);
    let ctx = ChainContext::new(n, p, &combined_steps, use_ext);
    let step_start = base_steps.len();
    let mut ls = LocalStats::default();
    let stop = AtomicBool::new(false);
    for vb in base_survivors {
        if !inter.contains(&canonical_modp_key(vb, p)) {
            continue;
        }
        let mut parent = [0u32; MAX_N];
        for (i, &x) in vb.iter().enumerate() {
            parent[i] = x;
        }
        let mut u_buf = [0u32; MAX_N];
        lift_step_search(&ctx, step_start, &parent, &mut u_buf, &mut ls, &stop, 1, None);
        if !ls.survivors.is_empty() {
            break;
        }
    }

    let empty = ls.survivors.is_empty();
    CrtResult {
        empty,
        f1,
        f2,
        stats1,
        stats2: Some(stats2),
        modp_f1: keys1.len(),
        modp_f2: keys2.len(),
        modp_intersection: inter.len(),
        combined_survivors: ls.survivors,
        elapsed: start.elapsed(),
    }
}

// ============================================================================
// Orbit-Deduplicated CRT Lift (`steps1` -> dedup mod unit-scaling/sign/perm -> parallel `× q2`)
// ============================================================================

fn mod_inv(a: u32, m: u32) -> Option<u32> {
    let (mut t, mut new_t) = (0i64, 1i64);
    let (mut r, mut new_r) = (m as i64, (a % m) as i64);
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    if r != 1 {
        return None;
    }
    if t < 0 {
        t += m as i64;
    }
    Some(t as u32)
}

/// Canonical orbit key of `v` mod `q` under permutation, per-coordinate sign flip (`x <-> q - x`),
/// and global unit scaling (`λ ∈ (Z/qZ)^×`).
fn canonical_orbit_key(v: &[u32], q: u32) -> Vec<u32> {
    let q64 = q as u64;
    let mut best: Option<Vec<u32>> = None;
    for &vi in v {
        if let Some(inv) = mod_inv(vi % q, q) {
            let inv64 = inv as u64;
            let mut cand: Vec<u32> = v
                .iter()
                .map(|&x| {
                    let y = ((x as u64) * inv64 % q64) as u32;
                    y.min(q - y)
                })
                .collect();
            cand.sort_unstable();
            if best.as_ref().is_none_or(|b| cand < *b) {
                best = Some(cand);
            }
        }
    }
    best.unwrap_or_else(|| {
        let mut cand: Vec<u32> = v
            .iter()
            .map(|&x| {
                let y = x % q;
                y.min(q - y)
            })
            .collect();
        cand.sort_unstable();
        cand
    })
}

#[allow(dead_code)]
#[derive(Debug)]
pub struct OrbitLiftResult {
    pub empty: bool,
    pub timed_out: bool,
    pub ell1: u32,
    pub q2: u32,
    pub stage1_elapsed: Duration,
    pub stage2_elapsed: Duration,
    pub stage1_cover_nodes: u64,
    pub stage1_l1_covers: u64,
    pub stage1_survivors: usize,
    pub unique_orbits: usize,
    pub stage2_lifts: u64,
    pub stage2_fast: u64,
    pub stage2_full: u64,
    pub stage2_gcd: u64,
    pub stage2_few: u64,
    pub orbit_examples: Vec<Vec<u32>>,
    pub final_survivors: Vec<Vec<u32>>,
}

/// Two-stage orbit-deduplicated CRT lift:
/// 1. Exhaustively solve `steps1` (`ell1`), collecting all survivors.
/// 2. Deduplicate survivors modulo `(Z/(ell1*p)Z)^×` scaling, sign flips, and permutations.
/// 3. For each unique orbit representative `r`, lift by prime `q2` (`gcd(q2, ell1*p) = 1`)
///    in parallel across all `threads` using exact CRT first-non-divisible normalization
///    (`u_j ≡ 0 mod q2` for `j < first_nz`, `u_{first_nz} ≡ 1 mod q2`, total `(q2^n - 1)/(q2 - 1)` lifts!).
pub fn solve_orbit_lift(
    n: usize,
    p: u32,
    steps1: &[u32],
    q2: u32,
    use_ext: bool,
    threads: usize,
    timeout: Option<Duration>,
) -> OrbitLiftResult {
    let t0 = Instant::now();
    let deadline = timeout.map(|d| t0 + d);
    let ell1: u32 = steps1.iter().product();
    let q1 = ell1 * p;
    assert!(
        crate::math::is_prime(q2) && gcd(q2, q1) == 1,
        "q2={q2} must be prime coprime to ell1*p={q1}"
    );

    let max_collect = 50_000;
    let st1 = solve_prime(&SolveConfig {
        n,
        p,
        steps: steps1.to_vec(),
        use_ext,
        threads,
        max_survivors: max_collect,
        timeout,
        split_depth: 2,
    });
    let stage1_elapsed = t0.elapsed();

    if st1.empty {
        return OrbitLiftResult {
            empty: true,
            timed_out: false,
            ell1,
            q2,
            stage1_elapsed,
            stage2_elapsed: Duration::ZERO,
            stage1_cover_nodes: st1.cover_nodes,
            stage1_l1_covers: st1.level1_covers,
            stage1_survivors: 0,
            unique_orbits: 0,
            stage2_lifts: 0,
            stage2_fast: 0,
            stage2_full: 0,
            stage2_gcd: 0,
            stage2_few: 0,
            orbit_examples: Vec::new(),
            final_survivors: Vec::new(),
        };
    }

    if st1.timed_out || st1.survivors.len() >= max_collect {
        return OrbitLiftResult {
            empty: false,
            timed_out: true,
            ell1,
            q2,
            stage1_elapsed,
            stage2_elapsed: Duration::ZERO,
            stage1_cover_nodes: st1.cover_nodes,
            stage1_l1_covers: st1.level1_covers,
            stage1_survivors: st1.survivors.len(),
            unique_orbits: 0,
            stage2_lifts: 0,
            stage2_fast: 0,
            stage2_full: 0,
            stage2_gcd: 0,
            stage2_few: 0,
            orbit_examples: Vec::new(),
            final_survivors: Vec::new(),
        };
    }

    // Deduplicate stage-1 survivors into canonical orbits mod `q1`
    let mut seen_keys: HashSet<Vec<u32>> = HashSet::new();
    let mut orbits: Vec<Vec<u32>> = Vec::new();
    for v in &st1.survivors {
        let key = canonical_orbit_key(v, q1);
        if seen_keys.insert(key.clone()) {
            orbits.push(key);
        }
    }

    let t2 = Instant::now();
    let lvl = crate::math::LevelTables::new(n, ell1 * q2, p);
    let use_wshift = use_ext
        && std::env::var("LR_WSHIFT")
            .map(|x| x != "0" && !x.is_empty())
            .unwrap_or(false);
    let q1_inv_q2 = mod_inv(q1 % q2, q2).expect("gcd(q1, q2) = 1");

    // Helper: unique `a in 0..q2` such that `(r + q1 * a) % q2 == target`
    let fix_a = |r: u32, target: u32| -> u32 {
        let diff = (target + q2 - (r % q2)) % q2;
        (diff * q1_inv_q2) % q2
    };

    #[derive(Clone)]
    struct LiftWork {
        r: [u32; MAX_N],
        u_pref: [u32; MAX_N],
        start_coord: usize,
        m0: u64,
        m1: u64,
        m2: u64,
        m3: u64,
    }

    let mut work: Vec<LiftWork> = Vec::new();
    for orb in &orbits {
        let mut r = [0u32; MAX_N];
        for i in 0..n {
            r[i] = orb[i];
        }
        for first_nz in 0..n {
            let mut u_pref = [0u32; MAX_N];
            let mut m0 = u64::MAX;
            let mut m1 = u64::MAX;
            let mut m2 = u64::MAX;
            let mut m3 = u64::MAX;
            for j in 0..first_nz {
                let a = fix_a(r[j], 0);
                let ui = r[j] + a * q1;
                u_pref[j] = ui;
                let g = lvl.good4[ui as usize];
                m0 &= g[0];
                m1 &= g[1];
                m2 &= g[2];
                m3 &= g[3];
            }
            {
                let a = fix_a(r[first_nz], 1);
                let ui = r[first_nz] + a * q1;
                u_pref[first_nz] = ui;
                let g = lvl.good4[ui as usize];
                m0 &= g[0];
                m1 &= g[1];
                m2 &= g[2];
                m3 &= g[3];
            }
            let free_start = first_nz + 1;
            let rem_free = n - free_start;
            if rem_free >= 3 {
                // Split next 2 coordinates into `q2^2` work items for 18-core parallelism!
                for a1 in 0..q2 {
                    let u1 = r[free_start] + a1 * q1;
                    let g1 = lvl.good4[u1 as usize];
                    let (n0, n1, n2, n3) = (m0 & g1[0], m1 & g1[1], m2 & g1[2], m3 & g1[3]);
                    for a2 in 0..q2 {
                        let u2 = r[free_start + 1] + a2 * q1;
                        let g2 = lvl.good4[u2 as usize];
                        let mut up = u_pref;
                        up[free_start] = u1;
                        up[free_start + 1] = u2;
                        work.push(LiftWork {
                            r,
                            u_pref: up,
                            start_coord: free_start + 2,
                            m0: n0 & g2[0],
                            m1: n1 & g2[1],
                            m2: n2 & g2[2],
                            m3: n3 & g2[3],
                        });
                    }
                }
            } else {
                work.push(LiftWork {
                    r,
                    u_pref,
                    start_coord: free_start,
                    m0,
                    m1,
                    m2,
                    m3,
                });
            }
        }
    }

    fn dfs_orbit_lift(
        n: usize,
        q1: u32,
        q2: u32,
        use_ext: bool,
        use_wshift: bool,
        lvl: &crate::math::LevelTables,
        r: &[u32; MAX_N],
        u_buf: &mut [u32; MAX_N],
        coord: usize,
        m0: u64,
        m1: u64,
        m2: u64,
        m3: u64,
        ls: &mut LocalStats,
        stop: &AtomicBool,
        deadline: Option<Instant>,
    ) -> bool {
        if coord == n {
            ls.lift_checks += 1;
            if (m0 | m1 | m2 | m3) != 0 {
                ls.fast_witness_hits += 1;
                return true;
            }
            if let Some((is_few, _, _)) = lvl.check_div_obstruction(&u_buf[..n], use_ext, use_wshift) {
                if is_few {
                    ls.few_except_hits += 1;
                } else {
                    ls.gcd_hits += 1;
                }
                return true;
            }
            if lvl.n_chunks > 4 && lvl.find_witness_from_chunk(&u_buf[..n], 4).is_some() {
                ls.full_witness_hits += 1;
                return true;
            }
            ls.survivors.push(u_buf[..n].to_vec());
            stop.store(true, Ordering::Relaxed);
            return false;
        }
        let base = r[coord];
        if coord + 1 == n {
            if (ls.lift_checks & 0x3FFF) == 0 {
                if stop.load(Ordering::Relaxed) {
                    return false;
                }
                if let Some(dl) = deadline {
                    if Instant::now() >= dl {
                        stop.store(true, Ordering::Relaxed);
                        return false;
                    }
                }
            }
            let any_hot = (m0 | m1 | m2 | m3) != 0;
            for a in 0..q2 {
                let ui = base + a * q1;
                u_buf[coord] = ui;
                ls.lift_checks += 1;
                if any_hot {
                    let g = unsafe { *lvl.good4.get_unchecked(ui as usize) };
                    if ((m0 & g[0]) | (m1 & g[1]) | (m2 & g[2]) | (m3 & g[3])) != 0 {
                        ls.fast_witness_hits += 1;
                        continue;
                    }
                }
                if let Some((is_few, _, _)) = lvl.check_div_obstruction(&u_buf[..n], use_ext, use_wshift) {
                    if is_few {
                        ls.few_except_hits += 1;
                    } else {
                        ls.gcd_hits += 1;
                    }
                    continue;
                }
                if lvl.n_chunks > 4 && lvl.find_witness_from_chunk(&u_buf[..n], 4).is_some() {
                    ls.full_witness_hits += 1;
                    continue;
                }
                ls.survivors.push(u_buf[..n].to_vec());
                stop.store(true, Ordering::Relaxed);
                return false;
            }
            return true;
        }
        for a in 0..q2 {
            if stop.load(Ordering::Relaxed) {
                return false;
            }
            let ui = base + a * q1;
            u_buf[coord] = ui;
            let g = unsafe { *lvl.good4.get_unchecked(ui as usize) };
            if !dfs_orbit_lift(
                n,
                q1,
                q2,
                use_ext,
                use_wshift,
                lvl,
                r,
                u_buf,
                coord + 1,
                m0 & g[0],
                m1 & g[1],
                m2 & g[2],
                m3 & g[3],
                ls,
                stop,
                deadline,
            ) {
                return false;
            }
        }
        true
    }

    let next_idx = AtomicUsize::new(0);
    let stop = AtomicBool::new(false);
    let tot_lifts = AtomicU64::new(0);
    let tot_fast = AtomicU64::new(0);
    let tot_full = AtomicU64::new(0);
    let tot_gcd = AtomicU64::new(0);
    let tot_few = AtomicU64::new(0);
    let n_threads = threads.max(1).min(work.len().max(1));

    let per_thread_surv: Vec<Vec<Vec<u32>>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(n_threads);
        for _ in 0..n_threads {
            let work_ref = &work;
            let lvl_ref = &lvl;
            let next_ref = &next_idx;
            let stop_ref = &stop;
            let tli = &tot_lifts;
            let tfa = &tot_fast;
            let tfu = &tot_full;
            let tgc = &tot_gcd;
            let tfe = &tot_few;
            handles.push(s.spawn(move || {
                let mut ls = LocalStats::default();
                while !stop_ref.load(Ordering::Relaxed) {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    if idx >= work_ref.len() {
                        break;
                    }
                    let item = &work_ref[idx];
                    let mut u_buf = item.u_pref;
                    dfs_orbit_lift(
                        n,
                        q1,
                        q2,
                        use_ext,
                        use_wshift,
                        lvl_ref,
                        &item.r,
                        &mut u_buf,
                        item.start_coord,
                        item.m0,
                        item.m1,
                        item.m2,
                        item.m3,
                        &mut ls,
                        stop_ref,
                        deadline,
                    );
                }
                tli.fetch_add(ls.lift_checks, Ordering::Relaxed);
                tfa.fetch_add(ls.fast_witness_hits, Ordering::Relaxed);
                tfu.fetch_add(ls.full_witness_hits, Ordering::Relaxed);
                tgc.fetch_add(ls.gcd_hits, Ordering::Relaxed);
                tfe.fetch_add(ls.few_except_hits, Ordering::Relaxed);
                ls.survivors
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    let mut final_survivors = Vec::new();
    for v in per_thread_surv {
        final_survivors.extend(v);
    }
    let stage2_elapsed = t2.elapsed();
    let timed_out = final_survivors.is_empty()
        && deadline.is_some_and(|dl| Instant::now() >= dl)
        && stop.load(Ordering::Relaxed);

    OrbitLiftResult {
        empty: final_survivors.is_empty() && !timed_out,
        timed_out,
        ell1,
        q2,
        stage1_elapsed,
        stage2_elapsed,
        stage1_cover_nodes: st1.cover_nodes,
        stage1_l1_covers: st1.level1_covers,
        stage1_survivors: st1.survivors.len(),
        unique_orbits: orbits.len(),
        stage2_lifts: tot_lifts.load(Ordering::Relaxed),
        stage2_fast: tot_fast.load(Ordering::Relaxed),
        stage2_full: tot_full.load(Ordering::Relaxed),
        stage2_gcd: tot_gcd.load(Ordering::Relaxed),
        stage2_few: tot_few.load(Ordering::Relaxed),
        orbit_examples: orbits,
        final_survivors,
    }
}

// ============================================================================
// Verified Certificate Generator (matches `CertChecker.verifyCert` 1-to-1!)
// ============================================================================

#[derive(Clone, Debug)]
pub struct CertGenConfig {
    pub n: usize,
    pub p: u32,
    pub steps: Vec<u32>,
    pub use_ext: bool,
    /// When `true`, emit `.liftAuto` at a lifting node whenever ordinary `I(n, ell, p)` (no `fewExcept`)
    /// closes the remaining steps (keeps Lean certificates tiny in hybrid mode!).
    pub hybrid_auto: bool,
    /// When `true`, emit `OP_TIGHT_ORBIT = 10` (`LiftCert::TightOrbit`) whenever `v mod p` lies in
    /// the signed unit-orbit of `(1..=n)` (for `TightOrbitLrc1.verifyTightLrc1`, `p ≤ 1025`).
    pub tight_only: bool,
    pub threads: usize,
}

fn lift_step_cert(
    ctx: &ChainContext,
    step_idx: usize,
    v: &[u32],
    hybrid_auto: bool,
    tight_only: bool,
) -> Option<LiftCert> {
    if tight_only && is_tight_orbit_mod_p(v, ctx.ct.p) {
        return Some(LiftCert::TightOrbit);
    }
    let lvl = &ctx.levels[step_idx];
    // 1. Check witness at current level (instant leaf!)
    if let Some(t) = lvl.find_witness(v) {
        return Some(LiftCert::Witness(t));
    }
    // 2. Check GCD or fewExcept at current level (weighted shift must NEVER be used in certs)
    if let Some((is_few, skip, d)) = lvl.check_div_obstruction(v, ctx.use_ext, false) {
        return Some(if is_few {
            LiftCert::FewExcept(d)
        } else {
            LiftCert::GcdFail {
                skip: skip as u32,
                d,
            }
        });
    }
    if step_idx >= ctx.steps.len() {
        return None; // Surviving improper tuple!
    }

    // Optional hybrid delegation: if ordinary `isImproper` (no `fewExcept`) closes the remaining chain,
    // emit a 1-node `.liftAuto`!
    if hybrid_auto {
        let mut v_arr = [0u32; MAX_N];
        for (i, &x) in v.iter().enumerate() {
            v_arr[i] = x;
        }
        let mut u_buf = [0u32; MAX_N];
        let mut ls = LocalStats::default();
        let stop = AtomicBool::new(false);
        // Check with `use_ext = false` so `CoverChecker.fastLiftChain` is guaranteed to pass!
        let ctx_no_ext_ok = lift_step_search_no_ext(ctx, step_idx, &v_arr, &mut u_buf, &mut ls, &stop);
        if ctx_no_ext_ok {
            let rem_steps: Vec<(u32, bool)> = ctx.steps[step_idx..]
                .iter()
                .zip(ctx.fix0[step_idx..].iter())
                .map(|(&c, &f)| (c, f))
                .collect();
            return Some(LiftCert::LiftAuto(rem_steps));
        }
    }

    // Explicit `liftSplit` matching `CertChecker.fiberLiftsAux` exact lexicographic order
    let c = ctx.steps[step_idx];
    let fix0 = ctx.fix0[step_idx];
    let q_old = lvl.q;
    let mut children = Vec::new();
    let mut cur = vec![0u32; v.len()];

    fn gen_children(
        ctx: &ChainContext,
        step_idx: usize,
        v: &[u32],
        c: u32,
        q_old: u32,
        fix0: bool,
        coord: usize,
        cur: &mut [u32],
        hybrid_auto: bool,
        tight_only: bool,
        out: &mut Vec<LiftCert>,
    ) -> bool {
        if coord == v.len() {
            match lift_step_cert(ctx, step_idx + 1, cur, hybrid_auto, tight_only) {
                Some(sub) => {
                    out.push(sub);
                    true
                }
                None => false,
            }
        } else if coord == 0 && fix0 {
            cur[0] = v[0];
            gen_children(ctx, step_idx, v, c, q_old, fix0, 1, cur, hybrid_auto, tight_only, out)
        } else {
            for a in 0..c {
                cur[coord] = v[coord] + a * q_old;
                if !gen_children(
                    ctx,
                    step_idx,
                    v,
                    c,
                    q_old,
                    fix0,
                    coord + 1,
                    cur,
                    hybrid_auto,
                    tight_only,
                    out,
                ) {
                    return false;
                }
            }
            true
        }
    }

    if !gen_children(
        ctx,
        step_idx,
        v,
        c,
        q_old,
        fix0,
        0,
        &mut cur,
        hybrid_auto,
        tight_only,
        &mut children,
    ) {
        return None;
    }

    Some(LiftCert::LiftSplit { c, fix0, children })
}

/// Fast non-ext lift check (identical to `lift_step_search` with `use_ext = false`)
/// used to decide whether `.liftAuto` is valid in hybrid cert mode.
fn lift_step_search_no_ext(
    ctx: &ChainContext,
    step_idx: usize,
    v_parent: &[u32; MAX_N],
    u_buf: &mut [u32; MAX_N],
    stats: &mut LocalStats,
    stop: &AtomicBool,
) -> bool {
    let n = ctx.ct.n;
    let c = ctx.steps[step_idx];
    let fix0 = ctx.fix0[step_idx];
    let q_old = ctx.levels[step_idx].q;
    let lvl = &ctx.levels[step_idx + 1];
    let is_last_step = step_idx + 1 == ctx.steps.len();

    #[allow(clippy::too_many_arguments)]
    fn coord_rec(
        ctx: &ChainContext,
        step_idx: usize,
        lvl: &LevelTables,
        c: u32,
        q_old: u32,
        is_last_step: bool,
        coord: usize,
        v_parent: &[u32; MAX_N],
        u_buf: &mut [u32; MAX_N],
        m0: u64,
        m1: u64,
        m2: u64,
        m3: u64,
        suf: &[[u64; 4]; MAX_N + 1],
        stats: &mut LocalStats,
        stop: &AtomicBool,
    ) -> bool {
        let n = ctx.ct.n;
        let base = v_parent[coord];
        if LIFT_PRUNE.load(Ordering::Relaxed) {
            let sf = &suf[coord];
            if ((m0 & sf[0]) | (m1 & sf[1]) | (m2 & sf[2]) | (m3 & sf[3])) != 0 {
                stats.lift_prunes += 1;
                return true;
            }
        }
        if coord + 1 == n {
            let any_hot = (m0 | m1 | m2 | m3) != 0;
            for a in 0..c {
                let ui = base + a * q_old;
                u_buf[coord] = ui;
                if any_hot {
                    let g = unsafe { *lvl.good4.get_unchecked(ui as usize) };
                    if ((m0 & g[0]) | (m1 & g[1]) | (m2 & g[2]) | (m3 & g[3])) != 0 {
                        continue;
                    }
                }
                if lvl.check_div_obstruction(&u_buf[..n], false, false).is_some() {
                    continue;
                }
                if lvl.n_chunks > 4 && lvl.find_witness_from_chunk(&u_buf[..n], 4).is_some() {
                    continue;
                }
                if is_last_step {
                    stop.store(true, Ordering::Relaxed);
                    return false;
                } else {
                    let next_parent = *u_buf;
                    let mut child_buf = [0u32; MAX_N];
                    if !lift_step_search_no_ext(ctx, step_idx + 1, &next_parent, &mut child_buf, stats, stop) {
                        return false;
                    }
                }
            }
            return true;
        }
        for a in 0..c {
            if stop.load(Ordering::Relaxed) {
                return false;
            }
            let ui = base + a * q_old;
            u_buf[coord] = ui;
            let g = unsafe { *lvl.good4.get_unchecked(ui as usize) };
            if !coord_rec(
                ctx,
                step_idx,
                lvl,
                c,
                q_old,
                is_last_step,
                coord + 1,
                v_parent,
                u_buf,
                m0 & g[0],
                m1 & g[1],
                m2 & g[2],
                m3 & g[3],
                suf,
                stats,
                stop,
            ) {
                return false;
            }
        }
        true
    }

    let suf = lift_suffix_masks(n, c, q_old, v_parent, lvl);
    if fix0 {
        let ui = v_parent[0];
        u_buf[0] = ui;
        let g = unsafe { *lvl.good4.get_unchecked(ui as usize) };
        coord_rec(ctx, step_idx, lvl, c, q_old, is_last_step, 1, v_parent, u_buf, g[0], g[1], g[2], g[3], &suf, stats, stop)
    } else {
        coord_rec(ctx, step_idx, lvl, c, q_old, is_last_step, 0, v_parent, u_buf, u64::MAX, u64::MAX, u64::MAX, u64::MAX, &suf, stats, stop)
    }
}

fn cover_cert_rec(
    ctx: &ChainContext,
    rem: usize,
    covered: BitSet,
    forb: BitSet,
    acc: &mut [u32; MAX_N],
    depth: usize,
    hybrid_auto: bool,
    tight_only: bool,
    stop: &AtomicBool,
) -> Option<CoverCert> {
    if stop.load(Ordering::Relaxed) {
        return None;
    }
    let ct = &ctx.ct;
    if rem == 0 {
        if let Some(t) = ct.full.first_diff(&covered, ct.nw) {
            return Some(CoverCert::Uncov(t as u32));
        }
        let lc = lift_step_cert(ctx, 0, &acc[..ct.n], hybrid_auto, tight_only)?;
        return Some(CoverCert::Lift(lc));
    }

    match pick_mrv_time(ct, &covered, &forb) {
        Some((t, _deg)) => {
            let mut cur_forb = forb;
            let mut children = Vec::new();
            for &v16 in &ct.coverers[t] {
                let v = v16 as usize;
                if cur_forb.test(v) {
                    continue;
                }
                let next_cov = covered.or(&ct.masks[v], ct.nw);
                acc[depth] = v as u32;
                let sub = cover_cert_rec(
                    ctx,
                    rem - 1,
                    next_cov,
                    cur_forb,
                    acc,
                    depth + 1,
                    hybrid_auto,
                    tight_only,
                    stop,
                )?;
                children.push(sub);
                cur_forb.set(v);
            }
            Some(CoverCert::Split {
                t: t as u32,
                children,
            })
        }
        None => {
            let mut cur_forb = forb;
            let mut children = Vec::new();
            for v in 1..=ct.half {
                if cur_forb.test(v) {
                    continue;
                }
                acc[depth] = v as u32;
                let sub = cover_cert_rec(
                    ctx,
                    rem - 1,
                    covered,
                    cur_forb,
                    acc,
                    depth + 1,
                    hybrid_auto,
                    tight_only,
                    stop,
                )?;
                children.push(sub);
                cur_forb.set(v);
            }
            Some(CoverCert::Extend(children))
        }
    }
}

/// Public canonical unit/sign/perm orbit key of `v` modulo `q`.
#[allow(dead_code)]
pub fn canonical_orbit_key_pub(v: &[u32], q: u32) -> Vec<u32> {
    canonical_orbit_key(v, q)
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = b;
        b = a % b;
        a = t;
    }
    a
}

fn mod_inv_u64(a: u64, m: u64) -> Option<u64> {
    let (mut t, mut new_t) = (0i128, 1i128);
    let (mut r, mut new_r) = (m as i128, (a % m) as i128);
    while new_r != 0 {
        let q = r / new_r;
        let tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        let tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    if r != 1 {
        return None;
    }
    if t < 0 {
        t += m as i128;
    }
    Some(t as u64)
}

/// True iff `v mod p` lies in the signed unit-orbit of `(1, 2, ..., n)` modulo `p` (Idea B tight orbit).
pub fn is_tight_orbit_mod_p(v: &[u32], p: u32) -> bool {
    let tight: Vec<u32> = (1..=(v.len() as u32)).collect();
    canonical_orbit_key(v, p) == canonical_orbit_key(&tight, p)
}

/// `k = 20` (`n = 19`) secondary tight base `u* = (1..17, 19, 36)` from `CompositeTightBase`.
pub const U19_TIGHT_BASE: [u64; 19] = [
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 36,
];

/// `k = 14` (`n = 13`) secondary tight base `U13* = (1..11, 13, 24)`.
pub const U13_TIGHT_BASE: [u64; 13] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 24];

/// True iff `v mod q` lies in the signed unit-orbit of `base` (assumed to contain `1`) modulo `q`.
fn is_lift_of_base_mod_q(v: &[u32], q: u64, base: &[u64]) -> bool {
    let n = v.len();
    if n != base.len() {
        return false;
    }
    if n == 0 {
        return true;
    }
    if q <= 1 {
        return false;
    }
    let mut target: Vec<u64> = base
        .iter()
        .map(|&x| {
            let r = x % q;
            r.min(q - r)
        })
        .collect();
    target.sort_unstable();

    let mut cand = Vec::with_capacity(n);
    for &vj in v {
        let c = (vj as u64) % q;
        if gcd_u64(c, q) != 1 {
            continue;
        }
        let Some(inv) = mod_inv_u64(c, q) else {
            continue;
        };
        cand.clear();
        for &vi in v {
            let r = (((vi as u128) * (inv as u128)) % (q as u128)) as u64;
            cand.push(r.min(q - r));
        }
        cand.sort_unstable();
        if cand == target {
            return true;
        }
    }
    false
}

/// True iff `v mod q` lies in the signed unit-orbit of `(1, 2, ..., n)` modulo `q = ell * p`
/// (i.e. there exists `c` coprime to `q` such that `{v_i mod q} == {±c·1, ±c·2, ..., ±c·n} mod q`).
pub fn is_tight_lift_mod_q(v: &[u32], q: u64) -> bool {
    let target: Vec<u64> = (1..=(v.len() as u64)).collect();
    is_lift_of_base_mod_q(v, q, &target)
}

/// True iff `v mod q` (`v.len() == 19`) lies in the signed unit-orbit of `u* = (1..17, 19, 36)`.
pub fn is_tight_variant_u19_mod_q(v: &[u32], q: u64) -> bool {
    v.len() == 19 && is_lift_of_base_mod_q(v, q, &U19_TIGHT_BASE)
}

/// True iff `v mod q` (`v.len() == 13`) lies in the signed unit-orbit of `U13* = (1..11, 13, 24)`.
pub fn is_tight_variant_u13_mod_q(v: &[u32], q: u64) -> bool {
    v.len() == 13 && is_lift_of_base_mod_q(v, q, &U13_TIGHT_BASE)
}

/// General exact witness-MRV domain partitioning (`LR_DOM_LIFT=1`, default) for prime step `c` (`5 <= c <= 7`,
/// `c ∤ q_old`). Uses canonical `first_nz` mod-`c` unit symmetry and `few_except_max_e(n, c)` (or `1` when
/// `--no-ext`). Returns `Ok(true)` iff all `c^n` lifts of `v_parent` are closed, `Ok(false)` if a survivor
/// was found and pushed to `stats.survivors`, or `Err(())` if stopped/timed out.
#[allow(clippy::too_many_arguments)]
fn dom_dfs_prime_lift(
    ctx: &ChainContext,
    lvl: &LevelTables,
    c: u32,
    q_old: u32,
    v_parent: &[u32],
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> Result<bool, ()> {
    let n = ctx.ct.n;
    debug_assert_eq!(v_parent.len(), n);
    debug_assert!(c >= 5 && c <= 8 && crate::math::is_prime(c) && !q_old.is_multiple_of(c));

    let q = lvl.q;
    let half_q = q / 2;
    let eff_max_e: usize = if ctx.use_ext {
        crate::math::few_except_max_e(n as u32, c).max(1) as usize
    } else {
        1
    };

    let mut vp = [0u32; MAX_N];
    let mut div_mask = [0u8; MAX_N];
    let mut one_mask = [0u8; MAX_N];
    for i in 0..n {
        vp[i] = v_parent[i] % q_old;
        for a in 0..c {
            let rem = (vp[i] + a * q_old) % c;
            if rem == 0 {
                div_mask[i] |= 1u8 << a;
            }
            if rem == 1 {
                one_mask[i] |= 1u8 << a;
            }
        }
    }

    // Build up to 512 witness times covering both pure `k * p` grid times and evenly spaced times across `1..=half_q`.
    let mut ts: Vec<u32> = Vec::with_capacity(512);
    let max_kp = (lvl.ell / 2).min(512);
    for k in 1..=max_kp {
        let t = k * ctx.ct.p;
        if t >= 1 && t <= half_q {
            ts.push(t);
        }
    }
    let step = (half_q / 450).max(1);
    let mut t = 1u32;
    while t <= half_q && ts.len() < 512 {
        if !t.is_multiple_of(ctx.ct.p) || (t / ctx.ct.p) > max_kp {
            ts.push(t);
        }
        t += step;
    }

    let num_t = ts.len();
    let mut good_masks = Vec::with_capacity(num_t);
    for &wt in &ts {
        let mut row = [0u8; MAX_N];
        for i in 0..n {
            let mut m = 0u8;
            for a in 0..c {
                let ui = vp[i] + a * q_old;
                if crate::math::gap_holds(n as u32, wt, q, ui) {
                    m |= 1u8 << a;
                }
            }
            row[i] = m;
        }
        good_masks.push(row);
    }

    #[allow(clippy::too_many_arguments)]
    fn dom_rec(
        ctx: &ChainContext,
        lvl: &LevelTables,
        n: usize,
        q_old: u32,
        eff_max_e: usize,
        vp: &[u32; MAX_N],
        div_mask: &[u8; MAX_N],
        good_masks: &[[u8; MAX_N]],
        dom: [u8; MAX_N],
        active_start: usize,
        active_end: usize,
        pool: &mut Vec<u16>,
        stats: &mut LocalStats,
        stop: &AtomicBool,
        max_surv: usize,
        deadline: Option<Instant>,
    ) -> Result<bool, ()> {
        stats.lift_checks += 1;
        if (stats.lift_checks & 0x3FFF) == 0 {
            if stop.load(Ordering::Relaxed) {
                return Err(());
            }
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    stop.store(true, Ordering::Relaxed);
                    return Err(());
                }
            }
        }

        let mut can_non_div = 0usize;
        let mut all_singletons = true;
        for i in 0..n {
            let d = dom[i];
            if d == 0 {
                return Ok(true);
            }
            if (d & !div_mask[i]) != 0 {
                can_non_div += 1;
            }
            if d.count_ones() > 1 {
                all_singletons = false;
            }
        }
        if can_non_div <= eff_max_e {
            if can_non_div <= 1 {
                stats.gcd_hits += 1;
            } else {
                stats.few_except_hits += 1;
            }
            return Ok(true);
        }

        if all_singletons {
            let mut u = [0u32; MAX_N];
            let mut g4 = [u64::MAX; 4];
            for i in 0..n {
                let a = dom[i].trailing_zeros();
                let ui = vp[i] + a * q_old;
                u[i] = ui;
                let g = unsafe { *lvl.good4.get_unchecked(ui as usize) };
                g4[0] &= g[0];
                g4[1] &= g[1];
                g4[2] &= g[2];
                g4[3] &= g[3];
            }
            if (g4[0] | g4[1] | g4[2] | g4[3]) != 0 {
                stats.fast_witness_hits += 1;
                return Ok(true);
            }
            if let Some((is_few, _, _)) = lvl.check_div_obstruction(&u[..n], ctx.use_ext, ctx.use_wshift) {
                if is_few {
                    stats.few_except_hits += 1;
                } else {
                    stats.gcd_hits += 1;
                }
                return Ok(true);
            }
            if lvl.n_chunks > 4 && lvl.find_witness_from_chunk(&u[..n], 4).is_some() {
                stats.full_witness_hits += 1;
                return Ok(true);
            }
            stats.survivors.push(u[..n].to_vec());
            if max_surv == 1 || stats.survivors.len() >= max_surv {
                stop.store(true, Ordering::Relaxed);
            }
            return Ok(false);
        }

        let next_start = pool.len();
        let mut best_ti = usize::MAX;
        let mut best_kbad = usize::MAX;
        let mut best_bbits = usize::MAX;
        for idx in active_start..active_end {
            let ti = pool[idx] as usize;
            let row = &good_masks[ti];
            let mut dead = false;
            let mut kbad = 0usize;
            let mut bbits = 0usize;
            for i in 0..n {
                let d = dom[i];
                let g = row[i];
                if (d & g) == 0 {
                    dead = true;
                    break;
                }
                let bad = d & !g;
                if bad != 0 {
                    kbad += 1;
                    bbits += bad.count_ones() as usize;
                }
            }
            if dead {
                continue;
            }
            if kbad == 0 {
                pool.truncate(next_start);
                stats.fast_witness_hits += 1;
                return Ok(true);
            }
            pool.push(ti as u16);
            if (kbad, bbits) < (best_kbad, best_bbits) {
                best_kbad = kbad;
                best_bbits = bbits;
                best_ti = ti;
            }
        }
        let next_end = pool.len();

        if best_ti != usize::MAX {
            let row = &good_masks[best_ti];
            let mut cur_dom = dom;
            for i in 0..n {
                let bad = cur_dom[i] & !row[i];
                if bad != 0 {
                    let mut child = cur_dom;
                    child[i] = bad;
                    if !dom_rec(
                        ctx,
                        lvl,
                        n,
                        q_old,
                        eff_max_e,
                        vp,
                        div_mask,
                        good_masks,
                        child,
                        next_start,
                        next_end,
                        pool,
                        stats,
                        stop,
                        max_surv,
                        deadline,
                    )? {
                        pool.truncate(next_start);
                        return Ok(false);
                    }
                    cur_dom[i] &= row[i];
                    if cur_dom[i] == 0 {
                        pool.truncate(next_start);
                        return Ok(true);
                    }
                }
            }
            pool.truncate(next_start);
            stats.fast_witness_hits += 1;
            return Ok(true);
        }

        pool.truncate(next_start);
        // Fallback when all precomputed witness times died on this box: branch on smallest multi-value coordinate
        let mut pick_i = 0usize;
        let mut pick_cnt = 10u32;
        for i in 0..n {
            let cnt = dom[i].count_ones();
            if cnt > 1 && cnt < pick_cnt {
                pick_cnt = cnt;
                pick_i = i;
            }
        }
        let mut bits = dom[pick_i];
        while bits != 0 {
            let a = bits.trailing_zeros();
            bits &= bits - 1;
            let mut child = dom;
            child[pick_i] = 1u8 << a;
            if !dom_rec(
                ctx,
                lvl,
                n,
                q_old,
                eff_max_e,
                vp,
                div_mask,
                good_masks,
                child,
                next_start,
                next_start,
                pool,
                stats,
                stop,
                max_surv,
                deadline,
            )? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    let full_mask = ((1u16 << c) - 1) as u8;
    let mut pool: Vec<u16> = Vec::with_capacity(num_t * 16);
    for ti in 0..num_t {
        pool.push(ti as u16);
    }
    for fnz in 0..n.saturating_sub(eff_max_e) {
        let mut dom = [full_mask; MAX_N];
        for j in 0..fnz {
            dom[j] = div_mask[j];
        }
        dom[fnz] = one_mask[fnz];
        if !dom_rec(
            ctx,
            lvl,
            n,
            q_old,
            eff_max_e,
            &vp,
            &div_mask,
            &good_masks,
            dom,
            0,
            num_t,
            &mut pool,
            stats,
            stop,
            max_surv,
            deadline,
        )? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// True iff `v mod q` lies in either the standard tight orbit or (when `n == 19`) the `u*` tight variant orbit.
#[allow(dead_code)]
pub fn is_tight_lift_or_u19_mod_q(v: &[u32], q: u64) -> bool {
    is_tight_lift_mod_q(v, q) || is_tight_variant_u19_mod_q(v, q)
}

/// Targeted `x5` closure check (`LR_U19_LIFT5=1`) when a `u* = (1..17, 19, 36)` orbit survivor
/// reaches the end of an `ell`-chain where `5 ∤ ell`. Returns `true` iff every `5^19` lift mod `5*ell*p`
/// has a witness or `ext` divisibility obstruction, using exact witness-MRV domain partitioning.
fn check_u19_lift5_closes(
    ctx: &ChainContext,
    v_parent: &[u32],
    stats: &mut LocalStats,
    stop: &AtomicBool,
    deadline: Option<Instant>,
) -> bool {
    let _ = v_parent;
    if ctx.ct.n != 19 || v_parent.len() != 19 || ctx.ell.is_multiple_of(5) {
        return false;
    }
    if let Some(&cached) = ctx.u19_lift5_closed.get() {
        return cached;
    }

    let lvl5 = ctx
        .u19_lvl5_cache
        .get_or_init(|| LevelTables::new(19, 5 * ctx.ell, ctx.ct.p));
    let q_old = ctx.levels.last().map(|l| l.q).unwrap_or(ctx.ct.p);
    let q5 = lvl5.q;

    let mut vp = [0u32; 19];
    let mut div5_mask = [0u8; 19];
    for (i, &b) in U19_TIGHT_BASE.iter().enumerate() {
        vp[i] = (b % (q_old as u64)) as u32;
        for a in 0..5u32 {
            if (vp[i] + a * q_old).is_multiple_of(5) {
                div5_mask[i] |= 1u8 << a;
            }
        }
    }

    let num_t = lvl5.witness_times.len().min(512);
    let mut good_masks = Vec::with_capacity(num_t);
    for &t in &lvl5.witness_times[..num_t] {
        let mut row = [0u8; 19];
        for i in 0..19usize {
            let mut m = 0u8;
            for a in 0..5u32 {
                let ui = vp[i] + a * q_old;
                if crate::math::gap_holds(19, t, q5, ui) {
                    m |= 1u8 << a;
                }
            }
            row[i] = m;
        }
        good_masks.push(row);
    }

    #[allow(clippy::too_many_arguments)]
    fn dom_dfs(
        ctx: &ChainContext,
        lvl5: &LevelTables,
        q_old: u32,
        vp: &[u32; 19],
        div5_mask: &[u8; 19],
        good_masks: &[[u8; 19]],
        dom: [u8; 19],
        stats: &mut LocalStats,
        stop: &AtomicBool,
        deadline: Option<Instant>,
    ) -> Result<bool, bool> {
        stats.lift_checks += 1;
        if (stats.lift_checks & 0x3FFF) == 0 {
            if stop.load(Ordering::Relaxed) {
                return Err(false);
            }
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    stop.store(true, Ordering::Relaxed);
                    return Err(false);
                }
            }
        }

        // `fewExcept(19, 5)` kills any lift with `<= 4` coordinates non-divisible by 5.
        let mut can_non_div5 = 0usize;
        let mut all_singletons = true;
        for i in 0..19usize {
            let d = dom[i];
            if d == 0 {
                return Ok(true);
            }
            if (d & !div5_mask[i]) != 0 {
                can_non_div5 += 1;
            }
            if d.count_ones() > 1 {
                all_singletons = false;
            }
        }
        if can_non_div5 <= 4 {
            stats.few_except_hits += 1;
            return Ok(true);
        }

        if all_singletons {
            let mut u = [0u32; 19];
            for i in 0..19usize {
                let a = dom[i].trailing_zeros();
                u[i] = vp[i] + a * q_old;
            }
            if let Some((is_few, _, _)) = lvl5.check_div_obstruction(&u, true, ctx.use_wshift) {
                if is_few {
                    stats.few_except_hits += 1;
                } else {
                    stats.gcd_hits += 1;
                }
                return Ok(true);
            }
            if lvl5.find_witness(&u).is_some() {
                stats.full_witness_hits += 1;
                return Ok(true);
            }
            return Ok(false);
        }

        // Scan precomputed witness times for either universal witness or min-bad-coords split
        let mut best_ti = usize::MAX;
        let mut best_kbad = usize::MAX;
        let mut best_bad_bits = usize::MAX;
        for (ti, row) in good_masks.iter().enumerate() {
            let mut dead = false;
            let mut kbad = 0usize;
            let mut bad_bits = 0usize;
            for i in 0..19usize {
                let d = dom[i];
                let g = row[i];
                if (d & g) == 0 {
                    dead = true;
                    break;
                }
                let bad = d & !g;
                if bad != 0 {
                    kbad += 1;
                    bad_bits += bad.count_ones() as usize;
                    if kbad > best_kbad {
                        break;
                    }
                }
            }
            if dead {
                continue;
            }
            if kbad == 0 {
                stats.fast_witness_hits += 1;
                return Ok(true);
            }
            if (kbad, bad_bits) < (best_kbad, best_bad_bits) {
                best_kbad = kbad;
                best_bad_bits = bad_bits;
                best_ti = ti;
                if kbad == 1 && bad_bits == 1 {
                    break;
                }
            }
        }

        if best_ti != usize::MAX {
            let row = &good_masks[best_ti];
            let mut cur_dom = dom;
            for i in 0..19usize {
                let bad = cur_dom[i] & !row[i];
                if bad != 0 {
                    let mut child = cur_dom;
                    child[i] = bad;
                    match dom_dfs(
                        ctx,
                        lvl5,
                        q_old,
                        vp,
                        div5_mask,
                        good_masks,
                        child,
                        stats,
                        stop,
                        deadline,
                    )? {
                        true => {}
                        false => return Ok(false),
                    }
                    cur_dom[i] &= row[i];
                    if cur_dom[i] == 0 {
                        return Ok(true);
                    }
                }
            }
            // Note: remaining tuples have `cur_dom[i] ⊆ row[i]` for all `i`, so time `best_ti` closes all of them.
            stats.fast_witness_hits += 1;
            return Ok(true);
        }

        // Fallback if all precomputed times died on this box: branch on smallest multi-value coordinate
        let mut pick_i = 0usize;
        let mut pick_cnt = 10u32;
        for i in 0..19usize {
            let c = dom[i].count_ones();
            if c > 1 && c < pick_cnt {
                pick_cnt = c;
                pick_i = i;
            }
        }
        let mut bits = dom[pick_i];
        while bits != 0 {
            let a = bits.trailing_zeros();
            bits &= bits - 1;
            let mut child = dom;
            child[pick_i] = 1u8 << a;
            if !dom_dfs(
                ctx,
                lvl5,
                q_old,
                vp,
                div5_mask,
                good_masks,
                child,
                stats,
                stop,
                deadline,
            )? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    match dom_dfs(
        ctx,
        lvl5,
        q_old,
        &vp,
        &div5_mask,
        &good_masks,
        [0b11111u8; 19],
        stats,
        stop,
        deadline,
    ) {
        Ok(closed) => {
            let _ = ctx.u19_lift5_closed.set(closed);
            closed
        }
        Err(_) => false,
    }
}

/// Reusable single-leaf lift evaluator for `knuth::run_lift` (`klift`).
pub struct LiftEvaluator {
    ctx: ChainContext,
    tight_key: Vec<u32>,
}

#[allow(dead_code)]
pub struct LeafLiftStats {
    pub canonical: bool,
    pub lifts: u64,
    pub lift_prunes: u64,
    pub survivors: usize,
    pub non_tight: usize,
    pub elapsed_ns: u64,
}

impl LiftEvaluator {
    pub fn new(n: usize, p: u32, steps: &[u32], use_ext: bool, orderly_lvl: u32, orderly_leaf: bool) -> Self {
        let ctx = ChainContext::new_with_opts(
            n,
            p,
            steps,
            use_ext,
            SolverOpts {
                orderly_lvl: Some(orderly_lvl),
                orderly_leaf: Some(orderly_leaf),
                ..SolverOpts::default()
            },
        );
        let tight: Vec<u32> = (1..=(n as u32)).collect();
        let tight_key = canonical_orbit_key(&tight, p);
        Self { ctx, tight_key }
    }

    pub fn ell(&self) -> u32 {
        self.ctx.ell
    }

    pub fn ell_fix(&self) -> u32 {
        self.ctx.ell_fix
    }

    pub fn eval_leaf(&self, acc: &[u32; MAX_N], max_surv: usize) -> LeafLiftStats {
        let t0 = Instant::now();
        let mut ls = LocalStats::default();
        let stop = AtomicBool::new(false);
        check_level1_tuple(&self.ctx, acc, &mut ls, &stop, max_surv, None);
        let elapsed_ns = t0.elapsed().as_nanos() as u64;
        let canonical = ls.leaf_dups == 0;
        let p = self.ctx.ct.p;
        let non_tight = ls
            .survivors
            .iter()
            .filter(|v| canonical_orbit_key(v, p) != self.tight_key)
            .count();
        LeafLiftStats {
            canonical,
            lifts: ls.lift_checks,
            lift_prunes: ls.lift_prunes,
            survivors: ls.survivors.len(),
            non_tight,
            elapsed_ns,
        }
    }
}

/// Generate a complete verified `CoverCert` in parallel across top-level branches.
/// Always forces `orderly = 0`, `wshift = false`, and `lpcut = 0` so Lean certificates keep sound `LRC1` semantics.
pub fn generate_cert(cfg: &CertGenConfig) -> Option<(u32, u32, CoverCert)> {
    let ctx = ChainContext::new_with_opts(
        cfg.n,
        cfg.p,
        &cfg.steps,
        cfg.use_ext,
        SolverOpts {
            orderly_lvl: Some(0),
            orderly_leaf: Some(false),
            shard: None,
            wshift: Some(false),
            lpcut: Some(0),
            lpcut_max: Some(0),
            lpwarm: Some(false),
            lprcf: Some(false),
            lpactive: Some(false),
            lpcuts: Some(0),
            branch_mode: Some(0),
            wgain_mode: Some(0),
            wgain_min_rem: Some(3),
            unit_prop: Some(false),
            clique_mode: Some(0),
            hw_mode: Some(0),
            gpu_mode: Some(0),
            gpu_rem: Some(0),
            gpu_cpu_steal: Some(0),
            u19_lift5: Some(false),
            dom_lift: Some(false),
        },
    );
    let ct = &ctx.ct;
    let stop = AtomicBool::new(false);

    if cfg.n <= 2 || cfg.threads <= 1 {
        let mut acc = [0u32; MAX_N];
        acc[0] = 1;
        let cert = cover_cert_rec(
            &ctx,
            cfg.n - 1,
            ct.masks[1],
            BitSet::ZERO,
            &mut acc,
            1,
            cfg.hybrid_auto,
            cfg.tight_only,
            &stop,
        )?;
        return Some((ctx.ell, ctx.ell_fix, cert));
    }

    // Parallelize across root's immediate children (exact deterministic ordering preserved!)
    let root_cov = ct.masks[1];
    let (is_split, root_t, cands): (bool, usize, Vec<usize>) =
        match pick_mrv_time(ct, &root_cov, &BitSet::ZERO) {
            Some((t, _)) => (
                true,
                t,
                ct.coverers[t].iter().map(|&v| v as usize).collect(),
            ),
            None => (false, 0, (1..=ct.half).collect()),
        };

    // Precompute `(v, cur_forb)` for every root child in exact progressive-forbidding order
    let mut tasks = Vec::with_capacity(cands.len());
    let mut cur_forb = BitSet::ZERO;
    for v in cands {
        if cur_forb.test(v) {
            continue;
        }
        tasks.push((v, cur_forb));
        cur_forb.set(v);
    }

    let n_tasks = tasks.len();
    let threads = cfg.threads.min(n_tasks.max(1));
    let next_idx = AtomicUsize::new(0);
    let results: Vec<std::sync::Mutex<Option<CoverCert>>> =
        (0..n_tasks).map(|_| std::sync::Mutex::new(None)).collect();

    std::thread::scope(|s| {
        for _ in 0..threads {
            let ctx_ref = &ctx;
            let tasks_ref = &tasks;
            let next_ref = &next_idx;
            let res_ref = &results;
            let stop_ref = &stop;
            let hybrid = cfg.hybrid_auto;
            let tight = cfg.tight_only;
            let n = cfg.n;
            s.spawn(move || {
                while !stop_ref.load(Ordering::Relaxed) {
                    let i = next_ref.fetch_add(1, Ordering::Relaxed);
                    if i >= tasks_ref.len() {
                        break;
                    }
                    let (v, forb_i) = tasks_ref[i];
                    let mut acc = [0u32; MAX_N];
                    acc[0] = 1;
                    acc[1] = v as u32;
                    let next_cov = ctx_ref.ct.masks[1].or(&ctx_ref.ct.masks[v], ctx_ref.ct.nw);
                    match cover_cert_rec(ctx_ref, n - 2, next_cov, forb_i, &mut acc, 2, hybrid, tight, stop_ref)
                    {
                        Some(sub) => {
                            *res_ref[i].lock().unwrap() = Some(sub);
                        }
                        None => {
                            stop_ref.store(true, Ordering::Relaxed);
                            break;
                        }
                    }
                }
            });
        }
    });

    if stop.load(Ordering::Relaxed) {
        return None;
    }

    let mut children = Vec::with_capacity(n_tasks);
    for r in results {
        children.push(r.into_inner().unwrap()?);
    }

    let root = if is_split {
        CoverCert::Split {
            t: root_t as u32,
            children,
        }
    } else {
        CoverCert::Extend(children)
    };
    Some((ctx.ell, ctx.ell_fix, root))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_inv_f64_exact_parity() {
        assert_eq!(INV_F64[0], 0.0);
        for i in 1..=640 {
            assert_eq!(INV_F64[i].to_bits(), (1.0f64 / (i as f64)).to_bits());
        }
    }

    #[test]
    fn test_is_tight_lift_mod_q() {
        let q = 4u64 * 193;
        // c = 17 coprime to 772, mixed signs mod q
        let c = 17u64;
        let v: Vec<u32> = (1u64..=11)
            .map(|i| {
                let x = (c * i) % q;
                if i % 2 == 0 { (q - x) as u32 } else { x as u32 }
            })
            .collect();
        assert!(is_tight_lift_mod_q(&v, q));

        // Non-unit c = 2*17 = 34 (shares factor 2 with q) -> not in unit orbit
        let v_nonunit: Vec<u32> = (1u64..=11).map(|i| ((34 * i) % q) as u32).collect();
        assert!(!is_tight_lift_mod_q(&v_nonunit, q));

        // Perturb one coordinate -> not tight lift
        let mut v_bad = v.clone();
        v_bad[5] = (v_bad[5] + 1) % (q as u32);
        assert!(!is_tight_lift_mod_q(&v_bad, q));

        // n=19 secondary tight base u* = (1..17, 19, 36)
        let q19 = 16u64 * 211;
        let c19 = 29u64;
        let u_star: Vec<u32> = U19_TIGHT_BASE
            .iter()
            .enumerate()
            .map(|(i, &b)| {
                let x = (c19 * b) % q19;
                if i % 3 == 0 { (q19 - x) as u32 } else { x as u32 }
            })
            .collect();
        assert!(!is_tight_lift_mod_q(&u_star, q19));
        assert!(is_tight_variant_u19_mod_q(&u_star, q19));
        assert!(is_tight_lift_or_u19_mod_q(&u_star, q19));
        let mut u_bad = u_star.clone();
        u_bad[18] = (u_bad[18] + 1) % (q19 as u32);
        assert!(!is_tight_lift_or_u19_mod_q(&u_bad, q19));
    }

    #[test]
    fn test_u19_lift5_closes_u_star() {
        let ctx = ChainContext::new_with_opts(
            19,
            211,
            &[2, 2],
            true,
            SolverOpts {
                u19_lift5: Some(true),
                ..SolverOpts::default()
            },
        );
        let q = ctx.levels.last().unwrap().q as u64;
        assert_eq!(q, 4 * 211);
        let c = 17u64;
        let u_star_rot: Vec<u32> = U19_TIGHT_BASE
            .iter()
            .enumerate()
            .map(|(i, &b)| {
                let x = (c * b) % q;
                if i % 2 == 0 { (q - x) as u32 } else { x as u32 }
            })
            .collect();
        assert!(is_tight_variant_u19_mod_q(&u_star_rot, q));
        let mut stats = LocalStats::default();
        let stop = AtomicBool::new(false);
        assert!(
            check_u19_lift5_closes(&ctx, &u_star_rot, &mut stats, &stop, None),
            "expected targeted x5 lift to close u* orbit mod 4*211"
        );
    }

    #[test]
    fn test_dom_dfs_prime_lift_matches_bruteforce() {
        let cases: &[(usize, u32, &[u32])] = &[
            (4, 17, &[2, 5]),
            (5, 23, &[2, 5]),
            (5, 19, &[2, 7]),
            (6, 29, &[2, 7]),
        ];
        for &(n, p, steps) in cases {
            for &use_ext in &[true, false] {
                let cfg = SolveConfig {
                    n,
                    p,
                    steps: steps.to_vec(),
                    use_ext,
                    threads: 2,
                    max_survivors: 1,
                    timeout: None,
                    split_depth: 2,
                };
                let brute = solve_prime_with_full_opts(
                    &cfg,
                    SolverOpts {
                        orderly_lvl: Some(0),
                        orderly_leaf: Some(false),
                        dom_lift: Some(false),
                        ..SolverOpts::default()
                    },
                );
                let dom = solve_prime_with_full_opts(
                    &cfg,
                    SolverOpts {
                        orderly_lvl: Some(0),
                        orderly_leaf: Some(false),
                        dom_lift: Some(true),
                        ..SolverOpts::default()
                    },
                );
                assert_eq!(
                    dom.empty, brute.empty,
                    "dom_lift mismatch n={n} p={p} steps={steps:?} use_ext={use_ext}"
                );
            }
        }
    }

    #[test]
    fn test_k14_lift7_closes_t13_and_u13() {
        let p = 139u32;
        let ctx = ChainContext::new_with_opts(
            13,
            p,
            &[2, 2, 2, 2, 7],
            true,
            SolverOpts {
                dom_lift: Some(true),
                ..SolverOpts::default()
            },
        );
        let q_old = ctx.levels[4].q;
        assert_eq!(q_old, 16 * p);
        let lvl = &ctx.levels[5];
        assert_eq!(lvl.q, 112 * p);

        let t13: [u32; 13] = std::array::from_fn(|i| ((i as u32) + 1) % q_old);
        let u13: [u32; 13] = std::array::from_fn(|i| (U13_TIGHT_BASE[i] as u32) % q_old);

        let mut stats = LocalStats::default();
        let stop = AtomicBool::new(false);
        assert_eq!(
            dom_dfs_prime_lift(&ctx, lvl, 7, q_old, &t13, &mut stats, &stop, 1, None),
            Ok(true),
            "expected x7 dom_dfs to close T13 mod 112*139"
        );
        assert_eq!(
            dom_dfs_prime_lift(&ctx, lvl, 7, q_old, &u13, &mut stats, &stop, 1, None),
            Ok(true),
            "expected x7 dom_dfs to close U13* mod 112*139"
        );

        let q64 = q_old as u64;
        let c = 17u64;
        let t13_rot: Vec<u32> = (1..=13u64)
            .map(|b| {
                let x = (c * b) % q64;
                if b % 2 == 0 { (q64 - x) as u32 } else { x as u32 }
            })
            .collect();
        let u13_rot: Vec<u32> = U13_TIGHT_BASE
            .iter()
            .enumerate()
            .map(|(i, &b)| {
                let x = (c * b) % q64;
                if i % 2 == 0 { (q64 - x) as u32 } else { x as u32 }
            })
            .collect();
        assert!(is_tight_lift_mod_q(&t13_rot, q64));
        assert!(is_tight_variant_u13_mod_q(&u13_rot, q64));
    }

    #[test]
    fn test_o5_unit_prop_wgain_orbit_equivalence() {
        let cases: &[(usize, u32, &[u32])] = &[
            (6, 31, &[2, 2, 2]),
            (6, 71, &[2, 2]),
            (7, 37, &[2, 2]),
            (7, 71, &[2]),
            (8, 47, &[2, 2]),
            (8, 89, &[2]),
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
            let base = solve_prime_with_full_opts(
                &cfg,
                SolverOpts {
                    orderly_lvl: Some(0),
                    orderly_leaf: Some(false),
                    wgain_mode: Some(0),
                    unit_prop: Some(false),
                    ..SolverOpts::default()
                },
            );
            let q = base.ell * p;
            let orb_base: HashSet<Vec<u32>> = base
                .survivors
                .iter()
                .map(|v| canonical_orbit_key_pub(v, q))
                .collect();

            let configs: &[(&str, SolverOpts)] = &[
                (
                    "O0+unit_prop",
                    SolverOpts {
                        orderly_lvl: Some(0),
                        orderly_leaf: Some(false),
                        wgain_mode: Some(0),
                        unit_prop: Some(true),
                        ..SolverOpts::default()
                    },
                ),
                (
                    "O4+leaf+unit_prop",
                    SolverOpts {
                        orderly_lvl: Some(4),
                        orderly_leaf: Some(true),
                        wgain_mode: Some(0),
                        unit_prop: Some(true),
                        ..SolverOpts::default()
                    },
                ),
                (
                    "O5+leaf",
                    SolverOpts {
                        orderly_lvl: Some(5),
                        orderly_leaf: Some(true),
                        wgain_mode: Some(0),
                        unit_prop: Some(false),
                        ..SolverOpts::default()
                    },
                ),
                (
                    "O5+leaf+unit_prop+wgain3",
                    SolverOpts {
                        orderly_lvl: Some(5),
                        orderly_leaf: Some(true),
                        wgain_mode: Some(3),
                        wgain_min_rem: Some(3),
                        unit_prop: Some(true),
                        ..SolverOpts::default()
                    },
                ),
                (
                    "O5+leaf+unit_prop+wgain3+lpactive",
                    SolverOpts {
                        orderly_lvl: Some(5),
                        orderly_leaf: Some(true),
                        wgain_mode: Some(3),
                        wgain_min_rem: Some(2),
                        unit_prop: Some(true),
                        lpcut: Some(3),
                        lpcut_max: Some(20),
                        lpactive: Some(true),
                        lprcf: Some(true),
                        ..SolverOpts::default()
                    },
                ),
            ];

            for &(label, opts) in configs {
                let st = solve_prime_with_full_opts(&cfg, opts);
                assert_eq!(st.empty, base.empty, "{label}: empty mismatch n={n} p={p}");
                let orb_st: HashSet<Vec<u32>> = st
                    .survivors
                    .iter()
                    .map(|v| canonical_orbit_key_pub(v, q))
                    .collect();
                assert_eq!(
                    orb_st, orb_base,
                    "{label}: orbit mismatch n={n} p={p} steps={steps:?}"
                );
            }
        }
    }

    #[test]
    fn test_metal_gpu_o3_equivalence() {
        let probe_ct = CoverTables::new(7, 43);
        if let Err(err) = crate::metal_gpu::MetalDfsContext::new(&probe_ct) {
            if err.contains("MTLCreateSystemDefaultDevice") {
                return;
            }
            panic!("Metal init failed unexpectedly: {err}");
        }
        for &(n, p, steps) in &[(8usize, 79u32, &[2u32][..]), (9, 101, &[2])] {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 4,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            let q = steps.iter().product::<u32>() * p;
            let base = solve_prime_with_full_opts(
                &cfg,
                SolverOpts {
                    orderly_lvl: Some(4),
                    orderly_leaf: Some(true),
                    wgain_mode: Some(1),
                    hw_mode: Some(2),
                    branch_mode: Some(4),
                    unit_prop: Some(true),
                    gpu_mode: Some(0),
                    ..SolverOpts::default()
                },
            );
            let orb_base: HashSet<Vec<u32>> = base
                .survivors
                .iter()
                .map(|v| canonical_orbit_key_pub(v, q))
                .collect();
            for grem in [5usize, 6usize] {
                let gst = solve_prime_with_full_opts(
                    &cfg,
                    SolverOpts {
                        orderly_lvl: Some(4),
                        orderly_leaf: Some(true),
                        wgain_mode: Some(1),
                        hw_mode: Some(2),
                        branch_mode: Some(4),
                        unit_prop: Some(true),
                        gpu_mode: Some(1),
                        gpu_rem: Some(grem),
                        gpu_cpu_steal: Some(0),
                        ..SolverOpts::default()
                    },
                );
                assert_eq!(gst.empty, base.empty, "o3 gpu empty mismatch n={n} p={p} rem={grem}");
                assert_eq!(
                    gst.level1_covers, base.level1_covers,
                    "o3 gpu l1 mismatch n={n} p={p} rem={grem}"
                );
                let orb_gst: HashSet<Vec<u32>> = gst
                    .survivors
                    .iter()
                    .map(|v| canonical_orbit_key_pub(v, q))
                    .collect();
                assert_eq!(
                    orb_gst, orb_base,
                    "o3 gpu orbit mismatch n={n} p={p} rem={grem}"
                );
            }
        }
    }
}
