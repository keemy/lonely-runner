//! 18-core multithreaded modular sieve solver, CRT splitter, prime surveyor,
//! and verified `CoverCert` / `LiftCert` generator.

use std::collections::{HashSet, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant};

use crate::bitset::{BitSet, SmallBitSet};
use crate::cert::{CoverCert, LiftCert};
use crate::math::{CoverTables, LevelTables, MAX_N, compute_fix0_schedule, gcd};

#[cfg(feature = "cuda")]
unsafe extern "C" {
    fn lr_cuda_prewarm() -> i32;
    fn lr_cuda_sm_major() -> i32;
}

#[cfg(feature = "cuda")]
#[inline]
fn cuda_is_sm120() -> bool {
    unsafe { lr_cuda_sm_major() >= 12 }
}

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
/// Task S7 sbdd4-style weighted-gain `(B)/(E)` pruning (0 = off, 1 = InvDeg, 2 = InvDegSq, 3 = IterDual, 4 = Subgrad, 5 = SubgradCap2; env `LR_WGAIN`).
pub static WGAIN: AtomicUsize = AtomicUsize::new(0);
/// Maximum weighted-gain rounds per node (`0` = auto: 4 for IterDual/Subgrad, 3 for InvDeg; env `LR_WGAIN_ROUNDS`).
pub static WGAIN_ROUNDS: AtomicUsize = AtomicUsize::new(0);
/// Warm-start `wgain` dual weights from parent depth (`0=off, 1=on`, default `1`; env `LR_WGAIN_WARM`).
pub static WGAIN_WARM: AtomicUsize = AtomicUsize::new(1);
/// NEON 4-bit nibble pattern-table (`pattab`) weighted-gain evaluator (`0=off, 1=InvDegSq u16, 2=Silver w0=64, 3=u8 w<=63, 4=split u8/u16 w0=48`, default `2`; env `LR_WGAIN_PATTAB`).
pub static WGAIN_PATTAB: AtomicUsize = AtomicUsize::new(2);
/// Zero-copy 1-round warm child pre-prune via `pattab` before `copy_to_child` (`0=off, 1=on`, default `1`; env `LR_WGAIN_PREPRUNE`).
pub static WGAIN_PREPRUNE: AtomicUsize = AtomicUsize::new(1);
/// Fast stagnation/tier exit inside `wgain_prune_small_pattab` (`0=off, 1=stall>=3, 2=stall>=3+tier`; env `LR_WGAIN_FAST_EXIT`).
pub static WGAIN_FAST_EXIT: AtomicUsize = AtomicUsize::new(0);
/// Second-order weighted pairwise overlap `(lb-1)`-core + tiny `lb`-clique pruning (`0=off, 1=on`; env `LR_OVLCORE`).
pub static OVLCORE: AtomicUsize = AtomicUsize::new(0);
/// Minimum `rem` at which `wgain` runs (default 3; env `LR_WGAIN_MIN_REM`).
pub static WGAIN_MIN_REM: AtomicUsize = AtomicUsize::new(3);
/// Pre-prune at `rem == gpu_rem` on CPU before enqueuing to Metal GPU (`0=off, 1=on`; env `LR_GPU_PREPRUNE`).
pub static GPU_PREPRUNE: AtomicUsize = AtomicUsize::new(0);
/// Metal GPU HW mode override (`usize::MAX` = auto/inherit, `0..=2`; env `LR_GPU_HW`).
pub static GPU_HW: AtomicUsize = AtomicUsize::new(usize::MAX);
/// Metal GPU branch4 override (`usize::MAX` = auto/inherit, `0|1`; env `LR_GPU_BRANCH4`).
pub static GPU_BRANCH4: AtomicUsize = AtomicUsize::new(usize::MAX);
/// Metal GPU unit propagation override (`usize::MAX` = auto/inherit, `0|1`; env `LR_GPU_UNIT_PROP`).
pub static GPU_UNIT_PROP: AtomicUsize = AtomicUsize::new(usize::MAX);
/// Dual-guided MRV tie-breaking + load-descending branching inside `LR_DUALINH` (`0=off, 1=on`; env `LR_DIBRANCH`).
pub static DIBRANCH: AtomicUsize = AtomicUsize::new(0);
/// Metal GPU wgain mode override (`usize::MAX` = inherit `LR_WGAIN`; env `LR_GPU_WGAIN=0..4`).
pub static GPU_WGAIN: AtomicUsize = AtomicUsize::new(usize::MAX);
/// Metal GPU wgain rounds (`0` = auto: 9 for `gpu_wgain >= 3`, 1 for `1..=2`; env `LR_GPU_WGAIN_ROUNDS`).
pub static GPU_WGAIN_ROUNDS: AtomicUsize = AtomicUsize::new(0);
/// Metal GPU wgain min_rem (`0` = inherit `wgain_min_rem`; env `LR_GPU_WGAIN_MIN_REM`).
pub static GPU_WGAIN_MIN_REM: AtomicUsize = AtomicUsize::new(0);
/// Metal/CUDA GPU feature flags bitmask (1=argmax, 2=HW-(E), 4=UP-cascade, 32=tier, 64=casc-warm, 128=O4, 256=stall2, 512=stall3, 1024=warm-stack, 2048=ovlcore, 4096=warm-first, 8192=skip-hw1, 16384=w0-64, 32768=skip-cap-wgain, 65536=step1, 131072=branch4-cpu, 524288=B1-delta, 2097152=B3-defer-UP, 4194304=child0-inh, 8388608=O5, 16777216=fast-adap, 33554432=fast-rem2, 67108864=fast-stall, 134217728=no-s6-algo, 536870912=tail-spill, 1073741824=fast-early-deg; default 1735124037; env `LR_GPU_FLAGS`).
pub static GPU_FLAGS: AtomicUsize = AtomicUsize::new(1_735_124_037);
/// Forced-speed unit propagation (`deg[t] == 1`) in `cover_dfs`: 0 = off, 1 = on, 2 = auto (on when `wgain > 0 || cap >= 2`; env `LR_UNIT_PROP`).
pub static UNIT_PROP: AtomicUsize = AtomicUsize::new(2);
/// Adaptive `LR_ORDERLY=auto` / `LR_ORDERLY_AUTO=1` mode.
pub static ORDERLY_AUTO: AtomicBool = AtomicBool::new(false);
/// Units-only semiprime/squarefree disjunction mode (`gcd(v_i, M) = 1`; env `LR_UNITS_ONLY=1` or `--units-only`).
pub static UNITS_ONLY: AtomicBool = AtomicBool::new(false);
/// Algebraic Cayley disjointness clique packing pruning (`0=off`, `1=static Cayley`, `2=dynamic + |K|==rem fixing`; env `LR_CLIQUE`).
pub static CLIQUE_MODE: AtomicUsize = AtomicUsize::new(0);
/// Hunter-Worsley star overlap tightening (`0=off`, `1=unweighted`, `2=unweighted + weighted inside wgain`; env `LR_HW`).
pub static HW_MODE: AtomicUsize = AtomicUsize::new(0);
/// Metal GPU hybrid cover DFS offload (`0=off`, `1=on`; env `LR_GPU`).
pub static GPU_MODE: AtomicUsize = AtomicUsize::new(0);
/// Remaining depth `rem` cutoff for handing subtrees from CPU to Metal GPU (`0=auto`; env `LR_GPU_REM`).
pub static GPU_REM: AtomicUsize = AtomicUsize::new(0);
/// Max queued GPU work items per thread flush / batch size (`env LR_GPU_BATCH`, default `32768`).
pub static GPU_BATCH: AtomicUsize = AtomicUsize::new(32_768);
/// Step budget per GPU work item before overflow-splitting (`env LR_GPU_STEPS`, default `2048` on CUDA, `1024` on Metal).
#[cfg(feature = "cuda")]
pub static GPU_STEPS: AtomicUsize = AtomicUsize::new(2_048);
#[cfg(not(feature = "cuda"))]
pub static GPU_STEPS: AtomicUsize = AtomicUsize::new(1_024);
/// Allow idle CPU threads to steal fresh frontier items concurrently with GPU (`env LR_GPU_CPU_STEAL`, default `1`).
pub static GPU_CPU_STEAL: AtomicUsize = AtomicUsize::new(1);
/// Target CPU utilization percentage (`0..=100`, default `85`; env `LR_CPU_UTIL` / `LR_UTIL`).
pub static CPU_UTIL: AtomicUsize = AtomicUsize::new(85);
/// Target GPU utilization percentage (`0..=100`, default `85`; `0` disables GPU, `100` = unthrottled double-buffered; env `LR_GPU_UTIL` / `LR_UTIL`).
pub static GPU_UTIL: AtomicUsize = AtomicUsize::new(85);

/// Computes the worker thread count for a target CPU utilization percentage (`0..=100`).
/// Leaves at least 1 core free whenever `cpu_util_pct < 100` and `logical_cores > 1`
/// so the host OS / desktop / remote management stays responsive.
pub fn threads_for_cpu_util(logical_cores: usize, cpu_util_pct: usize) -> usize {
    let cores = logical_cores.max(1);
    let pct = cpu_util_pct.min(100);
    if pct == 0 {
        return 1;
    }
    if pct >= 100 {
        return cores;
    }
    let rounded = (cores * pct + 50) / 100;
    if cores > 1 {
        rounded.clamp(1, cores - 1)
    } else {
        1
    }
}
/// Targeted x5 follow-up lift check on `n == 19` `u* = (1..17, 19, 36)` survivors when `5 ∤ ell` (`env LR_U19_LIFT5`, default `0`).
pub static U19_LIFT5: AtomicUsize = AtomicUsize::new(0);
/// Opt-in tight-orbit `Q₀` / concrete-`Q` pruning threshold (`0=off` by default, `1=auto table`, `>=2=explicit Q₀`; env `LR_Q0`).
pub static TIGHT_Q0: AtomicUsize = AtomicUsize::new(0);
/// Exact witness-MRV domain partitioning (`dom_dfs`) for final prime-step lifts `5 <= c <= 7` (`env LR_DOM_LIFT`, default `1`).
pub static DOM_LIFT: AtomicUsize = AtomicUsize::new(1);
/// Also use `dom_dfs_prime_lift` on intermediate prime steps `5 <= c <= 7` (`env LR_DOM_MID`, default `1`).
pub static DOM_MID: AtomicUsize = AtomicUsize::new(1);
/// Enable bit-parallel `dom_dfs_prime_lift` for `c = 3` prime steps (`env LR_DOM3`, default `1`).
pub static DOM3: AtomicUsize = AtomicUsize::new(1);
/// SAT-based final prime-step `×c` lift (`0=off, 1=dom(2e5)->sat(1e6)->dom fallback (default), 2=direct sat`; env `LR_SAT_LIFT`).
pub static SAT_LIFT: AtomicUsize = AtomicUsize::new(1);
/// Joint `mod-ell` factored CDCL SAT lift across multi-step composite chains (`0=off, 1=auto when intermediate lifts exceed budget (default), 2=direct joint SAT`; env `LR_SAT_JOINT`).
pub static SAT_JOINT: AtomicUsize = AtomicUsize::new(1);
/// Inherited LP dual + dual fixing (`env LR_DUALINH=R`: solve LP at `rem == R`, inherit/lazy-repair/fix below; `usize::MAX` = off).
pub static DUALINH: AtomicUsize = AtomicUsize::new(usize::MAX);
/// Dual fixing mode for `LR_DUALINH` (`0=off, 1=reduced-cost fixing (default), 2=top-load weighted`; env `LR_DIFIX`).
pub static DIFIX: AtomicUsize = AtomicUsize::new(1);
/// Optional fast Lagrangian subgradient bound on `LR_DUALINH` survivors (`0=off, K=max iters`; env `LR_DISG`).
pub static DISG: AtomicUsize = AtomicUsize::new(0);
/// `rem` level at which optional `LR_DISG` subgradient runs (default `8`; env `LR_DISGREM`).
pub static DISGREM: AtomicUsize = AtomicUsize::new(8);
/// Deflection `beta * 1e-3` for optional `LR_DISG` (default `700`; env `LR_SGBETA`).
pub static SGBETA: AtomicUsize = AtomicUsize::new(700);
/// Polyak overshoot `delta * 1e-3 * rem` for optional `LR_DISG` (default `3`; env `LR_SGDELTA`).
pub static SGDELTA: AtomicUsize = AtomicUsize::new(3);
/// Minimal-cover irredundance pruning + forward killer-forbidding (`0=off, 1=on`; env `LR_IRRED`).
pub static IRRED: AtomicUsize = AtomicUsize::new(0);
/// Dynamic orbit-reduced `TranslateNogood` caching at low depth (`0=off, 1=on`; env `LR_NOGOOD`).
pub static NOGOOD: AtomicUsize = AtomicUsize::new(0);
/// Maximum depth for `TranslateNogood` lookup/learning (`2..=8`, default `4`; env `LR_NOGOOD_MAX_DEPTH`).
pub static NOGOOD_MAX_DEPTH: AtomicUsize = AtomicUsize::new(4);
/// Intra-shard pure-CPU work-stealing (`0=off, 1=on`, default `1`; env `LR_CPU_STEAL`).
pub static CPU_STEAL: AtomicUsize = AtomicUsize::new(1);
/// Weighted-gain forced-variable fixing `(F)` rule (`0=off, 1=on`; env `LR_WGAIN_FORCE`).
pub static WGAIN_FORCE: AtomicUsize = AtomicUsize::new(0);
/// Defer initial `unit_propagate_stateless_small` until after `wgain_finish_pattab` (`0=off, 1=on`; env `LR_DEFER_UP`).
pub static DEFER_UP: AtomicUsize = AtomicUsize::new(0);
/// Exact bitset-intersection `rem == 2` leaf solver bypassing `wgain` + recursion (`0=off, 1=on`; env `LR_FAST_REM2`).
pub static FAST_REM2: AtomicUsize = AtomicUsize::new(0);
/// Product-nondivisible `inBProd` filter (`∑ v_q(w_i) < e` for `p = q^e`, or `p ∤ ∏ w_i`; env `LR_INB_PROD` / `--inb-prod`).
pub static INB_PROD: AtomicBool = AtomicBool::new(false);
/// Print per-`rem` node histogram at end of `solve_prime` (`0=off, 1=on`; env `LR_DEPTH_HIST`).
pub static DEPTH_HIST: AtomicBool = AtomicBool::new(false);

static REM_HIST_GLOBAL: [AtomicU64; MAX_N + 1] = [const { AtomicU64::new(0) }; MAX_N + 1];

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

#[derive(Clone, Debug, Default)]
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
    pub wgain_rounds: Option<usize>,
    pub wgain_warm: Option<bool>,
    pub wgain_warm_persist: Option<bool>,
    pub wgain_pattab: Option<usize>,
    pub wgain_preprune: Option<bool>,
    pub wgain_fast_exit: Option<usize>,
    pub ovlcore: Option<bool>,
    pub wgain_min_rem: Option<usize>,
    pub gpu_preprune: Option<bool>,
    pub gpu_hw: Option<usize>,
    pub gpu_branch4: Option<bool>,
    pub gpu_unit_prop: Option<bool>,
    pub dibranch: Option<bool>,
    pub gpu_wgain: Option<usize>,
    pub gpu_wgain_rounds: Option<usize>,
    pub gpu_wgain_min_rem: Option<usize>,
    pub gpu_flags: Option<u32>,
    pub unit_prop: Option<bool>,
    pub clique_mode: Option<usize>,
    pub hw_mode: Option<usize>,
    pub gpu_mode: Option<usize>,
    pub gpu_rem: Option<usize>,
    pub gpu_cpu_steal: Option<usize>,
    pub gpu_util: Option<usize>,
    pub u19_lift5: Option<bool>,
    pub dom_lift: Option<bool>,
    pub dom_mid: Option<bool>,
    pub dom3: Option<bool>,
    pub sat_lift: Option<usize>,
    pub sat_joint: Option<usize>,
    pub dualinh: Option<usize>,
    pub irred: Option<bool>,
    pub nogood: Option<bool>,
    pub nogood_max_depth: Option<usize>,
    /// Multi-level cascade stages `[S_0, S_1, ..., S_{m-1}]` (`--cascade` / `LR_CASCADE`).
    /// Each level-1 cover is tested against cheap sub-levels `S_0..S_{m-2}` first and only
    /// escalated lazily to higher levels if it survives. Ignored in `generate_cert`.
    pub cascade_stages: Option<Vec<Vec<u32>>>,
    /// Product-nondivisible `inBProd` filter (`∑ v_q < e` for `p = q^e`; `--inb-prod` / `LR_INB_PROD=1`).
    pub inb_prod: Option<bool>,
    /// Opt-in tight-orbit `Q₀` / concrete-`Q` pruning (`None` = inherit `LR_Q0` / `TIGHT_Q0`, `Some(false)` = off, `Some(true)` = on).
    pub tight_kill: Option<bool>,
    /// Optional explicit tight-orbit `Q₀` override when `tight_kill` is active (`None` = use built-in `Q₀` + `k = 20` concrete-`Q` table).
    pub tight_q0: Option<u32>,
}

/// Default smallest-level-first cascade schedule for composite lift chains (`--cascade auto`).
pub fn default_cascade_for_steps(steps: &[u32]) -> Vec<Vec<u32>> {
    let ell: u32 = steps.iter().copied().product();
    match ell {
        140 => vec![vec![2, 2, 5], vec![2, 2, 7], vec![5, 7], steps.to_vec()],
        147 => vec![vec![3, 7], vec![3, 3, 7], steps.to_vec()],
        70 => vec![vec![2, 5], vec![2, 7], vec![5, 7], steps.to_vec()],
        63 => vec![vec![3, 7], steps.to_vec()],
        30 => vec![vec![2, 3], vec![2, 5], steps.to_vec()],
        _ => {
            if steps.len() >= 2 && *steps.last().unwrap() >= 5 {
                vec![steps[..steps.len() - 1].to_vec(), steps.to_vec()]
            } else {
                vec![steps.to_vec()]
            }
        }
    }
}

/// Parse a `--cascade` / `LR_CASCADE` specification (`"auto"` or semicolon-separated step chains,
/// e.g. `"2,2,5;2,2,7;5,7;2,2,5,7"` or `"3,7;3,3,7;3,7,7"`). Ensures `final_steps` is last.
pub fn parse_cascade_spec(spec: &str, final_steps: &[u32]) -> Vec<Vec<u32>> {
    let s = spec.trim();
    if s.is_empty() || s == "0" || s.eq_ignore_ascii_case("off") {
        return Vec::new();
    }
    if s.eq_ignore_ascii_case("auto") || s == "1" {
        let stages = default_cascade_for_steps(final_steps);
        return if stages.len() >= 2 { stages } else { Vec::new() };
    }
    let mut stages: Vec<Vec<u32>> = Vec::new();
    for part in s.split(';') {
        let part = part.trim();
        if part.is_empty() {
            continue;
        }
        let st: Vec<u32> = if part == "1" {
            Vec::new()
        } else {
            part.split(',')
                .map(|tok| {
                    tok.trim()
                        .parse::<u32>()
                        .unwrap_or_else(|_| panic!("invalid cascade step factor: '{tok}'"))
                })
                .collect()
        };
        if !stages.contains(&st) {
            stages.push(st);
        }
    }
    if stages.last().map(|v| v.as_slice()) != Some(final_steps) {
        stages.push(final_steps.to_vec());
    }
    if stages.len() >= 2 { stages } else { Vec::new() }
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
    pub l1_hash: u128,
    pub lift_checks: u64,
    pub fast_witness_hits: u64,
    pub full_witness_hits: u64,
    pub gcd_hits: u64,
    pub few_except_hits: u64,
    pub coset_wshift_hits: u64,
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
    pub irred_prunes: u64,
    pub irred_forb_kills: u64,
    pub nogood_hits: u64,
    pub nogood_learns: u64,
    pub gpu_nodes: u64,
    pub gpu_prunes: u64,
    pub gpu_batches: u64,
    pub gpu_items: u64,
    pub gpu_cpu_steal_items: u64,
    pub gpu_cpu_steal_nodes: u64,
    pub gpu_util: usize,
    pub gpu_device: String,
    /// Highest cascade `ell` actually initialized/reached (`0` if `--cascade` is off).
    pub cascade_max_ell: u32,
    /// Total level-1 covers escalated past stage 0 in `--cascade` mode.
    pub cascade_escalations: u64,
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
    l1_hash: u128,
    lift_checks: u64,
    fast_witness_hits: u64,
    full_witness_hits: u64,
    gcd_hits: u64,
    few_except_hits: u64,
    coset_wshift_hits: u64,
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
    irred_prunes: u64,
    irred_forb_kills: u64,
    nogood_hits: u64,
    nogood_learns: u64,
    o4_events: u64,
    gpu_queue: Vec<crate::metal_gpu::GpuWorkItem>,
    gpu_warm_w: Vec<u8>,
    cur_parent_warm_w: Vec<u8>,
    cur_parent_warm_w_ready: bool,
    cur_parent_warm_w_pushed_id: u32,
    gpu_nodes: u64,
    gpu_prunes: u64,
    gpu_batches: u64,
    gpu_items: u64,
    gpu_cpu_steal_items: u64,
    gpu_cpu_steal_nodes: u64,
    in_gpu_steal: bool,
    steal_root_depth: usize,
    steal_dualinh_rem: usize,
    pbr_cvu_valid: bool,
    pbr_parent_uncov: BitSet,
    pbr_parent_cvu: Vec<u16>,
    tmp_y: Vec<f64>,
    tmp_loads: Vec<f64>,
    cg_cols: Vec<Vec<u64>>,
    cg_vids: Vec<usize>,
    cg_y0: Vec<f64>,
}

struct CpuStealItem {
    rem: usize,
    depth: usize,
    covered: BitSet,
    forb: BitSet,
    acc: [u32; MAX_N],
    warm_w: Option<Vec<u16>>,
}

struct CpuStealState {
    queue: VecDeque<CpuStealItem>,
    active_workers: usize,
}

struct CpuStealHub {
    mu: Mutex<CpuStealState>,
    cv: Condvar,
    idle_workers: AtomicUsize,
}

impl CpuStealHub {
    fn new(workers: usize) -> Self {
        Self {
            mu: Mutex::new(CpuStealState {
                queue: VecDeque::with_capacity(256),
                active_workers: workers,
            }),
            cv: Condvar::new(),
            idle_workers: AtomicUsize::new(0),
        }
    }

    fn push_batch(&self, items: Vec<CpuStealItem>) {
        if items.is_empty() {
            return;
        }
        let mut st = self.mu.lock().unwrap();
        for it in items {
            st.queue.push_back(it);
        }
        self.cv.notify_all();
    }
}

#[inline(always)]
fn small_to_bitset<const NW: usize>(s: &SmallBitSet<NW>) -> BitSet {
    let mut b = BitSet::ZERO;
    let mut i = 0;
    while i < NW {
        b.w[i] = s.w[i];
        i += 1;
    }
    b
}

const MAX_GPU_FRONTIER: usize = 524_288;

struct GpuHubState {
    frontier: VecDeque<crate::metal_gpu::GpuWorkItem>,
    leaves: VecDeque<Vec<crate::metal_gpu::GpuLeaf>>,
    warm_w_pool: Vec<u8>,
    active_top_workers: usize,
    active_gpu_batches: usize,
    gpu_batches_launched: usize,
    active_cpu_stealers: usize,
    top_done: bool,
}

impl GpuHubState {
    fn extend_with_warm(
        &mut self,
        buf: &mut Vec<crate::metal_gpu::GpuWorkItem>,
        warm_buf: &mut Vec<u8>,
    ) {
        if !warm_buf.is_empty() {
            let base_id = (self.warm_w_pool.len() / 512) as u32;
            let n_local = (warm_buf.len() / 512) as u32;
            self.warm_w_pool.extend_from_slice(warm_buf);
            warm_buf.clear();
            for it in buf.iter_mut() {
                if it.warm_w_id < n_local {
                    it.warm_w_id = base_id + it.warm_w_id;
                } else {
                    it.warm_w_id = u32::MAX;
                }
            }
        }
        self.frontier.extend(buf.drain(..));
    }
}

struct GpuWorkHub {
    mu: Mutex<GpuHubState>,
    cv: Condvar,
    frontier_len: AtomicUsize,
    gpu_starving: AtomicBool,
}

impl GpuWorkHub {
    fn new(top_workers: usize) -> Self {
        Self {
            mu: Mutex::new(GpuHubState {
                frontier: VecDeque::with_capacity(65_536),
                leaves: VecDeque::with_capacity(64),
                warm_w_pool: Vec::new(),
                active_top_workers: top_workers,
                active_gpu_batches: 0,
                gpu_batches_launched: 0,
                active_cpu_stealers: 0,
                top_done: top_workers == 0,
            }),
            cv: Condvar::new(),
            frontier_len: AtomicUsize::new(0),
            gpu_starving: AtomicBool::new(false),
        }
    }

    #[inline(always)]
    fn has_capacity(&self) -> bool {
        self.frontier_len.load(Ordering::Relaxed) < MAX_GPU_FRONTIER
    }

    fn reset(&self, top_workers: usize) {
        let mut st = self.mu.lock().unwrap();
        st.frontier.clear();
        st.leaves.clear();
        st.warm_w_pool.clear();
        st.active_top_workers = top_workers;
        st.active_gpu_batches = 0;
        st.gpu_batches_launched = 0;
        st.active_cpu_stealers = 0;
        st.top_done = top_workers == 0;
        self.frontier_len.store(0, Ordering::Relaxed);
        self.gpu_starving.store(false, Ordering::Relaxed);
        self.cv.notify_all();
    }

    fn push_frontier(&self, buf: &mut Vec<crate::metal_gpu::GpuWorkItem>, stop: &AtomicBool) {
        let mut empty_warm = Vec::new();
        self.push_frontier_with_warm(buf, &mut empty_warm, stop);
    }

    fn push_frontier_with_warm(
        &self,
        buf: &mut Vec<crate::metal_gpu::GpuWorkItem>,
        warm_buf: &mut Vec<u8>,
        stop: &AtomicBool,
    ) {
        if buf.is_empty() {
            warm_buf.clear();
            return;
        }
        let mut st = self.mu.lock().unwrap();
        while st.frontier.len() >= MAX_GPU_FRONTIER * 2 && !stop.load(Ordering::Relaxed) {
            st = self.cv.wait_timeout(st, Duration::from_millis(5)).unwrap().0;
        }
        let should_notify = st.frontier.len() < 8192 || st.active_gpu_batches < 2;
        st.extend_with_warm(buf, warm_buf);
        self.frontier_len.store(st.frontier.len(), Ordering::Relaxed);
        if should_notify {
            self.cv.notify_all();
        }
    }
}

const MIN_GPU_PACE_SLEEP_NS: i64 = 20_000_000;
const DBUF_GPU_PACE_BURST_DEBT_NS: i64 = 80_000_000;
const MAX_GPU_PACE_DEBT_NS: i64 = 10_000_000_000;
const MAX_GPU_SLEEP_CREDIT_NS: i64 = 50_000_000;
const GPU_PACE_SLEEP_CHUNK_NS: u64 = 20_000_000;

/// Debt-accumulator duty-cycle pacer that throttles GPU utilization to `util_pct` (1..=99%)
/// accurately even on Windows's coarse 15.625ms timer tick, while crediting natural idle gaps
/// and OS sleep overshoot. Disabled (`util_pct == 100`) has zero overhead.
#[derive(Debug, Clone)]
pub(crate) struct GpuDutyPacer {
    util_pct: usize,
    idle_debt_ns: i64,
    last_busy_end: Option<Instant>,
    total_sleep_ns: u64,
    total_busy_ns: u64,
}

impl GpuDutyPacer {
    pub(crate) fn new(util_pct: usize) -> Self {
        Self {
            util_pct: util_pct.clamp(1, 100),
            idle_debt_ns: 0,
            last_busy_end: None,
            total_sleep_ns: 0,
            total_busy_ns: 0,
        }
    }

    pub(crate) fn record_busy_at(&mut self, busy_dur: Duration, end_time: Instant) {
        let busy_ns = busy_dur.as_nanos().min(i64::MAX as u128) as i64;
        self.total_busy_ns = self.total_busy_ns.saturating_add(busy_ns as u64);
        self.last_busy_end = Some(end_time);
        if self.util_pct < 100 && busy_ns > 0 {
            let owed_ns = ((busy_ns as i128) * ((100 - self.util_pct) as i128)
                / (self.util_pct as i128))
                .min(MAX_GPU_PACE_DEBT_NS as i128) as i64;
            self.idle_debt_ns = self.idle_debt_ns.saturating_add(owed_ns).min(MAX_GPU_PACE_DEBT_NS);
        }
    }

    pub(crate) fn has_pending_debt(&self) -> bool {
        self.util_pct < 100 && self.idle_debt_ns > 0
    }

    /// True when accumulated idle debt meets the burst pause threshold so a double-buffered
    /// GPU coordinator should drain in-flight work and take a clean GPU-idle sleep pause.
    pub(crate) fn wants_idle_pause(&self) -> bool {
        self.util_pct < 100 && self.idle_debt_ns >= DBUF_GPU_PACE_BURST_DEBT_NS
    }

    /// Credit real startup GPU-idle time elapsed between `solve_start` and the first GPU launch,
    /// capped at `100ms` so short runs are not double-penalized while long runs stay strictly
    /// within the target duty cycle.
    pub(crate) fn credit_startup_idle(&mut self, solve_start: Instant, first_launch: Instant) {
        if self.util_pct >= 100 || self.last_busy_end.is_some() {
            return;
        }
        let nat_ns = first_launch
            .saturating_duration_since(solve_start)
            .as_nanos()
            .min(100_000_000u128) as i64;
        self.idle_debt_ns = self.idle_debt_ns.saturating_sub(nat_ns).max(-100_000_000);
        self.last_busy_end = Some(first_launch);
    }

    /// Credit any natural idle time elapsed since `last_busy_end` before starting a new active burst.
    pub(crate) fn credit_natural_idle(&mut self, now: Instant) {
        if self.util_pct >= 100 {
            return;
        }
        if let Some(prev_end) = self.last_busy_end {
            let nat_ns = now
                .saturating_duration_since(prev_end)
                .as_nanos()
                .min(i64::MAX as u128) as i64;
            if self.idle_debt_ns > 0 {
                self.idle_debt_ns = (self.idle_debt_ns - nat_ns).max(0);
            }
        }
        self.last_busy_end = Some(now);
    }

    pub(crate) fn compute_sleep_ns_at(&mut self, now: Instant) -> u64 {
        if self.util_pct >= 100 {
            return 0;
        }
        if let Some(prev_end) = self.last_busy_end {
            let nat_ns = now
                .saturating_duration_since(prev_end)
                .as_nanos()
                .min(i64::MAX as u128) as i64;
            if self.idle_debt_ns > 0 {
                self.idle_debt_ns = (self.idle_debt_ns - nat_ns).max(0);
            }
        }
        self.last_busy_end = Some(now);
        if self.idle_debt_ns >= MIN_GPU_PACE_SLEEP_NS {
            self.idle_debt_ns as u64
        } else {
            0
        }
    }

    pub(crate) fn record_slept(&mut self, actual_slept: Duration) {
        let slept_ns = actual_slept.as_nanos().min(i64::MAX as u128) as i64;
        self.total_sleep_ns = self.total_sleep_ns.saturating_add(slept_ns as u64);
        self.idle_debt_ns = (self.idle_debt_ns - slept_ns).max(-MAX_GPU_SLEEP_CREDIT_NS);
    }

    pub(crate) fn pace_before_launch(
        &mut self,
        stop: &AtomicBool,
        deadline: Option<Instant>,
        frontier_len: &AtomicUsize,
    ) {
        let target_ns = self.compute_sleep_ns_at(Instant::now());
        if target_ns == 0 {
            return;
        }
        let sleep_start = Instant::now();
        let sleep_until = sleep_start + Duration::from_nanos(target_ns);
        loop {
            let now = Instant::now();
            if now >= sleep_until
                || stop.load(Ordering::Relaxed)
                || frontier_len.load(Ordering::Relaxed) == 0
            {
                break;
            }
            if let Some(dl) = deadline {
                if now >= dl {
                    stop.store(true, Ordering::Relaxed);
                    break;
                }
            }
            let mut rem = sleep_until
                .saturating_duration_since(now)
                .min(Duration::from_nanos(GPU_PACE_SLEEP_CHUNK_NS));
            if let Some(dl) = deadline {
                rem = rem.min(dl.saturating_duration_since(now));
            }
            if rem.is_zero() {
                break;
            }
            std::thread::sleep(rem);
        }
        let wake_time = Instant::now();
        self.record_slept(wake_time.saturating_duration_since(sleep_start));
        self.last_busy_end = Some(wake_time);
    }
}

struct ChainContext {
    ct: Arc<CoverTables>,
    allowed_full: BitSet,
    units_only: bool,
    steps: Vec<u32>,
    fix0: Vec<bool>,
    levels: Vec<LevelTables>,
    use_ext: bool,
    use_wshift: bool,
    use_coset_wshift: bool,
    lpcut: usize,
    lpcut_max: usize,
    lpwarm: bool,
    lprcf: bool,
    lpactive: bool,
    lpcuts: usize,
    branch_mode: usize,
    wgain_mode: usize,
    wgain_rounds: u32,
    wgain_warm: bool,
    wgain_warm_persist: bool,
    wgain_pattab: usize,
    wgain_preprune: bool,
    wgain_fast_exit: u8,
    ovlcore: bool,
    wgain_min_rem: usize,
    gpu_preprune: bool,
    gpu_hw: u32,
    gpu_branch4: bool,
    gpu_unit_prop: bool,
    dibranch: bool,
    gpu_wgain: u32,
    gpu_wgain_rounds: u32,
    gpu_wgain_min_rem: u32,
    gpu_flags: u32,
    unit_prop: bool,
    clique_mode: usize,
    hw_mode: usize,
    gpu_rem: usize,
    gpu_batch: usize,
    gpu_steps: u32,
    gpu_cpu_steal: usize,
    gpu_util: usize,
    gpu_ctx: Option<crate::metal_gpu::MetalDfsContext>,
    gpu_hub: Option<Arc<GpuWorkHub>>,
    cpu_steal: Option<Arc<CpuStealHub>>,
    u19_lift5: bool,
    u19_lvl5_cache: OnceLock<LevelTables>,
    u19_lift5_closed: OnceLock<bool>,
    tight_kill: bool,
    tight_q0_override: Option<u32>,
    dom_lift: bool,
    dom_mid: bool,
    dom3: bool,
    sat_lift: usize,
    sat_joint: usize,
    dualinh: usize,
    dualinh_min_rem: usize,
    dualinh_lp_active: bool,
    dualinh_gpu_pre: bool,
    dualinh_skip_wg: bool,
    dualinh_seed_wg: bool,
    irred: bool,
    nogood: bool,
    nogood_max_depth: usize,
    nogood_table: Option<Arc<crate::nogood::NogoodTable>>,
    t13_lift7_closed: OnceLock<bool>,
    u13_lift7_closed: OnceLock<bool>,
    ell: u32,
    ell_fix: u32,
    /// Lazy escalation stages for `--cascade` (`S_1 .. S_{m-1}` after primary `S_0`).
    cascade_next: Vec<(Vec<u32>, OnceLock<Box<ChainContext>>)>,
    cascade_final_ell: u32,
    cascade_final_ell_fix: u32,
    cascade_final_q_fix: u32,
    cascade_escalations: AtomicU64,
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
    // Product-nondivisible PrimePowerGate filter (`¬ p ∣ speedProd w`, i.e. `∑ v_q(w_i) < e` for `p = q^e`)
    inb_prod: bool,
    val_q: Vec<u8>,
    val_q_forb: Vec<BitSet>,
    pp_e: u8,
    // Set to true whenever a deadline check aborts traversal (distinguishes partial timeout from max_survivors stop)
    timed_out_hit: AtomicBool,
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
        let units_only = UNITS_ONLY.load(Ordering::Relaxed)
            || std::env::var("LR_UNITS_ONLY").is_ok_and(|x| x != "0" && !x.is_empty());
        if (!crate::math::is_prime_power(p) && !units_only) || (ell > 1 && (p as usize) <= 8 * n) {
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

fn strip_non_units_from_cover_tables(ct: &mut CoverTables) {
    let p = ct.p;
    let half = ct.half;
    for v in 1..=half {
        if gcd(v as u32, p) > 1 {
            ct.masks[v] = BitSet::ZERO;
            for nib in 0..ct.n_nibs {
                ct.mask_nibs[nib * ct.n_v_pad + v] = 0;
            }
        }
    }
    for t in 0..half {
        ct.coverers[t].retain(|&v16| gcd(v16 as u32, p) == 1);
        let mut cb = BitSet::ZERO;
        for &v16 in &ct.coverers[t] {
            cb.set(v16 as usize);
        }
        ct.coverer_bits[t] = cb;
    }
    let mut has_disj = false;
    for t in 0..half {
        let mut dt = BitSet::ZERO;
        for s in 0..half {
            if s != t && (0..ct.cov_nw).all(|w| (ct.coverer_bits[t].w[w] & ct.coverer_bits[s].w[w]) == 0) {
                dt.set(s);
                has_disj = true;
            }
        }
        ct.disjoint_times[t] = dt;
    }
    ct.has_disjoint_pairs = has_disj;
    let mut max_pop = 0usize;
    for v in 1..=half {
        if gcd(v as u32, p) == 1 {
            let pop = ct.masks[v].count_ones(ct.nw) as usize;
            if pop > max_pop {
                max_pop = pop;
            }
        }
    }
    ct.max_mask_pop = max_pop;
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
        Self::new_with_opts_inner(n, p, steps, use_ext, opts, true)
    }

    fn new_with_opts_inner(
        n: usize,
        p: u32,
        steps: &[u32],
        use_ext: bool,
        opts: SolverOpts,
        init_gpu_now: bool,
    ) -> Self {
        let (orderly_lvl, orderly_leaf) = resolve_orderly_env(n, p, steps, &opts);
        let use_wshift = use_ext
            && opts.wshift.unwrap_or_else(|| {
                std::env::var("LR_WSHIFT")
                    .map(|x| x != "0" && !x.is_empty())
                    .unwrap_or(false)
            });
        let use_coset_wshift = use_ext
            && std::env::var("LR_COSET_WSHIFT")
                .map(|x| x != "0" && !x.is_empty())
                .unwrap_or(false);
        let lpcut = opts.lpcut.unwrap_or_else(|| LPCUT.load(Ordering::Relaxed));
        let lpcut_max = opts.lpcut_max.unwrap_or_else(|| LPCUT_MAX.load(Ordering::Relaxed));
        let lpwarm = opts.lpwarm.unwrap_or_else(|| LPWARM.load(Ordering::Relaxed) > 0);
        let lprcf = opts.lprcf.unwrap_or_else(|| LPRCF.load(Ordering::Relaxed) > 0);
        let lpactive = opts.lpactive.unwrap_or_else(|| LPACTIVE.load(Ordering::Relaxed) > 0);
        let lpcuts = opts.lpcuts.unwrap_or_else(|| LPCUTS.load(Ordering::Relaxed));
        let branch_mode = opts.branch_mode.unwrap_or_else(|| BRANCH_MODE.load(Ordering::Relaxed));
        let wgain_mode = opts.wgain_mode.unwrap_or_else(|| WGAIN.load(Ordering::Relaxed));
        let raw_wg_rounds = opts.wgain_rounds.unwrap_or_else(|| WGAIN_ROUNDS.load(Ordering::Relaxed));
        let wgain_rounds = if raw_wg_rounds == 0 {
            if wgain_mode >= 3 { 0 } else { 3 }
        } else {
            raw_wg_rounds.clamp(1, 32)
        } as u32;
        let raw_wg_warm = WGAIN_WARM.load(Ordering::Relaxed);
        let wgain_warm = opts.wgain_warm.unwrap_or_else(|| raw_wg_warm > 0);
        let wgain_warm_persist = opts.wgain_warm_persist.unwrap_or_else(|| raw_wg_warm >= 2);
        let wgain_pattab = opts
            .wgain_pattab
            .unwrap_or_else(|| WGAIN_PATTAB.load(Ordering::Relaxed))
            .min(4);
        let wgain_preprune = opts
            .wgain_preprune
            .unwrap_or_else(|| WGAIN_PREPRUNE.load(Ordering::Relaxed) > 0);
        let wgain_fast_exit = opts
            .wgain_fast_exit
            .unwrap_or_else(|| WGAIN_FAST_EXIT.load(Ordering::Relaxed))
            .min(2) as u8;
        let ovlcore = opts.ovlcore.unwrap_or_else(|| OVLCORE.load(Ordering::Relaxed) > 0);
        let wgain_min_rem = opts
            .wgain_min_rem
            .unwrap_or_else(|| WGAIN_MIN_REM.load(Ordering::Relaxed))
            .max(1);
        let gpu_preprune = opts.gpu_preprune.unwrap_or_else(|| GPU_PREPRUNE.load(Ordering::Relaxed) > 0);
        let raw_gpu_wgain = opts.gpu_wgain.unwrap_or_else(|| GPU_WGAIN.load(Ordering::Relaxed));
        let gpu_wgain = if raw_gpu_wgain == usize::MAX {
            match wgain_mode {
                0 => 0u32,
                1 => 1u32,
                2 => 2u32,
                3 | 4 => 4u32, // Subgrad with InvDegSq init
                _ => 4u32,
            }
        } else {
            (raw_gpu_wgain as u32).min(4)
        };
        let raw_gpu_wg_rounds = opts
            .gpu_wgain_rounds
            .unwrap_or_else(|| GPU_WGAIN_ROUNDS.load(Ordering::Relaxed));
        let gpu_wgain_rounds = if raw_gpu_wg_rounds == 0 {
            if gpu_wgain >= 3 { 16 } else { 1 }
        } else {
            raw_gpu_wg_rounds.clamp(1, 32) as u32
        };
        let raw_gpu_wg_min_rem = opts
            .gpu_wgain_min_rem
            .unwrap_or_else(|| GPU_WGAIN_MIN_REM.load(Ordering::Relaxed));
        let gpu_wgain_min_rem = if raw_gpu_wg_min_rem == 0 {
            wgain_min_rem as u32
        } else {
            raw_gpu_wg_min_rem.clamp(2, 11) as u32
        };
        let gpu_flags = opts.gpu_flags.unwrap_or_else(|| GPU_FLAGS.load(Ordering::Relaxed) as u32);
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
        let gpu_util = opts
            .gpu_util
            .unwrap_or_else(|| GPU_UTIL.load(Ordering::Relaxed))
            .min(100);
        let u19_lift5 = n == 19
            && use_ext
            && !steps.iter().product::<u32>().is_multiple_of(5)
            && opts.u19_lift5.unwrap_or_else(|| U19_LIFT5.load(Ordering::Relaxed) > 0);
        let (tight_kill, tight_q0_override) = resolve_tight_q0_env(&opts);
        let dom_lift = opts.dom_lift.unwrap_or_else(|| DOM_LIFT.load(Ordering::Relaxed) > 0);
        let dom_mid = opts.dom_mid.unwrap_or_else(|| DOM_MID.load(Ordering::Relaxed) > 0);
        let dom3 = opts.dom3.unwrap_or_else(|| DOM3.load(Ordering::Relaxed) > 0);
        let sat_lift = opts.sat_lift.unwrap_or_else(|| SAT_LIFT.load(Ordering::Relaxed));
        let sat_joint = opts.sat_joint.unwrap_or_else(|| SAT_JOINT.load(Ordering::Relaxed));
        let dualinh = opts.dualinh.unwrap_or_else(|| DUALINH.load(Ordering::Relaxed));
        let dualinh_lp_active = std::env::var("LR_DUALINH_LP")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .map(|v| v > 0)
            .unwrap_or(true);
        let dualinh_gpu_pre = std::env::var("LR_DUALINH_GPU_PRE")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .map(|v| v > 0)
            .unwrap_or(false);
        let dualinh_skip_wg = std::env::var("LR_DUALINH_SKIP_WG")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .map(|v| v > 0)
            .unwrap_or(false);
        let dualinh_seed_wg = std::env::var("LR_DUALINH_SEED_WG")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .map(|v| v > 0)
            .unwrap_or(false);
        let hybrid_di_gpu = gpu_wgain >= 3 && dualinh != usize::MAX;
        let gpu_hw = if !crate::math::is_prime(p) {
            0
        } else {
            match opts.gpu_hw {
                Some(v) => v.min(2) as u32,
                None => match GPU_HW.load(Ordering::Relaxed) {
                    usize::MAX => {
                        if hw_mode > 0 {
                            hw_mode.min(2) as u32
                        } else {
                            0
                        }
                    }
                    v => v.min(2) as u32,
                },
            }
        };
        let gpu_branch4 = opts.gpu_branch4.unwrap_or_else(|| {
            match GPU_BRANCH4.load(Ordering::Relaxed) {
                usize::MAX => {
                    branch_mode == 4
                        || branch_mode == 6
                        || hybrid_di_gpu
                        || (gpu_wgain == 4 && gpu_hw == 0 && unit_prop)
                }
                v => v > 0,
            }
        });
        let gpu_unit_prop = opts.gpu_unit_prop.unwrap_or_else(|| {
            match GPU_UNIT_PROP.load(Ordering::Relaxed) {
                usize::MAX => unit_prop || hybrid_di_gpu,
                v => v > 0,
            }
        });
        let dibranch = opts.dibranch.unwrap_or_else(|| DIBRANCH.load(Ordering::Relaxed) > 0);
        let irred = opts.irred.unwrap_or_else(|| IRRED.load(Ordering::Relaxed) > 0);
        let nogood = opts.nogood.unwrap_or_else(|| NOGOOD.load(Ordering::Relaxed) > 0)
            && crate::math::is_prime(p);
        let nogood_max_depth = opts
            .nogood_max_depth
            .unwrap_or_else(|| NOGOOD_MAX_DEPTH.load(Ordering::Relaxed))
            .clamp(2, 8);
        let cascade_stages: Vec<Vec<u32>> = match opts.cascade_stages.as_ref() {
            Some(v) => v.clone(),
            None => std::env::var("LR_CASCADE")
                .ok()
                .map(|s| parse_cascade_spec(&s, steps))
                .unwrap_or_default(),
        };
        let (active_steps, cascade_next, cascade_final_ell, final_steps_for_fix): (
            Vec<u32>,
            Vec<(Vec<u32>, OnceLock<Box<ChainContext>>)>,
            u32,
            Vec<u32>,
        ) = if cascade_stages.len() >= 2 {
            let first = cascade_stages[0].clone();
            let next = cascade_stages[1..]
                .iter()
                .map(|s| (s.clone(), OnceLock::new()))
                .collect();
            let fin_steps = cascade_stages.last().unwrap().clone();
            let fin_ell: u32 = fin_steps.iter().copied().product();
            (first, next, fin_ell, fin_steps)
        } else {
            (
                steps.to_vec(),
                Vec::new(),
                steps.iter().copied().product(),
                steps.to_vec(),
            )
        };
        let units_only = UNITS_ONLY.load(Ordering::Relaxed)
            || std::env::var("LR_UNITS_ONLY").is_ok_and(|x| x != "0" && !x.is_empty());
        let mut ct_val = CoverTables::new(n, p);
        let mut allowed_full = BitSet::full(ct_val.half + 1);
        allowed_full.w[0] &= !1u64;
        if units_only {
            strip_non_units_from_cover_tables(&mut ct_val);
            for v in 1..=ct_val.half {
                if gcd(v as u32, p) > 1 {
                    allowed_full.w[v >> 6] &= !(1u64 << (v & 63));
                }
            }
        }
        let ct = Arc::new(ct_val);
        let orderly = orderly_lvl >= 1;
        if orderly {
            assert!(
                crate::math::is_prime_power(p) || units_only,
                "LR_ORDERLY requires prime, prime-power, or --units-only modulus p >= 3 (got p={p})"
            );
        }
        let inb_prod = opts
            .inb_prod
            .unwrap_or_else(|| INB_PROD.load(Ordering::Relaxed));
        let (val_q, val_q_forb, pp_e) = if inb_prod && !units_only {
            if let Some((q, e)) = crate::math::prime_power_decomp(p) {
                let mut vq = vec![0u8; ct.half + 1];
                for v in 1..=ct.half {
                    let mut x = v as u32;
                    let mut c = 0u8;
                    while x % q == 0 {
                        x /= q;
                        c += 1;
                    }
                    vq[v] = c;
                }
                let e_u8 = e.min(u8::MAX as u32) as u8;
                let mut vq_forb = vec![BitSet::ZERO; e_u8 as usize];
                for rem_vq in 0..(e_u8 as usize) {
                    for v in 1..=ct.half {
                        if (vq[v] as usize) > rem_vq {
                            vq_forb[rem_vq].set(v);
                        }
                    }
                }
                (vq, vq_forb, e_u8)
            } else {
                (Vec::new(), Vec::new(), 0u8)
            }
        } else {
            (Vec::new(), Vec::new(), 0u8)
        };
        let (fin_q_fix, _fin_k, mut cascade_final_ell_fix, _, _) =
            compute_fix0_schedule(p, &final_steps_for_fix);
        if orderly {
            cascade_final_ell_fix = 1;
        }
        let cascade_final_q_fix = if cascade_final_ell_fix > 1 { fin_q_fix } else { 1 };
        let (stage_q_fix, _k, mut ell_fix, _ell_rem, mut fix0) = compute_fix0_schedule(p, &active_steps);
        // The orderly rule picks, per unit-orbit, the copy s^{-1}T with the smallest root rank. fix0 instead requires
        // the coordinate scaled to 1 to be a unit mod q^k, which an arbitrary s need not be, so the two
        // normalisations are incompatible (round 8: survivor orbits are lost with both on). Orderly => no fix0.
        // Likewise, in `--cascade` mode, all stages testing the same level-1 cover MUST share a single
        // compatible `fix0` prime dividing the final stage's `ell_fix` (otherwise e.g. `2,2,5` fixing `v[0]=1 mod 4`
        // and `5,7` fixing `v[0]=1 mod 5` jointly drop orbits with no coordinate coprime to 10).
        let stage_fix0_compat = cascade_next.is_empty()
            || (cascade_final_ell_fix > 1
                && ell_fix > 1
                && stage_q_fix == cascade_final_q_fix
                && cascade_final_ell_fix.is_multiple_of(ell_fix));
        if orderly || !stage_fix0_compat {
            fix0 = vec![false; active_steps.len()];
            ell_fix = 1;
        }
        let mut levels = Vec::with_capacity(active_steps.len() + 1);
        let mut cur_ell = 1u32;
        levels.push(LevelTables::new(n, 1, p));
        for &c in &active_steps {
            cur_ell *= c;
            levels.push(LevelTables::new(n, cur_ell, p));
        }
        let mut root_t0 = usize::MAX;
        let half = ct.half;
        let mut root_rank = vec![u16::MAX; half + 1];
        let mut inv = vec![0u32; half + 1];
        if orderly || nogood {
            if orderly {
                // rank of each speed among the coverers of the root MRV time (same choice cover_dfs makes at depth 1)
                if let Some((t0, _)) = pick_mrv_time(&ct, &ct.masks[1], &BitSet::ZERO) {
                    root_t0 = t0;
                    for (i, &v16) in ct.coverers[t0].iter().enumerate() {
                        root_rank[v16 as usize] = i as u16;
                    }
                }
            }
            for v in 1..=half {
                inv[v] = crate::math::mod_inv(v as u32, p).unwrap_or(0);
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
        let opt_gpu_rem = opts.gpu_rem;
        let mut ratio = Vec::new();
        if orderly {
            ratio = vec![0u16; hp1 * hp1];
            for a in 1..=half { for b in 1..=half {
                ratio[a * hp1 + b] = fold_mod(a as u64 * inv[b] as u64, p as u64) as u16;
            } }
        }
        let nogood_table = if nogood {
            Some(Arc::new(crate::nogood::NogoodTable::new()))
        } else {
            None
        };
        let dualinh_min_rem = if let Ok(s) = std::env::var("LR_DUALINH_MIN_REM") {
            s.parse::<usize>().unwrap_or(0)
        } else {
            0
        };
        let mut ctx = Self {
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
            inb_prod,
            val_q,
            val_q_forb,
            pp_e,
            timed_out_hit: AtomicBool::new(false),
            ct,
            allowed_full,
            units_only,
            steps: active_steps,
            fix0,
            levels,
            use_ext,
            use_wshift,
            use_coset_wshift,
            lpcut,
            lpcut_max,
            lpwarm,
            lprcf,
            lpactive,
            lpcuts,
            branch_mode,
            wgain_mode,
            wgain_rounds,
            wgain_warm,
            wgain_warm_persist,
            wgain_pattab,
            wgain_preprune,
            wgain_fast_exit,
            ovlcore,
            wgain_min_rem,
            gpu_preprune,
            gpu_hw,
            gpu_branch4,
            gpu_unit_prop,
            dibranch,
            gpu_wgain,
            gpu_wgain_rounds,
            gpu_wgain_min_rem,
            gpu_flags: if crate::math::is_prime(p) || units_only { gpu_flags } else { gpu_flags & !(128u32 | 8_388_608u32) },
            unit_prop,
            clique_mode,
            hw_mode,
            gpu_rem: 0,
            gpu_batch,
            gpu_steps,
            gpu_cpu_steal,
            gpu_util,
            gpu_ctx: None,
            gpu_hub: None,
            cpu_steal: None,
            u19_lift5,
            u19_lvl5_cache: OnceLock::new(),
            u19_lift5_closed: OnceLock::new(),
            tight_kill,
            tight_q0_override,
            dom_lift,
            dom_mid,
            dom3,
            sat_lift,
            sat_joint,
            dualinh,
            dualinh_min_rem,
            dualinh_lp_active,
            dualinh_gpu_pre,
            dualinh_skip_wg,
            dualinh_seed_wg,
            irred,
            nogood,
            nogood_max_depth,
            nogood_table,
            t13_lift7_closed: OnceLock::new(),
            u13_lift7_closed: OnceLock::new(),
            ell: cur_ell,
            ell_fix,
            cascade_next,
            cascade_final_ell,
            cascade_final_ell_fix,
            cascade_final_q_fix,
            cascade_escalations: AtomicU64::new(0),
        };
        if init_gpu_now {
            let (g_rem, g_ctx) = ctx.build_gpu_context(gpu_mode, opt_gpu_rem);
            ctx.attach_gpu_context(g_rem, g_ctx);
        }
        ctx
    }

    fn compute_target_gpu_rem(&self, gpu_mode: usize, opt_gpu_rem: Option<usize>) -> usize {
        let eff_gpu_mode = if self.gpu_util == 0 { 0 } else { gpu_mode };
        let n = self.ct.n;
        if eff_gpu_mode == 0 || n < 5 || self.irred {
            return 0;
        }
        let raw_rem = opt_gpu_rem.unwrap_or_else(|| GPU_REM.load(Ordering::Relaxed));
        if raw_rem == 0 {
            #[cfg(feature = "cuda")]
            {
                // On sm_120 (RTX 5060 Ti, 32w/SM, MAX_STACK_NW12 = 8 + fast host CPU),
                // capping nw12 (half <= 384) at rem <= 8 eliminates ~180k depth-7 spills on k=19
                // and cuts -1.1s GPU time; on sm_86 keep rem=9 to avoid slower-CPU top-tree stall.
                let nw12_rem8 = std::env::var("LR_C3_NW12_REM8")
                    .map(|v| v != "0" && !v.is_empty())
                    .unwrap_or_else(|_| cuda_is_sm120());
                if nw12_rem8 && self.ct.half <= 384 && n <= 18 {
                    (n / 2).clamp(5, 8)
                } else {
                    (n / 2).clamp(5, 9)
                }
            }
            #[cfg(not(feature = "cuda"))]
            {
                if self.ct.half >= 320 {
                    if n >= 19 {
                        9
                    } else {
                        n.saturating_sub(8).clamp(5, 8)
                    }
                } else {
                    n.saturating_sub(9).clamp(5, 8)
                }
            }
        } else {
            raw_rem.clamp(2, 10)
        }
    }

    fn build_gpu_context(
        &self,
        gpu_mode: usize,
        opt_gpu_rem: Option<usize>,
    ) -> (usize, Option<crate::metal_gpu::MetalDfsContext>) {
        let target_rem = self.compute_target_gpu_rem(gpu_mode, opt_gpu_rem);
        if target_rem == 0 {
            return (0, None);
        }
        let p = self.ct.p;
        let all_units = crate::math::is_prime(p) || self.units_only;
        let (o3_rfwd, o3_rinv, inv_mod_p): (Vec<u16>, Vec<u16>, Vec<u16>) =
            if all_units && self.orderly_lvl >= 3 && self.root_t0 != usize::MAX {
                let rf = self.ct.coverers[self.root_t0].clone();
                let ri = rf.iter().map(|&r| self.inv[r as usize] as u16).collect();
                let imp = self.inv.iter().map(|&x| x as u16).collect();
                (rf, ri, imp)
            } else {
                (Vec::new(), Vec::new(), Vec::new())
            };
        let (rank1_flat, rank1_stride, num_rho) = if all_units && self.orderly_lvl >= 4 && !self.rank1.is_empty() {
            let mut flat = Vec::with_capacity(self.rank1.len() * self.hp1);
            for rk in &self.rank1 {
                flat.extend_from_slice(rk);
            }
            (flat, self.hp1, self.rank1.len())
        } else {
            (Vec::new(), 0, 0)
        };
        const FAST_FORBID: u32 = 2 | 8 | 32 | 256 | 512 | 2048 | 262_144;
        const FAST_REQ: u32 = 1 | 4 | 64 | 1024 | 16_384 | 32_768 | 65_536 | 131_072;
        let fast_kernel_on = std::env::var("LR_GPU_FAST_KERNEL")
            .map(|v| v != "0" && !v.is_empty())
            .unwrap_or(true);
        let wintab_on = std::env::var("LR_GPU_LC_WINTAB")
            .map(|v| v != "0" && !v.is_empty())
            .unwrap_or(true);
        let logc_only = cfg!(feature = "cuda")
            && fast_kernel_on
            && wintab_on
            && self.gpu_wgain == 4
            && self.gpu_hw == 0
            && self.gpu_unit_prop
            && self.gpu_branch4
            && (self.gpu_flags & FAST_FORBID) == 0
            && (self.gpu_flags & FAST_REQ) == FAST_REQ
            && (self.gpu_flags & (128 | 8_388_608)) == 0;
        match crate::metal_gpu::MetalDfsContext::new_with_orderly_util_fast(
            &self.ct,
            &o3_rfwd,
            &o3_rinv,
            &inv_mod_p,
            &rank1_flat,
            rank1_stride,
            num_rho,
            self.gpu_util,
            logc_only,
        ) {
            Ok(gctx) => (target_rem, Some(gctx)),
            Err(err) => {
                #[cfg(feature = "cuda")]
                eprintln!("LR_GPU warning: CUDA init failed ({err}); running on CPU");
                #[cfg(not(feature = "cuda"))]
                eprintln!("LR_GPU warning: Metal init failed ({err}); running on CPU");
                (0, None)
            }
        }
    }

    fn attach_gpu_context(&mut self, gpu_rem: usize, gpu_ctx: Option<crate::metal_gpu::MetalDfsContext>) {
        self.gpu_rem = gpu_rem;
        self.gpu_hub = if gpu_ctx.is_some() {
            Some(Arc::new(GpuWorkHub::new(0)))
        } else {
            None
        };
        self.gpu_ctx = gpu_ctx;
        if std::env::var("LR_DUALINH_MIN_REM").is_err() {
            if let Ok(s) = std::env::var("LR_DUALINH_PAD") {
                let pad = s.parse::<usize>().unwrap_or(0);
                if self.gpu_rem > 0 {
                    self.dualinh_min_rem = self.gpu_rem.saturating_add(pad);
                }
            }
        }
    }

    /// Lightweight lift-only `ChainContext` for lazy `--cascade` escalation stages (reuses `parent.ct`,
    /// skips GPU/orderly/cover-search table setup).
    fn new_lift_stage(parent: &ChainContext, stage_steps: &[u32]) -> Self {
        let n = parent.ct.n;
        let p = parent.ct.p;
        let (stage_q_fix, _k, mut ell_fix, _ell_rem, mut fix0) = compute_fix0_schedule(p, stage_steps);
        let stage_fix0_compat = parent.cascade_final_ell_fix > 1
            && ell_fix > 1
            && stage_q_fix == parent.cascade_final_q_fix
            && parent.cascade_final_ell_fix.is_multiple_of(ell_fix);
        if parent.orderly || !stage_fix0_compat {
            fix0 = vec![false; stage_steps.len()];
            ell_fix = 1;
        }
        let mut levels = Vec::with_capacity(stage_steps.len() + 1);
        let mut cur_ell = 1u32;
        levels.push(LevelTables::new(n, 1, p));
        for &c in stage_steps {
            cur_ell *= c;
            levels.push(LevelTables::new(n, cur_ell, p));
        }
        let u19_lift5 = parent.u19_lift5 && !cur_ell.is_multiple_of(5);
        Self {
            ct: Arc::clone(&parent.ct),
            allowed_full: parent.allowed_full,
            units_only: parent.units_only,
            steps: stage_steps.to_vec(),
            fix0,
            levels,
            use_ext: parent.use_ext,
            use_wshift: parent.use_wshift,
            use_coset_wshift: parent.use_coset_wshift,
            lpcut: 0,
            lpcut_max: 0,
            lpwarm: false,
            lprcf: false,
            lpactive: false,
            lpcuts: 0,
            branch_mode: 0,
            wgain_mode: 0,
            wgain_rounds: 1,
            wgain_warm: false,
            wgain_warm_persist: false,
            wgain_pattab: 0,
            wgain_preprune: false,
            wgain_fast_exit: 0,
            ovlcore: false,
            wgain_min_rem: 3,
            gpu_preprune: false,
            gpu_hw: 0,
            gpu_branch4: false,
            gpu_unit_prop: false,
            dibranch: false,
            gpu_wgain: 0,
            gpu_wgain_rounds: 1,
            gpu_wgain_min_rem: 3,
            gpu_flags: 0,
            unit_prop: false,
            clique_mode: 0,
            hw_mode: 0,
            gpu_rem: 0,
            gpu_batch: 0,
            gpu_steps: 0,
            gpu_cpu_steal: 0,
            gpu_util: 0,
            gpu_ctx: None,
            gpu_hub: None,
            cpu_steal: None,
            u19_lift5,
            u19_lvl5_cache: OnceLock::new(),
            u19_lift5_closed: OnceLock::new(),
            tight_kill: parent.tight_kill,
            tight_q0_override: parent.tight_q0_override,
            dom_lift: parent.dom_lift,
            dom_mid: parent.dom_mid,
            dom3: parent.dom3,
            sat_lift: parent.sat_lift,
            sat_joint: parent.sat_joint,
            dualinh: usize::MAX,
            dualinh_min_rem: 0,
            dualinh_lp_active: false,
            dualinh_gpu_pre: false,
            dualinh_skip_wg: false,
            dualinh_seed_wg: false,
            irred: false,
            nogood: false,
            nogood_max_depth: 4,
            nogood_table: None,
            t13_lift7_closed: OnceLock::new(),
            u13_lift7_closed: OnceLock::new(),
            ell: cur_ell,
            ell_fix,
            cascade_next: Vec::new(),
            cascade_final_ell: cur_ell,
            cascade_final_ell_fix: ell_fix,
            cascade_final_q_fix: if ell_fix > 1 { stage_q_fix } else { 1 },
            cascade_escalations: AtomicU64::new(0),
            orderly: parent.orderly,
            root_rank: Vec::new(),
            inv: Vec::new(),
            orderly_lvl: parent.orderly_lvl,
            orderly_leaf: false,
            root_t0: usize::MAX,
            tau1_time: Vec::new(),
            rank1: Vec::new(),
            hp1: parent.hp1,
            ratio: Vec::new(),
            inb_prod: parent.inb_prod,
            val_q: parent.val_q.clone(),
            val_q_forb: Vec::new(),
            pp_e: parent.pp_e,
            timed_out_hit: AtomicBool::new(false),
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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LiftStepOutcome {
    Continue,
    Stop,
    BudgetExceeded,
}

/// Core recursive fiber-lift check with 256-bit (`[u64; 4]`) incremental witness filtering,
/// optional joint `mod-ell` CDCL SAT escalation (`LR_SAT_JOINT`), and specialized innermost-coordinate loop.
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
    let q_start = ctx.levels[step_idx].q;
    let rem_steps = &ctx.steps[step_idx..];
    if ctx.sat_joint > 0 && rem_steps.len() >= 2 {
        let ell_rem: u32 = rem_steps.iter().copied().product();
        let odd_steps = rem_steps.iter().filter(|&&c| c >= 3).count();
        let pow2_part = ell_rem & ell_rem.wrapping_neg();
        let auto_worthy = ctx.sat_joint >= 2
            || odd_steps >= 2
            || (pow2_part <= 4 && rem_steps.len() >= 3);
        let can_joint = auto_worthy
            && ell_rem > 1
            && ell_rem <= 256
            && (ell_rem & (ell_rem - 1)) != 0
            && crate::math::gcd(ell_rem, q_start) == 1
            && (step_idx == 0 || !ctx.fix0[step_idx]);
        if can_joint {
            let ell_fix_factor = if step_idx == 0 && ctx.ell_fix > 1 {
                ctx.ell_fix
            } else {
                1
            };
            let saved_surv = stats.survivors.len();
            if ctx.sat_joint >= 2 {
                use crate::sat_lift::SatLiftOutcome;
                match run_sat_joint_lift(
                    ctx,
                    q_start,
                    ell_rem,
                    ell_fix_factor,
                    &v_parent[..n],
                    stats,
                    stop,
                    max_surv,
                    deadline,
                    1_000_000,
                )
                .0
                {
                    SatLiftOutcome::Continue => return true,
                    SatLiftOutcome::FoundStop | SatLiftOutcome::Stopped => return false,
                    SatLiftOutcome::BudgetExceeded => {
                        stats.survivors.truncate(saved_surv);
                    }
                }
            } else {
                // Auto mode (`LR_SAT_JOINT=1`): try fast step-by-step lifting first with a small
                // intermediate budget; if enumeration blows up, escalate to joint `mod-ell` CDCL SAT.
                let step_lift_cap: u64 = if rem_steps.len() == 2 && rem_steps[0] >= 3 {
                    16_384
                } else {
                    4_096
                };
                let budget = Some((
                    stats.lift_checks.saturating_add(step_lift_cap),
                    stats.lift_prunes.saturating_add(65_536),
                ));
                match lift_step_search_inner(
                    ctx,
                    step_idx,
                    v_parent,
                    u_buf,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                    budget,
                ) {
                    LiftStepOutcome::Continue => return true,
                    LiftStepOutcome::Stop => return false,
                    LiftStepOutcome::BudgetExceeded => {
                        stats.survivors.truncate(saved_surv);
                        use crate::sat_lift::SatLiftOutcome;
                        // Bounded conflict budget in auto mode (`LR_SAT_JOINT=1`): Stage 1 kills in
                        // <= 4k conflicts and productive Stage 2 closes in 5k-45k; capping at 60k
                        // prevents multi-second Stage 2 stalls (e.g. k=20 p=113) and falls back
                        // cleanly to unbudgeted step-by-step `dom_dfs_prime_lift`.
                        match run_sat_joint_lift(
                            ctx,
                            q_start,
                            ell_rem,
                            ell_fix_factor,
                            &v_parent[..n],
                            stats,
                            stop,
                            max_surv,
                            deadline,
                            60_000,
                        )
                        .0
                        {
                            SatLiftOutcome::Continue => return true,
                            SatLiftOutcome::FoundStop | SatLiftOutcome::Stopped => return false,
                            SatLiftOutcome::BudgetExceeded => {
                                stats.survivors.truncate(saved_surv);
                            }
                        }
                    }
                }
            }
        }
    }
    matches!(
        lift_step_search_inner(ctx, step_idx, v_parent, u_buf, stats, stop, max_surv, deadline, None),
        LiftStepOutcome::Continue
    )
}

#[allow(clippy::too_many_arguments)]
fn lift_step_search_inner(
    ctx: &ChainContext,
    step_idx: usize,
    v_parent: &[u32; MAX_N],
    u_buf: &mut [u32; MAX_N],
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
    joint_budget: Option<(u64, u64)>,
) -> LiftStepOutcome {
    if let Some((chk_lim, pr_lim)) = joint_budget {
        if stats.lift_checks >= chk_lim || stats.lift_prunes >= pr_lim {
            return LiftStepOutcome::BudgetExceeded;
        }
    }
    let n = ctx.ct.n;
    let c = ctx.steps[step_idx];
    let fix0 = ctx.fix0[step_idx];
    let q_old = ctx.levels[step_idx].q;
    let lvl = &ctx.levels[step_idx + 1];
    let is_last_step = step_idx + 1 == ctx.steps.len();

    let c_dom_ok = (5..=8).contains(&c) || (ctx.dom3 && c == 3);
    if ctx.dom_lift && (is_last_step || ctx.dom_mid) && c_dom_ok && crate::math::is_prime(c) && !q_old.is_multiple_of(c) {
        if is_last_step && n == 13 && c == 7 && ctx.use_ext {
            if is_tight_lift_mod_q(&v_parent[..13], q_old as u64) {
                match ctx.t13_lift7_closed.get() {
                    Some(&true) => return LiftStepOutcome::Continue,
                    Some(&false) => {}
                    None => {
                        let mut canon = [0u32; 13];
                        for i in 0..13 {
                            canon[i] = ((i as u32) + 1) % q_old;
                        }
                        let mut dummy_stats = LocalStats::default();
                        match dom_dfs_prime_lift(ctx, step_idx, true, lvl, c, q_old, &canon, &mut dummy_stats, stop, 1, deadline, None, None) {
                            Ok(true) => {
                                let _ = ctx.t13_lift7_closed.set(true);
                                stats.lift_checks += dummy_stats.lift_checks;
                                stats.fast_witness_hits += dummy_stats.fast_witness_hits;
                                stats.full_witness_hits += dummy_stats.full_witness_hits;
                                stats.few_except_hits += dummy_stats.few_except_hits;
                                stats.coset_wshift_hits += dummy_stats.coset_wshift_hits;
                                stats.gcd_hits += dummy_stats.gcd_hits;
                                return LiftStepOutcome::Continue;
                            }
                            Ok(false) => {
                                let _ = ctx.t13_lift7_closed.set(false);
                            }
                            Err(_) => return LiftStepOutcome::Stop,
                        }
                    }
                }
            } else if is_tight_variant_u13_mod_q(&v_parent[..13], q_old as u64) {
                match ctx.u13_lift7_closed.get() {
                    Some(&true) => return LiftStepOutcome::Continue,
                    Some(&false) => {}
                    None => {
                        let mut canon = [0u32; 13];
                        for i in 0..13 {
                            canon[i] = (U13_TIGHT_BASE[i] as u32) % q_old;
                        }
                        let mut dummy_stats = LocalStats::default();
                        match dom_dfs_prime_lift(ctx, step_idx, true, lvl, c, q_old, &canon, &mut dummy_stats, stop, 1, deadline, None, None) {
                            Ok(true) => {
                                let _ = ctx.u13_lift7_closed.set(true);
                                stats.lift_checks += dummy_stats.lift_checks;
                                stats.fast_witness_hits += dummy_stats.fast_witness_hits;
                                stats.full_witness_hits += dummy_stats.full_witness_hits;
                                stats.few_except_hits += dummy_stats.few_except_hits;
                                stats.coset_wshift_hits += dummy_stats.coset_wshift_hits;
                                stats.gcd_hits += dummy_stats.gcd_hits;
                                return LiftStepOutcome::Continue;
                            }
                            Ok(false) => {
                                let _ = ctx.u13_lift7_closed.set(false);
                            }
                            Err(_) => return LiftStepOutcome::Stop,
                        }
                    }
                }
            }
        }
        if is_last_step && !fix0 && ctx.sat_lift > 0 && joint_budget.is_none() {
            return if dispatch_final_dom_or_sat(ctx, step_idx, lvl, c, q_old, &v_parent[..n], stats, stop, max_surv, deadline) {
                LiftStepOutcome::Continue
            } else {
                LiftStepOutcome::Stop
            };
        }
        let dom_b = joint_budget.map(|(chk_lim, _)| chk_lim.saturating_sub(stats.lift_checks));
        return match dom_dfs_prime_lift(ctx, step_idx, is_last_step, lvl, c, q_old, &v_parent[..n], stats, stop, max_surv, deadline, dom_b, joint_budget) {
            Ok(true) => LiftStepOutcome::Continue,
            Ok(false) => {
                if max_surv == 1 || stats.survivors.len() >= max_surv || stop.load(Ordering::Relaxed) {
                    LiftStepOutcome::Stop
                } else {
                    LiftStepOutcome::Continue
                }
            }
            Err(DomAbort::Budget) => LiftStepOutcome::BudgetExceeded,
            Err(DomAbort::Stopped) => LiftStepOutcome::Stop,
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
        non_div: usize,
        c_div_check: u32,
        eff_max_e: usize,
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
        local_budget: Option<(u64, u64)>,
        joint_budget: Option<(u64, u64)>,
    ) -> LiftStepOutcome {
        let n = ctx.ct.n;
        // Domain-level few_except / gcd lookahead: if even making every remaining coordinate
        // non-divisible by prime `c` still leaves `<= eff_max_e` non-divisible coordinates,
        // every completion in this subtree is killed by `check_div_obstruction`.
        if c_div_check != 0 && non_div + (n - coord) <= eff_max_e {
            if non_div + (n - coord) <= 1 {
                stats.gcd_hits += 1;
            } else {
                stats.few_except_hits += 1;
            }
            return LiftStepOutcome::Continue;
        }
        let base = v_parent[coord];
        // Lift-subtree prune: a witness time good for the chosen coordinates and for every
        // lift of every remaining coordinate makes all completions proper.
        if LIFT_PRUNE.load(Ordering::Relaxed) {
            let sf = &suf[coord];
            if ((m0 & sf[0]) | (m1 & sf[1]) | (m2 & sf[2]) | (m3 & sf[3])) != 0 {
                stats.lift_prunes += 1;
                if let Some((_, pr_lim)) = local_budget {
                    if stats.lift_prunes >= pr_lim {
                        return LiftStepOutcome::BudgetExceeded;
                    }
                }
                if (stats.lift_prunes & 0x3FFF) == 0 {
                    if stop.load(Ordering::Relaxed) {
                        return LiftStepOutcome::Stop;
                    }
                    if let Some(dl) = deadline {
                        if Instant::now() >= dl {
                            ctx.timed_out_hit.store(true, Ordering::Relaxed);
                            stop.store(true, Ordering::Relaxed);
                            return LiftStepOutcome::Stop;
                        }
                    }
                }
                return LiftStepOutcome::Continue;
            }
        }
        if coord + 1 == n {
            if let Some((chk_lim, _)) = local_budget {
                if stats.lift_checks >= chk_lim {
                    return LiftStepOutcome::BudgetExceeded;
                }
            }
            // Specialized innermost coordinate loop (no recursion overhead).
            // Use `< c` rather than `== 0` so even `c` (e.g. `c = 2`) with odd `lift_checks` never skips polling.
            if (stats.lift_checks & 0x3FFF) < (c as u64) {
                if stop.load(Ordering::Relaxed) {
                    return LiftStepOutcome::Stop;
                }
                if let Some(dl) = deadline {
                    if Instant::now() >= dl {
                        ctx.timed_out_hit.store(true, Ordering::Relaxed);
                        stop.store(true, Ordering::Relaxed);
                        return LiftStepOutcome::Stop;
                    }
                }
            }
            let any_hot = (m0 | m1 | m2 | m3) != 0;
            for a in 0..c {
                let ui = base + a * q_old;
                if c_div_check != 0 {
                    let tot_nd = non_div + usize::from(ui % c_div_check != 0);
                    if tot_nd <= eff_max_e {
                        if tot_nd <= 1 {
                            stats.gcd_hits += 1;
                        } else {
                            stats.few_except_hits += 1;
                        }
                        continue;
                    }
                }
                u_buf[coord] = ui;
                stats.lift_checks += 1;
                if any_hot {
                    let g = unsafe { *lvl.good4.get_unchecked(ui as usize) };
                    if ((m0 & g[0]) | (m1 & g[1]) | (m2 & g[2]) | (m3 & g[3])) != 0 {
                        stats.fast_witness_hits += 1;
                        continue;
                    }
                }
                if let Some(obs) = lvl.check_div_obstruction_full(
                    &u_buf[..n],
                    ctx.use_ext,
                    ctx.use_wshift,
                    ctx.use_coset_wshift,
                ) {
                    match obs {
                        crate::math::DivObstruction::GcdFail { .. } => stats.gcd_hits += 1,
                        crate::math::DivObstruction::FewOrStockWShift(_) => stats.few_except_hits += 1,
                        crate::math::DivObstruction::CosetWShift(_) => stats.coset_wshift_hits += 1,
                    }
                    continue;
                }
                if lvl.n_chunks > 4 && lvl.find_witness_from_chunk(&u_buf[..n], 4).is_some() {
                    stats.full_witness_hits += 1;
                    continue;
                }
                // Survived this level!
                if tight_orbit_closed_at_q(ctx, &u_buf[..n], lvl.q) {
                    continue;
                }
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
                        return LiftStepOutcome::Stop;
                    }
                } else {
                    let next_parent = *u_buf;
                    let mut child_buf = [0u32; MAX_N];
                    let sub = lift_step_search_inner(
                        ctx,
                        step_idx + 1,
                        &next_parent,
                        &mut child_buf,
                        stats,
                        stop,
                        max_surv,
                        deadline,
                        joint_budget,
                    );
                    if sub != LiftStepOutcome::Continue {
                        return sub;
                    }
                }
            }
            return LiftStepOutcome::Continue;
        }

        let rem_after = n - 1 - coord;
        for a in 0..c {
            if stop.load(Ordering::Relaxed) {
                return LiftStepOutcome::Stop;
            }
            let ui = base + a * q_old;
            let next_non_div = if c_div_check != 0 {
                let nd = non_div + usize::from(ui % c_div_check != 0);
                if nd + rem_after <= eff_max_e {
                    if nd + rem_after <= 1 {
                        stats.gcd_hits += 1;
                    } else {
                        stats.few_except_hits += 1;
                    }
                    continue;
                }
                nd
            } else {
                0
            };
            u_buf[coord] = ui;
            let g = unsafe { *lvl.good4.get_unchecked(ui as usize) };
            let sub = coord_rec(
                ctx,
                step_idx,
                lvl,
                c,
                q_old,
                is_last_step,
                coord + 1,
                next_non_div,
                c_div_check,
                eff_max_e,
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
                local_budget,
                joint_budget,
            );
            if sub != LiftStepOutcome::Continue {
                return sub;
            }
        }
        LiftStepOutcome::Continue
    }

    let c_div_check = if crate::math::is_prime(c) && !q_old.is_multiple_of(c) {
        c
    } else {
        0
    };
    let eff_max_e: usize = if c_div_check != 0 {
        if ctx.use_ext {
            crate::math::few_except_max_e(n as u32, c_div_check).max(1) as usize
        } else {
            1
        }
    } else {
        0
    };
    let suf = lift_suffix_masks(n, c, q_old, v_parent, lvl);

    let run_coord = |stats: &mut LocalStats,
                     u_buf: &mut [u32; MAX_N],
                     loc_b: Option<(u64, u64)>|
     -> LiftStepOutcome {
        if fix0 {
            let ui = v_parent[0];
            u_buf[0] = ui;
            let g = unsafe { *lvl.good4.get_unchecked(ui as usize) };
            if n == 1 {
                return LiftStepOutcome::Continue;
            }
            let init_nd = if c_div_check != 0 {
                usize::from(ui % c_div_check != 0)
            } else {
                0
            };
            coord_rec(
                ctx,
                step_idx,
                lvl,
                c,
                q_old,
                is_last_step,
                1,
                init_nd,
                c_div_check,
                eff_max_e,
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
                loc_b,
                joint_budget,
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
                0,
                c_div_check,
                eff_max_e,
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
                loc_b,
                joint_budget,
            )
        }
    };

    // Divisible prime-step CEGAR SAT escalation (`c | q_old`, `c ∈ {3, 5, 7}`):
    // handles prime-power lifts like `×5` on `M = 625` (`5 | 11250`), `×3` on `729`/`243`,
    // `×7` on `343`, and repeated-prime chain steps (`3 | 6*p`).
    if ctx.sat_lift > 0
        && (3..=7).contains(&c)
        && crate::math::is_prime(c)
        && q_old.is_multiple_of(c)
        && joint_budget.is_none()
    {
        use crate::sat_lift::SatLiftOutcome;
        let saved_surv = stats.survivors.len();
        if ctx.sat_lift >= 2 {
            match run_sat_divisible_lift(
                ctx,
                step_idx,
                is_last_step,
                lvl,
                c,
                q_old,
                &v_parent[..n],
                fix0,
                stats,
                stop,
                max_surv,
                deadline,
                1_000_000,
            )
            .0
            {
                SatLiftOutcome::Continue => return LiftStepOutcome::Continue,
                SatLiftOutcome::FoundStop | SatLiftOutcome::Stopped => return LiftStepOutcome::Stop,
                SatLiftOutcome::BudgetExceeded => {
                    stats.survivors.truncate(saved_surv);
                }
            }
        } else {
            let probe_b = Some((
                stats.lift_checks.saturating_add(4_096),
                stats.lift_prunes.saturating_add(16_384),
            ));
            match run_coord(stats, u_buf, probe_b) {
                LiftStepOutcome::Continue => return LiftStepOutcome::Continue,
                LiftStepOutcome::Stop => return LiftStepOutcome::Stop,
                LiftStepOutcome::BudgetExceeded => {
                    stats.survivors.truncate(saved_surv);
                    match run_sat_divisible_lift(
                        ctx,
                        step_idx,
                        is_last_step,
                        lvl,
                        c,
                        q_old,
                        &v_parent[..n],
                        fix0,
                        stats,
                        stop,
                        max_surv,
                        deadline,
                        1_000_000,
                    )
                    .0
                    {
                        SatLiftOutcome::Continue => return LiftStepOutcome::Continue,
                        SatLiftOutcome::FoundStop | SatLiftOutcome::Stopped => return LiftStepOutcome::Stop,
                        SatLiftOutcome::BudgetExceeded => {
                            stats.survivors.truncate(saved_surv);
                        }
                    }
                }
            }
        }
    }

    run_coord(stats, u_buf, joint_budget)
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
    check_level1_tuple_ex(ctx, acc, false, stats, stop, max_surv, deadline)
}

#[inline(always)]
fn splitmix64_mix(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Canonical order-independent 128-bit fingerprint of an L1-cover tuple `acc[..n]` mod `p`.
/// Combined across tuples, threads, GPU batches, and shards via `wrapping_add` (mod 2^128),
/// yielding a commutative, associative, shard-additive multiset hash.
#[inline(always)]
fn l1_tuple_hash128(n: usize, p: u32, acc: &[u32; MAX_N]) -> u128 {
    let mut s = [0u32; MAX_N];
    s[..n].copy_from_slice(&acc[..n]);
    s[..n].sort_unstable();
    let mut h0: u64 = 0x243f_6a88_85a3_08d3 ^ ((n as u64) << 32) ^ (p as u64);
    let mut h1: u64 = 0x1319_8a2e_0370_7344 ^ ((p as u64) << 32) ^ (n as u64);
    for &x in &s[..n] {
        let v = x as u64;
        h0 = splitmix64_mix(h0 ^ v.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        h1 = splitmix64_mix(h1 ^ v.wrapping_mul(0xd1b5_4a32_d192_ed03).wrapping_add(0x517c_c1b7_2722_0a95));
    }
    ((splitmix64_mix(h1 ^ 0xa076_1d64_78bd_642f) as u128) << 64)
        | (splitmix64_mix(h0 ^ 0xe703_7ed1_a0b4_28db) as u128)
}

#[inline(always)]
fn inb_prod_exceeded(ctx: &ChainContext, acc: &[u32; MAX_N], depth: usize) -> bool {
    if ctx.pp_e > 0 {
        let mut s = 0u32;
        let lim = ctx.pp_e as u32;
        let vq = &ctx.val_q;
        for i in 0..depth {
            s += vq[acc[i] as usize] as u32;
            if s >= lim {
                return true;
            }
        }
        false
    } else {
        let mut prod = 1u64;
        let p64 = ctx.ct.p as u64;
        for i in 0..depth {
            prod = (prod * (acc[i] as u64)) % p64;
            if prod == 0 {
                return true;
            }
        }
        false
    }
}

/// Checks `inb_prod` valuation budget for `acc[0..depth]`. Returns `true` to prune if
/// `∑ v_q(acc[i]) >= e`; otherwise, once `depth >= min_prop_depth`, forbids every speed
/// `v` with `v_q(v) > (e - 1) - ∑ v_q` since no valid `inBProd` completion can contain it.
#[inline(always)]
fn inb_prod_check_and_forb_small<const NW: usize>(
    ctx: &ChainContext,
    acc: &[u32; MAX_N],
    depth: usize,
    forb: &mut SmallBitSet<NW>,
) -> bool {
    if !ctx.inb_prod {
        return false;
    }
    if ctx.pp_e > 0 {
        let mut s = 0u32;
        let lim = ctx.pp_e as u32;
        let vq = &ctx.val_q;
        for i in 0..depth {
            s += vq[acc[i] as usize] as u32;
            if s >= lim {
                return true;
            }
        }
        if s > 0 && (!ctx.orderly || depth >= ctx.min_prop_depth()) {
            let rem_vq = (lim - 1 - s) as usize;
            let add = SmallBitSet::<NW>::from_bitset(&ctx.val_q_forb[rem_vq]);
            *forb = forb.or(&add);
        }
        false
    } else {
        inb_prod_exceeded(ctx, acc, depth)
    }
}

#[inline(always)]
fn inb_prod_check_and_forb_bitset(
    ctx: &ChainContext,
    acc: &[u32; MAX_N],
    depth: usize,
    forb: &mut BitSet,
) -> bool {
    if !ctx.inb_prod {
        return false;
    }
    if ctx.pp_e > 0 {
        let mut s = 0u32;
        let lim = ctx.pp_e as u32;
        let vq = &ctx.val_q;
        for i in 0..depth {
            s += vq[acc[i] as usize] as u32;
            if s >= lim {
                return true;
            }
        }
        if s > 0 && (!ctx.orderly || depth >= ctx.min_prop_depth()) {
            let rem_vq = (lim - 1 - s) as usize;
            *forb = forb.or(&ctx.val_q_forb[rem_vq], ctx.ct.cov_nw);
        }
        false
    } else {
        inb_prod_exceeded(ctx, acc, depth)
    }
}

#[inline(always)]
fn check_level1_tuple_ex(
    ctx: &ChainContext,
    acc: &[u32; MAX_N],
    skip_leaf_dedupe: bool,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    let n = ctx.ct.n;
    if ctx.inb_prod && inb_prod_exceeded(ctx, acc, n) {
        return true;
    }
    if !skip_leaf_dedupe && ctx.orderly_leaf && !leaf_is_canonical(ctx, acc, n, stats) {
        stats.leaf_dups += 1;
        return true;
    }
    #[inline]
    fn check_level1_empty_steps(
        stage_ctx: &ChainContext,
        acc: &[u32; MAX_N],
        stats: &mut LocalStats,
        stop: &AtomicBool,
        max_surv: usize,
        deadline: Option<Instant>,
        record_survivor: bool,
    ) -> (bool, bool) {
        let n = stage_ctx.ct.n;
        let lvl = &stage_ctx.levels[0];
        if lvl.find_witness(&acc[..n]).is_some() {
            stats.fast_witness_hits += 1;
            return (true, false);
        }
        if let Some(obs) = lvl.check_div_obstruction_full(
            &acc[..n],
            stage_ctx.use_ext,
            stage_ctx.use_wshift,
            stage_ctx.use_coset_wshift,
        ) {
            match obs {
                crate::math::DivObstruction::GcdFail { .. } => stats.gcd_hits += 1,
                crate::math::DivObstruction::FewOrStockWShift(_) => stats.few_except_hits += 1,
                crate::math::DivObstruction::CosetWShift(_) => stats.coset_wshift_hits += 1,
            }
            return (true, false);
        }
        if record_survivor
            && tight_orbit_closed_at_q(stage_ctx, &acc[..n], lvl.q)
        {
            return (true, false);
        }
        if record_survivor
            && stage_ctx.u19_lift5
            && n == 19
            && is_tight_variant_u19_mod_q(&acc[..19], lvl.q as u64)
            && check_u19_lift5_closes(stage_ctx, &acc[..19], stats, stop, deadline)
        {
            return (true, false);
        }
        if record_survivor {
            stats.survivors.push(acc[..n].to_vec());
            if max_surv == 1 || stats.survivors.len() >= max_surv {
                stop.store(true, Ordering::Relaxed);
                return (false, true);
            }
        }
        (true, true)
    }

    stats.level1_covers += 1;
    stats.l1_hash = stats.l1_hash.wrapping_add(l1_tuple_hash128(n, ctx.ct.p, acc));
    if !ctx.steps.is_empty() && tight_orbit_closed_at_q(ctx, &acc[..n], ctx.ct.p) {
        return true;
    }
    let mut u_buf = [0u32; MAX_N];
    if ctx.cascade_next.is_empty() {
        if ctx.steps.is_empty() {
            return check_level1_empty_steps(ctx, acc, stats, stop, max_surv, deadline, true).0;
        }
        return lift_step_search(ctx, 0, acc, &mut u_buf, stats, stop, max_surv, deadline);
    }
    // Automated smallest-level-first cascade: test cheap sub-levels first and escalate only surviving
    // level-1 covers to higher levels (constructed lazily via OnceLock).
    let stage0_survived = if ctx.steps.is_empty() {
        let (cont, surv) = check_level1_empty_steps(ctx, acc, stats, stop, max_surv, deadline, false);
        if !cont {
            return false;
        }
        surv
    } else {
        let mut probe_stats = LocalStats::default();
        let probe_stop = AtomicBool::new(false);
        let _ = lift_step_search(ctx, 0, acc, &mut u_buf, &mut probe_stats, &probe_stop, 1, deadline);
        stats.lift_checks += probe_stats.lift_checks;
        stats.lift_prunes += probe_stats.lift_prunes;
        stats.fast_witness_hits += probe_stats.fast_witness_hits;
        stats.full_witness_hits += probe_stats.full_witness_hits;
        stats.gcd_hits += probe_stats.gcd_hits;
        stats.few_except_hits += probe_stats.few_except_hits;
        stats.coset_wshift_hits += probe_stats.coset_wshift_hits;
        if stop.load(Ordering::Relaxed) {
            return false;
        }
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                ctx.timed_out_hit.store(true, Ordering::Relaxed);
                stop.store(true, Ordering::Relaxed);
                return false;
            }
        }
        !probe_stats.survivors.is_empty()
    };
    if !stage0_survived {
        return true;
    }
    ctx.cascade_escalations.fetch_add(1, Ordering::Relaxed);
    let n_next = ctx.cascade_next.len();
    for (idx, (st_steps, cell)) in ctx.cascade_next.iter().enumerate() {
        let stage_ctx = cell.get_or_init(|| Box::new(ChainContext::new_lift_stage(ctx, st_steps)));
        if idx + 1 == n_next {
            if stage_ctx.steps.is_empty() {
                return check_level1_empty_steps(stage_ctx, acc, stats, stop, max_surv, deadline, true).0;
            }
            return lift_step_search(stage_ctx, 0, acc, &mut u_buf, stats, stop, max_surv, deadline);
        }
        let stage_survived = if stage_ctx.steps.is_empty() {
            let (cont, surv) = check_level1_empty_steps(stage_ctx, acc, stats, stop, max_surv, deadline, false);
            if !cont {
                return false;
            }
            surv
        } else {
            let mut mid_stats = LocalStats::default();
            let mid_stop = AtomicBool::new(false);
            let _ = lift_step_search(stage_ctx, 0, acc, &mut u_buf, &mut mid_stats, &mid_stop, 1, deadline);
            stats.lift_checks += mid_stats.lift_checks;
            stats.lift_prunes += mid_stats.lift_prunes;
            stats.fast_witness_hits += mid_stats.fast_witness_hits;
            stats.full_witness_hits += mid_stats.full_witness_hits;
            stats.gcd_hits += mid_stats.gcd_hits;
            stats.few_except_hits += mid_stats.few_except_hits;
            stats.coset_wshift_hits += mid_stats.coset_wshift_hits;
            if stop.load(Ordering::Relaxed) {
                return false;
            }
            if let Some(dl) = deadline {
                if Instant::now() >= dl {
                    ctx.timed_out_hit.store(true, Ordering::Relaxed);
                    stop.store(true, Ordering::Relaxed);
                    return false;
                }
            }
            !mid_stats.survivors.is_empty()
        };
        if !stage_survived {
            return true;
        }
    }
    true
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
        if ctx.inv[v] == 0 {
            continue;
        }
        let mut f = BitSet::ZERO;
        for &r16 in r {
            f.set(fold_mod(v as u64 * r16 as u64, p));
            let inv_r = ctx.inv[r16 as usize];
            if inv_r != 0 {
                f.set(fold_mod(v as u64 * inv_r as u64, p));
            }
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
    let p64 = ctx.ct.p as u64;
    let r_rho = acc[1] as usize;
    let ir = fold_mod(ctx.inv[r_rho] as u64, p64);
    let lo = if full { 0 } else { depth - 1 };
    let mut pre = BitSet::ZERO;
    for i in 0..depth { pre.set(acc[i] as usize); }
    for si in 0..depth {
        let s = acc[si] as usize;
        if s == 1 || ctx.inv[s] == 0 { continue; }
        let b = if ir != 0 { ra[s * hp1 + ir] as usize } else { fold_mod(s as u64 * r_rho as u64, p64) }; // fold(s * r_rho)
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
#[inline(never)]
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
        if s == 1 || ctx.inv[s] == 0 {
            continue;
        }
        let b1 = if ir != 0 { ra[s * hp1 + ir] as usize } else { fold_mod(s as u64 * acc[1] as u64, p64) };
        if !pre.test(b1) {
            continue;
        }
        let b2 = if is != 0 { ra[s * hp1 + is] as usize } else { fold_mod(s as u64 * acc[2] as u64, p64) };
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
        if s == 1 || ctx.inv[s] == 0 {
            continue;
        }
        let b1 = if ir != 0 { ra[s * hp1 + ir] as usize } else { fold_mod(s as u64 * r_rho as u64, p64) };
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
    if ctx.inv[r_rho] != 0 {
        if full {
            for bi in 0..depth {
                let x = ra[acc[bi] as usize * hp1 + r_rho] as usize;
                if x > 1 && ctx.inv[x] != 0 && (0..depth).any(|ai| rk1[ra[acc[ai] as usize * hp1 + x] as usize] < sigma) {
                    set_word_bit(out_w, x);
                }
            }
        } else {
            let x_new = ra[new_v * hp1 + r_rho] as usize;
            if x_new > 1
                && ctx.inv[x_new] != 0
                && (0..depth).any(|ai| rk1[ra[acc[ai] as usize * hp1 + x_new] as usize] < sigma)
            {
                set_word_bit(out_w, x_new);
            }
            for bi in 0..lo {
                let x = ra[acc[bi] as usize * hp1 + r_rho] as usize;
                if x > 1 && ctx.inv[x] != 0 && rk1[ra[new_v * hp1 + x] as usize] < sigma {
                    set_word_bit(out_w, x);
                }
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
#[inline(never)]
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
        if s == 1 || ctx.inv[s] == 0 {
            continue;
        }
        let b1 = if ir != 0 { ra[s * hp1 + ir] as usize } else { fold_mod(s as u64 * r_rho as u64, p64) };
        let b2 = if is != 0 { ra[s * hp1 + is] as usize } else { fold_mod(s as u64 * s_sigma as u64, p64) };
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
    if ctx.inv[r_rho] != 0 {
        for bi in 0..depth {
            let x = ra[acc[bi] as usize * hp1 + r_rho] as usize;
            if x <= 1 || ctx.inv[x] == 0 {
                continue;
            }
            let b2 = if is != 0 { ra[x * hp1 + is] as usize } else { fold_mod(x as u64 * s_sigma as u64, p64) };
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

#[inline]
fn compute_gpu_item_orderly(
    ctx: &ChainContext,
    acc: &[u32; MAX_N],
    depth: usize,
    stats: &mut LocalStats,
) -> (u16, u16, u16, u16, u16) {
    if ctx.orderly_lvl >= 3 && depth >= 2 {
        let r = ctx.root_rank[acc[1] as usize];
        if ctx.root_t0 != usize::MAX && (r as usize) < ctx.ct.coverers[ctx.root_t0].len() {
            if ctx.orderly_lvl >= 4 && depth >= 3 && (r as usize) < ctx.tau1_time.len() {
                let t1_val = ctx.tau1_time[r as usize];
                let t1_u16 = if t1_val == usize::MAX { 0xFFFF } else { t1_val as u16 };
                let sig = ctx.rank1[r as usize][acc[2] as usize];
                if ctx.orderly_lvl >= 5 && depth >= 4 && sig != u16::MAX {
                    ensure_o5(ctx, r, sig, stats);
                    let t2_val = stats.o5_t2;
                    let t2_u16 = if t2_val == usize::MAX { 0xFFFF } else { t2_val as u16 };
                    let tau = if t2_val == usize::MAX {
                        0xFFFF
                    } else {
                        stats.o5_rank2[acc[3] as usize]
                    };
                    return (r, sig, t1_u16, tau, t2_u16);
                }
                return (r, sig, t1_u16, 0xFFFF, 0xFFFF);
            }
            return (r, 0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF);
        }
    }
    (0, 0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF)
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
        if ctx.inv[s] == 0 { continue; }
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
    if slack > top[0] || slack >= top[rem - 1] {
        return false;
    }
    let min_c = top[rem - 1] - slack;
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

#[inline]
fn pad_minimal_cover(
    ctx: &ChainContext,
    rem: usize,
    start_v: usize,
    acc: &mut [u32; MAX_N],
    depth: usize,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    if rem == 0 {
        return check_level1_tuple_ex(ctx, acc, true, stats, stop, max_surv, deadline);
    }
    let half = ctx.ct.half;
    for v in start_v..=half {
        acc[depth] = v as u32;
        if !pad_minimal_cover(ctx, rem - 1, v, acc, depth + 1, stats, stop, max_surv, deadline) {
            return false;
        }
    }
    true
}

#[inline]
fn pad_minimal_cover_from_acc<const NW: usize>(
    ctx: &ChainContext,
    rem: usize,
    acc: &mut [u32; MAX_N],
    depth: usize,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    pad_minimal_cover(ctx, rem, 1, acc, depth, stats, stop, max_surv, deadline)
}

#[inline]
fn compute_multi_from_acc<const NW: usize>(
    ct: &CoverTables,
    acc: &[u32; MAX_N],
    depth: usize,
) -> SmallBitSet<NW> {
    let mut cov = SmallBitSet::<NW>::ZERO;
    let mut multi = SmallBitSet::<NW>::ZERO;
    for i in 0..depth {
        let m = &ct.masks[acc[i] as usize];
        let overlap = cov.and_bitset(m);
        multi = multi.or(&overlap);
        cov = cov.or_bitset(m);
    }
    multi
}

#[inline(always)]
fn irred_start_idx(ctx: &ChainContext) -> usize {
    if !ctx.orderly && ctx.fix0.first().copied().unwrap_or(false) {
        1
    } else {
        0
    }
}

#[inline]
fn is_prefix_irredundant_small<const NW: usize>(
    ct: &CoverTables,
    acc: &[u32; MAX_N],
    start_idx: usize,
    depth: usize,
    multi: &SmallBitSet<NW>,
) -> bool {
    for i in start_idx..depth {
        let s = acc[i] as usize;
        if SmallBitSet::<NW>::and_not_from_bitset(&ct.masks[s], multi).is_zero() {
            return false;
        }
    }
    true
}

#[inline(always)]
fn check_irred_add_small<const NW: usize>(
    ct: &CoverTables,
    acc: &[u32; MAX_N],
    start_idx: usize,
    depth: usize,
    covered: &SmallBitSet<NW>,
    multi: &SmallBitSet<NW>,
    v: usize,
) -> (bool, SmallBitSet<NW>) {
    let overlap = covered.and_bitset(&ct.masks[v]);
    let new_multi = multi.or(&overlap);
    for i in start_idx..depth {
        let s = acc[i] as usize;
        let ms = SmallBitSet::<NW>::from_bitset(&ct.masks[s]);
        if ms.and_not(&new_multi).is_zero() {
            return (false, new_multi);
        }
    }
    (true, new_multi)
}

#[inline]
fn irred_forbid_small<const NW: usize>(
    ct: &CoverTables,
    acc: &[u32; MAX_N],
    start_idx: usize,
    depth: usize,
    multi: &SmallBitSet<NW>,
    forb: &SmallBitSet<NW>,
    allowed_full: &BitSet,
) -> SmallBitSet<NW> {
    let mut add = SmallBitSet::<NW>::ZERO;
    let active = SmallBitSet::<NW>::and_not_from_bitset(allowed_full, forb);
    for i in start_idx..depth {
        let s = acc[i] as usize;
        let ms = SmallBitSet::<NW>::from_bitset(&ct.masks[s]);
        let uniq = ms.and_not(multi);
        let mut t0 = usize::MAX;
        let mut best_len = usize::MAX;
        for w in 0..NW {
            let mut bits = uniq.w[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let t = (w << 6) + b;
                let len = ct.coverers[t].len();
                if len < best_len {
                    best_len = len;
                    t0 = t;
                    if len <= 2 {
                        break;
                    }
                }
            }
            if best_len <= 2 {
                break;
            }
        }
        if t0 == usize::MAX {
            continue;
        }
        let mut cand = active.and_bitset(&ct.coverer_bits[t0]);
        cand = cand.and_not(&add);
        if cand.is_zero() {
            continue;
        }
        for w in 0..NW {
            let mut bits = uniq.w[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let t = (w << 6) + b;
                if t == t0 {
                    continue;
                }
                cand = cand.and_bitset(&ct.coverer_bits[t]);
                if cand.is_zero() {
                    break;
                }
            }
            if cand.is_zero() {
                break;
            }
        }
        add = add.or(&cand);
    }
    add
}

/// Fast register-resident `SmallBitSet<NW>` version of `handle_rem1` using bitset intersection.
#[inline(never)]
fn handle_rem1_small<const NW: usize>(
    ctx: &ChainContext,
    covered: &SmallBitSet<NW>,
    multi: &SmallBitSet<NW>,
    forb: &SmallBitSet<NW>,
    acc: &mut [u32; MAX_N],
    depth: usize,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    let ct = &ctx.ct;
    let uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, covered);
    if !uncov.is_zero() {
        let mut cand = SmallBitSet::<NW>::and_not_from_bitset(&ctx.allowed_full, forb);
        for wi in 0..NW {
            let mut uw = uncov.w[wi];
            while uw != 0 {
                let b = uw.trailing_zeros() as usize;
                uw &= uw - 1;
                let t = (wi << 6) + b;
                cand = cand.and_bitset(&ct.coverer_bits[t]);
                if cand.is_zero() {
                    return true;
                }
            }
        }
        for wi in 0..NW {
            let mut cw = cand.w[wi];
            while cw != 0 {
                let b = cw.trailing_zeros() as usize;
                cw &= cw - 1;
                let v = (wi << 6) + b;
                if ctx.irred && !check_irred_add_small::<NW>(ct, acc, irred_start_idx(ctx), depth, covered, multi, v).0 {
                    stats.irred_prunes += 1;
                    continue;
                }
                acc[depth] = v as u32;
                if !check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline) {
                    return false;
                }
            }
        }
        return true;
    }
    if ctx.irred {
        return pad_minimal_cover_from_acc::<NW>(ctx, 1, acc, depth, stats, stop, max_surv, deadline);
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

/// Exact bitset-intersection `rem == 2` solver bypassing `wgain`, recursion, and eager `O4`.
#[inline(never)]
fn handle_rem2_small<const NW: usize>(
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
    let uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, covered);
    let mut cur_avail = SmallBitSet::<NW>::and_not_from_bitset(&ctx.allowed_full, forb);
    if cur_avail.is_zero() {
        return true;
    }
    if uncov.is_zero() {
        for wi in 0..NW {
            let mut uw = cur_avail.w[wi];
            while uw != 0 {
                let b = uw.trailing_zeros() as usize;
                uw &= uw - 1;
                let u = (wi << 6) + b;
                let mut cand2 = cur_avail;
                cur_avail.w[wi] &= !(1u64 << b);
                acc[depth] = u as u32;
                if ctx.orderly_lvl >= 3 {
                    cand2 = cand2.and_not_bitset(&stats.of[u]);
                    if cand2.is_zero() {
                        continue;
                    }
                    if ctx.orderly_lvl >= 4 && depth + 1 >= 3 {
                        let mut o_forb = [0u64; NW];
                        collect_o4_forb_words(ctx, acc, depth + 1, false, &mut o_forb);
                        if ctx.orderly_lvl >= 5 && depth + 1 >= 4 {
                            collect_o5_forb_words(ctx, acc, depth + 1, false, stats, &mut o_forb);
                        }
                        let mut any_o = false;
                        for w2 in 0..NW {
                            if (cand2.w[w2] & o_forb[w2]) != 0 {
                                any_o = true;
                                cand2.w[w2] &= !o_forb[w2];
                            }
                        }
                        if any_o {
                            stats.o4_events += 1;
                        }
                        if cand2.is_zero() {
                            continue;
                        }
                    }
                }
                for w2 in 0..NW {
                    let mut cw = cand2.w[w2];
                    while cw != 0 {
                        let b2 = cw.trailing_zeros() as usize;
                        cw &= cw - 1;
                        acc[depth + 1] = ((w2 << 6) + b2) as u32;
                        if !check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline) {
                            return false;
                        }
                    }
                }
            }
        }
        return true;
    }

    // Pick minimum-degree uncovered time t0 (early-exit at deg == 0 or <= 2).
    let mut best_t = usize::MAX;
    let mut best_deg = u32::MAX;
    'find_t0: for wi in 0..NW {
        let mut uw = uncov.w[wi];
        while uw != 0 {
            let b = uw.trailing_zeros() as usize;
            uw &= uw - 1;
            let t = (wi << 6) + b;
            let d = cur_avail.count_and_bitset(&ct.coverer_bits[t]);
            if d == 0 {
                return true;
            }
            if d < best_deg {
                best_deg = d;
                best_t = t;
                if d <= 2 {
                    break 'find_t0;
                }
            }
        }
    }
    if best_t == usize::MAX {
        return true;
    }

    let cands_u = cur_avail.and_bitset(&ct.coverer_bits[best_t]);
    for wi in 0..NW {
        let mut uw = cands_u.w[wi];
        while uw != 0 {
            let b = uw.trailing_zeros() as usize;
            uw &= uw - 1;
            let u = (wi << 6) + b;
            let rem_u = uncov.and_not_bitset(&ct.masks[u]);
            let mut cand2 = cur_avail;
            cur_avail.w[wi] &= !(1u64 << b);
            if !rem_u.is_zero() {
                'intersect: for w2 in 0..NW {
                    let mut rw = rem_u.w[w2];
                    while rw != 0 {
                        let b2 = rw.trailing_zeros() as usize;
                        rw &= rw - 1;
                        let t = (w2 << 6) + b2;
                        cand2 = cand2.and_bitset(&ct.coverer_bits[t]);
                        if cand2.is_zero() {
                            break 'intersect;
                        }
                    }
                }
                if cand2.is_zero() {
                    continue;
                }
            }
            acc[depth] = u as u32;
            if ctx.orderly_lvl >= 3 {
                cand2 = cand2.and_not_bitset(&stats.of[u]);
                if cand2.is_zero() {
                    continue;
                }
                if ctx.orderly_lvl >= 4 && depth + 1 >= 3 {
                    let mut o_forb = [0u64; NW];
                    collect_o4_forb_words(ctx, acc, depth + 1, false, &mut o_forb);
                    if ctx.orderly_lvl >= 5 && depth + 1 >= 4 {
                        collect_o5_forb_words(ctx, acc, depth + 1, false, stats, &mut o_forb);
                    }
                    let mut any_o = false;
                    for w2 in 0..NW {
                        if (cand2.w[w2] & o_forb[w2]) != 0 {
                            any_o = true;
                            cand2.w[w2] &= !o_forb[w2];
                        }
                    }
                    if any_o {
                        stats.o4_events += 1;
                    }
                    if cand2.is_zero() {
                        continue;
                    }
                }
            }
            for w2 in 0..NW {
                let mut cw = cand2.w[w2];
                while cw != 0 {
                    let b2 = cw.trailing_zeros() as usize;
                    cw &= cw - 1;
                    acc[depth + 1] = ((w2 << 6) + b2) as u32;
                    if !check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline) {
                        return false;
                    }
                }
            }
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

/// Dual-guided MRV picker for `LR_DIBRANCH=1`: breaks min-degree ties by largest dual `y[t]`
/// and collects up to 64 allowed coverers sorted by descending `load[v]`.
#[inline(always)]
fn pick_mrv_dual_small<const NW: usize>(
    ct: &CoverTables,
    uncov: &SmallBitSet<NW>,
    forb: &SmallBitSet<NW>,
    depth: usize,
) -> (Option<(usize, u32)>, Option<([u16; 64], usize)>) {
    if depth >= 31 {
        return (pick_mrv_time_small(ct, uncov, forb), None);
    }
    DUALINH_TLS.with(|cell| {
        let d = cell.borrow();
        if !d.valid[depth] {
            return (pick_mrv_time_small(ct, uncov, forb), None);
        }
        let base = depth * DUALINH_DS;
        let mut best_t = usize::MAX;
        let mut best_deg = u32::MAX;
        let mut best_y = f64::NEG_INFINITY;
        for w in 0..NW {
            let mut uw = uncov.w[w];
            while uw != 0 {
                let bit = uw.trailing_zeros() as usize;
                uw &= uw - 1;
                let t = (w << 6) + bit;
                let deg = SmallBitSet::<NW>::count_bitset_and_not(&ct.coverer_bits[t], forb);
                if deg == 0 {
                    return (Some((t, 0)), None);
                }
                let yt = d.y[base + t];
                if deg < best_deg || (deg == best_deg && yt > best_y) {
                    best_deg = deg;
                    best_t = t;
                    best_y = yt;
                    if deg == 1 {
                        return (Some((best_t, best_deg)), None);
                    }
                }
            }
        }
        if best_t == usize::MAX {
            return (None, None);
        }
        if best_deg <= 64 {
            let mut items = [(0.0f64, 0u16); 64];
            let mut cnt = 0usize;
            for &v16 in &ct.coverers[best_t] {
                let v = v16 as usize;
                if !forb.test(v) {
                    items[cnt] = (d.load[base + v], v16);
                    cnt += 1;
                }
            }
            if cnt > 1 {
                items[..cnt].sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
            }
            let mut out = [0u16; 64];
            for i in 0..cnt {
                out[i] = items[i].1;
            }
            (Some((best_t, best_deg)), Some((out, cnt)))
        } else {
            (Some((best_t, best_deg)), None)
        }
    })
}

// ---------------- Inherited LP dual + dual fixing (`LR_DUALINH=R`) + optional subgradient (`LR_DISG`) ----------------
const DUALINH_DS: usize = 641;

struct DualInhState {
    y: Vec<f64>,
    load: Vec<f64>,
    tight: Vec<u16>,
    ub: [[u64; 10]; 32],
    sum: [f64; 32],
    valid: [bool; 32],
    lp: crate::lp::LpScratch,
    lp_act: crate::lp_active::ActiveLpScratch,
    lps: u64,
    lp_prunes: u64,
    inh_prunes: u64,
    dual_prunes: u64,
    fix_prunes: u64,
    sg_prunes: u64,
    gpu_pre_prunes: u64,
    gpu_pre_fixed: u64,
    repairs: u64,
    fixed: u64,
    lp_ns: u64,
    repair_ns: u64,
}

impl DualInhState {
    fn new() -> Self {
        Self {
            y: vec![0.0; 32 * DUALINH_DS],
            load: vec![0.0; 32 * DUALINH_DS],
            tight: vec![u16::MAX; 32 * DUALINH_DS],
            ub: [[0u64; 10]; 32],
            sum: [0.0; 32],
            valid: [false; 32],
            lp: crate::lp::LpScratch::new(),
            lp_act: crate::lp_active::ActiveLpScratch::new(),
            lps: 0,
            lp_prunes: 0,
            inh_prunes: 0,
            dual_prunes: 0,
            fix_prunes: 0,
            sg_prunes: 0,
            gpu_pre_prunes: 0,
            gpu_pre_fixed: 0,
            repairs: 0,
            fixed: 0,
            lp_ns: 0,
            repair_ns: 0,
        }
    }
}

impl Drop for DualInhState {
    fn drop(&mut self) {
        if self.lps > 0 && std::env::var("LR_DUALINH_STAT").is_ok() {
            eprintln!(
                "DUALINH lps={} lp_prunes={} inh_prunes={} dual_prunes={} fix_prunes={} sg_prunes={} gpu_pre_prunes={} gpu_pre_fixed={} repairs={} fixed={} lp_ms={:.2} repair_ms={:.2}",
                self.lps,
                self.lp_prunes,
                self.inh_prunes,
                self.dual_prunes,
                self.fix_prunes,
                self.sg_prunes,
                self.gpu_pre_prunes,
                self.gpu_pre_fixed,
                self.repairs,
                self.fixed,
                self.lp_ns as f64 * 1e-6,
                self.repair_ns as f64 * 1e-6,
            );
        }
    }
}

thread_local! {
    static DUALINH_TLS: std::cell::RefCell<DualInhState> = std::cell::RefCell::new(DualInhState::new());
}

#[inline(always)]
fn dualinh_reset() {
    DUALINH_TLS.with(|d| {
        d.borrow_mut().valid = [false; 32];
    });
}

#[inline(always)]
fn dualinh_raise<const NW: usize>(
    ct: &CoverTables,
    d: &mut DualInhState,
    base: usize,
    t: usize,
    forb: &SmallBitSet<NW>,
) -> f64 {
    let mut inc = f64::INFINITY;
    let mut arg = u16::MAX;
    for &v16 in &ct.coverers[t] {
        let v = v16 as usize;
        if !forb.test(v) {
            let sl = 1.0 - d.load[base + v];
            if sl < inc {
                inc = sl;
                arg = v16;
            }
        }
    }
    d.tight[base + t] = arg;
    if arg == u16::MAX {
        return f64::INFINITY;
    }
    if inc > 1e-12 {
        d.y[base + t] += inc;
        for &v16 in &ct.coverers[t] {
            d.load[base + v16 as usize] += inc;
        }
        return inc;
    }
    0.0
}

/// Dual reduced-cost fixing: forbid allowed `v` with `load[v] < sum - (rem - 1)` and re-repair lazily.
/// Returns `(pruned, total_newly_fixed)`.
fn dualinh_fix<const NW: usize>(
    ct: &CoverTables,
    allowed_full: &BitSet,
    d: &mut DualInhState,
    base: usize,
    rem: usize,
    uncov: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    sum: &mut f64,
) -> (bool, u32) {
    let mode = DIFIX.load(Ordering::Relaxed);
    if mode == 0 {
        return (false, 0);
    }
    let lim = rem as f64 + 1e-6;
    let mut total_nf = 0u32;
    for _round in 0..4 {
        let mut nf = 0u32;
        if mode >= 2 {
            let mut top = [0f64; MAX_N];
            for w in 0..NW {
                let mut bits = allowed_full.w[w] & !forb.w[w];
                while bits != 0 {
                    let v = (w << 6) + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let l = d.load[base + v];
                    if l > top[rem - 1] {
                        let mut j = rem - 1;
                        while j > 0 && top[j - 1] < l {
                            top[j] = top[j - 1];
                            j -= 1;
                        }
                        top[j] = l;
                    }
                }
            }
            let tr: f64 = top[..rem].iter().sum();
            if tr < *sum - 1e-6 {
                d.fix_prunes += 1;
                return (true, total_nf);
            }
            let t1 = tr - top[rem - 1];
            let kth = top[rem - 1];
            for w in 0..NW {
                let mut bits = allowed_full.w[w] & !forb.w[w];
                while bits != 0 {
                    let v = (w << 6) + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let l = d.load[base + v];
                    let others = if l >= kth { t1 - l + kth } else { t1 };
                    if l + others < *sum - 1e-6 {
                        forb.w[w] |= 1u64 << (v & 63);
                        nf += 1;
                    }
                }
            }
        } else {
            let thr = *sum - (rem as f64 - 1.0) - 1e-7;
            if thr <= 0.0 {
                return (false, total_nf);
            }
            for w in 0..NW {
                let mut bits = allowed_full.w[w] & !forb.w[w];
                while bits != 0 {
                    let v = (w << 6) + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    if d.load[base + v] < thr {
                        forb.w[w] |= 1u64 << (v & 63);
                        nf += 1;
                    }
                }
            }
        }
        if nf == 0 {
            return (false, total_nf);
        }
        total_nf += nf;
        d.fixed += nf as u64;
        let mut changed = false;
        for w in 0..NW {
            let mut b = uncov.w[w];
            while b != 0 {
                let t = (w << 6) + b.trailing_zeros() as usize;
                b &= b - 1;
                let w0 = d.tight[base + t];
                if w0 != u16::MAX {
                    let w0 = w0 as usize;
                    if !forb.test(w0) && d.load[base + w0] >= 1.0 - 1e-9 {
                        continue;
                    }
                }
                let inc = dualinh_raise::<NW>(ct, d, base, t, forb);
                if inc > 0.0 {
                    changed = true;
                    *sum += inc;
                }
                if *sum > lim {
                    d.fix_prunes += 1;
                    return (true, total_nf);
                }
            }
        }
        if !changed {
            return (false, total_nf);
        }
    }
    (false, total_nf)
}

/// Optional fast Lagrangian subgradient bound (`LR_DISG=K`): sound for any `y >= 0`,
/// pruning iff `sum_U y > top_rem_v load_v(y)` with exact 4-accumulator gather each iteration.
fn dualinh_sg_fast<const NW: usize>(
    ct: &CoverTables,
    allowed_full: &BitSet,
    rem: usize,
    uncov: &SmallBitSet<NW>,
    forb: &SmallBitSet<NW>,
    y0: &[f64],
    sgk: usize,
    beta: f64,
    delta: f64,
) -> bool {
    let mut ul = [0u16; 640];
    let mut nu = 0usize;
    let mut uidx = [0u16; 641];
    for w in 0..NW {
        let mut b = uncov.w[w];
        while b != 0 {
            let t = (w << 6) + b.trailing_zeros() as usize;
            b &= b - 1;
            uidx[t] = nu as u16;
            ul[nu] = t as u16;
            nu += 1;
        }
    }
    if nu == 0 {
        return false;
    }
    let mut vstart = [0u32; 642];
    let mut vt = [0u16; 640 * 48];
    let mut nv = 0usize;
    let mut nnz = 0usize;
    for w in 0..NW {
        let mut bits = allowed_full.w[w] & !forb.w[w];
        while bits != 0 {
            let v = (w << 6) + bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let m = &ct.masks[v];
            let st = nnz;
            for ww in 0..NW {
                let mut b = m.w[ww] & uncov.w[ww];
                while b != 0 {
                    let t = (ww << 6) + b.trailing_zeros() as usize;
                    b &= b - 1;
                    if nnz < vt.len() {
                        vt[nnz] = uidx[t];
                        nnz += 1;
                    }
                }
            }
            if nnz > st {
                nv += 1;
                vstart[nv] = nnz as u32;
            }
        }
    }
    if nnz >= vt.len() {
        return false;
    }
    let mut y = [0f64; 640];
    let mut sy = 0.0;
    for i in 0..nu {
        y[i] = y0[ul[i] as usize];
        sy += y[i];
    }
    let mut dir = [0f64; 640];
    for _ in 0..sgk {
        let mut top = [(0f64, 0u16); MAX_N];
        let mut nt = 0usize;
        for j in 0..nv {
            let (a0, a1) = (vstart[j] as usize, vstart[j + 1] as usize);
            let seg = &vt[a0..a1];
            let (mut s0, mut s1, mut s2, mut s3) = (0.0f64, 0.0f64, 0.0f64, 0.0f64);
            let mut ch = seg.chunks_exact(4);
            for c in &mut ch {
                unsafe {
                    s0 += *y.get_unchecked(c[0] as usize);
                    s1 += *y.get_unchecked(c[1] as usize);
                    s2 += *y.get_unchecked(c[2] as usize);
                    s3 += *y.get_unchecked(c[3] as usize);
                }
            }
            for &i in ch.remainder() {
                s0 += y[i as usize];
            }
            let l = (s0 + s1) + (s2 + s3);
            if nt < rem {
                let mut k = nt;
                nt += 1;
                while k > 0 && top[k - 1].0 < l {
                    top[k] = top[k - 1];
                    k -= 1;
                }
                top[k] = (l, j as u16);
            } else if l > top[rem - 1].0 {
                let mut k = rem - 1;
                while k > 0 && top[k - 1].0 < l {
                    top[k] = top[k - 1];
                    k -= 1;
                }
                top[k] = (l, j as u16);
            }
        }
        let ts: f64 = top[..nt].iter().map(|x| x.0).sum();
        let f = ts - sy;
        if f < -1e-7 * (1.0 + sy) {
            return true;
        }
        let mut cnt = [0u8; 640];
        for k in 0..nt {
            let j = top[k].1 as usize;
            for q in vstart[j]..vstart[j + 1] {
                cnt[vt[q as usize] as usize] += 1;
            }
        }
        let mut g2 = 0.0;
        for i in 0..nu {
            let g = cnt[i] as f64 - 1.0 + beta * dir[i];
            dir[i] = if g > 0.0 && y[i] <= 0.0 { 0.0 } else { g };
            g2 += dir[i] * dir[i];
        }
        if g2 == 0.0 {
            break;
        }
        let a = (f + delta) / g2;
        sy = 0.0;
        for i in 0..nu {
            y[i] = (y[i] - a * dir[i]).max(0.0);
            sy += y[i];
        }
    }
    false
}

/// Inherited LP dual + lazy repair + reduced-cost fixing node handler.
/// Returns `(pruned, newly_fixed_count, valid_stored)`.
#[allow(clippy::too_many_arguments)]
fn dualinh_node<const NW: usize>(
    ct: &CoverTables,
    allowed_full: &BitSet,
    rem: usize,
    depth: usize,
    uncov: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    have_cap: bool,
    cv: Option<&[u16; 641]>,
    rr: usize,
    use_lp_active: bool,
    is_gpu_pre: bool,
) -> (bool, u32, bool) {
    if depth >= 31 || rem > rr || ct.half >= 640 || NW > 10 {
        return (false, 0, false);
    }
    let hp1 = (ct.half + 1).min(DUALINH_DS);
    DUALINH_TLS.with(|cell| {
        let mut d = cell.borrow_mut();
        let d = &mut *d;
        d.valid[depth] = false;
        let base = depth * DUALINH_DS;
        if rem == rr {
            if uncov.is_zero() {
                return (false, 0, false);
            }
            let t0 = Instant::now();
            d.lps += 1;
            d.y[base..base + hp1].fill(0.0);
            d.load[base..base + hp1].fill(0.0);
            d.tight[base..base + hp1].fill(u16::MAX);
            let mut sum = 0.0;
            if use_lp_active {
                let uncov_bs = small_to_bitset(uncov);
                let forb_bs = small_to_bitset(forb);
                let r = crate::lp_active::solve_active(
                    ct,
                    &uncov_bs,
                    &forb_bs,
                    rem,
                    None,
                    true,
                    false,
                    4000,
                    &mut d.lp_act,
                );
                d.lp_ns += t0.elapsed().as_nanos() as u64;
                if r.pruned {
                    d.lp_prunes += 1;
                    if is_gpu_pre {
                        d.gpu_pre_prunes += 1;
                    }
                    return (true, 0, false);
                }
                for w in 0..NW {
                    let mut b = uncov.w[w];
                    while b != 0 {
                        let t = (w << 6) + b.trailing_zeros() as usize;
                        b &= b - 1;
                        let yt = d.lp_act.y_time[t];
                        if yt > 0.0 {
                            d.y[base + t] = yt;
                            sum += yt;
                            for &v16 in &ct.coverers[t] {
                                d.load[base + v16 as usize] += yt;
                            }
                        }
                    }
                }
                for w in 0..NW {
                    let mut b = uncov.w[w];
                    while b != 0 {
                        let t = (w << 6) + b.trailing_zeros() as usize;
                        b &= b - 1;
                        sum += dualinh_raise::<NW>(ct, d, base, t, forb);
                    }
                }
            } else {
                let mut ul = [0u16; 640];
                let mut nu = 0usize;
                for w in 0..NW {
                    let mut b = uncov.w[w];
                    while b != 0 {
                        let t = (w << 6) + b.trailing_zeros() as usize;
                        b &= b - 1;
                        ul[nu] = t as u16;
                        nu += 1;
                    }
                }
                if nu == 0 {
                    return (false, 0, false);
                }
                let nwu = (nu + 63) / 64;
                let mut cols: Vec<Vec<u64>> = Vec::new();
                for w in 0..NW {
                    let mut bits = allowed_full.w[w] & !forb.w[w];
                    while bits != 0 {
                        let v = (w << 6) + bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        if have_cap && cv.is_some_and(|c| c[v] == 0) {
                            continue;
                        }
                        let mut c = vec![0u64; nwu];
                        let mut any = false;
                        for i in 0..nu {
                            let t = ul[i] as usize;
                            if ct.masks[v].test(t) {
                                c[i >> 6] |= 1u64 << (i & 63);
                                any = true;
                            }
                        }
                        if any {
                            cols.push(c);
                        }
                    }
                }
                let r = crate::lp::lp_bound(&cols, nu, rem as f64, false, 100_000, &mut d.lp);
                d.lp_ns += t0.elapsed().as_nanos() as u64;
                if r.pruned {
                    d.lp_prunes += 1;
                    if is_gpu_pre {
                        d.gpu_pre_prunes += 1;
                    }
                    return (true, 0, false);
                }
                for i in 0..nu {
                    let t = ul[i] as usize;
                    let yt = d.lp.y[i];
                    d.y[base + t] = yt;
                    sum += yt;
                    for &v16 in &ct.coverers[t] {
                        d.load[base + v16 as usize] += yt;
                    }
                }
                for i in 0..nu {
                    sum += dualinh_raise::<NW>(ct, d, base, ul[i] as usize, forb);
                }
            }
            if sum > rem as f64 + 1e-6 {
                d.dual_prunes += 1;
                if is_gpu_pre {
                    d.gpu_pre_prunes += 1;
                }
                return (true, 0, false);
            }
            let (fix_pruned, nf) =
                dualinh_fix::<NW>(ct, allowed_full, d, base, rem, uncov, forb, &mut sum);
            if is_gpu_pre {
                d.gpu_pre_fixed += nf as u64;
            }
            if fix_pruned {
                if is_gpu_pre {
                    d.gpu_pre_prunes += 1;
                }
                return (true, nf, false);
            }
            d.sum[depth] = sum;
            d.ub[depth] = [0u64; 10];
            for w in 0..NW {
                d.ub[depth][w] = uncov.w[w];
            }
            d.valid[depth] = true;
            return (false, nf, true);
        }
        if depth == 0 || !d.valid[depth - 1] {
            return (false, 0, false);
        }
        let t0 = Instant::now();
        d.repairs += 1;
        let pb = (depth - 1) * DUALINH_DS;
        d.y.copy_within(pb..pb + hp1, base);
        d.load.copy_within(pb..pb + hp1, base);
        d.tight.copy_within(pb..pb + hp1, base);
        let mut sum = d.sum[depth - 1];
        let pu = d.ub[depth - 1];
        for w in 0..NW {
            let mut b = pu[w] & !uncov.w[w];
            while b != 0 {
                let t = (w << 6) + b.trailing_zeros() as usize;
                b &= b - 1;
                let yt = d.y[base + t];
                if yt != 0.0 {
                    d.y[base + t] = 0.0;
                    sum -= yt;
                    for &v16 in &ct.coverers[t] {
                        d.load[base + v16 as usize] -= yt;
                    }
                }
            }
        }
        if sum > rem as f64 + 1e-6 {
            d.inh_prunes += 1;
            if is_gpu_pre {
                d.gpu_pre_prunes += 1;
            }
            d.repair_ns += t0.elapsed().as_nanos() as u64;
            return (true, 0, false);
        }
        let lim = rem as f64 + 1e-6;
        for w in 0..NW {
            let mut b = uncov.w[w];
            while b != 0 {
                let t = (w << 6) + b.trailing_zeros() as usize;
                b &= b - 1;
                let w0 = d.tight[base + t];
                if w0 != u16::MAX {
                    let w0 = w0 as usize;
                    if !forb.test(w0) && d.load[base + w0] >= 1.0 - 1e-9 {
                        continue;
                    }
                }
                sum += dualinh_raise::<NW>(ct, d, base, t, forb);
                if sum > lim {
                    d.dual_prunes += 1;
                    if is_gpu_pre {
                        d.gpu_pre_prunes += 1;
                    }
                    d.repair_ns += t0.elapsed().as_nanos() as u64;
                    return (true, 0, false);
                }
            }
        }
        let (fix_pruned, nf) =
            dualinh_fix::<NW>(ct, allowed_full, d, base, rem, uncov, forb, &mut sum);
        if is_gpu_pre {
            d.gpu_pre_fixed += nf as u64;
        }
        if fix_pruned {
            if is_gpu_pre {
                d.gpu_pre_prunes += 1;
            }
            d.repair_ns += t0.elapsed().as_nanos() as u64;
            return (true, nf, false);
        }
        let sgk = DISG.load(Ordering::Relaxed);
        if !is_gpu_pre && sgk > 0 && rem == DISGREM.load(Ordering::Relaxed) {
            let beta = SGBETA.load(Ordering::Relaxed) as f64 * 1e-3;
            let delta = SGDELTA.load(Ordering::Relaxed) as f64 * 1e-3 * rem as f64;
            if dualinh_sg_fast::<NW>(ct, allowed_full, rem, uncov, forb, &d.y[base..base + DUALINH_DS], sgk, beta, delta) {
                d.sg_prunes += 1;
                d.repair_ns += t0.elapsed().as_nanos() as u64;
                return (true, nf, false);
            }
        }
        d.sum[depth] = sum;
        d.ub[depth] = [0u64; 10];
        for w in 0..NW {
            d.ub[depth][w] = uncov.w[w];
        }
        d.valid[depth] = true;
        d.repair_ns += t0.elapsed().as_nanos() as u64;
        (false, nf, true)
    })
}

/// Synchronize inherited dual state across `src_depth -> dst_depth` after unit propagation
/// forces one or more speeds inside `cover_dfs_fast_pattab_body`.
fn dualinh_sync_after_up<const NW: usize>(
    ct: &CoverTables,
    allowed_full: &BitSet,
    rem: usize,
    src_depth: usize,
    dst_depth: usize,
    uncov: &SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
) -> (bool, u32) {
    if dst_depth >= 31 || src_depth >= dst_depth || ct.half >= 640 || NW > 10 {
        return (false, 0);
    }
    let hp1 = (ct.half + 1).min(DUALINH_DS);
    DUALINH_TLS.with(|cell| {
        let mut d = cell.borrow_mut();
        let d = &mut *d;
        for k in (src_depth + 1)..=dst_depth {
            d.valid[k] = false;
        }
        if !d.valid[src_depth] {
            return (false, 0);
        }
        let pb = src_depth * DUALINH_DS;
        let base = dst_depth * DUALINH_DS;
        d.y.copy_within(pb..pb + hp1, base);
        d.load.copy_within(pb..pb + hp1, base);
        d.tight.copy_within(pb..pb + hp1, base);
        let mut sum = d.sum[src_depth];
        let pu = d.ub[src_depth];
        for w in 0..NW {
            let mut b = pu[w] & !uncov.w[w];
            while b != 0 {
                let t = (w << 6) + b.trailing_zeros() as usize;
                b &= b - 1;
                let yt = d.y[base + t];
                if yt != 0.0 {
                    d.y[base + t] = 0.0;
                    sum -= yt;
                    for &v16 in &ct.coverers[t] {
                        d.load[base + v16 as usize] -= yt;
                    }
                }
            }
        }
        let lim = rem as f64 + 1e-6;
        if sum > lim {
            d.inh_prunes += 1;
            return (true, 0);
        }
        for w in 0..NW {
            let mut b = uncov.w[w];
            while b != 0 {
                let t = (w << 6) + b.trailing_zeros() as usize;
                b &= b - 1;
                let w0 = d.tight[base + t];
                if w0 != u16::MAX {
                    let w0 = w0 as usize;
                    if !forb.test(w0) && d.load[base + w0] >= 1.0 - 1e-9 {
                        continue;
                    }
                }
                sum += dualinh_raise::<NW>(ct, d, base, t, forb);
                if sum > lim {
                    d.dual_prunes += 1;
                    return (true, 0);
                }
            }
        }
        let (fix_pruned, nf) =
            dualinh_fix::<NW>(ct, allowed_full, d, base, rem, uncov, forb, &mut sum);
        if fix_pruned {
            return (true, nf);
        }
        d.sum[dst_depth] = sum;
        d.ub[dst_depth] = [0u64; 10];
        for w in 0..NW {
            d.ub[dst_depth][w] = uncov.w[w];
        }
        d.valid[dst_depth] = true;
        (false, nf)
    })
}

/// Export valid LP dual weights at `depth` into `wgain` `u16` warm weights (`1..=256`).
fn dualinh_export_wgain_u16(depth: usize, half: usize, dst: &mut [u16]) -> bool {
    if depth >= 31 || half >= DUALINH_DS || dst.len() < half {
        return false;
    }
    DUALINH_TLS.with(|cell| {
        let d = cell.borrow();
        if !d.valid[depth] {
            return false;
        }
        let base = depth * DUALINH_DS;
        let mut mx = 0.0f64;
        for t in 0..half {
            let yt = d.y[base + t];
            if yt > mx {
                mx = yt;
            }
        }
        if mx <= 1e-12 {
            return false;
        }
        let scale = 256.0 / mx;
        for t in 0..half {
            let yt = d.y[base + t];
            let q = if yt <= 0.0 {
                1u16
            } else {
                ((yt * scale).round() as u32).clamp(1, 256) as u16
            };
            dst[t] = q;
        }
        true
    })
}

/// Fast zero-allocation DFS (`wgain == 0 && !unit_prop && lpcut == 0 && branch == 0 && orderly_lvl <= 4`).
/// Keeps `covered`, `forb`, `uncov` completely in `SmallBitSet<NW>` registers without `DfsNodeState`.
#[allow(clippy::too_many_arguments)]
fn cover_dfs_fast<const NW: usize>(
    ctx: &ChainContext,
    rem: usize,
    covered: SmallBitSet<NW>,
    mut forb: SmallBitSet<NW>,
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
                ctx.timed_out_hit.store(true, Ordering::Relaxed);
                stop.store(true, Ordering::Relaxed);
                return false;
            }
        }
    }
    if inb_prod_check_and_forb_small(ctx, acc, depth, &mut forb) {
        return true;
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
    if stats.in_gpu_steal
        && ctx.gpu_rem > 0
        && depth > stats.steal_root_depth
        && rem >= 4
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
        && ctx
            .gpu_hub
            .as_ref()
            .is_some_and(|h| h.gpu_starving.load(Ordering::Relaxed))
    {
        let (item_rho, item_sigma, item_t1, item_tau, item_t2) =
            compute_gpu_item_orderly(ctx, acc, depth, stats);
        stats.gpu_queue.push(
            crate::metal_gpu::GpuWorkItem::from_state_small::<NW>(
                rem, &covered, &forb, acc, depth,
            )
            .with_o5(item_rho, item_sigma, item_t1, item_tau, item_t2),
        );
        stats.gpu_items += 1;
        if stats.gpu_queue.len() >= 16 {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier(&mut stats.gpu_queue, stop);
            }
        }
        return true;
    }
    if !ctx.gpu_preprune
        && ctx.gpu_rem > 0
        && !stats.in_gpu_steal
        && ctx.gpu_hub.as_ref().is_none_or(|h| h.has_capacity())
        && rem >= 2
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
    {
        let (item_rho, item_sigma, item_t1, item_tau, item_t2) =
            compute_gpu_item_orderly(ctx, acc, depth, stats);
        stats
            .gpu_queue
            .push(crate::metal_gpu::GpuWorkItem::from_state_small::<NW>(
                rem, &covered, &forb, acc, depth,
            ).with_o5(item_rho, item_sigma, item_t1, item_tau, item_t2));
        stats.gpu_items += 1;
        if stats.gpu_queue.len() >= 1024 {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier(&mut stats.gpu_queue, stop);
            }
        }
        return true;
    }
    let ct = &ctx.ct;
    let fast_rem2 = FAST_REM2.load(Ordering::Relaxed) > 0 && !ctx.irred;
    if DEPTH_HIST.load(Ordering::Relaxed) && rem <= MAX_N {
        REM_HIST_GLOBAL[rem].fetch_add(1, Ordering::Relaxed);
    }
    if rem == 0 {
        if covered.is_eq_bitset(&ct.full) {
            return check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline);
        }
        return true;
    }
    if rem == 1 {
        let zero_multi = SmallBitSet::<NW>::ZERO;
        return handle_rem1_small(ctx, &covered, &zero_multi, &forb, acc, depth, stats, stop, max_surv, deadline);
    }
    if rem == 2 && fast_rem2 && (!ctx.orderly || depth >= ctx.min_prop_depth()) {
        return handle_rem2_small(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
    }

    let uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, &covered);
    let mut forb = forb;
    let rr_di = if stats.steal_dualinh_rem > 0 {
        stats.steal_dualinh_rem
    } else {
        ctx.dualinh
    };
    if rr_di != usize::MAX && rem < rr_di && rem >= ctx.dualinh_min_rem {
        if dualinh_node::<NW>(
            ct,
            &ctx.allowed_full,
            rem,
            depth,
            &uncov,
            &mut forb,
            false,
            None,
            rr_di,
            ctx.dualinh_lp_active,
            false,
        )
        .0
        {
            stats.cap_prunes += 1;
            return true;
        }
    }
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
    if rr_di != usize::MAX
        && rem == rr_di
        && rem >= ctx.dualinh_min_rem
        && dualinh_node::<NW>(
            ct,
            &ctx.allowed_full,
            rem,
            depth,
            &uncov,
            &mut forb,
            have_cap,
            Some(&cv),
            rr_di,
            ctx.dualinh_lp_active,
            false,
        )
        .0
    {
        stats.cap_prunes += 1;
        return true;
    }
    if ctx.gpu_preprune
        && ctx.gpu_rem > 0
        && !stats.in_gpu_steal
        && ctx.gpu_hub.as_ref().is_none_or(|h| h.has_capacity())
        && rem >= 2
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
    {
        let (item_rho, item_sigma, item_t1, item_tau, item_t2) =
            compute_gpu_item_orderly(ctx, acc, depth, stats);
        stats
            .gpu_queue
            .push(crate::metal_gpu::GpuWorkItem::from_state_small::<NW>(
                rem, &covered, &forb, acc, depth,
            ).with_o5(item_rho, item_sigma, item_t1, item_tau, item_t2));
        stats.gpu_items += 1;
        if stats.gpu_queue.len() >= 1024 {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier(&mut stats.gpu_queue, stop);
            }
        }
        return true;
    }

    let (mrv_pick, ordered_cands) = if ctx.dibranch && rr_di != usize::MAX && rem <= rr_di {
        pick_mrv_dual_small(ct, &uncov, &forb, depth)
    } else {
        (pick_mrv_time_small(ct, &uncov, &forb), None)
    };
    match mrv_pick {
        Some((t, deg)) => {
            if deg == 0 {
                return true;
            }
            let cands_slice: &[u16] = match &ordered_cands {
                Some((buf, cnt)) => &buf[..*cnt],
                None => &ct.coverers[t],
            };
            let mut cur_forb = forb;
            for &v16 in cands_slice {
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
    warm_w: Vec<u64>,
    warm_w_u16: Vec<u16>,
    warm_gains_u16: Vec<u16>,
    persist_w_u16: Vec<u16>,
    cv_stride: usize,
    deg_stride: usize,
    w_stride: usize,
    wu16_stride: usize,
    gu16_stride: usize,
    warm_max_w: [u16; MAX_N + 2],
}

impl SmallDfsStack {
    fn new_mode(
        half: usize,
        with_warm: bool,
        with_pattab: bool,
        need_cv_deg: bool,
        warm_persist: bool,
    ) -> Self {
        let cv_stride = if need_cv_deg { half + 1 } else { 0 };
        let deg_stride = if need_cv_deg { half } else { 0 };
        let use_u16 = with_warm && with_pattab;
        let w_stride = if with_warm && !use_u16 { half } else { 0 };
        let w_pad = (half + 7) & !7;
        let g_pad = ((half + 1) + 15) & !15;
        let wu16_stride = if use_u16 && !warm_persist { w_pad } else { 0 };
        let gu16_stride = if with_pattab { g_pad } else { 0 };
        Self {
            cv: if cv_stride > 0 { vec![0u16; (MAX_N + 2) * cv_stride] } else { Vec::new() },
            deg: if deg_stride > 0 { vec![0u16; (MAX_N + 2) * deg_stride] } else { Vec::new() },
            warm_w: if w_stride > 0 { vec![0u64; (MAX_N + 2) * half] } else { Vec::new() },
            warm_w_u16: if wu16_stride > 0 { vec![0u16; (MAX_N + 2) * wu16_stride] } else { Vec::new() },
            warm_gains_u16: if gu16_stride > 0 { vec![0u16; (MAX_N + 2) * gu16_stride] } else { Vec::new() },
            persist_w_u16: if use_u16 && warm_persist { vec![0u16; w_pad] } else { Vec::new() },
            cv_stride,
            deg_stride,
            w_stride,
            wu16_stride,
            gu16_stride,
            warm_max_w: [0u16; MAX_N + 2],
        }
    }

    #[inline(always)]
    fn warm_gains_at(&self, d: usize) -> &[u16] {
        let g0 = d * self.gu16_stride;
        &self.warm_gains_u16[g0..g0 + self.gu16_stride]
    }

    #[inline(always)]
    fn warm_gains_at_mut(&mut self, d: usize) -> &mut [u16] {
        let g0 = d * self.gu16_stride;
        &mut self.warm_gains_u16[g0..g0 + self.gu16_stride]
    }

    #[inline(always)]
    fn reset_persist(&mut self) {
        self.persist_w_u16.fill(0);
    }

    #[inline(always)]
    fn persist_u16_mut(&mut self) -> &mut [u16] {
        &mut self.persist_w_u16
    }

    #[inline(always)]
    fn warm_u16_at_mut(&mut self, d: usize) -> &mut [u16] {
        let w0 = d * self.wu16_stride;
        &mut self.warm_w_u16[w0..w0 + self.wu16_stride]
    }

    #[inline(always)]
    fn copy_warm_u16_to_child(&mut self, par_d: usize, ch_d: usize) {
        debug_assert!(par_d < ch_d);
        let wu = self.wu16_stride;
        if wu > 0 {
            let (lo_wu, hi_wu) = self.warm_w_u16.split_at_mut(ch_d * wu);
            hi_wu[..wu].copy_from_slice(&lo_wu[par_d * wu..par_d * wu + wu]);
            self.warm_max_w[ch_d] = self.warm_max_w[par_d];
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
    fn node_mut_with_warm(&mut self, d: usize) -> (&mut [u16], &mut [u16], &mut [u64]) {
        let cs = self.cv_stride;
        let ds = self.deg_stride;
        let ws = self.w_stride;
        let c0 = d * cs;
        let d0 = d * ds;
        let w0 = d * ws;
        (
            &mut self.cv[c0..c0 + cs],
            &mut self.deg[d0..d0 + ds],
            &mut self.warm_w[w0..w0 + ws],
        )
    }

    #[inline(always)]
    fn node_mut_with_warm_u16(&mut self, d: usize) -> (&mut [u16], &mut [u16], &mut [u16]) {
        let cs = self.cv_stride;
        let ds = self.deg_stride;
        let ws = self.wu16_stride;
        let c0 = d * cs;
        let d0 = d * ds;
        let w0 = d * ws;
        (
            &mut self.cv[c0..c0 + cs],
            &mut self.deg[d0..d0 + ds],
            &mut self.warm_w_u16[w0..w0 + ws],
        )
    }

    #[inline(always)]
    fn warm_u16_at(&self, d: usize) -> &[u16] {
        let w0 = d * self.wu16_stride;
        &self.warm_w_u16[w0..w0 + self.wu16_stride]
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
        let ws = self.w_stride;
        let wu = self.wu16_stride;
        let (lo_cv, hi_cv) = self.cv.split_at_mut(ch_d * cs);
        let par_cv = &lo_cv[par_d * cs..par_d * cs + cs];
        let ch_cv = &mut hi_cv[..cs];
        ch_cv[1..].copy_from_slice(&par_cv[1..]);

        let (lo_deg, hi_deg) = self.deg.split_at_mut(ch_d * ds);
        let par_deg = &lo_deg[par_d * ds..par_d * ds + ds];
        let ch_deg = &mut hi_deg[..ds];
        ch_deg.copy_from_slice(par_deg);

        if ws > 0 {
            let (lo_w, hi_w) = self.warm_w.split_at_mut(ch_d * ws);
            hi_w[..ws].copy_from_slice(&lo_w[par_d * ws..par_d * ws + ws]);
        }
        if wu > 0 {
            let (lo_wu, hi_wu) = self.warm_w_u16.split_at_mut(ch_d * wu);
            hi_wu[..wu].copy_from_slice(&lo_wu[par_d * wu..par_d * wu + wu]);
        }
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
    multi: &mut SmallBitSet<NW>,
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
    let mut irred_checked_depth = usize::MAX;
    loop {
        if *rem <= 1 {
            return Ok((forced, 0));
        }
        if ctx.irred && uncov.is_zero() {
            return Err(pad_minimal_cover_from_acc::<NW>(
                ctx, *rem, acc, *depth, stats, stop, max_surv, deadline,
            ));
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
        if t_unit == usize::MAX {
            if ctx.irred && *depth != irred_checked_depth {
                irred_checked_depth = *depth;
                let added_forb = irred_forbid_small::<NW>(
                    ct,
                    acc,
                    irred_start_idx(ctx),
                    *depth,
                    multi,
                    forb,
                    &ctx.allowed_full,
                );
                if !added_forb.is_zero() {
                    stats.irred_forb_kills += added_forb.count_ones() as u64;
                    *forb = forb.or(&added_forb);
                    dec_deg_for_new_forb_small::<NW>(ct, &added_forb, uncov, deg);
                    continue;
                }
            }
            return Ok((forced, need));
        }
        if !ctx.unit_prop || *depth < min_d {
            if ctx.irred && *depth != irred_checked_depth {
                irred_checked_depth = *depth;
                let added_forb = irred_forbid_small::<NW>(
                    ct,
                    acc,
                    irred_start_idx(ctx),
                    *depth,
                    multi,
                    forb,
                    &ctx.allowed_full,
                );
                if !added_forb.is_zero() {
                    stats.irred_forb_kills += added_forb.count_ones() as u64;
                    *forb = forb.or(&added_forb);
                    dec_deg_for_new_forb_small::<NW>(ct, &added_forb, uncov, deg);
                    continue;
                }
            }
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
        if ctx.irred {
            let (ok, new_multi) = check_irred_add_small::<NW>(ct, acc, irred_start_idx(ctx), *depth, covered, multi, chosen_v);
            if !ok {
                stats.irred_prunes += 1;
                return Err(true);
            }
            *multi = new_multi;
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
            stats.o4_events += 1;
            return Err(true);
        }
        if ctx.orderly_lvl >= 5 && o5_cut(ctx, acc, *depth, false, stats) {
            stats.o4_events += 1;
            return Err(true);
        }

        if ctx.orderly_lvl >= 3 {
            let mut add_forb = SmallBitSet::<NW>::from_bitset(&stats.of[chosen_v]);
            if ctx.orderly_lvl >= 4 && *depth >= 3 {
                let pre = add_forb;
                collect_o4_forb_words(ctx, acc, *depth, false, &mut add_forb.w);
                if !add_forb.and_not(&pre).and_not(forb).is_zero() {
                    stats.o4_events += 1;
                }
            }
            if ctx.orderly_lvl >= 5 && *depth >= 4 {
                let pre = add_forb;
                collect_o5_forb_words(ctx, acc, *depth, false, stats, &mut add_forb.w);
                if !add_forb.and_not(&pre).and_not(forb).is_zero() {
                    stats.o4_events += 1;
                }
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
        if ctx.irred && uncov.is_zero() {
            return Err(pad_minimal_cover_from_acc::<NW>(
                ctx, *rem, acc, *depth, stats, stop, max_surv, deadline,
            ));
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
    if slack > top[0] || slack >= top[rem - 1] {
        return false;
    }
    let min_c = top[rem - 1] - slack;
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
    rem: usize,
    covered: SmallBitSet<NW>,
    multi: SmallBitSet<NW>,
    forb: SmallBitSet<NW>,
    acc: &mut [u32; MAX_N],
    depth: usize,
    small_stack: &mut SmallDfsStack,
    wgain_scr: &mut crate::wgain::WGainScratch,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
    pre_r0: Option<crate::wgain::QuickCheckSurvived>,
) -> bool {
    stats.cover_nodes += 1;
    if (stats.cover_nodes & 0xFFF) == 0 {
        if stop.load(Ordering::Relaxed) {
            return false;
        }
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                ctx.timed_out_hit.store(true, Ordering::Relaxed);
                stop.store(true, Ordering::Relaxed);
                return false;
            }
        }
    }
    if ctx.inb_prod && inb_prod_exceeded(ctx, acc, depth) {
        return true;
    }
    if ctx.orderly && orderly_cut(ctx, acc, depth, false) {
        return true;
    }
    if ctx.orderly_lvl >= 4 && o4_cut(ctx, acc, depth, false) {
        stats.o4_events += 1;
        return true;
    }
    if ctx.orderly_lvl >= 5 && o5_cut(ctx, acc, depth, false, stats) {
        stats.o4_events += 1;
        return true;
    }
    if ctx.nogood && depth >= 2 && depth <= ctx.nogood_max_depth && rem >= 2 {
        if let Some(ng_table) = ctx.nogood_table.as_ref() {
            let (ng_key, ng_lams, ng_nlam) =
                crate::nogood::canon_orbit(acc, depth, ctx.ct.p, &ctx.inv);
            let cur_rho = if ctx.orderly {
                ctx.root_rank[acc[1] as usize]
            } else {
                0
            };
            let forb_pop = forb.count_ones();
            if ng_table.lookup::<NW>(
                &ng_key,
                &ng_lams[..ng_nlam],
                rem,
                cur_rho,
                &forb,
                forb_pop,
                ctx.ct.p,
            ) {
                stats.nogood_hits += 1;
                return true;
            }
            let l1_before = stats.level1_covers;
            let gpu_before = stats.gpu_items;
            let o4_before = stats.o4_events;
            let entry_forb = forb;
            let entry_rem = rem;
            let ok = cover_dfs_fast_alg_body::<NW>(
                ctx,
                rem,
                covered,
                multi,
                forb,
                acc,
                depth,
                small_stack,
                wgain_scr,
                stats,
                stop,
                max_surv,
                deadline,
                pre_r0,
            );
            if ok
                && !stop.load(Ordering::Relaxed)
                && stats.level1_covers == l1_before
                && stats.gpu_items == gpu_before
                && (ctx.orderly_lvl <= 3 || stats.o4_events == o4_before)
            {
                if ng_table.insert::<NW>(
                    ng_key,
                    ng_lams[0].0,
                    entry_rem,
                    cur_rho,
                    &entry_forb,
                    ctx.ct.half,
                    ctx.ct.p,
                ) {
                    stats.nogood_learns += 1;
                }
            }
            return ok;
        }
    }
    cover_dfs_fast_alg_body::<NW>(
        ctx,
        rem,
        covered,
        multi,
        forb,
        acc,
        depth,
        small_stack,
        wgain_scr,
        stats,
        stop,
        max_surv,
        deadline,
        pre_r0,
    )
}

#[allow(clippy::too_many_arguments)]
fn cover_dfs_fast_alg_body<const NW: usize>(
    ctx: &ChainContext,
    mut rem: usize,
    mut covered: SmallBitSet<NW>,
    mut multi: SmallBitSet<NW>,
    mut forb: SmallBitSet<NW>,
    acc: &mut [u32; MAX_N],
    mut depth: usize,
    small_stack: &mut SmallDfsStack,
    wgain_scr: &mut crate::wgain::WGainScratch,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
    pre_r0: Option<crate::wgain::QuickCheckSurvived>,
) -> bool {
    let orig_depth = depth;
    if stats.in_gpu_steal
        && ctx.gpu_rem > 0
        && depth > stats.steal_root_depth
        && rem >= 4
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
        && ctx
            .gpu_hub
            .as_ref()
            .is_some_and(|h| h.gpu_starving.load(Ordering::Relaxed))
    {
        let (item_rho, item_sigma, item_t1, item_tau, item_t2) =
            compute_gpu_item_orderly(ctx, acc, depth, stats);
        stats.gpu_queue.push(
            crate::metal_gpu::GpuWorkItem::from_state_small::<NW>(
                rem, &covered, &forb, acc, depth,
            )
            .with_o5(item_rho, item_sigma, item_t1, item_tau, item_t2),
        );
        stats.gpu_items += 1;
        if stats.gpu_queue.len() >= 16 {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier(&mut stats.gpu_queue, stop);
            }
        }
        return true;
    }
    if !ctx.gpu_preprune
        && ctx.gpu_rem > 0
        && !stats.in_gpu_steal
        && ctx.gpu_hub.as_ref().is_none_or(|h| h.has_capacity())
        && rem >= 2
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
    {
        let (item_rho, item_sigma, item_t1, item_tau, item_t2) =
            compute_gpu_item_orderly(ctx, acc, depth, stats);
        stats
            .gpu_queue
            .push(crate::metal_gpu::GpuWorkItem::from_state_small::<NW>(
                rem, &covered, &forb, acc, depth,
            ).with_o5(item_rho, item_sigma, item_t1, item_tau, item_t2));
        stats.gpu_items += 1;
        if stats.gpu_queue.len() >= 1024 {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier(&mut stats.gpu_queue, stop);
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
    if ctx.irred && covered.is_eq_bitset(&ct.full) {
        return pad_minimal_cover_from_acc::<NW>(ctx, rem, acc, depth, stats, stop, max_surv, deadline);
    }
    if rem == 1 {
        return handle_rem1_small(ctx, &covered, &multi, &forb, acc, depth, stats, stop, max_surv, deadline);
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

    let (forced_init, mut need) = {
        let (cv_s, deg_s) = small_stack.node_mut(orig_depth);
        match unit_propagate_small::<NW>(
            ctx,
            &mut rem,
            &mut covered,
            &mut multi,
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
            Ok((forced, n)) => (forced, n),
            Err(ret) => return ret,
        }
    };
    if rem == 1 {
        return handle_rem1_small(ctx, &covered, &multi, &forb, acc, depth, stats, stop, max_surv, deadline);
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
                    &mut multi,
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
                return handle_rem1_small(ctx, &covered, &multi, &forb, acc, depth, stats, stop, max_surv, deadline);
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

    if (ctx.hw_mode == 1 || ctx.hw_mode == 2 || (ctx.hw_mode >= 3 && !(ctx.wgain_mode > 0 && rem >= ctx.wgain_min_rem && rem >= 2)))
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

    let mut wg_ran = false;
    if ctx.wgain_mode > 0 && rem >= ctx.wgain_min_rem && rem >= 2 {
        let wmode = match ctx.wgain_mode {
            1 => crate::wgain::WGainMode::InvDeg,
            2 => crate::wgain::WGainMode::InvDegSq,
            3 => crate::wgain::WGainMode::IterDual,
            4 => crate::wgain::WGainMode::Subgrad,
            _ => crate::wgain::WGainMode::SubgradCap2,
        };
        let hw_weighted = ctx.hw_mode >= 2;
        let use_pattab_u16 = ctx.wgain_pattab > 0 && wmode != crate::wgain::WGainMode::IterDual;
        let pattab_mode = if use_pattab_u16 { ctx.wgain_pattab as u8 } else { 0 };
        let mut forced_prev = 1u32;
        let mut cascade_iters = 0usize;
        while forced_prev > 0 && cascade_iters < 3 && rem >= ctx.wgain_min_rem && rem >= 2 {
            cascade_iters += 1;
            wg_ran = true;
            let pre_opt = if forced_init == 0 && ctx.clique_mode == 0 && cascade_iters == 1 {
                pre_r0
            } else {
                None
            };
            let wst = if ctx.wgain_warm && use_pattab_u16 {
                let (cv_s, deg_s, warm_u16) = small_stack.node_mut_with_warm_u16(orig_depth);
                crate::wgain::wgain_prune_small_ex2::<NW>(
                    ct,
                    &uncov,
                    &mut forb,
                    &ctx.allowed_full,
                    rem,
                    wmode,
                    false,
                    hw_weighted,
                    pattab_mode,
                    ctx.ovlcore,
                    ctx.wgain_fast_exit,
                    ctx.wgain_rounds,
                    None,
                    Some(warm_u16),
                    pre_opt,
                    cv_s,
                    deg_s,
                    wgain_scr,
                )
            } else if ctx.wgain_warm {
                let (cv_s, deg_s, warm_s) = small_stack.node_mut_with_warm(orig_depth);
                crate::wgain::wgain_prune_small_ex2::<NW>(
                    ct,
                    &uncov,
                    &mut forb,
                    &ctx.allowed_full,
                    rem,
                    wmode,
                    false,
                    hw_weighted,
                    0,
                    ctx.ovlcore,
                    0,
                    ctx.wgain_rounds,
                    Some(warm_s),
                    None,
                    None,
                    cv_s,
                    deg_s,
                    wgain_scr,
                )
            } else {
                let (cv_s, deg_s) = small_stack.node_mut(orig_depth);
                crate::wgain::wgain_prune_small_ex2::<NW>(
                    ct,
                    &uncov,
                    &mut forb,
                    &ctx.allowed_full,
                    rem,
                    wmode,
                    false,
                    hw_weighted,
                    pattab_mode,
                    ctx.ovlcore,
                    ctx.wgain_fast_exit,
                    ctx.wgain_rounds,
                    None,
                    None,
                    pre_opt,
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
            if wst.deletions == 0 {
                break;
            }
            let (forced_after, new_need) = {
                let (cv_s, deg_s) = small_stack.node_mut(orig_depth);
                match unit_propagate_small::<NW>(
                    ctx,
                    &mut rem,
                    &mut covered,
                    &mut multi,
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
                return handle_rem1_small(ctx, &covered, &multi, &forb, acc, depth, stats, stop, max_surv, deadline);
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
            forced_prev = forced_after;
        }
    }

    if ctx.gpu_preprune
        && ctx.gpu_rem > 0
        && !stats.in_gpu_steal
        && ctx.gpu_hub.as_ref().is_none_or(|h| h.has_capacity())
        && rem >= 2
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
    {
        let (item_rho, item_sigma, item_t1, item_tau, item_t2) =
            compute_gpu_item_orderly(ctx, acc, depth, stats);
        stats
            .gpu_queue
            .push(crate::metal_gpu::GpuWorkItem::from_state_small::<NW>(
                rem, &covered, &forb, acc, depth,
            ).with_o5(item_rho, item_sigma, item_t1, item_tau, item_t2));
        stats.gpu_items += 1;
        if stats.gpu_queue.len() >= 1024 {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier(&mut stats.gpu_queue, stop);
            }
        }
        return true;
    }

    let ub_rem_m1: u32 = if have_cap { top[..rem - 1].iter().sum() } else { 0 };

    // Fast 2-step A A^T correlation MRV branching (LR_BRANCH=4) or dual-guided (LR_BRANCH=6).
    if (ctx.branch_mode == 4 || ctx.branch_mode == 6) && (!ctx.orderly || depth >= ctx.min_prop_depth()) {
        let use_dual_branch = ctx.branch_mode == 6 && wg_ran;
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
            let mut best_wt = 0u64;
            {
                let cv_s = small_stack.cv_at(orig_depth);
                let deg_s = small_stack.deg_at(orig_depth);
                let wg_weights = wgain_scr.weights();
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
                            if use_dual_branch {
                                let wt = wg_weights[t];
                                if best_t == usize::MAX
                                    || wt > best_wt
                                    || (wt == best_wt && (score, t) < (best_score, best_t))
                                {
                                    best_wt = wt;
                                    best_score = score;
                                    best_t = t;
                                }
                            } else if (score, t) < (best_score, best_t) {
                                best_score = score;
                                best_t = t;
                            }
                        }
                    }
                    w += 1;
                }
            }
            if best_t != usize::MAX {
                let mut cand = [(0u64, 0u16); 640];
                let mut m = 0usize;
                if use_dual_branch {
                    let wg_gains = wgain_scr.gains();
                    for &v16 in &ct.coverers[best_t] {
                        let v = v16 as usize;
                        if !forb.test(v) {
                            cand[m] = (wg_gains[v], v16);
                            m += 1;
                        }
                    }
                } else {
                    let cv_s = small_stack.cv_at(orig_depth);
                    for &v16 in &ct.coverers[best_t] {
                        let v = v16 as usize;
                        if !forb.test(v) {
                            cand[m] = (cv_s[v] as u64, v16);
                            m += 1;
                        }
                    }
                }
                cand[..m].sort_unstable_by(|a, b| b.cmp(a));
                let mut cur_forb = forb;
                for &(_, v16) in &cand[..m] {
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
                    let (irred_ok, child_multi) = if ctx.irred {
                        check_irred_add_small::<NW>(ct, acc, irred_start_idx(ctx), depth, &covered, &multi, v)
                    } else {
                        (true, SmallBitSet::<NW>::ZERO)
                    };
                    if !irred_ok {
                        stats.irred_prunes += 1;
                        cur_forb.set(v);
                        crate::wgain::dec_deg_for_v_small::<NW>(
                            ct,
                            v,
                            &uncov,
                            small_stack.deg_at_mut(orig_depth),
                        );
                        continue;
                    }
                    let newly_cov = SmallBitSet::<NW>::and_not_from_bitset(&ct.masks[v], &covered);
                    let next_cov = covered.or_bitset(&ct.masks[v]);
                    acc[depth] = v as u32;
                    let mut child_forb = cur_forb;
                    if ctx.orderly_lvl >= 3 {
                        child_forb = child_forb.or_bitset(&stats.of[v]);
                        if ctx.orderly_lvl >= 4 && depth + 1 >= 3 {
                            let pre = child_forb;
                            collect_o4_forb_words(ctx, acc, depth + 1, false, &mut child_forb.w);
                            if !child_forb.and_not(&pre).is_zero() {
                                stats.o4_events += 1;
                            }
                        }
                        if ctx.orderly_lvl >= 5 && depth + 1 >= 4 {
                            let pre = child_forb;
                            collect_o5_forb_words(ctx, acc, depth + 1, false, stats, &mut child_forb.w);
                            if !child_forb.and_not(&pre).is_zero() {
                                stats.o4_events += 1;
                            }
                        }
                    }
                    let mut qc_res: Option<crate::wgain::QuickCheckSurvived> = None;
                    let mut qc_any_del = false;
                    if ctx.wgain_preprune
                        && wg_ran
                        && ctx.wgain_pattab > 0
                        && ctx.wgain_mode != 3
                        && ctx.wgain_warm
                        && rem > ctx.wgain_min_rem
                        && rem >= 3
                    {
                        let next_uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, &next_cov);
                        if !next_uncov.is_zero() {
                            match crate::wgain::wgain_quick_check_pattab::<NW>(
                                ct,
                                &next_uncov,
                                &mut child_forb,
                                &ctx.allowed_full,
                                rem - 1,
                                small_stack.warm_u16_at(orig_depth),
                                wgain_scr,
                            ) {
                                crate::wgain::QuickCheckResult::Pruned => {
                                    stats.wgain_prunes += 1;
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
                                crate::wgain::QuickCheckResult::Uninit => {}
                                crate::wgain::QuickCheckResult::Survived(res) => {
                                    qc_any_del = res.any_del;
                                    qc_res = Some(res);
                                }
                            }
                        }
                    }
                    if rem > 2 {
                        let (ch_cv, ch_deg) = small_stack.copy_to_child(orig_depth, depth + 1);
                        if !newly_cov.is_zero() {
                            dec_cv_for_newly_cov_small::<NW>(ct, &newly_cov, ch_cv);
                        }
                        if ctx.orderly_lvl >= 3 || qc_any_del {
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
                        child_multi,
                        child_forb,
                        acc,
                        depth + 1,
                        small_stack,
                        wgain_scr,
                        stats,
                        stop,
                        max_surv,
                        deadline,
                        qc_res,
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
                let (irred_ok, child_multi) = if ctx.irred {
                    check_irred_add_small::<NW>(ct, acc, irred_start_idx(ctx), depth, &covered, &multi, v)
                } else {
                    (true, SmallBitSet::<NW>::ZERO)
                };
                if !irred_ok {
                    stats.irred_prunes += 1;
                    cur_forb.set(v);
                    crate::wgain::dec_deg_for_v_small::<NW>(
                        ct,
                        v,
                        &uncov,
                        small_stack.deg_at_mut(orig_depth),
                    );
                    continue;
                }
                let newly_cov = SmallBitSet::<NW>::and_not_from_bitset(&ct.masks[v], &covered);
                let next_cov = covered.or_bitset(&ct.masks[v]);
                acc[depth] = v as u32;
                let mut child_forb = cur_forb;
                if ctx.orderly_lvl >= 3 {
                    child_forb = child_forb.or_bitset(&stats.of[v]);
                    if ctx.orderly_lvl >= 4 && depth + 1 >= 3 {
                        let pre = child_forb;
                        collect_o4_forb_words(ctx, acc, depth + 1, false, &mut child_forb.w);
                        if !child_forb.and_not(&pre).is_zero() {
                            stats.o4_events += 1;
                        }
                    }
                    if ctx.orderly_lvl >= 5 && depth + 1 >= 4 {
                        let pre = child_forb;
                        collect_o5_forb_words(ctx, acc, depth + 1, false, stats, &mut child_forb.w);
                        if !child_forb.and_not(&pre).is_zero() {
                            stats.o4_events += 1;
                        }
                    }
                }
                let mut qc_res: Option<crate::wgain::QuickCheckSurvived> = None;
                let mut qc_any_del = false;
                if ctx.wgain_preprune
                    && wg_ran
                    && ctx.wgain_pattab > 0
                    && ctx.wgain_mode != 3
                    && ctx.wgain_warm
                    && rem > ctx.wgain_min_rem
                    && rem >= 3
                {
                    let next_uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, &next_cov);
                    if !next_uncov.is_zero() {
                        match crate::wgain::wgain_quick_check_pattab::<NW>(
                            ct,
                            &next_uncov,
                            &mut child_forb,
                            &ctx.allowed_full,
                            rem - 1,
                            small_stack.warm_u16_at(orig_depth),
                            wgain_scr,
                        ) {
                            crate::wgain::QuickCheckResult::Pruned => {
                                stats.wgain_prunes += 1;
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
                            crate::wgain::QuickCheckResult::Uninit => {}
                            crate::wgain::QuickCheckResult::Survived(res) => {
                                qc_any_del = res.any_del;
                                qc_res = Some(res);
                            }
                        }
                    }
                }
                if rem > 2 {
                    let (ch_cv, ch_deg) = small_stack.copy_to_child(orig_depth, depth + 1);
                    if !newly_cov.is_zero() {
                        dec_cv_for_newly_cov_small::<NW>(ct, &newly_cov, ch_cv);
                    }
                    if ctx.orderly_lvl >= 3 || qc_any_del {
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
                    child_multi,
                    child_forb,
                    acc,
                    depth + 1,
                    small_stack,
                    wgain_scr,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                    qc_res,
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
            if ctx.irred {
                return pad_minimal_cover_from_acc::<NW>(ctx, rem, acc, depth, stats, stop, max_surv, deadline);
            }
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
                    multi,
                    cur_forb,
                    acc,
                    depth + 1,
                    small_stack,
                    wgain_scr,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                    None,
                ) {
                    return false;
                }
                cur_forb.set(v);
            }
            true
        }
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn unit_propagate_stateless_small<const NW: usize>(
    ctx: &ChainContext,
    rem: &mut usize,
    covered: &mut SmallBitSet<NW>,
    uncov: &mut SmallBitSet<NW>,
    forb: &mut SmallBitSet<NW>,
    acc: &mut [u32; MAX_N],
    depth: &mut usize,
    deg_out: &mut [u16; 640],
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
        let mut avail = SmallBitSet::<NW>::ZERO;
        let mut wi = 0;
        while wi < NW {
            avail.w[wi] = ctx.allowed_full.w[wi] & !forb.w[wi];
            wi += 1;
        }
        let mut t_unit = usize::MAX;
        let mut min_deg = u32::MAX;
        let mut w = 0;
        while w < NW {
            let mut bits = uncov.w[w];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let t = (w << 6) + b;
                let d = avail.count_and_bitset(&ct.coverer_bits[t]);
                if d == 0 {
                    stats.cap_prunes += 1;
                    return Err(true);
                }
                deg_out[t] = d as u16;
                if d < min_deg {
                    min_deg = d;
                }
                if d == 1 && t_unit == usize::MAX {
                    t_unit = t;
                }
            }
            w += 1;
        }
        if t_unit == usize::MAX || !ctx.unit_prop || *depth < min_d {
            return Ok((forced, min_deg));
        }
        let mut chosen_v = 0usize;
        let mut w_i = 0;
        while w_i < NW {
            let hit = avail.w[w_i] & ct.coverer_bits[t_unit].w[w_i];
            if hit != 0 {
                chosen_v = (w_i << 6) + hit.trailing_zeros() as usize;
                break;
            }
            w_i += 1;
        }
        if chosen_v == 0 {
            stats.cap_prunes += 1;
            return Err(true);
        }
        acc[*depth] = chosen_v as u32;
        *depth += 1;
        *rem -= 1;
        forced += 1;
        *covered = covered.or_bitset(&ct.masks[chosen_v]);
        *uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, covered);

        if inb_prod_check_and_forb_small(ctx, acc, *depth, forb) {
            return Err(true);
        }
        if ctx.orderly && orderly_cut(ctx, acc, *depth, false) {
            return Err(true);
        }
        if ctx.orderly_lvl >= 4 && o4_cut(ctx, acc, *depth, false) {
            stats.o4_events += 1;
            return Err(true);
        }
        if ctx.orderly_lvl >= 5 && o5_cut(ctx, acc, *depth, false, stats) {
            stats.o4_events += 1;
            return Err(true);
        }

        if ctx.orderly_lvl >= 3 {
            let mut add_forb = SmallBitSet::<NW>::from_bitset(&stats.of[chosen_v]);
            if ctx.orderly_lvl >= 4 && *depth >= 3 {
                let pre = add_forb;
                collect_o4_forb_words(ctx, acc, *depth, false, &mut add_forb.w);
                if !add_forb.and_not(&pre).and_not(forb).is_zero() {
                    stats.o4_events += 1;
                }
            }
            if ctx.orderly_lvl >= 5 && *depth >= 4 {
                let pre = add_forb;
                collect_o5_forb_words(ctx, acc, *depth, false, stats, &mut add_forb.w);
                if !add_forb.and_not(&pre).and_not(forb).is_zero() {
                    stats.o4_events += 1;
                }
            }
            *forb = forb.or(&add_forb);
        }

        if *rem == 0 {
            if uncov.is_zero() {
                return Err(check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline));
            }
            return Err(true);
        }
    }
}

/// Stateless zero-copy `SmallBitSet<NW>` DFS for `pattab >= 2`, `wgain == 4`:
/// zero `cv`/`deg` stack maintenance, on-demand bitset degrees, NEON `(B)/(E)` + top-`rem`,
/// and warm-first early pruning before unit propagation.
#[allow(clippy::too_many_arguments)]
fn cover_dfs_fast_pattab<const NW: usize>(
    ctx: &ChainContext,
    rem: usize,
    covered: SmallBitSet<NW>,
    forb: SmallBitSet<NW>,
    acc: &mut [u32; MAX_N],
    depth: usize,
    warm_ready: bool,
    pre_r0_in: Option<crate::wgain::WarmR0State>,
    small_stack: &mut SmallDfsStack,
    wgain_scr: &mut crate::wgain::WGainScratch,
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
                ctx.timed_out_hit.store(true, Ordering::Relaxed);
                stop.store(true, Ordering::Relaxed);
                return false;
            }
        }
    }
    if ctx.inb_prod && inb_prod_exceeded(ctx, acc, depth) {
        return true;
    }
    if ctx.orderly && orderly_cut(ctx, acc, depth, false) {
        return true;
    }
    if ctx.orderly_lvl >= 4 && o4_cut(ctx, acc, depth, false) {
        stats.o4_events += 1;
        return true;
    }
    if ctx.orderly_lvl >= 5 && o5_cut(ctx, acc, depth, false, stats) {
        stats.o4_events += 1;
        return true;
    }
    if ctx.nogood && depth >= 2 && depth <= ctx.nogood_max_depth && rem >= 2 {
        if let Some(ng_table) = ctx.nogood_table.as_ref() {
            let (ng_key, ng_lams, ng_nlam) =
                crate::nogood::canon_orbit(acc, depth, ctx.ct.p, &ctx.inv);
            let cur_rho = if ctx.orderly {
                ctx.root_rank[acc[1] as usize]
            } else {
                0
            };
            let forb_pop = forb.count_ones();
            if ng_table.lookup::<NW>(
                &ng_key,
                &ng_lams[..ng_nlam],
                rem,
                cur_rho,
                &forb,
                forb_pop,
                ctx.ct.p,
            ) {
                stats.nogood_hits += 1;
                return true;
            }
            let l1_before = stats.level1_covers;
            let gpu_before = stats.gpu_items;
            let o4_before = stats.o4_events;
            let entry_forb = forb;
            let entry_rem = rem;
            let ok = cover_dfs_fast_pattab_body::<NW>(
                ctx,
                rem,
                covered,
                forb,
                acc,
                depth,
                warm_ready,
                pre_r0_in,
                small_stack,
                wgain_scr,
                stats,
                stop,
                max_surv,
                deadline,
            );
            if ok
                && !stop.load(Ordering::Relaxed)
                && stats.level1_covers == l1_before
                && stats.gpu_items == gpu_before
                && (ctx.orderly_lvl <= 3 || stats.o4_events == o4_before)
            {
                if ng_table.insert::<NW>(
                    ng_key,
                    ng_lams[0].0,
                    entry_rem,
                    cur_rho,
                    &entry_forb,
                    ctx.ct.half,
                    ctx.ct.p,
                ) {
                    stats.nogood_learns += 1;
                }
            }
            return ok;
        }
    }
    cover_dfs_fast_pattab_body::<NW>(
        ctx,
        rem,
        covered,
        forb,
        acc,
        depth,
        warm_ready,
        pre_r0_in,
        small_stack,
        wgain_scr,
        stats,
        stop,
        max_surv,
        deadline,
    )
}

#[allow(clippy::too_many_arguments)]
fn cover_dfs_fast_pattab_body<const NW: usize>(
    ctx: &ChainContext,
    mut rem: usize,
    mut covered: SmallBitSet<NW>,
    mut forb: SmallBitSet<NW>,
    acc: &mut [u32; MAX_N],
    mut depth: usize,
    mut warm_ready: bool,
    pre_r0_in: Option<crate::wgain::WarmR0State>,
    small_stack: &mut SmallDfsStack,
    wgain_scr: &mut crate::wgain::WGainScratch,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    let orig_depth = depth;
    let orig_rem = rem;
    let rr_di = if stats.in_gpu_steal {
        usize::MAX
    } else if stats.steal_dualinh_rem > 0 {
        stats.steal_dualinh_rem
    } else {
        ctx.dualinh
    };
    if stats.in_gpu_steal
        && ctx.gpu_rem > 0
        && depth > stats.steal_root_depth
        && rem >= 4
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
        && ctx
            .gpu_hub
            .as_ref()
            .is_some_and(|h| h.gpu_starving.load(Ordering::Relaxed))
    {
        let (item_rho, item_sigma, item_t1, item_tau, item_t2) =
            compute_gpu_item_orderly(ctx, acc, depth, stats);
        stats.gpu_queue.push(
            crate::metal_gpu::GpuWorkItem::from_state_small::<NW>(
                rem, &covered, &forb, acc, depth,
            )
            .with_o5(item_rho, item_sigma, item_t1, item_tau, item_t2),
        );
        stats.gpu_items += 1;
        if stats.gpu_queue.len() >= 16 {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier(&mut stats.gpu_queue, stop);
            }
        }
        return true;
    }
    if !ctx.gpu_preprune
        && ctx.gpu_rem > 0
        && !stats.in_gpu_steal
        && ctx.gpu_hub.as_ref().is_none_or(|h| h.has_capacity())
        && rem >= 2
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
    {
        if ctx.dualinh_gpu_pre
            && rr_di != usize::MAX
            && rem < rr_di
            && rem >= ctx.dualinh_min_rem
        {
            let uncov_pre = SmallBitSet::<NW>::and_not_from_bitset(&ctx.ct.full, &covered);
            if !uncov_pre.is_zero()
                && dualinh_node::<NW>(
                    &ctx.ct,
                    &ctx.allowed_full,
                    rem,
                    depth,
                    &uncov_pre,
                    &mut forb,
                    false,
                    None,
                    rr_di,
                    ctx.dualinh_lp_active,
                    true,
                )
                .0
            {
                stats.cap_prunes += 1;
                return true;
            }
        }
        let (item_rho, item_sigma, item_t1, item_tau, item_t2) =
            compute_gpu_item_orderly(ctx, acc, depth, stats);
        let mut gitem = crate::metal_gpu::GpuWorkItem::from_state_small::<NW>(
            rem, &covered, &forb, acc, depth,
        ).with_o5(item_rho, item_sigma, item_t1, item_tau, item_t2);
        if stats.cur_parent_warm_w_ready {
            if stats.cur_parent_warm_w_pushed_id == u32::MAX {
                let lid = (stats.gpu_warm_w.len() / 512) as u32;
                stats.gpu_warm_w.extend_from_slice(&stats.cur_parent_warm_w);
                stats.cur_parent_warm_w_pushed_id = lid;
            }
            gitem.warm_w_id = stats.cur_parent_warm_w_pushed_id;
        }
        stats.gpu_queue.push(gitem);
        stats.gpu_items += 1;
        let flush_thresh = if ctx
            .gpu_hub
            .as_ref()
            .is_some_and(|h| h.frontier_len.load(Ordering::Relaxed) < 4096)
        {
            32
        } else if ctx.gpu_rem >= 8 {
            256
        } else {
            1024
        };
        if stats.gpu_queue.len() >= flush_thresh {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier_with_warm(&mut stats.gpu_queue, &mut stats.gpu_warm_w, stop);
                stats.cur_parent_warm_w_pushed_id = u32::MAX;
            }
        }
        return true;
    }

    let ct = &ctx.ct;
    #[cfg(feature = "cuda")]
    let c3_gpu_host = {
        static C3_CPU_TURBO: OnceLock<bool> = OnceLock::new();
        *C3_CPU_TURBO.get_or_init(|| {
            std::env::var("LR_C3_CPU_TURBO")
                .map(|v| v != "0" && !v.is_empty())
                .unwrap_or(true)
        }) && ctx.gpu_hub.is_some()
    };
    #[cfg(not(feature = "cuda"))]
    let c3_gpu_host = false;
    let fast_rem2 = FAST_REM2.load(Ordering::Relaxed) > 0 && !ctx.irred;
    if DEPTH_HIST.load(Ordering::Relaxed) && rem <= MAX_N {
        REM_HIST_GLOBAL[rem].fetch_add(1, Ordering::Relaxed);
    }
    if rem == 0 {
        if covered.is_eq_bitset(&ct.full) {
            return check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline);
        }
        return true;
    }
    if rem == 1 {
        let zero_multi = SmallBitSet::<NW>::ZERO;
        return handle_rem1_small(ctx, &covered, &zero_multi, &forb, acc, depth, stats, stop, max_surv, deadline);
    }
    if rem == 2 && fast_rem2 && (!ctx.orderly || depth >= ctx.min_prop_depth()) {
        return handle_rem2_small(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
    }

    let mut uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, &covered);
    let mut di_valid_at_orig = false;
    let mut di_fixed_pre = false;
    if rr_di != usize::MAX && rem < rr_di && rem >= ctx.dualinh_min_rem && !uncov.is_zero() {
        let (pruned, nf, valid) = dualinh_node::<NW>(
            ct,
            &ctx.allowed_full,
            rem,
            orig_depth,
            &uncov,
            &mut forb,
            false,
            None,
            rr_di,
            ctx.dualinh_lp_active,
            false,
        );
        if pruned {
            stats.cap_prunes += 1;
            return true;
        }
        di_valid_at_orig = valid;
        di_fixed_pre = nf > 0;
        if valid && ctx.dualinh_seed_wg && ctx.wgain_warm && !ctx.wgain_warm_persist {
            if dualinh_export_wgain_u16(orig_depth, ct.half, small_stack.warm_u16_at_mut(orig_depth)) {
                warm_ready = true;
            }
        }
    }
    let skip_wg_prefix = ctx.dualinh_skip_wg && di_valid_at_orig && ctx.gpu_rem > 0 && rem > ctx.gpu_rem;
    let mut pre_r0: Option<crate::wgain::WarmR0State> = if di_fixed_pre || skip_wg_prefix {
        None
    } else {
        pre_r0_in
    };
    let pattab_mode = ctx.wgain_pattab as u8;
    if !skip_wg_prefix
        && pre_r0.is_none()
        && ctx.wgain_preprune
        && ctx.wgain_warm
        && warm_ready
        && rem >= ctx.wgain_min_rem
        && rem >= 2
        && !uncov.is_zero()
    {
        let pw: &[u16] = if ctx.wgain_warm_persist {
            small_stack.persist_u16_mut()
        } else {
            small_stack.warm_u16_at(orig_depth)
        };
        match crate::wgain::wgain_warm_r0_pattab::<NW>(
            ct,
            &uncov,
            &mut forb,
            &ctx.allowed_full,
            rem,
            pattab_mode,
            pw,
            wgain_scr,
        ) {
            crate::wgain::WarmR0Result::Pruned => {
                stats.wgain_prunes += 1;
                stats.cap_prunes += 1;
                return true;
            }
            crate::wgain::WarmR0Result::Uninit => {}
            crate::wgain::WarmR0Result::Survived(st) => {
                stats.wgain_dels += st.dels as u64;
                pre_r0 = Some(st);
            }
        }
    }

    let mut deg_local = [0u16; 640];
    let eff_wg_min_rem = if c3_gpu_host && stats.in_gpu_steal {
        ctx.wgain_min_rem.max(3)
    } else {
        ctx.wgain_min_rem
    };
    let defer_up = (DEFER_UP.load(Ordering::Relaxed) > 0 || c3_gpu_host)
        && rem >= eff_wg_min_rem
        && rem >= 2
        && !uncov.is_zero()
        && !ctx.ovlcore;
    let mut need_up = defer_up;
    let (forced_init, mut min_deg) = if defer_up {
        (0u32, u32::MAX)
    } else {
        match unit_propagate_stateless_small::<NW>(
            ctx,
            &mut rem,
            &mut covered,
            &mut uncov,
            &mut forb,
            acc,
            &mut depth,
            &mut deg_local,
            stats,
            stop,
            max_surv,
            deadline,
        ) {
            Ok(res) => res,
            Err(ret) => return ret,
        }
    };
    if rem == 1 {
        let zero_multi = SmallBitSet::<NW>::ZERO;
        return handle_rem1_small(ctx, &covered, &zero_multi, &forb, acc, depth, stats, stop, max_surv, deadline);
    }
    if rem == 2 && fast_rem2 && (!ctx.orderly || depth >= ctx.min_prop_depth()) {
        return handle_rem2_small(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
    }

    let mut wg_ran = false;
    let mut wg_gains_valid = false;
    let mut parent_sum_w = 0u64;
    let mut parent_top_sum = 0u64;
    let mut parent_g_next = u16::MAX;
    let mut parent_kth = 0u16;
    let mut child_warm_ready = warm_ready;
    let use_wgain_force = WGAIN_FORCE.load(Ordering::Relaxed) > 0;
    if !skip_wg_prefix && rem >= eff_wg_min_rem && rem >= 2 && !uncov.is_zero() {
        let hw_weighted = ctx.hw_mode >= 2;
        let mut forced_prev = 1u32;
        let mut cascade_iters = 0usize;
        while forced_prev > 0 && cascade_iters < 4 && rem >= eff_wg_min_rem && rem >= 2 && !uncov.is_zero() {
            cascade_iters += 1;
            wg_ran = true;
            let pre_opt = if forced_init == 0 && cascade_iters == 1 {
                pre_r0
            } else {
                None
            };
            let warm_opt = if ctx.wgain_warm {
                if ctx.wgain_warm_persist {
                    Some(small_stack.persist_u16_mut())
                } else {
                    Some(small_stack.warm_u16_at_mut(orig_depth))
                }
            } else {
                None
            };
            let need_final_top_v = use_wgain_force || ctx.branch_mode == 7;
            let prefer_s6_steal_step =
                (stats.in_gpu_steal || c3_gpu_host || (ctx.gpu_rem > 0 && rem == ctx.gpu_rem + 1))
                    && (ctx.gpu_flags & 134_217_728) == 0;
            let eff_fast_exit = if (c3_gpu_host || (ctx.gpu_rem > 0 && rem == ctx.gpu_rem + 1))
                && ctx.wgain_fast_exit == 0
            {
                1u8
            } else {
                ctx.wgain_fast_exit
            };
            let wst = crate::wgain::wgain_finish_pattab::<NW>(
                ct,
                &uncov,
                &mut forb,
                &ctx.allowed_full,
                rem,
                pattab_mode,
                hw_weighted,
                ctx.ovlcore,
                eff_fast_exit,
                ctx.wgain_rounds,
                warm_opt,
                pre_opt,
                !ctx.wgain_warm_persist,
                need_final_top_v,
                prefer_s6_steal_step,
                &mut deg_local,
                wgain_scr,
            );
            stats.wgain_dels += wst.deletions as u64;
            child_warm_ready = ctx.wgain_warm;
            parent_sum_w = wst.sum_w;
            parent_top_sum = wst.top_sum;
            parent_g_next = wgain_scr.last_g_next();
            parent_kth = wgain_scr.last_kth();
            small_stack.warm_max_w[orig_depth] = wgain_scr.last_max_w();
            if wst.pruned {
                if wst.hw_pruned {
                    stats.hw_prunes += 1;
                } else {
                    stats.wgain_prunes += 1;
                }
                stats.cap_prunes += 1;
                return true;
            }
            // Weighted-gain forced-variable fixing `(F)` rule:
            // If g(v) > g_next + (top_sum - sum_w), then Top_rem(R \ {v}) < sum_w => v is forced!
            let mut forced_by_f = 0u32;
            if use_wgain_force
                && rem >= 2
                && parent_g_next < u16::MAX
                && parent_top_sum >= parent_sum_w
                && (!ctx.orderly || depth >= ctx.min_prop_depth())
            {
                let slack = parent_top_sum - parent_sum_w;
                let thresh = (parent_g_next as u64).saturating_add(slack);
                let mut f_list = [0u16; MAX_N];
                let mut f_cnt = 0usize;
                {
                    let tv = wgain_scr.top_v();
                    let ga = wgain_scr.gains_u16();
                    for r in 0..rem {
                        let v16 = tv[r];
                        let v = v16 as usize;
                        if v > 0 && !forb.test(v) && (ga[v] as u64) > thresh {
                            f_list[f_cnt] = v16;
                            f_cnt += 1;
                        }
                    }
                }
                for fi in 0..f_cnt {
                    if rem == 0 {
                        return true;
                    }
                    let fv = f_list[fi] as usize;
                    if forb.test(fv) {
                        // A previously forced variable's O3/O4 forbid killed another forced variable -> prune!
                        stats.cap_prunes += 1;
                        return true;
                    }
                    acc[depth] = fv as u32;
                    depth += 1;
                    rem -= 1;
                    forced_by_f += 1;
                    forb.set(fv);
                    covered = covered.or_bitset(&ct.masks[fv]);
                    uncov = SmallBitSet::<NW>::and_not_from_bitset(&ct.full, &covered);
                    if inb_prod_check_and_forb_small(ctx, acc, depth, &mut forb) {
                        return true;
                    }
                    if ctx.orderly && orderly_cut(ctx, acc, depth, false) {
                        return true;
                    }
                    if ctx.orderly_lvl >= 4 && o4_cut(ctx, acc, depth, false) {
                        stats.o4_events += 1;
                        return true;
                    }
                    if ctx.orderly_lvl >= 5 && o5_cut(ctx, acc, depth, false, stats) {
                        stats.o4_events += 1;
                        return true;
                    }
                    if ctx.orderly_lvl >= 3 {
                        let mut add_forb = SmallBitSet::<NW>::from_bitset(&stats.of[fv]);
                        if ctx.orderly_lvl >= 4 && depth >= 3 {
                            let pre = add_forb;
                            collect_o4_forb_words(ctx, acc, depth, false, &mut add_forb.w);
                            if !add_forb.and_not(&pre).and_not(&forb).is_zero() {
                                stats.o4_events += 1;
                            }
                        }
                        if ctx.orderly_lvl >= 5 && depth >= 4 {
                            let pre = add_forb;
                            collect_o5_forb_words(ctx, acc, depth, false, stats, &mut add_forb.w);
                            if !add_forb.and_not(&pre).and_not(&forb).is_zero() {
                                stats.o4_events += 1;
                            }
                        }
                        forb = forb.or(&add_forb);
                    }
                    if rem == 0 {
                        if uncov.is_zero() {
                            return check_level1_tuple(ctx, acc, stats, stop, max_surv, deadline);
                        }
                        return true;
                    }
                }
                if rem == 1 {
                    let zero_multi = SmallBitSet::<NW>::ZERO;
                    return handle_rem1_small(ctx, &covered, &zero_multi, &forb, acc, depth, stats, stop, max_surv, deadline);
                }
            }
            if wst.deletions == 0 && forced_by_f == 0 && !need_up {
                wg_gains_valid = parent_sum_w > 0;
                break;
            }
            need_up = false;
            let (forced_after, new_min_deg) = match unit_propagate_stateless_small::<NW>(
                ctx,
                &mut rem,
                &mut covered,
                &mut uncov,
                &mut forb,
                acc,
                &mut depth,
                &mut deg_local,
                stats,
                stop,
                max_surv,
                deadline,
            ) {
                Ok(res) => res,
                Err(ret) => return ret,
            };
            min_deg = new_min_deg;
            if rem == 1 {
                let zero_multi = SmallBitSet::<NW>::ZERO;
                return handle_rem1_small(ctx, &covered, &zero_multi, &forb, acc, depth, stats, stop, max_surv, deadline);
            }
            if rem == 2 && fast_rem2 && (!ctx.orderly || depth >= ctx.min_prop_depth()) {
                return handle_rem2_small(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
            }
            forced_prev = forced_after + forced_by_f;
            if forced_prev == 0 {
                wg_gains_valid = parent_sum_w > 0;
            }
        }
    }
    if need_up && !uncov.is_zero() {
        let (_, new_min_deg) = match unit_propagate_stateless_small::<NW>(
            ctx,
            &mut rem,
            &mut covered,
            &mut uncov,
            &mut forb,
            acc,
            &mut depth,
            &mut deg_local,
            stats,
            stop,
            max_surv,
            deadline,
        ) {
            Ok(res) => res,
            Err(ret) => return ret,
        };
        min_deg = new_min_deg;
        if rem == 1 {
            let zero_multi = SmallBitSet::<NW>::ZERO;
            return handle_rem1_small(ctx, &covered, &zero_multi, &forb, acc, depth, stats, stop, max_surv, deadline);
        }
    }

    // Hybrid CPU-prefix DUALINH anchor (`rem == rr_di`) and post-UP sync (`depth > orig_depth`):
    if rr_di != usize::MAX && rem >= ctx.dualinh_min_rem && rem >= 2 && !uncov.is_zero() {
        if di_valid_at_orig && depth > orig_depth {
            let (pruned, nf) = dualinh_sync_after_up::<NW>(
                ct,
                &ctx.allowed_full,
                rem,
                orig_depth,
                depth,
                &uncov,
                &mut forb,
            );
            if pruned {
                stats.cap_prunes += 1;
                return true;
            }
            if nf > 0 {
                let (forced_di, new_min_deg) = match unit_propagate_stateless_small::<NW>(
                    ctx,
                    &mut rem,
                    &mut covered,
                    &mut uncov,
                    &mut forb,
                    acc,
                    &mut depth,
                    &mut deg_local,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                ) {
                    Ok(res) => res,
                    Err(ret) => return ret,
                };
                min_deg = new_min_deg;
                if rem == 1 {
                    let zero_multi = SmallBitSet::<NW>::ZERO;
                    return handle_rem1_small(ctx, &covered, &zero_multi, &forb, acc, depth, stats, stop, max_surv, deadline);
                }
                if rem == 2 && fast_rem2 && (!ctx.orderly || depth >= ctx.min_prop_depth()) {
                    return handle_rem2_small(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
                }
                if forced_di > 0 {
                    wg_gains_valid = false;
                }
            }
        } else if !di_valid_at_orig && orig_rem >= rr_di && rem <= rr_di {
            let anchor_depth = depth;
            let (pruned, nf, valid) = dualinh_node::<NW>(
                ct,
                &ctx.allowed_full,
                rem,
                anchor_depth,
                &uncov,
                &mut forb,
                false,
                None,
                rem,
                ctx.dualinh_lp_active,
                false,
            );
            if pruned {
                stats.cap_prunes += 1;
                return true;
            }
            if valid && ctx.dualinh_seed_wg && ctx.wgain_warm && !ctx.wgain_warm_persist {
                if dualinh_export_wgain_u16(anchor_depth, ct.half, small_stack.warm_u16_at_mut(orig_depth)) {
                    child_warm_ready = true;
                }
            }
            if nf > 0 {
                let (forced_di, new_min_deg) = match unit_propagate_stateless_small::<NW>(
                    ctx,
                    &mut rem,
                    &mut covered,
                    &mut uncov,
                    &mut forb,
                    acc,
                    &mut depth,
                    &mut deg_local,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                ) {
                    Ok(res) => res,
                    Err(ret) => return ret,
                };
                min_deg = new_min_deg;
                if rem == 1 {
                    let zero_multi = SmallBitSet::<NW>::ZERO;
                    return handle_rem1_small(ctx, &covered, &zero_multi, &forb, acc, depth, stats, stop, max_surv, deadline);
                }
                if rem == 2 && fast_rem2 && (!ctx.orderly || depth >= ctx.min_prop_depth()) {
                    return handle_rem2_small(ctx, &covered, &forb, acc, depth, stats, stop, max_surv, deadline);
                }
                if forced_di > 0 {
                    wg_gains_valid = false;
                    if depth > anchor_depth && !uncov.is_zero() {
                        if dualinh_sync_after_up::<NW>(
                            ct,
                            &ctx.allowed_full,
                            rem,
                            anchor_depth,
                            depth,
                            &uncov,
                            &mut forb,
                        )
                        .0
                        {
                            stats.cap_prunes += 1;
                            return true;
                        }
                    }
                }
            }
        }
    }

    if ctx.gpu_preprune
        && ctx.gpu_rem > 0
        && !stats.in_gpu_steal
        && ctx.gpu_hub.as_ref().is_none_or(|h| h.has_capacity())
        && rem >= 2
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
    {
        let (item_rho, item_sigma, item_t1, item_tau, item_t2) =
            compute_gpu_item_orderly(ctx, acc, depth, stats);
        let mut gitem = crate::metal_gpu::GpuWorkItem::from_state_small::<NW>(
            rem, &covered, &forb, acc, depth,
        ).with_o5(item_rho, item_sigma, item_t1, item_tau, item_t2);
        if stats.cur_parent_warm_w_ready {
            if stats.cur_parent_warm_w_pushed_id == u32::MAX {
                let lid = (stats.gpu_warm_w.len() / 512) as u32;
                stats.gpu_warm_w.extend_from_slice(&stats.cur_parent_warm_w);
                stats.cur_parent_warm_w_pushed_id = lid;
            }
            gitem.warm_w_id = stats.cur_parent_warm_w_pushed_id;
        }
        stats.gpu_queue.push(gitem);
        stats.gpu_items += 1;
        let flush_thresh = if ctx
            .gpu_hub
            .as_ref()
            .is_some_and(|h| h.frontier_len.load(Ordering::Relaxed) < 4096)
        {
            32
        } else if ctx.gpu_rem >= 8 {
            256
        } else {
            1024
        };
        if stats.gpu_queue.len() >= flush_thresh {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier_with_warm(&mut stats.gpu_queue, &mut stats.gpu_warm_w, stop);
                stats.cur_parent_warm_w_pushed_id = u32::MAX;
            }
        }
        return true;
    }

    if uncov.is_zero() || min_deg == u32::MAX {
        let mut cur_forb = forb;
        for v in 1..=ct.half {
            if cur_forb.test(v) {
                continue;
            }
            acc[depth] = v as u32;
            if ctx.wgain_warm && !ctx.wgain_warm_persist && rem > 2 {
                small_stack.copy_warm_u16_to_child(orig_depth, depth + 1);
            }
            if !cover_dfs_fast_pattab::<NW>(
                ctx,
                rem - 1,
                covered,
                cur_forb,
                acc,
                depth + 1,
                child_warm_ready,
                None,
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
        return true;
    }

    let can_smart_branch = !ctx.orderly || depth >= ctx.min_prop_depth();
    let use_dual_branch = (ctx.branch_mode == 6 || ctx.branch_mode == 7 || ctx.branch_mode == 8)
        && wg_ran
        && can_smart_branch;
    // Wave E2 CPU-prefix branching (P18 2-step O3+O4 + P19 O(K)-scatter super-coverer amputation + CAND8)
    let e2_tcap: usize = if cfg!(feature = "cuda") { 24 } else { 8 };
    let use_e2_prefix = !stats.in_gpu_steal
        && ctx.gpu_rem > 0
        && rem > ctx.gpu_rem
        && can_smart_branch
        && ctx.branch_mode != 7
        && ctx.branch_mode != 8
        && !use_dual_branch;
    let mut e2_cvu_arr = [0u16; 640];
    let mut e2_cvu_ready = false;
    let mut e2_low_mask = SmallBitSet::<NW>::ZERO;
    let mut e2_low_mask_ready = false;
    let mut e2_save_parent_cvu = false;

    let mut best_t = usize::MAX;
    if ctx.branch_mode == 7 && wg_gains_valid && can_smart_branch && parent_g_next < u16::MAX && parent_top_sum >= parent_sum_w {
        let slack = parent_top_sum - parent_sum_w;
        let mut drop_arr = [0u32; 640];
        let mut ktop_arr = [0u8; 640];
        {
            let tv = wgain_scr.top_v();
            let ga = wgain_scr.gains_u16();
            for r in 0..rem {
                let v = tv[r] as usize;
                if v > 0 && !forb.test(v) {
                    let dr = (ga[v] as u32).saturating_sub(parent_g_next as u32);
                    if dr > 0 {
                        let mv = &ct.masks[v];
                        let mut wi = 0;
                        while wi < NW {
                            let mut bits = uncov.w[wi] & mv.w[wi];
                            while bits != 0 {
                                let b = bits.trailing_zeros() as usize;
                                bits &= bits - 1;
                                let t = (wi << 6) + b;
                                drop_arr[t] += dr;
                                ktop_arr[t] = ktop_arr[t].saturating_add(1);
                            }
                            wi += 1;
                        }
                    }
                }
            }
        }
        let wg_weights = wgain_scr.weights_u16();
        let mut best_eff = u32::MAX;
        let mut best_cuts = false;
        let mut best_drop = 0u32;
        let mut best_wt = 0u16;
        let mut w = 0;
        while w < NW {
            let mut u = uncov.w[w];
            while u != 0 {
                let bit = u.trailing_zeros() as usize;
                u &= u - 1;
                let t = (w << 6) + bit;
                let dt = drop_arr[t];
                let cuts = (dt as u64) > slack;
                let eff = if cuts { ktop_arr[t] as u32 } else { deg_local[t] as u32 };
                let wt = wg_weights[t];
                if best_t == usize::MAX
                    || eff < best_eff
                    || (eff == best_eff
                        && (cuts > best_cuts
                            || (cuts == best_cuts
                                && (dt > best_drop
                                    || (dt == best_drop && (wt > best_wt || (wt == best_wt && t < best_t)))))))
                {
                    best_eff = eff;
                    best_cuts = cuts;
                    best_drop = dt;
                    best_wt = wt;
                    best_t = t;
                }
            }
            w += 1;
        }
    } else if ctx.branch_mode == 8 && wg_ran && can_smart_branch {
        let wg_weights = wgain_scr.weights_u16();
        let deg_cap = min_deg.saturating_add(2);
        let mut best_score = 0u32;
        let mut w = 0;
        while w < NW {
            let mut u = uncov.w[w];
            while u != 0 {
                let bit = u.trailing_zeros() as usize;
                u &= u - 1;
                let t = (w << 6) + bit;
                let d = deg_local[t] as u32;
                if d <= deg_cap && d > 0 {
                    let score = ((wg_weights[t] as u32) << 8) / d;
                    if best_t == usize::MAX || score > best_score || (score == best_score && t < best_t) {
                        best_score = score;
                        best_t = t;
                    }
                }
            }
            w += 1;
        }
    } else if use_dual_branch {
        let wg_weights = wgain_scr.weights_u16();
        let mut best_wt = 0u16;
        let mut w = 0;
        while w < NW {
            let mut u = uncov.w[w];
            while u != 0 {
                let bit = u.trailing_zeros() as usize;
                u &= u - 1;
                let t = (w << 6) + bit;
                if deg_local[t] as u32 == min_deg {
                    let wt = wg_weights[t];
                    if best_t == usize::MAX || wt > best_wt || (wt == best_wt && t < best_t) {
                        best_wt = wt;
                        best_t = t;
                    }
                }
            }
            w += 1;
        }
    } else if use_e2_prefix {
        let is_hi = rem >= ctx.gpu_rem + 2;
        {
            let alive_now = SmallBitSet::<NW>::and_not_from_bitset(&ctx.allowed_full, &forb);
            let mut v_alive = [0u16; 640];
            let mut vn = 0usize;
            let mut hist = [0u16; 128];
            let mut max_cv = 0usize;

            // Compute cvu[v] = |uncov & mask[v]| incrementally from rem==gpu_rem+2 parent when available.
            let mut used_inc = false;
            if !is_hi && stats.pbr_cvu_valid && stats.pbr_parent_cvu.len() > ct.half {
                let mut delta_cnt = 0u32;
                let mut delta_w = [0u64; NW];
                for wi in 0..NW {
                    let d = stats.pbr_parent_uncov.w[wi] & !uncov.w[wi];
                    delta_w[wi] = d;
                    delta_cnt += d.count_ones();
                }
                if delta_cnt <= 48 {
                    e2_cvu_arr[..=ct.half].copy_from_slice(&stats.pbr_parent_cvu[..=ct.half]);
                    for wi in 0..NW {
                        let mut bits = delta_w[wi];
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let t = (wi << 6) + b;
                            for &v16 in &ct.coverers[t] {
                                let v = v16 as usize;
                                e2_cvu_arr[v] = e2_cvu_arr[v].wrapping_sub(1);
                            }
                        }
                    }
                    for wi in 0..NW {
                        let mut bits = alive_now.w[wi];
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let v = (wi << 6) + b;
                            let c = (e2_cvu_arr[v] as usize).min(127);
                            hist[c] += 1;
                            if c > max_cv {
                                max_cv = c;
                            }
                            v_alive[vn] = v as u16;
                            vn += 1;
                        }
                    }
                    used_inc = true;
                }
            }
            if !used_inc {
                for wi in 0..NW {
                    let mut bits = alive_now.w[wi];
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        let v = (wi << 6) + b;
                        let c = uncov.count_and_bitset(&ct.masks[v]) as usize;
                        e2_cvu_arr[v] = c as u16;
                        let cb = c.min(127);
                        hist[cb] += 1;
                        if cb > max_cv {
                            max_cv = cb;
                        }
                        v_alive[vn] = v as u16;
                        vn += 1;
                    }
                }
            }
            e2_cvu_ready = true;
            if rem == ctx.gpu_rem + 2 {
                e2_save_parent_cvu = true;
            }

            // O(V) counting-bucket Top-K (K=32) super-coverers + O(K) excess scatter into exc_t
            let mut topk_list = [(0u16, 0u16); 32];
            let mut topk_n = 0usize;
            let mut exc_t = [0u16; 640];
            let k_want = 32usize.min(vn);
            if k_want > 0 {
                let mut acc_k = 0usize;
                let mut c_hi = max_cv;
                let topk_thresh: u16 = loop {
                    acc_k += hist[c_hi] as usize;
                    if acc_k >= k_want || c_hi == 0 {
                        break c_hi as u16;
                    }
                    c_hi -= 1;
                };
                let base_thr = topk_thresh.saturating_sub(1);
                for &v16 in &v_alive[..vn] {
                    let v = v16 as usize;
                    let cv = e2_cvu_arr[v];
                    if cv > topk_thresh && topk_n < 32 {
                        let ex = cv - base_thr;
                        topk_list[topk_n] = (ex, v16);
                        topk_n += 1;
                        let mv = &ct.masks[v];
                        for wi in 0..NW {
                            let mut bits = uncov.w[wi] & mv.w[wi];
                            while bits != 0 {
                                let b = bits.trailing_zeros() as usize;
                                bits &= bits - 1;
                                exc_t[(wi << 6) + b] = exc_t[(wi << 6) + b].saturating_add(ex);
                            }
                        }
                    }
                }
                if topk_thresh > 0 && topk_n < k_want {
                    let ex = topk_thresh - base_thr;
                    if ex > 0 {
                        for &v16 in &v_alive[..vn] {
                            if topk_n >= k_want {
                                break;
                            }
                            let v = v16 as usize;
                            if e2_cvu_arr[v] == topk_thresh {
                                topk_list[topk_n] = (ex, v16);
                                topk_n += 1;
                                let mv = &ct.masks[v];
                                for wi in 0..NW {
                                    let mut bits = uncov.w[wi] & mv.w[wi];
                                    while bits != 0 {
                                        let b = bits.trailing_zeros() as usize;
                                        bits &= bits - 1;
                                        exc_t[(wi << 6) + b] = exc_t[(wi << 6) + b].saturating_add(ex);
                                    }
                                }
                            }
                        }
                    }
                }
            }

            if is_hi {
                // P18: Pre-filtered exact 2-step O3+O4 + excess-cvu GPU hardness (PAD=5, alpha=20)
                let deg_cap = min_deg.saturating_add(5);
                let hi3_cap = if cfg!(feature = "cuda") { 64usize } else { 16usize };
                let tcap = if rem >= ctx.gpu_rem + 3 { hi3_cap } else { e2_tcap.min(640) };
                let mut t_scored = [(0i32, 0u16); 640];
                let mut ts_n = 0usize;
                let low_cap = min_deg.saturating_add(2);
                for wi in 0..NW {
                    let mut u = uncov.w[wi];
                    while u != 0 {
                        let bit = u.trailing_zeros() as usize;
                        u &= u - 1;
                        let t = (wi << 6) + bit;
                        let d = deg_local[t] as u32;
                        if d <= low_cap {
                            e2_low_mask.w[wi] |= 1u64 << bit;
                        }
                        if d <= deg_cap && ts_n < 640 {
                            let sc = (d as i32) * 100 - 25 * (exc_t[t] as i32);
                            t_scored[ts_n] = (sc, t as u16);
                            ts_n += 1;
                        }
                    }
                }
                e2_low_mask_ready = true;
                if ts_n > tcap {
                    t_scored[..ts_n].select_nth_unstable_by(tcap - 1, |a, b| a.cmp(b));
                    ts_n = tcap;
                }
                // Sort pre-filtered candidates by scatter score ASC so branch-and-bound prunes aggressively!
                t_scored[..ts_n].sort_unstable_by(|a, b| a.cmp(b));

                let do_o4 = ctx.orderly_lvl >= 4 && depth + 1 >= 3;
                let mut sim_acc = *acc;
                let mut best_score: i64 = i64::MAX;
                for &(_, t16) in &t_scored[..ts_n] {
                    let t = t16 as usize;
                    let cov = alive_now.and_bitset(&ct.coverer_bits[t]);
                    let mut ctmp = [(0u16, 0u16); 64];
                    let mut cm = 0usize;
                    for wi in 0..NW {
                        let mut bits = cov.w[wi];
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let v = (wi << 6) + b;
                            if cm < 64 {
                                let ld = e2_low_mask.count_and_bitset(&ct.masks[v]) as u16;
                                ctmp[cm] = (e2_cvu_arr[v] + 2 * ld, v as u16);
                                cm += 1;
                            }
                        }
                    }
                    ctmp[..cm].sort_unstable_by(|a, b| b.cmp(a));
                    let mut sim_alive = alive_now;
                    let mut total_cost: i64 = 0;
                    for ci in 0..cm {
                        let v = ctmp[ci].1 as usize;
                        if !sim_alive.test(v) {
                            continue;
                        }
                        let ch_uncov = uncov.and_not_bitset(&ct.masks[v]);
                        if ch_uncov.is_zero() {
                            sim_alive.w[v >> 6] &= !(1u64 << (v & 63));
                            continue;
                        }
                        let mut ch_alive = sim_alive;
                        ch_alive.w[v >> 6] &= !(1u64 << (v & 63));
                        if ctx.orderly_lvl >= 3 {
                            ch_alive = ch_alive.and_not_bitset(&stats.of[v]);
                            if do_o4 {
                                sim_acc[depth] = v as u32;
                                let mut o4f = [0u64; NW];
                                collect_o4_forb_words(ctx, &sim_acc, depth + 1, false, &mut o4f);
                                for wi2 in 0..NW {
                                    ch_alive.w[wi2] &= !o4f[wi2];
                                }
                            }
                        }
                        let mut md = u32::MAX;
                        'md_scan_e2: for wi2 in 0..NW {
                            let mut u2 = ch_uncov.w[wi2];
                            while u2 != 0 {
                                let b2 = u2.trailing_zeros() as usize;
                                u2 &= u2 - 1;
                                let t2 = (wi2 << 6) + b2;
                                let d2 = ch_alive.count_and_bitset(&ct.coverer_bits[t2]);
                                if d2 < md {
                                    md = d2;
                                    if md == 0 {
                                        break 'md_scan_e2;
                                    }
                                }
                            }
                        }
                        if md > 0 && md < u32::MAX {
                            let mut exc_rem: i64 = 0;
                            for ki in 0..topk_n {
                                let (ex, kv) = topk_list[ki];
                                if ch_alive.test(kv as usize) {
                                    exc_rem += ex as i64;
                                }
                            }
                            total_cost += (md as i64) * (128 + 20 * exc_rem);
                            if total_cost >= best_score {
                                break;
                            }
                        }
                        sim_alive.w[v >> 6] &= !(1u64 << (v & 63));
                    }
                    if total_cost < best_score {
                        best_score = total_cost;
                        best_t = t;
                    }
                }
            } else {
                // P19: O(K)-Scatter Excess-CVU Super-Coverer Amputation at rem == gpu_rem + 1 (PAD=3, alpha=35)
                let deg_cap = min_deg.saturating_add(3);
                let wg_weights = wgain_scr.weights_u16();
                let mut best_score: i64 = i64::MAX;
                for wi in 0..NW {
                    let mut u = uncov.w[wi];
                    while u != 0 {
                        let bit = u.trailing_zeros() as usize;
                        u &= u - 1;
                        let t = (wi << 6) + bit;
                        let d = deg_local[t] as u32;
                        if d <= deg_cap {
                            let wt = if wg_ran { wg_weights[t] as i64 } else { 0 };
                            let sc = ((d as i64) * 100 - 35 * (exc_t[t] as i64)) * 4096 + (wt << 2) + (t as i64);
                            if sc < best_score {
                                best_score = sc;
                                best_t = t;
                            }
                        }
                    }
                }
            }
        }
    } else {
        let mut w = 0;
        while w < NW {
            let mut u = uncov.w[w];
            while u != 0 {
                let bit = u.trailing_zeros() as usize;
                u &= u - 1;
                let t = (w << 6) + bit;
                if deg_local[t] as u32 == min_deg {
                    best_t = t;
                    break;
                }
            }
            if best_t != usize::MAX {
                break;
            }
            w += 1;
        }
    }

    if best_t == usize::MAX {
        return true;
    }

    let cov_t = &ct.coverer_bits[best_t];
    let mut cand = [(0u16, 0u16); 640];
    let mut m = 0usize;
    if use_dual_branch || (ctx.branch_mode == 9 && wg_gains_valid && can_smart_branch) {
        let wg_gains = wgain_scr.gains_u16();
        let mut wi = 0;
        while wi < NW {
            let mut bits = cov_t.w[wi] & ctx.allowed_full.w[wi] & !forb.w[wi];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let v = (wi << 6) + b;
                cand[m] = (wg_gains[v], v as u16);
                m += 1;
            }
            wi += 1;
        }
        cand[..m].sort_unstable_by(|a, b| b.cmp(a));
    } else if use_e2_prefix {
        // CAND8: cvu + 2*lowDeg DESC on rem >= gpu_rem + 2; cvu DESC on rem == gpu_rem + 1
        let use_ld = rem >= ctx.gpu_rem + 2;
        if use_ld && !e2_low_mask_ready {
            let low_cap = min_deg.saturating_add(2);
            for wi2 in 0..NW {
                let mut u2 = uncov.w[wi2];
                while u2 != 0 {
                    let b2 = u2.trailing_zeros() as usize;
                    u2 &= u2 - 1;
                    let t2 = (wi2 << 6) + b2;
                    if (deg_local[t2] as u32) <= low_cap {
                        e2_low_mask.w[wi2] |= 1u64 << b2;
                    }
                }
            }
        }
        let mut wi = 0;
        while wi < NW {
            let mut bits = cov_t.w[wi] & ctx.allowed_full.w[wi] & !forb.w[wi];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let v = (wi << 6) + b;
                let cv = if e2_cvu_ready {
                    e2_cvu_arr[v]
                } else {
                    uncov.count_and_bitset(&ct.masks[v]) as u16
                };
                let key = if use_ld {
                    cv + 2 * (e2_low_mask.count_and_bitset(&ct.masks[v]) as u16)
                } else {
                    cv
                };
                cand[m] = (key, v as u16);
                m += 1;
            }
            wi += 1;
        }
        cand[..m].sort_unstable_by(|a, b| b.cmp(a));
    } else if (ctx.branch_mode == 4 || ctx.branch_mode == 6 || ctx.branch_mode == 9) && (!ctx.orderly || depth >= ctx.min_prop_depth()) {
        let mut wi = 0;
        while wi < NW {
            let mut bits = cov_t.w[wi] & ctx.allowed_full.w[wi] & !forb.w[wi];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let v = (wi << 6) + b;
                cand[m] = (uncov.count_and_bitset(&ct.masks[v]) as u16, v as u16);
                m += 1;
            }
            wi += 1;
        }
        cand[..m].sort_unstable_by(|a, b| b.cmp(a));
    } else {
        let mut wi = 0;
        while wi < NW {
            let mut bits = cov_t.w[wi] & ctx.allowed_full.w[wi] & !forb.w[wi];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let v = (wi << 6) + b;
                cand[m] = (0, v as u16);
                m += 1;
            }
            wi += 1;
        }
    }

    // Save parent gains on SmallDfsStack for O(1) sibling (B)/(E) cut + delta-subtraction Round-0 pre-prune
    let can_delta_r0 = wg_gains_valid
        && small_stack.gu16_stride > 0
        && ctx.wgain_preprune
        && ctx.wgain_warm
        && !ctx.wgain_warm_persist
        && rem > ctx.wgain_min_rem
        && rem >= if fast_rem2 { 4 } else { 3 }
        && !uncov.is_zero();
    if wg_gains_valid && small_stack.gu16_stride > 0 {
        let gp = small_stack.warm_gains_at_mut(orig_depth);
        let n_cp = gp.len().min(wgain_scr.gains_u16().len());
        gp[..n_cp].copy_from_slice(&wgain_scr.gains_u16()[..n_cp]);
    }
    // Build O(1) parent-side sibling (B)/(E) top-K tracker
    let mut sib_top = [(0u16, 0u16); 64];
    let mut sib_k = 0usize;
    let mut sib_alive = 0u64;
    if wg_gains_valid && small_stack.gu16_stride > 0 && m >= 2 && rem >= 2 {
        let g_arr = wgain_scr.gains_u16();
        let mut c_hi = 0usize;
        for &(_, v16) in &cand[..m] {
            if g_arr[v16 as usize] >= parent_kth {
                c_hi += 1;
            }
        }
        if c_hi > 0 {
            let k_cap = (rem + m).min(64);
            if wgain_scr.last_n_blks() > 0 {
                sib_k = wgain_scr.extract_sib_top_bmax(k_cap, parent_kth, &mut sib_top);
            } else {
                let mut wi = 0;
                let mut kth_cap = 0u16;
                while wi < NW {
                    let mut bits = ctx.allowed_full.w[wi] & !forb.w[wi];
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        let v = (wi << 6) + b;
                        let gv = g_arr[v];
                        if sib_k < k_cap {
                            let mut j = sib_k;
                            while j > 0 && sib_top[j - 1].0 < gv {
                                sib_top[j] = sib_top[j - 1];
                                j -= 1;
                            }
                            sib_top[j] = (gv, v as u16);
                            sib_k += 1;
                            if sib_k == k_cap {
                                kth_cap = sib_top[k_cap - 1].0;
                            }
                        } else if gv > kth_cap {
                            let mut j = k_cap - 1;
                            while j > 0 && sib_top[j - 1].0 < gv {
                                sib_top[j] = sib_top[j - 1];
                                j -= 1;
                            }
                            sib_top[j] = (gv, v as u16);
                            kth_cap = sib_top[k_cap - 1].0;
                        }
                    }
                    wi += 1;
                }
            }
            sib_alive = if sib_k >= 64 { u64::MAX } else { (1u64 << sib_k) - 1 };
        }
    }

    let saved_pbr_cvu_valid = stats.pbr_cvu_valid;
    if e2_save_parent_cvu {
        if stats.pbr_parent_cvu.len() <= ct.half {
            stats.pbr_parent_cvu.resize(ct.half + 1, 0);
        }
        stats.pbr_parent_cvu[..=ct.half].copy_from_slice(&e2_cvu_arr[..=ct.half]);
        stats.pbr_parent_uncov = small_to_bitset(&uncov);
        stats.pbr_cvu_valid = true;
    }
    let saved_warm_ready = stats.cur_parent_warm_w_ready;
    let saved_warm_pushed = stats.cur_parent_warm_w_pushed_id;
    if !stats.in_gpu_steal
        && ctx.gpu_rem > 0
        && rem == ctx.gpu_rem + 1
        && wg_ran
        && ctx.wgain_warm
        && !ctx.wgain_warm_persist
        && ctx.gpu_hub.is_some()
        && ct.half <= 512
    {
        let w = small_stack.warm_u16_at(orig_depth);
        let lim = ct.half.min(w.len());
        let mut max_w = 1u16;
        for &x in &w[..lim] {
            if x > max_w {
                max_w = x;
            }
        }
        if stats.cur_parent_warm_w.len() != 512 {
            stats.cur_parent_warm_w.resize(512, 96u8);
        }
        let mw = max_w as u64;
        let recip = ((128u64 << 16) + (mw >> 1)) / mw;
        for i in 0..lim {
            let sc = ((w[i] as u64) * recip + 32768u64) >> 16;
            stats.cur_parent_warm_w[i] = sc.clamp(1, 128) as u8;
        }
        for b in &mut stats.cur_parent_warm_w[lim..512] {
            *b = 96u8;
        }
        stats.cur_parent_warm_w_ready = true;
        stats.cur_parent_warm_w_pushed_id = u32::MAX;
    }
    let mut cur_forb = forb;
    for (ci, &(_, v16)) in cand[..m].iter().enumerate() {
        let v = v16 as usize;
        if cur_forb.test(v) {
            continue;
        }
        // O(1) parent-side sibling (B) / (E) cut using already-converged parent dual state
        if sib_k >= rem && ci > 0 {
            let mut tmp = sib_alive;
            let mut top_s = 0u64;
            let mut kth_s = 0u16;
            let mut cnt = 0usize;
            while tmp != 0 && cnt < rem {
                let idx = tmp.trailing_zeros() as usize;
                tmp &= tmp - 1;
                let gv = sib_top[idx].0;
                top_s += gv as u64;
                kth_s = gv;
                cnt += 1;
            }
            if cnt == rem {
                if top_s < parent_sum_w {
                    stats.wgain_prunes += 1;
                    stats.cap_prunes += 1;
                    break;
                }
                let gv_cur = small_stack.warm_gains_at(orig_depth)[v];
                if gv_cur < kth_s && (gv_cur as u64) + (top_s - kth_s as u64) < parent_sum_w {
                    stats.wgain_dels += 1;
                    cur_forb.set(v);
                    for si in 0..sib_k {
                        if sib_top[si].1 == v16 {
                            sib_alive &= !(1u64 << si);
                            break;
                        }
                    }
                    continue;
                }
            }
        }
        if ci >= 1
            && rem >= 5
            && ci + 1 < m
            && !stats.in_gpu_steal
            && (ctx.gpu_rem == 0 || rem >= ctx.gpu_rem + 1)
            && (!ctx.orderly || depth >= ctx.min_prop_depth())
        {
            if let Some(hub) = ctx.cpu_steal.as_ref() {
                if hub.idle_workers.load(Ordering::Relaxed) > 0 {
                    let mut batch = Vec::with_capacity(m - ci);
                    let warm_snap = if ctx.wgain_warm && !ctx.wgain_warm_persist && rem > 2 {
                        Some(small_stack.warm_u16_at(orig_depth).to_vec())
                    } else {
                        None
                    };
                    for &(_, sv16) in &cand[ci..m] {
                        let sv = sv16 as usize;
                        if cur_forb.test(sv) {
                            continue;
                        }
                        let s_cov = covered.or_bitset(&ct.masks[sv]);
                        let mut s_acc = *acc;
                        s_acc[depth] = sv as u32;
                        let mut s_forb = cur_forb;
                        if ctx.orderly_lvl >= 3 {
                            s_forb = s_forb.or_bitset(&stats.of[sv]);
                            if ctx.orderly_lvl >= 4 && depth + 1 >= 3 {
                                let pre = s_forb;
                                collect_o4_forb_words(ctx, &s_acc, depth + 1, false, &mut s_forb.w);
                                if !s_forb.and_not(&pre).is_zero() {
                                    stats.o4_events += 1;
                                }
                            }
                            if ctx.orderly_lvl >= 5 && depth + 1 >= 4 {
                                let pre = s_forb;
                                collect_o5_forb_words(ctx, &s_acc, depth + 1, false, stats, &mut s_forb.w);
                                if !s_forb.and_not(&pre).is_zero() {
                                    stats.o4_events += 1;
                                }
                            }
                        }
                        if inb_prod_check_and_forb_small(ctx, &s_acc, depth + 1, &mut s_forb) {
                            cur_forb.set(sv);
                            continue;
                        }
                        batch.push(CpuStealItem {
                            rem: rem - 1,
                            depth: depth + 1,
                            covered: small_to_bitset(&s_cov),
                            forb: small_to_bitset(&s_forb),
                            acc: s_acc,
                            warm_w: warm_snap.clone(),
                        });
                        cur_forb.set(sv);
                    }
                    hub.push_batch(batch);
                    break;
                }
            }
        }
        let next_cov = covered.or_bitset(&ct.masks[v]);
        acc[depth] = v as u32;
        let mut child_forb = cur_forb;
        if ctx.orderly_lvl >= 3 {
            child_forb = child_forb.or_bitset(&stats.of[v]);
            if ctx.orderly_lvl >= 4 && depth + 1 >= 3 {
                let pre = child_forb;
                collect_o4_forb_words(ctx, acc, depth + 1, false, &mut child_forb.w);
                if !child_forb.and_not(&pre).is_zero() {
                    stats.o4_events += 1;
                }
            }
            if ctx.orderly_lvl >= 5 && depth + 1 >= 4 {
                let pre = child_forb;
                collect_o5_forb_words(ctx, acc, depth + 1, false, stats, &mut child_forb.w);
                if !child_forb.and_not(&pre).is_zero() {
                    stats.o4_events += 1;
                }
            }
        }
        if inb_prod_check_and_forb_small(ctx, acc, depth + 1, &mut child_forb) {
            cur_forb.set(v);
            continue;
        }
        let mut child_pre_r0: Option<crate::wgain::WarmR0State> = None;
        let mut pruned_by_delta = false;
        if can_delta_r0 {
            let delta_uncov = uncov.and_bitset(&ct.masks[v]);
            if !delta_uncov.is_zero() {
                match crate::wgain::wgain_delta_r0_pattab::<NW>(
                    ct,
                    &delta_uncov,
                    &mut child_forb,
                    &ctx.allowed_full,
                    rem - 1,
                    small_stack.warm_u16_at(orig_depth),
                    small_stack.warm_gains_at(orig_depth),
                    parent_sum_w,
                    parent_kth,
                    small_stack.warm_max_w[orig_depth],
                    wgain_scr,
                ) {
                    crate::wgain::WarmR0Result::Pruned => {
                        stats.wgain_prunes += 1;
                        stats.cap_prunes += 1;
                        pruned_by_delta = true;
                    }
                    crate::wgain::WarmR0Result::Uninit => {}
                    crate::wgain::WarmR0Result::Survived(st) => {
                        stats.wgain_dels += st.dels as u64;
                        child_pre_r0 = Some(st);
                    }
                }
            }
        }
        if !pruned_by_delta {
            if ctx.wgain_warm && !ctx.wgain_warm_persist && rem > 2 {
                small_stack.copy_warm_u16_to_child(orig_depth, depth + 1);
            }
            if !cover_dfs_fast_pattab::<NW>(
                ctx,
                rem - 1,
                next_cov,
                child_forb,
                acc,
                depth + 1,
                child_warm_ready,
                child_pre_r0,
                small_stack,
                wgain_scr,
                stats,
                stop,
                max_surv,
                deadline,
            ) {
                stats.pbr_cvu_valid = saved_pbr_cvu_valid;
                stats.cur_parent_warm_w_ready = saved_warm_ready;
                stats.cur_parent_warm_w_pushed_id = saved_warm_pushed;
                return false;
            }
        }
        cur_forb.set(v);
        if sib_k >= rem {
            for si in 0..sib_k {
                if sib_top[si].1 == v16 {
                    sib_alive &= !(1u64 << si);
                    break;
                }
            }
        }
    }
    stats.pbr_cvu_valid = saved_pbr_cvu_valid;
    stats.cur_parent_warm_w_ready = saved_warm_ready;
    stats.cur_parent_warm_w_pushed_id = saved_warm_pushed;
    true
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
                ctx.timed_out_hit.store(true, Ordering::Relaxed);
                stop.store(true, Ordering::Relaxed);
                return false;
            }
        }
    }
    if ctx.inb_prod && inb_prod_exceeded(ctx, acc, depth) {
        return true;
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
    if stats.in_gpu_steal
        && ctx.gpu_rem > 0
        && depth > stats.steal_root_depth
        && rem >= 4
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
        && ctx
            .gpu_hub
            .as_ref()
            .is_some_and(|h| h.gpu_starving.load(Ordering::Relaxed))
    {
        let (item_rho, item_sigma, item_t1, item_tau, item_t2) =
            compute_gpu_item_orderly(ctx, acc, depth, stats);
        stats.gpu_queue.push(
            crate::metal_gpu::GpuWorkItem::from_state(rem, &covered, &forb, acc, depth)
                .with_o5(item_rho, item_sigma, item_t1, item_tau, item_t2),
        );
        stats.gpu_items += 1;
        if stats.gpu_queue.len() >= 16 {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier(&mut stats.gpu_queue, stop);
            }
        }
        return true;
    }
    if !ctx.gpu_preprune
        && ctx.gpu_rem > 0
        && !stats.in_gpu_steal
        && ctx.gpu_hub.as_ref().is_none_or(|h| h.has_capacity())
        && rem >= 2
        && rem <= ctx.gpu_rem
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
    {
        let (item_rho, item_sigma, item_t1, item_tau, item_t2) =
            compute_gpu_item_orderly(ctx, acc, depth, stats);
        stats
            .gpu_queue
            .push(crate::metal_gpu::GpuWorkItem::from_state(
                rem, &covered, &forb, acc, depth,
            ).with_o5(item_rho, item_sigma, item_t1, item_tau, item_t2));
        stats.gpu_items += 1;
        if stats.gpu_queue.len() >= 1024 {
            if let Some(hub) = ctx.gpu_hub.as_ref() {
                hub.push_frontier(&mut stats.gpu_queue, stop);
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

    // Task S7: sbdd4-style weighted-gain `(B)/(E)` pruning (env LR_WGAIN=1..5).
    // Runs right after fast cap2 and BEFORE the LP block so `(E)` deletions also shrink the LP.
    let mut wg_ran = false;
    if ctx.wgain_mode > 0 && rem >= ctx.wgain_min_rem && rem >= 2 {
        let wmode = match ctx.wgain_mode {
            1 => crate::wgain::WGainMode::InvDeg,
            2 => crate::wgain::WGainMode::InvDegSq,
            3 => crate::wgain::WGainMode::IterDual,
            4 => crate::wgain::WGainMode::Subgrad,
            _ => crate::wgain::WGainMode::SubgradCap2,
        };
        let hw_weighted = ctx.hw_mode >= 2;
        let mut forced_prev = 1u32;
        let mut cascade_iters = 0usize;
        while forced_prev > 0 && cascade_iters < 3 && rem >= ctx.wgain_min_rem && rem >= 2 {
            cascade_iters += 1;
            wg_ran = true;
            let wst = WGAIN_SCR.with(|cell| {
                let mut scr = cell.borrow_mut();
                let st = &mut dfs_stack[orig_depth];
                crate::wgain::wgain_prune_inc_ex(
                    ct,
                    &uncov,
                    &mut forb,
                    rem,
                    wmode,
                    false,
                    hw_weighted,
                    ctx.wgain_rounds,
                    None,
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
            if wst.deletions == 0 {
                break;
            }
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
            forced_prev = forced_after;
        }
    }
    let _ = wg_ran;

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

    // Fast 2-step A A^T correlation MRV branching (LR_BRANCH=4: strict min_deg, 5: min_deg + 1, 6: dual-guided).
    if (ctx.branch_mode == 4 || ctx.branch_mode == 5 || ctx.branch_mode == 6)
        && (!ctx.orderly || depth >= ctx.min_prop_depth())
    {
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
        if ctx.orderly && !crate::math::is_prime(ctx.ct.p) {
            if orderly_cut(ctx, &acc, n, true)
                || (ctx.orderly_lvl >= 4 && o4_cut(ctx, &acc, n, true))
                || (ctx.orderly_lvl >= 5 && o5_cut(ctx, &acc, n, true, stats))
            {
                continue;
            }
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
    let use_wgain = ctx.gpu_wgain;
    let use_branch4 = ctx.branch_mode == 4 || ctx.branch_mode == 6;
    while !pending.is_empty() && !stop.load(Ordering::Relaxed) {
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                ctx.timed_out_hit.store(true, Ordering::Relaxed);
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
                    ctx.timed_out_hit.store(true, Ordering::Relaxed);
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
                        stats_out.l1_hash = stats_out.l1_hash.wrapping_add(ls.l1_hash);
                        stats_out.lift_checks += ls.lift_checks;
                        stats_out.fast_witness_hits += ls.fast_witness_hits;
                        stats_out.full_witness_hits += ls.full_witness_hits;
                        stats_out.gcd_hits += ls.gcd_hits;
                        stats_out.few_except_hits += ls.few_except_hits;
                        stats_out.coset_wshift_hits += ls.coset_wshift_hits;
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
    stop_on_full: bool,
    shard: Option<(usize, usize)>,
    seen: &mut usize,
    out: &mut Vec<WorkItem>,
) {
    if depth >= target_depth || rem <= 1 || (stop_on_full && ct.full.first_diff(&covered, ct.nw).is_none()) {
        let idx = *seen;
        *seen += 1;
        if shard.is_none_or(|(si, sn)| idx % sn == si) {
            out.push(WorkItem {
                rem,
                covered,
                forb,
                acc: *acc,
                depth,
            });
        }
        return;
    }
    match pick_mrv_time(ct, &covered, &forb) {
        Some((t, deg)) => {
            if deg == 0 {
                return;
            }
            let mut cur_forb = forb;
            if depth + 1 >= target_depth || rem <= 2 {
                for &v16 in &ct.coverers[t] {
                    let v = v16 as usize;
                    if cur_forb.test(v) {
                        continue;
                    }
                    let idx = *seen;
                    *seen += 1;
                    if shard.is_none_or(|(si, sn)| idx % sn == si) {
                        let next_cov = covered.or(&ct.masks[v], ct.nw);
                        acc[depth] = v as u32;
                        out.push(WorkItem {
                            rem: rem - 1,
                            covered: next_cov,
                            forb: cur_forb,
                            acc: *acc,
                            depth: depth + 1,
                        });
                    }
                    cur_forb.set(v);
                }
            } else {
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
                        stop_on_full,
                        shard,
                        seen,
                        out,
                    );
                    cur_forb.set(v);
                }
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
                    stop_on_full,
                    shard,
                    seen,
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

    let gpu_mode_now = opts.gpu_mode.unwrap_or_else(|| GPU_MODE.load(Ordering::Relaxed));
    let opt_gpu_rem_now = opts.gpu_rem;
    #[cfg(feature = "cuda")]
    let sample_env_active = std::env::var("LR_SAMPLE").is_ok_and(|s| !s.is_empty());
    #[cfg(feature = "cuda")]
    let gpu_util_now = opts
        .gpu_util
        .unwrap_or_else(|| GPU_UTIL.load(Ordering::Relaxed))
        .min(100);
    #[cfg(feature = "cuda")]
    let mut prewarm_jh = if gpu_mode_now > 0 && gpu_util_now > 0 && cfg.n >= 5 {
        // Cache SM major via fast cudaDeviceGetAttribute BEFORE background cudaFree(0) acquires WDDM init lock.
        let _ = unsafe { lr_cuda_sm_major() };
        Some(std::thread::spawn(|| unsafe { lr_cuda_prewarm() }))
    } else {
        None
    };
    let mut ctx = ChainContext::new_with_opts_inner(cfg.n, cfg.p, &cfg.steps, cfg.use_ext, opts.clone(), false);
    let mut root_acc = [0u32; MAX_N];
    root_acc[0] = 1;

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
    }

    let mut work = Vec::new();
    let mut total_work_seen = 0usize;
    #[cfg(feature = "cuda")]
    let async_gpu_coord = prewarm_jh.is_some()
        && !sample_env_active
        && !ctx.irred
        && unsafe { lr_cuda_sm_major() > 0 };
    #[cfg(not(feature = "cuda"))]
    let async_gpu_coord = false;
    let mut init_forb = BitSet::ZERO;
    if ctx.units_only {
        for v in 1..=ctx.ct.half {
            if gcd(v as u32, ctx.ct.p) > 1 {
                init_forb.set(v);
            }
        }
    }
    if async_gpu_coord {
        collect_work_items(
            &ctx.ct,
            cfg.n - 1,
            ctx.ct.masks[1],
            init_forb,
            &mut root_acc,
            1,
            1 + split_depth,
            ctx.irred,
            shard,
            &mut total_work_seen,
            &mut work,
        );
        let target_rem = ctx.compute_target_gpu_rem(gpu_mode_now, opt_gpu_rem_now);
        if target_rem > 0 && !work.is_empty() {
            ctx.gpu_rem = target_rem;
            ctx.gpu_hub = Some(Arc::new(GpuWorkHub::new(0)));
            if std::env::var("LR_DUALINH_MIN_REM").is_err() {
                if let Ok(s) = std::env::var("LR_DUALINH_PAD") {
                    let pad = s.parse::<usize>().unwrap_or(0);
                    ctx.dualinh_min_rem = ctx.gpu_rem.saturating_add(pad);
                }
            }
        } else {
            #[cfg(feature = "cuda")]
            if let Some(jh) = prewarm_jh.take() {
                let _ = jh.join();
            }
        }
    } else {
        #[cfg(feature = "cuda")]
        let sync_prewarm = prewarm_jh.take();
        let (init_gpu_rem, init_gpu_ctx) = std::thread::scope(|s| {
            let ctx_ref = &ctx;
            let gpu_init_handle = s.spawn(move || {
                #[cfg(feature = "cuda")]
                if let Some(jh) = sync_prewarm {
                    let _ = jh.join();
                }
                ctx_ref.build_gpu_context(gpu_mode_now, opt_gpu_rem_now)
            });
            collect_work_items(
                &ctx.ct,
                cfg.n - 1,
                ctx.ct.masks[1],
                init_forb,
                &mut root_acc,
                1,
                1 + split_depth,
                ctx.irred,
                shard,
                &mut total_work_seen,
                &mut work,
            );
            gpu_init_handle.join().expect("GPU context init thread panicked")
        });
        ctx.attach_gpu_context(init_gpu_rem, init_gpu_ctx);
    }
    if let Some((si, sn)) = shard {
        if std::env::var("LR_SHARD_INFO").is_ok() {
            eprintln!("SHARD {si}/{sn}: {} of {total_work_seen} work items (split_depth={split_depth})", work.len());
        }
    }

    // Optional Knuth-style random subtree sampler (`LR_SAMPLE=seed:depth`) for paired A/B benchmarking.
    let mut sample_mode = false;
    if let Ok(sv) = std::env::var("LR_SAMPLE") {
        if !sv.is_empty() {
            sample_mode = true;
            let mut it = sv.split(':');
            let seed: u64 = it.next().and_then(|x| x.parse().ok()).expect("LR_SAMPLE=seed:depth");
            let tdepth: usize = it.next().and_then(|x| x.parse().ok()).expect("LR_SAMPLE=seed:depth");
            let mut rs: u64 = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0x1234_5678_9ABC_DEF1) | 1;
            let mut rnd = |k: usize| -> usize {
                rs ^= rs << 13;
                rs ^= rs >> 7;
                rs ^= rs << 17;
                ((rs >> 11) % (k as u64)) as usize
            };
            let mut w: f64 = work.len() as f64;
            let mut o3cut = false;
            let mut picked: Option<WorkItem> = None;
            if !work.is_empty() {
                let mut cur = work[rnd(work.len())].clone();
                loop {
                    if cur.depth >= tdepth || cur.rem <= 1 {
                        break;
                    }
                    let mut ch = Vec::new();
                    let mut acc = cur.acc;
                    let mut ch_seen = 0usize;
                    collect_work_items(
                        &ctx.ct,
                        cur.rem,
                        cur.covered,
                        cur.forb,
                        &mut acc,
                        cur.depth,
                        cur.depth + 1,
                        ctx.irred,
                        None,
                        &mut ch_seen,
                        &mut ch,
                    );
                    if ch.is_empty() {
                        w = 0.0;
                        break;
                    }
                    w *= ch.len() as f64;
                    cur = ch[rnd(ch.len())].clone();
                }
                if w > 0.0 {
                    if orderly_lvl >= 3 && cur.depth >= 2 && ctx.root_t0 != usize::MAX {
                        let p = ctx.ct.p as u64;
                        let rho = ctx.root_rank[cur.acc[1] as usize] as usize;
                        let rset = &ctx.ct.coverers[ctx.root_t0][..rho.min(ctx.ct.coverers[ctx.root_t0].len())];
                        'o: for i in 0..cur.depth {
                            let sv = cur.acc[i] as u64;
                            if ctx.inv[sv as usize] == 0 {
                                continue;
                            }
                            for &r16 in rset {
                                let a = fold_mod(sv * r16 as u64, p);
                                let inv_r = ctx.inv[r16 as usize];
                                let b = if inv_r != 0 {
                                    fold_mod(sv * inv_r as u64, p)
                                } else {
                                    0
                                };
                                for j in 0..cur.depth {
                                    if j != i {
                                        let x = cur.acc[j] as usize;
                                        if x == a || (b != 0 && x == b) {
                                            o3cut = true;
                                            break 'o;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    picked = Some(cur);
                }
            }
            let d = picked.as_ref().map(|c| c.depth).unwrap_or(0);
            let r = picked.as_ref().map(|c| c.rem).unwrap_or(0);
            println!("SAMPLE seed={seed} weight={w:.6e} depth={d} rem={r} o3cut={}", o3cut as u8);
            work = match picked {
                Some(c) if !o3cut => vec![c],
                _ => Vec::new(),
            };
        }
    }
    let start = if sample_mode { Instant::now() } else { start };
    let deadline = if sample_mode { cfg.timeout.map(|d| start + d) } else { deadline };

    let threads = if ctx.gpu_hub.is_some() && !work.is_empty() {
        cfg.threads.max(1)
    } else {
        cfg.threads.max(1).min(work.len().max(1))
    };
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
    let total_coset_wshift = AtomicU64::new(0);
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
    let total_irred_prunes = AtomicU64::new(0);
    let total_irred_forb_kills = AtomicU64::new(0);
    let total_nogood_hits = AtomicU64::new(0);
    let total_nogood_learns = AtomicU64::new(0);
    let total_gpu_nodes = AtomicU64::new(0);
    let total_gpu_prunes = AtomicU64::new(0);
    let total_gpu_batches = AtomicU64::new(0);
    let total_gpu_items = AtomicU64::new(0);
    let total_gpu_cpu_steal_items = AtomicU64::new(0);
    let total_gpu_cpu_steal_nodes = AtomicU64::new(0);

    #[cfg(feature = "cuda")]
    let top_cpu_steal: bool = std::env::var("LR_C3_TOP_STEAL")
        .map(|v| v != "0" && !v.is_empty())
        .unwrap_or(true);
    #[cfg(not(feature = "cuda"))]
    let top_cpu_steal: bool = false;
    if (ctx.gpu_hub.is_none() || top_cpu_steal) && threads > 1 && CPU_STEAL.load(Ordering::Relaxed) > 0 {
        ctx.cpu_steal = Some(Arc::new(CpuStealHub::new(threads)));
    }
    #[cfg(feature = "cuda")]
    let is_sm120 = cuda_is_sm120();
    #[cfg(feature = "cuda")]
    let gpu_tail_floor: usize = std::env::var("LR_GPU_TAIL_FLOOR")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(if is_sm120 { 4_096 } else { 8_192 });
    #[cfg(feature = "cuda")]
    let gpu_rescue_floor: usize = std::env::var("LR_C3_RESCUE")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(if is_sm120 { 2_048 } else { 4_096 });
    #[cfg(not(feature = "cuda"))]
    let gpu_rescue_floor: usize = 0;
    #[cfg(feature = "cuda")]
    let mut prewarm_for_coord_opt = prewarm_jh.take();
    let (per_thread_out, async_gctx_out): (
        Vec<(Vec<Vec<u32>>, u128)>,
        Option<crate::metal_gpu::MetalDfsContext>,
    ) = std::thread::scope(|s| {
        let mut gpu_coord_handle = None;
        if let Some(hub_arc) = ctx.gpu_hub.as_ref() {
            let ctx_ref = &ctx;
            let stop_ref = &stop;
            let tgn = &total_gpu_nodes;
            let tgp = &total_gpu_prunes;
            let tgb = &total_gpu_batches;
            let hub = Arc::clone(hub_arc);
            #[cfg(feature = "cuda")]
            let prewarm_for_coord = prewarm_for_coord_opt.take();
            #[cfg(feature = "cuda")]
            let base_step_budget = {
                let step_boost = std::env::var("LR_C3_STEP_BOOST")
                    .map(|v| v != "0" && !v.is_empty())
                    .unwrap_or(true);
                if step_boost && ctx_ref.gpu_steps == 1024 {
                    1536
                } else {
                    ctx_ref.gpu_steps
                }
            };
            #[cfg(not(feature = "cuda"))]
            let base_step_budget = ctx_ref.gpu_steps;
            let mut launch_cfg = crate::metal_gpu::GpuLaunchConfig {
                unit_prop: ctx_ref.gpu_unit_prop,
                use_wgain: ctx_ref.gpu_wgain,
                use_branch4: ctx_ref.gpu_branch4,
                use_hw: ctx_ref.gpu_hw,
                step_budget: base_step_budget,
                wgain_rounds: ctx_ref.gpu_wgain_rounds,
                wgain_min_rem: ctx_ref.gpu_wgain_min_rem,
                gpu_flags: ctx_ref.gpu_flags,
            };
            gpu_coord_handle = Some(s.spawn(move || -> Option<crate::metal_gpu::MetalDfsContext> {
                use crate::metal_gpu::{SlotCollectStatus, SlotTicket};
                let owned_gctx: Option<crate::metal_gpu::MetalDfsContext> = if ctx_ref.gpu_ctx.is_none() {
                    #[cfg(feature = "cuda")]
                    if let Some(jh) = prewarm_for_coord {
                        let _ = jh.join();
                    }
                    ctx_ref.build_gpu_context(gpu_mode_now, opt_gpu_rem_now).1
                } else {
                    None
                };
                let Some(gctx) = ctx_ref.gpu_ctx.as_ref().or(owned_gctx.as_ref()) else {
                    return None;
                };
                let dbuf_pace_enabled = std::env::var("LR_GPU_DBUF_PACE")
                    .map(|x| x != "0" && !x.is_empty())
                    .unwrap_or(true);
                let max_in_flight: usize = if ctx_ref.gpu_util >= 100 || (dbuf_pace_enabled && ctx_ref.gpu_util >= 50) {
                    2
                } else {
                    1
                };
                let effective_batch_cap: usize = if ctx_ref.gpu_util < 100 && max_in_flight == 1 {
                    (ctx_ref.gpu_batch * ctx_ref.gpu_util / 100)
                        .max(2048usize.min(ctx_ref.gpu_batch))
                } else {
                    ctx_ref.gpu_batch
                };
                let mut pacer = GpuDutyPacer::new(ctx_ref.gpu_util);
                let mut first_launch_at: Option<Instant> = None;
                let mut active_busy_mark: Option<Instant> = None;
                let mut in_flight: [Option<(
                    SlotTicket,
                    Vec<crate::metal_gpu::GpuWorkItem>,
                    crate::metal_gpu::GpuLaunchConfig,
                    Instant,
                )>; 2] = [None, None];
                let mut next_collect_slot: usize = 0;
                let mut tmp_leaves = Vec::with_capacity(65_536);
                let mut tmp_ov = Vec::with_capacity(16_384);
                let mut slot_batch_pool: [Vec<crate::metal_gpu::GpuWorkItem>; 2] =
                    [Vec::new(), Vec::new()];
                let mut packed_warm_w: Vec<u8> = Vec::with_capacity(4 * 1024 * 1024);
                let mut warm_remap_lut: Vec<u16> = Vec::new();
                let mut warm_remap_dirty: Vec<u32> = Vec::with_capacity(4096);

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

                    let idle_min_batch = 2048usize.min(effective_batch_cap);
                    let overlap_min_batch = 8192usize.min(effective_batch_cap);
                    let should_skip_launch =
                        |st: &GpuHubState, flen: usize, has_other_in_flight: bool| -> bool {
                            if flen == 0 {
                                true
                            } else if !st.top_done {
                                // While CPU prefix workers are still producing items, avoid firing
                                // micro-batches: require >= 8192 when a GPU slot is already active,
                                // >= 1024 for batch 0 startup kickoff, or >= 2048 when GPU is idle.
                                let min_batch = if has_other_in_flight {
                                    overlap_min_batch
                                } else if st.gpu_batches_launched == 0 {
                                    512usize.min(effective_batch_cap)
                                } else {
                                    idle_min_batch
                                };
                                flen < min_batch
                            } else if ctx_ref.gpu_cpu_steal > 0 {
                                if st.gpu_batches_launched > 0 {
                                    #[cfg(feature = "cuda")]
                                    {
                                        // Keep CUDA GPU engaged down to the tail (scalar x86_64
                                        // CPU is much slower than GPU); only skip an overlapping
                                        // second slot when the frontier is small.
                                        has_other_in_flight && flen < 8192
                                    }
                                    #[cfg(not(feature = "cuda"))]
                                    {
                                        (flen < 2048
                                            && st.frontier.back().is_some_and(|it| it.branch_t == 0xFFFF))
                                            || (has_other_in_flight && flen < 8192)
                                    }
                                } else {
                                    false
                                }
                            } else {
                                has_other_in_flight && flen < overlap_min_batch
                            }
                        };

                    // Fill any idle GPU slots directly from the front of hub.frontier
                    if !stop_ref.load(Ordering::Relaxed) {
                        for slot in 0..max_in_flight {
                            if in_flight[slot].is_some() || stop_ref.load(Ordering::Relaxed) {
                                continue;
                            }
                            let has_other_in_flight = in_flight[1 - slot].is_some();
                            if ctx_ref.gpu_util < 100 {
                                if max_in_flight == 1 {
                                    if pacer.has_pending_debt() {
                                        let ready_to_launch = {
                                            let st = hub.mu.lock().unwrap();
                                            !should_skip_launch(&st, st.frontier.len(), has_other_in_flight)
                                        };
                                        if ready_to_launch {
                                            pacer.pace_before_launch(stop_ref, deadline, &hub.frontier_len);
                                            if stop_ref.load(Ordering::Relaxed) {
                                                continue;
                                            }
                                        }
                                    }
                                } else if pacer.wants_idle_pause() {
                                    // Double-buffered pacing: if the other slot is still running, drain it first
                                    // so the GPU is 100% idle during the sleep window; once idle, sleep owed debt.
                                    if has_other_in_flight {
                                        break;
                                    }
                                    let ready_to_launch = {
                                        let st = hub.mu.lock().unwrap();
                                        !should_skip_launch(&st, st.frontier.len(), false)
                                    };
                                    if ready_to_launch {
                                        pacer.pace_before_launch(stop_ref, deadline, &hub.frontier_len);
                                        if stop_ref.load(Ordering::Relaxed) {
                                            break;
                                        }
                                    }
                                }
                            }
                            let (batch, batch_cfg): (
                                Vec<crate::metal_gpu::GpuWorkItem>,
                                crate::metal_gpu::GpuLaunchConfig,
                            ) = {
                                let mut st = hub.mu.lock().unwrap();
                                let flen = st.frontier.len();
                                let skip_launch =
                                    should_skip_launch(&st, flen, has_other_in_flight);
                                if skip_launch {
                                    (Vec::new(), launch_cfg)
                                } else {
                                    let cap = effective_batch_cap;
                                    #[allow(unused_mut)]
                                    let mut bcfg = launch_cfg;
                                    let take_n = if ctx_ref.gpu_cpu_steal > 0 {
                                        #[cfg(feature = "cuda")]
                                        {
                                            if st.top_done {
                                                if flen <= 512 {
                                                    bcfg.step_budget = launch_cfg.step_budget.min(192);
                                                }
                                                if flen <= gpu_tail_floor {
                                                    flen.min(cap)
                                                } else {
                                                    let lo = 2048usize.min(cap);
                                                    (flen * 3 / 4).clamp(lo, cap).min(flen)
                                                }
                                            } else {
                                                let lo = 2048usize.min(cap);
                                                (flen * 3 / 4).clamp(lo, cap).min(flen)
                                            }
                                        }
                                        #[cfg(not(feature = "cuda"))]
                                        {
                                            if st.top_done {
                                                if flen < 32_768 {
                                                    bcfg.step_budget = launch_cfg.step_budget.min(384);
                                                }
                                                if st.gpu_batches_launched == 0 && flen < 2048 {
                                                    flen.min(cap)
                                                } else {
                                                    let lo = 2048usize.min(cap);
                                                    (flen / 3).clamp(lo, cap).min(flen)
                                                }
                                            } else {
                                                let lo = 2048usize.min(cap);
                                                (flen / 2).clamp(lo, cap).min(flen)
                                            }
                                        }
                                    } else {
                                        flen.min(cap)
                                    };
                                    st.active_gpu_batches += 1;
                                    st.gpu_batches_launched += 1;
                                    let mut b = std::mem::take(&mut slot_batch_pool[slot]);
                                    b.clear();
                                    if b.capacity() < take_n {
                                        b.reserve(take_n - b.len());
                                    }
                                    packed_warm_w.clear();
                                    for &gid in &warm_remap_dirty {
                                        warm_remap_lut[gid as usize] = 0xFFFFu16;
                                    }
                                    warm_remap_dirty.clear();
                                    let pool_n = (st.warm_w_pool.len() / 512) as u32;
                                    if warm_remap_lut.len() < pool_n as usize {
                                        warm_remap_lut.resize(pool_n as usize, 0xFFFFu16);
                                    }
                                    let mut last_gid = u32::MAX;
                                    let mut last_loc = 0xFFFFu16;
                                    let mut next_loc = 0u16;
                                    for _ in 0..take_n {
                                        if let Some(mut it) = st.frontier.pop_front() {
                                            let gid = it.warm_w_id;
                                            if gid != u32::MAX && gid < pool_n {
                                                if gid == last_gid {
                                                    it._pad = last_loc;
                                                } else {
                                                    let cur = warm_remap_lut[gid as usize];
                                                    if cur != 0xFFFFu16 {
                                                        it._pad = cur;
                                                        last_gid = gid;
                                                        last_loc = cur;
                                                    } else if next_loc < 65_534 {
                                                        let loc = next_loc;
                                                        next_loc += 1;
                                                        warm_remap_lut[gid as usize] = loc;
                                                        warm_remap_dirty.push(gid);
                                                        let off = (gid as usize) * 512;
                                                        packed_warm_w.extend_from_slice(&st.warm_w_pool[off..off + 512]);
                                                        it._pad = loc;
                                                        last_gid = gid;
                                                        last_loc = loc;
                                                    } else {
                                                        it._pad = 0xFFFF;
                                                    }
                                                }
                                            } else {
                                                it._pad = 0xFFFF;
                                            }
                                            b.push(it);
                                        }
                                    }
                                    hub.frontier_len.store(st.frontier.len(), Ordering::Relaxed);
                                    if gpu_rescue_floor > 0 {
                                        let starving = st.top_done && st.frontier.len() < gpu_rescue_floor;
                                        hub.gpu_starving.store(starving, Ordering::Relaxed);
                                    }
                                    hub.cv.notify_all();
                                    (b, bcfg)
                                }
                            };
                            if !batch.is_empty() {
                                gctx.set_slot_warm_w(slot, &packed_warm_w);
                                let max_ov = (batch.len() / 2 + 8_192).clamp(16_384, 65_536) as u32;
                                let max_lf = 8_192u32;
                                let was_idle = in_flight[0].is_none() && in_flight[1].is_none();
                                let t_launch = Instant::now();
                                if first_launch_at.is_none() {
                                    first_launch_at = Some(t_launch);
                                    if ctx_ref.gpu_util < 100 {
                                        pacer.credit_startup_idle(start, t_launch);
                                    }
                                }
                                if ctx_ref.gpu_util < 100 && was_idle {
                                    pacer.credit_natural_idle(t_launch);
                                    active_busy_mark = Some(t_launch);
                                }
                                let ticket = gctx
                                    .launch_slot(
                                        slot,
                                        &batch,
                                        batch_cfg,
                                        max_lf,
                                        max_ov,
                                    )
                                    .expect("GPU launch_slot failed");
                                in_flight[slot] = Some((ticket, batch, batch_cfg, t_launch));
                            }
                        }
                    }

                    // Collect one in-flight slot (while the other slot continues running in 100% mode)
                    let collect_slot = if in_flight[next_collect_slot].is_some() {
                        Some(next_collect_slot)
                    } else if in_flight[1 - next_collect_slot].is_some() {
                        Some(1 - next_collect_slot)
                    } else {
                        None
                    };

                    if let Some(cs) = collect_slot {
                        next_collect_slot = if max_in_flight == 1 { 0 } else { 1 - cs };
                        let (ticket, batch, batch_cfg, t_launch) = in_flight[cs].take().unwrap();
                        tmp_leaves.clear();
                        tmp_ov.clear();
                        let (bnodes, bprunes) = match gctx
                            .collect_slot(ticket, &mut tmp_leaves, &mut tmp_ov)
                            .expect("GPU collect_slot failed")
                        {
                            SlotCollectStatus::Ok { nodes, prunes } => (nodes, prunes),
                            SlotCollectStatus::Truncated { raw_leaves, raw_ov } => gctx
                                .recover_truncated_batch(
                                    cs,
                                    &batch,
                                    batch_cfg,
                                    ticket.max_leaves,
                                    ticket.max_overflow,
                                    raw_leaves,
                                    raw_ov,
                                    &mut tmp_leaves,
                                    &mut tmp_ov,
                                )
                                .expect("GPU recover_truncated_batch failed"),
                        };
                        let t_done = Instant::now();
                        slot_batch_pool[cs] = batch;
                        tgb.fetch_add(1, Ordering::Relaxed);
                        tgn.fetch_add(bnodes, Ordering::Relaxed);
                        tgp.fetch_add(bprunes, Ordering::Relaxed);
                        {
                            let mut st = hub.mu.lock().unwrap();
                            if !tmp_leaves.is_empty() && !stop_ref.load(Ordering::Relaxed) {
                                st.leaves.push_back(std::mem::take(&mut tmp_leaves));
                            }
                            if !tmp_ov.is_empty() && !stop_ref.load(Ordering::Relaxed) {
                                if ctx_ref.gpu_cpu_steal > 0 {
                                    #[cfg(feature = "cuda")]
                                    let ov_split = {
                                        static OV_SPLIT: OnceLock<bool> = OnceLock::new();
                                        *OV_SPLIT.get_or_init(|| {
                                            std::env::var("LR_C3_OV_SPLIT")
                                                .map(|v| v != "0" && !v.is_empty())
                                                .unwrap_or(true)
                                        })
                                    };
                                    #[cfg(not(feature = "cuda"))]
                                    let ov_split = false;
                                    if ov_split {
                                        // Keep fresh stealable frames (branch_t == 0xFFFF) at the back
                                        // for CPU stealers, and push partial GPU frames to the front
                                        // so they never stall CPU stealing on heavy-overflow primes.
                                        for it in tmp_ov.drain(..) {
                                            if it.branch_t == 0xFFFF {
                                                st.frontier.push_back(it);
                                            } else {
                                                st.frontier.push_front(it);
                                            }
                                        }
                                    } else {
                                        st.frontier.extend(tmp_ov.drain(..));
                                    }
                                } else {
                                    for it in tmp_ov.drain(..).rev() {
                                        st.frontier.push_front(it);
                                    }
                                }
                            }
                            st.active_gpu_batches -= 1;
                            hub.frontier_len.store(st.frontier.len(), Ordering::Relaxed);
                            if gpu_rescue_floor > 0 {
                                let starving = st.top_done && st.frontier.len() < gpu_rescue_floor;
                                hub.gpu_starving.store(starving, Ordering::Relaxed);
                            }
                            hub.cv.notify_all();
                        }
                        if ctx_ref.gpu_util < 100 {
                            let busy_start = active_busy_mark.unwrap_or(t_launch);
                            pacer.record_busy_at(t_done.saturating_duration_since(busy_start), t_done);
                            if in_flight[0].is_some() || in_flight[1].is_some() {
                                active_busy_mark = Some(t_done);
                            } else {
                                active_busy_mark = None;
                            }
                        }
                        continue;
                    }

                    if stop_ref.load(Ordering::Relaxed) {
                        hub.cv.notify_all();
                        break;
                    }

                    let st = hub.mu.lock().unwrap();
                    if gpu_rescue_floor > 0 && st.top_done && st.frontier.len() < gpu_rescue_floor {
                        hub.gpu_starving.store(true, Ordering::Relaxed);
                    }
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

                // Ensure no GPU slot remains in flight if aborted early via stop/deadline
                for slot in 0..2usize {
                    if let Some((ticket, _, _, _)) = in_flight[slot].take() {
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
                owned_gctx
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
            let tcw = &total_coset_wshift;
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
            let tirp = &total_irred_prunes;
            let tirf = &total_irred_forb_kills;
            let tngh = &total_nogood_hits;
            let tngl = &total_nogood_learns;
            let tgi = &total_gpu_items;
            let tgcsi = &total_gpu_cpu_steal_items;
            let tgcsn = &total_gpu_cpu_steal_nodes;
            let hub_opt = ctx_ref.gpu_hub.as_ref().map(Arc::clone);
            let max_s = cfg.max_survivors;
            let use_fast = ctx_ref.wgain_mode == 0
                && !ctx_ref.unit_prop
                && !ctx_ref.irred
                && !ctx_ref.nogood
                && ctx_ref.lpcut == 0
                && ctx_ref.branch_mode == 0
                && ctx_ref.clique_mode == 0
                && ctx_ref.hw_mode == 0
                && ctx_ref.orderly_lvl <= 4;
            let use_fast_alg = !use_fast
                && ctx_ref.lpcut == 0
                && (ctx_ref.branch_mode == 0
                    || ctx_ref.branch_mode == 4
                    || ctx_ref.branch_mode == 6
                    || ctx_ref.branch_mode == 7
                    || ctx_ref.branch_mode == 8
                    || ctx_ref.branch_mode == 9)
                && ctx_ref.orderly_lvl <= 5
                && (ctx_ref.wgain_mode > 0
                    || ctx_ref.irred
                    || ctx_ref.nogood
                    || ctx_ref.clique_mode > 0
                    || ctx_ref.hw_mode > 0
                    || ctx_ref.branch_mode == 4
                    || ctx_ref.branch_mode == 6
                    || ctx_ref.branch_mode == 7
                    || ctx_ref.branch_mode == 8
                    || ctx_ref.branch_mode == 9
                    || ctx_ref.unit_prop);
            let use_fast_pattab = use_fast_alg
                && ctx_ref.wgain_mode == 4
                && ctx_ref.wgain_pattab >= 2
                && (ctx_ref.hw_mode == 0 || ctx_ref.hw_mode >= 3)
                && ctx_ref.clique_mode == 0
                && !ctx_ref.irred;
            handles.push(s.spawn(move || {
                let mut ls = LocalStats::default();
                let mut dfs_stack = if use_fast || use_fast_alg {
                    Vec::new()
                } else {
                    vec![DfsNodeState::new(); MAX_N + 2]
                };
                let mut small_stack = if use_fast_alg {
                    Some(SmallDfsStack::new_mode(
                        ctx_ref.ct.half,
                        ctx_ref.wgain_warm,
                        ctx_ref.wgain_pattab > 0 && ctx_ref.wgain_mode != 3,
                        !use_fast_pattab,
                        use_fast_pattab && ctx_ref.wgain_warm_persist,
                    ))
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
                            if ctx_ref.dualinh != usize::MAX {
                                dualinh_reset();
                            }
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
                        } else if use_fast_pattab {
                            if ctx_ref.dualinh != usize::MAX {
                                dualinh_reset();
                            }
                            let s_stack = small_stack.as_mut().unwrap();
                            let wg_scr = wgain_scr.as_mut().unwrap();
                            if ctx_ref.wgain_warm {
                                if ctx_ref.wgain_warm_persist {
                                    s_stack.reset_persist();
                                } else {
                                    s_stack.warm_u16_at_mut($depth).fill(0);
                                }
                            }
                            macro_rules! go_fast_pattab {
                                ($nw:expr) => {{
                                    let cov_s = SmallBitSet::<$nw>::from_bitset(&$cov);
                                    let forb_s = SmallBitSet::<$nw>::from_bitset(&$forb);
                                    cover_dfs_fast_pattab::<$nw>(
                                        ctx_ref,
                                        $rem,
                                        cov_s,
                                        forb_s,
                                        $acc,
                                        $depth,
                                        false,
                                        None,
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
                                1 => go_fast_pattab!(1),
                                2 => go_fast_pattab!(2),
                                3 => go_fast_pattab!(3),
                                4 => go_fast_pattab!(4),
                                5 => go_fast_pattab!(5),
                                6 => go_fast_pattab!(6),
                                7 => go_fast_pattab!(7),
                                8 => go_fast_pattab!(8),
                                9 => go_fast_pattab!(9),
                                _ => go_fast_pattab!(10),
                            }
                        } else if use_fast_alg {
                            let s_stack = small_stack.as_mut().unwrap();
                            let wg_scr = wgain_scr.as_mut().unwrap();
                            macro_rules! go_fast_alg {
                                ($nw:expr) => {{
                                    let cov_s = SmallBitSet::<$nw>::from_bitset(&$cov);
                                    let forb_s = SmallBitSet::<$nw>::from_bitset(&$forb);
                                    let init_multi = if ctx_ref.irred {
                                        compute_multi_from_acc::<$nw>(&ctx_ref.ct, $acc, $depth)
                                    } else {
                                        SmallBitSet::<$nw>::ZERO
                                    };
                                    if ctx_ref.irred
                                        && !is_prefix_irredundant_small::<$nw>(
                                            &ctx_ref.ct,
                                            $acc,
                                            irred_start_idx(ctx_ref),
                                            $depth,
                                            &init_multi,
                                        )
                                    {
                                        ls.irred_prunes += 1;
                                    } else {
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
                                            init_multi,
                                            forb_s,
                                            $acc,
                                            $depth,
                                            s_stack,
                                            wg_scr,
                                            &mut ls,
                                            stop_ref,
                                            max_s,
                                            deadline,
                                            None,
                                        );
                                    }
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
                    if inb_prod_check_and_forb_bitset(ctx_ref, &item.acc, item.depth, &mut item.forb) {
                        continue;
                    }
                    run_cpu_subproblem!(item.rem, item.covered, item.forb, &mut item.acc, item.depth);
                }

                // Phase 1b: intra-shard pure-CPU work-stealing (eliminates straggler tail wait)
                if let Some(cpu_hub) = ctx_ref.cpu_steal.as_ref() {
                    loop {
                        if let Some(ghub) = hub_opt.as_ref() {
                            if !ls.gpu_queue.is_empty() && !stop_ref.load(Ordering::Relaxed) {
                                ghub.push_frontier_with_warm(&mut ls.gpu_queue, &mut ls.gpu_warm_w, stop_ref);
                                ls.cur_parent_warm_w_pushed_id = u32::MAX;
                            }
                        }
                        if stop_ref.load(Ordering::Relaxed) {
                            let mut st = cpu_hub.mu.lock().unwrap();
                            st.active_workers = st.active_workers.saturating_sub(1);
                            cpu_hub.cv.notify_all();
                            break;
                        }
                        let stolen = {
                            let mut st = cpu_hub.mu.lock().unwrap();
                            if let Some(it) = st.queue.pop_front() {
                                Some(it)
                            } else {
                                st.active_workers -= 1;
                                cpu_hub.idle_workers.fetch_add(1, Ordering::Relaxed);
                                if st.active_workers == 0 {
                                    cpu_hub.cv.notify_all();
                                    None
                                } else {
                                    let mut got = None;
                                    loop {
                                        if stop_ref.load(Ordering::Relaxed)
                                            || (st.active_workers == 0 && st.queue.is_empty())
                                        {
                                            break;
                                        }
                                        if let Some(it) = st.queue.pop_front() {
                                            st.active_workers += 1;
                                            cpu_hub.idle_workers.fetch_sub(1, Ordering::Relaxed);
                                            got = Some(it);
                                            break;
                                        }
                                        if let Some(dl) = deadline {
                                            if Instant::now() >= dl {
                                                ctx_ref.timed_out_hit.store(true, Ordering::Relaxed);
                                                stop_ref.store(true, Ordering::Relaxed);
                                                cpu_hub.cv.notify_all();
                                                break;
                                            }
                                            let (st2, _) = cpu_hub
                                                .cv
                                                .wait_timeout(st, Duration::from_millis(2))
                                                .unwrap();
                                            st = st2;
                                        } else {
                                            st = cpu_hub.cv.wait(st).unwrap();
                                        }
                                    }
                                    got
                                }
                            }
                        };
                        let Some(mut item) = stolen else {
                            break;
                        };
                        if ctx_ref.orderly_lvl >= 3 && item.depth >= 2 {
                            ensure_of(ctx_ref, ctx_ref.root_rank[item.acc[1] as usize], &mut ls);
                        }
                        if use_fast_pattab {
                            if ctx_ref.dualinh != usize::MAX {
                                dualinh_reset();
                            }
                            let s_stack = small_stack.as_mut().unwrap();
                            let wg_scr = wgain_scr.as_mut().unwrap();
                            let warm_ok = if let Some(ref ww) = item.warm_w {
                                if ctx_ref.wgain_warm && !ctx_ref.wgain_warm_persist {
                                    let dst = s_stack.warm_u16_at_mut(item.depth);
                                    let n_cp = dst.len().min(ww.len());
                                    dst[..n_cp].copy_from_slice(&ww[..n_cp]);
                                    true
                                } else {
                                    false
                                }
                            } else {
                                if ctx_ref.wgain_warm {
                                    if ctx_ref.wgain_warm_persist {
                                        s_stack.reset_persist();
                                    } else {
                                        s_stack.warm_u16_at_mut(item.depth).fill(0);
                                    }
                                }
                                false
                            };
                            macro_rules! go_stolen_pattab {
                                ($nw:expr) => {{
                                    let cov_s = SmallBitSet::<$nw>::from_bitset(&item.covered);
                                    let forb_s = SmallBitSet::<$nw>::from_bitset(&item.forb);
                                    cover_dfs_fast_pattab::<$nw>(
                                        ctx_ref,
                                        item.rem,
                                        cov_s,
                                        forb_s,
                                        &mut item.acc,
                                        item.depth,
                                        warm_ok,
                                        None,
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
                                1 => go_stolen_pattab!(1),
                                2 => go_stolen_pattab!(2),
                                3 => go_stolen_pattab!(3),
                                4 => go_stolen_pattab!(4),
                                5 => go_stolen_pattab!(5),
                                6 => go_stolen_pattab!(6),
                                7 => go_stolen_pattab!(7),
                                8 => go_stolen_pattab!(8),
                                9 => go_stolen_pattab!(9),
                                _ => go_stolen_pattab!(10),
                            }
                        } else {
                            run_cpu_subproblem!(
                                item.rem,
                                item.covered,
                                item.forb,
                                &mut item.acc,
                                item.depth
                            );
                        }
                    }
                }

                // Phase 2: concurrent GPU leaf lifting + CPU frontier stealing
                if let Some(hub) = hub_opt.as_ref() {
                    {
                        let mut st = hub.mu.lock().unwrap();
                        if !ls.gpu_queue.is_empty() && !stop_ref.load(Ordering::Relaxed) {
                            st.extend_with_warm(&mut ls.gpu_queue, &mut ls.gpu_warm_w);
                            ls.cur_parent_warm_w_pushed_id = u32::MAX;
                        } else {
                            ls.gpu_queue.clear();
                            ls.gpu_warm_w.clear();
                        }
                        st.active_top_workers -= 1;
                        if st.active_top_workers == 0 {
                            st.top_done = true;
                            if gpu_rescue_floor > 0 && st.frontier.len() < gpu_rescue_floor {
                                hub.gpu_starving.store(true, Ordering::Relaxed);
                            }
                        }
                        hub.frontier_len.store(st.frontier.len(), Ordering::Relaxed);
                        hub.cv.notify_all();
                    }

                    loop {
                        if stop_ref.load(Ordering::Relaxed) {
                            break;
                        }
                        if let Some(dl) = deadline {
                            if Instant::now() >= dl {
                                ctx_ref.timed_out_hit.store(true, Ordering::Relaxed);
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
                            } else {
                                let back_rem = st.frontier.back().map(|it| it.rem as usize).unwrap_or(0);
                                let min_frontier = if st.top_done && st.gpu_batches_launched > 0 {
                                    #[cfg(feature = "cuda")]
                                    {
                                        if gpu_rescue_floor > 0 {
                                            if back_rem >= 7 {
                                                gpu_rescue_floor.max(1)
                                            } else {
                                                (gpu_rescue_floor / 2).max(1)
                                            }
                                        } else if back_rem >= 7 {
                                            gpu_tail_floor.max(1)
                                        } else {
                                            (gpu_tail_floor / 4).max(1)
                                        }
                                    }
                                    #[cfg(not(feature = "cuda"))]
                                    {
                                        1
                                    }
                                } else if back_rem >= 8 {
                                    8
                                } else if back_rem == 7 {
                                    16
                                } else {
                                    64
                                };
                                let base_take = {
                                    #[cfg(feature = "cuda")]
                                    {
                                        // Smaller steal chunks prevent scalar x86_64 CPU threads from
                                        // holding a long straggler tail after the CUDA GPU finishes.
                                        if back_rem >= 8 {
                                            1
                                        } else if back_rem == 7 {
                                            2
                                        } else if back_rem == 6 {
                                            8
                                        } else {
                                            24
                                        }
                                    }
                                    #[cfg(not(feature = "cuda"))]
                                    {
                                        if back_rem >= 8 {
                                            8
                                        } else if back_rem == 7 {
                                            32
                                        } else if back_rem == 6 {
                                            64
                                        } else {
                                            128
                                        }
                                    }
                                };
                                let max_take = if st.top_done && st.frontier.len() < 256 {
                                    (st.frontier.len() / threads.max(1)).max(1).min(base_take)
                                } else {
                                    base_take
                                };
                                if ctx_ref.gpu_cpu_steal > 0
                                    && (st.gpu_batches_launched > 0 || st.frontier.len() >= 128)
                                    && st.frontier.len() >= min_frontier
                                    && (gpu_rescue_floor == 0 || !hub.gpu_starving.load(Ordering::Relaxed))
                                    && st.frontier.back().is_some_and(|it| it.branch_t == 0xFFFF)
                                {
                                    let take_n = st.frontier.len().min(max_take);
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
                                        hub.frontier_len.store(st.frontier.len(), Ordering::Relaxed);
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
                            let nodes_before = ls.cover_nodes;
                            let mut stolen_done = 0u64;
                            for (gi_idx, gitem) in stolen_batch.iter().enumerate() {
                                if stop_ref.load(Ordering::Relaxed) {
                                    break;
                                }
                                if gpu_rescue_floor > 0
                                    && gi_idx > 0
                                    && hub.gpu_starving.load(Ordering::Relaxed)
                                {
                                    for rem_it in &stolen_batch[gi_idx..] {
                                        ls.gpu_queue.push(*rem_it);
                                    }
                                    break;
                                }
                                stolen_done += 1;
                                ls.steal_root_depth = gitem.depth as usize;
                                if ctx_ref.orderly_lvl >= 3 && gitem.depth >= 2 {
                                    ensure_of(ctx_ref, ctx_ref.root_rank[gitem.acc[1] as usize], &mut ls);
                                }
                                let (cov_b, forb_b) = gitem.to_bitsets();
                                let mut acc_b = [0u32; MAX_N];
                                for i in 0..(gitem.depth as usize).min(MAX_N) {
                                    acc_b[i] = gitem.acc[i] as u32;
                                }
                                ls.steal_dualinh_rem = if use_fast
                                    && ctx_ref.dualinh != usize::MAX
                                    && (gitem.rem as usize) < ctx_ref.dualinh
                                    && gitem.rem >= 5
                                {
                                    gitem.rem as usize
                                } else {
                                    0
                                };
                                run_cpu_subproblem!(
                                    gitem.rem as usize,
                                    cov_b,
                                    forb_b,
                                    &mut acc_b,
                                    gitem.depth as usize
                                );
                            }
                            ls.gpu_cpu_steal_items += stolen_done;
                            ls.gpu_cpu_steal_nodes += ls.cover_nodes.saturating_sub(nodes_before);
                            ls.steal_dualinh_rem = 0;
                            ls.steal_root_depth = 0;
                            ls.in_gpu_steal = false;
                            {
                                let mut st = hub.mu.lock().unwrap();
                                if !ls.gpu_queue.is_empty() && !stop_ref.load(Ordering::Relaxed) {
                                    st.frontier.extend(ls.gpu_queue.drain(..));
                                    hub.frontier_len.store(st.frontier.len(), Ordering::Relaxed);
                                    hub.cv.notify_all();
                                } else {
                                    ls.gpu_queue.clear();
                                }
                                st.active_cpu_stealers -= 1;
                                if st.top_done
                                    && st.frontier.is_empty()
                                    && st.active_gpu_batches == 0
                                    && st.active_cpu_stealers == 0
                                {
                                    hub.cv.notify_all();
                                }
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
                tcw.fetch_add(ls.coset_wshift_hits, Ordering::Relaxed);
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
                tirp.fetch_add(ls.irred_prunes, Ordering::Relaxed);
                tirf.fetch_add(ls.irred_forb_kills, Ordering::Relaxed);
                tngh.fetch_add(ls.nogood_hits, Ordering::Relaxed);
                tngl.fetch_add(ls.nogood_learns, Ordering::Relaxed);
                tgi.fetch_add(ls.gpu_items, Ordering::Relaxed);
                tgcsi.fetch_add(ls.gpu_cpu_steal_items, Ordering::Relaxed);
                tgcsn.fetch_add(ls.gpu_cpu_steal_nodes, Ordering::Relaxed);
                (ls.survivors, ls.l1_hash)
            }));
        }
        let res: Vec<(Vec<Vec<u32>>, u128)> = handles.into_iter().map(|h| h.join().unwrap()).collect();
        let gctx_ret = gpu_coord_handle.and_then(|gh| gh.join().unwrap());
        (res, gctx_ret)
    });
    if ctx.gpu_ctx.is_none() {
        ctx.gpu_ctx = async_gctx_out;
    }

    let mut survivors = Vec::new();
    let mut total_l1_hash: u128 = 0;
    for (sv, lh) in per_thread_out {
        survivors.extend(sv);
        total_l1_hash = total_l1_hash.wrapping_add(lh);
    }
    if survivors.len() >= cfg.max_survivors {
        survivors.truncate(cfg.max_survivors);
    }

    let elapsed = start.elapsed();
    if DEPTH_HIST.load(Ordering::Relaxed) {
        let mut tot = 0u64;
        for r in 0..=MAX_N {
            tot += REM_HIST_GLOBAL[r].load(Ordering::Relaxed);
        }
        eprint!("DEPTH_HIST(tot={tot}):");
        for r in 0..=MAX_N {
            let c = REM_HIST_GLOBAL[r].swap(0, Ordering::Relaxed);
            if c > 0 {
                eprint!(" r{r}={c}({:.1}%)", 100.0 * c as f64 / tot.max(1) as f64);
            }
        }
        eprintln!();
    }
    let timed_out = deadline.is_some_and(|dl| {
        ctx.timed_out_hit.load(Ordering::Relaxed)
            || (stop.load(Ordering::Relaxed)
                && Instant::now() >= dl
                && survivors.len() < cfg.max_survivors)
    });

    SolveStats {
        empty: survivors.is_empty() && !timed_out,
        timed_out,
        cover_nodes: total_cover.load(Ordering::Relaxed),
        cap_prunes: total_cap.load(Ordering::Relaxed),
        lift_prunes: total_lift_prunes.load(Ordering::Relaxed),
        level1_covers: total_l1.load(Ordering::Relaxed),
        l1_hash: total_l1_hash,
        lift_checks: total_lifts.load(Ordering::Relaxed),
        fast_witness_hits: total_fast.load(Ordering::Relaxed),
        full_witness_hits: total_full.load(Ordering::Relaxed),
        gcd_hits: total_gcd.load(Ordering::Relaxed),
        few_except_hits: total_few.load(Ordering::Relaxed),
        coset_wshift_hits: total_coset_wshift.load(Ordering::Relaxed),
        survivors,
        elapsed,
        ell: if ctx.cascade_next.is_empty() { ctx.ell } else { ctx.cascade_final_ell },
        ell_fix: if ctx.cascade_next.is_empty() { ctx.ell_fix } else { ctx.cascade_final_ell_fix },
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
        irred_prunes: total_irred_prunes.load(Ordering::Relaxed),
        irred_forb_kills: total_irred_forb_kills.load(Ordering::Relaxed),
        nogood_hits: total_nogood_hits.load(Ordering::Relaxed),
        nogood_learns: total_nogood_learns.load(Ordering::Relaxed),
        gpu_nodes: total_gpu_nodes.load(Ordering::Relaxed),
        gpu_prunes: total_gpu_prunes.load(Ordering::Relaxed),
        gpu_batches: total_gpu_batches.load(Ordering::Relaxed),
        gpu_items: total_gpu_items.load(Ordering::Relaxed),
        gpu_cpu_steal_items: total_gpu_cpu_steal_items.load(Ordering::Relaxed),
        gpu_cpu_steal_nodes: total_gpu_cpu_steal_nodes.load(Ordering::Relaxed),
        gpu_util: if ctx.gpu_ctx.is_some() { ctx.gpu_util } else { 0 },
        gpu_device: ctx.gpu_ctx.as_ref().map(|g| g.device_name.clone()).unwrap_or_default(),
        cascade_max_ell: if ctx.cascade_next.is_empty() {
            0
        } else {
            let mut max_e = ctx.ell;
            for (_, cell) in &ctx.cascade_next {
                if let Some(sc) = cell.get() {
                    max_e = max_e.max(sc.ell);
                }
            }
            max_e
        },
        cascade_escalations: ctx.cascade_escalations.load(Ordering::Relaxed),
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
    if let Some(b) = best {
        return b;
    }
    // Exact (Z/qZ)* orbit key when no single coordinate of `v` is coprime to `q`
    // (e.g., every coordinate is divisible by 2 or by 3 at ell = 6).
    let pdivs = crate::math::prime_divisors(q);
    if let Some(&p_max) = pdivs.last() {
        let ell = q / p_max;
        if ell > 0 && ell <= 1024 && crate::math::gcd(ell, p_max) == 1 {
            if let Some(ell_inv_p) = mod_inv(ell % p_max, p_max) {
                let mut u_ells: Vec<u32> = Vec::new();
                for ue in 1..=ell {
                    if crate::math::gcd(ue, ell) == 1 {
                        u_ells.push(ue % ell);
                    }
                }
                for &vi in v {
                    if let Some(inv_p) = mod_inv(vi % p_max, p_max) {
                        for &ue in &u_ells {
                            // CRT: u == ue (mod ell), u == inv_p (mod p_max)
                            let diff = (inv_p + p_max - (ue % p_max)) % p_max;
                            let k = ((diff as u64) * (ell_inv_p as u64) % (p_max as u64)) as u32;
                            let u = (ue + k * ell) % q;
                            let u64v = u as u64;
                            let mut cand: Vec<u32> = v
                                .iter()
                                .map(|&x| {
                                    let y = ((x as u64) * u64v % q64) as u32;
                                    y.min(q - y)
                                })
                                .collect();
                            cand.sort_unstable();
                            if best.as_ref().is_none_or(|b| cand < *b) {
                                best = Some(cand);
                            }
                        }
                    }
                }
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
    let use_coset_wshift = use_ext
        && std::env::var("LR_COSET_WSHIFT")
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
        use_coset_wshift: bool,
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
            if let Some(obs) = lvl.check_div_obstruction_full(&u_buf[..n], use_ext, use_wshift, use_coset_wshift) {
                match obs {
                    crate::math::DivObstruction::GcdFail { .. } => ls.gcd_hits += 1,
                    crate::math::DivObstruction::FewOrStockWShift(_) => ls.few_except_hits += 1,
                    crate::math::DivObstruction::CosetWShift(_) => ls.coset_wshift_hits += 1,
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
                if let Some(obs) = lvl.check_div_obstruction_full(&u_buf[..n], use_ext, use_wshift, use_coset_wshift) {
                    match obs {
                        crate::math::DivObstruction::GcdFail { .. } => ls.gcd_hits += 1,
                        crate::math::DivObstruction::FewOrStockWShift(_) => ls.few_except_hits += 1,
                        crate::math::DivObstruction::CosetWShift(_) => ls.coset_wshift_hits += 1,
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
                use_coset_wshift,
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
                        use_coset_wshift,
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
    let timed_out = deadline.is_some_and(|dl| Instant::now() >= dl) && stop.load(Ordering::Relaxed);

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
                if (stats.lift_prunes & 0x3FFF) == 0 && stop.load(Ordering::Relaxed) {
                    return false;
                }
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

/// Default unconditional asymptotic tight-orbit threshold `Q₀(n)` (where `k = n + 1`):
/// - `n = 17` (`k = 18`): `336` (Silver `Tight_17(336)`).
/// - `n = 18` (`k = 19`, prime `N = 19`): `325` (`18² + 1`, sharp, `CompositeTightQ0.hypTightH_18_ge325`).
/// - `n = 19` (`k = 20`, `N = 20 = 2²·5`): `1901` (asymptotic sharp; concrete-`Q` table closes smaller `Q = L·p`,
///   and `DyadicDoublingTwoStep.universalS20` proves unconditional closure for all `Q ≥ 651`).
/// - `n = 20` (`k = 21`, `N = 21 = 3·7`): `457` (unconditional for all `Q ≥ 457`, odd or even, via
///   `DyadicDoublingTwoStep.universalS21`, replacing the conditional `2311` `d = 7` fallback).
/// - Other prime `N = n + 1`: `n² + 1`; other composite `N = n + 1`: `n·(n + 1) + 1`.
pub fn default_tight_q0(n: usize) -> u32 {
    let n32 = n as u32;
    match n {
        17 => 336,
        18 => 325,
        19 => 1901,
        20 => 457,
        _ if crate::math::is_prime(n32 + 1) => n32 * n32 + 1,
        _ => n32 * (n32 + 1) + 1,
    }
}

/// Verified pure-dyadic concrete-`Q` threshold `Q₀ = 2^e · q` for `k = 20` (`n = 19`, std `[1..19]`),
/// mirroring `lr_tree_pure.rs` / `lr_hybrid.rs` across all 283 primes in `[23, 1901]` (both `d = 4` & `d = 5`
/// verified UNSAT). All primes `q ≥ 337` close at `L = 1` (`Q = q`).
#[inline]
pub fn k20_concrete_q0(q: u32) -> u32 {
    if q >= 337 && crate::math::is_prime(q) {
        return q;
    }
    match q {
        23 => 736, // 32 * 23 (pure dyadic; ConcreteQCertsK20 also closes 24 * 23 = 552)
        29 => 464, // 16 * 29 (pure dyadic; ConcreteQCertsK20 also closes 24 * 29 = 696)
        31 => 248, //  8 * 31 (pure dyadic; ConcreteQCertsK20 also closes 12 * 31 = 372)
        41 => 656, // 16 * 41 (pure dyadic; ConcreteQCertsK20 also closes 12 * 41 = 492)
        43 => 688, // 16 * 43 (pure dyadic; ConcreteQCertsK20 also closes 12 * 43 = 516)
        37 | 47 | 53 | 59 | 61 | 67 | 71 => 8 * q,
        73 | 79 | 83 | 89 | 97 | 101 | 103 | 107 | 109 | 113 | 131 | 151 => 4 * q,
        127 | 137 | 139 | 149 | 157 | 163 | 167 | 173 | 179 | 181 | 191 | 193 | 197 | 199
        | 211 | 223 | 227 | 229 | 233 | 239 | 241 | 251 | 263 | 271 | 277 | 281 | 283 | 293
        | 311 | 313 | 331 => 2 * q,
        257 | 269 | 307 | 317 => q,
        _ => 1901,
    }
}

/// Additional `3 | L` concrete-`Q` moduli (`ConcreteQCertsK20.lean`, `v₂(L) ≤ 3`) for the 5 primes `{23, 29, 31, 41, 43}`,
/// allowing non-dyadic `lr-solver` step chains (e.g., `2,2,3` or `2,2,2,3`) to close at `Q = L · p`.
#[inline]
pub fn k20_concrete_q_non_dyadic(p: u32) -> Option<u32> {
    match p {
        23 => Some(552), // 24 * 23
        29 => Some(696), // 24 * 29
        31 => Some(372), // 12 * 31
        41 => Some(492), // 12 * 41
        43 => Some(516), // 12 * 43
        _ => None,
    }
}

/// Effective tight-orbit closing threshold for `(n, p)` (`q0_override` takes precedence; otherwise
/// `k = 20` uses `k20_concrete_q0(p)` and other `n` use `default_tight_q0(n)`).
#[inline]
#[allow(dead_code)]
pub fn tight_q_for_prime(n: usize, p: u32, q0_override: Option<u32>) -> u32 {
    if let Some(q0) = q0_override {
        return q0;
    }
    if n == 19 {
        return k20_concrete_q0(p);
    }
    default_tight_q0(n)
}

/// True iff standard tight lifts modulo `q` (for prime base `p`) are closed by `Q₀` or `k = 20` concrete-`Q`
/// divisibility lifting (`isTightLift_of_dvd`: `Q₁ ∣ q`).
#[inline]
pub fn is_tight_orbit_closed_mod_q(n: usize, p: u32, q: u32, q0_override: Option<u32>) -> bool {
    if let Some(q0) = q0_override {
        return q >= q0;
    }
    if q >= default_tight_q0(n) {
        return true;
    }
    if n == 19 {
        let qc = k20_concrete_q0(p);
        if qc < 1901 && q.is_multiple_of(qc) {
            return true;
        }
        if let Some(qnd) = k20_concrete_q_non_dyadic(p) {
            if q.is_multiple_of(qnd) {
                return true;
            }
        }
    }
    false
}

/// True iff `k = 20` `u19Base` tight lifts modulo `q` are closed (`Q ≥ 2081` asymptotic or `743 ∣ q` concrete).
#[inline]
pub fn is_u19_tight_closed_mod_q(q: u32, q0_override: Option<u32>) -> bool {
    if let Some(q0) = q0_override {
        return q >= q0;
    }
    q >= 2081 || q.is_multiple_of(743)
}

fn resolve_tight_q0_env(opts: &SolverOpts) -> (bool, Option<u32>) {
    if let Some(kill) = opts.tight_kill {
        return (kill, opts.tight_q0);
    }
    if let Some(q0) = opts.tight_q0 {
        return (true, if q0 <= 1 { None } else { Some(q0) });
    }
    if let Ok(raw) = std::env::var("LR_Q0") {
        let s = raw.trim();
        if s.is_empty() || s == "0" || s.eq_ignore_ascii_case("off") {
            return (false, None);
        }
        if s.eq_ignore_ascii_case("auto") || s == "1" {
            return (true, None);
        }
        if let Ok(v) = s.parse::<u32>() {
            return (v > 0, if v <= 1 { None } else { Some(v) });
        }
    }
    let st = TIGHT_Q0.load(Ordering::Relaxed);
    if st > 0 {
        return (true, if st <= 1 { None } else { Some(st as u32) });
    }
    (false, None)
}

#[inline]
fn tight_orbit_closed_at_q(ctx: &ChainContext, u: &[u32], q: u32) -> bool {
    if !ctx.tight_kill {
        return false;
    }
    let n = ctx.ct.n;
    let p = ctx.ct.p;
    if is_tight_orbit_closed_mod_q(n, p, q, ctx.tight_q0_override)
        && is_tight_lift_mod_q(u, q as u64)
    {
        return true;
    }
    if n == 19
        && is_u19_tight_closed_mod_q(q, ctx.tight_q0_override)
        && is_tight_variant_u19_mod_q(u, q as u64)
    {
        return true;
    }
    false
}

/// General exact witness-MRV domain partitioning (`LR_DOM_LIFT=1`, default) for prime step `c` (`5 <= c <= 7`,
/// `c ∤ q_old`). Uses canonical `first_nz` mod-`c` unit symmetry and `few_except_max_e(n, c)` (or `1` when
/// `--no-ext`). Returns `Ok(true)` iff all `c^n` lifts of `v_parent` are closed, `Ok(false)` if a survivor
/// was found and pushed to `stats.survivors`, or `Err(())` if stopped/timed out.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DomAbort {
    Stopped,
    Budget,
}

#[allow(clippy::too_many_arguments)]
fn run_sat_final_lift(
    ctx: &ChainContext,
    lvl: &LevelTables,
    c: u32,
    q_old: u32,
    v_parent: &[u32],
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
    conflict_budget: u64,
) -> (crate::sat_lift::SatLiftOutcome, u64) {
    let n = ctx.ct.n;
    let (outcome, checked, conflicts) = crate::sat_lift::sat_prime_lift(
        n,
        lvl,
        c,
        q_old,
        v_parent,
        ctx.use_ext,
        ctx.use_wshift,
        conflict_budget,
        stop,
        deadline,
        |u, _models| {
            if tight_orbit_closed_at_q(ctx, &u[..n], lvl.q) {
                return Ok(true);
            }
            if ctx.u19_lift5
                && n == 19
                && is_tight_variant_u19_mod_q(&u[..19], lvl.q as u64)
                && check_u19_lift5_closes(ctx, &u[..19], stats, stop, deadline)
            {
                return Ok(true);
            }
            stats.survivors.push(u[..n].to_vec());
            if max_surv == 1 || stats.survivors.len() >= max_surv {
                stop.store(true, Ordering::Relaxed);
                return Ok(false);
            }
            Ok(true)
        },
    );
    stats.lift_checks += checked;
    (outcome, conflicts)
}

#[allow(clippy::too_many_arguments)]
fn run_sat_divisible_lift(
    ctx: &ChainContext,
    step_idx: usize,
    is_last_step: bool,
    lvl: &LevelTables,
    c: u32,
    q_old: u32,
    v_parent: &[u32],
    fix0: bool,
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
    conflict_budget: u64,
) -> (crate::sat_lift::SatLiftOutcome, u64) {
    let n = ctx.ct.n;
    let (outcome, checked, conflicts) = crate::sat_lift::sat_prime_lift_divisible(
        n,
        lvl,
        c,
        q_old,
        v_parent,
        fix0,
        ctx.use_ext,
        ctx.use_wshift,
        conflict_budget,
        stop,
        deadline,
        |u, _models| {
            if tight_orbit_closed_at_q(ctx, &u[..n], lvl.q) {
                return Ok(true);
            }
            if is_last_step {
                if ctx.u19_lift5
                    && n == 19
                    && is_tight_variant_u19_mod_q(&u[..19], lvl.q as u64)
                    && check_u19_lift5_closes(ctx, &u[..19], stats, stop, deadline)
                {
                    return Ok(true);
                }
                stats.survivors.push(u[..n].to_vec());
                if max_surv == 1 || stats.survivors.len() >= max_surv {
                    stop.store(true, Ordering::Relaxed);
                    return Ok(false);
                }
                Ok(true)
            } else {
                let mut child_buf = [0u32; MAX_N];
                match lift_step_search_inner(
                    ctx,
                    step_idx + 1,
                    u,
                    &mut child_buf,
                    stats,
                    stop,
                    max_surv,
                    deadline,
                    None,
                ) {
                    LiftStepOutcome::Continue => Ok(true),
                    LiftStepOutcome::Stop => Ok(false),
                    LiftStepOutcome::BudgetExceeded => Err(()),
                }
            }
        },
    );
    stats.lift_checks += checked;
    (outcome, conflicts)
}

#[allow(clippy::too_many_arguments)]
fn run_sat_joint_lift(
    ctx: &ChainContext,
    q_start: u32,
    ell_rem: u32,
    ell_fix_factor: u32,
    v_parent: &[u32],
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
    conflict_budget: u64,
) -> (crate::sat_lift::SatLiftOutcome, u64) {
    let n = ctx.ct.n;
    let lvl_fin = ctx.levels.last().expect("levels must be non-empty");
    let (outcome, checked, conflicts) = crate::sat_lift::sat_joint_lift(
        n,
        lvl_fin,
        q_start,
        ell_rem,
        ell_fix_factor,
        v_parent,
        ctx.use_ext,
        ctx.use_wshift,
        conflict_budget,
        stop,
        deadline,
        |u, _models| {
            if tight_orbit_closed_at_q(ctx, &u[..n], lvl_fin.q) {
                return Ok(true);
            }
            if ctx.u19_lift5
                && n == 19
                && is_tight_variant_u19_mod_q(&u[..19], lvl_fin.q as u64)
                && check_u19_lift5_closes(ctx, &u[..19], stats, stop, deadline)
            {
                return Ok(true);
            }
            stats.survivors.push(u[..n].to_vec());
            if max_surv == 1 || stats.survivors.len() >= max_surv {
                stop.store(true, Ordering::Relaxed);
                return Ok(false);
            }
            Ok(true)
        },
    );
    stats.lift_checks += checked;
    (outcome, conflicts)
}

#[allow(clippy::too_many_arguments)]
fn dispatch_final_dom_or_sat_with_budgets(
    ctx: &ChainContext,
    step_idx: usize,
    lvl: &LevelTables,
    c: u32,
    q_old: u32,
    v_parent: &[u32],
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
    dom_budget: u64,
    sat_budget: u64,
) -> bool {
    use crate::sat_lift::SatLiftOutcome;
    let saved_surv = stats.survivors.len();
    if ctx.sat_lift >= 2 {
        match run_sat_final_lift(ctx, lvl, c, q_old, v_parent, stats, stop, max_surv, deadline, sat_budget).0 {
            SatLiftOutcome::Continue => return true,
            SatLiftOutcome::FoundStop | SatLiftOutcome::Stopped => return false,
            SatLiftOutcome::BudgetExceeded => {
                stats.survivors.truncate(saved_surv);
            }
        }
    } else {
        match dom_dfs_prime_lift(
            ctx,
            step_idx,
            true,
            lvl,
            c,
            q_old,
            v_parent,
            stats,
            stop,
            max_surv,
            deadline,
            Some(dom_budget),
            None,
        ) {
            Ok(true) => return true,
            Ok(false) => return !(max_surv == 1 || stats.survivors.len() >= max_surv || stop.load(Ordering::Relaxed)),
            Err(DomAbort::Stopped) => return false,
            Err(DomAbort::Budget) => {
                stats.survivors.truncate(saved_surv);
                match run_sat_final_lift(ctx, lvl, c, q_old, v_parent, stats, stop, max_surv, deadline, sat_budget).0 {
                    SatLiftOutcome::Continue => return true,
                    SatLiftOutcome::FoundStop | SatLiftOutcome::Stopped => return false,
                    SatLiftOutcome::BudgetExceeded => {
                        stats.survivors.truncate(saved_surv);
                    }
                }
            }
        }
    }
    match dom_dfs_prime_lift(ctx, step_idx, true, lvl, c, q_old, v_parent, stats, stop, max_surv, deadline, None, None) {
        Ok(true) => true,
        Ok(false) => !(max_surv == 1 || stats.survivors.len() >= max_surv || stop.load(Ordering::Relaxed)),
        Err(_) => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn dispatch_final_dom_or_sat(
    ctx: &ChainContext,
    step_idx: usize,
    lvl: &LevelTables,
    c: u32,
    q_old: u32,
    v_parent: &[u32],
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
) -> bool {
    dispatch_final_dom_or_sat_with_budgets(
        ctx,
        step_idx,
        lvl,
        c,
        q_old,
        v_parent,
        stats,
        stop,
        max_surv,
        deadline,
        200_000,
        1_000_000,
    )
}

/// Standalone single-parent `×c` lift benchmark helper (DOM vs SAT) for hard floor parents.
pub fn bench_single_parent_lift(
    n: usize,
    p: u32,
    ell_parent: u32,
    c: u32,
    v_parent: &[u32],
    use_ext: bool,
    use_wshift: bool,
    timeout_ms: u64,
) {
    assert_eq!(v_parent.len(), n, "v_parent length {} must equal n={n}", v_parent.len());
    assert!(
        (3..=7).contains(&c) && crate::math::is_prime(c),
        "satlift requires prime c in 3..=7 (got c={c})"
    );
    let q_old = ell_parent * p;
    assert!(
        !q_old.is_multiple_of(c),
        "satlift requires c={c} coprime to ell_parent*p={q_old}"
    );
    let lvl = LevelTables::new(n, ell_parent * c, p);
    let mut ctx_steps = Vec::new();
    let mut rem_e = ell_parent;
    for d in [2u32, 3, 5, 7] {
        while rem_e % d == 0 {
            ctx_steps.push(d);
            rem_e /= d;
        }
    }
    if rem_e > 1 {
        ctx_steps.push(rem_e);
    }
    ctx_steps.push(c);
    let step_idx = ctx_steps.len() - 1;
    let ctx = ChainContext::new_with_opts(
        n,
        p,
        &ctx_steps,
        use_ext,
        SolverOpts {
            orderly_lvl: Some(0),
            wshift: Some(use_wshift),
            dom_lift: Some(true),
            sat_lift: Some(2),
            ..SolverOpts::default()
        },
    );

    // 1. SAT
    let t0 = Instant::now();
    let stop_sat = AtomicBool::new(false);
    let dl_sat = Some(t0 + Duration::from_millis(timeout_ms));
    let mut st_sat = LocalStats::default();
    let (sat_out, sat_confl) = run_sat_final_lift(&ctx, &lvl, c, q_old, v_parent, &mut st_sat, &stop_sat, 1, dl_sat, 2_000_000);
    let dt_sat = t0.elapsed().as_secs_f64() * 1e3;

    // 2. DOM (c in 3..=7)
    if c >= 3 {
        let t1 = Instant::now();
        let stop_dom = AtomicBool::new(false);
        let dl_dom = Some(t1 + Duration::from_millis(timeout_ms));
        let mut st_dom = LocalStats::default();
        let dom_out = dom_dfs_prime_lift(&ctx, step_idx, true, &lvl, c, q_old, v_parent, &mut st_dom, &stop_dom, 1, dl_dom, None, None);
        let dt_dom = t1.elapsed().as_secs_f64() * 1e3;

        println!(
            "SINGLE_PARENT n={n} p={p} ell_parent={ell_parent} x{c}: SAT={sat_out:?} ({dt_sat:.2}ms conflicts={sat_confl} surv={}) | DOM={dom_out:?} ({dt_dom:.2}ms checks={} surv={})",
            st_sat.survivors.len(),
            st_dom.lift_checks,
            st_dom.survivors.len(),
        );
    } else {
        println!(
            "SINGLE_PARENT n={n} p={p} ell_parent={ell_parent} x{c}: SAT={sat_out:?} ({dt_sat:.2}ms conflicts={sat_confl} surv={}) | DOM=skipped(c=3)",
            st_sat.survivors.len(),
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn dom_dfs_prime_lift(
    ctx: &ChainContext,
    step_idx: usize,
    is_last_step: bool,
    lvl: &LevelTables,
    c: u32,
    q_old: u32,
    v_parent: &[u32],
    stats: &mut LocalStats,
    stop: &AtomicBool,
    max_surv: usize,
    deadline: Option<Instant>,
    node_budget: Option<u64>,
    joint_budget: Option<(u64, u64)>,
) -> Result<bool, DomAbort> {
    let budget_limit = node_budget.map(|b| stats.lift_checks.saturating_add(b));
    let n = ctx.ct.n;
    debug_assert_eq!(v_parent.len(), n);
    debug_assert!(c >= 3 && c <= 8 && crate::math::is_prime(c) && !q_old.is_multiple_of(c));

    let eff_max_e: usize = if ctx.use_ext {
        crate::math::few_except_max_e(n as u32, c).max(1) as usize
    } else {
        1
    };
    if eff_max_e >= n {
        stats.few_except_hits += 1;
        return Ok(true);
    }

    let fix0 = ctx.fix0.get(step_idx).copied().unwrap_or(false);
    let cu = c as usize;
    let mut vp = [0u32; MAX_N];
    let mut div_mask = [0u8; MAX_N];
    let mut one_mask = [0u8; MAX_N];
    let mut cand_g = [[[0u64; 4]; 8]; MAX_N];
    let mut root_live = [u64::MAX; 4];
    let mut root_uncond = [u64::MAX; 4];
    for i in 0..n {
        let vpi = v_parent[i] % q_old;
        vp[i] = vpi;
        let a_lim = if fix0 && i == 0 { 1 } else { cu };
        let mut or_m = [0u64; 4];
        let mut and_m = [u64::MAX; 4];
        for a in 0..a_lim {
            let ui = vpi + (a as u32) * q_old;
            let rem = ui % c;
            if rem == 0 {
                div_mask[i] |= 1u8 << a;
            } else if rem == 1 {
                one_mask[i] |= 1u8 << a;
            }
            let g = unsafe { *lvl.dom_good.get_unchecked(ui as usize) };
            cand_g[i][a] = g;
            or_m[0] |= g[0];
            or_m[1] |= g[1];
            or_m[2] |= g[2];
            or_m[3] |= g[3];
            and_m[0] &= g[0];
            and_m[1] &= g[1];
            and_m[2] &= g[2];
            and_m[3] &= g[3];
        }
        root_live[0] &= or_m[0];
        root_live[1] &= or_m[1];
        root_live[2] &= or_m[2];
        root_live[3] &= or_m[3];
        root_uncond[0] &= and_m[0];
        root_uncond[1] &= and_m[1];
        root_uncond[2] &= and_m[2];
        root_uncond[3] &= and_m[3];
    }
    if (root_uncond[0] | root_uncond[1] | root_uncond[2] | root_uncond[3]) != 0 {
        stats.fast_witness_hits += 1;
        return Ok(true);
    }

    #[allow(clippy::too_many_arguments)]
    fn dom_rec(
        ctx: &ChainContext,
        step_idx: usize,
        is_last_step: bool,
        lvl: &LevelTables,
        n: usize,
        q_old: u32,
        eff_max_e: usize,
        vp: &[u32; MAX_N],
        div_mask: &[u8; MAX_N],
        cand_g: &[[[u64; 4]; 8]; MAX_N],
        mut dom: [u8; MAX_N],
        mut live_in: [u64; 4],
        stats: &mut LocalStats,
        stop: &AtomicBool,
        max_surv: usize,
        deadline: Option<Instant>,
        budget_limit: Option<u64>,
        joint_budget: Option<(u64, u64)>,
    ) -> Result<bool, DomAbort> {
        loop {
            stats.lift_checks += 1;
            if let Some(lim) = budget_limit {
                if stats.lift_checks >= lim {
                    return Err(DomAbort::Budget);
                }
            }
            if (stats.lift_checks & 0x3FFF) == 0 {
                if stop.load(Ordering::Relaxed) {
                    return Err(DomAbort::Stopped);
                }
                if let Some(dl) = deadline {
                    if Instant::now() >= dl {
                        ctx.timed_out_hit.store(true, Ordering::Relaxed);
                        stop.store(true, Ordering::Relaxed);
                        return Err(DomAbort::Stopped);
                    }
                }
            }

            let mut can_non_div = 0usize;
            let mut all_singletons = true;
            let mut live = live_in;
            let mut bad1 = [0u64; 4];
            let mut bad2 = [0u64; 4];
            let mut bad3 = [0u64; 4];
            let mut bad_i = [[0u64; 4]; MAX_N];

            for i in 0..n {
                let mut d = dom[i];
                if d == 0 {
                    return Ok(true);
                }
                if (d & !div_mask[i]) != 0 {
                    can_non_div += 1;
                }
                if (d & (d - 1)) == 0 {
                    let a = d.trailing_zeros() as usize;
                    let g = &cand_g[i][a];
                    live[0] &= g[0];
                    live[1] &= g[1];
                    live[2] &= g[2];
                    live[3] &= g[3];
                } else {
                    all_singletons = false;
                    let a0 = d.trailing_zeros() as usize;
                    d &= d - 1;
                    let g0 = cand_g[i][a0];
                    let mut or_m = g0;
                    let mut and_m = g0;
                    while d != 0 {
                        let a = d.trailing_zeros() as usize;
                        d &= d - 1;
                        let g = &cand_g[i][a];
                        or_m[0] |= g[0];
                        or_m[1] |= g[1];
                        or_m[2] |= g[2];
                        or_m[3] |= g[3];
                        and_m[0] &= g[0];
                        and_m[1] &= g[1];
                        and_m[2] &= g[2];
                        and_m[3] &= g[3];
                    }
                    live[0] &= or_m[0];
                    live[1] &= or_m[1];
                    live[2] &= or_m[2];
                    live[3] &= or_m[3];
                    let bi = [!and_m[0], !and_m[1], !and_m[2], !and_m[3]];
                    bad_i[i] = bi;
                    bad3[0] |= bad2[0] & bi[0];
                    bad3[1] |= bad2[1] & bi[1];
                    bad3[2] |= bad2[2] & bi[2];
                    bad3[3] |= bad2[3] & bi[3];
                    bad2[0] |= bad1[0] & bi[0];
                    bad2[1] |= bad1[1] & bi[1];
                    bad2[2] |= bad1[2] & bi[2];
                    bad2[3] |= bad1[3] & bi[3];
                    bad1[0] |= bi[0];
                    bad1[1] |= bi[1];
                    bad1[2] |= bi[2];
                    bad1[3] |= bi[3];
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

            // kbad == 0: at least one witness time is unconditionally good for the entire box!
            if ((live[0] & !bad1[0]) | (live[1] & !bad1[1]) | (live[2] & !bad1[2]) | (live[3] & !bad1[3])) != 0 {
                stats.fast_witness_hits += 1;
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
                if let Some(obs) = lvl.check_div_obstruction_full(&u[..n], ctx.use_ext, ctx.use_wshift, ctx.use_coset_wshift) {
                    match obs {
                        crate::math::DivObstruction::GcdFail { .. } => stats.gcd_hits += 1,
                        crate::math::DivObstruction::FewOrStockWShift(_) => stats.few_except_hits += 1,
                        crate::math::DivObstruction::CosetWShift(_) => stats.coset_wshift_hits += 1,
                    }
                    return Ok(true);
                }
                if lvl.n_chunks > 4 && lvl.find_witness_from_chunk(&u[..n], 4).is_some() {
                    stats.full_witness_hits += 1;
                    return Ok(true);
                }
                if tight_orbit_closed_at_q(ctx, &u[..n], lvl.q) {
                    return Ok(true);
                }
                if !is_last_step {
                    let mut child_buf = [0u32; MAX_N];
                    return match lift_step_search_inner(
                        ctx,
                        step_idx + 1,
                        &u,
                        &mut child_buf,
                        stats,
                        stop,
                        max_surv,
                        deadline,
                        joint_budget,
                    ) {
                        LiftStepOutcome::Continue => Ok(true),
                        LiftStepOutcome::Stop => Err(DomAbort::Stopped),
                        LiftStepOutcome::BudgetExceeded => Err(DomAbort::Budget),
                    };
                }
                if ctx.u19_lift5
                    && n == 19
                    && is_tight_variant_u19_mod_q(&u[..19], lvl.q as u64)
                    && check_u19_lift5_closes(ctx, &u[..19], stats, stop, deadline)
                {
                    return Ok(true);
                }
                stats.survivors.push(u[..n].to_vec());
                if max_surv == 1 || stats.survivors.len() >= max_surv {
                    stop.store(true, Ordering::Relaxed);
                    return Ok(false);
                }
                return Ok(true);
            }

            // kbad == 1: bit-parallel in-place unit propagation (narrow domains without recursion!)
            let unit = [
                live[0] & bad1[0] & !bad2[0],
                live[1] & bad1[1] & !bad2[1],
                live[2] & bad1[2] & !bad2[2],
                live[3] & bad1[3] & !bad2[3],
            ];
            if (unit[0] | unit[1] | unit[2] | unit[3]) != 0 {
                for i in 0..n {
                    let d = dom[i];
                    if (d & (d - 1)) == 0 {
                        continue;
                    }
                    let ui = [
                        unit[0] & bad_i[i][0],
                        unit[1] & bad_i[i][1],
                        unit[2] & bad_i[i][2],
                        unit[3] & bad_i[i][3],
                    ];
                    if (ui[0] | ui[1] | ui[2] | ui[3]) != 0 {
                        let mut new_d = 0u8;
                        let mut bits = d;
                        while bits != 0 {
                            let a = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let g = &cand_g[i][a];
                            if ((g[0] & ui[0]) | (g[1] & ui[1]) | (g[2] & ui[2]) | (g[3] & ui[3])) == 0 {
                                new_d |= 1u8 << a;
                            }
                        }
                        if new_d == 0 {
                            stats.fast_witness_hits += 1;
                            return Ok(true);
                        }
                        dom[i] = new_d;
                    }
                }
                live_in = live;
                continue;
            }

            // Branch on live witness bit with fewest (kbad, bbits), prioritizing kbad == 2
            let pair = [
                live[0] & bad2[0] & !bad3[0],
                live[1] & bad2[1] & !bad3[1],
                live[2] & bad2[2] & !bad3[2],
                live[3] & bad2[3] & !bad3[3],
            ];
            let cand_bits = if (pair[0] | pair[1] | pair[2] | pair[3]) != 0 {
                pair
            } else {
                live
            };
            let mut best_w = usize::MAX;
            let mut best_bit = 0u64;
            let mut best_kbad = usize::MAX;
            let mut best_bbits = usize::MAX;
            'pick: for (w, &word_init) in cand_bits.iter().enumerate() {
                let mut m = word_init;
                while m != 0 {
                    let b_idx = m.trailing_zeros();
                    let bit = 1u64 << b_idx;
                    m &= m - 1;
                    let mut kbad = 0usize;
                    let mut bbits = 0usize;
                    for i in 0..n {
                        let d = dom[i];
                        if (d & (d - 1)) != 0 && (bad_i[i][w] & bit) != 0 {
                            kbad += 1;
                            let mut bits = d;
                            while bits != 0 {
                                let a = bits.trailing_zeros() as usize;
                                bits &= bits - 1;
                                if (cand_g[i][a][w] & bit) == 0 {
                                    bbits += 1;
                                }
                            }
                        }
                    }
                    if (kbad, bbits) < (best_kbad, best_bbits) {
                        best_kbad = kbad;
                        best_bbits = bbits;
                        best_w = w;
                        best_bit = bit;
                        if best_kbad == 2 && best_bbits == 2 {
                            break 'pick;
                        }
                    }
                }
            }

            if best_w != usize::MAX {
                let mut cur_dom = dom;
                for i in 0..n {
                    let d = cur_dom[i];
                    if (d & (d - 1)) == 0 || (bad_i[i][best_w] & best_bit) == 0 {
                        continue;
                    }
                    let mut bad = 0u8;
                    let mut bits = d;
                    while bits != 0 {
                        let a = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        if (cand_g[i][a][best_w] & best_bit) == 0 {
                            bad |= 1u8 << a;
                        }
                    }
                    if bad != 0 {
                        let mut child = cur_dom;
                        child[i] = bad;
                        if !dom_rec(
                            ctx,
                            step_idx,
                            is_last_step,
                            lvl,
                            n,
                            q_old,
                            eff_max_e,
                            vp,
                            div_mask,
                            cand_g,
                            child,
                            live,
                            stats,
                            stop,
                            max_surv,
                            deadline,
                            budget_limit,
                            joint_budget,
                        )? {
                            return Ok(false);
                        }
                        cur_dom[i] = d & !bad;
                        if cur_dom[i] == 0 {
                            return Ok(true);
                        }
                    }
                }
                stats.fast_witness_hits += 1;
                return Ok(true);
            }

            // Fallback when all 256 precomputed witness times died on this box: branch on smallest multi-value coord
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
                    step_idx,
                    is_last_step,
                    lvl,
                    n,
                    q_old,
                    eff_max_e,
                    vp,
                    div_mask,
                    cand_g,
                    child,
                    [0u64; 4],
                    stats,
                    stop,
                    max_surv,
                    deadline,
                    budget_limit,
                    joint_budget,
                )? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
    }

    let full_mask = ((1u16 << c) - 1) as u8;
    if fix0 {
        let mut dom = [full_mask; MAX_N];
        dom[0] = 1u8;
        if !dom_rec(
            ctx,
            step_idx,
            is_last_step,
            lvl,
            n,
            q_old,
            eff_max_e,
            &vp,
            &div_mask,
            &cand_g,
            dom,
            root_live,
            stats,
            stop,
            max_surv,
            deadline,
            budget_limit,
            joint_budget,
        )? {
            return Ok(false);
        }
        return Ok(true);
    }
    for fnz in 0..n.saturating_sub(eff_max_e) {
        let mut dom = [full_mask; MAX_N];
        for j in 0..fnz {
            dom[j] = div_mask[j];
        }
        dom[fnz] = one_mask[fnz];
        if !dom_rec(
            ctx,
            step_idx,
            is_last_step,
            lvl,
            n,
            q_old,
            eff_max_e,
            &vp,
            &div_mask,
            &cand_g,
            dom,
            root_live,
            stats,
            stop,
            max_surv,
            deadline,
            budget_limit,
            joint_budget,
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
            if let Some(obs) = lvl5.check_div_obstruction_full(&u, true, ctx.use_wshift, ctx.use_coset_wshift) {
                match obs {
                    crate::math::DivObstruction::GcdFail { .. } => stats.gcd_hits += 1,
                    crate::math::DivObstruction::FewOrStockWShift(_) => stats.few_except_hits += 1,
                    crate::math::DivObstruction::CosetWShift(_) => stats.coset_wshift_hits += 1,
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
            wgain_rounds: Some(1),
            wgain_warm: Some(false),
            wgain_warm_persist: Some(false),
            wgain_pattab: Some(0),
            wgain_preprune: Some(false),
            wgain_fast_exit: Some(0),
            ovlcore: Some(false),
            wgain_min_rem: Some(3),
            gpu_preprune: Some(false),
            gpu_hw: Some(0),
            gpu_branch4: Some(false),
            gpu_unit_prop: Some(false),
            dibranch: Some(false),
            gpu_wgain: Some(0),
            gpu_wgain_rounds: Some(1),
            gpu_wgain_min_rem: Some(3),
            gpu_flags: Some(0),
            unit_prop: Some(false),
            clique_mode: Some(0),
            hw_mode: Some(0),
            gpu_mode: Some(0),
            gpu_rem: Some(0),
            gpu_cpu_steal: Some(0),
            gpu_util: Some(0),
            u19_lift5: Some(false),
            dom_lift: Some(false),
            dom_mid: Some(false),
            dom3: Some(false),
            sat_lift: Some(0),
            sat_joint: Some(0),
            dualinh: Some(usize::MAX),
            irred: Some(false),
            nogood: Some(false),
            nogood_max_depth: Some(4),
            cascade_stages: Some(Vec::new()),
            inb_prod: Some(false),
            tight_kill: Some(false),
            tight_q0: None,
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
            dom_dfs_prime_lift(&ctx, 4, true, lvl, 7, q_old, &t13, &mut stats, &stop, 1, None, None, None),
            Ok(true),
            "expected x7 dom_dfs to close T13 mod 112*139"
        );
        assert_eq!(
            dom_dfs_prime_lift(&ctx, 4, true, lvl, 7, q_old, &u13, &mut stats, &stop, 1, None, None, None),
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

            for (label, opts) in configs {
                let st = solve_prime_with_full_opts(&cfg, opts.clone());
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
            if err.contains("MTLCreateSystemDefaultDevice")
                || err.contains("requires macOS (Metal) or --features cuda")
            {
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

    #[test]
    fn test_metal_gpu_subgrad_step4_equivalence() {
        let probe_ct = CoverTables::new(7, 43);
        if let Err(err) = crate::metal_gpu::MetalDfsContext::new(&probe_ct) {
            if err.contains("MTLCreateSystemDefaultDevice")
                || err.contains("requires macOS (Metal) or --features cuda")
            {
                return;
            }
            panic!("Metal init failed unexpectedly: {err}");
        }
        for &(n, p, steps) in &[
            (8usize, 79u32, &[2u32][..]),
            (9, 101, &[2]),
            (10, 97, &[2, 2]),
            (10, 109, &[2, 2]),
        ] {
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
                    wgain_mode: Some(4),
                    wgain_pattab: Some(2),
                    wgain_rounds: Some(9),
                    wgain_min_rem: Some(2),
                    hw_mode: Some(0),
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
            for &gflags in &[259_269u32, 521_413u32] {
                for grem in [5usize, 6usize] {
                    let gst = solve_prime_with_full_opts(
                        &cfg,
                        SolverOpts {
                            orderly_lvl: Some(4),
                            orderly_leaf: Some(true),
                            wgain_mode: Some(4),
                            wgain_pattab: Some(2),
                            wgain_rounds: Some(9),
                            wgain_min_rem: Some(2),
                            hw_mode: Some(0),
                            branch_mode: Some(4),
                            unit_prop: Some(true),
                            gpu_mode: Some(1),
                            gpu_wgain_rounds: Some(9),
                            gpu_wgain_min_rem: Some(2),
                            gpu_flags: Some(gflags),
                            gpu_rem: Some(grem),
                            gpu_cpu_steal: Some(0),
                            ..SolverOpts::default()
                        },
                    );
                    assert_eq!(gst.empty, base.empty, "step4 gpu empty mismatch n={n} p={p} rem={grem} flags={gflags}");
                    assert_eq!(
                        gst.level1_covers, base.level1_covers,
                        "step4 gpu l1 mismatch n={n} p={p} rem={grem} flags={gflags}"
                    );
                    let orb_gst: HashSet<Vec<u32>> = gst
                        .survivors
                        .iter()
                        .map(|v| canonical_orbit_key_pub(v, q))
                        .collect();
                    assert_eq!(
                        orb_gst, orb_base,
                        "step4 gpu orbit mismatch n={n} p={p} rem={grem} flags={gflags}"
                    );
                }
            }
        }
    }

    #[test]
    fn test_metal_gpu_fast_kernel_equivalence() {
        let probe_ct = CoverTables::new(7, 43);
        if let Err(err) = crate::metal_gpu::MetalDfsContext::new(&probe_ct) {
            if err.contains("MTLCreateSystemDefaultDevice")
                || err.contains("requires macOS (Metal) or --features cuda")
            {
                return;
            }
            panic!("Metal init failed unexpectedly: {err}");
        }
        for &(n, p, steps) in &[
            (8usize, 79u32, &[2u32][..]),
            (9, 71, &[2, 2]),
            (10, 97, &[2, 2]),
            (10, 109, &[2, 2]),
        ] {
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
                    wgain_mode: Some(4),
                    wgain_pattab: Some(2),
                    wgain_rounds: Some(9),
                    wgain_min_rem: Some(2),
                    hw_mode: Some(0),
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
            for &(gflags, steal) in &[
                (2_876_485u32, 0usize),
                (2_876_485u32, 1usize),
                (2_356_293u32, 0usize),
                (7_070_789u32, 0usize),
            ] {
                for grem in [5usize, 6usize] {
                    let gst = solve_prime_with_full_opts(
                        &cfg,
                        SolverOpts {
                            orderly_lvl: Some(4),
                            orderly_leaf: Some(true),
                            wgain_mode: Some(4),
                            wgain_pattab: Some(2),
                            wgain_rounds: Some(9),
                            wgain_min_rem: Some(2),
                            hw_mode: Some(0),
                            branch_mode: Some(4),
                            unit_prop: Some(true),
                            gpu_mode: Some(1),
                            gpu_wgain_rounds: Some(9),
                            gpu_wgain_min_rem: Some(2),
                            gpu_flags: Some(gflags),
                            gpu_rem: Some(grem),
                            gpu_cpu_steal: Some(steal),
                            ..SolverOpts::default()
                        },
                    );
                    assert_eq!(
                        gst.empty, base.empty,
                        "fast gpu empty mismatch n={n} p={p} rem={grem} flags={gflags} steal={steal}"
                    );
                    assert_eq!(
                        gst.level1_covers, base.level1_covers,
                        "fast gpu l1 mismatch n={n} p={p} rem={grem} flags={gflags} steal={steal}"
                    );
                    let orb_gst: HashSet<Vec<u32>> = gst
                        .survivors
                        .iter()
                        .map(|v| canonical_orbit_key_pub(v, q))
                        .collect();
                    assert_eq!(
                        orb_gst, orb_base,
                        "fast gpu orbit mismatch n={n} p={p} rem={grem} flags={gflags} steal={steal}"
                    );
                }
            }
        }
    }

    #[test]
    fn test_dom_mid_orbit_equivalence() {
        use std::collections::HashSet;
        let cases: &[(usize, u32, &[u32], bool)] = &[
            (6, 23, &[5, 7], true),
            (6, 29, &[2, 5, 7], true),
            (7, 31, &[5, 7], true),
            (7, 37, &[2, 5, 7], true),
            (7, 37, &[2, 5, 7], false),
            (7, 31, &[3, 7, 7], true),
            (7, 31, &[2, 5, 2], true),
            (7, 37, &[2, 2, 5, 7], true),
            // Guard against LR_DOM3 regression: c=3 must never use dom_dfs (tight orbit 1..8 on 8 43 2,3).
            (8, 43, &[2, 3], true),
        ];
        for &(n, p, steps, use_ext) in cases {
            let ell: u32 = steps.iter().product();
            let q = ell * p;
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext,
                threads: 4,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            for &ord in &[0u32, 4u32] {
                let brute = solve_prime_with_full_opts(
                    &cfg,
                    SolverOpts {
                        orderly_lvl: Some(ord),
                        orderly_leaf: Some(ord >= 4),
                        wshift: Some(true),
                        dom_lift: Some(false),
                        dom_mid: Some(false),
                        sat_lift: Some(0),
                        ..SolverOpts::default()
                    },
                );
                let mid = solve_prime_with_full_opts(
                    &cfg,
                    SolverOpts {
                        orderly_lvl: Some(ord),
                        orderly_leaf: Some(ord >= 4),
                        wshift: Some(true),
                        dom_lift: Some(true),
                        dom_mid: Some(true),
                        sat_lift: Some(0),
                        ..SolverOpts::default()
                    },
                );
                assert_eq!(mid.empty, brute.empty, "dom_mid empty mismatch n={n} p={p} steps={steps:?} ext={use_ext} ord={ord}");
                let ob: HashSet<Vec<u32>> = brute.survivors.iter().map(|v| canonical_orbit_key_pub(v, q)).collect();
                let om: HashSet<Vec<u32>> = mid.survivors.iter().map(|v| canonical_orbit_key_pub(v, q)).collect();
                assert_eq!(om, ob, "dom_mid orbit mismatch n={n} p={p} steps={steps:?} ext={use_ext} ord={ord}");
                if n == 8 && p == 43 && steps == [2, 3] {
                    let tight_key = canonical_orbit_key_pub(&[1, 2, 3, 4, 5, 6, 7, 8], q);
                    assert!(om.contains(&tight_key), "tight orbit (1..8) dropped on 8 43 2,3!");
                }
            }
        }
    }

    #[test]
    fn test_dom3_orbit_equivalence() {
        use std::collections::HashSet;
        let cases: &[(usize, u32, &[u32], bool)] = &[
            (7, 31, &[3], true),
            (7, 37, &[2, 3], true),
            (7, 31, &[3, 7], true),
            (8, 41, &[3, 5], true),
            (8, 43, &[2, 3], true),
            (8, 43, &[2, 3], false),
            (8, 43, &[3, 2], true),
            (9, 47, &[2, 3], true),
            (9, 53, &[2, 3, 5], true),
            (10, 53, &[2, 3], true),
        ];
        for &(n, p, steps, use_ext) in cases {
            let ell: u32 = steps.iter().product();
            let q = ell * p;
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext,
                threads: 4,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            for &ord in &[0u32, 4u32] {
                let brute = solve_prime_with_full_opts(
                    &cfg,
                    SolverOpts {
                        orderly_lvl: Some(ord),
                        orderly_leaf: Some(ord >= 4),
                        wshift: Some(true),
                        dom_lift: Some(false),
                        dom_mid: Some(false),
                        dom3: Some(false),
                        sat_lift: Some(0),
                        sat_joint: Some(0),
                        ..SolverOpts::default()
                    },
                );
                let d3 = solve_prime_with_full_opts(
                    &cfg,
                    SolverOpts {
                        orderly_lvl: Some(ord),
                        orderly_leaf: Some(ord >= 4),
                        wshift: Some(true),
                        dom_lift: Some(true),
                        dom_mid: Some(true),
                        dom3: Some(true),
                        sat_lift: Some(0),
                        sat_joint: Some(0),
                        ..SolverOpts::default()
                    },
                );
                assert_eq!(d3.empty, brute.empty, "dom3 empty mismatch n={n} p={p} steps={steps:?} ext={use_ext} ord={ord}");
                let ob: HashSet<Vec<u32>> = brute.survivors.iter().map(|v| canonical_orbit_key_pub(v, q)).collect();
                let od: HashSet<Vec<u32>> = d3.survivors.iter().map(|v| canonical_orbit_key_pub(v, q)).collect();
                if od != ob {
                    let missing: Vec<_> = ob.difference(&od).collect();
                    let extra: Vec<_> = od.difference(&ob).collect();
                    for m in &missing {
                        if let Some(sv) = brute.survivors.iter().find(|v| &canonical_orbit_key_pub(v, q) == *m) {
                            let q_old = q / steps[steps.len() - 1];
                            let vp: Vec<u32> = sv.iter().map(|&x| x % q_old).collect();
                            eprintln!("MISSING orbit={m:?} raw_surv={sv:?} vp(mod {q_old})={vp:?}");
                            // Call dom_dfs_prime_lift directly on vp!
                            let ctx = ChainContext::new_with_opts(n, p, steps, use_ext, SolverOpts {
                                orderly_lvl: Some(ord), orderly_leaf: Some(ord >= 4), wshift: Some(true),
                                dom_lift: Some(true), dom_mid: Some(true), dom3: Some(true), sat_lift: Some(0),
                                ..SolverOpts::default()
                            });
                            let lvl = ctx.levels.last().unwrap();
                            let c = *steps.last().unwrap();
                            let mut st = LocalStats::default();
                            let stop = AtomicBool::new(false);
                            let res = dom_dfs_prime_lift(&ctx, steps.len() - 1, true, lvl, c, q_old, &vp, &mut st, &stop, 50_000, None, None, None);
                            eprintln!("  direct dom_dfs_prime_lift on vp: res={res:?} survs={:?}", st.survivors);
                            // Also call coord_rec (dom_lift=false) on vp!
                            let ctx_b = ChainContext::new_with_opts(n, p, steps, use_ext, SolverOpts {
                                orderly_lvl: Some(ord), orderly_leaf: Some(ord >= 4), wshift: Some(true),
                                dom_lift: Some(false), dom_mid: Some(false), dom3: Some(false), sat_lift: Some(0),
                                ..SolverOpts::default()
                            });
                            let mut st_b = LocalStats::default();
                            let mut vp_arr = [0u32; MAX_N];
                            vp_arr[..n].copy_from_slice(&vp);
                            let mut u_buf = [0u32; MAX_N];
                            let res_b = lift_step_search(&ctx_b, steps.len() - 1, &vp_arr, &mut u_buf, &mut st_b, &stop, 50_000, None);
                            eprintln!("  direct coord_rec on vp: res={res_b:?} survs={:?}", st_b.survivors);
                        }
                    }
                    panic!("dom3 orbit mismatch n={n} p={p} steps={steps:?} ext={use_ext} ord={ord}: brute={} d3={} missing={missing:?} extra={extra:?}", ob.len(), od.len());
                }
            }
        }
    }

    #[test]
    fn test_sat_joint_lift_exact_parity() {
        use std::collections::HashSet;
        let cases: &[(usize, u32, &[u32], bool, bool)] = &[
            (6, 23, &[5, 7], true, true),
            (6, 23, &[2, 3, 2], true, true),
            (6, 23, &[2, 2, 2, 3], true, false),
            (6, 29, &[2, 5, 7], true, true),
            (7, 31, &[3, 7], true, true),
            (7, 31, &[3, 7, 7], true, true),
            (7, 31, &[3, 7, 7], true, false),
            (7, 37, &[2, 2, 5], true, true),
            (7, 37, &[2, 2, 5, 7], true, true),
            (7, 37, &[3, 3, 7], true, true),
            (7, 37, &[2, 5, 7], false, true),
            (8, 43, &[2, 3], true, true),
            (8, 41, &[3, 5], true, true),
        ];
        for &(n, p, steps, use_ext, use_wshift) in cases {
            let ell: u32 = steps.iter().product();
            let q = ell * p;
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext,
                threads: 4,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            for &ord in &[0u32, 4u32] {
                let r_off = solve_prime_with_full_opts(
                    &cfg,
                    SolverOpts {
                        orderly_lvl: Some(ord),
                        orderly_leaf: Some(ord >= 4),
                        wshift: Some(use_wshift),
                        dom_lift: Some(true),
                        dom_mid: Some(true),
                        dom3: Some(true),
                        sat_lift: Some(0),
                        sat_joint: Some(0),
                        cascade_stages: Some(Vec::new()),
                        ..SolverOpts::default()
                    },
                );
                let r_dir = solve_prime_with_full_opts(
                    &cfg,
                    SolverOpts {
                        orderly_lvl: Some(ord),
                        orderly_leaf: Some(ord >= 4),
                        wshift: Some(use_wshift),
                        dom_lift: Some(true),
                        dom_mid: Some(true),
                        dom3: Some(true),
                        sat_lift: Some(0),
                        sat_joint: Some(2),
                        cascade_stages: Some(Vec::new()),
                        ..SolverOpts::default()
                    },
                );
                assert_eq!(
                    r_dir.empty, r_off.empty,
                    "sat_joint empty mismatch n={n} p={p} steps={steps:?} ext={use_ext} ws={use_wshift} ord={ord}"
                );
                assert_eq!(r_dir.level1_covers, r_off.level1_covers);
                assert_eq!(r_dir.l1_hash, r_off.l1_hash);
                let o_off: HashSet<Vec<u32>> = r_off.survivors.iter().map(|v| canonical_orbit_key_pub(v, q)).collect();
                let o_dir: HashSet<Vec<u32>> = r_dir.survivors.iter().map(|v| canonical_orbit_key_pub(v, q)).collect();
                assert_eq!(
                    o_dir, o_off,
                    "sat_joint orbit mismatch n={n} p={p} steps={steps:?} ext={use_ext} ws={use_wshift} ord={ord}: off={} dir={}",
                    o_off.len(),
                    o_dir.len()
                );
            }
        }
    }

    #[test]
    fn test_cascade_exact_parity() {
        use std::collections::HashSet;
        // Cases where all sub-levels divide ell_final (exact verdict, l1_hash, and orbit parity),
        // plus EMPTY cases where cascade closes at stage 0 without ever building final LevelTables!
        let cases: &[(usize, u32, &[u32], &str)] = &[
            (6, 23, &[2, 2, 5], "1;2,2,5"),
            (6, 23, &[2, 2, 5], "2,2;1;2,2,5"),
            (6, 29, &[2, 5, 7], "auto"),
            (7, 37, &[2, 2, 5, 7], "auto"),
            (8, 43, &[2, 3, 5], "auto"),
            (8, 43, &[2, 3, 5], "2,3;3,5;2,3,5"),
            (9, 53, &[2, 2, 5, 7], "2,2,5;2,2,7;5,7;2,2,5,7"),
        ];
        for &(n, p, steps, spec) in cases {
            let ell: u32 = steps.iter().product();
            let q = ell * p;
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
            for &ord in &[4u32, 0u32] {
                let direct = solve_prime_with_full_opts(
                    &cfg,
                    SolverOpts {
                        orderly_lvl: Some(ord),
                        orderly_leaf: Some(ord >= 4),
                        wshift: Some(true),
                        branch_mode: Some(4),
                        wgain_mode: Some(4),
                        dom_lift: Some(true),
                        dom_mid: Some(true),
                        dom3: Some(true),
                        sat_lift: Some(1),
                        sat_joint: Some(1),
                        cascade_stages: Some(Vec::new()),
                        ..SolverOpts::default()
                    },
                );
                let casc = solve_prime_with_full_opts(
                    &cfg,
                    SolverOpts {
                        orderly_lvl: Some(ord),
                        orderly_leaf: Some(ord >= 4),
                        wshift: Some(true),
                        branch_mode: Some(4),
                        wgain_mode: Some(4),
                        dom_lift: Some(true),
                        dom_mid: Some(true),
                        dom3: Some(true),
                        sat_lift: Some(1),
                        sat_joint: Some(1),
                        cascade_stages: Some(parse_cascade_spec(spec, steps)),
                        ..SolverOpts::default()
                    },
                );
                assert_eq!(casc.empty, direct.empty, "cascade empty mismatch n={n} p={p} steps={steps:?} spec={spec} ord={ord}");
                assert_eq!(casc.level1_covers, direct.level1_covers, "cascade l1_covers mismatch n={n} p={p} ord={ord}");
                assert_eq!(casc.l1_hash, direct.l1_hash, "cascade l1_hash mismatch n={n} p={p} ord={ord}");
                assert_eq!(casc.ell, direct.ell, "cascade reported ell mismatch n={n} p={p} ord={ord}");
                assert_eq!(casc.ell_fix, direct.ell_fix, "cascade reported ell_fix mismatch n={n} p={p} ord={ord}");
                let od: HashSet<Vec<u32>> = direct.survivors.iter().map(|v| canonical_orbit_key_pub(v, q)).collect();
                let oc: HashSet<Vec<u32>> = casc.survivors.iter().map(|v| canonical_orbit_key_pub(v, q)).collect();
                assert_eq!(oc, od, "cascade orbit mismatch n={n} p={p} steps={steps:?} spec={spec} ord={ord}");
            }
        }
    }

    #[test]
    fn test_coord_rec_intermediate_timeout() {
        // Build ChainContext BEFORE starting the timeout clock so setup time cannot cause flakiness
        // and we genuinely exercise `coord_rec`'s intermediate-step deadline polling.
        let ctx = ChainContext::new_with_opts(
            19,
            97,
            &[2, 5, 7],
            true,
            SolverOpts {
                orderly_lvl: Some(4),
                orderly_leaf: Some(true),
                wshift: Some(true),
                dom_lift: Some(true),
                dom_mid: Some(false),
                sat_lift: Some(0),
                sat_joint: Some(0),
                ..SolverOpts::default()
            },
        );
        // Standard tight vector (1..19) mod (2*97 = 194): survives step 0 (x2) and enters intermediate
        // step 1 (x5) via `coord_rec` (since `dom_mid = false`), which has 5^19 lifts to search.
        let mut parent = [0u32; MAX_N];
        for i in 0..19 {
            parent[i] = (i as u32) + 1;
        }
        let mut child_buf = [0u32; MAX_N];
        let mut stats = LocalStats::default();
        // Start with odd lift_checks to also exercise non-zero parity on polling.
        stats.lift_checks = 1;
        let stop = AtomicBool::new(false);
        let t0 = Instant::now();
        let deadline = Some(t0 + Duration::from_millis(120));
        let ok = lift_step_search(&ctx, 1, &parent, &mut child_buf, &mut stats, &stop, 1, deadline);
        let elapsed = t0.elapsed();
        assert!(!ok, "expected intermediate coord_rec lift to abort on deadline");
        assert!(stop.load(Ordering::Relaxed), "expected stop flag to be set on timeout");
        assert!(
            stats.lift_prunes > 10_000 || stats.lift_checks > 10_000,
            "expected coord_rec to actually execute lift work before timing out (prunes={}, checks={})",
            stats.lift_prunes,
            stats.lift_checks
        );
        assert!(
            elapsed < Duration::from_secs(2),
            "intermediate coord_rec timeout overran severely: {elapsed:?}"
        );
    }

    #[test]
    fn test_dualinh_full_prime_equivalence() {
        struct DualEnvGuard;
        impl Drop for DualEnvGuard {
            fn drop(&mut self) {
                DIFIX.store(1, Ordering::Relaxed);
                DISG.store(0, Ordering::Relaxed);
                DISGREM.store(8, Ordering::Relaxed);
            }
        }
        let _guard = DualEnvGuard;

        // 1. EMPTY full prime (k=12 p=157) with both O4 and O0
        let cfg1 = SolveConfig {
            n: 11,
            p: 157,
            steps: vec![2, 2, 3],
            use_ext: true,
            threads: 4,
            max_survivors: 1000,
            timeout: None,
            split_depth: 2,
        };
        for &ord in &[4u32, 0u32] {
            let o_base = solve_prime_with_full_opts(
                &cfg1,
                SolverOpts {
                    orderly_lvl: Some(ord),
                    orderly_leaf: Some(ord >= 4),
                    wshift: Some(true),
                    dualinh: Some(usize::MAX),
                    ..SolverOpts::default()
                },
            );
            let di = solve_prime_with_full_opts(
                &cfg1,
                SolverOpts {
                    orderly_lvl: Some(ord),
                    orderly_leaf: Some(ord >= 4),
                    wshift: Some(true),
                    dualinh: Some(7),
                    ..SolverOpts::default()
                },
            );
            assert_eq!(di.empty, o_base.empty);
            assert_eq!(di.level1_covers, o_base.level1_covers);
            assert!(di.cover_nodes < o_base.cover_nodes);
        }

        // 2. SURVIVOR full prime (k=13 p=167, 2,2,2,2) — verify sorted survivor sets match for
        //    DI8 (DIFIX=1), DI8 (DIFIX=2), and DI8 + optional DISG=100 (DISGREM=6)!
        let cfg2 = SolveConfig {
            n: 12,
            p: 167,
            steps: vec![2, 2, 2, 2],
            use_ext: true,
            threads: 4,
            max_survivors: 1000,
            timeout: None,
            split_depth: 2,
        };
        let o4_2 = solve_prime_with_full_opts(
            &cfg2,
            SolverOpts {
                orderly_lvl: Some(4),
                orderly_leaf: Some(true),
                wshift: Some(true),
                dualinh: Some(usize::MAX),
                ..SolverOpts::default()
            },
        );
        let mut s_o4: Vec<Vec<u32>> = o4_2.survivors.iter().map(|v| { let mut x = v.clone(); x.sort_unstable(); x }).collect();
        s_o4.sort_unstable();

        for &(label, difix, disg, disgrem) in &[
            ("DI8+FIX1", 1usize, 0usize, 8usize),
            ("DI8+FIX2", 2usize, 0usize, 8usize),
            ("DI8+SG100", 1usize, 100usize, 6usize),
        ] {
            DIFIX.store(difix, Ordering::Relaxed);
            DISG.store(disg, Ordering::Relaxed);
            DISGREM.store(disgrem, Ordering::Relaxed);
            let di_2 = solve_prime_with_full_opts(
                &cfg2,
                SolverOpts {
                    orderly_lvl: Some(4),
                    orderly_leaf: Some(true),
                    wshift: Some(true),
                    dualinh: Some(8),
                    ..SolverOpts::default()
                },
            );
            assert_eq!(di_2.empty, o4_2.empty, "{label} empty mismatch");
            assert_eq!(di_2.level1_covers, o4_2.level1_covers, "{label} l1_covers mismatch");
            let mut s_di: Vec<Vec<u32>> = di_2.survivors.iter().map(|v| { let mut x = v.clone(); x.sort_unstable(); x }).collect();
            s_di.sort_unstable();
            assert_eq!(s_di, s_o4, "{label} sorted survivors mismatch on n=12 p=167");
        }
    }

    #[test]
    fn test_sat_lift_budget_handoff_and_timeout() {
        // 1. Exercise BOTH rollback paths in `dispatch_final_dom_or_sat_with_budgets` with `max_surv > 1`:
        //    (a) dom hits tiny budget -> truncates survivors -> SAT finishes exact survivor set;
        //    (b) dom hits tiny budget -> SAT hits tiny conflict_budget=1 -> truncates survivors -> unbudgeted dom finishes exact survivor set.
        let ctx = ChainContext::new_with_opts(
            7,
            37,
            &[2, 5, 7],
            false,
            SolverOpts {
                orderly_lvl: Some(0),
                wshift: Some(true),
                dom_lift: Some(true),
                dom_mid: Some(true),
                sat_lift: Some(1),
                ..SolverOpts::default()
            },
        );
        // Tight parent (1..7) mod (2*5*37 = 370) has surviving ×7 lifts when use_ext = false.
        let step_idx = 2;
        let q_old = ctx.levels[step_idx].q;
        let lvl = &ctx.levels[step_idx + 1];
        let v_parent: Vec<u32> = (1..=7).collect();

        // Reference: unbudgeted dom
        let mut st_ref = LocalStats::default();
        let stop_ref = AtomicBool::new(false);
        let r_ref = dom_dfs_prime_lift(&ctx, step_idx, true, lvl, 7, q_old, &v_parent, &mut st_ref, &stop_ref, 50_000, None, None, None);
        assert!(matches!(r_ref, Ok(true)), "expected unbudgeted dom to finish");
        assert!(!st_ref.survivors.is_empty(), "expected at least one survivor on (1..7) x7");
        let mut ref_survs = st_ref.survivors.clone();
        ref_survs.sort_unstable();

        // Path (a): dom(5) -> SAT(1_000_000)
        let mut st_a = LocalStats::default();
        let stop_a = AtomicBool::new(false);
        assert!(dispatch_final_dom_or_sat_with_budgets(
            &ctx, step_idx, lvl, 7, q_old, &v_parent, &mut st_a, &stop_a, 50_000, None, 5, 1_000_000
        ));
        let mut a_survs = st_a.survivors.clone();
        a_survs.sort_unstable();
        assert_eq!(a_survs, ref_survs, "dom->sat rollback survivor mismatch");

        // Path (b): dom(5) -> SAT(1) -> unbudgeted dom (BudgetExceeded rollback)
        let mut st_b = LocalStats::default();
        let stop_b = AtomicBool::new(false);
        assert!(dispatch_final_dom_or_sat_with_budgets(
            &ctx, step_idx, lvl, 7, q_old, &v_parent, &mut st_b, &stop_b, 50_000, None, 5, 1
        ));
        let mut b_survs = st_b.survivors.clone();
        b_survs.sort_unstable();
        assert_eq!(b_survs, ref_survs, "dom->sat->dom BudgetExceeded rollback survivor mismatch");

        // 2. Verify `sat_prime_lift` honors pre-expired deadline promptly (returns Stopped, not FoundStop/Continue).
        let stop_dl = AtomicBool::new(false);
        let mut st_dl = LocalStats::default();
        let past_dl = Some(Instant::now() - Duration::from_millis(1));
        let (out_dl, _) = run_sat_final_lift(&ctx, lvl, 7, q_old, &v_parent, &mut st_dl, &stop_dl, 50_000, past_dl, 1_000_000);
        assert_eq!(out_dl, crate::sat_lift::SatLiftOutcome::Stopped);
        assert!(stop_dl.load(Ordering::Relaxed));
    }

    #[test]
    fn test_sat_lift_exact_matches_dom() {
        let cases: &[(usize, u32, &[u32], bool)] = &[
            (6, 23, &[5, 7], true),
            (6, 29, &[2, 5, 7], true),
            (7, 31, &[5, 7], true),
            (7, 31, &[5, 7], false),
            (7, 37, &[2, 5, 7], true),
            (7, 37, &[2, 5, 7], false),
            (7, 37, &[2, 2, 5, 7], true),
            (8, 41, &[5, 7], true),
        ];
        for &(n, p, steps, use_ext) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext,
                threads: 4,
                max_survivors: 50_000,
                timeout: None,
                split_depth: 2,
            };
            let dom = solve_prime_with_full_opts(
                &cfg,
                SolverOpts {
                    orderly_lvl: Some(4),
                    orderly_leaf: Some(true),
                    wshift: Some(true),
                    dom_lift: Some(true),
                    dom_mid: Some(true),
                    sat_lift: Some(0),
                    sat_joint: Some(0),
                    ..SolverOpts::default()
                },
            );
            for &sat_mode in &[1usize, 2usize] {
                let sat = solve_prime_with_full_opts(
                    &cfg,
                    SolverOpts {
                        orderly_lvl: Some(4),
                        orderly_leaf: Some(true),
                        wshift: Some(true),
                        dom_lift: Some(true),
                        dom_mid: Some(true),
                        sat_lift: Some(sat_mode),
                        sat_joint: Some(0),
                        ..SolverOpts::default()
                    },
                );
                assert_eq!(sat.empty, dom.empty, "sat_lift={sat_mode} empty mismatch n={n} p={p} steps={steps:?} ext={use_ext}");
                let mut vd = dom.survivors.clone();
                let mut vs = sat.survivors.clone();
                vd.sort_unstable();
                vs.sort_unstable();
                assert_eq!(vs, vd, "sat_lift={sat_mode} survivor mismatch n={n} p={p} steps={steps:?} ext={use_ext}");
            }
        }
    }

    #[test]
    fn test_threads_for_cpu_util_scaling_and_headroom() {
        // 20-core Intel Core Ultra 7 265K target fleet machines
        assert_eq!(threads_for_cpu_util(20, 0), 1);
        assert_eq!(threads_for_cpu_util(20, 50), 10);
        assert_eq!(threads_for_cpu_util(20, 80), 16);
        assert_eq!(threads_for_cpu_util(20, 85), 17);
        assert_eq!(threads_for_cpu_util(20, 90), 18);
        assert_eq!(threads_for_cpu_util(20, 99), 19);
        assert_eq!(threads_for_cpu_util(20, 100), 20);
        assert_eq!(threads_for_cpu_util(20, 150), 20);

        // Other core counts: <100% always leaves at least 1 core free when cores > 1
        assert_eq!(threads_for_cpu_util(16, 85), 14);
        assert_eq!(threads_for_cpu_util(12, 85), 10);
        assert_eq!(threads_for_cpu_util(8, 85), 7);
        assert_eq!(threads_for_cpu_util(4, 85), 3);
        assert_eq!(threads_for_cpu_util(2, 85), 1);
        assert_eq!(threads_for_cpu_util(2, 99), 1);
        assert_eq!(threads_for_cpu_util(2, 100), 2);
        assert_eq!(threads_for_cpu_util(1, 85), 1);
        assert_eq!(threads_for_cpu_util(0, 85), 1);
    }

    #[test]
    fn test_gpu_duty_pacer_accuracy_and_windows_tick_compensation() {
        // 100% utilization never sleeps
        let mut p100 = GpuDutyPacer::new(100);
        let t0 = Instant::now();
        p100.record_busy_at(Duration::from_millis(200), t0);
        assert_eq!(p100.compute_sleep_ns_at(t0), 0);

        // Simulate 100 batches of 50ms each with coarse 15.625ms Windows sleep ticks
        let tick_ns: u64 = 15_625_000;
        for &target_pct in &[85usize, 80, 90, 50] {
            let mut pacer = GpuDutyPacer::new(target_pct);
            let mut now = Instant::now();
            for _ in 0..100 {
                let sleep_ns = pacer.compute_sleep_ns_at(now);
                if sleep_ns > 0 {
                    // Round up to next Windows 15.625ms timer tick
                    let actual_ns = ((sleep_ns + tick_ns - 1) / tick_ns) * tick_ns;
                    now += Duration::from_nanos(actual_ns);
                    pacer.record_slept(Duration::from_nanos(actual_ns));
                    pacer.last_busy_end = Some(now);
                }
                let batch = Duration::from_millis(50);
                now += batch;
                pacer.record_busy_at(batch, now);
            }
            let denom = (pacer.total_busy_ns + pacer.total_sleep_ns) as f64;
            let achieved_pct = 100.0 * (pacer.total_busy_ns as f64) / denom;
            assert!(
                (achieved_pct - target_pct as f64).abs() < 2.0,
                "pacer target={target_pct}% achieved={achieved_pct:.2}%"
            );
        }

        // Natural idle gap reduces positive debt to 0 without banking negative credit,
        // including across repeated zero-sleep checks (e.g., skip_launch / waiting for frontier).
        let mut p85 = GpuDutyPacer::new(85);
        let base = Instant::now();
        p85.record_busy_at(Duration::from_millis(100), base); // owes ~17.65ms (< 20ms min sleep)
        assert_eq!(p85.compute_sleep_ns_at(base + Duration::from_millis(1)), 0);
        assert!(p85.idle_debt_ns > 0);
        assert_eq!(p85.compute_sleep_ns_at(base + Duration::from_millis(500)), 0);
        assert_eq!(p85.idle_debt_ns, 0, "natural idle after zero-sleep check must still clear debt");

        // Low utilization (5%) with 150ms batches stays accurate without premature debt capping
        let mut p5 = GpuDutyPacer::new(5);
        let mut now5 = Instant::now();
        for _ in 0..20 {
            let sleep_ns = p5.compute_sleep_ns_at(now5);
            if sleep_ns > 0 {
                let actual_ns = ((sleep_ns + tick_ns - 1) / tick_ns) * tick_ns;
                now5 += Duration::from_nanos(actual_ns);
                p5.record_slept(Duration::from_nanos(actual_ns));
                p5.last_busy_end = Some(now5);
            }
            let batch = Duration::from_millis(150);
            now5 += batch;
            p5.record_busy_at(batch, now5);
        }
        let achieved5 = 100.0 * (p5.total_busy_ns as f64) / ((p5.total_busy_ns + p5.total_sleep_ns) as f64);
        assert!(
            (achieved5 - 5.0).abs() < 1.0,
            "pacer target=5% achieved={achieved5:.2}%"
        );

        // Interruptible pacing exits promptly when stop is set or frontier is empty
        let mut p50 = GpuDutyPacer::new(50);
        p50.record_busy_at(Duration::from_millis(200), Instant::now());
        let stop = AtomicBool::new(true);
        let flen = AtomicUsize::new(100);
        let t_before = Instant::now();
        p50.pace_before_launch(&stop, None, &flen);
        assert!(t_before.elapsed() < Duration::from_millis(100));

        let mut p50_empty = GpuDutyPacer::new(50);
        p50_empty.record_busy_at(Duration::from_millis(200), Instant::now());
        let stop2 = AtomicBool::new(false);
        let flen0 = AtomicUsize::new(0);
        let t_before2 = Instant::now();
        p50_empty.pace_before_launch(&stop2, None, &flen0);
        assert!(t_before2.elapsed() < Duration::from_millis(100));

        // Double-buffered burst-and-drain pacing accuracy at 50%, 85%, 90%, 95%
        for &target_pct in &[50usize, 85, 90, 95] {
            let mut pacer = GpuDutyPacer::new(target_pct);
            let mut now = Instant::now();
            let mut in_fl = 0usize;
            let mut busy_mark: Option<Instant> = None;
            for _ in 0..200 {
                // Launch loop (fill up to 2 slots unless wants_idle_pause)
                while in_fl < 2 {
                    if pacer.wants_idle_pause() {
                        if in_fl > 0 {
                            break;
                        }
                        let sleep_ns = pacer.compute_sleep_ns_at(now);
                        if sleep_ns > 0 {
                            let actual_ns = ((sleep_ns + tick_ns - 1) / tick_ns) * tick_ns;
                            now += Duration::from_nanos(actual_ns);
                            pacer.record_slept(Duration::from_nanos(actual_ns));
                            pacer.last_busy_end = Some(now);
                        }
                    }
                    if in_fl == 0 {
                        pacer.credit_natural_idle(now);
                        busy_mark = Some(now);
                    }
                    in_fl += 1;
                }
                // Collect one slot (25ms GPU slice)
                now += Duration::from_millis(25);
                in_fl -= 1;
                let bm = busy_mark.unwrap();
                pacer.record_busy_at(now.saturating_duration_since(bm), now);
                busy_mark = if in_fl > 0 { Some(now) } else { None };
            }
            let achieved = 100.0 * (pacer.total_busy_ns as f64)
                / ((pacer.total_busy_ns + pacer.total_sleep_ns) as f64);
            assert!(
                (achieved - target_pct as f64).abs() < 2.0,
                "double-buffer pacer target={target_pct}% achieved={achieved:.2}%"
            );
        }
    }

    #[test]
    fn test_gpu_util_and_cpu_steal_equivalence() {
        let probe_ct = CoverTables::new(7, 43);
        let gpu_available = match crate::metal_gpu::MetalDfsContext::new(&probe_ct) {
            Ok(_) => true,
            Err(err)
                if err.contains("MTLCreateSystemDefaultDevice")
                    || err.contains("requires macOS (Metal) or --features cuda") =>
            {
                false
            }
            Err(err) => panic!("GPU init failed unexpectedly: {err}"),
        };

        let cfg = SolveConfig {
            n: 8,
            p: 53,
            steps: vec![2],
            use_ext: true,
            threads: 4,
            max_survivors: 5000,
            timeout: None,
            split_depth: 2,
        };
        let cpu_ref = solve_prime_with_full_opts(
            &cfg,
            SolverOpts {
                orderly_lvl: Some(4),
                orderly_leaf: Some(true),
                wshift: Some(true),
                branch_mode: Some(4),
                wgain_mode: Some(4),
                wgain_rounds: Some(9),
                wgain_min_rem: Some(2),
                wgain_pattab: Some(2),
                gpu_mode: Some(0),
                ..SolverOpts::default()
            },
        );

        // gpu_util = 0 must cleanly disable GPU even when gpu_mode = 1
        let disabled = solve_prime_with_full_opts(
            &cfg,
            SolverOpts {
                orderly_lvl: Some(4),
                orderly_leaf: Some(true),
                wshift: Some(true),
                branch_mode: Some(4),
                wgain_mode: Some(4),
                wgain_rounds: Some(9),
                wgain_min_rem: Some(2),
                wgain_pattab: Some(2),
                gpu_mode: Some(1),
                gpu_util: Some(0),
                ..SolverOpts::default()
            },
        );
        assert_eq!(disabled.gpu_batches, 0);
        assert_eq!(disabled.gpu_util, 0);
        assert_eq!(disabled.empty, cpu_ref.empty);
        assert_eq!(disabled.level1_covers, cpu_ref.level1_covers);
        assert_eq!(disabled.survivors.len(), cpu_ref.survivors.len());

        if !gpu_available {
            return;
        }

        for &(gutil, steal) in &[(100usize, 1usize), (85, 1), (50, 1), (85, 0)] {
            let st = solve_prime_with_full_opts(
                &cfg,
                SolverOpts {
                    orderly_lvl: Some(4),
                    orderly_leaf: Some(true),
                    wshift: Some(true),
                    branch_mode: Some(4),
                    wgain_mode: Some(4),
                    wgain_rounds: Some(9),
                    wgain_min_rem: Some(2),
                    wgain_pattab: Some(2),
                    gpu_mode: Some(1),
                    gpu_rem: Some(5),
                    gpu_cpu_steal: Some(steal),
                    gpu_util: Some(gutil),
                    ..SolverOpts::default()
                },
            );
            assert_eq!(st.gpu_util, gutil, "reported gpu_util mismatch");
            assert_eq!(st.empty, cpu_ref.empty, "empty mismatch gutil={gutil} steal={steal}");
            assert_eq!(
                st.level1_covers, cpu_ref.level1_covers,
                "l1 mismatch gutil={gutil} steal={steal}"
            );
            assert_eq!(
                st.survivors.len(),
                cpu_ref.survivors.len(),
                "survivor count mismatch gutil={gutil} steal={steal}"
            );
        }
    }

    #[test]
    fn test_gpu_o4_o5_fast_and_simd_parity() {
        let probe_ct = CoverTables::new(7, 43);
        let gpu_available = match crate::metal_gpu::MetalDfsContext::new(&probe_ct) {
            Ok(_) => true,
            Err(err)
                if err.contains("MTLCreateSystemDefaultDevice")
                    || err.contains("requires macOS (Metal) or --features cuda") =>
            {
                false
            }
            Err(err) => panic!("GPU init failed unexpectedly: {err}"),
        };
        if !gpu_available {
            return;
        }

        let cases: &[(usize, u32, &[u32], usize, usize)] = &[
            (8, 53, &[2], 5, 2),
            (11, 199, &[2, 2], 7, 3),
        ];
        for &(n, p, steps, gpu_rem, split_depth) in cases {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.to_vec(),
                use_ext: true,
                threads: 4,
                max_survivors: 5000,
                timeout: None,
                split_depth,
            };
            for ord in [4u32, 5u32] {
                let cpu_ref = solve_prime_with_full_opts(
                    &cfg,
                    SolverOpts {
                        orderly_lvl: Some(ord),
                        orderly_leaf: Some(true),
                        wshift: Some(true),
                        branch_mode: Some(4),
                        wgain_mode: Some(4),
                        wgain_rounds: Some(9),
                        wgain_min_rem: Some(2),
                        wgain_pattab: Some(2),
                        gpu_mode: Some(0),
                        ..SolverOpts::default()
                    },
                );
                let mut ref_survs = cpu_ref.survivors.clone();
                for s in &mut ref_survs {
                    s.sort_unstable();
                }
                ref_survs.sort_unstable();

                // Test both cover_dfs_fast (default flags with O4+O5) and cover_dfs_simd (bit 8 in fast_forbid)
                for &(label, gflags) in &[
                    ("fast_o4_o5", 11_265_221u32),
                    ("simd_o4_o5", 11_265_221u32 | 8u32),
                ] {
                    let st = solve_prime_with_full_opts(
                        &cfg,
                        SolverOpts {
                            orderly_lvl: Some(ord),
                            orderly_leaf: Some(true),
                            wshift: Some(true),
                            branch_mode: Some(4),
                            wgain_mode: Some(4),
                            wgain_rounds: Some(9),
                            wgain_min_rem: Some(2),
                            wgain_pattab: Some(2),
                            gpu_mode: Some(1),
                            gpu_rem: Some(gpu_rem),
                            gpu_cpu_steal: Some(0),
                            gpu_util: Some(100),
                            gpu_flags: Some(gflags),
                            ..SolverOpts::default()
                        },
                    );
                    assert!(
                        st.gpu_batches > 0,
                        "{label} n={n} p={p} ord={ord}: expected GPU batches > 0"
                    );
                    assert_eq!(
                        st.empty, cpu_ref.empty,
                        "{label} empty mismatch n={n} p={p} ord={ord}"
                    );
                    assert_eq!(
                        st.level1_covers, cpu_ref.level1_covers,
                        "{label} l1_covers mismatch n={n} p={p} ord={ord}"
                    );
                    assert_eq!(
                        st.l1_hash, cpu_ref.l1_hash,
                        "{label} l1_hash mismatch n={n} p={p} ord={ord}"
                    );
                    let mut got_survs = st.survivors.clone();
                    for s in &mut got_survs {
                        s.sort_unstable();
                    }
                    got_survs.sort_unstable();
                    assert_eq!(
                        got_survs, ref_survs,
                        "{label} survivor mismatch n={n} p={p} ord={ord}"
                    );
                }
            }
        }
    }

    #[test]
    fn test_inb_prod_and_composite_orderly_parity() {
        let sum_vq = |v: &[u32], q: u32| -> u32 {
            v.iter()
                .map(|&x| {
                    let mut t = x;
                    let mut c = 0u32;
                    while t > 0 && t % q == 0 {
                        t /= q;
                        c += 1;
                    }
                    c
                })
                .sum()
        };

        // 1. Cube gate k=12 (n=11), p=125=5^3, steps=[2,2,3]:
        //    Coordinatewise (inb_prod=false) finds v_5 >= 3 survivors; inb_prod=true rejects
        //    all v_5 >= 3 tuples so every survivor has sum v_5 < 3.
        let cfg_125 = SolveConfig {
            n: 11,
            p: 125,
            steps: vec![2, 2, 3],
            use_ext: true,
            threads: 4,
            max_survivors: 5,
            timeout: None,
            split_depth: 2,
        };
        let st_coord = solve_prime_with_full_opts(
            &cfg_125,
            SolverOpts {
                orderly_lvl: Some(4),
                orderly_leaf: Some(true),
                inb_prod: Some(false),
                gpu_mode: Some(0),
                ..SolverOpts::default()
            },
        );
        assert!(!st_coord.empty && !st_coord.survivors.is_empty());
        assert!(
            st_coord.survivors.iter().any(|s| sum_vq(s, 5) >= 3),
            "k=12 p=125 without inb_prod should produce v_5>=3 survivors"
        );

        let st_inb = solve_prime_with_full_opts(
            &cfg_125,
            SolverOpts {
                orderly_lvl: Some(4),
                orderly_leaf: Some(true),
                inb_prod: Some(true),
                gpu_mode: Some(0),
                ..SolverOpts::default()
            },
        );
        for s in &st_inb.survivors {
            assert!(
                sum_vq(s, 5) < 3,
                "inb_prod=true must reject all tuples with sum v_5 >= 3 (got {:?})",
                s
            );
        }

        let ref_opts = |ord: u32, leaf: bool, inb: bool| SolverOpts {
            orderly_lvl: Some(ord),
            orderly_leaf: Some(leaf),
            inb_prod: Some(inb),
            wgain_mode: Some(0),
            hw_mode: Some(0),
            clique_mode: Some(0),
            branch_mode: Some(0),
            unit_prop: Some(false),
            dualinh: Some(usize::MAX),
            irred: Some(false),
            nogood: Some(false),
            dom3: Some(false),
            sat_joint: Some(0),
            gpu_mode: Some(0),
            ..SolverOpts::default()
        };
        let fast_opts = |ord: u32, leaf: bool, inb: bool, gpu: usize| SolverOpts {
            orderly_lvl: Some(ord),
            orderly_leaf: Some(leaf),
            inb_prod: Some(inb),
            wgain_mode: Some(4),
            hw_mode: Some(2),
            clique_mode: Some(2),
            branch_mode: Some(4),
            gpu_mode: Some(gpu),
            ..SolverOpts::default()
        };

        // 2. Bit-for-bit EMPTY parity on k=12 p=121=11^2 [2,2,3] across ref-cpu, fast-cpu,
        //    ord=0/4/5, and inb_prod=false/true.
        let cfg_121 = SolveConfig {
            n: 11,
            p: 121,
            steps: vec![2, 2, 3],
            use_ext: true,
            threads: 4,
            max_survivors: 1,
            timeout: None,
            split_depth: 2,
        };
        let st_ord0_ref = solve_prime_with_full_opts(&cfg_121, ref_opts(0, false, false));
        assert!(st_ord0_ref.empty, "k=12 p=121 must close EMPTY");
        for inb in [false, true] {
            for ord in [4u32, 5u32] {
                let r = solve_prime_with_full_opts(&cfg_121, ref_opts(ord, true, inb));
                let f = solve_prime_with_full_opts(&cfg_121, fast_opts(ord, true, inb, 0));
                assert!(r.empty, "k=12 p=121 ord={ord} inb={inb} must close EMPTY");
                assert_eq!(r.level1_covers, f.level1_covers, "k=12 p=121 ord={ord} inb={inb} l1_covers mismatch");
                assert_eq!(r.l1_hash, f.l1_hash, "k=12 p=121 ord={ord} inb={inb} l1_hash mismatch");
                assert!(
                    r.level1_covers * 5 < st_ord0_ref.level1_covers,
                    "composite orderly ord={ord} should greatly reduce L1 covers vs ord=0"
                );
            }
        }

        // 3. Composite prime-power orderly unit-orbit parity on SURVIVOR & inb_prod cases:
        //    p = 25 = 5^2 (n=6, steps=[2]) and p = 49 = 7^2 (n=7, steps=[2,2])
        for &(n, p, steps_slice, inb) in &[
            (6usize, 25u32, &[2u32][..], false),
            (6usize, 25u32, &[2u32][..], true),
            (7usize, 49u32, &[2u32, 2][..], true),
        ] {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps_slice.to_vec(),
                use_ext: true,
                threads: 2,
                max_survivors: 5000,
                timeout: None,
                split_depth: 2,
            };
            let base = solve_prime_with_full_opts(&cfg, ref_opts(0, false, inb));
            for ord in [1u32, 3, 4, 5] {
                for leaf in [false, true] {
                    let r = solve_prime_with_full_opts(&cfg, ref_opts(ord, leaf, inb));
                    let f = solve_prime_with_full_opts(&cfg, fast_opts(ord, leaf, inb, 0));
                    assert_eq!(r.empty, base.empty, "empty mismatch n={n} p={p} inb={inb} ord={ord} leaf={leaf}");
                    assert_eq!(r.empty, f.empty);
                    if leaf {
                        assert_eq!(r.level1_covers, f.level1_covers, "l1_covers mismatch n={n} p={p} inb={inb} ord={ord} leaf={leaf}");
                        assert_eq!(r.l1_hash, f.l1_hash, "l1_hash mismatch n={n} p={p} inb={inb} ord={ord} leaf={leaf}");
                    }
                }
            }
        }
    }

    #[test]
    fn test_sat_joint_auto_heuristic_parity() {
        // Single odd prime with 2^3 prefix ([2,2,2,3]): SJ=1 must NOT escalate and must match SJ=0 exactly.
        let cfg = SolveConfig {
            n: 8,
            p: 43,
            steps: vec![2, 2, 2, 3],
            use_ext: true,
            threads: 2,
            max_survivors: 500,
            timeout: None,
            split_depth: 2,
        };
        let s0 = solve_prime_with_full_opts(
            &cfg,
            SolverOpts {
                orderly_lvl: Some(4),
                orderly_leaf: Some(true),
                sat_joint: Some(0),
                gpu_mode: Some(0),
                ..SolverOpts::default()
            },
        );
        let s1 = solve_prime_with_full_opts(
            &cfg,
            SolverOpts {
                orderly_lvl: Some(4),
                orderly_leaf: Some(true),
                sat_joint: Some(1),
                gpu_mode: Some(0),
                ..SolverOpts::default()
            },
        );
        assert_eq!(s0.empty, s1.empty);
        assert_eq!(s0.level1_covers, s1.level1_covers);
        assert_eq!(s0.l1_hash, s1.l1_hash);
        assert_eq!(s0.lift_checks, s1.lift_checks);
    }

    #[test]
    fn test_timeout_reports_timeout_with_partial_survivors() {
        // k=12 p=125 [2,2,3] without inb_prod has many v_5>=3 survivors; with max_survivors=100_000
        // and a 15ms timeout, the tree cannot finish and MUST report timed_out=true (never SURVIVOR).
        let cfg = SolveConfig {
            n: 11,
            p: 125,
            steps: vec![2, 2, 3],
            use_ext: true,
            threads: 1,
            max_survivors: 100_000,
            timeout: Some(Duration::from_millis(60)),
            split_depth: 2,
        };
        let st = solve_prime_with_full_opts(
            &cfg,
            SolverOpts {
                orderly_lvl: Some(0),
                orderly_leaf: Some(false),
                inb_prod: Some(false),
                wgain_mode: Some(0),
                gpu_mode: Some(0),
                ..SolverOpts::default()
            },
        );
        assert!(st.timed_out, "partial timed-out traversal must set timed_out=true");
        assert!(!st.empty, "timed-out traversal must never set empty=true");
        assert!(
            !st.survivors.is_empty(),
            "test setup expects >=1 partial survivor collected before timeout"
        );
    }

    #[test]
    fn test_tight_q0_and_k20_concrete_q_tables() {
        // k = 18..21 exact thresholds matching CompositeTightQ0.lean & ConcreteQCertsK20.lean
        assert_eq!(default_tight_q0(17), 336);
        assert_eq!(default_tight_q0(18), 325);
        assert_eq!(default_tight_q0(19), 1901);
        assert_eq!(default_tight_q0(20), 457);

        // k = 19 (n = 18): sharp threshold Q0 = 325 (324 open, 325/331/337 closed)
        assert!(!is_tight_orbit_closed_mod_q(18, 163, 163, None));
        assert!(!is_tight_orbit_closed_mod_q(18, 163, 324, None));
        assert!(is_tight_orbit_closed_mod_q(18, 163, 326, None));
        assert!(is_tight_orbit_closed_mod_q(18, 331, 331, None));
        assert!(is_tight_orbit_closed_mod_q(18, 337, 337, None));

        // k = 21 (n = 20): unconditional threshold Q0 = 457 (DyadicDoublingTwoStep.universalS21;
        // 456 negative control stays open, 457 / 2311 / 2624 closed)
        assert!(!is_tight_orbit_closed_mod_q(20, 41, 456, None));
        assert!(is_tight_orbit_closed_mod_q(20, 41, 457, None));
        assert!(is_tight_orbit_closed_mod_q(20, 41, 2311, None));
        assert!(is_tight_orbit_closed_mod_q(20, 41, 2624, None));

        // k = 20 (n = 19): pure-dyadic concrete-Q table + non-dyadic 3|L moduli + u19Base gate
        assert_eq!(k20_concrete_q0(23), 736);
        assert_eq!(k20_concrete_q0(29), 464);
        assert_eq!(k20_concrete_q0(31), 248);
        assert_eq!(k20_concrete_q0(41), 656);
        assert_eq!(k20_concrete_q0(43), 688);
        assert_eq!(k20_concrete_q0(127), 254);
        assert_eq!(k20_concrete_q0(257), 257);
        assert_eq!(k20_concrete_q0(331), 662);
        assert_eq!(k20_concrete_q0(337), 337);
        assert_eq!(k20_concrete_q0(743), 743);
        assert_eq!(k20_concrete_q0(1889), 1889);
        assert_eq!(tight_q_for_prime(19, 127, None), 254);
        assert_eq!(tight_q_for_prime(19, 127, Some(1901)), 1901);

        // Divisibility lifting closes both pure-dyadic and ConcreteQCertsK20 3|L multiples
        assert!(is_tight_orbit_closed_mod_q(19, 127, 254, None));
        assert!(is_tight_orbit_closed_mod_q(19, 127, 508, None));
        assert!(!is_tight_orbit_closed_mod_q(19, 127, 127, None));
        assert!(is_tight_orbit_closed_mod_q(19, 29, 464, None));
        assert!(is_tight_orbit_closed_mod_q(19, 29, 696, None));
        assert!(is_tight_orbit_closed_mod_q(19, 337, 337, None));

        // u19Base must stay gated strictly at 743 | q or q >= 2081
        assert!(!is_u19_tight_closed_mod_q(307, None));
        assert!(!is_u19_tight_closed_mod_q(1901, None));
        assert!(!is_u19_tight_closed_mod_q(2080, None));
        assert!(is_u19_tight_closed_mod_q(743, None));
        assert!(is_u19_tight_closed_mod_q(1486, None));
        assert!(is_u19_tight_closed_mod_q(2081, None));

        // Explicit q0 override works and default tight_kill=false preserves existing behavior
        let cfg = SolveConfig {
            n: 11,
            p: 163,
            steps: vec![2],
            use_ext: true,
            threads: 2,
            max_survivors: 1_000_000,
            timeout: None,
            split_depth: 2,
        };
        let st_default = solve_prime_with_full_opts(
            &cfg,
            SolverOpts {
                orderly_lvl: Some(4),
                orderly_leaf: Some(true),
                wgain_mode: Some(4),
                gpu_mode: Some(0),
                tight_kill: Some(false),
                ..SolverOpts::default()
            },
        );
        let st_kill = solve_prime_with_full_opts(
            &cfg,
            SolverOpts {
                orderly_lvl: Some(4),
                orderly_leaf: Some(true),
                wgain_mode: Some(4),
                gpu_mode: Some(0),
                tight_kill: Some(true),
                tight_q0: None, // n=11 -> Q0 = 11*12+1 = 133 <= 163, so tight orbit closes immediately
                ..SolverOpts::default()
            },
        );
        assert_eq!(st_default.level1_covers, st_kill.level1_covers);
        assert_eq!(st_default.l1_hash, st_kill.l1_hash);
        let q_final = 2 * 163u64;
        let def_tight = st_default
            .survivors
            .iter()
            .filter(|v| is_tight_lift_mod_q(v, q_final))
            .count();
        let kill_tight = st_kill
            .survivors
            .iter()
            .filter(|v| is_tight_lift_mod_q(v, q_final))
            .count();
        assert!(def_tight > 0, "default mode must retain tight-orbit survivors on k=12 p=163 [2]");
        assert_eq!(kill_tight, 0, "tight_kill=true must eliminate all tight-orbit survivors at p=163 >= Q0(11)=133");
        assert!(
            st_kill.survivors.len() + def_tight <= st_default.survivors.len(),
            "tight_kill=true must preserve non-tight behavior while dropping tight lifts"
        );
    }

    #[test]
    fn test_even_pow2_cover_tables_orderly_and_gpu_parity() {
        use std::collections::BTreeSet;

        // 1. CoverTables geometry for even 2^e (including nw < cov_nw boundaries at 128, 256, 512):
        //    half = p/2, midpoint time t = p/2 (index half - 1) covered iff v is even (including v = p/2),
        //    and v = p/2 is self-conjugate & fixed by every odd unit u in (Z/2^e Z)^*.
        for &(p, exp_half, exp_nw, exp_cov_nw) in &[
            (32u32, 16usize, 1usize, 1usize),
            (64, 32, 1, 1),
            (128, 64, 1, 2),
            (256, 128, 2, 3),
            (512, 256, 4, 5),
        ] {
            let ct = CoverTables::new(11, p);
            assert_eq!(ct.half, exp_half);
            assert_eq!(ct.nw, exp_nw);
            assert_eq!(ct.cov_nw, exp_cov_nw);
            let mid_t = exp_half - 1;
            let expected_mid_cov: Vec<u16> = (2..=exp_half).step_by(2).map(|v| v as u16).collect();
            assert_eq!(
                ct.coverers[mid_t], expected_mid_cov,
                "midpoint t=p/2 for p={p} must be covered iff v is even"
            );
            for v in 1..=exp_half {
                assert_eq!(
                    ct.masks[v].test(mid_t),
                    v % 2 == 0,
                    "masks[{v}] midpoint bit wrong for p={p}"
                );
            }
            for u in (1..p).step_by(2) {
                assert_eq!(
                    fold_mod(u as u64 * exp_half as u64, p as u64),
                    exp_half,
                    "self-conjugate v=p/2 must be fixed by odd unit u={u} mod {p}"
                );
            }
        }

        let sum_v2 = |v: &[u32]| -> u32 {
            v.iter().map(|&x| x.trailing_zeros()).sum()
        };

        let ref_opts = |ord: u32, leaf: bool, inb: bool| SolverOpts {
            orderly_lvl: Some(ord),
            orderly_leaf: Some(leaf),
            inb_prod: Some(inb),
            wgain_mode: Some(0),
            hw_mode: Some(0),
            clique_mode: Some(0),
            branch_mode: Some(0),
            unit_prop: Some(false),
            dualinh: Some(usize::MAX),
            irred: Some(false),
            nogood: Some(false),
            dom3: Some(false),
            sat_joint: Some(0),
            gpu_mode: Some(0),
            ..SolverOpts::default()
        };
        let fast_opts = |ord: u32, leaf: bool, inb: bool, gpu: usize, gpu_rem: Option<usize>| SolverOpts {
            orderly_lvl: Some(ord),
            orderly_leaf: Some(leaf),
            inb_prod: Some(inb),
            wgain_mode: Some(4),
            hw_mode: Some(2),
            clique_mode: Some(2),
            branch_mode: Some(4),
            gpu_mode: Some(gpu),
            gpu_rem,
            ..SolverOpts::default()
        };

        // 2. Full-tree survivor orbit-set + verdict + bit-exact l1_hash parity (ref-cpu, fast-cpu, GPU)
        //    across p = 32 (2^5), p = 64 (2^6), p = 128 (2^7) for ord=0 vs ord=5.
        for &(n, p, e, steps_slice, inb, g_rem) in &[
            (6usize, 32u32, 5u32, &[2u32][..], false, 3usize),
            (6, 32, 5, &[2][..], true, 3),
            (8, 64, 6, &[2, 2][..], true, 4),
            (9, 128, 7, &[2][..], true, 4),
        ] {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps_slice.to_vec(),
                use_ext: true,
                threads: 4,
                max_survivors: 20_000,
                timeout: None,
                split_depth: 2,
            };
            let q_fin: u32 = p * steps_slice.iter().copied().product::<u32>();

            // ord=0: ref-cpu vs fast-cpu vs GPU bit-exact l1_hash & l1_covers
            let r0 = solve_prime_with_full_opts(&cfg, ref_opts(0, false, inb));
            let f0 = solve_prime_with_full_opts(&cfg, fast_opts(0, false, inb, 0, None));
            assert_eq!(r0.empty, f0.empty, "ord=0 empty mismatch n={n} p={p} inb={inb}");
            assert_eq!(r0.level1_covers, f0.level1_covers, "ord=0 l1_covers mismatch n={n} p={p} inb={inb}");
            assert_eq!(r0.l1_hash, f0.l1_hash, "ord=0 l1_hash mismatch n={n} p={p} inb={inb}");
            #[cfg(any(target_os = "macos", feature = "cuda"))]
            {
                let g0 = solve_prime_with_full_opts(&cfg, fast_opts(0, false, inb, 1, Some(g_rem)));
                assert_eq!(r0.empty, g0.empty, "ord=0 GPU empty mismatch n={n} p={p} inb={inb}");
                assert_eq!(r0.level1_covers, g0.level1_covers, "ord=0 GPU l1_covers mismatch n={n} p={p} inb={inb}");
                assert_eq!(r0.l1_hash, g0.l1_hash, "ord=0 GPU l1_hash mismatch n={n} p={p} inb={inb}");
            }

            // ord=5: ref-cpu vs fast-cpu vs GPU bit-exact l1_hash & l1_covers
            let r5 = solve_prime_with_full_opts(&cfg, ref_opts(5, true, inb));
            let f5 = solve_prime_with_full_opts(&cfg, fast_opts(5, true, inb, 0, None));
            assert_eq!(r5.empty, r0.empty, "ord=5 vs ord=0 empty mismatch n={n} p={p} inb={inb}");
            assert_eq!(r5.empty, f5.empty, "ord=5 fast empty mismatch n={n} p={p} inb={inb}");
            assert_eq!(r5.level1_covers, f5.level1_covers, "ord=5 fast l1_covers mismatch n={n} p={p} inb={inb}");
            assert_eq!(r5.l1_hash, f5.l1_hash, "ord=5 fast l1_hash mismatch n={n} p={p} inb={inb}");
            #[cfg(any(target_os = "macos", feature = "cuda"))]
            {
                let g5 = solve_prime_with_full_opts(&cfg, fast_opts(5, true, inb, 1, Some(g_rem)));
                assert_eq!(r5.empty, g5.empty, "ord=5 GPU empty mismatch n={n} p={p} inb={inb}");
                assert_eq!(r5.level1_covers, g5.level1_covers, "ord=5 GPU l1_covers mismatch n={n} p={p} inb={inb}");
                assert_eq!(r5.l1_hash, g5.l1_hash, "ord=5 GPU l1_hash mismatch n={n} p={p} inb={inb}");
                assert!(g5.gpu_items > 0, "expected GPU dispatch on n={n} p={p} gpu_rem={g_rem}");
            }

            if inb {
                for s in &r5.survivors {
                    assert!(
                        sum_v2(s) < e,
                        "inb_prod=true must reject sum v_2 >= {e} for p={p}, got {:?}",
                        s
                    );
                }
            }

            // Exact survivor orbit-set equality between ord=0 and ord=5 (when neither hit max_survivors)
            if r0.survivors.len() < cfg.max_survivors && r5.survivors.len() < cfg.max_survivors {
                let orbs0: BTreeSet<Vec<u32>> = r0
                    .survivors
                    .iter()
                    .map(|s| canonical_orbit_key(s, q_fin))
                    .collect();
                let orbs5: BTreeSet<Vec<u32>> = r5
                    .survivors
                    .iter()
                    .map(|s| canonical_orbit_key(s, q_fin))
                    .collect();
                assert_eq!(
                    orbs0, orbs5,
                    "survivor orbit-set mismatch between ord=0 and ord=5 for n={n} p={p} inb={inb}"
                );
            }
        }

        // 3. EMPTY closure + bit-exact CPU/GPU parity on p = 128 (2^7) and p = 256 (2^8) at k = 12 (n = 11):
        for &(p, g_rem) in &[(128u32, 5usize), (256u32, 5usize)] {
            let cfg = SolveConfig {
                n: 11,
                p,
                steps: vec![2, 2, 3],
                use_ext: true,
                threads: 4,
                max_survivors: 1,
                timeout: None,
                split_depth: 2,
            };
            let f5 = solve_prime_with_full_opts(&cfg, fast_opts(5, true, true, 0, None));
            assert!(f5.empty, "k=12 p={p} [2,2,3] --inb-prod must close EMPTY");
            // Verify ord=4 agrees on l1_covers and EMPTY
            let f4 = solve_prime_with_full_opts(&cfg, fast_opts(4, true, true, 0, None));
            assert!(f4.empty, "k=12 p={p} ord=4 must close EMPTY");
            assert_eq!(f4.level1_covers, f5.level1_covers, "k=12 p={p} ord=4 vs ord=5 l1_covers mismatch");
            // Verify ref-cpu matches fast-cpu bit-exactly on p=128 (and on a shard of p=256)
            if p == 128 {
                let r5 = solve_prime_with_full_opts(&cfg, ref_opts(5, true, true));
                assert!(r5.empty);
                assert_eq!(r5.level1_covers, f5.level1_covers, "k=12 p=128 ref vs fast l1_covers mismatch");
                assert_eq!(r5.l1_hash, f5.l1_hash, "k=12 p=128 ref vs fast l1_hash mismatch");
            } else {
                let mut ref_sh = ref_opts(5, true, true);
                ref_sh.shard = Some((0, 32));
                let mut fast_sh = fast_opts(5, true, true, 0, None);
                fast_sh.shard = Some((0, 32));
                let rs = solve_prime_with_full_opts(&cfg, ref_sh);
                let fs = solve_prime_with_full_opts(&cfg, fast_sh);
                assert_eq!(rs.empty, fs.empty);
                assert_eq!(rs.level1_covers, fs.level1_covers, "k=12 p=256 shard 0/32 ref vs fast l1_covers mismatch");
                assert_eq!(rs.l1_hash, fs.l1_hash, "k=12 p=256 shard 0/32 ref vs fast l1_hash mismatch");
            }
            #[cfg(any(target_os = "macos", feature = "cuda"))]
            {
                let g5 = solve_prime_with_full_opts(&cfg, fast_opts(5, true, true, 1, Some(g_rem)));
                assert!(g5.empty, "k=12 p={p} GPU must close EMPTY");
                assert_eq!(f5.level1_covers, g5.level1_covers, "k=12 p={p} CPU vs GPU l1_covers mismatch");
                assert_eq!(f5.l1_hash, g5.l1_hash, "k=12 p={p} CPU vs GPU l1_hash mismatch");
                assert!(g5.gpu_items > 0, "expected GPU dispatch on k=12 p={p}");
            }
        }
    }

    #[test]
    fn test_sat_prime_lift_divisible_parity() {
        // 1. Direct parity between sat_prime_lift_divisible (sat_lift=2) and pure coord_rec (sat_lift=0)
        //    on divisible prime-power steps (including c|q_old for c=3,5,7 and tiny k where thresh >= q_old).
        for &(n, p, ref steps, max_s, ord_lvl) in &[
            (5usize, 27u32, vec![3u32], 50_000usize, 0u32),     // 3 | 27 (surv orbit parity)
            (5, 25, vec![5], 50_000, 0),                        // 5 | 25 (surv orbit parity)
            (5, 49, vec![7], 50_000, 0),                        // 7 | 49 (k=6 < c=7 => thresh >= q_old fallback!)
            (6, 25, vec![2, 5], 50_000, 0),                     // 5 | 50 (surv orbit parity)
            (7, 27, vec![2, 3], 50_000, 0),                     // 3 | 54 (surv orbit parity)
            (11, 125, vec![2, 2, 3, 5], 1, 4),                  // k=12, 5^3=125, 5 | 1500 (EMPTY)
            (11, 243, vec![2, 2, 3], 1, 4),                     // k=12, 3^5=243, 3 | 972 (EMPTY)
        ] {
            let cfg = SolveConfig {
                n,
                p,
                steps: steps.clone(),
                use_ext: true,
                threads: 4,
                max_survivors: max_s,
                timeout: None,
                split_depth: 2,
            };
            let q_fin: u32 = p * steps.iter().copied().product::<u32>();
            let mut opts0 = SolverOpts::default();
            opts0.gpu_mode = Some(0);
            opts0.orderly_lvl = Some(ord_lvl);
            opts0.orderly_leaf = Some(ord_lvl > 0);
            opts0.inb_prod = Some(ord_lvl > 0);
            opts0.wgain_mode = Some(if ord_lvl > 0 { 4 } else { 0 });
            opts0.sat_lift = Some(0);
            opts0.sat_joint = Some(0);
            opts0.wshift = Some(true);

            let mut opts2 = opts0.clone();
            opts2.sat_lift = Some(2);

            let r0 = solve_prime_with_full_opts(&cfg, opts0);
            let r2 = solve_prime_with_full_opts(&cfg, opts2);
            eprintln!(
                "div-sat parity n={n} p={p} steps={steps:?}: empty={} l1={} r0_ms={:.1} r2_ms={:.1} surv0={} surv2={}",
                r2.empty,
                r2.level1_covers,
                r0.elapsed.as_secs_f64() * 1e3,
                r2.elapsed.as_secs_f64() * 1e3,
                r0.survivors.len(),
                r2.survivors.len()
            );
            assert_eq!(r0.empty, r2.empty, "EMPTY mismatch for n={n} p={p} steps={steps:?}");
            assert_eq!(r0.level1_covers, r2.level1_covers, "l1_covers mismatch n={n} p={p}");
            assert_eq!(r0.l1_hash, r2.l1_hash, "l1_hash mismatch n={n} p={p}");
            if r0.survivors.len() < cfg.max_survivors && r2.survivors.len() < cfg.max_survivors {
                let exact_orbit_key = |v: &[u32], q: u32| -> Vec<u32> {
                    let q64 = q as u64;
                    let mut best: Option<Vec<u32>> = None;
                    for s in 1..q {
                        if crate::math::gcd(s, q) != 1 {
                            continue;
                        }
                        let s64 = s as u64;
                        let mut cand: Vec<u32> = v
                            .iter()
                            .map(|&x| {
                                let y = ((x as u64) * s64 % q64) as u32;
                                y.min(q - y)
                            })
                            .collect();
                        cand.sort_unstable();
                        if best.as_ref().is_none_or(|b| cand < *b) {
                            best = Some(cand);
                        }
                    }
                    best.unwrap()
                };
                let orbs0: std::collections::BTreeSet<Vec<u32>> = r0.survivors.iter().map(|s| exact_orbit_key(s, q_fin)).collect();
                let orbs2: std::collections::BTreeSet<Vec<u32>> = r2.survivors.iter().map(|s| exact_orbit_key(s, q_fin)).collect();
                assert_eq!(orbs0, orbs2, "survivor orbit mismatch for n={n} p={p} steps={steps:?}");
            }
        }

        // 2. Direct test on the actual k=18, p=625 shard-93 factor-18 survivor (mod 11250 -> 56250):
        //    must close UNSAT (Continue) in milliseconds via sat_prime_lift_divisible!
        let v_parent: [u32; 17] = [
            5626, 4500, 10126, 2587, 10913, 5287, 3376, 6413, 1913, 7537, 7087, 8213, 787, 3374,
            1463, 10124, 6251,
        ];
        let lvl = LevelTables::new(17, 90, 625);
        let stop = AtomicBool::new(false);
        let t0 = Instant::now();
        let (outcome, checked, conflicts) = crate::sat_lift::sat_prime_lift_divisible(
            17,
            &lvl,
            5,
            11250,
            &v_parent,
            false,
            true,
            true,
            1_000_000,
            &stop,
            None,
            |_u, _| Ok(false),
        );
        eprintln!(
            "k18 p=625 shard-93 single f18 survivor: outcome={outcome:?} checked={checked} conflicts={conflicts} wall={:.2}ms",
            t0.elapsed().as_secs_f64() * 1e3
        );
        assert_eq!(
            outcome,
            crate::sat_lift::SatLiftOutcome::Continue,
            "k=18 p=625 shard-93 factor-18 survivor must close UNSAT at Q=56250"
        );
    }
}
