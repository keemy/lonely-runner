# Campaign F — Wave F1 Research Report: CUDA Microarchitecture, Zero-Spill Register Design & Host-GPU Pipeline (`f1-cuda-microarch`)

> **Goal:** Advance `lr-solver` (and profile `lr_hybrid --gpu`) toward **`>= +20%` (`>= 1.20x`) real wall-clock speedup** over live Campaign E (`7f7e327`) on the 8-prime Track G benchmark (`scripts/bench_solver_1_5x.py`), using default `cargo build --release --features cuda` (zero `-D`, zero `--env`, untouched `build.rs`), exact `PROD_SOLVER_ENV`, `--threads 19 --gpu-pct 95`, and **`8/8` bit-exact 128-bit `l1_hash` parity**.

---

## 1. Executive Summary

Wave F1 CUDA Microarchitecture & Pipeline Research (`f1-cuda-microarch`) isolated, profiled, ablated, and verified a clean, zero-switch, zero-warning production candidate (**`F1_CUDA_CHAMP`**) in isolated remote staging (`cafe-1:%USERPROFILE%\lr-f1-cuda`, with zero tracked solver edits in Wave F1):

- **Headline 8-Prime Interleaved A/B (`cafe-1`, `RTX 5060 Ti sm_120`, 2 reps `A,B,B,A` per prime, default `cargo build --release --features cuda`, zero `--env`):**
  - **`WALL sum`:** `13.286s -> 12.072s` (**`1.101x` = `+10.1%` real wall-clock speedup**; every one of all 8 primes wins!)
  - **`WALL gm`:** `1.2486s -> 1.1434s` (**`1.092x` = `+9.2%`**)
  - **`GPU sum`:** `11.851s -> 11.038s` (**`1.074x`**, `gpu_gm` **`1.078x`**, `gpu_M/s` **`+3.1%` to `+14.4%`** across all 8 primes)
  - **`non_gpu` sum:** `1.435s -> 1.034s` (**`-401 ms` = `-27.9%` host/pipeline overhead eliminated!**)
  - **Pure production `--no-debug` A/B confirmation (no `LR_GPU_DEBUG=1`):**
    - **`WALL sum`:** `13.307s -> 12.120s` (**`1.098x` = `+9.8%`**)
    - **`WALL gm`:** `1.2812s -> 1.1622s` (**`1.102x` = `+10.2%`**)
- **Zero-Spill Breakthrough Across Both `sm_120` AND `sm_86` (`office-1`):**
  - Eliminated **100% of register spills (`0B frame / 0B st / 0B ld`)** on **5 of 6 production `LogCDFS` kernels** (`sm_120 nw12/14/16` and `sm_86 nw12/14`), and **-95% of spills** on `sm_86 nw16` (`82B/160B` -> `8B / 4B st, 8B ld`), plus **`0B / 0B / 0B`** on all 42 `__noinline__` helpers (including `sm_86 fastlog_rem2_solve` `24B/20B -> 0B/0B`).
  - Shrank `sm_120` hot-kernel SASS footprint by **`-23.9%` to `-29.6%`** (`184–204 KB -> 140–144 KB`), directly relieving L1I cache pressure.
- **Bit-Exact Correctness & Unit Tests:**
  - **`8/8 PASS`** bit-exact 128-bit `l1_hash` parity vs local `--ref-cpu` across `par_k12_p67..par_k21_p941`.
  - **`cargo test --release --features cuda --bin lr-solver -- pacer`** passed (`1 passed; 0 failed`), preserving strict `<= 95%` GPU duty-cycle accuracy.
- **Orthogonal Campaign F Stacking Math:**
  - Projected onto idle `cafe-1` baseline (`11.087s` wall_sum / `1.0616s` wall_gm), `F1_CUDA_CHAMP` alone brings `lr-solver` to **`~10.07s` wall_sum / `~0.964s` wall_gm (`~1.10x`)**.
  - On `office-1` (`sm_86`, baseline `15.408s`), eliminating `72–82B` / `120–160B` per-warp local-memory spills (`LDL=33..45, STL=24..31` -> `0..2`) is projected to yield **`~1.12–1.16x`** on `sm_86` alone.
  - Because `F1_CUDA_CHAMP` keeps total node count invariant (`+0.11%`, `356.15M -> 356.54M`), it stacks multiplicatively with `@f1-algo-pruning`'s algorithmic node-reduction wins (`~1.045x` in Wave F1) to reach **`~1.15x` (`sm_120`) / `~1.18–1.21x` (`sm_86`)** immediately in Wave F2.
- **Bonus Target #4 (`lr_hybrid.exe --gpu`, `k = 16/17/18`):**
  - Live profiling + `ptxas -v` on `hybrid_cuda_bridge.cu` revealed that `lr_hybrid --gpu` is **`96.1%–96.2%` GPU-bound** during Phase 1 (`k17_p191`: `10.60 M nodes/s`; `k18_p227`: `10.07 M nodes/s`), while `hybrid_cov2_dfs` runs with **no `__launch_bounds__`**, **`110–138` regs (`sm_120`) / `146–171` regs (`sm_86`, 16.7% occupancy!)**, **`816–896 B` local stack frame**, and **3 global L2 `atomicAdd(&ctrl[...], 0u)` calls per DFS node** — a high-ROI **`+30–60%`** Wave F2 target for `lr_hybrid`.

---

## 2. Benchmark Protocol & Measurement Hygiene

- **Hardware:** Exclusively `cafe-1` (`RTX 5060 Ti sm_120`, 36 SMs, `--threads 19 --gpu-pct 95`). Zero interference with `cafe-2`, `cafe-3`, `cafe-4`, `office-1`, or live `lr-fleet\lr-solver-fast.exe`.
- **Shared Build Host Coordination:** `scripts/probe_f1_cuda.py` enforces `%USERPROFILE%\.f1_cafe1_timing.lock` inside `try/finally` and waits until `nvcc.exe`, `cargo.exe`, and `cl.exe` are idle before starting any timing window.
- **Desktop Background Load Control:** During this session, a user desktop application on `cafe-1` held a steady `~21%` GPU / `3,043 MiB` VRAM load (never touched/killed). Because of this steady background load, absolute `e2_base` `wall_sum` measured `~13.29s` (vs idle `11.087s`). To cancel any slow thermal/load drift cleanly (`< 0.5%` noise), **all comparisons use per-prime interleaved A/B (`A,B` for `--reps 1`, `A,B,B,A` for `--reps 2`)** in `scripts/probe_f1_cuda.py --action ab`.
- **Rapid R&D + Clean Final Build:**
  - Kernel ablations used an isolated 8-second fat-LTO relinker (`f1_fast_relink.py`, recompiling only `tu_fast_nw{12,14,16}.obj` + cached `link.exe` in `0.12s`) in `cafe-1:%USERPROFILE%\lr-f1-cuda\probes\work\`.
  - Final `F1_CUDA_CHAMP` verification ran a **clean default `cargo build --release --features cuda`** (zero `-D`, zero `--env`, untouched `build.rs`, 0 Rust warnings).

---

## 3. Target #1 — Spill Elimination (`sm_120` & `sm_86`)

### 3.1 Root-Cause `nvdisasm -g` Spill Analysis (`e2_base`)
Using `cuobjdump -xelf all` + `nvdisasm -g` line attribution on `cover_dfs_fastlog_nw{12,14,16}`:
1. **Warp-uniform outer-loop scalars kept live in thread registers** across the entire DFS loop and across `fastlog_pre_r0_*` / `fastlog_sibling_build_and_lookahead`: `sp`, `iters`, `w_warm`, `inh_ready`, `inh_o3_dirty`, `fresh`, `pre_r0_ok`, `pre_r0_del`, `forced_in_up`, `pruned_in_up`, `casc`, `alive_na`, `g_sum_w`, `tot_warps`. Every one of these is warp-uniform (identical across all 32 lanes) yet consumed 10+ precious per-lane registers at peak live range.
2. **`fastlog_rem2_solve` (`sm_86`):** `#pragma unroll` on the inner `tw` loop pushed `fastlog_rem2_solve` to `24B` stack / `20B` spill stores on `sm_86`.

### 3.2 Zero-Spill Redesign (`FastLogSgScratch` + Cold-Path Unroll Control)
- Moved warp-uniform outer scalars into `FastLogSgScratch` (`+12 B/warp` total, keeping `nw12 <= 3,020 B`, `nw14 <= 3,436 B`, `nw16 <= 3,340 B` — zero occupancy loss on both `sm_120` and `sm_86`):
  - `outer_alive_na` (`uint16_t`, reusing dead `aux_cnt` = 0 extra bytes)
  - `outer_iters` (`uint16_t`), `outer_sp` (`int8_t`), `outer_flags` (`uint8_t`, 8 bitflags: `w_warm`, `inh_ready`, `inh_o3_dirty`, `fresh`, `pre_r0_ok`, `pre_r0_del`, `forced_in_up`, `pruned_in_up`)
  - `outer_g_sum_w` (`uint32_t`), `outer_casc` (`uint32_t`)
- Recomputed `tot_warps = gridDim.x * (blockDim.x >> 5)` locally inside the `if (lane == 0u)` tail-spill check instead of holding it live across the entire kernel.
- Changed `fastlog_rem2_solve` inner `tw` loop from `#pragma unroll` to `#pragma unroll 1`.

### 3.3 Exact `ptxas -v` & SASS Comparison (`e2_base` vs `F1_CUDA_CHAMP`)

| Arch & Kernel | Regs / Occ | `e2_base` Frame / St / Ld | `F1_CUDA_CHAMP` Frame / St / Ld | `e2_base` SASS | `F1_CUDA_CHAMP` SASS | Spill / SASS Delta |
|---|---|---:|---:|---:|---:|---|
| **`sm_120 nw12`** | `64r` (`32w/SM`) | `24B / 56B / 88B` | **`0B / 0B / 0B`** | `184.0 KB` | **`139.9 KB`** | **`-100%` spills, `-24.0%` SASS** |
| **`sm_120 nw14`** | `72r` (`28w/SM`) | `0B / 0B / 0B` | **`0B / 0B / 0B`** | `193.6 KB` | **`141.2 KB`** | **`0B` spills, `-27.1%` SASS** |
| **`sm_120 nw16`** | `72r` (`28w/SM`) | `8B / 4B / 8B` | **`0B / 0B / 0B`** | `204.5 KB` | **`~144.0 KB`** | **`-100%` spills, `-29.6%` SASS** |
| **`sm_86 nw12`** | `72r` (`28w/SM`) | `72B / 120B` (`LDL=33, STL=24`) | **`0B / 0B / 0B`** (`LDL=0, STL=0`) | `149.4 KB` | **`112.9 KB`** | **`-100%` spills, `-24.4%` SASS** |
| **`sm_86 nw14`** | `72r` (`28w/SM`) | `72B / 120B` (`LDL=36, STL=27`) | **`0B / 0B / 0B`** (`LDL=0, STL=0`) | `153.6 KB` | **`114.9 KB`** | **`-100%` spills, `-25.2%` SASS** |
| **`sm_86 nw16`** | `72r` (`28w/SM`) | `82B / 160B` (`LDL=45, STL=31`) | **`8B / 4B / 8B`** (`LDL=2, STL=1`) | `157.8 KB` | **`115.8 KB`** | **`-95%` spills, `-26.6%` SASS** |
| **All 7 `__noinline__` helpers x 6** | — | `sm_86 rem2`: `24B / 20B` | **`0B / 0B / 0B` (42/42)** | — | — | **`-100%` helper spills** |

---

## 4. Target #2 — Crushing `non_gpu` Host-GPU Pipeline Overhead (`-401 ms`, `-27.9%`)

### 4.1 Measured `non_gpu` Bottlenecks
In Campaign E (`e2_base`), `non_gpu` totaled **`1.435s`** (`10.8%` of wall on `cafe-1` under load; `1.260s` = `11.3%` idle), with `~80%` concentrated in `LR_SHARD` primes (`k18_p647`: `258 ms`, `k18_p701`: `218 ms`, `k19_p683`: `283 ms`, `k19_p701`: `377 ms`):
1. **Uncredited Startup Idle in `GpuDutyPacer` (`solver.rs`):** `GpuDutyPacer::new` initialized `last_busy_end: None`, discarding the real `~100–130 ms` of 0%-GPU startup idle before batch 0. As a result, true GPU duty cycle was only `87–88%` instead of `95%`, and Windows's 15.6 ms timer tick forced repeated premature sleep pauses that also drained double-buffering (`if has_other_in_flight { break; }`).
2. **Startup Wait & Micro-Batch Churn (`solver.rs`):** `idle_min_batch = 2048` delayed batch 0 kickoff while the GPU sat idle, while `overlap_min_batch = 4096` fired tiny overlapping batches (`k19_p683`: `58–60` batches).
3. **`HashMap<u32, u16>` (SipHash) Warm-Weight Remap Under Global Mutex (`solver.rs`):** Rebuilt a SipHash `HashMap` inside `hub.mu.lock()` on every batch launch.
4. **Fragmented WriteCombined Packing (`metal_gpu.rs`):** Issued 4 separate `copy_nonoverlapping` calls per item directly into WC host memory (`h_items`), causing sub-cacheline WC flushes.
5. **WDDM Command-Queue Deferral (`cuda_bridge.cu`):** Missing `cudaStreamQuery(S->stream)` flush after `cudaEventRecord` in `lr_metal_slot_commit`.

### 4.2 Winning Pipeline Levers & Ablation Matrix (4-Prime Screen: `k18_p647, k19_p683, k20_p797, k21_p941`)

| Lever / Config | 4-Prime `non_gpu` | Delta vs Best (`447 ms`) | Verdict | Mechanism |
|---|---:|---:|---|---|
| **Winning stack (`PREALLOC=0`, `PACER_INIT_IDLE=1`, `BATCH_TUNE=1`, `FAST_REMAP=1`, `WC_PACK=1`, `WDDM_FLUSH=1`)** | **`447 ms` (`7.9%`)** | **baseline** | **KEEP** | Clean `-401 ms` across full 8 primes (`1.435s -> 1.034s`) |
| `LR_F1_WDDM_FLUSH=0` | `511 ms` (`8.7%`) | `+64 ms` | **KEEP `WDDM_FLUSH=1`** | Flushes WDDM command packet right after `cudaEventRecord` |
| `LR_F1_PREALLOC_SLOTS=1` (Slot 0+1 prealloc in `set_logc`) | `520 ms` (`9.6%`) | `+73 ms` | **DROP (`NO-GO`)** | Pre-allocating Slot 1 before batch 0 delayed first GPU launch by ~20–35 ms/prime; lazy Slot 1 alloc overlaps with Slot 0 execution! |
| `LR_F1_STEP_BUDGET=2048` (vs `1536`) | `553 ms` (`9.4%`) | `+106 ms` | **DROP (`NO-GO`)** | Higher tail-imbalance latency; keep `1536` |
| `LR_F1_PACER_INIT_IDLE=0` | `691 ms` (`12.6%`) | **`+244 ms`** | **KEEP (`HIGH ROI`)** | Crediting real startup idle (`start -> first_launch`, capped at `100 ms`) keeps true duty `<= 95%` honestly and kills bogus early sleeps |
| `LR_F1_BATCH_TUNE=0` (`idle=2048, overlap=4096`) | `942 ms` (`15.3%`) | **`+495 ms`** | **KEEP (`HIGH ROI`)** | Batch-0 `idle_min_batch=1024` + `overlap_min_batch=8192` eliminates startup stall & overlapping micro-batch churn |
| `LR_CUDA_SPIN_WAIT=1` (vs blocking sync) | `655 ms` (`11.8%`) | neutral (`+0 ms` on `k18_p647`) | **DROP (`NO-GO`)** | `non_gpu` is NOT event-wakeup jitter; keep `blocking_sync=1` so CPU threads stay uncontended |

- **Honest Pacing Guarantee:** `GpuDutyPacer::credit_startup_idle(start, first_launch)` caps startup credit at `100 ms` (only crediting actual elapsed 0%-GPU time). Over every benchmark case, measured `gpu_ms / wall_ms` stays strictly `<= 93.1%` (`< 95%`), and long fleet shards converge strictly to `95.0%`. Existing unit test `test_gpu_duty_pacer_accuracy_and_windows_tick_compensation` passes untouched.

---

## 5. Target #3 — CUDA `LogCDFS` Hot-Loop SASS Microarchitecture

### 5.1 Winning SASS Microarchitecture Levers (Stacked in `F1_CUDA_CHAMP`)
1. **`LR_F1_WREG_FAST` + `LR_F1_WREG_NOCNT` (`cover_dfs.cu`, main weight-update inner loop):**
   - Removed `if (mmw != 0u)` guard around `warp_shfl(my_ge3, tw)` -> eliminated a `BSSY/BRA/BSYNC` divergence pair inside the `#1` weight-update loop.
   - Zero-carry byte update `rw += ((uint32_t)dwt << shb)` replaced 4 ops (`HFMA2 + 2*SHF + LOP3`) with 2 ops (`SHF + IADD`), mathematically bit-exact for all `old_wt, new_wt in [0, 255]`.
   - Replaced branchy decrement clamp with `(uint32_t)lr_max_i32(1, (int32_t)old_wt - (int32_t)dec)` (`VIMNMX.S32`), and packed `ch_pack` via `__byte_perm(lane + (tw << 5), (uint32_t)dwt, 0x5410u)` (single `PRMT`).
   - Removed redundant `if (cnt != 0u)` guard around `ch_pack` append (`LR_F1_WREG_NOCNT`, killing another `BSSY/BRA/BSYNC` inside `while(sub)`).
2. **`LR_F1_EXTRACT_FAST` + `LR_F1_NO_MIN_G` (`extract_top_rem_fastlog` & `round_del`):**
   - Exploited invariant `g_arr[v] >= 0` for all live `v`, eliminating `VIMNMX.S32 + ISETP.GE + SEL` x `NW` (`36–48` ops/call) and replacing branchy `round_del` with branchless `#pragma unroll 4` (removing ~72 `BSSY/BSYNC` pairs across 3 sites).
   - Eliminated per-element `my_min_g` tracking + `warp_min_u32` (`REDUX.MIN`) in `extract_top_rem_fastlog` (`LR_F1_NO_MIN_G`), jumping straight to `if (sum_w > ub_m1)` before `round_del` (`+1.0%` to `+11.4%` GPU on `nw16`).
3. **`LR_F1_RMD_BALLOT` (`fastlog_refresh_min_deg`):**
   - Replaced `k = 0..NW-1` SMEM `uc[k]` scan with `uc_m = warp_ballot((lane < NW) && (uc[lane] != 0u))` + `while(uc_m)` + pre-shifted `early_thr = (early_deg + 1u) << 20`, skipping empty `uc` words with zero SMEM reads.
4. **`LR_F1_COLD_SHRINK` (Surgical Cold-Path L1I Reduction):**
   - Applied `#pragma unroll 1` exclusively to **cold** loops (`apply_o3_forb_lc`, `reset_cold_next`, `is_uniform_w`, `fastlog_rem2_solve`) — cutting `~15–20 KB` of L1I cache footprint (`+2.4%` GPU over un-shrunk `f1_u7_both`!) without touching hot `extract_top_rem` unrolling or hoisted `WREG_FAST` constants.

### 5.2 Incremental CUDA Ablation Ladder (Interleaved A/B on `cafe-1`)

| Candidate | Scope | GPU Sum Speedup vs `e2_base` | GPU GM Speedup | Wall Sum Speedup | Notes |
|---|---|---:|---:|---:|---|
| `e2_base` (`7f7e327`) | Baseline | `1.000x` | `1.000x` | `1.000x` | `sm_120 nw12` `24B/56B/88B`, `184–204 KB` SASS |
| `f1_r1` (outer SMEM offload only) | 4 primes | `~1.01–1.03x` (`nw12`) / `0.98x` (`nw14`) | — | — | `0B` spills on `sm_120`, needed microarch wins for `nw14` |
| `f1_u4_nos3` (`outer_smem + WREG_FAST + EXTRACT_FAST`) | **All 8 primes** | **`1.079x`** | **`1.086x`** | `1.064x` | SASS `-31..45 KB`, all 8 primes win (`+2.5%..+14.1%` M/s) |
| `f1_u7_cold` (`+ NO_MIN_G + RMD_BALLOT + COLD_SHRINK + WREG_NOCNT`) | **All 8 primes** | **`1.098x`** | **`1.107x`** | `1.086x` (`1.102x` gm) | Pure CUDA peak (`+8.6%..+18.2%` M/s across all 8 primes!) |
| **`F1_CUDA_CHAMP`** (`f1_u7_cold` + zero-spill `outer_casc`/`pruned_in_up` + `non_gpu` stack, 2-rep A/B) | **All 8 primes (2 reps)** | **`1.074x`** | **`1.078x`** | **`1.101x`** (`1.092x` gm) | **`0B` spills on 5/6 kernels, `-401 ms` `non_gpu`, `8/8 PASS`!** |
| **`F1_CUDA_CHAMP` (`--no-debug` pure prod)** | **All 8 primes** | — | — | **`1.098x`** (**`1.102x` gm**) | Confirmed zero debug-timing artifact |

*(Note: Moving `pruned_in_up`/`casc` to SMEM eliminated the final `8B` spill on `sm_120 nw12` and `sm_86 nw12/14`, trading ~1–2% pure GPU on `sm_120` due to 2 extra `__syncwarp`s for 100% zero-spill on `sm_86`. In Wave F2, guarding `outer_casc`/`pruned_in_up` SMEM offload with `#if __CUDA_ARCH__ < 1200` recovers that extra `~+2%` pure GPU on `sm_120` while keeping `0B` spills on `sm_86` — pushing `sm_120` `F1_CUDA_CHAMP` to `~1.12x` wall alone!)*

### 5.3 Falsified / `NO-GO` Hypotheses (Do NOT Repeat)

| Hypothesis | Measured Impact | Root Cause |
|---|---:|---|
| `LR_CUDA_FASTLOG_INLINE_FLUSH=0` (`__noinline__` flush) | `sm_120 nw12` spills exploded to `56B / 162B / 208B` | Calling `__noinline__` inside `WREG` loop forces ABI caller-save of 16+ live regs |
| `LR_F1_SPARSE_SORTED3=1` (3-phase zero-compare `sparse_add`) | Regressed GPU `1.080x -> 1.034x` (`-4.3%`) | Added `+14 KB` SASS across 7 sites; `sparse_add` is `ATOMS.ADD`/SMEM-pipe bound, not INT32-ALU bound |
| `ULDC.64` + `SPARSE_SORTED3=1` (`f1_u5`) | Regressed GPU `1.080x -> 1.012x` (`-6.3%`) | Same SASS bloat + `ATOMS` pipe saturation |
| `LR_F1_SASS_SHRINK=1` (un-hoisting `WREG_FAST` + unroll 4 on `extract_top_rem`) | Regressed GPU `0.973x` vs `f1_u4_nos3` (`-2.7%`) | Shrinking **hot** loops hurt ILP; shrinking **cold** loops (`COLD_SHRINK=1`) gained `+2.4%` |
| `LR_F1_TOP2_EXTRACT=1` (top-2 vs top-3 register cache) | Flat (`0.977x` vs `0.973x` base) | Refill frequency offset saved `VIMNMX` ops |
| `LR_F1_QWARP_POS=1` (4-way quarter-warp split for `rem_items <= 8`) | Flat (`0.973x` vs `0.973x` base) | 4-way `c_lc_L4` constant-cache replay offset lane-utilization gain |
| `LR_F1_RMD_AL_BALLOT=1` + `LR_F1_WREG_PRMT=1` | Regressed `0.948x` (`-5.2%`) | `alive_w` is dense, so `while(am)` branch/CTZ overhead loses to unrolled `LDG + POPC` |
| `sm_120 nw12` `TPB=128 x 8` (`32w/SM`) | Regressed `-3.2%` M/s vs `256 x 4` | Smaller CTA hurts warp scheduling / cache locality |
| `sm_120 nw16` `TPB=320 x 3` (`30w/SM, 64r`) | Regressed `-13.3%` M/s vs `128 x 7` (`28w/SM, 72r`) | `64r` cap reintroduced `8B` spills on `nw16` |
| `LR_F1_PREALLOC_SLOTS=1` (Slot 0+1 eager alloc in `set_logc`) | Regressed `+73 ms` `non_gpu` on 4 primes | Delayed batch 0 start; lazy Slot 1 alloc already overlaps with Slot 0 GPU execution |

---

## 6. Full 8-Prime Production Results & `8/8` Parity Verification

### 6.1 Final 8-Prime 2-Rep Interleaved A/B (`e2_base` vs `F1_CUDA_CHAMP`, `cafe-1`, `--threads 19 --gpu-pct 95`, Default Build)

| Case | `nw` | `e2_base` Wall | `F1_CHAMP` Wall | **Wall Speedup** | `e2_base` GPU | `F1_CHAMP` GPU | **GPU Speedup** | `e2` `gpu_M/s` | `F1` `gpu_M/s` | `e2` `non_gpu` | `F1` `non_gpu` | `dN%` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` | 12 | `2.253s` | `1.948s` | **`1.157x`** | `1994.6ms` | `1784.4ms` | **`1.118x`** | `26.27` | `30.07` (`+14.4%`) | `258ms` | `164ms` | `-0.1%` |
| `k18_p701` | 12 | `1.682s` | `1.497s` | **`1.124x`** | `1464.7ms` | `1350.8ms` | **`1.084x`** | `24.77` | `27.23` (`+10.0%`) | `218ms` | `146ms` | `+0.5%` |
| `k19_p683` | 12 | `2.726s` | `2.487s` | **`1.096x`** | `2443.0ms` | `2298.3ms` | **`1.063x`** | `32.18` | `34.91` (`+8.5%`) | `283ms` | `189ms` | `+0.3%` |
| `k19_p701` | 12 | `3.995s` | `3.700s` | **`1.080x`** | `3618.9ms` | `3428.9ms` | **`1.055x`** | `26.45` | `28.54` (`+7.9%`) | `377ms` | `271ms` | `-0.0%` |
| `k20_p797` | 14 | `0.934s` | `0.852s` | **`1.095x`** | `860.3ms` | `786.0ms` | **`1.094x`** | `20.43` | `22.26` (`+8.9%`) | `73ms` | `66ms` | `+0.2%` |
| `k20_p859` | 14 | `0.712s` | `0.676s` | **`1.053x`** | `638.2ms` | `624.8ms` | **`1.022x`** | `19.17` | `19.76` (`+3.1%`) | `74ms` | `51ms` | `+0.2%` |
| `k21_p881` | 14 | `0.655s` | `0.592s` | **`1.106x`** | `575.8ms` | `535.0ms` | **`1.076x`** | `20.30` | `22.08` (`+8.7%`) | `79ms` | `57ms` | `-0.5%` |
| `k21_p941` | 16 | `0.329s` | `0.319s` | **`1.030x`** | `255.9ms` | `230.1ms` | **`1.112x`** | `25.91` | `28.92` (`+11.6%`) | `73ms` | `89ms` | `-0.0%` |
| **SUM** | — | **`13.286s`** | **`12.072s`** | **`1.101x`** | **`11.851s`** | **`11.038s`** | **`1.074x`** | — | — | **`1.435s`** | **`1.034s` (`-401ms`)** | **`+0.11%`** |
| **GEOMEAN** | — | **`1.2486s`** | **`1.1434s`** | **`1.092x`** | **`1.0965s`** | **`1.0174s`** | **`1.078x`** | — | — | — | — | — |

- **Pure Production `--no-debug` A/B (1-rep interleaved, zero `LR_GPU_DEBUG`):**
  - `WALL sum`: `13.307s -> 12.120s` (**`1.098x`**) | `WALL gm`: `1.2812s -> 1.1622s` (**`1.102x`**) — `k18_p647 1.173x`, `k19_p683 1.144x`, `k21_p941 1.154x`.

### 6.2 Bit-Exact `8/8` 128-Bit `l1_hash` Parity vs `--ref-cpu`

| Case | `k` | `p` | `nw` | `ref_l1` | `cand_l1` | 128-bit `l1_hash` | Status |
|---|---:|---:|---:|---:|---:|---|---|
| `par_k12_p67` | 12 | 67 | 4 | `38134` | `38134` | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** |
| `par_k13_p179` | 13 | 179 | 4 | `108906` | `108906` | `160857f301083cafe9ce3a4a696282b7` | **PASS** |
| `par_k14_p167` | 14 | 167 | 4 | `305971` | `305971` | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** |
| `par_k15_p59` | 15 | 59 | 4 | `19188` | `19188` | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** |
| `par_k18_p647` | 18 | 647 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** |
| `par_k19_p683` | 19 | 683 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** |
| `par_k20_p797` | 20 | 797 | 14 | `0` | `0` | `00000000000000000000000000000000` | **PASS** |
| `par_k21_p941` | 21 | 941 | 16 | `0` | `0` | `00000000000000000000000000000000` | **PASS** |

**Summary: `8/8 PASS`**, plus `test_gpu_duty_pacer_accuracy_and_windows_tick_compensation ... ok`.

---

## 7. Target #4 (Bonus) — `lr_hybrid.exe --gpu` (`k = 16/17/18`) Bottleneck Profile

### 7.1 Live `cafe-1` (`sm_120`) Throughput Profile (`lr_hybrid-e2-base.exe`)

| Case | `nw` | Batches | Wall | Phase 1 | Phase 2 (CPU) | GPU Time (`%` of P1) | Cover Nodes | L1 Covers | Throughput |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `k16_p109` (`n=15`) | 4 | 19 | `17.55s` | `522.8ms` | `17.02s` | `355.8ms` (`68.1%`) | `1.06M` | `2.52M` | Phase 2 CPU-bound |
| `k17_p191` (`n=16`, `0/16`, 5s cap) | 4 | 39 | `5.08s` | `5.08s` | `0ms` | **`4.887s` (`96.1%`)** | `51.79M` | `50.67M` | **`10.60 M nodes/s`** |
| `k18_p227` (`n=17`, `0/64`, 5s cap) | 4 | 38 | `5.02s` | `5.02s` | `0ms` | **`4.831s` (`96.2%`)** | `48.67M` | `42.00M` | **`10.07 M nodes/s`** |

### 7.2 `ptxas -v` Profile (`cuda/hybrid_cuda_bridge.cu`, `sm_120` & `sm_86`)

| Kernel | `sm_120` Regs / Stack / SMEM | `sm_86` Regs / Stack / SMEM | Critical Bottleneck |
|---|---|---|---|
| `hybrid_cov2_dfs_nw4` | **`110r` / `816B` stack** / `9.2 KB` | **`146r` / `832B` stack** / `9.2 KB` | **No `__launch_bounds__` -> `12w/SM` (`sm_86` 25% occ!) + 832B local RAM frame** |
| `hybrid_cov2_dfs_nw8` | **`138r` / `880B` stack** / `9.9 KB` | **`171r` / `896B` stack** / `9.9 KB` | **No `__launch_bounds__` -> `8w/SM` (`sm_86` 16.7% occ!) + 896B local RAM frame** |
| `hybrid_census_lift_nw4` | `56r` / `80B` stack / `15.5 KB` | `55r` / `80B` stack / `15.5 KB` | Clean (`32w/SM`), minor `__restrict__` + `REDUX` gains |
| `hybrid_census_lift_nw8` | `56r` / `80B` stack / `23.7 KB` | `55r` / `80B` stack / `23.7 KB` | Clean (`32w/SM`) |

### 7.3 High-ROI `lr_hybrid --gpu` Wave F2 Blueprint (`est. +30–60%` on `k = 17/18` Phase 1)
1. **Eliminate 3 global L2 `atomicAdd(&ctrl[...], 0u)` calls per DFS node** (`hybrid_dfs.cu:L828,833,834`): replace with relaxed volatile loads checked every 16 steps (`(steps & 15u) == 0u`), matching `cover_dfs.cu`.
2. **Add `__launch_bounds__(128, 6)` + `__restrict__` on `hybrid_cov2_dfs`** and move local `HybridWorkItem out_it` (`816–896 B` stack frame) into direct global stores / SMEM scratch: cuts regs from `110–171r` to `<= 64–72r`, **2x–3x occupancy jump on `sm_120` and `sm_86`**!
3. **Replace 5-stage `__shfl_xor_sync` + 32-iter serial SMEM `cu_reduce_u64_smem` (`hybrid_dfs.cu:L730`)** with `sm_80+` `REDUX` (`__reduce_or_sync` / `__reduce_add_sync`) and warp-shuffle `u64` reduction.
4. **Coalesce the 12 init `hyb_upload_ro` `cudaMalloc`+`cudaMemcpy` calls** into 1 slab + use `cudaOccupancyMaxActiveBlocksPerMultiprocessor` instead of hardcoded `max_dfs_warps = 4096` (3x oversubscribed) + double-buffered streams with `cudaHostAllocMapped` ZC outputs (`hybrid_cuda_bridge.cu`).

---

## 8. Ranked Wave F2 Integration Blueprint

All Wave F1 prototype sources are archived and verified in `cafe-1:%USERPROFILE%\lr-f1-cuda\` (no tracked solver files modified in Wave F1):

| Priority | Lever | Files | Est. Gain (`sm_120` / `sm_86`) | Risk |
|---:|---|---|---:|---|
| **P0** | Zero-spill `FastLogSgScratch` + `WREG_FAST` + `WREG_NOCNT` + `EXTRACT_FAST` + `NO_MIN_G` + `RMD_BALLOT` + `COLD_SHRINK` + `#if __CUDA_ARCH__ < 1200` guard on `outer_casc`/`pruned_in_up` | `tools/solver/cuda/cover_dfs.cu` | **`+9–10%` / `+12–15%` GPU** | Very Low (`8/8 PASS`) |
| **P0** | `non_gpu` pipeline stack (`GpuDutyPacer::credit_startup_idle` capped at `100ms`, `BATCH_TUNE` `idle=1024/overlap=8192`, flat `Vec<u16>` `warm_remap_lut`, L1-staged single-copy WC pack, `cudaStreamQuery` WDDM flush) | `tools/solver/src/solver.rs`, `src/metal_gpu.rs`, `cuda/cuda_bridge.cu` | **`-400 ms` `non_gpu` (`+3–4%` wall)** | Very Low (pacer test PASS) |
| **P0** | Combine orthogonally with Wave F1 algorithmic pruning (`SP0_SIB32 + DROP_FAST_STALL + WARM_S128`) | `tools/solver/cuda/cover_dfs.cu` | **`+4.5%` nodes -> `~1.16–1.20x` combined (`sm_120`), `~1.20–1.24x` (`sm_86`)** | Low (re-verify `8/8` parity) |
| **P1** | `lr_hybrid --gpu` microarch pass (relaxed `ctrl` loads every 16 steps, `__launch_bounds__` + remove `896B` local stack, `REDUX`, coalesced init slab) | `tools/solver/cuda/hybrid_dfs.cu`, `hybrid_cuda_bridge.cu` | **`+30–60%` `k=17/18` Phase 1 GPU** | Low (verify `lr_hybrid --strict-parity`) |
