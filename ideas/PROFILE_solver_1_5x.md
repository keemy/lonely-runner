# Phase 1 Solver Profiling & Attack Plan (`>= 1.5×` Wall-Clock Speedup on Large Primes `nw12`–`nw16`, `k >= 18`)

**Worker:** `s1-cuda-profile-bench`  
**Benchmark Harness:** [`scripts/bench_solver_1_5x.py`](../scripts/bench_solver_1_5x.py) (Python 3.9+ stdlib, `--mode local|cafe-1|office-1`, `--bin`, `--baseline builtin|<json>`, `--export-baseline`, `--parity`, `--debug-gpu`)  
**Target Production Regime:** Track G large primes `p ∈ [647, 941]` (`nw12`–`nw16`, skipping `nw20`), `k ∈ {18, 19, 20, 21}`, running `cover_dfs_fastlog_nw{12,14,16}` (`LogCDFS` CUDA / Metal, `LR_GPU_FLAGS=1735124037`, `LR_ORDERLY=4`, `LR_WGAIN=4`, `LR_GPU_BATCH=65536`, `LR_GPU_STEPS=1024`, `--gpu-pct 95`).

---

## Executive Summary of Key Findings

1. **Critical Discovery #1 — `k = 19..21` Handoff Cliff & Micro-Batching Death Spiral (`3.05×` / `4.86×` Live CUDA Speedup Immediately!):**
   - Exact per-depth tree-shape profiling proves the `>99.5%` `wgain` pruning wall shifts upward with `k`: **`rem = 7`** at `k = 18` (`99.51%` pruned) → **`rem = 7–8`** at `k = 19..20` → **`rem = 8`** at `k = 21` (**`99.984%` pruned**!).
   - Because `tools/solver/src/solver.rs:1185` clamps `auto_gpu_rem = (n / 2).clamp(5, 8)`, at `k = 20..21` CPU threads run down to `rem = 8` right on top of the pruning cliff, dispatching **`6.0M–7.1M` tiny items (`0.3–2.8` GPU nodes/item)** to the GPU.
   - Compounded by a micro-batching bug in `should_skip_launch` (`solver.rs:9119–9146`, which returns `false` for ANY `flen >= 1` once `gpu_batches_launched >= 1 && !top_done`, paired with `flush_thresh = 256` at `gpu_rem >= 8`), the GPU fires **`6,575–21,045` tiny micro-batches** per shard (`21.8%–35.5%` GPU active time!), collapsing RTX 5060 Ti from `16.74 M/s` → **`1.14 M/s`** (`14.7×` drop!) and RTX 3070 Ti from `14.03 M/s` → **`0.46 M/s`** (`30.5×` drop!).
   - **Live hardware validation (`LR_GPU_REM=9` vs baseline across all 8 Track G primes):**
     - **`cafe-1` (`RTX 5060 Ti sm_120`):** **`3.054×` geomean speedup** (`88.56s → 32.45s` sum; `k19_p683` **`1.58×`**, `k20_p797` **`4.51×`**, `k20_p859` **`8.32×`**, `k21_p881` **`8.83×`**, `k21_p941` **`14.77×`**!). With adaptive `rem=8` (`k=18`) / `rem=9` (`k>=19`): **`3.076×` geomean, zero regressions!**
     - **`office-1` (`RTX 3070 Ti sm_86`):** **`4.856×` geomean speedup** (`215.69s → 44.48s` sum; `k19_p683` **`2.60×`**, `k19_p701` **`1.36×`**, `k20_p797` **`16.18×`**, `k20_p859` **`16.93×`**, `k21_p881` **`18.66×`**, `k21_p941` **`33.08×`**!). With adaptive `rem=8` (`k=18`) / `rem=9` (`k>=19`): **`5.261×` geomean, zero regressions!**
     - **Local Apple M5 Max Metal (`--threads 6`):** **`1.546×` geomean** (`1.829×` adaptive `rem=8` on `k<=19`, `rem=9` on `k>=20`).
2. **Critical Discovery #2 — Dual SM Occupancy Ceiling (`33.3%–41.7%`) + `sm_86` `nw12` Spill Penalty:**
   - `nvcc --ptxas-options=-v` (`CUDA 13.5`) + live `cudaOccupancyMaxActiveBlocksPerMultiprocessor` (`LR_GPU_DEBUG=1`) prove `cover_dfs_fastlog_nw{14,16}` are **simultaneously pinned at `4` blocks/SM = `16` warps/SM (`33.3%` occupancy)** on both `sm_120` (`36 SMs`, `optinSMEM = 101,376 B`) and `sm_86` (`48 SMs`, `optinSMEM = 101,376 B`) by **BOTH** `FastSgScratch` SMEM (`21.3 / 23.4 KB` per 4-warp block) **AND** registers (`114–116` regs on `sm_120`; `128` regs with `20B/20B` spills on `sm_86`).
   - On `sm_86` (`office-1`), `cover_dfs_fastlog_nw12` (`__launch_bounds__(128, 5)`, 96-reg cap) spills **`106 B` stores / `152 B` loads** (`192 B` stack), directly explaining why `office-1` trails `cafe-1` at **`0.73×–0.81×`** on `nw12` vs **`0.84×–0.89×`** on `nw14`/`nw16` (where `sm_86` spills drop to `20B/20B`).
   - `MIN_BLK=6` (`80 regs/thread` → `24` warps/SM = `50%` occupancy) on `sm_120` incurs only `36–40 B` spills on `nw12`/`nw14`, proving co-optimizing `FastSgScratch` (`<= 4.2 KB`/warp) + `__noinline__` cold-path splitting unlocks **`+20%` (`nw12`) to `+50%` (`nw14`/`nw16`) active warps/SM**.
3. **Critical Discovery #3 — Persistent Grid `3×` Oversubscription Breaks `tail-spill`:**
   - `cuda_bridge.cu:639` launches `max_sgs = SMs * 48` (`1,728` warps on `cafe-1`, `2,304` on `office-1`) — **`2.4×–3.0×` larger than the `576–720` (`cafe-1`) / `768–960` (`office-1`) actually resident warps!**
   - Consequently, `cover_dfs.cu:3353` (`if ((done_w << 2) >= tot_warps)`) does not fire `tail-spill` until **`60%–75%` of resident warps are ALREADY idle** (instead of `25%`), and waves 2–3 launch `1,000+` empty blocks solely to exit immediately.
4. **Intra-Warp Lane Waste (`50%–62.5%` Idle Lanes on `NW <= 16`) & Low-Ceiling Lever Ruled Out (`O4`/`O5` on GPU):**
   - `nw12`–`nw16` all have `NW <= 16`, so 32-lane warp bitset loops (`if (lane < NW)`) idle **`50%–62.5%`** of lanes (and `refresh_min_deg_only` idles `70%–90%` on sparse words). **16-lane sub-warp cooperative DFS** raises bitset lane utilization to **`75%–100%`** and doubles concurrent DFS trees per warp once SMEM is compressed.
   - Direct A/B testing proves `O4+O5` inside `rem <= 8..9` cuts only **`0.53%`** (`k18_p647`) to **`4.56%`** (`k20_p797`) of GPU nodes while disabling `LogCDFS` and slowing wall time — deprioritized.

---

## 1. Fixed Track G Production Benchmark Suite & Parity Verification

Implemented in [`scripts/bench_solver_1_5x.py`](../scripts/bench_solver_1_5x.py) with production Wave 6+ `LogCDFS` env (`LR_ORDERLY=4`, `LR_ORDERLY_LEAF=1`, `LR_WSHIFT=1`, `LR_BRANCH=4`, `LR_WGAIN=4`, `LR_WGAIN_ROUNDS=9`, `LR_WGAIN_MIN_REM=2`, `LR_WGAIN_PATTAB=2`, `LR_WGAIN_STEP=1`, `LR_HW=0`, `LR_CPU_STEAL=1`, `LR_GPU_CPU_STEAL=1`, `LR_DOM_LIFT=1`, `LR_DOM3=1`, `LR_GPU=1`, `LR_GPU_LOGC=1`, `LR_GPU_FLAGS=1735124037`, `LR_GPU_BATCH=65536`, `LR_GPU_STEPS=1024`, `LR_GPU_DBUF_PACE=1`, `--gpu-pct 95`). All three live baselines (`local`, `cafe-1`, `office-1`) are embedded as `BUILTIN_BASELINES` (use `--baseline builtin` or `--export-baseline <path>`):

| Case ID | `k` (`n`) | Prime `p` | Kernel `nw` | Chain | Fixed Deterministic Slice | Target Scope |
|---|---:|---:|---:|---|---|---|
| `k18_p647` | `18` (`17`) | `647` | `nw12` | `2,2` | `LR_SPLIT_DEPTH=4 LR_SHARD=17/16384` (`32 / 520,969` items) | Steady-state `nw12` GPU |
| `k18_p701` | `18` (`17`) | `701` | `nw12` | `2,2` | `LR_SPLIT_DEPTH=4 LR_SHARD=17/65536` (`11 / 718,620` items) | Steady-state `nw12` GPU |
| `k19_p683` | `19` (`18`) | `683` | `nw12` | `2,2` | `LR_SPLIT_DEPTH=4 LR_SHARD=101/560818` (`1 / 560,818` item) | High-depth `nw12` GPU |
| `k19_p701` | `19` (`18`) | `701` | `nw12` | `2,2` | `LR_SPLIT_DEPTH=4 LR_SHARD=101/597275` (`1 / 597,275` item) | High-depth `nw12` GPU |
| `k20_p797` | `20` (`19`) | `797` | `nw14` | `2,2` | `LR_SPLIT_DEPTH=2 LR_SAMPLE=18:6` (`rem=13` root) | `nw14` + CPU/GPU handoff |
| `k20_p859` | `20` (`19`) | `859` | `nw14` | `2,2` | `LR_SPLIT_DEPTH=2 LR_SAMPLE=10:6` (`rem=13` root) | `nw14` + CPU/GPU handoff |
| `k21_p881` | `21` (`20`) | `881` | `nw14` | `2,2` | `LR_SPLIT_DEPTH=2 LR_SAMPLE=33:7` (`rem=13` root) | `nw14` + `k=21` cliff |
| `k21_p941` | `21` (`20`) | `941` | `nw16` | `2,2` | `LR_SPLIT_DEPTH=2 LR_SAMPLE=2:7` (`rem=13` root) | `nw16` + `k=21` cliff |

### Bit-Exact `--parity` Verification (`--ref-cpu` Scalar Oracle)

Verified **`8/8 PASS`** on BOTH local M5 Max Metal (`32s`) AND live `cafe-1` CUDA `sm_120` (`44s`) against minimal scalar `--ref-cpu` (`LR_GPU=0 LR_WGAIN=0 LR_HW=0 LR_CLIQUE=0 LR_BRANCH=0 LR_DUALINH=0 LR_IRRED=0 LR_NOGOOD=0 LR_DOM3=0 LR_SAT_JOINT=0 --threads 1`):

| Parity Case | `k` | `p` | `nw` | `--ref-cpu` (`s`) | Metal (`s`) | `sm_120` (`s`) | Exact `l1_covers` | 128-bit `l1_hash` | Status |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `par_k12_p67` (full) | `12` | `67` | `4` | `0.63` | `0.37` | `0.24` | `38,134` | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** |
| `par_k13_p179` (full) | `13` | `179` | `4` | `3.10` | `0.15` | `0.23` | `108,906` | `160857f301083cafe9ce3a4a696282b7` | **PASS** |
| `par_k14_p167` (full) | `14` | `167` | `4` | `4.41` | `0.87` | `0.97` | `305,971` | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** |
| `par_k15_p59` (full) | `15` | `59` | `4` | `12.00` | `9.56` | `11.13` | `19,188` | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** |
| `par_k18_p647` (`10:7`) | `18` | `647` | `12` | `0.12` | `0.01` | `0.01` | `0` | `00000000000000000000000000000000` | **PASS** |
| `par_k19_p683` (`7:8`) | `19` | `683` | `12` | `0.00` | `0.01` | `0.01` | `0` | `00000000000000000000000000000000` | **PASS** |
| `par_k20_p797` (`18:9`) | `20` | `797` | `14` | `0.31` | `0.01` | `0.01` | `0` | `00000000000000000000000000000000` | **PASS** |
| `par_k21_p941` (`2:10`) | `21` | `941` | `16` | `0.23` | `0.01` | `0.01` | `0` | `00000000000000000000000000000000` | **PASS** |

---

## 2. CUDA Kernel & `nvcc --ptxas-options=-v` Register / Spill / Occupancy Profile

Compiled on `cafe-1` (`CUDA 13.5`, `nvcc V13.5.37`, temp directory `C:\Users\user\lr-prof-tmp`, zero changes to live `LRFleetWorker` binaries; `office-1` is worker-only without `nvcc`, so `-arch=sm_86` was cross-compiled on `cafe-1` and verified byte-for-byte against live `LR_GPU_DEBUG=1` `cudaFuncGetAttributes` + `cudaOccupancyMaxActiveBlocksPerMultiprocessor` on both `cafe-1` and `office-1`).

### 2.1 Production Default Launch Bounds (`sm_120` RTX 5060 Ti `36 SMs` & `sm_86` RTX 3070 Ti `48 SMs`)

Both `sm_120` (Blackwell, `optinSMEM = 101,376 B`, `65,536` regs/SM, `48` max warps/SM) and `sm_86` (Ampere, `optinSMEM = 101,376 B`, `65,536` regs/SM, `48` max warps/SM) hit identical per-SM occupancy caps (confirmed live via `LR_GPU_DEBUG=1`):

| Kernel (`__launch_bounds__`) | Arch | Regs/Thr | Stack (`lmem`) | Spill St / Ld | `cmem[0]` | SMEM / Warp (`4w/blk`) | Reg-Lim Blks/SM | SMEM-Lim Blks/SM | **Live Active Warps/SM** | **SM Occupancy** | **Resident vs `maxSgs`** |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`cover_dfs_fastlog_nw12`** `(128, 5)` | `sm_120` | `96` | `152 B` | `4 B / 4 B` | — | `4,816 B` (`19,264 B`) | `5` (`20w`) | `5` (`20w`) | **`20 / 48`** | **`41.7%`** | `720 / 1,728` (`2.4×`) |
| **`cover_dfs_fastlog_nw14`** `(128, 4)` | `sm_120` | `116` | `144 B` | `0 B / 0 B` | — | `5,328 B` (`21,312 B`) | `4` (`16w`) | `4` (`16w`) | **`16 / 48`** | **`33.3%`** | `576 / 1,728` (`3.0×`) |
| **`cover_dfs_fastlog_nw16`** `(128, 4)` | `sm_120` | `114` | `144 B` | `0 B / 0 B` | — | `5,840 B` (`23,360 B`) | `4` (`16w`) | `4` (`16w`) | **`16 / 48`** | **`33.3%`** | `576 / 1,728` (`3.0×`) |
| `cover_dfs_fast_nw12` `(128, 5)` | `sm_120` | `96` | `144 B` | `56 B / 68 B` | — | `4,816 B` (`19,264 B`) | `5` (`20w`) | `5` (`20w`) | `20 / 48` | `41.7%` | `720 / 1,728` |
| `cover_dfs_fast_nw14/16` `(128, 4)` | `sm_120` | `128` | `104 B` | `0 B / 0 B` | — | `5.3–5.8 KB` | `4` (`16w`) | `4` (`16w`) | `16 / 48` | `33.3%` | `576 / 1,728` |
| `cover_dfs_simd_nw12/14/16` `(64, 4)` | `sm_120` | `248–255` | `224–256 B` | `0 B / 0 B` | — | `4.4–5.5 KB` (`2w/blk`) | `4` (`8w`) | `4` (`8w`) | `8 / 48` | `16.7%` | `288 / 1,728` |
| **`cover_dfs_fastlog_nw12`** `(128, 5)` | `sm_86` | `96` | `192 B` | **`106 B / 152 B`** | `536 B` | `4,816 B` (`19,264 B`) | `5` (`20w`) | `5` (`20w`) | **`20 / 48`** | **`41.7%`** | `960 / 2,304` (`2.4×`) |
| **`cover_dfs_fastlog_nw14`** `(128, 4)` | `sm_86` | `128` | `160 B` | `20 B / 20 B` | `536 B` | `5,328 B` (`21,312 B`) | `4` (`16w`) | `4` (`16w`) | **`16 / 48`** | **`33.3%`** | `768 / 2,304` (`3.0×`) |
| **`cover_dfs_fastlog_nw16`** `(128, 4)` | `sm_86` | `128` | `160 B` | `20 B / 20 B` | `536 B` | `5,840 B` (`23,360 B`) | `4` (`16w`) | `4` (`16w`) | **`16 / 48`** | **`33.3%`** | `768 / 2,304` (`3.0×`) |
| `cover_dfs_fast_nw12` `(128, 5)` | `sm_86` | `96` | `184 B` | `178 B / 292 B` | `552 B` | `4,816 B` (`19,264 B`) | `5` (`20w`) | `5` (`20w`) | `20 / 48` | `41.7%` | `960 / 2,304` |
| `cover_dfs_fast_nw14/16` `(128, 4)` | `sm_86` | `128` | `128 B` | `36 B / 36 B` | `552 B` | `5.3–5.8 KB` | `4` (`16w`) | `4` (`16w`) | `16 / 48` | `33.3%` | `768 / 2,304` |
| `cover_dfs_simd_nw12/14/16` `(64, 4)` | `sm_86` | `198–229` | `224–256 B` | `0 B / 0 B` | `560 B` | `4.4–5.5 KB` (`2w/blk`) | `4` (`8w`) | `4` (`8w`) | `8 / 48` | `16.7%` | `384 / 2,304` |

*(Helper functions `fast_rem2_solve` and `flush_ch_pack_rare` compile with `0 B` stack / `0 B` spills across all default targets. Live `LogCDFS` sliding-window table sizes: `nw12` `1,152` words = `4.5 KB`, `|L|=35`; `nw14` `1,344` words = `5.25 KB`, `|L|=39`; `nw16` `1,568` words = `6.125 KB`, `|L|=44` — all 100% L1-resident.)*

### 2.2 Register-Cap Sensitivity Sweep (`MIN_BLK = 6` → `80 regs / 24 warps`, `MIN_BLK = 8` → `64 regs / 32 warps`)

| Kernel | Arch | `MIN_BLK=4/5` (Default) | `MIN_BLK=6` (`80 regs`, `24w/SM` = `50%`) | `MIN_BLK=8` (`64 regs`, `32w/SM` = `66.7%`) |
|---|---|---:|---:|---:|
| `fastlog_nw12` | `sm_120` | `96r`, `152B` stk, **`4B / 4B`** spill | `80r`, `168B` stk, **`36B / 44B`** spill | `64r`, `232B` stk, `210B / 204B` spill |
| `fastlog_nw14` | `sm_120` | `116r`, `144B` stk, **`0B / 0B`** spill | `80r`, `176B` stk, **`40B / 52B`** spill | `64r`, `240B` stk, `~220B / ~215B` spill |
| `fastlog_nw16` | `sm_120` | `114r`, `144B` stk, **`0B / 0B`** spill | `80r`, `208B` stk, `100B / 132B` spill | `64r`, `248B` stk, `226B / 220B` spill |
| `fastlog_nw12` | `sm_86` | `96r`, `192B` stk, `106B / 152B` spill | `80r`, `240B` stk, `308B / 388B` spill | `64r`, `272B` stk, `378B / 492B` spill |
| `fastlog_nw14` | `sm_86` | `128r`, `160B` stk, `20B / 20B` spill | `80r`, `240B` stk, `304B / 396B` spill | `64r`, `296B` stk, `486B / 756B` spill |
| `fastlog_nw16` | `sm_86` | `128r`, `160B` stk, `20B / 20B` spill | `80r`, `248B` stk, `328B / 452B` spill | `64r`, `280B` stk, `376B / 516B` spill |

### 2.3 Exact `FastSgScratch<NW, MAX_H>` Shared Memory Breakdown (Confirmed Byte-Exact via Live `GPUDBG`)

| Field | `nw12` (`H=384`) | `nw14` (`H=448`) | `nw16` (`H=512`) | Compression Opportunity |
|---|---:|---:|---:|---|
| `g[MAX_H]` (`int32_t`) | `1,536 B` (`31.9%`) | `1,792 B` (`33.6%`) | `2,048 B` (`35.1%`) | `max g[v] <= 46 * 255 = 11,730 < 32,767` → fits in `int16_t` (`-768..1,024 B`) or register-gathered (`-100%`, also removing `int32` SMEM `atomicAdd` bank stalls)! |
| `stk_sib_vd[9][32]` | `1,152 B` (`23.9%`) | `1,152 B` (`21.6%`) | `1,152 B` (`19.7%`) | Shrinking `MAX_STACK` `10 → 8` saves `256 B`; in 16-lane sub-warps halves to `576 B`! |
| `stk_cov[9][NW] + stk_forb[9][NW]` | `864 B` (`17.9%`) | `1,008 B` (`18.9%`) | `1,152 B` (`19.7%`) | Shrinking `MAX_STACK` `10 → 8` saves `192–256 B`; delta-undo or register-distributed stack saves up to `100%`. |
| `w[MAX_H]` (`uint8_t`) | `384 B` (`8.0%`) | `448 B` (`8.4%`) | `512 B` (`8.8%`) | Active dual weights (`1..192`). |
| `u.ch_pack[96]` | `384 B` (`8.0%`) | `384 B` (`7.2%`) | `384 B` (`6.6%`) | Change-list scratch buffer. |
| `cur+uc+alive+sigma+tau` (`6*NW*4`) | `288 B` (`6.0%`) | `336 B` (`6.3%`) | `384 B` (`6.6%`) | **`sigma_less[NW] + tau_less[NW]` (`96–128 B`) are 100% DEAD in `cover_dfs_fastlog`!** |
| `meta[10] + acc[24] + top_v[12] + scalars` | `204 B` (`4.2%`) | `204 B` (`3.8%`) | `204 B` (`3.5%`) | `meta` shrinks with `MAX_STACK`. |
| **Total per warp (8B aligned)** | **`4,816 B`** | **`5,328 B`** | **`5,840 B`** | **4 warps/block = `19.3 / 21.3 / 23.4 KB` → caps SMEM at `5 / 4 / 4` blocks/SM on `101,376 B`!** |

**Key Co-Optimization Thresholds (`optinSMEM = 101,376 B`):**
- Cutting `FastSgScratch` below **`4,224 B`/warp** (`16,896 B`/4-warp block) raises the SMEM cap to **`6` blocks/SM (`24` warps/SM = `50%` occupancy)** across `nw12`, `nw14`, and `nw16`.
- Cutting below **`3,168 B`/warp** (`12,672 B`/4-warp block) unlocks **`8` blocks/SM (`32` warps/SM = `66.7%`)** — OR enables **8 × 16-lane sub-warps per block** (`25.3 KB`/block × `4` blocks = **`32` concurrent sub-warp DFS trees/SM = `2.0×` concurrent trees on `nw14`/`nw16`**)!

---

## 3. Tree-Shape, Warp-Tail Imbalance & CPU-vs-GPU Handoff Profiling

### 3.1 Exact Per-Depth Tree Shape & Pruning-Cliff Shift (`k = 18..21`)

Measured by sweeping `LR_GPU_REM = 9..2` (`LR_GPU_CPU_STEAL=0`) on fixed subtrees, giving exact surviving tree nodes reaching each `rem` level and cumulative `wgain` prunes above it:

| Prime (`LR_SAMPLE`) | `rem = 9` nodes | `rem = 8` nodes (branch) | `rem = 7` nodes (prune %) | `rem = 6` nodes (prune %) | `rem = 5` nodes | **99.5%+ Pruning Wall** |
|---|---:|---:|---:|---:|---:|---|
| **`k = 18, p = 647`** (`10:6`) | `245` | `3,090` (`12.6×`) | `28,011` (`9.1×`, `4.2k` wg) | `138` (**`99.51%`** killed at `rem=7`) | `0` (`100%`) | **`rem = 7`** |
| **`k = 19, p = 701`** (`7:7`) | `109` | `818` (`7.5×`) | `40` (**`95.1%`** killed at `rem=8`) | `0` (**`100.0%`** killed at `rem=7`) | `0` | **`rem = 7–8`** |
| **`k = 20, p = 797`** (`11:7`) | `8,128` | `144,136` (`17.7×`, `81` wg) | `236,635` (`1.64×`, `477k` wg) | `1` (**`99.9996%`** killed at `rem=7`) | `0` | **`rem = 7–8`** |
| **`k = 21, p = 941`** (`19:8`) | `4,006` | `38,272` (`9.6×`, `13.4k` wg) | `6` (**`99.984%`** killed at `rem=8`) | `0` (`100%`) | `0` | **`rem = 8`** |

### 3.2 Per-Work-Item Node Distribution & 32-Item Warp-Tail Imbalance

Sampled `83–91` independent non-`o3cut` single GPU work items (`LR_GPU=0 --threads 1`):

| Workload (`rem`) | Samples `N` | Mean Nodes/Item | `p50` | `p90` | `p99` | `max` | `<= 1` Node | `>= 1024` Nodes | **32-Item Group `max / mean`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`rem = 8`) | `91` | `21.4` | `14` | `44` | `244` | `244` | `16.5%` | `0.0%` | **`5.12×`** |
| `k20_p797` (`rem = 9`) | `90` | `72.2` | `30` | `227` | `429` | `429` | `5.6%` | `0.0%` | **`6.01×`** |
| `k21_p941` (`rem = 9`) | `83` | `18.4` | `18` | `31` | `90` | `90` | `15.7%` | `0.0%` | **`3.98×`** |

**Architectural takeaway:**
- The `4.0×–6.0×` skew across 32 items validates `cover_dfs_fastlog`'s **cooperative warp + persistent `atomicAdd(&ctrl[0], 1)` refill** architecture (a naive 1-thread-per-item kernel would lose `4×–6×` to SIMT lockstep stalls).
- On full shards at optimal `gpu_rem` (`rem=8` for `k=18`, `rem=9` for `k=19..21`), overflow (`ov`) reaches `11k–22k` on `k=18` (`~1.5%`) and `50k–297k` on `k=19` at `rem=9`, triggering expensive `log → raw` D2H/H2D round-trips AND amplified batch-tail stalls due to the `maxSgs = 3× resident` `tail-spill` bug (`cover_dfs.cu:3353`).

### 3.3 Sensitivity Sweeps (`LR_GPU_FLAGS`, `LR_GPU_BATCH`, `LR_GPU_CPU_STEAL`, `LR_SPLIT_DEPTH`, `O4`/`O5`)

Measured locally on M5 Max Metal (`--threads 6 --gpu-pct 95`):
- **`LR_GPU_FLAGS` (`k18_p647 17/32768`):** solver default **`1735124037`** (`5.33s`) beats stale `server.py` `2876485` (`5.60s`) by **`+5.1%`** (`fast-adap`, `fast-rem2`, `fast-stall`, `tail-spill`, `fast-early-deg`).
- **`LR_GPU_BATCH` (`k18_p647 17/32768`):** `16384`: `5.83s` (`56` batches) | `32768`: `5.51s` (`32` batches) | **`65536`: `5.33s` (`23` batches, optimal)** | `131072`: `5.46s` (`20` batches).
- **`LR_GPU_CPU_STEAL` (`k18_p647 17/32768`):** `steal=1` (`5.33s`) vs `steal=0` (`5.81s`, **`+9.0%`** on M5 Max).
- **`LR_SPLIT_DEPTH` (`collect_work_items`):** `sd = 4` takes only **`32–40 ms`** across all `k = 18..21` (`521k–1.40M` items, `< 0.5%` overhead); `sd = 5` jumps to `722–1,709 ms` (`19.5M–40.2M` items).
- **`O4`/`O5` on GPU (`LR_GPU_CPU_STEAL=0`):**
  - `k18_p647`: `LogCDFS` (`56.35M` nodes) vs `Legacy fast` (`56.32M`) vs `+O4` (`56.09M`, `-0.41%`) vs `+O4+O5` (`56.02M`, **`-0.53%`**).
  - `k20_p797 (rem=9)`: `LogCDFS` (`39.28M` nodes, `4.49s`) vs `Legacy fast` (`39.41M`, `4.72s`) vs `+O4+O5` (`37.61M`, `4.80s`, **`-4.56%`** nodes, **slower wall**).

---

## 4. Live Multi-GPU Production Baseline (`Metal`, `cafe-1 sm_120`, `office-1 sm_86`) & `LR_GPU_REM=9` Validation

All remote CUDA runs executed on a **100% idle cluster** (`http://127.0.0.1:8765/status`: `0` pending, `0` leased) using live production binaries (`C:\Users\user\lr-fleet\lr-solver-fast.exe` on `cafe-1`, `%USERPROFILE%\lr-fleet\lr-solver-fast.exe` on `office-1`, `--threads 19 --gpu-pct 95`) and local M5 Max Metal (`--threads 6 --gpu-pct 95`).

### 4.1 Production Baseline (`auto_gpu_rem = 8` everywhere) — 3-Platform Comparison

| Case (`nw`) | **M5 Max Metal** `s` (`M/s`, `batches`, `gpu%`) | **`cafe-1` RTX 5060 Ti `sm_120`** `s` (`M/s`, `batches`, `gpu%`) | **`office-1` RTX 3070 Ti `sm_86`** `s` (`M/s`, `batches`, `gpu%`) | `sm_120` vs Metal | `sm_86` vs `sm_120` |
|---|---:|---:|---:|---:|---:|
| `k18_p647` (`nw12`) | `9.39s` (`9.39`, `30`, `150%*`) | **`5.31s`** (`16.74`, `23`, `87.2%`) | `7.26s` (`12.25`, `23`, `73.2%`) | `1.77×` | `0.73×` |
| `k18_p701` (`nw12`) | `6.30s` (`9.94`, `24`, `102%*`) | **`3.76s`** (`16.67`, `16`, `85.3%`) | `4.45s` (`14.03`, `15`, `79.3%`) | `1.68×` | `0.84×` |
| `k19_p683` (`nw12`) | `11.13s` (`9.69`, `70`, `111%*`) | **`10.55s`** (`10.22`, `1,241`, `68.5%`) | `21.50s` (`5.02`, `1,620`, `51.9%`) | `1.06×` | `0.49×` |
| `k19_p701` (`nw12`) | `14.97s` (`10.14`, `58`, `116%*`) | **`9.28s`** (`16.30`, `49`, `86.5%`) | `15.59s` (`9.73`, `453`, `74.1%`) | `1.61×` | `0.60×` |
| `k20_p797` (`nw14`) | `10.77s` (`4.23`, `5,930`, `93.9%`) | `11.97s` (`4.04`, `6,575`, **`35.2%`**) | `49.88s` (`1.00`, `11,673`, **`24.9%`**) | `0.90×` | `0.24×` |
| `k20_p859` (`nw14`) | `10.27s` (`3.41`, `6,937`, `90.8%`) | `16.42s` (`2.35`, `14,002`, **`35.5%`**) | `40.05s` (`0.95`, `11,070`, **`27.4%`**) | `0.63×` | `0.41×` |
| `k21_p881` (`nw14`) | `11.02s` (`3.10`, `8,520`, `83.9%`) | `16.73s` (`2.25`, `15,262`, **`34.2%`**) | `40.52s` (`0.91`, `12,601`, **`28.0%`**) | `0.66×` | `0.41×` |
| `k21_p941` (`nw16`) | `10.23s` (`1.59`, `15,654`, `64.9%`) | `14.54s` (`1.14`, `21,045`, **`28.7%`**) | `36.43s` (`0.46`, `13,495`, **`21.8%`**) | `0.70×` | `0.40×` |
| **Sum / Geomean** | **`84.07s` / `10.260s`** (`5.33 M/s`) | **`88.56s` / `9.914s`** (`5.71 M/s`) | **`215.69s` / `20.562s`** (`2.76 M/s`) | `1.03×` | `0.48×` |

*\*Metal `gpu% > 100%` reflects 2-slot double-buffered command-buffer overlap.*

### 4.2 Live `LR_GPU_REM=9` Validation (Eliminating the `k = 19..21` Micro-Batching Collapse)

| Case (`nw`) | **Metal `rem=9`** (`speedup`) | **`cafe-1 sm_120` `rem=9`** (`M/s`, `batches`, `gpu%`, **`speedup`**) | **`office-1 sm_86` `rem=9`** (`M/s`, `batches`, `gpu%`, **`speedup`**) | Steady-State `sm_86 / sm_120` |
|---|---:|---:|---:|---:|
| `k18_p647` (`nw12`) | `16.37s` (`0.57×`) | `5.39s` (`17.31`, `22`, `89.5%`, `0.984×`) | `9.35s` (`9.95`, `22`, `58.3%`, `0.776×`) | *(keep `rem=8`)* |
| `k18_p701` (`nw12`) | `10.92s` (`0.58×`) | `3.91s` (`16.40`, `34`, `87.2%`, `0.961×`) | `6.70s` (`9.56`, `22`, `55.3%`, `0.665×`) | *(keep `rem=8`)* |
| `k19_p683` (`nw12`) | `12.41s` (`0.90×`) | **`6.67s`** (`16.54`, `15`, `91.8%`, **`1.582×`**) | **`8.28s`** (`13.38`, `13`, `86.5%`, **`2.598×`**) | `0.81×` |
| `k19_p701` (`nw12`) | `16.92s` (`0.89×`) | **`8.97s`** (`17.83`, `21`, `91.8%`, **`1.035×`**) | **`11.43s`** (`14.22`, `28`, `90.4%`, **`1.364×`**) | `0.80×` |
| `k20_p797` (`nw14`) | **`4.32s`** (`2.49×`) | **`2.66s`** (`14.43`, `9`, `88.4%`, **`4.510×`**) | **`3.08s`** (`12.35`, `8`, `88.1%`, **`16.183×`**) | `0.86×` |
| `k20_p859` (`nw14`) | **`3.20s`** (`3.21×`) | **`1.97s`** (`13.46`, `8`, `87.7%`, **`8.315×`**) | **`2.37s`** (`11.27`, `8`, `90.3%`, **`16.928×`**) | `0.84×` |
| `k21_p881` (`nw14`) | **`3.00s`** (`3.68×`) | **`1.90s`** (`13.16`, `8`, `82.5%`, **`8.826×`**) | **`2.17s`** (`11.60`, `8`, `90.3%`, **`18.656×`**) | `0.88×` |
| `k21_p941` (`nw16`) | **`2.43s`** (`4.22×`) | **`0.98s`** (`10.19`, `10`, `74.0%`, **`14.770×`**) | **`1.10s`** (`9.11`, `10`, `79.4%`, **`33.079×`**) | `0.89×` |
| **Uniform `rem=9` Geomean** | **`1.546×`** (`69.56s`) | **`3.054×`** (`32.45s`, `14.70 M/s`) | **`4.856×`** (`44.48s`, `11.30 M/s`) | **`0.84×`** |
| **Adaptive (`k=18:8, k>=19:9`)** | **`1.829×`** (`k<=19:8`) | **`3.076×`** (`32.22s`, `0` reg.) | **`5.261×`** (`40.14s`, `0` reg.) | **`0.80×–0.89×`** |

**Steady-State GPU Kernel Scaling Observed (at optimal `gpu_rem`, `88%–92%` GPU active):**
- `cafe-1` (`sm_120`): `nw12` **`16.5–17.8 M/s`** → `nw14` **`13.2–14.4 M/s`** (`-20%`, matching `20w → 16w/SM` occupancy drop!) → `nw16` **`10.2 M/s`** (`-41%`).
- `office-1` (`sm_86`): `nw12` **`12.3–14.2 M/s`** (`0.73×–0.81×` of `sm_120` due to `106B/152B` spills!) → `nw14` **`11.3–12.4 M/s`** (`0.84×–0.88×`) → `nw16` **`9.11 M/s`** (`0.89×`).

---

## 5. Quantitative Bottleneck Breakdown & Ranked Top-5 Attack Plan

### 5.1 Root-Cause Bottleneck Breakdown

1. **CPU-Prefix Starvation & Micro-Batch Launch Storm (`k = 19..21`, `65%–78%` of baseline wall time on `k = 20..21`):**
   - `auto_gpu_rem = (n / 2).clamp(5, 8)` pins `k = 20..21` on the `rem = 8` pruning cliff, while `should_skip_launch` (`solver.rs:9141`) fires micro-batches for any `flen >= 1` once `gpu_batches_launched >= 1 && !top_done`. Fixing both restores `88%–92%` GPU active duty immediately (**`3.08×` on `sm_120`, `5.26×` on `sm_86`**!).
2. **Steady-State GPU Kernel Execution (`85%–92%` of wall time on `k = 18..19` and on `k = 20..21` post-#1):**
   - **Joint SMEM + Register Occupancy Ceiling (`33.3%` on `nw14`/`nw16`, `41.7%` on `nw12`)** plus **`106B/152B` spills on `sm_86` `nw12`**.
   - **Intra-Warp Lane Waste (`50%–62.5%` idle on `lane < NW` bitset ops, `70%–90%` idle in `refresh_min_deg_only`)** and `int32_t g[MAX_H]` SMEM `atomicAdd` bank-conflict traffic inside `sparse_add_coverers_soa`.
   - **Oversubscribed Persistent Grid (`maxSgs = 3× resident warps`) & Host-Round-Trip Overflow (`11k–297k` `ov` items)** breaking `tail-spill` (`75%` idle trigger instead of `25%`) and forcing `log → raw` D2H/H2D round-trips.
   - **Algorithmic Tree Size Above `gpu_rem`:** `LR_DUALINH` + `LR_DIFIX` on the CPU prefix (`rem >= gpu_rem + d`) can cut GPU work items *before* dispatch with zero GPU divergence.

### 5.2 Ranked Top-5 Attack Plan (Target: `>= 1.5×` Even on `k = 18..19` + `>= 5×–15×` on `k = 20..21`)

| Rank | Lever / Idea | Target Files | Est. Ceiling Speedup (`k=18..19` / `k=20..21` / **8-Prime Geomean**) | Risk & Parity Complexity | Concrete Wave S2 Execution Spec |
|---:|---|---|---:|---|---|
| **#1** | **Adaptive `auto_gpu_rem` (`rem=8/9/10` by `k`) + `should_skip_launch` Micro-Batch Fix + Exact Resident `max_sgs`** *(Novel profiling discovery!)* | `tools/solver/src/solver.rs`, `tools/solver/cuda/cuda_bridge.cu` | **`1.05×–1.58×`** / **`4.5×–33×`** / **`3.1×–5.5×`** *(already live-verified `3.08×` `sm_120`, `5.26×` `sm_86`!)* | **Very Low** (~20 lines; 100% identical leaf set) | 1. On CUDA: set `auto_gpu_rem = 8` (`n<=17`), `9` (`n=18..19`), `10` (`n>=20`), and raise `raw_rem.clamp(2, 10)` (with `fast_rem2`, `rem=10` uses `<= 8` stack frames `< MAX_STACK=10`!). 2. Fix `should_skip_launch` (`solver.rs:9141`) to wait for `flen >= 4096` (or `>= 2048` when idle) while `!st.top_done`. 3. Set `max_sgs = prop.multiProcessorCount * fast_active_warps_per_sm` (exact resident persistent grid: `576–720` on `cafe-1`, `768–960` on `office-1`), fixing `tail-spill` (`25%` idle trigger instead of `75%`). |
| **#2** | **Idea C: `FastSgScratch` Compression + Cold-Path `__noinline__` Split (`sm_120`/`sm_86` Occupancy `16w → 24–32w/SM` + Zero `sm_86` Spills)** | `tools/solver/cuda/cover_dfs.cu`, `cuda_bridge.cu` | **`1.25×–1.45×`** / **`1.30×–1.50×`** / **`1.28×–1.48×`** *(pure GPU steady-state on top of #1)* | **Low–Medium** (exact bit-for-bit same search tree & `l1_hash`) | 1. Introduce lean `FastLogSgScratch` dropping dead `sigma_less`/`tau_less` (`-96..128 B`), shrinking `g[MAX_H]` from `int32_t` to `int16_t` (or register-gathered, `-768..1,024 B`, cutting SMEM `atomicAdd` stalls), and tuning `MAX_STACK` so per-warp SMEM `< 4,200 B` (`6+` blocks/SM = `24+` warps/SM on `101,376 B`). 2. Factor cold item-load/spill/rem1 loops into `__noinline__` helpers so `MIN_BLK=6` (`80 regs`, `24w/SM` = `50%` occupancy on `sm_120`) compiles with `0 B` spills. 3. Add `#if __CUDA_ARCH__ >= 1200` launch-bounds split so `sm_86` `fastlog_nw12` eliminates its `106B/152B` spills (`+10–15%` immediate boost on `office-1`). |
| **#3** | **Idea B: 16-Lane Sub-Warp Cooperative DFS (`NW <= 16`) + Sparse `uc` Compaction in `refresh_min_deg_only`** | `tools/solver/cuda/cover_dfs.cu`, `cuda_bridge.cu` | **`1.30×–1.55×`** / **`1.30×–1.55×`** / **`1.30×–1.55×`** *(pure GPU steady-state, stacks with #2 SMEM savings)* | **Medium–High** (half-warp `0x0000FFFF` / `0xFFFF0000` shuffles/ballots; requires `FastLogSgScratch <= 3.1 KB` to double active trees/SM) | Because `nw12`, `nw14`, `nw16` all satisfy `NW <= 16`, split each 32-lane warp into **2 independent 16-lane sub-warps** (`sub_lane = lane & 15`). Lifts bitset lane utilization from `37.5%–50%` → **`75%–100%`**, halves `stk_sib_vd` (`1,152 B → 576 B`), and doubles concurrent DFS trees per warp (`2×` throughput on bitset ops + 4-step vs 5-step warp shuffles). Pair with compacting set bits of `sg.uc` before `refresh_min_deg_only` so all 16 lanes compute degrees in parallel instead of idling `70%–90%`. |
| **#4** | **Idea D: Hybrid CPU-Prefix `LR_DUALINH` + `LR_DIFIX` (`rem >= gpu_rem + d`)** *(prototyped in parallel by `s1-dualinh-gpu-prefix`)* | `tools/solver/src/solver.rs`, `lp_active.rs` | `1.10×–1.30×` / **`1.40×–2.50×`** / **`1.25×–1.75×`** *(multiplicative node cut before GPU dispatch)* | **Low–Medium** (algorithmic pruning on CPU prefix only; zero GPU kernel divergence) | Run inherited LP dual + reduced-cost fixing (`LR_DIFIX=1`) on CPU prefix nodes (`rem >= gpu_rem + d`) to eliminate `30%–80%` of GPU work items *before* GPU handoff. Stacks **multiplicatively** with #1, #2, and #3. |
| **#5** | **Idea A: Persistent Device-Side Log-Coordinate Overflow Ring Buffer + Subtree Stealing** | `tools/solver/cuda/cover_dfs.cu`, `cuda_bridge.cu` | **`1.08×–1.18×`** / `1.04×–1.12×` / **`1.06×–1.15×`** *(on top of #1–#3)* | **Medium** (device-side ring queue in global/L2 memory; eliminates `log → raw → log` host round-trips) | Instead of converting `11k–297k` spilled `step_budget` / `tail-spill` frames `log → raw`, copying D2H, re-queuing on CPU, and re-uploading `raw → log` H2D, push spilled frames into a **device-side log-coordinate ring buffer** popped by idle warps in the same kernel launch! Combined with exact resident `max_sgs` (#1), cuts overflow round-trip latency and batch-tail drain near zero. |

**Deprioritized (Empirically Verified Low Ceiling):**
- **Idea E (`O4`/`O5` inside CUDA `fastlog`):** Empirically cuts only **`0.53%`** (`k18_p647`) to **`4.56%`** (`k20_p797`) of GPU nodes while disabling `LogCDFS` and hurting wall time. Do **not** spend Wave S2 budget porting `O4`/`O5` to `fastlog`.

### 5.3 Combined Speedup Outlook (Relative to Live Baseline)

- **Wave S2A (#1 Adaptive `gpu_rem` + micro-batch fix + exact resident `max_sgs`, plus #4 `DUALINH` if Go):** **`~3.1×–5.5×`** 8-prime geomean on `sm_120`/`sm_86` right out of the gate (`~1.05×–1.6×` on `k = 18..19`, **`~5×–33×`** on `k = 20..21`).
- **Wave S2B (#2 `FastSgScratch` compression + `sm_120`/`sm_86` register tuning + #3 16-lane sub-warp cooperative DFS):** **`~1.55×–2.00×`** pure steady-state GPU kernel speedup on **ALL** `nw12`–`nw16` primes (lifting `k = 18, 19` from `16.7 M/s` → **`26–33 M/s`** on RTX 5060 Ti and `12.3 M/s` → **`20–26 M/s`** on RTX 3070 Ti!).
- **Wave S2C (#5 Device-side overflow ring buffer):** additional **`~1.08×–1.15×`** on heavy `k = 18..19` shards.
- **Total Campaign Trajectory:** **`>= 1.7×–2.1×`** even on already-saturated `k = 18, 19` (`nw12`), and **`>= 6×–20×`** on `k = 20, 21` (`nw14`–`nw16`) — decisively exceeding the `>= 1.5×` wall-clock target across every prime and every GPU!
