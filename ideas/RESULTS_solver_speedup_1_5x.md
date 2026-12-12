# Campaign B Final Closeout Report — `lr-solver` `>= 1.50×` TRUE Pure Steady-State Wall-Clock Speedup (`k = 18..21`, `nw12`–`nw16`)

**Date:** 2026-12-11  
**Final Deployed Commit:** `4095d41` (`s6(cuda-algo-sass): S6-Algo-Core + SASS-Turbo (1.530x sm_120 / 1.516x sm_86 steady vs c8cc88d, 0B spills)` on top of `38ef88c` `S6-Algo-Core` Metal + CPU-steal `MW-S5A`)  
**Benchmark Harness:** [`scripts/bench_solver_1_5x.py`](../scripts/bench_solver_1_5x.py) (8-prime Track `G` suite, `k = 18..21`, `nw12`–`nw16`, `--threads 19 --gpu-pct 95` on CUDA / `--threads 6 --gpu-pct 95` on Metal, `--baseline steady` = `c8cc88d` `LR_GPU_REM=9` adaptive)  
**Detailed Wave Reports:**
- Wave S1 Profiling & Harness: [`ideas/PROFILE_solver_1_5x.md`](PROFILE_solver_1_5x.md) (`d371d49`)
- Wave S1 Auto `LR_GPU_REM` & `DUALINH` Go/No-Go: [`ideas/RESULTS_s1_dualinh_gpu.md`](RESULTS_s1_dualinh_gpu.md) (`c8cc88d`)
- Wave S2 Host Dispatch & Fleet Flags: [`ideas/RESULTS_s2_host_dispatch.md`](RESULTS_s2_host_dispatch.md) (`dd0e2cf`)
- Wave S2 CUDA Occupancy, Spill Elimination & Exact Resident Grid: [`ideas/RESULTS_s2_cuda_occupancy.md`](RESULTS_s2_cuda_occupancy.md) (`a5fd004`)
- Wave S3 `nw14` `24w/SM`, `sm_86 unroll=4`, and `SW16`/`d_ring` Falsification: [`ideas/RESULTS_s3_subwarp16.md`](RESULTS_s3_subwarp16.md) (`4f59793`)
- Wave S5 Steady-State SASS Forensics & `S6-Algo-Core` Design: [`ideas/RESEARCH_s5_steady_state_1_5x.md`](RESEARCH_s5_steady_state_1_5x.md) (`5065c50`)
- Wave S6 Metal `S6-Algo-Core`, CPU-Steal `MW-S5A` & `--baseline steady`: [`ideas/RESULTS_s6_metal_cpu_algo.md`](RESULTS_s6_metal_cpu_algo.md) (`38ef88c`)
- Wave S6 CUDA `S6-Algo-Core` + `S6-CUDA-SASS-Turbo`: [`ideas/RESULTS_s6_cuda_algo_sass.md`](RESULTS_s6_cuda_algo_sass.md) (`4095d41`)

---

## 1. Executive Summary — HONEST Primary Metric (`>= 1.50×` TRUE Pure Steady-State Smashed!)

Campaign B targeted a **`>= 1.50×`** wall-clock speedup on production Track `G` large primes (`k = 18..21`, `nw12`–`nw16`) with **100% bit-exact 128-bit `l1_hash` parity** against the scalar `--ref-cpu` oracle.

**Primary Metric (HONEST):** TRUE pure steady-state wall-clock geomean speedup over Wave S1 `c8cc88d` (`LR_GPU_REM=9` adaptive, i.e., **after** removing the pre-Campaign-B `rem=8` handoff cliff). Final deployed **`HEAD = 4095d41`** (`S6-Algo-Core` + `S6-CUDA-SASS-Turbo` + CPU-steal `MW-S5A`) **smashes `>= 1.50×` TRUE pure steady-state on BOTH CUDA GPUs** and reaches **`1.386×` wall / `1.535×` pure `gpu_ms`** on Apple M5 Max Metal, with **`0` regressions on `8/8` primes across all 3 GPUs**, **`8/8 PASS` live bit-exact 128-bit `l1_hash` parity**, and **`98/98` local + `72/72` CUDA unit tests PASS**:

| Platform (Hardware) | `c8cc88d` Steady (`r9` ad) | Deployed `4095d41` Sum (`S6`) | **PRIMARY: TRUE Pure Steady-State Geomean vs `c8cc88d`** | **Pure `gpu_ms` Geomean vs `4f59793`** | **SECONDARY: End-to-End Geomean vs Pre-Campaign-B `BUILTIN`** | Peak Prime Speedup (`k21_p941` vs `BUILTIN`) |
|---|---:|---:|---:|---:|---:|---:|
| **`cafe-1` / `cafe-2`** (`RTX 5060 Ti sm_120`, 36 SMs) | `32.22s` | **`21.48s`** *(cap10: `21.34s`)* | **`1.530×`** *(cap10: **`1.562×`**)* | **`1.438×`** *(cap10: `1.462×`)* | **`4.706×`** *(cap10: `4.805×`)* | **`18.641×`** (`14.54s → 0.78s`) |
| **`office-1`** (`RTX 3070 Ti sm_86`, 48 SMs) | `40.14s` (`44.48s` r9) | **`28.92s`** | **`1.516×` ad / `1.647×` r9** | **`1.399×`** | **`7.998×`** | **`48.860×`** (`36.43s → 0.75s`) |
| **Apple M5 Max** (40-core Metal, `6T`) | `50.09s` | **`35.93s`** *(Rep 1: `36.82s`)* | **`1.386×`** *(Rep 1: `1.351×`)* | **`1.535×`** *(deterministic GPU-only)* | **`2.968×`** *(Rep 1: `2.893×`)* | **`10.445×`** (`10.23s → 0.98s`) |

### What Delivered the Gains (Six Compounding Wins Across Waves S1–S6)
1. **Eliminating the `k = 19..21` Handoff Cliff (`c8cc88d`):** Raising `auto_gpu_rem` from `8 → 9` for `k >= 19` (CUDA) / `k >= 20` (Metal) cut GPU work items by **`92.7%–95.1%`** and collapsed `6,575–21,045` starved micro-batches down to `5–30` full GPU batches (`3.076×` `sm_120`, `5.261×` `sm_86`, `2.143×` Metal vs `BUILTIN` — establishing the honest `--baseline steady` floor).
2. **Host Dispatch Micro-Batch Storm Fix & Fleet `LR_GPU_FLAGS` (`dd0e2cf`):** Fixing `should_skip_launch` (`solver.rs`) to coalesce `>= 2,048` (idle) / `>= 4,096` (in-flight) items while `!top_done` cut micro-batches by `80%–97%`, raised explicit `LR_GPU_REM` clamp to `10`, and updated `tools/fleet/server.py` default `LR_GPU_FLAGS` from stale `2876485` → `1735124037`.
3. **Lean `FastLogSgScratch`, `0 B`-Spill Cold Paths & Exact Resident Grid (`a5fd004`):** Cut per-warp SMEM by **`-25%`**, eliminated `sm_86` `nw12`'s `106 B / 152 B` local-memory spills → `0 B`, lifted `sm_120` occupancy to `24w / 20w / 20w` (`80 regs, 0 B spills`) and `sm_86` to `20w / 20w / 20w` (`96 regs`), and replaced the `3×`-oversubscribed `SMs * 48` grid with exact resident warps from `cudaOccupancyMaxActiveBlocksPerMultiprocessor`.
4. **Surgical `nw14` `24w/SM` + `sm_86` `unroll=4` (`4f59793`):** Trimming `FastLogSgScratch<14, 448>` by `64 B` (`4,032 B → 3,968 B`) lifted `nw14` on `sm_120` from `20w → 24w/SM` (`+8.8%` `nw14`); switching `sm_86` `LR_FASTLOG_UNROLL_K` from `1 → 4` lifted `8/8` primes on `office-1` (`+3.4%` geomean).
5. **Wave S6 `S6-Algo-Core` + CPU-Steal `MW-S5A` (`38ef88c` / `4095d41`):** Default ON under production `LR_GPU_FLAGS=1735124037` (clean A/B disable via bit `1 << 27 = 134217728` `no-s6-algo`) across both `cover_dfs.metal` and `cover_dfs.cu`:
   - `MW-S5A` gentle warm-start step schedule `base_sh = 2 + (wr >> 2)` (`25% → 12.5% → 6.25%`), eliminating `+50%` warm-start overshoot.
   - High-resolution `uint8_t` dual weights (`w0 = 96`, `halve > 240`, `0 B` extra SMEM), eliminating `old_wt >> (sh + 1) == 0` underflow.
   - Dual-orthogonal MRV tie-break (`min sg.w[t]` on post-`wgain` `refresh_min_deg`).
   - Tighter adaptive MW round caps (`sp == 0: 6`, `sp >= 1, rem >= 5: 12`).
   - Skip dead root sibling lookahead (`sp == 0, si > 0`) while preserving `si == 0` `child0-inh` capture.
   - Automatic `LR_WGAIN_STEP=7` (`MW-S5A`) for CPU-steal threads in `wgain.rs`/`solver.rs` (`+4.7%` vs `STEP=3`, `+2.4%` vs `STEP=1` on hybrid Metal).
   - Cuts search tree nodes by **`-14.4%` to `-36.0%`** on CUDA and **`-16.2%` to `-42.1%`** on Metal (`-27.1%` geomean).
6. **Wave S6 `S6-CUDA-SASS-Turbo` (`4095d41`):**
   - **B1:** Precomputed `sg.alive_w[w]` + hoisted `ld_o` / `ld_v` outside word loops.
   - **B2:** I-cache diet (`-29.7%` to `-33.1%` smaller SASS, `-82 KB` to `-111 KB`), hoisted `if (act)` (`-28%` to `-30%` `BSSY`), per-TU `__constant__ uint16_t c_lc_L[640]` (`LDC.U16`, `-83.4%` to `-85.7%` `LDG.E.U16`), eliminating `sm_86 nw14` spills (`12 B → 0 B`) while keeping `0 B` spills across `sm_120 nw12/14/16`.
   - **B3:** Direct sibling-to-sibling `D(prev) Δ D(cur)` lookahead delta (`-50%` lookahead `ATOMS.ADD`, `-59.3%` to `-66.0%` total `ATOMS.ADD`, removing `NEGATE=true` & `fastlog_restore_flushed_dwm`).
   - **B4:** `nw16` `MAX_STK = 5` (`4,512 B → 3,840 B`) lifting `sm_120` `nw16` from `20w → 24w/SM` (`+20%` occupancy, `maxSgs = 864`).

---

## 2. Wave-by-Wave Progression Across All 8 Track `G` Primes (`nw12`–`nw16`)

All CUDA benchmarks ran on a 100% idle cluster (`--threads 19 --gpu-pct 95`, `LR_GPU_FLAGS=1735124037`, `LR_GPU_BATCH=65536`, `LR_GPU_STEPS=1024`). Adaptive mode uses default `auto_gpu_rem` (`k = 18: rem=8`, `k >= 19: rem=9` on CUDA; `k <= 19: rem=8`, `k >= 20: rem=9` on Metal).

### 2.1 `cafe-1` — NVIDIA RTX 5060 Ti (`sm_120`, 36 SMs)

| Case (`nw`) | `BUILTIN` (`rem=8`) | **S1 `c8cc88d`** (`steady`) | **S3 `4f59793`** (Rec / Live) | **S6 `4095d41`** (`cap12`, `M/s`, `Δnodes`) | **PRIMARY: S6 vs `c8cc88d` (`steady`)** | **S6 vs `4f59793` (`gpu_ms`)** | **SECONDARY: S6 vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `5.31s` | `5.31s` | `4.65s` / `4.63s` | **`3.62s`** (`20.28`, `-17.0%`) | **`1.467×`** | `1.278×` (`1.364×`) | **`1.467×`** |
| `k18_p701` (`12`) | `3.76s` | `3.76s` | `3.28s` / `3.19s` | **`2.47s`** (`19.83`, `-21.4%`) | **`1.522×`** | `1.291×` (`1.404×`) | **`1.522×`** |
| `k19_p683` (`12`) | `10.55s` | `6.67s` | `6.24s` / `6.27s` | **`4.70s`** (`19.95`, `-15.2%`) | **`1.420×`** | `1.335×` (`1.352×`) | **`2.245×`** |
| `k19_p701` (`12`) | `9.28s` | `8.97s` | `7.84s` / `8.09s` | **`6.14s`** (`21.61`, `-16.9%`) | **`1.460×`** | `1.317×` (`1.322×`) | **`1.511×`** |
| `k20_p797` (`14`) | `11.97s` | `2.66s` | `2.15s` / `2.19s` | **`1.47s`** (`16.62`, `-36.0%`) | **`1.813×`** | `1.495×` (`1.598×`) | **`8.143×`** |
| `k20_p859` (`14`) | `16.42s` | `1.97s` | `1.57s` / `1.57s` | **`1.20s`** (`14.25`, `-35.1%`) | **`1.638×`** | `1.306×` (`1.495×`) | **`13.683×`** |
| `k21_p881` (`14`) | `16.73s` | `1.90s` | `1.51s` / `1.48s` | **`1.09s`** (`14.70`, `-35.5%`) | **`1.739×`** | `1.357×` (`1.495×`) | **`15.349×`** |
| `k21_p941` (`16`) | `14.54s` | `0.98s` | `0.92s` / `0.94s` | **`0.78s`** (`10.90`, `-14.4%`) | **`1.257×`** | `1.206×` (`1.494×`) | **`18.641×`** |
| **Sum / Geomean** | **`88.56s`** | **`32.22s`** (`1.000×`) | `28.15s` / `28.37s` | **`21.48s`** *(cap10: `21.34s`)* | **`1.530×`** *(cap10: **`1.562×`**)* | **`1.321×`** (**`1.438×`**) | **`4.706×`** *(cap10: `4.805×`)* |

### 2.2 `office-1` — NVIDIA RTX 3070 Ti (`sm_86`, 48 SMs)

| Case (`nw`) | `BUILTIN` (`rem=8`) | **S1 `c8cc88d`** (`ad` / `r9`) | **S3 `4f59793`** (Rec / Live) | **S6 `4095d41`** (`cap12`, `M/s`, `Δnodes`) | **PRIMARY: S6 vs `c8cc88d` (`ad` / `r9`)** | **S6 vs `4f59793` (`gpu_ms`)** | **SECONDARY: S6 vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `7.26s` | `7.26s` / `9.35s` | `6.75s` / `6.16s` | **`4.73s`** (`15.59`, `-16.7%`) | **`1.534×`** / `1.977×` | `1.301×` (`1.389×`) | **`1.533×`** |
| `k18_p701` (`12`) | `4.45s` | `4.45s` / `6.70s` | `3.97s` / `4.11s` | **`2.80s`** (`17.71`, `-20.4%`) | **`1.591×`** / `2.393×` | `1.469×` (`1.393×`) | **`1.592×`** |
| `k19_p683` (`12`) | `21.50s` | `8.28s` | `8.26s` / `8.45s` | **`7.07s`** (`13.25`, `-15.3%`) | **`1.170×`** | `1.194×` (`1.308×`) | **`3.039×`** |
| `k19_p701` (`12`) | `15.59s` | `11.43s` | `11.79s` / `12.76s` | **`9.23s`** (`14.42`, `-18.0%`) | **`1.238×`** | `1.382×` (`1.266×`) | **`1.689×`** |
| `k20_p797` (`14`) | `49.88s` | `3.08s` | `2.50s` / `2.63s` | **`1.69s`** (`14.57`, `-35.3%`) | **`1.825×`** | `1.559×` (`1.551×`) | **`29.556×`** |
| `k20_p859` (`14`) | `40.05s` | `2.37s` | `1.94s` / `1.93s` | **`1.35s`** (`12.76`, `-34.9%`) | **`1.760×`** | `1.435×` (`1.463×`) | **`29.740×`** |
| `k21_p881` (`14`) | `40.52s` | `2.17s` | `1.82s` / `1.79s` | **`1.30s`** (`12.34`, `-35.4%`) | **`1.666×`** | `1.372×` (`1.464×`) | **`31.112×`** |
| `k21_p941` (`16`) | `36.43s` | `1.10s` | `1.00s` / `1.08s` | **`0.75s`** (`11.40`, `-14.5%`) | **`1.475×`** | `1.453×` (`1.377×`) | **`48.860×`** |
| **Sum / Geomean** | **`215.69s`** | **`40.14s` / `44.48s`** | `38.04s` / `38.91s` | **`28.92s`** | **`1.516×` ad / `1.647×` r9** | **`1.392×`** (**`1.399×`**) | **`7.998×`** |

### 2.3 Apple M5 Max Metal (`--threads 6 --gpu-pct 95`, 40-Core GPU)

| Case (`nw`) | `BUILTIN` (`rem=8`) | **S1 `c8cc88d`** (`steady`) | **S3 `4f59793`** (Idle / Live `no-s6`) | **S6 `38ef88c`–`4095d41`** (Rep 2 / Rep 1) | **PRIMARY: S6 vs `c8cc88d` (`steady`)** | **Deterministic `gpu_ms` (`4f → S6`)** | **SECONDARY: S6 vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `9.39s` | `8.49s` | `8.47s` / `9.74s` | **`6.32s`** / `6.46s` | **`1.343×`** | `1.398×` (`-16.2%` nd) | **`1.486×`** |
| `k18_p701` (`12`) | `6.30s` | `5.29s` | `5.68s` / `6.28s` | **`4.16s`** / `4.37s` | **`1.271×`** | `1.550×` (`-25.6%` nd) | **`1.512×`** |
| `k19_p683` (`12`) | `11.13s` | `10.86s` | `10.00s` / `10.95s` | **`7.55s`** / `7.72s` | **`1.439×`** | `1.697×` (`-0.9%` nd) | **`1.475×`** |
| `k19_p701` (`12`) | `14.97s` | `14.76s` | `13.58s` / `14.82s` | **`10.38s`** / `10.57s` | **`1.423×`** | `1.495×` (`-19.6%` nd) | **`1.443×`** |
| `k20_p797` (`14`) | `10.77s` | `3.80s` | `3.62s` / `3.93s` | **`2.57s`** / `2.59s` | **`1.480×`** | `1.814×` (`-42.1%` nd) | **`4.192×`** |
| `k20_p859` (`14`) | `10.27s` | `2.93s` | `2.80s` / `3.05s` | **`2.10s`** / `2.17s` | **`1.392×`** | `1.633×` (`-41.8%` nd) | **`4.881×`** |
| `k21_p881` (`14`) | `11.02s` | `2.64s` | `2.60s` / `2.86s` | **`1.87s`** / `1.92s` | **`1.413×`** | `1.142×` (`-41.7%` nd) | **`5.900×`** |
| `k21_p941` (`16`) | `10.23s` | `1.31s` | `1.34s` / `1.35s` | **`0.98s`** / `1.00s` | **`1.338×`** | `1.654×` (`-18.1%` nd) | **`10.445×`** |
| **Sum / Geomean** | **`84.07s`** | **`50.09s`** (`1.000×`) | `48.10s` / `52.97s` | **`35.93s`** / `36.82s` | **`1.386×`** *(Rep 1: `1.351×`)* | **`1.535×`** (`-27.1%` nd) | **`2.968×`** *(Rep 1: `2.893×`)* |

---

## 3. `nvcc --ptxas-options=-v`, `cuobjdump -sass` & Live `GPUDBG` Before vs After (`sm_120` & `sm_86`)

All 6 `__noinline__` cold-path helpers compile with **`0 B` stack frame and `0 B` spills** on both `sm_120` and `sm_86`. On `sm_120`, Wave S6 `S6-CUDA-SASS-Turbo` shrank total SASS code size by **`-29.7%` to `-33.1%`** (`-82 KB` to `-111 KB`), cut `ATOMS.ADD` by **`-59.3%` to `-66.0%`** (`386–462 → 157`), cut `LDG.E.U16` by **`-83.4%` to `-85.7%`** (`464–540 → 77` via per-TU `__constant__ c_lc_L`), and cut `BSSY` by **`-28.0%` to `-30.4%`**.

### 3.1 `cafe-1` / `cafe-2` — RTX 5060 Ti (`sm_120`, 36 SMs, `optinSMEM = 101,376 B`)

| Kernel (`fastlog`) | Metric | **Before (`d371d49` / `c8cc88d`)** | **After (`4095d41`, Deployed)** | Delta |
|---|---|---:|---:|---:|
| **`nw12`** | `regs` / `stack` / `spill st,ld` | `96` / `152 B` / `4 B, 4 B` | **`80` / `0 B` / `0 B, 0 B`** | `-16 regs`, **`0 B` spills/stack** |
| | `scratchB` (`wpb`) / `activeWarps/SM` (`occ`) | `4,816 B` (`4w`) / `20w` (`41.7%`) | **`3,552 B`** (`4w`) / **`24w` (`50.0%`)** | `-26.2%` SMEM, **`+20.0%` occ** |
| | Persistent `maxSgs` / SASS size | `1,728` / `277.1 KB` *(S3)* | **`864`** / **`194.9 KB`** | Exact resident, **`-29.7%` SASS** |
| **`nw14`** | `regs` / `stack` / `spill st,ld` | `116` / `144 B` / `0 B, 0 B` | **`80` / `0 B` / `0 B, 0 B`** | `-36 regs`, **`0 B` spills/stack** |
| | `scratchB` (`wpb`) / `activeWarps/SM` (`occ`) | `5,328 B` (`4w`) / `16w` (`33.3%`) | **`3,968 B`** (`4w`) / **`24w` (`50.0%`)** | `-25.5%` SMEM, **`+50.0%` occ!** |
| | Persistent `maxSgs` / SASS size | `1,728` / `308.2 KB` *(S3)* | **`864`** / **`208.9 KB`** | Exact resident, **`-32.2%` SASS** |
| **`nw16`** | `regs` / `stack` / `spill st,ld` | `114` / `144 B` / `0 B, 0 B` | **`80` / `0 B` / `0 B, 0 B`** | `-34 regs`, **`0 B` spills/stack** |
| | `scratchB` (`wpb`) / `activeWarps/SM` (`occ`) | `5,840 B` (`4w`) / `16w` (`33.3%`) | **`3,840 B`** (`4w`) / **`24w` (`50.0%`)** | `-34.2%` SMEM, **`+50.0%` occ!** |
| | Persistent `maxSgs` / SASS size | `1,728` / `334.6 KB` *(S3)* | **`864`** / **`223.9 KB`** | Exact resident, **`-33.1%` SASS** |

### 3.2 `office-1` — RTX 3070 Ti (`sm_86`, 48 SMs, `optinSMEM = 101,376 B`)

| Kernel (`fastlog`) | Metric | **Before (`d371d49` / `c8cc88d`)** | **After (`4095d41`, Deployed, `unroll 4`)** | Delta |
|---|---|---:|---:|---:|
| **`nw12`** | `regs` / `stack` / `spill st,ld` | `96` / `192 B` / **`106 B, 152 B`** | **`96` / `0 B` / `0 B, 0 B`** | **`-100%` spills + `4×` unroll!** |
| | `scratchB` (`wpb`) / `activeWarps/SM` (`occ`) | `4,816 B` (`4w`) / `20w` (`41.7%`) | **`3,552 B`** (`4w`) / **`20w` (`41.7%`)** | `-26.2%` SMEM |
| | Persistent `maxSgs` | `2,304` (`2.4×` oversubscribed) | **`960`** (`1.0×` exact resident) | Fixes `tail-spill` trigger |
| **`nw14`** | `regs` / `stack` / `spill st,ld` | `128` / `160 B` / `20 B, 20 B` | **`96` / `0 B` / `0 B, 0 B`** *(was `12 B` in S3!)* | `-32 regs`, **`-100%` spills!** |
| | `scratchB` (`wpb`) / `activeWarps/SM` (`occ`) | `5,328 B` (`4w`) / `16w` (`33.3%`) | **`3,968 B`** (`4w`) / **`20w` (`41.7%`)** | `-25.5%` SMEM, **`+25.0%` occ** |
| | Persistent `maxSgs` | `2,304` (`3.0×` oversubscribed) | **`960`** (`1.0×` exact resident) | Fixes `tail-spill` trigger |
| **`nw16`** | `regs` / `stack` / `spill st,ld` | `128` / `160 B` / `20 B, 20 B` | **`96` / `8 B` / `8 B, 8 B`** | `-32 regs`, `-60%` spills |
| | `scratchB` (`wpb`) / `activeWarps/SM` (`occ`) | `5,840 B` (`4w`) / `16w` (`33.3%`) | **`3,840 B`** (`4w`) / **`20w` (`41.7%`)** | `-34.2%` SMEM, **`+25.0%` occ** |
| | Persistent `maxSgs` | `2,304` (`3.0×` oversubscribed) | **`960`** (`1.0×` exact resident) | Fixes `tail-spill` trigger |

---

## 4. Complete Falsification / Graveyard Table (Reverted or Disabled Experiments)

Every hypothesis was implemented, parity-verified, and empirically A/B-tested on live hardware; every regressor was cleanly reverted or kept off by default:

| Hypothesis / Experiment | Wave | Live Hardware Result | Root Cause (Why NO-GO) |
|---|---|---|---|
| **Hybrid CPU-prefix `LR_DUALINH` + `LR_DIFIX`** (`rem >= gpu_rem`) | S1 (`c8cc88d`) | **`0.294×–0.556×`** (`1.8×–3.4×` slower on Metal & `sm_120`; `4/8–5/8` timeouts at `R=10`) | Fractional LP frontier lies strictly below `gpu_rem` (`99.65%–100%` of prefix nodes have $z^* < \text{rem}$); `2.3–5.3 ms` LP / `20 µs` repair is `5×–1,000×` slower than solving an entire `rem=9` subtree on GPU (`1.5–4.3 µs`), starving the GPU frontier. Kept env-gated (`off` by default). |
| **`O4`/`O5` inside CUDA `fastlog`** | S1 (`d371d49`) | Cuts only `0.53%–4.56%` GPU nodes; **slower wall-clock** (`4.49s → 4.80s`) | Disables `LogCDFS` and adds per-node overhead that outweighs the tiny `< 5%` node cut at `rem <= 9`. |
| **Auto `auto_gpu_rem = 10`** (`k = 21`) | S2 (`dd0e2cf`) | **`0.837×`** Metal, **`0.992×`** `sm_120`, **`0.883×`** `sm_86` (`k21_p881` regressed `-9%` to `-20%` on all 3 GPUs) | `2.2×–4.2×` more `step_budget=1024` overflow batches, `+4.0%–7.5%` node growth (forfeiting CPU `pattab` warm weights at `rem=10`), and sparser initial frontier. Explicit `LR_GPU_REM=10` remains supported (`raw_rem.clamp(2, 10)`). |
| **`uint16_t g[MAX_H]`** (packed-u32 `atomicAdd` or atomic-free + `__syncwarp()`) | S2 (`a5fd004`) | **`2.1×` slower** (packed `atomicAdd`) / **`-35%` IPC** (atomic-free `u16`) despite `28w/SM` | Consecutive `t` map to consecutive `v`, causing guaranteed 2-way 32-bit word atomic collisions + 16-way `alive_w` bank conflicts (Variant A) or 24-cycle SMEM stall + `WARPSYNC` per `pos` (Variant B). Native `int32_t g` 4× fire-and-forget `ATOMS.ADD` won decisively. |
| **16-Lane Sub-Warp Cooperative DFS (`SW16`)** | S3 (`4f59793`) | **`2.50×` slower** on `sm_120` (`7.5` vs `18.9 M/s`), **`2.28×` slower** on `sm_86` (`6.3` vs `14.4 M/s`), despite `8/8` parity & `0 B` spills | Intra-warp SIMT half-warp divergence serializes the two 16-lane DFS trees (`50%` ALU width), `MAX_H` scans double trip count (`stride 16` vs `32`), and physical warps/SM halve (`24w → 14w/SM`). |
| **Sparse `uc` compaction + `__noinline__ fastlog_refresh_min_deg` + `MAX_STACK=8`** | S3 (`4f59793`) | **`-3.1%` slower** on `sm_120` (`29.03s → 30.05s`), **`-8.3%` slower** on `sm_86` (`40.85s → 44.45s`) | `early_deg` (`1` or `3`) already exits after 1–2 words; SMEM `uc_buf` write/sync/read + `__noinline__` ABI overhead + `sm_86` spills (`34 B / 22 B`) hurt every prime. |
| **Device-side log-coordinate work-stealing ring (`d_ring`, `LR_GPU_RING=1`)** | S3 (`4f59793`) | Cuts host overflow `99.6%` (`226k → <1k`), **but** drops pure GPU M/s `-3.5%` to `-4.5%` on every prime (net `-5.5%` `sm_120`, `-6.3%` `sm_86`) | Idle warps spinning in `__nanosleep(128)` add active kernel time + L2 coherence traffic on `ring_tail/head`, and stolen frames lose cached `stk_sib_vd` lookahead + `w_warm` weights. |
| **`sm_120` `nw12` `28w/SM`** (`7 blks × 4w`, `72 regs`) | S3 (`4f59793`) | **`-0.8%` slower** (`22.66s` vs `22.48s` on 4 `nw12` primes) | `20 B` local-memory spills + `MAX_STACK=8` offset the `+16.7%` warp count boost. |
| **Hot-loop `__noinline__` (`NOINLINE_SPARSE_ADD=1` / `INLINE_FLUSH=0`)** | S6 (`4095d41`) | Forced **`162 B / 260 B`** (`LDL=67, STL=45`) and **`104 B / 148 B`** (`LDL=37, STL=27`) caller-saved spills for only `13–21 KB` code reduction | Placing `__noinline__` calls inside hot `wgain`/lookahead loops triggers heavy CUDA ABI caller-saved register spills. Kept `NOINLINE_SPARSE_ADD=0, INLINE_FLUSH=1` (`0 B` spills). |
| **CPU-steal `LR_WGAIN_STEP=3`** | S6 (`38ef88c`) | **`0.978×`** vs `STEP=1` (`-2.2%`), **`-4.7%`** slower than `STEP=7` (`MW-S5A`) | Aggressive early decay inflates CPU-steal nodes/item by `+10%–18%`; `LR_WGAIN_STEP=7` (`MW-S5A`) won decisively (`7/8` primes). |

---

## 5. Production Deployment, SHA-256 Manifest & Live Bit-Exact Parity Proof

### 5.1 Final Production Cluster Build & Atomic Deployment (`HEAD = 4095d41`)

Built cleanly from `HEAD = 4095d41` (`%USERPROFILE%\lr-deploy-s7` on `cafe-1`, `RUSTFLAGS="-C target-cpu=x86-64-v3"`, CUDA 13.5, **`0` errors, `0` warnings** for both `sm_120` and `sm_86`), verified with **`98/98`** local Metal/CPU unit tests PASS + **`72/72`** CUDA release unit tests PASS (`71/72` parallel under live fleet load + `1/1` `test_timeout_reports_timeout_with_partial_survivors` standalone `0.06s`, `3` ignored benchmarks, `0` failed), and deployed atomically (`lr-solver-fast.exe.new` → `Move-Item -Force`) with **zero interruption** to the active `lr_tree_pure.exe 18 71` cherry campaign and `LRFleetWorker --util-pct 95` daemons:

| Node | GPU (`Arch`) | Deployed Binary Path | SHA-256 (Verified Live) | `LRFleetWorker` Status |
|---|---|---|---|---|
| **`cafe-1`** | RTX 5060 Ti (`sm_120`) | `%USERPROFILE%\lr-fleet\lr-solver-fast.exe` | `3954c20ff8d2b9184b22995e24898011f1195d3ae46263be16f1eb773e970015` | **Running** (`--util-pct 95`, `19T`, zero interruption) |
| **`cafe-2`** | RTX 5060 Ti (`sm_120`) | `%USERPROFILE%\lr-fleet\lr-solver-fast.exe` | `3954c20ff8d2b9184b22995e24898011f1195d3ae46263be16f1eb773e970015` *(exact match)* | **Running** (`--util-pct 95`, `19T`, zero interruption) |
| **`office-1`** | RTX 3070 Ti (`sm_86`) | `%USERPROFILE%\lr-fleet\lr-solver-fast.exe` | `c24301efac76e35d7d5fb3155b886ce8e16d7eb1452724e889e6dd2877609fc0` | **Running** (`--util-pct 95`, `19T`, zero interruption) |

### 5.2 Live Deployed Bit-Exact `--parity` (`scripts/bench_solver_1_5x.py --parity` vs `--ref-cpu`)

Executed directly against the live deployed `HEAD = 4095d41` production binaries on `cafe-1` (`%USERPROFILE%\lr-fleet\lr-solver-fast.exe`) and `office-1` (`%USERPROFILE%\lr-fleet\lr-solver-fast.exe`), plus Apple M5 Max Metal:

| Case | `k` | `p` | `nw` | `ref_l1` | `cand_l1` | Exact 128-bit `l1_hash` | Deployed `cafe-1 sm_120` | Deployed `office-1 sm_86` | Metal M5 Max |
|---|---:|---:|---:|---:|---:|---|---|---|---|
| `par_k12_p67` | 12 | 67 | 4 | `38,134` | `38,134` | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** (`0.29s`) | **PASS** (`0.74s`) | **PASS** |
| `par_k13_p179` | 13 | 179 | 4 | `108,906` | `108,906` | `160857f301083cafe9ce3a4a696282b7` | **PASS** (`0.24s`) | **PASS** (`0.26s`) | **PASS** |
| `par_k14_p167` | 14 | 167 | 4 | `305,971` | `305,971` | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** (`0.92s`) | **PASS** (`0.99s`) | **PASS** |
| `par_k15_p59` | 15 | 59 | 4 | `19,188` | `19,188` | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** (`10.34s`) | **PASS** (`18.03s`) | **PASS** |
| `par_k18_p647` | 18 | 647 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) | **PASS** |
| `par_k19_p683` | 19 | 683 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) | **PASS** |
| `par_k20_p797` | 20 | 797 | 14 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.02s`) | **PASS** |
| `par_k21_p941` | 21 | 941 | 16 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) | **PASS** |
| **Summary** | | | | | | **100% Bit-Exact** | **`8/8 PASS`** | **`8/8 PASS`** | **`8/8 PASS`** |

---

## 6. Campaign C Follow-On Closeout (`>= +30%` Over `4095d41`, Deployed at `ded5d4b`)

Campaign C stacked a second **`>= 1.30×` (`+30%`) TRUE pure steady-state wall-clock speedup** directly on top of Campaign B `4095d41` (`--baseline s6`, exact `PROD_SOLVER_ENV`, zero `--env` overrides, zero `-D` flags, untouched `build.rs`, `0` regressions on `8/8` primes across all 3 GPUs), bringing cumulative steady-state speedup over Wave S1 `c8cc88d` to **`~2.02×–2.07×` (`sm_120`)** and **`~2.00×–2.05×` (`sm_86`)**.

- **Detailed Wave Reports:** Wave C2 Metal + Host Tail-Drain [`ideas/RESULTS_c2_metal_host.md`](RESULTS_c2_metal_host.md) (`de35773`) · Wave C2 CUDA Occupancy [`ideas/RESULTS_c2_cuda_algo_sass.md`](RESULTS_c2_cuda_algo_sass.md) (`7a78cca`) · Wave C3 Final `>= 1.30×` Breakthrough [`ideas/RESULTS_c3_break_130.md`](RESULTS_c3_break_130.md) (`ded5d4b`).

| Platform (Hardware) | `4095d41` (`s6` Rec / Live) | **Campaign C Final (`ded5d4b`)** | **Campaign C vs `4095d41`** (`sum` / `gm`) | **Cumulative vs `c8cc88d`** (`B × C`) | Live Parity & Tests |
|---|---:|---:|---:|---:|---|
| **`cafe-1` / `cafe-2`** (`RTX 5060 Ti sm_120`) | `21.48s` / `21.630s` | **`16.01s`** live deployed *(iso: `15.970–16.373s`, `22.53 M/s` gm)* | **`1.342×` sum / `1.360×` gm** live *(`1.322×–1.354×` iso)* | **`~2.02×–2.07×`** | **`8/8 PASS`** live · **`72/72` CUDA** |
| **`office-1`** (`RTX 3070 Ti sm_86`) | `28.92s` / `28.270s` | **`21.410s` / `21.430s`** iso *(`wall_gm 1.9163–1.9250s`)* | **`1.320×` live / `1.351×` rec** *(`1.305×–1.311×` gm)* | **`~2.00×–2.05×`** | **`8/8 PASS`** live |
| **Apple M5 Max** (40-core Metal, `6T`) | `36.05s` / `36.62s` | **`30.25s` / `30.57s`** (`F_A_top3_rtv`) | **`1.200×` wall / `1.410×` `gpu_ms`** | **`~1.66×` wall / `~2.16×` `gpu_ms`** | **`8/8 PASS`** · **`99/99` local** |

### Winning Campaign C Architecture & Live Deployed Manifest (`ded5d4b`)
- **CUDA Kernel & Host Pipeline (`ded5d4b`):** `32w/SM` `nw12` (`64r`) & `28w/SM` `nw14/16` (`72r, 0 B` spills) on `sm_120`, `24w/SM` (`80r`) on `sm_86`; nearest-integer `u8` weight decay (`LR_C3_U8_ROUND=1`, `-3.26M` nodes, `0` extra regs/spills); runtime arch-aware SM dispatch (`lr_cuda_sm_major() >= 12`: `nw12_rem8=true`, `tail_floor=4096`, `rescue=2048` on `sm_120`; `nw12_rem8=false`, `tail_floor=8192`, `rescue=4096` on `sm_86`); `TOP_STEAL` + `OV_SPLIT` + `RESCUE` frontier pipeline; `CPU_TURBO` + `ADAPT=2` + `STEP_BOOST=1536`; coalesced lazy `d_legacy_slab` + async parallel `lr_cuda_prewarm` / `gpu_coord` startup overlap.
- **Metal (`de35773`):** `F_A_top3_rtv` packed lane-private `u16` duals (`-408..-536 B/SG` SMEM), `reg_topv`, `no-cvu` dual-gain ordering, `B1-symdiff`, direct sibling lookahead, and `TOP3_EXTRACT`.
- **Live Atomic Deployment (`LRFleetWorker --util-pct 95`, `0` warnings, `8/8` live `--parity` PASS on both GPUs):**
  - `cafe-1` & `cafe-2` (`sm_120`): `%USERPROFILE%\lr-fleet\lr-solver-fast.exe` — SHA-256 `c71ee267...` (`31,193,088 B`; live isolated sanity **`16.01s`** = `1.342×` sum / `1.360×` gm vs `4095d41`).
  - `office-1` (`sm_86`): `%USERPROFILE%\lr-fleet\lr-solver-fast.exe` — SHA-256 `c71d3104...` (`16,719,872 B`).
  - All 3 PCs (`x86-64-v3`): `lr_tree_pure.exe` (`fb3e42c` coupled multi-divisor dyadic `WShift`) — SHA-256 `83ba31bf...` (`446,976 B`).

---

## 7. Campaign E Follow-On Closeout (`+39%` to `+48%` Over `ded5d4b`, Deployed at `7f7e327`)

Campaign E Wave E2 (`HEAD = 7f7e327`, zero `--env` overrides, zero `-D` compile flags, untouched `build.rs`) stacked Wave E1 CUDA/WDDM microarchitecture (`e1_champ`) directly with the net-winning Wave E1 algorithmic levers (`FAST_REM2` parity fix + incremental-`cvu` `P18 + P19 + CAND8` CPU prefix + lock-free thread-local parent-deduplicated `CPU_WARM_W` + `PRE_STEP7`, dropping `RPROP1` after live ablation showed spill/ALU regressions across all 3 GPUs). Cumulative TRUE pure steady-state speedup over Wave S1 `c8cc88d` now reaches **`~2.91×` (`sm_120`)**, **`~2.61×` ad / `~2.89×` r9 (`sm_86`)**, and **`~1.84×` wall / `~2.71×` GPU (Metal)** across the expanded **5-PC GPU fleet** (`cafe-1..4` + `office-1`).

- **Full Campaign E Report:** [`ideas/RESULTS_e2_solver_20pct.md`](RESULTS_e2_solver_20pct.md) (Wave E1 blueprints: [`ideas/RESEARCH_e1_cuda_20pct.md`](RESEARCH_e1_cuda_20pct.md) `5e02af6`, [`ideas/RESEARCH_e1_algo_20pct.md`](RESEARCH_e1_algo_20pct.md) `c1d97d7`).

| Platform (Hardware) | `ded5d4b` (C3 Rec / Live Iso) | **Campaign E Final (`7f7e327`)** | **Campaign E vs `ded5d4b`** (`wall_sum` / `wall_gm`) | **Cumulative vs `c8cc88d`** (`B × C × E`) | Parity & Unit Tests |
|---|---:|---:|---:|---:|---|
| **`cafe-1..4`** (`RTX 5060 Ti sm_120`, 19T) | `16.366s` / `16.292s` (`16.01s` live) | **`11.087s` med / `11.142s` live** (`-12.3%` nodes) | **`1.476×` / `1.485×`** *(vs live iso `1.470×`)* | **`~2.91×`** | **`8/8 PASS`** · **`93/93` CUDA** |
| **`office-1`** (`RTX 3070 Ti sm_86`, 19T) | `21.410s` / `21.951s` | **`15.408s` med / `15.699s` live** (`-10.2%` nodes) | **`1.390×`–`1.425×` / `1.463×`–`1.512×`** | **`~2.61×` ad / `~2.89×` r9** | **`8/8 PASS`** |
| **Apple M5 Max** (40-core Metal, `6T`) | `31.642s` (interleaved) | **`28.637s`** (`29.379s` GPU, `-12.4%` nodes) | **`1.105×` wall / `1.254×` GPU** | **`~1.84×` wall / `~2.71×` GPU** | **`16/16 PASS`** · **`99/99` local** |

- **Key Winning Levers (`7f7e327`):** `SM86_28W` (`28w/SM`, `72r`, `+16.7%` Ampere SM occupancy) + `LOCAL_IN_SMEM`; `WREG_BALLOT` + SWAR halving; `SPARSE_V4 + SPARSE_T4` (`uint4` constant loads, `#pragma unroll 1`); `EXTRACT_FAST + EX_BRANCHLESS` + `TOPV2X` + `CH_CAP=64`; WDDM zero-copy `ZC_OUT` + `SMALL_BUF` + unit-test-safe `FAST_INIT`; `FAST_REM2` `{u, u}` multiset parity fix; incremental-`cvu` `P18 + P19 + CAND8`; lock-free `CPU_WARM_W` (`0 B` `GpuWorkItem` growth, `0` extra GPU registers/spills) + Metal `PRE_STEP7`; **`32/32 PASS`** live 128-bit `l1_hash` parity (`8/8` `cafe-1`, `8/8` `office-1`, `8/8` Metal default, `8/8` Metal `LR_FAST_REM2=1`).
