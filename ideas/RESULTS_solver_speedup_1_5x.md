# Campaign B Closeout Report — `lr-solver` `>= 1.50×` Wall-Clock Speedup (`k = 18..21`, `nw12`–`nw16`)

**Date:** 2026-12-11  
**Final Deployed Commit:** `4f59793` (`s3(cuda-subwarp16-ring): nw14 24w/SM sm_120 (+8.8%) & unroll=4 sm_86 (+3.4%) + SW16/d_ring falsification`)  
**Benchmark Harness:** [`scripts/bench_solver_1_5x.py`](../scripts/bench_solver_1_5x.py) (8-prime Track `G` suite, `k = 18..21`, `nw12`–`nw16`, `--threads 19 --gpu-pct 95` on CUDA / `--threads 6 --gpu-pct 95` on Metal)  
**Detailed Wave Reports:**
- Wave S1 Profiling & Harness: [`ideas/PROFILE_solver_1_5x.md`](PROFILE_solver_1_5x.md) (`d371d49`)
- Wave S1 Auto `LR_GPU_REM` & `DUALINH` Go/No-Go: [`ideas/RESULTS_s1_dualinh_gpu.md`](RESULTS_s1_dualinh_gpu.md) (`c8cc88d`)
- Wave S2 Host Dispatch & Fleet Flags: [`ideas/RESULTS_s2_host_dispatch.md`](RESULTS_s2_host_dispatch.md) (`dd0e2cf`)
- Wave S2 CUDA Occupancy, Spill Elimination & Exact Resident Grid: [`ideas/RESULTS_s2_cuda_occupancy.md`](RESULTS_s2_cuda_occupancy.md) (`a5fd004`)
- Wave S3 `nw14` `24w/SM`, `sm_86 unroll=4`, and `SW16`/`d_ring` Falsification: [`ideas/RESULTS_s3_subwarp16.md`](RESULTS_s3_subwarp16.md) (`4f59793`)

---

## 1. Executive Summary

Campaign B targeted a **`>= 1.50×`** wall-clock speedup on production Track `G` large primes (`k = 18..21`, `nw12`–`nw16`) with **100% bit-exact 128-bit `l1_hash` parity** against the scalar `--ref-cpu` oracle. The deployed `HEAD = 4f59793` winner exceeds that target by **`2.4×–3.9×`** on CUDA and **`1.46×`** on Metal, with **zero regressions on any prime or GPU**:

| Platform (Hardware) | `BUILTIN` 8-Prime Sum | Deployed `4f59793` Sum (Adaptive) | **8-Prime Geomean vs `BUILTIN`** | **Pure Steady-State Kernel Gain over `LR_GPU_REM=9`** | Peak Prime Speedup (`k21_p941`) |
|---|---:|---:|---:|---:|---:|
| **`cafe-1` / `cafe-2`** (`RTX 5060 Ti sm_120`, 36 SMs) | `88.56s` | **`28.15s`** (`28.72s` r9) | **`3.578×`** (`3.516×` r9) | **`+16.3%`** (`1.163×` ad / `1.151×` r9; **`+23.8%`** `nw14`!) | **`15.868×`** (`14.54s → 0.92s`) |
| **`office-1`** (`RTX 3070 Ti sm_86`, 48 SMs) | `215.69s` | **`38.04s`** (`39.24s` r9) | **`5.856×`** (`5.660×` r9) | **`+16.6%`** (`1.166×` r9 / `1.113×` ad; **`+19–24%`** `nw14`!) | **`36.330×`** (`36.43s → 1.00s`) |
| **Apple M5 Max** (40-core Metal, `6T`) | `84.07s` | **`48.10s`** | **`2.192×`** | `+2.3%` host-dispatch (`dd0e2cf`) on top of `auto_gpu_rem=9` | **`7.658×`** (`10.23s → 1.34s`) |

### What Delivered the Gains (Four Compounding Wins)
1. **Eliminating the `k = 19..21` Handoff Cliff (`c8cc88d`):** Raising `auto_gpu_rem` from `8 → 9` for `k >= 19` (CUDA) / `k >= 20` (Metal) cut GPU work items by **`92.7%–95.1%`** and collapsed `6,575–21,045` starved micro-batches down to `5–30` full GPU batches (`3.076×` `sm_120`, `5.261×` `sm_86`, `2.120×` Metal).
2. **Host Dispatch Micro-Batch Storm Fix & Fleet `LR_GPU_FLAGS` (`dd0e2cf`):** Fixing `should_skip_launch` (`solver.rs`) to coalesce `>= 2,048` (idle) / `>= 4,096` (in-flight) items while `!top_done` cut micro-batches by `80%–97%` under prefix starvation (`+2.3%` Metal to `2.192×`), raised explicit `LR_GPU_REM` clamp to `10`, and updated `tools/fleet/server.py` default `LR_GPU_FLAGS` from stale `2876485` → `1735124037` (`+5.1%`).
3. **Lean `FastLogSgScratch`, `0 B`-Spill `__noinline__` Cold Paths & Exact Resident Grid (`a5fd004`):** Cut per-warp SMEM by **`-25%`**, eliminated `sm_86` `nw12`'s **`106 B / 152 B` local-memory spills → `0 B`**, lifted `sm_120` occupancy to `24w / 20w / 20w` (`80 regs, 0 B spills`) and `sm_86` to `20w / 20w / 20w` (`96 regs`), and replaced the `3×`-oversubscribed `SMs * 48` grid with exact resident warps from `cudaOccupancyMaxActiveBlocksPerMultiprocessor` (`+13.6%` `sm_120`, `+12.7%` `sm_86`).
4. **Surgical `nw14` `24w/SM` + `sm_86` `unroll=4` (`4f59793`):** Trimming `FastLogSgScratch<14, 448>` by `64 B` (`4,032 B → 3,968 B`) cleared `sm_120`'s `1 KB/blk` driver SMEM reservation, lifting `nw14` from `20w → 24w/SM` (`+8.8%` `nw14` wall-clock on `cafe-1`); switching `sm_86` `LR_FASTLOG_UNROLL_K` from `unroll 1 → unroll 4` lifted **8/8 primes** on `office-1` by `+3.3%` to `+5.7%` pure GPU M/s (`+3.4%` wall-clock geomean).

---

## 2. Wave-by-Wave Progression Across All 8 Track `G` Primes (`nw12`–`nw16`)

All CUDA benchmarks ran on a 100% idle cluster (`--threads 19 --gpu-pct 95`, `LR_GPU_FLAGS=1735124037`, `LR_GPU_BATCH=65536`, `LR_GPU_STEPS=1024`). Adaptive mode uses default `auto_gpu_rem` (`k = 18: rem=8`, `k >= 19: rem=9` on CUDA; `k <= 19: rem=8`, `k >= 20: rem=9` on Metal).

### 2.1 `cafe-1` — NVIDIA RTX 5060 Ti (`sm_120`, 36 SMs)

| Case (`nw`) | `BUILTIN` (`rem=8`) | **S1 `c8cc88d`** (Adaptive) | **S2 `a5fd004`** (Adaptive) | **S3 `4f59793`** (Adaptive, `tot M/s` / `gpu M/s`) | **S3 vs S1** (Pure Kernel) | **S3 vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `5.31s` (`16.74`) | `5.31s` (`16.74`) | `4.57s` (`19.35`) | **`4.65s`** (`19.06` / `17.82`) | `1.142×` | **`1.141×`** |
| `k18_p701` (`12`) | `3.76s` (`16.67`) | `3.76s` (`16.67`) | `3.27s` (`19.07`) | **`3.28s`** (`18.99` / `18.19`) | `1.146×` | **`1.145×`** |
| `k19_p683` (`12`) | `10.55s` (`10.22`) | `6.67s` (`16.54`) | `6.12s` (`17.99`) | **`6.24s`** (`17.71` / `17.42`) | `1.069×` | **`1.691×`** |
| `k19_p701` (`12`) | `9.28s` (`16.30`) | `8.97s` (`17.83`) | `8.09s` (`19.75`) | **`7.84s`** (`20.28` / `18.16`) | `1.144×` | **`1.184×`** |
| `k20_p797` (`14`) | `11.97s` (`4.04`) | `2.66s` (`14.43`) | `2.36s` (`16.17`) | **`2.15s`** (`17.73` / `17.32`) | **`1.237×`** | **`5.572×`** |
| `k20_p859` (`14`) | `16.42s` (`2.35`) | `1.97s` (`13.46`) | `1.67s` (`15.79`) | **`1.57s`** (`16.90` / `15.95`) | **`1.255×`** | **`10.478×`** |
| `k21_p881` (`14`) | `16.73s` (`2.25`) | `1.90s` (`13.16`) | `1.66s` (`14.96`) | **`1.51s`** (`16.49` / `16.14`) | **`1.258×`** | **`11.077×`** |
| `k21_p941` (`16`) | `14.54s` (`1.14`) | `0.98s` (`10.19`) | `0.87s` (`11.46`) | **`0.92s`** (`10.83` / `11.89`) | `1.065×` | **`15.868×`** |
| **Sum / Geomean** | **`88.56s`** (`1.000×`) | **`32.22s`** (`3.076×`) | **`28.61s`** (`3.494×`) | **`28.15s`** (`16.89 M/s` r9 gm) | **`1.163×`** (`+16.3%`) | **`3.578×`** (`3.516×` r9) |

### 2.2 `office-1` — NVIDIA RTX 3070 Ti (`sm_86`, 48 SMs)

| Case (`nw`) | `BUILTIN` (`rem=8`) | **S1 `c8cc88d`** (Adaptive) | **S2 `a5fd004`** (Adaptive) | **S3 `4f59793`** (Adaptive, `tot M/s` / `gpu M/s`) | **S3 vs S1** (`rem=9` / Ad) | **S3 vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `7.26s` (`12.25`) | `7.26s` (`9.35s` r9) | `6.66s` (`7.61s` r9) | **`6.75s`** (`6.52s` r9; `14.45` / `14.27`) | `1.434×` / `1.076×` | **`1.074×`** (`1.113×` r9) |
| `k18_p701` (`12`) | `4.45s` (`14.03`) | `4.45s` (`6.70s` r9) | `4.29s` (`4.95s` r9) | **`3.97s`** (`15.67` / `14.54`) | `1.241×` / `1.121×` | **`1.122×`** |
| `k19_p683` (`12`) | `21.50s` (`5.02`) | `8.28s` (`13.38`) | `8.81s` (`12.54`) | **`8.26s`** (`13.40` / `14.02`) | `1.002×` | **`2.602×`** |
| `k19_p701` (`12`) | `15.59s` (`9.73`) | `11.43s` (`14.22`) | `12.00s` (`13.52`) | **`11.79s`** (`13.76` / `14.53`) | `0.969×` (`1.022×` gpu) | **`1.322×`** |
| `k20_p797` (`14`) | `49.88s` (`1.00`) | `3.08s` (`12.35`) | `2.56s` (`14.82`) | **`2.50s`** (`15.20` / `14.05`) | **`1.232×`** | **`19.935×`** |
| `k20_p859` (`14`) | `40.05s` (`0.95`) | `2.37s` (`11.27`) | `2.00s` (`13.14`) | **`1.94s`** (`13.64` / `12.68`) | **`1.222×`** | **`20.689×`** |
| `k21_p881` (`14`) | `40.52s` (`0.91`) | `2.17s` (`11.60`) | `1.90s` (`13.07`) | **`1.82s`** (`13.67` / `12.96`) | **`1.192×`** | **`22.261×`** |
| `k21_p941` (`16`) | `36.43s` (`0.46`) | `1.10s` (`9.11`) | `1.02s` (`9.77`) | **`1.00s`** (`9.93` / `9.59`) | **`1.100×`** | **`36.330×`** |
| **Sum / Geomean** | **`215.69s`** (`1.000×`) | **`40.14s`** (`5.261×` ad / `4.856×` r9) | **`39.24s`** (`5.666×` ad / `5.474×` r9) | **`38.04s`** (`39.24s` r9; `13.16 M/s` gm) | **`1.166×` r9** (`1.113×` ad) | **`5.856×`** (`5.660×` r9) |

### 2.3 Apple M5 Max Metal (`--threads 6`, 40-Core GPU)

| Case (`nw`) | `BUILTIN` (`rem=8`) | **S1 `c8cc88d`** (`n>=19:9`) | **S2/S3 `dd0e2cf`–`4f59793`** (`M/s`, `batches`) | **vs S1** | **vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `9.39s` | `8.49s` | **`8.47s`** (`10.50`, `32`) | `1.002×` | **`1.109×`** |
| `k18_p701` (`12`) | `6.30s` | `5.29s` | `5.68s` (`11.07`, `26`) | `0.931×` | **`1.108×`** |
| `k19_p683` (`12`) | `11.13s` | `10.86s` | **`10.00s`** (`10.80`, `73`) | **`1.086×`** | **`1.113×`** |
| `k19_p701` (`12`) | `14.97s` | `14.76s` | **`13.58s`** (`11.18`, `58`) | **`1.087×`** | **`1.102×`** |
| `k20_p797` (`14`) | `10.77s` | `3.80s` | **`3.62s`** (`10.71`, `17`) | **`1.049×`** | **`2.972×`** |
| `k20_p859` (`14`) | `10.27s` | `2.93s` | **`2.80s`** (`9.72`, `17`) | **`1.047×`** | **`3.665×`** |
| `k21_p881` (`14`) | `11.02s` | `2.64s` | **`2.60s`** (`9.91`, `18`) | `1.015×` | **`4.235×`** |
| `k21_p941` (`16`) | `10.23s` | `1.31s` | `1.34s` (`7.64`, `21`) | `0.978×` | **`7.658×`** |
| **Sum / Geomean** | **`84.07s`** (`1.000×`) | **`50.09s`** (`2.143×`) | **`48.10s`** (`10.13 M/s` gm) | **`1.023×`** | **`2.192×`** |

---

## 3. `nvcc --ptxas-options=-v` & Live `GPUDBG` Before vs After (`sm_120` & `sm_86`)

All 7 `__noinline__` cold-path helpers (`fastlog_load_item`, `fastlog_spill_stack`, `fastlog_rem01_solve`, `fastlog_rem2_solve`, `fastlog_halve_weights`, `fastlog_pick_fallback`, `fastlog_restore_flushed_dwm`) compile with **`0 B` stack frame and `0 B` spills** on both `sm_120` and `sm_86`.

### 3.1 `cafe-1` / `cafe-2` — RTX 5060 Ti (`sm_120`, 36 SMs, `optinSMEM = 101,376 B`)

| Kernel (`fastlog`) | Metric | **Before (`d371d49` / `c8cc88d`)** | **After (`4f59793`, Deployed)** | Delta |
|---|---|---:|---:|---:|
| **`nw12`** | `regs` / `stack` / `spill st,ld` | `96` / `152 B` / `4 B, 4 B` | **`80` / `0 B` / `0 B, 0 B`** | `-16 regs`, **`0 B` spills/stack** |
| | `scratchB` (`wpb`) / `activeWarps/SM` (`occ`) | `4,816 B` (`4w`) / `20w` (`41.7%`) | **`3,552 B`** (`4w`) / **`24w` (`50.0%`)** | `-26.2%` SMEM, **`+20.0%` occ** |
| | Persistent `maxSgs` | `1,728` (`2.4×` oversubscribed) | **`864`** (`1.0×` exact resident) | Fixes `tail-spill` trigger |
| **`nw14`** | `regs` / `stack` / `spill st,ld` | `116` / `144 B` / `0 B, 0 B` | **`80` / `0 B` / `0 B, 0 B`** | `-36 regs`, **`0 B` spills/stack** |
| | `scratchB` (`wpb`) / `activeWarps/SM` (`occ`) | `5,328 B` (`4w`) / `16w` (`33.3%`) | **`3,968 B`** (`4w`) / **`24w` (`50.0%`)** | `-25.5%` SMEM, **`+50.0%` occ!** |
| | Persistent `maxSgs` | `1,728` (`3.0×` oversubscribed) | **`864`** (`1.0×` exact resident) | Fixes `tail-spill` trigger |
| **`nw16`** | `regs` / `stack` / `spill st,ld` | `114` / `144 B` / `0 B, 0 B` | **`80` / `0 B` / `0 B, 0 B`** | `-34 regs`, **`0 B` spills/stack** |
| | `scratchB` (`wpb`) / `activeWarps/SM` (`occ`) | `5,840 B` (`4w`) / `16w` (`33.3%`) | **`4,512 B`** (`2w`) / **`20w` (`41.7%`)** | `-22.7%` SMEM, **`+25.0%` occ** |
| | Persistent `maxSgs` | `1,728` (`3.0×` oversubscribed) | **`720`** (`1.0×` exact resident) | Fixes `tail-spill` trigger |

### 3.2 `office-1` — RTX 3070 Ti (`sm_86`, 48 SMs, `optinSMEM = 101,376 B`)

| Kernel (`fastlog`) | Metric | **Before (`d371d49` / `c8cc88d`)** | **After (`4f59793`, Deployed, `unroll 4`)** | Delta |
|---|---|---:|---:|---:|
| **`nw12`** | `regs` / `stack` / `spill st,ld` | `96` / `192 B` / **`106 B, 152 B`** | **`96` / `0 B` / `0 B, 0 B`** | **`-100%` spills + `4×` unroll!** |
| | `scratchB` (`wpb`) / `activeWarps/SM` (`occ`) | `4,816 B` (`4w`) / `20w` (`41.7%`) | **`3,552 B`** (`4w`) / **`20w` (`41.7%`)** | `-26.2%` SMEM |
| | Persistent `maxSgs` | `2,304` (`2.4×` oversubscribed) | **`960`** (`1.0×` exact resident) | Fixes `tail-spill` trigger |
| **`nw14`** | `regs` / `stack` / `spill st,ld` | `128` / `160 B` / `20 B, 20 B` | **`96` / `8 B` / `12 B, 12 B`** | `-32 regs`, `-40%` spills |
| | `scratchB` (`wpb`) / `activeWarps/SM` (`occ`) | `5,328 B` (`4w`) / `16w` (`33.3%`) | **`3,968 B`** (`4w`) / **`20w` (`41.7%`)** | `-25.5%` SMEM, **`+25.0%` occ** |
| | Persistent `maxSgs` | `2,304` (`3.0×` oversubscribed) | **`960`** (`1.0×` exact resident) | Fixes `tail-spill` trigger |
| **`nw16`** | `regs` / `stack` / `spill st,ld` | `128` / `160 B` / `20 B, 20 B` | **`96` / `8 B` / `8 B, 8 B`** | `-32 regs`, `-60%` spills |
| | `scratchB` (`wpb`) / `activeWarps/SM` (`occ`) | `5,840 B` (`4w`) / `16w` (`33.3%`) | **`4,512 B`** (`2w`) / **`20w` (`41.7%`)** | `-22.7%` SMEM, **`+25.0%` occ** |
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

---

## 5. Production Deployment, SHA-256 Manifest & Live Bit-Exact Parity Proof

### 5.1 Production Cluster Build & Atomic Deployment (`HEAD = 4f59793`)

Built cleanly from `HEAD = 4f59793` (`C:\Users\user\lr-deploy-s4` on `cafe-1`, `RUSTFLAGS="-C target-cpu=x86-64-v3"`, CUDA 13.5, **`0` errors, `0` warnings** for both `sm_120` and `sm_86`; `cargo test --release --features cuda --bin lr-solver` **`72 passed; 0 failed; 3 ignored`** in `248.20s`), and deployed atomically (`Copy-Item` → `.tmp` → `Move-Item -Force`) with **zero interruption** to the active `k21_cherry_p31` (`lr_tree_pure.exe`) campaign:

| Node | GPU (`Arch`) | Deployed Binary Path | SHA-256 (Verified Live) | `LRFleetWorker` Status |
|---|---|---|---|---|
| **`cafe-1`** | RTX 5060 Ti (`sm_120`) | `C:\Users\user\lr-fleet\lr-solver-fast.exe` | `17f2456040a7b8006cb58ab497f5cb17b6986c3be7c81c118d30a48e2f35a631` | **Running** (`--util-pct 95`, `19T`) |
| **`cafe-2`** | RTX 5060 Ti (`sm_120`) | `C:\Users\user\lr-fleet\lr-solver-fast.exe` | `17f2456040a7b8006cb58ab497f5cb17b6986c3be7c81c118d30a48e2f35a631` *(exact match)* | **Running** (`--util-pct 95`, `19T`) |
| **`office-1`** | RTX 3070 Ti (`sm_86`) | `%USERPROFILE%\lr-fleet\lr-solver-fast.exe` | `f477d5db25f9a2b1a6ffed5d57b23289e7f35b97399d853c209ebd6eca4a318f` | **Running** (`--util-pct 95`, `19T`) |

### 5.2 Live Deployed Bit-Exact `--parity` (`scripts/bench_solver_1_5x.py --parity` vs `--ref-cpu`)

Executed directly against the deployed production binaries on `cafe-1` (`C:\Users\user\lr-fleet\lr-solver-fast.exe`) and `office-1` (`%USERPROFILE%\lr-fleet\lr-solver-fast.exe`), plus Apple M5 Max Metal:

| Case | `k` | `p` | `nw` | `ref_l1` | `cand_l1` | Exact 128-bit `l1_hash` | Deployed `cafe-1 sm_120` | Deployed `office-1 sm_86` | Metal M5 Max |
|---|---:|---:|---:|---:|---:|---|---|---|---|
| `par_k12_p67` | 12 | 67 | 4 | `38,134` | `38,134` | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** (`0.51s`) | **PASS** (`0.49s`) | **PASS** |
| `par_k13_p179` | 13 | 179 | 4 | `108,906` | `108,906` | `160857f301083cafe9ce3a4a696282b7` | **PASS** (`0.23s`) | **PASS** (`0.26s`) | **PASS** |
| `par_k14_p167` | 14 | 167 | 4 | `305,971` | `305,971` | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** (`0.92s`) | **PASS** (`0.94s`) | **PASS** |
| `par_k15_p59` | 15 | 59 | 4 | `19,188` | `19,188` | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** (`11.22s`) | **PASS** (`17.88s`) | **PASS** |
| `par_k18_p647` | 18 | 647 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) | **PASS** |
| `par_k19_p683` | 19 | 683 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.02s`) | **PASS** (`0.01s`) | **PASS** |
| `par_k20_p797` | 20 | 797 | 14 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.02s`) | **PASS** (`0.02s`) | **PASS** |
| `par_k21_p941` | 21 | 941 | 16 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.02s`) | **PASS** (`0.01s`) | **PASS** |
| **Summary** | | | | | | **100% Bit-Exact** | **`8/8 PASS`** | **`8/8 PASS`** | **`8/8 PASS`** |
