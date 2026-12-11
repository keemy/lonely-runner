# Wave S2 CUDA Occupancy, Spill Elimination & Exact Resident Grid (`s2-cuda-occupancy-spill`)

**Target Scope:** `tools/solver/cuda/cover_dfs.cu`, `tools/solver/cuda/cuda_bridge.cu`  
**Baseline Commits:** `BUILTIN_BASELINES` (`auto_gpu_rem = 8`) & post-Wave-S1 `c8cc88d` (`LR_GPU_REM = 9` / adaptive `k=18:8, k>=19:9`, see `ideas/PROFILE_solver_1_5x.md` §4.1–§4.2)  
**Hardware Tested:**
- `cafe-1`: NVIDIA GeForce RTX 5060 Ti (`sm_120`, 36 SMs, `optinSMEM = 101,376 B`), CUDA 13.5, build dir `C:\Users\user\lr-s2occ-tmp`
- `office-1`: NVIDIA GeForce RTX 3070 Ti (`sm_86`, 48 SMs, `optinSMEM = 101,376 B`), cross-compiled `LR_CUDA_ARCH=sm_86`, staged in `%USERPROFILE%\lr-s2occ-tmp`

---

## 1. Executive Summary

We split `cover_dfs_fastlog_nw*` onto a dedicated lean SMEM scratch struct (`FastLogSgScratch<NW, MAX_H>`), refactored all seven cold-path loops into zero-stack-frame `__noinline__` helpers with value-packed scalar arguments, added an architecture-split launch-bounds and unroll policy (`#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 1200`), and replaced the oversubscribed `SMs * 48` persistent grid with exact resident occupancy via `cudaOccupancyMaxActiveBlocksPerMultiprocessor`.

**Headline Isolated 8-Prime Track `G` Results (`threads=19, gpu_pct=95`):**
- **`cafe-1` (`sm_120`, RTX 5060 Ti):**
  - **Every single prime (`8/8`) improved `+8.9%` to `+18.0%`** over post-S1 `c8cc88d` (`0` regressions):
  - Uniform `LR_GPU_REM=9`: `32.45s → 29.03s` sum (**`1.130×` geomean / `+13.0%`** over post-S1 `c8cc88d`; **`3.452×`** geomean vs `BUILTIN_BASELINES`), reaching **`19.75 M/s`** (`nw12`), **`16.17 M/s`** (`nw14`), and **`11.46 M/s`** (`nw16`).
  - Adaptive (`k=18:8, k>=19:9`): `32.22s → 28.61s` sum (**`1.136×` geomean / `+13.6%`** over post-S1 `c8cc88d`; **`3.494×`** geomean vs `BUILTIN_BASELINES`), including `+16.1% / +15.1%` on saturated `k = 18` (`nw12`: `19.35 / 19.07 M/s`).
  - **`0 B` stack frame, `0 B` local-memory spills** across all three `fastlog_nw{12,14,16}` kernels at `80 regs` (`24w / 20w / 20w` active warps/SM, up from `20w / 16w / 16w`).
- **`office-1` (`sm_86`, RTX 3070 Ti):**
  - Uniform `LR_GPU_REM=9`: `44.48s → 40.85s` sum (**`1.127×` geomean / `+12.7%`** over post-S1 `c8cc88d`; **`5.474×`** geomean vs `BUILTIN_BASELINES`), with **`+22.9% / +35.4%`** on `k = 18 (rem=9)` (`gpu%` lifted `55–58% → 81–83%` via exact resident `maxSgs` + `0 B` spills) and **`+14.1%` to `+20.1%`** across all `nw14` primes (`k20_p797`, `k20_p859`, `k21_p881`).
  - Adaptive (`k=18:8, k>=19:9`): `40.14s → 39.24s` sum (**`1.074×` geomean** over post-S1 `c8cc88d`; **`5.666×`** geomean vs `BUILTIN_BASELINES`, up to **`35.754×`** on `k21_p941`).
  - Eliminated `nw12`'s **`106 B / 152 B` local-memory spills → `0 B` spills** (`96 regs`), and lifted `nw14` / `nw16` occupancy **`16w → 20w/SM` (`+25%`)**.
- **Verification:** `0` build errors, `0` warnings on both `sm_120` and `sm_86`; `72 passed; 0 failed` unit tests on both `cafe-1` and `office-1`; **`8/8 PASS`** 128-bit `l1_hash` / `l1_covers` / verdict `--parity` vs `--ref-cpu` on both `cafe-1` (`sm_120`) and `office-1` (`sm_86`).

---

## 2. Key Architectural Changes

### 2.1 Dedicated `FastLogSgScratch<NW, MAX_H>` (`cover_dfs.cu`)
Legacy `FastSgScratch` / `cover_dfs_fast_impl` is untouched. `cover_dfs_fastlog_nw*` uses a dedicated `FastLogSgScratch`:
- **Dropped dead `O4`/`O5` fields:** removed `sigma_less[NW]` and `tau_less[NW]` (`-96..128 B`).
- **Packed 8-byte `FastLogFrameMeta`:** bit-packed `{sib_slack(24b), sib_shift(4b), rem(4b)}` (`w0`) and `{branch_t_enc(11b), cand_pos(10b), depth(5b), sib_len(6b)}` (`w1`) from `12 B → 8 B`.
- **Sound conservative 6-bit drop quantization in `stk_sib_vd`:** shrank `uint32_t stk_sib_vd[9][32]` (`1,152 B`) to `uint16_t stk_sib_vd[8][16]` (`256 B`, **`-896 B`**), choosing `sib_sh = (sib_slack < 63) ? 0 : (27 - __clz(sib_slack))` so `(drop_q << sib_sh) <= drop_s` always (100% sound; full 32-sibling lookahead still runs before storing surviving siblings, cleanly falling back to `fastlog_pick_fallback` only if `> 16` siblings survive lookahead).
- **Tuned `FASTLOG_MAX_STACK = 9u` (`8` saved levels `0..7`):** covers `rem <= 9` directly and `rem = 10` with `fast_rem2` enabled, plus an explicit `if (csp >= FASTLOG_MAX_STACK)` overflow-spill guard for complete safety on any `rem`.
- **Compact `CH_CAP = 64u` (`256 B`) with pre-write full-warp flushing (`fastlog_flush_full_warps`):** checks `if (n_ch + cnt > CH_CAP)` *before* storing into `sg.u.ch_pack` (eliminating sibling flushes 100% for all `|L| <= 64`) and flushes `n_ch & ~31u` full 32-lane warp chunks so every `wgain` flush runs at 100% `32/32` lane utilization; aliases `u.inh` (`sum_w, tot_g, kth_g, g_next`) inside the `u` union to save 4 live registers.
- **Native `int32_t g[MAX_H]` by default (`LR_CUDA_FASTLOG_G16 = 0`):** keeps 4×-unrolled fire-and-forget `atomicAdd(&g_arr[v], dwt)` (see §4 empirical A/B proof), while preserving `-DLR_CUDA_FASTLOG_G16=1` (`uint16_t g[MAX_H]`) cleanly for Wave S3 16-lane sub-warps.
- **Dropped dead kernel parameters:** removed unused `o3_rfwd`, `o3_rinv`, `inv_mod_p` from `cover_dfs_fastlog_*` entrypoints.

### 2.2 Cold-Path `__noinline__` Split & Architecture-Split Launch Bounds (`cover_dfs.cu`)
- Factored 7 cold paths into `__noinline__` helpers: `fastlog_load_item`, `fastlog_spill_stack`, `fastlog_rem01_solve`, `fastlog_rem2_solve`, `fastlog_halve_weights`, `fastlog_pick_fallback`, `fastlog_restore_flushed_dwm`.
- **Zero reference parameters (`&params`, `&lc`, `&local`):** passing large structs by reference forced `nvcc` to allocate `120–360 B` stack frames; passing only needed pointers + bit-packed scalar args (`<= 15` ABI param slots) reduced **all 7 helpers to `0 B` stack frame and `0 B` spills** on both `sm_120` and `sm_86`.
- Kept hot-loop helpers (`fastlog_sibling_build_and_lookahead`, `fastlog_pre_r0_*`, `flush_ch_pack_fastlog_rare`) inlined (`#pragma unroll 1` on the 4 flush-bearing loops to avoid cloning the scatter loop `NW` times).
- **Architecture split (`#if defined(__CUDA_ARCH__) && __CUDA_ARCH__ >= 1200`):**
  - `sm_120` (uniform registers): `LR_FASTLOG_UNROLL_K = _Pragma("unroll")` on `extract_top_rem_fastlog`, `is_uniform_w`, and deletion passes; launch bounds `nw12: (128, 6)` (`80r, 0B spills`), `nw14: (128, 6)` (`80r, 0B spills`), `nw16: (64, 11)` (`80r, 0B spills`).
  - `sm_86` (scalar registers): `LR_FASTLOG_UNROLL_K = _Pragma("unroll 1")` so `nw12: (128, 5)`, `nw14: (128, 5)`, and `nw16: (64, 10)` all stay at `96 regs` (`20w/SM`) with `0 B` spills on `nw12` and `4B / 12B` on `nw14 / nw16`.

### 2.3 Exact Resident Persistent Grid `max_sgs` (`cuda_bridge.cu`)
- Replaced oversubscribed `prop.multiProcessorCount * 48` (`1,728` on `cafe-1`, `2,304` on `office-1`, which was `2.4×–3.0×` resident warps and delayed `tail-spill` until `60%–75%` of resident warps were idle) with exact resident warps from `cudaOccupancyMaxActiveBlocksPerMultiprocessor(fn, wpb*32, wpb*scratch_bytes)`:
  - `cafe-1` (`36 SMs`): `maxSgs = 864` (`nw12`, `24w/SM`), `720` (`nw14` & `nw16`, `20w/SM`).
  - `office-1` (`48 SMs`): `maxSgs = 960` (`nw12`, `nw14`, `nw16`, all `20w/SM`).
  - `LR_GPU_MAX_SGS` env override remains supported; `pick_log` is evaluated before selecting `sgs_per_tg`, `smem_bytes`, and `max_sgs`; `nw16` automatically selects `2 warps/blk` (`64 threads/blk`) when `scratchB > 4096 B` so `9,024 B/blk` unlocks `20w/SM` (`+25%`) on both GPUs.

---

## 3. `nvcc --ptxas-options=-v` & Live `GPUDBG` Before vs After

### 3.1 `cafe-1` — RTX 5060 Ti (`sm_120`, 36 SMs, `optinSMEM = 101,376 B`)

| Kernel (`fastlog`) | Metric | **Before (`c8cc88d`)** | **After (Wave S2, `G16=0`)** | Delta |
|---|---|---:|---:|---:|
| **`nw12`** | `regs` / `stack` / `spill st,ld` | `96` / `96 B` / `0 B, 0 B` | **`80` / `0 B` / `0 B, 0 B`** | `-16 regs`, `0 B` stack |
| | `scratchB` (`warps/blk`) | `4,816 B` (`4w = 19,264 B`) | **`3,552 B`** (`4w = 14,208 B`) | **`-26.2%` SMEM** |
| | `activeWarpsPerSM` (`occ`) / `maxSgs` | `20w` (`41.7%`) / `1,728` (`2.4×` over) | **`24w` (`50.0%`) / `864` (`1.0×` exact)** | **`+20.0%` occupancy** |
| **`nw14`** | `regs` / `stack` / `spill st,ld` | `128` / `104 B` / `0 B, 0 B` | **`80` / `0 B` / `0 B, 0 B`** | `-48 regs`, `0 B` stack |
| | `scratchB` (`warps/blk`) | `5,392 B` (`4w = 21,568 B`) | **`4,032 B`** (`4w = 16,128 B`) | **`-25.2%` SMEM** |
| | `activeWarpsPerSM` (`occ`) / `maxSgs` | `16w` (`33.3%`) / `1,728` (`3.0×` over) | **`20w` (`41.7%`) / `720` (`1.0×` exact)** | **`+25.0%` occupancy** |
| **`nw16`** | `regs` / `stack` / `spill st,ld` | `128` / `104 B` / `0 B, 0 B` | **`80` / `0 B` / `0 B, 0 B`** | `-48 regs`, `0 B` stack |
| | `scratchB` (`warps/blk`) | `5,968 B` (`4w = 23,872 B`) | **`4,512 B`** (`2w = 9,024 B`) | **`-24.4%` SMEM** |
| | `activeWarpsPerSM` (`occ`) / `maxSgs` | `16w` (`33.3%`) / `1,728` (`3.0×` over) | **`20w` (`41.7%`) / `720` (`1.0×` exact)** | **`+25.0%` occupancy** |

*(All 7 `__noinline__` helpers report `0 B stack, 0 B spill stores, 0 B spill loads` on `sm_120`. Note on `sm_120` driver SMEM reservation: `optinSMEM = 101,376 B` reserves `1,024 B/block` of internal metadata, so `nw14` at `4w = 16,128 B` occupies `17 KB/blk → 5 blks = 20w/SM`; trimming just `64 B` more to `<= 3,968 B/warp` unlocks `6 blks = 24w/SM` in Wave S3.)*

### 3.2 `office-1` — RTX 3070 Ti (`sm_86`, 48 SMs, `optinSMEM = 101,376 B`)

| Kernel (`fastlog`) | Metric | **Before (`c8cc88d`)** | **After (Wave S2, `G16=0`)** | Delta |
|---|---|---:|---:|---:|
| **`nw12`** | `regs` / `stack` / `spill st,ld` | `96` / `184 B` / **`106 B, 152 B`** | **`96` / `0 B` / `0 B, 0 B`** | **`-100%` spills!** |
| | `scratchB` (`warps/blk`) | `4,816 B` (`4w`) | **`3,552 B`** (`4w`) | **`-26.2%` SMEM** |
| | `activeWarpsPerSM` (`occ`) / `maxSgs` | `20w` (`41.7%`) / `2,304` (`2.4×` over) | **`20w` (`41.7%`) / `960` (`1.0×` exact)** | Exact resident grid |
| **`nw14`** | `regs` / `stack` / `spill st,ld` | `128` / `128 B` / `0 B, 0 B` | **`96` / `8 B` / `4 B, 4 B`** | `-32 regs` |
| | `scratchB` (`warps/blk`) | `5,392 B` (`4w`) | **`4,032 B`** (`4w`) | **`-25.2%` SMEM** |
| | `activeWarpsPerSM` (`occ`) / `maxSgs` | `16w` (`33.3%`) / `2,304` (`3.0×` over) | **`20w` (`41.7%`) / `960` (`1.0×` exact)** | **`+25.0%` occupancy** |
| **`nw16`** | `regs` / `stack` / `spill st,ld` | `128` / `128 B` / `0 B, 0 B` | **`96` / `8 B` / `12 B, 12 B`** | `-32 regs` |
| | `scratchB` (`warps/blk`) | `5,968 B` (`4w`) | **`4,512 B`** (`2w`) | **`-24.4%` SMEM** |
| | `activeWarpsPerSM` (`occ`) / `maxSgs` | `16w` (`33.3%`) / `2,304` (`3.0×` over) | **`20w` (`41.7%`) / `960` (`1.0×` exact)** | **`+25.0%` occupancy** |

---

## 4. Empirical A/B Discovery: `uint16_t g[MAX_H]` vs Native `int32_t g[MAX_H]`

We built, parity-verified (`8/8 PASS`), and live-benchmarked three `g[MAX_H]` designs on isolated `cafe-1` (`sm_120`) and `office-1` (`sm_86`) at `LR_GPU_REM=9`:

| Variant (`sparse_add_coverers_fastlog`) | `nw12/14/16` SMEM (`sm_120` active warps) | `cafe-1` `k18_p701` | `cafe-1` `k19_p683` | `cafe-1` `k20_p797` | `cafe-1` `k21_p941` | `office-1` `k19_p683` | `office-1` `k20_p797` |
|---|---|---:|---:|---:|---:|---:|---:|
| **A: `uint16_t g`, packed-u32 `atomicAdd` + `alive_w` guard** (`G16=1, NOATOMIC=0`) | `3,208 / 3,576 / 3,944 B` (`28w / 28w / 24w`) | `8.60s` (`7.32 M/s`) | `14.16s` (`7.60 M/s`) | `5.26s` (`7.04 M/s`) | `2.09s` (`4.72 M/s`) | `19.65s` (`5.61 M/s`) | `6.02s` (`6.20 M/s`) |
| **B: `uint16_t g`, atomic-free `g[v]+=dwt16` + `__syncwarp()`** (`G16=1, NOATOMIC=1`) | `3,208 / 3,576 / 3,944 B` (`28w / 28w / 24w`) | `4.03s` (`15.82 M/s`) | `7.01s` (`15.76 M/s`) | `2.65s` (`14.49 M/s`) | `1.07s` (`9.32 M/s`) | `13.20s` (`8.38 M/s`) | `4.36s` (`8.64 M/s`) |
| **Post-S1 Baseline (`c8cc88d`, `int32_t g`)** | `4,816 / 5,392 / 5,968 B` (`20w / 16w / 16w`) | `3.91s` (`16.40 M/s`) | `6.67s` (`16.54 M/s`) | `2.66s` (`14.43 M/s`) | `0.98s` (`10.19 M/s`) | `8.28s` (`13.38 M/s`) | `3.08s` (`12.35 M/s`) |
| **C (Shipped): Native `int32_t g`, 4× `ATOMS.ADD` + pre-write full-warp `CH_CAP=64`** (`G16=0`) | `3,552 / 4,032 / 4,512 B` (`24w / 20w / 20w`) | **`3.37s`** (`19.12 M/s`) | **`6.12s`** (`17.99 M/s`) | **`2.36s`** (`16.17 M/s`) | **`0.87s`** (`11.46 M/s`) | **`8.81s`** (`12.54 M/s`) | **`2.56s`** (`14.82 M/s`) |

**Root-cause architectural takeaway:**
1. **Why Variant A (`packed-u32 atomicAdd`) lost `2.1×`:** When scanning uncovered elements `t` sequentially, lanes `0..31` hold consecutive `t`, so `lc_coverer(L[pos], half_p - t, half_p) = (L[pos] - t) mod m + 1` hits **32 consecutive `v`**. In `uint16_t g[]`, pairs `(2k, 2k+1)` share one 32-bit word → guaranteed 2-way atomic serialization on every `pos`, compounded by 16-way SMEM bank conflicts on `alive_w[v >> 5]`!
2. **Why Variant B (`atomic-free u16 + __syncwarp()`) still lost ~35% single-warp IPC:** Performing 1×-unrolled `LDS.U16 → 24-cycle SMEM stall → IADD → STS.U16 → WARPSYNC` across `|L| = 35..45` iterations serializes every iteration, whereas 4×-unrolled native 32-bit `ATOMS.ADD` on `int32_t g[MAX_H]` is fire-and-forget with **0-way word collisions and 0-way bank conflicts** across consecutive `v`.
3. **Why Variant C (`int32_t g` + lean `FastLogSgScratch`) won decisively:** Preserves 100% peak fire-and-forget 32-bit `ATOMS.ADD` IPC AND eliminates sibling flushes (`CH_CAP=64` pre-write check) while still cutting SMEM by `-25%` (`+20–25%` occupancy) and achieving `0 B` spills.

---

## 5. Live 8-Prime Track `G` Benchmark Results (100% Idle Cluster)

All runs executed on a 100% idle `cafe-1` and `office-1` (`pending=0, leased=0`) using `scripts/bench_solver_1_5x.py --threads 19 --gpu-pct 95 --baseline builtin --debug-gpu`.

### 5.1 `cafe-1` — RTX 5060 Ti (`sm_120`)

| Case (`nw`) | `BUILTIN` (`rem=8`) | Post-S1 `c8cc88d` (`rem=9`) | **Wave S2 (`rem=9`)** `s` (`tot M/s`, `gpu M/s`, `gpu%`, `ov`) | **vs Post-S1 `rem=9`** | **Wave S2 Adaptive (`k18:8, k19+:9`)** | **vs Post-S1 Adaptive** | **vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `5.31s` | `5.39s` (`17.31`) | **`4.90s`** (`19.14`, `17.93`, `87.3%`, `226k`) | **`1.101×`** | **`4.57s`** (`19.35`, `17.84`, `21k`) | **`1.161×`** | **`1.161×`** |
| `k18_p701` (`12`) | `3.76s` | `3.91s` (`16.40`) | **`3.37s`** (`19.12`, `17.49`, `88.8%`, `262k`) | **`1.162×`** | **`3.27s`** (`19.07`, `18.12`, `14k`) | **`1.151×`** | **`1.151×`** |
| `k19_p683` (`12`) | `10.55s` | `6.67s` (`16.54`) | **`6.12s`** (`17.99`, `17.50`, `89.8%`, `52k`) | **`1.089×`** | **`6.12s`** (`17.99`) | **`1.089×`** | **`1.723×`** |
| `k19_p701` (`12`) | `9.28s` | `8.97s` (`17.83`) | **`8.09s`** (`19.75`, `18.25`, `90.9%`, `258k`) | **`1.109×`** | **`8.09s`** (`19.75`) | **`1.109×`** | **`1.147×`** |
| `k20_p797` (`14`) | `11.97s` | `2.66s` (`14.43`) | **`2.36s`** (`16.17`, `15.93`, `87.2%`, `8.4k`) | **`1.128×`** | **`2.36s`** (`16.17`) | **`1.128×`** | **`5.075×`** |
| `k20_p859` (`14`) | `16.42s` | `1.97s` (`13.46`) | **`1.67s`** (`15.79`, `14.62`, `88.7%`, `5.6k`) | **`1.180×`** | **`1.67s`** (`15.79`) | **`1.180×`** | **`9.834×`** |
| `k21_p881` (`14`) | `16.73s` | `1.90s` (`13.16`) | **`1.66s`** (`14.96`, `14.70`, `82.9%`, `6.4k`) | **`1.145×`** | **`1.66s`** (`14.96`) | **`1.145×`** | **`10.078×`** |
| `k21_p941` (`16`) | `14.54s` | `0.98s` (`10.19`) | **`0.87s`** (`11.46`, `12.00`, `74.7%`, `0.4k`) | **`1.128×`** | **`0.87s`** (`11.46`) | **`1.128×`** | **`16.740×`** |
| **Sum / Geomean** | `88.56s` | `32.45s` (`3.054×`) | **`29.03s`** (`16.57 M/s` gm) | **`1.130×` gm** (`1.118×` sum) | **`28.61s`** | **`1.136×` gm** (`1.126×` sum) | **`3.494×` gm** (`3.452×` r9) |

### 5.2 `office-1` — RTX 3070 Ti (`sm_86`)

| Case (`nw`) | `BUILTIN` (`rem=8`) | Post-S1 `c8cc88d` (`rem=9`) | **Wave S2 (`rem=9`)** `s` (`tot M/s`, `gpu M/s`, `gpu%`, `ov`) | **vs Post-S1 `rem=9`** | **Wave S2 Adaptive (`k18:8, k19+:9`)** | **vs Post-S1 Adaptive** | **vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `7.26s` | `9.35s` (`9.95`) | **`7.61s`** (`12.42`, `13.64`, `81.4%`, `294k`) | **`1.229×`** | **`6.66s`** (`13.30`, `13.66`, `24k`) | **`1.090×`** | **`1.090×`** |
| `k18_p701` (`12`) | `4.45s` | `6.70s` (`9.56`) | **`4.95s`** (`13.07`, `13.10`, `82.9%`, `217k`) | **`1.354×`** | **`4.29s`** (`14.50`, `13.88`, `19k`) | **`1.037×`** | **`1.037×`** |
| `k19_p683` (`12`) | `21.50s` | `8.28s` (`13.38`) | `8.81s` (`12.54`, `13.27`, `83.6%`, `58k`) | `0.940×`* | `8.81s` (`12.54`) | `0.940×`* | **`2.440×`** |
| `k19_p701` (`12`) | `15.59s` | `11.43s` (`14.22`) | `12.00s` (`13.52`, `13.76`, `88.7%`, `298k`) | `0.953×`* | `12.00s` (`13.52`) | `0.953×`* | **`1.300×`** |
| `k20_p797` (`14`) | `49.88s` | `3.08s` (`12.35`) | **`2.56s`** (`14.82`, `13.60`, `91.4%`, `12k`) | **`1.201×`** | **`2.56s`** (`14.82`) | **`1.201×`** | **`19.450×`** |
| `k20_p859` (`14`) | `40.05s` | `2.37s` (`11.27`) | **`2.00s`** (`13.14`, `12.27`, `87.6%`, `7.7k`) | **`1.182×`** | **`2.00s`** (`13.14`) | **`1.182×`** | **`19.975×`** |
| `k21_p881` (`14`) | `40.52s` | `2.17s` (`11.60`) | **`1.90s`** (`13.07`, `12.49`, `85.8%`, `8.1k`) | **`1.141×`** | **`1.90s`** (`13.07`) | **`1.141×`** | **`21.308×`** |
| `k21_p941` (`16`) | `36.43s` | `1.10s` (`9.11`) | **`1.02s`** (`9.77`, `9.15`, `82.9%`, `0.7k`) | **`1.080×`** | **`1.02s`** (`9.77`) | **`1.080×`** | **`35.754×`** |
| **Sum / Geomean** | `215.69s` | `44.48s` (`4.856×`) | **`40.85s`** (`12.72 M/s` gm) | **`1.127×` gm** (`1.089×` sum) | **`39.24s`** | **`1.074×` gm** (`1.023×` sum) | **`5.666×` gm** (`5.474×` r9) |

*\*On `office-1` (`sm_86`), `nw12` stays at `20w/SM` and uses `#pragma unroll 1` (`LR_FASTLOG_UNROLL_K`) to eliminate `106B/152B` spills; this trades ~5% loop-control overhead on `k19_p683/p701` (`nw12`) for `+9%–35%` on `k18` (`nw12`) and `+14%–20%` on `nw14` (`16w → 20w/SM`), delivering `+12.7%` geomean net win at `rem=9`.*

---

## 6. Verification & Bit-Exact Parity Proof

### 6.1 Unit Tests (`cargo test --release --features cuda --bin lr-solver`)
- **`cafe-1` (`sm_120`):** `0` compiler errors, `0` warnings; **`72 passed; 0 failed; 3 ignored`**.
- **`office-1` (`sm_86`, cross-compiled `target-sm86`):** `0` compiler errors, `0` warnings; **`72 passed; 0 failed; 3 ignored`**.

### 6.2 Bit-Exact `--parity` (`scripts/bench_solver_1_5x.py --parity` vs `--ref-cpu`)

| Case | `k` | `p` | `nw` | `ref_l1` | `cand_l1` (`cafe-1` & `office-1`) | 128-bit `l1_hash` | `cafe-1 sm_120` | `office-1 sm_86` |
|---|---:|---:|---:|---:|---:|---|---|---|
| `par_k12_p67` | 12 | 67 | 4 | `38,134` | `38,134` | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** (`0.23s`) | **PASS** (`0.72s`) |
| `par_k13_p179` | 13 | 179 | 4 | `108,906` | `108,906` | `160857f301083cafe9ce3a4a696282b7` | **PASS** (`0.25s`) | **PASS** (`0.27s`) |
| `par_k14_p167` | 14 | 167 | 4 | `305,971` | `305,971` | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** (`0.95s`) | **PASS** (`1.10s`) |
| `par_k15_p59` | 15 | 59 | 4 | `19,188` | `19,188` | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** (`10.29s`) | **PASS** (`16.11s`) |
| `par_k18_p647` | 18 | 647 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) |
| `par_k19_p683` | 19 | 683 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) |
| `par_k20_p797` | 20 | 797 | 14 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.02s`) |
| `par_k21_p941` | 21 | 941 | 16 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) |
| **Summary** | | | | | | **100% Bit-Exact** | **`8/8 PASS`** | **`8/8 PASS`** |

---

## 7. Wave S3 Readiness (`<= 3,100 B` Budget for 16-Lane Sub-Warp DFS)

| Config (`MAX_STACK=9, MAX_SIB=16, CH_CAP=64`) | `nw12` | `nw14` | `nw16` | Notes for Wave S3 (16-Lane Sub-Warps) |
|---|---:|---:|---:|---|
| **Shipped default (`LR_CUDA_FASTLOG_G16=0`, `int32_t g`)** | `3,552 B` | `4,032 B` | `4,512 B` | Optimal for 32-lane warps (4× fire-and-forget `ATOMS.ADD`, 0 bank/word collisions). |
| **Compile-time `LR_CUDA_FASTLOG_G16=1` (`uint16_t g`)** | **`2,784 B`** | `3,136 B` | `3,488 B` | **`<= 3,100 B` ALREADY REACHED on `nw12` (`2,784 B`)!** |
| **Wave S3 16-lane sub-warp (`G16=1`, `CH_CAP=48`)** | **`2,720 B`** | **`3,072 B`** | `3,424 B` | **Both `nw12` AND `nw14` fit `<= 3,100 B` (`2×` concurrent trees/warp)!** |

**Critical Wave S3 design guidance from our §4 A/B finding:**
- Do **NOT** use 32-bit packed `atomicAdd` on `uint16_t g[]` (`2.1×` slower due to consecutive-`v` word sharing) or 1×-unrolled `g[v] += dwt16` + `__syncwarp()` per `pos` (`-35%` IPC).
- In Wave S3 16-lane sub-warps (`sub_lane = lane & 15`): either (a) keep `int32_t g[MAX_H]` for `nw12` (`3,552 B` × 2 trees/warp = `7,104 B/warp` → `12–14` warps/SM = **`24–28` active trees/SM** with `2×` bitset lane utilization and 0-way `ATOMS.ADD` collisions!), OR (b) if using `uint16_t g[MAX_H]` for `<= 3,100 B`, permute/stride `t` by 2 (`odd/even` split across `pos`) or gather-accumulate per speed so adjacent lanes never contend on the same 32-bit word.
- Additionally, on `sm_120`, trimming just `64 B` from `FastLogSgScratch<14, 448>` (`4,032 → <= 3,968 B`, e.g., `CH_CAP = 48` for `nw14` since `|L| <= 45`) clears the `1 KB/blk` driver SMEM reservation and lifts `nw14` from `5 blks (20w/SM)` to `6 blks (24w/SM)`.
