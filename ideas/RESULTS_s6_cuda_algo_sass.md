# Campaign B Wave S6 — CUDA `S6-Algo-Core` + `S6-CUDA-SASS-Turbo` Results

**Worker:** `s6-cuda-algo-sass`  
**Owned Files Changed:** `tools/solver/cuda/cover_dfs.cu`, `tools/solver/cuda/cuda_bridge.cu`, `ideas/RESULTS_s6_cuda_algo_sass.md`  
**Hardware Tested (100% Isolated Idle Benchmark Window):**
- **`cafe-1`** — NVIDIA GeForce RTX 5060 Ti (`sm_120`, 36 SMs, `optinSMEM = 101,376 B`, CUDA 13.5), build dir `C:\Users\user\lr-s6-tmp`, `--threads 19 --gpu-pct 95`
- **`office-1`** — NVIDIA GeForce RTX 3070 Ti (`sm_86`, 48 SMs, `optinSMEM = 101,376 B`), cross-compiled `LR_CUDA_ARCH=sm_86`, staged in `%USERPROFILE%\lr-s6-tmp`, `--threads 19 --gpu-pct 95`

**Baselines Compared:**
- **`c8cc88d` (`LR_GPU_REM=9` adaptive steady-state baseline, `ideas/RESULTS_solver_speedup_1_5x.md` §2):** `32.22s` sum (`cafe-1 sm_120`, `3.076×` vs `BUILTIN`), `40.14s` sum (`office-1 sm_86`, `5.261×` vs `BUILTIN`; `44.48s` / `4.856×` uniform `r9`).
- **`4f59793` (Wave S3 deployed baseline):** `28.15s` recorded / `28.37s` live (`cafe-1 sm_120`), `38.04s` recorded / `38.91s` live (`office-1 sm_86`).

---

## 1. Executive Summary — `>= 1.50×` TRUE Pure Steady-State Smashed on BOTH CUDA GPUs!

Combining **Priority 1 `S6-Algo-Core`** (default ON under `LR_GPU_FLAGS=1735124037`, disabled only by bit `1 << 27 = 134217728` `no-s6-algo`) with **Priority 2 `S6-CUDA-SASS-Turbo`** (`B1` hoisted `refresh_min_deg`, `B2` I-cache diet + hoisted `if (act)` + per-TU `__constant__ c_lc_L` `LDC.U16`, `B3` direct sibling-to-sibling `D(prev) Δ D(cur)` lookahead delta, and `B4` `nw16` `24w/SM` on `sm_120`) **smashes the `>= 1.50×` TRUE pure steady-state target over `c8cc88d` (`LR_GPU_REM=9`) on BOTH `cafe-1` (`sm_120`) and `office-1` (`sm_86`)** with **0 regressions on any prime**, **`0 B` spills across `sm_120 nw12/14/16` & `sm_86 nw12/14`**, **`72/72` CUDA unit tests PASS**, and **`8/8` bit-exact 128-bit `l1_hash` `--parity` PASS** on both GPUs:

| Platform (Hardware) | `c8cc88d` Steady (`r9` ad) | `4f59793` (Rec / Live) | **Part B SASS-Only** (`no-s6-algo`) | **Shipped `S6` (`cap12`)** | **TRUE Steady-State Geomean vs `c8cc88d`** | **Geomean vs `4f59793` (Rec / Live)** | **Pure `gpu_ms` Geomean vs Live `4f59793`** | **Geomean vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`cafe-1` (`RTX 5060 Ti sm_120`)** | `32.22s` | `28.15s` / `28.37s` | `27.13s` (`+4.6%` vs live `4f`) | **`21.48s`** *(cap10: `21.34s`)* | **`1.530×`** *(cap10: **`1.562×`**)* | **`1.316×` / `1.321×`** | **`1.438×`** *(cap10: `1.462×`)* | **`4.706×`** *(cap10: `4.805×`)* |
| **`office-1` (`RTX 3070 Ti sm_86`)** | `40.14s` (`44.48s` r9) | `38.04s` / `38.91s` | `36.30s` (`+7.3%` vs live `4f`) | **`28.92s`** | **`1.516×` ad / `1.647×` r9** | **`1.365×` / `1.392×`** | **`1.399×`** | **`7.998×`** |

*(Note: Measured standalone on CUDA prior to merging `s6-metal-cpu-algo`'s `LR_WGAIN_STEP=7` CPU-steal upgrade in `wgain.rs`/`solver.rs`, which adds further wall-clock upside once landed together.)*

---

## 2. Implemented Changes & Engineering Findings

### 2.1 Part A — `S6-Algo-Core` (`tools/solver/cuda/cover_dfs.cu`)
- **Flag convention:** `const bool s6_algo = (params.gpu_flags & 134217728u) == 0u;` — **default ON** under existing production `LR_GPU_FLAGS=1735124037`; clean A/B disable via `LR_GPU_FLAGS=1869341765` (`no-s6-algo`).
- **`MW-S5A` step schedule:** `base_sh = s6_algo ? (2u + (wr >> 2)) : (1u + (wr >> 1))` (gentle `25% → 12.5% → 6.25%` decay preserving warm-started dual weights).
- **High-resolution `uint8_t` dual weights (`0 B` SMEM):** `w0 = 96u`, `halve_thr = 240u` (replacing `32u` / `cnt << 5` / `> 192u`), eliminating `old_wt >> (sh + 1) == 0` underflow. Verified overflow-safe: max gain `44 × 255 = 11,220` (`<= 64 × 255 = 16,320` on `nw20`) fits `int32_t`, `uint16_t`, and `extract_top_rem` `(gvu << 10)` (`< 4,194,303`) with huge headroom.
- **Dual-orthogonal MRV tie-break:** Post-`wgain` `fastlog_refresh_min_deg` passes `w_tie = s6_algo ? sg.w : nullptr` and breaks `min_deg` ties by `(dc << 20) | ((uint32_t)w_tie[t] << 10) | t` (`min sg.w[t]`).
- **Root (`sp == 0`) & child (`sp >= 1`) round caps:** Under `fast-adap` (`16777216u`), caps `sp == 0` at `6` rounds and `sp >= 1` (`wg_rem >= 5`) at `LR_CUDA_S6_SP1_CAP` (default `12u`, matching `cover_dfs.metal`).
- **Skip dead root lookahead:** In `fastlog_sibling_build_and_lookahead`, when `s6_algo && sp == 0`, initializes `keep_mask = ((m >= 32u) ? 0xFFFFFFFFu : ((1u << m) - 1u)) & ~1u` and starts at `si = 0`, skipping dead `si = m-1..1` lookahead while preserving `si == 0` `child0-inh` capture.

### 2.2 Part B — `S6-CUDA-SASS-Turbo` (`tools/solver/cuda/cover_dfs.cu` & `cuda_bridge.cu`)
- **B1 — `fastlog_refresh_min_deg` & `ld_v` hoist:** Switched `fastlog_refresh_min_deg` to take precomputed `sg.alive_w[w]` directly (zero recomputation at the hot post-`wgain` site; populated once before the pre-`wgain` unit-prop site) and hoisted `const uint32_t *ld_o = lc.ld + (t + half_p - 1u)` outside the `w` loop (plus `ld_v` in sibling `cvu` and `is_uniform_w`), eliminating `144–256` redundant `full_word` + `LDC.64` + `IMAD.WIDE` ops per call.
- **B2 — I-cache diet, inner-loop clean & per-TU `__constant__ c_lc_L`:**
  - **Empirical `ptxas -v` spill discovery (kept ONLY verified zero-spill wins!):** Testing `LR_CUDA_FASTLOG_NOINLINE_SPARSE_ADD=1` (`64 B` stack, **`162 B / 260 B` hot-loop caller-saved spills**, `LDL=67, STL=45`) and `LR_CUDA_FASTLOG_INLINE_FLUSH=0` (`40 B` stack, **`104 B / 148 B` spills**, `LDL=37, STL=27`) proved that placing `__noinline__` calls inside the hot `wgain`/lookahead loops forces heavy CUDA ABI caller-saved register spilling for only `13–21 KB` of code savings. Keeping `NOINLINE_SPARSE_ADD=0, INLINE_FLUSH=1` while changing `fastlog_halve_weights` and `extract_top_rem_fastlog` refill to `#pragma unroll 1` + removing dead `NEGATE=true` & `fastlog_restore_flushed_dwm` (via B3) achieved **`-29.7%` to `-33.1%` smaller SASS code (`-82 KB` to `-111 KB`!)** with **`0 B` stack frame and `0 B` spills** (`LDL=0, STL=0`) across `sm_120 nw12/14/16` AND eliminated `sm_86 nw14`'s `12 B` spills → **`0 B`**!
  - Hoisted `if (act)` outside both `pos` loops in `sparse_add_coverers_fastlog`, removing `BSSY`/`BRA`/`BSYNC` from the 4×-unrolled inner `ATOMS.ADD` loop (`-28%` to `-30%` total `BSSY` instructions).
  - Uploaded warp-uniform `lc_L[0..max_cov_deg)` into per-TU `__constant__ uint16_t c_lc_L[640]` via per-TU host uploaders `lr_set_lc_l_<SUFFIX>` called from `lr_metal_set_logc` in `cuda_bridge.cu` (with a zero-contention per-`kernel_nw` bucket owner lock so concurrent `cargo test` contexts never clobber each other's constant symbol). Replaced `LDG.E.U16.CONSTANT` in `sparse_add_coverers_fastlog` & `fastlog_rem2_solve` with constant-cache `LDC.U16 c[0x3][...]` (`-83.4%` to `-85.7%` `LDG.E.U16`!). Kept lane-varying `idx = pos + lane` sites on `lr_ldg(&lc_L[idx])` to avoid 32-way constant-bank replay.
- **B3 — Direct sibling-to-sibling LA delta (`D(prev) Δ D(cur)`):** Kept `uint32_t prev_sub_lane` (`1` register/lane) across `for (int si = start_si; si >= 0; si--)`, read original parent gain from register `warp_shfl(gv_lane, si)` (instead of mutated `sg.g[sv]`), computed `cur_sub_lane` in parallel across lanes `0..NW-1`, and packed `+w[t]` (`prev & ~cur`) and `-w[t]` (`cur & ~prev`) into one single `ch_pack` pass (`-50%` lookahead `ATOMS.ADD`, `0 B` SMEM, completely removed `NEGATE=true` & `fastlog_restore_flushed_dwm`).
- **B4 — `nw16` `24w/SM` on `sm_120` (`+20%` occupancy):** Set `FastLogSgScratch<NW, MAX_H>::MAX_STK = (NW == 16u) ? 5u : 9u`, shrinking `FastLogSgScratch<16, 512>` from `4,512 B → 3,840 B <= 3,968 B` (`4w/blk`, `128 TPB`, `MIN_BLK=6` on `sm_120` / `5` on `sm_86`). Verified live on `cafe-1`: **`regs=80, localB=0, scratchB=3840, warpsPerBlk=4, activeWarpsPerSM=24, maxSgs=864`** (`+20%` occupancy, only `70` tail-spill overflow frames on `k21_p941`).

---

## 3. SASS & Live `GPUDBG` Verification (`sm_120` & `sm_86`)

### 3.1 `cuobjdump -sass` Code Size & Opcode Reduction (`sm_120`, Deployed `4f59793` vs `S6`)

| Kernel (`fastlog`) | Build | Total SASS Insns (Size) | `ATOMS.ADD` | `ATOM.ADD` | `LDG.E.U16` | `LDL` / `STL` | `BSSY` |
|---|---|---:|---:|---:|---:|---:|---:|
| **`nw12`** | `4f59793` | `17,736` (`277.1 KB`) | `386` | `0` | `464` | `0 / 0` | `761` |
| | **`S6` (`cap12`)** | **`12,472` (`194.9 KB`, `-29.7%`)** | **`157` (`-59.3%`)** | **`0`** | **`77` (`-83.4%`)** | **`0 / 0`** | **`548` (`-28.0%`)** |
| **`nw14`** | `4f59793` | `19,728` (`308.2 KB`) | `443` | `0` | `521` | `0 / 0` | `827` |
| | **`S6` (`cap12`)** | **`13,368` (`208.9 KB`, `-32.2%`)** | **`157` (`-64.6%`)** | **`0`** | **`77` (`-85.2%`)** | **`0 / 0`** | **`580` (`-29.9%`)** |
| **`nw16`** | `4f59793` | `21,416` (`334.6 KB`) | `462` | `0` | `540` | `0 / 0` | `877` |
| | **`S6` (`cap12`)** | **`14,328` (`223.9 KB`, `-33.1%`)** | **`157` (`-66.0%`)** | **`0`** | **`77` (`-85.7%`)** | **`0 / 0`** | **`610` (`-30.4%`)** |

### 3.2 Live `GPUDBG` Occupancy & Spill Table (`cafe-1 sm_120` & `office-1 sm_86`)

| GPU (`Arch`, SMs) | Kernel | `regs` | `localB` / spills (`ptxas`) | `scratchB` (`wpb`) | `activeWarpsPerSM` (`occ`) | `maxSgs` |
|---|---|---:|---|---:|---:|---:|
| **`cafe-1`** (`sm_120`, 36) | `fastlog_nw12` | `80` | **`0 B`** (`0 B, 0 B`) | `3,552 B` (`4w`) | **`24w`** (`50.0%`) | `864` |
| | `fastlog_nw14` | `80` | **`0 B`** (`0 B, 0 B`) | `3,968 B` (`4w`) | **`24w`** (`50.0%`) | `864` |
| | `fastlog_nw16` | `80` | **`0 B`** (`0 B, 0 B`) | **`3,840 B`** (`4w`) | **`24w`** (`50.0%`, **`+20%`** vs `4f59793`) | `864` |
| **`office-1`** (`sm_86`, 48) | `fastlog_nw12` | `96` | **`0 B`** (`0 B, 0 B`) | `3,552 B` (`4w`) | **`20w`** (`41.7%`) | `960` |
| | `fastlog_nw14` | `96` | **`0 B`** (`0 B, 0 B`, was `12 B`!) | `3,968 B` (`4w`) | **`20w`** (`41.7%`) | `960` |
| | `fastlog_nw16` | `96` | `8 B` (`8 B, 8 B`) | **`3,840 B`** (`4w`) | **`20w`** (`41.7%`) | `960` |

*(All 6 `__noinline__` cold-path helpers report `0 B` stack frame and `0 B` spills on both `sm_120` and `sm_86`.)*

---

## 4. Isolated 8-Prime Track `G` Benchmark Results (`k = 18..21`, `nw12`–`nw16`)

All runs executed on 100% idle `cafe-1` and `office-1` (`--threads 19 --gpu-pct 95`, `LR_GPU_FLAGS=1735124037` for `S6`, `LR_GPU_FLAGS=1869341765` for SASS-only, `LR_GPU_DEBUG=1`).

### 4.1 `cafe-1` — NVIDIA RTX 5060 Ti (`sm_120`, 36 SMs)

| Case (`nw`) | `c8cc88d` (`r9` ad) | `4f59793` (Rec / Live) | **SASS-Only** (`vs live 4f`) | **`S6 cap12`** (`M/s`, `Δnodes`) | **`S6 cap12` vs `c8cc88d`** | **`S6 cap12` vs `4f` (Rec / Live)** | **Pure `gpu_ms` (`4f → S6`)** | **`S6 cap10`** (`vs c8`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `5.31s` | `4.65s` / `4.63s` | `4.42s` (`1.046×`) | **`3.62s`** (`20.28`, `-17.0%`) | **`1.467×`** | `1.284×` / `1.278×` | `4042 → 2963` (`1.364×`) | `3.49s` (`1.523×`) |
| `k18_p701` (`12`) | `3.76s` | `3.28s` / `3.19s` | `3.07s` (`1.039×`) | **`2.47s`** (`19.83`, `-21.4%`) | **`1.522×`** | `1.328×` / `1.291×` | `2792 → 1988` (`1.404×`) | `2.50s` (`1.504×`) |
| `k19_p683` (`12`) | `6.67s` | `6.24s` / `6.27s` | `5.90s` (`1.063×`) | **`4.70s`** (`19.95`, `-15.2%`) | **`1.420×`** | `1.328×` / `1.335×` | `5644 → 4175` (`1.352×`) | `4.55s` (`1.467×`) |
| `k19_p701` (`12`) | `8.97s` | `7.84s` / `8.09s` | `7.84s` (`1.033×`) | **`6.14s`** (`21.61`, `-16.9%`) | **`1.460×`** | `1.276×` / `1.317×` | `7382 → 5585` (`1.322×`) | `6.44s` (`1.393×`) |
| `k20_p797` (`14`) | `2.66s` | `2.15s` / `2.19s` | `2.07s` (`1.060×`) | **`1.47s`** (`16.62`, `-36.0%`) | **`1.813×`** | `1.466×` / `1.495×` | `1890 → 1183` (`1.598×`) | `1.39s` (`1.918×`) |
| `k20_p859` (`14`) | `1.97s` | `1.57s` / `1.57s` | `1.42s` (`1.104×`) | **`1.20s`** (`14.25`, `-35.1%`) | **`1.638×`** | `1.305×` / `1.306×` | `1372 → 918` (`1.495×`) | `1.17s` (`1.677×`) |
| `k21_p881` (`14`) | `1.90s` | `1.51s` / `1.48s` | `1.48s` (`1.003×`) | **`1.09s`** (`14.70`, `-35.5%`) | **`1.739×`** | `1.382×` / `1.357×` | `1295 → 866` (`1.495×`) | `1.08s` (`1.761×`) |
| `k21_p941` (`16`) | `0.98s` | `0.92s` / `0.94s` | `0.92s` (`1.019×`) | **`0.78s`** (`10.90`, `-14.4%`) | **`1.257×`** | `1.180×` / `1.206×` | `632 → 423` (`1.494×`) | `0.73s` (`1.340×`) |
| **Sum / Geomean** | **`32.22s`** | **`28.15s` / `28.37s`** | **`27.13s`** (`1.046×` gm) | **`21.48s`** (`4.706×` BUILTIN) | **`1.530×` gm** | **`1.316×` / `1.321×`** | **`1.438×` gm** | **`21.34s`** (**`1.562×`**) |

### 4.2 `office-1` — NVIDIA RTX 3070 Ti (`sm_86`, 48 SMs)

| Case (`nw`) | `c8cc88d` (`r9` ad / `r9`) | `4f59793` (Rec / Live) | **SASS-Only** (`vs live 4f`) | **`S6 cap12`** (`M/s`, `Δnodes`) | **`S6` vs `c8cc88d` (ad / `r9`)** | **`S6` vs `4f` (Rec / Live)** | **Pure `gpu_ms` (`4f → S6`)** | **vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `7.26s` / `9.35s` | `6.75s` / `6.16s` | `5.90s` (`1.044×`) | **`4.73s`** (`15.59`, `-16.7%`) | **`1.534×`** / `1.977×` | `1.426×` / `1.301×` | `5223 → 3761` (`1.389×`) | `1.533×` |
| `k18_p701` (`12`) | `4.45s` / `6.70s` | `3.97s` / `4.11s` | `3.93s` (`1.046×`) | **`2.80s`** (`17.71`, `-20.4%`) | **`1.591×`** / `2.393×` | `1.419×` / `1.469×` | `3391 → 2434` (`1.393×`) | `1.592×` |
| `k19_p683` (`12`) | `8.28s` | `8.26s` / `8.45s` | `7.45s` (`1.133×`) | **`7.07s`** (`13.25`, `-15.3%`) | **`1.170×`** | `1.168×` / `1.194×` | `6949 → 5311` (`1.308×`) | `3.039×` |
| `k19_p701` (`12`) | `11.43s` | `11.79s` / `12.76s` | `12.11s` (`1.054×`) | **`9.23s`** (`14.42`, `-18.0%`) | **`1.238×`** | `1.277×` / `1.382×` | `10018 → 7912` (`1.266×`) | `1.689×` |
| `k20_p797` (`14`) | `3.08s` | `2.50s` / `2.63s` | `2.36s` (`1.117×`) | **`1.69s`** (`14.57`, `-35.3%`) | **`1.825×`** | `1.481×` / `1.559×` | `2277 → 1468` (`1.551×`) | `29.556×` |
| `k20_p859` (`14`) | `2.37s` | `1.94s` / `1.93s` | `1.86s` (`1.037×`) | **`1.35s`** (`12.76`, `-34.9%`) | **`1.760×`** | `1.440×` / `1.435×` | `1718 → 1174` (`1.463×`) | `29.740×` |
| `k21_p881` (`14`) | `2.17s` | `1.82s` / `1.79s` | `1.73s` (`1.033×`) | **`1.30s`** (`12.34`, `-35.4%`) | **`1.666×`** | `1.397×` / `1.372×` | `1568 → 1071` (`1.464×`) | `31.112×` |
| `k21_p941` (`16`) | `1.10s` | `1.00s` / `1.08s` | `0.96s` (`1.129×`) | **`0.75s`** (`11.40`, `-14.5%`) | **`1.475×`** | `1.341×` / `1.453×` | `789 → 573` (`1.377×`) | **`48.860×`** |
| **Sum / Geomean** | **`40.14s` / `44.48s`** | **`38.04s` / `38.91s`** | **`36.30s`** (`1.073×` gm) | **`28.92s`** | **`1.516×` ad / `1.647×` r9** | **`1.365×` / `1.392×`** | **`1.399×` gm** | **`7.998×`** |

### 4.3 Live `sp1_cap ∈ {10, 12, 14, 16}` A/B Sweep (`cafe-1 sm_120`)

| `LR_CUDA_S6_SP1_CAP` | `k18_p701` (`nodes`) | `k19_p683` (`nodes`) | `k20_p797` (`nodes`) | `k21_p941` (`nodes`) | 4-Prime Sum / Geomean | Full 8-Prime Sum / Geomean vs `c8cc88d` |
|---:|---:|---:|---:|---:|---:|---:|
| **`10`** | `2.43s` (`50.95M`) | `4.41s` (`96.72M`) | `1.42s` (`25.70M`) | `0.70s` (`8.57M`) | **`8.95s` / `1.806s`** | **`21.34s` / `1.562×`** (`k19_p701`: `6.44s`) |
| **`12` (shipped default)** | `2.47s` (`49.00M`) | `4.70s` (`93.74M`) | `1.47s` (`24.38M`) | `0.78s` (`8.50M`) | `9.42s` / `1.910s` | **`21.48s` / `1.530×`** (`k19_p701`: **`6.14s`**) |
| **`14`** | `2.54s` (`47.78M`) | `4.76s` (`91.88M`) | `1.45s` (`23.44M`) | `0.68s` (`8.47M`) | `9.43s` / `1.860s` | — |
| **`16`** | `2.53s` (`46.89M`) | `4.87s` (`90.77M`) | `1.50s` (`22.94M`) | `0.70s` (`8.45M`) | `9.60s` / `1.898s` | — |

Keeping `LR_CUDA_S6_SP1_CAP = 12u` as the default aligns with `cover_dfs.metal` (`s6-metal-cpu-algo`), maintains the strongest `-17%` to `-36%` node reduction on heaviest `k19_p701` (`6.14s` vs `6.44s`), and already clears `>= 1.50×` on both GPUs (`1.530×` `sm_120`, `1.516×` / `1.647×` `sm_86`), while exposing `-DLR_CUDA_S6_SP1_CAP=10u` cleanly for `sm_120`-focused tuning (`+2.1%` geomean).

---

## 5. Build, Unit Test & Bit-Exact `--parity` Verification

- **Release builds (`RUSTFLAGS="-C target-cpu=x86-64-v3"`, CUDA 13.5):**
  - `LR_CUDA_ARCH=sm_120`: **PASS** (`0` errors, `0` warnings).
  - `LR_CUDA_ARCH=sm_86`: **PASS** (`0` errors, `0` warnings).
- **Unit tests (`cargo test --release --features cuda --bin lr-solver` on `cafe-1`):**
  - **`72 passed; 0 failed; 3 ignored`** in `284.32s` (`0` warnings, zero race conditions across parallel GPU tests via per-`kernel_nw` constant-memory bucket lock).
- **Bit-exact 128-bit `l1_hash` / `l1_covers` / verdict parity (`scripts/bench_solver_1_5x.py --parity` vs local scalar `--ref-cpu`):**

| Case | `k` | `p` | `nw` | `ref_l1` | `cand_l1` | Exact 128-bit `l1_hash` | `cafe-1 sm_120` | `office-1 sm_86` |
|---|---:|---:|---:|---:|---:|---|---|---|
| `par_k12_p67` | 12 | 67 | 4 | `38,134` | `38,134` | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** (`0.46s`) | **PASS** (`0.60s`) |
| `par_k13_p179` | 13 | 179 | 4 | `108,906` | `108,906` | `160857f301083cafe9ce3a4a696282b7` | **PASS** (`0.23s`) | **PASS** (`0.26s`) |
| `par_k14_p167` | 14 | 167 | 4 | `305,971` | `305,971` | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** (`1.04s`) | **PASS** (`0.99s`) |
| `par_k15_p59` | 15 | 59 | 4 | `19,188` | `19,188` | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** (`9.31s`) | **PASS** (`17.33s`) |
| `par_k18_p647` | 18 | 647 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) |
| `par_k19_p683` | 19 | 683 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.03s`) | **PASS** (`0.01s`) |
| `par_k20_p797` | 20 | 797 | 14 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) |
| `par_k21_p941` | 21 | 941 | 16 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) |
| **Summary** | | | | | | **100% Bit-Exact** | **`8/8 PASS`** | **`8/8 PASS`** |
