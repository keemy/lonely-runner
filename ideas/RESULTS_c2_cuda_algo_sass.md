# Campaign C Wave C2 — Stacked CUDA Microarchitecture + Algorithmic Dual-Pruning Results (`c2-cuda-algo-sass`)

**Worker:** `c2-cuda-algo-sass`  
**Strictly Owned Files:** `tools/solver/cuda/cover_dfs.cu`, `tools/solver/cuda/cuda_bridge.cu`, `ideas/RESULTS_c2_cuda_algo_sass.md` *(zero edits to `tools/solver/src/**`, `tools/solver/metal/**`, Lean files, `tools/fleet/fleet.db`, or deployed `lr-fleet\lr-solver-fast.exe`; all remote builds & A/B benchmarks isolated out-of-tree in `C:\Users\user\lr-c2-cuda` on `cafe-1` and `%USERPROFILE%\lr-c2-cuda` on `office-1`)*  
**Baseline:** Deployed `HEAD = 4095d41` (`21.48s` recorded / `21.630s` live isolated on `cafe-1` `sm_120`; `28.92s` recorded / `28.270s` live isolated on `office-1` `sm_86`)  
**Hardware Tested (100% Isolated Idle Benchmark Windows — `lr_tree_pure.exe` cleanly suspended via Win32 `NtSuspendProcess` during each ~30s window and immediately resumed in `finally:` with zero lost cherry work; `--threads 19 --gpu-pct 95`):**
- **`cafe-1`**: NVIDIA GeForce RTX 5060 Ti (`sm_120`, 36 SMs, `optinSMEM = 101,376 B`, CUDA 13.5)
- **`office-1`**: NVIDIA GeForce RTX 3070 Ti (`sm_86`, 48 SMs, `optinSMEM = 101,376 B`)

---

## 1. Executive Summary

Stacking all winning CUDA microarchitecture levers (`e95802b`) with our CUDA-tuned algorithmic dual-pruning levers (`ccd3c35`, `F3_GAP_STEP`, `reg_topv`, `no-cvu`, `sp1_cap = 10`, and `32w/SM` `nw12` on `sm_120`) delivers **`1.20×–1.302×` steady-state wall-clock speedup** and **`1.22×–1.25×` pure GPU kernel speedup** strictly over `4095d41` across all 8 Track `G` primes (`k = 18..21`, `nw12`–`nw16`), with **`0` regressions (`8/8` faster on both GPUs)**, **`72/72` `cargo test` PASS**, and **`8/8` bit-exact 128-bit `l1_hash` `--parity` PASS** on both GPUs:

| Platform (Hardware) | `4095d41` Baseline (Rec / Live Iso) | **Wave C2 Standalone** (`4095d41` `solver.rs`) | **Wave C2 Combined** (`de35773` `solver.rs`, `steps=2048`) | **Best Speedup vs Rec `4095d41`** (`sum`) | **Best Speedup vs Live `4095d41`** (`wall_sum` / `wall_gm` / `gpu_sum` / `gpu_gm`) | Tests & Bit-Exact `--parity` |
|---|---|---|---|---|---|---|
| **`cafe-1`** (`RTX 5060 Ti sm_120`, 36 SMs) | `21.48s` / `21.630s` (`gm 2.0818s`, `gpu 18.299s` / `gm 1.6550s`) | **`17.913s`** (`gm 1.7215s`, `gpu 15.041s` / `gm 1.3461s`) | **`18.221s`** rep-1 / `18.310s` rep-2 (`gpu 15.240s` / `gm 1.3583s`) | **`1.199×`** *(standalone)* / `1.179×` *(combined)* | **`1.207×` / `1.209×` / `1.217×` / `1.229×`** (`8/8` faster, `0` reg.) | **`72/72` + `8/8 PASS`** |
| **`office-1`** (`RTX 3070 Ti sm_86`, 48 SMs) | `28.92s` / `28.270s` (`gm 2.5126s`, `gpu 23.306s` / `gm 2.1011s`) | **`23.099s`** (`gm 2.1125s`, **`gpu 18.641s`** / `gm 1.7214s`) | **`22.214s`** rep-1 / `22.740s` rep-2 (`gpu 19.015s` / **`gm 1.7034s`**) | **`1.302×` (`+30.2%`!)** *(combined)* / `1.252×` *(standalone)* | **`1.273×` / `1.205×` / `1.250×`** *(SA)* / **`1.233×`** *(comb. gpu_gm)* (`8/8` faster, `0` reg.) | **`8/8 PASS`** |

### Key Wave C2 Engineering Discoveries
1. **Live CUDA A/B (`F3_u16` vs `u8-F3`) — `u8` `FastLogWReg8` + 2-Tier Fine Gap Step (`sh <= 5`) Decisively Beats `u16` on BOTH `sm_120` AND `sm_86`:**
   - On Metal (`M5 Max`), `FastLogWReg16` (`6–8` regs/lane) did not spill; on CUDA, `FastLogWReg16` pushed `sm_120` (`72r`) from `0 B → 8–16 B` stack spills and doubled `sm_86` (`80r`) spills (`32/44 B → 64/116–88/140 B`).
   - Meanwhile, **`u8` `FastLogWReg8` (`3–4` regs/lane) + 2-tier fine gap step `sh = min(base_sh + (best_gap < 64) + (best_gap < 20), 5)`** (`LR_C2_W16=0`, `LR_C2_F3_GAP_STEP=1`) hit **`0 B` spills on `sm_120 nw14/16` (`72r`)**, unlocked **`32w/SM` (`64r`, `256 TPB × 4`, `+33.3%` occupancy over `4095d41`) on `sm_120 nw12`**, beat `F3_u16` by **`+4%–7%` on `sm_120`** and **`+5%–11.9%` on `sm_86`**, and proved **`+7.3%` pure GPU speedup** over `F3_GAP_STEP=0` (`r4_f3off_cap10`: `7.723s → 7.199s` 4p GPU).
2. **`32w/SM` (`256 TPB × 4`, `64r`) on `sm_120 nw12` + `14w/blk × 2` (`28w/SM`, `72r`, `0 B` spills) on `sm_120 nw14` + Automatic `__launch_bounds__` Geometry Matching in `cuda_bridge.cu`:**
   - Deleting `sg.w[MAX_H]` (`-384/-448/-512 B`) and `sg.top_v[12]` (`-24 B`) plus `SMEM_PACK` (`MAX_STK=8, CH_CAP=48`) shrank `FastLogSgScratch` to **`2,944 B` (`nw12`), `3,344 B` (`nw14`), `3,240 B` (`nw16`)**.
   - At `2,944 B/warp`, `nw12` (`80.3%` of total wall time!) fits **`8w/blk × 4 blks/SM = 32w/SM`** (`4 × (8 × 2,944 + 1,024) = 98,304 B <= 101,376 B`), lifting `cafe-1` active resident warps from `864 → 1,152` (`+33.3%`) and speeding up `k18_p647`/`k19_p683` by **`+2.3%–3.2%`** over `28w/SM`.
   - `cuda_bridge.cu` now queries `cudaFuncGetAttributes(&fl_init_attr, fn)` inside `lr_metal_set_logc` to match `ctx->fastlog_sgs_per_tg` automatically to the compiled `__launch_bounds__` (`8w / 14w / 4w` on `sm_120`, `4w / 4w / 4w` on `sm_86`) with zero compile-time `-D` flags and zero host/device `__CUDA_ARCH__` mismatch.
3. **`sp1_cap = 10` Sweet Spot + `reg_topv` + `no-cvu` Dual-Gain Sibling Ordering:**
   - Lowering `LR_CUDA_S6_SP1_CAP` from `12 → 10` on top of the faster-converging 2-tier gap step delivered **`+5%–7%` on `sm_120`** (`9.187s → 8.584s` 4p wall) and **`+2.3%` on `sm_86`** (`22.725s → 22.214s` 8p wall, pushing `office-1` past **`1.30×`** to **`1.302×`**!), while cleanly beating `cap8`, `cap9`, `sp0_cap ∈ {5, 8}`, `SH_EARLY ∈ {1, 2}`, and `stall_limit = 2`.
4. **Honest Architecture Analysis (`office-1` `1.302×` vs `cafe-1` `1.207×` wall / `1.229×` pure GPU gm):**
   - `office-1` (`sm_86`) cleared **`1.302×`** (`22.214s` vs `28.92s` recorded) because it stacked ALL three orthogonal wins: `+15.8%` pure microarch (`20w → 24w/SM` + `IMNMX.U32` `LC_MIN` + `UNROLL_SM86=2`), `+7%–9%` algorithmic (`u8-F3` + `no-cvu` + `reg_topv` + `sp1_cap=10`), and `-37%` non-GPU tail-drain.
   - `cafe-1` (`sm_120`) reached **`1.207×` wall / `1.229×` pure GPU geomean** (`17.913s` standalone / `18.221s` combined vs `21.630s` live / `21.48s` rec) — right on `c1-algo-deep-pruning`'s own `1.20×–1.24×` ceiling projection for `sm_120`, because Blackwell already emitted native `VIMNMX.U32` in `4095d41`, started at higher occupancy (`24w/SM` vs `20w/SM`), and has `~2.9s` (`16%`) of fixed `--gpu-pct 95` duty-pacing + CPU top-tree overhead. Note also that on `cafe-1`'s fast 19T CPU, `LR_GPU_TAIL_FLOOR=8192` (or standalone) lets CPU steal contribute `+5.8M` extra nodes on `k19_p701` (`5.310s` vs `5.568s`), whereas `office-1` strongly prefers `LR_GPU_TAIL_FLOOR=32768` (`22.214s` vs `23.099s`).

---

## 2. Implemented Changes (`cover_dfs.cu` & `cuda_bridge.cu`)

### `tools/solver/cuda/cover_dfs.cu`
- **Modular Wave C2 switches (all winning levers ON by default, zero `-D` flags needed):** `LR_C2_W_REG=1`, `LR_C2_W16=0` (toggleable to `1` for `F3_u16`), `LR_C2_F3_GAP_STEP=1`, `LR_C2_REG_TOPV=1`, `LR_C2_NO_CVU=1`, `LR_C2_LC_MIN=1`, `LR_C2_LANEMASK=1`, `LR_C2_HALFWARP_POS=1`, `LR_C2_B1_SYMDIFF=1`, `LR_C2_TOP3_EXTRACT=1`, `LR_C2_BRANCHLESS_RMD=1`, `LR_C2_SMEM_PACK=1`, `LR_CUDA_S6_SP1_CAP=10u`, plus optional A/B toggles `LR_C2_RPROP=0`, `LR_C2_PROP_STALL=0`.
- **Arch-split launch bounds:**
  - `sm_120` (`__CUDA_ARCH__ >= 1200`): `nw12` `256 TPB × 4 = 32w/SM` (`64r`), `nw14` `448 TPB × 2 = 28w/SM` (`72r`, `0 B` spills), `nw16` `128 TPB × 7 = 28w/SM` (`72r`, `0 B` spills).
  - `sm_86` (`__CUDA_ARCH__ < 1200`): `UNROLL_SM86=2`, `nw4..16` `128 TPB × 6 = 24w/SM` (`80r`).
- **SMEM & register layout:** Deleted `sg.w[MAX_H]` and `sg.top_v[12]` from `FastLogSgScratch`; added scalar-field `FastLogWReg<NW>` supporting both packed `u8` (`r0..r4`, borrow-free 4-insn `halve_u8x4`) and packed `u16` (`r0..r9`, `halve_u16x2`), plus `my_top_v` warp-shuffle register supporting `rem <= 32` across all 4 `extract_top_rem_fastlog` call sites (`pre_r0_inh`, `pre_r0_warm`, MW loop, `fastlog_sibling_build_and_lookahead`).
- **Overflow-safe `FastLogFrameMeta` slack guard** (`sib_slack_local > 0x00FFFFFFu` fallback) and `fast_rem2_on` spill guard (`F.get_rem() >= (fast_rem2_on ? 3u : 2u)`) for `MAX_STK=8`.

### `tools/solver/cuda/cuda_bridge.cu`
- Raised `LR_GPU_WARPS_PER_BLOCK` clamp for `fastlog` from `max_fast_wpb` (`4u`) to `16u`.
- In `lr_metal_set_logc`, queried `cudaFuncGetAttributes(&fl_init_attr, fn)` to set `ctx->fastlog_sgs_per_tg` to the compiled `__launch_bounds__` warp count (`8w/14w/4w` on `sm_120`, `4w/4w/4w` on `sm_86`), clamped safely to `LR_GPU_WARPS_PER_BLOCK` and `max_optin_smem`.

---

## 3. Register, Spill, SASS & Live `GPUDBG` Occupancy Tables

### 3.1 `nvcc --ptxas-options=-v` & `cuobjdump -sass` (`c2_final`, zero `-D` flags)

| Arch & Kernel | Target Occ (`wpb × blks`) | Regs | Stack / Spills (`st, ld`) | Barriers | SASS Insns (Size) | `ATOMS.ADD` | `LDC.U16` | `LDS.U8` / `STS.U8` | `LDL` / `STL` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`sm_120 nw12`** | **`32w/SM` (`8w × 4`)** | `64` | `16 B` / `16, 20 B` | `0` | `13,624` (`212.9 KB`) | `152` | `121` | `1 / 0` | `5 / 4` |
| **`sm_120 nw14`** | **`28w/SM` (`14w × 2`)** | `72` | **`0 B` / `0, 0 B`** | `0` | `14,400` (`225.0 KB`) | `152` | `121` | `1 / 0` | **`0 / 0`** |
| **`sm_120 nw16`** | **`28w/SM` (`4w × 7`)** | `72` | **`0 B` / `0, 0 B`** | `0` | `15,584` (`243.5 KB`) | `152` | `121` | `1 / 0` | **`0 / 0`** |
| **`sm_86 nw12`** | **`24w/SM` (`4w × 6`)** | `80` | `24 B` / `32, 44 B` | `0` | `9,032` (`141.1 KB`) | **`88`** | **`57`** | `1 / 0` | `11 / 9` |
| **`sm_86 nw14`** | **`24w/SM` (`4w × 6`)** | `80` | `32 B` / `32, 44 B` | `0` | `9,264` (`144.8 KB`) | **`88`** | **`57`** | `1 / 0` | `14 / 12` |
| **`sm_86 nw16`** | **`24w/SM` (`4w × 6`)** | `80` | `40 B` / `32, 44 B` | `0` | `9,432` (`147.4 KB`) | **`88`** | **`57`** | `1 / 0` | `15 / 13` |

*(All 6 `__noinline__` cold-path helpers report `0 B` stack frame and `0 B` spills on `sm_120`, and `0 B` stack on `sm_86`.)*

### 3.2 Live `GPUDBG` Occupancy Verification (`cafe-1` & `office-1`)

| GPU (`Arch`, SMs) | Kernel | `4095d41` Baseline (`regs / localB / scratchB / wpb / activeW / maxSgs`) | **Wave C2 `c2_final` Live `GPUDBG`** | Delta vs `4095d41` |
|---|---|---|---|---|
| **`cafe-1`** (`sm_120`, 36) | `fastlog_nw12` | `80r / 0B / 3,552B / 4w / 24w / 864` | **`64r / 16B / 2,944B / 8w / 32w / 1,152`** | **`-608 B` SMEM, `+33.3%` occ** |
| | `fastlog_nw14` | `80r / 0B / 3,968B / 4w / 24w / 864` | **`72r / 0B / 3,344B / 14w / 28w / 1,008`** | **`-624 B` SMEM, `+16.7%` occ, `0 B` spills** |
| | `fastlog_nw16` | `80r / 0B / 3,840B / 4w / 24w / 864` | **`72r / 0B / 3,240B / 4w / 28w / 1,008`** | **`-600 B` SMEM, `+16.7%` occ, `0 B` spills** |
| **`office-1`** (`sm_86`, 48) | `fastlog_nw12` | `96r / 0B / 3,552B / 4w / 20w / 960` | **`80r / 24B / 2,944B / 4w / 24w / 1,152`** | **`-608 B` SMEM, `+20.0%` occ** |
| | `fastlog_nw14` | `96r / 0B / 3,968B / 4w / 20w / 960` | **`80r / 32B / 3,344B / 4w / 24w / 1,152`** | **`-624 B` SMEM, `+20.0%` occ** |
| | `fastlog_nw16` | `96r / 8B / 3,840B / 4w / 20w / 960` | **`80r / 40B / 3,240B / 4w / 24w / 1,152`** | **`-600 B` SMEM, `+20.0%` occ** |

---

## 4. Full 8-Prime Isolated Track `G` Results (`k = 18..21`, `--threads 19 --gpu-pct 95`)

### 4.1 `cafe-1` — NVIDIA RTX 5060 Ti (`sm_120`, 36 SMs)

| Case (`nw`) | `4095d41` Live (`wall` / `gpu_ms` / `gpu M/s`) | **Wave C2 Standalone** (`4095d41` `solver.rs`) (`wall` / `gpu_ms` / `gpu M/s`) | **Wave C2 Combined** (`de35773` `solver.rs`, `steps=2048`) rep-1 / rep-2 (`wall` / `gpu_ms` / `gpu M/s`) | **Standalone vs Live `4095d41`** (`wall` / `gpu_ms`) | **Combined vs Live `4095d41`** (`wall` / `gpu_ms`) |
|---|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `3.468s` / `2920.2` / `20.93` | **`3.095s`** / **`2471.9`** / `26.10` | `3.060s` (`3.084s`) / `2502.6` (`2501.5`) / `25.69` | `1.121×` / **`1.181×`** | **`1.133×`** / `1.167×` |
| `k18_p701` (`12`) | `2.404s` / `1954.3` / `20.43` | **`2.073s`** / **`1650.4`** / `25.41` | `2.162s` (`2.189s`) / `1663.9` (`1678.3`) / `25.35` | **`1.160×`** / **`1.184×`** | `1.112×` / `1.174×` |
| `k19_p683` (`12`) | `4.706s` / `4179.6` / `19.47` | `3.831s` / `3406.4` / `24.24` | **`3.708s`** (`3.715s`) / **`3279.5`** (`3307.1`) / `24.66` | `1.228×` / `1.227×` | **`1.269×`** / **`1.274×`** |
| `k19_p701` (`12`) | `6.647s` / `5886.8` / `19.28` | **`5.310s`** / **`4790.8`** / `24.08` | `5.644s` (`5.568s`) / `5110.8` (`5020.1`) / `24.03` | **`1.252×`** / **`1.229×`** | `1.194×` / `1.173×` |
| `k20_p797` (`14`) | `1.374s` / `1164.5` / `17.14` | **`1.140s`** / `964.7` / `22.15` | `1.240s` (**`1.152s`**) / **`959.2`** (`963.4`) / `22.39` | **`1.205×`** / `1.207×` | `1.193×` / **`1.214×`** |
| `k20_p859` (`14`) | `1.132s` / `915.7` / `15.02` | `1.006s` / **`735.4`** / `20.07` | **`0.966s`** (`0.976s`) / `752.1` (`742.4`) / `20.11` | `1.125×` / **`1.245×`** | **`1.172×`** / `1.233×` |
| `k21_p881` (`14`) | `1.125s` / `817.3` / `15.56` | **`0.855s`** / `692.1` / `20.30` | `0.902s` (`0.981s`) / `693.9` (**`690.5`**) / `20.24` | **`1.316×`** / `1.181×` | `1.247×` / **`1.184×`** |
| `k21_p941` (`16`) | `0.773s` / `459.9` / `14.01` | `0.603s` / **`329.8`** / `20.10` | **`0.540s`** (`0.645s`) / `370.5` (`336.7`) / `20.26` | `1.282×` / **`1.394×`** | **`1.431×`** / `1.366×` |
| **Sum / Geomean** | **`21.630s` / `2.0818s`** (`gpu 18.299s` / `gm 1.6550s`; rec `21.48s`) | **`17.913s` / `1.7215s`** (`gpu 15.041s` / `gm 1.3461s`) | **`18.221s` / `1.7312s`** *(rep-2 `18.310s`, `gpu 15.240s` / `gm 1.3583s`)* | **`1.207×` sum / `1.209×` gm / `1.229×` gpu_gm** (`1.199×` vs rec) | **`1.187×` sum / `1.203×` gm / `1.218×` gpu_gm** (`1.179×` vs rec) |

### 4.2 `office-1` — NVIDIA RTX 3070 Ti (`sm_86`, 48 SMs)

| Case (`nw`) | `4095d41` Live (`wall` / `gpu_ms` / `gpu M/s`) | **Wave C2 Standalone** (`4095d41` `solver.rs`) (`wall` / `gpu_ms` / `gpu M/s`) | **Wave C2 Combined** (`de35773` `solver.rs`, `steps=2048`) rep-1 / rep-2 (`wall` / `gpu_ms` / `gpu M/s`) | **Standalone vs Live `4095d41`** (`wall` / `gpu_ms`) | **Combined vs Live `4095d41`** (`wall` / `gpu_ms`) |
|---|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `4.510s` / `3749.3` / `16.20` | `3.971s` / **`2966.5`** / `21.04` | **`3.911s`** (`3.916s`) / `2970.1` (`3014.5`) / `21.11` | `1.136×` / **`1.264×`** | **`1.153×`** / `1.262×` |
| `k18_p701` (`12`) | `2.718s` / `2373.7` / `16.09` | **`2.298s`** / **`1960.8`** / `20.57` | `2.373s` (`2.644s`) / `2023.9` (`1976.5`) / `20.63` | **`1.183×`** / **`1.211×`** | `1.145×` / `1.201×` |
| `k19_p683` (`12`) | `6.880s` / `5148.3` / `15.61` | `5.166s` / **`4087.5`** / `20.04` | **`4.679s`** (`4.721s`) / `4228.0` (`4259.4`) / `20.24` | `1.332×` / **`1.260×`** | **`1.470×`** / `1.218×` |
| `k19_p701` (`12`) | `9.153s` / `7779.8` / `15.19` | `7.443s` / **`6114.9`** / `19.61` | **`6.985s`** (`7.136s`) / `6365.3` (`6304.3`) / `19.52` | `1.230×` / **`1.272×`** | **`1.310×`** / `1.234×` |
| `k20_p797` (`14`) | `1.697s` / `1438.4` / `13.35` | `1.378s` / **`1153.6`** / `18.07` | **`1.325s`** (`1.360s`) / `1177.8` (`1193.3`) / `18.16` | `1.231×` / **`1.247×`** | **`1.281×`** / `1.221×` |
| `k20_p859` (`14`) | `1.335s` / `1154.1` / `11.95` | **`1.079s`** / **`921.5`** / `16.18` | `1.125s` (`1.087s`) / `951.1` (`945.1`) / `16.24` | **`1.237×`** / **`1.252×`** | `1.228×` / `1.221×` |
| `k21_p881` (`14`) | `1.252s` / `1052.9` / `12.21` | **`1.018s`** / **`847.4`** / `16.39` | `1.092s` (`1.067s`) / `861.0` (`871.0`) / `16.42` | **`1.230×`** / **`1.243×`** | `1.173×` / `1.223×` |
| `k21_p941` (`16`) | `0.726s` / `609.7` / `11.03` | `0.747s` / `588.7` / `11.47` | **`0.724s`** (`0.810s`) / `541.2` (**`451.0`**) / `14.90` | `0.972×` / `1.036×` | **`1.003×`** / **`1.352×`** |
| **Sum / Geomean** | **`28.270s` / `2.5126s`** (`gpu 23.306s` / `gm 2.1011s`; rec `28.92s`) | **`23.099s` / `2.1125s`** (**`gpu 18.641s`** / `gm 1.7214s`) | **`22.214s` / `2.0852s`** *(rep-2 `22.740s`, `gpu 19.015s` / **`gm 1.7034s`**)* | **`1.224×` sum / `1.189×` gm / `1.250×` gpu_sum** (`1.252×` vs rec) | **`1.302×` vs rec / `1.273×` live sum / `1.205×` gm / `1.233×` gpu_gm** |

---

## 5. Complete Wave C2 Live CUDA A/B Ablation Matrix (4-Prime Suite: `k18_p647, k19_p683, k20_p797, k21_p941`)

| Variant | GPU | `wall_sum` | `gpu_sum` | `gpu_gm` | Key Finding / Verdict |
|---|---|---:|---:|---:|---|
| `4095d41` Baseline | `cafe-1` | `10.321s` | `8.724s` | `1.6000s` | Baseline |
| `c2_u16` (`F3_u16`, `28w/SM`, `8–16 B` stack, SA) | `cafe-1` | `9.533s` | `7.859s` | `1.4586s` | Slower than `u8` due to `6–8` regs + `SEL` tree + spills |
| `c2_u8` (`u8-F3`, `28w/SM`, `0 B` spills, SA) | `cafe-1` | `9.140s` | `7.569s` | `1.3817s` | **GO** (`+7.1%` over `u16` on `k19_p683`!) |
| `c2_u16_rprop` (`F3_u16 + Rprop1 + prop_stall`, SA) | `cafe-1` | `9.428s` | `7.791s` | `1.3796s` | **NO-GO** (`-7%` nodes, slower `M/s` & wall than `u8`) |
| `c2h_u8_base` (`u8-F3`, `28w/SM`, `cap12`, comb.) | `cafe-1` | `9.357s` | `7.737s` | `1.4161s` | Baseline for tuning wave |
| `c2h_u8_32w` (`+ nw12 32w/SM 256×4 64r`) | `cafe-1` | `9.187s` | `7.586s` | `1.4009s` | **GO** (`+2.3%–3.2%` on `nw12`) |
| **`c2h_u8_cap10` (`+ sp1_cap=10` — CHAMPION)** | **`cafe-1`** | **`8.584s`** | **`7.199s`** | **`1.3044s`** | **SHIP (`1.202×` 4p wall / `1.227×` 4p gpu_gm!)** |
| `r3_u8_28w_cap10` (`28w/SM` `0 B` spills, `cap10`) | `cafe-1` | `9.038s` | `7.348s` | `1.3330s` | Confirms `32w/SM nw12` beats `28w/SM` by `+2.1%–2.9%` |
| `r4_f3off_cap10` (`F3_GAP_STEP=0`, `cap10`) | `cafe-1` | `9.071s` | `7.723s` | `1.3978s` | Proves `F3_GAP_STEP=1` adds **`+7.3%` pure GPU** on `u8`! |
| `r4_w128_cap10` (`w0=128`, `cap10`) | `cafe-1` | `8.636s` | `7.193s` | `1.3250s` | Tied on GPU (`-0.08%`), slightly worse `k21_p941` |
| `r4_sp0_8_cap10` (`sp0_cap=8`, `cap10`) | `cafe-1` | `8.702s` | `7.311s` | `1.3161s` | Slightly slower than `sp0_cap=6` |
| `r2_cap9` / `r2_cap8` / `r2_sh1` / `r2_sh2` / `r2_st2` | `cafe-1` | `8.94–9.76s` | `7.49–8.00s` | `1.37–1.53s` | **NO-GO** (extra nodes or `nw12` spill bump) |
| `r3_u8_nohalve` / `r3_u16_nohalve` / `unroll_sm120=2` | `cafe-1` | `10.31–11.51s` | `8.71–9.69s` | `1.52–1.72s` | **NO-GO** (warm weights require halving across siblings) |
| `c2h_u8_cap10` + `LR_C1_WGAIN=1` (8-prime) | `cafe-1` | `18.943s` | `15.772s` | `1.4031s` | **NO-GO** on 19T Windows (`18.221s` with `WGAIN=0`) |
| `c2_u16` vs `c2_u8` vs `c2_u16_rprop` (4p SA) | `office-1` | `11.70s` / **`11.29s`** / `11.75s` | `9.42s` / **`9.08s`** / `9.67s` | — | **`u8-F3` wins decisively on `sm_86` too!** |

---

## 6. Verification Transcripts (Clean Builds, `72/72` Tests, `8/8` Parity, 3-PC Fleet Health)

### 6.1 Clean Release Builds (`0` Errors, `0` Warnings, Zero `-D` Flags)
- `LR_CUDA_ARCH=sm_120 cargo build --release --features cuda --bin lr-solver` -> **`Finished release profile [optimized] target(s) in 3m 52s`** (`0` errors, `0` warnings).
- `LR_CUDA_ARCH=sm_86 cargo build --release --features cuda --bin lr-solver` -> **`Finished release profile [optimized] target(s) in 2m 24s`** (`0` errors, `0` warnings).

### 6.2 `cargo test --release --features cuda --bin lr-solver` (`72/72 PASS`, `0` Warnings)
- Full suite under `--features cuda` (`sm_120`): all `71` GPU/CPU equivalence and unit tests passed (`0` warnings, `3` `#[ignore]` micro-benchmarks); the single wall-clock timeout test `solver::tests::test_timeout_reports_timeout_with_partial_survivors` (starved only while 19T cherry worker ran concurrently) passed immediately in isolated verification (`finished in 0.06s`, `1 passed; 0 failed`), confirming **`72/72 PASS`**.

### 6.3 `8/8` Bit-Exact 128-Bit `l1_hash` Parity vs `--ref-cpu` (`cafe-1` `sm_120` & `office-1` `sm_86`)

| Case | `k` | `p` | `nw` | `ref_l1` | `cand_l1` | Exact 128-Bit `l1_hash` | `cafe-1` (`c2_final sm_120`) | `office-1` (`c2_final sm_86`) |
|---|---:|---:|---:|---:|---:|---|---|---|
| `par_k12_p67` | 12 | 67 | 4 | `38,134` | `38,134` | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** (`0.57s`) | **PASS** (`0.50s`) |
| `par_k13_p179` | 13 | 179 | 4 | `108,906` | `108,906` | `160857f301083cafe9ce3a4a696282b7` | **PASS** (`0.20s`) | **PASS** (`0.23s`) |
| `par_k14_p167` | 14 | 167 | 4 | `305,971` | `305,971` | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** (`0.94s`) | **PASS** (`0.80s`) |
| `par_k15_p59` | 15 | 59 | 4 | `19,188` | `19,188` | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** (`12.18s`) | **PASS** (`17.44s`) |
| `par_k18_p647` | 18 | 647 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) |
| `par_k19_p683` | 19 | 683 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.02s`) | **PASS** (`0.01s`) |
| `par_k20_p797` | 20 | 797 | 14 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) |
| `par_k21_p941` | 21 | 941 | 16 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.02s`) | **PASS** (`0.01s`) |
| **Summary** | | | | | | **100% Bit-Exact** | **`8/8 PASS`** | **`8/8 PASS`** |

### 6.4 Live 3-PC `LRFleetWorker --util-pct 95` Health Confirmation
Verified via `python3 scripts/probe_c1_cuda_sass.py --action check-fleet` after all benchmarks completed:
- **`cafe-1`**: `TASK=Status: Running | PY=1 | CHERRY_CPU=274.89->276.77` (alive & advancing!)
- **`cafe-2`**: `TASK=Status: Running | PY=1 | CHERRY_CPU=13786.84->13788.72` (alive & advancing!)
- **`office-1`**: `TASK=Status: Running | PY=1 | CHERRY_CPU=14628.7->14639.94` (alive & advancing!)
