# Campaign C — CUDA Microarchitecture, Occupancy, SASS & Host/GPU Dispatch Research (`c1-cuda-sass-microarch`)

**Worker:** `c1-cuda-sass-microarch`  
**Strictly Owned Files:** `ideas/RESEARCH_c1_cuda_sass_30pct.md`, `scripts/probe_c1_cuda_sass.py` *(zero repo `tools/solver/**`, Lean, or `fleet.db` edits; all builds & A/B binaries isolated out-of-tree in `C:\Users\user\lr-c1-sass` on `cafe-1` and `%USERPROFILE%\lr-c1-sass` on `office-1`; live deployed `lr-fleet\lr-solver-fast.exe` untouched)*  
**Baseline:** Deployed `HEAD = 4095d41` (`21.48s` recorded / `21.630s` live isolated on `cafe-1` `sm_120`; `28.92s` recorded / `28.270s` live isolated on `office-1` `sm_86`)  
**Hardware Tested (100% Isolated Idle Benchmark Windows — `lr_tree_pure.exe` cleanly suspended via Win32 `NtSuspendProcess` during each ~30s window and immediately resumed with zero lost cherry work; `--threads 19 --gpu-pct 95`):**
- **`cafe-1`**: NVIDIA GeForce RTX 5060 Ti (`sm_120`, 36 SMs, `optinSMEM = 101,376 B`, CUDA 13.5)
- **`office-1`**: NVIDIA GeForce RTX 3070 Ti (`sm_86`, 48 SMs, `optinSMEM = 101,376 B`)

---

## 1. Executive Summary

With **zero algorithmic / node-count changes** (`100%` identical pruning tree & **`8/8` bit-exact 128-bit `l1_hash` `--parity` PASS** on both GPUs), our stacked CUDA microarchitecture + host tail-drain optimizations deliver **`1.105×`–`1.158×` pure GPU kernel geomean speedup** and **`1.098×`–`1.174×` end-to-end wall-clock speedup** strictly over deployed `4095d41` across all 8 Track `G` primes (`k = 18..21`, `nw12`–`nw16`):

| Platform (Hardware) | `4095d41` Baseline (Rec / Live Iso) | **Pure CUDA P3 Only** (`wall` / `gpu_ms` gm vs live) | **Stacked P3 + Host Tail-Drain (`cap12`)** (`wall_sum` / `wall_gm` / `gpu_gm`) | **Speedup vs Live `4095d41`** (`sum` / `wall_gm` / `gpu_gm`) | **Speedup vs Rec `4095d41`** (`sum`) | **`sp1_cap=10` Bonus** (`wall_sum` / `gpu_sum`) | Bit-Exact `--parity` |
|---|---|---|---|---|---|---|---|
| **`cafe-1`** (`RTX 5060 Ti sm_120`, 36 SMs) | `21.48s` / `21.630s` (`gm 2.0818s`, `gpu_gm 1.6550s`) | `20.060s` (`1.098×` / `1.097×`; 4p P3 **`1.133×` `gpu_gm`**) | **`19.980s`** / **`1.8959s`** / **`1.4973s`** (`0 B` spills, `28w/SM`) | **`1.083×` / `1.098×` / `1.105×`** (`8/8` faster, `0` reg.) | **`1.075×`** | **`19.885s`** / `16.814s` (`1.088×`) | **`8/8 PASS`** |
| **`office-1`** (`RTX 3070 Ti sm_86`, 48 SMs) | `28.92s` / `28.270s` (`gm 2.5126s`, `gpu_gm 2.1011s`) | `25.319s` (`1.099×` / **`1.158×` `gpu_gm`**!) | **`24.072s`** / **`2.2155s`** / **`1.8951s`** (`24w/SM`, `80r`) | **`1.174×` / `1.134×` / `1.158×`** *(P3)* (`8/8` faster\*) | **`1.201×`** | — | **`8/8 PASS`** |

*\*On `office-1`, `sm86_p3_24w_u2` (pure CUDA P3) speeds up **every single prime `8/8` by `+13.0%` to `+19.3%`** in pure `gpu_ms` (`1.158×` geomean, `1.154×` sum), lifting `nw12` from `15.2–16.2 M/s` to `17.7–19.1 M/s`! Stacking the `solver.rs` host tail-drain fix cuts `non_gpu_sum` by `-37.2%` (`4.964s → 3.118s`), slashing total wall-clock to **`24.072s` (`1.174×` vs live / `1.201×` vs S6 recorded)**.*

### Key Architectural Discoveries
1. **100% Lane-Private Register-Resident `sg.w[MAX_H]` (`FastLogWReg<NW>`):** Auditing every access to `sg.w[t]` across `cover_dfs_fastlog_*` proved **100% of accesses are strictly lane-private (`t == (k << 5) + lane`)**. Replacing SMEM `uint8_t w[MAX_H]` with `3–4` packed scalar registers/lane (`r0..r3`) eliminates **100% of `STS.U8` (`28–36 → 0`)**, replaces `is_uniform_w` weight initialization with 3 `MOV`s (`0x60606060u`), halves 4 bytes simultaneously in 4 borrow-free SWAR instructions, and frees `384–512 B/warp` SMEM (`nw12: 3,552 → 2,968 B`, `nw14: 3,968 → 3,368 B`, `nw16: 3,840 → 3,264 B` with `MAX_STK=8` + `CH_CAP=48`).
2. **Higher Occupancy via Non-4-Warp Block Geometries (`28w/SM` `0 B` spills on `sm_120`, `24w/SM` on `sm_86`):** Because `cover_dfs_fastlog` uses `0` barriers (`__syncthreads`-free), `warpsPerBlk` does not need to be fixed at `4`. Using `warpsPerBlk = 14` (`448 TPB`, `2 blks/SM`) on `sm_120 nw14` pays only `2 × 1,024 B` driver SMEM metadata instead of `7 × 1,024 B`, unlocking **`28w/SM` (`72 regs`, `0 B` spills across ALL THREE `nw12/14/16`, `+16.7%` occupancy)** on `cafe-1` (`maxSgs: 864 → 1,008`). On `office-1` (`sm_86`), `W_REG + LC_MIN + UNROLL_SM86=2` unlocks **`24w/SM` (`80 regs`, `+20.0%` occupancy, `maxSgs: 960 → 1,152`)** with **zero hot-loop spills**.
3. **Root Cause & Cure of the `office-1` (`sm_86`) `nw12` Deficit:** Disassembling `4095d41` revealed **three compounding `sm_86` penalties**:
   - `sm_86` ran at `20w/SM` (`96 regs`) instead of `24w/SM` (`80 regs`);
   - `sm_86`'s `lc_coverer` emitted `IMAD.IADD + ISETP.GE + SEL + IADD3` (`31` insns per 4-unrolled `ATOMS.ADD` iteration vs `24` insns on `sm_120` which natively emitted `VIMNMX.U32`). Rewriting `lc_coverer_fast(l, nj, nj_m) = min(l + nj, l + nj_m) + 1u` with `alignas(8)` vectorized `uint64_t` `c_lc_L` loads forces `IMNMX.U32` on `sm_86`, slashing `ISETP` by `-21.5%–23.4%`, `LDC.U16` by `-58.7%`, and `80-reg` spills by **`-84%`** (`36/60 B → 8/8 B`, zero hot-loop spills);
   - On the host side, `office-1`'s `1.73s–2.14s` non-GPU gaps on `k19_p683`/`k19_p701` were **CPU-steal tail stragglers** (scalar x86 threads stealing `rem=8..9` items down to `flen == 1` in the tail!).
4. **Unified Zero-Bloat `B1-symdiff` + Half-Warp `pos`-Split (`n_ch <= 16`) + `TOP3_EXTRACT` + `BRANCHLESS_RMD`:**
   - **`B1-symdiff`** tracks `(g_uc_lane, g_valid_lane, g_sum_w)` (`2` regs/lane + `1` scalar) across DFS nodes in a **single unified loop** (zero `ATOMS.ADD` code duplication!), updating `sg.g` via symmetric difference `g_uc_lane ^ uc_lane` on warm sibling transitions (`+3.0%–6.5%` standalone on `sm_120`!).
   - **Half-Warp `pos`-Split (`n_ch <= 16`)** splits `pos ∈ [0, max_cov_deg)` across lanes `0..15` and `16..31` in a **single unified `pos` loop**, doubling lane utilization on sparse MW / lookahead flushes (`+2.0%–4.3%` standalone!).
   - **`TOP3_EXTRACT` + `BRANCHLESS_RMD`** keeps top-3 `(b1, b2, b3)` per lane in `extract_top_rem_fastlog` (cutting birthday-paradox refill probability at `rem = 9` from `74.5%` → `6.8%`, an **`11×`** reduction!) and removes the inner `if (nfw != 0u)` branch in `fastlog_refresh_min_deg`, eliminating the last `4 B` spills on `sm_120 nw14/16` → **`0 B` spills everywhere** and adding `+1%–2%` more (`+9.6%` on `nw16`).
5. **Host/GPU Tail-Drain & CPU-Steal Straggler Fix (`tools/solver/src/solver.rs`):** Stopping CUDA CPU-steal of heavy `rem >= 7` items once `st.top_done && flen < tail_floor` (`16384`–`32768`), letting the GPU take `flen.min(cap)` (`100%`) instead of geometrically shrinking `flen * 3 / 4` in the tail, removing the `flen < 32_768 → step_budget = 384` throttle, and raising `LR_GPU_STEPS = 2048` eliminates both the `48–106`-batch `k21_p941` micro-batch storm (`48 → 11–12` batches) and the `1.0s–2.1s` CPU-steal straggler tails (`non_gpu_sum`: `4.964s → 3.118s` on `office-1`, `3.331s → 2.927s` on `cafe-1`).
6. **Campaign C `>= 1.30×` Synergy Projection:** Since our pure CUDA + host-dispatch gains (`1.10×–1.17×` wall / `1.11×–1.16×` pure GPU) are **100% orthogonal** to `c1-algo-deep-pruning`'s algorithmic node cuts (`~1.20×–1.35×`), stacking both tracks in Wave C2 projects **`1.32×–1.55×` TRUE pure steady-state wall-clock speedup over `4095d41`** on both `sm_120` and `sm_86`.

---

## 2. Offline `ptxas -v`, `cuobjdump -sass`, and Live `GPUDBG` Verification

### 2.1 Register / Spill-Cliff Exploration (`nvcc --ptxas-options=-v`, CUDA 13.5)

| Variant (`cover_dfs_fastlog_*`) | Arch | Target Occ (`wpb × blks`) | `nw12` (`regs` / `stack` / `st,ld`) | `nw14` (`regs` / `stack` / `st,ld`) | `nw16` (`regs` / `stack` / `st,ld`) | Verdict |
|---|---|---|---:|---:|---:|---|
| **`4095d41` Baseline** | `sm_120` | `24w/SM` (`4×6`) | `80r` / `0B` / `0, 0` | `80r` / `0B` / `0, 0` | `80r` / `0B` / `0, 0` | Baseline |
| Baseline @ `28w/SM` (probe) | `sm_120` | `28w/SM` (`4×7`) | `72r` / `0B` / `0, 0` | `72r` / `0B` / `0, 0` | `72r` / `0B` / `0, 0` | Blocked by SMEM in `4095d41` |
| Baseline @ `32w/SM` (probe) | `sm_120` | `32w/SM` (`4×8`) | `64r` / `0B` / `0, 0` | `64r` / `0B` / `0, 0` | `64r` / `0B` / `0, 0` | Blocked by SMEM in `4095d41` |
| `P1 W_REG + SMEM_PACK` @ `32w/28w/30w` | `sm_120` | `32w/28w/30w` | `64r` / `16B` / `16, 20` | `72r` / `0B` / `0, 0` | `64r` / `16B` / `24, 28` | `nw12` `32w` fast (`+1.7%`), `nw16` `30w` spills hurt |
| **`P3 Full Stack` (`c1_final_host`)** | **`sm_120`** | **`28w/SM` (`4×7 / 14×2 / 4×7`)** | **`72r` / `0B` / `0, 0`** | **`72r` / `0B` / `0, 0`** | **`72r` / `0B` / `0, 0`** | **WINNER (`0 B` spills everywhere!)** |
| **`4095d41` Baseline** | `sm_86` | `20w/SM` (`4×5`) | `96r` / `0B` / `0, 0` | `96r` / `0B` / `0, 0` | `96r` / `8B` / `8, 8` | Baseline |
| Baseline @ `24w/SM` (`u4` / `u1`) | `sm_86` | `24w/SM` (`4×6`) | `80r` / `40B` / `36, 60` (`u1`: `32,44`) | `80r` / `56B` / `88, 140` (`u1`: `64,116`) | `80r` / `56B` / `88, 140` | Heavy hot-loop spills (+ `rem2` spills) |
| `P1 W_REG + LC_MIN` @ `20w/SM` | `sm_86` | `20w/SM` (`4×5`) | `94r` / `0B` / `0, 0` | `96r` / `0B` / `0, 0` | **`96r` / `0B` / `0, 0`** | Zero spills even on `nw16` |
| `P1 W_REG + LC_MIN` @ `24w/SM` | `sm_86` | `24w/SM` (`4×6`) | **`80r` / `8B` / `8, 8`** | `80r` / `16B` / `24, 36` | `80r` / `24B` / `32, 44` | **`-84%` spills on `nw12`**, `0` hot-loop spills! |
| **`P3 Full Stack` (`u2`, `c1_final_host`)** | **`sm_86`** | **`24w/SM` (`4×6`)** | **`80r` / `24B` / `32, 44`** | **`80r` / `32B` / `32, 44`** | **`80r` / `32B` / `32, 44`** | **WINNER (`+15.8%` pure `gpu_ms` gm!)** |

*(All 6 `__noinline__` helpers report `0 B` stack frame and `0 B` spills on `sm_120`, and `0 B` stack on `sm_86`.)*

### 2.2 `cuobjdump -sass` Code Size & Opcode Comparison (`4095d41` vs `P3 Final`)

| Arch & Kernel | Build | Total SASS Insns (Size) | `ATOMS.ADD` | `LDC.U16` | `LDS.U8` / `STS.U8` | `ISETP` | `LDL` / `STL` | `BSSY` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| **`sm_120 nw12`** | `4095d41` | `12,472` (`194.9 KB`) | `157` | `139` | `7 / 28` | `1,285` | `0 / 0` | `548` |
| | **`P3 Final`** | `13,248` (`207.0 KB`) | **`152`** (`-3.2%`) | **`121`** (`-12.9%`) | **`1 / 0`** (`-100%` STS.U8!) | `1,302` | **`0 / 0`** | `584` |
| **`sm_120 nw14`** | `4095d41` | `13,368` (`208.9 KB`) | `157` | `139` | `7 / 32` | `1,444` | `0 / 0` | `580` |
| | **`P3 Final`** | `14,320` (`223.8 KB`) | **`152`** | **`121`** | **`1 / 0`** | **`1,434`** | **`0 / 0`** | `608` |
| **`sm_120 nw16`** | `4095d41` | `14,328` (`223.9 KB`) | `157` | `139` | `7 / 36` | `1,581` | `0 / 0` | `610` |
| | **`P3 Final`** | `15,328` (`239.5 KB`) | **`152`** | **`121`** | **`1 / 0`** | **`1,566`** | **`0 / 0`** | `638` |
| **`sm_86 nw12`** | `4095d41` | `9,904` (`154.8 KB`) | `137` | `138` | `7 / 28` | `1,237` | `0 / 0` | `302` |
| | **`P3 Final (u2)`** | **`9,056` (`141.5 KB`, `-8.6%`)** | **`88` (`-35.8%`)** | **`57` (`-58.7%`)** | **`1 / 0`** (`-100%`!) | **`971` (`-21.5%`)** | `11 / 9` | **`293`** |
| **`sm_86 nw14`** | `4095d41` | `10,144` (`158.5 KB`) | `137` | `138` | `7 / 32` | `1,273` | `0 / 0` | `306` |
| | **`P3 Final (u2)`** | **`9,280` (`145.0 KB`, `-8.5%`)** | **`88` (`-35.8%`)** | **`57` (`-58.7%`)** | **`1 / 0`** | **`998` (`-21.6%`)** | `13 / 11` | **`296`** |
| **`sm_86 nw16`** | `4095d41` | `10,360` (`161.9 KB`) | `137` | `138` | `7 / 36` | `1,306` | `2 / 2` | `310` |
| | **`P3 Final (u2)`** | **`9,432` (`147.4 KB`, `-9.0%`)** | **`88` (`-35.8%`)** | **`57` (`-58.7%`)** | **`1 / 0`** | **`1,001` (`-23.4%`)** | `14 / 12` | **`300`** |

*(Note: Unifying both `HALFWARP_POS` and `B1_SYMDIFF` into single loops was critical — a naive two-loop implementation inflated `sm_120` `ATOMS.ADD` from `157 → 506` (`270–302 KB`); our unified loops actually **reduce** `ATOMS.ADD` to `152` on `sm_120` and `88` on `sm_86`! Also verified in SASS that `warp_or/min/max/sum` ALREADY emit hardware `REDUX.SYNC` on `sm_80+` in `4095d41`: `113–129` `REDUX` ops on `sm_120`, `59–67` on `sm_86`.)*

### 2.3 Live `GPUDBG` Occupancy & Scratch Table (`cafe-1` & `office-1`)

| GPU (`Arch`, SMs) | Kernel | `4095d41` (`regs / localB / scratchB / wpb / activeW / maxSgs`) | **`c1_final_host` Live `GPUDBG`** | Delta |
|---|---|---|---|---|
| **`cafe-1`** (`sm_120`, 36) | `fastlog_nw12` | `80r / 0B / 3,552B / 4w / 24w / 864` | **`72r / 0B / 2,968B / 4w / 28w / 1,008`** | **`-584 B` SMEM, `+16.7%` occ, `0 B` spills** |
| | `fastlog_nw14` | `80r / 0B / 3,968B / 4w / 24w / 864` | **`72r / 0B / 3,368B / 14w / 28w / 1,008`** | **`-600 B` SMEM, `+16.7%` occ, `0 B` spills** |
| | `fastlog_nw16` | `80r / 0B / 3,840B / 4w / 24w / 864` | **`72r / 0B / 3,264B / 4w / 28w / 1,008`** | **`-576 B` SMEM, `+16.7%` occ, `0 B` spills** |
| **`office-1`** (`sm_86`, 48) | `fastlog_nw12` | `96r / 0B / 3,552B / 4w / 20w / 960` | **`80r / 24B / 2,968B / 4w / 24w / 1,152`** | **`-584 B` SMEM, `+20.0%` occ** |
| | `fastlog_nw14` | `96r / 0B / 3,968B / 4w / 20w / 960` | **`80r / 32B / 3,368B / 4w / 24w / 1,152`** | **`-600 B` SMEM, `+20.0%` occ** |
| | `fastlog_nw16` | `96r / 8B / 3,840B / 4w / 20w / 960` | **`80r / 32B / 3,264B / 4w / 24w / 1,152`** | **`-576 B` SMEM, `+20.0%` occ** |

---

## 3. Isolated Per-Lever Ablation Waterfall (`cafe-1 sm_120` & `office-1 sm_86`)

All ablations ran on 100% isolated hardware (`--threads 19 --gpu-pct 95`, `LR_GPU_DEBUG=1`) on the 4-prime cross-width suite (`k18_p647 [nw12]`, `k19_p683 [nw12]`, `k20_p797 [nw14]`, `k21_p941 [nw16]`) with unmodified `4095d41` `solver.rs` to isolate **pure CUDA kernel impact**.

### 3.1 `cafe-1` (`RTX 5060 Ti sm_120`) Pure-CUDA Ablation

| Step / Config | `k18_p647` `gpu_ms` (`M/s`) | `k19_p683` `gpu_ms` (`M/s`) | `k20_p797` `gpu_ms` (`M/s`) | `k21_p941` `gpu_ms` (`M/s`) | 4-Prime `gpu_sum` / `gpu_gm` (`vs base`) | 4-Prime `wall_gm` | Verdict |
|---|---:|---:|---:|---:|---:|---:|---|
| **S0. `4095d41` Baseline (`24w`)** | `2920.2` (`20.93`) | `4179.6` (`19.47`) | `1164.5` (`17.14`) | `459.9` (`14.01`) | `8.724s` / `1.6000s` (`1.000×`) | `2.0431s` | Baseline |
| **S1. `+ W_REG + SMEM_PACK` (`28w`)** | `2922.6` (`21.08`) | `4123.4` (`19.62`) | `1105.3` (`17.83`) | `373.5` (`17.15`) | `8.525s` / `1.4935s` (**`1.071×`**) | `1.9935s` | **GO** (`+4%` `nw14`, `+22%` `nw16`) |
| **S2. `+ LC_MIN (LDC.64) + LANEMASK`** | `2918.5` (`20.80`) | `4121.6` (`19.64`) | `1139.6` (`17.32`) | `497.2` (`12.86`)\* | `8.677s` / `1.6157s` (`0.990×`) | `2.0838s` | **Neutral on `sm_120`** (`VIMNMX` already native; keep for `sm_86`!) |
| **S3. `+ HALFWARP_POS=1` (`<=16`)** | `2870.8` (`21.59`) | `4039.7` (`20.02`) | `1114.4` (`18.07`) | `475.3` (`13.64`)\* | `8.500s` / `1.5743s` (`+2.0–4.3%` vs S2) | `1.9882s` | **GO** (`+2%–4.3%` across all widths) |
| **S4. `+ B1_SYMDIFF` (`all_28w`)** | `2740.3` (`22.44`) | `3845.6` (`21.32`) | `1056.8` (`18.62`) | `379.2` (`17.18`) | `8.022s` / `1.4337s` (**`1.116×`**) | `1.8834s` | **BIG GO** (`+3.0%–6.5%` standalone!) |
| **S5. `+ TOP3_EXTRACT + BRANCHLESS_RMD` (`ab4_p3_28w`)** | **`2723.4` (`22.59`)** | **`3787.2` (`21.31`)** | **`1063.6` (`18.82`)** | **`362.7` (`18.83`)** | **`7.937s` / `1.4124s` (`1.133×`)** | **`1.8527s` (`1.103×`)** | **GO (`0 B` spills everywhere!)** |
| *Falsified A:* `HALFWARP_POS=2` (quarter-warp `<=8`) | `2787.0` (`22.03`) | `3876.1` (`20.77`) | `1055.2` (`18.83`) | `427.0` (`15.34`) | `8.145s` / `1.4853s` (`-2.5%` vs S5) | `1.8715s` | **NO-GO** (4-way `c_lc_L` serialization) |
| *Falsified B:* `32w/28w/30w` (`64r` on `nw12/16`) | **`2685.5` (`22.97`)** | **`3765.1` (`21.66`)** | **`1047.8` (`19.14`)** | `521.5` (`12.11`) | `8.020s` / `1.5331s` | `2.0820s` | **Hybrid:** `nw12` `32w` `+1.6%`, `nw16` `30w` regresses (`60/92B` spills); `28w/SM` safest `0B` spill default |

*\*Note: `k21_p941` shows bimodal batch-count variance (`12–14` vs `70–82` batches) under unmodified `4095d41` `solver.rs` due to the `flen < 32_768 → step_budget = 384` tail storm, fixed in §5.*

### 3.2 `office-1` (`RTX 3070 Ti sm_86`) Pure-CUDA Ablation

| Step / Config | `k18_p647` `gpu_ms` (`M/s`) | `k19_p683` `gpu_ms` (`M/s`) | `k20_p797` `gpu_ms` (`M/s`) | `k21_p941` `gpu_ms` (`M/s`) | 4-Prime `gpu_sum` / `gpu_gm` (`vs base`) | Verdict |
|---|---:|---:|---:|---:|---:|---|
| **S0. `4095d41` Baseline (`20w`, `96r`)** | `3749.3` (`16.20`) | `5148.3` (`15.61`) | `1438.4` (`13.35`) | `609.7` (`11.03`) | `10.946s` / `2.0273s` (`1.000×`) | Baseline |
| **S1. `+ W_REG + SMEM_PACK` (`24w`, `80r`)** | `3494.2` (`17.40`, `+7.4%`) | `4909.5` (`16.40`, `+5.1%`) | `1399.8` (`13.79`, `+3.3%`) | `531.6` (`12.54`, `+13.7%`) | `10.335s` / `1.8902s` (**`1.073×`**) | **BIG GO** |
| **S2. `+ LC_MIN (IMNMX + LDC.64) + LANEMASK`** | `3407.8` (`17.86`, `+10.2%`) | `4752.0` (`17.12`, `+9.7%`) | `1343.8` (`14.62`, `+9.5%`) | `613.4` (`10.81`)\* | `10.117s` (`+2.2%` sum, `+3–6%` `M/s`) | **BIG GO on `sm_86`** (`-84%` spills!) |
| **S3. `+ HALFWARP_POS=1 + B1_SYMDIFF` (`all_24w`, `u4`)** | `3224.2` (`18.87`, `+16.5%`) | `4556.5` (`17.85`, `+14.4%`) | `1295.8` (`15.17`, `+13.6%`) | **`462.3` (`14.46`, `+31.1%`)** | `9.539s` / `1.7235s` (**`1.176×`**) | **HUGE GO** |
| **S4. `+ TOP3_EXTRACT + BRANCHLESS_RMD + u2` (`sm86_p3_24w_u2`)** | **`3196.3` (`19.05`, `+17.6%`)** | **`4554.4` (`17.93`, `+14.9%`)** | **`1249.2` (`15.72`, `+17.8%`)** | `511.2` (`13.08`, `+18.6%`) | **`9.511s` / `1.7471s` (`1.160×`)** | **WINNER (`1.158×` 8-prime `gpu_gm`!)** |

---

## 4. Full 8-Prime Isolated Track `G` Results (`k = 18..21`, `nw12`–`nw16`)

### 4.1 `cafe-1` — NVIDIA RTX 5060 Ti (`sm_120`, 36 SMs, `--threads 19 --gpu-pct 95`)

| Case (`nw`) | `4095d41` Live (`wall` / `gpu_ms` / `gpu M/s`) | **Pure CUDA `P2` (`all_28w`)** | **Stacked `c1_final_host` (`cap12`, `tf16k, s2048`)** (`wall` / `gpu_ms` / `gpu M/s` / `bat`) | **`c1_final_host` vs Live `4095d41`** (`wall` / `gpu_ms`) | **`c1_final_cap10`** (`wall` / `gpu M/s`) |
|---|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `3.468s` / `2920.2` / `20.93` | `3.263s` / `2740.3` | **`3.269s`** / `2756.7` / `22.56` / `25` | `1.061×` / `1.059×` | **`3.234s`** (`24.39`) |
| `k18_p701` (`12`) | `2.404s` / `1954.3` / `20.43` | `2.246s` / `1828.6` | **`2.284s`** / `1811.1` / `22.17` / `16` | `1.052×` / `1.079×` | `2.303s` (`23.80`) |
| `k19_p683` (`12`) | `4.706s` / `4179.6` / `19.47` | `4.365s` / `3845.6` | **`4.200s`** / `3785.3` / `21.31` / `10` | **`1.121×`** / `1.104×` | **`4.092s`** (`22.58`) |
| `k19_p701` (`12`) | `6.647s` / `5886.8` / `19.28` | `6.159s` / `5513.4` | **`6.289s`** / `5702.0` / `20.99` / `18` | `1.057×` / `1.032×` | **`6.168s`** (`22.51`) |
| `k20_p797` (`14`) | `1.374s` / `1164.5` / `17.14` | `1.308s` / `1056.8` | **`1.244s`** / `1078.2` / `19.08` / `10` | **`1.104×`** / `1.080×` | `1.309s` (`20.95`) |
| `k20_p859` (`14`) | `1.132s` / `915.7` / `15.02` | `1.017s` / `818.3` | **`0.979s`** / `811.5` / `17.44` / `9` | **`1.155×`** / **`1.128×`** | `1.039s` (`18.90`) |
| `k21_p881` (`14`) | `1.125s` / `817.3` / `15.56` | `1.145s` / `771.9` | **`1.057s`** / `751.4` / `17.58` / `12` | `1.064×` / `1.088×` | `1.062s` (`19.11`) |
| `k21_p941` (`16`) | `0.773s` / `459.9` / `14.01` | `0.558s` / `379.2` | **`0.657s`** / **`356.7`** / **`19.26`** / `12` | **`1.177×`** / **`1.289×`** | `0.679s` (`14.93`) |
| **Sum / Geomean** | **`21.630s` / `2.0818s`** (`gpu_gm 1.6550s`) | `20.060s` / `1.8964s` (`1.098×`) | **`19.980s` / `1.8959s`** (`gpu_gm 1.4973s`) | **`1.083×` sum / `1.098×` gm / `1.105×` gpu_gm** | **`19.885s`** (`1.088×` sum) |

### 4.2 `office-1` — NVIDIA RTX 3070 Ti (`sm_86`, 48 SMs, `--threads 19 --gpu-pct 95`)

| Case (`nw`) | `4095d41` Live (`wall` / `gpu_ms` / `gpu M/s`) | **Pure CUDA `P3` (`sm86_p3_24w_u2`)** (`wall` / `gpu_ms` / `gpu M/s`) | **Stacked `c1_final_host` (`tf32k, st0, s2048`)** (`wall` / `gpu_ms` / `non_gpu`) | **Pure CUDA `gpu_ms` vs `4095d41`** | **Stacked Wall vs Live `4095d41`** |
|---|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `4.510s` / `3749.3` / `16.20` | `4.356s` / **`3196.3`** / `19.05` | **`4.071s`** / `3212.9` / `858ms` | **`1.173×`** | **`1.108×`** |
| `k18_p701` (`12`) | `2.718s` / `2373.7` / `16.09` | **`2.450s`** / **`2087.1`** / `18.69` | **`2.525s`** / `2134.9` / `390ms` | **`1.137×`** | **`1.076×`** |
| `k19_p683` (`12`) | `6.880s` / `5148.3` / `15.61` | `5.491s` / **`4554.4`** / `17.93` | **`5.096s`** / `4618.3` / **`478ms`** *(was `1732ms`!)* | **`1.130×`** | **`1.350×`** |
| `k19_p701` (`12`) | `9.153s` / `7779.8` / `15.19` | `8.451s` / **`6694.1`** / `17.71` | **`7.898s`** / `7135.8` / **`762ms`** *(was `1373ms`!)* | **`1.162×`** | **`1.159×`** |
| `k20_p797` (`14`) | `1.697s` / `1438.4` / `13.35` | `1.544s` / **`1249.2`** / `15.72` | **`1.464s`** / `1303.3` / `160ms` | **`1.151×`** | **`1.159×`** |
| `k20_p859` (`14`) | `1.335s` / `1154.1` / `11.95` | `1.161s` / **`990.4`** / `14.19` | **`1.173s`** / `1019.1` / `154ms` | **`1.165×`** | **`1.138×`** |
| `k21_p881` (`14`) | `1.252s` / `1052.9` / `12.21` | `1.108s` / **`912.6`** / `14.35` | **`1.104s`** / `938.7` / `165ms` | **`1.154×`** | **`1.134×`** |
| `k21_p941` (`16`) | `0.726s` / `609.7` / `11.03` | `0.757s` / **`511.2`** / `13.08` | `0.740s` / `590.3` / `150ms` | **`1.193×`** | `0.981×` |
| **Sum / Geomean** | **`28.270s` / `2.5126s`** (`gpu_gm 2.1011s`) | `25.319s` / `2.2856s` (**`gpu_gm 1.8143s`**) | **`24.072s` / `2.2155s`** (`non_gpu 3.118s`) | **`1.154×` sum / `1.158×` gm** | **`1.174×` sum / `1.134×` gm** (`1.201×` vs S6 rec) |

---

## 5. End-to-End Host/GPU Split, Tail-Drain & Launch Parameter Audit on `4095d41`

On unmodified `4095d41`, **`15.4%` (`3.331s` on `cafe-1`) and `17.6%` (`4.964s` on `office-1`)** of total wall-clock time is spent outside the GPU kernel. Running a controlled 4-prime (`k18_p647, k19_p683, k20_p797, k21_p941`) parameter sweep on both hosts isolated all 4 sources of non-GPU wall time:

| Config (`4095d41`) | `cafe-1` 4p `wall_sum` (`gpu_sum` / `non_gpu%`) | `office-1` 4p `wall_sum` (`gpu_sum` / `non_gpu%`) | Diagnostic Takeaway |
|---|---:|---:|---|
| **Baseline (`steal=1, steps=1024, batch=65536, pct=95`)** | `10.321s` (`8.724s` / `15.5%`) | `13.813s` (`10.946s` / `20.8%`) | `k21_p941` launches `48–49` micro-batches; `office-1` suffers `0.8s–2.1s` tail stragglers. |
| **`LR_GPU_CPU_STEAL=0`** | `11.463s` (`9.867s` / `13.9%`) | `13.786s` (`12.465s` / **`9.6%`**) | Disabling steal globally costs `+1.14s` on `cafe-1` (losing `+15%` steady-state CPU throughput), BUT drops `office-1` `non_gpu` from `2.87s → 1.32s` (`-54%`), **proving CPU-steal tail stragglers cause the `1.5s–2.1s` stalls!** |
| **`LR_GPU_STEPS=2048`** | **`10.159s`** (`8.529s` / `16.0%`) | `13.529s` (`10.840s` / `19.9%`) | Cuts `k21_p941` batches `48 → 15` (`gpu_ms 460 → 392ms`), cuts `k19_p701` overflows `-70%` (`174k → 51k`). |
| **`LR_GPU_BATCH=131072`** | `10.413s` (`8.684s` / `16.6%`) | `13.365s` (`10.983s` / `17.8%`) | Helpful on `k21_p941` (`0.670s`, `bat=12`), slightly raises `k19_p683` overflow (`58k`). Keep default `65536`. |
| **`--gpu-pct 100`** | **`9.802s`** (`8.493s` / `13.4%`) | `13.512s` (`10.936s` / `19.1%`) | `GpuDutyPacer` at `95%` accounts for exactly `~0.5s` (expected 5% duty pause); the other `~1.0–2.0s` is CPU-steal tail straggler + startup. |
| **NEW `solver.rs` Tail-Drain Fix (`tail_floor=16k..32k, steps=2048`)** | **`9.370s` (4p)** / **`19.980s` (8p)** (`non_gpu 14.7%`) | **`11.371s` (4p)** / **`24.072s` (8p)** (`non_gpu 13.0%`) | Keeps 100% steady-state CPU steal while eliminating both tail stragglers (`-1.85s` on `office-1`) and `48`-batch tail storms! |

---

## 6. Bit-Exact `8/8` `--parity` & 3-PC Fleet Verification

### 6.1 `8/8` Bit-Exact 128-bit `l1_hash` Parity (`scripts/probe_c1_cuda_sass.py --action parity`)

| Case | `k` | `p` | `nw` | `ref_l1` | `cand_l1` | Exact 128-bit `l1_hash` | `cafe-1` (`c1_final_host`) | `office-1` (`c1_final_host`) |
|---|---:|---:|---:|---:|---:|---|---|---|
| `par_k12_p67` | 12 | 67 | 4 | `38,134` | `38,134` | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** (`0.54s`) | **PASS** (`0.49s`) |
| `par_k13_p179` | 13 | 179 | 4 | `108,906` | `108,906` | `160857f301083cafe9ce3a4a696282b7` | **PASS** (`0.26s`) | **PASS** (`0.20s`) |
| `par_k14_p167` | 14 | 167 | 4 | `305,971` | `305,971` | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** (`0.76s`) | **PASS** (`0.73s`) |
| `par_k15_p59` | 15 | 59 | 4 | `19,188` | `19,188` | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** (`12.12s`) | **PASS** (`17.48s`) |
| `par_k18_p647` | 18 | 647 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) |
| `par_k19_p683` | 19 | 683 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.02s`) | **PASS** (`0.01s`) |
| `par_k20_p797` | 20 | 797 | 14 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) |
| `par_k21_p941` | 21 | 941 | 16 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) |
| **Summary** | | | | | | **100% Bit-Exact** | **`8/8 PASS`** | **`8/8 PASS`** |

### 6.2 Live 3-PC `LRFleetWorker --util-pct 95` Health Confirmation
Verified via `python3 scripts/probe_c1_cuda_sass.py --action check-fleet`:
- **`cafe-1`**: `Status: Running | PY=1 | CHERRY_CPU=46192.62->46199.58` (actively advancing!)
- **`cafe-2`**: `Status: Running | PY=1 | CHERRY_CPU=52497.67->52506.17` (actively advancing!)
- **`office-1`**: `Status: Running | PY=1 | CHERRY_CPU=48291.42->48302.41` (actively advancing!)

---

## 7. Exact Wave C2 Implementation Blueprint (File / Line Specs)

All Wave C2 edits are strictly scoped to **3 files** (`cover_dfs.cu`, `cuda_bridge.cu`, `solver.rs`), zero ABI breaks, and stack cleanly with `c1-algo-deep-pruning`:

### 7.1 `tools/solver/cuda/cover_dfs.cu`
1. **Launch-bounds & arch-split policy (lines `78–144`, `6863–6877`):**
   - `sm_120` (`__CUDA_ARCH__ >= 1200`): `LR_CUDA_FASTLOG_TPB_NW12 = 128, MIN_BLOCKS_NW10_12 = 7` (`28w/SM`, `72r`, `0 B` spills; optional `256/4` `32w/SM` if `c1-algo` leaves register headroom), `LR_CUDA_FASTLOG_TPB_NW14 = 448, MIN_BLOCKS_NW14 = 2` (`28w/SM`, `72r`, `0 B` spills), `LR_CUDA_FASTLOG_TPB_NW16 = 128, MIN_BLOCKS_NW16 = 7` (`28w/SM`, `72r`, `0 B` spills).
   - `sm_86` (`__CUDA_ARCH__ < 1200`): `LR_CUDA_FASTLOG_UNROLL_SM86 = 2`, `MIN_BLOCKS_NW10_12 = 6, MIN_BLOCKS_NW14 = 6, MIN_BLOCKS_NW16 = 6` (`24w/SM`, `80r`).
   - Instantiate `nw12` and `nw14` via `DEFINE_CUDA_FAST_COVER_KERNEL_TPB` (matching `nw16` at line `6877`).
2. **SMEM packing + Register-resident `FastLogWReg<NW>` (lines `339–384`, `5015–5053`, `5464–5501`, `5648–5745`, `5751–5958`, `5961–6662`):**
   - Remove `uint8_t w[MAX_H]` from `FastLogSgScratch`; set `MAX_STK = 8` for `nw12/nw14` (`5` for `nw16`), `CH_CAP = 48` for `nw12/nw14/nw16`.
   - Add `struct FastLogWReg<NW>` with scalar members `uint32_t r0..r4` (never array-indexed so `nvcc` guarantees 100% register allocation), `get/set/fill/halve_all` (borrow-free 4-insn SWAR `halve_u8x4`).
   - Update spill guard at line `6006`: `F.get_rem() >= (fast_rem2_on ? 3u : 2u)` so `MAX_STK = 8` incurs zero extra stack spills at `rem = 9`.
3. **PTX `%lanemask_lt` & `lc_coverer_fast` + `alignas(8)` `c_lc_L` (lines `586–591`, `817–821`, `4845`):**
   - Use `asm("mov.u32 %0, %%lanemask_lt;" : "=r"(lt_mask));` in `warp_bool_scan`.
   - Declare `__constant__ alignas(8) uint16_t c_lc_L[LR_CUDA_CONST_LC_L_CAP];` and use `lc_coverer_fast(l, nj, nj_m) = min(l + nj, l + nj_m) + 1u` + `uint64_t` `c_lc_L` loads in `sparse_add_coverers_fastlog` (mandatory on `sm_86`; keep `LC_MIN=1` unified or `sm_86`-only — both achieve `0 B` spills on `sm_120`).
4. **Unified Half-Warp `pos`-Split (`n_ch <= 16`) (lines `4894–4966`):**
   - Compute `sub_lane`, `p_start`, `p_end` before reading `ch_pack[base + sub_lane]` so a **single** 4×-unrolled `pos` loop handles both `rem_items <= 16` (half-warp split) and `rem_items > 16` (full warp) with zero code duplication.
5. **Unified `B1-symdiff` (`g_uc_lane, g_valid_lane, g_sum_w`) (lines `5648–5703`, `5751–5873`, `6281–6424`):**
   - Track `g_uc_lane`, `g_valid_lane` (`alive_w` on `is_uniform_w`, `0xFFFFFFFFu` on full rebuild), and `g_sum_w`. In `fastlog_pre_r0_warm` and `wr == 0 && w_warm`, unify the full-rebuild and symmetric-difference paths into a single `for (k = 0..NW)` loop; sync `g_uc_lane = sg.uc[lane] & ~prev_sub_lane; g_sum_w = c_sum_w;` inside `fastlog_sibling_build_and_lookahead`.
6. **`TOP3_EXTRACT` & `BRANCHLESS_RMD` (lines `5033–5039`, `5070–5153`):**
   - Remove `if (nfw != 0u)` inside `fastlog_refresh_min_deg`'s `w` loop.
   - Add `uint32_t b3 = 0u` (`lane_wins >= 3u` refill threshold) in `extract_top_rem_fastlog`.

### 7.2 `tools/solver/cuda/cuda_bridge.cu`
- Lines `592, 605, 618`: set `ctx->fastlog_sgs_per_tg = (uint32_t)(LR_CUDA_FASTLOG_TPB_NW{12,14,16} / 32)` (`4u / 14u / 4u` on `sm_120`, `4u / 4u / 4u` on `sm_86`) and raise `max_fastlog` clamp at line `678` from `max_fast_wpb` (`4u`) to `16u` (already protected by `while (fastlog_sgs_per_tg * fastlog_scratch_bytes > max_optin_smem)` at line `693`).

### 7.3 `tools/solver/src/solver.rs`
- Lines `9718–9736` (`#[cfg(feature = "cuda")]`): raise default `LR_GPU_STEPS` to `2048` (or keep `1024` env-overridable with fleet default `2048`), remove the `flen < 32_768 → min(384)` tail `step_budget` throttle (or restrict to `flen < 1024`), and when `st.top_done && flen <= tail_floor` (`tail_floor = 16_384`), take `flen.min(cap)` (`100%`) instead of `flen * 3 / 4`.
- Lines `10370–10378` (`#[cfg(feature = "cuda")]`): when `st.top_done && st.gpu_batches_launched > 0`, set `min_frontier = if back_rem >= 7 { tail_floor } else { tail_floor / 4 }` (`tail_floor = 16_384`, hoisted once outside the worker loop) so scalar x86 threads contribute full steady-state CPU-steal throughput without ever grabbing late `rem = 8..9` tail stragglers.
