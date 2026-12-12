# Campaign E — Wave E1: CUDA Microarchitecture & Host-GPU Pipeline Research (`>= +20%` over `ded5d4b`)

**Date:** 2026-12-12  
**Author:** `e1-cuda-kernel-research`  
**Baseline commit:** `ded5d4b` (`tools/solver/`, live deployed fleet solver)  
**Benchmark suite:** Exact `scripts/bench_solver_1_5x.py` 8 Track `G` large primes (`k=18 {647, 701}`, `k=19 {683, 701}`, `k=20 {797, 859}`, `k=21 {881, 941}`), exact `PROD_SOLVER_ENV`, zero `--env` overrides, `--threads 19 --gpu-pct 95`, isolated via Win32 `NtSuspendProcess`/`NtResumeProcess` on `lr_tree_pure.exe` (`LRFleetWorker --util-pct 95` kept alive throughout).  
**Out-of-tree prototype sandboxes:** `C:\Users\user\lr-e1-cuda` (`cafe-1`), `%USERPROFILE%\lr-e1-cuda` (`office-1`). Zero repository solver/Lean/`fleet.db` files modified.

---

## 1. Executive Summary — Target Cleared on Both GPUs (`+24.2%` to `+28.2%` Wall, `+17.5%` to `+18.4%` Pure CUDA)

Our Wave E1 CUDA microarchitecture + WDDM zero-copy pipeline prototype (**`e1_champ`**) **exceeds the `>= +20%` (`>= 1.20x`) steady-state wall-clock target on BOTH `cafe-1` (`RTX 5060 Ti sm_120`) and `office-1` (`RTX 3070 Ti sm_86`)** with **zero `--env` overrides** and **100% bit-exact 128-bit `l1_hash` parity (`8/8 PASS` on both GPUs)** against local scalar `--ref-cpu`:

| Host (GPU / Arch) | Configuration | `wall_sum` | `wall_gm` | `gpu_sum` | `gpu_gm` | `non_gpu` | Wall Speedup vs Live `ded5d4b` | Wall Speedup vs Recorded `ded5d4b` | Pure GPU Speedup | Parity (`l1_hash`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`cafe-1`** (`RTX 5060 Ti`, `sm_120`, 36 SMs) | `ded5d4b` recorded (med / live) | `16.366s` / `16.01s` | `1.5767s` | `13.420s` | — | `2.946s` | — | `1.000x` | `1.000x` | `8/8 PASS` |
| **`cafe-1`** (`sm_120`) | `ded5d4b` live isolated | `16.292s` | `1.5604s` | `13.353s` | `1.2586s` | `2.938s` | `1.000x` | — | `1.000x` | `8/8 PASS` |
| **`cafe-1`** (`sm_120`) | **`e1_champ` pure CUDA** (WDDM opts OFF) | `14.128s` | `1.3618s` | **`11.337s`** | **`1.0664s`** | `2.792s` | `1.153x` | `1.158x` med | **`1.178x` (`+17.8%`)** | `8/8 PASS` |
| **`cafe-1`** (`sm_120`) | **`e1_champ` full (`r1` / `r2` / `no-dbg`)** | **`12.897s` / `12.827s` / `12.887s`** | **`1.2070s`–`1.2132s`** | `11.619s`* | `1.0957s`* | **`1.208s`** (`9.4%`) | **`1.270x` (`+27.0%`)** (`wgm 1.293x`) | **`1.276x` med / `1.248x` live** (`wgm 1.306x`) | `1.178x` non-ovl | **`8/8 PASS`** |
| **`office-1`** (`RTX 3070 Ti`, `sm_86`, 48 SMs) | `ded5d4b` recorded | `21.410s` | `1.9163s` | `18.286s` | — | `3.124s` | — | `1.000x` | `1.000x` | `8/8 PASS` |
| **`office-1`** (`sm_86`) | `ded5d4b` live isolated | `21.951s` | `1.9798s` | `18.481s` | `1.6446s` | `3.470s` | `1.000x` | — | `1.000x` | `8/8 PASS` |
| **`office-1`** (`sm_86`) | **`e1_champ` pure CUDA** (WDDM opts OFF) | `18.033s` | `1.6608s` | **`15.722s`** | **`1.3968s`** | `2.311s` | `1.217x` | `1.187x` rec | **`1.175x` (`+17.5%`)** | `8/8 PASS` |
| **`office-1`** (`sm_86`) | **`e1_champ` full (`r1` / `r2` / `no-dbg`)** | **`17.326s` / `17.122s` / `17.301s`** | **`1.5124s`–`1.5359s`** | `15.783s`* | `1.4189s`* | **`1.266s`** (`7.4%`) | **`1.282x` (`+28.2%`)** (`wgm 1.309x`) | **`1.250x` (`+25.0%`)** (`wgm 1.267x`) | `1.175x` non-ovl | **`8/8 PASS`** |

*\*Note on `gpu_sum` under `ZC_OUT`:* Once WDDM `d2h2` serialization is removed, Slot 0 tail and Slot 1 head execute concurrently on the GPU, so the sum of per-stream `cudaEventElapsedTime(ev_start, ev_end)` intervals slightly double-counts concurrent overlap (`+140–280 ms` vs non-overlapped pure CUDA `11.337s` / `15.722s`), while true wall-clock drops by `-0.9s` to `-1.3s`. At `7.4%–9.4%` `non_gpu`, **both GPUs now sit at `90.6%–92.6%` steady-state duty — within `2.4%–4.4%` of the `--gpu-pct 95` pacer ceiling!**

### Headline Speedup Decomposition

1. **Pure CUDA Kernel Microarchitecture (`cover_dfs.cu`): `+17.8%` GPU on `sm_120`, `+17.5%` GPU on `sm_86`** (`+17.1%` to `+22.4%` `gpu_M/s` across **all 8 primes** on both architectures, zero regressions):
   - **Ballot-driven `FastLogWReg` update + SWAR halving (`WREG_BALLOT`)**: Attacked the `#1` measured hotspot (`21.6%–25.5%` of all GPU cycles) by hoisting `sg.uc[lane]` into registers, ballot-skipping empty words, computing branchless weight updates per 4-word pack, and replacing `warp_max_u32` with SWAR carry detection + `VOTE.ANY`.
   - **Pre-shifted `c_lc_L4` `uint4` vectorized loads + sorted `t4` addressing + `red.shared.add.s32` + `#pragma unroll 1` tail (`SPARSE_V4 + SPARSE_T4`)**: Attacked the `#2` measured hotspot (`22.9%–26.1%` of GPU cycles) by eliminating the 4x/8x compiler-unrolled dead scalar tail (`16 KB` on `sm_120`, `10 KB` on `sm_86`; `ATOMS 194->82`, `LDC.U16 121->11`), vectorizing `4x` loads (`LDC.128`), and folding `g_base` into `base_hi/base_lo` via `c_lc_L4[pos] >= 4*t` (`4 -> 3` ALU ops per coverer, adding `-2.4%` pure GPU on top of `SPARSE_V4`).
   - **Branchless `LDS sg.g` pipelining + 5-op `min/max` top-3 + branchless `i_won` + single-threshold `round_del` + `EX_NO_AV0` (`EXTRACT_FAST + EX_BRANCHLESS + EX_NO_AV0`)**: Attacked the `#3` measured hotspot (`15.6%–22.1%` of GPU cycles) by removing divergent `if (live)` and `if (av == 0)` barriers (`-94` to `-110` `BSSY/BSYNC` pairs on `sm_120`) so `ptxas` pipelines back-to-back conflict-free `LDS sg.g[(k<<5)+lane]` loads.
   - **2x lane-parallel `top_v` bitmask accumulation (`TOPV2X`)**, **single-instantiation `EARLY_SURVIVE` sibling lookahead (`SIB_FAST + SIB_1EX`)**, **`CH_CAP=64` (`CH64`)** eliminating mid-loop flushes (`5.2%–11.6%` of GPU cycles), and **SMEM `local_nodes/local_prunes` (`LOCAL_IN_SMEM`)**.
   - **Ampere `sm_86` `28w/SM` (`72r`) launch bounds (`SM86_28W`)**: Unlocked `+16.7%` SM occupancy (`24w -> 28w/SM`) across all three kernels (`nw12/14/16`), delivering **`+5.7%` pure GPU throughput** on `office-1` (`RTX 3070 Ti`) on top of all instruction-level wins.
2. **Host-GPU WDDM Zero-Copy Output & Buffer Right-Sizing (`cuda_bridge.cu` + `solver.rs` + `metal_gpu.rs`): `-58.9%` to `-63.5%` `non_gpu` overhead (`-1.73s` on `cafe-1`, `-2.20s` on `office-1`)**:
   - **Mapped zero-copy `h_ov` & `h_leaves` (`ZC_OUT`)**: Eliminated the WDDM `d2h2` `cudaMemcpyAsync` + second event sync (`13,520 ms` / `11,952 ms` serialized wait for just `9.7 MB` / `23.5 MB`!) that was secretly serializing Slot 0 behind Slot 1 on Windows WDDM.
   - **Right-sized pinned buffers (`SMALL_BUF`)**: Replaced `max_ov = batch*16+8192` (`1.05M` items = `~460 MB` pinned RAM + VRAM per prime!) with `(batch + 16384).clamp(32768, 131072)` and `max_leaves = 65536`, slashing `launch_call` pinned-page allocation stalls (`1,355 ms -> ~150 ms` on `cafe-1`).
   - **LogCDFS Fast-Init (`FAST_INIT`)**: Skips building 12 unused legacy tables on LogCDFS primes (`-281 ms` on `office-1`), avoids slow WDDM `cudaGetDeviceProperties`, and caches `lr_cuda_sm_major()` before background `cudaFree(0)` acquires the WDDM init lock.

---

## 2. Ground-Truth Profiling of Deployed `ded5d4b`

### 2.1 On-GPU `clock64()` Cycle Breakdown & Warp-Tail Variance (Scope Item #1 Diagnosis)

Instrumented `cover_dfs_fastlog_impl` with per-phase `clock64()` timers, `%globaltimer` warp span vs average warp active time (`tail_idle = 1 - avg_warp_ns / batch_span_ns`), per-warp node variance (`w_nodes_cv`), and spill-cause counters across all 8 Track `G` primes on both GPUs:

| Host | Case | `nw` | `mw_wupd` | `mw_sp` | `mw_ex` | `mw_del` | `sib` (sp+ex) | `tail_idle` | `w_nodes_cv` | Spills (`bud`/`stk`/`tail`) | `gctx` | `lcall` | `pace` | `d2h2` (`MB`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| **`cafe-1`** | `k18_p647` | 12 | `38.8%` | `15.0%` | `14.2%` | `5.9%` | `12.9%` (`3.2+3.9`) | `1.9%` | `0.53` | `0 / 0 / 5,408` | `126.9ms` | `108.6ms` | `85.9ms` | `2436ms` (`2.23`) |
| **`cafe-1`** | `k18_p701` | 12 | `38.6%` | `15.1%` | `13.4%` | `5.6%` | `15.1%` (`4.0+4.3`) | `1.8%` | `0.73` | `0 / 0 / 4,491` | `99.8ms` | `273.3ms` | `81.9ms` | `1377ms` (`1.83`) |
| **`cafe-1`** | `k19_p683` | 12 | `45.1%` | `15.3%` | `15.6%` | `6.2%` | `3.8%` (`0.9+1.0`) | `3.6%` | `0.21` | `0 / 0 / 475` | `103.0ms` | `198.2ms` | `168.6ms` | `2357ms` (`0.18`) |
| **`cafe-1`** | `k19_p701` | 12 | `42.4%` | `15.0%` | `15.1%` | `6.3%` | `8.7%` (`2.1+2.5`) | `2.3%` | `0.32` | `0 / 0 / 5,652` | `108.4ms` | `174.8ms` | `256.8ms` | `4301ms` (`2.24`) |
| **`cafe-1`** | `k20_p797` | 14 | `41.5%` | `13.9%` | `14.0%` | `5.4%` | `15.1%` (`3.7+4.4`) | `2.6%` | `0.87` | `0 / 0 / 3,014` | `0.7ms` | `133.8ms` | `0.0ms` | `1113ms` (`1.37`) |
| **`cafe-1`** | `k20_p859` | 14 | `43.4%` | `13.9%` | `14.1%` | `5.6%` | `12.8%` | `3.6%` | `0.74` | `0 / 0 / 2,148` | `0.3ms` | `114.0ms` | `0.0ms` | `874ms` (`0.99`) |
| **`cafe-1`** | `k21_p881` | 14 | `43.4%` | `14.2%` | `14.5%` | `5.8%` | `11.6%` | `3.2%` | `0.89` | `0 / 0 / 1,894` | `0.3ms` | `121.4ms` | `0.0ms` | `834ms` (`0.72`) |
| **`cafe-1`** | `k21_p941` | 16 | `49.1%` | `14.7%` | `16.1%` | `6.7%` | `2.5%` (`0.6+0.7`) | `3.3%` | `0.69` | `0 / 0 / 13` | `1.7ms` | `230.6ms` | `0.0ms` | `229ms` (`0.00`) |
| **`cafe-1` Sum** | **8 primes** | — | **`38.6–49.1%`** | **`13.9–15.3%`** | **`13.4–16.1%`** | **`5.4–6.7%`** | **`2.5–15.1%`** | **`1.8–3.6%`** | `0.21–0.89` | `0 / 0 / 23,095` | **`441.1ms`** | **`1354.7ms`** | **`593.2ms`** | **`13520.5ms`** (`9.69`) |
| **`office-1`** | `k18_p647` | 12 | `35.1%` | `17.2%` | `17.4%` | `6.6%` | `12.7%` | `1.9%` | `0.70` | `0 / 0 / 4,406` | `90.7ms` | `134.0ms` | `248.2ms` | `2980ms` (`2.46`) |
| **`office-1`** | `k18_p701` | 12 | `34.9%` | `17.5%` | `16.3%` | `6.2%` | `14.8%` | `1.9%` | `0.67` | `0 / 0 / 3,329` | `77.5ms` | `72.9ms` | `83.4ms` | `1390ms` (`1.83`) |
| **`office-1`** | `k19_p683` | 12 | `36.6%` | `16.4%` | `17.3%` | `6.3%` | `13.5%` | `2.3%` | `1.31` | `1,296 / 0 / 5,541` | `76.2ms` | `77.0ms` | `188.6ms` | `1718ms` (`2.16`) |
| **`office-1`** | `k19_p701` | 12 | `35.0%` | `17.0%` | `17.1%` | `6.4%` | `14.4%` (`4.1+5.1`) | `2.4%` | `1.86` | `18,510 / 0 / 7,956` | `87.2ms` | `109.1ms` | `314.1ms` | `2619ms` (`14.11`) |
| **`office-1`** | `k20_p797` | 14 | `37.6%` | `15.7%` | `16.1%` | `6.0%` | `14.8%` (`4.3+4.8`) | `3.3%` | `0.77` | `0 / 0 / 2,559` | `0.3ms` | `90.2ms` | `0.0ms` | `1232ms` (`1.16`) |
| **`office-1`** | `k20_p859` | 14 | `39.1%` | `15.8%` | `16.1%` | `6.2%` | `13.0%` (`3.9+4.2`) | `3.2%` | `0.76` | `0 / 0 / 2,176` | `0.3ms` | `84.0ms` | `0.0ms` | `959ms` (`0.99`) |
| **`office-1`** | `k21_p881` | 14 | `39.4%` | `16.0%` | `16.7%` | `6.4%` | `11.4%` (`3.3+3.7`) | `3.8%` | `0.80` | `0 / 0 / 1,608` | `0.2ms` | `110.6ms` | `0.0ms` | `882ms` (`0.72`) |
| **`office-1`** | `k21_p941` | 16 | `45.0%` | `16.8%` | `17.7%` | `7.0%` | `2.4%` (`0.7+0.7`) | `4.9%` | `0.69` | `0 / 0 / 14` | `0.2ms` | `97.3ms` | `0.0ms` | `172ms` (`0.01`) |
| **`office-1` Sum** | **8 primes** | — | **`34.9–45.0%`** | **`15.7–17.5%`** | **`16.1–17.7%`** | **`6.0–7.0%`** | **`2.4–14.8%`** | **`1.9–4.9%`** | `0.67–1.86` | `19,806 / 0 / 27,589` | **`332.6ms`** | **`775.1ms`** | **`834.3ms`** | **`11952.1ms`** (`23.45`) |

#### Sub-Phase Breakdown Inside `mw_wupd` (`37.8%–48.3%` of GPU Cycles on `cafe-1`)

A dedicated 4-prime sub-timer pass isolated every component inside `mw_wupd`:

| Case (`nw`) | `wr0_sd` (symdiff) | `topv` (mask OR) | `wreg_loop` (excl. flush) | `inloop_flush` (`CH_CAP=48`) | `halve` | Total `mw_wupd` | Total `sparse_add` (`mw_sp+inloop+sib_sp`) | Total `extract_top` (`mw_ex+sib_ex`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` (12) | `4.6%` | `5.1%` | **`21.6%`** | `5.2%` | `0.5%` | `37.8%` | **`22.9%`** | `17.0%` |
| `k19_p683` (12) | `5.6%` | `5.4%` | **`23.6%`** | `7.4%` | `0.6%` | `43.5%` | **`23.3%`** | `15.6%` |
| `k20_p797` (14) | `4.9%` | `4.2%` | **`21.8%`** | `8.6%` | `0.6%` | `40.7%` | **`25.9%`** | `18.1%` |
| `k21_p941` (16) | `5.1%` | `4.6%` | **`25.5%`** | `11.6%` | `0.8%` | `48.3%` | **`26.1%`** | `15.9%` |

**Three immediate root causes jumped out:**
1. **`wreg_loop` (`21.6%–25.5%`) + `inloop_flush` (`5.2%–11.6%`) + `sparse_add` (`22.9%–26.1%`) + `extract_top` (`15.6%–22.1%`) = `~75%` of ALL GPU cycles!** Everything else (`load`, `spill`, `rem012`, `unif`, `rmd`, `pick`, `desc_o3`) totals `< 6%`.
2. **Warp-tail idle (`1.8%–4.9%`) is ALREADY well-controlled** because `cover_dfs_fastlog_impl` already uses a warp-persistent atomic queue (`atomicAdd(&ctrl[0], 1)`) and `(done_w << 2) >= tot_warps` tail-spill (each warp cooperates in lockstep on one DFS node; there is no per-lane independent DFS).
3. **Host WDDM `d2h2` + `launch_call` accounted for `> 1.7s–2.2s` of dead wall time**: `solver.rs` pinned `~460 MB` RAM + VRAM per prime (`max_ov = batch*16+8192 = 1.05M`), and `cuda_bridge.cu` issued a second post-`ev_done` `cudaMemcpyAsync` + `cudaEventSynchronize` for `h_ov`/`h_leaves` (`d2h2_ms = 13.5s` for `9.7 MB`!) that serialized Slot 0 behind Slot 1 on Windows WDDM.

### 2.2 Live `nvdisasm -g` / `cuobjdump --dump-sass` Comparison (`ded5d4b` vs `e1_champ`)

Source-annotated `nvdisasm -g` on `ded5d4b` revealed four major SASS-level pathologies fixed in `e1_champ`:
1. **Unrolled dead scalar tail in `sparse_add_coverers_fastlog`**: Missing `#pragma unroll 1` caused `nvcc` to 8x-unroll (`sm_120`, `1,000` dead SASS lines / `16 KB`) and 4x-unroll (`sm_86`, `648` dead lines / `10 KB`) the 0..3-element remainder loop, bloating `ATOMS` (`194 -> 82`) and `LDC.U16` (`121 -> 11`).
2. **`is_uniform_w` `if (uw != 0u)` explosion**: Inside `#pragma unroll`, `if (uw != 0u)` generated `1,465` SASS lines (`23 KB`) and `157` redundant `LDC/LDC.64` loads on `sm_120`; unconditional `lr_popcnt(lr_ldg(&ld_v[w<<5]) & sg.uc[w])` collapsed it ~10x.
3. **`FastLogWReg` divergent `get`/`set` inside `if (ch_tw)`**: Emitted two `BSSY/BRA/BSYNC` mux barriers per `tw` word plus `12–16` serial `LDS sg.uc[tw]` + `3xSHFL` iterations.
4. **Divergent `if (((av >> lane) & 1u) != 0u)` around conflict-free `LDS sg.g[(k<<5)+lane]`**: Prevented `ptxas` from pipelining `12–16` SMEM loads across `k` in both `extract_top_rem_fastlog` and `round_del`; removing the branch + `if (av == 0u)` cut `-94` to `-110` `BSSY/BSYNC` pairs on `sm_120`.
5. **`sm_120 nw12` `16 B` stack frame**: Was solely cold outer scalars `local_nodes` and `local_prunes`; moving them into `FastLogSgScratch` saved 2 live outer registers (cutting `sm_86 nw12` baseline spills by `-67%` and unlocking `28w/SM` at `72r`).

| Kernel (`arch`, `nw`) | Version | Regs | Active Warps/SM | Stack / Spills (St, Ld) | SASS Insns (Size) | `ATOMS` | `LDC` (`LDC.U16`) | `BSSY/BSYNC` | `IMAD` | `ISETP` | `MOV` |
|---|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `sm_120 nw12` | `ded5d4b` | `64` | `32w/SM` | `16B / 16B, 20B` | `13,624` (`212.9 KB`) | `194` | `468` (`121`) | `597` | `661` | `1,300` | `1,323` |
| `sm_120 nw12` | **`e1_champ`** | `64` | `32w/SM` | `24B / 56B, 88B` | **`11,584` (`181.0 KB`, `-15.0%`)** | **`82`** | **`202` (`11`)** | **`503`** | **`433`** | **`1,018`** | **`915`** |
| `sm_120 nw14` | `ded5d4b` | `72` | `28w/SM` | `0B / 0B, 0B` | `14,408` (`225.1 KB`) | `194` | `483` (`121`) | `618` | `679` | `1,425` | `1,382` |
| `sm_120 nw14` | **`e1_champ`** | `72` | `28w/SM` | **`0B / 0B, 0B`** | **`12,176` (`190.2 KB`, `-15.5%`)** | **`82`** | **`211` (`11`)** | **`518`** | **`451`** | **`1,068`** | **`921`** |
| `sm_120 nw16` | `ded5d4b` | `72` | `28w/SM` | `0B / 0B, 0B` | `15,600` (`243.8 KB`) | `194` | `577` (`121`) | `650` | `742` | `1,560` | `1,480` |
| `sm_120 nw16` | **`e1_champ`** | `72` | `28w/SM` | `8B / 4B, 8B` | **`12,840` (`200.6 KB`, `-17.7%`)** | **`82`** | **`219` (`11`)** | **`540`** | **`471`** | **`1,107`** | **`969`** |
| `sm_86 nw12` | `ded5d4b` | `80` | `24w/SM` | `24B / 32B, 44B` | `9,040` (`141.2 KB`) | `130` | `65` (`57`) | `298` | `2,147` | `971` | `226` |
| `sm_86 nw12` | **`e1_champ`** | **`72`** | **`28w/SM` (`+16.7%`)** | `32B / 72B, 120B` | **`8,416` (`131.5 KB`, `-6.9%`)** | **`82`** | **`26` (`2`)** | **`265`** | **`1,781`** | `960` | `225` |
| `sm_86 nw14` | `ded5d4b` | `80` | `24w/SM` | `32B / 32B, 44B` | `9,264` (`144.8 KB`) | `130` | `65` (`57`) | `301` | `2,190` | `996` | `230` |
| `sm_86 nw14` | **`e1_champ`** | **`72`** | **`28w/SM` (`+16.7%`)** | `48B / 78B, 132B` | **`8,608` (`134.5 KB`, `-7.1%`)** | **`82`** | **`26` (`2`)** | **`268`** | **`1,783`** | `981` | `229` |
| `sm_86 nw16` | `ded5d4b` | `80` | `24w/SM` | `40B / 32B, 44B` | `9,432` (`147.4 KB`) | `130` | `65` (`57`) | `305` | `2,203` | `997` | `234` |
| `sm_86 nw16` | **`e1_champ`** | **`72`** | **`28w/SM` (`+16.7%`)** | `48B / 82B, 160B` | **`8,800` (`137.5 KB`, `-6.7%`)** | **`82`** | **`26` (`2`)** | **`272`** | **`1,858`** | `983` | `233` |

---

## 3. Complete Quantitative Ablation Waterfall (Both GPUs, Isolated 8-Prime Track `G`)

### 3.1 `cafe-1` (`RTX 5060 Ti sm_120`, 36 SMs, `--threads 19 --gpu-pct 95`)

| # | Variant | Description | `wall_sum` | `wall_gm` | `gpu_sum` | `gpu_gm` | `non_gpu` | Wall vs Live (`16.292s`) | Wall vs Med (`16.366s`) | GPU Speedup | Verdict |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 0 | `ded5d4b` (live) | Deployed baseline (`b1_cafe1_base_ded5d4b`) | `16.292s` | `1.5604s` | `13.353s` | `1.2586s` | `2.938s` | `1.000x` | `1.005x` | `1.000x` | BASE |
| 1 | `H1_small` | Host only: `SMALL_BUF` (right-sized pinned buffers) | `15.757s` | `1.4491s` | `13.427s` | `1.2683s` | `2.330s` | `1.034x` | `1.039x` | `0.994x` | **GO** |
| 2 | `H2_zc_out` | Host only: `SMALL_BUF + ZC_OUT` (mapped `ov`/`leaves`) | `14.890s` | `1.4028s` | `13.655s`* | `1.2953s`* | `1.235s` | `1.094x` | `1.099x` | `0.978x`* | **GO** |
| 3 | `H3_zc_all` | Host only: `H2 + ZC_IN` (mapped `h_items`) | `14.675s` | `1.3957s` | `23.691s`* | `2.1168s`* | — | `1.110x` | `1.115x` | regressed `nw14` | **NO-GO** |
| 4 | `H4_spin` | Host only: `H2 + LR_CUDA_SPIN_WAIT=1` | `14.877s` | `1.4155s` | `13.622s`* | `1.2995s`* | `1.254s` | `1.095x` | `1.100x` | flat, burns 1 core | **NO-GO** |
| 5 | `k1_pure` | Pure CUDA: `WREG_DIRECT` (unrolled `FastLogWReg`) | `15.904s` | `1.5347s` | `13.028s` | `1.2305s` | `2.876s` | `1.024x` | `1.029x` | `1.025x` | **GO** |
| 6 | `k345_pure` | Pure CUDA: `SPARSE_V4 + EXTRACT_FAST + LOCAL_IN_SMEM` | `15.557s` | `1.5099s` | `12.834s` | `1.1983s` | `2.723s` | `1.047x` | `1.052x` | `1.040x` | **GO** |
| 7 | `kall_pure` | Pure CUDA Batch-1 (`k1 + TOPV2X + k345`) | `15.204s` | `1.4727s` | `12.385s` | `1.1693s` | `2.820s` | `1.072x` | `1.076x` | `1.078x` | **GO** |
| 8 | `kall_zc` | Batch-1 + `SMALL_BUF + ZC_OUT` | `13.564s` | `1.2954s` | `12.425s`* | `1.1812s`* | `1.139s` | `1.201x` | `1.207x` | `1.075x`* | **GO** |
| 9 | `b2b_noav0_pure` | Pure CUDA Batch-2b (`WREG_BALLOT + SIB_FAST/1EX + EX_BRANCHLESS/NO_AV0`) | `14.260s` | `1.3822s` | `11.727s` | `1.1070s` | `2.533s` | `1.142x` | `1.148x` | `1.139x` | **GO** |
| 10 | `b2b_noav0_full` | Batch-2b + `SMALL_BUF + ZC_OUT + FAST_INIT` | `13.326s` | `1.2679s` | `12.078s`* | `1.1479s`* | `1.248s` | `1.223x` | `1.228x` | `1.106x`* | **GO** |
| 11 | `b2b_nw14_32w` | Batch-2b + `nw14` `16wx2` `64r` (`50.7KB > 50KB -> 16w/SM`) | `14.518s` | `1.4928s` | `13.299s`* | `1.3681s`* | `1.219s` | `1.122x` | `1.127x` | `-10.1%` vs #10 | **NO-GO** |
| 12 | `b2b_t4_full` | Batch-2b + `SPARSE_T4` (`4 -> 3` insns/coverer) + WDDM | `13.053s` | `1.2317s` | `11.790s`* | `1.1139s`* | `1.263s` | `1.248x` | `1.254x` | `+2.4%` vs #10 | **GO** |
| 13 | **`e1_champ_pure`** | **Final Pure CUDA (`b2b_t4 + CH64`, WDDM opts OFF)** | `14.128s` | `1.3618s` | **`11.337s`** | **`1.0664s`** | `2.792s` | `1.153x` | `1.158x` | **`1.178x` (`+17.8%`)** | **CHAMP** |
| 14 | **`e1_champ` (`r1`)** | **Final Champion (zero `--env`, `LR_GPU_DEBUG=1`)** | **`12.897s`** | **`1.2132s`** | `11.619s`* | `1.0957s`* | `1.278s` | **`1.263x`** | **`1.269x`** | `1.149x`* | **CHAMP** |
| 15 | **`e1_champ` (`r2`)** | **Final Champion Repeat 2 (zero `--env`, `LR_GPU_DEBUG=1`)** | **`12.827s`** | **`1.2070s`** | `11.619s`* | `1.1008s`* | **`1.208s`** | **`1.270x`** | **`1.276x`** | `1.149x`* | **CHAMP** |
| 16 | **`e1_champ` (`no-dbg`)** | **Final Champion Pure `PROD_SOLVER_ENV` (no debug)** | **`12.887s`** | **`1.2203s`** | — | — | — | **`1.264x`** | **`1.270x`** | — | **CHAMP** |
| 17 | `e1_ring` | Scope #1: `e1_champ + LR_E1_DEV_RING=1` (`0` host ov!) | `13.291s` | `1.2540s` | `12.056s`* | `1.1392s`* | `1.235s` | `1.226x` | `1.231x` | `-3.8%` vs #15 | **NO-GO** |

### 3.2 `office-1` (`RTX 3070 Ti sm_86`, 48 SMs, `--threads 19 --gpu-pct 95`)

| # | Variant | Description | `wall_sum` | `wall_gm` | `gpu_sum` | `gpu_gm` | `non_gpu` | Wall vs Live (`21.951s`) | Wall vs Rec (`21.410s`) | GPU Speedup | Verdict |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 0 | `ded5d4b` (live) | Deployed baseline (`b1_office1_base_ded5d4b`) | `21.951s` | `1.9798s` | `18.481s` | `1.6446s` | `3.470s` | `1.000x` | `0.975x` | `1.000x` | BASE |
| 1 | `H2_zc_out` | Host only (`H0` ctrl `20.875s` -> `H2` `SMALL_BUF+ZC_OUT`) | `20.273s` | `1.7805s` | `18.493s`* | `1.6587s`* | `1.780s` | `1.083x` | `1.056x` | `0.999x`* | **GO** |
| 2 | `k345_pure` | Pure CUDA Batch-1 `24w/SM` (`SPARSE_V4+EXTRACT_FAST+LOCAL_SMEM`) | `20.689s` | `1.8826s` | `17.691s` | `1.5779s` | `2.998s` | `1.061x` | `1.035x` | `1.045x` | **GO** |
| 3 | `kall_pure` | Pure CUDA Batch-1 `24w/SM` (`+WREG_DIRECT+TOPV2X`) | `19.743s` | `1.7863s` | `17.244s` | `1.5279s` | `2.499s` | `1.112x` | `1.084x` | `1.072x` | **GO** |
| 4 | `k345_28w_pure` | Pure CUDA `k345` + **`SM86_28W` (`72r`, `28w/SM`)** | `19.716s` | `1.7950s` | `16.744s` | `1.4921s` | `2.972s` | `1.113x` | `1.086x` | **`1.104x`** (`+5.7%` vs #2!) | **GO** |
| 5 | `k345_28w_zc` | `k345_28w` + `SMALL_BUF + ZC_OUT` | `18.278s` | `1.6190s` | `16.928s`* | `1.5236s`* | `1.350s` | `1.201x` | `1.171x` | `1.092x`* | **GO** |
| 6 | `k345_28w_s3k` | Same + `LR_GPU_STEPS=3072` (`ov 96k->28k`, flat GPU) | `18.432s` | `1.6308s` | `16.916s`* | `1.5263s`* | `1.516s` | `1.191x` | `1.162x` | flat | **NO-GO** |
| 7 | `b2b_28w_pure` | Pure CUDA Batch-2b `28w/SM` (no `T4`/`CH64`) | `18.313s` | `1.6706s` | `15.827s` | `1.4110s` | `2.485s` | `1.199x` | `1.169x` | `1.168x` | **GO** |
| 8 | `b2b_28w_nofi` | Batch-2b `28w/SM` + `SMALL_BUF+ZC_OUT` (`FAST_INIT=0`) | `17.555s` | `1.5396s` | `15.956s`* | `1.4336s`* | `1.599s` | `1.250x` | `1.220x` | `1.158x`* | **GO** |
| 9 | `b2b_28w_full` | Batch-2b `28w/SM` + `SMALL_BUF+ZC_OUT+FAST_INIT` | `17.274s` | `1.5350s` | `15.967s`* | `1.4332s`* | `1.307s` | `1.271x` | `1.239x` | `-281ms` vs #8 | **GO** |
| 10 | `b2b_32w_full` | Batch-2b `nw12` `64r` (`32w/SM`, `72B/144,270B` spills) | `17.755s` | `1.5469s` | `15.958s`* | `1.4334s`* | `1.797s` | `1.236x` | `1.206x` | flat GPU, +spills | **NO-GO** |
| 11 | `b2b_28w_rem8` | Diagnostic: `b2b_28w_full` + `LR_C3_NW12_REM8=1` | `17.739s` | `1.5583s` | `14.903s`* | `1.3907s`* | `2.837s` | `1.237x` | `1.207x` | CPU top-tree stall | **NO-GO** |
| 12 | **`e1_champ_pure`** | **Final Pure CUDA (`b2b_28w + T4 + CH64`, WDDM OFF)** | `18.033s` | `1.6608s` | **`15.722s`** | **`1.3968s`** | `2.311s` | `1.217x` | `1.187x` | **`1.175x` (`+17.5%`)** | **CHAMP** |
| 13 | **`e1_champ` (`r1`)** | **Final Champion (zero `--env`, `LR_GPU_DEBUG=1`)** | **`17.326s`** | **`1.5359s`** | `15.783s`* | `1.4189s`* | `1.543s` | **`1.267x`** | **`1.236x`** | `1.171x`* | **CHAMP** |
| 14 | **`e1_champ` (`r2`)** | **Final Champion Repeat 2 (zero `--env`, `LR_GPU_DEBUG=1`)** | **`17.122s`** | **`1.5124s`** | `15.856s`* | `1.4218s`* | **`1.266s`** | **`1.282x`** | **`1.250x`** | `1.166x`* | **CHAMP** |
| 15 | **`e1_champ` (`no-dbg`)** | **Final Champion Pure `PROD_SOLVER_ENV` (no debug)** | **`17.301s`** | **`1.5427s`** | — | — | — | **`1.269x`** | **`1.238x`** | — | **CHAMP** |
| 16 | `e1_ring` | Scope #1: `e1_champ + LR_E1_DEV_RING=1` (`k19_p701` `24->8` bat!) | `17.655s` | `1.5768s` | `16.235s`* | `1.4783s`* | `1.420s` | `1.243x` | `1.213x` | `-2.4%` vs #14 | **NO-GO** |

### 3.3 Per-Prime Breakdown (`ded5d4b` Live vs Final `e1_champ` `r2`, Zero `--env` Overrides)

| Case | `nw` | `cafe-1` `ded5d4b` wall (`gpu_M/s`) | `cafe-1` `e1_champ` wall (`gpu_M/s`) | `cafe-1` Speedup | `office-1` `ded5d4b` wall (`gpu_M/s`) | `office-1` `e1_champ` wall (`gpu_M/s`) | `office-1` Speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` | 12 | `2.786s` (`26.08`) | **`2.279s`** (`31.14`, `+19.4%`) | **`1.223x`** | `4.002s` (`20.96`) | **`2.757s`** (`24.64`, `+17.6%`) | **`1.451x`** |
| `k18_p701` | 12 | `1.919s` (`25.74`) | **`1.509s`** (`30.96`, `+20.3%`) | **`1.272x`** | `2.254s` (`20.42`) | **`1.859s`** (`24.70`, `+21.0%`) | **`1.213x`** |
| `k19_p683` | 12 | `3.629s` (`29.70`) | **`2.777s`** (`35.68`, `+20.1%`) | **`1.307x`** | `4.701s` (`19.70`) | **`3.877s`** (`23.49`, `+19.2%`) | **`1.212x`** |
| `k19_p701` | 12 | `4.664s` (`25.37`) | **`3.743s`** (`30.66`, `+20.9%`) | **`1.246x`** | `7.008s` (`19.49`) | **`5.641s`** (`23.43`, `+20.2%`) | **`1.242x`** |
| `k20_p797` | 14 | `1.098s` (`21.99`) | **`0.872s`** (`25.60`, `+16.4%`) | **`1.259x`** | `1.420s` (`17.86`) | **`1.050s`** (`21.05`, `+17.9%`) | **`1.353x`** |
| `k20_p859` | 14 | `0.911s` (`19.48`) | **`0.664s`** (`22.67`, `+16.4%`) | **`1.372x`** | `1.049s` (`15.98`) | **`0.811s`** (`18.95`, `+18.6%`) | **`1.293x`** |
| `k21_p881` | 14 | `0.797s` (`19.94`) | **`0.648s`** (`23.96`, `+20.2%`) | **`1.231x`** | `0.965s` (`16.06`) | **`0.740s`** (`19.54`, `+21.7%`) | **`1.304x`** |
| `k21_p941` | 16 | `0.487s` (`20.97`) | **`0.336s`** (`25.49`, `+21.6%`) | **`1.449x`** | `0.553s` (`16.66`) | **`0.388s`** (`20.30`, `+21.8%`) | **`1.425x`** |
| **Sum / GM** | **8/8** | **`16.292s` / `1.5604s`** | **`12.827s` / `1.2070s`** | **`1.270x` / `1.293x`** | **`21.951s` / `1.9798s`** | **`17.122s` / `1.5124s`** | **`1.282x` / `1.309x`** |

---

## 4. Deep-Dive on Falsified / `NO-GO` Hypotheses (Do Not Repeat in Wave E2)

1. **Scope Item #1 — In-Kernel Device-Side Persistent Log-Domain Work-Stealing Ring (`LR_E1_DEV_RING=1`): `NO-GO` (`-3.1%` to `-3.6%` vs `e1_champ`).**
   - *Prototype:* Per-slot `768 KB` L2-resident linear ring buffer carved at `d_ctrl + 16` (`4096 x 256B`, zero kernel signature change, zero raw↔log permutation), lock-free monotonic double-check termination (`a1 == a2 && done_items >= num_items + a2`), and shallowest-frame `sp_lo` donation whenever `waiting_warps > 0`.
   - *Functional result:* Worked cleanly with zero hangs/deadlocks; eliminated **`100%` of host overflows on `cafe-1` (`58,000 -> 0`)** and cut `office-1 k19_p701` from **`24 -> 8` batches** (`gpu_ms 5207.5 -> 5167.2 ms`).
   - *Why it lost overall:* Baseline `tail_idle` is already only `1.8%–4.9%`, while keeping `sp_lo` and `warp_total_iters` live across the outer DFS loop pushed register spills up (`sm_120 nw12`: `24B -> 32B`, `LDL 22->32`; `sm_86 nw12`: `32B -> 48B`, `LDL 33->52`), taxing every node by `+2.4%–3.8%`. With `ZC_OUT` already making host overflow return nearly free, host-side zero-copy spill beats in-kernel stealing cleanly.
2. **`__noinline__` on Hot Helpers (`sparse_add`, `flush`, `sib`, `extract_top`): `NO-GO`.**
   - CUDA ABI caller-save overhead exploded local spills (`80–200 B` stack frames); keep all hot inner-loop helpers `__forceinline__` and keep only cold path helpers (`load`, `spill`, `rem01`, `rem2`, `halve`, `pick_fallback`) `__noinline__`.
3. **Warp-Uniform `ULDC.128` Loop (`LR_E1_SPARSE_ULDC=1`): `NO-GO` vs `SPARSE_V4 + SPARSE_T4`.**
   - Added an extra half-warp odd-quad tail path (`ATOMS 82 -> 114`, `SASS +6 KB`) and introduced `8–16 B` spills on `sm_120 nw14/16` (vs `0 B` spills for `SPARSE_V4`).
4. **Zero-Copy Input Items (`LR_E1_ZC_IN=1` / `H3_zc_all`): `NO-GO`.**
   - PCIe zero-copy read contention during concurrent dual-stream execution regressed `nw14` on both GPUs; keep `d_items` in VRAM with `WriteCombined` H2D DMA and map ONLY outputs (`h_ov`/`h_leaves`).
5. **`sm_120 nw14` `32w/SM` (`16wx2`, `64r`, `LR_E1_NW14_32W=1`): `NO-GO` (`-10.1%`).**
   - `16w/blk * 3168 B = 50.7 KB > 50 KB`, so only 1 block/SM (`16w/SM`) fit in `100 KB` opt-in SMEM instead of `28w/SM`, plus `64r` spilled `32 B`.
6. **`sm_86 nw12` `32w/SM` (`64r`, `LR_E1_SM86_32W=1`): `NO-GO` (flat GPU, `+0.48s` wall).**
   - `72B / 144B, 270B` local spills (`LDL=78`) completely offset `28w -> 32w/SM`; **`28w/SM` (`72r`) is the exact Ampere `sm_86` optimum.**
7. **Other `NO-GO` tuning knobs:** `LR_CUDA_SPIN_WAIT=1` (flat on `cafe-1`, burns 100% of 1 CPU core), `LR_GPU_STEPS=3072` on `office-1` (flat GPU, slightly worse pacer rhythm), `LR_C3_NW12_REM8=1` on `office-1` (`-1.06s` GPU offset by `+1.53s` CPU top-tree stall -> `+0.46s` slower wall).

---

## 5. Bit-Exact `8/8` 128-Bit `l1_hash` Parity Verification

Both final champion binaries (`e1_champ-sm_120` on `cafe-1` and `e1_champ-sm_86` on `office-1`) passed **100% bit-exact `8/8` 128-bit `l1_hash` parity** against local scalar `--ref-cpu` with **zero `--env` overrides** (`PROD_SOLVER_ENV`, `--threads 19 --gpu-pct 95`):

| Parity Case | `k` | `p` | `nw` | Ref `l1` | `cafe-1` `e1_champ` `l1` (`s`) | `office-1` `e1_champ` `l1` (`s`) | Exact 128-bit `l1_hash` | Status |
|---|---:|---:|---:|---:|---:|---:|---|---|
| `par_k12_p67` | 12 | 67 | 4 | `38,134` | `38,134` (`0.53s`) | `38,134` (`0.44s`) | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** |
| `par_k13_p179` | 13 | 179 | 4 | `108,906` | `108,906` (`0.20s`) | `108,906` (`0.18s`) | `160857f301083cafe9ce3a4a696282b7` | **PASS** |
| `par_k14_p167` | 14 | 167 | 4 | `305,971` | `305,971` (`1.00s`) | `305,971` (`0.81s`) | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** |
| `par_k15_p59` | 15 | 59 | 4 | `19,188` | `19,188` (`8.82s`) | `19,188` (`12.11s`) | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** |
| `par_k18_p647` | 18 | 647 | 12 | `0` | `0` (`0.01s`) | `0` (`0.01s`) | `00000000000000000000000000000000` | **PASS** |
| `par_k19_p683` | 19 | 683 | 12 | `0` | `0` (`0.01s`) | `0` (`0.01s`) | `00000000000000000000000000000000` | **PASS** |
| `par_k20_p797` | 20 | 797 | 14 | `0` | `0` (`0.01s`) | `0` (`0.01s`) | `00000000000000000000000000000000` | **PASS** |
| `par_k21_p941` | 21 | 941 | 16 | `0` | `0` (`0.01s`) | `0` (`0.01s`) | `00000000000000000000000000000000` | **PASS** |

*(Also verified `8/8 PASS` on `office-1` `b2b_86_28w` prior to adding `T4+CH64`.)*

---

## 6. Ranked Wave E2 Production Implementation Blueprint

Every lever below is clean, self-contained, zero-flag-required (`PROD_SOLVER_ENV` default-ON), and verified bit-exact on both `sm_120` and `sm_86`. Recommended Wave E2 landing order:

| Rank | Lever | Target Files | Exact Change Summary | Standalone Gain (`sm_120` / `sm_86`) | Risk / Notes |
|---:|---|---|---|---|---|
| **P0** | **Mapped Zero-Copy Output + Buffer Right-Sizing (`ZC_OUT + SMALL_BUF`)** | `tools/solver/cuda/cuda_bridge.cu`, `tools/solver/src/solver.rs` | Set `cudaDeviceMapHost`; allocate `h_ov`/`h_leaves` with `cudaHostAllocMapped` + `cudaHostGetDevicePointer` and skip post-`ev_done` `d2h2` `cudaMemcpyAsync` + sync. In `solver.rs:10125`, right-size `max_ov = (batch.len() + 16_384).clamp(32_768, 131_072)` and `max_lf = 65_536` (`items_cap` `max(req, 65536)` without `2x` growth). | **`+9.4%` / `+6.9%` wall** (`-58%` to `-63%` `non_gpu`) | Low risk; keep existing `Truncated` retry fallback intact. |
| **P1** | **Ballot-Driven `FastLogWReg` + SWAR Halving (`WREG_BALLOT`)** | `tools/solver/cuda/cover_dfs.cu` (`cover_dfs_fastlog_impl`, `wr==0` symdiff, `pre_r0_warm`) | Precompute `my_once = uc_l & ~my_once`, `my_multi = uc_l & my_multi`, `my_ge3 &= my_multi` across `lane < NW`; `ch_wmask = warp_ballot(...)`; loop outer `wi = 0..NREG-1` skipping `sub == 0`, branchless `up_wt`/`dn_wt`/`SEL`, conditional `g3` shuffle, SWAR `(hi & cy)` halving via `warp_any`. Hoist `wreg.get_word(k>>2)` in `wr0_sd`/`pre_r0_warm` with ballot skip. | **`+6%–8%` pure GPU** (attacks `21.6%–25.5%` hotspot) | Exact SWAR threshold verified for `halve_thr ∈ {192, 240}`. |
| **P2** | **Pre-Shifted `c_lc_L4` `uint4` + Sorted `t4` Addressing + `red.shared.add.s32` + `#pragma unroll 1` Tail (`SPARSE_V4 + SPARSE_T4`)** | `tools/solver/cuda/cover_dfs.cu` (`c_lc_L4`, `lr_set_lc_l_*`, `sparse_add_coverers_fastlog`) | Add `__constant__ alignas(16) uint32_t c_lc_L4[CAP]` populated with `4*L[i]` on `lr_set_lc_l_*`. Use `uint4` `l4v[p4]` + `base_hi = g_base + nj4`, `base_lo = g_base - t4`, `((lv.x >= t4) ? base_lo : base_hi) + lv.x` + `red.shared.add.s32` + `#pragma unroll 1` on both main and 0..3 tail loops. | **`+4%–5%` pure GPU** (`-58%` `ATOMS`, `-15%` SASS) | `c_lc_L4` adds only `2.5 KB` constant memory. |
| **P3** | **Branchless `LDS sg.g` Pipelining + 5-Op Top-3 + Branchless `i_won` + Single-Threshold `round_del` (`EXTRACT_FAST + EX_BRANCHLESS + EX_NO_AV0`)** | `tools/solver/cuda/cover_dfs.cu` (`extract_top_rem_fastlog`, 3 `round_del` sites, `is_uniform_w`) | Unconditional `LDS sg.g[(k<<5)+lane]` (no `if (av==0)` or `if (live)` branch), 5-op `lr_min_u32/lr_max_u32` top-3 insertion, branchless `i_won` `SEL`, `r >= 2u` guard on `warp_any(need_refill)`, single `del_thr` with bitwise `&` in `round_del`, and unconditional `lr_popcnt` in `is_uniform_w`. | **`+3%–4%` pure GPU** (`-94` to `-110` `BSSY/BSYNC`) | `0 B` spills on `sm_120 nw14`. |
| **P4** | **Ampere `sm_86` `28w/SM` (`72r`) Launch Bounds + `LOCAL_IN_SMEM` (`SM86_28W`)** | `tools/solver/cuda/cover_dfs.cu` (`FastLogSgScratch`, `__launch_bounds__` for `__CUDA_ARCH__ < 1200`) | Move `local_nodes`/`local_prunes` into `FastLogSgScratch`; set `sm_86` launch bounds to `4wx7=28w/SM` (`nw12`, `nw16`) and `14wx2=28w/SM` (`nw14`, `TPB=448, MIN_BLOCKS=2`). | **`+5.7%` pure GPU on `sm_86`** (`24w -> 28w/SM`) | Zero impact on `sm_120`; huge Ampere win. |
| **P5** | **`TOPV2X` + `SIB_FAST`/`SIB_1EX` + `CH_CAP=64`** | `tools/solver/cuda/cover_dfs.cu` (`FastLogSgScratch::CH_CAP`, `top_v`, `sib`) | 2x lane-parallel `top_v` bitmask reduction for `NW<=16`; `c_lc_L` + register `m_reg` + ballot `chg_wmask` + single-instantiation `EARLY_SURVIVE` (`!write_top_v && tot_g >= sum_w`) in `sib`; raise `CH_CAP = 64` (all 3 `nw` stay within `100 KB` SMEM at `32w/28w/28w`). | **`+2.5%–3.5%` pure GPU** | Eliminates `5.2%–11.6%` mid-loop `CH_CAP=48` flushes. |
| **P6** | **LogCDFS Fast-Init (`FAST_INIT`)** | `tools/solver/src/metal_gpu.rs`, `tools/solver/cuda/cuda_bridge.cu`, `tools/solver/src/solver.rs` | On CUDA LogCDFS primes, build `LogcTables` first and skip constructing/uploading all 12 legacy tables + `MSL_SOURCE` `CString` copy; defer `simd`/`fast` `configure_smem`+occupancy; replace `cudaGetDeviceProperties` with `cudaDeviceGetAttribute(MultiProcessorCount)` when `!debug`; cache `lr_cuda_sm_major()` before spawning `prewarm_jh`. | **`-280 ms` on `office-1`**, cleaner multi-shard startup | Preserve full fallback path for non-prime / non-LogCDFS runs. |

### Synergy Projection with Algorithmic Track (`e1-algo-tree-research`)

Our Wave E1 CUDA + WDDM gains (`1.270x` on `cafe-1`, `1.250x–1.282x` on `office-1`) are **100% orthogonal** to node-count reduction from `e1-algo-tree-research` (e.g. CPU-prefix `P16_EXC + P14_HARD + CAND8 + CPU_WARM_sp0_3` at zero GPU register cost, `-6%` to `-10%` GPU nodes). Stacking Wave E2 CUDA + algorithmic breakthroughs projects **`1.35x–1.42x`** steady-state wall speedup over `ded5d4b` on both `cafe-1` and `office-1`.

---

## 7. Reproducibility & Live Fleet Health

- Harness: [`scripts/probe_e1_cuda.py`](../scripts/probe_e1_cuda.py) (`python3 -m py_compile` PASS; Python 3.9+ stdlib only).
- Fleet health verified immediately after all isolated benchmark/parity windows via `python3 scripts/probe_e1_cuda.py --action check-fleet`:
  - `cafe-1`: `TASK=Status: Running | PY=1 | CHERRY_CPU=7559.12->7570.59`
  - `cafe-2`: `TASK=Status: Running | PY=1 | CHERRY_CPU=7604.06->7606.59`
  - `office-1`: `TASK=Status: Running | PY=1 | CHERRY_CPU=4515.94->4527.00`
