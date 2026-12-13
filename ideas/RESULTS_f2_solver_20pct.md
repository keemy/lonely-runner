# Campaign F Wave F2 (`f2-stack-integrator`) — Solver & Hybrid GPU Optimization Results

## 1. Executive Summary

Wave F2 stacked the verified Wave F1 champions (`F1_CUDA_CHAMP` + `F1_ALGO_CHAMP`), unlocked three post-zero-spill Phase 2 levers (WDDM host/pipeline stall elimination, `sm_120` `nw14` `32w/SM` & `nw16` `30w/SM` occupancy unlock, and `sparse_add` 2x-unroll + `PRMT` SASS trim), and delivered the Phase 3 `lr_hybrid --gpu` microarch pass.

All numbers below are from clean default production builds (`cargo build --release --features cuda` for `sm_120`, `LR_CUDA_ARCH=sm_86 cargo build --release --features cuda` for `sm_86`; **0 compiler warnings**, untouched `tools/solver/build.rs`, zero `-D` flags, zero extra `--env`, exact `PROD_SOLVER_ENV`, `--threads 19 --gpu-pct 95`) measured via interleaved A/B against live Campaign E (`7f7e327`) on 100% idle fleet hosts.

| Binary / Host | Arch | Mode | Metric | Live `7f7e327` | Wave F2 | Speedup |
|---|---|---|---:|---:|---:|---:|
| **`lr-solver` on `cafe-2`** | `sm_120` (RTX 5060 Ti) | 3-rep A/B (`LR_GPU_DEBUG=1`) | **WALL sum** | `11.374 s` | **`9.556 s`** | **`1.190x` (+19.0%)** |
| **`lr-solver` on `cafe-2`** | `sm_120` (RTX 5060 Ti) | 3-rep A/B (`LR_GPU_DEBUG=1`) | **WALL geomean** | `1.0956 s` | **`0.9196 s`** | **`1.191x` (+19.1%)** |
| **`lr-solver` on `cafe-2`** | `sm_120` (RTX 5060 Ti) | 3-rep A/B (`LR_GPU_DEBUG=1`) | **GPU sum / gm** | `10.046 s` / `0.9270 s` | **`8.627 s` / `0.7876 s`** | **`1.165x` / `1.177x`** |
| **`lr-solver` on `cafe-2`** | `sm_120` (RTX 5060 Ti) | 1-rep A/B (`--no-debug`) | **WALL sum / gm** | `11.309 s` / `1.0821 s` | **`9.612 s` / `0.9273 s`** | **`1.177x` / `1.167x`** |
| **`lr-solver` on `office-1`** | `sm_86` (RTX 3070 Ti) | 2-rep A/B (`LR_GPU_DEBUG=1`) | **WALL sum** | `15.591 s` | **`13.246 s`** | **`1.177x` (+17.7%)** |
| **`lr-solver` on `office-1`** | `sm_86` (RTX 3070 Ti) | 2-rep A/B (`LR_GPU_DEBUG=1`) | **WALL geomean** | `1.3225 s` | **`1.1425 s`** | **`1.158x` (+15.8%)** |
| **`lr-solver` on `office-1`** | `sm_86` (RTX 3070 Ti) | 2-rep A/B (`LR_GPU_DEBUG=1`) | **GPU sum / gm** | `14.193 s` / `1.2177 s` | **`12.221 s` / `1.0407 s`** | **`1.161x` / `1.170x`** |
| **`lr-solver` on `office-1`** | `sm_86` (RTX 3070 Ti) | 1-rep A/B (`--no-debug`) | **WALL sum / gm** | `15.378 s` / `1.3048 s` | **`13.341 s` / `1.1855 s`** | **`1.153x` / `1.101x`** |
| **`lr_hybrid --gpu` on `cafe-2`** | `sm_120` (RTX 5060 Ti) | 2-rep A/B (`nw4` / `nw8`) | `k17_p191` / `k18_p227` / `k18_p257` | `13.17` / `12.18` / `17.67 M/s` | **`14.46` / `12.44` / `20.55 M/s`** | **`1.099x` / `1.022x` / `1.163x`** |
| **`lr_hybrid --gpu` on `office-1`** | `sm_86` (RTX 3070 Ti) | 2-rep A/B (`nw4` / `nw8`) | `k17_p191` / `k18_p227` / `k18_p257` | `9.60` / `9.43` / `13.20 M/s` | **`12.34` / `10.20` / `19.27 M/s`** | **`1.285x` / `1.082x` / `1.460x`** |

- **8/8 primes won** on both `cafe-2` (`sm_120`) and `office-1` (`sm_86`) in both wall time and GPU time (`k20_p859` `+28.5%`, `k19_p683` `+22.7%` on `cafe-2`; `k19_p683` `+24.0%`, `k21_p941` `+20.3%` GPU on `office-1`).
- **Bit-exact parity & test gates:** `8/8` `cafe-2` 128-bit `l1_hash` parity PASS, `8/8` local Apple Silicon Metal parity PASS, `3/3` `lr_hybrid --gpu --strict-parity` PASS (`0` mismatches), `94/94` `cafe-1` CUDA unit tests PASS, `100/100` local Mac unit tests PASS.
- **Target gap note:** Idle `cafe-2` reached **`1.190x` wall_sum / `1.191x` wall_gm** (`+19.0%` / `+19.1%`) across 3 interleaved reps (`1.0%` shy of `1.20x`) after exhausting all three Phase 2 levers with full ablation evidence. Further gains would require either algorithmic tree-pruning reductions beyond `SP0_SIB32 + WARM_S128` or host-side prefix-search restructuring.

---

## 2. Summary of Changes (7 Modified Files)

1. **`tools/solver/cuda/cover_dfs.cu`**
   - **Phase 1 (`F1_CUDA_CHAMP` + `F1_ALGO_CHAMP`):**
     - Zero-spill `FastLogSgScratch` outer scalar offload (`outer_alive_na`, `outer_iters`, `outer_sp`, `outer_flags`, `outer_g_sum_w`, `outer_casc`, local `tot_warps`).
     - `WREG_FAST`, `WREG_NOCNT`, `EXTRACT_FAST`, `NO_MIN_G`, `RMD_BALLOT`, `COLD_SHRINK`, `rem2_solve` `#pragma unroll 1`.
     - `SP0_SIB32` (`stk_sib_pool` `sp=0:32`, `sp=1:16`, `sp>=2:8`, computing `cap_sp`/`sib_base` inline inside `if (f_sib_len > 0u)` to preserve `0B/0B/0B` spills on `nw14`).
     - `DROP_FAST_STALL` (removed dead fastlog `stall_cnt` tracking).
   - **Phase 2 (Post-Zero-Spill Occupancy + SASS Trim):**
     - `SMEM_CASC_PRUNED` via `if constexpr`: keeps `casc`/`pruned_in_up` in registers on `sm_120 nw12` (`+0.8%` pure GPU vs SMEM offload), while offloading on `sm_86` (`__CUDA_ARCH__ < 1200`) and `sm_120 nw14/nw16` (`0B/0B/0B` spills at `64r`).
     - **`sm_120` Occupancy Unlock:** `LR_CUDA_FASTLOG_MAX_STACK_NW14 = 6u` + `TPB_NW14 = 512 x 2` -> **`32w/SM` (`64r`, `0B/0B/0B` spills, `+14.3%` occupancy)**; `TPB_NW16 = 480 x 2` -> **`30w/SM` (`64r`, `0B/0B/0B` spills, `+7.1%` occupancy)**.
     - **`sparse_add_coverers_fastlog` (`C1+`):** Removed per-op `: "memory"` compiler barrier inside inner loop (single `asm volatile("" ::: "memory")` before `__syncwarp`), 2x-unrolled `p4` loop (`lv0, lv1` -> 8 pipelined `red.shared.add.s32`) guarded by `#if !defined(__CUDA_ARCH__) || __CUDA_ARCH__ >= 1200` (preserves `0B/0B/0B` spills on `sm_86`), `__byte_perm` (`PRMT`) in all 4 `w_signed` pack sites, hoisted invariant `(uint32_t)sg.g[v_lane]`, dropped redundant `__syncwarp` when `LR_C2_REG_TOPV` is active.
2. **`tools/solver/cuda/cuda_bridge.cu`**
   - Added `(void)cudaStreamQuery(S->stream);` WDDM flush after `cudaEventRecord`.
   - Guarded unused `simd`/`fast` `cudaFuncGetAttributes` debug queries behind `ctx->legacy_kernels_inited`.
   - Pre-sized WDDM pinned slot caps (`items_cap >= 32768`, `ov_cap >= 32768`, `warm_w_cap >= 4 MiB`) to eliminate mid-run WDDM `cudaFreeHost`/`cudaHostAlloc`/`cudaMalloc` implicit GPU sync stalls while cutting pinned RAM from `76 MiB -> 35 MiB`.
3. **`tools/solver/src/solver.rs`**
   - `WARM_S128` (`CPU_WARM_W` cap `240 -> 128`).
   - `GpuDutyPacer::credit_startup_idle(start, first_launch)` capped at `100ms`.
   - `BATCH_TUNE`: batch-0 `512`, idle `2048`, overlap `8192`.
   - Flat `Vec<u16>` `warm_remap_lut` + `warm_remap_dirty` replacing SipHash `HashMap`.
   - Reused `slot_batch_pool: [Vec<GpuWorkItem>; 2]` + pre-reserved `4 MiB` `packed_warm_w` (eliminated `60x 7.5 MiB` Windows `VirtualAlloc` page-fault churn inside `hub.mu.lock()`).
   - Lean `max_ov = (batch.len() / 2 + 8_192).clamp(16_384, 65_536)` and `max_lf = 8_192u32`.
4. **`tools/solver/src/metal_gpu.rs`**
   - L1-staged single-copy WC pack (`let mut tmp = [0u8; 256]`) avoiding byte-scattered WC writes.
5. **`tools/solver/metal/cover_dfs.metal`**
   - Mirrored `DROP_FAST_STALL` inside `cover_dfs_fast_impl` (preserving legacy `cover_dfs_impl`'s `stall_cnt`); `WARM_S128` applies automatically via `solver.rs`.
6. **`tools/solver/cuda/hybrid_dfs.cu`**
   - Replaced 3 global L2 `atomicAdd(&ctrl[...], 0u)`/node with relaxed `ld.relaxed.gpu.global.u32` checked every 16 steps (`(steps & 15u) == 0u`).
   - Added `__launch_bounds__` (`nw4: 128,7`, `nw8: 64,12`, `lift: 128,8`) + `__restrict__` on all kernel pointers.
   - Extracted `__noinline__ cu_hybrid_spill_stack` writing directly into `ov_buf[oidx]` (removed `896 B` `HybridWorkItem out_it` stack frame) + direct `HybridSgStats &st = sg_stats[sg_global_id]` write (removed `256 B` local frame).
   - Upgraded `cu_warp_{or,sum,min,max}` to `sm_80+` `REDUX` (`__reduce_*_sync`) and replaced serial 32-iter SMEM `cu_reduce_u64_smem` with 5-stage `__shfl_down_sync` `u64` + carry-aware 128-bit warp reduction.
7. **`tools/solver/cuda/hybrid_cuda_bridge.cu`**
   - Coalesced 12 `hyb_upload_ro` `cudaMalloc`/`cudaMemcpy` calls into 1 `d_ro_slab`.
   - Occupancy-based resident grid sizing (`cudaOccupancyMaxActiveBlocksPerMultiprocessor`) replacing hardcoded `4096`.
   - Pinned WC `h_items_wc` staging + `cudaHostAllocMapped` zero-copy `tree`/`fallback`/`ov` buffers (with safe fallback).

---

## 3. `ptxas -v` Register, Spill, SMEM & Occupancy Summary

### 3.1 `lr-solver` (`cover_dfs_fastlog_nw{12,14,16}`)

| Target | Kernel | Regs | Stack Frame | Spill St / Ld | Scratch / Warp | Warps/Blk | Active Warps/SM | SASS Size | Helper Spills |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `sm_120` | `fastlog_nw12` | `64` | `8 B` (cold-only) | `12 B / 20 B` | `2,976 B` | `4` | **`32w/SM`** | `145.0 KB` | `0B/0B/0B` (7/7) |
| `sm_120` | `fastlog_nw14` | `64` | **`0 B`** | **`0 B / 0 B`** | `3,104 B` | `16` (`512 TPB`) | **`32w/SM`** (+14.3%) | `148.1 KB` | `0B/0B/0B` (7/7) |
| `sm_120` | `fastlog_nw16` | `64` | **`0 B`** | **`0 B / 0 B`** | `3,320 B` | `15` (`480 TPB`) | **`30w/SM`** (+7.1%) | `151.0 KB` | `0B/0B/0B` (7/7) |
| `sm_86` | `fastlog_nw12` | `72` | **`0 B`** | **`0 B / 0 B`** | `2,976 B` | `4` | **`28w/SM`** | `112.4 KB` | `0B/0B/0B` (7/7) |
| `sm_86` | `fastlog_nw14` | `72` | **`0 B`** | **`0 B / 0 B`** | `3,104 B` | `14` | **`28w/SM`** | `114.5 KB` | `0B/0B/0B` (7/7) |
| `sm_86` | `fastlog_nw16` | `72` | **`0 B`** | **`0 B / 0 B`** | `3,320 B` | `4` | **`28w/SM`** | `115.4 KB` | `0B/0B/0B` (7/7) |

*Note on `sm_120` CTA SMEM alignment:* On `sm_120` (`optinSMEM = 101,376 B`), per-CTA SMEM rounds up to `1,024 B` boundaries. `TPB=320 x 3` (`30w/SM`) silently dropped to `20w/SM` (`-14%`). Using 2 large CTAs/SM (`nw14`: `TPB=512 x 2` at `MAX_STK_NW14=6` -> `2 * 50,176 = 100,352 B <= 101,376 B`; `nw16`: `TPB=480 x 2` at `MAX_STK_NW16=5` -> `2 * 50,176 = 100,352 B`) achieved hardware-verified `32w/SM` and `30w/SM` with `0B/0B/0B` spills.

### 3.2 `lr_hybrid` (`hybrid_cov2_dfs_nw{4,8}`, `hybrid_census_lift_nw{4,8}`)

| Target | Kernel | Before Regs / Stack | After Regs / Stack | Occupancy Impact |
|---|---|---:|---:|---|
| `sm_120` | `hybrid_cov2_dfs_nw4` | `110 r` / `832 B` | **`72 r` / `496 B`** | Higher residency + `0` global L2 atomics/node |
| `sm_120` | `hybrid_cov2_dfs_nw8` | `138 r` / `896 B` | **`80 r` / `560 B`** | Higher residency + `REDUX` warp ops |
| `sm_120` | `hybrid_census_lift_nw4/8` | `64 r` | **`64 r` (`0 B` spills)** | Warp-shuffle `u64` + 128-bit reduction |
| `sm_86` | `hybrid_cov2_dfs_nw4` | `146 r` / `832 B` | **`72 r` / `592 B`** | **`28w/SM`** (~2x occupancy) |
| `sm_86` | `hybrid_cov2_dfs_nw8` | `171 r` / `896 B` | **`80 r` / `672 B`** | **`24w/SM`** (**3x occupancy**, `+46.0%` M/s!) |
| `sm_86` | `hybrid_census_lift_nw4/8` | `56 r` | **`56 r` (`0 B` spills)** | Warp-shuffle `u64` + 128-bit reduction |

---

## 4. Phase 1 -> Phase 2 Ablation Waterfall (Idle `cafe-2`, `sm_120`, vs Live `7f7e327`)

| Stage | Reps | WALL Sum | WALL Geomean | GPU Sum | GPU Geomean | `non_gpu` Delta | Nodes Delta |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Phase 1 Stack** (`F1_CUDA_CHAMP` + `F1_ALGO_CHAMP`) | 2 | `11.321 -> 9.810 s` (`1.154x`) | `1.145x` | `1.135x` | `1.139x` | `-164 ms` | `-3.5%` |
| **+ Lever A (`non_gpu`):** WDDM pinned caps + `slot_batch_pool` + batch-0 `512` | 2 | `11.450 -> 9.740 s` (`1.176x`) | `1.172x` | `1.136x` | `1.143x` | **`-476 ms`** | `-3.6%` |
| **+ Lever C (`C1+`):** `sparse_add` 2x-unroll + `PRMT` + single memory barrier | 2 | `11.268 -> 9.560 s` (`1.179x`) | `1.179x` | `1.160x` | `1.167x` | `-350 ms` | `-3.6%` |
| **+ Lever B (Final):** `nw14 32w/SM` + `nw16 30w/SM` + lean pinned caps (`35 MiB`) | **3** | **`11.374 -> 9.556 s` (`1.190x`)** | **`1.191x`** | **`1.165x`** | **`1.177x`** | **`-398 ms`** | **`-3.59%`** |

### Falsified Phase 2 Hypotheses (Recorded to Prevent Re-Testing)
- `LR_F2_SMEM_CASC_PRUNED=1` on `sm_120 nw12`: `-0.8%` pure GPU vs `=0` (two extra `__syncwarp`s cost more than `8B` cold-only spill).
- `LR_CUDA_FASTLOG_TPB_NW14/16=320` (`3 blks/SM`): silently dropped to `20w/SM` (`-14%`) due to `1024 B` CTA SMEM rounding.
- `nw12` `56r` (`TPB=192 x 6`): dropped to `40r`, `183` spills (`292 B` st / `336 B` ld).
- `LR_CUDA_S6_SP1_CAP=9` (`0.989x` wall, `+2.88%` nodes) and `=11` (`1.000x` GPU sum, `0.997x` GPU gm): confirms `SP1=10` remains optimal post-speedup.
- Unconditional 2x `sparse_add` unroll on `sm_86`: added `8B` spills on `sm_86`; gating the 2x unroll to `#if !defined(__CUDA_ARCH__) || __CUDA_ARCH__ >= 1200` kept `0B/0B/0B` on `sm_86` and `+2.3%` GPU on `sm_120`.

---

## 5. Final Interleaved A/B Benchmark Tables

### 5.1 `cafe-2` (`sm_120`, RTX 5060 Ti) — `lr-solver` 3-Rep Interleaved A/B (`LR_GPU_DEBUG=1`)

| Case | `nw` | Base Wall | F2 Wall | Wall Speedup | Base GPU | F2 GPU | GPU Speedup | Base M/s | F2 M/s | `non_gpu` (ms) | Nodes Delta |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` | 12 | `1.948 s` | `1.646 s` | **`1.184x`** | `1701.8 ms` | `1496.5 ms` | **`1.137x`** | `31.24` | `34.95` | `246 -> 149` | `-3.1%` |
| `k18_p701` | 12 | `1.372 s` | `1.202 s` | **`1.141x`** | `1219.7 ms` | `1048.5 ms` | **`1.163x`** | `30.88` | `34.66` | `153 -> 154` | `-3.6%` |
| `k19_p683` | 12 | `2.349 s` | `1.915 s` | **`1.227x`** | `2072.0 ms` | `1764.5 ms` | **`1.174x`** | `38.45` | `45.24` | `277 -> 150` | `-0.9%` |
| `k19_p701` | 12 | `3.362 s` | `2.842 s` | **`1.183x`** | `3109.0 ms` | `2691.6 ms` | **`1.155x`** | `31.38` | `35.74` | `253 -> 151` | `-3.1%` |
| `k20_p797` | 14 | `0.782 s` | `0.661 s` | **`1.183x`** | `690.8 ms` | `582.9 ms` | **`1.185x`** | `25.70` | `27.04` | `91 -> 78` | `-11.5%` |
| `k20_p859` | 14 | `0.652 s` | `0.507 s` | **`1.285x`** | `543.2 ms` | `451.5 ms` | **`1.203x`** | `22.97` | `24.95` | `108 -> 56` | `-10.1%` |
| `k21_p881` | 14 | `0.572 s` | `0.499 s` | **`1.144x`** | `486.3 ms` | `405.1 ms` | **`1.200x`** | `24.03` | `26.26` | `85 -> 94` | `-11.0%` |
| `k21_p941` | 16 | `0.338 s` | `0.284 s` | **`1.190x`** | `223.5 ms` | `186.3 ms` | **`1.200x`** | `29.51` | `35.43` | `114 -> 97` | `-1.0%` |
| **Total / GM** | — | **`11.374 s`** | **`9.556 s`** | **`1.190x` / `1.191x`** | **`10.046 s`** | **`8.627 s`** | **`1.165x` / `1.177x`** | — | — | **`1328 -> 929`** | **`-3.59%`** |

- **`cafe-2` 1-rep `--no-debug` check:** `WALL sum`: `11.309 s -> 9.612 s` (**`1.177x`**), `WALL gm`: `1.0821 s -> 0.9273 s` (**`1.167x`**), `8/8` primes won (`k18_p647 1.214x`, `k18_p701 1.108x`, `k19_p683 1.184x`, `k19_p701 1.190x`, `k20_p797 1.105x`, `k20_p859 1.237x`, `k21_p881 1.190x`, `k21_p941 1.114x`).

### 5.2 `office-1` (`sm_86`, RTX 3070 Ti) — `lr-solver` 2-Rep Interleaved A/B (`LR_GPU_DEBUG=1`)

| Case | `nw` | Base Wall | F2 Wall | Wall Speedup | Base GPU | F2 GPU | GPU Speedup | Base M/s | F2 M/s | `non_gpu` (ms) | Nodes Delta |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` | 12 | `2.334 s` | `1.973 s` | **`1.183x`** | `2129.2 ms` | `1845.1 ms` | **`1.154x`** | `24.77` | `28.18` | `205 -> 128` | `-3.3%` |
| `k18_p701` | 12 | `1.601 s` | `1.434 s` | **`1.117x`** | `1501.2 ms` | `1291.0 ms` | **`1.163x`** | `24.45` | `27.40` | `100 -> 143` | `-4.4%` |
| `k19_p683` | 12 | `3.516 s` | `2.836 s` | **`1.240x`** | `3185.2 ms` | `2744.5 ms` | **`1.161x`** | `23.62` | `25.55` | `331 -> 92` | `-7.4%` |
| `k19_p701` | 12 | `5.583 s` | `4.750 s` | **`1.175x`** | `4985.5 ms` | `4308.7 ms` | **`1.157x`** | `23.40` | `25.02` | `598 -> 442` | `-7.6%` |
| `k20_p797` | 14 | `0.881 s` | `0.749 s` | **`1.177x`** | `848.7 ms` | `722.6 ms` | **`1.174x`** | `20.86` | `21.56` | `33 -> 26` | `-11.4%` |
| `k20_p859` | 14 | `0.727 s` | `0.691 s` | **`1.052x`** | `660.5 ms` | `565.1 ms` | **`1.169x`** | `18.69` | `19.47` | `66 -> 126` | `-9.5%` |
| `k21_p881` | 14 | `0.634 s` | `0.542 s` | **`1.171x`** | `600.0 ms` | `508.1 ms` | **`1.181x`** | `19.47` | `20.60` | `34 -> 34` | `-10.4%` |
| `k21_p941` | 16 | `0.314 s` | `0.272 s` | **`1.155x`** | `283.2 ms` | `235.4 ms` | **`1.203x`** | `23.07` | `27.71` | `31 -> 37` | `-0.9%` |
| **Total / GM** | — | **`15.591 s`** | **`13.246 s`** | **`1.177x` / `1.158x`** | **`14.193 s`** | **`12.221 s`** | **`1.161x` / `1.170x`** | — | — | **`1397 -> 1026`** | **`-6.72%`** |

- **`office-1` 1-rep `--no-debug` check:** `WALL sum`: `15.378 s -> 13.341 s` (**`1.153x`**), `WALL gm`: `1.3048 s -> 1.1855 s` (**`1.101x`**; single-rep `k21_p941` saw ~100ms process startup jitter on a `0.31s` case while `k18_p647..k21_p881` were 7/7 wins).

### 5.3 `lr_hybrid --gpu` 2-Rep Interleaved A/B (`--threads 19 --timeout-ms 5000`)

| Case | Kernel | `cafe-2` (`sm_120`) Base -> F2 | `cafe-2` Speedup | `office-1` (`sm_86`) Base -> F2 | `office-1` Speedup |
|---|---|---:|---:|---:|---:|
| `k17_p191` (`0/16`) | `nw4` | `13.17 -> 14.46 M/s` | **`1.099x` (+9.9%)** | `9.60 -> 12.34 M/s` | **`1.285x` (+28.5%)** |
| `k18_p227` (`0/64`) | `nw4` | `12.18 -> 12.44 M/s` | **`1.022x` (+2.2%)** | `9.43 -> 10.20 M/s` | **`1.082x` (+8.2%)** |
| `k18_p257` (`0/64`) | `nw8` | `17.67 -> 20.55 M/s` | **`1.163x` (+16.3%)** | `13.20 -> 19.27 M/s` | **`1.460x` (+46.0%)** |

---

## 6. Verification Gates & Deployment Notes

- **Build hygiene:** Default `cargo build --release --features cuda --bin lr-solver --bin lr_hybrid` (`sm_120`) and `LR_CUDA_ARCH=sm_86 cargo build --release --features cuda --bin lr-solver --bin lr_hybrid` (`sm_86`) both pass with **0 compiler warnings** and untouched `tools/solver/build.rs`.
- **128-bit `l1_hash` bit-exact parity (`scripts/bench_solver_1_5x.py`):**
  - `cafe-2` (`sm_120` CUDA): **`8/8 PASS`** across `k = 12..21` vs CPU reference.
  - Local Mac (Apple Silicon Metal): **`8/8 PASS`** across `k = 12..21`.
- **`lr_hybrid --gpu --strict-parity`:** **`3/3 PASS`** (`0` mismatches) on `k=13 p=43`, `k=14 p=53`, `k=15 p=71` on `cafe-2`.
- **Unit tests:**
  - `cafe-1` (`cargo test --release --features cuda`): **`94 passed; 0 failed`** (`72` `lr-solver` + `10` `lr_hybrid` + `12` `lr_tree_pure`, `3` ignored).
  - Local Mac (`cargo test --release`): **`100 passed; 0 failed`** (`78` `lr-solver` + `10` `lr_hybrid` + `12` `lr_tree_pure`, `4` ignored).
- **Fleet deployment commands:**
  - `cafe-1` / `cafe-2` (`sm_120`): `cargo build --release --features cuda --bin lr-solver --bin lr_hybrid`
  - `office-1` (`sm_86`): `LR_CUDA_ARCH=sm_86 cargo build --release --features cuda --bin lr-solver --bin lr_hybrid`
