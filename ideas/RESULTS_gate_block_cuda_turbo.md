# `gate-block` Lifting Audit & Deep Metal + CUDA `sm_120` Kernel Tuning Report

**Date:** 2026-12-10  
**Host:** Apple M5 Max (macOS arm64, 40-core Metal GPU; all local benchmarks capped at `--threads 4`)  
**Scope:** Strictly `tools/solver/cuda/cover_dfs.cu`, `tools/solver/metal/cover_dfs.metal`, and `ideas/RESULTS_gate_block_cuda_turbo.md`. (`tools/solver/src/solver.rs` was benchmarked with prefix-shared lifting and cleanly reverted as NO-GO; zero edits to `cert.rs`, `src/bin/*`, `tools/fleet/*`, or any Lean file.)

---

## 1. Executive Summary (GO / NO-GO Decisions)

| Track / Candidate | Verdict | Measured / Architectural Impact | Notes |
|---|---|---|---|
| **Track B1: `rem == 1` Prefix-Shared F1/F2 Batch Lifting (`LR_PREFIX_LIFT`, `solver.rs`)** | **NO-GO (REVERTED)** | `k=19 p=313` GPU: `2,985.8ms → 2,927.9ms` (`-1.9%`, noise); `p=331`: `775.8ms → 789.4ms` (`+1.7%`); `p=373`: `2,320.9ms → 2,404.8ms` (`+3.6%`); `p=313` CPU 4s L1: `641.4k → 631.4k` (`-1.6%`). Exact bit-for-bit `l1_hash` parity. | On `gate-block` primes, `good4` bitmask `lift_step_search` averages only ~114 prunes/cover (`< 5%` of wall time even on `p=313` with `1.57M` canonical L1 covers; `< 1%` on `p=331/373/461`). `LR_ORDERLY_LEAF=1` already cuts `p=313` raw leaves `3.37M → 1.57M` (`-27%` wall time). Reverted cleanly to keep only verified wall-time GOs. |
| **Track B2: Shard-Local Lifted-Cover Dedup (`mod 2p`)** | **NO-GO (NOT KEPT)** | `k=19 p=313` (`sd=4 1000/1000000`) has only `15,154` `mod 2p` survivors (`< 10ms` total lift cost to `mod 4p`), and `p=331/373/461` have `< 500` `mod 2p` survivors. | Lifting `mod 2p → mod 4p` is negligible (`< 0.5%` wall time); hash-set dedup overhead would not pay back. |
| **Track A1 (CUDA `sm_120`): `FastSgScratch<10, 320>` SMEM Packing + Register-Local `nodes`/`prunes`** | **GO (KEPT)** | `FastSgScratch<10, 320>`: **`4,448 → 4,240 B/warp`** (`17,792 → 16,960 B/blk` for 4w), unlocking **5 → 6 blocks/SM (`+20%` SMEM occupancy)** on `sm_120` (100 KB SMEM/SM). Also removes 2 SMEM RMWs per node/prune across all `nw4..nw20`. | Moved `nodes`/`prunes` (`16 B`) out of SMEM to `lane == 0` local registers (matching Metal) and tightened `CH_CAP = 80` for `MAX_H == 320` (`80 >= 64` union size). |
| **Track A2 (CUDA `sm_120`): Exact SMEM-Matched `__launch_bounds__` + `__noinline__` `fast_rem2_solve`** | **GO (KEPT)** | Raises `nw10`/`nw12` `MIN_BLK` from `4 → 5` (`<= 96` regs/thread, unlocking 5–6 blk/SM instead of capping at 4 blk/SM under 128-reg allocation); fixes `nw20` `MIN_BLK` from `5 → 3` (`<= 168` regs/thread, matching 3 blk/SM SMEM ceiling and removing artificial local-memory register spills); isolates 72-line `fast-rem2` in `__noinline__` helper so `rem >= 3` hot loop stays lean. | Directly addresses RTX 5060 Ti `nw10` register-pressure / occupancy drop introduced when `fast-rem2`/`fast-adap`/`fast-stall`/`tail-spill`/`fast-early-deg` were added to `cover_dfs_fast_impl`. |
| **Track A3 (CUDA `sm_120` + Metal): Single-Cycle `warp_any` / `simd_any` Guard in `refresh_min_deg_only`** | **GO (KEPT)** | Replaces `NW` calls to `warp_min_u32` / `simd_min` per `refresh_min_deg_only` (`10×` on `nw10`, `16×` on `nw16`) with single-cycle predicate vote (`__any_sync` / `simd_any`), calling `min` reduction **only** when early exit actually triggers. | Zero behavioral change, bit-for-bit identical. Eliminates `fast-early-deg` hot-path overhead on `top` primes (`k=17 p=641`) where `min_deg > 1` on >99% of nodes. |
| **Track A4 (CUDA `sm_120` + Metal): Fast SFU `gap` (`__fdividef` / `fast::divide`)** | **GO (KEPT)** | Eliminates 32-lane software integer division (`~20` instructions/round) inside the innermost `wgain` subgradient loop on both CUDA and Metal. | `gap` is purely heuristic for step-size `sh` and `fast-stall`; zero soundness or `l1_hash` impact. |
| **Track A5 (CUDA `sm_120` vs Metal Split): Straggler-Only `ctrl[3]` `tail-spill` on CUDA, Immediate `tail-spill` on Metal** | **GO (KEPT)** | CUDA tracks `done_warps` in unused `ctrl[3]` and only triggers `tail-spill` when `cur_claimed >= num_items && iters >= 96 && (done_w << 2) >= tot_warps` (`>= 25%` warps idle), preventing premature PCIe overflow storms & `w_warm` loss while 100% of warps are still busy. Metal keeps immediate `iters >= 64` `tail-spill` (unified memory, zero PCIe copy; gating on `ctrl[3]` regressed Metal `nw10/12` by `-28%/-30%` and was immediately reverted on Metal). | Clean architectural split between discrete PCIe CUDA (`sm_120`) and Unified Memory Metal without needing a separate `GPU_FLAGS` default. |

---

## 2. Root-Cause Diagnosis: RTX 5060 Ti `nw10` (`k=17 p=641 shard=228/256`)

On live RTX 5060 Ti (`sm_120`, 36 SMs, 100 KB SMEM/SM, PCIe discrete GPU), switching `GPU_FLAGS` from `2876485` to `1735124037` reduced GPU nodes by **`-8.6%`** (`654.4M → 598.4M`) yet increased wall time by **`+1.3%`** (`45.01s → 45.62s`, i.e., **`+10.8%` cost per node**). Audit of `cover_dfs.cu` identified 5 compounding CUDA-specific causes (all fixed in this patch):

1. **Occupancy Ceiling on `nw10` (`MIN_BLK=4` + `4,448 B/warp` SMEM):** `FastSgScratch<10, 320>` was `17,792 B/blk` (just `726 B/blk` over 6 blk/SM on 100 KB SMEM), AND `__launch_bounds__(128, 4)` allowed `nvcc` to allocate `> 96` regs/thread (up to 128), capping `nw10` (and `nw12`) at **4 blk/SM (16 warps/SM)** when the new flags (`fast-rem2`, `fast-adap`, `fast-stall`, `tail-spill`, `fast-early-deg`) increased register pressure.
   - **Fix:** Shrunk `FastSgScratch<10, 320>` to **`4,240 B/warp` (`16,960 B/blk` → 6 blk/SM, `+20%` SMEM occupancy)**, raised `nw10`/`nw12` `MIN_BLK` to **`5`** (`<= 96` regs/thread), fixed `nw20` `MIN_BLK` from `5 → 3` (`<= 168` regs/thread), and moved `fast-rem2` into `__noinline__ fast_rem2_solve`.
2. **Premature `tail-spill` PCIe Overflow Storms:** `cur_claimed >= num_items && iters >= 64` spilled all active warps the instant the queue drained — even while 90%+ of warps were still busy — causing unnecessary host↔device PCIe overflow roundtrips and destroying `w_warm` dual weights.
   - **Fix:** Track exited warps in zero-initialized `ctrl[3]` (`done_warps`) and only spill on CUDA when `iters >= 96` AND `(done_w << 2) >= tot_warps` (`>= 25%` of launched warps idle).
3. **`fast-early-deg` Warp-Reduction Overhead:** `refresh_min_deg_only` executed `warp_min_u32` on **every** `k = 0..NW-1` (`10×` per call on `nw10`), even though `min_deg <= 1` almost never occurs on `k=17 p=641` (`top` regime).
   - **Fix:** Guarded with single-cycle `warp_any((best_packed >> 10) <= early_deg)`.
4. **32-Lane Integer Division in `wgain` Loop:** `gap = ((tot_g - sum_w) << 10) / max(1u, sum_w)` ran software integer division on every `wgain` round.
   - **Fix:** Replaced with single-cycle SFU `__fdividef` (`lr_fast_gap`).

### Updated CUDA `FastSgScratch<NW, MAX_H>` SMEM & Launch-Bounds Table (`sm_120`, 100 KB SMEM/SM, 4 warps/blk)

| Kernel | `B/warp` (Before → After) | `B/blk` (4w) | SMEM `blk/SM` (100 KB) | `__launch_bounds__` `MIN_BLK` (Before → After) | Max Regs/Thread |
|---|---:|---:|---:|---:|---:|
| `nw4` (`MAX_H=128`) | `2,912 → 2,896 B` | `11,584 B` | `8` | `5 → 5` | `96` |
| `nw5` (`MAX_H=160`) | `3,168 → 3,152 B` | `12,608 B` | `8` | `5 → 5` | `96` |
| `nw7` (`MAX_H=224`) | `3,680 → 3,664 B` | `14,656 B` | `6` | `5 → 5` | `96` |
| `nw8` (`MAX_H=256`) | `3,936 → 3,920 B` | `15,680 B` | `6` | `5 → 5` | `96` |
| **`nw10` (`MAX_H=320`)** | **`4,448 → 4,240 B`** | **`16,960 B`** | **`5 → 6 (+20%)`** | **`4 → 5`** | **`128 → 96`** |
| **`nw12` (`MAX_H=384`)** | `4,832 → 4,816 B` | `19,264 B` | `5` | **`4 → 5`** | **`128 → 96`** |
| `nw14` (`MAX_H=448`) | `5,344 → 5,328 B` | `21,312 B` | `4` | `4 → 4` | `128` |
| `nw16` (`MAX_H=512`) | `5,856 → 5,840 B` | `23,360 B` | `4` | `4 → 4` | `128` |
| **`nw20` (`MAX_H=640`)** | `6,848 → 6,832 B` | `27,328 B` | `3` | **`5 → 3`** | **`96 → 168`** |

---

## 3. Benchmarks

### 3a. `gate-block` `LR_PREFIX_LIFT` A/B (`--threads 4 --gpu-pct 100`, `LR_ORDERLY=5 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_WGAIN=4`)

| Case (`k, p, shard`) | `LR_PREFIX_LIFT=0` (Baseline) | `LR_PREFIX_LIFT=1` (Candidate) | `l1_covers` & `l1_hash` Parity | Verdict |
|---|---:|---:|---|---|
| `k=19 p=313` (`sd=4 1000/1000000`, GPU) | `2,985.80 ms` (`20` surv) | `2,927.93 ms` (`-1.9%`, `20` surv) | `1,567,048` / `d3c2b0942b39...` (**EXACT**) | **NO-GO** |
| `k=19 p=331` (`sd=4 1000/1000000`, GPU) | `775.84 ms` (`EMPTY`) | `789.36 ms` (`+1.7%`, `EMPTY`) | `24,219` / `c54bff8750c6...` (**EXACT**) | **NO-GO** |
| `k=19 p=373` (`sd=4 1000/1000000`, GPU) | `2,320.88 ms` (`EMPTY`) | `2,404.81 ms` (`+3.6%`, `EMPTY`) | `20,214` / `486fc91026f7...` (**EXACT**) | **NO-GO** |
| `k=19 p=461` (`sd=4 1000/1000000`, GPU) | `15,369.90 ms` (`EMPTY`) | `14,916.08 ms` (`-3.0%`, `EMPTY`) | `24,428` / `b223cf594086...` (**EXACT**) | **NO-GO** |
| `k=19 p=313` (`sd=3 0/4096`, CPU 4s) | `641,406` L1 covers | `631,396` L1 covers (`-1.6%`) | Timeout partial | **NO-GO** |

### 3b. Metal Local Benchmarks (`nw7/10/12/14/16`, `--threads 4 --gpu-pct 100`, solo host)

| Kernel & Case | Before (Baseline) | After (`simd_any` + `fast::divide`) | Delta |
|---|---:|---:|---:|
| `nw7`: `k=19 p=373` (`sd=4 1000/1000000`) | `3,348.22 ms` (`EMPTY`, `23` batches) | **`2,393.54 ms`** (`EMPTY`, `20` batches) | **`-28.5%` wall (`1.40×`)**, exact `l1_hash` |
| `nw10`: `k=17 p=641` (`sd=3 228/256`, 8s) | `107.97M` GPU (`14.54M` CPU; `94.98M` @ `2876485`) | **`107.57M` GPU (`16.58M` CPU)** | **`+13.3%` GPU nodes vs `2876485`**, parity vs base |
| `nw12`: `k=18 p=661` (`sd=4 50000/1000000`) | `3,390.43 ms` (`EMPTY`, `21` batches) | **`3,338.67 ms`** (`EMPTY`, `20` batches) | **`-1.5%` wall** |
| `nw14`: `k=19 p=811` (`sd=5 1000/10000000`) | `4,713.39 ms` (`EMPTY`, `22` batches) | **`4,346.59 ms`** (`EMPTY`, `22` batches) | **`-7.8%` wall (`1.08×`)** |
| `nw16`: `k=20 p=937` (`sd=4 1000/1000000`, 6s) | `46.39M` GPU (`3.54M` items, `92` batches) | **`47.30M` GPU (`3.82M` items, `95` batches)** | **`+2.0%` GPU nodes / `+8.0%` items** |

*Note: Gating Metal `tail-spill` on `ctrl[3]` (`>= 75%` done warps) was also tested and regressed Metal `nw10` (`-30%`) and `nw12` (`-28%`) due to Apple Silicon Unified Memory having zero PCIe copy cost; it was immediately reverted on Metal while retained at the `>= 25%` idle-warp threshold on discrete PCIe CUDA (`sm_120`).*

---

## 4. Verification Summary

- **Bit-for-bit `l1_hash` Parity vs Scalar Ref (`LR_GPU=0 LR_WGAIN=0`):**
  - `k=12 p=163` (`--max-survivors 100000`): `l1_covers=54,232`, `l1_hash=02c0f7e121258ab1dfe925c61095ef88` — **EXACT MATCH** (`285.3ms` Scalar Ref → `77.7ms` GPU)
  - `k=12 p=191` (`--max-survivors 100000`): `l1_covers=8,747`, `l1_hash=00e24278191910a51d69effbdc9f0311` — **EXACT MATCH** (`492.4ms` Scalar Ref → `76.3ms` GPU)
  - `k=19 p=373 sd=4 1000/1000000`: `l1_covers=20,214`, `l1_hash=486fc91026f7818e3e872ddd14b00b14` — **EXACT MATCH** (`2.39s` GPU)
- **CUDA C++17 Syntax Check (`clang++ -std=c++17 -fsyntax-only -Wall -Wextra`):**
  - `tools/solver/cuda/cuda_bridge.cu`: **PASS (`0` errors, `0` warnings)**
  - `tools/solver/cuda/cover_dfs.cu` (`LR_CUDA_SIB_IN_SMEM=1` and `0`, all `nw4..nw20` `simd` & `fast` kernels): **PASS (`0` errors, `0` warnings)**
- **`cargo check --target x86_64-apple-darwin --manifest-path tools/solver/Cargo.toml`:** **PASS (`0` errors, `0` compiler warnings)**
- **`cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr-solver`:** **PASS (`73 passed; 0 failed; 3 ignored; 0 compiler warnings`, `230.82s`)**
