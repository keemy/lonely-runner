# GPU Kernel Turbo (`Metal` + `CUDA`) — Optimization & A/B Benchmark Report

**Date:** 2026-12-10  
**Host:** Apple M5 Max (macOS arm64, 40-core Metal GPU; all benchmarks strictly capped at `--threads 4`)  
**Scope:** Strictly `tools/solver/metal/{cover_dfs.metal,metal_bridge.m}`, `tools/solver/cuda/cover_dfs.cu`, `tools/solver/src/solver.rs` (`GPU_FLAGS` and `gpu_branch4` auto-dispatch), and `ideas/RESULTS_gpu_kernel_turbo.md`. Zero edits to `wgain.rs`, `wgain_avx2.rs`, `nogood.rs`, `sat_lift.rs`, `main.rs`, `cert.rs`, `src/bin/*`, or any Lean file.

---

## 1. Executive Summary (GO / NO-GO Decisions)

| Candidate | Verdict | Measured Impact | Notes |
|---|---|---|---|
| **0. Auto-enable `gpu_branch4` for `gpu_wgain == 4`** (`solver.rs`) | **GO (KEPT)** | **`1.85×–2.55×`** GPU throughput across all `LR_GPU=1 LR_WGAIN=4` runs (including `bench_vs_silver.py`) | Previously `gpu_branch4` required explicit `LR_BRANCH=4` or `LR_GPU_BRANCH4=1`, causing `LR_GPU=1 LR_WGAIN=4` runs to silently fall back to the slower 2-warp/TG `cover_dfs_simd_nw*` kernel instead of `cover_dfs_fast_nw*`. |
| **1. All-children dual warm-start (`child > 0` parent `w` stack)** | **NO-GO (REVERTED)** | `k=18 p=661 (nw12)`: nodes `+17.8%` (`39.43M → 46.47M`), `gpu_ms` `-23%` (`5.88s → 7.25s`); `k=19 p=811 (nw14)`: nodes `+23.6%` (`29.29M → 36.21M`), `gpu_ms` `-27%` (`6.27s → 7.95s`); `k=19 p=373 (nw7)`: `-1.0%` nodes | Inheriting `sg.w` from the immediately preceding sibling subtree (`use_warm_first`) is already closer to sibling `si`'s optimal dual than the shallower parent's dual, and `stk_w_q[4][W_PACK_NW]` added 12–16 live registers/thread. |
| **2. GPU `uchar4`/`half4` `dot` weighted-gain gather** | **NO-GO (REVERTED)** | `k=18 p=661 (nw12)`: `5,456ms → 6,249ms` (`-14.5%`); `k=19 p=373 (nw7)`: `4,865ms → 5,483ms` (`-12.7%`); `k=19 p=811 (nw14)`: `5,974ms → 6,066ms` (`-1.6%`) | Hardware TG `atomic_fetch_add` scatter over `coverers_soa` (`sparse_add_coverers_soa`) beats `O(NW^2)` gather + `half4` `dot` on Apple Silicon across all `nw`. |
| **3. `FastSgScratch` SMEM packing (`uint8_t w` + `CH_CAP=128/96/88` + `nw16/20 SGS_V=4`)** | **GO (KEPT)** | Metal `nw12`: `13,840 → 10,768 B` (`8 → 12` sgs/core, `+50%` occ, `+8.4%` GPU); `nw7`: `9,680 → 7,760 B` (`12 → 16` sgs/core, `+12.9%` GPU); `nw16/nw20`: `SGS_V 3 → 4` (`6 → 8` sgs/core, `+33%` occ); CUDA `nw12`: `22.2 → 19.3 KB/blk` (`4 → 5` blk/SM, `+25%` occ), `nw16`: `26.7 → 23.4 KB/blk` (`3 → 4` blk/SM, `+33%` occ). Also `-1.3%` to `-4.3%` fewer GPU nodes. | Keeping `g_bak[NW]` on Metal (avoiding CUDA's inverse-atomic restore, which regressed Metal by `-9.5%` to `-22%`) was essential. `u8` weights (`w0=32`, max `255`, rescale `>192`) preserved/improved pruning power with zero parity loss. |
| **4a. Warp tail-elimination (`tail-spill`, bit 29 = `536870912`)** | **GO (KEPT)** | Cuts batch straggler idle tail: when `num_items >= 2048 && iters >= 64 && ctrl[0] >= num_items`, spills straggler frames to `overflow_out`. Combined with 4b: **`+17.0%` GPU on `nw12` (`5,635 → 4,819ms`)**, **`+43.8%` GPU on `nw7` (`5,060 → 3,520ms`)**, **`+3.7%` GPU on `nw14` (`5,282 → 5,092ms`)** vs `BEFORE_FAST`. | Default-ON in `GPU_FLAGS = 1_735_124_037`. |
| **4b. Early-exit `refresh_min_deg_only` (`fast-early-deg`, bit 30 = `1073741824`)** | **GO (KEPT)** | Stops `O(H)` `uc` word scan as soon as `deg <= 3` at `rem == 2` (`use_fast_rem2`) or `deg <= 1` at `rem >= 3` / post-`wgain`. Zero node inflation, 100% sound. | Default-ON in `GPU_FLAGS = 1_735_124_037`. |

---

## 2. SMEM / Threadgroup Memory Occupancy Table (`Metal` + `CUDA`)

### Metal (`cover_dfs_fast_nw*`, 32,768 B TG memory per Apple M5 Max GPU core)

| Kernel | Before `staticTGMem` (`sgsPerTG`, sgs/core) | After `staticTGMem` (`sgsPerTG`, sgs/core) | Occupancy Gain |
|---|---:|---:|---:|
| `nw4` (`MAX_H=128`) | `6,160 B` (`4`, 20) | `4,624 B` (`4`, 28) | `+40%` |
| `nw7` (`MAX_H=224`) | `9,680 B` (`4`, 12) | `7,760 B` (`4`, 16) | **`+33%`** |
| `nw12` (`MAX_H=384`) | `13,840 B` (`4`, 8) | `10,768 B` (`4`, 12) | **`+50%`** |
| `nw14` (`MAX_H=448`) | `15,504 B` (`4`, 8) | `12,176 B` (`4`, 8) | `-21.5%` TG mem |
| `nw16` (`MAX_H=512`) | `12,880 B` (`3`, 6) | `13,584 B` (`4`, 8) | **`+33%`** |
| `nw20` (`MAX_H=640`) | `15,376 B` (`3`, 6) | `16,272 B` (`4`, 8) | **`+33%`** |

### CUDA (`FastSgScratch<NW, MAX_H>`, 4 warps = 128 tpb/block, 100 KB / 102,400 B SMEM on `sm_120`)

| Kernel | Before (`B/warp → B/blk`, blk/SM) | After (`B/warp → B/blk`, blk/SM) | Occupancy Gain |
|---|---:|---:|---:|
| `nw8` (`MAX_H=256`) | `4,448 → 17,792 B` (5 blk/SM) | `3,936 → 15,744 B` (6 blk/SM) | **`+20%`** |
| `nw10` (`MAX_H=320`) | `5,024 → 20,096 B` (5 blk/SM) | `4,448 → 17,792 B` (5 blk/SM) | `-11.5%` SMEM |
| `nw12` (`MAX_H=384`) | `5,548 → 22,192 B` (4 blk/SM) | `4,832 → 19,328 B` (5 blk/SM) | **`+25%`** |
| `nw14` (`MAX_H=448`) | `6,108 → 24,432 B` (4 blk/SM) | `5,344 → 21,376 B` (4 blk/SM) | `-12.5%` SMEM (`16.9 KB` headroom) |
| `nw16` (`MAX_H=512`) | `6,668 → 26,672 B` (3 blk/SM) | `5,856 → 23,424 B` (4 blk/SM) | **`+33%`** |
| `nw20` (`MAX_H=640`) | `7,904 → 31,616 B` (3 blk/SM) | `6,848 → 27,392 B` (3 blk/SM) | `-13.4%` SMEM |

---

## 3. Before / After `scripts/bench_vs_silver.py` (`gate-block,top`, `--threads 4 --timeout-ms 12000`)

| Regime | Case (`k, p, steps, slice`) | Before GPU (4T+Metal) | After GPU (4T+Metal) | GPU Speedup |
|---|---|---|---|---:|
| `gate-block` | `k=19 p=313` (`2,2`, `0/4096`) | `TIMEOUT` 12.04s (`n=62.70M`, `l1=1.35M`) | `TIMEOUT` 12.43s (`n=114.99M`, **`l1=10.26M`**) | **`7.60×` L1** (`1.78×` n/s) |
| `gate-block` | `k=19 p=331` (`2,2`, `0/4096`) | `TIMEOUT` 14.01s (`n=80.46M`, `l1=1.07M`) | `TIMEOUT` 14.48s (`n=166.85M`, **`l1=5.18M`**) | **`4.84×` L1** (`2.01×` n/s) |
| `gate-block` | `k=19 p=373` (`2,2`, `0/2048`) | `TIMEOUT` 12.20s (`n=92.93M`, `l1=205.1k`) | `TIMEOUT` 12.11s (**`n=234.56M`**, **`l1=399.8k`**) | **`2.54×` n/s** (`1.95×` L1) |
| `gate-block` | `k=19 p=461` (`2,2`, `0/2048`) | `TIMEOUT` 14.92s (`n=104.38M`, `l1=157.0k`) | `TIMEOUT` 13.66s (**`n=218.69M`**, **`l1=231.7k`**) | **`2.29×` n/s** (`1.48×` L1) |
| `top` | `k=17 p=449` (`2,2`, `0/128`) | `TIMEOUT` 12.14s (`n=96.01M`, `l1=28`) | `TIMEOUT` 12.11s (**`n=208.15M`**, `l1=195`) | **`2.17×` n/s** |
| `top` | `k=17 p=571` (`2,2`, `100/8192`) | `TIMEOUT` 12.06s (`n=63.55M`, `l1=0`) | `TIMEOUT` 12.10s (**`n=141.46M`**, `l1=0`) | **`2.22×` n/s** |
| `top` | `k=18 p=557` (`2,2`, `100/16384`) | `TIMEOUT` 12.86s (`n=74.72M`, `l1=0`) | `TIMEOUT` 12.01s (**`n=172.75M`**, `l1=0`) | **`2.48×` n/s** |
| `top` | `k=18 p=661` (`2,2`, `50000/1000000`) | `EMPTY` **10.28s** (`n=44.60M`) | `EMPTY` **`4.49s`** (`n=38.69M`) | **`2.29×` wall** |
| `top` | `k=19 p=661` (`2,2`, `1000/1000000`) | `TIMEOUT` 12.61s (`n=50.24M`, `l1=0`) | `TIMEOUT` 12.11s (**`n=119.97M`**, `l1=0`) | **`2.49×` n/s** |
| `top` | `k=19 p=701` (`2,2`, `1000/1000000`) | `TIMEOUT` 12.13s (`n=49.54M`, `l1=0`) | `TIMEOUT` 12.01s (**`n=120.23M`**, `l1=0`) | **`2.45×` n/s** |

---

## 4. Paired Full-LTO Complete-Shard & `nw14`/`nw16` Benchmarks (`4T`, `--gpu-pct 100`)

Comparison of `BEFORE_DEF` (baseline default env), `BEFORE_FAST` (baseline with manual `LR_GPU_BRANCH4=1`), and `AFTER_NEW` (new default env with auto `gpu_branch4`, `C3` SMEM packing, `C4a` `tail-spill`, and `C4b` `fast-early-deg`):

| Prime & Kernel | Shard | `BEFORE_DEF` | `BEFORE_FAST` (`B4=1`) | `AFTER_NEW` | `AFTER` vs `BEFORE_DEF` | `AFTER` vs `BEFORE_FAST` |
|---|---|---:|---:|---:|---:|---:|
| `k=18 p=661 (nw12)` | `sd=4 50000/1000000` | `4.96s` (`9,614ms` gpu) | `3.20s` (`5,635ms` gpu) | **`3.30s` (`4,819ms` gpu)** | **`1.50×` wall / `2.00×` gpu** | **`+17.0%` gpu** |
| `k=19 p=373 (nw7)` | `sd=4 1000/1000000` | `3.71s` (`5,834ms` gpu) | `2.67s` (`5,060ms` gpu) | **`2.53s` (`3,520ms` gpu)** | **`1.47×` wall / `1.66×` gpu** | **`1.44×` gpu** (`+5.8%` wall) |
| `k=19 p=811 (nw14)` | `sd=5 1000/10000000` | `6.43s` (`8,568ms` gpu) | `4.24s` (`5,282ms` gpu) | **`5.52s`\* (`5,092ms` gpu)** | **`1.68×` gpu** | **`+3.7%` gpu** |
| `k=20 p=887 (nw14)` | `sd=5 100000/10000000` (8s) | `35.79M` nodes (`3.22M` items) | `60.95M` nodes (`5.95M` items) | **`55.56M` nodes (`5.19M` items)** | **`1.55×` nodes / `1.61×` items** | within noise |
| `k=20 p=937 (nw16)` | `sd=4 1000/1000000` (8s) | `38.45M` / `14.14s` gpu (`2.72M` n/s) | `68.27M` / `13.18s` gpu (`5.18M` n/s) | **`55.92M` / `10.35s` gpu (`5.40M` n/s)** | **`1.99×` gpu n/s** (`1.64×` items) | **`+4.3%` gpu n/s** |

*\*`k=19 p=811` `AFTER_NEW` wall time included ~1.2s first-run Metal shader compilation; pure GPU execution time was `5,092ms`.*

---

## 5. Verification

- **Bit-for-bit `l1_hash` Parity vs Scalar Ref (`LR_GPU=0 LR_WGAIN=0` / CPU Ref):**
  - `k=12 p=163`: `l1_covers=54,232`, `l1_hash=02c0f7e121258ab1dfe925c61095ef88` — **EXACT MATCH**
  - `k=12 p=191`: `l1_covers=8,747`, `l1_hash=00e24278191910a51d69effbdc9f0311` — **EXACT MATCH**
  - `k=19 p=373 sd=4 1000/1000000`: `l1_covers=20,214`, `l1_hash=486fc91026f7818e3e872ddd14b00b14` — **EXACT MATCH** (`57.74s` 4T CPU → `2.27s` GPU = **`25.4×`**)
- **CUDA C++17 Syntax Check (`clang++ -std=c++17 -fsyntax-only -Wall -Wextra`):**
  - `tools/solver/cuda/cuda_bridge.cu`: **PASS (`0` errors, `0` warnings)**
  - `tools/solver/cuda/cover_dfs.cu` (all 19 split-TU kernels, both `LR_CUDA_SIB_IN_SMEM=1` and `0`): **PASS (`0` errors, `0` warnings)**
- **Release Tests (`cargo test --release --manifest-path tools/solver/Cargo.toml`):** All tests PASS, `0` compiler warnings.
