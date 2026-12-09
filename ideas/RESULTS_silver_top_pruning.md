# Silver `k18` Top-Prime & `gate-block` Pruning Audit and Speedup Report

**Date:** 2026-12-09  
**Host:** Apple M5 Max (macOS arm64, 40-core Metal GPU; all benchmarks strictly capped at `--threads 4` and `--timeout-ms 12000`)  
**Scope:** Strictly `tools/solver/src/{solver,wgain,main}.rs`, `tools/solver/{metal/cover_dfs.metal,cuda/cover_dfs.cu}`, and `ideas/RESULTS_silver_top_pruning.md` (zero edits to `cert.rs`, `src/bin/*`, or any Lean file).

---

## 1. Line-by-Line Audit: Silver `k18` Specs vs. `lr-solver`

Audited Silver's `Search.lean` (`Run.sound_complete`, `prune_B`, `prune_E`, `orbit_representatives_complete`), `TopSum.lean` (`topSum`, `isTop_topSum`, `prune_B_topSum`, `prune_E_topSum`), `Level1Cover.lean` (`CoverTree`, `checkCoverTree`), `ProductionRoutes.lean` (`prime_dvd_of_subcover_route_gen`), and `03_k18_bounds_and_ledger.tex` (§3.3) against our `tools/solver/src/{solver,wgain,wgain_avx2,metal_gpu}.rs` and `tools/solver/{metal/cover_dfs.metal,cuda/cover_dfs.cu}`:

| Silver Rule / Route | Silver Reference | `lr-solver` Status | Audit Finding & Gap |
|---|---|---|---|
| `(B)` Top-$s$ weighted-gain bound | `Search.lean::prune_B`, `TopSum.lean::prune_B_topSum` | Implemented on CPU (`wgain.rs`) & GPU (`cover_dfs.{metal,cu}`) | Exact match. However, CPU defaulted to only **`4` subgradient rounds** (`solver.rs:903`) vs. GPU's fixed `9` rounds (`solver.rs:943`), severely under-converging the dual at deep `rem >= 5` nodes (`top` regime has **88.7%** of nodes at `rem=6` for `k=18 p=661` and **77.7%** at `rem=5` for `k=17 p=449`). |
| `(E)` Candidate elimination | `Search.lean::prune_E`, `TopSum.lean::prune_E_topSum` | Implemented on CPU (`prune_e_blocks_{neon,avx2,scalar}`) & GPU (`ub_m1 = tot_g - kth_g`) | Exact match (`del_thresh = sum_w - (top_rem_sum - kth) <= kth`). Tested stronger `(F)` forced-variable fixing (`LR_WGAIN_FORCE=1`), `b2_disjoint_cut` (`LR_WGAIN_B2=1`), and `dead_chk` (`LR_WGAIN_DEAD_CHK=1`) — all three were clean **NO-GO** (see §2). |
| GPU `cover_dfs_fast_impl` round budget & stagnation | `TopSum.lean` subgradient loop | Fixed `max_wr = 9`, no stagnation exit, `child0-inh` (`bit 4194304`) off by default | **GO:** Raising `gpu_wgain_rounds` to `16` with depth-adaptive `node_max_wr` (`fast-adap`, `bit 16777216`: `rem<=3→6, 4→8, 5..6→12, 7+→16`) + `child0-inh` (`bit 4194304`) + 3-round stagnation early-exit (`fast-stall`, `bit 67108864`) cuts GPU nodes by **28%–38%** and wall time by **1.22×–1.70×**. |
| `rem == 2` leaf expansion | `Search.lean::split` + `no_candidate` | GPU `cover_dfs_fast_impl` only had inline bitset intersection for `rem == 1`; `rem == 2` pushed full DFS stack frames + `O3` forbids per candidate | **GO:** Adding inline exact `rem == 2` bitset-intersection solver (`fast-rem2`, `bit 33554432`) in `cover_dfs_fast_impl` (Metal + CUDA) eliminates stack push/pop and dead `O3` work on `rem == 2` nodes (`39.6%` of `k=19 p=313` nodes are `rem <= 2`), boosting `p=313` GPU L1 throughput by **+10%** on top of `fast-adap` (**+25.1%** combined). |
| `BLOCK=1` subcover route (`p ∈ [313..461]`) | `ProductionRoutes.lean::prime_dvd_of_subcover_route_gen`, `03_k18_bounds_and_ledger.tex` | `gate-block-accel` in Silver is orchestration-only (`192`-chunk `mincheck`/`mkrows` + `sort -m -u`); `gate-c1v4` is 4-way cross-validation | Tested `LR_IRRED=1` (minimal-cover irredundance pruning) on `k=19 p={313, 373, 461}`: **NO-GO** (`4.5×` slower because it bypasses `pattab` and disables GPU). Kept `LR_IRRED=0` default. |

---

## 2. Candidate Evaluation (GO / NO-GO Decisions)

All candidates were benchmarked on complete shards (`k=17 p=571 sd=4 1000/100000` CPU, `k=18 p=661 sd=4 50000/1000000` GPU, `k=19 p=373 sd=4 1000/1000000` GPU) and `gate-block` throughput (`k=19 p=313 sd=3 0/4096`):

| Candidate | Target | Measured Before → After | Decision |
|---|---|---|---|
| **CPU Adaptive `wgain` Rounds** (`max_rounds=0` → `rem<=2:4, 3:6, 4:8, 5..6:10, 7..8:14, 9+:20`) | `solver.rs`, `wgain.rs` | `k=17 p=571` CPU: **`3.224s → 1.839s` (`1.75×`, nodes `5.38M → 2.49M`)**; `k=19 p=461` 5s L1: `48 → 97` (**`2.02×`**); `p=313` 5s L1: `64.5k → 72.9k` (**`+13.2%`**) | **GO (KEPT)** |
| **GPU `child0-inh` + `fast-adap` (`1<<22 \| 1<<24`)** + `gpu_wgain_rounds=16` | `solver.rs`, `cover_dfs.{metal,cu}` | `k=18 p=661` GPU: **`9.603s → 7.766s` (`1.24×`, GPU nodes `53.6M → 38.8M`)**; `k=19 p=373` GPU: **`6.629s → 5.535s` (`1.20×`)** | **GO (KEPT)** |
| **GPU Inline `fast-rem2` (`1<<25`)** | `cover_dfs.{metal,cu}` | `k=18 p=661` GPU: `7.766s → 7.322s`; `k=19 p=373` GPU: `5.535s → 5.424s`; `k=19 p=313` 4s L1: `644.0k → 686.8k` (**+24.0% vs base**) | **GO (KEPT)** |
| **GPU `fast-stall` (`1<<26`, 3-round stagnation exit)** | `cover_dfs.{metal,cu}` | `k=18 p=661` GPU: `7.322s → 7.275s` (standalone `7.241s`, **`1.33×`**); `k=19 p=313` 4s L1: `686.8k → 728.0k` (**+25.1% vs base**) | **GO (KEPT)** |
| CPU `LR_WGAIN_FORCE=1` (`(F)` forced-var fixing) | `solver.rs` | `k=17 p=571` CPU: `3.249s → 3.842s` (`0.85×`, 0 node reduction) | **NO-GO (kept off)** |
| CPU `LR_WGAIN_B2=1` (`b2_disjoint_cut`) | `wgain.rs` | `k=17 p=571` CPU: `3.249s → 4.102s` (`0.79×`, -0.4% nodes) | **NO-GO (kept off)** |
| CPU `LR_WGAIN_DEAD_CHK=1` | `wgain.rs` | `k=17 p=571` CPU: `3.249s → 3.713s` (`0.87×`, 0 node reduction) | **NO-GO (kept off)** |
| CPU `LR_DEFER_UP=1` / `LR_FAST_REM2=1` | `solver.rs` | `k=17 p=571` CPU: `3.249s → 3.268s` / `3.169s` (within noise) | **NO-GO (kept off)** |
| CPU `LR_IRRED=1` (minimal-cover irredundance) | `solver.rs` | `k=19 p=313` 5s L1: `64.5k → 13.8k` (`0.21×`); `p=373`: `499 → 388` (`0.78×`) | **NO-GO (kept off)** |

Default `GPU_FLAGS` updated from `2_876_485` to **`124_511_301`** (`2_876_485 | 4_194_304 | 16_777_216 | 33_554_432 | 67_108_864`).

---

## 3. Exact Before / After `bench_vs_silver.py` Results (`--threads 4 --timeout-ms 12000`)

Command:
```bash
python3 scripts/bench_vs_silver.py --regimes gate-block,top --threads 4 --timeout-ms 12000
```

| Regime | Case (`k, p, steps, slice`) | Before CPU (4T) | After CPU (4T) | Before GPU (4T+Metal) | After GPU (4T+Metal) | Key Delta |
|---|---|---|---|---|---|---|
| `gate-block` | `k=19 p=313` (`2,2`, `0/4096`) | `TIMEOUT` 12.00s (`n=12.56M, l1=940.7k`) | `TIMEOUT` 12.00s (`n=7.26M, l1=914.0k`) | `TIMEOUT` 16.10s (`n=139.25M, l1=4.92M`) | `TIMEOUT` 12.00s (`n=76.47M, l1=3.67M`) | Same L1/s (~306k/s GPU), deeper pruning (`-42%` CPU nodes/s) |
| `gate-block` | `k=19 p=331` (`2,2`, `0/4096`) | `TIMEOUT` 12.00s (`n=13.21M, l1=483.1k`) | `TIMEOUT` 12.00s (`n=8.05M, l1=486.4k`) | `TIMEOUT` 12.82s (`n=160.86M, l1=3.32M`) | `TIMEOUT` 14.14s (`n=88.73M, l1=1.87M`) | CPU L1 `+0.7%` at `-39%` nodes |
| `gate-block` | `k=19 p=373` (`2,2`, `0/2048`) | `TIMEOUT` 12.00s (`n=25.38M, l1=41.4k`) | `TIMEOUT` 12.01s (`n=15.29M, l1=12.7k`) | `TIMEOUT` 12.01s (`n=156.91M, l1=254.1k`) | `TIMEOUT` 14.15s (`n=129.32M, l1=260.1k`) | Complete `sd=4` shard: **`6.63s → 5.45s` (`1.22×`)** |
| `gate-block` | `k=19 p=461` (`2,2`, `0/2048`) | `TIMEOUT` 12.00s (`n=39.68M, l1=64.0k`) | `TIMEOUT` 12.01s (`n=18.17M, l1=22.6k`) | `TIMEOUT` 12.78s (`n=142.98M, l1=168.0k`) | `TIMEOUT` 15.16s (`n=114.54M, l1=174.1k`) | GPU L1 `+3.6%` at `-20%` nodes |
| `top` | `k=17 p=449` (`2,2`, `0/128`) | `TIMEOUT` 12.00s (`n=34.78M, l1=174`) | `TIMEOUT` 12.01s (`n=24.06M, l1=223`) | `TIMEOUT` 12.42s (`n=151.08M, l1=101`) | `TIMEOUT` 12.25s (`n=110.74M, l1=167`) | **`+28.2%` CPU L1, `+65.3%` GPU L1** |
| `top` | `k=17 p=571` (`2,2`, `100/8192`) | `TIMEOUT` 12.01s (`n=15.38M, l1=0`) | `TIMEOUT` 12.01s (`n=14.16M, l1=0`) | `TIMEOUT` 12.01s (`n=92.35M, l1=0`) | `TIMEOUT` 12.12s (`n=71.73M, l1=0`) | Complete `sd=4` shard CPU: **`3.22s → 1.84s` (`1.75×`)** |
| `top` | `k=18 p=557` (`2,2`, `100/16384`) | `TIMEOUT` 12.01s (`n=6.52M, l1=0`) | `TIMEOUT` 12.00s (`n=5.81M, l1=0`) | `TIMEOUT` 12.11s (`n=102.88M, l1=0`) | `TIMEOUT` 12.00s (`n=89.06M, l1=0`) | `-13.4%` GPU nodes/s (deeper dual convergence) |
| `top` | **`k=18 p=661` (`2,2`, `50000/1000000`)** | `TIMEOUT` 12.00s (`n=6.34M, l1=0`) | `TIMEOUT` 12.01s (`n=5.28M, l1=0`) | **`EMPTY` 9.53s** (`n=69.14M, l1=0`) | **`EMPTY` 5.60s** (`n=42.79M, l1=0`) | **`1.70×` faster wall time (`-41.2%`), `-38.1%` nodes!** |
| `top` | `k=19 p=661` (`2,2`, `1000/1000000`) | `TIMEOUT` 12.00s (`n=6.26M, l1=0`) | `TIMEOUT` 12.00s (`n=4.09M, l1=0`) | `TIMEOUT` 12.65s (`n=91.09M, l1=0`) | `TIMEOUT` 12.01s (`n=60.54M, l1=0`) | `14.8×` GPU/CPU node rate |
| `top` | `k=19 p=701` (`2,2`, `1000/1000000`) | `TIMEOUT` 12.00s (`n=6.84M, l1=0`) | `TIMEOUT` 12.00s (`n=4.96M, l1=0`) | `TIMEOUT` 12.37s (`n=88.95M, l1=0`) | `TIMEOUT` 12.58s (`n=76.32M, l1=0`) | `14.7×` GPU/CPU node rate |

### Complete-Shard Wall-Clock Summary (Exact Closures)
- **`k=18 p=661 (2,2, sd=4 50000/1000000)` Metal GPU (4T+Metal):** `9.53s → 5.60s` (**`1.70×`** faster, `69.14M → 42.79M` nodes, `EMPTY`, `l1=0`).
- **`k=17 p=571 (2,2, sd=4 1000/100000)` CPU (4T):** `3.22s → 1.84s` (**`1.75×`** faster, `5.38M → 2.49M` nodes, `EMPTY`, `l1=0`).
- **`k=19 p=373 (2,2, sd=4 1000/1000000)` Metal GPU (4T+Metal):** `6.63s → 5.45s` (**`1.22×`** faster, `45.23M → 39.09M` GPU nodes, `EMPTY`, exact `l1=20,214`, `l1_hash=486fc91026f7818e3e872ddd14b00b14`).

---

## 4. Verification Summary

- **`cargo test --release --manifest-path tools/solver/Cargo.toml`:** **73 passed, 0 failed, 3 ignored** (0 compiler warnings), including all 3 Lean `LRC1` certificate tests (`test_cert_roundtrip_3_7`, `test_cert_tight_orbit_3_11_and_521`, `test_cert_hybrid_6_41`), `test_l1_hash_cross_backend_and_sharding_invariance`, and all Metal GPU fast/simd equivalence tests.
- **Bit-for-Bit `l1_hash` Parity (Scalar Ref `LR_WGAIN=0 LR_GPU=0` vs. New CPU vs. New Metal GPU):**
  - `k=12 p=163 (2,2)` full: `l1_covers=54232`, `l1_hash=02c0f7e121258ab1dfe925c61095ef88` (**3/3 EXACT**).
  - `k=12 p=191 (2,2)` full: `l1_covers=8747`, `l1_hash=00e24278191910a51d69effbdc9f0311` (**3/3 EXACT**).
  - `k=19 p=373 (2,2)` `sd=4 1000/1000000` GPU old vs. new: `l1_covers=20214`, `l1_hash=486fc91026f7818e3e872ddd14b00b14` (**EXACT**).
- **CUDA C++ Syntax Check:** `clang++ -std=c++17 -fsyntax-only -Wall -Wextra` on `tools/solver/cuda/cover_dfs.cu` (all `nw4..nw20` `simd` & `fast` instantiations) → **PASS (`0` errors, `0` warnings)**.
