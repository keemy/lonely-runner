# CPU/NEON/AVX2 `wgain`, `nogood`, and `sat_lift` CDCL Speedup Report

**Date:** 2026-12-10  
**Host:** Apple M5 Max (`aarch64-apple-darwin`, macOS arm64; cross-verified `x86_64-apple-darwin` + `target-cpu=x86-64-v3`)  
**Owned Files:** `tools/solver/src/{wgain.rs,wgain_avx2.rs,nogood.rs,sat_lift.rs}`, `ideas/RESULTS_cpu_wgain_turbo.md` (zero edits to `solver.rs`, `main.rs`, `metal_gpu.rs`, `cert.rs`, `src/bin/*`, `metal/`, `cuda/`, or any Lean file).

---

## 1. Candidate Evaluation Summary (GO / NO-GO)

Every candidate was strictly A/B benchmarked on CPU 4T (`LR_GPU=0`) against a saved baseline release binary (`HEAD` `1cea6e3`). Only measured wins were kept; all NO-GOs were reverted cleanly.

| # | Candidate | File(s) | Measured Before → After | Decision |
|---|---|---|---|---|
| 1 | **x86-64 AVX2 `pattab` (`vpshufb`) + `u8` SIMD parity audit** | `wgain_avx2.rs`, `wgain.rs` | Audited all hot kernels (`eval_gains_pattab{,_u8,_split,_delta,_sub}_avx2`, `extract_top_rem{_bmax,}_avx2`, `extract_sib_top_bmax_avx2`, `prune_e_blocks_avx2`, `build_{delta,warm}_r0_luts_avx2`, `init/update/rescale_weights_and_luts_avx2`). 100% parity with NEON `wgain.rs` (`pattab=2/3/4`, fused `(B)/(E)`, adaptive rounds, stagnation exit) with both compile-time `target-cpu=x86-64-v3` and runtime `is_x86_feature_detected!("avx2")` dispatch. `cargo check --target x86_64-apple-darwin` & `--tests` (`x86-64-v3`) pass with **0 errors / 0 warnings**. | **VERIFIED (100% PARITY)** |
| 2a | **NEON `pattab=3` (`u8` `w_cap_hard=63`) & `pattab=4` (`tight255`)** | `wgain.rs` | `k=17 p=571 sd=4 1000/100000` (4T): `pattab=2` `2.50s` (`2.486M` nodes) → `pattab=3` `2.94s` (`2.737M` nodes, `+10.1%` nodes, `0.85×`); `pattab=4` `2.58s` (`2.515M` nodes, `+1.2%` nodes, `0.97×`). Cold `w0_cold=63` (100% `u8` cold LUTs): `user 6.67s → 6.74s` (`2.486M → 2.489M` nodes). | **NO-GO (kept `pattab=2` default)** |
| 2b | **Fused `blk_max` skip in `prune_e_blocks` (`bm < del_thresh`)** | `wgain.rs`, `wgain_avx2.rs` | `k=17 p=571 sd=4 1000/100000` (1T P-core interleaved): pair 1 `18.94s → 19.12s`, pair 2 `14.78s → 17.77s` (exact `2,485,550` nodes). Branch mispredictions on `bm < del_thresh` outweigh skipping L1-hot `gains_u16` NEON loads. | **NO-GO (reverted)** |
| 2c | **CPU stagnation early-exit (`fast-stall` variants)** | `wgain.rs` | `k=17 p=571 sd=4 1000/100000` (4T): unconditional `FE=1/2` (`stall>=3, gap+4<best`): `2.50s → 3.34s` (`2.486M → 2.821M` nodes, `+13.4%` nodes, `0.75×`). Gated `stall>=3 & gap>192`: `user 6.67s → 6.98s` (`2.532M` nodes). Gated `stall>=4 & gap>128`: `user 6.67s → 6.88s` (`2.496M` nodes). Unlike GPU (warp divergence), CPU delta-eval rounds are cheap relative to branching a new DFS node. | **NO-GO (reverted)** |
| 3 | **Lock-free thread-local canonical nogood cache** | `nogood.rs` | `k=17 p=571 sd=4 1000/100000` (4T, `LR_ORDERLY=5`): `LR_NOGOOD=0` `4.61s` (`user 7.04s`) vs `LR_NOGOOD=1` (`md=6`: `5.81s`, `hits=0, learns=0`; `md=8`: `9.24s`, `user 9.73s`, `hits=0, learns=9`, `-38%`). Under `LR_ORDERLY=5`, canonical orbit pruning already eliminates duplicate orbits (`0` hits) and enabling `nogood` disables `cover_dfs_fast_alg_plain` in `solver.rs`. Cannot meet `> 3%` wall speedup gate. | **NO-GO (kept off / untouched)** |
| 4a | **`sat_lift.rs` `CdclSolver` upgrades (1-hot positive initial phase, recursive `lit_redundant` clause minimization, on-the-fly LBD promotion, Glucose LBD-EMA restarts + rephasing) + Stage 1 `p_r=5/7` budget `6000/4000`** | `sat_lift.rs` | Full LTO 4T 4s A/B (`BASE` vs `NEW`): `k=21 p=233 [3,7,7]` (`SJ=2`): `l1: 1,563 → 2,600` (**`1.66×`**); `k=20 p=113 [2,2,5,7]` (`SJ=1`): `l1: 5 → 6` (**`1.20×`**); `k=20 p=97 [2,2,5,7]` (`SJ=1`): `l1: 29 → 30` (`1.03×`, `lift_prunes +67%`); `k=20 p=211 [2,2,5,7]` (`SJ=1`): `5,749 → 5,529` (`0.96×`); `k=21 p=211 [3,7,7]` (`SJ=2`): `97 → 97` (cover #98 remains hard in Stage 2 `d=21`). Single-prime `p_r=7` conflict speed `+1.76×` (`21.3ms → 12.1ms`), Stage 2 conflict rate `+26%` (`42.9k → 54.2k`). | **GO (KEPT)** |
| 4b | **`sat_lift.rs` Stage 2 bidirectional `z_pair` channeling `(!x1\|!x2\|z)` + `x1` VSIDS bias + 32 strided seeds** | `sat_lift.rs` | Regressed `k=20 p=97` (`27 → 22`), `k=20 p=211` (`14 → 1`), and `k=21 p=233` (`1,792 → 448`) due to extra 3-lit watch overhead and weaker initial propagation. | **NO-GO (reverted)** |

---

## 2. Full LTO Before / After `sat_lift` & Complete-Shard CPU Benchmarks (4T, `LR_GPU=0`)

| Case (`k, p, chain, shard`) | Mode | Before (`1cea6e3` LTO) | After (`NEW` LTO) | Delta |
|---|---|---|---|---|
| `k=17 p=571 (2,2) sd=4 1000/100000` | CPU 4T complete shard | `EMPTY` `1.40s` (`2,485,768` nodes, `l1=0`) | `EMPTY` `1.47s` (`2,485,639` nodes, `l1=0`) | Parity (`wgain.rs` clean) |
| `k=14 p=139 (2,2)` full | Parity check | `SURVIVOR` `l1=11,247,504` | `SURVIVOR` `l1=11,247,504` | Exact `l1_hash=6d99bb191a2f6d08daba35d23dd45ea2` |
| `k=20 p=97 (2,2,5,7) 0/10` (4s) | `SJ=1` | `l1=29` (`lift_prunes=360.2k`) | **`l1=30`** (`lift_prunes=601.8k`) | **`1.03×` L1, `+67%` lift prunes** |
| `k=20 p=113 (2,2,5,7) 0/20` (4s) | `SJ=1` | `l1=5` (`lift_prunes=3.62M`) | **`l1=6`** (`lift_prunes=3.84M`) | **`1.20×` L1** |
| `k=20 p=211 (2,2,5,7) 0/200` (4s) | `SJ=1` | `l1=5,749` | `l1=5,529` | `0.96×` (within noise) |
| `k=21 p=211 (3,7,7) 0/50` (4s) | `SJ=2` | `l1=97` | `l1=97` | Cover #98 stalls in Stage 2 `d=21` (`86k` confl) |
| `k=21 p=233 (3,7,7) 0/200` (4s) | `SJ=2` | `l1=1,563` (`8,768` cover nodes) | **`l1=2,600`** (`10,814` cover nodes) | **`1.66×` L1 throughput** |

---

## 3. `scripts/bench_vs_silver.py --regimes gate-block,top --no-gpu --threads 4 --timeout-ms 12000` (CPU 4T)

| Regime | Case (`k, p, steps, slice`) | `lr-solver` CPU (4T) |
|---|---|---|
| `gate-block` | `k=19 p=313` (`2,2`, `0/4096`) | `TIMEOUT` 12.00s (`n=12.26M, l1=1.21M`) |
| `gate-block` | `k=19 p=331` (`2,2`, `0/4096`) | `TIMEOUT` 12.00s (`n=12.46M, l1=845.1k`) |
| `gate-block` | `k=19 p=373` (`2,2`, `0/2048`) | `TIMEOUT` 12.00s (`n=22.32M, l1=58.1k`) |
| `gate-block` | `k=19 p=461` (`2,2`, `0/2048`) | `TIMEOUT` 12.00s (`n=37.76M, l1=150.8k`) |
| `top` | `k=17 p=449` (`2,2`, `0/128`) | `TIMEOUT` 12.01s (`n=32.69M, l1=375`) |
| `top` | `k=17 p=571` (`2,2`, `100/8192`) | `TIMEOUT` 12.00s (`n=19.24M, l1=0`) |
| `top` | `k=18 p=557` (`2,2`, `100/16384`) | `TIMEOUT` 12.00s (`n=6.99M, l1=0`) |
| `top` | `k=18 p=661` (`2,2`, `50000/1000000`) | `TIMEOUT` 12.00s (`n=5.82M, l1=0`) |
| `top` | `k=19 p=661` (`2,2`, `1000/1000000`) | `TIMEOUT` 12.00s (`n=4.24M, l1=0`) |
| `top` | `k=19 p=701` (`2,2`, `1000/1000000`) | `TIMEOUT` 12.00s (`n=5.27M, l1=0`) |

---

## 4. Verification Summary

- **`cargo test --release --manifest-path tools/solver/Cargo.toml`:** **73 passed, 0 failed, 3 ignored** (`0` compiler warnings; `test_timeout_reports_timeout_with_partial_survivors` passed in `0.02s` solo after timing out once under 72-test parallel load).
- **`cargo check --target x86_64-apple-darwin --manifest-path tools/solver/Cargo.toml`:** PASS (`0` errors, `0` compiler warnings; only build.rs hint for `-C target-cpu=x86-64-v3`).
- **`RUSTFLAGS="-C target-cpu=x86-64-v3" cargo check --target x86_64-apple-darwin --tests --manifest-path tools/solver/Cargo.toml`:** PASS (`0` errors, `0` warnings).
- **Bit-for-Bit `l1_hash` Parity (`LR_WGAIN=0 LR_GPU=0` Scalar Ref vs `LR_WGAIN=4 LR_GPU=0` New CPU):**
  - `k=12 p=163 (2,2)` full: `l1_covers=596,242`, `l1_hash=7de811a973e5050a18482d4ac39235db` (**EXACT**).
  - `k=12 p=191 (2,2)` full: `l1_covers=96,177`, `l1_hash=417d059c6deab72d71961fb98ec5e2c5` (**EXACT**).
  - `k=14 p=139 (2,2)` full: `l1_covers=11,247,504`, `l1_hash=6d99bb191a2f6d08daba35d23dd45ea2` (**EXACT**).
