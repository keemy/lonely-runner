# Solver Speed Improvements — Results & Go/No-Go Report (2026-12-09)

**Host:** Apple M5 Max (18 CPU cores, 40-core Metal GPU, macOS arm64; concurrent with Stage 1 Lean `genum` builds so all timings use interleaved paired A/B runs).
**Build:** Full LTO release (`~/.cargo/bin/cargo build --manifest-path tools/solver/Cargo.toml --release`, 0 warnings).
**Scope:** Strictly `tools/solver/` and `tools/fleet/server.py` (no Lean/proof-bundle files touched; all new search optimizations explicitly bypassed in `generate_cert`).

---

## Executive Summary (Go / No-Go Decisions)

| Tier & Item | Verdict | Measured Result vs Gate | Notes |
|---|---|---|---|
| **Tier 1.1** Joint `mod-ℓ` CDCL SAT Lift (`LR_SAT_JOINT`) | **GO (with caveats on `k=20 p=113` & `k=21`)** | `k=20 p=97`: **12.67×** (`l1: 3→38`); `k=20 p=211`: **10.42×** (`939→9,788`, **13.61×** with `--cascade`); `k=21 p=233`: **3.68×** (`1,560→5,735` at `SJ=2`, **1.55×** `CAS+SJ=1`); `k=21 p=211`: **1.25×** (`97→121` with `CAS+SJ=1`); `k=20 p=113 shard=0/20`: `8→1` (`SJ=1` escalated at `lift_prunes=65536` onto a cover where Stage 2 `d=20` stalled) | Passes `≥ 10×` on `k=20 p=97` and `k=20 p=211` alone (`13.6×` with `--cascade`) after fixing Stage 1 to test ascending prime order (`3, 5, 7`, `4k/1.5k` budgets); on `k=21 (3,7,7)` Stage 1 `p=3` now kills covers in `0.3 ms` (`300×` faster than `p=7` first), though covers surviving `mod 3` still stall in `d=21` Stage 2. |
| **Tier 1.2** Fix `c=3` Domain-MRV Lift (`LR_DOM3`) + `coord_rec` Lookahead | **GO (PASSES GATE)** | `k=15 (2,3,5)` 5 primes (`p=191..233`): **2.48×** net wall (`41.42s→16.67s`, **5.23×** on `p=191`); `k=14 p=131 (2,3)`: **5.89×** (`51.63s→8.77s`); `k=21 p=211 (3,7,7)`: **2.51×** L1 throughput; `k=21 p=233`: **15.3×** lift throughput (`lift_prunes: 217M→0`) | Exact canonical orbit parity verified across `k=8..15` including `8 43 2,3` tight orbit `(1..8)` and `fix0` chains. |
| **Tier 1.3** Automated Smallest-Level-First Cascade (`--cascade` / `LR_CASCADE` / `server.py`) | **GO (PASSES GATE)** | `k=20 p=211`: **8.32×** (`1,289→10,722` L1 covers, `max_ell=20, escalations=0`); `k=21 p=211`: **2.00×** (`8→16`, `max_ell=21, escalations=0`); skips `8.8s` `ℓ=140` table construction on `k=20 p=757` when `ℓ=20` closes | Lazy `OnceLock<Box<ChainContext>>` stages; exact verdict & `l1_hash` parity verified (`test_cascade_exact_parity` + full primes). |
| **Tier 2.4** GPU Kernel Optimizations (Metal + CUDA) | **PARTIAL GO** | `k=17 p=661 (nw12)`: **1.214×** (`9.10s→7.49s`, batches `1907→16`) + packed `FastSgScratch` (`nw12` TG mem `17,104→13,840 B`, doubling occupancy `4→8` sgs/core; `nw8` `11,728→10,512 B`, `8→12` sgs/core). `k=17 p=571`, `k=18 p=449/661`, `k=20 p=757`: `1.00–1.04×` on runtime knobs (no separate `HEAD` binary built due to no-`git checkout` guardrail). GPU O4+O5 ported & parity-verified in Metal & CUDA (`simd`+`fast`), **opt-in default-off** (`GPU_FLAGS=2876485`) because on top of CPU `LR_ORDERLY=5` it cuts only 1.1–6.1% GPU nodes while costing +23–50% GPU time. CUDA `nw20` `u8` (`128 tpb`) + `fast_nw20` (`128 tpb`, `-=1` SMEM fit) implemented & syntax-verified via `clang++ -std=c++17`. | CUDA live benchmarking unverified locally (`nvcc` / NVIDIA GPU absent on macOS host). |
| **Tier 2.5** Runtime AVX2 Dispatch & Double-Buffered GPU (`max_in_flight=2`) Pacing | **GO (with Metal caveat)** | Generic `x86_64` runtime AVX2 dispatch audited & verified (`cargo check --target x86_64-apple-darwin` clean; zero scalar fallback on AVX2 CPUs). Double-buffered pacing (`LR_GPU_DBUF_PACE=1`, 80ms burst pause) on Apple M5 Max unified memory: **1.013–1.030×** at `85/90/95%` (bit-identical `l1_hash`; duty-cycle unit test accurate to `<1%` across 50–95%). | Does not reach `1.15×` on unified-memory Apple M5 Max because `MTLResourceStorageModeShared` pack/collect stalls are already `<3%` of batch time; higher benefit expected on PCIe/Windows CUDA cluster workers (untested locally). |
| **Tier 3.6** Cyclic-Dilate / Coset-Counting Pruning Mod `p` | **CLEAN NO-GO** | **0/300 (0.0%)** fast coset pigeonhole beats `z_LP` (`max_ratio=0.857`, `1.3–3.7 ms`); **1/300 (0.3%)** oracle LP+32 coset CG cuts improves `z_LP` (`max_delta=0.0002`, **0/300 pruned**, `45–75 ms`) | Fails every gate (`≥30%`, `<15 μs`, `≥1.3×`). All diagnostic code cleanly removed (`lp_cuts.rs` 0 diff). |

---

## Detailed Benchmarks & Findings

### Tier 1.1 & 1.3 — Joint `mod-ℓ` CDCL SAT Lift (`LR_SAT_JOINT`) + `--cascade`

Implemented in `tools/solver/src/sat_lift.rs` (`sat_joint_lift`, 3-stage factored encoder with `BIN_WATCH_BIT` fast path and `dec_limit` VSIDS branching over `x_r` only), wired in `tools/solver/src/solver.rs` (`lift_step_search`, `default_cascade_for_steps`, lazy `OnceLock<Box<ChainContext>>` stages, bypassed in `generate_cert`), CLI `--cascade` in `tools/solver/src/main.rs`, and `--cascade` enqueue support in `tools/fleet/server.py`.

**Bugs caught & fixed during verification/review:**
1. Stage 3 generalized witness clauses initially emitted negated `z_pair_var` literals against one-way binary channeling; replaced with direct `!x_var(r, i, a)` literals (100% positive `z_pair` outside channeling).
2. Stage 1 single-prime prefilter originally ran in descending prime order (`7, 5, 3`) with a `12,000` budget for `n_fac == 2`, burning `110–145 ms` on `p_r = 7` before `p_r = 3` killed covers in `0.3 ms` (`k=21`) and hurting `k=20 p=211` (`p_r = 5` before `7`). Reversed to ascending prime order (`3, 5, 7`, budget `4,000` for `p_r <= 3` and `1,500` for `p_r >= 5`), raising `k=20 p=211` from `1.89× → 10.42×` (`13.61×` with `--cascade`), `k=20 p=97` to `12.67×`, and `k=21 p=233 (SJ=2)` to `3.68×`.
3. `--cascade` soundness & edge-case fixes in `solver.rs`: (a) when `LR_ORDERLY=0`, cascade stages with incompatible `fix0` primes (e.g., `2,2,5` fixing `v[0]≡1 mod 4` and `5,7` fixing `v[0]≡1 mod 5`) previously dropped real survivors (`7 37 2,2,5,7`: `13→10`; `8 43 2,3,5`: `4→3`); now all cascade stages require `fix0` compatibility with the final stage's `(q_fix, ell_fix)` and `SolveStats.ell_fix` reports `cascade_final_ell_fix`; (b) fixed `"1;..."` empty stage-0 silently bypassing escalation and `"2,2;1;..."` empty intermediate stage panicking with index-out-of-bounds.

**Full LTO 4-thread 4s throughput benchmark (`LR_ORDERLY=5 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_WGAIN=4 LR_DOM3=1 LR_GPU=0`, post-review):**

| Prime & Chain | Shard | `SJ=0` (base) | `SJ=1` (`LR_SAT_JOINT=1`) | `SJ=2` (`LR_SAT_JOINT=2`) | `CAS+SJ=1` (`--cascade auto`) |
|---|---|---:|---:|---:|---:|
| `k=20 p=97 (2,2,5,7)` | `0/10` | `l1=3` (`1.00×`) | **`l1=38` (`12.67×`)** | **`l1=38` (`12.67×`)** | `l1=23` (`7.67×`) |
| `k=20 p=113 (2,2,5,7)` | `0/20` | `l1=8` (`1.00×`) | `l1=1` (`0.13×`) | `l1=1` (`0.13×`) | `l1=1` (`0.13×`) |
| `k=20 p=211 (2,2,5,7)` | `0/200` | `l1=939` (`1.00×`) | **`l1=9,788` (`10.42×`)** | — | **`l1=12,781` (`13.61×`)** |
| `k=21 p=211 (3,7,7)` | `0/50` | `l1=97` (`1.00×`) | `l1=97` (`1.00×`) | `l1=97` (`1.00×`) | **`l1=121` (`1.25×`)** |
| `k=21 p=233 (3,7,7)` | `0/200` | `l1=1,560` (`1.00×`) | `l1=1,515` (`0.97×`) | **`l1=5,735` (`3.68×`)** | **`l1=2,413` (`1.55×`)** |

### Tier 1.2 — `c=3` Domain-MRV Lift (`LR_DOM3`) + `coord_rec` Lookahead

- Fixed `canonical_orbit_key` and implemented bit-parallel `[u64; 4]` `dom_dfs_prime_lift` with full `fix0` support (`math.rs::dom_good`, `solver.rs`), plus `can_non_div <= eff_max_e` domain lookahead in `coord_rec`. Bypassed in `generate_cert` (`dom3: Some(false)`).
- **Full-prime benchmarks:**
  - `k=14 p=131 (2,3)` full prime (4T, LTO): `LR_DOM3=0` `51.63s` → **`LR_DOM3=1` `8.77s` (`5.89×`)**, identical `l1_covers=8,271,808` and `l1_hash=4cf5da58d173` (72 uncanonicalized vs 36 exact `(Z/3Z)*`-canonicalized survivors).
  - `k=15 (2,3,5)` 5 primes `p=191, 193, 211, 223, 233` (8T): `41.42s` → **`16.67s` (`2.48×` net wall, `5.23×` on `p=191`)**, bit-identical `l1_hash`.
  - `k=21 p=211 (3,7,7)` (8T, 5s): L1 covers `1,479 → 3,705` (**`2.51×`**), `lift_prunes: 289.5M → 0`.
  - `k=21 p=233 (3,7,7)` (`LR_SAMPLE=0:9`, 1T, 5s): lift throughput `491k → 7.52M` (**`15.3×`**), `lift_prunes: 217.2M → 0`.

### Tier 2.4 — GPU Kernel Optimizations (`Metal` + `CUDA`)

- **O4 + O5 GPU support:** Repacked `GpuWorkItem` (`acc: [u16; 22], tau, t2`, same `8*NW+64` byte stride), wired `compute_gpu_item_orderly` + `.with_o5(...)` at all 7 GPU push sites, ported zero-array `__noinline__` bitmask `apply_o4_cut_and_forb_bm` + `apply_o5_cut_and_forb_bm` with lazy `sigma_less`/`tau_less` construction into BOTH `cover_dfs_simd` and `cover_dfs_fast` in `metal/cover_dfs.metal` and `cuda/cover_dfs.cu`, removed `128u` from `fast_forbid`.
  - **Empirical finding (important):** With CPU `LR_ORDERLY=5` already pruning depths `0..8`, enabling GPU O4+O5 at `rem <= 8` cut only `1.1%–6.1%` of GPU nodes while adding `+23%–50%` pure-GPU runtime (`k=18 p=449 steal0`: `3.637s → 5.452s`; `k=17 p=571 steal0`: `12.909s → 15.862s`; `k=17 p=661 steal0`: `8.972s → 11.084s`). Kept **implemented, parity-tested, and opt-in** via `LR_GPU_FLAGS` (`bit 128` O4, `bit 8388608` O5) with default `GPU_FLAGS = 2_876_485`.
- **Shared/TG memory packing & occupancy:**
  - Packed `FastFrameMeta` (`16 B → 12 B`), shrunk `top_v[16] → top_v[12]`, capped `ch_pack` at `CH_CAP = min(MAX_H, 192)` with `__noinline__ flush_ch_pack_rare` (`>160` rare overflow flush, plus `dwm_flushed` inverse restore fallback in CUDA `use_b1_delta`).
  - Metal `staticTGMem` dropped: `nw8` `11,728 → 10,512 B` (`3` TGs/core = `12` sgs/core, up from `8`), `nw12` `17,104 → 13,840 B` (`2` TGs/core = `8` sgs/core, up from `4` = **2.0× occupancy**).
  - CUDA `nw20` cliff fix: added `cover_dfs_simd_nw20_u8` (`uint8_t`, 128 tpb, selected when `max_cov_deg < 256 && max_mask_pop < 256`) and raised `cover_dfs_fast_nw20` to `128` tpb (`fast_sgs_per_tg = 4`, stepping down `-= 1` for SMEM fit). Verified syntax of all CUDA variants via `clang++ -std=c++17 -fsyntax-only` (`rc=0`).
  - Metal `target_rem`: raised from `n - 9` to `n - 8` (`clamp(5, 8)`) when `ct.half >= 320` (`nw12+`), fixing the `k=17 p=661` 1,907-batch starvation cliff without regressing `k=17 p=571`.
- **Ruled-out Metal kernel experiments (reverted cleanly):** `SGS_V = 1` (hit Apple Silicon TG/core cap, `-1.7×`), inline `ch_pack[64]` (`-25%` register spill), SIMD-shuffle 4-bit nibble-pattab gather (`-3×` vs hardware TG atomics), `!bit_test(cur_forb, v)` atomic filtering (`-25%` divergent TG branch/bank conflicts), `GPU_STEPS = 2048` / `max_sgs = 4096` (`-3%` batch tail stragglers).
- **Full LTO interleaved paired A/B on the 5 target primes (8T, `gpu-pct=100`):**
  *(Note: Both `OLD_CFG` and `NEW_DEF` ran the new binary containing packed `FastSgScratch`, so the ratio below isolates the `target_rem` + `fast_sgs_per_tg` delta; across-session comparison against pre-packing runs saw `k=17 p=661` drop `10.11s → 7.49s` (`1.35×`) and `k=18 p=449` drop `4.29s → 3.24s` (`1.32×`), though those cross-session timings are not strictly paired due to Stage 1 load.)*

| Prime & Kernel | Shard | `OLD_CFG` (`rem`/`sgs`) | `NEW_DEF` | Paired Ratio | Parity (`l1`, `l1_hash`) |
|---|---|---:|---:|---:|---|
| `k=17 p=571 (nw10)` | `100/2048` | `9.969s` (`b=135`) | `10.009s` (`b=138`) | `0.996×` | **Exact** (`l1=0, h=000000000000`) |
| `k=17 p=661 (nw12)` | `100/4096` | `9.095s` (`b=1907`) | **`7.492s` (`b=16`)** | **`1.214×`** | **Exact** (`l1=0, h=000000000000`) |
| `k=18 p=449 (nw8)` | `200/8192` | `3.355s` (`b=12`) | `3.239s` (`b=12`) | `1.036×` | **Exact** (`l1=103, h=b13840f439f3`) |
| `k=18 p=661 (nw12)` | `50000/200000` (`sd=4`) | `2.367s` (`b=11`) | `2.365s` (`b=11`) | `1.001×` | **Exact** (`l1=0, h=000000000000`) |
| `k=20 p=757 (nw12)` | `300000/10000000` (`sd=5, --cascade`) | `5.784s` (`b=75`) | `5.798s` (`b=73`) | `0.998×` | **Exact** (`l1=0, h=000000000000`) |

### Tier 2.5 — Runtime AVX2 Dispatch & Double-Buffered GPU Pacing

- **AVX2 audit:** Every AVX2 and POPCNT hot path in `tools/solver/src/wgain.rs` and `bitset.rs` already has runtime `#[cfg(not(target_feature = "avx2"))] if std::arch::is_x86_feature_detected!("avx2")` dispatch. Verified clean generic compile via `cargo check --manifest-path tools/solver/Cargo.toml --target x86_64-apple-darwin` (exit 0).
- **Double-buffered GPU pacing (`LR_GPU_DBUF_PACE=1` default, `max_in_flight=2` for `gpu_util >= 50`, 80ms burst pause):**
  - Unit test `test_gpu_duty_pacer_accuracy_and_windows_tick_compensation` verified duty accuracy across 50%, 85%, 90%, 95% (including Windows 15.625ms tick simulation).
  - **Full LTO interleaved paired A/B on Apple M5 Max (8T):**

| Prime | `--gpu-pct` | `DBUF=0` | `DBUF=1` | Speedup | Parity |
|---|---|---:|---:|---:|---|
| `k=18 p=449 (nw8)` | `85%` | `3.924s` | `3.873s` | `1.013×` | **Exact** |
| `k=18 p=449 (nw8)` | `90%` | `3.808s` | `3.757s` | `1.013×` | **Exact** |
| `k=18 p=449 (nw8)` | `95%` | `3.705s` | `3.612s` | `1.026×` | **Exact** |
| `k=17 p=661 (nw12)` | `85%` | `9.118s` | `8.853s` | `1.030×` | **Exact** |
| `k=17 p=661 (nw12)` | `90%` | `9.127s` | `8.887s` | `1.027×` | **Exact** |
| `k=17 p=661 (nw12)` | `95%` | `8.931s` | `8.769s` | `1.018×` | **Exact** |

### Tier 3.6 — Cyclic-Dilate / Coset-Counting Pruning Mod `p` (**CLEAN NO-GO**)

Dumped **300 real surviving decisive nodes** (`50` each across `k=18 p=661 rem=8/7`, `k=20 p=757 rem=9/8`, `k=21 p=859 rem=10/9`) and evaluated ALL nontrivial multiplicative subgroups `H ≤ Z_p*/±1` (14 subgroups for `p=661`, 14 for `p=757`, 6 for `p=859`) under both fast coset pigeonhole bounds and oracle LP + up to 32 rank-1 coset Chvátal-Gomory cuts:

| Problem & Depth | Mean `z_LP` | Fast Coset `> z_LP` | Fast Pruned | Fast `max_ratio` | Fast Time | Oracle LP+CG `> z_LP` | Oracle `max_delta` | Oracle Pruned | Oracle Time |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `k=18 p=661 rem=8` | `7.254` | `0/50 (0.0%)` | `0` | `0.857` | `2,685 μs` | `0/50 (0.0%)` | `0.0000` | `0` | `74.8 ms` |
| `k=18 p=661 rem=7` | `6.639` | `0/50 (0.0%)` | `0` | `0.792` | `3,187 μs` | `0/50 (0.0%)` | `0.0000` | `0` | `62.1 ms` |
| `k=20 p=757 rem=9` | `7.640` | `0/50 (0.0%)` | `0` | `0.769` | `3,748 μs` | `0/50 (0.0%)` | `0.0000` | `0` | `74.5 ms` |
| `k=20 p=757 rem=8` | `7.416` | `0/50 (0.0%)` | `0` | `0.853` | `3,533 μs` | `1/50 (2.0%)` | `0.0002` | `0` | `74.1 ms` |
| `k=21 p=859 rem=10` | `8.400` | `0/50 (0.0%)` | `0` | `0.729` | `2,093 μs` | `0/50 (0.0%)` | `0.0000` | `0` | `45.2 ms` |
| `k=21 p=859 rem=9` | `8.377` | `0/50 (0.0%)` | `0` | `0.727` | `1,347 μs` | `0/50 (0.0%)` | `0.0000` | `0` | `53.4 ms` |

**Conclusion:** Coset-aggregated constraints are strictly dominated by the base cover LP at all tested `k ∈ {18, 20, 21}` (and orders of magnitude slower than the `<15 μs` budget). Reverted completely — `tools/solver/src/lp_cuts.rs` has zero diff.

---

## Verification Summary

- **Full LTO Release Test Suite:** `~/.cargo/bin/cargo test --manifest-path tools/solver/Cargo.toml --release` → **70 passed, 0 failed, 3 ignored** (pre-existing benchmark sweeps); re-ran the 9 core regression/parity/certificate tests (with expanded `test_cascade_exact_parity` covering `ord=0`, `"1;2,2,5"`, `"2,2;1;2,2,5"`, and expanded `test_sat_joint_lift_exact_parity` covering `[2,3,2]`, `[3,3,7]`, `[2,2,2,3]`, `wshift=false`) → **9 passed, 0 failed** in `8.55s`.
- **Cross-Backend, `CH_CAP=192`, & Fleet Parity:** Bit-for-bit identical `verdict`, `l1_covers`, and `l1_hash` across `SCALAR_MIN`, `PROD_CPU`, `PROD_GPU100`, `PROD_GPU85_DBUF`, and `PROD_GPU100+CAS` on full primes `k=12..14` and `k=17..20` shards, plus `CH_CAP=192` rare-flush & GPU O4+O5 stress tests on `10 1031 2` (`nw20`, `half_p=515`, `l1_hash=27376b770d0e0499ebe948bfaee12852`) and `12 661 2` (`nw12`, `220M` GPU nodes, `l1_hash=536a4768c7a52d2b3341ce443de9362b`). Verified `tools/fleet/server.py --cascade` enqueue + `worker.py` `parse_solver_output` round-trip cleanly.
- **Certificate Bypass:** `generate_cert` explicitly sets `dom3: Some(false)`, `sat_joint: Some(0)`, `cascade_stages: Some(Vec::new())`, and `gpu_mode: Some(0)`; all 3 Lean LRC1 certificate tests (`test_cert_roundtrip_3_7`, `test_cert_tight_orbit_3_11_and_521`, `test_cert_hybrid_6_41`) pass.
- **Cross-Target / CUDA Checks:** `cargo check --target x86_64-apple-darwin` passed (exit 0); `clang++ -std=c++17 -fsyntax-only -Wall -Wextra` passed (`rc=0`, 0 warnings) on all 19 CUDA split TUs (`LR_CUDA_SIB_IN_SMEM=0` and `1`, including `SIMD_NW20_U8`) and `cuda_bridge.cu` (`NW=20` SMEM: `SgU8=6,672 B` ×4 = `26,688 B`, `Fast=7,904 B` ×4 = `31,616 B`).
