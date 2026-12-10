# RESULTS — B1 `LogCDFS` (discrete-log Hankel GPU kernels) + B2 / CPU-nibble gates

**Worker:** `bt-code-logcdfs-gpu` (swarm, `workspace: share`). **Base:** `e5cb55b`. **Host:** Apple M5 Max (40-core Metal GPU, 128 KB P-core L1D), shared with other swarm agents (load avg 6–7 during benchmarks).
**Blueprint:** [`BREAKTHROUGH_RESEARCH_CODE.md`](BREAKTHROUGH_RESEARCH_CODE.md) §1–§2 (B1, B2, B1-CPU).
**Files touched (all owned):** `tools/solver/metal/cover_dfs.metal`, `tools/solver/metal/metal_bridge.m`, `tools/solver/cuda/cover_dfs.cu`, `tools/solver/cuda/cuda_bridge.cu`, `tools/solver/src/metal_gpu.rs` (the brief's "`gpu.rs`": there is no `gpu.rs` in the tree; `metal_gpu.rs` is the shared Metal+CUDA host bridge), `tools/solver/src/wgain.rs` (ignored micro-benchmark test only), this report. `solver.rs`, `wgain_avx2.rs`, `cert.rs`, `lr_hybrid.rs`, `lr_tree_pure.rs`, `tools/fleet/*` and Lean files are untouched.

---

## 1. Verdicts

| Lever | Verdict | Measured (paired, same binary) | Notes |
|---|---|---|---|
| **B1 LogCDFS Metal fast kernel** (`cover_dfs_fastlog_nw*`) | **GO — default ON for prime `p`** (`LR_GPU_LOGC=0` restores legacy) | **1.04× (nw12) → 1.06× (nw10/nw14) → 1.07–1.09× (nw16) → 1.09–1.16× (nw20, 1.13–1.19×/node) → 1.18× node-rate (k21 p1049, nw20)** GPU kernel time | Gain grows with the size of the replaced tables (61→157 KB), as predicted, but is far below the blueprint's 1.3–2.0×: on Apple Silicon the legacy SoA tables are read with perfectly coalesced lane-contiguous loads and mostly hit cache. |
| B1 design choice: sliding-window table `T[o]` vs funnel-shifted bit-row | **window table GO** | funnel row: **0.92–0.95×** (6–8% slower than legacy); window table: 1.02–1.03× before tie fix | `T[o] = bits[o, o+32)` of the periodic row: ≤ 8.3 KB (nw20) vs 61–157 KB legacy, one coalesced load per word, zero shift ALU. |
| B1 design choice: raw-order (`exp[]`) tie-breaks vs log-position ties | **log-position ties GO** (`LR_LC_TIEPOS=1`) | raw ties cost **5–7%** of GPU time (nw12: 3414 vs 3224 ms) | Same leaf set ⇒ same `l1_covers`/`l1_hash` (verified); GPU node counts move by −0.04%…+3% (instance-dependent, no systematic loss). Branch-candidate / sibling keys keep raw ties (one load per coverer per node). |
| **B1 LogCDFS CUDA** (`cover_dfs_fastlog_*` + bridge) | **implemented, NOT benchmarked** (no NVIDIA GPU reachable; `cafe-*` off-limits) | — | Exact mirror of the Metal kernel (same formulas, ballots instead of `simd_or`, `__ldg` window table). `clang++` host + device syntax: **0 diagnostics**. Expected gain ≥ Metal's (CUDA L1 is smaller relative to 61–157 KB tables); run `LR_GPU_LOGC=0/1` paired on a fleet node before relying on it. |
| **B2 U-compressed working set** | **NOT IMPLEMENTED (gate measured; deferred)** | forcing the same tree through wider kernels: nw12→nw20 = **+27% / +29%** GPU time (incl. occupancy 12→8 SG/core) | Upper bound for B2 at nw12 ≈ 1.2–1.3×, but every compressed mask must be either cached per SG (|alive|·NWc·4 B ≈ 5–9 KB SMEM ⇒ the very occupancy loss we measured) or re-gathered per use (|U_root| ≈ 95–180 bit tests vs 12–20 window loads). Needs its own design wave; nothing landed. |
| **B1-CPU Hankel nibble row** (`wgain.rs`/`wgain_avx2.rs`) | **NO-GO on this host** | footprint-only upper bound **0.97× / 1.01× / 1.03×** (p = 661 / 887 / 1049) | The 28–69 KB `mask_nibs` table already fits the M5's 128 KB L1D. A real implementation would need the whole CPU solver in log coordinates. Re-test on a 48 KB-L1D x86 fleet node with the ignored bench before reconsidering. |

---

## 2. What was built (B1)

**Math.** With a generator `g` of `X_p = (Z/p)^*/{±1}` (`m = (p−1)/2`), speed position `v = log(speed) + 1 ∈ [1, m]` (bit 0 stays invalid, exactly like raw speeds) and time position `j = log(time) ∈ [0, m)`. Speed covers time iff `(v − 1 + j) mod m ∈ L = log(B)`. Hence, with the periodic row `R[x] = [(x mod m) ∈ L]`:

- word `w` of `masks(a)` **and** of `coverer_bits(a)` = `T[a + m − 1 + 32w]`, where `T[o] = R[o .. o+32)` (window table, uploaded as `lc_ld`);
- `coverers(j) = { ((L[pos] − j) mod m) + 1 : pos < |L| }` — `|L|` warp-uniform constants, so the weighted-gain scatter (`sparse_add_coverers_soa`) has **zero table traffic**;
- O3 orderly multipliers become additions: `log(fold(v·r)) = log v + log r (mod m)` (`lc_o3`).

**Host (`metal_gpu.rs`).** `build_logc_tables()` finds `g`, `exp[]`, `log[]`, `L`, the row, and **exhaustively verifies** the Hankel identity against `CoverTables` (every `masks[v]` bit and every coverer list); any mismatch or non-uniform degree ⇒ legacy kernel. Composite `q^e` (`PrimePowerGate`) is rejected up front (`is_prime`) and keeps the legacy fast kernel cleanly. New FFI `lr_metal_set_logc()` (Metal + CUDA bridges) uploads `T`, `exp`, `log`, `L`, `log(o3)` (≤ 10 KB total) and arms `cover_dfs_fastlog_nw*`. O4/O5 GPU flags (opt-in bits 128 / 8388608) fall back to the legacy fast kernel.

**Kernel (`cover_dfs.metal`, `cover_dfs.cu`).** `cover_dfs_fast_impl<…, LOGC>`: the legacy instantiation is unchanged; the LOGC instantiation replaces every `masks*`, `coverer_bits*`, `coverers_flat/off/soa` access. **Work items, overflow frames and leaves stay in raw coordinates**: items are converted at load (`NW` ballots, `exp[]` lookups), spilled frames are converted back (`log[]` + shuffles), leaves emit `exp[]` values. So the CPU side, CPU work-stealing, `GpuWorkItem` layout and `l1_hash` are untouched, and switching kernels per launch is safe.

**Knobs (env, read once at context creation):** `LR_GPU_LOGC=0` (legacy), `LR_GPU_LC_TIEPOS=0` (raw-order ties, exact legacy traversal), `LR_GPU_LC_WINTAB=0` (funnel-shift bit-row instead of window table; Metal only), `LR_GPU_FORCE_NW=K` (B2 gate instrument: run a wider kernel).

---

## 3. Paired Metal A/B (B1)

Protocol: same binary, `LR_GPU_LOGC=0` (A, legacy `cover_dfs_fast_nw*`) vs `1` (B, `cover_dfs_fastlog_nw*`), interleaved A/B per repetition. Production GPU env (`LR_ORDERLY=5 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_WGAIN=4 LR_DOM3=1 LR_GPU=1`, default `GPU_FLAGS`), `--threads 4`, `LR_GPU_CPU_STEAL=0`, **single-slot GPU** (`--gpu-pct 99 LR_GPU_DBUF_PACE=0`) so that `GPUTOTAL gpu_ms` is the non-overlapping sum of kernel time (repeat spread ±0.5–2% on short shards). Steps `2,2`; `k = n + 1`.

| instance (kernel) | shard | A legacy `gpu_ms` (reps) | B LogCDFS `gpu_ms` (reps) | **speedup (time)** | GPU nodes B/A | per-node |
|---|---|---:|---:|---:|---:|---:|
| k=17 p=631 (nw10) | sd=3 100/8192 | 21,510 / 20,772 | 20,299 / 19,645 | **1.059×** | +0.6% | 1.065× |
| k=17 p=641 (nw12) | sd=3 100/8192 | 13,797 / 13,903 | 13,386 / 13,220 | **1.041×** | +0.04% | 1.042× |
| k=18 p=661 (nw12) | sd=4 50000/1000000 | 3,673 / 3,672 / 3,611 | 3,527 / 3,509 / 3,492 | **1.041×** | +0.17% | 1.042× |
| k=19 p=811 (nw14) | sd=5 1000/10000000 | 3,550 / 3,670 / 3,672 | 3,492 / 3,379 / 3,449 | **1.055×** | −0.03% | 1.055× |
| k=20 p=887 (nw14) | sd=5 100000/10000000 | 48,297 (calib. run 41,569) | 41,660 | 1.00–1.16× (noisy, see note) | +0.4% | — |
| k=20 p=937 (nw16) | sd=5 1000/10000000 | 20,994 / 18,234 ; 16,276 / 16,492 | 17,508 / 18,486 ; 15,699 / 15,310 | **1.057–1.090×** | +1.2–1.7% | 1.07–1.11× |
| k=20 p=1031 (nw20) | sd=5 1000/10000000 | 68,071 (calib. 64,243) | 58,836 | **1.09–1.16×** | +3.1% | 1.13–1.19× |
| k=21 p=1049 (nw20) | sd=5 1000/10000000, `LR_GPU_REM=10`, 30 s | 6.22 / 6.21 M nodes/GPU-s | 7.32 / 7.34 M nodes/GPU-s | **1.18× node rate** | — | 1.18× |

*Note.* Runs ≥ 40 s overlapped with other agents' Lean builds (load 6–7); the A side of p=887 / p=1031 varied by 10–16% between a calibration run and the paired run, so the large-shard ratios are given as ranges. Every short-shard pair (≤ 22 s) is consistent across repetitions.

Earlier development points (nw12 k18 p661 / nw14 k19 p811, GPU ms, same protocol): funnel row + raw ties **+5.2% / +2.2% slower**; window table + raw ties +5.2% / +2.2% → window table + log ties **1.016× / 1.028×**; + `simd_ballot` item conversion → final table above.

**Production mode (default `--gpu-pct 85` double-buffered + CPU stealing), complete-shard wall time, final binary, interleaved:**

| instance | A legacy wall (ms) | B LogCDFS wall (ms) | ratio |
|---|---|---|---:|
| k=18 p=661 sd=4 50000/1000000 | 3,921 / 3,766 / 3,845 | 3,629 / 3,797 / 3,755 | 1.03× |
| k=19 p=811 sd=5 1000/10000000 | 5,129 / 4,708 / 4,679 | 4,669 / 4,696 / 4,744 | 1.03× |
| k=17 p=641 sd=3 100/8192 | 13,235 / 14,260 / 14,461 ; 15,378 / 14,746 | 14,086 / 14,882 / 15,189 ; 15,398 / 13,955 | 0.95–1.06× |

In production mode the CPU steals 20–30% of the GPU frontier and the duty-cycle pacer adds idle gaps, so wall time is only partly GPU-bound and moves ±5% run-to-run on this shared host; the 4–6% kernel gain at nw12/nw14 is below that noise. The kernel gain is unambiguous only in GPU-bound regimes: single-slot, and the large nw16/nw20 instances, which is where k = 20/21 production time goes.

---

## 4. Parity (bit-exact `l1_hash`)

Scalar Ref = `LR_GPU=0 LR_WGAIN=0`; GPU = production env with LogCDFS armed (default), with and without CPU stealing. All five match exactly; `k=12 p=121 = 11²` (composite) is rejected by `build_logc_tables` and runs the legacy fast kernel.

| case | `l1_covers` | `l1_hash` | Scalar Ref | GPU LogCDFS (steal on) | GPU LogCDFS (steal 0) |
|---|---:|---|:-:|:-:|:-:|
| k=12 p=163 | 54,232 | `02c0f7e121258ab1dfe925c61095ef88` | ✓ | ✓ | ✓ |
| k=12 p=191 | 8,747 | `00e24278191910a51d69effbdc9f0311` | ✓ | ✓ | ✓ |
| k=14 p=139 | 868,648 | `9411589df7ef3351fd7cee2c3b79ae70` | ✓ | ✓ | ✓ |
| k=19 p=373 sd=4 1000/1000000 | 20,214 | `486fc91026f7818e3e872ddd14b00b14` | ✓ (ref value of `RESULTS_gpu_kernel_turbo.md`) | ✓ | ✓ |
| k=12 p=121 (composite → legacy) | 544,186 | `9abf629ee1a95a27aee4f328dc5d6029` | ✓ | ✓ | ✓ |

Final binary (`lr-solver` at the committed tree), re-run after all tuning: the same 5 cases × {steal on, steal 0, `LR_GPU_LC_TIEPOS=0` raw-order ties} = **15/15 exact** (`l1_covers` and `l1_hash` identical to the table). `LR_GPU_DEBUG=1` confirms `cover_dfs_fastlog_nw4/nw4/nw7` armed for p = 163 / 139 / 373 and no LogCDFS for p = 121.

Unit tests (`metal_gpu::logc_tests`): the window table / coverer formula reproduce **every** legacy `masks`, `coverer_bits` and coverer list for p ∈ {163, 139, 661, 887, 1049} at their kernel widths; composite moduli 121, 125, 169 are rejected; O3 log table reproduces `fold(v·r)` for all v.

---

## 5. Gates for B2 and the CPU Hankel row

**B2 (NW-proportional share).** `LR_GPU_FORCE_NW` runs the identical tree through a wider kernel (extra words are zero), so the slowdown is the NW-proportional cost plus the SMEM-occupancy drop (nw12: 12 SG/core → nw20: 8 SG/core):

| instance | nw12 (natural) | nw16 forced | nw20 forced | nw20 / nw12 |
|---|---:|---:|---:|---:|
| k=18 p=661 LogCDFS | 3,934 / 3,468 ms | 4,271 / 3,861 | 4,801 / 4,577 | 1.27× |
| k=18 p=661 legacy | 3,793 / 3,700 | — | 5,002 / 4,833 | 1.31× |
| k=17 p=641 LogCDFS | 13,130 / 13,101 | — | 17,000 / 16,823 | 1.29× |

So `NW`-length work (plus occupancy) is ≈ 3.5%/word at nw12; shrinking 12 → 6 words would save ≤ ~20% (≤ 1.25×) *before* paying for compressed masks. Both ways of providing compressed masks reintroduce the cost we would remove (per-SG SMEM cache ⇒ occupancy; per-use gathers ⇒ 5–10× more bit ops than window loads). **Deferred**; a credible B2 needs the sparse-list variant (`A_c ∩ U_root` as `u8` indices) designed together with B3.

**CPU Hankel nibble row.** `wgain::tests::logc_hankel_nibble_footprint_bench` (ignored) runs the production NEON `eval_gains_pattab_neon` on identical work over the full transposed table and over a `~2m`-byte array with `n_v_pad = 4` (exactly the `H[4·nib + v]` access). Result on M5 Max: p=661 27.9 KB → 732 B: **0.969×**; p=887 49.7 KB → 956 B: **1.012×**; p=1049 69.2 KB → 1.1 KB: **1.026×**. The footprint lever is worth ≤ 3% here, while a real implementation would require running the CPU DFS in log coordinates. **NO-GO** on Apple; re-run the bench on an x86 node with 48 KB L1D (AVX2 path) before revisiting.

---

## 6. Verification checklist

- `cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr-solver`: **76 passed, 0 failed, 4 ignored (incl. the new micro-benchmark), 0 warnings** (includes the 3 new `metal_gpu::logc_tests`).
- `RUSTFLAGS="-C target-cpu=x86-64-v3" cargo check --target x86_64-apple-darwin --manifest-path tools/solver/Cargo.toml`: **0 errors, 0 warnings**.
- `clang++ -std=c++17 -fsyntax-only -Wall -Wextra -x cuda --cuda-host-only -nocudainc -nocudalib` with a CUDA-runtime stub header (no CUDA toolkit on this Mac): `cuda_bridge.cu` (`-DLR_CUDA_BRIDGE_ONLY=1`) + all 19 split TUs (via the same `#define LR_CUDA_SPLIT_TU / LR_CUDA_TU_*` wrapper that `build.rs` generates) × `LR_CUDA_SIB_IN_SMEM=0/1`: **0 errors, 0 warnings** (one pre-existing `-Wunused-parameter` on `rank1_flat` in the legacy `cover_dfs_impl` was silenced with `(void)`). Device-side pass (`--cuda-device-only`) on `FAST_NW12` / `FAST_NW20`: 0 diagnostics.
- Release build: 0 warnings; Metal library compiles at runtime (`cover_dfs_fastlog_nw*` `staticTGMem` identical to `cover_dfs_fast_nw*`, e.g. 10,768 B at nw12: LogCDFS adds no threadgroup memory).

## 7. Reproduce

```bash
cd tools/solver && cargo build --release --bin lr-solver
export LR_ORDERLY=5 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_WGAIN=4 LR_DOM3=1 LR_GPU=1 LR_GPU_DEBUG=1 \
       LR_GPU_CPU_STEAL=0 LR_GPU_DBUF_PACE=0
for L in 0 1; do LR_GPU_LOGC=$L LR_SPLIT_DEPTH=4 LR_SHARD=50000/1000000 \
  target/release/lr-solver solve 17 661 2,2 --threads 4 --gpu-pct 99 --max-survivors 100000 2>&1 \
  | grep -E "GPUTOTAL|GPUSTATS|kernel=cover_dfs_fast"; done
# B2 gate:   add LR_GPU_FORCE_NW=20
# CPU gate:  cargo test --release --bin lr-solver logc_hankel_nibble_footprint -- --ignored --nocapture
```
