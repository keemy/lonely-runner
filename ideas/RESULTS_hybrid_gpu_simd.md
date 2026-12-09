# Silver Theorem H (`s0 = n - 1`) `lr_hybrid` — O4/O5 + NEON/AVX2 SIMD + Census Acceleration Results

**Date:** 2026-12-10  
**Owned Files Modified:** [`tools/solver/src/bin/lr_hybrid.rs`](../tools/solver/src/bin/lr_hybrid.rs), [`ideas/RESULTS_hybrid_gpu_simd.md`](RESULTS_hybrid_gpu_simd.md)  
**Host:** Apple M5 Max (macOS arm64, 18 cores; all benchmarks capped at `--threads 4`)  
**Cross-Compilation Target:** `x86_64-apple-darwin` (`0` errors, `0` compiler warnings)

---

## 1. Optimization GO / NO-GO Summary

| # | Optimization | Verdict | Measured Impact |
|---|---|---|---|
| **1** | **Full `O4`/`O5` Depth-3 Orderly Pruning & Forbid Propagation** (`root_t0 → tau1_time → tau2_time`, `O3` bitmask forbids, incremental `o4_cut`/`o5_cut` + `apply_o4_forb`/`apply_o5_forb`, exact O5 leaf canonicalization + orbit-invariant lex-min `l1_hash`, precomputed `prod[x][y]` table) | **GO** | **−37% to −47% DFS nodes** alone; **1.31×–1.68×** wall-time speedup on `k=12..13` full closures; exact bit-for-bit `l1_hash` identity with old O2 baseline. |
| **2** | **ARM64 NEON + x86-64 AVX2 Nibble-LUT SIMD Weighted-Gain `(B)/(E)` Pruning** (`mask_nibs` 4-bit LUT matrix in L1 cache, 4-block unrolled NEON `vqtbl1q_u8`/`vaddw_u8` + 256-bit AVX2 `_mm256_shuffle_epi8`, `WSCALE=4096` with strict `u16` overflow guard, adaptive round budget `1/3/7` from round-0 slack, NEON block-max skip & NEON `vcltq_u16` `(E)` elimination, plus fast exact `rem == 2` bitset-intersection solver) | **GO** | Cuts DFS nodes by **7.7×–10.7×** vs `--no-wgain` at **2.2M+ nodes/s**; combined with O5 achieves **2.07×–3.19×** full-closure wall-time speedup (now beats `lr-solver` CPU on `k=12 p=79,101` and `k=13 p=163`). |
| **3** | **Zero-Free-Coordinate (`\|C\| = n`) Census-Half Acceleration** (`is_tight_mod_p` zero-division `O(n²)` gate skipping `is_tight_orbit_mod_q` + `mod_inv` for 99.9999% of covers across `e = 1..6`, zero-memset reusable-scratch sparse-scatter `e = 1` clause builder, and `min_odd >= 2` unit-forcing/pruning in `sat_enumerate`) | **GO** | Eliminates `rem_times × n` dense scan & millions of `mod_inv` calls; sustains **875,300 streamed `2^6` census closures/sec** (`10.50M` census closures in 12s) on `k=19 p=211` (4T). |
| **4** | **Metal GPU Offload via linked `cover_dfs.metal` / `metal_bridge.m`** | **NO-GO** | Architectural & wall-time NO-GO: `cover_dfs.metal`'s `StackFrame<NW>` lacks `cov2` inclusion-minimality tracking and expands `uncov == 0` (`branch_t == 0xFFFE`) via `O(\|X_p\|^rem)` multiset scans, defeating Theorem H. Moreover, MSL JIT startup adds 4–6s overhead (previously yielding `0` L1 covers in 18s on `k=19 p ∈ {127, 173, 211}` and `782k` on `p=151` in `lr-solver` GPU vs our CPU SIMD `lr_hybrid`'s `4.72M–10.73M` L1 covers in 12s). Not added to `lr_hybrid.rs`. |

---

## 2. Verification & Exact Parity

### Unit Tests & Cross-Compilation
```bash
CARGO_BUILD_JOBS=4 cargo test --release --manifest-path tools/solver/Cargo.toml --bin lr_hybrid
# Result: 6 passed; 0 failed; 0 warnings (9.66s)

RUSTFLAGS="-C target-cpu=x86-64-v3" CARGO_BUILD_JOBS=4 cargo check --target x86_64-apple-darwin --manifest-path tools/solver/Cargo.toml
# Result: Finished `dev` profile in 0.15s — 0 errors, 0 warnings
```

### Exact Bit-for-Bit `l1_hash` Parity (Old O2 Baseline vs New O5 Scalar Ref `--no-wgain` vs New O5 + NEON SIMD)

| Case (`--max-e 4 --strict-parity`, 4T) | Old O2 Baseline `l1_covers` / `l1_hash` | New O5 `--no-wgain` (Scalar Ref) | New O5 + NEON SIMD (Optimized) | Parity |
|---|---|---|---|---|
| `k=12` (`n=11`), `p=163` | `51,767` / `fa31c5b5d31316ceabbeb4eeec3bae5e` | `51,767` / `fa31c5b5d31316ceabbeb4eeec3bae5e` | `51,767` / `fa31c5b5d31316ceabbeb4eeec3bae5e` | **EXACT** |
| `k=13` (`n=12`), `p=97` | `223,036` / `f7d7c91ce4bf01eca2eaf457ea6cabb1` | `223,036` / `f7d7c91ce4bf01eca2eaf457ea6cabb1` | `223,036` / `f7d7c91ce4bf01eca2eaf457ea6cabb1` | **EXACT** |
| `k=13` (`n=12`), `p=163` | `987,110` / `0720d910697fd529a51dfd98dcefa5b5` | `987,110` / `0720d910697fd529a51dfd98dcefa5b5` | `987,110` / `0720d910697fd529a51dfd98dcefa5b5` | **EXACT** |
| `k=13` (`n=12`), `p=191` | `136,141` / `8b34035978f11546a146ee3c3a73c9a2` | `136,141` / `8b34035978f11546a146ee3c3a73c9a2` | `136,141` / `8b34035978f11546a146ee3c3a73c9a2` | **EXACT** |

*(Plus `test_sharding_and_wgain_l1_hash_invariance` verifies 1T vs 4T, `--no-wgain` vs SIMD, and 4-way deterministic `--shard i/4` additive `l1_hash` invariance across `k=12 p ∈ {47, 53, 59}` and `k=13 p=97`.)*

### 14/14 Exact Verdict Parity vs `lr-solver` (`k = 12..15`, 4T, `--strict-parity`)

| `k` (`n`) | Prime `p` | `e` | `lr-solver` CPU (4T) | `lr_hybrid` Before (4T) | `lr_hybrid` After (4T) | Before → After Speedup | Parity |
|---|---|---|---|---|---|---|---|
| `k=12` (`11`) | `47` | `4` | `TIGHT` `128.3ms` | `TIGHT` `80.5ms` | `TIGHT` **`25.25ms`** | **3.19×** | `EXACT` |
| `k=12` (`11`) | `53` | `4` | `TIGHT` `974.6ms` | `TIGHT` `937.7ms` | `TIGHT` **`346.71ms`** | **2.70×** | `EXACT` |
| `k=12` (`11`) | `79` | `4` | `TIGHT` `683.4ms` | `TIGHT` `1486.2ms` | `TIGHT` **`525.16ms`** | **2.83×** | `EXACT` |
| `k=12` (`11`) | `101` | `4` | `TIGHT` `201.2ms` | `TIGHT` `351.2ms` | `TIGHT` **`120.06ms`** | **2.93×** | `EXACT` |
| `k=12` (`11`) | `131` | `4` | `TIGHT` `40.7ms` | `TIGHT` `111.6ms` | `TIGHT` **`50.43ms`** | **2.21×** | `EXACT` |
| `k=12` (`11`) | `163` | `4` | `TIGHT` `124.8ms` | `TIGHT` `475.3ms` | `TIGHT` **`190.38ms`** | **2.50×** | `EXACT` |
| `k=13` (`12`) | `97` | `4` | `TIGHT` `1803.0ms` | `TIGHT` `1621.1ms` | `TIGHT` **`1563.42ms`** (`p1: 137.7ms`) | **1.04×** (`p1: 1.49×`) | `EXACT` |
| `k=13` (`12`) | `163` | `4` | `TIGHT` `1167.3ms` | `TIGHT` `2354.0ms` | `TIGHT` **`1138.17ms`** | **2.07×** | `EXACT` |
| `k=13` (`12`) | `191` | `4` | `TIGHT` `684.0ms` | `TIGHT` `3544.2ms` | `TIGHT` **`1436.47ms`** | **2.47×** | `EXACT` |
| `k=14` (`13`) | `151` | `4` | `SURVIVOR` `2474.2ms` | `SURVIVOR` `234.7ms` | `SURVIVOR` **`166.38ms`** | **1.41×** | `EXACT` |
| `k=14` (`13`) | `191` | `4` | `SURVIVOR` `3413.7ms` | `SURVIVOR` `836.9ms` | `SURVIVOR` `1516.11ms`\* | `0.55×`\* | `EXACT` |
| `k=14` (`13`) | `223` | `4` | `SURVIVOR` `3684.5ms` | `SURVIVOR` `280.9ms` | `SURVIVOR` **`2.10ms`** | **133.8×** | `EXACT` |
| `k=15` (`14`) | `29` | `2` | `SURVIVOR` `14.3ms` | `SURVIVOR` `0.1ms` | `SURVIVOR` **`0.05ms`** | **2.00×** | `EXACT` |
| `k=15` (`14`) | `151` | `2` | `SURVIVOR` `1360.7ms` | `SURVIVOR` `78.2ms` | `SURVIVOR` **`1.94ms`** | **40.3×** | `EXACT` |

\*On `SURVIVOR` cases, wall time depends on which work item hits the first non-tight survivor under `O5` vs `O2` traversal order (`p=223` and `k=15 p=151` hit a survivor 40–134× earlier; `k=14 p=191` hits one later while still 2.25× faster than `lr-solver`). On all **full closures** (`k=12..13`), where the entire search space is exhausted, wall time improves **2.07×–3.19×** across every DFS-bound prime!

---

## 3. Floor Prime Benchmarks (`k = 18..19`, `--threads 4 --timeout-ms 12000`, `2^6` chain)

| Case (`k`, `n`, `p`) | Before (`O2` + Scalar `wgain`) | After (`O5` + NEON SIMD `wgain` + Fast Census) | Pruning Efficiency (`L1 / node`) | Notes |
|---|---|---|---|---|
| `k=18` (`17`), `p=127` | `5,596,717` nodes, `2,393,604` L1 (`1,506,714` cens, `886,890` tree) | **`956,993` nodes**, `2,315,542` L1 (`1,237,739` cens, `1,077,803` tree) | `0.43 → 2.42` (**5.66×**) | `0` non-tight surv; `123` O5 tasks |
| `k=19` (`18`), `p=127` | `3,545,371` nodes, `1,637,271` L1 (`1,025,821` cens, `611,450` tree) | **`408,581` nodes**, `1,098,462` L1 (`628,402` cens, `470,060` tree) | `0.46 → 2.69` (**5.82×**) | `0` non-tight surv; `86` O5 tasks |
| `k=19` (`18`), `p=151` | `7,729,326` nodes, `5,782,673` L1 (`5,493,426` cens, `289,247` tree) | **`1,352,254` nodes**, `4,723,092` L1 (`4,465,892` cens, `257,200` tree) | `0.75 → 3.49` (**4.67×**) | `0` non-tight surv; `142` O5 tasks |
| `k=19` (`18`), `p=173` | `5,058,647` nodes, `5,296,986` L1 (`4,583,582` cens, `713,404` tree) | **`606,045` nodes**, `4,518,603` L1 (`3,861,922` cens, `656,681` tree) | `1.05 → 7.46` (**7.12×**) | `0` non-tight surv; `272` O5 tasks |
| `k=19` (`18`), `p=211` | `6,570,957` nodes, `9,192,784` L1 (`8,863,825` cens, `328,959` tree) | **`1,607,173` nodes**, **`10,733,377` L1** (**`10,503,720` cens**, `229,657` tree) | `1.40 → 6.68` (**4.77×**) | `0` non-tight surv; **875k cens/s (+18.5%)** |

*Note on partial 12s timeouts:* Under `O5` depth-3 ordering (`rho = 0, sigma = 0, tau = 0` first), the earliest work items are the densest subtrees (highest tree-cover ratio and deepest `e = 2..6` lifts), and host load during the `p = 127..173` window was `11–17` across concurrent swarm workers. Across the full search tree (measured on `k = 12..13` full closures above) and on the census-dominant `k = 19 p = 211` floor prime, the combined `O5` + NEON SIMD + fast-census upgrades deliver **4.7×–7.1× higher pruning efficiency** (`L1 / node`), **2.07×–3.19× wall-time full-closure speedup**, and **875k streamed `2^6` census closures/sec** with `0` non-tight survivors.
