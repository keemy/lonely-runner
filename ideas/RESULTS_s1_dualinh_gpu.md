# Phase 1 (`s1-dualinh-gpu-prefix`): Hybrid CPU-Prefix `LR_DUALINH`/`LR_DIFIX` & `LR_GPU_REM` Interaction — Go/No-Go Report

**Date:** 2026-12-11  
**Owned Files Modified / Created:**
- `tools/solver/src/solver.rs`
- `scripts/probe_dualinh_gpu.py`
- `ideas/RESULTS_s1_dualinh_gpu.md`

*(Zero edits to CUDA `.cu` files, Metal `.metal` files, `main.rs`, Lean files, or `tools/fleet/fleet.db`. Live `LRFleetWorker` binaries untouched.)*

---

## 1. Executive Verdict (Two-Part Go / No-Go)

| Lever | Verdict | Measured Real Wall-Clock Impact (8-Prime Track G Suite, `nw12`–`nw16`, `k = 18..21`) | Decision |
|---|---|---|---|
| **A. Hybrid CPU-prefix `LR_DUALINH` + `LR_DIFIX`** (`lp_active` + lazy repair + reduced-cost fixing on `rem >= gpu_rem`, including `LR_DUALINH_GPU_PRE` / `SKIP_WG` / `SEED_WG` / `MIN_REM`) | **STRICT NO-GO** (off by default; kept cleanly env-gated for diagnostics with bug fixes) | **Metal M5 Max (`6T`):** `DI10_g8` **`0.391×`** vs `BASE_g8` (`4/8` timeouts); `DI11_g9` **`0.556×`** vs `GREM9` (`1.80×` slower); `DI11_pre_g9` **`0.363×`** vs `GREM9` (`2.75×` slower).<br>**CUDA `cafe-1` RTX 5060 Ti (`sm_120`, `19T`):** `DI10_g8` **`0.406×`** vs `BASE_g8` (`5/8` timeouts); `DI11_g9` **`0.465×`** vs `GREM9` (`2.15×` slower); `DI11_pre_g9` **`0.294×`** vs `GREM9` (`3.40×` slower). | **DO NOT ENABLE by default.** Never retry CPU-prefix LP/DUALINH above `gpu_rem` on top of `LogCDFS` + GPU `wgain`. |
| **B. Auto `LR_GPU_REM` Ceiling Fix (`clamp(5, 8) → 9` for `k >= 19` CUDA / `k >= 20` Metal) + `hybrid_di_gpu` `gpu_hw=0` & `steal_dualinh_rem` Fixes** | **STRONG GO (KEPT)** | **CUDA `cafe-1` (`sm_120`, `19T`):** **`3.824×` 8-prime geomean** (`3.157×` in interleaved full pass, **`10.04×–14.54×` geomean on `k = 20..21`**; `+2%–15%` on `k = 19`; `0` regressions on `k = 18`).<br>**Metal M5 Max (`6T`):** **`2.120×` 8-prime geomean** (**`4.575×` geomean on `k = 20..21`**; `0` regressions on `k = 18..19`). | **KEEP & SHIP.** Eliminates `92.7%–95.1%` of GPU work items and `1,800–8,000` starved micro-batches on `k >= 19..21`, with 100% bit-exact parity. |

---

## 2. Audit of Pre-Existing `solver.rs` CPU-Prefix & GPU Interaction

Auditing `tools/solver/src/solver.rs` and `tools/solver/metal/metal_bridge.m` revealed **four concrete architectural findings**:

1. **`DUALINH` was never wired into the production `cover_dfs_fast_pattab` path:**
   - Production GPU runs (`LR_WGAIN=4 LR_WGAIN_PATTAB=2 LR_BRANCH=4 LR_GPU=1`) execute `cover_dfs_fast_pattab` on CPU prefix nodes (`rem > gpu_rem`). Previously, `dualinh_node` was only called inside `cover_dfs_fast` (`wgain == 0 && !unit_prop && branch == 0 && orderly_lvl <= 4`). Passing `LR_DUALINH=R` alongside `LR_WGAIN=4` silently executed zero LP/DUALINH calls on the prefix.
2. **`hybrid_di_gpu` silently disqualified `LogCDFS` (`fastlog`) and `cover_dfs_fast` GPU kernels:**
   - Lines 993–1008 previously set `gpu_hw = 2` whenever `gpu_wgain >= 3 && dualinh != usize::MAX`. Both Metal (`metal_bridge.m:530`) and CUDA require `params.use_hw == 0u` to launch `cover_dfs_fastlog_nw*` / `cover_dfs_fast_nw*`. Thus setting `LR_DUALINH` silently downgraded the GPU to the ~2–3× slower legacy `cover_dfs_simd_nw*` kernel. **Fixed:** `gpu_hw` now stays `0` unless `hw_mode > 0` or `LR_GPU_HW` is explicitly requested.
3. **`steal_dualinh_rem` burned thousands of LPs on stolen GPU items:**
   - In Phase 2 CPU stealing (`solver.rs`), idle CPU threads stealing `rem <= gpu_rem` GPU work items previously re-anchored `DUALINH` at `steal_dualinh_rem = gitem.rem`, triggering thousands of `2–4 ms` LP solves on stolen items instead of fast NEON `pattab`. **Fixed:** `steal_dualinh_rem` is restricted to `use_fast`, and `cover_dfs_fast_pattab_body` bypasses `DUALINH` while `stats.in_gpu_steal` is active.
4. **Auto `LR_GPU_REM` was artificially clamped at `8` despite GPU `MAX_STACK = 10` supporting `rem = 9`:**
   - Both CUDA (`(n / 2).clamp(5, 8)`) and Metal (`n.saturating_sub(8).clamp(5, 8)`) capped auto `gpu_rem` at `8` (tuned historically for `k <= 17`). On `k = 20..21`, the `>99%` `wgain` pruning wall shifts up to `rem = 8`: CPU prefix threads spent seconds expanding `rem = 9 → 8` into `0.72M–3.19M` tiny `rem = 8` items that the GPU pruned in `~1` node, starving the GPU into **`628–8,016` micro-batches per shard**. Raising auto `gpu_rem` to `(n / 2).clamp(5, 9)` on CUDA (`k >= 19` → `9`, `k = 18` → `8`) and `n >= 19 → 9` on Metal (`ct.half >= 320`) immediately cuts GPU work items by **`92.7%–95.1%`** (`13.7×–20.3×`) and collapses micro-batches down to **`5–30` full GPU batches**.

---

## 3. Implementation Summary (`tools/solver/src/solver.rs`)

All changes are strictly scoped to `tools/solver/src/solver.rs` (zero edits to `main.rs`, `.cu`, `.metal`, or Lean):

- **Hybrid CPU-prefix `DUALINH`/`DIFIX` in `cover_dfs_fast_pattab_body`** (strictly env-gated, `usize::MAX` = off by default → single predicted-not-taken branch when disabled):
  - Added `lp_active::solve_active` backend (`LR_DUALINH_LP=1`, default when `LR_DUALINH` is set; `0` selects legacy dense `lp::lp_bound`) to `DualInhState` with detailed `LR_DUALINH_STAT=1` counters (`lps`, `lp_prunes`, `dual_prunes`, `fix_prunes`, `gpu_pre_prunes`, `gpu_pre_fixed`, `repairs`, `fixed`, `lp_ms`, `repair_ms`).
  - Anchors LP at `rem == rr_di` *after* cheap `wgain` + `unit_prop` passes, and inherits/lazy-repairs/`DIFIX`-fixes at `rem < rr_di` *before* `wgain` + `unit_prop`, with exact post-unit-propagation depth synchronization (`dualinh_sync_after_up`) so `d.valid[depth]` stays invariant when UP forces speeds.
  - Added prefix-tuning knobs: `LR_DUALINH_MIN_REM` / `LR_DUALINH_PAD=d` (cutoff `rem >= gpu_rem + d`), `LR_DUALINH_GPU_PRE=0|1` (lightweight `DUALINH`+`DIFIX` pre-enqueue check at `rem == gpu_rem` without CPU `wgain`), `LR_DUALINH_SKIP_WG=0|1`, and `LR_DUALINH_SEED_WG=0|1` (export LP dual `y` as `u16` warm weights for `wgain`).
- **Auto `LR_GPU_REM` upgrade (`ChainContext::new`):**
  - CUDA (`#[cfg(feature = "cuda")]`): `(n / 2).clamp(5, 9)` (`k = 18` → `8`, `k >= 19` → `9`).
  - Metal (`#[cfg(not(feature = "cuda"))]`): `if ct.half >= 320 && n >= 19 { 9 } else { ... }` (`k = 18..19` → `8`, `k >= 20` → `9`).

---

## 4. Why CPU-Prefix `LR_DUALINH` / `LR_DIFIX` Is a Fundamental No-Go (Quantitative Breakdown)

Even after upgrading `DUALINH` from dense simplex to active-set `lp_active`, preserving `fastlog` (`gpu_hw=0`), fixing `steal_dualinh_rem`, and testing `R ∈ {9, 10, 11, 12}`, `GPU_PRE ∈ {0, 1}`, `SKIP_WG ∈ {0, 1}`, `SEED_WG ∈ {0, 1}`, and `gpu_rem ∈ {7, 8, 9}`, **every CPU-prefix `DUALINH` configuration lost heavily on real wall-clock time** across both M5 Max Metal and RTX 5060 Ti `sm_120`. The root causes are mathematical and architectural:

1. **The Fractional LP Frontier Lies Strictly Below `gpu_rem`:**
   - `LR_DUALINH` achieved its `3.7×–12.6×` CPU node cuts at `rem = 6..8` vs bare `O4` (without `wgain`). On the CPU prefix (`rem >= 9` for `k = 20..21`, `rem >= 8` for `k = 18..19`), the exact LP relaxation value satisfies $z^* < \text{rem}$ on **99.65%–100.00%** of nodes:
     - `k=18 p=647` (`DI11_pre_g9`): `64` LPs (`213 ms`) → **`0` LP prunes**, `4 / 19,313` (`0.02%`) pre-enqueue prunes.
     - `k=18 p=701` (`DI11_pre_g9`): `92` LPs (`408 ms`) → **`0` LP prunes**, `0 / 31,548` (`0.00%`) pre-enqueue prunes.
     - `k=19 p=683` (`DI11_pre_g9`): `439` LPs (`1,647 ms`) → **`0` LP prunes**, `0 / 180,196` (`0.00%`) pre-enqueue prunes.
     - `k=20 p=797` (`DI11_pre_g9`): `490` LPs (`1,847 ms`) → **`0` LP prunes**, `0 / 181,640` (`0.00%`) pre-enqueue prunes.
     - `k=20 p=859` (`DI11_pre_g9`): `432` LPs (`1,848 ms`) → **`0` LP prunes**, `1 / 148,853` (`0.0007%`) pre-enqueue prunes.
     - `k=21 p=881` (`DI11_pre_g9`): `486` LPs (`2,052 ms`) → **`0` LP prunes**, `608 / 175,316` (`0.35%`) pre-enqueue prunes.
     - `k=21 p=941` (`DI11_pre_g9`): `100` LPs (`493 ms`) → **`0` LP prunes**, `0 / 42,587` (`0.00%`) pre-enqueue prunes.
   - Even dropping anchor depth to `R = 10` (`DI10_g8`) pruned only `0.0%–0.2%` on `k=18..20` and `0.28%–1.2%` on `k=21` (`6 / 2,113` LP prunes on `p=941`) while burning `6.7–11.8 s` in LP solves!
2. **Cost Asymmetry (`1,000×` LP Latency vs GPU Subtree Latency):**
   - One active-set LP solve at `rem = 10..11` (`p = 647..941`) costs **`2,300–5,300 µs`** on CPU, and one inherited lazy repair + `DIFIX` pass at `rem = 9` costs **`18–26 µs`**.
   - By contrast, RTX 5060 Ti `sm_120` (`LogCDFS` + 16-round `wgain`) solves an **entire `rem = 9` subtree** in **`1.5–4.3 µs` amortized** on `k = 20..21` (`745 ms / 181,640 = 4.1 µs` on `k20 p=797`; `155 ms / 42,587 = 3.6 µs` on `k21 p=941`; `267 ms / 175,316 = 1.5 µs` on `k21 p=881`).
   - Thus even a **zero-LP, repair-only** `DIFIX` check at `rem = 9` (`~20 µs`) is **`5×–13×` slower than solving the entire subtree on GPU**.
3. **Producer-Starvation Amplification:**
   - Slowing down the CPU prefix producer threads causes the GPU frontier queue to drain between batches, collapsing GPU batch sizes (e.g. `k21 p=881`: `DI11_g9` dropped to `batches=1, gpu_nd=7,417` while CPU threads stole `3.14M` nodes, turning a `267 ms` GPU solve into `3,076 ms` — **`11.5×` slower**!).
4. **`DIFIX` Reduced-Cost Fixing Redundancy with GPU `wgain`:**
   - At `rem = 9`, `DI11_pre_g9` forbade `~2–11` speeds per item out of `323–470` (`0.6%–2.5%`). GPU `wgain` already eliminates these low-gain speeds on Round 0 in nanoseconds, so total tree nodes dropped by `< 1%–3%` at a `+200%–1,000%` wall-time penalty.

---

## 5. Real Wall-Clock Benchmarks Across the Fixed Track G Suite (`nw12`–`nw16`)

Benchmark harness: [`scripts/probe_dualinh_gpu.py`](../scripts/probe_dualinh_gpu.py) (production env: `LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_BRANCH=4 LR_WGAIN=4 LR_WGAIN_ROUNDS=9 LR_WGAIN_MIN_REM=2 LR_WGAIN_PATTAB=2 LR_GPU=1 LR_GPU_BATCH=65536 LR_GPU_STEPS=1024 LR_GPU_UTIL=100 LR_Q0=1`, default `LogCDFS` `LR_GPU_FLAGS=1735124037`).

### 5.1 Apple M5 Max Metal (`--threads 6`, `bench_metal.json`)

| Prime (`k`, `nw`) | Shard / Sample | `BASE_g8` (`items`, `batches`) | `AUTO` (`n>=19 → 9`) | `GREM9` (all `9`) | `DI10_g8` | `DI11_g9` | `DI11_pre_g9` | `AUTO` vs `BASE_g8` | `DI11_g9` vs `GREM9` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `k=18 p=647` (`nw12`) | `sd=4 5000/100000` | `1310.9 ms` (`334k`, `12`) | `1540.2 ms` (`334k`) | `1795.2 ms` (`19k`) | `2126.7 ms` | `1681.1 ms` | `1758.3 ms` | `0.85×`\* | `1.07×` |
| `k=18 p=701` (`nw12`) | `sd=4 5000/100000` | `2848.1 ms` (`631k`, `16`) | **`2778.8 ms`** (`631k`) | `3118.4 ms` (`32k`) | `4288.5 ms` | `3129.8 ms` | `3161.3 ms` | `1.02×` | `1.00×` |
| `k=19 p=683` (`nw12`) | `sd=4 10000/500000` | `6879.2 ms` (`3.42M`, `58`) | **`6874.2 ms`** (`3.43M`) | `7073.1 ms` (`180k`) | `TIMEOUT 15s` | `7816.6 ms` | `7665.0 ms` | `1.00×` | `0.90×` |
| `k=19 p=701` (`nw12`) | `sd=5 500000/1e7` | `1316.4 ms` (`217k`, `13`) | **`1235.5 ms`** (`217k`) | `1363.5 ms` (`11k`) | `2270.8 ms` | `1317.3 ms` | `1375.7 ms` | `1.07×` | `1.04×` |
| `k=20 p=797` (`nw14`) | `sd=2 samp=11:6` | `3588.9 ms` (`3.19M`, `3669`) | **`1170.5 ms`** (`182k`, `11`) | `1265.3 ms` (`182k`) | `TIMEOUT 15s` | `2246.1 ms` | `5085.3 ms` | **`3.07×`** | `0.56×` |
| `k=20 p=859` (`nw14`) | `sd=2 samp=3:6` | `3005.6 ms` (`2.56M`, `2067`) | **`1424.3 ms`** (`149k`, `11`) | `1486.4 ms` (`149k`) | `TIMEOUT 15s` | `2227.8 ms` | `5117.9 ms` | **`2.11×`** | `0.67×` |
| `k=21 p=881` (`nw14`) | `sd=2 samp=2:7` | `3412.9 ms` (`2.41M`, `6989`) | **`308.6 ms`** (`175k`, `14`) | `320.4 ms` (`175k`) | `TIMEOUT 15s` | `2524.2 ms` | `5694.8 ms` | **`11.06×`** | `0.13×` |
| `k=21 p=941` (`nw16`) | `sd=2 samp=7:7` | `857.5 ms` (`725k`, `1835`) | **`140.0 ms`** (`43k`, `7`) | `115.5 ms` (`43k`) | `8737.6 ms` | `600.6 ms` | `1425.8 ms` | **`6.13×`** | `0.19×` |
| **8-Prime Geomean** | — | **`1.000×`** | **`2.120×`** (`4.575×` `k20–21`) | **`2.026×`** (`4.615×` `k20–21`) | **`0.391×`** (`4/8`) | `1.127×` vs `g8` | `0.736×` vs `g8` | **`2.120×`** | **`0.556×`** (`1.80×` slower) |

*\*On `k=18 p=647` (`1.31s` vs `1.54s`), `AUTO` runs identical `gpu_rem=8` code as `BASE_g8`; the difference is Mac background jitter.*

### 5.2 Live `cafe-1` NVIDIA RTX 5060 Ti (`sm_120`, `--threads 19`, `C:\Users\user\lr-dualinh-tmp`)

#### Pass A: Full 6-Config Sweep Including `DUALINH` (`bench_cuda_sm120.json`)

| Prime (`k`, `nw`) | `BASE_g8` (`items`, `batches`) | `GREM9` (`items`, `batches`) | `DI10_g8` | `DI11_g9` | `DI11_pre_g9` | `GREM9` vs `BASE_g8` | `DI11_g9` vs `GREM9` | `DI11_pre_g9` vs `GREM9` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `k=18 p=647` (`nw12`) | `1142.4 ms` (`334k`, `9`) | `1140.9 ms` (`19k`, `16`) | `2500.0 ms` (`0.46×`) | `1029.5 ms` | `1177.6 ms` | `1.00×` | `1.11×` | `0.97×` |
| `k=18 p=701` (`nw12`) | `1841.8 ms` (`631k`, `12`) | `1839.8 ms` (`32k`, `15`) | `4374.8 ms` (`0.42×`) | `2099.2 ms` | `1909.1 ms` | `1.00×` | `0.88×` | `0.96×` |
| `k=19 p=683` (`nw12`) | `4958.0 ms` (`3.45M`, `297`) | **`4304.8 ms`** (`180k`, `9`) | `TIMEOUT 15s` | `4408.5 ms` | `6550.6 ms` | **`1.15×`** | `0.98×` | `0.66×` |
| `k=19 p=701` (`nw12`) | `1767.6 ms` (`217k`, `22`) | **`1689.3 ms`** (`11k`, `8`) | `5084.2 ms` (`0.35×`) | `1802.7 ms` | `1834.4 ms` | **`1.05×`** | `0.94×` | `0.92×` |
| `k=20 p=797` (`nw14`) | `8251.0 ms` (`3.19M`, `6231`) | **`775.0 ms`** (`182k`, `7`) | `TIMEOUT 15s` | `2787.3 ms` | `6099.6 ms` | **`10.65×`** | `0.28×` | `0.13×` |
| `k=20 p=859` (`nw14`) | `3672.8 ms` (`2.56M`, `3393`) | **`889.1 ms`** (`149k`, `5`) | `TIMEOUT 15s` | `2833.5 ms` | `7124.6 ms` | **`4.13×`** | `0.31×` | `0.12×` |
| `k=21 p=881` (`nw14`) | `3635.0 ms` (`2.41M`, `8016`) | **`325.8 ms`** (`175k`, `66`) | `TIMEOUT 15s` | `3076.4 ms` | `6593.1 ms` | **`11.16×`** | `0.11×` | `0.05×` |
| `k=21 p=941` (`nw16`) | `3398.6 ms` (`725k`, `628`) | **`201.2 ms`** (`43k`, `10`) | `TIMEOUT 15s` | `750.0 ms` | `1591.6 ms` | **`16.90×`** | `0.27×` | `0.13×` |
| **8-Prime Geomean** | **`1.000×`** | **`3.163×`** (`9.542×` `k20–21`) | **`0.406×`** (`3/8`) | `1.472×` vs `g8` | `0.930×` vs `g8` | **`3.163×`** | **`0.465×`** (`2.15×` slower) | **`0.294×`** (`3.40×` slower) |

#### Pass B: Final `AUTO` (`(n / 2).clamp(5, 9)` → `k=18: 8`, `k>=19: 9`) Verification (`bench_cuda_sm120_auto.json`)

| Prime (`k`, `nw`) | `BASE_g8` (`rem=8`) | Final `AUTO` (`rem`) | Items Cut | Batches (`g8 → AUTO`) | **Real Wall Speedup** |
|---|---:|---:|---:|---:|---:|
| `k=18 p=647` (`nw12`) | `1074.4 ms` | **`1057.2 ms`** (`8`) | `0.0%` | `8 → 8` | `1.02×` |
| `k=18 p=701` (`nw12`) | `1832.4 ms` | `1925.2 ms` (`8`) | `0.0%` | `12 → 13` | `0.95×` (same code) |
| `k=19 p=683` (`nw12`) | `4485.5 ms` | **`4334.8 ms`** (`9`) | **`-94.8%`** (`3.45M → 180k`) | `48 → 9` | **`1.03×`** |
| `k=19 p=701` (`nw12`) | `1740.9 ms` | **`1703.7 ms`** (`9`) | **`-95.1%`** (`217k → 11k`) | `31 → 6` | **`1.02×`** |
| `k=20 p=797` (`nw14`) | `8913.8 ms` | **`745.3 ms`** (`9`) | **`-94.3%`** (`3.19M → 182k`) | `6619 → 5` | **`11.96×`** |
| `k=20 p=859` (`nw14`) | `5698.2 ms` | **`858.9 ms`** (`9`) | **`-94.2%`** (`2.56M → 149k`) | `3874 → 5` | **`6.63×`** |
| `k=21 p=881` (`nw14`) | `12931.0 ms` | **`453.5 ms`** (`9`) | **`-92.7%`** (`2.41M → 175k`) | `3349 → 30` | **`28.51×`** |
| `k=21 p=941` (`nw16`) | `3065.3 ms` | **`155.0 ms`** (`9`) | **`-94.1%`** (`725k → 43k`) | `1* → 15` | **`19.78×`** |
| **8-Prime Geomean** | **`1.000×`** | **`3.824×`** (`14.544×` `k20–21`) | **`-94.2%` (`k≥19`)** | — | **`3.824×`** |

*\*Under `BASE_g8`, CPU prefix starvation on `k21 p=941` caused `1` GPU batch (`112` GPU nodes) while CPU threads stole `1.60M` nodes.*

---

## 6. Verification & 100% Bit-Exact Parity Checklist

- **Local Release Unit Tests (`cargo test --release --manifest-path tools/solver/Cargo.toml`):** **`97 passed` (`78` `lr-solver` + `10` `lr_hybrid` + `9` `lr_tree_pure`), `0` failed, `0` warnings.**
- **Live `cafe-1` CUDA `sm_120` Release Build & Unit Tests (`cargo test --release --features cuda --bin lr-solver` in `C:\Users\user\lr-dualinh-tmp`, `RUSTFLAGS="-C target-cpu=x86-64-v3"`, `LR_CUDA_ARCH=sm_120`):** **`72 passed, 0 failed, 3 ignored (benches), 0 warnings`.**
- **100% Bit-Exact `l1_hash` / `l1_covers` / Verdict Parity vs Minimal Scalar `--ref-cpu` (`LR_GPU=0 LR_WGAIN=0 LR_HW=0 LR_CLIQUE=0 --threads 1`):**
  - Ran `python3 scripts/probe_dualinh_gpu.py --mode parity --threads 6`: **`36/36 EXACT MATCH (0 failures)`** across `GPU_grem`, `GPU_DI_lp1`, `GPU_DI_pre`, and `GPU_DI_seed` on:
    - `k=12 p=163` full (`54,232` L1, `hash=451aeba8a7605768...`)
    - `k=12 p=191` full (`8,747` L1, `hash=100158d2958af357...`)
    - `k=13 p=191` full (`147,100` L1, `hash=9da4d32becb590d2...`)
    - `k=14 p=139` full (`868,648` L1, `hash=14c22f66536074f6...`)
    - `k=15 p=211` shard `10/500` (`909,650` L1, `hash=febec13cbb24284a...`)
    - `k=18 p=647` (`10:7`), `k=19 p=683` (`22:8`), `k=20 p=797` (`11:8`), `k=21 p=881` (`2:9`) non-trivial shards (`137k–2.09M` scalar nodes each).
- **Python 3.9 Syntax Check:** `python3 -m py_compile scripts/probe_dualinh_gpu.py` — **PASS**.
- **Privacy & Ownership Audit:** `0` personal usernames, `0` edits to `.cu`/`.metal`/`main.rs`/Lean/`tools/fleet/fleet.db`, live `LRFleetWorker` untouched.
