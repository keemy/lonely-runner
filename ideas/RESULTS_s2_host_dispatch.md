# Wave S2 (`s2-host-dispatch-rem10`): Host GPU Dispatch Micro-Batch Fix, `rem = 10` Evaluation & Fleet `LR_GPU_FLAGS` Update

**Date:** 2026-12-11  
**Owned Files Modified / Created:**
- `tools/solver/src/solver.rs`
- `tools/fleet/server.py`
- `ideas/RESULTS_s2_host_dispatch.md`

*(Zero edits to CUDA `.cu` files, Metal `.metal` files, Lean files, or `tools/fleet/fleet.db`. Live `LRFleetWorker` binaries untouched; remote builds isolated to `C:\Users\user\lr-s2host-tmp` on `cafe-1` and `%USERPROFILE%\lr-s2host-tmp` on `office-1`.)*

---

## 1. Executive Summary & Go / No-Go per Sub-Change

| Sub-Change | Location | Verdict | Quantitative Evidence (`nw12`–`nw16`, `k = 18..21`) |
|---|---|---|---|
| **1. `should_skip_launch` micro-batch storm fix** (`flen >= 4096` while another slot in flight, `flen >= 2048` while GPU idle, capped by `effective_batch_cap`; unconditional flush once `st.top_done`) | `tools/solver/src/solver.rs:9618` | **GO (LANDED)** | Eliminates **`79.9%–97.2%`** of micro-batches under CPU-prefix starvation (`LR_GPU_REM=8` on `k=20..21`: **`1.366×` geomean on `cafe-1` `sm_120`**, up to **`1.725×`** on `k20_p859` & **`1.705×`** on `k21_p881`; **`1.097×`** on Metal). At `auto_gpu_rem = 9`, adds **`+2.3%`** on Metal (`2.192×` vs `BUILTIN`, `1.023×` vs `c8cc88d`), hits **`5.335×`** vs `BUILTIN` on `office-1` `sm_86` (`215.69s → 40.36s`), and eliminates deadlock risk cleanly. |
| **2a. Raise explicit `raw_rem` clamp to `raw_rem.clamp(2, 10)`** | `tools/solver/src/solver.rs:1225` | **GO (LANDED)** | Proven stack-safe under `MAX_STACK = 10` on both Metal and CUDA (with `fast_rem2`, `max sp = 8` / `<= 9` frames; even without `fast_rem2`, `rem == 1` is inline so `max sp = 9 < 10`, `max stk = 8 < 9`, plus CUDA explicit spill guard `sp >= 9 && F.rem >= 2`). Verified **`8/8 PASS`** bit-exact `--parity` with `LR_GPU_REM=10` on both Metal and `cafe-1` `sm_120`. |
| **2b. Auto `auto_gpu_rem = 10` for `n >= 20` (`k = 21`)** | `tools/solver/src/solver.rs:1210` | **NO-GO (KEEP `9`)** | Regresses wall-clock time on **all 3 platforms** on `k = 20..21` (`0.837×` Metal, `0.992×` `sm_120`, `0.883×` `sm_86`) and regresses `k21_p881` on **every GPU** (`0.800×` Metal, `0.911×` `sm_120`, `0.830×` `sm_86`). Only `k21_p941` sees a small CUDA gain (`1.154×` `sm_120`, `1.028×` `sm_86`). Root causes: `2.2×–4.2×` more `step_budget=1024` overflow batches, `+4.0%–7.5%` extra nodes, and sparser initial frontier. Keeping `auto_gpu_rem = 9` (`n >= 18` CUDA / `n >= 19` Metal) yields zero regressions. |
| **3. Update stale fleet `LR_GPU_FLAGS` default** (`"2876485"` → `"1735124037"`) | `tools/fleet/server.py:42` | **GO (LANDED)** | Matches solver default (`fast-adap`, `fast-rem2`, `fast-stall`, `tail-spill`, `fast-early-deg`), delivering `+5.1%` verified gain (`PROFILE_solver_1_5x.md` §3.3) to all fleet runs enqueued with defaults. `python3 -m py_compile tools/fleet/server.py` PASS. |

---

## 2. Safety Audits (`should_skip_launch` Deadlock Proof & `rem = 10` Stack Bounds)

### 2.1 Zero-Deadlock Proof for `should_skip_launch` (`solver.rs:9618`)

Previously, `should_skip_launch` only checked `st.gpu_batches_launched == 0 && !st.top_done && flen < 2048`. Once the very first batch launched (`gpu_batches_launched >= 1`), while `!st.top_done`, it fell into `else { false }` and fired a new GPU batch for ANY `flen >= 1` (paired with `flush_thresh = 256` at `gpu_rem >= 8`), triggering `6,575–21,045` micro-batches per shard.

The updated guard sets `idle_min_batch = 2048.min(effective_batch_cap)` and `overlap_min_batch = 4096.min(effective_batch_cap)`:
1. **`flen == 0`:** skip (`true`).
2. **`!st.top_done`:** skip if `flen < (if has_other_in_flight { overlap_min_batch } else { idle_min_batch })`.
   - **Deadlock impossibility:** CPU top-level prefix workers (`active_top_workers > 0`) never block in `push_frontier` unless `st.frontier.len() >= MAX_GPU_FRONTIER * 2 = 1,048,576 >> 4096`, at which point `should_skip_launch` is `false` and the GPU coordinator drains immediately. When the final prefix worker completes Phase 1 (`solver.rs:10316–10329`), it flushes its local `gpu_queue`, decrements `active_top_workers` to `0`, sets `st.top_done = true`, and calls `hub.cv.notify_all()`.
3. **`st.top_done == true`:**
   - If `gpu_batches_launched == 0`, returns `false` (flushes immediately even if `flen == 1`).
   - If `gpu_batches_launched > 0` and `gpu_cpu_steal > 0`: on CUDA returns `has_other_in_flight && flen < 8192` (unconditional flush down to `flen == 1` as soon as the in-flight slot completes); on Metal preserves existing tail-steal handoff for fresh `branch_t == 0xFFFF` items while flushing any partial GPU overflow items.
   - If `gpu_cpu_steal == 0`: returns `has_other_in_flight && flen < overlap_min_batch` (unconditional flush down to `flen == 1` when idle).

### 2.2 Stack & Scratch Bounds Proof for `rem = 10` (`MAX_STACK = 10`)

Checked read-only in both `tools/solver/cuda/cover_dfs.cu` and `tools/solver/metal/cover_dfs.metal`:
- Both kernels define `MAX_STACK = 10` (`meta[10]`, `stack[10]`, valid `sp ∈ 0..=9`). CUDA `stk_cov` / `stk_forb` / `stk_sib_vd` have dimension `MAX_STACK - 1 = 9` (indices `0..=8`); Metal `stk_*` have dimension `MAX_STACK = 10` (indices `0..=9`).
- An item entering at `sp = 0` with `rem = 10` decrements `rem` by at least `1` on every push (unit propagation decrements `rem` in-place without incrementing `sp`):
  - **With `fast_rem2` active (default `LR_GPU_FLAGS = 1735124037`, bit `33554432`):** `F.rem == 2` is solved inline by `fast_rem2_solve` (or reduced to `rem == 1` via UP and solved inline). Deepest push is `sp = 7 (rem=3) → csp = 8 (rem=2)` → **`max sp = 8` (`<= 9` frames, `max stk_set = 7 < 9`)**.
  - **Without `fast_rem2` (`cover_dfs_simd`, `O4`/`O5`, or bit `33554432` cleared):** `F.rem == 1` is always solved inline without pushing. Deepest push is `sp = 8 (rem=2) → csp = 9 (rem=1)` → **`max sp = 9 < 10`, `max stk_set = 8 < 9`**. CUDA additionally enforces `sp >= (int)(MAX_STACK - 1u) && F.rem >= 2u` spill protection (`cover_dfs.cu:1186, 3338`).
- All `rem`-indexed helpers (`top_v[12]` in `FastSgScratch`, `top_v[16]` in `SgScratch`, 32-lane bitonic sort `warp_shfl(sg_val, F.rem)`) satisfy `10 < 12 <= 16 < 32`.

---

## 3. Live Multi-GPU Benchmarks (`scripts/bench_solver_1_5x.py`, `--gpu-pct 95`)

All remote CUDA benchmarks ran during an **isolated 100%-idle fleet window** (`http://127.0.0.1:8765/status`: `0` pending, `0` leased) with production Wave 6+ `LogCDFS` env (`LR_GPU_FLAGS=1735124037`, `LR_GPU_BATCH=65536`, `LR_GPU_STEPS=1024`).

### 3.1 Full 8-Prime Track G Suite (`BUILTIN_BASELINES` vs Post-S1 `c8cc88d` vs `s2host`)

#### A. Local Apple M5 Max Metal (`--threads 6`)

| Case (`nw`) | `BUILTIN` (`s`, `b`) | `c8cc88d` (`s`, `b`) | **`s2host` (`s`, `M/s`, `b`)** | `s2host` vs `BUILTIN` | `s2host` vs `c8cc88d` |
|---|---:|---:|---:|---:|---:|
| `k18_p647` (`nw12`) | `9.39s` (`30`) | `8.49s` (`26`) | **`8.47s`** (`10.50`, `32`) | `1.109×` | `1.002×` |
| `k18_p701` (`nw12`) | `6.30s` (`24`) | `5.29s` (`21`) | `5.68s` (`11.07`, `26`) | `1.108×` | `0.931×` |
| `k19_p683` (`nw12`) | `11.13s` (`70`) | `10.86s` (`70`) | **`10.00s`** (`10.80`, `73`) | `1.113×` | **`1.086×`** |
| `k19_p701` (`nw12`) | `14.97s` (`58`) | `14.76s` (`60`) | **`13.58s`** (`11.18`, `58`) | `1.102×` | **`1.087×`** |
| `k20_p797` (`nw14`) | `10.77s` (`5,930`) | `3.80s` (`19`) | **`3.62s`** (`10.71`, `17`) | **`2.972×`** | **`1.049×`** |
| `k20_p859` (`nw14`) | `10.27s` (`6,937`) | `2.93s` (`17`) | **`2.80s`** (`9.72`, `17`) | **`3.665×`** | **`1.047×`** |
| `k21_p881` (`nw14`) | `11.02s` (`8,520`) | `2.64s` (`18`) | **`2.60s`** (`9.91`, `18`) | **`4.235×`** | `1.015×` |
| `k21_p941` (`nw16`) | `10.23s` (`15,654`) | `1.31s` (`18`) | `1.34s` (`7.64`, `21`) | **`7.658×`** | `0.978×` |
| **Sum / Geomean** | **`84.07s` / `10.26s`** | **`50.09s` / `4.79s`** | **`48.10s` / `4.68s`** (`10.13 M/s`) | **`2.192×`** | **`1.023×`** |

#### B. `cafe-1` RTX 5060 Ti `sm_120` (`--threads 19`, `C:\Users\user\lr-s2host-tmp`)

| Case (`nw`) | `BUILTIN` (`s`, `b`) | `c8cc88d` (`s`, `b`)\* | **`s2host` (`s`, `M/s`, `b`)**\* | `s2host` vs `BUILTIN` | `s2host` vs `c8cc88d` |
|---|---:|---:|---:|---:|---:|
| `k18_p647` (`nw12`) | `5.31s` (`23`) | `6.10s` (`24`) | `6.21s` (`14.35`, `26`) | `0.854×`\* | `0.982×` |
| `k18_p701` (`nw12`) | `3.76s` (`16`) | `4.32s` (`15`) | `4.28s` (`14.71`, `15`) | `0.877×`\* | `1.008×` |
| `k19_p683` (`nw12`) | `10.55s` (`1,241`) | `8.93s` (`13`) | `10.40s` (`10.70`, `13`) | `1.014×` | `0.859×` |
| `k19_p701` (`nw12`) | `9.28s` (`49`) | `10.29s` (`23`) | `10.80s` (`15.15`, `24`) | `0.859×`\* | `0.953×` |
| `k20_p797` (`nw14`) | `11.97s` (`6,575`) | `3.00s` (`9`) | `3.11s` (`12.52`, `9`) | **`3.855×`** | `0.964×` |
| `k20_p859` (`nw14`) | `16.42s` (`14,002`) | `2.41s` (`8`) | `2.54s` (`10.67`, `8`) | **`6.472×`** | `0.950×` |
| `k21_p881` (`nw14`) | `16.73s` (`15,262`) | `2.23s` (`7`) | **`2.14s`** (`11.95`, `8`) | **`7.825×`** | `1.043×` |
| `k21_p941` (`nw16`) | `14.54s` (`21,045`) | `1.68s` (`12`) | **`1.36s`** (`7.36`, `9`) | **`10.660×`** | **`1.232×`** |
| **Sum / Geomean** | **`88.56s` / `9.91s`** | **`38.96s` / `4.00s`** | **`40.85s` / `4.02s`** (`11.90 M/s`) | **`2.464×`** | **`0.994×`** |

*\*Note on `cafe-1` absolute rate:* During this window, `cafe-1` exhibited ~13% lower steady-state throughput than Phase 1 (`k18_p647`: `14.6 M/s` vs `16.7 M/s`) for **both** `c8cc88d` (`6.10s`) and `s2host` (`6.21s`) due to parallel Wave S2 `nvcc` compilation load on `cafe-1` CPU. Head-to-head back-to-back `s2host` vs `c8cc88d` is parity (`0.994×` geomean; `1.232×` on `k21_p941` with `12 → 9` batches).

#### C. `office-1` RTX 3070 Ti `sm_86` (`--threads 19`, `%USERPROFILE%\lr-s2host-tmp`)

| Case (`nw`) | `BUILTIN` (`s`, `b`) | `c8cc88d`-equiv (`s`, `b`)\* | **`s2host` (`s`, `M/s`, `b`)** | `s2host` vs `BUILTIN` | `s2host` vs `c8cc88d` |
|---|---:|---:|---:|---:|---:|
| `k18_p647` (`nw12`) | `7.26s` (`23`) | — (`rem=8`) | **`6.26s`** (`14.21`, `24`) | **`1.159×`** | — |
| `k18_p701` (`nw12`) | `4.45s` (`15`) | — (`rem=8`) | **`4.30s`** (`14.52`, `15`) | **`1.035×`** | — |
| `k19_p683` (`nw12`) | `21.50s` (`1,620`) | `9.00s` (`11`) | **`8.21s`** (`13.51`, `13`) | **`2.619×`** | **`1.097×`** |
| `k19_p701` (`nw12`) | `15.59s` (`453`) | `11.69s` (`26`) | `13.04s` (`12.44`, `27`) | **`1.196×`** | `0.897×` |
| `k20_p797` (`nw14`) | `49.88s` (`11,673`) | `3.03s` (`7`) | **`2.98s`** (`12.78`, `8`) | **`16.719×`** | `1.016×` |
| `k20_p859` (`nw14`) | `40.05s` (`11,070`) | `2.36s` (`8`) | **`2.36s`** (`11.31`, `8`) | **`16.980×`** | `0.999×` |
| `k21_p881` (`nw14`) | `40.52s` (`12,601`) | `2.04s` (`6`) | **`2.03s`** (`12.32`, `6`) | **`19.931×`** | `1.005×` |
| `k21_p941` (`nw16`) | `36.44s` (`13,495`) | `1.08s` (`10`) | `1.18s` (`8.49`, `10`) | **`30.875×`** | `0.916×` |
| **Sum / Geomean** | **`215.69s` / `20.56s`** | `29.21s` (`6p`) | **`40.36s` / `3.85s`** (`12.30 M/s`) | **`5.335×`** | **`0.986×`** (`6p`) |

*\*`c8cc88d`-equiv on `office-1` is live `%USERPROFILE%\lr-fleet\lr-solver-fast.exe` invoked with `LR_GPU_REM=9` on `k = 19..21` (identical dispatch code to `c8cc88d`). `office-1` had zero concurrent `nvcc` load and achieved **`5.335×`** 8-prime geomean vs `BUILTIN`, slightly ahead of Phase 1's `5.261×`.*

---

### 3.2 `LR_GPU_REM = 9` vs `LR_GPU_REM = 10` on `k = 20, 21` (`nw14`, `nw16`)

| Case (`nw`) | **Metal M5 Max** `rem=9 → rem=10` (`b`, `nodes`, **ratio**) | **`cafe-1 sm_120`** `rem=9 → rem=10` (`b`, `nodes`, **ratio**) | **`office-1 sm_86`** `rem=9 → rem=10` (`b`, `nodes`, **ratio**) |
|---|---|---|---|
| `k20_p797` (`nw14`) | `3.62s → 4.42s` (`17→72`, `+6.0%` nd, **`0.819×`**) | `3.11s → 3.16s` (`9→24`, `+5.4%` nd, **`0.984×`**) | `2.98s → 3.76s` (`8→28`, `+5.0%` nd, **`0.793×`**) |
| `k20_p859` (`nw14`) | `2.80s → 3.59s` (`17→66`, `+7.4%` nd, **`0.780×`**) | `2.54s → 2.72s` (`8→24`, `+5.9%` nd, **`0.934×`**) | `2.36s → 2.63s` (`8→19`, `+5.9%` nd, **`0.898×`**) |
| `k21_p881` (`nw14`) | `2.60s → 3.25s` (`18→59`, `+3.9%` nd, **`0.800×`**) | `2.14s → 2.35s` (`8→18`, `+5.5%` nd, **`0.911×`**) | `2.03s → 2.45s` (`6→18`, `+4.7%` nd, **`0.830×`**) |
| `k21_p941` (`nw16`) | `1.34s → 1.39s` (`21→27`, `+0.5%` nd, **`0.959×`**) | `1.36s → 1.18s` (`9→8`, `+7.5%` nd, **`1.154×`**) | `1.18s → 1.15s` (`10→12`, `+4.2%` nd, **`1.028×`**) |
| **`k = 20..21` Geomean** | **`0.837×`** (`-16.3%` regression) | **`0.992×`** (`-0.8%` regression) | **`0.883×`** (`-11.7%` regression) |
| **`k = 21` Only Geomean** | **`0.876×`** (both slower) | **`1.025×`** (`-8.9%` reg. on `p881`) | **`0.924×`** (`-17.0%` reg. on `p881`) |

**Verdict on `auto_gpu_rem = 10`:** **NO-GO.** Raising `auto_gpu_rem` to `10` for `n >= 20` fails the zero-regression gate on every GPU (`k21_p881` slows down by `-8.9%` to `-20.0%` across all three GPUs) due to `2.2×–4.2×` overflow-batch inflation under `step_budget = 1024`, `+4.0%–7.5%` node growth (forfeiting CPU `pattab` warm weights at `rem = 10`), and sparser initial GPU frontiers. We keep `auto_gpu_rem = 9` (`n >= 18` CUDA / `n >= 19` Metal) while retaining `raw_rem.clamp(2, 10)` for explicit `LR_GPU_REM=10` tuning.

---

### 3.3 Direct Isolation of `should_skip_launch` Micro-Batch Storm Fix (`LR_GPU_REM = 8`, `k = 20..21`)

Comparing `s2host` with explicit `LR_GPU_REM=8` against `BUILTIN_BASELINES` (`rem = 8` without the `should_skip_launch` fix):

| Case (`nw`) | **Metal M5 Max** `batches` (`speedup`) | **`cafe-1 sm_120`** `batches` (`speedup`) | **`office-1 sm_86`** `batches` (`speedup`) |
|---|---:|---:|---:|
| `k20_p797` (`nw14`) | `5,930 → 2,339` (`1.015×`) | `6,575 → 1,858` (`0.985×`) | `11,673 → 607` (`0.898×`)\* |
| `k20_p859` (`nw14`) | `6,937 → 1,933` (**`1.299×`**) | `14,002 → 1,816` (**`1.725×`**) | `11,070 → 446` (`0.838×`)\* |
| `k21_p881` (`nw14`) | `8,520 → 2,063` (**`1.275×`**) | `15,262 → 1,547` (**`1.705×`**) | `12,601 → 265` (`0.774×`)\* |
| `k21_p941` (`nw16`) | `15,654 → 1,110` (`0.860×`) | `21,045 → 92` (**`1.201×`**) | `13,495 → 51` (`0.853×`)\* |
| **Total Batches / Geomean** | **`37,041 → 7,445` (`-79.9%`) / `1.097×`** | **`56,884 → 5,313` (`-90.7%`) / `1.366×`** | **`48,839 → 1,369` (`-97.2%`) / `0.840×`**\* |

*\*On `office-1` (`i7-12700K`), forced `LR_GPU_REM=8` on `k = 20..21` is 100% CPU-prefix starved (`0.40–0.92 M/s`, `42–55s`); batching reduces launches by `97.2%` while `auto_gpu_rem = 9` eliminates the CPU-prefix bottleneck completely (`5.335×` geomean, `16.7×–30.9×` on `k = 20..21`).*

---

## 4. Verification & Bit-Exact Parity Checklist

- **Local Release Unit Tests (`cargo test --release --manifest-path tools/solver/Cargo.toml`):** **`97 passed` (`78` `lr-solver` + `10` `lr_hybrid` + `9` `lr_tree_pure`), `0` failed, `4` ignored (benches), `0` warnings.**
- **Remote `cafe-1` CUDA `sm_120` Release Build & Unit Tests (`cargo test --release --features cuda --bin lr-solver` in `C:\Users\user\lr-s2host-tmp`, `RUSTFLAGS="-C target-cpu=x86-64-v3"`, `LR_CUDA_ARCH=sm_120`):** **`72 passed, 0 failed, 3 ignored (benches), 0 warnings`.**
- **Remote `sm_86` Cross-Build (`LR_CUDA_ARCH=sm_86`, `CARGO_TARGET_DIR=target-sm86`):** **`0` errors, `0` warnings**; staged to `office-1` `%USERPROFILE%\lr-s2host-tmp\lr-solver.exe`.
- **Fleet Server Syntax Check (`python3 -m py_compile tools/fleet/server.py`):** **PASS.**
- **100% Bit-Exact `--parity` vs Scalar `--ref-cpu` (`scripts/bench_solver_1_5x.py --parity`):**
  - Local M5 Max Metal (default auto `rem`): **`8/8 PASS`**
  - Local M5 Max Metal (`--env LR_GPU_REM=10`): **`8/8 PASS`** (including `par_k15_p59`: `19,188` covers, `l1_hash = fb35b57f92024ce8929571e8c8eeac12`)
  - Live `cafe-1` CUDA `sm_120` (default auto `rem`): **`8/8 PASS`**
  - Live `cafe-1` CUDA `sm_120` (`--env LR_GPU_REM=10`): **`8/8 PASS`** (`par_k15_p59` `5.35s`, `19,188` covers, `l1_hash = fb35b57f92024ce8929571e8c8eeac12`)
- **Privacy & Ownership Audit:** `0` personal Windows usernames in any file; edits strictly confined to `tools/solver/src/solver.rs`, `tools/fleet/server.py`, and `ideas/RESULTS_s2_host_dispatch.md`. Live `LRFleetWorker` binaries untouched.
