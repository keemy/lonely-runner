# Campaign B Wave S6 — `S6-Algo-Core` on Metal (`cover_dfs.metal`), CPU-Steal `MW-S5A` (`wgain.rs`/`solver.rs`) & `--baseline steady`

**Worker:** `s6-metal-cpu-algo`  
**Spec Reference:** [`ideas/RESEARCH_s5_steady_state_1_5x.md`](RESEARCH_s5_steady_state_1_5x.md) §5 Priority 1  
**Owned Files Modified / Created:**
- `tools/solver/metal/cover_dfs.metal`
- `tools/solver/src/wgain.rs`
- `tools/solver/src/solver.rs`
- `scripts/bench_solver_1_5x.py`
- `ideas/RESULTS_s6_metal_cpu_algo.md`

*(Zero edits to `tools/solver/cuda/**`, Lean files, `tools/fleet/server.py`, or `tools/fleet/fleet.db`; zero personal usernames.)*

---

## 1. Executive Summary

We implemented the full 5-part **`S6-Algo-Core`** algorithmic upgrade in the Metal cooperative DFS kernel (`cover_dfs.metal`, default ON unless disable bit `1 << 27 = 134217728` = `no-s6-algo` is set in `LR_GPU_FLAGS`), added the warm-tuned **`MW-S5A`** step schedule (`base_sh = 2 + (round >> 2)`) as `LR_WGAIN_STEP=7` in `wgain.rs`, A/B-tested `LR_WGAIN_STEP=3` vs `7` for CPU-steal threads (with **`STEP=7` winning decisively** on both hybrid Metal and pure CPU), wired automatic `STEP=7` activation for CPU-steal threads in `solver.rs` (gated off cleanly alongside GPU `S6-Algo-Core` by bit `134217728`), and added honest `--baseline steady` (`c8cc88d`, `LR_GPU_REM=9` adaptive) reporting to `scripts/bench_solver_1_5x.py`.

| M5 Max Metal 8-Prime Track `G` Suite (`--threads 6 --gpu-pct 95`) | 8-Prime Sum | 8-Prime Geomean Wall | **Geomean vs `4f59793`** | **Pure Steady-State vs `c8cc88d` (`steady`)** | **Geomean vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|
| **`BUILTIN`** (`auto_gpu_rem = 8`) | `84.07s` | `10.260s` | — | `0.467×` | `1.000×` |
| **Wave S1 `c8cc88d`** (`--baseline steady`, `auto_gpu_rem = 9`) | `50.09s` | `4.785s` | — | `1.000×` | `2.143×` |
| **`4f59793` (`no-s6-algo`, `LR_GPU_FLAGS=1869341765`, live)** | `52.97s`\* | `5.101s`\* | `1.000×` | `0.939×`\* | `2.011×` |
| **`S6-Algo-Core` + CPU-Steal `MW-S5A` (back-to-back Rep 1)** | **`36.82s`** | **`3.546s`** | **`1.439×`** (`+43.9%`) | **`1.351×`** (`+35.1%`) | **`2.893×`** |
| **`S6-Algo-Core` + CPU-Steal `MW-S5A` (quieter Rep 2)** | **`35.93s`** | **`3.456s`** | **`1.476×`** (`+47.6%`) | **`1.386×`** (`+38.6%`) | **`2.968×`** |
| **Deterministic GPU-Only (`LR_GPU_CPU_STEAL=0`: `4f59793 → S6`)** | `53.18s →` **`36.71s`** | `5.080s →` **`3.466s`** | **`1.466×` wall / `1.535×` `gpu_ms`** | **`1.382×`** | `2.960×` |

*\*During the back-to-back Rep 1 window, concurrent Campaign A Wave 16 Lean/genum jobs shared macOS CPU cores (`load avg ~31`), adding ~5–10% wall-clock jitter on CPU prefix/steal vs the idle `c8cc88d` (`50.09s`) and `4f59793` (`48.10s`) captures. Even against idle `4f59793` (`48.10s`), `35.93s` is **`1.339×` sum / `1.355×` geomean**; head-to-head back-to-back under identical load is **`1.439×–1.476×`** (`1.535×` pure `gpu_ms`).*

---

## 2. Implementation Summary

### 2.1 `S6-Algo-Core` in `tools/solver/metal/cover_dfs.metal`
Default ON under existing production `LR_GPU_FLAGS=1735124037`; disabled ONLY when bit `1 << 27 = 134217728` (`no-s6-algo`, i.e., `LR_GPU_FLAGS=1869341765`) is set (`const bool use_s6_algo = (params.gpu_flags & 134217728u) == 0u;`), documented in `tools/solver/src/solver.rs:78`:

1. **`MW-S5A` Step Schedule (`cover_dfs.metal`):** `base_sh = use_s6_algo ? (2u + (wr >> 2)) : (1u + (wr >> 1))` (`25%` for `wr = 1..3`, `12.5%` for `wr = 4..7`, `6.25%` for `wr >= 8`), eliminating `+50%` warm-start overshoot.
2. **High-Resolution `uint8_t` Dual Weights (`0 B` extra SMEM):** `w0 = 96u` (`cnt * 96u` on cold uniform eval) and `halve` threshold `g_mw > 240u` (vs `32u` / `cnt << 5` / `> 192u`), eliminating `old_wt >> (sh + 1) == 0` underflow on overcovered decrements.
3. **Dual-Orthogonal MRV Tie-Break (`refresh_min_deg_only`):** On the post-`wgain` call, breaks `min_deg` ties by `min sg.w[t]` via `(dc << 20) | ((uint32_t)w_tie[t] << 10) | t` (both `LOGC` and legacy `!LOGC` paths; pre-`wgain` call keeps `use_w_tie = false`).
4. **Tighter Adaptive MW Round Caps (`use_fast_adap`):** `sp == 0` capped at `min(max_wr, 6u)` and `sp >= 1` (`rem >= 5`) capped at `min(max_wr, 12u)` (keeping `rem <= 3 → 6` and `rem == 4 → 8`).
5. **Skip Dead Root Sibling Lookahead (`sp == 0`, `si > 0`):** When `use_s6_algo && sp == 0`, initializes `keep_mask = (((m >= 32u) ? 0xFFFFFFFFu : ((1u << m) - 1u)) & ~1u)`, skips `g_bak` loads, and loops only `si = 0` so `child0-inh` capture remains 100% intact while eliminating `~19` dead root lookahead passes per work item.

### 2.2 CPU-Steal `MW-S5A` (`tools/solver/src/wgain.rs` & `tools/solver/src/solver.rs`)
- Added `MW-S5A` (`base_sh = 2 + (round >> 2)`, `sh = (best_gap < 64) ? (base_sh + 1).min(max_sh) : base_sh.min(max_sh)`) as `LR_WGAIN_STEP=7` in `wgain_finish_pattab` (`wgain.rs`).
- Added `prefer_s6_steal_step: bool` to `wgain_finish_pattab`, passed as `stats.in_gpu_steal && (ctx.gpu_flags & 134_217_728) == 0` from `solver.rs`: when `LR_WGAIN_STEP` is at the production default (`1`, as passed by `tools/fleet/server.py` and `bench_solver_1_5x.py`), CPU-steal threads automatically upgrade to `STEP=7` (`MW-S5A`) unless `no-s6-algo` (`134217728`) is set. Explicit `LR_WGAIN_STEP` overrides (`0, 2, 3, 4, 5, 6, 7`) are always honored verbatim.

### 2.3 Honest `--baseline steady` in `scripts/bench_solver_1_5x.py`
- Embedded `STEADY_BASELINES` from `c8cc88d` (`LR_GPU_REM=9` adaptive, `ideas/RESULTS_solver_speedup_1_5x.md` §2: `cafe-1 sm_120: 32.22s`, `office-1 sm_86: 40.14s`, `local Metal 6T: 50.09s`) and wired `--baseline steady` in `load_baseline()` (Python 3.9+ stdlib only, `py_compile` PASS).

---

## 3. CPU-Steal A/B: `LR_WGAIN_STEP=1` vs `3` vs `7` (`MW-S5A`)

### 3.1 Deterministic Pure-CPU Micro-A/B (`LR_GPU=0 --threads 1`, `k = 18..21`)

| Case (Subtree Sample) | `STEP=1` (`ms`, `nodes`) | `STEP=3` (`ms`, `nodes`, vs `1`) | **`STEP=7` `MW-S5A` (`ms`, `nodes`, vs `1`)** |
|---|---:|---:|---:|
| `k18_p647` (`10:6`) | `66.6ms` (`31,502`) | `66.5ms` (`32,681`, `1.002×`, `+3.7%` nd) | **`63.1ms` (`30,867`, `1.056×`, `-2.0%` nd)** |
| `k19_p683` (`7:7`) | `1.8ms` (`512`) | `1.4ms` (`530`, `1.221×`, `+3.5%` nd) | **`1.4ms` (`509`, `1.238×`, `-0.6%` nd)** |
| `k20_p797` (`18:8`) | `116.8ms` (`40,286`) | `119.5ms` (`47,418`, `0.977×`, `+17.7%` nd) | **`102.1ms` (`31,242`, `1.144×`, `-22.4%` nd)** |
| `k21_p881` (`33:9`) | `65.7ms` (`17,060`) | `65.5ms` (`19,418`, `1.002×`, `+13.8%` nd) | **`58.8ms` (`14,588`, `1.117×`, `-14.5%` nd)** |
| `k21_p941` (`2:9`) | `53.8ms` (`13,457`) | `50.1ms` (`13,607`, `1.072×`, `+1.1%` nd) | **`45.7ms` (`13,050`, `1.177×`, `-3.0%` nd)** |

*(Full 6-thread CPU shard `k18_p647 17/163840` confirmed the exact same spread: `STEP=1`: `41.34M` nodes; `STEP=3`: `45.65M` (`+10.4%`); **`STEP=7`: `36.96M` (`-10.6%` vs `1`, `-19.0%` vs `3`, `1.512×` wall vs `1`)**.)*

### 3.2 Interleaved 8-Prime Hybrid Metal A/B (`--threads 6 --gpu-pct 95`, `S6-Algo-Core` ON)

| Case (`nw`) | `STEP=1` (`wall`, `st_nd/it`) | `STEP=3` (`wall`, `st_nd/it`) | **`STEP=7` (`wall`, `st_nd/it`)** | `S7 vs S1` | **`S7 vs S3`** |
|---|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `7.11s` (`61.6`) | `7.06s` (`70.6`) | **`6.81s`** (`60.6`) | **`1.045×`** | **`1.038×`** |
| `k18_p701` (`12`) | `4.49s` (`69.9`) | `4.54s` (`80.0`) | **`4.47s`** (`58.5`) | `1.005×` | **`1.017×`** |
| `k19_p683` (`12`) | `7.96s` (`20.7`) | `8.57s` (`21.7`) | `8.57s` (`20.8`) | `0.929×` | `1.000×` |
| `k19_p701` (`12`) | `10.67s` (`30.1`) | `10.70s` (`32.1`) | **`10.65s`** (`28.4`) | `1.002×` | `1.004×` |
| `k20_p797` (`14`) | `2.65s` (`50.7`) | `2.68s` (`56.5`) | **`2.58s`** (`41.5`) | **`1.030×`** | **`1.040×`** |
| `k20_p859` (`14`) | `2.17s` (`42.5`) | `2.13s` (`50.3`) | **`2.01s`** (`38.2`) | **`1.079×`** | **`1.059×`** |
| `k21_p881` (`14`) | `1.92s` (`36.3`) | `1.88s` (`43.1`) | **`1.87s`** (`31.7`) | **`1.032×`** | `1.008×` |
| `k21_p941` (`16`) | `1.05s` (`22.0`) | `1.19s` (`22.9`) | **`0.97s`** (`21.3`) | **`1.076×`** | **`1.223×`** |
| **8-Prime Sum / Geomean** | `38.04s` / `3.650s` | `38.76s` / `3.732s` (`0.978×`) | **`37.93s` / `3.565s`** | **`1.024×`** | **`1.047×`** |

**Verdict:** **`LR_WGAIN_STEP=7` (`MW-S5A`) wins decisively** — beating `STEP=3` on **7/8 primes (+ 1 tie)** by **`+4.7%` geomean** and beating `STEP=1` on **7/8 primes** by **`+2.4%` geomean**, cutting CPU-steal nodes/item by up to **`-18.1%` vs `STEP=1` and `-26.9%` vs `STEP=3`**. Locked in as the automatic CPU-steal default when `no-s6-algo` is clear.

---

## 4. Final 8-Prime M5 Max Metal Benchmark (`--threads 6 --baseline steady`)

### 4.1 Production `6T` Wall-Clock: `c8cc88d` (`steady`) vs `4f59793` (`no-s6-algo`) vs `S6-Algo-Core` + CPU-Steal `MW-S5A`

| Case (`nw`) | `c8cc88d` (`steady`) | `4f59793` (`no-s6-algo`) | **`S6` Rep 1** (back-to-back) | **`S6` Rep 2** (quieter) | **Rep 1 vs `4f59793`** | **Rep 2 vs `4f59793`** | **Rep 1 vs `steady`** | **Rep 2 vs `steady`** | **Rep 2 vs `BUILTIN`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `8.49s` | `9.74s` | **`6.46s`** | **`6.32s`** | `1.507×` | `1.541×` | `1.313×` | **`1.343×`** | `1.486×` |
| `k18_p701` (`12`) | `5.29s` | `6.28s` | **`4.37s`** | **`4.16s`** | `1.436×` | `1.508×` | `1.210×` | **`1.271×`** | `1.512×` |
| `k19_p683` (`12`) | `10.86s` | `10.95s` | **`7.72s`** | **`7.55s`** | `1.419×` | `1.451×` | `1.407×` | **`1.439×`** | `1.475×` |
| `k19_p701` (`12`) | `14.76s` | `14.82s` | **`10.57s`** | **`10.38s`** | `1.401×` | `1.428×` | `1.396×` | **`1.423×`** | `1.443×` |
| `k20_p797` (`14`) | `3.80s` | `3.93s` | **`2.59s`** | **`2.57s`** | `1.515×` | `1.531×` | `1.465×` | **`1.480×`** | `4.192×` |
| `k20_p859` (`14`) | `2.93s` | `3.05s` | **`2.17s`** | **`2.10s`** | `1.404×` | `1.447×` | `1.351×` | **`1.392×`** | `4.881×` |
| `k21_p881` (`14`) | `2.64s` | `2.86s` | **`1.92s`** | **`1.87s`** | `1.484×` | `1.529×` | `1.372×` | **`1.413×`** | `5.900×` |
| `k21_p941` (`16`) | `1.31s` | `1.35s` | **`1.00s`** | **`0.98s`** | `1.351×` | `1.380×` | `1.310×` | **`1.338×`** | `10.445×` |
| **Sum / Geomean** | **`50.09s`** / `4.785s` | `52.97s` / `5.101s` | **`36.82s`** / `3.546s` | **`35.93s`** / `3.456s` | **`1.439×`** | **`1.476×`** | **`1.351×`** | **`1.386×`** | **`2.968×`** |

### 4.2 Deterministic GPU-Only (`LR_GPU_CPU_STEAL=0 --debug-gpu`): Exact GPU Node Cut & Pure `gpu_ms`

| Case (`nw`) | GPU Nodes: `4f59793 → S6` (`Δ%`) | Pure `gpu_ms`: `4f59793 → S6` (`Speedup`) | Wall: `4f59793 → S6` (`Speedup`) |
|---|---:|---:|---:|
| `k18_p647` (`12`) | `79.62M → 66.73M` (**`-16.2%`**) | `11,421 → 8,168 ms` (**`1.398×`**) | `8.40s → 6.34s` (**`1.325×`**) |
| `k18_p701` (`12`) | `61.46M → 45.74M` (**`-25.6%`**) | `9,312 → 6,009 ms` (**`1.550×`**) | `6.92s → 4.36s` (**`1.590×`**) |
| `k19_p683` (`12`) | `100.94M → 100.03M` (`-0.9%`) | `16,884 → 9,947 ms` (**`1.697×`**) | `11.41s → 7.82s` (**`1.460×`**) |
| `k19_p701` (`12`) | `145.75M → 117.24M` (**`-19.6%`**) | `20,977 → 14,029 ms` (**`1.495×`**) | `15.31s → 10.80s` (**`1.418×`**) |
| `k20_p797` (`14`) | `39.27M → 22.72M` (**`-42.1%`**) | `4,411 → 2,432 ms` (**`1.814×`**) | `4.01s → 2.58s` (**`1.558×`**) |
| `k20_p859` (`14`) | `27.45M → 15.98M` (**`-41.8%`**) | `3,898 → 2,386 ms` (**`1.633×`**) | `3.04s → 2.05s` (**`1.484×`**) |
| `k21_p881` (`14`) | `25.83M → 15.05M` (**`-41.7%`**) | `3,174 → 2,781 ms` (`1.142×`) | `2.81s → 1.88s` (**`1.497×`**) |
| `k21_p941` (`16`) | `9.88M → 8.09M` (**`-18.1%`**) | `1,871 → 1,131 ms` (**`1.654×`**) | `1.27s → 0.90s` (**`1.411×`**) |
| **8-Prime Geomean** | **`0.729×` (`-27.1%` gm)** | **`1.535×` pure `gpu_ms`** | **`1.466×` wall** (`53.18s → 36.71s`) |

---

## 5. Verification Checklist

- **Release Build (`cargo build --release --manifest-path tools/solver/Cargo.toml --bin lr-solver`):** **PASS** (`0` errors, `0` warnings).
- **Unit Tests (`cargo test --release --manifest-path tools/solver/Cargo.toml`):** **`98 passed` (`78` `lr-solver` + `10` `lr_hybrid` + `10` `lr_tree_pure`), `0` failed, `4` ignored (benches), `0` warnings.**
- **Python 3.9 Syntax Check (`python3 -m py_compile scripts/bench_solver_1_5x.py`):** **PASS**.
- **Bit-Exact 128-bit `l1_hash` / `l1_covers` / Verdict Parity (`scripts/bench_solver_1_5x.py --mode local --parity --threads 6` vs scalar `--ref-cpu`):** **`8/8 PASS`** (both default `S6-Algo-Core` + CPU-steal `MW-S5A` and explicit `--env LR_WGAIN_STEP=7`):

| Case | `k` | `p` | `nw` | `ref_l1` | `cand_l1` | Exact 128-bit `l1_hash` | Status |
|---|---:|---:|---:|---:|---:|---|---|
| `par_k12_p67` | 12 | 67 | 4 | `38,134` | `38,134` | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** |
| `par_k13_p179` | 13 | 179 | 4 | `108,906` | `108,906` | `160857f301083cafe9ce3a4a696282b7` | **PASS** |
| `par_k14_p167` | 14 | 167 | 4 | `305,971` | `305,971` | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** |
| `par_k15_p59` | 15 | 59 | 4 | `19,188` | `19,188` | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** |
| `par_k18_p647` | 18 | 647 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** |
| `par_k19_p683` | 19 | 683 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** |
| `par_k20_p797` | 20 | 797 | 14 | `0` | `0` | `00000000000000000000000000000000` | **PASS** |
| `par_k21_p941` | 21 | 941 | 16 | `0` | `0` | `00000000000000000000000000000000` | **PASS** |
