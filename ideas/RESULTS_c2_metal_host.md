# Campaign C Wave C2 — Metal `F_A_top3_rtv`, Host Tail-Drain (`solver.rs`), `LR_C1_WGAIN` (`wgain.rs`) & `--baseline s6`

**Worker:** `c2-metal-host-algo`  
**Spec References:** [`ideas/RESEARCH_c1_algo_30pct.md`](RESEARCH_c1_algo_30pct.md) §4, [`ideas/RESEARCH_c1_cuda_sass_30pct.md`](RESEARCH_c1_cuda_sass_30pct.md) §7  
**Owned Files Modified / Created:**
- `tools/solver/metal/cover_dfs.metal`
- `tools/solver/src/solver.rs`
- `tools/solver/src/wgain.rs`
- `scripts/bench_solver_1_5x.py`
- `ideas/RESULTS_c2_metal_host.md`

*(Zero edits to `tools/solver/cuda/**`, Lean files, or `tools/fleet/fleet.db`; zero personal usernames; no `git push`.)*

---

## 1. Executive Summary

We landed the full **`F_A_top3_rtv`** algorithmic & dataflow stack on Apple Metal (`tools/solver/metal/cover_dfs.metal`), implemented the **`c1_final_host`** CUDA tail-drain & CPU-steal straggler fix (`tools/solver/src/solver.rs`), wired the env-gated **`LR_C1_WGAIN`** CPU-steal upgrade (`tools/solver/src/wgain.rs`, default `OFF` pending 19T Windows A/B), and added **`--baseline s6`** (`4095d41` anchor) to `scripts/bench_solver_1_5x.py`.

On Apple M5 Max (`--threads 6 --gpu-pct 95`, warm Metal binary archives, strictly interleaved direction-reversed 2-rep A/B vs unmodified `4095d41`):

| Suite / Mode (Apple M5 Max Metal, `--threads 6 --gpu-pct 95`) | `4095d41` Base (`min` / `avg`) | **`C2 Metal`** (`min` / `avg`) | **Wall Speedup (`min` sum / gm)** | **Wall Speedup (`avg` sum / gm)** | **Pure `gpu_ms` Speedup (sum / gm)** | **GPU Nodes `Δ` (sum / gm)** | Regressions |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Prod `6T` (`LR_GPU_CPU_STEAL=1`, interleaved 2-rep)** | `36.05s` / `36.62s` | **`30.25s`** / **`30.57s`** | **`1.192×` / `1.191×`** | **`1.198×` / `1.200×`** | **`1.382×` / `1.410×`** (`45.46s → 32.90s`) | `-0.46%` / `-1.63%` | **`0/8`** |
| **Deterministic `--gpu-only` (`LR_GPU_CPU_STEAL=0`, interleaved 2-rep)** | `40.19s` / `40.42s` | **`33.07s`** / **`33.32s`** | **`1.215×` / `1.209×`** | **`1.213×` / `1.211×`** | **`1.235×` / `1.248×`** (`49.97s → 40.47s`) | **`-3.57%` / `-4.21%`** | **`0/8`** |
| **`bench_solver_1_5x.py --baseline s6` (`35.93s` recorded anchor)** | `35.93s` | **`31.28s`** | **`1.149×` sum / `1.161×` gm** | — | — | — | **`0/8`** |

- **Metal SMEM reduction verified via `LR_GPU_DEBUG=1` (`staticTGMem` per 4-SG threadgroup):**
  - `cover_dfs_fast_nw12`: `10,768 B →` **`9,136 B`** (**`-1,632 B/TG` = `-408 B/SG`**)
  - `cover_dfs_fast_nw14`: `12,176 B →` **`10,288 B`** (**`-1,888 B/TG` = `-472 B/SG`**)
  - `cover_dfs_fast_nw16`: `13,584 B →` **`11,440 B`** (**`-2,144 B/TG` = `-536 B/SG`**)
- **`Rprop1` Metal A/B verdict:** **CLEAN NO-GO** — cuts GPU nodes `-3.60%` gm, but regresses wall-clock on **all `8/8` primes** (`28.43s → 29.54s`, `0.962×` sum / `0.961×` gm). Rejected; clean `F_A_top3_rtv` shipped.
- **Verification:** `py_compile` PASS, `cargo test --release` **`98/98 PASS` (`0` warnings)**, `bench_solver_1_5x.py --parity` **`8/8 PASS`** bit-exact 128-bit `l1_hash` vs `--ref-cpu` (for both `LR_C1_WGAIN=0` and `LR_C1_WGAIN=1`).

---

## 2. Implementation Summary

### 2.1 `tools/solver/metal/cover_dfs.metal` (`F_A_top3_rtv` + Full SMEM Deletion)
1. **`F3_u16` Packed Lane-Private `uint16_t` Duals & 2-Tier Gap Step (`-384..-512 B/SG` SMEM):**
   - Deleted `uint8_t w[MAX_H]` from `FastSgScratch` completely (`w_pack_get` / `w_pack_set` helpers over lane-private `uint32_t w_pack[(NW + 1u) >> 1]`).
   - Upgraded `w0 = 512u`, `w_max = 16383u`, `halve > 12288u`, and 2-tier fine gap-adaptive step `sh = min(2u + (wr >> 2) + (best_gap < 64u) + (best_gap < 20u), 6u)`.
   - Updated both `refresh_min_deg_only` (for pre-`wgain` / `!LOGC`) and new `refresh_min_deg_regw` (direct `alive_w` + register `w_pack` for post-`wgain` `LOGC`).
2. **`reg_topv` Register-Resident `top_v[0..31]` (`-24 B/SG` SMEM):**
   - Deleted `uint16_t top_v[12]` from `FastSgScratch`; `extract_top_rem_sparse` writes `my_top_v_out` in lane `r` and the MW loop reads up to `ntop = min(F.rem, 32u)` via `simd_shuffle(my_top_v, (ushort)r)`, fixing the `rem > 12` subgradient truncation bug.
3. **`no-cvu` Dual-Gain Sibling Ordering:**
   - Replaced the `O(m × NW)` `cvu` popcount loop with `g_key = min(gv >> 4, 131071u)` DESC sorting using already-loaded `sg.g[v]`.
4. **Zero-Bloat Dataflow (`B1-symdiff` + `D(prev) Δ D(cur)` Direct LA + `TOP3_EXTRACT`):**
   - `B1-symdiff` tracks `(g_uc_lane, g_sum_w, g_valid)` across `pre_r0_warm`, `wr == 0`, halving, and sibling LA (with safe `g_valid = false` invalidation if `!pre_any_uc && n_pre_ch > 0u`).
   - Direct sibling-to-sibling `D(prev) Δ D(cur)` lookahead deletes `int32_t g_bak[NW]` (`-12..-16` regs/lane).
   - `TOP3_EXTRACT` maintains `(b1, b2, b3)` per lane (`lane_wins >= 3u` refill threshold) in `extract_top_rem_sparse`.

### 2.2 `tools/solver/src/solver.rs` (`c1_final_host` Tail-Drain & CPU-Steal Straggler Fix)
- Raised CUDA default `GPU_STEPS` to `2_048` (`#[cfg(feature = "cuda")]`), keeping `1_024` on Metal (`#[cfg(not(feature = "cuda"))]`) and honoring explicit `LR_GPU_STEPS`.
- Added env-overridable `LR_GPU_TAIL_FLOOR` (default `32_768`, hoisted once outside `std::thread::scope` under `#[cfg(feature = "cuda")]`; `0` cleanly restores legacy behavior).
- In CUDA GPU batch sizing (`st.top_done`), removed the `flen < 32_768 → step_budget = min(384)` throttle and took `flen.min(cap)` (`100%` of tail frontier) whenever `flen <= gpu_tail_floor`.
- In CUDA CPU-steal worker (`st.top_done && st.gpu_batches_launched > 0`), set `min_frontier = if back_rem >= 7 { gpu_tail_floor.max(1) } else { (gpu_tail_floor / 4).max(1) }` to eliminate late scalar-CPU `rem >= 7` stragglers while keeping full steady-state CPU steal.
- Verified `0` regressions on Metal `6T` and `0` compiler warnings.

### 2.3 `tools/solver/src/wgain.rs` (`LR_C1_WGAIN` Toggle)
- Wired cached `OnceLock<bool>` toggle `LR_C1_WGAIN` (default `OFF` until 19T Windows A/B confirms a net win). When enabled (`LR_C1_WGAIN=1`), upgrades `w0_cold` to `256u16.min(w_rescale_thresh)`, enables the 2-tier `sh <= 6` gap step for `step_mode == 7 && !u8_mode`, and enables gap-proportional stall (`<24 → 1`, `<64 → 4`, `>=64 → 8`). Verified `8/8 PASS` parity with both `LR_C1_WGAIN=0` and `LR_C1_WGAIN=1`.

### 2.4 `scripts/bench_solver_1_5x.py` (`--baseline s6`)
- Added `S6_BASELINES` embedding the `4095d41` Wave S6 anchor across all 3 platforms (`local`: `35.93s`, `cafe-1`: `21.48s` (`21.47s` 2-dp sum), `office-1`: `28.92s`) alongside existing `steady` (`c8cc88d`) and `builtin` (`Phase-1 rem=8`).

---

## 3. Full 8-Prime Apple M5 Max Metal Benchmark vs `4095d41`

All interleaved runs pre-warmed `nw12/14/16` Metal binary archives and ran strictly direction-reversed A/B (`rep 1: 4095d41 → C2`, `rep 2: C2 → 4095d41`, `--threads 6 --gpu-pct 95`, GPU asserted `"Apple M5 Max"`).

### 3.1 Production `6T` (`LR_GPU_CPU_STEAL=1`, Interleaved 2-Rep vs `4095d41`)

| Prime | `nw` | `4095d41` `min_s` | **`C2` `min_s`** | `min` Speedup | `4095d41` `avg_s` | **`C2` `avg_s`** | `avg` Speedup | `4095d41` `gpu_s` | **`C2` `gpu_s`** | `gpu` Speedup |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` | 12 | 6.12s | **5.35s** | **1.143×** | 6.26s | **5.39s** | **1.163×** | 8.22s | **5.85s** | **1.405×** |
| `k18_p701` | 12 | 4.18s | **3.49s** | **1.199×** | 4.26s | **3.55s** | **1.200×** | 5.54s | **3.78s** | **1.464×** |
| `k19_p683` | 12 | 7.70s | **6.40s** | **1.204×** | 7.75s | **6.46s** | **1.200×** | 9.56s | **7.57s** | **1.263×** |
| `k19_p701` | 12 | 10.61s | **8.79s** | **1.207×** | 10.75s | **8.89s** | **1.209×** | 12.33s | **9.20s** | **1.341×** |
| `k20_p797` | 14 | 2.57s | **2.20s** | **1.168×** | 2.63s | **2.22s** | **1.182×** | 3.91s | **2.39s** | **1.632×** |
| `k20_p859` | 14 | 2.02s | **1.71s** | **1.183×** | 2.05s | **1.74s** | **1.183×** | 2.02s | **1.63s** | **1.238×** |
| `k21_p881` | 14 | 1.92s | **1.51s** | **1.270×** | 1.96s | **1.52s** | **1.292×** | 2.69s | **1.53s** | **1.758×** |
| `k21_p941` | 16 | 0.94s | **0.81s** | **1.158×** | 0.96s | **0.81s** | **1.174×** | 1.19s | **0.94s** | **1.267×** |
| **8-Prime Sum** | — | **36.05s** | **30.25s** | **1.192×** | **36.62s** | **30.57s** | **1.198×** | **45.46s** | **32.90s** | **1.382×** |
| **8-Prime Geomean** | — | — | — | **1.191×** | — | — | **1.200×** | — | — | **1.410×** |

### 3.2 Deterministic `--gpu-only` (`LR_GPU_CPU_STEAL=0`, Interleaved 2-Rep vs `4095d41`)

| Prime | `nw` | `4095d41` `min_s` | **`C2` `min_s`** | `min` Speedup | `4095d41` `avg_s` | **`C2` `avg_s`** | `avg` Speedup | `4095d41` `gpu_s` | **`C2` `gpu_s`** | `gpu` Speedup | `4095d41` `gpu_nodes` | **`C2` `gpu_nodes`** | Node `Δ` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` | 12 | 6.91s | **5.68s** | **1.217×** | 6.95s | **5.80s** | **1.198×** | 7.11s | **6.80s** | **1.045×** | 65,530,799 | 62,011,477 | -5.37% |
| `k18_p701` | 12 | 4.84s | **3.93s** | **1.232×** | 4.86s | **3.95s** | **1.230×** | 5.70s | **4.70s** | **1.212×** | 45,446,775 | 43,087,732 | -5.19% |
| `k19_p683` | 12 | 8.48s | **6.91s** | **1.227×** | 8.49s | **6.93s** | **1.224×** | 12.31s | **9.15s** | **1.346×** | 98,638,778 | 98,104,535 | -0.54% |
| `k19_p701` | 12 | 11.74s | **9.67s** | **1.214×** | 11.80s | **9.68s** | **1.219×** | 15.36s | **12.31s** | **1.248×** | 115,465,325 | 111,438,578 | -3.49% |
| `k20_p797` | 14 | 2.91s | **2.49s** | **1.171×** | 2.92s | **2.51s** | **1.162×** | 2.81s | **2.35s** | **1.193×** | 22,721,349 | 21,297,485 | -6.27% |
| `k20_p859` | 14 | 2.26s | **1.84s** | **1.230×** | 2.28s | **1.87s** | **1.222×** | 2.88s | **2.14s** | **1.345×** | 15,975,692 | 15,000,947 | -6.10% |
| `k21_p881` | 14 | 2.07s | **1.75s** | **1.187×** | 2.11s | **1.76s** | **1.198×** | 2.34s | **2.05s** | **1.146×** | 15,049,863 | 14,100,557 | -6.31% |
| `k21_p941` | 16 | 0.98s | **0.82s** | **1.196×** | 1.02s | **0.82s** | **1.240×** | 1.46s | **0.97s** | **1.509×** | 8,092,043 | 8,080,033 | -0.15% |
| **8-Prime Sum** | — | **40.19s** | **33.07s** | **1.215×** | **40.42s** | **33.32s** | **1.213×** | **49.97s** | **40.47s** | **1.235×** | **386.9M** | **373.1M** | **-3.57%** |
| **8-Prime Geomean** | — | — | — | **1.209×** | — | — | **1.211×** | — | — | **1.248×** | — | — | **-4.21%** |

### 3.3 `scripts/bench_solver_1_5x.py --baseline s6` Transcript (`--threads 6 --gpu-pct 95`)

```text
=== Track G Production Benchmark Suite (mode=local bin=tools/solver/target/release/lr-solver threads=6 gpu_pct=95) ===
case         k    p   nw  wall_s       nodes    M_n/s batches  l1_cov  verdict  speedup l1_hash[:12]
----------------------------------------------------------------------------------------------------
k18_p647    18  647   12    5.52    68510290    12.42      31       0    EMPTY   1.146x 000000000000
k18_p701    18  701   12    3.67    45463702    12.39      24       0    EMPTY   1.133x 000000000000
k19_p683    19  683   12    6.59   104160137    15.80      76       0    EMPTY   1.146x 000000000000
k19_p701    19  701   12    9.10   118311611    13.00      59       0    EMPTY   1.141x 000000000000
k20_p797    20  797   14    2.26    22147086     9.81      16       0    EMPTY   1.139x 000000000000
k20_p859    20  859   14    1.77    15613319     8.82      15       0    EMPTY   1.186x 000000000000
k21_p881    21  881   14    1.56    14659751     9.40      16       0    EMPTY   1.198x 000000000000
k21_p941    21  941   16    0.82     8459272    10.34      23       0    EMPTY   1.198x 000000000000
----------------------------------------------------------------------------------------------------
SUMMARY: sum_wall=31.28s geomean_wall=2.978s geomean_rate=11.30M/s geomean_speedup=1.161x
```

---

## 4. `Rprop1` Metal A/B Test (`F_A_top3_rtv` vs `+Rprop1`, Rejected)

Interleaved 2-rep 8-prime Metal A/B (`--threads 6 --gpu-pct 95`, `steal=1`) comparing shipped `F_A_top3_rtv` vs an out-of-tree `F_A_top3_rtv + Rprop1` (1-reg packed `prev_dir_lane` damp-only Rprop + gap-proportional stall):

| Prime | `F_A_top3_rtv` `min_s` | `+Rprop1` `min_s` | Speedup | `F_A_top3_rtv` `avg_s` | `+Rprop1` `avg_s` | `gpu_nodes` `Δ` | Verdict |
|---|---:|---:|---:|---:|---:|---:|---|
| `k18_p647` | **4.60s** | 4.95s | 0.931× | **4.85s** | 5.14s | -0.90% | Regressed |
| `k18_p701` | **3.30s** | 3.43s | 0.961× | **3.34s** | 3.45s | -3.37% | Regressed |
| `k19_p683` | **6.12s** | 6.39s | 0.959× | **6.14s** | 6.39s | -0.28% | Regressed |
| `k19_p701` | **8.45s** | 8.64s | 0.977× | **8.52s** | 8.70s | -1.45% | Regressed |
| `k20_p797` | **2.11s** | 2.12s | 0.993× | **2.14s** | 2.14s | -8.43% | Regressed |
| `k20_p859` | **1.64s** | 1.71s | 0.962× | **1.67s** | 1.71s | -6.20% | Regressed |
| `k21_p881` | **1.44s** | 1.48s | 0.975× | **1.45s** | 1.49s | -6.62% | Regressed |
| `k21_p941` | **0.77s** | 0.82s | 0.935× | **0.78s** | 0.82s | -1.20% | Regressed |
| **8-Prime Total** | **28.43s** | **29.54s** | **0.962× sum / 0.961× gm** | **28.91s** | **29.85s** (`0.968×`) | **-2.06% sum / -3.60% gm** | **NO-GO (Rejected)** |

---

## 5. Verification Transcripts

### 5.1 Python Syntax & Rust Release Build / Unit Tests
- **`python3 -m py_compile scripts/bench_solver_1_5x.py`:** **PASS** (`PY_COMPILE_OK`).
- **`cargo build --release --manifest-path tools/solver/Cargo.toml --bin lr-solver`:** **PASS** (`0` errors, `0` warnings).
- **`cargo test --release --manifest-path tools/solver/Cargo.toml`:** **`98 passed; 0 failed; 4 ignored; 0 warnings`**
  - `lr-solver`: `78 passed; 0 failed; 4 ignored` (`226.31s`)
  - `lr_hybrid`: `10 passed; 0 failed; 0 ignored` (`9.83s`)
  - `lr_tree_pure`: `10 passed; 0 failed; 0 ignored` (`8.47s`)

### 5.2 Bit-Exact 128-Bit `l1_hash` Parity (`8/8 PASS` Default + `8/8 PASS` `LR_C1_WGAIN=1`)

#### Default (`LR_C1_WGAIN=0`):
```text
=== Parity Check vs --ref-cpu (local, candidate=tools/solver/target/release/lr-solver, ref_cpu_local=/tmp/c2_metal_base/lr-solver) ===
case             k    p   nw   ref_s  cand_s     ref_l1    cand_l1                            l1_hash   status
--------------------------------------------------------------------------------------------------------------
par_k12_p67     12   67    4    0.54    1.57      38134      38134   56a4b80cf2739445ccfbac02baed4baf     PASS
par_k13_p179    13  179    4    2.70    0.14     108906     108906   160857f301083cafe9ce3a4a696282b7     PASS
par_k14_p167    14  167    4    3.89    0.76     305971     305971   8cb8eb612d43fe9bde96df4d15cd896a     PASS
par_k15_p59     15   59    4   10.32    9.06      19188      19188   fb35b57f92024ce8929571e8c8eeac12     PASS
par_k18_p647    18  647   12    0.10    0.01          0          0   00000000000000000000000000000000     PASS
par_k19_p683    19  683   12    0.00    0.01          0          0   00000000000000000000000000000000     PASS
par_k20_p797    20  797   14    0.26    0.02          0          0   00000000000000000000000000000000     PASS
par_k21_p941    21  941   16    0.19    0.01          0          0   00000000000000000000000000000000     PASS
Parity summary: 8/8 PASS
```

#### With `LR_C1_WGAIN=1`:
```text
=== Parity Check vs --ref-cpu (local, candidate=tools/solver/target/release/lr-solver, ref_cpu_local=/tmp/c2_metal_base/lr-solver) ===
case             k    p   nw   ref_s  cand_s     ref_l1    cand_l1                            l1_hash   status
--------------------------------------------------------------------------------------------------------------
par_k12_p67     12   67    4    0.55    0.42      38134      38134   56a4b80cf2739445ccfbac02baed4baf     PASS
par_k13_p179    13  179    4    2.66    0.14     108906     108906   160857f301083cafe9ce3a4a696282b7     PASS
par_k14_p167    14  167    4    3.80    0.74     305971     305971   8cb8eb612d43fe9bde96df4d15cd896a     PASS
par_k15_p59     15   59    4   10.21    8.12      19188      19188   fb35b57f92024ce8929571e8c8eeac12     PASS
par_k18_p647    18  647   12    0.10    0.01          0          0   00000000000000000000000000000000     PASS
par_k19_p683    19  683   12    0.00    0.00          0          0   00000000000000000000000000000000     PASS
par_k20_p797    20  797   14    0.26    0.02          0          0   00000000000000000000000000000000     PASS
par_k21_p941    21  941   16    0.18    0.01          0          0   00000000000000000000000000000000     PASS
Parity summary: 8/8 PASS
```
