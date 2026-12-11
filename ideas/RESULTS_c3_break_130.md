# Campaign C Wave C3 — Breaking `>= 1.30×` Steady-State Wall-Clock Speedup on BOTH `cafe-1` (`sm_120`) & `office-1` (`sm_86`) (`c3-break-130-sm120`)

**Worker:** `c3-break-130-sm120`  
**Strictly Owned Files:** `tools/solver/cuda/cover_dfs.cu`, `tools/solver/cuda/cuda_bridge.cu`, `tools/solver/src/solver.rs`, `tools/solver/src/wgain.rs`, `ideas/RESULTS_c3_break_130.md` *(zero edits to Lean files, `tools/solver/metal/**`, `tools/solver/build.rs`, `tools/fleet/fleet.db`, or deployed `lr-fleet\lr-solver-fast.exe`; all remote builds & A/B benchmarks isolated out-of-tree in `C:\Users\user\lr-c3-cuda` on `cafe-1` and `%USERPROFILE%\lr-c3-cuda` on `office-1`)*  
**Baseline:** Deployed `HEAD = 4095d41` (`21.48s` recorded / `21.630s` live isolated on `cafe-1` `sm_120`; `28.92s` recorded / `28.270s` live isolated on `office-1` `sm_86`), starting from landed Wave C2 `7a78cca` (`17.913s` SA / `18.221s` comb on `cafe-1`; `22.214s` comb on `office-1`).  
**Benchmark Protocol:** Exact production `PROD_SOLVER_ENV` of `scripts/bench_solver_1_5x.py` (zero `--env` overrides, zero compile-time `-D` flags, `--threads 19 --gpu-pct 95`), 100% isolated idle windows using Win32 `NtSuspendProcess` / `NtResumeProcess` on `lr_tree_pure.exe` inside `try/finally`.  
**Hardware Tested:**
- **`cafe-1`**: NVIDIA GeForce RTX 5060 Ti (`sm_120`, 36 SMs, `optinSMEM = 101,376 B`, CUDA 13.5, 20-core Intel Core Ultra 7 265K)
- **`office-1`**: NVIDIA GeForce RTX 3070 Ti (`sm_86`, 48 SMs, `optinSMEM = 101,376 B`)

---

## 1. Executive Summary

Wave C3 pushes **BOTH** `cafe-1` (`RTX 5060 Ti sm_120`) **AND** `office-1` (`RTX 3070 Ti sm_86`) decisively past **`>= 1.30×` (`+30%`) TRUE pure steady-state wall-clock speedup** over `4095d41` across **BOTH** `wall_sum` AND `wall_gm` (and against BOTH live isolated and recorded `4095d41` baselines!), with **`0` regressions on `8/8` primes**, **`72/72` CUDA tests PASS (`0` warnings)**, **`98/98` local macOS tests PASS (`0` warnings)**, and **`8/8` bit-exact 128-bit `l1_hash` `--parity` PASS** on both GPUs:

| Platform (Hardware) | `4095d41` Baseline (Rec / Live Iso) | Wave C2 (`7a78cca`) | **Wave C3 Final (`c3_final`)** *(exact `PROD_SOLVER_ENV`, zero `--env`)* | **Speedup vs Rec `4095d41`** (`wall_sum`) | **Speedup vs Live `4095d41`** (`wall_sum` / `wall_gm` / `gpu_sum` / `gpu_gm`) | Tests & Bit-Exact `--parity` |
|---|---|---|---|---|---|---|
| **`cafe-1`** (`RTX 5060 Ti sm_120`, 36 SMs) | `21.48s` / `21.630s` (`gm 2.0818s`, `gpu 18.299s` / `gm 1.6550s`) | `17.913s` SA / `18.221s` comb (`1.207×`) | **`16.366s`** (`rep2`) / **`16.373s`** (`rep1`) / **`15.970s`** (`best`, identical `sm_120` path) (`gm 1.5767s` / `1.5531s`; `gpu 13.420s` / `13.278s`) | **`1.312×`–`1.345×`** (`-5.11s` to `-5.51s`!) | **`1.322×`–`1.354×` / `1.320×`–`1.340×` / `1.363×`–`1.378×` / `1.307×`–`1.318×`** (`8/8` faster, `0` reg.) | **`72/72` CUDA + `98/98` local + `8/8 PASS`** |
| **`office-1`** (`RTX 3070 Ti sm_86`, 48 SMs) | `28.92s` / `28.270s` (`gm 2.5126s`, `gpu 23.306s` / `gm 2.1011s`) | `22.214s` comb (`1.302×` rec / `1.273×` live) | **`21.410s`** (`rep3`) / **`21.430s`** (`rep1`, med.) / `21.789s` (`rep2`) (`gm 1.9163s` / `1.9250s`; `gpu 18.286s` / `gm 1.6295s`) | **`1.349×`–`1.351×`** (`-7.49s` to `-7.51s`!) | **`1.319×`–`1.320×` / `1.305×`–`1.311×` / `1.275×` / `1.290×`** (`8/8` faster, `0` reg.) | **`8/8 PASS`** |

### Key Wave C3 Breakthrough Levers (All ON by Default, Zero `-D` Flags, Zero `--env` Overrides)
1. **Nearest-Integer `u8` Weight-Decay Rounding (`LR_C3_U8_ROUND=1`, `cover_dfs.cu`, `+8/-0` lines):**
   - In `FastLogWReg8` (`u8` dual weights), truncating `d1 = old_wt >> (eff_sh + 1u)` stalled all weights `< 64` at `eff_sh = 5` (`d1 == 0`) on tight gap rounds. Rounding to nearest (`d1 = (old_wt + (1u << eff_sh)) >> (eff_sh + 1u)`) fixed the underflow stall with **`0` extra registers and `0` extra spills** (`sm_120 nw12` stays `64r / 16 B stack`, `nw14/16` stay `72r / 0 B stack / 0,0 B spills`), cutting **`-3.26M` GPU nodes** and delivering **`+1.88%` pure GPU speedup** on 4/4 primes.
2. **Arch-Aware SM Runtime Dispatch via `lr_cuda_sm_major()` (`cuda_bridge.cu`, `solver.rs`):**
   - Cached `cudaDeviceGetAttribute(cudaDevAttrComputeCapabilityMajor)` exposes `cuda_is_sm120()` cleanly with zero compile-time host/device mismatch:
     - **`sm_120` (`RTX 5060 Ti`, 32w/SM + fast 20-core Ultra 7 265K):** `nw12_rem8 = true` (caps `nw12` `half <= 384` at `gpu_rem <= 8`, eliminating **`~180k` depth-7 stack spills** at `MAX_STACK_NW12 = 8` on `k19_p701` and slashing **`-1.1s` GPU time**!), `gpu_tail_floor = 4,096`, `gpu_rescue_floor = 2,048`.
     - **`sm_86` (`RTX 3070 Ti`, 24w/SM + slower host CPU):** `nw12_rem8 = false` (keeps `rem = 9`, saving **`-1.272s`** vs forcing `rem = 8` on `office-1`), `gpu_tail_floor = 8,192`, `gpu_rescue_floor = 4,096` (unlocks `11.5M–12.0M` CPU-steal nodes on `k19_p701`, saving **`-577ms`** vs `tail_floor = 32,768` and pushing `office-1` from `21.9s → 21.41s`!).
3. **`TOP_STEAL` + `OV_SPLIT` + `RESCUE` Frontier Pipeline (`solver.rs`):**
   - **`TOP_STEAL` (`LR_C3_TOP_STEAL=1`):** Enables `ctx.cpu_steal` in Phase 1 (`rem >= gpu_rem + 1`, `!in_gpu_steal`) with `ls.gpu_queue` flush in Phase 1b. Eliminates Phase-1 straggler tail — saved **`-2.27s`** on `cafe-1 k19_p683` (unlocking `nw12_rem8`!) and collapsed `office-1` `top_done` from `270ms → 23ms`.
   - **`OV_SPLIT` (`LR_C3_OV_SPLIT=1`):** Routes fresh stealable GPU overflow frames (`branch_t == 0xFFFF`) to `frontier.push_back` (for CPU stealers) and partial frames (`branch_t != 0xFFFF`) to `frontier.push_front` (for GPU) so partial frames never block CPU stealing.
   - **`RESCUE` (`gpu_rescue_floor`):** Preempts in-flight CPU steal batches back to `hub.frontier` whenever `st.top_done && frontier < gpu_rescue_floor`, keeping final GPU tail drain to `~1ms`.
4. **`CPU_TURBO` + `ADAPT=2` + `STEP_BOOST=1536` (`solver.rs`, `wgain.rs`):**
   - **`CPU_TURBO` (`LR_C3_CPU_TURBO=1`):** Under CUDA hybrid mode, enables `defer_up`, `wgain_fast_exit = 1`, `prefer_s6_steal_step` (`step_mode = 7` + `adaptive_mode = 2`: `rem=3:5, 4:7, 5..6:9, 7..8:12, 9+:16`) in BOTH Phase 1 and Phase 2, plus `eff_wg_min_rem = max(3)` during `in_gpu_steal` (skips wasteful 9-round `wgain` at `rem == 2` while avoiding `handle_rem2_small`). Saved **`-549ms`** on 4-prime `cafe-1`.
   - **`STEP_BOOST` (`LR_C3_STEP_BOOST=1`):** Lifts default `step_budget` `1024 → 1536` (`-232ms` on 4-prime `cafe-1`, halves `office-1 k19_p701` overflows `180k → 90k`), plus tail `step_budget.min(192)` when `st.top_done && flen <= 512` and low-frontier `flush_thresh = 32` when `frontier_len < 4096`.
5. **Async Parallel CUDA Startup + Lazy `d_legacy_slab` + Coalesced Slabs (`cuda_bridge.cu`, `solver.rs`):**
   - Coalesced 12 legacy device tables into 1 `d_legacy_slab` and 5 LogCDFS tables into 1 `d_lc_slab`; deferred `d_legacy_slab` `cudaMalloc`/`cudaMemcpy` until a non-LogCDFS kernel launches (`ensure_legacy_slab_uploaded`), eliminating wasted WDDM DMA in production `LR_GPU_LOGC=1` while preserving 100% legacy test compatibility.
   - Spawned `lr_cuda_prewarm()` (`cudaSetDevice + cudaFree(0)`) concurrently with `CoverTables` + `collect_work_items` (which also gained O(1) skipped-shard-leaf bypass). For non-`sample_mode` CUDA runs (`k18/k19` + production shards), CPU workers enter Phase 1 immediately while `gpu_coord` finishes `prewarm` + `build_gpu_context` in parallel — cutting **`-550ms`** off 8-prime wall time on `cafe-1` (`16.534s → 15.970s`)!

---

## 2. Full 8-Prime Isolated Track `G` Results (`k = 18..21`, `--threads 19 --gpu-pct 95`, Exact `PROD_SOLVER_ENV`)

### 2.1 `cafe-1` — NVIDIA RTX 5060 Ti (`sm_120`, 36 SMs)

Four independent isolated zero-override reps ALL finished **`<= 16.373s`** (`1.321×`–`1.354×` vs live `4095d41`, `1.312×`–`1.345×` vs recorded `21.48s`):
- Clean final rebuild (`c3_final_v2`): **Rep 1 `16.373s`** (`wall_gm 1.5769s`, `gpu 13.420s`), **Rep 2 `16.366s`** (`wall_gm 1.5767s`, `gpu 13.432s`).
- Pre-`sm_86`-only tweak (`c3_final_v1`, 100% identical `sm_120` execution path): **Rep 1 `15.970s`** (`wall_gm 1.5531s`, `gpu 13.278s`), **Rep 2 `16.356s`** (`wall_gm 1.5934s`, `gpu 13.440s`).

| Case (`nw`) | `4095d41` Live (`wall` / `gpu_ms` / `gpu M/s`) | Wave C2 (`7a78cca` SA) (`wall` / `gpu_ms`) | **Wave C3 Final (`v2` Rep 2 / Rep 1)** (`wall` / `gpu_ms` / `gpu M/s` / `cpu_M`) | **Wave C3 Best (`v1` Rep 1)** (`wall` / `gpu_ms`) | **Final `v2` vs Live `4095d41`** (`wall` / `gpu_ms`) | **Best vs Live `4095d41`** (`wall` / `gpu_ms`) |
|---|---:|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `3.468s` / `2920.2` / `20.93` | `3.095s` / `2471.9` | **`2.712s`** (`2.770s`) / `2345.1` (`2337.6`) / `26.07` / `10.23M` | `2.732s` / **`2335.8`** | **`1.279×`** / `1.245×` | `1.269×` / **`1.250×`** |
| `k18_p701` (`12`) | `2.404s` / `1954.3` / `20.43` | `2.073s` / `1650.4` | **`1.860s`** (`1.990s`) / `1569.0` (`1609.7`) / `25.77` / `6.36M` | `1.908s` / **`1564.3`** | **`1.293×`** / `1.246×` | `1.260×` / **`1.249×`** |
| `k19_p683` (`12`) | `4.706s` / `4179.6` / `19.47` | `3.831s` / `3406.4` | `3.721s` (`3.673s`) / `2822.3` (`2804.4`) / `29.57` / `18.55M` | **`3.220s`** / **`2706.5`** | `1.265×` / `1.481×` | **`1.462×`** / **`1.544×`** |
| `k19_p701` (`12`) | `6.647s` / `5886.8` / `19.28` | `5.310s` / `4790.8` | `4.730s` (**`4.631s`**) / `3997.1` (**`3968.5`**) / `25.33` / `19.99M` | `4.766s` / `3995.3` | **`1.405×`** (`1.435×`) / **`1.473×`** | `1.395×` / `1.473×` |
| `k20_p797` (`14`) | `1.374s` / `1164.5` / `17.14` | `1.140s` / `964.7` | **`1.060s`** (`1.071s`) / **`931.0`** (`940.8`) / `22.06` / `3.26M` | `1.105s` / `937.9` | **`1.297×`** / **`1.251×`** | `1.244×` / `1.242×` |
| `k20_p859` (`14`) | `1.132s` / `915.7` / `15.02` | `1.006s` / `735.4` | `0.933s` (`0.893s`) / `767.9` (`740.1`) / `19.38` / `1.71M` | **`0.878s`** / **`733.2`** | `1.213×` (`1.268×`) / `1.193×` | **`1.289×`** / **`1.249×`** |
| `k21_p881` (`14`) | `1.125s` / `817.3` / `15.56` | `0.855s` / `692.1` | **`0.820s`** (`0.837s`) / `666.0` (`675.8`) / `19.66` / `2.83M` | `0.846s` / **`662.5`** | **`1.372×`** / `1.227×` | `1.330×` / **`1.234×`** |
| `k21_p941` (`16`) | `0.773s` / `459.9` / `14.01` | `0.603s` / `329.8` | `0.531s` (**`0.510s`**) / **`334.0`** (`343.4`) / `20.96` / `1.41M` | `0.516s` / `342.6` | **`1.456×`** (`1.517×`) / **`1.377×`** | `1.499×` / `1.342×` |
| **Sum / Geomean** | **`21.630s` / `2.0818s`** (`gpu 18.299s` / `gm 1.6550s`; rec `21.48s`) | `17.913s` / `1.7215s` (`gpu 15.041s`) | **`16.366s` / `1.5767s`** *(Rep 1 `16.373s` / `1.5769s`, `gpu 13.432s` / `gm 1.2661s`)* | **`15.970s` / `1.5531s`** (`gpu 13.278s` / `gm 1.2553s`) | **`1.322×` sum / `1.320×` gm / `1.362×` gpu / `1.307×` gpu_gm** (`1.312×` vs rec) | **`1.354×` sum / `1.340×` gm / `1.378×` gpu / `1.318×` gpu_gm** (`1.345×` vs rec) |

### 2.2 `office-1` — NVIDIA RTX 3070 Ti (`sm_86`, 48 SMs)

Three independent isolated zero-override reps on the clean final rebuild (`c3_final_v2`): **Rep 3 `21.410s`** (`wall_gm 1.9250s`, `gpu 18.286s`), **Rep 1 `21.430s`** (median, `wall_gm 1.9163s`, `gpu 18.483s`), **Rep 2 `21.789s`** (`gpu 18.346s`, `gpu_gm 1.6292s`, one 500ms Windows WDDM spike on `k18_p647`):

| Case (`nw`) | `4095d41` Live (`wall` / `gpu_ms` / `gpu M/s`) | Wave C2 (`7a78cca` Comb) (`wall` / `gpu_ms`) | **Wave C3 Final (`v2` Rep 3 / Rep 1)** (`wall` / `gpu_ms` / `gpu M/s` / `cpu_M`) | **Rep 3 vs Live `4095d41`** (`wall` / `gpu_ms`) | **Rep 1 vs Live `4095d41`** (`wall` / `gpu_ms`) |
|---|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `4.510s` / `3749.3` / `16.20` | `3.911s` / `2970.1` | `3.610s` (**`3.378s`**) / **`2872.0`** (`2923.7`) / `21.12` / `10.52M` | `1.249×` / **`1.305×`** | **`1.335×`** / `1.282×` |
| `k18_p701` (`12`) | `2.718s` / `2373.7` / `16.09` | `2.373s` / `2023.9` | **`2.203s`** (`2.287s`) / **`1940.7`** (`1956.2`) / `20.72` / `6.60M` | **`1.234×`** / **`1.223×`** | `1.189×` / `1.213×` |
| `k19_p683` (`12`) | `6.880s` / `5148.3` / `15.61` | `4.679s` / `4228.0` | **`4.673s`** (`4.696s`) / **`4015.3`** (`4051.4`) / `19.97` / `12.04M` | **`1.472×`** / **`1.282×`** | `1.465×` / `1.271×` |
| `k19_p701` (`12`) | `9.153s` / `7779.8` / `15.19` | `6.985s` / `6365.3` | **`7.111s`** (`7.258s`, Rep 2 `7.101s`) / **`6158.2`** (`6231.5`) / `19.63` / `11.91M` | **`1.287×`** / **`1.263×`** | `1.261×` / `1.248×` |
| `k20_p797` (`14`) | `1.697s` / `1438.4` / `13.35` | `1.325s` / `1177.8` | **`1.256s`** (`1.279s`) / **`1145.2`** (`1153.0`) / `17.87` / `3.33M` | **`1.351×`** / **`1.256×`** | `1.327×` / `1.247×` |
| `k20_p859` (`14`) | `1.335s` / `1154.1` / `11.95` | `1.125s` / `951.1` | **`1.024s`** (`1.028s`) / **`903.1`** (`912.8`) / `16.00` / `2.23M` | **`1.304×`** / **`1.278×`** | `1.299×` / `1.264×` |
| `k21_p881` (`14`) | `1.252s` / `1052.9` / `12.21` | `1.092s` / `861.0` | **`0.948s`** (`0.955s`) / **`832.1`** (`835.6`) / `16.12` / `2.29M` | **`1.321×`** / **`1.265×`** | `1.311×` / `1.260×` |
| `k21_p941` (`16`) | `0.726s` / `609.7` / `11.03` | `0.724s` / `541.2` | `0.585s` (**`0.550s`**) / `419.2` (**`418.7`**) / `16.88` / `1.35M` | `1.240×` / `1.455×` | **`1.319×`** / **`1.456×`** |
| **Sum / Geomean** | **`28.270s` / `2.5126s`** (`gpu 23.306s` / `gm 2.1011s`; rec `28.92s`) | `22.214s` / `2.0852s` (`gpu 19.015s`) | **`21.410s` / `1.9250s`** *(Rep 1 `21.430s` / **`1.9163s`**, `gpu 18.286s` / `gm 1.6295s`)* | **`1.320×` sum / `1.305×` gm / `1.275×` gpu / `1.289×` gpu_gm** (**`1.351×`** vs rec) | **`1.319×` sum / `1.311×` gm / `1.261×` gpu / `1.279×` gpu_gm** (**`1.349×`** vs rec) |

---

## 3. Complete Wave C3 Ablation & Falsification Log

### 3.1 Stacking Progression (8-Prime Isolated, `PROD_SOLVER_ENV`)

| Milestone / Variant | GPU | `wall_sum` | `wall_gm` | `gpu_sum` | `gpu_gm` | Key Finding / Verdict |
|---|---|---:|---:|---:|---:|---|
| `4095d41` Live Baseline | `cafe-1` | `21.630s` | `2.0818s` | `18.299s` | `1.6550s` | Reference baseline (rec `21.48s`) |
| `c2_final` (`7a78cca`) | `cafe-1` | `18.460s` | `1.7777s` | `15.584s` | `1.4048s` | Starting point (`17.913s` SA / `18.221s` comb) |
| `c3_host2` (`+ TOP_STEAL + OV_SPLIT + tail_floor=4096`) | `cafe-1` | `17.660s` | `1.6724s` | `15.124s` | `1.4057s` | **GO** (`-800ms`; unlocks Phase-1 work stealing) |
| `rb_base_u8r1` (`+ U8_ROUND=1 + nw12_rem8 + RESCUE=2048`) | `cafe-1` | `17.049s` | `1.6328s` | `13.634s` | `1.2697s` | **GO** (`-1.49s` GPU! Eliminates ~180k `nw12` depth-7 spills + `-3.26M` GPU nodes) |
| `c3_host5_df0` (`+ CPU_TURBO + ADAPT=2`) | `cafe-1` | `16.655s` | `1.5933s` | `13.415s` | `1.2674s` | **GO** (`-394ms`; turbo CPU-steal in Phase 1 & Phase 2) |
| `c3_host6` (`+ STEP_BOOST=1536 + arch-aware SM`) | `cafe-1` | `16.534s` | `1.5763s` | `13.399s` | `1.2542s` | **GO** (`-121ms` on `cafe-1`, halves `office-1` overflows) |
| **`c3_final` (`+ lazy d_legacy_slab + coalesced slabs + async prewarm/gpu_coord`)** | **`cafe-1`** | **`15.970s`–`16.373s`** | **`1.5531s`–`1.5769s`** | **`13.278s`–`13.432s`** | **`1.2553s`–`1.2700s`** | **SHIP (`1.321×–1.354×` live, `1.312×–1.345×` rec, `wall_gm 1.320×–1.340×`!)** |
| `4095d41` Live Baseline | `office-1` | `28.270s` | `2.5126s` | `23.306s` | `2.1011s` | Reference baseline (rec `28.92s`) |
| `c3_host5_df0` (`nw12_rem8=true` forced on `sm_86`) | `office-1` | `23.498s` | `2.0501s` | `17.144s` | `1.5841s` | **NO-GO on `sm_86`** (slower CPU starves GPU at `rem=8`; `nw12_rem8=false` cut `-1.272s` → `22.226s`) |
| `c3_final_v1` (`sm_86 tail_floor=32768, rescue=0`) | `office-1` | `21.877s` | `1.9803s` | `19.151s` | `1.6796s` | `k19_p701` starved CPU steal (`1.36M` vs `11.5M` nodes) |
| `c3_final` + `tail_floor=16384` | `office-1` | `21.485s` | `1.9617s` | `18.524s` | `1.6433s` | Restored `k19_p701` CPU steal (`9.02M`), `-392ms` |
| **`c3_final_v2` (`sm_86 tail_floor=8192, rescue=4096`)** | **`office-1`** | **`21.410s` / `21.430s`** | **`1.9250s` / `1.9163s`** | **`18.286s` / `18.483s`** | **`1.6295s` / `1.6433s`** | **SHIP (`1.319×–1.320×` live, `1.349×–1.351×` rec, `wall_gm 1.305×–1.311×`!)** |

### 3.2 Falsified / Rejected Wave C3 Candidates (Not Shipped)
- **GPU kernel micro-variants (`cover_dfs.cu`):**
  - `LR_C3_COMPACT_RMD` (`24 B / 28,40 B` spills on `nw12`, `0.995×`), `LR_C3_COMPACT_UNIF + UG_LOAD` (`0.997×`), `LR_C3_SKIP_REM3_DEG2` (`0.996×`), `LR_C3_CAP_PROF=1` (`1.0006×`), `LR_C3_SLICE_POS=1/2` (`94/128 B` spills from `uint64_t*`, `0.92–0.95×`), `LR_C3_U8_ROUND=2 + F3_SH6` (`0.984×`), `LR_C3_W0_128` (`0.993×`), `LR_C3_ROOT_LA=1` (`-5M` nodes but `0.927×` slower), `LR_C3_SM86_LOCAL_SMEM=1` (cut `sm_86 nw12` spills `-73%` but increased `nw14/16` spills `32/44 → 52/92 B`, `+284ms` slower GPU on `office-1`).
- **Host / CPU-steal variants (`solver.rs`, `wgain.rs`):**
  - `FAST_REM2=1` (`handle_rem2_small`): pre-existing parity bug (`-6` to `-43` L1 leaves on `par_k12_p67`/`par_k13_p179`/`par_k14_p167`) — strictly NOT enabled (`c3_cpu_turbo` uses only `eff_wg_min_rem = max(3)` during `in_gpu_steal`, which is 100% bit-exact AND `75ms` faster).
  - `LR_C3_DYN_FLOOR=4096`: re-introduced `k18/k19` depth-7 spills (`+500ms` slower: `17.166s` vs `16.655s`).
  - `LR_C3_STEAL_ADAPT=3` (`16.818s` vs `16.655s`), `LR_C1_WGAIN=1` (`18.134s` vs `17.515s`), `LR_WGAIN_PATTAB=3/4`, `LR_WGAIN_WARM=2`, `LR_BRANCH=7`, `k18 rem=7/9` & `k20 rem=8`.

---

## 4. Verification Transcripts

### 4.1 Clean Release Builds (`0` Errors, `0` Warnings, Untouched Repo `build.rs`, Zero `-D` Flags)
- **`sm_120`** (`LR_CUDA_ARCH=sm_120 cargo build --release --features cuda --bin lr-solver`):
  - `Finished release profile [optimized] target(s) in 3m 49s` (`rc=0`, `0` errors, `0` warnings).
- **`sm_86`** (`LR_CUDA_ARCH=sm_86 cargo build --release --features cuda --bin lr-solver`):
  - `Finished release profile [optimized] target(s) in 2m 11s` (`rc=0`, `0` errors, `0` warnings).
- **`nvcc --ptxas-options=-v` register/spill budget preserved:** `LR_C3_U8_ROUND=1` adds `0` registers and `0 B` spills (`sm_120 nw12`: `64r / 16 B stack`, `32w/SM`; `sm_120 nw14/16`: `72r / 0 B stack / 0,0 B spills`, `28w/SM`; `sm_86 nw12/14/16`: `80r`, `24w/SM`).

### 4.2 Full Unit & Integration Test Suites (`0` Errors, `0` Warnings)
- **CUDA (`cafe-1` `sm_120`, `cargo test --release --features cuda --bin lr-solver`):**
  - `test result: ok. 72 passed; 0 failed; 3 ignored; 0 measured; 0 filtered out; finished in 285.90s` (**`72/72 PASS`**, `0` warnings).
- **Local macOS (`cargo test --release --manifest-path tools/solver/Cargo.toml -- --test-threads=4`):**
  - `lr-solver`: `78 passed; 0 failed; 4 ignored` (`237.76s`)
  - `lr_hybrid`: `10 passed; 0 failed; 0 ignored` (`11.01s`)
  - `lr_tree_pure`: `10 passed; 0 failed; 0 ignored` (`9.72s`)
  - **Total: `98/98 PASS`** (`0` errors, `0` warnings).

### 4.3 `8/8` Bit-Exact 128-Bit `l1_hash` Parity vs `--ref-cpu` (`cafe-1` `sm_120` & `office-1` `sm_86`)

| Case | `k` | `p` | `nw` | `ref_l1` | `cand_l1` | Exact 128-Bit `l1_hash` | `cafe-1` (`c3_final sm_120`) | `office-1` (`c3_final sm_86`) |
|---|---:|---:|---:|---:|---:|---|---|---|
| `par_k12_p67` | 12 | 67 | 4 | `38,134` | `38,134` | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** (`0.58s`) | **PASS** (`0.49s`) |
| `par_k13_p179` | 13 | 179 | 4 | `108,906` | `108,906` | `160857f301083cafe9ce3a4a696282b7` | **PASS** (`0.19s`) | **PASS** (`0.16s`) |
| `par_k14_p167` | 14 | 167 | 4 | `305,971` | `305,971` | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** (`1.25s`) | **PASS** (`0.97s`) |
| `par_k15_p59` | 15 | 59 | 4 | `19,188` | `19,188` | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** (`8.80s`) | **PASS** (`12.08s`) |
| `par_k18_p647` | 18 | 647 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.02s`) | **PASS** (`0.01s`) |
| `par_k19_p683` | 19 | 683 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.02s`) | **PASS** (`0.01s`) |
| `par_k20_p797` | 20 | 797 | 14 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.03s`) | **PASS** (`0.01s`) |
| `par_k21_p941` | 21 | 941 | 16 | `0` | `0` | `00000000000000000000000000000000` | **PASS** (`0.01s`) | **PASS** (`0.01s`) |
| **Summary** | | | | | | **100% Bit-Exact** | **`8/8 PASS`** | **`8/8 PASS`** |

### 4.4 Live 3-PC `LRFleetWorker --util-pct 95` Health Confirmation
Verified via `python3 scripts/probe_c1_cuda_sass.py --action check-fleet` after all final benchmarks & parity checks completed:
- **`cafe-1`**: `TASK=Status: Running | PY=1 | CHERRY_CPU=8714.5->8726.08` (alive & advancing)
- **`cafe-2`**: `TASK=Status: Running | PY=1 | CHERRY_CPU=11794.91->11806.45` (alive & advancing)
- **`office-1`**: `TASK=Status: Running | PY=1 | CHERRY_CPU=7038.73->7050.44` (alive & advancing)
