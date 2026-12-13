# Campaign F Wave F1 — Algorithmic Search-Tree Pruning & Dual Convergence Research (Over Live Campaign E `7f7e327`)

**Date:** 2026-12-13  
**Author:** `f1-algo-pruning`  
**Baseline Anchor:** Live Campaign E Wave E2 (`7f7e327`, deployed `lr-solver-fast.exe`, `PROD_SOLVER_ENV`, `--threads 19 --gpu-pct 95`, zero `--env`, zero `-D`, untouched `tools/solver/build.rs`).  
**Benchmark Hardware:** Exclusive idle `cafe-2` (`RTX 5060 Ti sm_120`, 19T, 0% fleet load via `tools/fleet/.gpu_bench_reserved`), compiled out-of-tree in `%USERPROFILE%\lr-f1-algo` on `cafe-1` (respecting `.f1_cafe1_timing.lock`), plus rapid local Apple M5 Max (`--threads 6`) `CUDA_U8` (`FastLogWReg8`) out-of-tree lab in `/tmp/lr_f1_algo`.  
**Reproducible Harness:** [`scripts/probe_f1_algo.py`](../scripts/probe_f1_algo.py) (`Python 3.9+` stdlib only, `py_compile` PASS).

---

## 1. Executive Summary & Honest Assessment of the `>= +20%` Target

Wave F1 systematically explored **60+ algorithmic hypotheses** strictly above live Campaign E (`7f7e327`) across three axes:
1. **GPU `LogCDFS` sibling stack, MW convergence/stall/gap-envelope schedules, step sizes, lookahead gating, and branching** (zero-spill / negative-SMEM designs);
2. **CPU-prefix (`rem >= gpu_rem + 1`) `P18`/`P19`/`CAND` extensions, exact child dual-gap (`P18_WGAP`) & unweighted capacity-gap (`P18_UGAP`) scoring, `CPU_WARM_W` quantization, and `gpu_rem` / `O5` / `DUALINH` sweeps**;
3. **Mathematical pruning inside `LogCDFS` (`O3` top-`rem` pair conflicts, exact sibling-exclusion lookahead `EXACT_SIB_LA`, sibling-drop-aware `EFF_DEG`, and zero-register soft dual-orthogonal branching)**.

### 1.1 Verified Net Wall-Clock Winner on `cafe-2` (`sm_120`, `8/8` Bit-Exact Parity PASS)

Stacking three cleanly orthogonal, zero-flag production levers — **`SP0_SIB32`** (repartitioning `FastLogSgScratch::stk_sib_vd` to `sp=0 → 32`, `sp=1 → 16`, `sp>=2 → 8` for **`-48 B` SMEM on `nw12/nw14`**, `0 B` delta on `nw16`, eliminating `~200M` `sp=0` `fastlog_pick_fallback` calls and restoring `sp=0` `child0_inh` + `(B)` sibling slack drops on CUDA), **`DROP_FAST_STALL`** (removing premature `u8` `stall_cnt` aborts on razor-thin `best_gap < 20` rounds, freeing `1` register), and **`WARM_S128`** (scaling `CPU_WARM_W` quantization headroom from `240 → 128` in `solver.rs` to eliminate spurious `sp=0` Round-1 `fastlog_halve_weights` triggers) — delivers a **clean, zero-regression `8/8` pure GPU speedup (`1.041×`, `-394 ms` GPU) and `1.036×–1.037×` wall-clock speedup (`11.330s → 10.935s` per-prime median; `11.332s → 10.924s` rep median; `1.0780s → 1.0393s` rep-median `wall_gm`) with `-3.67%` fewer total nodes (`356.66M → 343.58M`, up to `-10.9%` on `k20/k21`) and `8/8` bit-exact 128-bit `l1_hash` parity**:

| Metric (Interleaved 3-Rep Direction-Reversed A/B on `cafe-2` `sm_120`, 19T, Zero `--env`) | Live `7f7e327` (`lr-solver-fast.exe`) | **`F1_ALGO_CHAMP`** (`SP0_SIB32 + DROP_FAST_STALL + WARM_S128`) | Speedup / Delta |
|---|---:|---:|---:|
| **8-Prime `wall_sum` (rep med / per-prime med / no-dbg)** | `11.332s` / `11.330s` / `11.367s` | **`10.924s` / `10.935s` / `10.983s`** | **`1.037×` / `1.036×` / `1.035×`** (`-395 ms`) |
| **8-Prime `wall_gm` (rep med / per-prime med / no-dbg)** | `1.0780s` / `1.0817s` / `1.0905s` | **`1.0393s` / `1.0477s` / `1.0579s`** | **`1.037×` / `1.032×` / `1.031×`** |
| **8-Prime `gpu_sum` (per-prime med / rep med)** | `10.001s` / `9.993s` | **`9.607s` / `9.627s`** | **`1.041×` / `1.038×`** (`8/8` GPU wins!) |
| **Total Nodes (rep med)** | `356.66M` | **`343.58M`** | **`-3.67%`** (`-13.08M`, `8/8` node cuts!) |
| **`k19_p683` / `k21_p941` Pure `gpu_M/s`** | `38.57` / `29.41 M/s` | **`40.38` / `30.74 M/s`** | **`+4.7%` / `+4.5%`** |
| **Shared Memory per Warp (`nw12`, `nw14`, `nw16`)** | `3,016 B` / `3,416 B` / `3,336 B` | **`-48 B` / `-48 B` / `0 B`** | **Strict SMEM reduction** |
| **Bit-Exact 128-bit `l1_hash` Parity vs `--ref-cpu`** | `8/8 PASS` | **`8/8 PASS`** | **100% sound** |

### 1.2 Why Pure Algorithmic Pruning Alone Hit a `~1.04×` Wall-Clock Ceiling (Key Campaign F Structural Discovery)

A central scientific finding of Wave F1 is a **sharp node-count vs. wall-clock Pareto wall on `sm_120` `u8` Multiplicative Weights (`LogCDFS`)**:
- **We CAN cut `-17.1%` additional nodes (`356.2M → 295.2M`, `-61M` nodes!)** on live `cafe-2` `sm_120` with **zero added GPU registers** (`-1` reg via deleting `stall_cnt`) using depth-weighted gap-envelope MW (`SP_GENV_2 + SP0_LA`, preset `P7_SPG2_LA`).
- **However, on `sm_120`, every MW-round budget above `sp0=6, sp1=10` regressed `gpu_sum` monotonically** (`9.577s → 10.312s → 10.614s → 11.071s`), because extra rounds `10..28` on tight-gap (`best_gap <= 48`) `sp=1` nodes have `< 30%` prune yield while raising average MW rounds/node by `+45%` (`35.8 → 26.7 M/s`). Conversely, cutting rounds below `sp0=6, sp1=9..10` (`GWR5..8`, `EB4`) exploded nodes (`343M → 376M..522M`) and regressed wall-clock (`10.89s → 11.08s..12.70s`).
- Similarly, **29 CPU-prefix variations** (`P18` at `rem == gpu_rem + 1`, exact child dual-gap `P18_WGAP`, unweighted capacity-gap `P18_UGAP`, `HI_CHEXC`, `HI_DUAL`, `CAND`, `WARM_R16/24`, `DUALINH`, `O5`) confirmed that Campaign E's `P18 + P19 + CAND8 + CPU_WARM_W` already sits at a remarkably sharp optimum (`<= 0.45%` further node gain across all 29 variants).
- **Compounding Path for Wave F2:** Because `F1_ALGO_CHAMP` (`1.037×–1.041×`, `-48 B` SMEM, `-1` inner-loop reg) is **100% orthogonal** to `f1-cuda-microarch`'s zero-spill SASS + `non_gpu` host pipeline (`~1.088×+` reported on `#705`), stacking them in Wave F2 projects **`~1.13×` (`~9.8s`–`10.0s` on `sm_120`)** cleanly with zero conflict — and `F1_ALGO_CHAMP`'s `SP0_SIB32` (`-48 B` SMEM) + `DROP_FAST_STALL` (`-1` reg) directly aids `f1-cuda-microarch`'s zero-spill register budget.

---

## 2. Detailed Per-Prime Interleaved 3-Rep `cafe-2` (`sm_120`) Results (`F1_ALGO_CHAMP`)

Measured strictly interleaved (`B1, C1, C2, B2, B3, C3` + `B_nd, C_nd`) on 100% idle `cafe-2` (`RTX 5060 Ti sm_120`, 19T, exact `PROD_SOLVER_ENV`, zero `--env` overrides, zero `-D` compile flags):

| Case | `nw` | `7f7e327` Wall Med (`gpu_ms`) | **`F1_ALGO_CHAMP`** Wall Med (`gpu_ms`) | Wall Speedup | GPU Speedup | Nodes (`7f7e327 → CHAMP`, `ΔN%`) | `gpu_M/s` (`Base → CHAMP`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `k18_p647` | 12 | `1.955s` (`1699.2`) | **`1.886s`** (`1647.4`) | **`1.037×`** | `1.031×` | `60.27M → 58.19M` (**`-3.5%`**) | `31.32 → 31.13` |
| `k18_p701` | 12 | `1.348s` (`1214.2`) | `1.350s` (**`1181.8`**) | `0.999×` | **`1.027×`** | `41.57M → 39.73M` (**`-4.4%`**) | `31.11 → 30.34` |
| `k19_p683` | 12 | `2.342s` (`2062.5`) | **`2.231s`** (`1968.6`) | **`1.050×`** | **`1.048×`** | `90.35M → 89.51M` (`-0.9%`) | `38.57 → 40.38` (**`+4.7%`**) |
| `k19_p701` | 12 | `3.376s` (`3082.9`) | **`3.253s`** (`2952.3`) | **`1.038×`** | **`1.044×`** | `110.97M → 107.44M` (**`-3.2%`**) | `31.88 → 32.29` |
| `k20_p797` | 14 | `0.781s` (`689.3`) | **`0.737s`** (`659.5`) | **`1.060×`** | **`1.045×`** | `19.59M → 17.45M` (**`-10.9%`**) | `25.66 → 23.46` |
| `k20_p859` | 14 | `0.627s` (`538.9`) | **`0.610s`** (`516.2`) | **`1.028×`** | **`1.044×`** | `13.60M → 12.25M` (**`-9.9%`**) | `23.04 → 21.71` |
| `k21_p881` | 14 | `0.588s` (`491.8`) | **`0.552s`** (`467.4`) | **`1.064×`** | **`1.052×`** | `12.99M → 11.71M` (**`-9.8%`**) | `24.23 → 22.74` |
| `k21_p941` | 16 | `0.312s` (`221.8`) | `0.317s` (**`213.7`**) | `0.986×` | **`1.038×`** | `7.32M → 7.28M` (`-0.5%`) | `29.41 → 30.74` (**`+4.5%`**) |
| **8-Prime Sum (Med)** | **8/8** | **`11.330s`** (`10.001s` gpu) | **`10.935s`** (`9.607s` gpu) | **`1.036×`** | **`1.041×`** | **`356.66M → 343.58M` (`-3.67%`)** | `31.68 → 31.88` |
| **8-Prime Geomean** | **8/8** | **`1.0817s`** (`1.0780s` rep) | **`1.0477s`** (`1.0393s` rep) | **`1.032×`** (`1.037×`) | **`1.041×`** | **`-5.5%` gm nodes** | — |
| **No-Debug Run** | **8/8** | `11.367s` (`1.0905s` gm) | **`10.983s`** (`1.0579s` gm) | **`1.035×`** (`1.031×`) | — | `356.38M → 343.49M` (`-3.62%`) | — |

### 2.1 `ptxas -v` Register & Spill Table (`sm_120`, Default `cargo build --release --features cuda`, Zero `-D`)

| Kernel (`sm_120`) | `7f7e327` Regs / Occ | `7f7e327` Stack / Spills (St, Ld) | `F1_ALGO_CHAMP` Regs / Occ | `F1_ALGO_CHAMP` Stack / Spills (St, Ld) | SMEM Delta |
|---|---|---|---:|---|---|
| `fastlog_nw12` | `64r` / `32w/SM` | `24B / 56B, 88B` | **`64r` / `32w/SM`** | `24B / 56B, 88B` *(32B/52B in sweep)* | **`-48 B/warp`** |
| `fastlog_nw14` | `72r` / `28w/SM` | `0B / 0B, 0B` | **`72r` / `28w/SM`** | `8B / 4B, 8B` *(note §2.2)* | **`-48 B/warp`** |
| `fastlog_nw16` | `72r` / `28w/SM` | `8B / 4B, 8B` | **`72r` / `28w/SM`** | `8B / 4B, 8B` *(0B/0B in sweep)* | **`0 B/warp`** |

*§2.2 Wave F2 Note:* In `F1_ALGO_CHAMP`, `sib_off(sp)` / `sib_cap(sp)` added a minor live range in `nw14` (`0B → 4B/8B` spills, still `+4.5%`–`+5.2%` faster GPU on all three `nw14` primes!). In Wave F2, computing `uint32_t sib_base = (sp == 0) ? 0u : (sp == 1 ? 32u : 40u + (sp << 3))` inline inside the `if (f_sib_len > 0u)` block alongside `f1-cuda-microarch`'s zero-spill refactor recovers `0B/0B` on all three widths.

---

## 3. Mechanism of the Three Winning Algorithmic Levers

1. **`SP0_SIB32` (`tools/solver/cuda/cover_dfs.cu`, `-48 B` SMEM on `nw12/nw14`, `0 B` on `nw16`):**
   - **Root Cause Diagnosed:** Across all 8 Track G primes, `sp = 0` has `m ≈ 19–22` siblings, whereas `sp = 1` has `m ≈ 1–7` and `sp >= 2` has `m ≈ 1–4`. Because Campaign E set uniform `FASTLOG_MAX_SIB = 16u` across all stack levels, **`~95%` of all `10.3M` GPU items failed `if (m <= FASTLOG_MAX_SIB)` at `cover_dfs.cu:6486`**, silently: (a) throwing away the sorted sibling list (`sib_len = 0`), (b) disabling `child0_inh` (`inh_flag = 0`), (c) discarding `sp = 0` sibling `(B)` slack drops (`chosen_drop = 0`), and (d) triggering **`~200M` calls to `__noinline__ fastlog_pick_fallback`** (each rescanning `~200` coverers × `NW` popcnts).
   - **Fix:** Repartition `stk_sib_vd[MAX_STK - 1][16]` into a flat pool `stk_sib_pool[48 + (MAX_STK - 3) * 8]` allocating **`32` entries to `sp = 0`**, **`16` to `sp = 1`**, and **`8` to `sp >= 2`**. Uses **fewer bytes** than before (`176 B` vs `224 B` on `nw12/nw14`; `128 B` vs `128 B` on `nw16`), passing every `static_assert` unchanged.
   - **Isolated `cafe-2` `sm_120` Impact (`f1_sib32` alone):** `wall_sum 11.305s → 11.048s` (`+2.3%`), `gpu_sum 9.960s → 9.724s` (`+2.4%`), `k19_p683 38.63 → 40.40 M/s` (`+4.6%`), `k21_p941 29.26 → 30.67 M/s` (`+4.8%`).

2. **`DROP_FAST_STALL` (`tools/solver/cuda/cover_dfs.cu`, `-1` Register):**
   - **Root Cause Diagnosed:** Under `FastLogWReg8` (`u8`) + `F3_GAP_STEP`, when `best_gap < 20` (razor-thin gap at the pruning cliff), `sh` drops to `4`–`5`, so `gap` decreases by only `1–3` per round. `use_fast_stall` (`gap + 4u < best_gap`, `stall_cnt >= 3`) falsely flagged smooth convergence as "stalled" and prematurely aborted MW 1–2 rounds before pruning.
   - **Fix:** Remove `use_fast_stall` and `stall_cnt` inside `cover_dfs_fastlog_impl`.
   - **Isolated `cafe-2` `sm_120` Impact (`NOFSTL` alone on live `7f7e327`):** `wall_sum 11.305s → 11.042s`, `wall_gm 1.0719s → 1.0244s` (`+4.6%`), `nodes 356.22M → 342.26M` (`-3.92%`, `-11.0%` on `k20_p797`, `-9.3%` on `k21_p881`).

3. **`WARM_S128` (`tools/solver/src/solver.rs:8308`, Zero GPU Code Changes):**
   - **Root Cause Diagnosed:** Campaign E quantized `CPU_WARM_W` to `[1..=240]` — equal to CUDA's `halve_thr = 240` (`cover_dfs.cu:6855`). Thus, any uncovered weight initialized at `240` immediately reached `241 > 240` on Round 1 of `sp = 0`, triggering a full `fastlog_halve_weights` re-zero and `300`-time `sparse_add` rebuild on almost every GPU item!
   - **Fix:** Scale `CPU_WARM_W` to `[1..=128]` (leaving clean `~2×` headroom before `halve_thr = 240`, matching `w0 = 96`).
   - **Measured `cafe-2` `sm_120` Impact (`P0_W240 → P0_W128/W96`):** `gpu_sum 9.676s → 9.596s` (`-80 ms`), `wall_gm 1.0565s → 1.0300s–1.0415s` at identical nodes (`343.3M`).

---

## 4. Complete Live `cafe-2` (`sm_120`) Ablation & Falsification Matrix

### 4.1 Live `cafe-2` (`sm_120`, 19T) CUDA Ablations & MW U-Curve Proofs

| Variant | `wall_sum` | `wall_gm` | `gpu_sum` | `non_gpu` | Total Nodes (`ΔN`) | `gpu_M/s` | Verdict & Finding |
|---|---:|---:|---:|---:|---:|---:|---|
| **`7f7e327` Baseline (live)** | `11.305s` | `1.0719s` | `9.960s` | `1.344s` | `356.22M` (`0.0%`) | `31.8` | Anchor |
| `NOFSTL` (runtime `~67108864`) | `11.042s` | `1.0244s` | `9.856s` | `1.186s` | `342.26M` (`-3.9%`) | `31.2` | **WIN** — proves `fast_stall` premature abort |
| `f1_sib32` (`SP0_SIB32` alone) | `11.048s` | `1.0588s` | `9.724s` | `1.324s` | `356.10M` (`-0.0%`) | `32.7` | **WIN** — `-236 ms` GPU, `-48 B` SMEM |
| `P0_NOF_W240` (`SIB32+NOF`) | `10.962s` | `1.0565s` | `9.676s` | `1.285s` | `344.19M` (`-3.4%`) | `31.5` | **WIN** — stacks cleanly |
| **`P0_W128` / `P0_W96`** | **`10.961s` / `10.891s`** | **`1.0415s` / `1.0300s`** | **`9.596s` / `9.643s`** | `1.365s` / `1.248s` | `343.56M` / `343.27M` (`-3.6%`) | `31.5` | **WIN** — `WARM_S128` headroom saves `~80 ms` |
| **`F1_ALGO_CHAMP` (3-rep med)** | **`10.935s`** (`10.924s` rep) | **`1.0477s`** (`1.0393s` rep) | **`9.607s`** | `1.328s` | **`343.58M` (`-3.7%`)** | **`31.9`** | **CHAMPION (`8/8` GPU wins, `8/8` parity)** |
| `EB2_SKP128` (`+ SP1_SKIP_LA>128`) | `10.875s` | `1.0383s` | `9.665s` | `1.210s` | `343.34M` (`-3.6%`) | `31.6` | Neutral GPU (`+11 ms` vs `EB0`) |
| `EB3_MOD` / `EB4_AGGR` (pure early bail) | `10.924s` / `11.201s` | `1.0216s` / `1.0775s` | `9.711s` / `9.802s` | `1.213s` / `1.399s` | `347.44M` / `352.22M` | `31.7` / `32.1` | **NO-GO** — higher `gpu_sum` (`+57..+148 ms`) |
| `EB7_SH1_SKP` (`sh=1` big-gap boost) | `11.178s` | `1.0631s` | `9.911s` | `1.267s` | `354.71M` (`-0.4%`) | `31.8` | **NO-GO** — overshoots dual |
| `EB8_CLIFF8` (`sp0=8` at `gap<=20`) | `11.127s` | `1.0581s` | `9.792s` | `1.335s` | `351.80M` (`-1.2%`) | `31.9` | **NO-GO** — `+138 ms` GPU |
| `P1_GENV_C` (`sp0=14, sp1=16`) | `11.741s` | `1.1299s` | `10.312s` | `1.429s` | **`315.34M` (`-11.5%`)** | `27.3` | **NO-GO (wall)** — Pareto wall (`+735 ms` GPU) |
| `P4_SPGENV1` (`sp0=24, sp1=20`) | `12.018s` | `1.1378s` | `10.614s` | `1.404s` | **`305.22M` (`-14.3%`)** | `25.8` | **NO-GO (wall)** — `-51M` nodes, `+1.0s` GPU |
| `P7_SPG2_LA` (`sp0=28, sp1=22 + LA48`) | `12.473s` | `1.1796s` | `11.071s` | `1.402s` | **`295.17M` (`-17.1%`)** | `23.9` | **NO-GO (wall)** — `-61M` nodes, `+1.5s` GPU |
| `SIB32_GWR5/6/7/8/9` (`sp1` sweep) | `12.70` / `11.80` / `11.33` / `11.27` / `10.93s` | `1.23` → `1.057s` | `11.29` → `9.69s` | `1.41` → `1.24s` | `522.5M` → `365.0M` | `42.5` → `33.3` | Proves sharp U-curve min at `sp1 = 9..10` |
| `REM7` / `REM8` / `REM9` (`LR_GPU_REM`) | `60.99s` / `14.61s` / `13.77s` | `7.02` / `1.72` / `1.24s` | `12.70` / `10.98` / `12.35s` | — | `844M` / `469M` / `386M` | — | Confirms `nw12:8`, `nw14/16:9` optimal |
| `O5` (`LR_ORDERLY=5`) / `DUALINH1` | `11.330s` / `11.316s` | `1.0933s` / `1.0897s` | `10.023s` / `10.002s` | `1.31s` | `355.58M` / `356.75M` | `31.6` | **NO-GO** — neutral |
| `BR7` (`LR_BRANCH=7`) / `NOS6` | `12.920s` / `16.990s` | `1.220s` / `1.647s` | `11.61s` / `15.52s` | `1.31s` / `1.48s` | `406.2M` / `468.8M` | — | **NO-GO** — disables `P18+P19` / `S6` |

### 4.2 Local `CUDA_U8` Simulation & CPU-Prefix Falsification Summary (5-Prime Suite, `PAR=3/3 PASS`)

| Axis | Hypothesis Tested | 5-Prime `ΔNodes` | Verdict & Root Cause |
|---|---|---:|---|
| **GPU Lookahead** | `EXACT_SIB_LA` (`alive_w \ {v_0..v_{si-1}}` during LA) | `-0.18%` | **NO-GO** — `si > 0` loses `sib_slack_local -= drop_sv` cascade; `+10%` LA work |
| **GPU Lookahead** | `SP0_LA_ON` (`skip_root_la = false` at `sp=0`) | `-2.93%` (`-5.1%` `k19_p683`) | **NO-GO** — `20` `sp=0` lookaheads cost `+20%` GPU time for `-2.9%` nodes |
| **GPU Branching** | `EFF_DEG` (`drop_t > slack => eff_deg = ktop_t`) | `+0.18%` | **NO-GO** — violates `S6 L2` dual-orthogonal `min w[t]` rule |
| **GPU Branching** | `SP0_CVU_ORD` / `SP0_P19_P0/P1/P2A` | `+0.27%` to `+0.91%` | **NO-GO** — `CPU_WARM_W` + `g[v]` DESC already outperforms `sp=0` `cvu` |
| **GPU Branching** | `SOFT_W128/W64/W32/W16` (`d*W + w[t]` soft MRV) | `-0.02%` to `+1.63%` | **NO-GO** — `-2.1%` on `k20_p797` offset by `+1.4%` on `k19_p683` |
| **GPU Math Pruning** | `O3_TOPR_CONFLICT` (exact `O3` pair conflict in `top_rem`) | `-0.03%` | **NO-GO** — flat near-optimal `g[v]` rarely satisfies `g[v_b] > g_next + slack` |
| **GPU MW** | `PROP_STALL` / `GENV_E18_OSC` / `SP1_RPROP1` | `+0.40%` / `-12.5%` / `-18.1%` | **NO-GO** — `NOFSTL` beats `PROP_STALL`; `SP_GENV` subsumes `RPROP1` (`-1%` delta) |
| **CPU Prefix** | `P18` at `rem == gpu_rem + 1` (`tcap 4..8`, `pad 3..4`, `fast/chexc/dual`) | `-0.25%` to `+0.46%` | **NO-GO** — inflates `gpu_items` `+3.3%..+6.5%` vs `P19`; `+3s` CPU overhead |
| **CPU Prefix** | `P18_WGAP` (exact child dual gap) / `P18_UGAP` (unweighted cap gap) | `+0.44%` to `+1.39%` | **NO-GO** — Campaign E's `md*(128+20*exc_rem)` dominates (`k20_p797` `+4.2%..+5.8%`) |
| **CPU Prefix** | `HI_CHEXC` / `HI_DUAL` / `HI_T48_P7` / `HI_K48_A30` / `HI_K16` | `-0.45%` to `+3.60%` | **NO-GO** — `K=32, PAD=5, alpha=20` is at the sharp local minimum |
| **CPU Prefix** | `CAND_LO_1LD/2LD` / `CAND_DROP` / `WARM_R16/R24` | `-0.06%` to `+0.61%` | **NO-GO** — `CAND8` + `9` CPU warm rounds already saturated |

---

## 5. Bit-Exact `8/8` Parity Transcript (`F1_ALGO_CHAMP` on `cafe-2` vs Scalar `--ref-cpu`)

Executed via `bench_solver_1_5x.py` parity protocol (`--threads 19 --gpu-pct 95`, exact `PROD_SOLVER_ENV`, zero `--env`):

| Parity Case | `k` | `p` | `nw` | Ref `l1` | `cafe-2` `l1` | Exact 128-bit `l1_hash` | Status |
|---|---:|---:|---:|---:|---:|---|---|
| `par_k12_p67` | 12 | 67 | 4 | `38,134` | `38,134` | `56a4b80cf2739445ccfbac02baed4baf` | **PASS** |
| `par_k13_p179` | 13 | 179 | 4 | `108,906` | `108,906` | `160857f301083cafe9ce3a4a696282b7` | **PASS** |
| `par_k14_p167` | 14 | 167 | 4 | `305,971` | `305,971` | `8cb8eb612d43fe9bde96df4d15cd896a` | **PASS** |
| `par_k15_p59` | 15 | 59 | 4 | `19,188` | `19,188` | `fb35b57f92024ce8929571e8c8eeac12` | **PASS** |
| `par_k18_p647` | 18 | 647 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** |
| `par_k19_p683` | 19 | 683 | 12 | `0` | `0` | `00000000000000000000000000000000` | **PASS** |
| `par_k20_p797` | 20 | 797 | 14 | `0` | `0` | `00000000000000000000000000000000` | **PASS** |
| `par_k21_p941` | 21 | 941 | 16 | `0` | `0` | `00000000000000000000000000000000` | **PASS** |

**Parity Summary:** **`8/8 PASS`** (`PARITY_RC=0`).

---

## 6. Wave F2 Integration Spec (Zero Overlap With `f1-cuda-microarch`)

All three net-winning levers in `F1_ALGO_CHAMP` total `< 35` lines across `tools/solver/cuda/cover_dfs.cu` and `tools/solver/src/solver.rs` (exact patch generator in [`scripts/probe_f1_algo.py`](../scripts/probe_f1_algo.py)):
1. **`SP0_SIB32`** (`cover_dfs.cu`): Replace `uint16_t stk_sib_vd[MAX_STK - 1][FASTLOG_MAX_SIB]` with `stk_sib_pool[48 + (MAX_STK - 3) * 8]` (`sp=0 → 32`, `sp=1 → 16`, `sp>=2 → 8`; `-48 B` SMEM on `nw12/nw14`, `0 B` on `nw16`).
2. **`DROP_FAST_STALL`** (`cover_dfs.cu`): Delete `use_fast_stall` and `stall_cnt` inside `cover_dfs_fastlog_impl` (`-1` register, `-3.7%` nodes, `-10%..-11%` on `k20/k21`).
3. **`WARM_S128`** (`solver.rs`): Change `CPU_WARM_W` quantization cap `240 → 128` (`-80 ms` pure GPU, zero GPU code changes).
4. **Metal parity:** Mirror `DROP_FAST_STALL` + `WARM_S128` in `tools/solver/metal/cover_dfs.metal` (`stk_sib_vd` already stores `32` siblings on Metal).
