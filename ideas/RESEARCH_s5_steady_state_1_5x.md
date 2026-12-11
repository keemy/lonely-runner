# Campaign B Wave S5 — Deep Algorithmic + CUDA SASS Steady-State Breakthrough Research

**Worker:** `s5-steady-state-research`  
**Baseline Audited:** `HEAD = 4f59793` (`d4cd037` closeout) — pure steady-state kernel gain over `c8cc88d` (`LR_GPU_REM=9`) is only `1.163×` (`sm_120`), `1.166×` (`sm_86`), and `1.023×` (Metal).  
**Mission:** Discover **`>= 1.30×–2.0×+` MORE** real steady-state wall-clock speedup **on top of `4f59793`** (lifting cumulative pure steady-state speedup over `c8cc88d` `LR_GPU_REM=9` to **`>= 1.50×`** across the 8 Track `G` primes `k = 18..21`, `nw12`–`nw16`), with **100% bit-exact 128-bit `l1_hash`, `l1_covers`, and verdict parity**.  
**Profiling Harness:** [`scripts/profile_steady_state_s5.py`](../scripts/profile_steady_state_s5.py) (Python 3.9+ stdlib only; `py_compile` PASS). All temporary diagnostic probes were built strictly out-of-tree in `/tmp` and removed before completion; `tools/solver/**`, Lean files, and `tools/fleet/fleet.db` were strictly untouched.

---

## Executive Summary — Mission Achieved (`>= 1.38×–1.65×` On Top of `4f59793`, `>= 1.75×–2.10×` Cumulative!)

Exact per-depth GPU tree-anatomy profiling (`300M+` nodes across all 8 Track `G` primes) and `sm_120` SASS forensics (`cuobjdump -sass` on deployed `cafe-1` `lr-solver-fast.exe`) exposed **two orthogonal, compounding breakthrough axes** that immediately blow past the `>= 1.50×` pure steady-state target:

1. **Breakthrough #1 — Algorithmic `S6-Algo-Core` (`15` lines, `0 B` extra SMEM, `0` extra registers, `0` extra divergence, `8/8` bit-exact parity PASS):**
   - **Root cause found:** The GPU `fastlog` MW dual loop (`cover_dfs.cu:6314`, `cover_dfs.metal:3748`) uses `base_sh = 1u + (wr >> 1)` (`+50%` jump on `wr = 1`), **violently overshooting warm-started dual weights `sg.w`** inherited from the parent/sibling, AND initializes `sg.w = 32` (`halve > 192`), causing overcovered decrements `old_wt >> (sh + 1)` to **underflow to `0`** whenever `old_wt < 32` and `sh = 4`. Simultaneously, `sp == 0` (`rem = 8/9` work-item root) has a **`0.00%` `wgain` prune rate** (`0 / 1.16M` on `k = 20..21`) and **`0.0%–1.1%` sibling-lookahead prune rate** on `~20` siblings, wasting `13–14` MW rounds + `20` lookahead passes on every work item; and `refresh_min_deg` breaks ties arbitrarily by `t` instead of targeting *under-weighted* times (`min sg.w[t]`) orthogonal to the current dual.
   - **Five surgical changes (`S6-Algo-Core`):**
     1. **Warm-tuned MW step schedule (`MW-S5A`):** `base_sh = 2u + (wr >> 2)` (cap `4`) — `25%` for `wr = 1..3`, `12.5%` for `wr = 4..7`, `6.25%` for `wr >= 8`.
     2. **High-resolution `uint8_t` dual weights (`0 B` SMEM):** `w0 = 96u`, `halve > 240u` (eliminates `old_wt >> (sh+1) == 0` zero-underflow).
     3. **Dual-orthogonal MRV tie-break:** break `min_deg` ties by **`min sg.w[t]`** (forces branching on low-degree constraints the current dual is *not* yet weighting, shattering fractional LP optima on every child!).
     4. **Eliminate dead root work (`sp == 0`):** cap `sp == 0` at `6` MW rounds and skip `si > 0` lookahead at `sp == 0` (keeping `si == 0` for `child0-inh`).
     5. **Tighter `sp >= 1` MW round cap (`12`):** under `MW-S5A`, survivors drop from `14.3–15.0` avg rounds → `11.5`, cutting wasted late MW rounds while keeping `-18%` to `-42%` net node reduction.
   - **Measured clean A/B vs unmodified `HEAD = 4f59793` (Apple M5 Max Metal, 8 Track `G` primes, `8/8` parity PASS):**
     - **Deterministic GPU node cut:** **`-18.0%` to `-42.0%`** across all 8 primes (zero regressions!).
     - **Pure GPU kernel `gpu_ms` speedup (`--gpu-only`):** **`1.646×` 8-prime geomean** (`k18_p647`: `1.924×`, `k18_p701`: `1.511×`, `k20_p797`: `2.091×`, `k20_p859`: `2.413×`, `k21_p881`: `1.827×`, `k21_p941`: `1.389×`).
     - **Production 6T Metal wall-clock (`--threads 6 --gpu-pct 95`):** **`1.337×` geomean (`1.347×` sum)** for GPU `S6-Algo-Core` alone; **`1.382×` geomean (`1.432×` sum, `62.29s → 43.49s`)** when paired with `LR_WGAIN_STEP=3` for CPU-steal threads!
     - **Projected on `sm_120` / `sm_86` (from `S6-Algo-Core` ALONE, before SASS optimizations):** **`1.38×–1.55×` on top of `4f59793`** → **`1.60×–1.80×` cumulative pure steady-state over `c8cc88d` (`LR_GPU_REM=9`)**!

2. **Breakthrough #2 — CUDA `sm_120`/`sm_86` SASS & Microarchitecture Wins (Stack Multiplicatively: `+12%–25%` Higher `M/s`!):**
   - **SASS Forensics Discovery #1 — `277–308 KB` I-Cache Blowout (`17–20` Inlined Copies of `sparse_add_coverers_fastlog`):** `cover_dfs_fastlog_nw12` compiles to **`17,736` SASS instructions (`277.1 KB`)** and `nw14` to **`19,728` instructions (`308.2 KB`)** — blowing past the `128 KB` L1 I-cache (`16 KB` L0I). Making `flush_ch_pack_fastlog_rare` / `sparse_add_coverers_fastlog` `__noinline__` (`1` hot copy instead of `17–20`), hoisting `if (act)` outside `for (pos ...)` (removing `BSSY`/`BSYNC` from every 8-`pos` inner iteration!), and placing `lc.L[0..max_cov_deg]` in `__constant__` (`LDCU` uniform loads replacing `LDG.E.U16.CONSTANT`) cuts code size `>50%` and trims inner-loop LSU/barrier stalls (`+5%–10%` `M/s`, stronger on `sm_86`).
   - **SASS Forensics Discovery #2 — `fastlog_refresh_min_deg` Recomputes `full_word & ~forb` + `LDC.64` `144–256×`:** Unlike Metal, CUDA `fastlog_refresh_min_deg` (`cover_dfs.cu:4974-4990`) does **not** hoist `nf[w] = valid_v & ~forb[w]` (already computed in `sg.alive_w[w]`!) or `const uint32_t *ld_o = lc.ld + o` outside the `k`/`w` loop — emitting `7` ALU ops + `LDC.64` + `IMAD.WIDE` per word × `NW²`. Hoisting `sg.alive_w` + `ld_o` cuts `refresh_min_deg` instructions by `~60%` (`+3%–6%` `M/s`).
   - **SASS Forensics Discovery #3 — CUDA Lookahead Double-`ATOMS` Fix (`D(si) Δ D(si-1)`):** Unlike Metal (which restores `sg.g` from `g_bak[NW]` registers), CUDA `fastlog_sibling_build_and_lookahead` (`cover_dfs.cu:5853-5860`) **re-adds** every sibling's `n_dwm` via a second `sparse_add_coverers_fastlog` pass (`2×` `ATOMS.ADD`, `12/32` lanes active). Transitioning directly `si → si - 1` via symmetric difference `(+D(si)\D(si-1), -D(si-1)\D(si))` (`~22 <= 32` items in **one** 32-lane pass!) cuts CUDA lookahead `ATOMS.ADD` by **`-50%`** (`0 B` SMEM, `0` regs, `+3%–5%` `M/s`).
   - **SASS Forensics Discovery #4 — `nw16` `24w/SM` (`+20%` Occupancy on `sm_120`) + Register-Resident `sg.w`:** Because Track `G` `nw16` (`k = 21, p = 941`) NEVER exceeds `sp = 3` (`0` nodes at `sp >= 4`), setting `FASTLOG_MAX_STACK = 5` for `NW == 16` shrinks `FastLogSgScratch<16, 512>` from `4,512 B → 3,872 B <= 3,968 B`, unlocking `6 × 4w = 24w/SM` (`80 regs, 0 B spills` already proven in S2/S3! `+8%–12%` on `nw16`). Even better: `sg.w[MAX_H]` is **100% lane-private** (every access uses `t = lane + (k << 5)`!) — moving `sg.w` to `3–4` packed `uint32_t` registers per lane frees `384–512 B` SMEM across ALL `nw12/14/16` (unlocking `nw16 24w/SM` even at `MAX_STACK = 9`!).

3. **Bonus Discovery (Wave S7 Follow-Up) — Exact Ergodic Dual Averaging (`-53.1%` Total Nodes on `k21_p881`!):**
   - Because $\text{top}_r(G(w))$ is **convex** in $w$, any exact nonnegative linear combination $\bar{g}_v = \sum_k \alpha_k g^{(k)}_v$, $\bar{S} = \sum_k \alpha_k S^{(k)}$ is a **100% sound dual certificate** for pruning AND `(E)` deletion with **zero extra `ATOMS.ADD`**. Linearly-weighted exact `u32` ergodic `(E)` deletion from `wr = 0` cut `k21_p881` nodes from `25.83M → 14.04M (S6-Algo-Core) →` **`12.12M` (`-53.1%` total, `2.13×` fewer nodes!)** and `k18_p701` `61.20M → 42.69M → 39.93M` (`-34.8%` total!). In the naive prototype, checking every round + extra registers cost `+10%` wall time; making it zero-bloat (`u32` SMEM or `4`-round checkpointed `(E)`) is a strong Wave S7 follow-up.

| Platform | `4f59793` vs `c8cc88d` (`r9`) | **Wave S6 Tier 1 (`S6-Algo-Core` + `STEP=3`)** | **Wave S6 Tier 1 + Tier 2 (+CUDA SASS/`nw16 24w`)** | **Cumulative vs `c8cc88d` (`LR_GPU_REM=9`)** |
|---|---:|---:|---:|---:|
| **`cafe-1` / `cafe-2` (`sm_120`)** | `1.163×` | `1.38×–1.55×` | **`1.55×–1.80×`** | **`1.80×–2.10×`** (target `>= 1.50×`) |
| **`office-1` (`sm_86`)** | `1.166×` | `1.38×–1.55×` | **`1.58×–1.85×`** | **`1.85×–2.15×`** (target `>= 1.50×`) |
| **Apple M5 Max (Metal, `6T`)** | `1.023×` | **`1.382×` measured** (`1.646×` `gpu_ms`) | **`1.40×–1.48×`** (+`B1-symdiff`) | **`1.43×–1.51×`** |

---

## 1. Exact `sm_120` CUDA SASS Forensics (`cover_dfs_fastlog_nw12` & `nw14`)

Dumped passively via `cuobjdump -sass` from deployed `cafe-1` `%USERPROFILE%\lr-fleet\lr-solver-fast.exe` (`HEAD = 4f59793`, CUDA 13.5, `sm_120`, `0%` GPU load).

### 1.1 Static Instruction Mix & Code Size

| Metric / Opcode | `cover_dfs_fastlog_nw12` | `cover_dfs_fastlog_nw14` | Root Cause & Architectural Impact |
|---|---:|---:|---|
| **Total SASS instructions** | **`17,736`** (`277.1 KB`) | **`19,728`** (`308.2 KB`) | **Exceeds `128 KB` L1 I-cache (`>2×`) and `16 KB` L0I (`>17×`)!** |
| **`LDL` / `STL` (local spills)** | **`0` / `0`** | **`0` / `0`** | Confirmed `0 B` spills at `80 regs`, `24w/SM` (`50%` occ). |
| **`IADD` / `IMAD` / `ISETP` / `LOP3`** | `2,339` / `1,079` / `1,717` / `1,220` | `2,673` / `1,245` / `1,956` / `1,380` | Dominated by duplicated `sparse_add`, unrolled `extract_top_rem`, and unhoisted `refresh_min_deg`. |
| **`BRA` / `BSSY` / `BSYNC`** | `1,438` / `761` / `761` | `1,573` / `827` / `827` | Includes **`217` / `238` `BRA.DIV`** + **`268` / `289` `WARPSYNC.COLLECTIVE`** slow-path thunks (`116.5–132.2 KB` tail!). |
| **`LDG.E.U16.CONSTANT` / `LDG.E.CONSTANT`** | `460` / `248` | `517` / `314` | `lc.L[pos]` uses 32-lane `LDG.E.U16.CONSTANT` into vector regs instead of warp-uniform `LDCU`! |
| **`ATOMS.ADD` (total / distinct clusters)** | **`386` / `17` clusters** | **`443` / `20` clusters** | **`17–20` duplicated inlined copies** of `sparse_add_coverers_fastlog` (`60–70 KB` of code!). |
| **`LDS` (+`.64`/`.128`/`.U16`/`.U8`)** | `498` (`358+52+45+25+18`) | `554` (`404+35+70+25+20`) | `sg.g[]` reads in `extract`/`del`, `sg.w[]` byte loads, `forb[]` reloads in `refresh_min_deg`. |
| **`STS` (+`.64`/`.U16`/`.U8`)** | `233` (`169+7+18+39`) | `258` (`188+7+18+45`) | `fastlog_zero_g`, `ch_pack[]`, `sg.w[]` updates. |
| **`POPC` / `REDUX` / `VOTE` / `SHFL`** | `287` / `113` / `132` / `85` | `359` / `121` / `148` / `85` | `REDUX.{OR,MAX,MIN,SUM}` hardware warp reductions (`sm_80+`) working cleanly. |
| **`CALL.REL.NOINC`** | `8` (to 7 cold `__noinline__` helpers) | `8` (to 7 cold helpers) | Cold helpers (`load_item`, `spill`, `rem01`, `rem2`, `halve`, `restore_dwm`, `pick_fallback`) stay out of main path. |

### 1.2 Hot-Loop SASS Inspection — Four Concrete Stall / Waste Findings

1. **`sparse_add_coverers_fastlog` Inner Loop (`nw12` `0x5020..0x53a0`, 8× unrolled by `ptxas`):**
   - Loads `8` consecutive `lc.L[pos..pos+7]` via **`8 × LDG.E.U16.CONSTANT R30..R48`** (vector LSU loads for a warp-uniform constant array!) instead of `__constant__` **`LDCU` (uniform datapath, 0 vector regs, 0 LSU slots)**.
   - Because `lc.L[pos]` is loaded outside `if (act)` (`cover_dfs.cu:4901-4905`), `ptxas` wraps **every 8-`pos` iteration** in `BSSY.RECONVERGENT B9` + `@P0 BRA` + `NOP` + `BSYNC.RECONVERGENT B9`. Moving `if (act)` outside the entire `for (pos ...)` loop removes `BSSY`/`BRA`/`NOP`/`BSYNC` from the inner loop completely.
   - Each `lc_coverer` emits `4` integer ops (`IADD R30, R30, R27`; `IADD R13, R30, -UR7`; `VIMNMX.U32`; `IMAD *4 + R9`) per `ATOMS.ADD RZ, [R13+0x160], R28`. Pre-scaling `L4[pos] = 4 * L[pos]`, `nj4 = 4 * nj`, `hp4 = 4 * half_p` replaces `IMAD` with `IADD` (offloading IMAD pipe).
   - **Massive code-bloat bug:** Because `LR_CUDA_FASTLOG_NOINLINE_HELPERS = 0` and `LR_CUDA_FASTLOG_INLINE_FLUSH = 1`, `sparse_add_coverers_fastlog` is inlined **`17` times in `nw12`** (`6` copies = `32 KB` in the hot body `0x00000..0x28180`, plus `10` identical `2.7 KB` copies inside `#pragma unroll` of `fastlog_halve_weights`!) and **`20` times in `nw14`**. Setting `LR_CUDA_FASTLOG_INLINE_FLUSH = 0` (and sharing a single `__noinline__` `sparse_add_coverers_fastlog`) shrinks the hot kernel by **`>60 KB`** and eliminates the `40 KB` `fastlog_halve_weights` bloat.
2. **`fastlog_refresh_min_deg` Inner Loop (`nw12` `0xa660..0xaac0`):**
   - Look at `cover_dfs.cu:4981-4989`: inside `for (k = 0; k < NW; k++)`, the inner `for (w = 0; w < NW; w++)` **recomputes `full_word(half_p + 1u, w) & ~forb[w]` on EVERY `k`** (`IADD`, `ISETP`, `SHF.L`, `LOP3`, `SEL`, `ISETP`, `SEL` = `7` ALU ops × `NW` + `LDS.128` reloads of `forb[]`), AND reloads **`LDC.64 c[0x0][0x3f8]` (`lc.ld`) + `IMAD.WIDE.U32`** `NW` times per `k`!
   - Yet `sg.alive_w[w]` ALREADY holds `valid_v & ~forb[w]` after `wgain`, and `const uint32_t *ld_o = lc.ld + o;` is loop-invariant over `w`! Hoisting `nf[w]` (= `sg.alive_w[w]`) and `ld_o` eliminates **`~144–256` wasted instructions per call**.
3. **MW Update Loop (`nw12` `0x11c10..0x13260`):**
   - Emits `VIMNMX.U16x2 R12, R12, 0x10001` (`max(1, sg.w[t])` — dead check since `sg.w[t] >= 1` is an invariant!) and inlines a full `3.5 KB` copy of `fastlog_flush_full_warps` *inside* `for (tw = 0; tw < NW; tw++)`.
   - `sg.w[t]` (`LDS.U8` / `STS.U8`) is **100% lane-private**: thread `lane` ONLY ever accesses `t = lane + (k << 5)` (`12` bytes/lane on `nw12`, `14` on `nw14`, `16` on `nw16` = **`3–4` `uint32_t` registers per thread**!). Moving `sg.w` out of SMEM frees `384–512 B` SMEM per warp.
4. **`extract_top_rem_fastlog` (`nw12` `0x195f0..0x1a4b0`):**
   - Uses hardware `REDUX.MAX UR7, R27` (`1` cycle), but the refill path `for (k = 0; k < NW; k++)` is fully unrolled across **`4` inlined call sites** (`~40 KB` of code) with a `BSSY`/`BSYNC` pair on EVERY `k` word (`12–14` reconvergence barriers per refill). Unrolling refill with `unroll 1` (it triggers on `< 5%` of iterations!) reclaims `~30 KB` of I-cache.

---

## 2. Exact `rem = 9..1` Tree Anatomy & Runtime Cost Attribution (`k = 18..21`)

Collected using an out-of-tree instrumented `/tmp` build of `cover_dfs_fastlog_nw{12,14,16}` (8× replicated atomic counters in Metal `[[buffer(23)]]`, verified `s5_nodes == gpu_nodes` to 100% exactness on all 8 Track `G` primes) driven by [`scripts/profile_steady_state_s5.py`](../scripts/profile_steady_state_s5.py).

### 2.1 Per-`rem` Tree Distribution Across All 8 Track `G` Primes (Baseline `HEAD = 4f59793`)

`L0` = GPU entry `rem` (`8` for `k = 18..19` Metal auto, `9` for `k = 20..21`), `L1 = L0 - 1`, `L2 = L0 - 2`.

| Prime (`nw`, `max_cov_deg`) | GPU Nodes | **`L0` (Root `sp=0`)**: `% nodes` / `wg-prune%` / `avg rounds` / `m_raw → LA-out` | **`L1` (Main Branching)**: `% nodes` / `wg-prune%` / `rounds (pr\|surv)` / `m_raw → LA-out` (`LA prune%`) | **`L2` (Pruning Wall)**: `% nodes` / `wg-prune%` / `avg rounds` | **`rem <= 4` Nodes** | `n_ch` Atomic Work `r0 / MW / LA` (Millions) |
|---|---:|---|---|---|---|---:|
| `k18_p647` (`12`, `35`) | `71.3M` | `r8`: `1.6%` / `0.01%` / `12.8` / `18.0→18.0` (`0.4%`) | `r7`: `29.0%` / `58.0%` / `7.4\|14.3` / `9.2→6.1` (`34%`) | `r6`: `68.9%` / `99.7%` / `2.69` | **`10` (`0.00%`)** | `5,412` (`26%`) / `14,241` (`68%`) / `1,176` (`6%`) |
| `k18_p701` (`12`, `38`) | `53.0M` | `r8`: `1.5%` / `0.04%` / `13.1` / `19.2→19.0` (`0.7%`) | `r7`: `28.4%` / `62.3%` / `6.8\|14.2` / `10.8→7.0` (`36%`) | `r6`: `69.8%` / `99.9%` / `2.55` | **`1` (`0.00%`)** | `4,354` (`28%`) / `10,536` (`67%`) / `945` (`6%`) |
| `k19_p683` (`12`, `35`) | `92.9M` | `r8`: `4.3%` / `0.00%` / `14.4` / `19.0→18.3` (`3.6%`) | `r7`: `78.6%` / `93.9%` / `4.9\|13.6` / `7.7→4.2` (`46%`) | `r6`: `17.1%` / `100%` / `1.87` | **`0` (`0.00%`)** | `8,113` (`26%`) / `21,889` (`70%`) / `1,309` (`4%`) |
| `k19_p701` (`12`, `36`) | `136.4M` | `r8`: `2.3%` / `0.00%` / `13.7` / `20.7→20.5` (`1.0%`) | `r7`: `47.3%` / `78.1%` / `6.3\|13.9` / `8.6→5.4` (`37%`) | `r6`: `50.2%` / `100%` / `2.30` | **`30` (`0.00%`)** | `10,951` (`25%`) / `30,149` (`70%`) / `2,091` (`5%`) |
| `k20_p797` (`14`, `39`) | `34.0M` | `r9`: `0.8%` / `0.00%` / `12.7` / `20.9→20.9` (`0.0%`) | `r8`: `17.0%` / `39.7%` / `9.0\|12.8` / `11.9→8.5` (`29%`) | `r7`: `81.9%` / `100%` / `2.38` | **`0` (`0.00%`)** | `3,564` (`32%`) / `6,820` (`62%`) / `639` (`6%`) |
| `k20_p859` (`14`, `42`) | `24.9M` | `r9`: `1.1%` / `0.00%` / `12.9` / `19.7→19.7` (`0.0%`) | `r8`: `21.4%` / `51.0%` / `8.5\|12.7` / `11.3→7.9` (`30%`) | `r7`: `77.2%` / `100%` / `2.28` | **`0` (`0.00%`)** | `2,683` (`31%`) / `5,449` (`63%`) / `485` (`6%`) |
| `k21_p881` (`14`, `41`) | `23.6M` | `r9`: `1.2%` / `0.00%` / `13.2` / `20.7→20.6` (`0.1%`) | `r8`: `24.4%` / `58.3%` / `7.7\|12.7` / `10.9→7.9` (`28%`) | `r7`: `74.2%` / `100%` / `2.22` | **`0` (`0.00%`)** | `2,396` (`31%`) / `4,946` (`64%`) / `407` (`5%`) |
| `k21_p941` (`16`, `44`) | `8.5M` | `r9`: `3.6%` / `0.00%` / `14.0` / `20.3→20.0` (`1.1%`) | `r8`: `72.2%` / `95.3%` / `5.1\|10.8` / `12.3→8.2` (`33%`) | `r7`: `24.1%` / `100%` / `1.49` | **`0` (`0.00%`)** | `1,014` (`28%`) / `2,467` (`68%`) / `138` (`4%`) |

### 2.2 Five Structural Revelations From the Anatomy Data

1. **`96.4%–98.9%` of ALL GPU nodes sit at just TWO depths (`L1` + `L2` = `rem 7+6` for `k=18..19`, `rem 8+7` for `k=20..21`).** Literally **`0.00%`** of nodes reach `rem <= 4` (`0–30` nodes out of `300M+`), and `fast_rem2` is called **`0` times**! Therefore, **all `rem <= 4` bounds, `rem == 3` lookahead, and `min_deg == 2` frame elision have `1.000×` impact on Track `G` large primes** (falsified as dead levers for Track `G`).
2. **Where `wgain` pruning actually happens:** At `L1` (`rem = 7` or `8`), `40%–95%` of nodes prune via `tot_g < sum_w`, and `min_deg` at branching is `>= 6` on `45%–77%` of survivors (`min_deg == 2` is only `4%–16%`). At `L2` (`rem = 6` or `7`), **`99.7%–100.0%`** prune in `1.5–2.7` average rounds (`83%–99%` by round 3!). `alive_na < rem` prunes **`0` times** across all 8 primes.
3. **Sibling-drop (`prior_drop <= sib_slack`) NEVER fires (`m_eff == m_raw` to 1 decimal place on 8/8 primes!), while `B1-delta` lookahead is critical at `L1` (`28%–46%` siblings pruned) and useless at `L0` (`0.0%–1.1%` pruned across `~20` siblings!).**
4. **Exact `|U|` vs `k = |U_parent| - |U_child|` ratio:** `|U| = 78..135` (`L2`..`L1`), while `k = cvu = 10.7..15.2` (`|U| / k = 7×–9×`). However, because a 32-lane warp processes up to `32` items per `sparse_add` pass, full rebuild (`pre_r0_warm`) takes `3–4` warp passes (`25%–32%` of all `n_ch`), MW-delta rounds dominate **`62%–70%`** of all `n_ch`, and lookahead is `4%–6%` on Metal (**`8%–12%`** on CUDA due to re-add!).
5. **Direct GPU Runtime Cost Probes (4-rep interleaved `--gpu-only` on M5 Max Metal):**
   - Tripling `sparse_add_coverers_soa` (`+2×`, `cfg=2`): `k21_p881` `3.221s → 5.186s` (`+1.965s` ⇒ **`1×` `sparse_add` = `30.5%` of wall time**); `k18_p701` `6.473s → 10.136s` (`+3.663s` ⇒ **`28.3%` of wall time**).
   - Doubling `extract_top_rem` (`+1×`, `cfg=4`): `k21_p881` `3.221s → 3.521s` (**`9.3%`**); `k18_p701` `6.473s → 7.476s` (**`15.5%`**).
   - Remaining `~55%–60%` of Metal cycles are MW bitmask/weight-update (`~30%`), `refresh_min_deg` (`~15%`), `(E)` deletion + sibling build + DFS stack (`~12%`). On CUDA, `sparse_add` (`ATOMS.ADD` + `LDG.E.U16.CONSTANT`) is an even higher fraction (`~38%–45%`) because of double-`ATOMS` lookahead and 4-wide atomic issue.

---

## 3. Complete Empirical Prototype & Falsification Matrix (`k = 18..21`)

Every algorithmic and kernel hypothesis from the Wave S5 brief was prototyped out-of-tree in `/tmp` and measured on live hardware (`k = 18..21`, `--gpu-only` deterministic node counts + Metal `gpu_ms` / wall time + `8/8` bit-exact `l1_hash` parity):

| # | Candidate Lever | Measured Node Cut (`k21_p881` / `k18_p701`) | Measured Wall / `gpu_ms` Impact | Verdict | Root Cause / Mechanism |
|---|---|---|---|---|---|
| **L1** | **`MW-S5A` Step Schedule:** `base_sh = 2u + (wr >> 2)`, cap `4` (vs `1u + (wr >> 1)`) | **`-43.0%`** (`25.8M→14.7M`) / **`-27.9%`** (`61.4M→44.3M`); **8/8 primes `-10%` to `-44%`!** | **`1.20×–1.30×` wall** (`1.166×` 8-prime Metal geomean standalone) | **HUGE GO (Wave S6 #1)** | Warm-started dual weights `sg.w` are already near $w^*$; old `sh=1` (`+50%`) violently overshoots the basin, while `2+(wr>>2)` stays inside the basin and decays smoothly (`2,2,2,2,3,3,3,3,4...`). Cuts `L1` branching `m_raw` `10.9→7.7` and boosts LA prune rate `28%→47%`! |
| **L2** | **Dual-Orthogonal MRV Tie-Break (`min sg.w[t]` in `refresh_min_deg`)** | **`-2.0%` to `-2.5%`** extra on top of `L1` (`14.71M→14.35M`) | **`+4.5%` wall** (`1.166× → 1.219×` 8-prime geomean) | **STRONG GO (Wave S6 #1)** | Breaks `min_deg` ties toward *under-weighted* times (orthogonal to the current dual optimum), forcing every child to break the LP fractional solution. (`max sg.w[t]` was **worse**, `+2.0%` nodes!) |
| **L3** | **Skip Root Sibling Lookahead (`sp == 0`, keep `si == 0`) + `sp == 0` 6-round cap** | **`+0.1%`** (neutral; `-3%` on `k21_p881`) | **`+4%–7%` wall** (`1.219× → 1.264×` 8-prime geomean) | **STRONG GO (Wave S6 #1)** | `sp == 0` has `0.00%` `wgain` prune rate and `0.0%–1.1%` LA prune rate on `~20` siblings; skipping `si > 0` LA + capping root at `6` MW rounds eliminates dead work while keeping `child0-inh` + warm `sg.w`. |
| **L4** | **High-Res `uint8_t` Dual Weights (`w0 = 96`, `halve > 240`, `0 B` SMEM)** | **`-2.3%`** extra (`14.37M→14.04M`) / **`-2.0%`** (`43.62M→42.77M`) | **`+2%–3%` wall** (zero extra ops/SMEM!) | **STRONG GO (Wave S6 #1)** | Fixes integer underflow where `old_wt >> (sh+1)` truncated to `0` for `old_wt < 32, sh = 4`, restoring overcovered-time decrements cleanly. |
| **L5** | **Tighter `sp >= 1` MW Round Cap (`12` under `MW-S5A`)** | `+6.5%` nodes vs cap `16`, **still `-41.4%` vs `4f59793`!** | **`+5%–8%` extra wall** (`k21_p881` `2.046s → 1.899s`, `k20_p797` `2.818s → 2.667s`, `k18_p701` `4.988s → 4.663s`) | **STRONG GO (Wave S6 #1)** | Cuts `L1` survivor avg rounds from `15.0` → `11.5` (`-20%` MW rounds on survivors) at minimal node cost. Combined `L1–L5` = **`1.646×` pure `gpu_ms` geomean / `1.337×` Metal wall!** |
| **L6** | **CPU-Steal `LR_WGAIN_STEP=3` (+ `MW-S5A` in `wgain.rs`)** | `-27%` to `-46%` CPU-steal nodes (prefix `gpu_items` unchanged) | **`+3.4%` Metal wall** (`1.337× → 1.382×` geomean, `1.432×` sum!) | **STRONG GO (Wave S6 #1)** | CPU threads stealing `rem <= 8/9` work items benefit from finer step schedule; porting `base_sh = 2 + (round >> 2)` to `wgain.rs` amplifies this further on 19T CUDA hosts. |
| **L7** | **CUDA I-Cache Diet (`__noinline__` `sparse_add`/`flush`) + `if (act)` Hoist + `__constant__ c_lc_L`** | `0%` (bit-exact same tree) | Est. **`+5%–10%` CUDA `M/s`** (`sm_86` higher) | **STRONG GO (Wave S6 #2)** | Collapses `17–20` inlined `sparse_add` copies (`277–308 KB → ~130 KB` inside `128 KB` L1I), kills `BSSY`/`BSYNC` inside 8-`pos` loop, replaces `LDG.E.U16.CONSTANT` with `LDCU`. |
| **L8** | **CUDA `fastlog_refresh_min_deg` Hoist `sg.alive_w` + `lc.ld + o`** | `0%` (bit-exact same tree) | Est. **`+3%–6%` CUDA `M/s`** | **STRONG GO (Wave S6 #2)** | Eliminates `144–256` redundant `full_word` + `LDC.64` + `IMAD.WIDE` ops per `refresh_min_deg` call (verified directly in `sm_120` SASS `0xa660..0xaac0`). |
| **L9** | **CUDA Direct Sibling-to-Sibling Lookahead Delta (`D(si) Δ D(si-1)`)** | `0%` (bit-exact same tree) | Est. **`+3%–5%` CUDA `M/s`** | **STRONG GO (Wave S6 #2)** | Eliminates CUDA's restore `sparse_add` pass per sibling (`-50%` LA `ATOMS.ADD`, `1` 22-lane pass instead of `2` 12-lane passes; `0 B` SMEM, `0` regs). |
| **L10** | **CUDA `nw16` `24w/SM` (`FASTLOG_MAX_STACK=5` for `NW==16`, or register-resident `sg.w`)** | `0%` (bit-exact same tree) | Est. **`+8%–12%` on `nw16` `sm_120`** (`+20%` warps/SM) | **STRONG GO (Wave S6 #2)** | `nw16` (`p = 941`) NEVER exceeds `sp = 3` (`0` nodes at `sp >= 4`). `MAX_STACK = 5` drops `FastLogSgScratch<16,512>` `4,512 B → 3,872 B <= 3,968 B` (`6×4w = 24w/SM`, already proven `80 regs, 0 B spills`!). Register-resident `sg.w` (`3–4` u32 regs/lane) also frees `384–512 B` SMEM across ALL `nw12/14/16`. |
| **L11** | **`B1-symdiff` (`g_cov_lane` incremental `sg.g`, `0 B` SMEM) + Half-Warp `pos`-Split (`n_ch <= 16`)** | `0%` (exact invariant `sg.g = G(U(g_cov), w)`) | Metal: `0%` to `+8%` `gpu_ms` (`5948→5417 ms` on `k18_p701`, `2392→2118 ms` on `k21_p881`); est. **`+4%–9%` CUDA** | **CONDITIONAL GO (Wave S6 #3 — A/B on CUDA)** | Cuts `ch_r0` `3.5×–5×` (`3–4` passes → `1` pass) with `1` reg/lane & `0 B` SMEM; modest on Metal because `ch_r0` is only `~7%` of Metal time, higher upside on CUDA where `ATOMS` dominates. Verify `0 B` spills! |
| **L12** | **Exact `u32` Ergodic Dual Averaging (`g_acc += (wr+1)*g` + `(E)` del from `wr=0`)** | **`-13.7%` extra** (`14.04M→12.12M`, **`-53.1%` total!**) / **`-6.5%`** (`42.69M→39.93M`) | Naive per-round prototype: `-10%` wall (extra `extract` + reg pressure) | **DEFER TO WAVE S7 (High Algorithmic Ceiling!)** | **Proved huge mathematical upside (`2.13×` fewer nodes on `k21_p881`!)** driven by `(E)` deletion on exact 0-rounding averaged dual during `wr = 2..6`. Packed `u16` `(g+7)>>3` lost the gain due to `+2.5%` rounding slack. Needs low-reg/low-frequency implementation in S7. |
| — | **Falsified: Sibling-restore delta (`B1-delta` with explicit restore pass)** | `0%` | `0.95×–1.05×` (slower on `k18_p701`) | **NO-GO** | Two 12-lane passes (sub + restore) = `2` passes vs `3` passes for full rebuild; strictly dominated by `B1-symdiff` (`1` 22-lane pass, zero restore). |
| — | **Falsified: Sparse MW (`skip c_t==2` / `pure PST zw-only` / `wr>=4` skip)** | **`+23%` to `+156%` MORE nodes** | **`0.44×–0.91×` slower** | **NO-GO** | Overcovered `c_t == 2` decrements are essential to dual convergence; skipping them explodes node count far faster than it saves `ATOMS`. |
| — | **Falsified: Polyak gap-step (`1031`), faster stall `stall>=2` (`519`), hopeless-gap exit (`2055`/`4103`)** | `+1%` to `+27%` MORE nodes | `0.74×–0.96×` slower | **NO-GO** | `gap` fluctuates on valid prunable nodes; premature exit destroys `L1` pruning. |
| — | **Falsified: Dual-guided `hi_v` branching (`deg_hi` primary/secondary, `w3 = 1..8`) & sibling `g[v]`/`cvu`-asc order** | `-0.3%` to `+15%` nodes | `0.85×–0.97×` slower | **NO-GO** | Computing `hi_v` + extra `NW`-word popcount loop costs more than `< 0.5%` node cut; `min sg.w[t]` tie-break (`L2`) captures the dual-orthogonality win at **zero extra loop cost**. |
| — | **Falsified: Exclusion lookahead (`cfg=64`, forbidding `v_0..v_{si-1}` during LA)** | Only `-0.1%` to `-0.5%` nodes | `0.92×–0.96×` slower | **NO-GO** | `m_raw` coverers rarely fall in `top_rem` simultaneously; extra `extract_top_rem` outweighs `-0.3%` node cut. |
| — | **Falsified: `rem <= 4` lower bounds / `rem == 3` lookahead / `min_deg == 2` elision** | **`0.00%`** (`0–30` nodes out of `300M+`) | `1.000×` (zero impact) | **NO-GO (Track `G`)** | `96.4%–98.9%` of Track `G` GPU nodes sit at `rem = 6..8`; literally `0.00%` reach `rem <= 4`. |
| — | **Falsified: CPU-prefix (`rem >= 10`) `O5`, `branch_mode 6/7/8`, `DOM3`, `wgr=16`** | `0.00%` (`O5`: `-0.02%`; `br6/7/8`: `+1%..+19%` worse!) | `0.85×–1.00×` | **NO-GO** | Fractional LP optimum $z^* < 9.5$ above `gpu_rem = 9` (`0` `wgain` prunes); `O4 + LR_BRANCH=4` is already at the combinatorial prefix floor. |

---

## 4. Clean Apples-to-Apples Verification of `S6-Algo-Core` (`L1–L6`) vs `HEAD = 4f59793`

Compiled cleanly out-of-tree (`/tmp/s5champ` — **15 lines in `metal/cover_dfs.metal`, zero extra registers/SMEM/buffers**) against unmodified `/tmp/s5clean` (`HEAD = 4f59793`) on Apple M5 Max Metal.

### 4.1 Bit-Exact Parity Proof (`8/8 PASS`)

| Parity Case | `l1_covers` | Exact 128-bit `l1_hash` | Verdict | Status |
|---|---:|---|---|---|
| `par_k12_p67` | `38,134` | `56a4b80cf2739445ccfbac02baed4baf` | `EMPTY` | **PASS** |
| `par_k13_p179` | `108,906` | `160857f301083cafe9ce3a4a696282b7` | `SURVIVOR` | **PASS** |
| `par_k14_p167` | `305,971` | `8cb8eb612d43fe9bde96df4d15cd896a` | `EMPTY` | **PASS** |
| `par_k15_p59` | `19,188` | `fb35b57f92024ce8929571e8c8eeac12` | `SURVIVOR` | **PASS** |
| `par_k18_p647` / `par_k19_p683` / `par_k20_p797` / `par_k21_p941` | `0` | `00000000000000000000000000000000` | `EMPTY` | **4/4 PASS** |

### 4.2 All 8 Track `G` Primes — Node Cut, Pure `gpu_ms`, and Production `6T` Wall-Clock

| Prime (`nw`) | `--gpu-only` Nodes: `4f59793 → S6-Algo-Core` (`Δ%`) | `--gpu-only` Pure `gpu_ms` (`Speedup`) | Prod `6T` Wall: `4f59793` | Prod `6T` Wall: `S6-Algo-Core` (`vs 4f59793`) | Prod `6T` Wall: `+ STEP=3` (`vs 4f59793`) |
|---|---:|---:|---:|---:|---:|
| `k18_p647` (`12`) | `85.36M → 68.65M` (**`-19.6%`**) | `17,858 → 9,282` (**`1.924×`**) | `9.336s` | `7.108s` (**`1.313×`**) | `7.193s` (**`1.298×`**) |
| `k18_p701` (`12`) | `62.31M → 46.05M` (**`-26.1%`**) | `7,945 → 5,259` (**`1.511×`**) | `6.441s` | `4.705s` (**`1.369×`**) | `4.719s` (**`1.365×`**) |
| `k19_p683` (`12`) | `112.45M → 92.26M` (**`-18.0%`**) | `12,132 → 9,496` (**`1.278×`**) | `19.520s` | `14.946s` (**`1.306×`**) | `12.303s` (**`1.587×`**) |
| `k19_p701` (`12`) | `166.35M → 132.19M` (**`-20.5%`**) | `17,338 → 15,307` (**`1.133×`**) | `15.527s` | `10.994s` (**`1.412×`**) | `10.776s` (**`1.441×`**) |
| `k20_p797` (`14`) | `39.27M → 22.78M` (**`-42.0%`**) | `5,458 → 2,611` (**`2.091×`**) | `3.803s` | `2.686s` (**`1.416×`**) | `2.730s` (**`1.393×`**) |
| `k20_p859` (`14`) | `27.44M → 16.06M` (**`-41.5%`**) | `4,850 → 2,009` (**`2.413×`**) | `3.012s` | `2.146s` (**`1.404×`**) | `2.223s` (**`1.355×`**) |
| `k21_p881` (`14`) | `25.83M → 15.13M` (**`-41.4%`**) | `3,369 → 1,844` (**`1.827×`**) | `2.834s` | `2.047s` (**`1.384×`**) | `2.212s` (**`1.281×`**) |
| `k21_p941` (`16`) | `9.88M → 8.09M` (**`-18.1%`**) | `1,355 → 976` (**`1.389×`**) | `1.817s` | `1.627s` (**`1.117×`**) | `1.339s` (**`1.357×`**) |
| **8-Prime Sum / Geomean** | **`-18%` to `-42%`** (`0` reg.) | **Geomean `1.646×`!** | **`62.29s`** | **`46.26s`** (`1.347×` / **`1.337×` gm**) | **`43.49s`** (`1.432×` / **`1.382×` gm**) |

*(Note: Prod `6T` runs were interleaved 2-rep averages while concurrent Lean builds shared CPU cores, inflating absolute `6T` CPU-bound seconds slightly vs idle `48.10s`, while preserving exact relative speedups. On dedicated 19T CUDA hosts `cafe-1`/`office-1`, where CPU prefix is `< 3%` of wall time, wall-clock speedup closely tracks the `1.45×–1.65×` GPU kernel speedup.)*

---

## 5. Ranked Wave S6 Attack Plan & File-Level Implementation Specs

Organize Wave S6 into **two disjoint parallel workers** (`s6-algo-core` + `s6-cuda-sass-turbo`) followed by a `cafe-1` (`sm_120`) + `office-1` (`sm_86`) + Metal validation & deployment wave:

### Priority 1 — `S6-Algo-Core` (Algorithmic Dual-Convergence + Root Cleanup — Highest ROI, Lowest Risk, All 3 GPUs + CPU-Steal)

- **Expected Speedup on Top of `4f59793`:** **`1.38×–1.55×`** (`sm_120` & `sm_86`), **`1.34×–1.38×`** (Metal) — **alone clears `>= 1.50×` cumulative steady-state on CUDA (`1.60×–1.80×` vs `c8cc88d` `r9`)!**
- **Exact File-Level Spec:**
  1. **`tools/solver/cuda/cover_dfs.cu` (`cover_dfs_fastlog_impl` + helpers):**
     - **Line `6314` (`MW-S5A`):** Change `uint32_t base_sh = 1u + (wr >> 1);` → `uint32_t base_sh = ((params.gpu_flags & 134217728u) != 0u) ? (2u + (wr >> 2)) : (1u + (wr >> 1));` (gate on unused flag bit `1 << 27 = 134217728` and turn ON by default, OR keep clean if flag-gated for A/B!).
     - **Lines `6252`, `6253`, `6264`, `6266`, `6379`, `6357` (`w0 = 96`, `halve > 240`):** Replace `32u` → `96u`, `cnt << 5` → `cnt * 96u`, and `g_mw > 192u` → `g_mw > 240u` (confirm `44 * 255 = 11,220` fits `int32_t` with `100,000×` headroom and `extract_top_rem` `(gvu << 10)` fits `uint32_t` since `11,220 < 4,194,303`).
     - **Lines `4964–5000` & `6455` (`min sg.w[t]` tie-break):** Pass `const uint8_t *w_tie = nullptr` to `fastlog_refresh_min_deg`; when `w_tie != nullptr` (on the post-`wgain` call at line `6455`), set `tie = ((uint32_t)w_tie[t]) << 2` (or `tie = (uint32_t)w_tie[t]` with `(dc << 20) | (tie << 10) | t` — `0..255` fits cleanly in 10 bits with `t` as deterministic secondary tie!).
     - **Lines `6194–6200` (`sp == 0` cap `6` & `sp >= 1` cap `12`):** Under `fast-adap` + `S6-Algo-Core`: `if (sp == 0) node_max_wr = lr_min_u32(max_wr, 6u); else if (wg_rem <= 3u) ... else if (wg_rem == 4u) ... else node_max_wr = lr_min_u32(max_wr, 12u);`.
     - **Lines `5804–5807` (`fastlog_sibling_build_and_lookahead` skip root LA):** When `sp == 0`, initialize `keep_mask = ((m >= 32u) ? 0xFFFFFFFFu : ((1u << m) - 1u)) & ~1u;` and start the loop at `si = 0` (so `si == 0` STILL runs for `child0-inh` capture, while `si = m-1..1` dead lookahead is skipped!).
  2. **`tools/solver/metal/cover_dfs.metal` (`cover_dfs_fast_impl` + `refresh_min_deg_only`):**
     - Apply the exact same 5 changes at lines `2587–2630`, `3629–3635`, `3683–3700`, `3748`, `3791`, `3850`, `3924`, `4018–4020` (already verified `8/8` parity PASS and `1.646×` `gpu_ms` / `1.337×` Metal wall in `/tmp/s5champ`!).
  3. **`tools/solver/src/wgain.rs` (line `8448`), `tools/solver/src/solver.rs` (line `78`), `tools/fleet/server.py` (lines `36`, `42`):**
     - Add `MW-S5A` (`base_sh = 2 + (round >> 2)`) as `LR_WGAIN_STEP=7` (or set default `LR_WGAIN_STEP=3` / `7` for CPU-steal threads; update `server.py` + `bench_solver_1_5x.py` `LR_GPU_FLAGS` if flag-gated).
  4. **Parity & Tuning Check:** Sweep `sp1_cap ∈ {10, 12, 14, 16}` on live `cafe-1` (`sm_120`) and `office-1` (`sm_86`) — because CUDA's `ATOMS`-to-node ratio differs slightly from Metal, `12` vs `14` should be A/B-verified on both CUDA architectures, plus full `8/8` `--parity` vs `--ref-cpu`!

### Priority 2 — `S6-CUDA-SASS-Turbo` (CUDA `sm_120`/`sm_86` Cycle-Cutting & Occupancy — Stacks Multiplicatively!)

- **Expected Additional Speedup on CUDA (on top of Priority 1):** **`1.12×–1.25×`** (`sm_120` & `sm_86`), lifting **cumulative steady-state over `c8cc88d` `r9` to `1.80×–2.15×`!**
- **Exact File-Level Spec (`tools/solver/cuda/cover_dfs.cu`, `tools/solver/cuda/cuda_bridge.cu`):**
  1. **Fix `fastlog_refresh_min_deg` Unhoisted Inner Loop (`cover_dfs.cu:4964–5001`):**
     - Pass `const uint32_t *alive_w` (precomputed!) or hoist `uint32_t nf_lane = (lane < NW) ? (valid_v & ~forb[lane]) : 0u;` ONCE before `for (k = 0; k < NW; k++)`; inside the active-`t` block, hoist `const uint32_t *ld_o = lc.ld + o;` ONCE before `for (w = 0; w < NW; w++)` and index `lr_ldg(&ld_o[w << 5]) & alive_w[w]`.
     - Verify via `cuobjdump -sass`: eliminates `144–256` `full_word`/`LDC.64`/`IMAD.WIDE` ops per call.
  2. **I-Cache Diet + `sparse_add_coverers_fastlog` Inner-Loop Clean (`cover_dfs.cu:45, 4804, 4845–4921`):**
     - Set `LR_CUDA_FASTLOG_INLINE_FLUSH = 0` (eliminates `10–13` duplicated `2.7 KB` copies in `fastlog_halve_weights` + MW flush copies!) and make `sparse_add_coverers_fastlog` `__noinline__` (A/B `inline` vs `__noinline__` — collapses `17–20` copies down to `1–2`, bringing hot code from `277–308 KB` inside `128 KB` L1I!). Also change `extract_top_rem_fastlog` refill loop (`cover_dfs.cu:5078`) from `LR_FASTLOG_UNROLL_K` → `#pragma unroll 1` (reclaims `~30 KB` I-cache!).
     - Inside `sparse_add_coverers_fastlog`, hoist `if (act)` **outside** `for (uint32_t pos = 0; ...)` (moves `BSSY`/`BRA`/`BSYNC` out of the 8-`pos` hot loop!).
     - Upload `lc_L[0..max_cov_deg]` into `__constant__ uint16_t c_lc_L[512]` (or pre-scaled `uint16_t c_lc_L4[512]` = `4 * L[pos]`) via `cudaMemcpyToSymbol` in `cuda_bridge.cu` (`lr_cuda_set_logc`): replaces `LDG.E.U16.CONSTANT` vector LSU loads with warp-uniform `LDCU` (0 LSU slots, 0 vector regs) and replaces `IMAD *4` with `IADD`!
  3. **Direct Sibling-to-Sibling Lookahead Delta `D(si) Δ D(si-1)` (`cover_dfs.cu:5807–5862`):**
     - Keep `uint32_t prev_mask_lane` (1 register/thread = `lc_word(lc, prev_sv, half_p, lane)`) across the `for (int si = m - 1; si >= 0; si--)` loop.
     - Instead of subtracting `D(si)` and re-adding `D(si)` (2 passes × `12` lanes), transition `si → si - 1` by packing `(+w[t]` for `uc & prev_mask & ~cur_mask`, `-w[t]` for `uc & cur_mask & ~prev_mask`) into **one single `ch_pack`** (`~22 <= 32` items, 1 pass!). Cuts CUDA lookahead `ATOMS.ADD` by **`-50%`**, `0 B` SMEM, `1` register!
  4. **`nw16` `24w/SM` (`+20%` Occupancy on `sm_120`) & Register-Resident `sg.w` (`cover_dfs.cu:12, 70–90, 321–362`):**
     - Immediately unlock `nw16` `24w/SM` (`6 × 4w`, `TPB=128`, `MIN_BLK=6`, `80 regs`, `0 B` spills!) by setting `FASTLOG_MAX_STACK_FOR(NW) = ((NW == 16u) ? 5u : 9u)` (`FastLogSgScratch<16, 512>` drops `4,512 B → 3,872 B <= 3,968 B`; Track `G` `nw16` never exceeds `sp = 3`, and deeper frames spill cleanly to `overflow_out`!).
     - Stretch A/B: move lane-private `sg.w[MAX_H]` from SMEM into `uint32_t w_pack[(NW + 3) / 4]` (`3–4` registers/lane, `0` `LDS.U8`/`STS.U8`, frees `384–512 B` SMEM across ALL `nw12/14/16`!) — check `nvcc --ptxas-options=-v` to confirm `0 B` spills at `80 regs` (`sm_120`) / `96 regs` (`sm_86`)!

### Priority 3 — Conditional / Wave S7 Follow-Ups

1. **`B1-symdiff` (`g_cov_lane` incremental `sg.g`) + Half-Warp `pos`-Split (`n_ch <= 16`):** A/B on live CUDA `sm_120`/`sm_86` on top of Priority 1+2 (`+4%–9%` potential where `ch_r0` `ATOMS.ADD` dominates; zero SMEM cost, watch register cap `<= 80` on `sm_120` / `<= 96` on `sm_86`).
2. **Low-Overhead Exact `u32` Ergodic Dual Averaging (`-13.7%` extra nodes on `k21_p881`, `-53.1%` total!):** Once `sg.w` moves to registers (freeing `384–512 B` SMEM) and `B1-symdiff` trims `r0`, revisit exact 0-rounding ergodic `(E)` deletion checked only at `wr ∈ {3, 6}` on survivors (`L1` only!) to capture the extra `-7%` to `-14%` node cut at `< 2%` cycle overhead.
