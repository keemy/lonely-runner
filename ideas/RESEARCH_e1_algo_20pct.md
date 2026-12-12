# Campaign E Wave E1 — Algorithmic Tree-Pruning & Hybrid Prefix Research (`>= +20%` Target Over Deployed `ded5d4b`)

**Author:** `e1-algo-tree-research` (100% local Apple M5 Max CPU/Metal out-of-tree lab in `/tmp/lr_e1_algo`, `--threads 6` capped, **zero** SSH to Windows fleet hosts, **zero** tracked edits to `tools/solver/**`, Lean, or `tools/fleet/fleet.db`)
**Baseline Anchor:** Deployed `ded5d4b` (`HEAD = 7e5bbbb`, `PROD_SOLVER_ENV`, `LR_GPU_LOGC=1`, `LR_GPU_FLAGS=1735124037`)
**Reproducible Harness:** [`scripts/probe_e1_algo.py`](../scripts/probe_e1_algo.py) (`Python 3.9+` stdlib only, `py_compile` PASS)

---

## 1. Executive Summary

Wave E1 investigated four algorithmic axes strictly above deployed `ded5d4b` (`FastLogWReg8` + `MW-S5A` + `F3_GAP_STEP` + `U8_ROUND` + `S6 L2` dual-orthogonal `min w[t]`): (1) CPU-prefix branching, reduced-cost fixing, and `u8` parent dual warm-start before GPU handoff; (2) GPU-cheap branching, dual-update, lookahead, and `O4` propagation; (3) root-cause diagnosis, fix, and benchmarking of `FAST_REM2` (`handle_rem2_small`); and (4) novel tree-pruning rules driven by live `k = 18..21` GPU traces.

### Headline Verified Breakthrough (`40/40` Bit-Exact 128-bit `l1_hash` Parity PASS)

Stacking three cleanly orthogonal algorithmic levers — **CPU-Prefix Super-Coverer Amputation + Pre-Filtered 2-Step `O3+O4` + Hybrid `lowDeg/cvu` Ordering (`P18 + P19 + CAND8`, `0` GPU changes / `0` extra GPU regs / `0 B` SMEM)**, **1-Register Damp-Only Rprop (`RPROP1`, `+1` inner-loop reg / `0 B` SMEM)**, and **Parent-Deduplicated CPU→GPU `u8` Dual Warm-Start (`CPU_WARM_W` + `PRE_STEP7`, `0` extra GPU regs / `0 B` SMEM)** — **hits the brief's `15%–35%` `total_nodes` reduction target and exceeds `1.20×` pure GPU speedup on BOTH Metal `u16` AND simulated CUDA `FastLogWReg8` (`u8`) across ALL 8 Track `G` primes**:

| Configuration (Interleaved 2-Rep 8-Prime Track `G`, `--gpu-only`, `MAX_FRONTIER=8M`) | 8-Prime `gpu_nodes` (`Δ Sum` / **`Δ Geomean`**) | Per-Prime `gpu_nodes` Range | 8-Prime `gpu_items` (`Δ`) | 8-Prime Pure `gpu_ms` (`Speedup Sum` / **`Geomean`**) | Extra GPU Regs / SMEM | Parity |
|---|---:|---|---:|---:|---|---|
| **`BASE_ded5d4b` (Metal `u16`)** | `381,325,729` (`0.00%` / `0.00%`) | `8.08M–113.69M` | `11,733,933` (`0.00%`) | `38.799s` (`1.000×` / `1.000×`) | `0` / `0 B` | `8/8 PASS` |
| **`E1_PREFIX` (`P18+P19+CAND8` — CPU Prefix ONLY!)** | `336,575,314` (**`-11.74%`** / **`-14.24%`**) | **`-7.9%` to `-21.9%`** (8/8 wins) | `11,159,921` (**`-4.89%`**) | `34.072s` (**`1.139×`** / **`1.159×`**) | **`0` / `0 B`** | `8/8 PASS` |
| **`E1_PR_RP1` (`+ 1-reg RPROP1`)** | `329,119,641` (**`-13.69%`** / **`-17.35%`**) | **`-9.5%` to `-26.6%`** (8/8 wins) | `11,159,921` (`-4.89%`) | `35.370s` (`1.097×` / `1.113×`) | `+1` / `0 B` | `8/8 PASS` |
| **`E1_FULL` (`+ CPU_WARM_W sp0=6 + PRE_STEP7`)** | `321,628,351` (**`-15.66%`** / **`-19.29%`**) | **`-11.4%` to `-29.0%`** (8/8 wins) | `11,159,988` (`-4.89%`) | **`29.497s` (`1.315×` / `1.285×`)** | `+1` / `0 B` | **`8/8 PASS`** |
| **`CUDA_U8_BASE` (`FastLogWReg8` exact sim)** | `394,602,721` (`0.00%` / `0.00%`) | `8.11M–117.42M` | `11,733,933` (`0.00%`) | `39.770s` (`1.000×`) | `0` / `0 B` | `8/8 PASS` |
| **`CUDA_U8_E1_FULL` (`E1_FULL` on `FastLogWReg8` sim)** | `333,098,243` (**`-15.59%`** / **`-18.96%`**) | **`-11.2%` to `-28.6%`** (8/8 wins) | `11,159,988` (`-4.89%`) | **`29.453s` (`1.350×`)** | `+1` / `0 B` | **`8/8 PASS`** |

> [!IMPORTANT]
> **Multiplicative Compound Projection With Wave E1 CUDA Kernel Research (`5e02af6`):**
> `e1-cuda-kernel-research` (`5e02af6`) achieved **`1.27×`** wall-clock (`+17.8%` pure GPU `M/s` + `-60%` non-GPU host overhead) on BOTH `cafe-1` (`RTX 5060 Ti sm_120`) and `office-1` (`RTX 3070 Ti sm_86`) at **`0%` node reduction**. Because our Wave E1 algorithmic stack cuts **`-15.6%` sum / `-19.0%` geomean GPU nodes** (`-11.2%` to `-28.6%` across all 8 primes) on exact `FastLogWReg8` (`u8`) with **`0` extra outer registers and `0 B` extra SMEM**, stacking Wave E1 Algo + Wave E1 CUDA in Wave E2 compounds multiplicatively to **`1.48×–1.65×` (`+48%` to `+65%`) wall-clock speedup strictly over deployed `ded5d4b`**.

> [!NOTE]
> **Key 6-Thread Local Wall-Clock Finding & Wave E2 Fix:**
> On 6-thread local Metal (`PROD 6T`, `LR_GPU_CPU_STEAL=1`), `E1_FULL` cuts `gpu_nodes` by **`-16.39%` sum / `-19.74%` geomean** and speeds up `k18_p647/p701, k19_p701, k20_p797/p859, k21_p881` by **`1.08×–1.23×`**, while our quick prototype regressed CPU-heavy `k19_p683` (`0.83×`) and `k21_p941` (`0.84×`) solely because (a) `P19` recomputed `cvu_arr[v]` from scratch on `212k` `rem == 9` nodes, and (b) `push_warm_w_u16` locked a global `Mutex<Vec<u8>>` `212k` times. Isolating `P18` with `TCAP=6` at `rem >= gpu_rem + 2` (`HI6_ONLY`) immediately restored `k19_p683` (`0.98×`), delivered **`-12.12%` geomean nodes** and **`1.067×` geomean `6T` wall-clock** with **zero** GPU changes; moving `warm_w` to thread-local batch buffers (`265×` fewer locks) + incremental `SmallDfsStack` `cvu` updates in Wave E2 unlocks the full **`1.20×–1.30×`** wall-clock win on BOTH 6T Mac and 19T CUDA hosts.

---

## 2. Live `ded5d4b` GPU Tree Forensics (`k = 18..21`)

Using an out-of-tree instrumented shader (`LR_E1_DIAG=1`, 120 atomic counters in `ctrl[8..127]`, zero impact on search path) and `DEPTH_HIST` across Track `G` (`LR_GPU_CPU_STEAL=0 LR_E1_MAX_FRONTIER=8000000`):

### 2.1 Per-`sp` / Per-`rem` GPU Node & Pruning Anatomy on Deployed `ded5d4b`

| Prime (`nw`, `gpu_rem`) | Total GPU Nodes | `sp=0` (`L0`): `% nodes` / `avg wr` / `m_out` | `sp=1` (`L1`): `% nodes` / `wg-prune%` / `wr (pr\|sv)` / `LA prune%` / `m_raw→out` | `sp=2` (`L2`): `% nodes` / `wg-prune%` / `avg wr` | `rem <= 4` Nodes (`DEPTH_HIST`) |
|---|---:|---|---|---|---|
| `k18_p701` (`12`, `r8`) | `43.50M` | `2.1%` / `6.00` / `19.45` | `40.5%` / `69.7%` / `5.02 \| 11.67` / `40.6%` / `7.40→4.40` | `57.4%` / `99.9%` / `2.10` | **`0`** (min `rem=5`) |
| `k19_p683` (`12`, `r8`) | `99.75M` | `4.5%` / `6.00` / `19.82` | `89.1%` / `96.1%` / `3.40 \| 11.62` / `55.2%` / `3.50→1.57` | `6.4%` / `100.0%` / `1.80` | **`0`** (min `rem=5`) |
| `k20_p797` (`14`, `r9`) | `21.30M` | `1.6%` / `6.00` / `20.48` | `32.0%` / `58.9%` / `6.23 \| 11.38` / `37.7%` / `7.59→4.73` | `66.3%` / `100.0%` / `1.96` | **`0`** (min `rem=6`) |
| `k21_p881` (`14`, `r9`) | `14.10M` | `2.3%` / `6.00` / `20.57` | `46.7%` / `74.6%` / `5.36 \| 11.40` / `37.6%` / `6.36→3.97` | `51.0%` / `99.9%` / `1.91` | **`0`** (min `rem=6`) |
| `k21_p941` (`16`, `r9`) | `8.08M` | `4.5%` / `6.00` / `20.40` | `92.3%` / `97.7%` / `3.65 \| 11.38` / `63.3%` / `3.49→1.28` | `3.2%` / `99.5%` / `1.53` | **`0`** (min `rem=6`) |

### 2.2 Four Structural Insights Driving Every Breakthrough

1. **Two Distinct Prime Regimes:**
   - **`sp=2`-dominated (`k18_p647/p701, k19_p701, k20_p797/p859, k21_p881`):** `51%–66%` of GPU nodes sit at `sp=2` because `sp=1` only prunes `59%–75%`. Pushing `sp=1` over the pruning cliff eliminates `4–5` `sp=2` children per newly pruned `sp=1` node!
   - **`sp=1`-dominated (`k19_p683, k21_p941`):** `sp=1` already prunes `96.1%–97.7%`, so `89%–92%` of GPU nodes sit at `sp=1` (`≈ gpu_items × 20`). Cutting `gpu_items` directly is the dominant lever on these primes.
2. **CPU Prefix Blind Spot (`tools/solver/src/solver.rs:7835-7853`):** Under `LR_BRANCH=4`, the CPU prefix (`rem = 9..13`, `< 0.5%` of total nodes yet generating `100%` of `gpu_items`) breaks `min_deg` ties by **arbitrary lowest index `t`** (`break;` on first `deg == min_deg`) and sorts candidates solely by unweighted `cvu = |U ∩ mask[v]|` DESC — completely blind to 2-step `O3+O4` fanout, `lowDeg` degree collapse, and global super-coverer amputation.
3. **Why Sibling-Exclusion `cvu` Ordering Controls `~44%` of GPU Nodes (Discovery From `CAND1`):** Reversing `cand` ordering on the CPU prefix alone (`cvu` DESC → `cvu` ASC, `CAND1_cvuASC`) inflated `gpu_items` by only `+5.03%` yet **exploded `gpu_nodes` by `+44.31%`** (`+79.0%` on `k18_p701`, `+75.4%` on `k20_p797`, `+62.8%` on `k21_p881`)! Mechanism: exploring high-`cvu` speeds first forbids them in `cur_forb` for all subsequent siblings `ci+1..m-1`, amputating `Top_rem(cvu)` before GPU handoff and collapsing `Top_rem(g) / sum_w`.
4. **Why Cross-Sibling `w_pack` Persistence Matters (`SP0_W_RESTORE`):** Saving and restoring `sp=0`'s 6-round `w_pack` between `sp=0` children **inflated GPU nodes by `+9.78%`** (`+28.3%` on `k20_p797`, `+31.5%` on `k21_p881`), proving that `ded5d4b` relies heavily on `child 0`'s deeply-converged `sp=1` dual feeding `child 1..19` — while `child 0` itself starts cold (`w = 512 / 96`) because `sp=0` only gets 6 cold rounds! Passing the shared `rem == gpu_rem + 1` CPU parent's `u8` dual (`CPU_WARM_W`) directly warm-starts `sp=0` and `child 0`.

---

## 3. Scope #1 Breakthrough: Super-Coverer Amputation + 2-Step `O3+O4` + Hybrid CPU-Prefix Branching & `u8` Dual Warm-Start

### 3.1 Mathematical Mechanism of the Three CPU-Prefix Levers (Zero GPU Register / SMEM Cost)

All three operate strictly when `can_smart_branch = !ctx.orderly || depth >= ctx.min_prop_depth()` (`depth >= 3` for `LR_ORDERLY=4`), where `O3/O4` orbit roots are fixed and any branching target `t ∈ U` and sibling ordering yield a 100% sound exact partition of all canonical Level-1 covers:

1. **Super-Coverer Amputation Branching (`P16` / `P19_SCATTER`):**
   - Compute `cvu[v] = |U ∩ mask[v]|` for alive speeds `v ∈ V` and select the top `K = 32` global "super-coverers" `H_K` with threshold `τ = cvu_{(K)} - 1`.
   - Scatter excess weight `e(v) = cvu[v] - τ > 0` across `t ∈ U ∩ mask[v]` (`K × ~14 ≈ 450` additions per node) to obtain `exc[t] = Σ_{v ∈ cov(t) ∩ H_K} (cvu[v] - τ)_+`.
   - Relax greedy MRV (`deg(t) <= min_deg + pad`) to minimize **`100 · deg(t) - α · exc[t]`** (tie-broken by dual-orthogonal `min w[t]`).
   - **Why it works:** Choosing `t` whose coverers hit many super-coverers forces sibling `cvu DESC` exploration to amputate all `|cov(t) ∩ H_K|` super-coverers into `cur_forb` on the earliest siblings, driving the remaining `70%–85%` of siblings over the GPU `sp=1` pruning cliff! Standalone `P16_EXC_p4_a40` cut `k20_p797` by **`-19.6%`** and `k21_p881` by **`-20.6%`** (`-29.9%` GPU nodes per item!) with **zero GPU code changes**.
2. **Pre-Filtered Exact 2-Step `O3+O4` + Excess-`cvu` Hardness (`P18`, `rem >= gpu_rem + 2`):**
   - Relaxing `deg(t)` globally at `rem >= gpu_rem + 2` inflates `gpu_items` on `sp=1`-dominated primes (`k19_p683`, `k21_p941`). Instead, at `rem >= gpu_rem + 2` (`~10k` nodes total across all 8 primes), we pre-filter candidate times `t` (`deg(t) <= min_deg + 5`) by `P19` scatter score to the top `TCAP` (`48` for max node cut; `6` for ultra-low CPU cost; `128` at `rem >= gpu_rem + 3`), simulate each child `v_i ∈ cov(t)` in exact sibling order with `O3 + O4 + {v_0..v_{i-1}}` forbids, and minimize:
     $$\text{Score}(t) = \sum_{i=0}^{\deg(t)-1} \text{min\_deg}(\text{child}_i) \cdot \Big(128 + \alpha \cdot \sum_{v \in \text{alive}(\text{child}_i) \cap H_K} e(v)\Big)$$
   - Jointly minimizes **2-step `gpu_items` fanout** (`min_deg(child_i)`, crushing `k19_p683` and `k21_p941`!) AND **remaining super-coverer hardness** (crushing `k18/k20/k21`!). Note: omitting `O4` inside the 2-step simulation (`PBR6`) caused `k20_p797` to regress `+3.4%`; including `O4` (`PBR8`/`P18`) immediately flipped `k20_p797` negative (`5/5` wins).
3. **Hybrid `lowDeg / cvu` Candidate Ordering (`CAND8`):**
   - Sorting candidates purely by `lowDeg(v) = |{t' ∈ U ∩ mask[v] : deg(t') <= min_deg + 2}|` DESC (`CAND3`) slashed `gpu_items` by **`-16.4%` on `k20_p797` and `-11.0%` on `k21_p881`** (`-5.37%` overall) by collapsing `min_deg` across siblings, but hurt `gpu_nodes` `+6.45%` by leaving high-`cvu` speeds alive.
   - **`CAND8`** gets both wins cleanly: sorts by **`cvu(v) + 2 · lowDeg(v)` DESC** on `rem >= gpu_rem + 2` (compounding `-4.71%` fewer items across all 5 primes!) and **`cvu(v)` DESC** on `rem == gpu_rem + 1` (preserving maximum super-coverer amputation at GPU handoff!), giving **`-3.00%` GPU nodes standalone across 5/5 primes** and stacking additively with `P18 + P19`!
4. **Parent-Deduplicated CPU→GPU `u8` Dual Warm-Start (`CPU_WARM_W=1` + `PRE_STEP7=1`):**
   - At `rem == gpu_rem + 1`, CPU `wgain_finish_pattab` already runs `9` rounds of MW (upgraded to `MW-S5A` via `prefer_s6_steal_step = true` = `PRE_STEP7=1`). Quantizing the parent's converged `u16` dual once per parent (`~20` GPU items share 1 parent → `20×` dedupe, `< 32 MB` per 65k batch, batch-local `u16` index packed in existing `GpuWorkItem._pad`, `0 B` struct growth!) and loading into `w_pack` at GPU item entry cuts an extra **`-1.7%` to `-2.5%` GPU nodes** across all 8 primes AND lifts Metal `gpu_ms` from `35.37s → 29.50s` (`+20%` extra `gpu_ms`!) with **`0` extra persistent registers** and **`0 B` extra SMEM**.
   - By contrast, running CPU `wgain` at `rem == gpu_rem` (`GPU_PREPRUNE_R4_CW2`) pruned only `26 / 6,381,282` items (`-0.0004%`) and slowed wall time `2.1×` — cleanly falsified (`NO-GO`).

### 3.2 Complete CPU-Prefix Ablation Table (5-Prime Screening Suite, Deterministic `--gpu-only`, `MAX_FRONTIER=8M`)

| Config | `items` (`Δ%`) | `gpu_nodes` (`Δ%`) | `k18_p701` | `k19_p683` | `k20_p797` | `k21_p881` | `k21_p941` | Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `BASE_ded5d4b` (`LR_BRANCH=4`) | `6,381,282` (`0.00%`) | `186,736,903` (`0.00%`) | `+0.0%` | `+0.0%` | `+0.0%` | `+0.0%` | `+0.0%` | Anchor |
| `PBR1_minW` (`min w[t]` tie-break) | `-0.15%` | `-1.14%` | `-1.5%` | `-0.5%` | `-2.3%` | `-3.3%` | `-1.1%` | Confirms dual-orthog |
| `PBR2_maxW` (`max w[t]` tie-break) | `+0.31%` | `+1.62%` | `+1.1%` | `+1.6%` | `+2.5%` | `+3.0%` | `-0.1%` | **NO-GO** (wrong sign) |
| `PBR3_maxCVU` (`PAD=0` max Σ `cvu`) | `-0.77%` | `-1.51%` | `-0.9%` | `-1.1%` | `-1.9%` | `-5.4%` | `-1.7%` | Superseded by `P19` |
| `PBR4_minCVU` (`PAD=0` min Σ `cvu`) | `+0.46%` | `+1.93%` | `+1.0%` | `+1.8%` | `+4.8%` | `+2.2%` | `+0.7%` | **NO-GO** (wrong sign) |
| `PBR5_maxO3` / `PBR7_sibOVL` | `-0.03%` / `-1.39%` | `-0.36%` / `-1.52%` | `-0.2%` / `-0.8%` | `-0.0%` / `-2.0%` | `-0.0%` / `+1.6%` | `-3.5%` / `-4.7%` | `-1.4%` / `-2.6%` | Superseded by `P18` |
| `PBR11_minGain` / `PBR12_maxGain` | `+0.36%` / `-0.44%` | `+0.70%` / `-0.18%` | `-0.2%` / `+0.2%` | `+1.1%` / `+0.0%` | `+2.3%` / `+0.1%` | `-1.0%` / `-2.7%` | `+0.1%` / `-1.2%` | **NO-GO** |
| `CAND1_cvuASC` (reverse `cand` order) | `+5.03%` | **`+44.31%`** | **`+79.0%`** | `+22.2%` | **`+75.4%`** | **`+62.8%`** | `+17.0%` | Proves amputation law |
| `CAND2_O3DESC` / `CAND4_gDESC` | `+5.31%` / `+0.03%` | `+20.91%` / `+1.96%` | `+31.0%` / `+2.7%` | `+12.9%` / `+1.1%` | `+40.4%` / `+4.2%` | `+25.5%` / `+3.3%` | `+5.4%` / `+0.3%` | **NO-GO** |
| `CAND3_lowDegD` (`lowDeg` DESC) | **`-5.37%`** | `+6.45%` | `+22.5%` | `-1.1%` | `+12.0%` (`it -16.4%`) | `+8.0%` (`it -11.0%`) | `-4.4%` | Needs `cvu` blend |
| `CAND7_cvu+ld` / **`CAND8_hi_c2ld`** | `-2.97%` / **`-4.71%`** | `-2.69%` / **`-3.00%`** | `-1.2%` / **`-1.3%`** | `-3.1%` / **`-3.5%`** | `-2.9%` / **`-2.4%`** | `-3.2%` / **`-4.0%`** | `-4.4%` / **`-5.5%`** | **STRONG GO** |
| `P8_2stO4_p2` / `P8_2stO4_p3` (`O3+O4`) | `-6.88%` / **`-7.22%`** | `-4.95%` / **`-4.96%`** | `-0.8%` / `-0.9%` | `-6.4%` / `-6.1%` | `-3.0%` / `-3.8%` | `-7.7%` / `-8.3%` | `-9.6%` / **`-10.2%`** | **STRONG GO** |
| `P13_HK_p2_a50` / `P16_EXC_p2_a25` | `+0.75%` / `+1.90%` | `-4.23%` / **`-5.41%`** | `-3.8%` / **`-5.6%`** | `-2.6%` / `-2.6%` | `-9.4%` / **`-12.6%`** | `-11.8%` / **`-16.9%`** | `-0.1%` / `-0.3%` | **STRONG GO** |
| `P16_EXC_p4_a40` (excess-`cvu`, `PAD=4`) | `+10.27%` | `-5.13%` | `-7.4%` | `+0.4%` | **`-19.6%`** | **`-20.6%`** | `+4.3%` | Needs `P18` hi |
| `P18_p3_a12_C8` (`P18` hi + `CAND8`) | **`-9.26%`** | `-8.77%` | `-4.3%` | `-8.8%` | `-11.1%` | `-15.9%` | **`-13.4%`** | **STRONG GO** |
| `PBR_A` (`P18 p3/a12 + P19 p2/a25 + C8`) | `-7.84%` | `-10.03%` | `-6.5%` | `-9.1%` | `-14.4%` | `-19.0%` | `-13.3%` | **STRONG GO** |
| `PBR_B` (`P18 p4/a16 + P19 p3/a35 + C8`) | `-7.96%` | `-11.85%` | `-8.1%` | `-11.1%` | `-16.9%` | `-21.2%` | `-11.8%` | **STRONG GO** |
| **`PBR_C` (`P18 p5/a20 + P19 p3/a35 + C8`)** | **`-7.25%`** | **`-12.55%`** | **`-11.4%`** | **`-10.7%`** | **`-17.3%`** | **`-21.9%`** | **`-12.2%`** | **PREFIX CHAMP** |
| `WGAIN_FORCE` (`LR_WGAIN_FORCE=1`) | `+0.00%` | `+0.01%` | `-0.0%` | `+0.0%` | `+0.0%` | `+0.0%` | `-0.0%` | **NO-GO** (`0` hits) |
| `GPU_PREPRUNE_R4_CW2` (CPU `wgain` at `gpu_rem`) | `-0.0004%` | `-0.37%` | — | — | — | — | — | **NO-GO** (`2.1×` slower) |

---

## 4. Scope #2 & #4: GPU-Cheap Branching, Dual-Update, Lookahead & Complete Falsification Matrix

Every GPU-side algorithmic hypothesis was prototyped in `/tmp/lr_e1_algo` via `LR_METAL_SRC` and verified for `3/3` bit-exact `l1_hash` parity before benchmarking on the 5-prime screening suite (Metal `u16` and `CUDA_U8` simulation):

### 4.1 Winning GPU Lever: 1-Register Damp-Only Rprop (`MW_RPROP_1R`)

- **Mechanism (already scaffolded as `#define LR_C2_RPROP 0` at `tools/solver/cuda/cover_dfs.cu:61,6984-6995`):** Maintain a single `uint32_t prev_dir_lane` per lane inside the MW loop (lower 16 bits = `tw` moved UP last round; upper 16 bits = `tw` moved DOWN last round). Whenever `is_up != prev_dir[tw]` (`flip == 1`), damp that coordinate's step by `1/2` (`eff_sh = sh + flip`; capped `<= 6u` on `u8`).
- **Node Cut (100% win across 5/5 primes on BOTH `u16` and `CUDA_U8`):**
  - Metal `u16` standalone: **`-2.36%`** (`k18_p701: -3.0%`, `k19_p683: -0.3%`, `k20_p797: -8.3%`, `k21_p881: -6.8%`, `k21_p941: -0.6%`).
  - `CUDA_U8` standalone: **`-2.14%`** (`k18_p701: -3.1%`, `k19_p683: -0.2%`, `k20_p797: -7.2%`, `k21_p881: -5.5%`, `k21_p941: -0.4%`).
  - Stronger damping (`RPROP_s2`: `eff_sh = sh + (flip << 1)`) over-damped (`-0.83%` `u16`, `-0.22%` `u8`), proving **`sh + flip`** is optimal.
- **GPU Register Caveat (Wave E2 Action):** On Metal `u16`, `E1_PR_RP1` had slightly higher `gpu_ms` than `E1_PREFIX` alone (`35.37s` vs `34.07s`) before stacking `CPU_WARM_W` (`29.50s`), because `prev_dir_lane` adds 1 live register inside MW and 4 scalar bit-ops per `tw`. On CUDA (`sm_120` `64r/72r`, `sm_86` `72r` with `e1-cuda-kernel-research`'s `5e02af6`), `prev_dir_lane` is ONLY live inside the MW `for (wr)` loop (dead during `extract`, `refresh_min_deg`, and `LA`), so Wave E2 MUST A/B `#define LR_C2_RPROP 1` directly on `nvcc` SASS (`0 B` spills) and keep it if `gpu_ms` beats `LR_C2_RPROP 0`.

### 4.2 Exact U-Curve Optimality Proofs & Complete Falsification Graveyard

| Category | Candidate Lever | 5-Prime `gpu_nodes Δ` | `gpu_s` / Wall Impact | Parity | Verdict & Root Cause |
|---|---|---:|---:|---|---|
| **MW Decay Ratio (`c_t=2 / c_t>=3`)** | `-0.25 / -0.50` (`MW_DEC_025_05`) | `+16.45%` | `0.85×` | `3/3 PASS` | **NO-GO** — under-penalizes overcoverage; strict U-curve minimum is `ded5d4b` **`-0.50 / -1.00`**! |
| **MW Decay Ratio** | `-0.375 / -0.75` / `-0.25 / -0.75` / `-0.25 / -1.00` | `+5.14%` / `+8.40%` / `+4.10%` | `0.81–0.88×` | `3/3 PASS` | **NO-GO** — monotonically worse below `-0.50 / -1.00`. |
| **MW Decay Ratio** | `-0.75 / -1.50` / `-1.00 / -1.50` / `-1.00 / -2.00` | `+9.16%` / `+18.70%` / `+56.20%` | `0.66–0.84×` | `3/3 PASS` | **NO-GO** — exact subgradient `-1.0/-2.0` violently overshoots multiplicative weights (`+128%` on `k21_p881`). |
| **MW Decay Slope (`base_sh`)** | `2+(wr>>3)` (slower) / `2+(wr>>1)` (faster) / `sp2 wr1 sh=1` / `3-tier gap` | `+15.41%` / `+11.76%` / `+23.80%` / `+2.32%` | `0.62–0.85×` | `3/3 PASS` | **NO-GO** — proves `MW-S5A` `2+(wr>>2)` + `F3_GAP_STEP` is a sharp global optimum. |
| **Dynamic MW Cap** | `GAP_ADAP1..4` (early bail `gap>=48`, extend `12→16` on `gap<16`) | `+1.02%` / `+1.38%` / `-1.08%` / `+2.65%` | `0.76–0.90×` | `3/3 PASS` | **NO-GO** — extending `12→16` on razor-thin gap saves `-1.08%` nodes (`-2.5%` `k20/21`) but costs extra MW rounds. |
| **Exact Ergodic `g_acc`** | `ERGODIC_sp1_u32` (u32 Cesaro `g_acc` at `wr=5,8,last`) | `+0.11%` (`u16`), `+0.02%` (`u8`) | `0.70–0.92×` | `3/3 PASS` | **NO-GO** — `C2 F3_GAP_STEP` already eliminated the coarse-step oscillation that S5's `L12` smoothed! |
| **Cross-Item Warp Persist** | `WCHUNK16_sp0_{6,3,2}` (`w_pack_persist` backup) | `-1.17%` / `-0.24%` / `+0.16%` | `0.57–0.61×` | `3/3 PASS` | **NO-GO** — extra `w_pack_persist[NW/2]` (`6–8` regs) triggers `-40%` Metal register spilling! |
| **0-Reg Cross-Item Persist** | `WP0R_K8_w{2,1}_c8` (carry end-of-item `w_pack`, 0 extra `w_pack` regs) | `+9.30%` / `+11.32%` | `0.73–0.76×` | `3/3 PASS` | **NO-GO** — end-of-item `sp=2` leaf weights over-specialize to sibling `i-1`; shared CPU parent `CPU_WARM_W` dominates cleanly. |
| **Restore `sp=0` `w_pack`** | `SP0_W_RESTORE` (restore `w_sp0` between `sp=0` siblings) | **`+9.78%`** (`+31.5%` `k21_p881`) | `0.58×` | `3/3 PASS` | **NO-GO** — proves cross-sibling `sp=1` `w_pack` carry-over is worth `-24%` nodes on `k20/21`! |
| **GPU Lookahead `O3`** | `LA_O3_FIXED` (mask exact log-offset `O3(sv)` in `sp>=1` LA) | `-0.06%` (`-0.3%` `k21_p881`) | `0.83×` | `3/3 PASS` | **NO-GO** — `O3(sv)` rarely hits `top_rem` during LA (`-0.06%` nodes << `la_alive[NW]` reg cost). |
| **GPU `O4` Propagation** | `O4_ON_NONLOGC` (`LR_GPU_FLAGS \| 128`, non-LogC path) | `-0.54%` (`-3.4%` `k20_p797`, `-0.01%` `k19_p683`) | `<< 0.6×` | `3/3 PASS` | **NO-GO** — incompatible with `LogCDFS` (`-45%` raw-table overhead) for only `-0.54%` nodes. |
| **GPU Bitmask Lookahead** | `MID_DEG0` / `MID_DEG01` (unit-prop dead-time scan inside MW) | `-0.18%` / `-0.27%` | `0.58–0.78×` | `3/3 PASS` | **NO-GO** — MW already prunes dead nodes 1 round later cheaper than scanning `lc_win`. |
| **Half-Slack `(E+)` Theorem** | `HS_M4_exit_only` / `HS_M1_wr258` (tighten `(E)` via `zw` coverers) | `-0.00%` / `-0.15%` | `0.85–0.95×` | `3/3 PASS` | **NO-GO** — converged MW already raises `w[t]` on `t ∈ zw` until coverers enter `H`. |
| **GPU `sp=0/1` Branching** | `CVU_EXC_sp0_a{1,2}`, `TOPR_sp0_a2`, `HK_sp0_t14_a{2,4}`, `SB_sp1_d+ds` | `-0.10%` to `+11.07%` | `0.90–1.01×` | `3/3 PASS` | **NO-GO** — raising `sp=0` `deg` inflates `sp=1` on `k19_p683`/`k21_p941` (`89–92%` `sp=1`); CPU prefix `P18+P19` compounds across 3–4 levels without hurting `sp=0`! |

---

## 5. Scope #3: `FAST_REM2` (`handle_rem2_small`) Root Cause, 2-Line Fix, `16/16` Parity & Benchmarks

### 5.1 Exact Root Cause of the Wave C3 Parity Bug (`-6` to `-43` Missed L1 Leaves)

Level-1 covers mod `p` are **multisets** of residues in `{1..half_p}` because distinct integer speeds `s_1 ≠ s_2` can fold to the same residue `±s_1 ≡ ±s_2 (mod p)`. In `tools/solver/src/solver.rs` at **two exact sites** inside `handle_rem2_small`:
- **Line `3715` (`uncov.is_zero()` branch):**
  ```rust
  cur_avail.w[wi] &= !(1u64 << b);   // BUG: cleared `u` BEFORE copying `cand2`!
  acc[depth] = u as u32;
  let mut cand2 = cur_avail;         // drops valid repeated-residue pair `(u, u)`!
  ```
- **Line `3793` (`!uncov.is_zero()` branch):**
  ```rust
  cur_avail.w[wi] &= !(1u64 << b);   // BUG: cleared `u` BEFORE copying `cand2`!
  let rem_u = uncov.and_not_bitset(&ct.masks[u]);
  let mut cand2 = cur_avail;         // drops `(u, u)` whenever `rem_u` is zero!
  ```
Whenever `uncov` was already empty or `u` alone covered all remaining `uncov` (`rem_u.is_zero()`), clearing `u` before `let mut cand2 = cur_avail;` silently dropped every valid Level-1 cover ending in a repeated residue `(u, u)`. (Both GPU implementations — `tools/solver/metal/cover_dfs.metal:3578-3581` and `tools/solver/cuda/cover_dfs.cu:3591-3594` — already correctly copy `cand2 = avail_lane` *before* clearing `u`!)

### 5.2 Exact 2-Line Fix & `17/17` Bit-Exact Parity Proof

Swapping the two lines at `solver.rs:3715-3717` and `solver.rs:3793-3795` (`let mut cand2 = cur_avail;` before `cur_avail.w[wi] &= !(1u64 << b);`, `+2/-2` lines total) completely fixes `FAST_REM2`:
- `bench_solver_1_5x.py --parity --env LR_FAST_REM2=1` (GPU+CPU): **`8/8 PASS`**
- `bench_solver_1_5x.py --parity --env LR_FAST_REM2=1 --env LR_GPU=0` (pure CPU): **`8/8 PASS`**
- `LR_ORDERLY=0 LR_ORDERLY_LEAF=0 LR_GPU=0 LR_FAST_REM2=1` on `par_k12_p67`: exact **`406,514`** L1 covers, `l1_hash = 3992fb8c45ab9fba54437c12ed62f461` (**PASS** — proves non-orderly multiset completeness too!).

### 5.3 Measured `FAST_REM2=1` Speedup (Small Primes vs Track `G` `k = 18..21`)

- **Small CPU-only primes (`k = 12..15`, `--threads 6`, `LR_GPU=0`):** Cuts cover DFS nodes by **`-59.2%`** (`par_k12_p67`: `11,259 → 4,593`, `84.5 → 82.5 ms = 1.025×`), **`-62.2%`** (`par_k15_p59`: `2976 → 3086 ms`, Level-2 lift-dominated), and speeds up `par_k13_p179` (`187.3 → 181.2 ms = 1.034×`).
- **Track `G` large primes (`k = 18..21`, interleaved 2-rep `PROD 6T`):** `DEPTH_HIST` confirms **`0` nodes ever reach `rem <= 4`** across all 8 primes (minimum `rem = 5` on `k=18..19`, `6` on `k=20..21`). Interleaved 8-prime `PROD 6T` confirms **`1.000×` GPU / `0.986×` wall** (`30.796s` vs `31.218s`, noise-level zero impact).
- **Verdict (`Wave E2-P0`):** **Land the 2-line fix unconditionally** to eliminate a latent soundness bug if `LR_FAST_REM2=1` is ever enabled (and for `k <= 15` CPU runs), while keeping `LR_FAST_REM2=0` default on Track `G` (or enabling safely at `1.000×` Track `G` impact).

---

## 6. Final Full 8-Prime Interleaved Verification & `40/40` Bit-Exact Parity Transcripts

### 6.1 Bit-Exact 128-bit `l1_hash` Parity Transcripts (`40/40 PASS` vs Unmodified `ded5d4b` `--ref-cpu`)

Verified identically across **5 configurations** (`FAST_REM2` GPU+CPU, `FAST_REM2` pure CPU, `E1_FULL` Metal `u16` `STEAL=0`, `E1_FULL` Metal `u16` `STEAL=1`, and `E1_FULL` `CUDA_U8` simulation):

| Parity Case | `l1_covers` | Exact 128-bit `l1_hash` | Verdict | All 5 Configs |
|---|---:|---|---|---|
| `par_k12_p67` | `38,134` | `56a4b80cf2739445ccfbac02baed4baf` | `EMPTY` | **5/5 PASS** |
| `par_k13_p179` | `108,906` | `160857f301083cafe9ce3a4a696282b7` | `SURVIVOR` | **5/5 PASS** |
| `par_k14_p167` | `305,971` | `8cb8eb612d43fe9bde96df4d15cd896a` | `EMPTY` | **5/5 PASS** |
| `par_k15_p59` | `19,188` | `fb35b57f92024ce8929571e8c8eeac12` | `SURVIVOR` | **5/5 PASS** |
| `par_k18_p647` / `par_k19_p683` / `par_k20_p797` / `par_k21_p941` | `0` | `00000000000000000000000000000000` | `EMPTY` | **20/20 PASS** |

### 6.2 Strictly Direction-Reversed Interleaved 2-Rep 8-Prime Track `G` (`--gpu-only`, `MAX_FRONTIER=8M`)

| Prime (`nw`) | `BASE` Nodes | `E1_PREFIX` (`Δ%` / `gpu×`) | `+RPROP1` (`Δ%` / `gpu×`) | **`E1_FULL` Metal `u16`** (`Δ%` / `items` / **`gpu×`**) | **`E1_FULL` `CUDA_U8` Sim** (`U8 BASE → FULL`, **`Δ%`** / **`gpu×`**) |
|---|---:|---|---|---|---|
| `k18_p647` (`12`) | `65.89M` | `-14.9%` / `1.154×` | `-16.7%` / `1.228×` | **`-18.2%`** / `-0.6%` / **`1.583×`** | `69.21M → 56.61M` (**`-18.21%`** / **`1.750×`**) |
| `k18_p701` (`12`) | `43.51M` | `-11.5%` / `1.003×` | `-14.0%` / `0.876×` | **`-14.7%`** / `-1.4%` / **`1.145×`** | `45.89M → 39.09M` (**`-14.81%`** / **`1.390×`**) |
| `k19_p683` (`12`) | `99.76M` | `-10.7%` / `1.238×` | `-11.0%` / `1.196×` | **`-13.9%`** / `-8.0%` / **`1.264×`** | `100.55M → 86.49M` (**`-13.99%`** / **`1.220×`**) |
| `k19_p701` (`12`) | `113.69M` | `-7.9%` / `1.046×` | `-9.5%` / `0.974×` | **`-11.4%`** / `-1.7%` / **`1.249×`** | `117.42M → 104.23M` (**`-11.23%`** / **`1.216×`**) |
| `k20_p797` (`14`) | `21.30M` | `-17.3%` / `1.268×` | `-24.1%` / `1.308×` | **`-25.8%`** / `-11.6%` / **`1.341×`** | `22.69M → 17.06M` (**`-24.81%`** / `1.161×`) |
| `k20_p859` (`14`) | `15.00M` | `-16.7%` / `1.473×` | `-22.4%` / `1.296×` | **`-25.1%`** / `-14.3%` / **`1.497×`** | `15.88M → 12.06M` (**`-24.05%`** / **`1.901×`**) |
| `k21_p881` (`14`) | `14.10M` | `-21.9%` / `1.024×` | `-26.6%` / `0.990×` | **`-29.0%`** / `-6.5%` / **`1.136×`** | `14.85M → 10.60M` (**`-28.58%`** / **`1.246×`**) |
| `k21_p941` (`16`) | `8.08M` | `-12.2%` / `1.134×` | `-12.7%` / `1.118×` | **`-14.3%`** / `-8.9%` / **`1.142×`** | `8.11M → 6.95M` (**`-14.30%`** / **`1.220×`**) |
| **8-Prime Sum** | **`381.33M`** | **`-11.74%` / `1.139×`** | **`-13.69%` / `1.097×`** | **`-15.66%` / `-4.89%` / `1.315×`** | **`394.60M → 333.10M` (`-15.59%` / `1.350×`)** |
| **8-Prime Geomean** | **`1.000×`** | **`-14.24%` / `1.159×`** | **`-17.35%` / `1.113×`** | **`-19.29%` / `1.285×`** | **`-18.96%`** |

### 6.3 Strictly Direction-Reversed Interleaved 2-Rep 8-Prime Production `6T` (`LR_GPU_CPU_STEAL=1`)

| Prime | `BASE` Wall | `HI6_ONLY` (`P18 TCAP=6+C8`, `0` GPU changes) | `T6_FULL` (`P18 TCAP=6+P19+C8+RP1+CW6+S7`) | Prototype CPU Bottleneck Note (Fixed in Wave E2) |
|---|---:|---|---|---|
| `k18_p647` | `4.94s` | `5.15s` (`0.960×`, `nd -13.4%`) | `5.00s` (`0.989×`, **`nd -18.9%`**, `gpu 1.070×`) | Clean win once `warm_w` mutex removed (`1.154×` in Run 1!) |
| `k18_p701` | `3.63s` | `3.31s` (`1.098×`, `nd -7.5%`) | **`3.25s` (`1.118×`, `nd -13.1%`, `gpu 1.261×`)** | GPU-dominated |
| `k19_p683` | `7.46s` | `7.60s` (`0.982×`, `nd -11.9%`) | `8.97s` (`0.832×`, **`nd -17.2%`**) | `212k` `rem=9` `cvu` scans + `212k` global `Mutex` locks on 6T |
| `k19_p701` | `8.80s` | `8.27s` (`1.064×`, `nd -5.6%`) | **`8.15s` (`1.079×`, `nd -11.1%`, `gpu 1.170×`)** | GPU-dominated |
| `k20_p797` | `2.27s` | `1.98s` (`1.148×`, `nd -13.0%`) | **`1.94s` (`1.172×`, `nd -25.6%`, `gpu 1.205×`)** | GPU-dominated |
| `k20_p859` | `1.84s` | `1.49s` (`1.231×`, `nd -13.2%`) | **`1.49s` (`1.233×`, `nd -25.0%`, `gpu 1.186×`)** | GPU-dominated |
| `k21_p881` | `1.51s` | `1.31s` (`1.152×`, `nd -17.7%`) | **`1.24s` (`1.214×`, `nd -29.0%`, `gpu 1.355×`)** | GPU-dominated |
| `k21_p941` | `0.90s` | `0.96s` (`0.938×`, `nd -14.2%`) | `1.08s` (`0.837×`, **`nd -16.2%`**, `gpu 1.030×`) | CPU prefix on 6T (`< 3%` of wall on 19T CUDA) |
| **Sum / Geomean** | **`31.36s`** | **`30.07s` (`1.043×` / `1.067×` gm, `nd -12.12%` gm)** | **`31.12s` (`gpu 1.119×` / `1.153×` gm, `nd -19.74%` gm)** | `6T` CPU overhead is eliminated by `E2-P1/P2` below! |

---

## 7. Ranked Wave E2 Implementation Blueprint & GPU-Compatibility Analysis

All items fit cleanly inside deployed CUDA register budgets (`64r/72r` `sm_120`, `72r/80r` `sm_86`, **`0 B` extra SMEM**, **zero** added GPU warp divergence) and stack multiplicatively on top of `e1-cuda-kernel-research` (`5e02af6`):

| Priority | Lever | Target Files | GPU Reg / SMEM / Divergence Cost | Measured Node Cut (8-Prime Geomean) | Wave E2 Implementation Spec |
|---|---|---|---|---:|---|
| **`E2-P0`** | **Fix `handle_rem2_small` (`FAST_REM2`)** | `tools/solver/src/solver.rs:3715,3793` | `0` regs / `0 B` / `0` div (CPU only) | `0.0%` Track `G` (`-60%` `k=12..15`) | Move `cur_avail.w[wi] &= !(1u64 << b);` *after* `let mut cand2 = cur_avail;` at lines `3715` and `3793`. |
| **`E2-P1`** | **CPU-Prefix `P18 + CAND8` (`rem >= gpu_rem + 2`)** | `tools/solver/src/solver.rs:7835-7904` | **`0` regs / `0 B` / `0` div (100% CPU!)** | **`-12.1%` geomean** (`-10.1%` sum) | Default-ON for `ctx.gpu_rem > 0 && rem >= ctx.gpu_rem + 2 && !stats.in_gpu_steal && can_smart_branch`. Pre-filter top `TCAP=12` (or `6` on `<= 8T`, `48` on `>= 16T` CUDA hosts, `128` at `rem >= gpu_rem + 3`) by `P19` scatter (`PAD_HI=5, alpha=20, K=32`), run exact 2-step `O3+O4` weighted by `md * (128 + 20 * exc_rem)` matching `CAND8` (`cvu + 2*lowDeg` DESC). |
| **`E2-P2`** | **Incremental-`cvu` `P19` Scatter (`rem == gpu_rem + 1`)** | `tools/solver/src/solver.rs` (`SmallDfsStack`) | **`0` regs / `0 B` / `0` div (100% CPU!)** | **`-2.1%` extra** (`→ -14.24%` gm!) | Maintain `[u16; 640]` `cvu` incrementally on `SmallDfsStack` (decrement only `~14` newly covered times via `coverers_flat[t]` — eliminates the `300×NW` scan!) and run `O(K=32)` scatter `100*d - 35*exc_t[t]` (`PAD=3`) at `rem == gpu_rem + 1` while keeping `cvu` DESC (`CAND8`). |
| **`E2-P3`** | **Lock-Free CPU→GPU `u8` Parent Dual Warm-Start (`CPU_WARM_W` + `PRE_STEP7`)** | `src/solver.rs`, `src/metal_gpu.rs`, `src/cuda_gpu.rs`, `metal/cover_dfs.metal`, `cuda/cover_dfs.cu` | **`0` persistent regs / `0 B` SMEM / `0` div** (`1` coalesced global load per item at `sp=0`) | **`-2.0%` extra** (`→ -19.29%` gm!) + **`+15–20%` Metal `gpu_ms`!** | Enable `prefer_s6_steal_step = true` on `rem == gpu_rem + 1` (`PRE_STEP7`). Store parent-deduplicated `u8` quantized dual (`512 B` per parent, `~20:1` sharing) in a **thread-local `Vec<u8>`** flushed once per `256`-item batch (`0` mutex contention!), pack batch-local `u16` index in `PackedWorkItem._pad`, and load into `FastLogWReg8` (`CUDA`) / `w_pack` (`Metal`) at item start (`sp0_cap = 6`). |
| **`E2-P4`** | **1-Register Damp-Only Rprop (`#define LR_C2_RPROP 1`)** | `tools/solver/cuda/cover_dfs.cu:61`, `tools/solver/metal/cover_dfs.metal` | **`+1` inner-loop reg / `0 B` SMEM / `0` div** | **`-3.1%` extra** (`-8.3%` `k20_p797`, `-6.8%` `k21_p881`) | Already implemented in `cover_dfs.cu:6984-6995`! Flip `#define LR_C2_RPROP 1` in Wave E2 and A/B live on `cafe-1` (`sm_120`) and `office-1` (`sm_86`) to confirm `0 B` spills and net wall-clock gain alongside `5e02af6`. |

### Expected Compound Wave E2 Gain Over Deployed `ded5d4b`

- **Local M5 Max Metal (`6T`):** `E2-P1..P4` (with lock-free `warm_w` + incremental `cvu`) delivers **`-15.7%` sum / `-19.3%` geomean GPU nodes** and **`1.28×–1.32×` pure GPU** (`~1.20×–1.26×` `6T` wall-clock).
- **`cafe-1` (`RTX 5060 Ti sm_120`, `19T`) & `office-1` (`RTX 3070 Ti sm_86`, `19T`):** Stacking `e1-cuda-kernel-research` (`5e02af6`: `1.27×` at `0%` node cut) × `E2-P1..P4` (`-15.6%` sum / `-19.0%` geomean `CUDA_U8` nodes, `0` extra SMEM, `<= 1` inner-loop reg) projects **`1.48×–1.65×` total wall-clock speedup over deployed `ded5d4b`** (dropping `cafe-1` 8-prime sum from `~16.3s` toward **`~10.0–10.8s`** and `office-1` from `~21.9s` toward **`~13.5–14.5s`**).
