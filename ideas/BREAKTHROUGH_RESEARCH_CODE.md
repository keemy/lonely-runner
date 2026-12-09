# BREAKTHROUGH_RESEARCH_CODE — algorithmic & systems levers for `k = 19..22` (deep research, falsification-first)

**Author:** `deep-breakthrough-code` (swarm). **Base commit:** `cecc69d`. **Owned files:** this report + [`scripts/probe_breakthrough_code.py`](../scripts/probe_breakthrough_code.py) (`py_compile` clean, numpy/scipy only, 1 thread).
**Resource discipline:** every measurement below is ≤ 2 CPU threads, 15 s `lr-solver` CPU runs (`LR_GPU=0`), or single-thread Python. No GPU job was launched (Metal belongs to `pp-gates-overnight`).

---

## TL;DR

1. **No single code lever gives 5–50× on the top-prime cover tree.** I measured where the tree goes. The 5–50× sits in the **integer gap above the LP frontier**. Every LP-family idea is capped there, because LP-surviving frontier nodes are integer-infeasible by ≥ 1 full unit (§0.4). The closest lever is a GPU-native integer-aware bound (B3). It is a research bet, with measured headroom of **~5.5× if it fires one level above today's frontier and ~200× two levels above** (k=21 p=1049).
2. **A structural fact the solver never uses.** In discrete-log coordinates on `X_p = (Z/p)^*/{±1} ≅ Z_m`, the whole cover matrix is **Hankel**: `M[i][j] = [i + j ∈ L]`, with `L = log B`, `|L| = 34–49`. I verified this exactly for all 7 top-prime instances, including the 4-bit nibble table (§1). Every per-prime GPU table (`masks_soa`, `coverer_bits_soa`, `coverers_soa`: **61–157 KB per prime**) collapses into **one 88–136 B bit-row plus a 68–98 B list**. The CPU `mask_nibs` table (**28–69 KB**) collapses into a **0.7–1.1 KB Hankel nibble row**, accessed with the same contiguous 16-byte loads.
3. **Ranked blueprint** (details in §2; speedups are predictions for k=19..21 top primes):

| # | Lever | Predicted speedup | Complexity | Confidence | First gate |
|---|---|---|---|---|---|
| **B1** | **LogCDFS**: Hankel/log-coordinate relabeling; table-free CUDA+Metal fast kernel (+ CPU Hankel nibble row) | **1.3–2.0× GPU node rate** (nw14–nw20); ≥1.4× at nw20 (removes the measured −29% cliff) | M (5–8 d) | medium-high | `ncu` LDG-stall share ≥ 15% on `cover_dfs_fast_nw16` |
| **B2** | **Compressed working set** at the GPU item root: U-compressed bitsets / sparse candidate lists; smaller `FastSgScratch` | **1.2–1.5×** (stacks with B1) | M-H (6–10 d) | medium | NW-proportional share of issue slots ≥ 30% |
| **B3** | **Integer-gap frontier bound**: GPU-native second-order / star refutation at `rem = r_f+1` (and `r_f+2`), gated by the DI-gap heaviness predictor | **1–5.5×** (r_f+1); up to ~20–200× if it holds at r_f+2 | H (research) | low-medium | GPU cost ≤ 4.7 frontier evaluations per call |
| **B4** | Frontier-flattened, sibling-batched bound evaluation, optionally on `.b1`/INT8 `mma` | 1.0–2.0× | H | low | `.b1 m16n8k256 and.popc` microbench on sm_120 |
| **B5** | GPU census-lift streaming kernel for `lr_hybrid` (floor primes) | 10–25× L1-closure throughput; unlocks part of the **2.4–9.9× list-level** win of BENCHMARK Table B | H (15+ d) | conditional on math (non-tight ladders) | ≥ 5M closures/s on k=19 p=211 |

**Predictable stacked systems gain (B1·B2): ~1.6–3×.** The 5–50× needs B3 to succeed or the floor-prime unlock (B5 plus math). §3 lists eight falsified directions with evidence: O6+/dynamic stabilizers, swap-closure dominance, tight-neighbourhood pruning, MITM/ZDD/transposition, dense tensor-core matvec, FFT gains, clique bounds, and LP-family refinements.

---

## 0. What the tree actually looks like (measurements)

### 0.1 Real production depth histograms (`lr-solver`, production WG4 env, CPU 2T, 15 s, `LR_DEPTH_HIST=1`)

Env: `LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_BRANCH=4 LR_WGAIN=4 LR_WGAIN_ROUNDS=9 LR_WGAIN_MIN_REM=2 LR_WGAIN_PATTAB=2 LR_WGAIN_STEP=1 LR_GPU=0`.

| instance | visited nodes by `rem` (share) | frontier | (E)-deletions / node |
|---|---|---|---|
| k=18 p=661 | r8 0.3%, **r7 6.4%, r6 91.1%**, r5 2.2% | rem 6 | 177 |
| k=19 p=661 | r8 0.6%, **r7 14.6%, r6 80.3%**, r5 4.2% | rem 6 | 150 |
| k=20 p=887 | r8 1.9%, **r7 56.1%, r6 41.9%** | rem 6–7 | 240 |
| k=21 p=1049 | r9 0.5%, **r8 17.5%, r7 81.9%**, r6 0.002% | rem 7 | 251 |
| k=19 p=313 (floor) | r5 23.6%, r4 35.3%, r3 19.4% (3.97M L1 covers, lift-bound) | — | 45 |

**Reading.** Above the frontier the tree branches ~**35×/level** (k=21: r10→r9 37×, r9→r8 34×). The frontier parent then fans out **~4.7 visited children** (r8→r7). Those children die **at their own bound**. At k=21 the solver visits only 106 rem-6 nodes in 5.5M: (E)-deletion kills grandchildren before they are visited. So **80–95% of the work is evaluating frontier nodes that are pruned**. Cost ≈ (#frontier nodes) × (per-node bound cost). Moving the bound up one level saves ~4.7–5.5×; two levels saves ~150–200×. This matches the r29 analysis in `BENCH_stacked_k20_k21.md` §6.

### 0.2 Symmetry is already saturated (Knuth, `lr-solver knuth 16 331 4000 2 7`)

| config | tree estimate | ratio vs O0 |
|---|---|---|
| `LR_ORDERLY=0` (acc[0]=1 only) | 2.15e12 | 1 |
| `LR_ORDERLY=4` | 1.95e11 | **11.0×** |
| `LR_ORDERLY=5` | 1.95e11 (identical) | 11.0× |

`acc[0]=1` already removes the `m`-fold dilation symmetry, which leaves an `n`-fold copy redundancy (`n = 16`). O4 recovers 11× of it. The residual is ≤ 16/11 = 1.45×, realistically ≤ 1.2× (O3→O4 trend in `O_orderly_root_rule.md`). O5 adds nothing measurable. The GPU O4+O5 measurement (1.1–6.1%) agrees.

### 0.3 Frontier-node geometry (probe `sample`, LP-surviving and bound-surviving nodes)

`python3 scripts/probe_breakthrough_code.py all --nodes 60 --ip-time 3 --tmax 150`. The sampler descends with a wgain-style Lagrangian bound, DFSes 2 levels and keeps the frontier-level expanded nodes. It reproduces the real frontier location; for example k=21: visited r7 88k vs r6 64k with 1 expansion at r6.

| instance (rem) | `|U|` (min/med/max) | alive cands | NW words used | U-compressed words | mean `|A_c ∩ U|` | wgain-loop cost ratio (bitset / sparse-list) | MRV branch | earlier-sibling dominated | nontrivial stabilizer | overlap with dilate of {1..n} |
|---|---|---|---|---|---|---|---|---|---|---|
| k=18 p=661 (7) | 85/95/110 | 229 | 9.9/11 | 3.4 | 10.8 | 1.46× / 1.92× | 21.0 | 0.0% | 0/60 | 3 (max 4) of 11 |
| k=19 p=661 (8) | 90/102/113 | 233 | 10/11 | 3.9 | 10.9 | 1.41× / 1.92× | 20.0 | 0.0% | 0/60 | 3 (max 6) |
| k=20 p=887 (8) | 115/130/141 | 300 | 13/14 | 4.6 | 13.2 | 1.48× / 1.98× | 25.7 | 0.1% | 0/60 | 3 (max 6) |
| k=20 p=887 (9) | 133/142/156 | 327 | 13/14 | 5.0 | 14.5 | 1.41× / 1.90× | 27.9 | 0.0% | 0/43 | 3 (max 5) |
| k=21 p=1049 (9) | 153/167/182 | 371 | 16/17 | 5.9 | 16.0 | 1.46× / 2.00× | 28.6 | 0.0% | 0/60 | 3 (max 5) |
| k=21 p=1049 (10) | 169/182/191 | 393 | 16/17 | 6.0 | 17.4 | 1.43× / 1.92× | 31.8 | 0.0% | 0/39 | 3 (max 5) |
| k=19 p=313 (5, floor) | 18/31/39 | 95 | 5/5 | 1.3 | 3.6 | 1.77× / 2.38× | 8.1 | **16.2%** (LP-surv 25%) | 0/60 | 5 (max 6) |

### 0.4 The LP wall at the frontier (exact HiGHS LP + `scipy.milp`)

| instance (rem) | LP-surviving share of bound-surviving nodes | `z_LP` of LP-survivors (min/med/max) | integer status of LP-survivors |
|---|---|---|---|
| k=18 p=661 (7) | 9/60 | 6.863 / 6.947 / 6.998 | **9/9 proven IP ≥ 8** (B&B dual bound, 3 s); IP − LP ∈ [1.00, 2.14] |
| k=19 p=661 (8) | 48/60 | 7.401 / 7.804 / 7.996 | 42% proven IP ≥ 9 within 3 s (rest open) |
| k=20 p=887 (8) | 7/60 | 7.850 / 7.967 / 7.995 | 71% proven IP ≥ 9 within 3 s |
| k=21 p=1049 (9) | 23/60 | 8.601 / 8.936 / 8.999 | see §0.5 (60 s MILP) |

LP-survivors sit **0.00–0.15 below `rem`**, the razor-thin margin first reported in r29. Whenever the MILP finishes, they are **integer-infeasible by ≥ 1**. So the LP is the wrong relaxation here. No cutting plane, warm start, GPU LP or exact dual changes the frontier by more than the few percent of nodes inside the LP margin (§3, F8). This is the quantitative reason Workstreams 2a/2b, Tier 3.6 and R25 all came back NO-GO.

### 0.5 Long MILP on k=20/21 frontier-parent nodes (60 s per node)

`sample --want-lps --nodes 6 --ip-time 60 --seed 7`, counting LP-survivors only:

| instance (rem) | LP-survivors / sampled | `z_LP` (min/med/max) | MILP outcome (60 s/node) | proven `IP − rem` (min/med/max) | `IP − z_LP` lower bound |
|---|---|---|---|---|---|
| k=20 p=887 (8) | 6/98 | 7.866 / 7.980 / 7.990 | **6/6 proven infeasible** (1 optimal) | **+1 / +2 / +3** | 1.02 – 3.02 |
| k=21 p=1049 (9) | 6/6 (2 roots: correlated) | 8.731 / 8.817 / 8.919 | **6/6 proven infeasible** (dual bound) | +1 / +1 / +1 | 1.08 – 1.27 |

Every LP-surviving frontier-parent node that we could resolve is integer-infeasible, typically by **1–3 whole sets**, while its LP sits 0.01–0.27 below `rem`. That is the measured headroom for B3. The integer information needed to prune one or two levels earlier exists, but no LP relaxation sees it.

---

## 1. The structural fact: in log coordinates the cover matrix is Hankel

Fix a primitive root `g`, so that `X_p = (Z/p)^*/{±1} ≅ Z_m` with `m = (p−1)/2`. Relabel speed `v ↦ i = log v` and time `t ↦ j = log t`. Then

`v covers t ⟺ t·v ∈ B = ±{1..⌊(p−1)/(n+1)⌋} ⟺ i + j ∈ L := log B (mod m)`,

so `M[i][j] = 1_L(i + j)`: a Hankel (anti-circulant) matrix generated by **one** `m`-bit row. Consequences:

- `mask(i) = L − i`, `coverers(j) = L − j`, `coverer_bits(j) = L − j`. These are the same row, rotated. The uniform coverer degree is `|L|`, which `cov_uniform_deg` already exploits without knowing why.
- Nibble table: `mask_nibs[nib][i] = H[4·nib + i]` with `H[x] = Σ_{b<4} 1_L(x+b) 2^b`, a `2m`-byte array.
- Dilation symmetry is translation `i ↦ i + a`. O3/O4/O5 products become additions mod `m` and inverses become negations. `acc[0] = 1` becomes `i = 0`.
- `gain(c) = Σ_{τ∈U} w_τ 1_L(c+τ)` is a sparse cyclic correlation. In the fast kernel's incremental scatter, each changed time `τ` updates exactly the speeds `c = ℓ − τ`, `ℓ ∈ L`. That is a **compile-time-uniform loop over `|L|` constants with zero memory traffic**.

**Verified exactly** (`logcheck`: `translate+hankel=True hankel_nibbles=True` on every instance):

| `k`, `p` | `|L|` | kernel nw | GPU hot tables today (masks + coverer_bits + coverers SoA) | log form | CPU `mask_nibs` → Hankel row |
|---|---|---|---|---|---|
| 17, 331 | 19 | 7 | 20.2 KB | 86 B (234×) | 7.4 KB → 338 B |
| 18/19, 661 | 34–36 | 12 | 61–63 KB | 156–160 B (394×) | 27.9 KB → 668 B |
| 20, 887 | 44 | 14 | 89.6 KB | 200 B (448×) | 49.7 KB → 894 B |
| 20, 937 | 46 | 16 | 110.6 KB | 212 B (522×) | 56.2 KB → 944 B |
| 21, 983 | 46 | 16 | 112.6 KB | 220 B (512×) | 61.0 KB → 990 B |
| 21, 1049 | 49 | 20 | 157.4 KB | 234 B (673×) | 69.2 KB → 1.06 KB |

(Composite moduli `q^e` used by `PrimePowerGate` contain non-units, so the structure holds only on the unit part. LogCDFS is for prime `p`, which covers every top prime; `q^e` keeps the legacy kernel.)

---

## 2. Ranked breakthroughs — exact engineering specs

### B1 — LogCDFS: table-free log-coordinate cover kernels (rank 1: best gain/complexity)

**Why it should help (evidence).**
- The production CUDA path is `cover_dfs_fast_*`. With `LR_GPU_FLAGS=2876485` and `LR_WGAIN=4` it satisfies every bit of `fast_req` and none of `fast_forbid` in `cuda_bridge.cu`. Its weighted-gain update `sparse_add_coverers_soa` issues **`|L|` scattered `u16` loads per changed time**: ≤ `|U|·|L|` ≈ 167·49 ≈ **8.2k scattered loads per weight round** at k=21 p=1049, up to 9 rounds. `refresh_min_deg_only` adds `|U|·NW` loads, and the uniform round adds `|alive|·NW` loads of `masks_soa`.
- These tables are 61–157 KB per prime. The unified L1/SMEM is 128 KB per SM, and a large share is carved out for `FastSgScratch`. So at `p ≳ 600` the hot tables cannot be L1-resident and every scattered load becomes an L2 sector fetch.
- The BENCHMARK rates show steps at table and kernel-width transitions that per-node work alone does not explain. Rate × p, a rough work-normalised rate: k=19 733→811 (nw12→nw14) **−26%**; k=21 1009→1049 (nw16→nw20) **−29%**; k=20 757→887 (nw12→nw14) −13%. LogCDFS makes the table footprint independent of `p` (≤ 240 B), so these steps should mostly disappear.

**Spec.**
1. **Host (`metal_gpu.rs`, `cuda_bridge.cu`, `CoverTables`):** compute `g`, `exp[0..m)` (`u16`, folded to 1..half) and `log[1..half]`. Upload `Lc[|L|]` (sorted, `__constant__`/`constant`), `Lneg[ℓ] = (m − ℓ) mod m`, and the doubled bit-row `Ld[0 .. (2m+64)/32)` (≤ 44 words, kept in SMEM once per block). Work items are converted at the CPU→GPU boundary: `covered`/`forb` bitsets are permuted into log order (one-time `O(m)` per item, or produce items in log order directly), and `acc[]` is sent as logs.
2. **Replace every hot table read:**
   - `coverers_soa[pos*MAX_H + t]` → `v = t + Lneg[pos]; v -= (v >= m) ? m : 0` (`pos` is warp-uniform, so this is a constant-cache broadcast).
   - `masks_soa[w*MAX_H + v]` and `coverer_bits_soa[w*MAX_H + t]` → `o = 32w + v; word = __funnelshift_r(Ld[o>>5], Ld[(o>>5)+1], o & 31)`, then mask the tail word beyond `m`. Metal: `extract_bits` on a `ulong` pair.
   - `coverers_flat/coverers_off` → the same formula.
3. **Exact traversal parity.** The MRV key `(deg<<10)|t` and candidate orders must use **raw** values: `(deg<<10)|(exp[t]-1)`, and candidate ties on `exp[v]`, with `exp[]` in SMEM (≤ 1.3 KB). Leaves emit `exp[acc[i]]`. The DFS order and the set of canonical leaves are then identical, so the order-dependent `l1_tuple_hash128` is **bit-exact**.
4. **Orderly (O3/O4/O5) on GPU:** `fold_mul_p(a, inv(b))` becomes `(la − lb) mod m`, and `inv_mod_p` disappears. `rank1_flat`/`o3_rfwd` are re-indexed by log (same sizes).
5. **CPU (optional, same PR series):** with speeds in log order, `mask_nibs[nib*n_v_pad + v]` becomes `H[4*nib + i]`, a 1 KB row with the same `vqtbl1q_u8` / `_mm256_shuffle_epi8` access. This is relevant on fleet x86 nodes (48 KB L1D < 50–69 KB table at k=20/21).

**Predicted gain:** 1.3–2.0× GPU nodes/s for nw14–nw20, ≥1.25× at nw12, ≥1.4× at nw20 (k=21 p=1049 back to nw16-class rate). For a fixed tree this is the same wall-time factor. **Gates:**
- **G1a (1 day, before coding):** run `ncu --set full -k regex:cover_dfs_fast_nw16` on a k=21 p=983 shard (cafe-1). If long-scoreboard (LDG) stalls are < 15% of warp stall cycles, downgrade B1 to ≤ 1.15× and skip it.
- **G1b:** run a "speed-of-light" hack that replaces the `coverers_soa` loads with the formula (correct values) in the existing kernel. It needs ≥ 1.2× on nw16 to proceed.
- **G1c:** parity. Bit-exact `l1_covers`/`l1_hash` on the existing `k=12..14` full-prime and `k=17..21` shard suites.

### B2 — Compressed working set at the GPU work-item root (rank 2)

**Evidence (probe §0.3).** At the frontier, `U` uses 3.0–6.0 compressed 32-bit words, against the 10–16 nonzero words the kernel touches (2.7–3.3×). The wgain per-candidate cost model (NW mask loads + set-bit weight loads) drops **1.41–1.56×** with compressed bitsets and **1.90–2.07×** with sparse per-candidate lists. `FastSgScratch` holds `stk_cov`/`stk_forb[9][NW]` (720 B at nw20) plus `g[MAX_H]` (2.5 KB at nw20). Shrinking them raises the SMEM-limited occupancy.

**Spec.** At item entry (rem = `LR_GPU_REM` ≈ 10–12), the warp builds:
- `upos[]`: compressed positions of `U_root`, `|U_root| ≤ 192`, so `NWc ≤ 6`.
- For each alive candidate `c`, a compressed mask over `U_root`. With B1 this comes for free from the Hankel row: bit `k` of `cmask(c)` = `1_L(c + upos[k])`, giving `|alive|·|U_root|` bit tests ≈ 70k per item, or 2.2k per lane, amortised over a 100–1000-node subtree.
- Optionally, sparse lists `A_c ∩ U_root` as `u8` indices, with mean length 16–17, plus a `g` array indexed by alive rank. This needs the `alive-rank ↔ log speed` map for the B1 scatter: store `rank_of[log]` as `u8`/`u16` in SMEM.

All per-node bitset ops then run at `NWc`, and the stack frames shrink by `NW/NWc`. Re-compress once more at `rem ≤ 8` if `|U| < |U_root|/2`. **Predicted:** 1.2–1.5× (stacks with B1). **Gate:** `ncu` shows NW-proportional loops (degree refresh, uniform round, stack copy) ≥ 30% of issue slots.

### B3 — Integer-gap frontier bound on the GPU (rank 3: the only path to 5–50× in tree size)

**Headroom (measured).** Frontier nodes are pruned at their own bound. LP-surviving frontier parents are integer-infeasible (§0.4–0.5). An integer-aware test at `rem = r_f + 1` that kills the parent saves its ~4.7 visited children, which caps the gain at 4.7–5.5×. At `r_f + 2` it also saves the 35× fan-out, a ceiling of ~150–200×. r29 measured the size of the gap: 9 sets cover only ~85% of `U` at k=21 rem 9. Workstream 2a's exact-integer MRV star / 2-star refutation pruned **18/20** borderline k=21 p=1193 rem-9 nodes, against **0/20** for an exact LP. It lost only on cost: 70–350 µs CPU, against GPU subtree costs of 13.7 µs (k=20) and 36–55 µs (k=21).

**Spec (GPU-native, applied sparingly).**
1. Apply it only at `rem = r_f + 2` nodes on the GPU stack (k=21: rem 9; k=20: rem 8–9). Gate it with the free DUALINH/wgain gap predictor (`rem − Σy/top`, ROC AUC 0.954–0.995 per `RESULTS_fast_lp_dual.md`) so it runs only on the heavy tail.
2. Implement the 2a refutation warp-cooperatively over the B2 compressed universe (`|U| ≤ 192`, so 6 words). For each MRV child `c₁`, take the weighted residual gains `g(c) − O_w(c, c₁)` from the incremental scatter (B1 formula). Integer-round with the strict top-`(r−1)` test, and recurse one MRV level (D = 2) only on survivors. Budget: ≤ 26–40 µs per call on GPU, the 2a break-even table vs `Metal GPU12`.
3. Soundness: reuse 2a's elementary integer proofs, which already passed parity on k=13..14 full primes and k=18..21 shards.

**Predicted:** 1–5.5× (r_f+1); with D=2 at r_f+2, 20–200× is the theoretical ceiling. Expect much less, because cost scales with branching. **Gate:** average GPU cost per invocation ≤ 4.7× the per-frontier-node evaluation cost, measured with the existing `LR_SAMPLE` heavy-seed protocol of 2a/2b.

### B4 — Frontier-flattened sibling-batched evaluation (+ binary/INT8 `mma`) (rank 4, speculative)

Each frontier parent has ~4.7 visited children that share `U_parent`. Evaluate them as a **batch**: B-operand = 8 weight bit-planes per child over the compressed `U_parent` (`K ≤ 256` bits), A-operand = compressed masks of the parent's alive candidates (≤ 400 rows, one `K`-step).
- One `mma.m16n8k256.b1.and.popc` per 16 candidates gives all 8 planes at once, so a full gain vector costs ≈ 25 `mma` per child-round.
- Today's incremental scatter costs ≈ 8k scattered atomics per round.

Dense INT8 at batch 1 is falsified (F5). The `.b1` throughput on sm_120 is undocumented. **Gate:** a 1-hour microbenchmark of `.b1 m16n8k256 and.popc` vs `s8 m16n8k32` issue rate on cafe-1. Proceed only if `.b1` ≥ 4× the INT8 bit-MAC rate and B2 has landed (B4 needs compressed `U_parent`). **Predicted:** 1.0–2.0×.

### B5 — GPU streaming census-lift kernel for `lr_hybrid` (rank 5, floor-prime enabler)

`cover_dfs.metal` is NO-GO for `lr_hybrid` because its frames lack `cov2`. Purpose-built design:
- **Enumeration:** a warp-per-subtree minimal-cover DFS with `(cov1, cov2)` in each frame. Adding `c` gives `cov2' = cov2 | (cov1 & A_c)` and `cov1' = (cov1 | A_c) & ~cov2'`. Prune when a chosen speed's private set `A_s ∩ cov1 ∩ ~cov2` becomes empty (single-private-time elimination, as on CPU). Use B1's Hankel tables (`p ≤ 513` → `Mask256`).
- **Streaming:** `|C| = n` leaves stream into a device ring buffer.
- **Lifting:** a second persistent kernel runs the `e = 1` unit-forcing filter (`seen1 & ~seen2`, O(n) OR) and the bit-parallel `2^e` SAT/dom lift, one warp per cover with lanes over lift candidates, using `LevelTables::dom_good`-style 256-bit witness rows in L2 (`q·32 B`: ≤ 430 KB at `q = 64·211`). Tree-half covers (`|C| ≤ n−1`) go back to the CPU.

**Predicted:** 10–25× census closures/s vs 4T CPU (875k/s at k=19 p=211). **Value is conditional.** BENCHMARK Table B's 2.4–9.9× (k=20 9.9×, k=21 7.9×) also requires validating p ∈ [29..211], where `FLOOR_VALIDATED_k17_k21.md` shows **non-tight absorption ladders and deep odd-level lifts (ℓ = 48–147)**: a math blocker, not throughput. **Gate:** ≥ 5M closures/s with exact `l1_hash` on k=19 p=211, and a math-side proof that the remaining floor ladders terminate.

---

## 3. Falsified dead-ends (do not pursue)

| # | Idea | Verdict | Evidence |
|---|---|---|---|
| F1 | O6+ / dynamic stabilizer / orbit pruning at every depth | **DEAD (≤ 1.2×)** | 0 nontrivial dilation stabilizers in 442 frontier nodes (8 instances). Knuth O0→O4 = 11.0× of the `n = 16` ceiling, O5 ≡ O4. GPU O4+O5 already measured at 1.1–6.1%. The instance symmetry group is exactly `Z_m` (translation of `L`), since inversion and `x ↦ x^k` do not preserve `B`. |
| F2 | Subset dominance + swap-closure (skip `c_i` if `A_{c_i} ⊆ A_{c_j}`, j<i) | **DEAD at top primes** | Earlier-sibling dominance 0.0–0.1% of MRV children and 0.0–0.9% of alive candidates at k=18..21 frontiers. It is 16–25% only at floor p=313, where cost is lifting. (A sound swap-closure post-pass exists, lexicographic potential, but has nothing to prune.) |
| F3 | Tight-orbit-neighbourhood special pruning | **DEAD** | Max overlap of the partial set with any dilate of {1..n}: median 3 (max 6) of 11–12 speeds. The frontier is generic, not near-tight. The `(p−1) mod k` term in the BENCHMARK model is worth ≤ ~2× anyway. |
| F4 | MITM / half-cover ZDD/BDD / transposition tables | **DEAD** | Graveyard repeat rate 0.11%. Half covers ≈ `C(m, n/2)/m` ≳ 10^16. Translation-invariant `r`-cover catalogs need `m^{r−1}` entries (`443^6` ≈ 7·10^15 at r=7). Orderly already removes translate-duplicate states. |
| F5 | Dense INT8 tensor-core `w·A` at batch 1 | **DEAD** | `A` density `|L|/m` = 9.4–10.3%, so ≥ 10× of MACs are wasted, and N=8 tiles with one vector waste 8× more. That is ~1/80 utilisation, worse than the incremental sparse scatter. The batch ≥ 8 binary variant is B4. |
| F6 | FFT / correlation-based gain or candidate pruning | **DEAD** | Full recompute by FFT costs `2·m·log₂m` ≈ 9.4k complex butterflies plus rounding, against `|U|·|L|` ≈ 8.2k integer adds, and the solver mostly does *incremental* updates that are far cheaper. |
| F7 | Clique / disjoint-time / pair-conflict bounds alone | **DEAD** | Dominated by the LP. Each cover set meets a clique ≤ once, so `Σx ≥ |clique|` follows from the LP rows. The overlap-clique variant needs an exact LP dual (NO-GO in `SPEED_overlap_clique_gonogo.md`). |
| F8 | Any LP-family improvement at the frontier (CG/0-½ cuts, warm or GPU LP, exact duals) | **DEAD as a 5× lever** | LP-survivors have `z_LP ∈ [rem − 0.15, rem]` and IP ≥ rem + 1 whenever MILP finishes (§0.4–0.5). The LP optimum is maximally fractional (r29). Consistent with 2a/2b/Tier 3.6/R25 NO-GOs. |

---

## 4. Literature anchors

- **Covering by translates:** Bollobás, Janson & Riordan, *On covering by translates of a set*, Random Struct. Alg. 38 (2011). Stein (1974) and Lovász (1975) greedy bounds give `τ(L) ≲ (m/|L|)(1 + ln|L|)` against the fractional `m/|L|`. This ln-factor integrality gap is what §0.4 measures, and it is why LP-family bounds plateau.
- **Exact cover / DLX & orderly generation:** Knuth, *Dancing Links* (2000) and TAOCP 4B (XCC); McKay, *Isomorph-free exhaustive generation* (J. Algorithms 1998). Both are already embodied by MRV + O4/O5, and F1 shows the symmetry is saturated.
- **Set-cover reduction rules / measure & conquer:** Fomin, Grandoni & Kratsch, JACM 56 (2009). The subset rules are tested in F2.
- **Decision diagrams:** Minato, *ZDDs for set manipulation* (DAC 1993). Not applicable here (F4).
- **GPU binary MMA:** NVIDIA PTX ISA, `mma.sync.aligned.m16n8k256.row.col.s32.b1.b1.s32.and.popc`. It is supported by `ptxas` for sm_120, but the throughput is undocumented, hence gate B4.

---

## 5. Reproduce

```bash
# probes (1 thread, numpy/scipy)
python3 scripts/probe_breakthrough_code.py logcheck --n 20 --p 1049          # Hankel + table footprint
python3 scripts/probe_breakthrough_code.py all --nodes 60 --ip-time 3 --tmax 150
python3 scripts/probe_breakthrough_code.py sample --n 20 --p 1049 --rem 9 --nodes 8 --ip-time 60 --tmax 900 --seed 7

# real production histograms (CPU 2T, 15 s)
LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_BRANCH=4 LR_WGAIN=4 LR_WGAIN_ROUNDS=9 LR_WGAIN_MIN_REM=2 \
LR_WGAIN_PATTAB=2 LR_WGAIN_STEP=1 LR_DOM_LIFT=1 LR_DOM3=1 LR_DEPTH_HIST=1 LR_GPU=0 \
  tools/solver/target/release/lr-solver solve 20 1049 2,2,2,2,2 --threads 2 --timeout-ms 15000

# symmetry saturation
for o in 0 4 5; do LR_ORDERLY=$o tools/solver/target/release/lr-solver knuth 16 331 4000 2 7; done
```
