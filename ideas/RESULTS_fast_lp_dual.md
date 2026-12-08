# Workstream 2b (`fast-lp-dual`): Fast Near-Exact LP Dual & Overlap-Clique Bound — Go/No-Go Report

## 1. Executive Verdict: **STRICT NO-GO for `tools/solver/`** (Cleanly Reverted)

We engineered, mathematically certified, parity-verified, and paired-benchmarked both routes specified in [`ideas/SPEED_overlap_clique_gonogo.md`](SPEED_overlap_clique_gonogo.md) §5 on Apple M5 Max (`aarch64` NEON + Apple Accelerate AMX + Metal GPU):

1. **Route (a) — Fast Near-Exact LP Dual (`< 0.5 ms` target):**
   - **SIMD `f32` dense active-LP tableau (4-row NEON FMA / `cblas_sger` / Dantzig & Devex):** only **`1.18x–1.32x`** faster than `lp_active` (`721–3,858 us/node`), bottlenecked by `525–1,360` sequential simplex pivots.
   - **Pure-`f32` Mehrotra Predictor-Corrector IPM + sparse `A^T D A` + AMX `spotrf_` + hand-written NEON triangular solve:** **`4.7x–12.2x`** faster than `lp_active`, hitting **`183–485 us/node`** across all four `k=20..21` target primes — **meeting the `< 0.5 ms/node` kernel target** with exact 64-bit integer safe-rounding certification and identical pruning power (`51/60`, `60/60`, `23/60`, `32/60`).
2. **Route (b) — Cheap Heaviness Predictor Gate:**
   - Across `9,062` real decisive-level DI10-surviving nodes, the zero-cost `DUALINH` repaired gap (`di_gap = rem - di_sum`) achieves **`0.954–0.995` ROC AUC** for predicting heavy (`>= 400 us`) subtrees, gating out light nodes cleanly.
3. **Strict Go/No-Go Gate Outcome (Two-Regime Result):**
   - **Soundness Gate:** **PASS** — explicit elementary integer/IEEE-754 proofs (§2), independently verified (`0` violations across 1,000 IEEE-754 `f64` trials, 2,000 planted covers, and 13,533 partial cliques via [`scripts/bench_fast_lp_dual.py`](../scripts/bench_fast_lp_dual.py) `--mode math`).
   - **Parity Gate:** **PASS (`14/14`)** — 100% identical `status`, `l1_covers`, and canonical sorted survivor sets on all 6 full `k=13..14` primes and 8 `k=18..21` shards/subtrees (§5).
   - **Wall-Clock Speedup Gate (`>= 1.4x`):**
     - **vs `O4+DI10` (1T CPU):** **PASS (`1.56x–2.15x` net wall speedup)**, and **`1.71x–10.3x` vs bare `LR_GPU=1`** (which lacks GPU weighted-gain).
     - **vs true production baselines already in `tools/solver/`:** **FAIL** — **`0.21x–0.27x` vs `O4+WG4_r8`** (1T CPU NEON `pattab` weighted-gain, which is `7.16x–7.92x` faster than `O4+DI10`) and **`0.06x–0.97x` vs `Metal GPU12`** (`LR_GPU=1 LR_WGAIN=4 LR_WGAIN_ROUNDS=9 LR_GPU_REM=12`, which is `13.5x–35.0x` faster than `O4+DI10` on `k=21`, averaging `39–53 us` per `rem=9` subtree).
     - **Even within `O4+DI10`**, enabling the **overlap-clique bound (`Auto_CLQ`) is slower (`0.83x–0.95x`) than pure fast-IPM + `DUALINH` refresh (`Auto_LP`)**, because refreshing `DUALINH` with the near-exact IPM dual collapses surviving `rem=9` subtrees from `~1,140 us` down to `~90–140 us` — cheaper than the `~70–350 us` overlap-clique check.
     - **Metal GPU-batched IPM roofline (§3.4):** solving `187×395` IPMs on GPU has a memory-bandwidth + clique + survivor floor of `~35–60 ms` on `k=21 p=1193 s53`, whereas `Metal GPU12` already completes the entire `s53` subtree in `42–50 ms` (and all 6 heavy `p=1193` seeds in `221.5 ms`).

Per Deliverable #3, **`tools/solver/` has been cleanly reverted byte-for-byte** to its exact pre-existing baseline state (`diff` empty against initial dirty patch; full `cargo test --release` green). Only [`scripts/bench_fast_lp_dual.py`](../scripts/bench_fast_lp_dual.py) and this report are committed.

### Summary Table (6 Heavy Seeds per Prime, 1T CPU + Apple M5 Max Metal GPU)

| Prime (`k`, `p`, steps) | `O4+DI10` | `Auto_LP` (IPM+Gate) | `Auto_CLQ` (IPM+Gate+Clq) | `O4+WG4_r8` (1T NEON) | `GPU1_def` (bare `LR_GPU=1`) | `Metal GPU12` (`GPU+WG4`) | `Auto_LP` vs `DI10` | `Auto_LP` vs `WG4` | `Auto_LP` vs `GPU12` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `k=20 p=757` (`2,2,5,7`) | `402.9 ms` | `255.4 ms` | `271.9 ms` | **`55.6 ms`** | `2636.7 ms` | `247.6 ms` | **`1.58x`** | `0.22x` | `0.97x` |
| `k=20 p=1031` (`2,2,2,2,2`) | `711.9 ms` | `405.6 ms` | `427.3 ms` | **`99.4 ms`** | `1892.2 ms` | `333.3 ms` | **`1.76x`** | `0.25x` | `0.82x` |
| `k=21 p=859` (`3,7,7`) | `2113.3 ms` | `1358.4 ms` | `1630.6 ms` | `290.6 ms` | `2323.4 ms` | **`156.3 ms`** | **`1.56x`** | `0.21x` | `0.12x` |
| `k=21 p=1193` (`2,2,2,2,2`) | `7761.0 ms` | `3614.6 ms` | `4085.0 ms` | `979.6 ms` | `8385.4 ms` | **`221.5 ms`** | **`2.15x`** | `0.27x` | `0.06x` |

---

## 2. Explicit Elementary Soundness Proofs (Lean-Ready)

### Setup
At any cover-search node we are given:
- Finite uncovered residue set $U$ ($|U| = n_u \le 640$ for all $k \le 21$, $p \le 1279$),
- Finite candidate set $V$ ($|V| = n_v$), where each candidate $v \in V$ covers a subset $A_v \subseteq U$,
- Remaining budget $r \in \mathbb{N}$ ($r \ge 1$).

A **valid cover** is a subset $C \subseteq V$ such that $|C| \le r$ and $\bigcup_{v \in C} A_v = U$. We wish to prove elementary, machine-checkable sufficient conditions for the **non-existence** of any valid cover $C$ from an **arbitrary, completely untrusted** floating-point dual vector $\tilde{y} \in \mathbb{R}^{n_u}$ (produced by `f32` SIMD simplex, `f32` Mehrotra IPM, or any other oracle).

### Theorem 1 (Exact 64-bit Integer Dual Quantization, Packing Bound, and IEEE-754 Safe-Rounding Export)

Let $Q = 2^{20} = 1{,}048{,}576$, and let $\tilde{y} \in \mathbb{R}^{n_u}$ be any vector with $y_{\max} = \max_{t \in U} \max(0, \tilde{y}_t) > 0$. Define exact non-negative integers:
$$Y_t := \left\lfloor \frac{\max(0, \tilde{y}_t)}{y_{\max}} \cdot Q \right\rfloor \in \{0, 1, \dots, Q\} \qquad (\forall t \in U).$$
Define the exact integer total mass, candidate loads, and top-$m$ prefix sums:
$$S := \sum_{t \in U} Y_t, \qquad L_v := \sum_{t \in A_v} Y_t \quad (v \in V), \qquad T_m(W) := \max_{\substack{B \subseteq W \\ |B| \le m}} \sum_{v \in B} L_v \quad (W \subseteq V, \; m \in \mathbb{N}).$$

**Claim 1a (No 64-bit overflow):** For all $n_u \le 640$ and $r \le 32$:
$$0 \le L_v \le S \le n_u Q \le 640 \cdot 2^{20} = 671{,}088{,}640 < 2^{30}, \qquad r \cdot S < 2^{35} \ll 2^{63} - 1.$$
Hence every sum $S$, $L_v$, $W_{uv}$, $T_m(W)$, and $S + W_{uv}$ is represented **exactly** in signed/unsigned 64-bit integer arithmetic (`u64`/`i64`) with zero rounding error and zero overflow.

**Claim 1b (Exact Integer Packing Prune & Lower Bound $LB^*$):** If a valid cover $C \subseteq V$ ($|C| \le r$) exists, then every $t \in U$ belongs to $A_v$ for at least one $v \in C$, so:
$$S = \sum_{t \in U} Y_t \le \sum_{v \in C} \sum_{t \in A_v} Y_t = \sum_{v \in C} L_v \le T_{|C|}(V) \le T_r(V).$$
Therefore:
1. If $S > T_r(V)$, no valid cover of size $\le r$ exists (**exact integer packing prune**).
2. Defining $LB^* := \min\{k \in \{1, \dots, |V|\} : T_k(V) \ge S\}$, every valid cover $C$ satisfies $LB^* \le |C| \le r$.

**Claim 1c (IEEE-754 `f64` Safe-Rounding Dual Export for `DUALINH`):**
Suppose $M := \max_{v \in V} L_v \ge 1$. When exporting a normalized dual vector $y \in \mathbb{R}_{\ge 0}^{n_u}$ for `DUALINH` inheritance (where downstream nodes require $\sum_{t \in A_v} y_t \le 1$ in IEEE-754 binary64 arithmetic), define for each $t \in U$:
$$d := \mathrm{fl}_{64}\!\left(\mathrm{fl}_{64}(M) \cdot (1 + 10^{-12})\right), \qquad \alpha := \mathrm{fl}_{64}(1.0 / d), \qquad y_t := \mathrm{fl}_{64}\!\left(\mathrm{fl}_{64}(Y_t) \cdot \alpha\right).$$
Because $0 \le Y_t \le 2^{20}$ and $1 \le M < 2^{30}$ are both $< 2^{53}$, $\mathrm{fl}_{64}(Y_t) = Y_t$ and $\mathrm{fl}_{64}(M) = M$ are **exact** in binary64. Let $u = 2^{-53} \approx 1.1102 \times 10^{-16}$ be the binary64 unit roundoff. Standard Higham floating-point error analysis gives:
- $d \ge M (1 + 10^{-12})(1 - u)$,
- $\alpha \le \frac{1 + u}{d} \le \frac{(1+u)/(1-u)}{M(1+10^{-12})}$,
- $y_t \le Y_t \cdot \alpha (1 + u)$,
- Summing at most $|A_v| \le n_u \le 640$ non-negative terms in any order multiplies by at most $(1 + u)^{n_u - 1}$:
$$\mathrm{fl}_{64}\!\left(\sum_{t \in A_v} y_t\right) \le \frac{\sum_{t \in A_v} Y_t}{M} \cdot \frac{(1+u)^{n_u + 1}}{(1 - u)(1 + 10^{-12})} \le \frac{1 + (n_u + 3) u}{1 + 10^{-12}} \le \frac{1 + 643 \cdot 2^{-53}}{1 + 10^{-12}} \approx 0.9999999999990714 < 1 - 9 \times 10^{-13} < 1.$$
Thus $y$ is **strictly dual-feasible in both exact real arithmetic and IEEE-754 binary64 arithmetic** for every candidate $v \in V$, regardless of how inaccurate the untrusted `f32` LP/IPM solver was. $\square$

### Theorem 2 (Exact Integer Overlap-Clique & Hunter Spanning-Tree Bound)

Using the exact integer weights $Y_t \in \{0, \dots, Q\}$ from Theorem 1, define the exact pairwise overlap integer weight for any distinct $u, v \in V$:
$$W_{uv} := \sum_{t \in A_u \cap A_v} Y_t \in \mathbb{N}.$$

**Lemma 2a (Exact Integer Hunter Spanning-Tree Inequality):**
For any non-empty subset $K \subseteq V$ and any spanning tree $\mathcal{T} = (K, E_{\mathcal{T}})$ on vertex set $K$,
$$\sum_{t \in \bigcup_{v \in K} A_v} Y_t \le \sum_{v \in K} L_v - \sum_{\{u, v\} \in E_{\mathcal{T}}} W_{uv}.$$
*Proof:* Fix any $t \in U$, and let $K_t := \{v \in K : t \in A_v\}$. If $K_t = \emptyset$, both sides contribute $0$ for $t$. If $|K_t| \ge 1$, the induced subgraph $\mathcal{T}[K_t]$ is a forest (being a subgraph of the tree $\mathcal{T}$) on $|K_t|$ vertices, so it has at most $|K_t| - 1$ edges:
$$|\{\{u, v\} \in E_{\mathcal{T}} : t \in A_u \cap A_v\}| \le |K_t| - 1 \iff 1 \le |K_t| - |\{\{u, v\} \in E_{\mathcal{T}} : t \in A_u \cap A_v\}|.$$
Multiplying by $Y_t \ge 0$ and summing over all $t \in U$ yields the inequality. Taking the maximum over all spanning trees $\mathcal{T}$ of $K$ gives:
$$\sum_{t \in \bigcup_{v \in K} A_v} Y_t \le \sum_{v \in K} L_v - \mathrm{maxST}_W(K). \qquad \square$$

**Corollary 2b (Soundness of Node Filter, Pairwise Compatibility Graph, $(LB^*-1)$-Core, and B&B Clique Search):**
Suppose a valid cover $C \subseteq V$ ($|C| \le r$) exists. Then:
1. **Node Filter:** For every $u \in C$, $C \setminus \{u\} \subseteq V \setminus \{u\}$ has size $\le r - 1$, so
   $$S \le \sum_{v \in C} L_v = L_u + \sum_{v \in C \setminus \{u\}} L_v \le L_u + T_{r-1}(V \setminus \{u\}).$$
   Hence $C \subseteq V_0 := \{u \in V : L_u + T_{r-1}(V \setminus \{u\}) \ge S\}$.
2. **Pairwise Compatibility Graph $G = (V_0, E)$:** For every distinct pair $u, v \in C$, applying Lemma 2a to $K = \{u, v\}$ (whose unique spanning tree is the single edge $\{u, v\}$) plus the union bound on $C \setminus \{u, v\} \subseteq V_0 \setminus \{u, v\}$ (size $\le r - 2$):
   $$S \le \sum_{t \in A_u \cup A_v} Y_t + \sum_{w \in C \setminus \{u, v\}} L_w \le L_u + L_v - W_{uv} + T_{r-2}(V_0 \setminus \{u, v\}),$$
   equivalently $S + W_{uv} \le L_u + L_v + T_{r-2}(V_0 \setminus \{u, v\})$. Thus $C$ is a **clique** in $G = (V_0, E)$ of size $|C| \in [LB^*, r]$.
3. **Iterative $(LB^*-1)$-Core Peeling:** Every vertex in a clique of size $\ge LB^*$ has degree $\ge LB^* - 1$ inside the clique. By induction on peeling rounds, removing any vertex with current degree $< LB^* - 1$ never removes any member of $C$; thus $C \subseteq G_{\mathrm{core}}$.
4. **Incremental Prim `maxST(K)` B&B Soundness:** For any partial clique $K \subseteq C$ ($|K| = k \le r$), all remaining members $C \setminus K$ lie in the common neighborhood $N_{G_{\mathrm{core}}}(K)$ and $|C \setminus K| \le r - k$. Applying Lemma 2a to $K$ and the union bound to $C \setminus K$:
   $$S + \mathrm{maxST}_W(K) \le \sum_{v \in K} L_v + T_{r-k}\!\left(N_{G_{\mathrm{core}}}(K)\right).$$
   Therefore:
   - Any branch where $|K| + |N_{G_{\mathrm{core}}}(K)| < LB^*$ or $S + \mathrm{maxST}_W(K) > \sum_{v \in K} L_v + T_{r-k}(N_{G_{\mathrm{core}}}(K))$ cannot extend to a valid cover $C$ and is **soundly fathomed**.
   - If the B&B search exhausts all candidates without hitting its node budget and finds no clique $K$ of size $\in [LB^*, r]$ satisfying $S + \mathrm{maxST}_W(K) \le \sum_{v \in K} L_v$, then **no valid cover exists** (exact prune).
   - If any witness clique is found **or** the B&B node budget is reached, the check immediately returns `NoPrune` (strictly conservative — never falsely prunes). $\square$

### Standalone Automated Verification (`--mode math`)
Running `python3 scripts/bench_fast_lp_dual.py --mode math` verifies both Theorems 1 & 2 independently in Python:
```
[PASS] Safe-rounding IEEE-754 f64 dual feasibility (1000 trials, nu<=640):
       max_f64_load=0.9999999999990017 < 1.0 (analytic UB=0.9999999999990714)
[PASS] Exact-integer packing, node-filter, pair-compatibility, (LB*-1)-core,
       and incremental Prim maxST soundness verified on 2000 planted covers
       and 13533 partial cliques (0 violations).
```

---

## 3. Route (a): Kernel Engineering, Per-Pivot / Per-Iter Timings & GPU Roofline

### 3.1 Unloaded Kernel Microbenchmarks (`N=60` Real DI10-Surviving Heavy Nodes per Prime, 1T M5 Max)

All kernels were benchmarked in Rust on real decisive-level DI10-surviving nodes dumped from heavy seeds (`scratch/dump_n{19,20}_p{757,1031,859,1193}_r{8,9}.tsv`).

- **`lp_active` (ref):** existing exact `f64` active-row simplex in `tools/solver/src/lp_active.rs`.
- **`SIMD-NEON` (Dantzig / Devex) & `SIMD-SGER`:** stride-16 aligned `f32` dense active-LP tableau (`~190×160`) with 4-row-unrolled `aarch64` NEON FMA pivot (`vfmaq_f32`) or Apple Accelerate `cblas_sger`, plus certified early exit at dual gap `0.02`.
- **`IPM Sparse+AMX`:** pure-`f32` inner-loop Mehrotra Predictor-Corrector IPM with 4-accumulator CSR+CSC gathers, sparse lower-triangle $A^T D A$, Apple Accelerate AMX `spotrf_`, and hand-written `aarch64` NEON RowMajor-Lower triangular solve (`cholesky_solve_lower_f32`), followed by exact 64-bit integer certification + compact-mask Tomita/MCS overlap-clique (`use_maxst=0`, `budget=250`).
- **Linear-algebra ablations:** `Syrk+AMX` (`cblas_ssyrk` dense $A^T D A$), `NeonF32` (pure NEON Cholesky, no AMX), `AccelF64` (`f64` AMX `dpotrf_`).

#### Table 3.1a: `k=20 p=757 rem=8` (`avg_nu=111.5, avg_nv=267.6, avg_DI10=355.6 us`)

| Method | LP Time (`us/nd`) | Speedup vs `lp_active` | Iters / Pivots | Per-Pivot / Phase Breakdown | OVL (`us`) | Total (`us`) | Cert. Gap | Prunes (`/60`: `lp + clq`, `cap`) |
|---|---:|---:|---:|---|---:|---:|---:|---|
| `lp_active` (ref) | `854.4` | `1.00x` | `570.8` | exact `f64` simplex | — | — | `0.0000` | `LP=29, +clq=51` |
| `SIMD-SGER Dantzig g.02` | `889.0` | `0.96x` | `525.3` | `1159 ns/piv` (`cblas_sger`) | — | — | — | — |
| `SIMD-NEON Devex g.02` | `761.0` | `1.12x` | `464.4` | `907 ns/piv` (norm overhead) | — | — | — | — |
| `SIMD-NEON Dantzig g.02` | `721.4` | `1.18x` | `525.3` | `717 ns/piv` (4-row NEON FMA) | — | — | `max 0.1488` | — |
| `IPM AccelF64 g.015` | `410.4` | `2.08x` | `7.1` | `f64` AMX `dpotrf_` | — | — | — | `51/60` |
| `IPM NeonF32 g.025` | `301.8` | `2.83x` | `6.4` | `ch=141.4 us` (no AMX) | — | — | — | `51/60` |
| `IPM Syrk+AMX g.025` | `218.7` | `3.91x` | `6.4` | dense `cblas_ssyrk` | — | — | — | `51/60` |
| `IPM Sparse+AMX g.015` | `219.3` | `3.90x` | `7.1` | `set=16 ata=43.0 ch=46.5 tr=21.0` | `68.7` | `287.9` | `0.0209` | `51/60` (`lp=29, q=22, cap=0`) |
| `IPM Sparse+AMX g.025` | `210.2` | `4.06x` | `6.4` | `set=16 ata=39.9 ch=42.8 tr=19.2` | `69.2` | `279.4` | `0.0215` | `51/60` (`lp=29, q=22, cap=0`) |
| **`IPM Sparse+AMX g.040`** | **`183.3`** | **`4.66x`** | `5.7` | `f32` Sparse + AMX + NEON tr | `71.3` | **`254.7`** | `0.0236` | `51/60` (`lp=29, q=22, cap=0`) |

#### Table 3.1b: `k=20 p=1031 rem=8` (`avg_nu=155.8, avg_nv=361.1, avg_DI10=208.5 us`)

| Method | LP Time (`us/nd`) | Speedup vs `lp_active` | Iters / Pivots | Per-Pivot / Phase Breakdown | Prunes (`/60`) |
|---|---:|---:|---:|---|---:|
| `lp_active` (ref) | `2537.9` | `1.00x` | `1166.8` | exact `f64` simplex | `LP=60/60` |
| `SIMD-NEON Dantzig g.02` | `2133.7` | `1.19x` | `1036.2` | `1202 ns/piv` | `60/60` |
| `IPM AccelF64 g.015` | `463.1` | `5.48x` | `3.8` | `f64` AMX | `60/60` |
| `IPM NeonF32 g.025` | `402.5` | `6.31x` | `3.8` | pure NEON Cholesky | `60/60` |
| `IPM Sparse+AMX g.025` | `227.0` | `11.18x` | `3.8` | `set=24 ata=63.3 ch=45.7 tr=17.9` | `60/60` |
| **`IPM Syrk+AMX g.025`** | **`208.2`** | **`12.19x`** | `3.8` | dense `cblas_ssyrk` + AMX | `60/60` |

#### Table 3.1c: `k=21 p=859 rem=9` (`avg_nu=149.8, avg_nv=299.4, avg_DI10=618.4 us`)

| Method | LP Time (`us/nd`) | Speedup vs `lp_active` | Iters / Pivots | Per-Pivot / Phase Breakdown | OVL (`us`) | Total (`us`) | Cert. Gap | Prunes (`/60`) |
|---|---:|---:|---:|---|---:|---:|---:|---|
| `lp_active` (ref) | `2292.3` | `1.00x` | `1050.9` | exact `f64` simplex | — | — | `0.0000` | `LP=12, +clq=22` (`+maxST=34` @ `2264 us`) |
| `SIMD-NEON Dantzig g.02` | `1730.8` | `1.32x` | `895.9` | `1125 ns/piv` | — | — | `max 0.0278` | — |
| `IPM AccelF64 g.015` | `666.4` | `3.44x` | `7.7` | `f64` AMX | — | — | — | `22/60` |
| `IPM NeonF32 g.025` | `552.8` | `4.15x` | `6.7` | `ch=315.3 us` | — | — | — | `23/60` |
| `IPM Sparse+AMX g.015` | `354.1` | `6.47x` | `7.7` | `f32` Sparse + AMX + NEON tr | `219.4` | `573.6` | `0.0060` | `22/60` |
| `IPM Sparse+AMX g.025` | `321.0` | `7.14x` | `6.7` | `set=19 ata=78.3 ch=79.5 tr=30.4` | `209.5` | `530.6` | `0.0073` | `23/60` (`lp=12, q=11, cap=5`) |
| **`IPM Sparse+AMX g.040`** | **`281.7`** | **`8.14x`** | `6.2` | `f32` Sparse + AMX + NEON tr | `212.3` | **`494.0`** | `0.0107` | `23/60` |

#### Table 3.1d: `k=21 p=1193 rem=9` (`avg_nu=187.4, avg_nv=394.9, avg_DI10=1199.6 us`)

| Method | LP Time (`us/nd`) | Speedup vs `lp_active` | Iters / Pivots | Per-Pivot / Phase Breakdown | OVL (`us`) | Total (`us`) | Cert. Gap | Prunes (`/60`) |
|---|---:|---:|---:|---|---:|---:|---:|---|
| `lp_active` (ref) | `4892.9` | `1.00x` | `1611.0` | exact `f64` simplex | — | — | `0.0000` | `LP=11, +clq=32` (`+maxST=40` @ `1650 us`) |
| `SIMD-NEON Dantzig g.02` | `3857.7` | `1.27x` | `1360.3` | `1800 ns/piv` | — | — | `max 0.0197` | — |
| `IPM AccelF64 g.015` | `1143.9` | `4.28x` | `7.8` | `f64` AMX | — | — | — | `32/60` |
| `IPM NeonF32 g.025` | `1006.8` | `4.86x` | `7.0` | `ch=613.9 us` | — | — | — | `32/60` |
| `IPM Syrk+AMX g.025` | `488.8` | `10.01x` | `7.0` | dense `cblas_ssyrk` + AMX | — | — | — | `32/60` |
| `IPM Sparse+AMX g.015` | `568.1` | `8.61x` | `7.8` | `set=31 ata=167.0 ch=137.0 tr=50.2` | `349.6` | `917.7` | `0.0045` | `32/60` |
| `IPM Sparse+AMX g.025` | `484.5` | `10.10x` | `7.0` | `set=31 ata=145.8 ch=107.6 tr=41.9` | `353.2` | `837.7` | `0.0060` | `32/60` (`lp=10, c=1, q=21, cap=7`) |
| **`IPM Sparse+AMX g.040`** | **`446.2`** | **`10.97x`** | `6.3` | `set=31 ata=133.7 ch=98.8 tr=39.2` | `363.2` | **`809.4`** | `0.0104` | `31/60` |

### 3.2 Key Low-Level Microkernel Discoveries
1. **Why SIMD Simplex cannot hit `< 0.5 ms`:** Even after eliminating `f64->f32` bandwidth by 2× and unrolling 4 rows per NEON FMA pass (`717–1,800 ns/pivot`), `lp_active` takes `525–1,360` sequential simplex pivots on `k=20..21` active tableaus. `cblas_sger` is slower (`1,159–1,701 ns/piv`) due to BLAS dispatch overhead on tiny `180×190` matrices; Devex pricing cuts pivots `~10%` (`525->464`, `1036->938`) but norm updates negate the gain.
2. **Why `f32` Mehrotra IPM + AMX + NEON trsolve breaks the `0.5 ms` barrier:** IPM requires only **`3.8–7.0` iterations** (vs `~1,000–1,600` simplex pivots). Replacing LAPACK `spotrs_` (`13.02 us` at `n=192`) with a hand-written `aarch64` NEON RowMajor-Lower triangular solve cut triangular solve time **`3.22x` (`4.04 us`, `max_diff=1.79e-7`)**, and keeping the inner loop in `f32` while certifying the final dual via Theorem 1's exact 64-bit integer quantization achieved **`183–485 us/node` (`4.7x–12.2x` faster than `lp_active`)** with zero precision-induced false prunes.
3. **Why incremental Prim `maxST(K)` (`use_maxst=1`) hurts net speed:** On `k=21 p=859` and `p=1193`, enabling `maxST` at `budget=5000` added `+12/60` and `+8/60` prunes, but increased `OVL` time from `210–353 us` to `1,650–2,264 us` (`5x–10x` slower), far exceeding the `~90–140 us` cost of just exploring the subtree with the refreshed `DUALINH` dual!
4. **AMX Multi-Thread Contention (`n=192`, M5 Max 18 cores):**
   - `1T`: `31.64 us/iter` (`31.6 k-iter/s`)
   - `8T`: `42.91 us/iter` (`186.4 k-iter/s`)
   - `18T`: `102.53 us/iter` (`175.6 k-iter/s` — AMX coprocessor clusters saturate at `~6x` single-thread throughput, whereas pure NEON `wgain` scales linearly across all 18 cores).

### 3.3 Why Metal GPU-Batched IPM Cannot Beat `Metal GPU12` (Roofline Analysis)
Consider the heaviest `k=21 p=1193` seed `s53:9` (`1,069` decisive `rem=9` nodes reaching the IPM gate):
- **Arithmetic & memory per node (`nu=187, nv=395, ~6` IPM iters):**
  - Normal equations $H = A^T D A$ (`nu × nu` symmetric) + Cholesky factorization (`nu^3/3 ≈ 2.2M` FLOPs) + 2 triangular solves per iter $\implies$ `~15.6M` FLOPs/node.
  - Each matrix $H$ in `f32` occupies `192 × 192 × 4 = 147.5 KB`, which is **`4.6x` larger than Apple Silicon's `32 KB` threadgroup shared memory**. Consequently, Cholesky + $A^T D A$ cannot stay resident in threadgroup SRAM and must spill/stream from device memory (`~1.7 MB/node` across 6 iterations, or `~1.8 GB` for `1,069` nodes).
- **End-to-end wall-clock floor on `s53:9`:**
  - Even assuming an idealized `100 us/node` batched GPU IPM latency (or `~3–5 ms` pure GPU batch compute across `1,069` nodes), the solver still must pay:
    1. Host-to-GPU marshaling + CPU tree expansion to reach `rem=9` (`~10–15 ms`),
    2. Exact-integer certification + overlap-clique or refreshed-DUALINH exploration of the `~50%` non-pruned `rem=9` subtrees (`~25–45 ms`).
  - Total hardware floor: **`~35–60 ms`** on `s53:9`.
- **Actual `Metal GPU12` baseline already in `tools/solver/`:** `Metal GPU12` (`LR_GPU=1 LR_WGAIN=4 LR_WGAIN_ROUNDS=9 LR_GPU_REM=12`) runs GPU-native weighted-gain directly from `rem=12` down to leaves with zero LP/Cholesky and finishes the entire `s53:9` subtree in **`42–50 ms`** (and all 6 heavy `p=1193` seeds combined in **`221.5 ms`** = **`36.9 ms/seed`**, or `~39–53 us` per `rem=9` subtree!). Therefore, a GPU-batched IPM cannot deliver `>= 1.4x` over `Metal GPU12` — at best it matches or underperforms it at far higher complexity.

---

## 4. Route (b): Heaviness Predictor ROC AUC & `di_gap` Diagnostics

We logged `9,062` real decisive-level DI10-surviving nodes (with exact ground-truth DI10 subtree wall time `sub_us`) across all four target primes (`k=20 rem=8`, `k=21 rem=9`).

### Table 4.1: Single-Feature ROC AUC for Predicting Heavy Subtrees

| Prime (`N` real nodes) | Mean / Med / P90 (`us`) | Heavy `>=400us` / `>=1000us` | `AUC(di_gap)` `>=400` / `>=1000` | `AUC(nv)` `>=400` | `AUC(mrv)` `>=400` | `AUC(mrv*nv)` `>=400` | `AUC(nu)` `>=400` | `AUC(cap_ratio)` `>=400` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `k=20 p=757 r=8` (`N=2247`) | `147.2 / 117.0 / 304.7` | `105` / `0` | **`0.9688`** / `—` | `0.8677` | `0.8544` | `0.8734` | `0.0739` | `0.1987` |
| `k=20 p=1031 r=8` (`N=2400`) | `88.7 / 68.4 / 189.8` | `10` / `0` | **`0.9953`** / `—` | `0.9478` | `0.9091` | `0.9281` | `0.1514` | `0.0693` |
| `k=21 p=859 r=9` (`N=2015`) | `532.9 / 483.0 / 1004.3` | `1197` / `207` | **`0.9544`** / **`0.9508`** | `0.8752` | `0.8780` | `0.8984` | `0.5258` | `0.3734` |
| `k=21 p=1193 r=9` (`N=2400`) | `533.8 / 427.8 / 1196.7` | `1257` / `366` | **`0.9777`** / **`0.9796`** | `0.8905` | `0.8782` | `0.8943` | `0.1839` | `0.1381` |

### Table 4.2: `di_gap = rem - di_sum` Cost Concentration Buckets

| `di_gap` Bucket | `k=20 p=757` (`%nodes / %time / mean`) | `k=20 p=1031` (`%nodes / %time / mean`) | `k=21 p=859` (`%nodes / %time / mean`) | `k=21 p=1193` (`%nodes / %time / mean`) |
|---|---|---|---|---|
| `< 0.3` | `7.2% / 0.5% / 11.0 us` | `30.5% / 8.0% / 23.2 us` | `6.3% / 0.6% / 48.4 us` | `16.4% / 1.4% / 46.8 us` |
| `[0.3, 0.5)` | `20.5% / 6.9% / 49.7 us` | `47.5% / 44.3% / 82.8 us` | `13.7% / 4.1% / 158.3 us` | `27.5% / 12.1% / 234.7 us` |
| `[0.5, 0.6)` | `18.1% / 11.2% / 91.2 us` | `15.8% / 29.2% / 164.0 us` | `9.9% / 5.1% / 277.9 us` | `20.7% / 18.6% / 480.4 us` |
| `[0.6, 0.7)` | `19.2% / 18.2% / 139.5 us` | `5.4% / 15.2% / 249.6 us` | `14.8% / 11.1% / 399.5 us` | `17.4% / 24.0% / 736.7 us` |
| `[0.7, 0.8)` | `17.0% / 22.7% / 197.0 us` | `0.7% / 2.7% / 362.6 us` | `21.9% / 23.0% / 558.6 us` | `12.2% / 26.3% / 1148.0 us` |
| `[0.8, 1.0)` | `15.9% / 33.3% / 308.0 us` | `0.1% / 0.5% / 533.0 us` | `31.7% / 51.0% / 858.2 us` | `5.7% / 17.5% / 1639.5 us` |
| `>= 1.0` | `2.0% / 7.0% / 506.1 us` | `0.0%` | `1.7% / 5.1% / 1573.6 us` | `0.0%` |

**Insight:** `di_gap` is already computed for free during the `DUALINH` check, and outperforms `nv`, `mrv`, `nu`, and `cap_ratio` by `+0.06` to `+0.90` AUC. Notice that `nu` (`|U|`) is actually **negatively correlated** with DI10 subtree cost (`AUC = 0.07–0.18` on 3 of 4 primes), because larger `|U|` means a tighter cover requirement and easier dual pruning! Gating IPM on `di_gap >= 0.45` (`k=21`) or `>= 0.70` (`k=20`) skips `20%–99%` of light nodes with zero LP overhead and cut `k=21 p=1193` wall time from `4,740 ms` (`DI9_IPM`, ungated) to `3,615 ms` (`Auto_LP`, gated — a **`1.31x` net win from the gate alone**).

---

## 5. Parity Gate Results (`14/14` — 100% Exact Match)

Verified via `python3 scripts/bench_fast_lp_dual.py --mode parity --proto` on the prototype build (and re-verified via `--mode parity` on the cleanly reverted baseline):

### Table 5.1: Full `k=13..14` Primes (4 Threads, Exact `status`, `l1_covers`, & Sorted Survivor Tuples)

| Prime (`steps`) | `status` | `l1_covers` | Survivors | `O4_base` | `O4+DI` | `IPM_clq` | `IPM_mst` | `SIMD_clq` | Parity |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `k=13 p=179` (`2,2,2`) | `SURVIVOR` | `108,906` | `4` | `660 ms` | `529 ms` | `1092 ms` | `1113 ms` | `997 ms` | **100% EXACT** |
| `k=13 p=191` (`2,2,2`) | `SURVIVOR` | `147,100` | `4` | `1125 ms` | `914 ms` | `1794 ms` | `1848 ms` | `1688 ms` | **100% EXACT** |
| `k=13 p=233` (`2,2,2`) | `SURVIVOR` | `6,215` | `4` | `2643 ms` | `1740 ms` | `2259 ms` | `2348 ms` | `2305 ms` | **100% EXACT** |
| `k=13 p=257` (`2,2,2`) | `SURVIVOR` | `5,831` | `4` | `6419 ms` | `4109 ms` | `5111 ms` | `5233 ms` | `5190 ms` | **100% EXACT** |
| `k=14 p=223` (`2,2,2,2`) | `SURVIVOR` | `226,264` | `16` | `8424 ms` | `4727 ms` | `6862 ms` | `7249 ms` | `6846 ms` | **100% EXACT** |
| `k=14 p=251` (`2,2,2,2`) | `SURVIVOR` | `40,822` | `16` | `16294 ms` | `9893 ms` | `14942 ms` | `15463 ms` | `14554 ms` | **100% EXACT** |

### Table 5.2: `k=18..21` Shards & Heavy Subtrees (1 Thread, 0 Timeouts, Exact `status=EMPTY, l1_covers=0`)

| Shard (`steps`) | `O4+DI10` | `Auto_LP` | `IPM_CLQ` | Parity |
|---|---:|---:|---:|---|
| `k=18 p=463 s2:8` (`2,2,2,2`) | `34 ms` | `5 ms` | `5 ms` | **100% EXACT** |
| `k=18 p=463 s8:8` (`2,2,2,2`) | `3 ms` | `1 ms` | `1 ms` | **100% EXACT** |
| `k=19 p=547 s2:8` (`2,2,2,2`) | `5 ms` | `4 ms` | `4 ms` | **100% EXACT** |
| `k=19 p=547 s5:8` (`2,2,2,2`) | `137 ms` | `96 ms` | `106 ms` | **100% EXACT** |
| `k=20 p=757 s67:9` (`2,2,5,7`) | `105 ms` | `68 ms` | `76 ms` | **100% EXACT** |
| `k=20 p=1031 s94:9` (`2,2,2,2,2`) | `199 ms` | `102 ms` | `105 ms` | **100% EXACT** |
| `k=21 p=859 s13:9` (`3,7,7`) | `435 ms` | `290 ms` | `392 ms` | **100% EXACT** |
| `k=21 p=1193 s53:9` (`2,2,2,2,2`) | `1313 ms` | `661 ms` | `877 ms` | **100% EXACT** |

---

## 6. Definitive Interleaved Paired Wall-Clock Benchmarks (`6 Heavy Seeds / Prime`)

Run via `python3 scripts/bench_fast_lp_dual.py --mode paired --gpu` (interleaved per-seed across all 7 configs, 1T CPU + Apple M5 Max Metal GPU, `LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_SPLIT_DEPTH=2`, depth `D=9`).

### Table 6.1: `k=20 p=757` (`2,2,5,7`, seeds `[67, 61, 49, 64, 70, 51]`)

| Config | 6-Seed Sum (`ms`) | Total Cover Nodes | vs `O4+DI10` (wt) | vs `O4+WG4_r8` | vs `Metal GPU12` |
|---|---:|---:|---:|---:|---:|
| `O4+DI10` | `402.9` | `114,659` | `1.00x` (`1.00x`) | `0.14x` | `0.61x` |
| `O4+WG4_r8` | **`55.6`** | `31,276` | `7.25x` (`6.80x`) | `1.00x` | `4.45x` |
| `GPU1_def` (bare `LR_GPU=1`) | `2636.7` | `3,122,359` | `0.15x` | `0.02x` | `0.09x` |
| `GPU12_wg4` (`Metal GPU12`) | `247.6` | `3,791` | `1.63x` | `0.22x` | `1.00x` |
| `DI9_IPM` (ungated IPM+DI) | `257.6` | `57,452` | `1.56x` | `0.22x` | `0.96x` |
| **`Auto_LP` (IPM+DI+gate700)** | `255.4` | `51,404` | **`1.58x`** (`1.57x`) | `0.22x` | `0.97x` |
| `Auto_CLQ` (IPM+DI+gate+clq) | `271.9` | `51,999` | `1.48x` | `0.20x` | `0.91x` |

### Table 6.2: `k=20 p=1031` (`2,2,2,2,2`, seeds `[94, 18, 27, 12, 95, 79]`)

| Config | 6-Seed Sum (`ms`) | Total Cover Nodes | vs `O4+DI10` (wt) | vs `O4+WG4_r8` | vs `Metal GPU12` |
|---|---:|---:|---:|---:|---:|
| `O4+DI10` | `711.9` | `141,559` | `1.00x` (`1.00x`) | `0.14x` | `0.47x` |
| `O4+WG4_r8` | **`99.4`** | `39,758` | `7.16x` (`7.51x`) | `1.00x` | `3.35x` |
| `GPU1_def` (bare `LR_GPU=1`) | `1892.2` | `1,201,993` | `0.38x` | `0.05x` | `0.18x` |
| `GPU12_wg4` (`Metal GPU12`) | `333.3` | `7,397` | `2.14x` | `0.30x` | `1.00x` |
| `DI9_IPM` (ungated IPM+DI) | `404.6` | `75,720` | `1.76x` (`1.81x`) | `0.25x` | `0.82x` |
| **`Auto_LP` (IPM+DI+gate700)** | `405.6` | `75,720` | **`1.76x`** (`1.81x`) | `0.25x` | `0.82x` |
| `Auto_CLQ` (IPM+DI+gate+clq) | `427.3` | `77,771` | `1.67x` | `0.23x` | `0.78x` |

### Table 6.3: `k=21 p=859` (`3,7,7`, seeds `[13, 27, 12, 66, 46, 39]`)

| Config | 6-Seed Sum (`ms`) | Total Cover Nodes | vs `O4+DI10` (wt) | vs `O4+WG4_r8` | vs `Metal GPU12` |
|---|---:|---:|---:|---:|---:|
| `O4+DI10` | `2113.3` | `347,576` | `1.00x` (`1.00x`) | `0.14x` | `0.07x` |
| `O4+WG4_r8` | `290.6` | `68,947` | `7.27x` (`6.95x`) | `1.00x` | `0.54x` |
| `GPU1_def` (bare `LR_GPU=1`) | `2323.4` | `1,622,663` | `0.91x` | `0.13x` | `0.07x` |
| `GPU12_wg4` (`Metal GPU12`) | **`156.3`** | `3,455` | `13.52x` (`12.95x`) | `1.86x` | `1.00x` |
| `DI9_IPM` (ungated IPM+DI) | `1377.2` | `78,885` | `1.53x` (`1.46x`) | `0.21x` | `0.11x` |
| **`Auto_LP` (IPM+DI+gate450)** | `1358.4` | `86,445` | **`1.56x`** (`1.64x`) | `0.21x` | `0.12x` |
| `Auto_CLQ` (IPM+DI+gate+clq) | `1630.6` | `86,014` | `1.30x` | `0.18x` | `0.10x` |

### Table 6.4: `k=21 p=1193` (`2,2,2,2,2`, seeds `[70, 53, 40, 46, 47, 12]`)

| Config | 6-Seed Sum (`ms`) | Total Cover Nodes | vs `O4+DI10` (wt) | vs `O4+WG4_r8` | vs `Metal GPU12` |
|---|---:|---:|---:|---:|---:|
| `O4+DI10` | `7761.0` | `552,910` | `1.00x` (`1.00x`) | `0.13x` | `0.03x` |
| `O4+WG4_r8` | `979.6` | `171,471` | `7.92x` (`7.96x`) | `1.00x` | `0.23x` |
| `GPU1_def` (bare `LR_GPU=1`) | `8385.4` | `3,780,346` | `0.93x` | `0.12x` | `0.03x` |
| `GPU12_wg4` (`Metal GPU12`) | **`221.5`** | `7,624` | `35.04x` (`33.03x`) | `4.42x` | `1.00x` |
| `DI9_IPM` (ungated IPM+DI) | `4739.9` | `43,466` | `1.64x` (`1.67x`) | `0.21x` | `0.05x` |
| **`Auto_LP` (IPM+DI+gate450)** | `3614.6` | `104,629` | **`2.15x`** (`2.09x`) | `0.27x` | `0.06x` |
| `Auto_CLQ` (IPM+DI+gate+clq) | `4085.0` | `95,379` | `1.90x` (`1.84x`) | `0.24x` | `0.05x` |

---

## 7. Diagnostic Conclusions & Strategic Implications

1. **Why `Auto_LP` beats `Auto_CLQ` even inside `O4+DI10`:**
   - The `DUALINH` baseline spends `~400–1,640 us` on heavy `rem=9` subtrees primarily because its inherited `rem=10` dual has drifted (`di_gap >= 0.45`).
   - Solving the near-exact `f32` Mehrotra IPM (`~210–485 us`) and **refreshing `DUALINH`** with the safe-rounded IPM dual either prunes the node immediately via exact integer packing or collapses the surviving subtree down to `~90–140 us`.
   - Running the overlap-clique check (`69–353 us`) *after* IPM therefore costs more than exploring the refreshed subtree on the nodes it kills — making pure `Auto_LP` (`2.15x` vs DI10 on `p=1193`) consistently faster than `Auto_CLQ` (`1.90x`).
2. **Why `O4+WG4_r8` and `Metal GPU12` dominate `fast-lp-dual` at `k=20..21`:**
   - The `O4+WG4_r8` NEON `pattab` heuristic costs only `~1–4 us/node` (two orders of magnitude cheaper than a `200–485 us` IPM solve), and `Metal GPU12` evaluates `rem=12` subtrees on GPU at `~39–53 us` per `rem=9` equivalent subtree.
   - Because the entire `rem=9` subtree takes `< 300 us` under `WG4_r8` (`26–283 us`) and `< 55 us` under `Metal GPU12`, **no** `O(nu^3)` LP/IPM oracle costing `>= 180 us` at `rem=8..9` can break even against `WG4_r8` or `Metal GPU12` — regardless of how tight the overlap-clique bound is.
3. **When could `Sparse+AMX f32 IPM` become useful in future regimes?**
   - Only at **`k >= 22..24` (`rem >= 11..13` above the GPU cutoff)** where individual `WG4_r8` / `Metal GPU12` subtrees grow above `2–5 ms` per node, so a `~400–600 us` IPM + exact-integer dual/clique certificate has positive ROI. At `k=20..21`, `tools/solver/` is strictly better off keeping its clean `WG4_r8` / `Metal GPU12` path without LP/IPM complexity.

---

## 8. Clean Revert Verification & Reproduction Commands

- **`tools/solver/` revert status:** Reverted byte-for-byte to exact initial baseline (`fast_lp_dual.rs` deleted; `build.rs`, `main.rs`, `solver.rs` restored verbatim; verified empty diff against pre-existing dirty baseline).
- **Build & tests on reverted tree:** Rebuilt with `cargo build --release` and verified with `cargo test --release` (**`65 passed; 0 failed; 3 ignored`**).
- **Reproducible verification commands:**
  ```bash
  # 1. Exact elementary soundness verifier (Theorems 1 & 2, 0 violations)
  python3 scripts/bench_fast_lp_dual.py --mode math

  # 2. Parity suite on reverted baseline (6 full k=13..14 primes + 8 k=18..21 shards)
  python3 scripts/bench_fast_lp_dual.py --mode parity

  # 3. Paired 6-heavy-seed baseline wall-clock reproduction (add --gpu for Metal GPU12)
  python3 scripts/bench_fast_lp_dual.py --mode baselines --gpu
  ```
