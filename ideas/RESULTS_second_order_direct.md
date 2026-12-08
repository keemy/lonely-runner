# Workstream 2a: Direct Cheap Second-Order / Pairwise-Overlap Pruning Beyond the LP Integrality Gap — Mathematical & Empirical Results

**Verdict: NO-GO for `tools/solver/` (reverted cleanly after parity & paired benchmarking).**

Direct second-order pruning **genuinely breaks the LP integrality gap** — our matrix-free interior-point log-barrier dual (`y > 0`) paired with exact-integer Depth-`D` MRV Star-Tree / 2-Star refutation (`LR_OVL2`) outperforms even an exact simplex LP oracle on borderline `k = 21` nodes (`18/20` prunes vs `0/20` LP, `5/20` LP+$G_1$, `13/20` LP+MRV2S on `k=21 p=1193 wg_r9`), passes **100% exact parity** across full `k = 13..14` primes (>535k `l1_covers`, exact sorted survivor sets) and `k = 18..21` shards, and cuts `O4+DI10` search nodes by **`1.15×–24.4×`** (`O4+WGAIN4-pattab` nodes by **`1.50×–5.40×`**, up to `33×` at `D=3`).

However, **no direct second-order candidate reaches the mandatory `≥ 1.4×` paired net wall-clock speedup gate**:
- vs **`O4+DI10` (1T CPU)**: **`0.79×–1.08×`** (`0.82×–1.06×` weighted) across the four target primes (`k=20 p=757, 1031`; `k=21 p=859, 1193`).
- vs **`O4+WGAIN4-pattab` (1T CPU, NEON 4-bit nibble pattern tables)**: **`0.28×–0.39×`** (`0.30×–0.34×` weighted) — 2.5×–3.5× slower.
- vs **`Metal GPU12` (`LR_GPU=1`)**: **`0.18×–0.38×`** on `k=21` (`0.20×–0.37×` weighted), and bypassed on `k=20` because `rem = 8` dispatches directly to GPU.

Two fundamental barriers explain why:
1. **Structural mathematical barrier (Theorems 1–2):** Every polynomial-time convex second-order relaxation without a near-optimal dual either cannot beat $z_{\text{LP}}$ (all doubly-nonnegative $U \times U$ packing duals) or collapses to zero overlap penalty (RLT-1, Turán, ordered-path DP, spectral/eigenvalue shift) because the zero-overlap graph $G_0 = \{\{u,v\} : A_u \cap A_v \cap U = \emptyset\}$ has density **$0.15\text{–}0.32$** (`58–100` zero-overlap neighbors per speed).
2. **Hardware / algorithmic cost floor:** Production `WGAIN4-pattab` (NEON `vtbl`) already solves an entire decisive subtree in **`20–24 µs`** (`k=20`) / **`103–116 µs`** (`k=21`) per decisive node on 1 CPU core, and `Metal GPU12` solves it in **`13.7 µs`** (`k=20`) / **`36.5–55.4 µs`** (`k=21`). Moreover, `WGAIN4-pattab`'s `wgain_delta_r0_pattab` already executes the $D=1$ (`2-Star`) residual-gain cut on every MRV child in **`~0.2 µs`** via NEON `vtbl`, followed by per-child dual refinement in **`~1.5 µs`**, strictly dominating fixed-weight parent lookahead in both speed and tightness.

Per the strict Go/No-Go gate, all prototype edits in `tools/solver/` (`ovl_direct.rs` and hooks in `main.rs` / `solver.rs`) were cleanly reverted; reproducible standalone math verification and baseline/paired harness remain in [bench_overlap_direct.py](file:///Users/negative/.gemini/antigravity/worktrees/a5d9891a-fa39-4282-8c14-315c76afb007/swarm-overlap-bound-536cf3ee/scripts/bench_overlap_direct.py) (base commit `c3236b2`).

---

## 1. Problem Anatomy & Baseline Wall-Clock Budgets

All experiments target the decisive cover levels identified in `ideas/BENCH_stacked_k20_k21.md` §8d–8e (`rem = 8` for `k = 20`, `rem = 9` for `k = 21`) across the top-6 heavy `D = 9` sampled seeds (from 100-seed scans) on the four target primes on Apple M5 Max (18 cores):
- `k=20 (n=19) p=757`: seeds `[61, 67, 49, 83, 64, 70]`
- `k=20 (n=19) p=1031`: seeds `[94, 12, 95, 18, 27, 35]`
- `k=21 (n=20) p=859`: seeds `[85, 13, 27, 12, 66, 46]`
- `k=21 (n=20) p=1193`: seeds `[70, 53, 88, 95, 40, 47]`

### 1.1 Idle Single-Seed Per-Decisive-Node Cost Floor (Top Heavy Seed Each)

| Target (top heavy seed, `D=9`) | Decisive nodes (`r8`/`r9`) | `O4+DI10` (1T CPU) | `O4+WGAIN4-pattab` (1T CPU) | `Metal GPU12` (`LR_GPU=1`) | Max budget for `≥1.4×` vs `WG4` | Max budget for `≥1.4×` vs `GPU12` |
|---|---:|---:|---:|---:|---:|---:|
| `k=20 p=757` (`s61`, `r8`) | `548–565` | `103.8 ms` (`184 µs/r8`) | **`13.0 ms` (`23.8 µs/r8`)** | `~14 µs/r8` (batch-bound) | **`≤ 17.0 µs`** | **`≤ 10 µs`** |
| `k=20 p=1031` (`s94`, `r8`) | `1,058–1,074` | `224.4 ms` (`209 µs/r8`) | **`21.4 ms` (`20.2 µs/r8`)** | **`14.45 ms` (`13.7 µs/r8`)** | **`≤ 14.4 µs`** | **`≤ 9.8 µs`** |
| `k=21 p=859` (`s85`, `r9`) | `626–634` | `601.7 ms` (`949 µs/r9`) | **`64.3 ms` (`102.7 µs/r9`)** | **`34.66 ms` (`55.4 µs/r9`)** | **`≤ 73.4 µs`** | **`≤ 39.6 µs`** |
| `k=21 p=1193` (`s53`, `r9`) | `1,055–1,069` | `1,238.5 ms` (`1,158 µs/r9`) | **`122.6 ms` (`116.2 µs/r9`)** | **`38.49 ms` (`36.5 µs/r9`)** | **`≤ 83.0 µs`** | **`≤ 26.1 µs`** |

### 1.2 Instance Geometry & LP Margin Distribution (300 Real Surviving Nodes)

We dumped 300 real surviving decisive-level nodes (`30` each across `di_r8`, `wg_r8`, `wg_r9` for `k=20` and `di_r9`, `wg_r9`, `wg_r10` for `k=21`) and measured exact HiGHS LP optima $z_{\text{LP}}$ and pairwise overlap statistics $O_{uv} = |A_u \cap A_v \cap U|$:

| Dataset (N=20 sampled nodes) | `|U|` | `|V|` | `rem` | `z_LP` (min / med / max) | `P(z_LP > rem)` | Mean `O_uv` | `P(O_uv = 0)` (`#nbrs`) | `P(O_uv ≤ 1)` |
|---|---:|---:|---:|---|---:|---:|---:|---:|
| `k20 p=757 DI10 r8` | `115–120` | `285–300` | `8` | `7.964 / 8.098 / 8.265` | `17/20` | `1.15` | `0.30` (`~85`) | `0.68` |
| `k20 p=757 WG4 r8` | `105–108` | `261–285` | `8` | `7.862 / 7.999 / 8.179` | `10/20` | `1.11–1.20` | `0.28–0.32` (`73–90`) | `0.67–0.70` |
| `k20 p=1031 DI10 r8` | `154–156` | `372–382` | `8` | `8.139 / 8.228 / 8.330` | `20/20` | `1.65` | `0.19` (`~70`) | `0.51` |
| `k20 p=1031 WG4 r8` | `147–149` | `342–379` | `8` | `8.021 / 8.209 / 8.307` | `20/20` | `1.60–1.73` | `0.17–0.20` (`60–75`) | `0.48–0.52` |
| `k21 p=859 DI10 r9` | `135–145` | `330–350` | `9` | `8.565 / 8.803 / 8.912` | **`0/20`** | `1.20` | `0.30` (`~99`) | `0.67` |
| `k21 p=859 WG4 r9` | `131–132` | `329–332` | `9` | `8.577 / 8.757 / 8.828` | **`0/20`** | `1.19` | `0.30` (`98–100`) | `0.67` |
| `k21 p=1193 DI10 r9` | `188–196` | `392–414` | `9` | `8.900 / 8.960 / 9.064` | `4/20` | `1.78–1.89` | `0.15–0.17` (`58–70`) | `0.43–0.46` |
| `k21 p=1193 WG4 r9` | `171–176` | `409–415` | `9` | `8.700 / 8.875 / 8.952` | **`0/20`** | `1.59–1.64` | `0.19–0.21` (`79–86`) | `0.51–0.53` |

**Critical diagnostic:** On `k=21 p=859` (the **new floor top prime**!), the LP deficit $z_{\text{LP}} - \text{rem}$ sits at median **`-0.24`** (`[8.57, 8.83]` vs `9.0`), far wider than `k=21 p=1193` (`-0.04` to `-0.12`), AND `P(O_uv = 0) = 0.30` (`~99` zero-overlap neighbors per speed!). Even an exact LP oracle combined with 1-edge $G_1$ clique prunes **`0/20`** on `k21 p=859 wg_r9`!

---

## 2. Elementary Soundness Proofs (Exact Integer Arithmetic, Lean-Ready)

Let $U \subseteq \{1,\dots,(p-1)/2\}$ be the uncovered times, $V \subseteq \{1,\dots,(p-1)/2\}$ the allowed speeds, $A_v \subseteq U$ the times covered by $v$, and $r = \text{rem} \ge 2$ the budget. A valid cover is $S \subseteq V$ with $|S| \le r$ and $\bigcup_{v \in S} A_v = U$.

Given **any** strictly positive integer weights $w : U \to \mathbb{Z}_{>0}$ (in our solver prototype: $w_t = \max(1, \min(1024, \lfloor 1024 y_t / \max y \rfloor)) \in \{1,\dots,1024\}$, with $Y = \sum_{t \in U} w_t \le 1024 |U| \le 655{,}360 < 2^{20}$, zero `u32` overflow), define:
$$g_v(U) = \sum_{t \in A_v \cap U} w_t, \qquad W_{uv}(U) = \sum_{t \in A_u \cap A_v \cap U} w_t, \qquad \text{Top}_k(g, V) = \max_{\substack{T \subseteq V \\ |T| = \min(k,|V|)}} \sum_{v \in T} g_v.$$

### Lemma 1 (First-Order Capacity & Reduced-Cost Fixing `(E)`)
If $S \subseteq V$ covers $U$ with $|S| \le r$, then
$$Y = w\!\left(\bigcup_{v \in S} A_v\right) \le \sum_{v \in S} g_v(U) \le \text{Top}_r(g, V).$$
For any $v \in S$, $|S \setminus \{v\}| \le r-1$, hence $Y \le g_v(U) + \text{Top}_{r-1}(g, V \setminus \{v\}) \le g_v(U) + \text{Top}_{r-1}(g, V)$. Therefore:
- If $\text{Top}_r(g, V) < Y$, no cover of size $\le r$ exists.
- If $g_v(U) + \text{Top}_{r-1}(g, V) < Y$, then $v \notin S$ for every valid cover $S$, so forbidding $v$ (`V ← V \ {v}`) preserves the exact set of valid covers.

*Lean proof path:* `Finset.sum_biUnion_le` + `Finset.sum_le_sum_top` over `ℕ`.

### Lemma 2 (Weighted 1-Edge Compatibility Graph $G_1$ & Clique Refutation)
Let $\text{lb} = \min\{k \ge 1 : \text{Top}_k(g, V) \ge Y\}$. Any cover $S$ satisfies $\text{lb} \le |S| \le r$. For any distinct $u, v \in S$, inclusion-exclusion on two sets gives $w(A_u \cup A_v) = g_u + g_v - W_{uv}$ and $|S \setminus \{u,v\}| \le r-2$, so
$$Y \le w(A_u \cup A_v) + \sum_{x \in S \setminus \{u,v\}} g_x \le g_u + g_v - W_{uv} + \text{Top}_{r-2}(g, V).$$
Rearranging in exact integers:
$$W_{uv} \le g_u + g_v + \text{Top}_{r-2}(g, V) - Y.$$
Defining $G_1 = (V, E_1)$ by this edge predicate, every cover $S$ is a clique of size $|S| \ge \text{lb}$ in $G_1$. Hence if $(\text{lb}-1)$-core peeling or exact branch-and-bound clique search certifies $\omega(G_1) < \text{lb}$, no cover of size $\le r$ exists.

### Lemma 3 (Depth-$D$ Weighted MRV Star-Tree Refutation & Unconditional Depth-0 Forbidding)
By induction on recursion depth $d \in \{0,\dots,D-1\}$ (with $r_{\text{cur}} \ge 2$):
1. Since $w_t \ge 1$ on $U$, $Y = 0 \iff U = \emptyset$, and $g_v(U) = 0 \iff A_v \cap U = \emptyset$. Dropping speeds with $g_v = 0$ preserves all covers of $U$.
2. Pick any $t^* \in U$ (MRV minimizes $|C(t^*)|$ where $C(t^*) = \{v \in V : t^* \in A_v\}$). Every cover $S$ contains at least one $v \in C(t^*)$.
3. Fix $v \in C(t^*)$. Any cover $S \ni v$ yields a cover $S' = S \setminus \{v\}$ of $U' = U \setminus A_v$ of size $\le r_{\text{cur}} - 1$ from $V' = V \setminus \{v\}$, with exact residual target $Y' = Y - g_v(U)$ and exact residual gains $g_x(U') = g_x(U) - W_{vx}(U) \ge 0$.
   - *Leaf* ($d+1 = D$ or $r_{\text{cur}} = 2$): By Lemma 1 on $(U', V', r_{\text{cur}}-1)$, if $\text{Top}_{r_{\text{cur}}-1}(g(U'), V') < Y'$, then no cover of $(U, V, r_{\text{cur}})$ contains $v$.
   - *Internal* ($d+1 < D$ and $r_{\text{cur}} \ge 3$): Apply Lemma 1 `(E)`-filtering to $(U', V', r_{\text{cur}}-1)$ and recurse. If the child call certifies infeasibility, then no cover of $(U, V, r_{\text{cur}})$ contains $v$.
4. **Sequential deletion invariant (critical for unconditional depth-0 forbidding):** Whenever $v \in C(t^*)$ is certified dead (belongs to no cover of $(U, V, r_{\text{cur}})$), updating $V \leftarrow V \setminus \{v\}$ preserves the exact cover set of $(U, V, r_{\text{cur}})$, so both subsequent iterations and (at $d=0$) the caller's `forb` bitset soundly inherit $v$'s deletion. Surviving candidates are **never** removed from $V$ during the $d=0$ loop, ensuring unconditional soundness even when the root node is not pruned. If every $v \in C(t^*)$ is certified dead, no cover exists.

*(Note: $D=2$ is equivalent to checking 2-Star inequality $g_{v_1} + g_{v_2} - W_{v_1 v_2} + \text{Top}_{r-2}(g(U \setminus (A_{v_1} \cup A_{v_2}))) \ge Y$ across MRV branches, strictly dominating both Hunter-Worsley 1-Star and $G_1$.)*

### Lemma 4 (Bukszár–Prékopa Chordal 2-Tree Degree-3 Upper Bound)
Let $T_2 = (S, E, \Delta)$ be any 2-tree on $S$ (built from an initial edge $K_2$ by repeatedly attaching a new vertex $v$ to an existing edge $\{a,b\} \in E$, adding edges $\{v,a\},\{v,b\}$ and triangle $\{v,a,b\}$). For every $t \in \bigcup_{v \in S} A_v$, let $S_t = \{v \in S : t \in A_v\} \neq \emptyset$. Then:
$$|S_t| - |E(T_2[S_t])| + |\Delta(T_2[S_t])| \ge 1.$$
*Elementary inductive proof:* For $K_2$, any nonempty $S_t$ gives $1$ or $2-1+0 = 1$. When attaching $v$ to $\{a,b\}$: if $v \notin S_t$, unchanged; if $S_t = \{v\}$, equals $1$; if $v \in S_t$ and $S_t \setminus \{v\} \neq \emptyset$, let $c = |\{a,b\} \cap S_t| \in \{0,1,2\}$. The net change is $+1$ ($c=0$), $+1-1 = 0$ ($c=1$), or $+1-2+1 = 0$ ($c=2$) — always $\ge 0$. Summing weighted by $w_t \ge 0$ yields the valid degree-3 upper bound:
$$w\!\left(\bigcup_{v \in S} A_v\right) \le \sum_{v \in S} g_v - \sum_{\{u,v\} \in E} W_{uv} + \sum_{\{u,v,z\} \in \Delta} W_{uvz}.$$

### Lemma 5 (Kruskal–Ramsey Independence-Number Hunter–Worsley Bound)
Partition $V = V_{\text{hi}} \sqcup V_{\text{lo}}$ with $\max_{V_{\text{lo}}} g_v \le \min_{V_{\text{hi}}} g_v$. For any cover $S$ of size $\le r$, let $S_{\text{hi}} = S \cap V_{\text{hi}}$ and $s = |S_{\text{hi}}| \le r$. For any threshold $\tau > 0$, define the strict threshold graph $G_{<\tau} = (V_{\text{hi}}, \{\{u,v\} : W_{uv} < \tau\})$ and its complement on $S_{\text{hi}}$, $H_{\ge \tau} = (S_{\text{hi}}, \{\{u,v\} \subseteq S_{\text{hi}} : W_{uv} \ge \tau\})$.
1. Selecting one vertex from each of the $c$ connected components of $H_{\ge \tau}$ produces a clique of size $c$ in $G_{<\tau}$, so $c \le \omega(G_{<\tau})$.
2. By Kruskal's algorithm (descending weight order), a maximum-weight spanning tree $T_{\max}$ of $(S_{\text{hi}}, W)$ contains a spanning forest of $H_{\ge \tau}$ of size $s - c \ge \max(0, s - \omega(G_{<\tau}))$ edges of weight $\ge \tau$.
3. For any thresholds $0 = \tau_0 < \tau_1 < \dots < \tau_L$, every edge satisfies $W_e \ge \sum_{j=1}^L (\tau_j - \tau_{j-1}) \mathbf{1}_{W_e \ge \tau_j}$ (telescoping sum). Summing over $T_{\max}$ and applying weighted Hunter–Worsley to $S$:
$$w\!\left(\bigcup_{v \in S} A_v\right) \le \max_{0 \le s \le r} \left[\text{Top}_s(g, V_{\text{hi}}) + \text{Top}_{r-s}(g, V_{\text{lo}}) - \sum_{j=1}^L (\tau_j - \tau_{j-1}) \max\!\bigl(0,\, s - \omega(G_{<\tau_j})\bigr)\right].$$

---

## 3. Mathematical Impossibility & Barrier Theorems (Why Cheap Relaxations Fail)

### Theorem 1 (Doubly-Nonnegative $U \times U$ Packing Impossibility)
For **any** symmetric matrix $Z \in \mathbb{R}^{U \times U}$ that is both positive semidefinite ($Z \succeq 0$) and entrywise nonnegative ($Z_{st} \ge 0$), the induced quadratic cover lower bound satisfies:
$$\sqrt{\frac{\mathbf{1}^T Z \mathbf{1}}{\max_{v \in V} a_v^T Z a_v}} \;\le\; \frac{\mathbf{1}^T y}{\max_{v \in V} a_v^T y} \;\le\; z_{\text{LP}}, \qquad \text{where } y = Z \mathbf{1} \in \mathbb{R}_{\ge 0}^U.$$
*3-line proof:* Since $Z \ge 0$, $y = Z \mathbf{1} \ge 0$ entrywise and $\mathbf{1}^T y = \mathbf{1}^T Z \mathbf{1}$. Since $Z \succeq 0$, Cauchy–Schwarz on the semi-inner product $\langle u, w \rangle_Z = u^T Z w$ gives $(a_v^T y)^2 = (a_v^T Z \mathbf{1})^2 \le (a_v^T Z a_v)(\mathbf{1}^T Z \mathbf{1})$ for every $v \in V$. Taking $\max_v$ and dividing by $\mathbf{1}^T Z \mathbf{1} > 0$ yields the claimed inequality. $\square$

*Consequence:* No doubly-nonnegative time-pair SDP dual $Z \in \mathbb{R}^{U \times U}$ can ever surpass $z_{\text{LP}}$. Any $U \times U$ quadratic dual that beats $z_{\text{LP}}$ must contain negative off-diagonal entries, breaking entrywise monotonicity $\sum_{v \in S} a_v \ge \mathbf{1} \Rightarrow (\sum a_v)^T Z (\sum a_v) \ge \mathbf{1}^T Z \mathbf{1}$.

### Theorem 2 (Zero-Overlap Graph $G_0$ Barrier & Constructive RLT-1 Collapse)
In $V \times V$ space, every second-order relaxation attempts to certify a positive lower bound on $\sum_{\{u,v\} \subseteq S} O_{uv}$ (or $\sum_{\{u,v\} \subseteq S} W_{uv}$). However, on real decisive `k=20..21` nodes, the zero-overlap graph $G_0 = (V, \{\{u,v\} : O_{uv} = 0\})$ has density **$0.15\text{–}0.32$** (`58–100` zero-overlap neighbors per speed; minimum degree $\delta(G_0) = 13\text{–}41 \gg r-1$).

Constructive symmetric Sinkhorn scaling on the adjacency matrix of $G_0$ builds an explicit symmetric nonnegative RLT-1 matrix $X \in \mathbb{R}_{\ge 0}^{V \times V}$ supported **100% on $O_{uv} = 0$** (`⟨O, X⟩ = 0` identically!) matching uniform fractional cover $x_u = r / |V|$ and row sums $\sum_v X_{uv} = (r-1) x_u$:

| Real Dumped Node (`#0`) | `|U|` | `|V|` | `δ(G_0)` | RLT-1 `X` on `G_0` row err | `max X_uv ≤ x_u` | `⟨O, X⟩` | `λ_min(X - xx^T)` |
|---|---:|---:|---:|---:|---|---:|---:|
| `k20 p=757 wg_r8` | 105 | 282 | 41 | `4.49e-8` | `0.01067 ≤ 0.02837` (**TRUE**) | **`0.0`** | `-0.0293` |
| `k20 p=1031 wg_r8` | 147 | 379 | 19 | `2.52e-7` | `0.01379 ≤ 0.02111` (**TRUE**) | **`0.0`** | `-0.0273` |
| `k21 p=859 wg_r9` | 131 | 332 | 37 | `4.37e-8` | `0.01260 ≤ 0.02711` (**TRUE**) | **`0.0`** | `-0.0345` |
| `k21 p=1193 di_r9` | 188 | 410 | 21 | `2.53e-7` | `0.01599 ≤ 0.02195` (**TRUE**) | **`0.0`** | `-0.0354` |
| `k21 p=1193 wg_r9` | 171 | 415 | 13 | `3.21e-7` | `0.02666 > 0.02169` (near-feas) | **`0.0`** | `-0.0372` |

*(Reproducible standalone verification in `scripts/bench_overlap_direct.py --mode math` achieves `row_err ≤ 5.6e-17` and `maxX ≤ x` across all four primes.)*

The same $G_0$ density simultaneously defeats four other candidate families:
- **Turán / Clique-Cover Partition (`χ(G_τ)`):** Greedy chromatic number of $G_\tau$ is `K = 35–101 ≫ r`, so Turán subtracts zero pairs (`Turan/Y = 1.04–1.26`).
- **Ordered-Path Hunter–Worsley DP (`O(r m^2)`):** Because $G_0$ contains $\sim 10^{11}$ zero-overlap $r$-paths, the longest/max-gain $r$-path achieves zero overlap subtraction.
- **Spectral / Edge-Splitting Bounds on Exact Quadratic Cover Obstruction $Q_y(S) = \|y\|_2^2 - \sum_S l_v(y^2) + 2\sum_{u<v \in S} W_{uv}(y^2) \le \Delta_y(S)^2$:** Even though $Q_y(S) > \Delta_y(S)^2$ holds for 100% of nodes at `lp_oracle`, $\text{rank}(A) \le |U| < |V|/2$ forces $\ge 175$ eigenvalues of $W_2$ to $-l_2$, making both spectral (`lb_spec = -0.45 to -0.83`) and symmetric RLT-1 (`lb_sym = -0.13 to -0.36`) lower bounds violently negative.
- **Combinatorial / Cheap First-Order Duals (`unif`, `invdeg`, `hc30`, `2hop`, `sink25`, `gram_cg8`, `irls3/5`):** All leave `0.5–4.0` dual gap (`hc30` $z \approx 4.0\text{–}4.6$, `sink25` $6.0\text{–}7.0$, `2hop` $6.2\text{–}7.2$, `gram_cg8` $6.6\text{–}7.6$, `irls5` $7.2\text{–}8.1$), making $G_1$ dense (`d = 0.45–1.00`, `0/20` prunes on `k=21`).

---

## 4. Candidate Survey: What Actually Breaks the LP Integrality Gap

### 4.1 Bukszár–Prékopa 2-Tree & Kruskal–Ramsey Diagnostics (Real Nodes)
- **Bukszár–Prékopa 2-Tree (Lemma 4):** Surprisingly tight as a *set-level* upper bound — `max2T/Y = 0.91–0.96` **even with uniform weights `y = 1`**, `0.86–0.91` with cheap `saved` weights, and `0.85–0.89` with `lp_oracle` (strictly `< 1.0` even one level up at `k20 r9`!). However, maximizing $S_1 - \sum_{E} W_e + \sum_{\Delta} W_{tri}$ over $r$-subsets has no cheap convex relaxation due to Theorem 2 ($G_0$).
- **Kruskal–Ramsey Independence-Number Hunter–Worsley (Lemma 5):** Genuinely shaves `3.5%–8.5%` off first-order `FO/Y` (`1.286 → 1.210` unif, `1.076 → 1.043` saved, `1.009 → 0.991` `lp_orac`, pruning `4/4` on `k20 p=757 wg_r8` including $z_{\text{LP}} < 8$ nodes!). Still cannot overcome the `6%–11%` first-order gap of cheap `saved` weights, and exact $\omega(G_{<\tau})$ on `m = 110–160` takes `500–2,800` B&B nodes per threshold.

### 4.2 Discovery: Interior-Point Log-Barrier (`y > 0`) Beats Exact Simplex Vertex (`y_lp`) on `G2` / `MRV2S`

On 20 real dumped nodes per dataset (`explore_interior_and_mrv2star.py`, exact 6-step log-barrier Newton `int6` vs HiGHS simplex vertex `lp_orac` vs solver `saved`):

| Dataset (`N=20`) | Weight | `z_feas` | `FO` prune | `G1` clq prune | `G1` dens | `MRV2S` (`D=2`) prune | Depth-0 `u_kill` |
|---|---|---:|---:|---:|---:|---:|---:|
| `k20 p=757 wg_r8` (`z_LP` med `7.999`) | `saved` | 7.403 | 0/20 | 0/20 | 0.569 | 13/20 | 412/437 |
| | `int6` (`y > 0`) | 7.877 | 3/20 | 12/20 | 0.262 | **20/20** | **169/169** |
| | `lp_orac` (simplex) | 8.009 | 10/20 | 19/20 | 0.160 | **20/20** | 88/88 |
| `k20 p=1031 wg_r8` (`z_LP` med `8.209`) | `saved` | 7.534 | 0/20 | 0/20 | 0.437 | **20/20** | 562/562 |
| | `int6` (`y > 0`) | 8.030 | 14/20 | **20/20** | 0.037 | **20/20** | 38/38 |
| | `lp_orac` (simplex) | 8.205 | 20/20 | 20/20 | 0.000 | 20/20 | 0/0 |
| `k21 p=1193 wg_r9` (`z_LP` med `8.875`, **`0/20 > 9`**) | `saved` | 8.163 | 0/20 | 0/20 | 0.897 | 0/20 | 403/654 |
| | **`int6` (`y > 0`)** | **8.680** | **0/20** | **0/20** | **0.536** | **18/20 (90%!)** | **508/516 (98.4%)** |
| | `lp_orac` (simplex) | 8.865 | 0/20 | 5/20 | 0.440 | 13/20 (65%) | 299/353 (84.7%) |
| `k21 p=859 wg_r9` (`z_LP` med `8.757`, **`0/20 > 9`**) | `saved` | 8.070 | 0/20 | 0/20 | 0.915 | 0/20 | 60/486 |
| | `int6` (`y > 0`) | 8.588 | 0/20 | 0/20 | 0.640 | 0/20 | 164/425 |
| | `lp_orac` (simplex) | 8.730 | 0/20 | 0/20 | 0.627 | 0/20 | 55/353 |

**Why interior-point `y > 0` beats exact simplex `y_lp`:** A simplex basic dual puts `y_t = 0` on slack times, so overlaps on those times contribute `0` to $W_{uv}$. The central-path log-barrier dual keeps $y_t > 0$ strictly everywhere (verified in `bench_overlap_direct.py --mode math`: `100%` support vs `90%` simplex), making the 2-Star graph $G_2$ **3.5× sparser** than under `lp_orac` (`d2 = 0.096` vs `0.338` on `k21 p=1193 wg_r9 #0`) and lowering the required dual accuracy from `g ≤ 0.03` (0.3%, `SPEED_overlap_clique_gonogo.md`) to **`g ≈ 0.20–0.30` (2%–3%)** — achievable **without simplex or Cholesky** by matrix-free `f32` preconditioned Inexact Newton-CG!

---

## 5. Rust Prototype (`ovl_direct.rs`), Parity Gate & Paired Benchmarks

We implemented the full zero-simplex, zero-Cholesky pipeline in Rust (`tools/solver/src/ovl_direct.rs`, later reverted cleanly per gate):
- Matrix-free preconditioned `f32` Inexact Log-Barrier Newton-CG with **both speed-CSR (`A^T x`) and transposed time-CSR (`A w`) 4-way unrolled gather**, IEEE-754 `fast_ln` line search, and mid-iteration early exit.
- Exact `u32` integer quantization $w_t \in \{1,\dots,1024\}$ for **100% exact-integer** Lemma 1 `(E)`-fixing, optional bitset $G_1$ `(lb-1)`-core + Tomita clique (Lemma 2), and incremental Depth-`D` MRV Star-Tree refutation with unconditional depth-0 forbidding (Lemma 3).

### 5.1 Parity Gate Verification (Deliverable 2b — 100% PASS)

Tested with **all code paths active simultaneously** (`LR_OVL2=2, LR_OVL2_OUTER=3, LR_OVL2_CG=5, LR_OVL2_DEPTH=3, LR_OVL2_BUDGET=200, LR_OVL2_CLIQUE=1`) against baseline across BOTH `DI10` and `WG4` (full sorted survivor sets captured via `LR_DUMP_SURV`):

| Instance | Baseline | Status (base/new) | `l1_covers` (base/new) | Sorted survivors | `cover_nodes` (base → new) | `ovl2` calls / prunes (`fo`, `clq`, `D3`) | Depth-0 `ukills` | Result |
|---|---|---|---:|---:|---:|---:|---:|---|
| `k=13 p=179` (`2,2,2` full) | `DI10` | `SURVIVOR/SURVIVOR` | `108,906 / 108,906` | `4 / 4` exact | `2,399,935 → 2,368,791` | `18,979 / 923` (`538, 31, 354`) | `6,379` | **OK** |
| `k=13 p=179` (`2,2,2` full) | `WG4` | `SURVIVOR/SURVIVOR` | `108,906 / 108,906` | `4 / 4` exact | `967,923 → 947,051` | `18,945 / 1,351` (`640, 107, 604`) | `10,793` | **OK** |
| `k=13 p=191` (`2,2,2` full) | `DI10` | `SURVIVOR/SURVIVOR` | `147,100 / 147,100` | `4 / 4` exact | `3,746,346 → 3,695,269` | `26,288 / 1,347` (`734, 72, 541`) | `10,774` | **OK** |
| `k=13 p=191` (`2,2,2` full) | `WG4` | `SURVIVOR/SURVIVOR` | `147,100 / 147,100` | `4 / 4` exact | `1,426,042 → 1,393,867` | `25,902 / 2,053` (`929, 220, 904`) | `17,121` | **OK** |
| `k=13 p=233` (`2,2,2` full) | `DI10` | `SURVIVOR/SURVIVOR` | `6,215 / 6,215` | `4 / 4` exact | `6,253,162 → 5,675,430` | `67,097 / 8,260` (`3,258, 1,021, 3,981`) | `116,293` | **OK** |
| `k=13 p=233` (`2,2,2` full) | `WG4` | `SURVIVOR/SURVIVOR` | `6,215 / 6,215` | `4 / 4` exact | `2,084,503 → 1,815,023` | `64,959 / 13,419` (`4,314, 2,389, 6,716`) | `163,598` | **OK** |
| `k=13 p=257` (`2,2,2` full) | `DI10` | `SURVIVOR/SURVIVOR` | `5,831 / 5,831` | `4 / 4` exact | `12,875,851 → 11,498,034` | `118,772 / 15,494` (`6,367, 2,249, 6,878`) | `254,169` | **OK** |
| `k=13 p=257` (`2,2,2` full) | `WG4` | `SURVIVOR/SURVIVOR` | `5,831 / 5,831` | `4 / 4` exact | `4,122,694 → 3,502,857` | `114,461 / 24,787` (`7,711, 4,097, 12,979`) | `375,862` | **OK** |
| `k=14 p=223` (`2,2,2,2` full) | `DI10` | `SURVIVOR/SURVIVOR` | `226,264 / 226,264` | `16 / 16` exact | `19,224,320 → 16,876,928` | `295,365 / 48,105` (`17,682, 6,800, 23,623`) | `535,162` | **OK** |
| `k=14 p=223` (`2,2,2,2` full) | `WG4` | `SURVIVOR/SURVIVOR` | `226,264 / 226,264` | `16 / 16` exact | `7,184,688 → 6,111,958` | `288,460 / 71,991` (`24,200, 13,846, 33,945`) | `630,230` | **OK** |
| `k=14 p=251` (`2,2,2,2` full) | `DI10` | `SURVIVOR/SURVIVOR` | `40,822 / 40,822` | `16 / 16` exact | `30,139,332 → 21,529,519` | `579,740 / 162,713` (`42,640, 28,902, 91,171`) | `1,997,244` | **OK** |
| `k=14 p=251` (`2,2,2,2` full) | `WG4` | `SURVIVOR/SURVIVOR` | `40,822 / 40,822` | `16 / 16` exact | `10,006,331 → 6,964,536` | `549,762 / 227,239` (`62,420, 49,374, 115,445`) | `1,994,949` | **OK** |
| `k=18 p=463` (`s2, s8`) | `DI10 / WG4` | `EMPTY / EMPTY` | `0 / 0` | `0 / 0` | `23,841→2,402` / `5,660→1,930` | `3,328 / 3,205` combined | `5,774` | **OK** |
| `k=19 p=547` (`d8`) | `DI10 / WG4` | `EMPTY / EMPTY` | `0 / 0` | `0 / 0` | `52,278→45,819` / `10,146→8,174` | `493 / 18` combined | `2,148` | **OK** |
| `k=20 p=757, 1031` (`s61, s94`) | `DI10 / WG4` | `EMPTY / EMPTY` | `0 / 0` | `0 / 0` | `60,165→3,877` / `16,515→1,934` | `3,235 / 3,130` combined | `37,432` | **OK** |
| `k=21 p=859, 1193` (`s85, s70`) | `DI10 / WG4` | `EMPTY / EMPTY` | `0 / 0` | `0 / 0` | `374,849→267,449` / `57,048→38,204` | `3,600 / 307` combined | `29,634` | **OK** |

*(Note: During initial parity testing, the suite caught two genuine integration bugs — `m_al < rem` vs `m_al == 0` when a cover has size strictly `< rem`, and stale `wg_gains_valid` after `ovl2_prune` mutated `forb` inside `WG4` — both were fixed prior to the 100% clean pass above.)*

### 5.2 Paired Alternating 6-Seed Wall-Clock Benchmarks (Deliverable 2c)

Config tested: best speed-accuracy configuration from sweep (`LR_OVL2=2, LR_OVL2_OUTER=4, LR_OVL2_CG=6, LR_OVL2_DEPTH=2, LR_OVL2_CLIQUE=0`; disabling $G_1$ clique was strictly faster and stronger than $G_1$-only, which burned `100–200 µs/node` building the $O(m^2)$ adjacency matrix). Order alternated `(AB, BA, …)` per seed across all 6 heavy seeds:

#### (A) vs `O4 + DI10` (1T CPU)

| Target (6 heavy seeds) | Base time | `+ OVL2` time | Weighted speedup | Unweighted speedup | Nodes (`base → new`, cut) | `calls` / `prunes` (`fo`) | `avg_cg` / `avg_tr` |
|---|---:|---:|---:|---:|---|---:|---:|
| `k=20 p=757` (`r8`) | `594.5 ms` | `606.6 ms` | **`0.98×`** | **`0.98×`** | `119,557 → 36,396` (**3.28×**) | `2,475 / 1,549` (`588`) | `89.2 / 66.5 µs` |
| `k=20 p=1031` (`r8`) | `1,265.7 ms` | `1,402.8 ms` | **`1.01×`** | **`0.90×`** | `130,943 → 5,364` (**24.41×**) | `5,124 / 5,111` (`2,880`) | `194.9 / 27.2 µs` |
| `k=21 p=859` (`r9`) | `4,753.6 ms` | `6,001.6 ms` | **`0.82×`** | **`0.79×`** | `479,633 → 417,423` (1.15×) | `2,709 / 170` (`33`) | `193.5 / 274.9 µs` |
| `k=21 p=1193` (`r9`) | `11,539.3 ms` | `10,669.4 ms` | **`1.06×`** | **`1.08×`** | `649,098 → 363,828` (1.78×) | `5,835 / 1,934` (`84`) | `280.1 / 382.6 µs` |

*(At `DEPTH=3`, `m2_5x8_d3` cuts `k=20 p=757` nodes `39×` and `k=21 p=1193` nodes `5.9×`, but total cost rises to `165–1,150 µs/node` idle, yielding `0.78×–1.35×` on `k=20` and `0.57×–0.85×` on `k=21`.)*

#### (B) vs `O4 + WGAIN4-pattab` (1T CPU, Production NEON Solver)

| Target (6 heavy seeds) | Base time | `+ OVL2` time | Weighted speedup | Unweighted speedup | Nodes (`base → new`, cut) | `calls` / `prunes` (`fo`) | `avg_cg` / `avg_tr` |
|---|---:|---:|---:|---:|---|---:|---:|
| `k=20 p=757` (`r8`) | `93.1 ms` | `279.6 ms` | **`0.34×`** | **`0.33×`** | `28,425 → 5,966` (4.76×) | `2,404 / 1,952` (`1,096`) | `76.5 / 24.5 µs` |
| `k=20 p=1031` (`r8`) | `270.3 ms` | `690.8 ms` | **`0.33×`** | **`0.39×`** | `28,433 → 5,263` (5.40×) | `4,701 / 4,695` (`3,643`) | `117.1 / 11.0 µs` |
| `k=21 p=859` (`r9`) | `407.5 ms` | `1,465.3 ms` | **`0.30×`** | **`0.28×`** | `71,900 → 47,953` (1.50×) | `2,604 / 316` (`58`) | `182.8 / 195.7 µs` |
| `k=21 p=1193` (`r9`) | `1,686.6 ms` | `5,661.1 ms` | **`0.30×`** | **`0.30×`** | `159,426 → 36,021` (4.43×) | `5,763 / 3,153` (`148`) | `360.4 / 491.0 µs` |

#### (C) vs `Metal GPU12` (`LR_GPU=1`, Production Hybrid GPU Solver)

| Target (6 heavy seeds) | Base time | `+ OVL2` time | Weighted speedup | Unweighted speedup | Nodes (`base → new`, cut) | `calls` / `prunes` (`fo`) | Notes |
|---|---:|---:|---:|---:|---|---:|---|
| `k=20 p=757` (`r8`) | `200.0 ms` | `159.0 ms` | `1.50×`\* | `1.26×`\* | `2,986 → 2,620` (1.14×) | `48 / 47` (`29`) | \*Bypassed (`r8` sent to GPU; Metal init jitter on seed 0) |
| `k=20 p=1031` (`r8`) | `267.1 ms` | `237.7 ms` | `1.02×`\* | `1.12×`\* | `5,283 → 5,211` (1.01×) | `38 / 38` (`38`) | \*Bypassed (`r8` sent to GPU; only 38 CPU-stolen calls) |
| `k=21 p=859` (`r9`) | `293.9 ms` | `782.9 ms` | **`0.37×`** | **`0.38×`** | `82,325 → 32,413` (2.54×) | `2,604 / 316` (`58`) | Full `r9` on CPU (`267 µs/call` > GPU subtree) |
| `k=21 p=1193` (`r9`) | `522.9 ms` | `2,891.0 ms` | **`0.20×`** | **`0.18×`** | `180,736 → 35,257` (5.13×) | `5,763 / 3,153` (`148`) | Full `r9` on CPU (`446 µs/call` = 4.9× GPU total) |

*(Note: Even on `m1_d2` — ZERO Newton-CG cost, reusing `WGAIN4`'s already-computed weights — `WG4_CPU` slows down to `0.21×–0.38×`, because scalar `d2` lookahead costs `78–429 µs/node` whereas `WGAIN4-pattab`'s NEON `wgain_delta_r0_pattab` already performs the exact same residual-gain check on every child in `~0.2 µs`!)*

---

## 6. Key Takeaways & Strategic Implications for `k = 20 / 21`

1. **Close the book on standalone CPU second-order cuts at `rem = 8, 9`:** Because `WGAIN4-pattab` (NEON `vtbl`) and `Metal GPU12` already drive decisive-node cost down to **`14–55 µs/node`** (`GPU12`) and **`20–116 µs/node`** (`WG4`), any CPU pruning bound costing `> 20 µs` on `k=20` or `> 40 µs` on `k=21` is structurally slower than simply expanding the MRV children via NEON/GPU `WGAIN4`.
2. **Even for Workstream 2b (`@fast-lp-dual`):** Our Table 1.2 & Section 4.2 measurements establish a sharp quantitative ceiling:
   - On `k=21 p=859` (the **new floor top prime!**), `z_LP - rem ≈ -0.24` (`0/20` nodes have $z_{\text{LP}} > 9$, and even exact LP + $G_1$ / MRV2S prunes **`0/20`**). Any pure LP dual (no matter how fast!) will have **near-zero pruning** at `k=21 p=859 rem=9`.
   - If a future GPU-batched solver ever runs an interior-point dual at `rem = 9` on `k=21 p=1193`, using a **strictly interior log-barrier dual (`y > 0`)** instead of a simplex vertex reduces 2-Star graph density by **3.5×** and beats exact simplex LP (`90%` vs `65%` prune rate).
3. **Where true `≥ 1.4×` wall-clock wins for `k = 20 / 21` actually live:**
   - Lowering $p_{\max}$ further (Workstream 1 prime-power gates + Workstream 3a `wbounds`/`genum` + Workstream 3b tight-lift Lean formalization, since cost scales as $p^{8.5\text{–}10}$), and
   - Faster GPU/SIMD throughput on `WGAIN4-pattab` / `Metal GPU12` (pushing `rem = 9` onto GPU or accelerating NEON/GPU per-node kernel throughput directly).

---

## 7. Reproduction Commands

```bash
# 1. Verify Theorems 1-2, Lemmas 1-5, and interior-point vs simplex sparsity (~1s, standalone):
python3 scripts/bench_overlap_direct.py --mode math

# 2. Reproduce CPU baseline timings (O4+DI10 and O4+WGAIN4-pattab across all 4 primes x 6 heavy seeds):
python3 scripts/bench_overlap_direct.py --mode baselines --bases di10,wg4

# 3. Reproduce Metal GPU12 baseline timings (requires Metal GPU device):
python3 scripts/bench_overlap_direct.py --mode baselines --bases gpu12
```
