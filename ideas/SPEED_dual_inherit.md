# SPEED: inherited LP dual + dual fixing (LR_DUALINH), with the optional Lagrangian subgradient extension (LR_DISG)

Status: prototyped on a box snapshot of `tools/solver` (Mac HEAD 3f59557 plus the dirty tree as of 12-05). Measured on Knuth-descent sampled subtrees at k=20 and k=21 top primes. **Not in the repo. Nothing on the Mac was changed.**
Reference patch: `r29_solver_v2.patch` next to this file. Apply it with `patch -p1` inside `tools/solver`. It is env-gated, so all defaults are unchanged.

## 1. Result in one line
`LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 LR_DUALINH=10` is **3.7× (k20 p=347) → 8.6× (k20 p=1031)** and **5.3× → 12.6× (k21)** faster than O4 alone, with 11–104× fewer nodes.
- It beats every existing lever combination: WGAIN/HW/BRANCH/CLIQUE ≤1×, LP stack ≤2.1×.
- The gain grows with p, because it removes one full branching level and the branching factor is ~p/40–p/50.

| n | p | DI10 time speedup vs O4 | node reduction |
|---|---|---|---|
| 19 | 347 | 3.67 | 11.1 |
| 19 | 521 | 4.47 | 18.0 |
| 19 | 727 | 6.50 | 29.1 |
| 19 | 757 (ℓ=140) | 6.9 | 30.7 |
| 19 | 887 | 7.42 | 33.2 |
| 19 | 1031 | 8.57 | ~30 |
| 20 | 401 | 5.34 | 16.3 |
| 20 | 601 | 9.01 | 29.6 |
| 20 | 827 | 12.64 | 49.5 |
| 20 | 859 (ℓ=147) | 11.1 | 42.3 |
| 20 | 1009 | 8.79 | 51.7 |
| 20 | 1193 | 12.02 | 103.7 |

R = 10 was best. DI9 cuts more nodes but is slower above p≈600; DI11 is slower everywhere.

## 2. The math (why it is sound)
At a node: the set of uncovered times is U, the allowed speeds are V' = allowed ∖ forb, and rem speeds remain to be chosen. Let A_v ⊆ U be the times speed v covers.

**Weak duality (the prune).** Take any y ∈ ℝ^U, y ≥ 0, with load_v(y) := Σ_{t ∈ A_v ∩ U} y_t ≤ 1 for all v ∈ V' (a feasible solution of the packing dual of the fractional cover LP). If Σ_t y_t > rem, then no rem speeds from V' cover U.
- Proof: if S covers U with |S| ≤ rem, then Σ_t y_t ≤ Σ_t y_t·|{v ∈ S : t ∈ A_v}| = Σ_{v ∈ S} load_v ≤ |S| ≤ rem.

**Inheritance (why it is cheap).** Going from a node to a child:
- U only shrinks (the chosen speed's times are removed), and V' only shrinks (forb grows).
- So the parent's y, restricted to the child's U, is still dual-feasible.
- Its value drops by exactly load_{v_chosen} ≤ 1, while rem drops by 1. So Σy − rem never decreases along a path.
- The LP is solved once, at a rem = R node. Its whole subtree reuses the dual.

**Greedy repair (makes it tighter).** For an uncovered time t, raise y_t by min_{v ∈ V', t ∈ A_v} (1 − load_v). This keeps feasibility. A time with no allowed coverer means the node is infeasible: prune.

**Dual fixing (reduced-cost fixing).** For v ∈ V', choosing v leaves Σy − load_v of dual value for rem − 1 speeds. If load_v < Σy − (rem − 1), forbid v (add it to forb), then re-repair. Up to 4 rounds.

**Optional Lagrangian extension (LR_DISG).** For **any** y ≥ 0, feasible or not: a cover by ≤ rem speeds from V' implies Σ_t y_t ≤ top_rem{load_v(y) : v ∈ V'}. Same proof, with |S| ≤ rem replaced by "sum of the rem largest loads".
- So y never needs to be feasible, and it can be improved by subgradient steps.
- The capacity bound A is the case y ≡ 1. The LP dual bound is the case load ≤ 1.
- The best y equals the LP value (the subproblem "pick rem speeds" is integral), so this never beats z*. It only gets near z* without a simplex.

**Certificates.** Every prune is a checkable inequality given y. With y stored as rationals, or rounded down with a margin, a checker recomputes Σy and the loads exactly. So this lever is **certificate-compatible** (it fits the "LRC1 prune node with witness" idea), unlike orderly O4. In the search, prune margins are 1e-6 (repair) and 1e-7·(1+Σy) (SG). The fast SG recomputes loads exactly from y every iteration, so there is no drift.

## 3. Implementation (what the patch does; reimplement from this if preferred)
Everything lives in `src/solver.rs` (search for `r29 inherited-dual`) plus env parsing in `src/main.rs`.

**State.** Thread-local `R29Dual`, indexed by DFS depth (≤ 31), with DS = 641 slots per depth:
- `y[depth][t]`, `load[depth][v]`, `tight[depth][t]` (the coverer that made y_t tight, u16::MAX if none);
- `ub[depth]` (U as bitset words), `sum[depth]`, `valid[depth]`;
- an `LpScratch`;
- counters.

**Hook points in `cover_dfs_fast`:**
1. **For rem < R:** call `r29_dual_node` right after `uncov` is computed, **before** the capacity/B computation. It prunes before the expensive cv[] pass and can grow `forb` before branching.
2. **For rem == R:** call it **after** the capacity/B block passes (needs `have_cap`), so the LP only runs on nodes the cheap bounds didn't kill.

**`r29_dual_node(ct, allowed_full, rem, depth, uncov, &mut forb, cv, acc, R)`:**
- **rem == R:**
  - Build columns for v ∈ allowed ∖ forb with cv[v] > 0, restricted to U.
  - Call `lp::lp_bound(cols, nu, rem, early=false, 100000, scratch)`. If it prunes, return true.
  - Otherwise set y from `scratch.y`, compute load, run a greedy raise over all t, test Σy > rem, run fixing, then store state (`valid[depth]=true`).
- **rem < R and valid[depth−1]:**
  - Copy the parent's y, load and tight (memcpy, 3 × 641).
  - For t ∈ parent_U ∖ U, set y_t = 0 and subtract it from the loads of its coverers (`ct.coverers[t]`).
  - Test Σy > rem (the "inherited prune").
  - **Lazy repair:** only for t ∈ U whose `tight[t]` is now forbidden or has load < 1 − 1e-9, call `r29_raise`. Prune as soon as Σy > rem.
  - Run `r29_fix`, then store state.
- **`r29_raise(t)`:** scan `ct.coverers[t]` for non-forbidden v and take the minimum slack 1 − load_v (+ argmin). If none, return +∞ (prune). Otherwise add it to y_t and to all coverers' loads (forbidden ones too; harmless, since they are excluded from V').
- **`r29_fix`** (LR_DIFIX=1, default):
  - threshold = Σy − (rem − 1);
  - forbid every v ∈ V' with load_v < threshold;
  - re-raise times whose tight coverer got forbidden;
  - iterate ≤ 4 rounds; any raise pushing Σy > rem prunes.
  - LR_DIFIX=2 (top-load weighted test) was no better.

**Cost.** ~9 µs per node at p=1031 (n=19). The first version, a full repair at every node (~42 µs/node), gave no time gain. Lazy repair plus fixing plus doing the dual check before cv[] is what made it pay.

**Optional SG (LR_DISG=K, LR_SGIMPL=2, LR_SGBETA=700, LR_SGDELTA=3, LR_DISGREM=8 for k20 / 9 for k21).** `r29_sg_fast`, at rem == LR_DISGREM after repair and fixing fail:
- Build a per-speed CSR of local time indices (speeds that hit U only).
- Start from the inherited repaired y.
- Up to K times:
  - loads by gather, with **4 independent accumulators**: a single-accumulator FP chain is latency-bound at ~8 µs/iteration, 4 accumulators bring it to ~4.8 µs;
  - pick the top-rem loads; f = top_rem − Σy; prune if f < −1e-7(1+Σy);
  - g_t = (#top-rem speeds covering t) − 1; deflect d = g + β·d_prev (zeroed where y_t = 0 and d > 0);
  - y ← max(0, y − α·d) with Polyak α = (f + δ·rem)/‖d‖².
- **Measured:** it kills 100% of rem-8 nodes at k20 p=1031 (LP: 99.9%) in ~23 iterations, versus 3.6 ms for a cold LP. **Net time vs DI10 is only 0.98–1.24×** (see BENCH file §8), so it is **not recommended** except as a building block.

## 4. Env summary
| var | default | meaning |
|---|---|---|
| LR_DUALINH=R | off | solve LP at rem==R, inherit/repair/fix below. **Use 10** for k20/k21 |
| LR_DIFIX | 1 | 0 = no fixing; 2 = top-load weighted test (no gain) |
| LR_DISG=K | 0 | Lagrangian subgradient bound, ≤ K iterations (needs LR_SGIMPL=2 for the fast version) |
| LR_DISGREM / LR_SGMINREM | 8 / 0 | SG level (or band [min, max]) |
| LR_SGBETA, LR_SGDELTA | 0, 20 | deflection ×1e-3, Polyak overshoot ×1e-3·rem; tuned 700 / 3 |
| LR_SGGATE, LR_SGSIB | 0 | MRV-width gate, sibling warm start (both ~no effect) |
| LR_DIDIAG=r (+LR_DIPRUNE=1, LR_DIDUMP=1) | off | diagnostics: print repaired S vs LP z* at rem r (or prune by exact LP, or dump borderline instances) |

## 5. How to validate after porting into the real tree
1. **Equivalence on full small solves:** pick (n, p) where a full O4 solve finishes in minutes, e.g. n=13/14 at their list primes. Run with and without `LR_DUALINH=10` (both with O4). Statuses and survivor sets must match. (I only validated on sampled subtrees at n=19/20, all EMPTY in both. I did not run a full-prime A/B.)
2. **Sampled subtrees at top primes**, using the box sampler `LR_SAMPLE=seed:9` (in the patch):

   ```
   LR_SPLIT_DEPTH=2 LR_SAMPLE=94:9 LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_WSHIFT=1 [LR_DUALINH=10] lr-solver solve 19 1031 2,2,2,2,2 --threads 1
   ```

   Expect EMPTY in both, with cover nodes 33,774 under DI10 and roughly 30× more without it.
3. **For certificates:** emit y per pruned node, rounded down to a rational with denominator 2^20. The checker verifies y ≥ 0, load_v ≤ 1 for all allowed v, and Σy > rem exactly. For fixing, verify load_v < Σy − (rem − 1) for each forbidden v.

## 6. What it does NOT fix (where to look next)
- **Above the "LP frontier" no LP-based method can prune.** That is rem 9 at k20 p=1031 (z* − rem ≈ −0.46) and rem 10 at k21 p=1193.
- **The time-dominant (heavy-tail) subtrees sit exactly on the frontier.** 97–100% of their decisive-level nodes have z* ∈ (rem − 0.25, rem + 0.1]. The LP there is a maximally fractional uniform design: ~155 columns, all ≈ 0.06. Rank-1 CG cuts from LP duals add nothing beyond ⌈z*⌉.
- **The real gap is second-order.** The best integer 9-set union is ~160–169 of ~190 times, while Σ of the top-9 sizes is ~240. Overlap waste is ~75 points, and degree-3 Bonferroni, S1 − S2 + S3 ≈ 160–166, tracks the true union well.
- **The next lever is therefore a cheap second-order (pairwise-overlap) bound**, e.g. an upper bound on max over rem-subsets of S1 − S2 + S3 via a Lagrangian/QP relaxation. A bound only **0.25 stronger than the LP** at that level would kill ~100% of those nodes. See BENCH_stacked_k20_k21.md §8d.
