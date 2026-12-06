# Overlap clique bound: go/no-go (r29-bench, round 3, 2026-12-06)

**Verdict: NO-GO at current LP speed.** The bound is real and sound, but only with a near-exact LP dual, and that costs 3.4-6.8 ms per node at the decisive level. Today's subtree cost there is 0.45-2.5 ms per node.

## 1. Clique bound with the duals the solver actually has
Near-threshold nodes (|z_LP - rem| < 0.3) were dumped from the real solver: LR_OVL=1 LR_OVLDUMP=1, with LR_DISGREM set to the decisive level.

| dump (30 nodes) | LP alone | exact HiGHS y | solver active-LP y | DI10 repaired y | subgradient y |
|---|---|---|---|---|---|
| k21 p=1193 seed53 rem 9 | 8 | **29** | **29** | 0 | 4 |
| k20 p=727 seed31 rem 8 | 17 | **25** | **25** | 0 | 14 |

- The solver's own active-set LP dual (lp_active.rs, verified) is as good as exact.
- The cheap duals (DUALINH repaired, SG) are useless here. SG wins only where the LP already prunes.

## 2. How exact must y be?
I mixed feasible duals as y = (1-e)·y* + e·y_rep and measured prunes against the dual gap g = z* - Σy/max load:
- g ≈ 0.01 gives 27/30 (k21) and 24/30 (k20).
- g ≈ 0.03-0.04 gives 23 and 22.
- g ≈ 0.07 gives 16 and 20.
- g ≈ 0.15 gives 5 and 13.

**Target: a feasible dual within ~0.03 of z* (≈0.3% relative), costing ≤0.5-1 ms.** For comparison, the DI repaired dual has g = 0.5-0.73 and SG has g ≈ 0.3.

## 3. Cost of a near-exact LP (per node, decisive level, 1 thread)
| solver | k21 rem 9 | k20 rem 8 |
|---|---|---|
| active LP, cold | 6.1 ms (~1570 pivots) | 3.9 ms (1172 pivots) |
| active LP, warm (parent active rows) | 4.9 ms | 3.4 ms (659 pivots) |
| lpw warm tableau from parent | 6.8 ms (~654 pivots) | - |
| lpw cold | 6.4 ms | - |

- Warm starting halves the pivots but not the time. The optimum is a maximally fractional, highly degenerate near-uniform design (x ≈ 0.06 on ~155 columns), so even the parent basis is hundreds of pivots away.
- "A few dual-simplex pivots from the parent basis" therefore does not get near optimal. The distance is hundreds of pivots, not a few.

## 4. Cheaper near-exact duals tried
- **Max-scaling** (y_t /= max load among t's coverers): a fixed point immediately. The repaired dual is already maximal.
- **Exponentiated gradient with a soft-max load:** g goes 0.6 → 0.33 (30 iterations) → 0.25 (100) → 0.21 (300). The clique bound pruned 0/6.
- **Subgradient (round 2):** g ≈ 0.3.
- First-order methods need roughly 1/eps² iterations, and eps ≈ 0.3% is hopeless in under 1 ms.

## 5. What would make it a go
The payoff if an exact dual cost ≤0.5 ms at k21 seed 53: 1069 rem-9 nodes × (0.5 + ~0.1 ms clique) + 3% residual × 2.3 ms ≈ 0.7 s vs 2.2 s, about **3× on heavy subtrees**.

Routes that could get there, none tried yet:
- (a) A faster LP kernel: f32 SIMD dense tableau on the reduced active problem (~190 × 160), or a GPU-batched LP across sibling nodes. The pivot count is fixed, so cost per pivot has to drop ~10×.
- (b) Apply the bound only at heavy nodes, where subtree cost exceeds LP cost. This needs a cheap heaviness predictor, for example the DI-repaired gap together with rem and |U|. At k20 p=727 the average rem-8 subtree (0.45 ms) is far below LP cost, so (b) only pays at k21-scale heavy nodes.
- (c) Combinatorial dual families: y uniform on the "hard core" times, then weights from a symmetric design solved once per orbit. Untested.

Step 3 (in-solver prototype plus paired bench vs DI10) was skipped because the go threshold was not met. The instrumentation (LR_OVL / LR_OVLDUMP / LR_OVLPRUNE) is in r29-bench tools/solver/src/solver.rs.
