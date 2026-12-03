# R23 — LP bound at the top primes (Track B lead)

## Headline
At real size the fractional set-cover LP over the residual (U, allowed classes) is 1.5–2 units
stronger than cap2. It prunes **every** node at rem<=7 (k=18, p=701) and rem<=8 (k=19, p=821) in our
samples. cap2 prunes almost none of those. The bound is strong enough. What's missing is a fast enough LP.

## Data (node dumps from instrumented solver, LR_SPLIT_DEPTH=4, orderly O4 + LEAF, skip-tight)
| instance | rem | LP median | cap2 median | LP > rem |
|---|---|---|---|---|
| k=18 p=701 | 6 | 7.42 | ~5.9 | 100% |
| k=18 p=701 | 7 | 7.62 | ~6.3 | 100% |
| k=18 p=701 | 8 | 7.84 | ~6.6 | 10% |
| k=18 p=701 | 9 | 8.07 | — | 0% |
| k=19 p=821 | 7 | 8.11 | ~6.6 | 100% |
| k=19 p=821 | 8 | 8.29 | ~6.7 | 100% |

Subtree node counts (Python DFS replicating MRV + cap1 + cap2 + look-ahead, vs the same with LP + LP-RCF added):
- k=18 rem-7 subtrees: 3989 -> 15 nodes (266x)
- k=18 rem-6: 435 -> 40 (10.9x)
- k=18 rem-8 subtrees, LP at rem>=7: 26985 -> 92 nodes (293x), 92 LPs (11.5 per rem-8 node)
- Root-only LP + reduced-cost knapsack carried down the subtree: rem-8 3.33x (one LP); rem-9 **1.01x** (no gain)
- No cover was lost in any run (no soundness change; the LP is a valid relaxation).

## Cost (this is the blocker)
Rust baseline per subtree (box load ~10-12): k=18 rem-7 ~5.9 ms, rem-8 ~112 ms; k=19 rem-8 ~32 ms, rem-9 ~670 ms.
HiGHS 1.16, 1 thread, presolve off, k=19 rem-8 (|U|~135, |V|~260): dual simplex median 86 ms, ~284 iterations;
IPM 97 ms; PDLP 600 ms; warm-started child 205 iterations / 94 ms (hot start did not help).
=> A cold HiGHS LP per node costs **more** than the subtree it would kill. Net loss as is.

## What would make it pay (instructions)
1. **Custom LP in Rust, inside lr-solver.** Use a dense bounded dual simplex on the covering LP
   min Σx_v s.t. Σ_{v covers t} x_v >= 1 (t∈U), 0<=x<=1. Work with the dual: max Σy_t s.t. y(A_v∩U) <= 1.
   The matrix is 0/1, about 135×260, with m = ⌊(p−1)/(n+1)⌋ nonzeros per column. Keep it as bitsets and
   price columns by popcount-weighted sums.
   - Warm start: a child differs from its parent by one forced class (rows removed) or one forbidden class
     (column removed). The parent's dual y stays dual-feasible after removing rows, so primal-simplex
     re-optimisation on the dual problem should take tens of pivots, not hundreds.
   - Early exit: as soon as any dual-feasible y has Σy > rem + 1e-9, prune. You do not need the optimum.
     Ascent from the parent's y usually crosses rem fast.
   - Target: <=5 ms per LP at k=19. Do not call it at every node below rem 8; ~12 LPs per subtree × 5 ms
     would eat the gain. Place it so that **LP calls per pruned subtree × LP cost < subtree cost**. From the data: k=19 call it
     at rem=8 only (100% prune, 1 call each). Expected gain is then ~32/5 ≈ 6x on the rem-8 layer.
     The rem-8 layer dominates k=19 work (REMHIST rem 4..13 = 567, 504801, 623471, 36555, 1870, 89, ...).
     For k=18, call at rem=7 (100% prune; ~5.9 ms subtree), so the LP needs <~1 ms to win there.
   - Validation step before writing simplex: dump 1000 rem-8 nodes (dsolver with LR_DUMP_REM=8) and time
     an early-exit dual ascent in Rust. If Σy>rem is reached in <5 ms on >95% of them, go ahead.
2. **LP-RCF:** with the LP dual y, fix class v off whenever LP + rc_v > rem. This is the same rule as
   R22's RCF but uses the LP y instead of 1/max c_v. It accounts for most of the gap between "LP prunes
   at rem<=7" and "LP at rem>=7 cuts rem-8 subtrees 293x".
3. **Lean side:** each prune comes with a rational certificate y (Σy > rem, y(A_v∩U)<=1 for all allowed v).
   Checking it is a linear scan, far easier than replaying a subtree. A cert-emitting mode would also
   shrink the proof object.

## Verdict
Promising, and the strongest bound found so far, but **unproven in wall time**. Off-the-shelf LP is
~3x too slow. A custom early-exit warm dual ascent is the one experiment worth doing next (a day of
work; the validation step in 1 decides it).
Scripts: box /workspace/lr-ideas/work/r23/{lpreal.py,lpz.py,lpfast*.py,warm.py,lproot.py}, dumps dump_*.txt,
instrumented solver r23/dsolver (env LR_DUMP_REM / LR_DUMP_MOD).
