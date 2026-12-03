# R24: fast LP cut at the top primes (go/no-go for R23 idea 1)

## Verdict
**GO. It's a real speedup, but about 2x, not the 6x hoped for.** A custom Rust LP bound at nodes with
rem 7..9 (k=19) / 6..8 (k=18), plus LP reduced-cost fixing and a warm start from the parent:
- Search nodes drop **100–350x**.
- CPU time drops **~2.1–2.4x** at k=19 p=821, **~1.9–2.3x** at k=18 p=701, and ~1.7x at p=503/661.
- That's against the same binary with the cut off, both built with target-cpu=native as in tools/solver.
- Cover sets were identical in every test.

LP time is now essentially all of the remaining time, so every further LP speedup passes straight through.

## What it does
- **The bound.** At a node with uncovered times U, allowed classes V and rem speeds left, solve the packing
  dual max Σ_t y_t s.t. Σ_{t∈A_v∩U} y_t ≤ 1 (v∈V), y ≥ 0.
- **The prune.** Any feasible y proves that ≥ Σy more speeds are needed. Prune if Σy > rem.
- **The LP solver.** A dense condensed (Tucker) tableau in f32, run as a primal simplex from the slack basis.
  Every iterate is primal feasible, i.e. a valid y. It exits early as soon as the bound clears rem.
- **Soundness never relies on the tableau.** y is extracted, clamped ≥ 0, its load is recomputed against the
  node's true allowed classes, and it is rescaled by 1/max load. Float error can only lose prunes, never add false ones.
- **LP-RCF.** At unpruned nodes (solved to optimum), forbid class v when Σy + (1 − y(A_v∩U)) > rem.
  Any completion that used v would need more than rem speeds.
- **Warm start (LR_LPWARM=1).** A child reuses the parent's final tableau:
  - covered times get cost 0;
  - nonbasic covered columns are dropped (y_t = 0 w.l.o.g.);
  - constraints of newly forbidden classes become free slacks;
  - dead rows are dropped;
  - then the primal simplex re-optimises.
  This cuts pivots ~46% and CPU ~1.5x on top of the cold LP.
- A per-thread state stack keyed by depth holds the parent states. It is reset before each work item.

## Numbers (box CPU seconds, single thread; baseline = same binary, cut off)
**Soundness vs HiGHS** (exact LP, same formulation), on 6060 dumped k=19 p=821 nodes (845 + 3084 rem-8, 2131 rem-9):
- Our bound was never above HiGHS.
- 0 prunes without a HiGHS proof.
- Prunes: 840/840, 2955/2956 and 957/957 of the HiGHS-prunable nodes.
- Full-solve values match HiGHS to ≤ 5e-6 in f64.

**Per-node LP cost** (cold, early exit, f32, native), rem-8 k=19 nodes:

| Node set | Cost per LP | Pivots | Pruned |
|---|---|---|---|
| r23 set | 1.39 ms | ~233 | 99.4% |
| r24 set | 0.54 ms | ~129 | 95.8% |
| rem-9 | 1.53 ms | — | 44% |

LP medians at rem 9: 8.98 (10%/90%: 8.74 / 9.24).

**Subtree cost, for comparison.** Earlier "32 ms per rem-8 subtree" was wall time under box load (nice'd jobs get ~10% CPU).
In CPU time a rem-8 subtree is ~1–6 ms, rem-9 ~10–16 ms, rem-10 ~80 ms (native build).

**End to end** (LR_SUBTREES mode replays dumped nodes as complete subtrees):

| Set | Baseline | LP cut (best config) | Speedup | Nodes |
|---|---|---|---|---|
| k=19 p=821 rem-10 ×147 | 12.15 s | 5.69 s (7:9, rcf, warm) | 2.13x | 4.95M → 14.7k |
| k=19 p=821 rem-9 ×304 | 3.005 s | 1.233 s (7:9, rcf, warm) | 2.44x | 1.25M → 3.5k |
| k=19 p=821 rem-8 ×3084 | 2.898 s | 2.26 s (7:8, rcf, cold) | 1.28x | 1.24M → 4.9k |
| k=18 p=701 rem-9 ×24 | 3.70 s | 1.58 s (6:9, rcf, warm) | 2.34x | 1.83M → 6.4k |
| k=18 p=701 rem-8 ×236 | 1.79 s | 0.95 s (6:8, rcf, warm) | 1.88x | 882k → 3.0k |
| k=19 p=661 rem-9 ×287 | 0.808 s | 0.467 s | 1.73x | 332k → 1.5k |
| k=19 p=503 rem-9 ×282 | 0.574 s | 0.338 s | 1.70x | 303k → 1.9k |

Real work items start at rem ~13, so the rem-10 row (~2.1x) is the best single estimate for whole top-prime
shards. Applied to the top ~10 primes (≥ half of the k=19 cost), the overall k=19 saving is about **1.5–1.8x**.
It stacks with the floor/Tier-B levers.

**Settings.**
- LP at rem 10 never prunes. Using it only as a warm-start source made things slower (6.31 vs 5.69 s).
- LP at rem 6 adds nothing at k=19, since nothing is left by then.
- RCF matters: without it, rem-9 took 3.62 s vs 1.85 s (cold).

**Cover identity** (LR_PRINT_COVERS hash of sorted covers). Tested with LP at rem ≥ 3 or 4, i.e. called almost
everywhere, with RCF on and off, and with warm on and off:
- n=7 p=211: 273 covers
- n=8 p=307: 48 covers (orderly off) / 6 covers (orderly on)
- n=9 p=251: 13 covers (orderly on), and 117 covers (orderly off, cold LP)
- n=10 p=307: 3 covers

All identical to the baseline. At real size every subtree had 0 covers both ways (skip-tight on).

**Side finding.** A non-native build of the solver is 1.5–1.65x slower (no POPCNT). tools/solver already sets
target-cpu=native in .cargo/config.toml. Keep that for any x86 cluster build.

## How to apply
1. Patch: `R24_lpcut.patch`. It is a diff against my scratch solver (repo solver + R22 RCF + R23 dump
   instrumentation), so apply it by hand to tools/solver.
   - New files: `src/lp.rs` (cold LP; also `R24_lp_cold.rs`) and `src/lpw.rs` (warm LP; also `R24_lpw.rs`).
   - In `cover_dfs`, the LP block goes right after the capacity/RCF loop and before `pick_mrv_time`.
   - Call `lpw_reset()` before each work item's `cover_dfs`.
2. Environment variables:
   - k=19: `LR_LPCUT=7 LR_LPCUT_MAX=9 LR_LPRCF=1 LR_LPWARM=1`
   - k=18: `LR_LPCUT=6 LR_LPCUT_MAX=8 LR_LPRCF=1 LR_LPWARM=1` (rem 9 also ok)
   - Use the cut only at p ≳ 400. At small n/p it is a net loss, though still sound.
3. Benchmark tools in this patch:
   - `LR_SUBTREES=file` replays dumped nodes.
   - `LR_PRINT_COVERS=1` prints sorted covers to stderr.
   - The `LPSTATS` / `LPTIME` lines report LP counts and time.
4. **Lean.** Each LP prune comes with a certificate: a nonnegative y with Σy > rem and y(A_v∩U) ≤ 1 for every allowed v.
   - It can be rationalised by rounding y down and rescaling.
   - It replaces a ~300-node subtree with one linear check.
   - generate_cert would need a cert-emitting mode. That is not done.

## Next ways to make it faster (LP is ~95% of the remaining time)
- **Pivot cost.** A pivot is ~5 µs on a ~250×140 dense f32 tableau (L2-bandwidth bound). Options:
  - revised simplex with sparse LU / Forrest–Tomlin updates;
  - keeping the tableau in L1 by working on a restricted row set and adding violated rows lazily.
  Row filtering by c_v alone was useless.
- **Cold rem-9 solves** (~480 pivots, solved to optimum) are a large share of the remaining pivots. Cheaper crash bases would help.
- Steepest-edge pricing cut pivots 36% but cost more per pivot. Devex didn't help.

## Files on the box (/workspace/lr-ideas/work/r24)
- `notes.md`
- `lpcut/`: standalone LP benchmark on dumps
- `lsolver/`: integrated scratch solver
- `dump_18_821_r{8,9,10}.txt`, `dump_18_{503,661}_r9.txt`
- `highs_ref.py`, `cmp.py`, `sub.sh`, `corr.sh`, `corr2.sh`
- `*.out`: results
