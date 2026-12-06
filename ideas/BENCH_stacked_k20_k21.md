# BENCH: stacked solver levers at k=20 (n=19) / k=21 (n=20): real top-prime cost, the new plan, and why the cost is where it is

r29 bench, run on the box (shared 8 cores, ≤4 threads), 2026-12-05/06 (Asia/Taipei). Metal GPU was **not** measured (no Metal on the box).
Companion: `SPEED_dual_inherit.md` (the new LR_DUALINH lever) and `r29_solver_v2.patch` (all env-gated instrumentation and levers).

## Reproduce
1. **Solver.** Copy `tools/solver` at 3f59557 + the 12-05 dirty tree, then `patch -p1 < r29_solver_v2.patch`. Build with `cargo build --release` (target-cpu=native via `.cargo/config.toml`; a recent rustup stable; the box's rustc 1.85 lacked `is_multiple_of`).
2. **Knuth anchor** (ORD4 node counts per prime, 30k probes). For every prime p in the list:

   ```
   LR_ORDERLY=4 lr-solver knuth <n> <p> 30000 4 <seed>
   ```

   That's ~358 primes for n=19 (23..1039) and n=20 (23..1217) in total, minutes each at the top.
3. **Paired sampled subtrees.** `LR_SPLIT_DEPTH=2 LR_SAMPLE=<seed>:<D> <config env> lr-solver solve <n> <p> 2,2,2,2,2 --threads 1 --max-survivors 1000000000 --timeout-ms 600000`.
   - The sampler takes a uniform random child at each level down to depth D (9 or 10), runs the full subtree there, and prints `SAMPLE seed= weight=` (weight = Π branching factors, so weight × subtree is unbiased).
   - Run every config on the same seeds. Per-lever speedup = Σ weight·t(O4) / Σ weight·t(cfg), with a seed bootstrap for the CI.
   - Scripts (box: `/workspace/lr-ideas/work/r29-bench/scripts/`):
     - `bench.py`: configs and runner;
     - `main_run.py`: phase 1, 47 seeds × 10 primes;
     - `dualbench.py`: DI;
     - `floor2.py`: odd levels;
     - `sgbench.py`: SG;
     - `final.py`, `extrap.py`: analysis.
4. **Configs:**
   - O4 = `LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_WSHIFT=1`;
   - LP = `LR_LPCUT=8 LR_LPCUT_MAX=10 LR_LPRCF=1 LR_LPWARM=1 LR_LPACTIVE=1`;
   - ALL = O4 + `LR_WGAIN=1 LR_HW=2 LR_BRANCH=4 LR_CLIQUE=2` + LP;
   - DI10 = O4 + `LR_DUALINH=10`.
5. **Cost.** cost(p) = KnuthORD4(p) × s4(p) / speedup(cfg, p), where s4 = measured O4 search seconds per node, interpolated in log-log (∝ p^1.1 below 347). Sum over the list.
6. **Diagnostics:**
   - `LR_PROF=K LR_PROF_SUMMARY=f`: per-rem nodes and prunes;
   - `LR_DIDIAG=r`: repaired dual S vs LP z* at rem r;
   - `LR_DIDUMP=1`: dump borderline instances;
   - `scripts/cutlab.py`: LP/IP/CG analysis.

---

Box run, 2026-12-06 (Asia/Taipei). At most 4 threads on a shared 8-core box (load 7–12), so wall times are noisy. Paired ratios hold up.
Metal GPU isn't available on the box, so the GPU lever is **not measured**.

## TL;DR
1. **The existing levers give almost nothing.**
   - WGAIN, HW, BRANCH and CLIQUE are ≤1× vs O4 at every top prime: WG1 halves nodes but costs 3–4× per node.
   - The LP stack (O4+LP / ALL) gives 0.5–2.1×. It cuts nodes 700–2000×, but the LP time eats the gain.
   - Best existing ≈ 1.2–1.6× over O4 across lists.
2. **New lever, LR_DUALINH=10 (inherited LP dual + dual fixing).** I designed and implemented it on the box snapshot this round.
   - Time speedup vs O4: **3.7× (k20, p=347) → 8.6× (k20, p=1031)**, and **5.3× → 12.6× for k21**. Node cuts are 11–100×.
   - The speedup grows with p.
   - Confirmed at the new floor-schedule tops at their odd levels: k20 p=757 ℓ=140: 6.9×; k21 p=859 ℓ=147: 11.1×.
3. **Σp⁶ is the wrong cost model.**
   - Measured local exponents of Knuth ORD4 node counts are **7.6–9.0**. Seconds per O4 node add **~p^1.1**.
   - So O4 cost ~ **p^8.5–9.9**, and with DI10 ~ **p^7.7–9**.
   - The top 10% of a list's primes carry 50–65% of its cost.
   - Moving the top of a list is worth more than Σp⁶ says. The floor schedules are **14× (k20) / 31× (k21)** cheaper than the 347/401 lists, versus 8.2× / 9.2× under Σp⁶.
4. **New-plan cost (search-only O4+DI10, box-core-h):**
   - k20 new floor [29..757]: **2.1e7**. k21 new floor [29..859]: **2.4e8**.
   - Band ±3× (see §6). That is **17× / 34×** below the old model on the same lists.
5. **New hazard in the floor plan: odd-level lifts are very expensive at small primes.**
   - At ℓ=140, a k20 p=211 sample costs **2900×** its ℓ=32 cost (183 s vs 0.064 s). The final ×7 lift does 2.2e10 lift prunes for 1911 level-1 covers.
   - k21 p=233 at ℓ=147 is ≥1000× (timed out).
   - At the tops (757/859) the odd level costs nothing (1.00–1.01×).
   - The r29-floor note says "larger ℓ… negligible". That holds only where level-1 covers are rare, so **a fast ×c lift (SAT/DFS) is a hard prerequisite** for using 140/147 below p≈300.
6. **Why the cost is where it is.**
   - Cost ≈ (branching ≈ p/20 … p/40)^L, where L is the number of levels above the first rem at which a bound fires.
   - At p=1031, O4's capacity/B bounds first fire at rem 6. The LP bound fires at rem 8 (z* − rem = +0.56 there, +1.3 at rem 7). The LP is infeasible-to-prune at rem 9 (z* − rem ≈ −0.46).
   - Every level a bound moves up removes one branching factor (20–50× nodes). DI10 moved the effective frontier up by about one level, cheaply.
   - The next level is measured: at surviving rem-8 nodes the LP prunes 99.9%. My cheap repaired dual is only 0.8 short.

## 0. Round-2 addendum (09:30–10:15 Asia/Taipei, after the restart; details in §8)
- **Lagrangian subgradient bound.** Prune when Σy > top_rem(load(y)). Valid for any y ≥ 0, so it is cert-friendly. It closes the rem-8 gap at k20 p=1031: 100% of rem-8 nodes pruned, 17.6× fewer nodes.
- **But net time vs DI10 is only 0.98–1.24×** across 4 primes, so the §5 cost table stands. A latency fix (4 accumulators) took it from 8 to 4.8 µs per iteration; it still costs about what it saves.
- **Root cause.** The heavy-tail subtrees that dominate time sit on a razor-thin LP margin: 97–100% of decisive-level nodes have z* ∈ (rem − 0.25, rem + 0.1]. Their LP optimum is maximally fractional, and rank-1 CG cuts from LP duals add nothing.
- **The integer gap is big and second-order.** 9 sets cover only ~85% of U; overlap waste is ~75 points; degree-3 Bonferroni tracks it.
- **Next lever:** a cheap pairwise-overlap (Bonferroni) bound. A gain of just 0.25 over the LP would kill ~100% of the rem-9 nodes in the heavy k21 subtrees.

## 1. Method
- **Solver.** Snapshot of Mac HEAD 3f59557 plus the dirty tree, built natively on the box (rustup stable, target-cpu=native). Patches (`r29_solver.patch`, all opt-in by env):
  - `LR_SAMPLE=seed:D`: Knuth-descent sampler. It descends to depth D by a uniform random child and runs the full subtree there. It prints `weight` = Π branching, so weight × subtree is an unbiased estimate of the tree. No O4 cuts on the descent; an O3 prefix check marks orderly-cut prefixes.
  - `LR_PROF*`: per-rem profiler.
  - `LR_DUALINH`, `LR_DIFIX`: the new lever.
  - `LR_DIDIAG`, `LR_DIPRUNE`: diagnostics.
- **Paired samples.** For each (n, p, seed), every config runs on the same subtree, single-thread. Speedup = Σ weight·t(O4) / Σ weight·t(cfg), with a seed-bootstrap 90% CI.
  - Phase 1: 47 seeds × 10 primes × 7 configs at D=9/10.
  - DI phase: 12–24 nonzero seeds per prime.
  - Floor phase: 8–16 seeds at 4 primes.
- **Absolute cost is Knuth-anchored.** Per-sample O4 estimates are heavy-tailed (0.06–1.3× Knuth).
  - cost(p) = KnuthORD4_nodes(p) × s4(p) / speedup(cfg, p).
  - Knuth comes from 30k probes at every prime (`runs/knuth_allprimes.txt`, 358 primes). It agrees with 100k-probe runs within ~10%.
  - s4 = measured O4 seconds per node (search time), interpolated in log-log and extrapolated as p^1.1 below 347.
  - speedup(p) is interpolated; below the lowest measured prime it is extrapolated down and clamped at ≥1.
  - Script: `scripts/extrap.py` → `runs/extrap.json`.

## 2. Per-lever speedups (time, vs O4; bootstrap 90% CI)
| n | p | s/O4-node | WG1 | +HW2 | +BR4 | +CL2 | O4+LP | ALL | **O4+DI10** |
|---|---|---|---|---|---|---|---|---|---|
| 19 | 347 | 8.2e-07 | 0.69 | 0.61 | 0.73 | 0.65 | 0.64 | 0.48 | **3.67** |
| 19 | 521 | 1.15e-06 | 0.50 | 0.79 | 0.90 | 0.74 | 1.06 | 0.85 | **4.47** |
| 19 | 727 | 1.94e-06 | 0.68 | 0.82 | 1.03 | 0.91 | 1.77 [1.29–2.09] | 1.74 | **6.50** |
| 19 | 757 (ℓ=140) | — | | | | | | | **6.9** (3 nonzero samples) |
| 19 | 887 | 2.33e-06 | 0.49 | 0.88 | 0.98 | 0.92 | 1.10 | 0.99 | **7.42** |
| 19 | 1031 | 2.62e-06 | 0.64 | 0.92 | 1.01 | 0.87 | 0.57 | 0.54 | **8.57** |
| 20 | 401 | 1.12e-06 | 0.63 | 1.06 | 0.84 | 0.95 | 0.65 | 0.62 | **5.34** |
| 20 | 601 | 1.39e-06 | 0.46 | 0.58 | 0.92 | 0.81 | 1.96 [1.76–2.38] | 2.14 | **9.01** |
| 20 | 827 | 2.14e-06 | 0.66 | 0.80 | 0.81 | 0.80 | 1.51 | 1.53 | **12.64** |
| 20 | 859 (ℓ=147) | — | | | | | | | **11.1** (8 nonzero) |
| 20 | 1009 | 2.21e-06 | 0.56 | 0.74 | 0.80 | 0.72 | 1.73 | 1.95 | **8.79** |
| 20 | 1193 | 3.24e-06 | 0.56 | 0.72 | 0.88 | 0.83 | 1.21 | 1.18 | **12.02** |

Notes:
- DI10's node reduction vs O4 is 11× (347) → 104× (k21, 1193). DI9 cuts more nodes but is slower above ~600; DI11 is slower everywhere.
- No-orderly baseline ("cert mode") is ~10–12× more nodes than O4.
- O4's measured seconds per node are ~3× below the old plan.py c(p)·1.45.

## 3. Where the cost is and why
Per-rem profile, O4 at k20 p=1031 (prof/, 23 samples), averaged per rem-8 subtree:

| rem | nodes | fate |
|---|---|---|
| 8 | 710 | all branch, ~24 children |
| 7 | 17k | ~all branch, ~19 children |
| 6 | 325k | 86% pruned by the capacity bound (A) at need/tot 1.0–1.1; 13% by the B bound |
| 5 | — | all pruned by A |

- **The cost is breadth at rem 6–7, not depth.** Nothing fires above rem 6. The capacity and B bounds are 10–25% weaker than the packing LP: at rem 7, need/tot is 0.85–1.0 while LP z* − rem = +1.3.
- **The integrality gap is the reason.** Each A_v has density 2/(n+1), so the fractional covering number is ≈ (n+1)/2 ≈ 10, against n=19 integral sets.
  - Fractional bounds (capacity, B, LP) can only fire once the remaining fractional need exceeds rem. For the LP that happens at rem 8; for the cheap bounds at rem 6.
  - The LP is uniformly slack at rem 9 (z* − rem median −0.46, never > 0 in 34 nodes). No LP-only method can prune above rem 8.
- **The survivors are generic, with nothing special to exploit.**
  - The height of surviving tuples matches random tuples, so they aren't small-integer shadows.
  - Iterated unit deletion and domination kill ~0%.
  - Branching at rem 7–8 is ~p/50 children after orderly, which is why nodes go up by a factor of ~p per free level.
- **Cost-model consequence.** nodes ≈ c·(p/50)^L·(orderly factor), where L ≈ 8–9 levels lie between the orderly root and the first firing bound. That is exactly the measured Knuth exponent (7.6–9.0). **Σp⁶ implicitly assumes L=6.** It is right only if bounds fire ~2–3 levels higher than they do.
  - The exponent falls slightly at the top (n=19: 8.4 → 7.6 above p=700). My guess, untested, is that the bounds bite a little earlier at large p.
  - Per-node cost adds p^1.1 (bitset length ∝ p).

### 3a. The new idea that killed one level: inherited LP dual (DUALINH)
- **Weak duality is enough to prune.** Let y ≥ 0 be any assignment with Σ_{t ∈ A_v} y_t ≤ 1 for every allowed v (a feasible solution of the packing dual). Then Σ y > rem proves that no rem allowed sets cover U.
- **Inheritance keeps y feasible for free.** Moving down the tree only shrinks U (times get covered) and shrinks the allowed set. So a dual solved once at a rem-10 node stays feasible, restricted to U, for its whole ~10⁵-node subtree.
- **Lazy greedy repair.** Raise y_t to the minimum slack over its allowed coverers. Re-raise only times whose tight coverer was forbidden or covered. Cost is ~9 µs/node at p=1031.
- **Dual fixing.** Forbid an allowed v whose load (Σ_{t ∈ A_v ∩ U} y_t) is below Σy − (rem − 1): choosing it can't reach the bound. Then re-repair, up to 4 rounds. A time with zero allowed coverers prunes.
- **Soundness.** Every prune is a weak-duality certificate. Every fix is reduced-cost fixing on a feasible dual. Both are rational-checkable if y is rounded down, so it is cert-compatible in principle, unlike O4. Tested on sampled subtrees only; all samples agree with O4 (EMPTY).
- **Result.** One LP per rem-10 root (the old LP stack solved LPs at every node). Nodes /11–104, time /3.7–12.6.

### 3b. What would kill the next level (measured, not implemented)
At DI10's surviving nodes (k20 p=1031, seed 94, D=9; `LR_DIDIAG`):

| rem | nodes | repaired S − rem | LP z* − rem | frac z* > rem |
|---|---|---|---|---|
| 9 | 34 | −1.10 | −0.46 | 0% |
| 8 | 1074 | −0.49 | **+0.33** | **99.9%** |

- **Exact LP at rem 8 (`LR_DIPRUNE=1 LR_DIDIAG=8`).** It prunes 1073 of 1075 rem-8 nodes, cutting cover nodes 33,774 → 1,147 (29×).
  - But a cold LP is ~3.6 ms/node, so time goes 0.29 s → 4.2 s.
  - Breaking even needs a rem-8 dual within 0.8 of optimal at ≤ ~250 µs (one rem-8 node replaces ~27 rem-7 nodes at ~9 µs).
- **Concrete next step: a warm-started dual simplex from the parent's (rem-9) basis.** A child differs from its parent by deleting the rows of A_v for one chosen v and fixing one column. The parent's optimal dual stays feasible, and a few dual pivots restore optimality.
  - This is expected to be 10–50× cheaper than cold. lpw.rs already has warm-start plumbing.
  - Expected gain: another ~1 level, i.e. ~10–25× on time at the top primes (n.b. the gain grows with p, like DI10's).
- **Above rem 8, LP-based bounds are provably useless** (z* < rem at rem 9). Killing rem-9 nodes needs integrality: cuts that use the cyclic-translate structure of the covers.
  - The A_v are dilates v·W of one window in Z_p*/±1, so a cover is a set of dilates covering U ⊂ Z_p*/±1. Cuts can come from subgroup/coset counting: sum over a coset H of how many dilates can hit it, which is a lattice-point count. Pick the rank-1 CG cuts on the densest cosets.
  - That is a research item. A ~0.5 strengthening at rem 9 would be worth one more level (~20–50×).

## 4. Floor schedule at the new levels (ℓ=140 k20, ℓ=147 k21)
The solver accepts `2,2,5,7` (ℓ=140) and `3,7,7` (ℓ=147) directly.

| n | p | level | samples (nonzero) | DI10 vs O4 | odd-level vs ℓ=32 time |
|---|---|---|---|---|---|
| 19 | 757 | 140 | 16 (3) | 6.9× | **1.01×** |
| 20 | 859 | 147 | 16 (8) | 11.1× | **1.005×** |
| 19 | 211 | 140 | 12 (3; 2 timeouts) | ~1× (lift-bound) | single paired sample: **2900×** (ℓ=32: 0.064 s; ℓ=20: 0.86 s; ℓ=140: 183 s) |
| 20 | 233 | 147 | 8 (1) | — | **≥1000×** (TIMEOUT at 300 s, with only 3370 of 21036 nodes visited) |

- At p=211, 1911 of 3597 cover nodes produce level-1 covers. The final ×7 lift enumerates 2.2e10 lift prunes, roughly 5e5 per lift, which is brute force over residues.
- **Where the time goes.** At the tops, level-1 covers are ~absent, so ℓ is irrelevant and the cost is all cover DFS. At small and middle primes the lift dominates by 3+ orders of magnitude.
- **Size of the risk.** If every prime ≤300 used 140/147 at a ~2900× multiplier, k20 would add ~1.3e7 core-h (comparable to the whole list) and k21 ~5e7.
  - The real exposure is only the primes whose schedule needs odd ℓ.
  - Fix: the fast final ×c lift, which is next step #1 in r29-floor. Treat it as mandatory, not optional.

## 5. List totals (box-core-h; search-only, orderly O4; ±3× band)
| list | #p | old model (plan.py c(p)·1.45) | O4 | best existing | **O4+DI10** |
|---|---|---|---|---|---|
| k20 G upper [347..1031] | 105 | 7.1e9 | 2.3e9 | 1.9e9 | **2.9e8** |
| k20 P upper [347..1039] | 107 | 8.0e9 | 2.6e9 | 2.2e9 | **3.3e8** |
| k20 G old floor [23..727] | 121 | 2.4e8 | 8.4e7 | 5.6e7 | **1.5e7** |
| k20 P old floor [23..743] | 124 | 3.2e8 | 1.1e8 | 7.1e7 | **1.9e7** |
| **k20 new floor [29..757]** | 125 | 3.6e8 | 1.3e8 | 8.0e7 | **2.1e7** |
| k21 G upper [401..1193] | 118 | 2.6e11 | 7.8e10 | 4.9e10 | **7.4e9** |
| k21 P upper [401..1217] | 121 | 3.1e11 | 9.3e10 | 6.2e10 | **8.7e9** |
| k21 G old floor [23..827] | 136 | 6.2e9 | 2.1e9 | 8.4e8 | **1.8e8** |
| k21 P old floor [23..857] | 140 | 7.8e9 | 2.6e9 | 1.1e9 | **2.3e8** |
| **k21 new floor [29..859]** | 140 | 8.2e9 | 2.7e9 | 1.1e9 | **2.4e8** |

- The list column counts all primes in the range. The real floor schedule (~122 / ~139 primes) skips a few, which changes the totals by <5% because the top dominates.
- Excludes the odd-level lift hazard (§4).
- Cert mode (no orderly) would be ~10–12× the O4 column.
- **Old reference.** The k=19 old model was 3.5e8 box-core-h. The new k20 floor plan at DI10 (2.1e7) is ~17× below that, and k21 new floor (2.4e8) is ~1.5× below it.
- **Exponent fits** (d log cost / d log p):

  | n | p range | O4 | DI10 | Knuth nodes |
  |---|---|---|---|---|
  | 19 | [350,700] | 9.6 | 8.8 | 8.4 |
  | 19 | [700,1031] | 8.5 | 7.7 | 7.6 |
  | 20 | [350,700] | 9.7 | 8.4 | 9.0 |
  | 20 | [700,1193] | 9.5 | 9.8 | 8.6 |

  The n=20 top-window DI10 figure is noisy: the 1009 speedup dips.

### $ ballparks (new floor plans, O4+DI10, central estimate; multiply or divide by 3 for the band)
| plan | box-core-h | Apple-silicon rental (M5 core ≈ 3.7 box cores, 1–3¢/core-h) | H100 (weak 385 box-core-h / H100-h, $2–3/h) |
|---|---|---|---|
| k20 new floor | 2.1e7 | 5.7e6 core-h → **$57k–170k** | 5.4e4 h → **$110k–160k** |
| k21 new floor | 2.4e8 | 6.4e7 core-h → **$0.64M–1.9M** | 6.2e5 h → **$1.2M–1.9M** |
| k20 upper 347 | 2.9e8 | **$0.8M–2.4M** | **$1.5M–2.3M** |
| k21 upper 401 | 7.4e9 | **$20M–60M** | **$38M–58M** |

The H100 ratio predates DI and the LP; the dual code isn't GPU-ported, so treat the H100 column as speculative.

## 6. Caveats and uncertainty
- **Band ±3×.**
  - Knuth estimates: prime-to-prime variance is real arithmetic, not noise. Per-prime rel_se is 5–15%.
  - DI speedup CIs are roughly ±30%, interpolated between 5 primes per n.
  - s4 measured on a contended box: ×1.5–2.
  - Heavy tails in per-subtree cost.
  - The sampler descends without O4 cuts, so samples weight orderly-cut prefixes. O4 estimates came out 0.5–1.5× Knuth at the floor tops.
- **Search-only.** O4 and DI are search-only today. DI's prunes are weak-duality certificates and could be made cert-valid with rational y; O4 can't be made cert-valid.
- **Floating-point duals.** For certs, verify Σy > rem with y rounded down (cheap margin check). In the search, a tolerance of 1e-9 is used.
- **Coverage.** DI was tested on sampled subtrees only (all EMPTY, matching O4). It was not run as a full prime solve.
- **Not measured.** GPU (no Metal on the box). DI on top of the LP stack or BR4 (DI10 alone is already faster than every combination measured).
- **Cost below p≈300** is extrapolated (s4 ∝ p^1.1, speedup clamped ≥1). It is <1% of each list at the measured exponents.

## 7. Files (box paths under /workspace/lr-ideas/work/r29-bench/)
- `results.md`: this file.
- `r29_solver.patch` (round 1) / `r29_solver_v2.patch` (round 2: adds SG, DIDUMP, gates): apply with `patch -p1` to the snapshot solver.
- `scripts/`:
  - `bench.py`: configs and runner.
  - `main_run.py`: phase 1.
  - `dualbench.py`: DI paired runs.
  - `floor2.py`: floor primes at odd levels.
  - `sgbench.py`: SG paired runs (round 2).
  - `cutlab.py`, `maxcov.py`: LP/IP/CG and max-coverage analysis of dumped nodes.
  - `final.py`, `extrap.py`: analysis.
  - `prof_run.py`, `nodeanal.py`, `sim.py`: profiling and simulation.
- `runs/`:
  - `knuth_allprimes.txt`, `main.jsonl`, `dualall_*.jsonl`, `dual_allprimes.txt`, `floor2_*.jsonl`, `sgf_*.jsonl`, `sgt_19_1031.jsonl`, `didump_20_1193_53.txt`, `extrap.json`, `final_rows.json`.
- `prof/`: per-rem profiles and node dumps.

## 8. Round 2 (after the 09:19 restart): closing the rem-8 gap with a Lagrangian subgradient bound
**The bound (sound for ANY y ≥ 0, no dual feasibility needed).** If ≤ rem allowed sets S cover U, then
Σ_t y_t ≤ Σ_t y_t·|{v∈S : t∈A_v}| = Σ_{v∈S} load_v(y) ≤ top_rem(load(y)).
So prune when Σy > top_rem(load). The capacity bound A is the special case y ≡ 1, and the LP dual bound is the special case loads ≤ 1. The best y gives exactly the LP value: the subproblem "pick rem sets maximizing load" is integral, so this cannot beat z*. But it needs no simplex, and y may be infeasible.

**Implementation** (box snapshot, env `LR_DISG=K`, default level `LR_DISGREM=8`):
- At rem-8 nodes that survive DI10's repair and fixing, start from the inherited repaired y.
- Run ≤ K deflected subgradient steps:
  - d ← g + β·d, with g_t = |{v∈top_rem : t∈A_v}| − 1, projected for y_t = 0;
  - y ← max(0, y − α·d), with Polyak step α = (f + δ)/‖d‖² and f = top_rem − Σy.
- Stop as soon as f < 0 (prune).
- Local CSR (times×allowed speeds) is built once per node.

**k20 p=1031, seed 94, D=9 (single sample, same subtree):**

| config | cover nodes | rem-8 nodes pruned | avg iters | µs per rem-8 node | search time |
|---|---|---|---|---|---|
| DI10 | 33,774 | — | — | — | 0.29–0.47 s (box noise) |
| + exact cold LP at rem 8 | 1,147 | 1073/1075 | — | ~3,600 | 4.2 s |
| + SG K=100, plain (β=0, δ=0.16) | 4,511 | 1002/1074 | 45 | 290 | ~0.4 s |
| + SG β=0.5 | 2,435 | 1049 | 29 | 205 | 0.27 s |
| **+ SG β=0.7, δ=0.024** | **1,109** | **1074/1074** | **23** | **156–194** | **0.20–0.25 s** |

- The subgradient bound matches the exact LP's pruning power: 100% of rem-8 nodes die, versus 99.9% for the LP. Each costs ~23 iterations × ~7 µs, versus 3.6 ms for a cold LP.
- **Tried and dropped:**
  - Warm-starting rem-8 SG from a rem-9 SG solution: overshoot, worse.
  - Lagrangian reduced-cost fixing at rem 9: kills 0 children, because child loads ≥ 0.5 everywhere.
  - A B-dual (1/maxcov) plus most-constrained-first greedy start: no fewer iterations.

### 8a. Paired bench (k20 p=1031, 23 nonzero seeds, D=9), first implementation
DI10+SG (scatter implementation, β=0.7, δ=0.024): **17.6× fewer nodes but only 1.09× faster.** Each rem-8 certificate (~23 iterations × ~8 µs + 35 µs setup) cost about as much as the ~27 rem-7 children it removes (each ~9 µs).

**The per-iteration cost was latency, not work.** Recomputing each speed's load is a ~17-term chain of dependent FP adds: 5.5k adds × 4-cycle latency ≈ 7 µs. Two changes fixed most of it:
- The fast implementation (`LR_SGIMPL=2`, `r29_sg_fast`) uses an exact gather per iteration with 4 independent accumulators, which also removes incremental drift.
- It builds only one CSR.

Per-iteration cost: 8 → 4.8 µs. Seed 94: DI10 0.39 s → DI10+SG 0.18 s (2.1×), with cover nodes 33,774 → 1,109.

### 8b. Where the LP frontier sits depends on (n, p) (`LR_DIDIAG`, DI10 survivors)
| n, p | rem | survivors | repaired S − rem | LP z* − rem | z* > rem |
|---|---|---|---|---|---|
| 19, 1031 | 9 | 34 | −1.10 | −0.46 | 0% |
| 19, 1031 | 8 | 1074 | −0.49 | +0.33 | 99.9% |
| 20, 1193 | 9 | 560 | −0.21 | **+0.61** | **100%** |

So for k21 the subgradient belongs at rem 9 (`LR_DISGREM=9`). The bound should run at the first rem where z* > rem; a deployed version could pick that level adaptively.

### 8c. Paired multi-prime bench of the fast SG (`LR_SGIMPL=2`, β=0.7, δ=0.024 → `LR_SGBETA=700 LR_SGDELTA=3`; D=9; nonzero seeds from the DI phase)
| n, p | seeds | config | node reduction vs DI10 | time speedup vs DI10 |
|---|---|---|---|---|
| 19, 1031 | 23 | SG@rem8 | 17.6× | **1.24×** |
| 19, 727 | 24 | SG@rem8 / SG@rem7 | 2.4× / 2.1× | 0.98× / 0.75× |
| 20, 827 | 14 | SG@rem8 / SG@rem9 | 11.0× / 1.03× | **1.17×** / 0.88× |
| 20, 1193 | 20 | SG@rem9 / SG@rem8 | 1.7× / 2.1× | 1.00× / 1.00× |

**Verdict: as a time lever the SG bound is a wash, ≤1.24×.** It is sound and it reaches LP-level pruning cheaply, but the subtrees that dominate time are exactly the ones it can't help. The cost table in §5 is unchanged (DI10 numbers stand). Gating SG by MRV width (`LR_SGGATE`) or running it over a rem band (`LR_SGMINREM`) doesn't change this.

### 8d. Why: the time-dominant subtrees sit on a razor-thin LP margin
The heavy seeds that carry 10–30% of each prime's weighted time, LP z* − rem at the decisive level among DI10 survivors (`LR_DIDIAG`):

| n, p, seed, rem | N | P(z−rem > 0) | > −0.1 | > −0.25 | > −0.5 |
|---|---|---|---|---|---|
| 20, 1193, 53, 9 | 1069 | 0.42 | 0.83 | **1.00** | 1.00 |
| 20, 1193, 70, 9 | 1191 | 0.30 | 0.74 | **0.99** | 1.00 |
| 19, 727, 31, 8 | 412 | 0.65 | 0.85 | **0.97** | 1.00 |
| 19, 1031, 94, 9 (light seed) | 34 | 0.00 | 0.00 | 0.00 | 0.76 |

- In heavy subtrees the decisive-level LP values pile up in (rem − 0.25, rem + 0.1]:
  - Exact LP can kill only 30–65% of them.
  - SG kills far fewer (13% at seed 53, rem 9), because certifying a margin of ~0.01 takes ~95 iterations.
  - Their children (rem 8, z* − rem ≈ +1.9) die anyway, through DI10's fixing. So these rem-9 nodes cost ~150k entered rem-8 nodes × ~15 µs, the entire 2.2–2.7 s of the subtree.
- **What the LP solution looks like there.** I dumped 60 borderline rem-9 nodes at seed 53 (`runs/didump_20_1193_53.txt`, `scripts/cutlab.py`, scipy/HiGHS).
  - Instances are |U| ≈ 190 times × ≈ 410 allowed speeds.
  - The LP optimum is **maximally fractional**: 150–160 columns, all ≈ 0.06. It is a near-uniform fractional design, not a near-integral cover.
  - **Rank-1 Chvátal–Gomory cuts from scaled LP duals** (λ·y*, λ ∈ [0.3, 4]) give exactly ⌈z*⌉, nothing beyond the integer rounding we already use.
  - HiGHS MIP cannot solve even one of these 190×410 nodes in 20 s.
- **Interpretation.** At these nodes the LP sees only first moments (set sizes and coverage counts), and they balance almost exactly. Integer infeasibility comes from **pairwise overlaps**: 9 sets of size ~20–26 can't tile 190 points because translates of a window overlap too much. The next bound has to be second-order, e.g.:
  - Hunter/Worsley tree bound: |∪S_i| ≤ Σ|S_i| − Σ_{i≥2} max_{j<i} |S_i ∩ S_j|;
  - a Bonferroni-type quadratic knapsack;
  - an RLT / lift-and-project level-1;
  - an SDP bound.
- **Payoff.** In the heavy k21 subtrees, a bound only **0.25 stronger than the LP** at rem 9 would kill ~100% of the rem-9 nodes, i.e. a whole level (30–140 children each) exactly where the time is. That is the single most valuable open target found in this bench.

### 8e. Size of the integer gap at those nodes (k21 p=1193 seed 53, rem 9, 4–8 dumped nodes; `scripts/maxcov.py`)
- The top-9 set sizes sum to 234–247, which is above |U| = 186–196, so capacity can't fire. LP z* is 8.90–9.06.
- But the best 9-set union found (randomized greedy + 1-swap) is only **159–169**. Nine sets miss ~14% of U: 24–29 times, i.e. more than one whole set's worth.
- For the best set found: S1 = 210–220, S2 = 52–76, S3 = 8–21. Degree-3 Bonferroni S1 − S2 + S3 = 160–166 tracks the true union within ~5.
- Pairwise overlaps among large sets average ~3.3 but can be 0, so per-pair minima are useless. The bound has to reason about the whole rem-subset.
- **Concrete next target:** a cheap upper bound on max over rem-subsets of (S1 − S2 + S3), e.g. a Lagrangian/QP or a small SDP relaxation of the pairwise-overlap quadratic, valid by Bonferroni (union ≤ S1 − S2 + S3). The numbers say even a loose version has ~20 points of room, against the 0.25-set (~6 point) strengthening needed.
- Note the existing CLIQUE lever (pairwise-disjointness cliques) is a crude cousin of this. It measured slower than O4 (§2), so the bound has to be both cheaper and second-order-aware.
