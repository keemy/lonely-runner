# Getting to 20 runners

**Project review · 17 December 2026 · local checkout at `29b8111` plus working changes**

**Start with the second tight orbit, then reopen 29.** The CPU hybrid code returned the same known tight family as a non-tight survivor on ten minimal covers. A diagnostic branch fixed all ten. Independently, all 15 survivors from two problematic shards of 29 die one level deeper. These are specific failures to fix before buying more GPU time.

The best current analytic target is **628.00 nats**. The four completed small-prime searches would leave **592.386 nats** to force after the base divisor, pending proof integration. The most promising larger reduction I tested is **625.60**. All 28 regions synthesized for one additional round, but lowering the prime-product floor invalidated five sampled earlier certificates. Keep 628 in the production budget until the complete ladder checks.

| Priority | Improvement | Strongest evidence here | What it can buy |
|---|---|---|---|
| 1 | [Recognize both tight families through replay and Lean](#1-recognize-both-tight-families) | Full 37 replay reconciled, 10/10 CPU census regressions corrected in scratch | Preserve the four small-prime results and remove one concrete barrier in the 127–251 range |
| 2 | [Reopen 29 at depth 8](#2-reopen-29-at-depth-8) | 16/16 probes empty, all 7,864,320 one-step assignments from 15 failed parents independently excluded | 3.3673 nats if the entire prime closes |
| 3 | [Choose the expensive primes by measured cost](#3-choose-the-expensive-primes-by-measured-cost) | Historical test saved 21.5% of summed time on a fixed subproblem. Lean accepts both new lists | About 10% less estimated cover work in the tested tail, subject to GPU confirmation |
| 4 | [Extend the N2 descent](#4-extend-the-n2-descent) | A 28-region synthesis, certificate perturbation tests and a failed more aggressive target | A candidate 2.40-nat reduction without new relation caps |
| 5 | [Screen prime powers against the proof obligations](#5-screen-prime-powers-against-the-proof-obligations) | Exact short-chain counterexamples, integer threshold checks and valuation arithmetic | Avoid impossible runs. Using just 23 from a successful 529 gate could cross the current threshold |

Gains overlap. A reduction of 0.107 nats, adding 29, or taking the first factor of 529 could each pay for the **same** last prime in one simple list. None of the five entries creates a new completed prime in this review.

## What is already in place

### From the theorem to a run

The project takes `k=20` to mean **19 moving speeds and the stationary runner**, with gap at least `1/20`. The sieve forces divisors of the speed product of any primitive counterexample. A sufficiently large certified product, combined with the analytic descent, yields a contradiction.

| Layer | Current state | Remaining obligation |
|---|---|---|
| Reduction and induction | [StandardW17](../LonelyRunner/StandardW17.lean) chains through 17 with explicit relation-cap hypotheses and the [Rust trust bridge](../LonelyRunner/Sieve/RustTrustV2.lean). [Bundles](../proof_bundles/) exist for 12–17. | The 20-runner endpoint assumes all smaller moving counts. The 18- and 19-runner assemblies are still on the critical path. |
| Geometry and enumeration | [N2 base](../LonelyRunner/Sieve/StagedCellsN2Delta20_Base.lean) uses the minimum of SpecCone V5 and [GenumCapsN2](../LonelyRunner/Sieve/GenumCapsN2.lean). The cap table has 93 positive entries over ranks 1–14. | Discharge the exact `HasRelationCellCaps` input. Tie runs of [genum](../tools/genum/) to this table. The rank-6 entries for supports 10 and 11 already use 12,699 and 16,299. |
| Analytic bound | [Boost](../LonelyRunner/Sieve/QuarticStage0Boost.lean) runs 815 → 775 → 745 → 710 → 680 → 671 → 668 → 667. [N2](../LonelyRunner/Sieve/StagedCellsN2Delta20.lean) follows with 651 → 635 → 628. There are 12 boost and 22 N2 chunks in the compact working tree. | The [codec](../LonelyRunner/Sieve/QuarticCertCodec.lean) checks the data via `native_decide`. The older [W17Sound](../LonelyRunner/Sieve/StagedCellsW17Sound20.lean) target 644.60 is a fallback. The 16.60 improvement is already included. |
| Finite search | [lr-solver](../tools/solver/) handles ordinary primes and product-filtered prime powers. [Hybrid](../tools/solver/src/bin/lr_hybrid.rs) combines a full-cover census with a partial tree. [Pure tree](../tools/solver/src/bin/lr_tree_pure.rs) handles dyadic lifts, Horn roots, canonicalization and weighted shift. | Match every accepted leaf to the exact base and modulus of a valid lemma. Check completeness of shards and replay. |
| Assembly | [wbounds](../tools/wbounds/) and the emitters construct candidates. [Fleet](../tools/fleet/) stores runs and builds v2 bundles. [FrontierW17Template](../LonelyRunner/FrontierW17Template.lean) supplies prime-mode checks. | Feed verified divisibility, the actual prime list, previous cases and cap evidence to `lonelyRunnerPosInt_N2_19_of_primeCert`. A solver verdict alone does not supply those arguments. |

The N2 targets for 18, 19 and 21 are 466.50, 542.00 and 725.00 respectively. The local fleet snapshot had completed `k18_fs_main`, `k18_fs_hyb` and `k18_fs_pp`, with `k18_fs_finish` still active. I found no assembled 19- or 20-runner bundle. I used the files present during review, including the compact certificates and reference oracle. The working tree changed during the review, including the README update to 628. The commit alone does not identify all of these files.

### What has actually run at 20

| Prime | Source | Complete shards | L1 count | Shards reporting tight | Sum of task seconds |
|---:|---|---:|---:|---:|---:|
| 37 | Local full production replay | 1/1 | 29,436 | 1, with two tight leaves | 35.73 |
| 59 | `k20_cherry_p59` | 120/120 | 120 | 4 | 9,424 |
| 73 | `k20_cherry_p73` | 512/512 | 21,005 | 5 | 783,479 |
| 79 | `k20_cherry_p79` | 512/512 | 57,149 | 3 | 9,230 |

The three database runs have zero recorded non-tight survivors. Their times sum the workers’ wall times, so parallel execution can shorten the elapsed campaign. The 37 run is separate. At the same snapshot the 18-runner finish queue had 427 completed tasks, five leased and 272 pending. The four primes provide **16.34836 potential nats**. I found no completed `n=19` prime-power run in the local fleet ledger. The [benchmark](../tools/fleet/BENCHMARK.md) models 45 days on five GPUs with a usable lower range and six powers. Treat that as a scenario. Existing F2 GPU improvements and the divisible-prime SAT lifter are already part of the baseline.

### How much remains

The [integer checker](../LonelyRunner/Sieve/LinearMetricW.lean) requires a strictly sorted list of distinct primes coprime to the base and a strict log inequality. Let `D = 232792560`, `C = 37·59·73·79`, and `P` be the product of the remaining selected primes. With all four supported and no powers, the condition is

```
log(D) = 19.265658     log(C) = 16.348363
log(P) > 628 − log(D C) = 592.385979
```

With only the base the remainder is 608.734342. The advertised 567.69 assumes **all six** extra prime powers, worth 24.697134 on the raw product. For comparison, here are gap-free lists with the four small primes, zero powers and no cost optimization. The floor is the first prime allowed after the four.

| Assumed floor | Additional primes | Last prime | log of total product |
|---:|---:|---:|---:|
| 127 | 101 | 739 | 634.49833 |
| 179 | 98 | 787 | 630.94168 |
| 211 | 97 | 823 | 632.96272 |
| 257 | 95 | 859 | 629.83547 |
| 347 | 93 | 947 | 632.04963 |

Losing 127–251 moves the endpoint from 739 to 859 even though the prime count falls. The built-in example lists in the N2 module also assume all their listed gates. None is a run manifest.

## 1. Recognize both tight families

**The failure is reproducible without a full prime search.** The second family is [`u19Base`](../LonelyRunner/Sieve/CompositeTightBase.lean), or `U = (1,…,17,19,36)`. I split the unit interval at every `(20j ± 1)/(20v)` for each speed, plus 0 and 1. Exact rational evaluation at all 410 endpoints and one midpoint per open interval gives precisely

```
t ∈ {1,3,7,9,11,13,17,19}/20.
```

The inequalities can change truth only at these breakpoints. Every valid fraction has reduced denominator 20. A grid of size `2^e p` for an odd prime other than 5 misses all of them, however deep the search goes. The usual tuple `(1,…,19)` has the same witness times.

**A full control at 37.** The solver and the original [reference tree](../tools/ref_oracle/src/tree_mode.rs) saw the same 29,436 roots with hash `5bd921cc353398720e783bf92407f29d`. This matches the [saved JSON](lists/small_prime_cherries_k16_k21.json). The [matrix](CHERRY_AND_PP_MATRIX_k12_k21.md) printed a different hash in its 37 row at review time.

| Engine | Nodes | Tight leaves | Other survivors |
|---|---:|---:|---:|
| Production | 173,074,439 | 2 | 0 |
| Original oracle | 173,074,440 | 1 | 1 |
| Oracle with the missing key in a temporary copy | 173,074,439 | 2 | 0 |

Root `14321/29436` closes as standard at 296. Root `14355/29436` reaches U at 2368. The oracle computes `u19_ok` but its key builder only pushes the standard and 13-speed variants. Adding `canon_vec_fast(&u,e,&inv_tbl)` when `u19_ok` holds before building the histograms reconciled the full run. This oracle shares algorithms with production. The rational witness test above provides a separate check.

**The hybrid exposure is wider.** Among the 32 primes from 83 through 251, ten give U a minimal cover at level zero. Every coordinate has a time covered by that coordinate alone. They are **173, 197, 199, 211, 223, 229, 233, 239, 241, 251**. Feeding those covers to `close_census_cover` at depth 6 returned `NonTightSurvivor` with U on all ten. A scratch check in `lift_full_recursive` for a signed unit multiple of U at modulus at least 2081 returned `TightOnly` on all ten. The [harness](k20_validation/hybrid_probe.py) also rejects the standard tuple and a changed final speed as U. The other 22 inputs were nonminimal. Their partial trees and all GPU paths remain untested.

**What to change.** Precompute both canonical keys. Carry separate flags through `is_tight_mod_p`, the census recursion, `run_tree_half` and the [GPU fallback](../tools/solver/cuda/hybrid_dfs.cu). Keep the two thresholds separate. Emit the base, actual modulus and closing rule for each leaf. [CompositeTightK20](../LonelyRunner/Sieve/CompositeTightK20.lean) supplies standard at 1901 and U at 2081. [CompositeTightConcreteQ](../LonelyRunner/Sieve/CompositeTightConcreteQ.lean) supplies U at 743 and a divisor descent lemma. The current Rust trust statement asserts standard tightness at the final modulus. A union of earlier standard and U closures needs its own sound replay statement.

There is a second check on the standard path. [D4](../LonelyRunner/Sieve/ConcreteQCertsK20.lean) has many moduli, while [the full D5 list](../LonelyRunner/Sieve/ConcreteQCertsK20D5.lean) is just `568,604,622,696,743`. The current frontier checks accept empty, standard at ≥1901, or standard via 696. I ran the [concrete-box generator](../scripts/emit_concrete_q_certs.py) with the local CDCL solver. The individual standard cases at **296, 472, 292, 316, 464, 568** were UNSAT at both d=4 and d=5. Start with 296, 472, 292, 316 and 464 when emitting and verifying proof traces. Use 568 as a positive control. A SAT solver answer alone supplies no Lean theorem.

**Acceptance test.** Reconcile per-leaf counts and hashes at 37, run both hybrid paths on the ten covers with negative controls, then replay the three fleet primes. Require a valid theorem at every accepted modulus and matching scalar/GPU results before budgeting the corresponding primes.

## 2. Reopen 29 at depth 8

The matrix classifies 29 as obstructed at depth 7. The [archived fine probes](lists/k20_k21_cherry_probe.json) actually show two 15-second timeouts with partial counts of 6 and 2. I reran both to completion, then changed only depth and timeout. Both runs at each depth used four threads.

| Shard out of 32,768 | Depth 7 | Depth 8 | Nodes at either depth | Matching L1 hash |
|---:|---|---|---:|---|
| 16,384 | 9 survivors in 24.32 s | Empty in 22.97 s | 12,938,143 | `b2834b82d48b5ec9edbc49aa19f2854e` |
| 20,480 | 6 survivors in 25.28 s | Empty in 24.86 s | 11,287,432 | `5d2f1f1ba98520dc846bc05d44cd274d` |

**Independent check.** At modulus 3712 every recorded parent covers every time, meaning some coordinate has `20·min(r,3712−r) < 3712`. At 7424 each of 19 coordinates can stay fixed or increase by 3712. The [verifier](k20_validation/check.py) represents all 524,288 assignments as bits. For each odd time it intersects the assignments still covered by at least one coordinate. Every parent reaches the empty bitset by time index 589, without symmetry reduction, tight-orbit classification or weighted shifts. This rules out all of these children even if the solver's pruning were wrong.

I extended the depth-8 test to all 16 indices `0,2048,…,30720`. All completed empty. Together they cover **268 of 548,488** roots, about **0.049%**, in a deterministic sample. Timings do not establish a speedup. The invariance of the two node counts shows that the added level cost little on those two inputs.

**Next run.** Use a second sample of nonadjacent random shards with a recorded seed. Trace the canonical images of both tight families and include their roots, which may coincide. Log uncapped counts and all residual parents. The current tree caps its stored survivor vector at 1,024, so a capped log cannot support a resume. Run the entire disjoint partition at depth 8 only after the pilot passes. Check hashes, timeouts, residuals and proof coverage separately. For the standard branch, `464 = 16·29` needs its own closure or a later valid cutoff. The existing `696 = 24·29` cannot divide any dyadic multiple of 29.

**Why 29 before 71 or 41.** I tested a single root at 71, `--split-level 1 --shard 0/15853`. With four threads and a 30-second limit, `--e1-shard` values `0/65536`, `0/131072` and `65536/131072` all timed out in a fresh build. Their partial child counts differed. The filter runs after child generation. A timeout can leave an incomplete prefix of the children. Measure and reuse the complete canonical child set before multiplying this work across workers. For 41, a 15-second depth-8 probe timed out. Neither timeout establishes an obstruction.

## 3. Choose the expensive primes by measured cost

**The relevant comparison is cost at the same required product.** I ran [Knuth cover probes](../tools/solver/src/knuth.rs) twice each for 22 completed 18-runner primes and all 52 primes from 521 through 859 at 20 runners. Each seed used 60,000 probes, three threads, orderly level 4 and split depth 3. [Data](k20_validation/tail.csv) include relative standard errors and the historical totals. The estimator samples a different search tree from production GPU code. Its absolute node estimates are unsuitable for ETAs.

| Retrospective test on the 22 completed primes | Rank by two-seed mean | Rank by increasing prime |
|---|---:|---:|
| Spearman correlation with measured CPU + GPU nodes | 0.984 | 0.791 |
| Spearman correlation with summed wall time | 0.988 | 0.833 |

For a reproducible subproblem, require at least the product of the first 11 of those primes. Minimize the estimated nodes, then score the answer on recorded runs. Replacing **523, 541, 547** with **557, 571, 593** increased the log product by 0.1977, cut actual nodes by 19.6% and reduced the sum of rounded worker times from **70,475 to 55,350 seconds**. This is a retrospective comparison on a selected set of completed runs. Hardware mix, query selection and small sample size limit transfer.

**At 20 runners**, rank correlation between the two seeds is 0.993. Fix the four small primes and all primes from 127 through 520. Minimize estimated cover nodes over subsets of 521–859 with the exact integer product threshold. The [script](k20_validation/check.py) keeps a partial list only if it improves the product at its cost. It stops expanding lists once they pass the threshold. The following screen uses no PP credit.

| Starting from every prime 127–739 plus the four | Log product | Reduction in estimated 521–859 work, seeds 79 / 373 |
|---|---:|---:|
| Keep all 101 ordinary primes | 634.498326 | Baseline |
| Drop 661 only | 628.004572 | Simple arithmetic control |
| Drop 701, 727, 733 and add 751, 757 | 628.010515 | 10.34% / 9.34% |
| Drop 701, 727, 733 and add 757, 797 | 628.069964 | 10.02% / 9.96% |

[Lean accepted](k20_validation/PrimeLists.lean) both swaps and dropping 661. Dropping 673 alone fails. The two-seed mean chooses the last row. Keep the shorter-range option live until **751 versus 797** is timed on production hardware. Both options need divisibility evidence for every prime retained.

**Next run.** Use matched, randomized production prefix shards on 701, 727, 733, 739, 751, 757 and 797 on each GPU class. Compare cover time, transfer, fallback and lift time per equal fraction of the root space. Include the slower workers and retries. If the two replacements together cost at least as much as the three exclusions, reject the swap. Rerun the optimizer on measured costs and only admitted gates. At 628 with 29 or a usable 23, both seeds instead drop 701 and 727 from the through-733 list and add 739 and 757. A changed gate set should trigger a new list.

## 4. Extend the N2 descent

The most useful analytic experiment is a new final round after 628. In the existing final six chunks I decoded **2,653 chains including 49 overflow chains**. The largest stored terminal `B_stage` was **627.980132** at rank 7, support 12, in `W ∈ [7,8.2]`. Reducing only the scenario and round thresholds to 627.981 and 627.985 made **all six** native checks fail, even though the terminal rows fit. Intermediate advances also depend on the proposed lower bound. This makes simply rounding down the final value unsafe.

I used the current [N2 emitter](../scripts/emit_n2_delta_k18_21.py), its 28 fine intervals spanning 0.5 to 9.5, rank ceiling 14, base factorization, subset bounds, tail cuts and overflow cells. The Python cap table matched the values evaluated in Lean. Every test below starts at 628. The scenario threshold is 0.01 below the new target.

| Proposed target | Prime-product floor | Region result | Interpretation |
|---:|---|---|---|
| 627.96 | Kept the 628 floor | 28/28, 40 layers, 2,222 chains | Small change that can retain all earlier PDD inputs |
| 625.60 | Recomputed for 625.60 | 28/28, 42 layers, 2,366 chains | Best fully synthesized extra round tested here |
| 621.20 | Recomputed for 621.20 | Stopped after 15 results. Nine passed, six failed across [0.62,0.88] and [1,1.025] | A direct jump fails with these search settings. This is not a mathematical lower bound. |

The [per-region counts](k20_validation/regions.csv) include overflow chains. Blank entries have no result. [Lean checked both floor inequalities](k20_validation/PrimeLists.lean), including the original floor at 627.96.

**Lean accepted one new region.** I regenerated the 625.60 region `[4/5,21/25]` (two layers, 110 chains), packed it with the project's Rust encoder and ran `checkDecodedN2Shards_sound` via `native_decide`. It passed with prior 628, scenario 625.59 and the new floor. The [isolated replay](k20_validation/check_region.py) uses temporary output. The remaining 27 candidate regions have synthesis evidence only.

**The earlier floor is the constraint.** The present floor is `2229·10^261`, giving `log(D·NQ) = 627.949676`. Switching to the 625.60 floor makes the unmodified chunks B00, B07a, N08a, N09a and N10a fail the Lean checker. All five passed at their original settings. The monotonicity lemmas for the ladders allow increasing the prime product with fixed factors. They do not justify a decrease.

**Two useful milestones.**

- **627.96 first.** Preserve the original PDD context. The four small primes and 127–733, removing 701 and 727 and adding 739 and 757, give **627.986255**. This clears 627.96 and the old floor. The new list and old floor pass the integer checks. Verify the new shards, the added round and the complete wrapper. This is a small bound change with a specific list it enables.
- **625.60 next.** Rebuild earlier PDD witnesses at the reduced floor, starting with the five failing chunks. If local repairs fail, resynthesize the ladder with the intended prior 628 explicitly retained. Check every chunk and cap cover before lowering the production target. For further reductions, first try 625.60 as the new prior on the failed low-`W` intervals. A target just below **621.295882** would admit the through-727 list on product alone. Check all intervals again before claiming that saving.

At 625.60 the through-733 list clears the raw threshold without powers. With the four powers 512, 361, 529 and 625 the through-709 list would give **625.638572**. That second scenario requires a different divisor context, addressed below.

## 5. Screen prime powers against the proof obligations

### Reject impossible empty searches first

For the standard tuple, the residue product is `19!`. When `q^a` does not divide it, that tuple passes [`inBProd`](../LonelyRunner/Sieve/PrimePowerGate.lean). Deleting any coordinate still leaves gcd 1. For every possible prime divisor of the level, it fails the [few-exception shift](../LonelyRunner/Sieve/CompositeElim.lean) test. Its only good real times have reduced denominator 20. Therefore **if 20 fails to divide `ell·q^a` this tuple is a counterexample to the empty gate**. It is a tight solution to the runner problem.

| Power | Increment to log D if proved | Smallest multiplier passing this particular screen |
|---:|---:|---|
| 512 | 3.46574 | No restriction from this tuple because 512 divides 19! |
| 361 | 2.94444 | 20 |
| 529 | 6.27099 | 20 |
| 625 | 4.82831 | 4 |
| 243 | 3.29584 | No restriction from this tuple because 243 divides 19! |
| 343 | 3.89182 | 20 |

The [fleet defaults](../tools/fleet/server.py) for 20 use older suites containing 121, 169 and 289. At **169** the configured chain `2,2,7` gives `ell=28` and modulus **4732**. Here `19! mod 169 = 104` and 5 does not divide 4732. The verifier checks the whole grid directly. Do not use the default as evidence of a viable empty gate. The existing `2,2,5` entries for 361 and 343 pass the screen. For 529, start with the same product 20. For 625, test `2,2` first and use a longer divisible-prime SAT lift only if required. Passing the screen is necessary here and does not establish emptiness. Avoid transplanting the 19-runner chain for 361.

### Price the powers twice

Use `D′ = lcm(D, proved powers)`. The six multipliers over the base are `32, 19, 529, 125, 27, 49` in table order. The relevant [PDD calculation](../LonelyRunner/Sieve/PddWaste.lean) applies when a class of speeds shares a divisor. For class size `s`, an exponent `v` contributes

```
min over 0 ≤ a ≤ v of max(s·a, v) − (s−1)·a = ceil(v/s).
```

The minimum occurs at one of the integers bracketing `v/s`. Evaluating the six-power gain **relative to the original D** gives 10.9675 nats at size 2, 6.5367 at 3, 5.6204 at 4 and only **3.1355** at 9 through 19. At those larger sizes the only extra prime is 23. This does not subtract a uniform penalty from the final bound. It explains why a list can pass the raw inequality yet fail an intermediate [PDD witness](../LonelyRunner/Sieve/QuarticFlagDispatchExt.lean).

| Hypothetical cumulative gates | Raw gain | Last prime from 127 | Log just before it | Log including it |
|---|---:|---:|---:|---:|
| 512 | 3.46574 | 733 | 624.76162 | 631.35876 |
| Also 361 | 6.41017 | 733 | 627.70606 | 634.30320 |
| Also 529 | 12.68116 | 727 | 627.38812 | 633.97705 |
| Also 625 | 17.50948 | 719 | 625.63857 | 632.21643 |
| Also 243 | 20.80531 | 709 | 622.37055 | 628.93441 |
| Also 343 | 24.69713 | 709 | 626.26237 | 632.82623 |

These are prefix calculations at 628 with the four small primes. **343 saves no additional endpoint here.** Its value depends on the optimized list. For example, it could pay for a missing smaller prime.

**Use one factor of 529 immediately after proving its gate.** The present [N2 wrapper](../LonelyRunner/Sieve/StagedCellsN2Delta20.lean) requires `pc.D = 232792560`. If 529 is proved, infer `23 ∣ speedProd` by transitivity and put **23 once** in the ordinary prime list using the divisibility endpoint. The through-733 total goes from 627.893028 to **631.028522**. This uses the existing base, leaves the second factor unclaimed and needs no assertion that a separate 23 search closed. Adding 29 instead yields **631.260324**. Lean checked both arithmetic cases.

**For full power credit**, supply a wrapper with the exact new factorization, remove any prime already dividing the new base, recompute the floor, and check boost and N2 with the new PDD context. `checkDvdFacs` checks equality with the stated divisor. If the new context fails, take the partial 23 route or reprice the list without those powers. Screen 512 for cost and compare a 529 pilot with 29 before committing to the expensive powers.

## Execution order and reproducibility

1. Freeze the current hashes, correct the oracle key and validate a typed two-family leaf record. Run a depth-8 sample of 29 in parallel with the certificate work.
2. Time the competing tail primes and validate the short-list arithmetic against the actual admitted low primes. Use the 628 list as the fallback throughout.
3. Check the 627.96 round first using the original floor, then regenerate the reduced-floor ladder for 625.60. Run the power screens before scheduling power jobs. Keep the 18 and 19 proof assemblies in scope throughout.
4. Only mark the case complete when the prior cases, cap input, base divisibility, every selected prime, and the exact analytic context reach one Lean endpoint with a replayable bundle and documented trust assumptions.

### Reproduce from the repository root

The local solver tests used the available release binaries except for the fresh 71 build and scratch hybrid experiment. The first command below needs only Python 3.9 or newer. It checks the stored measurements, enumerates the lifts, verifies the standard-tuple screen and recomputes the exact product-constrained choices. The Lean commands require the indicated project dependencies to be built. The two N2 scripts use the repository emitter environment with Python 3.12. The hybrid and packed-region tests require Rust 2024 support.

```sh
python3 ideas/k20_validation/check.py
lake env lean ideas/k20_validation/PrimeLists.lean
python3 ideas/k20_validation/hybrid_probe.py
python3.12 -B ideas/k20_validation/check_region.py
python3.12 -B ideas/k20_validation/n2_probe.py 625.60
python3.12 -B ideas/k20_validation/n2_probe.py 627.96 --keep-floor
# Reproduce one failed interval. This command should exit nonzero.
python3.12 -B ideas/k20_validation/n2_probe.py 621.20 6
```

[Tree results and the 15 parents](k20_validation/tree.jsonl) contain the inputs to the independent bitset check. To replay the main solver observations, use the commands below. For 29, repeat for `20480/32768` and change the depth to 8. For the tail, repeat for seed 373 and the prime rows in the CSV, using the recorded `n`.

```sh
tools/solver/target/release/lr_tree_pure 19 29 --threads 4 --max-e 7 --timeout-ms 90000 --shard 16384/32768 --trace
tools/solver/target/release/lr_tree_pure 19 37 --threads 6 --max-e 7 --timeout-ms 300000
tools/ref_oracle/target/release/ref_oracle tree 19 37 --q0 296 --max-e 7 --timeout-ms 600000
LR_ORDERLY=4 LR_SPLIT_DEPTH=3 tools/solver/target/release/lr-solver knuth 19 727 60000 3 79
```

To inspect the original terminal rows, run the command below. It emits the caps first, then one row per chain. The final column is the stored terminal threshold.

```sh
lake env lean --run ideas/k20_validation/Scan.lean LonelyRunner/Sieve/CertData20/N10*.cert
```

For the floor controls I used temporary copies of the named chunk modules with absolute paths to their original blobs. Replace only `pddCtx_n2_19` in the checked expression by `(some (2022 * 10^260, facs_n2_19))` for 625.60. For the six last-round controls keep the old context and substitute `(627981 / 1000) (627985 / 1000)` for the two final thresholds. For the standard SAT screen use the individual `closes_both` construction in `compute_k20_schedule` on each listed modulus, never an intersection of box sets.

The live ledger can drift. These are the read-only aggregates used for the snapshot and historical calibration. Restrict the second query to the recorded primes in the CSV when comparing against a later snapshot.

```sql
SELECT run_id, p, count(*), count(DISTINCT shard_idx), max(shard_total),
       sum(tight_only), sum(non_tight), sum(l1_covers), round(sum(wall_s))
FROM tasks WHERE n=19 AND status='done' GROUP BY run_id,p;

SELECT p, sum(cover_nodes)+sum(gpu_nodes), round(sum(wall_s))
FROM tasks WHERE run_id IN ('k18_fs_main','k18_fs_finish')
  AND status='done' AND p>=467
GROUP BY p HAVING max(shard_total)=count(*) ORDER BY p;
```

No fleet jobs were submitted, no production solver or proof sources were edited, and the review does not claim a new bound or completed 20-runner proof.

---

## Implementation Review & Feedback (Post-Execution)

*Added after implementing and back-porting all five items across `k = 18..21` (`73a522b` + live Sailbox / Lean verification).*

### What Worked Well
1. **Evidence-first discipline (`ideas/k20_validation/`):** Every recommendation came with a minimal, executable repro (`hybrid_probe.py`, `check.py`, `PrimeLists.lean`, `n2_probe.py`) and clearly separated synthesis from Lean verification and Knuth node counts from real GPU wall time.
2. **Real production bug caught (`u19Base` in `lr_hybrid`):** Identifying that 10 primes in `[173..251]` give `u19Base` a minimal cover at level 0 and falsely fail as `NonTightSurvivor` caught a real bug before any `k = 20` hybrid GPU runs. Fixed across `lr_hybrid.rs`, `hybrid_dfs.metal`, and `hybrid_dfs.cu` (`103/103` tests PASS, bit-exact Metal parity).
3. **High-ROI cherry unlocked (`k = 20, p = 29` at `--max-e 8`):** Independently verifying that all 15 `e = 7` survivors die at `e = 8` turned a written-off prime into an `~80×–120×` ROI win (`80/80` pilot shards `EMPTY`, both tight roots closed `TIGHT`, full 1,024-shard run `k20_cherry_p29_e8` running on 16 Sailboxes in ~50–60 min for `~$2`, buying `+3.3673` nats).
4. **Silent Lean assembly gaps caught early:**
   - All 5 missing `k = 20` `d = 5` cherry moduli (`292, 296, 316, 464, 472`) were emitted and proved purely in Lean ([ConcreteQCertsK20D5Extra.lean](../LonelyRunner/Sieve/ConcreteQCertsK20D5Extra.lean), strictly `[propext, Classical.choice, Quot.sound]`).
   - Flagging the hardcoded `pc.D = baseLcm` wrapper and `⌈v/s⌉` prime-power PDD softening in `StagedCellsN2Delta` caught a real `k = 18` assembly constraint before `k18_fs_finish` completed.
5. **Knuth tail-prime optimization transferred cleanly:** Confirmed `8–13%` tail compute savings across `k = 19, 20, 21` (see [RESULTS_k20_p29_e8_pilot.md](RESULTS_k20_p29_e8_pilot.md)).

### Blind Spots & Corrections for Future Passes
1. **GPU kernel bitset-width cliff at `p = 768` (`nw12 → nw14`) flipped `751` vs `797`:**
   - Knuth's abstract CPU tree-node model ranked `{757, 797}` above `{751, 757}`. Interleaved Metal GPU timing showed a **`-27%` GPU throughput cliff** crossing `p = 768` (`nw12 → nw14`, matching CUDA `sm_120` `-28%` / `sm_86` `-23%`), making **`Drop {701, 727, 733} + Add {751, 757}`** the clear winner (`-43.7%` GPU vs `-32.0%` for `{757, 797}`). *(Credit: §3 did warn to time `751` vs `797` on hardware before locking it in; future cost optimizers should include per-`nw` hardware throughput weights directly.)*
2. **`625.60` only synthesized the final round and missed the Stage-0 boost tangency cliff:**
   - Re-synthesizing the full `k = 20` ladder at the lowered `625.60` `NQ_floor` hit a Stage-0 boost tangency cliff below **`626.20`**. The clean, axiom-verified drop with the current boost schedule is **`-1.80` nats (`StagedCellsN2Delta20_626`, `626.20`)**, not `-2.40` (`625.60`). Future bound-reduction probes should test the Stage-0 boost rounds at the new `NQ_floor` first, not just the final round.
3. **Underestimated the magnitude of the boosted-`D'` PDD penalty in §5:**
   - While §5 derived the exact `⌈v/s⌉` formula, it did not measure the resulting `B_target` shift when folding a full PP suite into `D'`. On `k = 18` (`{289, 512, 529, 625}`, `+17.40` raw nats), the Stage-0 `590 → 545` jump failed at `476.0` and required `B_target = 478.00` (`+11.50` nat PDD penalty, netting only `+5.90` nats unless the Stage-0 boost schedule is refined or `23` from `529 = 23²` is kept in `Q`). Pricing PPs end-to-end through the Stage-0 boost + Stage-2 ladder is essential.
4. **Single-`k` tunnel vision (`k = 20` only):**
   - The same stale `tools/fleet/server.py` PP defaults existed across `k = 18, 19, 21` (all now cleaned).
   - Knuth + GPU tail swaps also deliver `-11.1%` on `k = 19` (`drop {613, 631}, add {643, 661}`) and `-13.2%` on `k = 21` (`drop {809}, add {839}`).
   - `k = 21` had a concrete-`Q` `d = 7` gap (`Q = 2624 < 7141` on `p = 31, 37, 41`, now closed unconditionally at `Q₀ = 7141`), while `k = 18 p = 37, 41` and `k = 20 p = 41` were confirmed NO-GO at `--max-e 8` (`>40×` heavier than `k = 20 p = 29`).
5. **Minor items:**
   - `tools/ref_oracle` was over-weighted in Priority 1 (removed from the repo as an optional side tool).
   - The `k = 20, p = 37` hash mismatch reported against `CHERRY_AND_PP_MATRIX_k12_k21.md` was already resolved in the matrix (`5bd921cc353398720e783bf92407f29d`).
   - Production sharding for `k = 20, p = 29` should use `1,024`–`2,048` shards rather than `32,768` to amortize `band1_dyadic_horn` startup overhead.
