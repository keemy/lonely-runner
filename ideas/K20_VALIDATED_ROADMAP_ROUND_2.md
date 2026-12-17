# Ten next experiments for k = 20

**Round 2 · 17 December 2026 · ranked by expected usefulness to a completed proof**

**Pilot 31 next, and continue the 625.60 ladder from the repaired boost.** A usable 31 adds 3.434 nats and can remove the 733 job in the dense plan. All 3,072 sampled roots cleared. Lean also accepted the most difficult repaired interval of the 775 → 745 boost. The full 31 run and the full lower-floor ladder remain open, so **626.20 is still the planning target**.

## Ranking at a glance

The ordering weighs expected work avoided, strength of evidence and remaining proof work. Ranks 1–4 can change the prime budget directly. Ranks 5–8 make the search or its evaluation more reliable. The last two protect the induction path.

| Rank | Next move | Strongest evidence | What would change the decision |
|---:|---|---|---|
| 1 | Pilot 31 at depth 8 | 3,072 random roots clear, both tight roots close | The tail has to lose a job and the slow roots have to be affordable |
| 2 | Retry the difficult boost cells at 625.60 | Synthesis through 680, Lean accepted the difficult interval | Require a complete lower-floor ladder |
| 3 | Stop PP branches at different moduli | Lean implication and exhaustive lifts from six seeds | Count the residual families on 529 |
| 4 | Optimize the marginal prime jobs | Exact list checks and three width penalties | Reprice after each real gap |
| 5 | Isolate the PDD cache | Reproduced bad hits and missed witnesses | Both evaluation orders must agree |
| 6 | Share the 31 root list | Two shard controls agree exactly on nodes and hashes | Compare resident memory and slow jobs at fleet shard sizes |
| 7 | Screen PP costs across every chunk | 2.22 million comparisons and fresh boost runs | Require net gain after resynthesis |
| 8 | Refine the gcd loss | 608,471 old comparisons rescued at 625.60 | Formalize and measure surviving bottlenecks |
| 9 | State k = 19 tight exceptions precisely | Two explicit obstructions and Lean interfaces | Validate the classification recorded in each bundle |
| 10 | Retain a k = 18 fallback | Lean accepts a two-prime patch | Check remaining tasks and time competing pairs |

## Starting point

I used the [implementation feedback](K20_VALIDATED_ROADMAP.md#implementation-review--feedback-post-execution), [pilot results](RESULTS_k20_p29_e8_pilot.md), and the working tree at `305c86f`, including [the new 626.20 ladder](../LonelyRunner/Sieve/StagedCellsN2Delta20_626.lean). The live target is **3131/5 = 626.20**, conditional on supplying the prime certificate and the required solver exclusions. The base LCM used for D is **232792560**. The current boost runs through 815, 775, 745, 710, 680, 671, 669.5 and 669. The N2 rounds then reach 660, 651, 635, 628 and 626.20. In the checked-out [emitter](../scripts/emit_n2_delta_k18_21.py#L95), the default k = 20 target is still 628. Pin the working schedule and floor explicitly when reproducing the new result.

* The feedback records the U19 hybrid fix, the five extra concrete moduli, the PP configuration cleanup and the first tail swaps. Those are already part of the starting point.
* The local fleet snapshot goes beyond the pilot. The 29 run has **1,024/1,024** tasks complete, **548,488** roots, two tight and zero non-tight survivors, with **53,287 summed task seconds**. I include 29 in portfolio calculations. Task completion and a Lean proof of the solver contract are separate obligations.
* I excluded the rejected p = 41 run at k = 20 and the p = 37, 41 runs at k = 18. I used the measured GPU width change above 768 and treated the k = 18 PP penalty as a calibration point.
* Evidence below distinguishes proofs of implications, exact finite calculations, solver samples, synthesis and cost models. A sampled prime earns no unconditional nats. An easier synthesis slice earns no bound reduction until the complete ladder checks.

## 1. Reopen 31 with a provable stopping rule

**Solver pilot and exact product test.** The [cherry matrix](CHERRY_AND_PP_MATRIX_k12_k21.md) records a timeout. I tried a pure dyadic depth-8 run with a conservative standard cutoff of **1984 = 64 × 31**. The standard theorem applies from 1901, and the U19 theorem from 2081, so U can close at **3968 = 128 × 31**. This avoids relying on the default 248 being among the ten full concrete moduli. A smaller specialized proof could still be useful later.

[The sampler](k20_round2/roots.py) compiles a temporary copy of the production tree search. It changes how roots are fed to the solver, generates the complete sorted Horn list once and calls the existing subtree routine. [The list](k20_round2/roots_summary.txt) has **5,567,443** entries and additive hash `0579807a34f8fcff1ae6eced3062f7a0`. Both deliberately selected tight keys, indices **5294076** and **5294094**, closed TIGHT. I separately drew 48 batches of 64 distinct indices with seed 20261217. [The initial run](k20_round2/roots.csv) had 45 EMPTY and three 30-second timeouts. The CSV start values refer to the sample, not production shard numbers.

**[All three retries](k20_round2/retry.csv) were EMPTY**, with matching batch hashes. That is **3,072 random roots, zero non-tight survivors**, plus the two targeted TIGHT results. The 48 successful batches visited 490,459,259 nodes with 95 W-shift closures. Median time was 1.84 s, but the slow three took 29.51, 36.15 and 48.03 s, or **53.2%** of the 213.72 s total. These numbers exclude Horn startup and superseded attempts. The retries used six threads versus four initially. Do not scale the median to the fleet.

**A cheaper stopping rule is plausible.** I also [ran the individual concrete-box SAT tests](k20_round2/concrete.py). The standard d = 4 and d = 5 formulas were both UNSAT at 248, 496, 992 and the 464 control. That supports trying a proof for **248 = 8 × 31** if the standard path matters. It would require both proof traces and their Lean checks. The U19 threshold remains independent. No result in this pilot relies on that proposed new theorem.

At the illustrative gap-free floor of 127 with 29, 37, 59, 73 and 79, the product through 727 gives **624.6632** log units. Multiplying by 31 gives **628.0972**. This can remove a whole end prime. It also shows why a smaller analytic gain may have no effect on the number of jobs. This is a conditional portfolio. Many of its primes remain unsolved.

**Decision.** Run a larger pilot on distributed shards at 1984, retaining the slowest roots and checking both their children and the additive hash. Split pathological roots at level 2. Compare projected total task seconds including retries against the *specific* tail replacement in §4. Stop if a non-tight survivor persists or the replacement is cheaper. The random sample touches only about 0.055% of the list and cannot exclude a rare hard family.

## 2. Rescue 625.60 by retrying the failing W cells

**Synthesis at the new floor.** I recomputed the floor with the original D before running the first boost. NQ fell from 3685 × 10²⁶⁰ at 626.20 to 2022 × 10²⁶⁰ at 625.60. The failure is reproducible. Inserting a midpoint in B alone did nothing for the five bad cells.

| Experiment | Regions synthesized | Result |
|---|---:|---|
| [Start → 815 → 775 → 745](k20_round2/t625.log) | 17/17, 17/17, 12/17 | Failures at zero-based W indices 8–12 spanning [1.75, 4.65] |
| [775 → 760 → 745](k20_round2/mid.log) | 17/17, 12/17 | Same five failures |
| [Quarter the five W intervals](k20_round2/split.log) | 4/5 | Recovers 8, 9, 11 and 12 |
| [Retry the unsplit index 10](k20_round2/tunelong.log) | 1/1 | 20.33 s for [2.55, 3.10]. A second [search variant](k20_round2/tuneslow.log) succeeded in 54.97 s |

The [baseline trace](k20_round2/tunestd.log) identifies rank 5, `sMax = 7`, cap 849. [The retry](k20_round2/tune.py) increases the search budget from 18 to 65 iterations, allows 11 bisections, reduces the search padding to 0.005 and raises the stall limit from 3 to 10. It changes the Python search in memory and leaves the exact checker alone. The trace can show a failed internal attempt before the worker succeeds.

**Lean replay passed for the hardest interval.** [replay.py](k20_round2/replay.py) regenerated index 10, emitted it into an isolated directory, packed the shard and ran the existing boosted-shard checker with the 625.60 floor and the original 775, 744.9, 745 thresholds. [The run](k20_round2/replay.log) passed via `native_decide`. This is a single chunk check. The other repaired spans are synthesis results.

**Follow-through.** Combining the runs recovers all 17 original spans of the third boost. [The next run](k20_round2/next.log) also synthesized **17/17** into 710 and **17/17** into 680. That gives synthesis coverage of **all 85 original region requests across the first five boosts** using the combined runs. The slowest 710 → 680 interval, W ∈ [0.5, 0.625], took 285.97 s. A short timeout here would have hidden a success.

**Decision.** Retry only failed regions with these settings, then split W if needed. Continue from 680 through 671, 669.5, 669 and the N2 rounds at 660, 651, 635, 628 and 625.60, all at the same floor. A complete replay and assembled theorem are required before booking the remaining **0.60 nat**. The earlier final-only success does not supply this.

## 3. Stop individual prime-power branches as soon as a proved modulus applies

**Lean implication plus exhaustive lifting of six named families.** The configured 529 chain ends with a factor 5 that some branches can skip. After just `2,2`, **2116 already exceeds both 1901 and 2081**. A standard or U19 leaf can close there. Send only unclassified leaves to the factor-5 step.

I wrote [`leaf20` and `gate20`](k20_round2/LeafGates.lean). Each leaf may exhibit its own divisor Q of the final modulus M. It must be standard modulo Q with Q in the ten full concrete moduli or Q ≥ 1901, or U19 modulo Q with Q ≥ 2081. The proof uses reduction modulo a divisor, the existing tight-lift theorems and the prime-power product obstruction. It works for e = 1 as well. The [axiom report](k20_round2/leaf.log) contains only `propext`, `Classical.choice` and `Quot.sound`. **The universal residue classification is an explicit hypothesis.** A log of a few successful leaves cannot supply it.

[The integer probe](k20_round2/lifts.py) starts separately at the standard tuple and at (1,…,17,19,36) at each listed power. It tests all 2¹⁹ bit assignments per parent using odd times, then rechecks the full grid, product, deletion gcds and few-exception filter on passing children. Counts are before quotienting by units.

| Power | Proposed first stop | Standard descendants | U descendants | Other descendants of these seeds |
|---:|---:|---:|---:|---:|
| 529 | 4 × 529 = 2116 | 2 | 2 | 0 |
| 361 | 8 × 361 = 2888 | 4 | 4 | 0 |
| 343 | 8 × 343 = 2744 | 4 | 4 | 0 |

**Decision.** Try 529 first. Record the modulus, family and orbit data for each early close. For 361 and 343 compare a third doubling against the configured factor 5 on identical unresolved parents. If using both schedules, choose a common multiple for the final classification statement and justify descent. [The counts](k20_round2/lifts.txt) validate these seed families only. Measure what fraction of *all* parents benefit before changing a default. If 529 closes globally, a single 23 can enter the ordinary list without changing D. An optional next step is to certify standard closure one level earlier. [Both SAT checks](k20_round2/concrete.txt) were UNSAT at 1058, 1444 and 1372, as well as at 736 for the direct 23 route. These tests concern the standard family only.

## 4. Buy one of 23 and 31 first, then reprice the actual gaps

**Lean arithmetic plus a hardware-weighted cost model.** At 626.20 the two small-prime projects compete for the same saving in the dense scenario. With both, the prefix through 719 still reaches only **624.6437**. With either, the prefix through 727 passes. In the optimized dense lists, the marginal job saved by the first small prime is **733**. Price the second small prime again after seeing which other prime jobs fail.

I kept primes below 641 fixed, used [both Knuth seeds](k20_validation/tail.csv) for 641–859, and minimized summed nodes divided by relative GPU throughput, subject to the exact integer product inequality. Rates above 768 were set to 0.73, 0.72 and 0.77 of the lower-width rate from the [hardware measurements](RESULTS_k20_p29_e8_pilot.md). Each row below has the five starting cherries and an otherwise continuous list from the stated floor to the prefix endpoint. No PP bonus is embedded in D.

| Floor and changes | Prefix through | Drop | Add | Resulting log | Modeled saving on 641+ jobs |
|---|---:|---|---|---:|---:|
| 127 | 733 | 701, 727 | 739, 757 | 631.3536 | 7.74% |
| 127 plus 31 | 727 | 701, 727 | 739, 757 | 628.1904 | 8.58% |
| 127 plus 23 | 727 | 701, 727 | 739, 757 | 627.8919 | 8.58% |
| 127 missing 173 and 197 | 739 | 727 | 757 | 627.4696 | 4.44% |
| 179 | 773 | 761 | 797 | 627.6870 | 2.52–3.04% |
| 211 | 821 | 809, 821 | 839, 859 | 629.6987 | 7.39–7.64% |

[The optimizer](k20_round2/portfolio.py) selects the same sets at all three width penalties. Both seeds separately agree through the 179 case. At 211 they disagree, so measure contenders there before committing. The 179 case is especially instructive. The width penalty still allows a swap to 797 against 761, and **adding 31 saves no job** in that scenario. The 625.60 target also leaves the dense no-extra selection unchanged. These percentages refer only to the specified tail window.

For the dense **701,727 → 739,757** swap I also used the four individual Metal rates reported by the project. Dividing each mean node estimate by its measured rate gives **33.66% less estimated GPU time** or **22.57% less estimated wall time** on the two changed jobs alone. This checks the direction independently of the uniform width model. It is still a projection from sampled rates.

[Lean list checks](k20_round2/Lists.lean) cover the dense passing and failing boundaries with `checkPrimeCert` at (m,k,c,d) = (627,800,1,1000). [Detailed output](k20_round2/portfolio.txt) gives each stress case. Rerun the optimizer with the actual closed set pinned, and time the changed primes on the intended GPU. No prefix assumption should become a solver claim.

## 5. Fix the PDD cache before comparing floors or power suites

**Reproduced in both directions.** [The generator](../scripts/emit_w17_sound_k20_21.py#L645) caches `synthesize_fast_pdd_log_cert` by (class size, G, threshold). Its result also depends on NQ and the factorization. A long-lived worker switching contexts can return an invalid positive or suppress a valid witness. This affects exploration in one process. I found no evidence of an invalid accepted Lean result.

[The regression](k20_round2/cache.py) uses size 10, G = 2, threshold 628. At 626.20 with base D, a cold call returns (628,0,0,1). Change D to 32D for the 512 experiment at the same target. A warm call reuses that certificate and the exact Python checker rejects it. A cold call gives `None`. Reverse the order and the valid base case now gets `None`. [The same failure](k20_round2/cache.txt) occurs with D fixed and the floor lowered to 618.

**Decision.** Key the cache by `(k, n_q, tuple(facs), g_val, b0)`, including negative entries. Alternatively isolate it per immutable context. Make the two call orders agree with cold results, and exact-check every returned positive in that regression. The boost probes in this report clear the cache per job. Fixing this takes priority over a broad automated search, even though it earns no direct nats.

## 6. Keep one Horn index per worker and dispatch small batches from it

**Two production parity checks.** Larger shards reduce repeated startup but make the slow roots in §1 harder to redistribute. The sampler demonstrates a third option. Generate the immutable sorted roots once, then dispatch many small index sets within one process. Preserve the current index-modulo-shard assignment for external accounting.

| 31 control shard | Roots | Nodes in both runs | Standalone | Search with index available |
|---|---:|---:|---:|---:|
| 0/32768 | 170 | 9,900,281 | 8.05 s | 3.56 s |
| 1024/32768 | 170 | 11,766,785 | 7.95 s | 3.43 s |

[Standalone JSON](k20_round2/control.jsonl) and [shared-index CSV](k20_round2/control.csv) agree on hash, verdict, survivor counts and W-shift counts as well. Both use the default 248 for this comparison only. Add [**3.48 s once**](k20_round2/control_build.txt) to the two in-process measurements for Horn construction, giving roughly **10.47 s vs 16.01 s** here. This tiny control includes process and machine timing noise. It does not predict a 35% production saving with large shards.

**Decision.** Start with worker-local reuse across retries, keyed by n, p, solver version and enumeration options. Reject mismatched counts or hashes. Keep a disjoint index ledger, since an additive hash alone cannot prove an exact partition. Measure peak memory, startup share and the slowest 1% of jobs against ordinary 1,024–2,048-way sharding. Keep the change only where repeated construction or stragglers justify resident memory.

## 7. Price every PP bid against the entire existing ladder before resynthesis

**Exact comparison counts and a real boost failure.** The raw multiplier for 512, 361, 529, 625, 243 and 343 together is 53,189,892,000, or **24.6971 nats**. That is a poor estimate of the net improvement. [PddScan.lean](k20_round2/PddScan.lean) decodes all 52 chunks of the working 626.20 ladder, including boost, ignition, ladder buckets and N2 tail entries. [pressure.py](k20_round2/pressure.py) reruns the strict integer product comparison from [checkPddLogCertQ](../LonelyRunner/Sieve/QuarticFlagDispatchExt.lean) on each exported row, keeping its witness parameters fixed.

| Context | Old comparisons that fail out of 2,217,847 | Affected chunks | Approximate log(D′ × NQ) needed for all old comparisons |
|---|---:|---:|---:|
| Current D at 626.20 | 0 | 0 | 626.1498 |
| Current D at 625.60 | 1,863,739 | 52 | 626.1498 |
| D′ = 32D from 512 at 626.20 | 2,179,980 | 52 | 629.6155 |
| Full six powers at 626.20 | 2,217,847 | 52 | 647.7114 |

The last column is the maximum over rows of the following threshold, with (m,u,c,d) the row's four certificate integers, s the class size and G the gcd lower bound.

```text
m log(13591409143/5000000000) − u log(1+c/d)
+ log D′ − (s−1) log G − log pddBonus(D′,s)
```

This is an approximate threshold for **reusing fixed comparisons**, before the emitter's floor margin. It is neither a minimum attainable B nor a count of independent proof failures. Serialized rows can repeat or sit behind unused guards. The [integer counts](k20_round2/pressure.txt) are exact for the exported multiset. The fixed penalty of **21.5616** leaves **3.1355**, effectively one 23. The 512-only increment is consumed entirely at the worst old row. [Resynthesizing the full suite](k20_round2/fullpp.log) at 626.20 passes 17/17 into 815 but only **3/17** into 775.

**Cross-check.** The corresponding screen moves from 466.4499 to 480.7127 across [1,539,643 entries at k = 18](k20_round2/pdd18.txt). The feedback reports successful resynthesis at 478 after failure at 476. That difference shows how much a fixed screen can overprice a new search. At [k = 19](k20_round2/pdd19.txt) the five-power screen moves 541.9500 → 559.6198 across 1,882,897 entries. [The k = 20 breakdown](k20_round2/pdd20.txt) identifies the limiting sizes and chunks.

**Decision.** Compare each subset to putting the available squarefree factor directly in Q. Run the early jumps at the proposed D′ and floor, then the remaining ladder, before crediting any net gain. For the six-power bid to beat one 23 on continuous log margin, its verified B increase must be **less than 21.5616**. It also needs to remove enough real work in §4 to pay for the extra searches and wrapper changes.

## 8. Retain the gcd's prime support when bounding PDD loss

**New inequality with integer tests.** The current [PDD bound](../LonelyRunner/Sieve/PddWaste.lean) takes a worst case separately at every prime. When a class gcd is small, a value near its lower bound may be unable to realize all those worst cases at once. The following refinement keeps track of just enough divisibility to detect that.

Let s ≥ 2 speeds share gcd g ≥ G. Write P for the product of the distinct certified primes outside D′, with P ≥ NQ. For each repeated factor pᵛ in D′ enumerate a from 0 to ⌈v/s⌉. For each choice form

```text
h = ∏ p^a
b = D′ / ∏ p^(min(sa,v) − a)
L = min over choices of b × (h × ceil(G/h))^(s−1).
```

Then **speedProd ≥ NQ × L**. To see this, choose the actual tuple a = min(ordₚ(g), ⌈v/s⌉). We have h dividing g. For w = ordₚ(g), divisibility by D′P and by gˢ gives exponent at least max(v,sw) at a repeated prime. That is at least (s−1)w + v − min(sa,v) + a, with equality before truncation. For a squarefree prime the exponent is at least (s−1)w + 1. Thus P × b × g^(s−1) divides the speed product. Round G up to a multiple of h and minimize to remove the unknown tuple. The rounded value only enters a lower bound, so it need not divide g.

[The implementation](k20_round2/pdd.py) enumerates the small exponent sets. [The test](k20_round2/pressure.py) checks 219,968 examples against lcm(D′,gˢ) and against the old lower bound. When reusing the old comparisons at **625.60**, this change alone rescues **608,471 of 1,863,739** failed comparisons, including all failures at sizes 16 and 17. With the full PP suite it rescues 157,657. The size-14 fixed threshold falls from 647.7108 to 634.8263, while sizes 9 and 10 still reach 647.7114.

**Decision.** Add a fallback witness for small G, first where the existing test narrowly fails. Cache the (h,b) table by D′ and s. Formalize the inequality and check the same rows in Lean before integrating. There is no demonstrated global bound reduction from this refinement, and its remaining large-G bottleneck argues against paying the enumeration cost everywhere.

## 9. Give the k = 19 prerequisite a tight-leaf contract for 529 and 625

**Exact obstruction and Lean implication.** The [current chains](../tools/fleet/server.py#L128) produce M = 1058 and 3125. At both moduli, the standard tuple (1,…,18) satisfies the product obstruction and is extended-improper. Consequently an assertion that **every** extended-improper residue has been eliminated at those levels is false. A run can legitimately report zero *unresolved* survivors after recognizing tight lifts. The [matrix](CHERRY_AND_PP_MATRIX_k12_k21.md) already cites the 325 theorem, so the improvement here is to encode the precise statement the run can support.

| Power | Lift factor | 18! mod power | Grid times blocked | Few-exception escape |
|---:|---:|---:|---:|---|
| 529 | 2 | 114 | 1058/1058 | None |
| 625 | 5 | 500 | 3125/3125 | None |

[The probe](k20_round2/lifts.py) tests every time by integer distance and each deleted-coordinate gcd, and checks the few-exception predicate over the prime divisors of M. The tuple represents a tight case that can be handled by a separate theorem. It is no counterexample to lonely runner.

[A cross-check of all 21 configured chains](k20_round2/chains.txt) for k = 18 through 21 found exactly these two standard-tuple obstructions. In particular, the current six k = 21 chains pass this specific screen. [The script](k20_round2/chains.py) reads the table without starting a service. It cannot rule out other families.

**Decision.** Require the bundle to distinguish strict emptiness, tight at M, and tight at an earlier divisor. [`pp19` and `gate19`](k20_round2/LeafGates.lean) prove the latter two implications for primitive counterexamples, conditional on the previous cases and exhaustive classification. The divisor version handles a solver that stops at the base power when Q ≥ 325. Replay the two explicit tuples as positive tests for tight recognition and negative tests for an emptiness claim. Do this before paying for longer factor-19 chains. This protects the preceding case needed by the k = 20 gate.

## 10. Keep a two-prime escape route for k = 18 with the existing denominator

**Exact portfolio reconstruction and Lean arithmetic.** I reconstructed the planned 74 primes from five cherries, six hybrid primes, all primes from 257 through 607 and 641, 643, 647, 661, 677, 683. The local snapshot showed 673/704 finish tasks done, with 31 outstanding on 677. The table assumes those tasks close. It does not treat completion as a proof of divisibility.

| Route | Log before extra jobs | Target | Example additional jobs | Resulting log |
|---|---:|---:|---|---:|
| Original D = 12,252,240 and just 23 from 529 | 453.528274 | 466.50 | **653, 659** | **466.500574** |
| Original D and no PP contribution | 450.392779 | 466.50 | 613, 617, 619 | 469.664119 |
| Full D′ from 289, 512, 529, 625 | 467.791031 | 478.00 | 613, 617 | 480.634265 |

For the first route, 529 dividing the product implies 23 divides it. Use 23 once in the ordinary prime list. The extra product must be at least **430,188**. The pair 653 × 659 = 430,327 is the passing pair with smallest maximum prime among the unused primes in 613–719. Its 0.000574-nat margin is small enough that rounded logarithms would be risky. [Lists.lean](k20_round2/Lists.lean) checks the original-D options with exact integer powers, including failure before the patch.

**Decision.** Benchmark 653 and 659 against 613 and 617 plus the engineering cost of a changed-D wrapper. Both options cost two new prime solves under these assumptions. The first reuses [the existing 466.50 theorem](../LonelyRunner/Sieve/StagedCellsN2Delta18.lean#L184), which requires exactly the original D. The smallest endpoint need not be the cheapest. [The search](k20_round2/portfolio.py) finds 33 passing pairs in that window, including 617 and 701. If any planned prime fails, recompute before dispatch. This is a fallback for the induction path, so it ranks below direct work on 20.

## Reproduction notes

Run from the repository root with the project's Lean dependencies built, Rust supporting edition 2024, a C compiler and Python 3.12. The [evidence directory](k20_round2/) contains source, compact outputs and logs. The first command checks recorded pilot aggregates and repeats the small numerical, cache and SAT tests. The next commands recheck the Lean files and the isolated boost chunk. They use local files only.

```sh
r=ideas/k20_round2
python3.12 "$r/verify.py"
lake env lean "$r/LeafGates.lean"
lake env lean "$r/Lists.lean"
python3.12 "$r/replay.py"
```

The larger pilot can be regenerated with the following commands. The optional trailing numbers select sample starts to repeat. For timing comparisons, match the hardware and threads. The two stride controls reproduce the index selections of production shards 0 and 1024.

```sh
python3.12 "$r/roots.py" 19 31 8 1984 48 64 4 30000 20261217
python3.12 "$r/roots.py" 19 31 8 1984 48 64 6 180000 20261217 642 1410 2562
STRIDE=32768 python3.12 "$r/roots.py" 19 31 8 248 2 170 4 30000 0 2 172
tools/solver/target/release/lr_tree_pure 19 31 --threads 4 --max-e 8 --shard 0/32768 --trace --timeout-ms 12000
tools/solver/target/release/lr_tree_pure 19 31 --threads 4 --max-e 8 --shard 1024/32768 --trace --timeout-ms 12000
```

[The boost driver](k20_round2/boost.py) uses the production region worker with a freshly computed NQ floor. The prefix c selects the coarse grid. These calls test boost rounds only. The last block regenerates the PDD data in a fresh scratch directory. The raw scans occupy about 87 MB and are omitted from the report folder.

```sh
python3.12 "$r/boost.py" 20 - 625.60 -,c815,c775,c745
python3.12 "$r/boost.py" 20 - 625.60 c775,c760,c745
python3.12 "$r/boost.py" 20 - 625.60 c775,c745 8,9,10,11,12 4
python3.12 "$r/tune.py" long 10 1
python3.12 "$r/tune.py" slow 10 1
JOBS=4 python3.12 "$r/boost.py" 20 - 625.60 c745,c710,c680
python3.12 "$r/boost.py" 20 512,361,529,625,243,343 626.20 -,c815,c775

scratch=$(mktemp -d)
for k in 18 19 20
do
  certs="LonelyRunner/Sieve/CertData${k}"
  if [ "$k" = 20 ]
  then
    certs="${certs}_626"
  fi
  lake env lean --run "$r/PddScan.lean" "$certs"/*.cert > "$scratch/pdd$k"
  python3.12 "$r/pdd.py" "$k" "$scratch/pdd$k"
done
python3.12 "$r/pressure.py" "$scratch/pdd20"
```

For the snapshot, the following read-only query returns the status fields used here. Later snapshots can differ. No fleet jobs were launched and no production source or certificate files were changed for this review.

```sql
SELECT run_id, p, count(*), sum(status='done'), sum(non_tight),
       sum(tight_only), sum(l1_covers), round(sum(wall_s))
FROM tasks
WHERE run_id IN ('k20_cherry_p29_e8','k18_fs_main','k18_fs_hyb',
                 'k18_fs_finish','k18_fs_pp')
GROUP BY run_id,p ORDER BY run_id,p
```

---

## Implementation Review & Feedback (Post-Execution)

**Overall verdict:** Round 2 was **substantially higher signal** than Round 1 — every high-priority recommendation either landed directly in Lean/Python/fleet production or prevented wasted GPU days. Below is what we executed, exact verified outcomes, and updated ground truth for Round 3.

### 1. What Landed & Worked Well

- **#5 (PDD cache bug — fixed immediately):** Fixed `_PDD_LOG_CERT_CACHE` in `scripts/emit_w17_sound_k20_21.py` to key by `(k, n_q, tuple(facs), g_val, b0)`. Both call orders (`strong -> weak` and `weak -> strong`) now match cold calls identically and pass `_fast_check_pdd_log_cert_q`. Huge catch — prevented silent cross-context corruption.
- **#9 + #3 (`LeafGates.lean` — adopted & built):** Integrated cleanly as `LonelyRunner/Sieve/LeafGates.lean` (`lake build` green, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`). Catching that `k = 19` `529`/`625` have `std` as an extended-improper survivor (requiring `TIGHT` at `Q >= 325`, not strict `EMPTY`) prevented a real contract bug.
- **#1 (`k = 20, p = 31` at `--q0 1984 --max-e 8` — STRONG GO, full burst live):**
  - Local tight-root check verified both `std` (`18428/32768`, closes at `1984 >= 1901`) and `u19Base` (`18446/32768`, closes at `3968 >= 2081`) close `TIGHT` with `0` non-tight survivors (`44.3s` and `40.6s` at 4T).
  - Unbiased `128`-shard (`0.39%`, `21,748` roots) Sailbox pilot (`k20_cherry_p31_e8_pilot`): **128/128 `EMPTY`**, `0` survivors, `0` timeouts, `0` bad, `$0.039` spend (`~3.1%` heavy-tail cluster of ~310–335M-node roots closed cleanly in `91–161s`).
  - Full `2,048`-shard burst (`k20_cherry_p31_e8`, 16× 8v Sailboxes, `LR_TIMEOUT_MS=1800000`, `--max-usd 20`) **FINISHED 2,048/2,048 (`2` `TIGHT`, `0` failed, `0` bad, `4h 18m` wall, `$7.79` total spend)** — **`k = 20, p = 31` (`+3.434` nats) is CLOSED** (`6` closed `k = 20` cherries `{29, 31, 37, 59, 73, 79}` = `+23.15` nats!).
- **#2 (`k = 20` `625.60` rescue — 100% BUILT & AXIOM-VERIFIED!):**
  - Ported automatic failed-region retry fallback (`extended_budget=True` + boost `W`-quartering) into `scripts/emit_n2_delta_k18_21.py` — automatically rescued all 5 failing R02 regions (`775 -> 745`) with zero manual tuning.
  - Synthesized (`86.0m`, 4 workers), packed (`56` chunks / `471.1 MB` `.cert`), built (`22m 31s` at `<= -P 2`), and axiom-audited **`LonelyRunner/Sieve/StagedCellsN2Delta20_625.lean`** (`B = 3128/5 = 625.60`, `-2.40` nats below `628.00`, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]` + `native_decide`).
  - Also built & verified **`StagedCellsN2Delta20_626.lean`** (`626.20`) and **`StagedCellsN2Delta21_720.lean`** (`725.00 -> 720.00`, **`-5.00` nats**, 78/78 chunks PASS, `0 sorry`!).
- **#4 + #10 (Hardware tail optimizer & `k = 18` closure — landed + Lean pre-flight guardrail added):**
  - Generalized `portfolio.py` into `scripts/optimize_tail_portfolio.py` (`k = 18..21`, exact `checkPrimeCert` integer checks, `nw12 -> nw14` cliff) + `ideas/RESULTS_tail_portfolios_k18_k21.md` (28 Lean-verified boundary lists).
  - Added permanent Lean pre-flight guardrail `LonelyRunner/Sieve/PlannedCerts.lean` + `scripts/check_fleet_plan_lean.py` so every planned fleet run is type-checked directly against `StagedCellsN2Delta{18..21}` before queueing.
  - **`k = 18`:** `k18_fs_finish` finished **704/704 (`0` bad)** and `k18_fs_close` (`{619, 701}`, `-21.6%` cheaper than `{653, 659}`) finished **128/128 (`0` bad)**. Exported & verified **`proof_bundles/k18/`** (`BUNDLE VERIFY PASS`, `14/14 SHA256SUMS OK`) and built **`LonelyRunner/EighteenRunnersN2.lean`** proving **`LonelyRunnerConjecture 18`** and **`∀ k ≤ 18, LonelyRunnerConjecture k`** end-to-end (`0 sorry`, `0` errors).
  - **`k = 19`:** Swapped tail (`Drop {631, 647, 653} -> Add {659, 661, 683}`) + 11 missing `127..199` primes queued & Lean-verified (`log = 548.90 > 542.00`).
- **#7 (PDD PP cost screen — confirmed & locked in strategy):** Full-ladder synthesis independently confirmed `k = 18` boosted-`D'` PP stalls at `484 -> 482` (`s >= 2` PDD softening eats `10.6–23.1` nats across `k = 18..21`), permanently shifting our strategy away from `D'` prime powers (`2^a, 3^a, 5^a, 7^a`) to **penalty-free `Q` factors** (`23` from `529`, `29` from `841`, cherries, and semiprime disjunctions).

### 2. What We Skipped & Why

- **#6 (Shared Horn index in `lr_tree_pure`):** Skipped — switching `k = 20, p = 31` from `32,768` to `2,048` shards (`~173s`/shard) already cut Horn startup + RPC from `43.4%` to `< 4%` with zero solver changes.
- **#8 (Prime-support PDD refinement):** Skipped for now — rescues `33%` of failed fixed comparisons at `625.60`, but large-`G` sizes `9–10` remain pinned at `647.71` (no global bound drop yet).

### 3. New Capabilities Now in Main (Updated Ground Truth for Round 3)

1. **Updated verified analytic floors (`k = 18..21`):**
   - `k = 18`: `466.50` (`StagedCellsN2Delta18`; raw N2 probe reached `466.00`, failed `465.00`)
   - `k = 19`: `542.00` (`StagedCellsN2Delta19`; raw N2 probe passed `540.50`, not yet packed)
   - `k = 20`: **`625.60`** (`StagedCellsN2Delta20_625`, built & verified! `626.20` also verified)
   - `k = 21`: **`720.00`** (`StagedCellsN2Delta21_720`, built & verified! `-5.00` nats — drops `{821, 823}` for `-19.4%` tail savings even without PPs/semiprimes)
2. **Units-only semiprime disjunction gates (`LonelyRunner/Sieve/SemiprimeDisjunction.lean` + `--units-only` in `lr-solver`/`lr_hybrid`):**
   - Pure-kernel Lean proof (`0 sorry`, standard axioms) that units-only `M = p * q` (`gcd(v_i, pq) = 1`) proves `p | speedProd v \/ q | speedProd v` (`+ln(min(p, q))`), including `WeightedShiftC2`, `k = 20` `u19Base`, triangle `{pq, pr, qr}`, and direct `W17QuarticPrimeCert` lifting (`primeCert_of_prod_le`).
   - Metal GPU A/B probes confirmed `k = 21: 23*29 = 667` is **`4.5×` cheaper/nat** than `839`, and `k = 20: 23*31 = 713` is `1.79×` cheaper/nat than `757` (though redundant once `k20_cherry_p31_e8` closes `31`!). Note `2k + 1` primes (`37` at `k = 18`, `41` at `k = 20`, `43` at `k = 21`) cause severe resonance blowups in `p * q`.
3. **Solver upgrades landed in main (`d650ccf`):**
   - `SatLift-CostBox-Clauses` (`sat_lift.rs`: `43×` faster `×3` SAT on `p = 37`, `11×` on `p = 41`).
   - `CosetShape-WShift` (`LR_COSET_WSHIFT=1`: `2.5×` faster `k = 20 p = 127` mixed `3,2,2,2,2`, pure-kernel `WeightedShiftCoset.lean`).
4. **Pure-kernel Lean path (eliminating `native_decide`):**
   - `QuarticN2KernelInit.lean` (`Init`-only `letNat` CBV + unreduced `QPos` + table deduplication) runs `decide +kernel` at **2.1–2.8× `native_decide` wall time** and `~0.8–1.5 GB` RSS (`0` axioms), projecting `~35–65 min` across all 141 Wave N2 chunks once emitted as flat `Init`-only records instead of `include_str` `ByteArray` blobs.
   - `LaneFarkasVM.lean` + `emit_lane_farkas.rs` showed **STRONG GO for pure-kernel `k = 7..11`** (~1h on 16c, beating `k <= 10`), **NO-GO for `k = 12`** (`700–1,400` CPU-h).

**High-value targets for any Round 3:**
1. Can `k = 20` descend below **`625.60`** (using `extended_budget` + quartering + `aniso` or a new relation-cap/stage-2 lever) enough to drop `p = 727` (`~0.96` nats needed with `31 + 23`, or `~3.2` nats with `31` alone)?
2. Can `k = 21` descend below **`720.00`** (e.g. `715–718`, which together with `23*29 = 667` or `529` would drop a **second** `800+` tail prime!)?
3. Any `k = 20` / `k = 21` Band-2 cherry or `lr_hybrid` floor prime (`p = 127..179`) bottlenecks worth addressing before the GPU fleet reaches `k = 20`.
