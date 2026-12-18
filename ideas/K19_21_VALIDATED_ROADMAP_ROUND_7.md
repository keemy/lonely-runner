# Round 7 · k = 19–21

I used commit `61e60f0` and the updated [Round 4](K19_21_VALIDATED_ROADMAP_ROUND_4.md), [Round 5](K19_21_VALIDATED_ROADMAP_ROUND_5.md) and [Round 6](K19_21_VALIDATED_ROADMAP_ROUND_6.md) implementation reviews. The three verified bounds are **535.90, 621.50 and 715.50**. Round 6’s three Phase 2 changes and smaller initial tail cuts are in the baseline. Its CUDA momentum experiment lost the node savings to arithmetic cost. Here I use elapsed time as the main performance test.

**I would implement #2 first and prioritize #4 on the proof side.** The exact pair routine produced the largest measured end-to-end gain. The charged six-coordinate certificate addresses the two specific 535.00 failures. I also checked the actual 529.45 retirement threshold. The high-W boost can be made to pass there under explicit stronger caps, while the final interval around W = 1 remains open. **No new global bound or prime retirement is claimed.**

### Priority by expected value

Section numbers below are stable experiment IDs. This table ranks the recommendations after validation.

| Rank | Section | Recommendation | Strongest evidence or limit |
|---:|---:|---|---|
| 1 | 2 | Enumerate two-free completions by bitset intersections | 4.18× total CPU on 15 items, output parity |
| 2 | 4 | Price the missing fifth row in the SOS proof | Six blocker orbits, both 535.00 regions pass conditionally |
| 3 | 1 | Use 329 across k = 21 rank five | Zero admitted bases and both high-weight regions replayed |
| 4 | 5 | Reuse the pair routine inside the three-free recursion | 11.4–14.4× first lift on three roots |
| 5 | 8 | Broaden the k = 19 cap reduction and test 8 and 9 together | Both high-W regions replayed at 529.45 under the proposed table |
| 6 | 12 | Try the k = 21 final step with just the GE cascade | Existing table passed Lean on W = [0.975, 1] |
| 7 | 3 | Include 9 and 10 in the k = 20 cap sweep | 614.95 terminal test passed, boost still open |
| 8 | 7 | Prevent rational comparison overflow in the generator | Reproduced a reversed comparison |
| 9 | 6 | Transpose the two-free lift | 13% incremental Phase 2 saving |
| 10 | 9 | Separate the 618.09 route using 23 | Three regional checks passed, divisibility costs unresolved |
| 11 | 11 | Keep signed fifth-row terms | Improved 55 bounds without moving the closest margin |
| 12 | 10 | Screen cheap packed hit masks at 701 and 823 | Below the requested threshold, skip the port |

**Reading the evidence.** A synthesis pass means Rust emitted a witness. A regional Lean pass checks that witness with the named cap table, prior and NQ floor. A prime-list pass checks the last arithmetic implication. None supplies the other rounds, all W intervals, the relation-cap hypothesis or the needed prime proofs. Solver times are local CPU measurements with overlapping background work. See [replay commands](k19_21_round7/README.md) and the [audit](k19_21_round7/audit.py).

## Start with the right jobs

The three next-prime labels in the Round 6 directions are stale. **653, 751 and 857 are already absent** from the [three lists](../LonelyRunner/Sieve/PlannedCerts.lean) attached to the new endpoints. Use `k21_715_primes` here. The older `k21_base_primes` still contains 859. I used 701 and 823 for solver comparisons as requested, even though they too are absent from those particular lists.

[Lists.lean](k19_21_round7/Lists.lean) passed all 18 checks against the project's `checkPrimeCert` and actual lists. Each row holds all other primes fixed.

| k | Remove | Log product after removal | Tested pass | Tested failure | Largest removal at the suggested floor |
|---:|---:|---:|---:|---:|---|
| 19 | 661 | 529.457110 | **529.45** | 529.50 | 619 at 529.50 |
| 20 | 739 | 614.955731 | **614.95** | 615.00 | 691 at 615.00 |
| 21 | 839 | 708.881084 | **708.88** | 708.89 | 839 at 708.88 |

For k = 20 replacing 739 with a single 23 would pass at **618.09** and fail at 618.10. For k = 21 replacing 839 with either 23 or 29 passes at **712.00**. At 712.02 the 23 branch already fails. I give no double credit for 529 or 667. The portfolio optimizer's [defaults](../scripts/optimize_tail_portfolio.py#L129) still use older floors and exclusions. In particular, 233 now appears in the k = 19 list and 31 in k = 20. Use the exact lists for a cost comparison. The arithmetic alone does not retire any further prime.

## 1 · k = 21. Lower the entire rank-five plateau to 329

**First try this table in a full ladder.** In [the current table](../LonelyRunner/Sieve/GenumCapsN2_K21_R5.lean) support 10 has 494 and supports 11–20 have 539. I ran [the enumerator](k19_21_round7/enum.sh) from scratch with `n=20, r=5, gmin=330, --thmk` for all eleven. [Raw cell records](k19_21_round7/enum/) total **280 profiles, 1,099,999,774 leaves, zero admitted bases and zero orbits**. Sum of per-cell times was 210.35 seconds. The 329 is a ceiling established by the cutoff. No search for the true maximum was needed.

I used the same two high-W intervals implicated by the k = 19 wall. Both use the step **860 → 800**, final target 708.88. This is a test of a specific intermediate jump, worth separating from the final target.

| W | Old table, extended retry | 329 table | Rebound Lean check |
|---|---|---|---|
| 2.55–3.10 | fails, grouped cap 539 | passes, 1 interval, 24.55 s | pass, 7.95 s |
| 3.10–3.80 | fails, grouped cap 539 | passes, 2 intervals, 24.16 s | pass, 12.04 s |

The group printed at support **8** takes a maximum over multiple supports. Tightening just the printed cell would miss the cause. Check the [paired output](k19_21_round7/boost.log). I regenerated the Lean input with [the actual changed table](k19_21_round7/Caps.lean) and [checked it](k19_21_round7/check.sh). Changing the numeric override alone leaves the emitted Lean identifier pointing at the old table. The table sanity theorem used no axioms. As in the existing pipeline, the enumeration supplies external evidence for relation caps. A region check leaves the relation-cap hypothesis and every other ladder obligation in place.

**At the prime threshold** the old table failed **709 → 708.88** on W = [0.975, 1], ending at (5,11), 539. With 329 and the three-cut GE cascade, the same last interval closed in 8 layers. The first rank-six rejection at support 20 disappeared under ordinary subdivision. I got passes with both 10 steps / 4 digits (92.63 s) and 16 / 7 (133.01 s). I ran Lean on the **16 / 7** witness, which passed in **98.42 s**. The [old run](k19_21_round7/terminals.log) used an empty GE sequence. A matched control in #12 separates the two effects. The boost pairs above isolate the table change.

## 2 · Replace the two-free leaf search with exact set intersections

**Best measured solver return.** On 15 complete CPU work items at k = 19, Phase 2 fell from **15.578 to 2.166 s (7.19×)** and the whole solve from **17.624 to 4.219 s (4.18×)**. Each number sums per-shard means of two runs per version, interleaved forward and backward, one thread, GPU off. All four variants matched on every non-timing field, including L1 hash, cover counts, tree/census split and verdict. These are a deliberately mixed sample with several expensive trees. Twelve shards recur from Round 6 and three are additional. This is not a fleet cost estimate.

| p | Shards | Current Phase 2, ms | Pair search, ms | Current total, ms | Pair total, ms |
|---|---:|---:|---:|---:|---:|
| 239 | 7 | 5706 | 820 | 7488 | 2608 |
| 229 | 3 | 807 | 168 | 1016 | 379 |
| 233 | 5 | 9065 | 1178 | 9120 | 1232 |

[Patch generator](k19_21_round7/hybrid.py) · [Rust implementation](k19_21_round7/pairs.inc) · [runs](k19_21_round7/held.log) · [reducer](k19_21_round7/summary.py)

Keep [two_ok](../tools/solver/src/bin/lr_hybrid.rs#L4792) as the early rejection test. At a surviving leaf with exactly two free coordinates and at most 1024 candidates, current [cover_uncov_times](../tools/solver/src/bin/lr_hybrid.rs#L4683) scores individual candidates against every miss, sorts, constructs residual vectors and recurses. Replace just this call with a search on two bitsets A and B of possible residues.

1. Intersect the masks of all missed times and emit each singleton. Exclude these residues from both halves of every pair. A pair containing one is redundant. The current sorted search tries every singleton first and forbids it thereafter.
2. Require A to hit the first miss. For each later mask C split into the disjoint products **(A ∩ C) × B** and **(A ∖ C) × (B ∩ C)**. Skip the split if either side already lies inside C. Empty sides die immediately. Every ordered cover follows exactly one branch.
3. At a leaf emit the product. Only if both entries hit the first miss can the reverse orientation also appear. Keep the smaller index first in that case. A diagonal would be a singleton already removed. Preserve callback cancellation, the empty-miss case and the general fallback. This implementation assumes the fresh, empty forbidden set at the outer call.

**Child-level check.** [The test](k19_21_round7/pair_test.inc) compared sorted output multisets including multiplicities against stock on **3,000** deterministic sets across 10 configurations, n = 6–20, e = 1–3. There were 2,214 infeasible sets, 10 empty completions, 5,760 singletons and 339,648 pairs. It also checked callback cancellation and independently enumerated every pair for the two small configurations. All 16 tests passed. The misses must be a set, as in the solver. A first test with duplicate times exposed the stock cardinality guard counting duplicates. I fixed the generator to sample the production domain.

## 3 · k = 20. Include supports 9 and 10 when lowering the plateau

The nine obvious 589 entries at 11–19 leave **574** at support 10, then **432** at 9. With just the nine substitutions, the **615 → 614.95** last interval failed at (5,10) even at 16 steps and 7 digits. I enumerated **all eleven supports 9–19** at gmin 330. The [records](k19_21_round7/enum/) total **285 profiles and 1,586,513,113 leaves**, zero admitted bases and zero orbits, 309.71 summed seconds. The broader 329 table passed that same W = [0.975, 1] interval in four layers at ordinary 10 / 4 settings (28.19 s). Lean replay with the broader table passed in **106.99 s**. The existing table failed at (5,11).

The earlier **775 → 745** boost still fails on W = [2.55, 3.80]. The maximum in the failing group moved **589 → 574 → 329**. I tried both precision 16 / 7 and replacing the two regions by N2. Neither closed them. At k = 19 the analogous **655 → 618** tests at 529.45 also failed in both modes. The printed maximum alone does not identify the failing member. The [fallback](../tools/n2synth/src/solver.rs#L1178) eventually tests individual members.

## 4 · k = 19. Pay explicitly for the fifth row in a six-coordinate SOS certificate

**This recovers the exact two failed regions from the screenshot, conditional on a new soundness lemma.** [Instrumenting the individual fallback](k19_21_round7/diagnose.sh) at 529.45 traced the first failure to support **18**. The [group label](k19_21_round7/diag.log) was 8. At 535 I then changed only (5,17) from 752 and (5,18) from 792 to **699**. On the same 655 → 618 step both old regions failed, both new ones passed, and the two regenerated Lean regions passed with [the 699 table](k19_21_round7/Wall.lean). Synthesis took 13.21 and 9.38 seconds, Lean 9.81 and 7.23. The [sweep](k19_21_round7/wall.log) failed again at 534 and at every lower target tested. This is a repair of the known obstruction. It does not establish 535 or retire 661.

### Why threshold 699 is interesting

I enumerated at 550 and retained [the actual orbit representatives](k19_21_round7/orbits/). Above 699 exactly **six** need new treatment, one of determinant 752 and five of determinants 704, 728, 744, 776, 792. The first four rows are independent triples on just six coordinates. The last row touches every other active coordinate. The full SOS search faces a kernel of dimension 12 or 13. The four-row restriction has dimension **two**, within the current generator's range.

Applying the existing theorem to the restriction directly would be wrong. [IsGreedyOddBasis](../LonelyRunner/Sieve/GenumCaps.lean#L58) includes a spanning requirement, and [the SOS theorem](../LonelyRunner/Sieve/RelationCapsCore.lean#L2164) assumes *all* odd ternary relations are supported on its active coordinates. The fifth row itself violates this. Here is a way to account for it.

Write the fifth row as (q,b) with six inner coordinates and a tail padded by zeroes up to n. Put u = weight(b) = a − 6 and m = n − 6. Let K be the two-row integer kernel of the four-row restriction. Work in the representative's signed and permuted coordinates. The full spanning hypothesis implies that an odd relation (h,β) is a rational combination of the first four rows and the fifth. Consequently β = λb. Since some b entry is ±1 and β is ternary, **λ ∈ {−1,0,1}**. For λ = 0 the old core argument applies. Otherwise weight(β) = u and **Kh = λKq**. For the negative Fourier orientation negate both h and β.

The [grid sum](../LonelyRunner/Sieve/RelationCapsCore.lean#L2540) already provides the exact contribution. Keep the existing checks for strips, positive semidefiniteness and even total weight. In the sum over nonzero β, replace the claim that every term is nonpositive by the following upper bound for each canonical Fourier term (h,f,g).

* For even weight(h) + u there is no exceptional odd term.
* Otherwise for each sign λ with Kh = λKq add the positive part of **(g + (m − tVal − 2u) f) (−1/2)^u**, multiplied by 1 for zero h or 2 for nonzero h. Both signs count when Kq vanishes.
* Check that the old main objective plus these charges is strictly negative. For β = 0, the old [span argument](../LonelyRunner/Sieve/RelationCapsCore.lean#L2652) survives because λ must be zero. In the nonzero sum, bound the exceptional indices by the sum over the two distinct candidates b and −b. The common grid size N cancels.

[Exact results](k19_21_round7/charges.csv) use columns n, a, Gram determinant, core size, u, matching signs, original objective, added charge, upper bound. For the six blockers the largest charge is **0.010174 rounded up** against an original objective of about −2.0331. Even the least negative adjusted value is below **−2.0229**. Across all **39** representatives found at n = 18, a = 13–18, g ≥ 550, the weakest result is below −1.8906. The same calculation at n = 19, a = 9 covers **both** 200 and 312, with worst adjusted objective below −4.607. This gives a specific next target for k = 20.

The [Rust search](k19_21_round7/prefix.inc) uses checked arithmetic and calls the existing SOS verifier on the core. [Charge.lean](k19_21_round7/Charge.lean) independently recomputes the exceptional sum. To integrate, prove the altered grid inequality, then transport the fifth row and the four-row span together under the full orbit's signed permutation. Keep the original branch for ordinary certificates. A matching determinant alone does not identify a core. Verify orthogonality and rank or a nonsingular minor in the transported representative.

**Independent Lean replay passed.** All 41 numeric examples passed in 83.28 s across eight distinct encoded cores. Each invokes the ordinary FastGenum SOS checker and checks the adjusted upper bound for equality with the Rust fraction and strict negativity. These are `native_decide` computations. The missing theorem is about which terms may contribute in the first place.

## 5 · Use the same pair routine below the first choice in a three-free lift

The first optimization leaves the general recursion alone. There is another large return inside it. When [the recursive cover routine](../tools/solver/src/bin/lr_hybrid.rs#L4683) gets down to f = 2, invoke the pair routine with an [adapter](k19_21_round7/tail.inc) for the existing prefix and forbidden set. Filter emitted residues against forbidden, append them to the chosen prefix, call the visitor and restore the prefix even on cancellation. Checking forbidden only on output is valid. Whether one of the two selected residues alone covers all misses depends only on that residue. A forbidden third residue does not make an allowed pair redundant.

I captured the first length n − 3 root in three real Phase 1 items. I ran **every assignment of its first lift**, with stock and modified versions in reversed order on repetition. The [raw timings](k19_21_round7/full3.csv) include the visitor, total, two additive 64-bit checksum halves and completion counts by number of residues added. All checks agreed.

| k, p | Children | Current first lift | Recursive pair tail | Speedup |
|---|---:|---:|---:|---:|
| 19, 229 | 174,594 | 2.784 s | 0.193 s | 14.4× |
| 20, 211 | 312,889 | 3.728 s | 0.307 s | 12.2× |
| 21, 211 | 794,873 | 7.041 s | 0.620 s | 11.4× |

I also ran the whole tree for the saved 15-coordinate p = 229 root with all three changes. I stopped it after more than eight minutes without an outcome. That negative result is important for portfolio decisions. The almost 795k emitted children in the p = 211 test likewise make the first-lift figure insufficient to justify a swap. [The harness](k19_21_round7/three.inc) stops before canonicalization and deeper lifts. A good next measurement is downstream time on those exact children. For a production implementation, pass indices directly to the adapter to avoid searching the sorted candidate array again. Keep the current f > 2 pivot rule initially.

## 6 · Transpose the lift with two free coordinates as well

Reuse the [one-free ordering](../tools/solver/src/bin/lr_hybrid.rs#L4844) and compute a mask of times for which each variable is the last possible hit. A branch now needs a fixed-size missing-time bitset and a stack of mandatory misses. On choosing a bit, subtract its coverage, push just the still-missing times that expire at this variable and run the two-free feasibility filter if needed. Restore the saved stack length on return. At a leaf call the exact pair routine. Every initially uncovered time starts on the stack, and every other missed time expires exactly once. The [generator](k19_21_round7/static.py) keeps the dynamic fallback outside the fixed widths. Guard `two_ok` on empty inputs. The first experimental run caught its access to element zero.

**Incremental value over #2.** [A second 15-item run](k19_21_round7/static.log) measured 15.247 → 2.210 → **1.916 s** for Phase 2 and 17.391 → 4.310 → **4.005 s** end to end. This is an extra 13% of Phase 2 or 7% of total elapsed time. The two incremental changes together delivered **4.34× overall** here. Non-timing fields agreed and the 16 tests passed. In [isolated root runs](k19_21_round7/flat.csv) at 239, 229 and 233, level counts and canonical checksums matched. Treat the smaller gain as secondary to the leaf replacement.

### Where to deploy #2 beyond k = 19

[Eleven real roots](k19_21_round7/inputs/) with two free slots were run through the complete CPU lifting tree. The [record](k19_21_round7/transfer.csv) compares stock and #2 alone, two passes per root with identical summed canonical hashes, node counts and outcomes. The four batches closed. This is evidence for extending the dispatch to k = 20 and 21. It covers an intentionally difficult root type.

| k, p | Roots | Stock ms | Pair ms |
|---|---:|---:|---:|
| 20, 239 | 2 | 369 | 33 |
| 20, 269 | 3 | 899 | 80 |
| 21, 239 | 3 | 667 | 70 |
| 21, 281 | 3 | 2312 | 182 |

## 7 · Fix a real rational comparison overflow before searching deeper SOS certificates

The standard [Ratio.lt and Ratio.le](../tools/genum/src/thmk.rs#L101) cross-multiply in signed 128 bits. My first checked build stopped in `thmk_deg2::fixup_exact_sos`. I then [captured an actual reversed decision](k19_21_round7/overflow.log). The numerators **11308313265766391983** and **1449329289071853059** share the positive denominator **29268000000000000000**. The first fraction is larger. Its wrapped cross product is negative, so the unchecked strict comparison returns true.

Use `checked_mul` for the common case. On overflow compare Euclidean quotients, reversing order after each reciprocal, as in [order.inc](k19_21_round7/order.inc). With positive denominators this handles negative numerators as well. Assert the denominator invariant and add the captured pair, reversed order and equality as regression tests. Build the search with overflow checks for the remaining arithmetic. I used the corrected comparison in the 41-core experiment and kept the solver source untouched. The wrong comparison affects a search decision. It supplies no evidence of a false Lean theorem.

## 8 · k = 19. Use the charged core on the entire plateau, then split off support 8

This is how to get past the 534 failure of the two-cell experiment. The distinction between the tested tables matters.

| Table | Target | 655 → 618 across W = 2.55–3.80 |
|---|---:|---|
| 699 on 17,18 only | 535 | Both pass Lean |
| 699 on 17,18 only | 534 | Both fail synthesis |
| 549 on 9–18 | 534 | Both synthesize |
| 549 on 9–18 | **533** | Both pass Lean |
| 549 on 9–18 | 532 | 10 passes with 13 intervals, 11 fails |
| 549 on 9–18 | 531 | Both fail |
| 349 on 8, 368 on 9, 549 on 10–18 | 529.45 | Both fail at support 10 |
| **349 on 8, 368 on 9–18** | **529.45** | **Both pass Lean**, two intervals apiece |

[Wide table](k19_21_round7/Wide.lean) · [Low table](k19_21_round7/Low.lean) · [individual failures and successful witnesses](k19_21_round7/low19.log) · [Lean replay](k19_21_round7/lowcheck)

The 549 sweep covered **280 profiles, 1,868,711,845 leaves** for supports 9–18. There are no admitted bases at 9–12. All 39 orbits at 13–18 are covered by the calculations in #4. At 533, Lean took 5.69 and 5.07 seconds. At 529.45, the lower table's two requested boost regions took **16.54 and 9.43 s** to synthesize, then **7.83 and 6.14 s** to check. The cap hypothesis is still conditional. In particular, do not merge a maxg edit before validating the exceptional-row lemma.

At support 8 I found [six orbits](k19_21_round7/low/g18-8-summary.json) with the ordinary mOut refuter, all refuted at cutoff 350. Support 9 has [three unrefuted orbits](k19_21_round7/low/g18-9.json), so 368 itself is available without the new lemma. The last W = [0.975, 1] request **530 → 529.45** with the 368 table failed at that support. Apply the exception calculation once more to attack that last interval. For **356, 361 and 368** the [adjusted objectives](k19_21_round7/try9.csv) are all strictly negative. The weakest is −6920969/65040000. The [two support-ten cases](k19_21_round7/low10.csv) also passed, including determinant 408 with the much smaller margin **10143139/130080000**. These five arithmetic checks passed independently in Lean. Rounding the charges to a coarse uniform bound across all u could easily lose that margin.

## 9 · k = 20. Split the 23 branch from the pure 739 retirement

**Use 618.09 for the immediate analytic pilot if 23 can be supplied.** With only the zero-orbit 329 table from #3, [all three sentinels](k19_21_round7/soft.log) passed. The two high-weight 775 → 745 regions took 5.79 s and 0.54 s, then the 619 → 618.09 last interval took 23.84 s. [Lean](k19_21_round7/softcheck) passed all three in 4.08, 3.60 and 68.20 s respectively. This is a 3.41-nat target. The economic condition is that the extra proof of 23 and any remaining dependencies cost less than the avoided 739 job. A run at 529 must provide the actual divisibility implication used in the portfolio. There is no blanket credit for an extra copy of 23.

For the **pure 614.95** route, I also searched with cutoff 200. Supports 10–19 covered 1,403,216,992 leaves with zero orbits. At 8 all four orbits were refuted by the existing method. At 9, the two remaining representatives are exactly the n = 19 cases in #4. The [controlled ladder probes](k19_21_round7/bridge.log) at 614.95 move the failing individual from 8 to 9 by replacing 312 with 199 at support 8. With the conditional 199 on all twelve supports, both groups pass rank five and stop at **(6,19), 53510** on individual fallback. A separate exploratory rank-six run for n = 20, a = 20 at cutoff 43,000 was stopped before it produced a cell record. I have no improved rank-six cap to report. For this k = 20 route the corresponding job would need n = 19, a = 19.

## 10 · Full-support screen at 701 and 823

**Keep the production settings for now.** I tested a cheap alternative to dense momentum. Retain two packed masks of the previous step's zero-hit and multi-hit times. Ignore a requested increase if the same time was multiply hit one step earlier. In arm 34 also suppress the reverse switch. Keep the original weight/gain machinery and use a shift growing every four iterations. Arms 34 and 39 both avoid per-time velocity arrays. In these arms the [generator](k19_21_round7/cover.py) changes the weight proposal after the real hit masks have been used for feasibility checks. The new proposals still feed the ordinary integer gain computation.

| Test, time relative to stock | k = 20, 701 | k = 21, 823 |
|---|---:|---:|
| Arm 34, 6 pilot subtrees each, 10 remaining | 0.936 | 0.871 |
| Arm 34, 8 different subtrees each, 11 remaining | 0.949 | 0.842 |
| Arm 39, same deeper sample | 0.949 | 0.843 |
| Arm 37, deeper sample, nodes only | 0.904 | 0.809 |
| Arm 37, deeper sample, time | 1.001 | 0.913 |

At best on the deeper sample this is **1.19× CPU**, short of the 1.3× gate. There is no GPU measurement. The [other screen](k19_21_round7/pilot.sh) tried 20 shift variations and 12 branching/order alternatives. In particular the best shift-only pilot, arm 16, failed to beat stock at 701 on the deeper sample. I would keep the matching harness for future ideas and skip a CUDA port of all these variants.

[Sampling](k19_21_round7/sweep.sh) takes a deterministic single path above the chosen depth, retaining skipped siblings in forbidden, and times the complete subtree below it. Every matched run compared the prefix, coverage and forbidden masks byte for byte. Every measured subtree was empty. These are **not complete shard verdicts**. In a separate [positive control](k19_21_round7/control) with sampling disabled, arms 0, 16, 34, 37 and 39 found identical L1 counts (9,932), L1 hashes and two survivors on the same n = 11, p = 151 item. The CPU times in the table exclude process startup and average the repeated stock controls per task before summing.

## 11 · Keep the sign of the fifth-row contribution when a crude bound misses

There is a sharper variant of #4 with a small implementation cost. If Kh = λKq for λ = ±1, then h − λq belongs to the four-row span by rank and orthogonality. Since the fifth row is an actual relation, **(h, λb) is guaranteed to be a relation**. This converse lets the proof extract the two exceptional tail terms *before* discarding the remaining nonpositive terms. Sum their signed coefficients, including those of even total weight. Continue to bound every other nonzero tail term by zero. This requires a verified fifth row, as opposed to just an upper bound on its outer weight.

An [independent exact rational calculation](k19_21_round7/signed.py) decoded the Fourier coefficients of 89 representatives at n = 18 and reproduced every positive-part charge. Keeping signs strictly improved **55 of 89** upper bounds. For support 12, determinant 456, the correction changes from 0 to **−249560779/520320000**. For support 13, determinant 464, it changes from +1623/32000 to **−192464359/1040640000**. [All rows](k19_21_round7/signed.csv) give n, a, determinant, positive-part loss, signed correction and adjusted objective.

There is no extra cap reduction to book from this experiment. It left the closest support-nine and support-ten margins unchanged. Implement it if a future orbit barely misses or if extracting the two terms directly is easier in Lean. The positive-part tests were checked numerically in Lean. This signed refinement was checked with exact fractions in the separate script.

## Updated boundary of the k = 19 proposal

I completed the lower-threshold experiment after the first 41 checks. The [support-nine](k19_21_round7/try9.csv), [support-ten](k19_21_round7/low10.csv), [11–13](k19_21_round7/low11-13.csv) and [14–18](k19_21_round7/low14-18.csv) batches account for **89** representatives, including all **83 above 368** at supports 9–18. I used 350 as the cutoff except for 369 at 10 and 11. The [supplemental 350 sweep](k19_21_round7/low350/charges.csv) on 10 and 11 added determinants 360 and 368. All seven supplemental rows, including five repeats, passed the same numeric checks. This makes 349 throughout 9–18 a defensible **conditional** test table. The larger and smaller searches overlap. In particular, counting these as dozens of additional independent orbits would exaggerate the evidence.

* On the 368 table the two neighboring boost regions [2.10, 2.55] and [3.80, 4.65] also [synthesized](k19_21_round7/f19.log). The two final intervals immediately around W = 1 failed at support 9, both for 529.45 and in [a separate test at 533](k19_21_round7/mid19.log).
* [Lowering to 349](k19_21_round7/lower.log) moved the last failure to support 8 on [0.975, 1]. [Moving the prior to 529.55](k19_21_round7/frac.log) with 14 bisections and six significant digits still failed on both sides of 1. In the [raw support-eight enumeration](k19_21_round7/raw58), the next determinant below 350 is 334. Testing [334 on 8 alone](k19_21_round7/334.log) while holding 9–18 at 349 moved the failure back to 9.
* **Joint reduction of 8 and 9.** At 8 the three largest remaining raw values are 334, 331 and 322. Only 322 has the different profile [3,3,5,5,5] among those three. The [cutoff-330 run](k19_21_round7/joint/g18-9.json) at support 9 exposed one additional orbit at 344. Its adjusted objective was −68416559/13008000. Lean checked [all four](k19_21_round7/joint/charges.csv) in 11.32 s. The 329 test at 9 therefore has the same conditional status as the 349 test.
* **The joint run moved the failure to (5,10).** I kept 334 at support 8, 329 at 9 and 349 above it. [The left final interval](k19_21_round7/joint/terminal.log) failed at support 10, d = 349. That makes 10 the next cutoff to investigate. It is a search failure, not an impossibility proof. Use the same individual fallback log before committing to any wider search.

**Support-eight caveat.** The 349 and 334 pilots at n = 18 rely on the six ordinary refutations reported by Rust. I stopped a separate Lean replay of their 52 MB of direct SOS data after 644 seconds without a result. The four support-eight refutations at n = 19 are also Rust results. These checks are separate from the smaller core computations, which finished, and from Lean checking the regional witnesses given a cap table. Recheck the direct certificates before adopting these tables, especially in light of #7.

## 12 · k = 21. Separate the tail-cut effect from the cap effect

**The original 539 table suffices for the 709 → 708.88 terminal test at W = [0.975, 1].** I reran that request with exactly the same 10 bisections and 4 significant digits, changing only the GE sequence from empty to `3:1/1000,3:1/200,4:1/100`. The old request failed. The [new request](k19_21_round7/ge.log) closed in eight layers and 63.95 s. [Lean accepted it](k19_21_round7/gecheck) in 88.65 s directly against `GenumCapsN2_K21_R5.genumCaps20_n2_r5`. This isolates the effect of the cascade on this interval.

Use the cascade for N2 and prioritize the rank-five enumeration for the boost evidence in #1. The 329 table and the old table with the cascade both needed eight layers here. The runtimes came from separate runs with different CPU load. There is no controlled evidence that changing the table makes this terminal request faster. Preserve the successful production sequence on the other k values.

## Reproduction and integration

[Replay instructions](k19_21_round7/README.md) cover the solver controls, numeric certificates, region synthesis and Lean replays. [The audit](k19_21_round7/audit.py) joins the individual enumerations to the exact charge rows and checks the matched benchmark outputs. The combined hybrid test [passed all 17 tests](k19_21_round7/combined.log), including 480 additional comparisons with forbidden candidates, 43,588 emitted children, prefix restoration and callback cancellation. Run the optimized code behind a flag first. For the first production comparison, keep the same root stream and monitor Phase 1, Phase 2, unique nodes by level, all survivor classes and elapsed time separately.

---

## Post-Execution Review & Round 8 Directions (`2026-12-18`)

Full overnight execution closeout: [`ideas/RESULTS_overnight_hillclimb_2026_12_18.md`](RESULTS_overnight_hillclimb_2026_12_18.md).

### What Worked (Landed, Verified, & Deployed)
- **#2, #5, #6 (`lr_hybrid` Phase 2 — HUGE WIN, `bfa7f8a`):** Delivered **`8.10×` Phase 2** on `k = 19 p = 239` and **`13.57×`** on `p = 233` on top of Round 6, and we stacked two further overnight waves on top: bit-parallel transposed SAT + unit-orbit symmetry + GPU/CPU pipelining (`d797514`, `1.21×–1.97×` GPU E2E) and tight `nw5`/`nw7` CUDA kernels (`7dd7d98`, `1.395×` net GPU Phase 1, up to `1.687×` on `p = 263..317`). All three waves are live on all 5 GPU PCs (`cafe-1..4`, `office-1`).
- **#7 (`tools/genum` `Ratio` `i128` overflow — CRITICAL CATCH, `1c121cb`):** Confirmed genuine overflow in `tools/genum/src/thmk.rs`, fixed cleanly (`14/14` tests PASS), and independently re-verified all 22 `k = 20, 21` `r = 5` cells (`2.69B` leaves, `0` orbits).
- **#1 & #12 (`k = 20` & `k = 21` Nats — EXCEEDED TARGETS!):**
  - **`k = 20 → 618.09`** (`-3.41` nats vs `621.50`, swaps `p = 739 → 23` via `529 = 23²`, `10.6×` cheaper, `StagedCellsN2Delta20_618` `81` chunks, Lean-verified & swapped, `051604c`).
  - **`k = 21 → 708.88`** (`-6.62` nats vs `715.50`, retires **`p = 839` without `667`**, `p_max = 829`, `StagedCellsN2Delta21_708` `110` chunks, Lean-verified & swapped!). Reaching `708.88` required two pure-kernel upgrades beyond #1/#12:
    1. `LonelyRunner/Sieve/SpecConeV5R6Hi.lean` (`9fad40b`, pure-kernel `[propext, Classical.choice, Quot.sound]`): lowered un-upgraded `SpecConeV3` fallbacks `(19, 6, 18..19) → 35000` and `(20, 6, 19..20) → 30000`.
    2. `LonelyRunner/Sieve/GenumCapsN2_K21_R5_199.lean` (`d449c94`, pure-kernel `decide +kernel`): lowered `n = 20, r = 5, a = 9..20` all the way to `199` (`1.28B` leaves, `0` orbits) to clear the `W ∈ [4.65, 8.20]` boost wall.
    3. Bonus bug caught by Lean on `N18f` (`[1, 41/40]`): fixed `RppSubCache.r2`/`s2` `ge_list` under-keying in `tools/n2synth/src/hw_rpp.rs` (`14/14` tests PASS).
- **#4 (`RelationCapsFifthRow.lean`, `0a35020`):** Landed cleanly as a 2,200-line pure-kernel Lean module (`0` `sorry`, `0` `native_decide`).

### What Did Not Pan Out
- **#8 (`k = 19 → 529.45`) & #11:** Blocked on support-8 `dKer = 3` (`g = 418, 642, 645`) because `u ∈ {1, 2}` carries large `(-1/2)^u` weight; `[0.975, 1]` bounces back to `(5, 8) < 334`. `k = 19` remains at `535.90` (`p_max = 661`, retiring `{613, 683}`).

### High-ROI Directions for Round 8
1. **Pure `k = 20 → 614.95` (retiring `p = 739` WITHOUT `529 = 23²`, READY TO LAUNCH):** All 6 sentinels already passed with `(19, 6, 18..19) <= 45000` (already proved at `35000` in `SpecConeV5R6Hi.lean`!) + `(19, 5, 8..19) <= 199` (`(5, 10..19)` have 0 orbits; `(5, 8)` has 4 standard SOS orbits; `(5, 9)` has 2 `RelationCapsFifthRow` orbits). Closing those 6 orbits in pure-kernel Lean unlocks a full pure-prime `614.95` ladder immediately.
2. **`k = 21 → 702.15` (retiring `p = 829`):** Sentinel `703 → 702.15` already passes `r = 5, 7, 8` alone and fails ONLY `r = 6, a ≤ 18` caps in `SpecConeV5Shards/Cells20.lean`. Tightening `(20, 6, 12..18)` via `SpecConeV5` / `G₃`/`G₄` is the direct lever to push `k = 21` below `702.15`.
3. **Solver / Fleet frontier:** `lr_hybrid` Phase 2 is now `< 1%` of GPU E2E time (`62 ms` out of `10 s` on `k = 20 p = 239`), and `lr-solver` (`d449c94` `S1`, `1.448×` on `k = 20 nw12`) is near a tight Pareto optimum at `rem = 6..9` (`R = 9`, `P19(35, 3)`). Next solver breakthroughs should target either (a) structural pruning for `lr-solver` `rem = 6..9` (`nw12`–`nw14`) that breaks the `R = 9` wall, or (b) `lr_hybrid` Phase 1 GPU `nw4`/`nw5`/`nw7`/`nw8` pruning (reducing total L1 covers emitted before Phase 2).
