# Five more ways to shorten the k = 19–21 proofs

**Round 3 · 17 December 2026**

I ranked these by likely work saved, confidence in the evidence and what remains to get a proof. **Start with the k = 21 proof for 31.** It could preserve an expensive completed run. For an immediate scheduling decision, hold 613 in reserve at k = 19. The two proposed lower analytic bounds are still experiments.

| Rank | Change | Strongest result so far | Remaining condition |
|---:|---|---|---|
| 1 | Close tight lifts by doubling | Lean proves the missing implication at 3968 | Verify the original run’s classification and coverage |
| 2 | Lower eight k = 20 caps together | All three failed boost regions now pass Lean | Integrate caps, finish the ladder and prove 23 independently for the proposed omission |
| 3 | Use the extra k = 19 candidate | Four alternate lists pass Lean preflight | Close 233 and the other retained jobs |
| 4 | Track overlapping disjunctions exactly | Three false positives reproduced, 2,048 comparisons passed | Wire the branch checks into planning and proof assembly |
| 5 | Price k = 21 at 718.75 | Lean accepts one seven-layer final interval | Finish the ladder and the 667 solve |

## What changed

I used the [Round 2 implementation review](K20_VALIDATED_ROADMAP_ROUND_2.md#implementation-review--feedback-post-execution) and the working tree with the changes recorded in `a98186b`. The induction now reaches 18. The current conditional analytic targets are [542.00 for 19](../LonelyRunner/Sieve/StagedCellsN2Delta19.lean), [625.60 for 20](../LonelyRunner/Sieve/StagedCellsN2Delta20_625.lean) and [720.00 for 21](../LonelyRunner/Sieve/StagedCellsN2Delta21_720.lean).

I count 31 as closed for 20. The cache fix, LeafGates, extended search and W subdivision, GPU width weights, fleet preflight, cost-box clauses, coset shifts and units-only disjunctions are already available. I keep D fixed and price new factors in Q. I exclude overlapping factors, give no further credit for the completed 18 work, and distinguish a solver pilot from a completed gate. Each idea below has its own test and a condition for acting on it.

## 1. Certify the missing doubling for k = 21, p = 31

The local ledger for `k21_cherry_p31` has 256 completed shards, 886,780 roots and 265,468 summed task seconds. Only shard 140 reports a tight closure. Its recorded settings are `q0=2311` and `max_e=7`. The only eligible dyadic level is **31 × 128 = 3968**. The [2311 result](../LonelyRunner/Sieve/CompositeTightQ0.lean#L1187) needs a separate d = 7 hypothesis. The [unconditional theorem](../LonelyRunner/Sieve/CompositeTightK21.lean#L101) starts at 7141. The later 37 and 41 runs at 7141 do not supply the missing 31 implication.

A much smaller proof obligation is available. Double just the tight residue class from 3968 to **7936**. After undoing signs, permutation and unit scaling, coordinate i is its standard value or that value plus 3968. A grid time either supplies a lonely time or forces at least one choice of bit. A binary decision tree can discard entire partial assignments with one time, leaving just the standard vector and its unit multiple by 3969. The final 7936 theorem applies to both. The key point is that this extra grid may be used directly under the counterexample hypothesis. No assumption that 2 divides 21 is needed.

**Lean result.** I wrote [a general doubling lemma and a tree checker](k19_21_round3/Doubling.lean) and [a certificate generator](k19_21_round3/trees.py). At 3968 the generator needs only **232 time leaves and two diagonal leaves** to cover all 1,048,576 lifts, including both choices for the first bit. Lean proved `closeS21_3968` for every primitive standard tight lift, with [only propext, Classical.choice and Quot.sound](k19_21_round3/doubling.txt). This uses `decide +kernel`. The general proof lifts an inverse modulo even Q to an inverse modulo 2Q and transports both the time and the tight-orbit conclusion through the signs and permutation.

| Family | Start Q | Certified route | Use |
|---|---:|---|---|
| k = 21 standard, p = 31 | 3968 | 7936 | Supply the missing final implication for the old depth-7 result |
| k = 21 standard, p = 29 | 3712 | 7424 | Permit stopping at depth 7 on this family |
| k = 21 standard, 667 | 2668 | 5336 → 10672 | Close standard branches after two doublings of 667 |
| k = 20 standard, p = 127 | 254 | 508 → 1016 → 2032 | Concrete standard closure at the first doubling |
| k = 20 U19, p = 127 | 508 | 1016 → 2032 → 4064 | Earlier U19 closure with its own threshold |

**How far does this extend?** I scanned the eleven primes from 127 through 179. Of 33 prime and family combinations, **29 can start at Q = 2p**. The four exceptions below start at 4p. The [complete table](k19_21_round3/floor.csv) gives the first uninterrupted doubling chain found by this checker. [All 118 individual Lean proofs](k19_21_round3/floor_lean.txt) along those chains passed the kernel check.

| Family | Primes requiring a later start | First certified Q for those primes |
|---|---|---|
| k = 20 standard | 137 | 548 |
| k = 20 U19 | 127 | 508 |
| k = 21 standard | 137, 163 | 548, 652 |

Key the stopping rule by family and Q. For another modulus, justify reduction to a certified divisor or generate a fresh proof. Compare the old and new results on identical shards, checking the tight classification and all remaining branches before measuring any savings. These are valid stopping points for tight lifts. The number of search nodes saved is still unknown.

**Use it.** Keep the original 31 run's own classification and coverage obligations. Attach the 3968 theorem to that particular result. For the [hybrid solver](../tools/solver/src/bin/lr_hybrid.rs), gate the U19 exception separately. In the [negative control](k19_21_round3/trees.txt), starting U19 at 254 left **four** grid survivors instead of two. Never apply the standard certificate to that family. At 508 the U19 tree really does close. These proofs only classify tight families. The [29 pilot](k19_21_round3/p29.csv) still had eight timeouts among 24 batches of 32 random roots at depth 8, with the dedicated tight root passing. I would defer the full 29 run.

## 2. Break the k = 20 rank-5 bottleneck across all eight tied cells

**The new target is 624.75.** The [current list](../LonelyRunner/Sieve/PlannedCerts.lean) already omits 727. The useful question is which remaining job can be removed. With a separate proof of 23, removing 683 gives log product **624.79939**. Dropping 709 instead gives 624.76203. The first two seeds narrowly favored 683 on average. [Four more seeds](k19_21_round3/seeds.csv) shifted the six-seed mean toward **709** (1.165 × 10¹⁶ estimated nodes versus 1.124 × 10¹⁶ for 683). Only 0.012 nat of margin remains for 709. The gain sought from 625.60 is **0.85 nat**, with 23 still required for this particular saving.

[At the reduced floor](k19_21_round3/boost20.txt) the integrated emitter passed 17/17 into 815, 17/17 into 775, then **14/17** into 745. The failed W indices were 9, 10 and 11. [Lowering just (5,12) to 819](k19_21_round3/single819.txt) recovered **zero of three**. The [cell trace](k19_21_round3/diag.txt) explains the failure. Lowering one cap exposes (5,13) at 849, then (5,14) at 849. The same value persists through (5,19).

I ran the repository's `lr-genum cell` for **all eight** n = 19, r = 5, a = 12…19 cells, with gmin = 780, four threads, full canonical profiles and theorem-K checks enabled. [The eight enumerations](k19_21_round3/enum20.txt) visited **200 profiles and 458,868,559 leaves**, with zero admitted bases and zero orbits in every cell, in 84.47 summed seconds. This supports a replacement cap of **779** under the project's enumeration contract. The [same three boost requests](k19_21_round3/repair20.txt) then succeeded **3/3** with the existing extended search. The exact checker was unchanged.

**Lean result.** [The isolated replay](k19_21_round3/replay20.py) packed all three repaired regions into one shard and ran the existing boosted-shard checker with the 624.75 floor and the proposed cap function. [Lean accepted it](k19_21_round3/replay20.txt) via `native_decide`. That checks the regions given the cap. The new cap table still needs its enumeration evidence integrated, and the remaining rounds still need verification. A [more expensive search at the original caps](k19_21_round3/search_only.txt) recovered index 9 but still failed 10 and 11.

**Use it.** Add these eight entries to a candidate `genumCaps19_n2` and the matching emitter overrides. Freeze 624.75 and regenerate from ignition, including the later boosts and N2. Reuse the existing 625.60 endpoint until that succeeds. Time 661, 683 and 709 before selecting a drop. [The six estimates](k19_21_round3/reprice.txt) split three for 709, two for 661 and one for 683. The independent 23 matters here because the disjunction 23 × 31 is already satisfied by 31.

## 3. Hold one k = 19 job in reserve, starting with 613

**The current queue has one more prime than the saved plan.** The 91-prime [planned set](../LonelyRunner/Sieve/PlannedCerts.lean) reaches 543.444685. I read `k19_fs_hyb` and `k19_fs_tail` in SQLite, added the five established cherries and compared as sets. **233 is the only difference.** Including it gives 92 candidates and log product 548.895723 against 542.00. These are queued candidates, with no assumption of completed hybrid work.

[The exact check](k19_21_round3/queue19.py) finds every single omission affordable. Even removing the two smallest factors together fails, so the reserve covers exactly one omission. I also ran four variants through [the project's Lean preflight](../scripts/check_fleet_plan_lean.py) against the actual endpoint.

| Omit | Resulting log | Margin over 542 | When useful |
|---:|---:|---:|---|
| **613** | **542.477358** | **0.477358** | Default reserve if 233 and the rest close |
| 239 | 543.419260 | 1.419260 | Escape a slow hybrid job if its remaining cost is worse |
| 233 | 543.444685 | 1.444685 | Fall back to the original plan |
| 683 | 542.369228 | 0.369228 | Alternative if hardware changes the ranking |

The two original Knuth seeds independently rank 613 as the most expensive selected job in the scanned 577–709 window. [Its shares](k19_21_round3/queue19.txt) are **9.52% and 10.56%** of modeled work in that window, with no GPU width change. [Four follow-up seeds](k19_21_round3/reprice.txt) also picked 613 among 613, 659 and 683. Compare remaining work, including retries, before spending the reserve. In the snapshot 613 was 0/64, and 233 was also 0/64. Deprioritize 613 until the difficult floor jobs finish. If any one fails, restore 613 and omit the failed job. No queue changes were made.

## 4. Preserve both endpoints of every semiprime until the list is fixed

**Reproduced overcredit.** [The optimizer](../scripts/optimize_tail_portfolio.py#L512) discards the larger endpoint during parsing. It then multiplies all minima into the required product, even if a previously selected prime satisfies the disjunction. [The Lean combination lemma](../LonelyRunner/Sieve/SemiprimeDisjunction.lean#L480) explicitly requires all endpoints and fixed primes to be disjoint for that rule. Arithmetic on a synthetic list cannot check this hypothesis.

| Input to the current planner | Reported log with cert_ok | A permitted branch | Actual log on that branch |
|---|---:|---|---:|
| k = 21, B = 720, 23×29 and 29×43 | 722.154049 | 29 satisfies both | **719.018554** |
| k = 21, B = 720, fixed 23 and 23×29 | 721.922247 | 23 already suffices | **718.786753** |
| k = 20, B = 624.75, 23×31 with 31 fixed | 624.799392 | 31 already suffices | **621.663897** |

These are counterexamples to the planner's guarantee. They do not undermine the checked base lists. The first example is a regression test, with no recommendation to compute the resonant 43 pair.

**Replacement.** Retain an edge (p,q) for each verified disjunction. Remove edges hit by fixed primes, then branch on either endpoint of any uncovered edge. Selecting p removes all edges incident to p and multiplies the additional product by p once. Minimize the integer product over the branches. This is a minimum-weight vertex cover with log-prime weights, computed exactly by multiplication. [The prototype](k19_21_round3/edges.py) matched brute force on all 1,024 graphs on five primes with and without a pinned vertex, **2,048 checks**. It also [reproduces all three failures](k19_21_round3/edges.txt).

If an endpoint is in the selectable tail window, condition on its selection first. The prototype explicitly checks that the two sets are disjoint. For proof assembly retain the branch tree, show coverage by case splits and use `primeCert_of_prod_le` for the realized list. The minimizing set only bounds the product. It need not itself divide every counterexample. An immediate smaller fix is to reject overlaps and retain the existing lemma for disjoint inputs.

**Check coverage before pinning a prime.** [The fleet preflight](../scripts/check_fleet_plan_lean.py#L121-L154) accepts a run when all inserted tasks are done and clean. A pilot can satisfy this. For `k20_cherry_p31_e8_pilot`, all 128 inserted tasks finished, covering 128 of 32,768 shards and 21,748 of 5,567,443 roots. The separate full run covered 2,048 of 2,048 shards and all 5,567,443 roots. Keep the full run as evidence for 31. Check the complete shard index set, consistent root manifest and total coverage before promoting any future pilot to a fixed prime. Keep planned inclusions visibly conditional.

## 5. Target 718.75 on k = 21 and remove 827 on either 667 branch

**A 1.25-nat reduction would suffice.** The [current k = 21 base](../LonelyRunner/Sieve/PlannedCerts.lean) already omits 821 and 823. Its log product is 722.369063. The 667 gate by itself at 720 does not take another large job off the list. With 827 removed, the two possible factors give different cutoffs.

| Extra proved factor after removing 827 | Log product | At 720 | At 719 | At 718.75 |
|---|---:|---|---|---|
| 23 | 718.786753 | Fail | Fail | Pass |
| 29 | 719.018554 | Fail | Pass | Pass |
| Both independently | 722.154049 | Pass | Pass | Pass |

[Lean arithmetic](k19_21_round3/Boundaries.lean) confirms that even **718.79 fails** on the 23 branch, while 718.78 passes. Use 718.75 to leave a little more room. Aiming for 719 is reasonable only with 29 secured independently. Removing 859 instead misses 718.75 on the 23 branch by about 0.00121 nat. The exact floor matters more than rounded log displays here.

**Analytic tests at the new floor.** I recomputed NQ for 718.75 before [the first three boosts](k19_21_round3/boost21.txt). Start → 920 → 860 → 800 passed **17/17 each**, including the automatic retries. I also tested the proposed extra N2 round 720 → 718.75 at the new floor. [All three sampled intervals](k19_21_round3/last21.txt) synthesized. Indices 6 and 10 required seven layers each, while 19 needed one. I then [regenerated and packed index 6](k19_21_round3/replay21.py) for W ∈ [0.80, 0.84]. [Lean accepted all seven layers](k19_21_round3/replay21.txt) in that chunk via `native_decide`. These tests cover parts of both ends of the ladder. The intermediate rounds and the rest of the final grid still need a full run.

**Cost test.** I added four seeds, each with 60,000 Knuth probes per prime, to the two original estimates. Of the four jobs tested, 809, 827 and 829 can be removed individually on the smaller branch. Among those three, **827 ranked most expensive on five of six seeds** with a mean of 2.319 × 10¹⁷ estimated nodes. All four use the same width. Time 827 against 829 on the production GPU before committing. The 667 gate still needs a complete solve. Use the two-branch certificate, the 2668 tight theorem from §1 if that level is used, and the reduced ladder together. Give no credit for 667 if an already selected endpoint satisfies it.


## Reproducing the checks

Run from the repository root with the existing Lake build, Python 3.12, Rust with edition 2024 support and the project's release binaries. The [evidence directory](k19_21_round3/) contains the saved outputs and isolated experiments. The queue queries are read-only. The ledger can change after this snapshot.

### Tight proofs, prime lists and costs

```bash
r=ideas/k19_21_round3
lake env lean "$r/Doubling.lean"
python3.12 "$r/trees.py"
python3.12 "$r/trees.py" 21,3968,0 21,3712,0 21,2368,0 21,2624,0 21,2668,0 20,254,0 20,508,1
python3.12 "$r/floor.py"
python3.12 "$r/floor_lean.py"
lake env lean "$r/Boundaries.lean"
python3.12 "$r/queue19.py" --db --lean
python3.12 "$r/edges.py"
python3.12 "$r/reprice.py"
```

Compare the output of `floor.py` with `floor.csv`. The Lean batch reads that saved table. Omit `--db` to check the saved k = 19 scenario without a fleet database. The default cost calculation combines the repository estimates with the saved four additional seeds. Running `reprice.py --measure` replaces `seeds.csv` using the release `lr-solver`. Timings and timeout counts depend on the machine.

For the historical runs, use these queries on `tools/fleet/fleet.db`.

```sql
SELECT run_id, count(*) AS entered, sum(status='done') AS finished,
       max(shard_total) AS shards, sum(work_items) AS roots,
       max(total_work_items) AS expected_roots, round(sum(wall_s)) AS task_seconds
FROM tasks
WHERE run_id IN ('k21_cherry_p31','k20_cherry_p31_e8_pilot','k20_cherry_p31_e8')
GROUP BY run_id;

SELECT shard_idx, stdout_line FROM tasks
WHERE run_id='k21_cherry_p31' AND tight_only>0;
```

### Longer enumeration, solver and analytic runs

The first k = 20 boost command intentionally reproduces the three failures. The cap probes change the search in temporary experiments. The replay scripts pack temporary certificates and invoke Lean on just the named regions.

```bash
r=ideas/k19_21_round3
python3.12 ideas/k20_round2/roots.py 20 29 8 7141 24 32 4 18000 20261218
for a in 12 13 14 15 16 17 18 19
do
  tools/genum/target/release/lr-genum cell --n 19 --r 5 --a "$a" --gmin 780 --threads 4 --thmk
done
JOBS=3 python3.12 ideas/k20_round2/boost.py 20 - 624.75 -,c815,c775,c745
python3.12 "$r/caps.py" 819 10 9 11
python3.12 "$r/plateau.py" 779 10 9 11
python3.12 "$r/replay20.py"
JOBS=3 python3.12 ideas/k20_round2/boost.py 21 - 718.75 -,c920,c860,c800
python3.12 "$r/last21.py" 6 10 19
python3.12 "$r/replay21.py"
```

---

## Implementation Review & Feedback (Post-Execution)

**All 5 of 5 Round 3 recommendations executed and verified cleanly (100% hit rate):**

1. **#1 Dyadic Tight-Lift Doubling — 10/10 STANDOUT (SHIPPED):**
   - Promoted into pure-kernel `LonelyRunner/Sieve/DyadicDoubling.lean` + `LonelyRunner/Sieve/DyadicDoublingCerts.lean` (`122` `decide +kernel` closures, strictly `[propext, Classical.choice, Quot.sound]`, `0` `native_decide`, `0` `sorry`).
   - Audited `k21_cherry_p31` (`256/256` shards, `886,780/886,780` roots, `0` bad, shard `140` `TIGHT` at `Q = 3968`, `73.7` CPU-h) — **VALID / SALVAGED by `closeS21_3968`**.
   - Wired family-keyed early tight-closure thresholds into `tools/solver/src/bin/lr_hybrid.rs` with the `k = 20 U19 p = 127` negative control (`Q = 254` rejected, `Q = 508` accepted) and exact shard parity (`16/16` release tests PASS, `0` warnings).
   - **What was especially helpful:** Catching the `U19 p = 127` negative control (`4` survivors at `254` vs `2` at `508`) prevented a subtle soundness bug when wiring `lr_hybrid.rs`.
2. **#2 `k = 20` `625.60 → 624.75` (`-0.85` nats) — FULL LADDER BUILT & SWAPPED (SHIPPED):**
   - Created additive pure-kernel `LonelyRunner/Sieve/GenumCapsN2_K20_R5.lean` (`r = 5, a = 12..19 → 779`, `decide +kernel`, `0` axioms) without invalidating existing `GenumCapsN2` `.olean`s.
   - Full `15`-round ladder (`StagedCellsN2Delta20_624`, `66` packed `.cert` chunks, `545 MiB`) built and verified in Lean (`0` errors, `0` `sorry`; auto-bisected `669 → 664.50 → 660` cleanly). Swapped into `StagedCellsN2Delta20.lean` and deleted superseded `625.60`.
3. **#3 Hold `k = 19, p = 613` in reserve — APPLIED LIVE:**
   - Deprioritized `64` pending `k19_fs_tail` `p = 613` shards to `priority = 1` (strictly last, not cancelled). Lean preflight confirms `+0.477` nats margin omitting `613`.
4. **#4 Semiprime overcounting + pilot coverage guard — SHIPPED:**
   - Fixed `scripts/optimize_tail_portfolio.py` with exact integer-product minimum-weight vertex cover over uncovered semiprime edges + `--self-test` (`2,048/2,048` 5-vertex brute-force checks + all 3 reproduced counterexamples PASS).
   - Fixed `scripts/check_fleet_plan_lean.py` to enforce full shard coverage (`done == tot == max_shard_total`, `COUNT(DISTINCT shard_idx) == max_shard_total`, range `[0..max_shard_total-1]`); confirmed `k20_cherry_p31_e8_pilot` (`128/32,768`) is rejected while `k20_cherry_p31_e8` (`2,048/2,048`) passes.
5. **#5 `k = 21` `720.00 → 718.75` (`-1.25` nats) — FULL LADDER BUILT & SWAPPED (SHIPPED):**
   - Full `18`-round ladder (`StagedCellsN2Delta21_718`, `0` bisections, `112` packed `.cert` chunks, `928 MiB`, `R17` `720 → 718.75` with `maxL = 7`) built and verified in Lean (`0` errors, `0` `sorry`). Swapped into `StagedCellsN2Delta21.lean` and deleted superseded `720.00`.

**Feedback for Round 4 (if any):**
- Round 3 was your cleanest round yet — every single item had self-contained Lean/Python proof artifacts, honest caveats, and zero false claims.
- Note for future analytic bound pushes: `k = 21` `CertData21_718/` is now `928 MiB` (`112` chunks) and `k = 20` `CertData20_624/` is `545 MiB` (`66` chunks), so any further bound drops should target **meaningful prime drops (`≥ 1` top prime saved)** rather than fractional sub-0.5 nat tweaks, or reduce cert bloat (e.g. via `QuarticN2KernelInit` / better compression).
- Biggest remaining compute leverage is now **actual solver throughput on `k = 20` & `k = 21` tail primes (`nw12`–`nw16` GPU `lr-solver`)** and **concrete `k = 20`/`k = 21` prime-set / semiprime execution** (`k = 20` `529 = 23²` vs `709`, `k = 21` `667 = 23×29`).
