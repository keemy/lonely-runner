# Round 4 · Stage 1 cells for k = 19–21

**17 December 2026 · baseline `5ecf9b1`**

The [Round 3 review](K19_21_VALIDATED_ROADMAP_ROUND_3.md#implementation-review--feedback-post-execution) records the new k = 20 and 21 endpoints. I use **542.00, 624.75 and 718.75** as the three starting points. The [N1b research note](RESEARCH_n1b_analytic_push.md) supplies hypotheses to retest against the current N2 implementation. A Stage 1 calculation identifies a candidate. Retiring a prime also requires the complete analytic ladder and a passing list at that bound.

**Start with the two rank-5 cap tables.** They recovered every failed region in the first three boost rounds I tested at the lower floors, with one extra W subdivision at k = 21. The new Stage 1 search also covers all 28 W intervals at each target. None of the three full ladders has been rebuilt at its proposed floor.

| Rank | Change | Strongest evidence | Next test |
|---:|---|---|---|
| 1 | k = 21, lower rank-5 caps at supports 10–20 | Twelve failed boost requests recovered, six replayed together in Lean | Continue from 800 at NQ for 715.50 |
| 2 | k = 20, pair a 589 cap with finer prefix search | Twelve failed boost requests recovered, three replayed together in Lean | Continue from 745 at NQ for 621.50 |
| 3 | k = 19, split the core weight twice | All 14 remaining Stage 1 misses cleared, one three-layer region passed Lean | Resolve (5,15) at low W before an expensive build |
| 4 | k = 21, isolate a full-support failure | Four W chains passed together in Lean at 715.50 | Try these cuts only in final region 19 |
| 5 | Compress the existing QCert1 stream | 178 exact byte round trips, two original chunks passed Lean | Measure a full clean build before switching |

Ranks reflect expected work saved and how close the experiment is to integration. Items 1 and 4 support the **same** prime omission. The [audit script](k19_21_round4/audit.py) checks the saved counts and the final outcomes of retries.

## What would actually retire a prime?

I kept D = 232792560 and used the [current planned lists](../LonelyRunner/Sieve/PlannedCerts.lean). [Seven Lean tests](k19_21_round4/Drops.lean) check these alternatives and nearby failures using the actual integer certificate predicate.

| k | Candidate B | Reduction | List change | log(D·product) | Nearby rejection |
|---:|---:|---:|---|---:|---:|
| 19 | 535.90 | 6.10 | Include 233, omit 613 and 659 | 535.986635 | 536.00 |
| 20 | 621.50 | 3.25 | Omit 709 without relying on 529 | 621.626536 | 621.65 |
| 21 | 715.50 | 3.25 | Omit 827 without relying on 667 | 715.651258 | 715.70 |

The last row replaces the need for the 667 gate for **that same omission**. It cannot be counted as a second saving on top of Round 3. Omitting 859 **instead** also passes at 715.50. For 19, keep 613 as the existing reserve and regard 659 as the additional saving. The certificates check the arithmetic. Each retained factor still needs its solver result.

## Where Stage 1 actually binds

Two settings in the [emitter](../scripts/emit_n2_delta_k18_21.py#L93-L140) predate the latest ladders. The defaults still say 628 and 725, and the built-in k = 20 overrides still leave (5,12…19) at 849. [The test harness](k19_21_round4/screen.py) loads the [shipped 779 cap](../LonelyRunner/Sieve/GenumCapsN2_K20_R5.lean) explicitly. The region tests use a fresh NQ at the candidate floor.

I tested the screenshot’s proposed supports against the current caps. For 13 consecutive N2 intervals from W = 0.725 to 1.45, I compared support 9, support 11 and full support, ranks 5–9, under four settings. Each entry below is the largest Stage 1 row bound for **(6,9)**. That cell led all three no-cut baseline samples. The last two columns assume the large-tail side of the stock cuts (1, 0.002), (2, 0.002) and (3, 0.005). The small-tail side must also close.

| k | Stock search | Higher precision | Stock + tail floors | Higher precision + tail floors |
|---:|---:|---:|---:|---:|
| 19 | 545.08 | 542.31 | 539.04 | 537.19 |
| 20 | 627.16 | 623.86 | 619.96 | 617.57 |
| 21 | 715.66 | 712.68 | 708.57 | 705.53 |

[Full comparison](k19_21_round4/variants.txt) · [raw rational prefixes and bounds](k19_21_round4/variants.jsonl). These use separate per-level Stage 1 witnesses. Stage 2 must still show that the premises for advancing to each level are available. A high row value identifies a failed attempt with those witnesses, without ruling out a better choice.

## 1. Clear k = 21’s first failed boost with an eleven-cell rank-5 cap table

**Start here.** At NQ recomputed for 715.50, the [stock run](k19_21_round4/early21.txt) passed all 17 opening regions, then failed six consecutive regions in 920 → 860. After the cap changes below, **all six passed**. [Lean checked all six together](k19_21_round4/boost_lean21.txt) under the candidate cap function. On 860 → 800, [five of the next six misses](k19_21_round4/rerun21.txt) passed directly with retries. Dividing [5.70, 7.00] into [four equal requests](k19_21_round4/boost_split.txt) recovered the last one. This gives successful synthesis for every original interval through 800, using the old successes and the new retries. Reassemble them under the common table and verify coverage before proceeding. It needs no change to the analytic checker.

| n | Rank | Support | Old cap | New cap | Profiles | Enumerated leaves | Orbits |
|---:|---:|---|---:|---:|---:|---:|---:|
| 20 | 5 | 11–20 | 699 | **539** | 258 | 719,022,869 | 0 |
| 20 | 5 | 10 | 549 | **494** | 14 | 315,360,052 | 0 |

These were [ten complete canonical enumerations](k19_21_round4/enum21.txt) and [one follow-up](k19_21_round4/enum10.txt) using three local threads and `--thmk`. They took 233.56 summed seconds. No bases were admitted. The change in the isolated Stage 1 formula with everything else fixed is 10 ln(699/539) ≈ 2.60 nats and 10 ln(549/494) ≈ 1.06 nats respectively. Those effects occur on different cells and cannot be added.

**Why include support 10?** The [original trace](k19_21_round4/trace21.txt) hit (5,11) at 699. [Changing just 11–20](k19_21_round4/trace21first.txt) exposed (5,10) at 549. At 494, support 10 has the smaller cap and the larger coloop allowance. Keep both 10 and 11 on the Pareto frontier. [Caps.lean](k19_21_round4/Caps.lean) checks all eleven old and new entries and keeps (6,9) unchanged. [The table check](k19_21_round4/caps_lean.txt) uses no axioms. The separate `HasRelationCellCaps` premise still needs the enumeration evidence under the project’s usual contract.

**Negative control.** On the [isolated final-round (5,11) requests](k19_21_round4/paired.txt), changing 699 to 539 alone failed to clear uncut intervals 6, 11 and 16. Interval 19 passed with either cap and dropped from eleven steps to nine. Use the new table for early boosts and keep the final low-W weight splits.

## 2. Pair a k = 20 rank-5 cap of 589 with higher precision at 621.50

[The emitter](../scripts/emit_n2_delta_k18_21.py#L2135-L2156) normally stops after five bisections. It also [rounds prior prefix floors to two significant digits](../scripts/emit_n2_delta_k18_21.py#L3139-L3149). Increase these to ten and four on a failed cell. Both are search choices. The verifier still receives the usual rational witnesses. Include precision in cache keys if the two versions run in one process.

For example, at W = [1, 1.025] on (6,9), the first six uncut prefix floors in millionths move from `303, 1587, 2370, 4816, 8269, 13557` to `303, 1596, 2416, 4938, 8522, 14036`. The 13-interval comparison above shows a **3.30-nat** reduction of the no-cut peak. The precision change also helps after imposing a tail floor.

**All-W test.** [The screen](k19_21_round4/cover.py) recomputes the H certificate, the prefix witnesses and the integer pooling row. It covers all 68 Pareto or overflow obligations per interval. Nine intervals, indices 4–12, still miss without cuts. Splitting at (3, 0.005) covers all nine. All 28 have a route at or below **621.398551**. This is a Stage 1 result, subject to the Stage 2 and ladder checks.

**Integration test.** With nine bisections and four digits, the [three final-round regions](k19_21_round4/regions20.txt) passed from a proposed prior of 624.75. [Lean accepted the six-layer chunk](k19_21_round4/lean20.txt) on [1, 1.025]. The emitter skipped the proposed Stage 1 split in that chunk after a failed small-tail attempt. Its fallback used five s = 6 cuts and the terminal layer. Preserve that fallback.

**Early boost repair.** At the same reduced floor the [opening two boosts](k19_21_round4/early20.txt) passed 34/34, but 775 → 745 passed only 5/17. [Inserting 760](k19_21_round4/mid20.txt) recovered zero of the three tested failures on the second step. [The trace](k19_21_round4/trace20.txt) hits (5,12) at 779. A [589 test on supports 11–19](k19_21_round4/trace20hyp.txt) initially hit (5,11), then **both requests passed** with the existing retries. The [other ten failures](k19_21_round4/rerun20.txt) also passed with 589. [Lean verified three of the repaired regions together](k19_21_round4/boost_lean20.txt), conditional on the cap.

**Cap evidence.** I [enumerated all nine supports](k19_21_round4/enum20.txt) with n = 19, r = 5 and gmin = 590. The 235 profiles yielded **874,080,077 leaves, zero admitted bases and zero orbits** in 150.57 summed seconds. Lower (5,11) from 739 to 589 and (5,12…19) from 779 to 589. [The table check](k19_21_round4/Caps.lean) preserves 574 at support 10 and 10299 at (6,9). Use the new table in both Python and Lean. The enumeration supplies the evidence for the cap premise. The three-region replay checks the analytic consequences. The remaining ladder from 745 still needs synthesis and verification.

## 3. Clear the k = 19 support-9 cell with two successive weight splits

**The last 14 Stage 1 misses at 535.90 are all (6,9).** There is a way through them with the existing 11,699 cap. I used [the current tail dichotomy](../LonelyRunner/Sieve/QuarticIgnitionBridge.lean#L503-L540). In the large-tail case every sufficiently large core inherits a minimum weight. In the small-tail case the two-parameter determinant bound improves H. Keeping the first large-tail fact while checking the next small-tail branch is essential to this construction.

1. Use ten bisections for the RPP search and four significant digits for the earlier prefix floors. On W intervals 0–18, split at `(s = 3, cut = 1/200)`. The small-tail branches pass. The remaining large-tail misses are indices 5–18, W from 0.725 to 1.75.
2. On those fourteen large-tail branches only, add `(s = 4, cut = 1/100)`. For the second small-tail test, keep `tailGe(3,1/200)`. For its complement, `tailGe(4,1/100)` already supplies at least that much weight to smaller coloop counts.
3. Keep the original uncut rows above W = 1.75. There is no need to split those intervals in this Stage 1 screen.

[The first pass](k19_21_round4/cover.jsonl) and [the repair](k19_21_round4/repair19.jsonl) check all 62 undominated or overflow obligations per interval. All 28 intervals now have a route at or below 535.808, under the 535.89 screen threshold. The largest bounds among the repaired second small-tail and large-tail rows were **535.756757** and **535.774775**. These are upper bounds found by the search. The search reuses a larger sMax witness as soon as it has adequate margin.

**Why two cuts?** At W = [0.80, 0.84], applying the second cut alone to (6,9) gave 537.759124 on its small-tail side. At [1.025, 1.05], raising only the first cut to 0.010 still left 536.025316 on the other side. [The cut sweep](k19_21_round4/split19.txt) shows why one larger cut is unreliable.

**Stage 2 check.** With a proposed prior of 537, the [full region test](k19_21_round4/regions19.txt) at [1.28, 1.45] synthesized exactly the three predicted layers. [Lean accepted all three](k19_21_round4/lean19.txt) at 535.90. The same experiment failed at [0.915, 0.95], including a (5,15) failure at cap 1199. The prior itself needs a ladder. Keep 659 in the plan while these obligations remain.

## 4. Split the k = 21 final W interval at the failing end

The [full Stage 1 screen](k19_21_round4/cover.jsonl) passes **all 28 intervals without a tail split** at 715.50 with higher precision. It checks 73 obligations per interval, including overflow. The largest chosen uncut row bound is 715.395161. This is useful for diagnosis. Further lowering the Stage 1 cap on (6,13) would miss the actual failure below.

I tested four final-round requests from 718.75 at the new NQ. [Three synthesized](k19_21_round4/regions21.txt), including [0.80, 0.84], where [Lean accepted all seven layers](k19_21_round4/lean21.txt). The region [1.75, 2.10] failed repeatedly on **(6,20), cap 59806**, even [at higher precision](k19_21_round4/precise21.txt). This cell has **zero possible coloops**. It cannot benefit from a better coloop argument.

**Localize the failure before adding a round.** [Three closer priors](k19_21_round4/priors.txt), 717, 716.5 and 716, all failed to get this cell through the entire interval at 715.50. The original prior worked on [1.75, 1.80]. I split only this region, keeping the original prior and the current cap table.

| W chain | Tested result |
|---|---|
| [1.75, 1.80] | Pass |
| [1.80, 1.85] | Pass |
| [1.85, 1.925] | Pass |
| [1.925, 2.10] | Pass |

[The replay](k19_21_round4/split21.py) packs all four chains into **one** region with one terminal layer. [Lean accepted the entire region](k19_21_round4/split21.txt), 8,031,797 bytes, using the original 59806 cap. For the next synthesis, place these four subintervals inside region 19 rather than subdividing every W region. Keep the 24 untested final regions and intermediate rounds as open work.

## 5. Keep the current checker and shrink the two largest certificate sets by 61%

The feedback gives certificate growth as a reason to avoid another small bound change. [The existing packer](../scripts/pack_n2_certs.rs#L351-L379) shares several certificate tables within a shard. Repetitions remain in the serialized bytes. [The prototype](k19_21_round4/pack.rs) replaces repeated sequences with a seven-byte back-reference using a marker outside the QCert1 alphabet. It leaves the current proof format intact after expansion.

| Existing corpus | Files | Original bytes | Packed bytes | Saved |
|---|---:|---:|---:|---:|
| k = 20, 624.75 | 66 | 571,778,010 | 242,271,503 | 57.63% |
| k = 21, 718.75 | 112 | 972,368,679 | 359,716,647 | 63.01% |
| Total | 178 | 1,544,146,689 | 601,988,150 | **61.01%** |

**Validation.** The Rust round trip compared every byte of [all 178 files](k19_21_round4/packed.csv). The [Lean decoder](k19_21_round4/Unpack.lean) checks distances, lengths, input bounds and the expected output size. Its small tests include overlapping copies and malformed input. [Two full Lean replays](k19_21_round4/compressed.txt) verified that the expanded strings equal their originals, then passed the existing chunk theorems on 20_624_N12k and 21_718_N17a via `native_decide`.

**Adoption.** Generate the outer encoding after the current packing step, then pass the expanded string to the unchanged QCert1 checker. Keep the original digest for comparing the expanded bytes. Test a clean build for peak memory and wall time before replacing any files. The 898.5 MiB saving is on disk for these two corpora. The decoder still has to materialize the original data in memory. I measured no build-time or memory saving and left the live certificates untouched.

## What I would defer

**A longer HKZ recurrence.** Before undertaking a four-dimensional reduction proof I checked whether a stronger bound on the long suffixes changes the actual rows. Let z, x, y be three consecutive Gram–Schmidt squared lengths. The existing inequalities give 3x ≤ 4y and z² ≤ 2xy. Consequently y ≥ 0.612z and x + (4/3)y ≥ 1.632z. For C ≥ 4/3 this gives

$$x + Cy \ge (0.816 + 0.612 C)z.$$

[The Lean helper](k19_21_round4/Tail.lean) proves this step [with standard axioms](k19_21_round4/tail_lean.txt). For L ≥ 4 take the better of the old recurrence and 1.816 + 0.612 c_tail(L−2). The length-four constant rises from 2.8125 to 2.887. I also propagated it through the adjacent-pair formula.

[The test](k19_21_round4/tail.py) found **zero movement to six decimals in 54 rank-6 comparisons** across three k values, three supports, three W intervals and two tail settings. [Results](k19_21_round4/tail.txt). A separate [branch audit](k19_21_round4/hkz.py) showed that all 48,936 rejected one-direction lift calls with j ≥ 4 still had an obstruction using the last three positions. For two-direction lifts, 63,799 of 113,335 rejected calls had no such short-constant obstruction. These are internal calls, including retries. A stronger four-dimensional theorem could still help those cases or change the pooling constants. Require a changed **final cell row** before building it.

**A speed-profile filter.** At k = 20 and 21, every rank-5 enumeration above reached its proposed cap with zero admitted bases. Filtering their surviving bases by weight compatibility would have had nothing to remove. This leaves open a filter applied earlier in the enumeration or on a different cell. I would first collect surviving bases from a tighter target and identify a concrete exclusion. The uncut full-support failure in §4 was already removable by W subdivision.

**More rank-5 enumeration at k = 19.** The [isolated small-tail request](k19_21_round4/low19.txt) on [0.915, 0.95] still failed with hypothetical (5,15) caps 1009, 889 and 799. Those are sensitivity tests only. I would diagnose the Stage 2 class witnesses on this interval before spending compute on those caps.

## Reproduction and limits

Run the commands below from the repository root with the project's existing Lake build, Python 3.12, Rust and the release `lr-genum` binary. Files are in the [evidence directory](k19_21_round4/). The short audit reads the saved experiments. The longer commands regenerate them locally. Cap and search modifications stay inside the test processes. Lean replays emit their shards in temporary directories.

### Fast checks

```bash
r=ideas/k19_21_round4
python3.12 "$r/audit.py"
for src in Caps Drops Tail Unpack
do
  lake env lean "$r/$src.lean"
done
```

### Stage 1 and the HKZ comparison

```bash
r=ideas/k19_21_round4
python3.12 "$r/trials.py" 0123 5 6 7 8 9 10 11 12 13 14 15 16 17
python3.12 "$r/show.py" "$r/variants.jsonl"
python3.12 "$r/cover.py" 10 4 3 .005
python3.12 "$r/split19.py" 6 13 17 18
python3.12 "$r/repair19.py"
python3.12 "$r/hkz.py"
python3.12 "$r/tail.py"
```

The scan uses the current fine grid and exact cap lookup. It shares per-level calculations at the same effective coloop limit, tests integer pooling with `build_stage_row`, and accepts a row at least 0.01 below the target. Quoted maxima are for the selected witnesses. The search can stop early or reuse a valid witness for a larger coloop allowance. The saved JSON records the bound, rank, support, cap and witness sMax in that order. Only the listed chunks have been replayed in Lean. A failed search is evidence about a particular strategy.

### Enumeration and boost checks

```bash
r=ideas/k19_21_round4
g=tools/genum/target/release/lr-genum
for a in 11 12 13 14 15 16 17 18 19
do
  "$g" cell --n 19 --r 5 --a "$a" --gmin 590 --threads 4 --thmk
done
for a in 11 12 13 14 15 16 17 18 19 20
do
  "$g" cell --n 20 --r 5 --a "$a" --gmin 540 --threads 3 --thmk
done
"$g" cell --n 20 --r 5 --a 10 --gmin 495 --threads 3 --thmk
python3.12 "$r/boost.py" 20 621.5 0 -,815,775,745
python3.12 "$r/boost.py" 20 621.5 0 775,760,745 7 8 10
python3.12 "$r/trace_boost.py" 20 0 8 10
python3.12 "$r/trace_boost.py" 20 589 8 10
python3.12 "$r/boost.py" 20 621.5 589 775,745 4 5 6 7 9 11 12 13 14 15
python3.12 "$r/boost.py" 21 715.5 0 -,920,860,800
python3.12 "$r/trace_boost.py" 21 0 14 16
python3.12 "$r/trace_boost.py" 21 539 14 16
python3.12 "$r/boost.py" 21 715.5 539 920,860,800 11 12 13 14 15 16
python3.12 "$r/boost_split.py" 4 14
python3.12 "$r/replay_boost.py"
python3.12 "$r/replay_boost20.py"
```

### Final-round requests and certificate sizes

```bash
r=ideas/k19_21_round4
TRACE=1 DIGITS=1 STEPS=10 GE='3,0.005 4,0.010' python3.12 "$r/test_region.py" 19 535.9 537 535.9 17 9
DIGITS=1 STEPS=10 GE='3,0.005 4,0.010' python3.12 "$r/replay.py" 19 17
python3.12 "$r/low19.py"
TRACE=1 DIGITS=1 STEPS=9 GE='3,0.005' python3.12 "$r/test_region.py" 20 621.5 624.75 621.5 12 7 19
DIGITS=1 STEPS=9 GE='3,0.005' python3.12 "$r/replay.py" 20 12
TRACE=1 python3.12 "$r/test_region.py" 21 715.5 718.75 715.5 11 6 16 19
TRACE=1 DIGITS=1 STEPS=10 python3.12 "$r/test_region.py" 21 715.5 718.75 715.5 19
python3.12 "$r/replay.py" 21 6
python3.12 "$r/paired.py"
python3.12 "$r/split21.py"
tmp=$(mktemp -d)
rustc -O --edition 2024 "$r/pack.rs" -o "$tmp/pack"
"$tmp/pack" - LonelyRunner/Sieve/CertData20_624/*.cert LonelyRunner/Sieve/CertData21_718/*.cert
python3.12 "$r/compress.py" 20_624_N12k 21_718_N17a
```

The old priors in the region tests are hypotheses at the new NQ. The shipped ladder at a larger NQ cannot simply be spliced onto a final test. The results justify trying complete ladders at the reduced floors. They do not establish new global bounds or authorize any change to the solver queue.

---

## Implementation Review & Feedback (Post-Execution — Final Verified Results)

**4 of 5 Round 4 recommendations executed and 100% Lean-verified (all three analytic bound drops `#1`–`#4` + caps/splits); `#5` (`QCert1` LZ compression) benchmarked and cleanly rejected on our compile-time gate.**

1. **#2 `k = 20`: `624.75 → 621.50` (`-3.25` nats, retires top prime `p = 757` without needing `529 = 23²`) — 100% LEAN-VERIFIED & SWAPPED:**
   - Pure-kernel `LonelyRunner/Sieve/GenumCapsN2_K20_R5_589.lean` (`r = 5, a = 11..19 → 589`, 9 `decide +kernel` proofs, strictly `[propext, Classical.choice, Quot.sound]`) built cleanly.
   - Full `16`-round ladder (`StagedCellsN2Delta20_621`, `89` `.cert` chunks, `886.67 MB`, `1h 13m 55s` wall time in pure-Rust `tools/n2synth/`) passed full Lean 4 verification (`0` errors, `0` `sorry`, clean axioms) and is now the canonical `StagedCellsN2Delta20.lean` endpoint (`PlannedCerts.k20_planned_cert`: `104` primes, `log = 621.561 > 621.50`).
2. **#1 + #4 `k = 21`: `718.75 → 715.50` (`-3.25` nats, retires top prime `p = 859` without needing `667 = 23×29`) — 100% LEAN-VERIFIED & SWAPPED:**
   - Pure-kernel `LonelyRunner/Sieve/GenumCapsN2_K21_R5.lean` (`r = 5, a = 10 → 494, a = 11..20 → 539`, 11 `decide +kernel` proofs, `0` non-standard axioms) built cleanly.
   - Full ladder (`StagedCellsN2Delta21_715`, `129` chunks, `1,269.26 MB`) passed full Lean 4 verification (`1h 25m 29s`, `0` errors, `0` `sorry`, clean axioms) and is now the canonical `StagedCellsN2Delta21.lean` endpoint (`PlannedCerts.k21_715_cert`: `117` primes, `log = 715.613 > 715.50`).
3. **#3 `k = 19`: `542.00 → 535.90` (`-6.10` nats, retires BOTH `p = 613` and `p = 683`, dropping `p_max` to `661`) — 100% LEAN-VERIFIED & SWAPPED:**
   - Two subtle full-ladder obstacles surfaced that single-region tests didn't catch:
     1. At the `446×` smaller `NQ_floor(535.90)`, early boost stalled near `657` because `(5, 11..13)` caps were still `839/999/1009`. Running `lr-genum` (`2m 28s`, `0` orbits across all 8 cells) yielded pure-kernel `LonelyRunner/Sieve/GenumCapsN2_K19_R5.lean` (`a = 11..13 → 649, 14..16 → 699, 17 → 752, 18 → 792`), later upgraded with `(5, 10) → 729` (`GenumCapsN2_K19_R5_729.lean`).
     2. In `WTailLayerN2`, prepending `--ge 3:1/200,4:1/100` *before* `low_w_s2_cascade()` (`(6, 10^-22)..(6, 10^-2)`) caused early `(4, 1/100)` acceptance to poison `ge_accum` (`sum_{1..4} w_j >= 0.01` vs `sum_{1..6} w_j <= 10^-3`). Running `stage1_ge` alone first and then `low_w_s2_cascade() ++ stage1_ge` with fresh `ge_accum` fixed `[0.950, 0.975]` at `579.2` (`17.6s`).
   - Combined with Round 5 `#2` wide-merge and Round 6 `#4` telescoping `--ge 3:1/1000,3:1/200,4:1/100`, the full `19`-round ladder (`StagedCellsN2Delta19_535`, `61` chunks, `577.60 MB`, synthesized in `15m 40s`) passed full Lean 4 verification (`23m 25s`, `18,644` jobs, `0` errors, `0` `sorry`, clean axioms) and is now the canonical `StagedCellsN2Delta19.lean` endpoint (`PlannedCerts.k19_planned_cert`: `90` primes, `p_max = 661`, `log = 535.951 > 535.90`).
4. **#5 `QCert1` LZ back-reference compression — BENCHMARKED & REJECTED (`NO-GO`):**
   - Paired A/B `/usr/bin/time -l lake env lean` across 3 representative chunks showed consistent compile-time and peak-RSS regressions (`20_624_N12k`: `+4.9% / +0.82s`, `+7 MB`; `21_718_N17a`: `+8.4% / +3.14s`, `+16 MB`; `20_624_B04a`: `+9.4% / +4.65s`, `+33 MB`).
   - Skipped per our rule ("only adopt if Lean compile time does not increase"). Appreciated that your report honestly flagged that compile-time and memory impact had not been benchmarked.
5. **Tooling note:**
   - We ported the full Wave N2 synthesizer + direct `QCert1` emitter to zero-dependency multi-threaded Rust (`tools/n2synth/`). Going forward, any compute-heavy validation or synthesis script expected to take `> 1` minute should be written in Rust rather than Python.

### Directions for Round 5 (Assuming `k = 19` `535.90`, `k = 20` `621.50`, `k = 21` `715.50` All Land)

1. **#1 Priority — GPU / Solver Throughput on `k = 19, 20, 21` Full-Support Tail Primes (`tools/solver/`, CUDA `sm_120` & `sm_86`, `nw12`–`nw16`):**
   - With analytic floors at `535.90` / `621.50` / `715.50`, actual GPU solver throughput on `k = 19` (`p = 307..653`), `k = 20` (`p = 311..701`), and `k = 21` (`p = 317..823`) is by far the #1 wall-clock bottleneck to finishing the proofs.
   - Target real `2×`–`5×` speedups in `gpu_cuda.cu`, `solver.rs`, and `lr_hybrid.rs`: tighter mid-tree `w_rem` / coset-shape / meet-in-the-middle pruning, CUDA warp/memory/divergence optimizations, or sound early cutoffs (always with negative controls).
2. **#2 Priority — Next Full-Prime Analytic Drops + Compile-Time-Neutral Cert Reduction:**
   - Only pursue further analytic drops if they cross another full top prime (`k = 20 → ~615` to drop `p = 701`, `k = 21 → ~708.8` to drop `p = 823`, `k = 19 → ~529.5` to drop `p = 653`).
   - Rank-5 `lr-genum` hit `0` orbits at `589` (`k = 20`), `539` (`k = 21`), and `649/699/752/792` (`k = 19`) — check how much further rank-5 (and rank-6) caps can drop with `0` orbits, and investigate structural ways to reduce certificate size *and* Lean `native_decide` compile time (fewer layers/rounds or faster checker encodings, not disk-only decompression).
3. **#3 Priority — Hybrid / Small-Prime / Semiprime Swaps Under the New Lowered Tail:**
   - Re-evaluate `lr_hybrid.rs` early `Q` closures (with negative controls), `DyadicDoubling`-style pure-kernel lemmas, and semiprime/prime-power swaps against the *new* top tail primes (`p = 653` at `k = 19`, `p = 701` at `k = 20`, `p = 823` at `k = 21`).
4. **Skip:**
   - Disk-only compression that slows Lean compile time.
   - Sub-1-nat analytic tweaks that do not retire a prime.
   - Compute-heavy Python scripts (`> 1` min runtime; use Rust instead).
