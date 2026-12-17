# Round 5 · Five experiments for k = 19–21

**17 December 2026.** I used the [Round 4 implementation feedback](K19_21_VALIDATED_ROADMAP_ROUND_4.md#implementation-review--feedback-post-execution--live-status) and the working tree at `5ecf9b1` with the new cap tables and Rust synthesizer. I assume **535.90, 621.50 and 715.50** for planning. Complete verification of those ladders remains a separate obligation. Every prime saving below is relative to those assumed endpoints. The experiments are isolated from production. I changed no solver settings, scheduled jobs or proof bundles.

**The most useful proof result is a uniform k = 21 threshold of 457.** It replaces the conditional 2311 fallback for standard tight lifts and works for odd moduli. Wider merging cut Lean wall time in all three tested k = 20 regions. The solver results are CPU measurements. CUDA was unavailable locally, so the requested 2–5× GPU target remains untested. No new prime is cleared for retirement yet.

| Rank | Change | Evidence | Use first on |
|---:|---|---|---|
| 1 | Certify whole ranges of tight lifts with one tree | Lean proves Q ≥ 457 for k = 21 and Q ≥ 651 for both k = 20 families | Tight-leaf acceptance and the 2311 proof dependency |
| 2 | Merge more cells before synthesis writes the certificate | 21.7% and 23.1% lower Lean wall time in two tests, 3.3% in a third | Expensive N2 and boost regions |
| 3 | Trade 607 for 229 at k = 19 | Exact list test, cap enumeration and one repaired final region verified in Lean | A 535.00 trial ladder |
| 4 | Close small exceptional moduli with a second grid and gcd test | Kernel proofs for 139, 229, 233, 529, 667 and others | The 229 pilot and the two composite gates |
| 5 | Filter unit anchors before sorting | 1.17–1.18× on three CPU prefixes, neutral across completed shard pairs | High cover rates only |

## Where the experiments start

The [Round 4 certificate lists](k19_21_round4/Drops.lean) retain **683, 757 and 859** as their largest factors. They already exclude **653, 701 and 823**. I used the latter as solver benchmarks, with separate arithmetic for actual retained jobs. The [planned lists](../LonelyRunner/Sieve/PlannedCerts.lean) and the local k = 19 queue include additional reserves. I left the queue untouched.

**Search-order control.** I used [the project Knuth estimator](k19_21_round5/root.rs) with O4, split 3 and CAP2. The [42 estimates](k19_21_round5/roots.csv) use two seeds and 10,000 probes per seed. Ordering the first coverers by decreasing intersection with speed 1 raised the two-seed mean at all three benchmark primes. Reversing that order produced little change at 653 and 701. Choosing the pivot by total intersection also gave mixed results. I would keep the existing order. These are estimates of a simpler CPU tree, with individual relative standard errors as high as 28%. They measure neither the CUDA multiplicative-weights tree nor wall time.

## 1. Prove tight-lift closure for a whole range of moduli

**These tight-lift implications need no additional conjecture.** [TwoSteps.lean](k19_21_round5/TwoSteps.lean) proves the following for every natural speed vector with speed gcd 1, at every integer modulus Q at or above the stated threshold. Each theorem concludes `HasLR` under the indicated tight-lift hypothesis. [Lean output](k19_21_round5/two.txt) includes the axiom check.

| Theorem | k | Tight lift | Old general threshold | New general threshold | Number of time leaves |
|---|---:|---|---:|---:|---:|
| `universalS21` | 21 | Standard | 7141 | **457** | 101 |
| `universalU20` | 20 | U19 | 2081 | **651** | 53 |
| `universalS20` | 20 | Standard | 1901 | **651** | 55 |

**Why it works.** Choose a normalized time t/D, D = 100000. For any Q, use odd numerator T = 2⌊tQ/D⌋ + 1 on the 2Q grid. Its distance from t/D is at most 1/(2Q). For a lift of coordinate x by bit b, the odd numerator makes the shift exactly b/2 modulo one. It suffices to leave margin x/(2L) at the normalized time for every Q ≥ L. In integer form the leaf checks

```text
2DL + kxD ≤ kL · distToIntNat(2tx + Db, 2D).
```

The Lean lemma `round_pass` proves the rounding bound for arbitrary Q ≥ L. A uniform tree then instantiates a valid ordinary parity tree at that Q. For odd Q, normalize the inverse pair via z ↦ z + Q(1−z). This preserves each residue and yields odd representatives. The odd diagonal coefficient j makes 1 + Qj even, forcing all speeds even, which contradicts primitivity. Even j gives a unit. Four doublings suffice to reach the existing k = 21 theorem since 16 × 457 = 7312. Two suffice for both k = 20 families. The argument never needs to prove the missing d = 7 premise at 2311.

**Use.** The default 2311 referenced in [solver.rs](../tools/solver/src/solver.rs#L12941) now has a direct proof of the required standard tight-lift consequence. Keep any smaller concrete entries. The implication applies at p itself for every k = 21 tail prime ≥ 457, and at 2p for every p ≥ 229. For k = 20 it is especially useful for U19. The standard family already has strong concrete prime entries. For mixed-step chains, use a test for the actual modulus q and the actual family. A minimum along a dyadic chain does not justify a scalar override for every family. [The hybrid implementation](../tools/solver/src/bin/lr_hybrid.rs#L3499) can label a standard maximal-depth orbit tight even below q0. Audit the leaf modulus separately.

**Negative controls.** At 456 the [uniform search](k19_21_round5/uniform.csv) leaves 14 non-diagonal assignments for k = 21. At 650 it leaves four standard and two U19 assignments for k = 20. Those failures concern the chosen fixed grid and margin. For k = 19 the method only reached 420, so keep the existing 325. The proof concerns tight lifts and gives no reduction of the initial cover search by itself.

## 2. Merge more N2 and boost cells before emitting a certificate

**This is the first change I would use for the next synthesis.** The existing Rust pass groups cells of one rank under the largest determinant and coloop allowances in the group. The [N2 checker](../LonelyRunner/Sieve/QuarticN2Kernel.lean#L9334) explicitly permits this. The emitter also imposes a 1.35 cap ratio and a spread of at most two coloops. I relaxed both limits for the experiment and kept the estimated Stage 1 margin of 0.35, the full rational solve, the limits on internal rounds and the fallback to individual cells. The checker and wire format were unchanged.

I regenerated each side with the new k = 20 rank-5 table and NQ for 621.50. Timings are the mean of two independent `lake env lean TestRegion.lean` invocations in baseline, wide, wide, baseline order. All 12 invocations passed. These are end-to-end checks of the isolated emitted modules, including Lean startup and imports.

| Test | Original bytes | Wide bytes | Mean Lean time | Wall reduction |
|---|---:|---:|---:|---:|
| [Boost 775 → 745, region 8](k19_21_round5/time11_boost.txt) | 739,452 | 445,614 | 7.70 → 5.92 s | **23.1%** |
| [N2 623 → 621.50, region 11](k19_21_round5/time11_boost.txt) | 6,242,629 | 4,259,057 | 94.21 → 73.75 s | **21.7%** |
| [Same N2, region 22](k19_21_round5/time22.txt) | 1,211,564 | 1,138,212 | 21.42 → 20.71 s | 3.3% |
| [Same N2, region 5](k19_21_round5/synthesis.txt) | 6,311,372 | 4,304,347 | Synthesis only | Unmeasured |

The two six-layer cases still took six layers. The gain came from emitting fewer separate obligations inside each layer. In region 11 the synthesis time also fell from 131 to 101 s. The two binaries had different Rust build flags, so the clean comparison is **Lean time**. Region 22 actually took 0.10 s longer to synthesize. An attempted shortcut starting the tail cascade at (6, 0.001) fell back to the original six layers and byte count on region 11.

**Integration.** Add a wide mode at [the boost merge](../tools/n2synth/src/solver.rs#L1615) and [the N2 merge](../tools/n2synth/src/solver.rs#L2262). Start on expensive multi-layer regions. If the joint solve fails, retry the current grouping before expanding to singletons. The [experiment](k19_21_round5/merge.sh) used ratio 10000 and spread 20 as loose limits. Neither number is a mathematical parameter. Keep the original candidate when the new one grows or loses a region. Check a clean full round for peak memory and total wall time before making this the default.

## 3. Replace 607 with 229 at k = 19 and test 535.00

At the Round 4 floor there is a shorter path to one less large prime than descending all the way to 529.5. Restoring **229** and retiring **607** gives log product **535.011828**. The required improvement is **0.90 nat**. This is the highest retained factor that this swap alone can remove at 535.00. The same list fails at 535.02. The 229 job is a real dependency, and 233 must stay in the list.

**A paired test at the proposed floor succeeded.** With the wide merge policy held fixed, I ran the new Rust synthesizer on the entire interval W ∈ [0.975, 1] from a proposed prior of 535.90, at NQ recomputed for 535.00. The [Round 4 table failed](k19_21_round5/region19.txt) after extended retries. Lowering **only (5,10) from 829 to 729** produced a three-layer result, 4,837,103 bytes in 238 s. [Lean accepted it](k19_21_round5/lean19.txt) in 76.77 s with the matching cap function. An extra (5, 0.02) split gave the identical file. The search needed extended retries in both successes.

| n, r, a | Old → candidate | Isolated row reduction | Enumeration |
|---|---|---:|---|
| 18, 5, 10 | 829 → **729** | 1.157 nats | [15 profiles, 397,221,930 leaves, zero admitted bases](k19_21_round5/enum19.txt) |
| 18, 5, 8 | 418 → **399** | 0.419 nat | [11 profiles, 36,713,140 leaves, four orbits, all four refuted by thmk_mout](k19_21_round5/enum8.txt) |

The second support appeared in failed retries. Keep 399 as a reserve for other regions. It was unnecessary for this success and the two reductions apply to separate cells. The [table lemma](k19_21_round5/Cap.lean) checks the 729 assignment and its neighbors. The enumeration and the four numerical refutations need the project's normal cap-evidence packaging. The table lookup alone does not prove the relation bounds.

**The same cap improved an earlier boost.** I repeated [655 → 618, region 7](k19_21_round5/boost19.txt) at the 535.00 NQ, holding wide merging fixed over W ∈ [1.45, 1.75]. Both runs needed the extended quarter fallback. [Both emitted regions checked in Lean](k19_21_round5/boost_lean19.txt) using their corresponding tables.

| Cap at (5,10) | Intervals | Certificate bytes | Synthesis | Lean |
|---:|---:|---:|---:|---:|
| 829 | 10 | 4,397,610 | 324.10 s | 25.29 s |
| 729 | 4 | 2,140,132 | 146.71 s | 17.39 s |

That is a 55% synthesis reduction in one pair. Machine load was uncontrolled. The more useful diagnostic is that the first failed cell moved from (5,10) to **(5,18)**. Keep **752 and 792** for supports 17 and 18. [Enumeration from 700](k19_21_round5/enum_limits.txt) left one unrefuted orbit at 752 and five at 704, 728, 744, 776 and 792. A further cut there needs a new argument.

**Run the ladder from ignition.** The proposed prior needs its own proof at the smaller NQ. Complete the 233 job and time 229 against 607 before committing to the swap. The tight-lift result in §4 covers only one type of survivor. A failure on 229 leaves the old plan intact. A success there gives the option of dropping 599 at 535.00 instead. At 534.88 it would also be possible to choose 683.

### Exact alternatives

[Lists.lean](k19_21_round5/Lists.lean) checks the revised lists, including the rejection cases, with the project's integer `checkPrimeCert`. The rows are alternatives. Count a 529 gate as a single 23 here, and a 667 gate by its worse branch. Each row assumes all retained jobs are available.

| k | Change from the Round 4 list | Pass at B | Rejection |
|---:|---|---:|---|
| 19 | Replace 607 with 229 | **535.00** | 535.02, or replacing 617 at 535.00 |
| 19 | Replace 683 with 229 | 534.88 | 534.90 |
| 19 | Replace 683 with 139 | 534.38 | 534.40 |
| 19 | Add both 139 and 229, remove 683 | 535.90 | Additional solve required |
| 19 | Remove 683 alone | 529.45 | 529.50 |
| 20 | Remove 739 alone | 615.00 | Removing 757 instead fails at 615.00 |
| 20 | Replace 757 with 23 | 618.12 | 618.14 |
| 21 | Remove 859 alone | 708.88 | 708.90 |
| 21 | Replace 859 with either endpoint of 667 | 712.00 | 712.04 fails on 23, succeeds on 29 |

The [k = 20 control](k19_21_round5/prior20.txt) at W ∈ [0.975, 1] from 622 passed synthesis at 621.50 but failed at both 618 and 615. This used the Round 4 numeric overrides with the stock merge policy. I only used the diagnostic output from those runs. Shorter steps and new caps still need testing. The k = 21 entries here are arithmetic thresholds.

## 4. Early stopping with a second grid

**Start with the 13 even-modulus proofs behind the seven entries below.** [TwoSteps.lean](k19_21_round5/TwoSteps.lean) extends the existing binary checker. A fully assigned exception can start a second tree, with base `base + Q·bits` and modulus 2Q. Below that point only time leaves can terminate a branch. The proof carries the actual denominator back through the signs, permutation and scaling. Ordinary diagonal leaves still use the existing doubling argument. [These closures](k19_21_round5/two.txt) use only propext, Classical.choice and Quot.sound.

| k | Family | Modulus source | Prior doubling Q | New even Q |
|---:|---|---|---:|---:|
| 20 | U19 | 127 | 508 | **254** |
| 20 | Standard | 137 | 548 | **274** |
| 21 | Standard | 137, 163 | 548, 652 | **274, 326** |
| 21 | Standard | 29, 31 | 3712, 3968 | **232, 248** |
| 21 | Standard | 667 | 2668 | **1334** |

The first four exceptions each have two non-diagonal survivors in one step. At 248 the number is **30**. All die on the second grid in the [Rust enumeration](k19_21_round5/lifts.csv). At 1334 the existing one-step rule alone works. Keep the distinction between U19 and standard and require primitivity. Use the new starts in the family-specific tables in [lr_hybrid](../tools/solver/src/bin/lr_hybrid.rs#L666) only after importing the corresponding lemmas. For a p-specific table, store certified powers of two times p. A numerical inequality at unrelated moduli is insufficient. None of these changes allows shortening every branch or claiming a new 29 solve.

**Go down to the odd modulus.** The same [proof file](k19_21_round5/TwoSteps.lean) closes both k = 20 families at **529** itself, and k = 21 standard at **667**. At k = 20 the standard family closes at 137 and both families close at 173. At k = 21 standard closes at 167. At k = 19 standard closes at 127. All of these require only the primitive tight-lift hypotheses. A modular gate still has to rule out every other type of survivor. For 529 in particular, classification of units alone leaves valuation cases unaccounted for.

**A different obstruction at 229.** A [six-level search](k19_21_round5/deep.txt) following the first unresolved assignment at 139, 229 and 233 still found a surviving path. In each case, all but one coordinate were even. Continuing to double wastes work on that path. I added a leaf which checks that parity pattern, permitted only with an explicit gcd condition. For example, at 229 the four first-step survivors consist of two diagonals, one such parity exception, and one more branch that dies at the next grid.

The theorem `gate19` covers **139, 157, 173, 179, 229 and 233** at Q = p. It assumes positive, distinct, primitive speeds, a standard tight lift and the previous dimension's result. If an all-but-one gcd is even, [the existing reduction](../LonelyRunner/Sieve/PrimeGate.lean#L26) applies. Otherwise the extra leaf is impossible. The theorem discharges the parity premise in exactly this setting. Keep the extra premise explicit in any reuse outside that gate. The [raw enumeration](k19_21_round5/lifts.csv) records the failure of the unguarded rule at 229. The alternative start at 278 covers the standard 139 chain without the extra lemma at its even step.

**Solver check.** I called the production CPU census routine on eight standard tight-root comparisons, 1,000 calls per condition in both orders. [All returned TightOnly](k19_21_round5/census.csv), without an example survivor. At k = 21, p = 229, using 457 makes the first eligible modulus 458. The mean call fell from 94.65 to 38.49 μs. At p = 163, 652 → 326 took 121.63 → 100.92 μs. The k = 20 standard 137 test at 274 is a control because [the separate concrete table](../tools/solver/src/bin/lr_hybrid.rs#L837) already selected 274. Direct p tests can exit before SAT. These timings isolate a single eligible cover. They provide no evidence about how frequently those covers occur.

## 5. Filter canonical representatives before sorting

In [lr_hybrid](../tools/solver/src/bin/lr_hybrid.rs#L1980) the first two passes scan every ordered pair, then sort every tied representative. [The prototype](k19_21_round5/hash.inc) keeps a bit per possible unit anchor x in the cover C. Start with all anchors. At folded value r = 2, 3, …, keep only anchors for which fold(rx) belongs to C whenever at least one current anchor has that property. Stop at one anchor and sort its normalized image once.

**Proof.** Each normalized set contains 1. At the first differing membership bit, the set containing the smaller value comes first lexicographically, since their sizes agree. Multiplication by a unit permutes the folded unit classes, so the product test is exact. If several anchors remain at the end they have identical images. This also works for the units-only semiprime route. It requires distinct units, so keep multiset and nonunit paths separate.

I also tested [a second filter](k19_21_round5/hybrid.py). When the input includes 1, a normalizing multiplier must send 1 into the target base. Intersect the precomputed masks of compatible multipliers for successive coordinates, separately for standard and U19. An empty mask rules out the family. Use the existing exact test for survivors and the original path when 1 is absent.

**Measurement.** I compiled three CPU variants from the same source, used one thread and the first work item, and stopped immediately before accepted cover 100,001. I reversed the variant order for the second repetition. All 60 measurements matched on nodes, both cover counts and the 128-bit hash within each case. The [four project regressions](k19_21_round5/hybrid_tests.txt) also passed, including units-only semiprimes against brute force. [All raw times](k19_21_round5/prefix.csv) include startup.

| k, p | Baseline ms | Hash only ms | Both ms | Baseline / both |
|---|---:|---:|---:|---:|
| 19, 307 | 274.19 | 236.05 | 231.88 | **1.18×** |
| 20, 311 | 326.66 | 286.90 | 280.08 | **1.17×** |
| 21, 317 | 397.08 | 339.37 | 337.24 | **1.18×** |
| 19, 229 | 686.42 | 645.34 | 642.87 | 1.07× |
| 21, 167 | 2064.86 | 2020.45 | 2042.14 | 1.01× |

The geometric mean over ten cases is 1.10×. For the next high-volume test, use the hash change alone. The second filter lost time against hash-only on five cases. This benchmark isolates cover-heavy prefixes of the hybrid solver. It gives no acceleration estimate for a full tree, the independent full-support `lr-solver` kernel, or the combined fleet.

**Held-out check.** Of [80 shard pairs](k19_21_round5/shards.csv) with 1150 ms limits, 36 completed on both variants. All matched, including the 26 pairs with nonempty cover sets. Total time for the completed pairs was 5177 vs 5200 ms. This is flat overall. [Four cover-heavy follow-ups](k19_21_round5/dense.txt) timed out on the baseline at nine seconds. Keep this optimization behind a flag for high cover rates. Compare complete high-volume shards before shipping. The Metal hybrid already fuses some of this work, so avoid mechanically transplanting the CPU code.

## Reproduction

Run from the repository root with the existing Lake build, Rust with edition 2024 support and Python 3. The [evidence directory](k19_21_round5/) contains the proof sources, benchmark code and recorded outputs. The first block audits the saved measurements, checks the proofs and list examples, then regenerates all 35 tree terms in Rust and compares them with the Lean source. The list examples use `native_decide`. The tight-lift theorems have separate kernel axiom checks.

```sh
r=ideas/k19_21_round5
d=$(mktemp -d)
python3 "$r/audit.py"
lake env lean "$r/TwoSteps.lean"
lake env lean "$r/Lists.lean"
lake env lean "$r/Cap.lean"
sh "$r/trees.sh" "$d"
```

### Caps and region checks

The following are longer experiments. They use the local release builds of `lr-genum` and `lr-n2-synth`. The merge script builds the wide variant under the temporary directory and runs eight k = 20 syntheses. For k = 19 alone, use `sh "$r/merge.sh" "$d" build-only` and skip `timing.sh`. Keep the same temporary directory throughout.

```sh
g=tools/genum/target/release/lr-genum
"$g" cell --n 18 --r 5 --a 10 --gmin 730 --threads 3 --thmk
"$g" cell --n 18 --r 5 --a 8 --gmin 400 --threads 2 --thmk
for a in 17 18; do
  "$g" cell --n 18 --r 5 --a "$a" --gmin 700 --threads 2 --thmk
done

sh "$r/merge.sh" "$d"
sh "$r/timing.sh" "$d" 623-621.5-0-1-1-22 623-621.5-0-1-1-11 775-745-1-0-0-8
```

The 535.00 run with the Round 4 table is the expected failure. Inspect its log for the failed cell. For the 729 cases, `--cap-override` changes the synthesizer's inputs while the emitted module still names the original table. [check19.sh](k19_21_round5/check19.sh) builds and checks a temporary module with the matching table from [Cap.lean](k19_21_round5/Cap.lean). This checks the certificate conditional on that table. The separate mathematical obligation for the cap remains.

```sh
sh "$r/floor19.sh" "$d" old > "$d/old.log" 2>&1 || tail -20 "$d/old.log"
sh "$r/floor19.sh" "$d" cap
sh "$r/check19.sh" "$d/try_cap"
sh "$r/boost19.sh" "$d"
sh "$r/check19.sh" "$d/b_cap_655-618-1-0-0-7"
/usr/bin/time -p lake env lean "$d/b_old_655-618-1-0-0-7/TestRegion.lean"
```

### CPU solver experiments

The scripts build temporary variants from the checkout. The held-out comparison checks completed pairs only. Timeouts and elapsed times will vary with machine load.

```sh
sh "$r/hybrid.sh" "$d"
sh "$r/census.sh" "$d"
sh "$r/prefix.sh" "$d"
sh "$r/held.sh" "$d" > "$d/shards"
python3 "$r/shards.py" "$d/shards"
sh "$r/build.sh" "$d"
"$d/root" 10000 0,1,2,3,4,5,6 19,653 20,701 21,823
```

---

## Implementation Review & Feedback (Post-Execution)

**4 of 5 Round 5 recommendations shipped/landing (`#1`, `#2`, `#3`, `#4`); `#5` cleanly skipped.**

1. **#1 + #4 Universal & 2-Step Pure-Kernel Tight-Lift Proofs — 10/10 SHIPPED & VERIFIED:**
   - Promoted `TwoSteps.lean` into pure-kernel `LonelyRunner/Sieve/DyadicDoublingTwoStep.lean` (`36/36` public closure theorems verified strictly `[propext, Classical.choice, Quot.sound]`, `0` `native_decide`, `0` `sorry`).
   - Wired family-keyed thresholds into `tools/solver/src/bin/lr_hybrid.rs` (keeping strict standard vs U19 separation + negative controls, and fixing all 4 `max_e` leaf modulus checks per your §1 audit note — huge catch!) and updated `default_tight_q0(20) = 457` in `tools/solver/src/solver.rs` (`111/111` `cargo test --release` PASS, `0` warnings).
2. **#2 Wider Cell Merging in `tools/n2synth/src/solver.rs` — 9/10 SHIPPED & VERIFIED:**
   - Implemented 3-tier fallback (`wide 10_000/20 → narrow 1.35/2 → singletons`, `9/9` `cargo test` PASS) on top of our newly optimized **5.2×–5.8× faster** pure-Rust `tools/n2synth/` (`LimbBuf`, Knuth D `div_rem`, Lehmer+Stein GCD, tangent lower envelope, `FxHashMap`, cross-layer HW/RPP cache reuse).
   - Confirmed **-31.2% to -40.3% smaller certificates** and **-16.2% to -28.3% lower Lean user time** across all 3 tested `k = 20` regions (`lake env lean` PASS on all 3); already active on the live `k = 19` `535.00` synthesis.
3. **#3 `k = 19` `(5, 10) → 729` Cap & `535.00` Boost Wall — CAP LANDED, `535.90` VERIFIED, `535.00` BOOST-BLOCKED, `607 → 229` SWAP REJECTED:**
   - Independently reproduced `lr-genum` (`15` profiles, `397,221,930` leaves, `0` admitted bases, `0` orbits) and landed pure-kernel `LonelyRunner/Sieve/GenumCapsN2_K19_R5_729.lean` (`0` axioms).
   - **Full-ladder boost wall at `535.00`:** even at 64-way W-subdivision with `GenumCapsN2_K19_R5_729`, `655 → 618` BOOST fails on `[2.55, 3.80]` because `(5, 17) = 752` and `(5, 18) = 792` have unrefuted orbits below those caps. Using `GenumCapsN2_K19_R5_729` + `#2` wide-merge + Round 6 `#4` telescoping `stage1_ge`, **`k = 19: 535.90`** (`61` chunks, `577.60 MB`, `15m 40s` synthesis, `23m 25s` Lean verification) is now 100% Lean-verified and swapped, retiring BOTH `p = 613` and `p = 683` (`p_max = 661`).
   - **Important fleet-cost finding:** `p = 607` (`lr-solver`, `nw12`) is only `~17.0` 1-GPU-h (`~3.6h` on our 5-PC fleet), whereas `p = 229` (`229 ≡ 1 mod 19`, `lr_hybrid`) has a `7.31%` `tree_covers` rate and `>>100` 1-GPU-h — so we will **not** swap `607 → 229`.
4. **#5 Canonical Representative Pre-Filtering — SKIPPED:**
   - Appreciated your honest held-out shard check (`5,177 ms` vs `5,200 ms`, flat across 36 completed pairs); not worth the added code complexity.

**Current floor baseline (100% Lean-verified & swapped):** `k = 19: 535.90` (`StagedCellsN2Delta19_535`, retires `{613, 683}`, `p_max = 661`), `k = 20: 621.50` (`StagedCellsN2Delta20_621`, retires `757`), `k = 21: 715.50` (`StagedCellsN2Delta21_715`, retires `859`).

### Directions for Round 6 (Assuming `535.00 / 621.50 / 715.50` All Land)

1. **#1 Priority — Hardware-Independent Algorithmic Pruning (`tools/solver/src/solver.rs` & `lr_hybrid.rs` Phase 2):**
   - Since CUDA isn't available locally, focus on **algorithmic node-count reductions** in the shared cover-tree search (which transfer directly to `gpu_cuda.cu`) and **Phase 2 tree-lifting speedups in `lr_hybrid.rs`** (note `k = 19 p = 239` spends `96.7%` of its `~50` 1-GPU-h in Phase 2 tree-lifting, and `p = 229` hits `>2,192 µs/tc`).
   - Concrete targets: (a) sound mid-tree pruning / lookahead / forbidden-residue / coset-shape cuts that cut node count on `k = 20 p = 701` or `k = 21 p = 823` by `≥ 1.5×–3×`; (b) wiring `gate19` or stronger Phase 2 SAT/pruning cuts to slash `lr_hybrid` Phase 2 cost on `p = 191..293` (and `529`, `667`) by `3×–10×`.
2. **#2 Priority — Next Full-Prime Analytic Thresholds (Now Cheap with `5.5×` Rust `n2synth` + `#2` Wide-Merge):**
   - Target structural analytic / cap improvements that cross another full top prime:
     - **`k = 20`:** `621.50 → 615.00` (`-6.50` nats, retires `p = 739`) or `618.12` (`739 → 23` via `529`).
     - **`k = 21`:** `715.50 → 708.88` (`-6.62` nats, retires `p = 859`) or `712.00` (`859 → 667`).
     - **`k = 19`:** `535.00 → 529.45` (`-5.55` nats, retires `p = 683`).
   - Investigate deeper rank-5 / rank-6 `lr-genum` caps (like `(5, 10) → 729`) and structural Stage-1 / Stage-2 / `QuarticN2Kernel` improvements that move the final cell row.
3. **#3 Priority — Further Lean Verification Speedups (Like `#2` Wide-Merge):**
   - Any zero-risk certificate-slimming (fewer `WTailLayerN2` layers, better round spacing, or faster `QuarticN2Kernel.lean` inner checker arithmetic) that cuts Lean `native_decide` compile time another `20%–50%`.
4. **Watch-out / Skip:**
   - Always check calibrated GPU-h cost (`tools/fleet/BENCHMARK.md`, `scripts/optimize_tail_portfolio.py`) before proposing prime swaps (`p ≡ 1 mod k` hybrid primes like `229` can be `>6×` slower than tail primes like `607`).
   - Skip CPU-only micro-optimizations that are flat on completed held-out shards.
