# Round 6 · k = 19–21

**Pilot the first three changes together at k = 19, p = 239.** On 12 complete k = 19 work items, they reduced Phase 2 time from **30.25 to 4.98 seconds** and total CPU time from **31.88 to 6.64 seconds**. The two slowest p = 239 items account for most of that prime's measured time. Replay items 286 and 352 first. The [port script](k19_21_round6/port.sh) builds a temporary copy with the solver's deadline checks. All experiments here leave production and fleet jobs alone.

| Rank | Change | Decisive evidence | Recommendation |
|---:|---|---|---|
| 1 | Reuse odd-time coverage columns | 308 → 126 ms on 900 length-17 roots at p = 239 | First integration candidate |
| 2 | Prune impossible two-residue completions | 5.25–8.73× in a separate test of this cut on 17 expensive roots | Enable for two free coordinates |
| 3 | Check each time at its last relevant assignment | Further 126 → 69 ms on the same 239 batch | Enable for one free coordinate |
| 4 | Move a small tail cut ahead of the long k = 20 cascade | Six layers became two, with 31.9–33.8% lower Lean wall time | Try on the next synthesis |
| 5 | Refine the full-support weight bound using momentum | 1.55× and 2.45× fewer sampled nodes, higher CPU time | Research only |

## What changed since Round 5

I used the [Round 5 review](K19_21_VALIDATED_ROADMAP_ROUND_5.md#implementation-review--feedback-post-execution) and the later update about the failed boost. My planning bounds are **535.90, 621.50 and 715.50**. The review records synthesis at 535.90, completed verification at 621.50 and verification in progress at 715.50. I treat 535.00 as blocked. Keep 607. The review puts its cost around 17 single-GPU hours and puts 229 above 100. The [portfolio script](../scripts/optimize_tail_portfolio.py#L618) excludes 229 from that baseline. The CPU measurements below do not justify changing those costs.

[At the 535.00 NQ](k19_21_round6/wall.txt), I reproduced the failure on **both** coarse boost regions at 655 → 618, with cap 729 and unchanged supports 17 and 18. The earlier success at W ∈ [1.45, 1.75] does not cover [2.55, 3.80]. Even 654 → 653 fails on both regions while 644 → 618 succeeds in isolation. The smaller move 655 → 654.75 succeeds on both. Raising the search precision to 18 steps and eight significant digits failed on 655 → 618 and 654 → 653. Switching 654 → 653 to N2 also failed. These are synthesis diagnostics. I have no witness bridging the gap or excluding the [remaining orbits](k19_21_round5/enum_limits.txt). All solver tests below keep the prime lists fixed.

## Phase 2 measurements

I extracted actual tree roots after the production O5 test, then timed complete calls to `run_tree_half` with one worker, the default depths and no timeout. Each batch uses the same roots in forward and reverse variant order. The timer includes building the level tables, deduplication and checking descendants. I recorded a wrapping sum of the low 64 bits of the existing tuple hash over every canonical next-level set, keyed by its modulus. Every compared run agreed on that checksum, the total number of canonical nodes across levels and the final verdict. Hashes are regression checks. The proof of each pruning rule is given separately.

| k = 19, one free coordinate | Roots | Current | Cached columns | Columns + last-variable rule | Combined |
|---|---:|---:|---:|---:|---:|
| 239 | 900 | 308 ms | 126 ms | 69 ms | 4.44× |
| 229 | 900 | 663 ms | 218 ms | 149 ms | 4.45× |
| 233 | 900 | 411 ms | 149 ms | 88 ms | 4.68× |
| 191 | 900 | 1958 ms | 478 ms | 391 ms | 5.01× |
| 251 | 900 | 337 ms | 126 ms | 72 ms | 4.68× |
| 293 | 900 | 149 ms | 80 ms | 37 ms | 4.02× |

Values sum the two-run means over items 0, 37 and 87 at each p. [Raw timings](k19_21_round6/times.csv) also include two-free roots and unfiltered 512-root prefixes, all taken from the same items. These samples overlap. Avoid adding the totals or projecting their ratios onto fleet cost. For the fixed-size samples I selected the first 300 roots of length 17 and up to two of length 16 per item.

| Root selection | p | Roots | Current | All three changes | Speedup |
|---|---:|---:|---:|---:|---:|
| Two free | 239 | 5 | 6.921 s | 1.267 s | 5.46× |
| Two free | 229 | 6 | 7.764 s | 0.786 s | 9.88× |
| Two free | 233 | 6 | 7.916 s | 0.993 s | 7.97× |
| First 512 from items 37 and 87 | 239 | 1024 | 0.280 s | 0.063 s | 4.48× |
| First 512 from items 37 and 87 | 229 | 1024 | 4.215 s | 0.582 s | 7.24× |

The mixed 229 run contains just **three** two-free roots. The mixed 239 run contains zero. An exploratory 229 run on length 15 was interrupted after several minutes. There is no completed three-free timing here. The measurements concern Phase 2 only, on locally sampled inputs.

### Complete work items

The strongest solver evidence comes from **12 additional complete work items**, with no changes to the production entry point, cutoff depths, Phase 1 or SAT acceptance criteria. I used a separate 500 ms scan on the modified solver to locate work with tree roots, including two items which exceeded that scan limit. I selected the items for coverage of different workloads. This is a targeted comparison. The distribution of runtimes across the entire fleet could be quite different.

I ran each item with one thread in original, modified, modified, original order, with a 20 s timeout per run. All 48 runs finished. All returned `EMPTY`. Each block agreed on the cover nodes, counts, cover hash, survivor count and verdict. [Raw runs](k19_21_round6/shards.txt) and [audit](k19_21_round6/check.py) include Phase 1 time in the end-to-end result.

| p | Items | Tree roots | Phase 2 mean sums | Phase 2 speedup | End-to-end mean sums |
|---:|---:|---:|---:|---:|---:|
| 239 | 6 | 2,979 | 20.261 → 3.753 s | 5.40× | 21.819 → 5.332 s |
| 229 | 2 | 222 | 5.017 → 0.557 s | 9.00× | 5.051 → 0.597 s |
| 233 | 4 | 157 | 4.971 → 0.671 s | 7.41× | 5.013 → 0.712 s |
| **Total** | **12** | **3,358** | **30.249 → 4.981 s** | **6.07×** | **31.883 → 6.642 s** |

**Four-thread replay.** I repeated the comparison on 239 items 286 and 352, 229 item 341 and 233 item 385 with the deadline-aware port. The [four pairs](k19_21_round6/threads.txt) all matched the original counts, hash and verdict. Summed Phase 2 time went from 7.95 to 1.46 s (**5.44×**), and summed end-to-end time from 8.36 to 1.86 s. This was one run per variant on a subset of the table above.

The [14 CPU tests](k19_21_round6/tests.txt) passed. To include positive outputs, I also [compared exact sorted multisets](k19_21_round6/controls.inc) of emitted children for the original and modified routines before any canonical hashing. [Results](k19_21_round6/controls.txt) cover 8,100 full inputs with 3,695 outputs, 2,712 one-free inputs with 151,409 outputs and 2,700 two-free inputs with 822,369 outputs. Most partial tests used small dimensions. The larger full tests include 529 and 667 in the column routine. They do not establish a complete composite gate.

## 1. Reuse odd-time columns for full lifts

**Start here.** In [the Phase 2 callback](../tools/solver/src/bin/lr_hybrid.rs#L5020), a completed child at e = 1 has to pass an existence check at e = 2 before canonicalization. The [full lift routine](../tools/solver/src/bin/lr_hybrid.rs#L3259) rebuilds a clause for every odd time using every coordinate, even when one contradiction suffices. The same projected residues recur across many roots.

[columns.inc](k19_21_round6/columns.inc) constructs two coverage masks per folded residue x at fixed even m. A bit represents an odd time modulo 2m. The two columns correspond to x and m−x. Compute the union and the set hit by at least two coordinates a word at a time. A missing bit kills the lift. Each bit hit by just one coordinate forces its polarity. Opposite forces on that coordinate kill the lift, including conflicts across words. Only build clauses for still-uncovered times after applying all forces. Then call the unchanged SAT enumerator.

**Why this is exact.** For odd t, replacing x by m−x sends the distance d from zero modulo 2m to m−d. The two bad ranges are disjoint here. Every private time therefore imposes one necessary literal. Every unforced time still goes through SAT. Keep the existing symmetry choice on the first odd coordinate. This reasoning is for full tuples. An unused coordinate can invalidate a private-time inference on a partial tuple.

**Cost.** On the 900 one-free roots at p = 239, this change alone cut 308 ms to 126 ms. At p = 229 it cut 663 ms to 218 ms. A table for m = 478 takes about 30 KiB of column data. Share it read-only among workers, including the e = 1 lookahead, with the original fallback for m > 2048. The prototype rebuilds the same table at e = 2, so retaining it across those two calls is a possible small follow-up.

## 2. Decide whether two free coordinates can still cover the mandatory times

**This addresses the slow outliers.** At [the partial lift DFS](../tools/solver/src/bin/lr_hybrid.rs#L4722), an odd time becomes mandatory when all assigned coordinates miss it and no unassigned coordinate can hit it. The current test searches for pairwise disjoint candidate sets. Even when every two sets intersect, it may be impossible to hit all sets with two residues.

For each such time t, write C(t) for the eligible free residues. [two.inc](k19_21_round6/two.inc) maintains two possible-residue sets A and B. Place the first time in A by symmetry. For each remaining time, branch into (A ∩ C(t), B) or (A, B ∩ C(t)), omitting empty branches. If either current pool is contained in C(t), continue unchanged. Both pools must be nonempty at the end.

Any valid completion induces a partition by choosing one covering coordinate for each mandatory time. Conversely, a surviving partition admits a choice from each pool. The algorithm allows equal residues and ignores other constraints, so its rejection is sound for multiset completion. We check only the first 14 mandatory times, starting at five, whenever the set grows or at the root. A pass leaves the original search in charge. A failure on any subset suffices. The test shrinks the tree without changing the order or multiplicity of enumerated free covers.

**Isolated effect.** I reran the 17 two-free roots with the other two lifting changes held fixed. Adding this test cut the p = 239 batch from 7.05 to 1.34 s, p = 229 from 8.22 to 0.97 s and p = 233 from 9.94 to 1.14 s. The [single-pair ablation](k19_21_round6/pairs.csv) agrees on every checksum and verdict. Another 6,600 candidate-pool tests matched direct enumeration of the first residue and intersection for its partner. Keep the existing search above 1,024 eligible residues. A three-coordinate version would require new measurements.

## 3. Charge each odd time at the last variable that can hit it

For one free coordinate, [one.inc](k19_21_round6/one.inc) transposes each time clause into bitsets. Choose a fixed variable order greedily by how many times will lose their last remaining literal. Store two coverage masks and one mask of times expiring at each variable. Carry the currently missed times and the free-residue pool by value. Each assignment clears the times it hits. For each expired time still missed, intersect the pool with C(t). Stop if empty.

**Invariant.** Once the last variable of a clause is fixed, every remaining completion must supply its missed time through the free coordinate. Earlier intersection could discard a viable branch. Times with zero initial literals already constrain the starting pool. If no time ever needs the free coordinate, emit the shorter tuple exactly once. Enumerating every unused residue at that point changes the tree. The timed prototype checked deadlines outside this recursion. The [port version](k19_21_round6/port.txt) restores the check every 4,096 calls and passed all 14 CPU tests plus four additional replays of the complete items.

With #1 enabled, this reduced the p = 239 batch from 126 to 69 ms. At p = 293 it reduced 80 to 37 ms. At p = 191 the gain was smaller, 478 to 391 ms. Use the fixed implementation only when the time and pool masks fit. Larger cases keep the dynamic path. Phase 1 hashing stays unchanged.

## 4. Try the smaller tail cut first on the k = 20 final step

The Round 5 feedback describes using `--ge 3:1/1000,3:1/200,4:1/100` for k = 19. I transferred that sequence to **623 → 621.50** at k = 20, with the shipped wide merge policy and the 589 table. The baseline used `--ge 3:1/200`. The [cascade](../tools/n2synth/src/solver.rs#L2582) tries a terminal solve after a successful cut at s ≤ 3. Giving it a smaller eligible threshold can end the search before it falls back to the long low-weight cascade. The altered run used just one cut and a terminal layer on each of the two hard regions.

[All eight Lean checks](k19_21_round6/lean.txt) passed. I ran `lake env lean TestRegion.lean` in default, split, split, default order, with each file bound to the actual 589 cap table. The two-run means include startup and imports. Other local jobs were active. In region 5 the baseline ranged from 56.13 to 72.47 seconds. Even the slower split run came in below the faster baseline.

| Region and W | Certificate bytes | Mean Lean wall | Wall reduction | Mean Lean user time |
|---|---:|---:|---:|---:|
| 11, [0.975, 1] | 4,259,416 → 3,088,712 | 66.58 → 45.34 s | **31.9%** | 63.70 → 42.56 s |
| 5, [0.725, 0.8] | 4,296,497 → 3,118,717 | 64.30 → 42.57 s | **33.8%** | 60.64 → 40.03 s |

**Deployment.** Try the three-cut sequence on the expensive final regions of a future k = 20 synthesis, then retry the old sequence if it fails or grows. The production 621.50 ladder has already been verified. Rebuilding the entire ladder for this result alone has little value. The [single-region runs](k19_21_round6/synth.txt) also include the one-layer region 22 as a negative control. The emitted certificate there was byte-identical under both settings. I did not retime its verification.

## 5. Use a second integer weight search to reject more full-support branches

**The node target was achievable. The elapsed-time target remains open.** I added [a second search for a weight certificate](k19_21_round6/dual.inc) inside the [CPU pattern-table DFS](../tools/solver/src/solver.rs#L8391), after its existing pruning. This is a useful target for reducing the cost per iteration. I would leave it disabled in production.

Give each uncovered time t a nonnegative integer weight w(t). The gain of candidate v is the weight of all times it hits. For r remaining speeds, prune exactly when the sum of the largest r gains is strictly smaller than the weight still needed. Even counting all overlaps as useful then falls short. Repeated residues cannot add new times after their first use. The implementation declines to cut if fewer than r candidates exist. This bound uses the same coverage property as the current weighted-gain routine.

**What changes.** Start from the existing weights scaled by 64. Let h(t) count hits among the top r candidates. Update an integer velocity by retaining three quarters of its previous value and adding 16(1−h(t)). Scale the step by the current excess divided by the sum of squared hit errors, with a small positive offset, then clamp weights to [0, 1,000,000]. Momentum retains information from earlier candidate sets when nearly tied gains change order. Every cut uses a fresh exact integer sum. A poor step can waste time without affecting soundness.

| k, p | Remaining slots | Baseline nodes | +24 iterations | +64 iterations | Reduction factor at 64 | 64 without momentum |
|---|---:|---:|---:|---:|---:|---:|
| 20, 701 | 9 | 9,760 | 7,987 | 6,300 | **1.55×** | 8,336 |
| 21, 823 | 10 | 47,689 | 28,338 | 19,485 | **2.45×** | 31,668 |

**Scope.** I used O4, branch 4, WGain 4 with 16 rounds, one CPU worker and 30 work items per prime. The [benchmark patch](k19_21_round6/cover.py) deliberately selects just one prefix path per task. It compares the frontier speed list, coverage and forbidden masks byte for byte between settings, then exhausts the subtree below it. Node totals include the short common prefix. All 60 subtrees closed empty. The [64-iteration version](k19_21_round6/nodes.csv) reduced nodes on 59 of 60. The [zero-momentum control](k19_21_round6/plain.csv) isolates the effect of the update. A [positive control](k19_21_round6/positive.txt) with prefix sampling disabled at n = 11, p = 151 preserved 10,894 covers, the full cover hash and both tight survivors. **Never use the sampled binary to certify a prime.**

CPU times including process setup rose from 422 to 560 ms at 701 and 800 to 1,533 ms at 823. These are single sweeps under variable load. The naive prototype rebuilds all gains and selects the top r every iteration. Test the velocity update inside the [existing CUDA weight loop](../tools/solver/cuda/cover_dfs.cu#L7281) with a fixed iteration budget before considering any increase in rounds. Measure register spills and completed work per second on each architecture. The node counts concern the CPU search. No CUDA run was performed.

## Reproduction

Run from the project root with the working-tree solver and N2 changes described in the Round 5 feedback, Rust 2024, Python 3 and the project's existing Lake build. The [experiment directory](k19_21_round6/) contains the saved measurements. Python only prepares source files and summarizes outputs. The searches use compiled Rust. All generated executables and regions go under the temporary directory.

### Quick audit and suggested pilot

```sh
r=ideas/k19_21_round6
d=$(mktemp -d)
python3 "$r/audit.py"
python3 "$r/check.py"
sh "$r/port.sh" "$d"
```

The pilot above builds a CPU-only hybrid solver, runs its regression suite and replays four items. For a code review, compare `$d/port.rs` with the current [lr_hybrid.rs](../tools/solver/src/bin/lr_hybrid.rs). The [generator](k19_21_round6/make.py) disables Metal locally. Keep the production GPU backend when integrating.

### Longer solver comparisons

```sh
sh "$r/build.sh" "$d" controls col one two
"$d/controls"
sh "$r/timing.sh" "$d"
sh "$r/compare.sh" "$d"
sh "$r/held.sh" "$d"
sh "$r/threads.sh" "$d"
```

The four-thread replay uses the pilot executable built by the quick audit. The timings use [fixed root inputs](k19_21_round6/inputs/) for reproducibility. The [collector](k19_21_round6/collect.sh) and [input selection](k19_21_round6/inputs.sh) show how the lists were extracted. The collector uses a timeout, so some regenerated lists can be shorter on a busy machine. The complete work items come from the normal shard interface.

```sh
sh "$r/buildcover.sh" "$d"
sh "$r/nodes.sh" "$d"
sh "$r/ablate.sh" "$d"
sh "$r/positive.sh" "$d"
```

The full-support scripts are benchmark instruments. In particular, `nodes.sh` compares the same frontier under each iteration count. The ablation recompiles with velocity retention set to zero. The positive control turns prefix sampling off.

### Synthesis and verification

These require the release `tools/n2synth/target/release/lr-n2-synth` binary. The commands use the Round 5 wrapper for the starting numeric tables. The k = 19 wall tests include expected failures. The timing comparison uses the same checker and a fresh temporary directory for each variant.

```sh
sh "$r/testwall.sh" "$d"
for i in 11 5 22; do
  sh "$r/region.sh" "$d" "$i" 3:1/200 default
  sh "$r/region.sh" "$d" "$i" 3:1/1000,3:1/200,4:1/100 split
done
cmp "$d/default22/test_region.cert" "$d/split22/test_region.cert"
sh "$r/lean.sh" "$d" 11 5
```

---

## Implementation Review & Feedback (Post-Execution)

**4 of 5 Round 6 recommendations shipped and verified (`#1`, `#2`, `#3`, `#4`); `#5` benchmarked live on CUDA `sm_120` (`cafe-1`) and cleanly rejected (`NO-GO`).**

1. **#1 + #2 + #3 `lr_hybrid.rs` Phase 2 Tree-Lifting Overhaul — 10/10 SHIPPED & VERIFIED:**
   - Ported all three (`OddTimeColumns` cached odd-time coverage + `two_ok` exact 2-free-coordinate pruning + `lift_one` last-variable SAT elimination) into `tools/solver/src/bin/lr_hybrid.rs` while preserving the Metal/CUDA GPU Phase 1 backend and Round 5 `#1+#4` family-keyed thresholds/negative controls.
   - Independently audited and verified: `112/112` `cargo test --release` PASS (`0` warnings), `100%` parity across `977,473` emitted children in `controls.inc`, exact `l1_hash` / `census_covers` / `tree_covers` / `survivors` parity on `k = 19 p = 239` (`shard 286/100000` CPU & Metal), and **`5.33×` net Phase 2 speedup** on `k = 19 p = 239` items `286` and `352`. Deploying to all 5 GPU fleet workers (`cafe-1..4` `sm_120`, `office-1` `sm_86`) immediately.
2. **#4 Smaller Initial Tail Cuts (`3:1/1000,3:1/200,4:1/100`) — 9/10 SHIPPED & VERIFIED:**
   - Promoted to default `stage1_ge` for `k = 19` and `k = 20` in `tools/n2synth/src/main.rs` (`11/11` `cargo test` PASS, `0` warnings; `k = 21` remains empty as recommended).
   - Paired with Round 5 `#2` wide-merge and `GenumCapsN2_K19_R5_729`, cut the full `k = 19` `535.90` ladder from `99` chunks / `974.80 MB` down to `61` chunks / `577.60 MB` (`15m 40s` synthesis).
3. **#5 Momentum-Based Weighted Pruning — BENCHMARKED ON `sm_120` CUDA (`cafe-1`) & REJECTED (`NO-GO`):**
   - Implemented `LR_C2_MOMENTUM=1` inside `cover_dfs_fastlog_impl` (`tools/solver/cuda/cover_dfs.cu`) using 4-bit bit-sliced exact hit counts `h(t) ∈ [0..15]` and lane-private packed `int8_t` velocity registers (`0 B` SMEM, `64` regs — zero extra registers on `nw12`/`nw14`, `0` extra spills on `nw12`), verified `100%` GPU parity on `k = 12 p = 151` (`185,330` covers, identical hash, `2` tight survivors across Base / Mom r16 / Mom r24).
   - Paired `A, B16, B24, B24, B16, A` runs on `cafe-1` (`sm_120`, `LR_GPU_CPU_STEAL=0`, production flags):
     - `k = 20 p = 701` (`nw12`, `16:5`): `2.83×–3.33×` fewer GPU nodes, but wall time `1.00×` (`6,391` vs `6,386 ms`) and pure `gpu_ms` `0.95×` at `r=16` (`0.93×` at `r=24`).
     - `k = 20 p = 701` (`nw12`, `LR_GPU_REM=11` GPU-heavy): `1.53×–1.71×` fewer GPU nodes, `1.025×` wall / `1.029×` `gpu_ms` at `r=16`, `0.93×` at `r=24`.
     - `k = 21 p = 823` (`nw14`, `10:6`): `1.53×–1.69×` fewer GPU nodes, `1.001×` wall / `1.001×` `gpu_ms` at `r=16`, `0.94×` at `r=24`.
   - **Why it missed:** updating every uncovered time (including `h(t) == 1` with non-zero velocity) plus per-round momentum work offsets the `1.53×–3.33×` node reduction nearly 1:1 on GPU. Cleanly reverted; appreciated your honest CPU slowdown caveat up front.
4. **`k = 19` `535.00` Boost Wall Confirmed:**
   - Good call reproducing the `535.00` boost wall (`[2.55, 3.80]` blocked by unrefuted `(5, 17) = 752` and `(5, 18) = 792` orbits) and keeping `535.90` as the `k = 19` baseline.

### Directions for Round 7

**Current verified floor baseline:** `k = 19: 535.90` (retires `p = 613, 683`, `p_max = 661`), `k = 20: 621.50` (retires `p = 757`), `k = 21: 715.50` (retires `p = 859`).

1. **#1 Priority — `cover_dfs_fastlog` Full-Support Cover-Tree Speedups That Stay Branch-Light & Sparse (`tools/solver/cuda/cover_dfs.cu` & `solver.rs`):**
   - Round 6 `#5` proved that cutting nodes `1.5×–3.3×` only translates to GPU wall-time speedup if the per-node cost is *not* multiplied by dense per-time updates across all `nw` words.
   - Look for **cheap, sparse, or branch-free** pruning / branching / dual-bound improvements in the full-support cover search (`k = 20 p = 701`, `k = 21 p = 823`, `nw12`/`nw14`) where `node_reduction / per_node_work_ratio` is clearly `> 1.3×` even on CPU, or structural algorithmic cuts (e.g., stronger branching variable selection, cheap lookahead/unit-prop, meet-in-the-middle / 2-step closure at depth `rem = 2..3`, or `O(1)` bitset-only dominance/incompatibility cuts).
2. **#2 Priority — Next Full-Prime Analytic Drops (Especially `k = 20 → 615.00` or `k = 21 → 708.88`):**
   - Now that `tools/n2synth` is `5.5×` faster with wide-merge and telescoping `stage1_ge`, a full `k = 20` or `k = 21` ladder synthesizes in ~15–30 minutes and verifies in ~15–60 minutes.
   - Investigate what rank-5/rank-6 `lr-genum` caps or Stage-1/Stage-2/kernel improvements unlock another **full top-prime retirement**:
     - `k = 21`: `715.50 → ~708.88` (retires `p = 857`, saving ~40k+ 1-GPU-h!), or `~712.0` if `667 = 23×29` swap is net cheaper.
     - `k = 20`: `621.50 → ~615.00` (retires `p = 751`).
     - `k = 19`: `535.90 → ~529.50` (retires `p = 653`, if `(5, 17)/(5, 18)` boost wall can be broken via sharper caps or structural cuts).
3. **#3 Priority — Further `lr_hybrid.rs` Phase 2 / Small-Prime / Semiprime Gains:**
   - With `#1–#3` giving `5.3×–6.1×` on `lr_hybrid` Phase 2, check whether any previously-too-expensive hybrid primes (`p = 229` at `k = 19`, `p = 211..281` at `k = 20/21`, or semiprimes like `529 = 23²`, `667 = 23×29`) are now cheap enough to beat current tail primes on calibrated 1-GPU-h/nat, or whether another `2×–5×` remains in `lr_hybrid` Phase 2 (e.g., `e = 2 → 3` lifting or `gate19` / stronger SAT cuts).
4. **Skip:**
   - Dense per-time weight updates that trade node count 1:1 for per-node arithmetic.
   - Disk-only cert compression or sub-1-nat analytic tweaks that don't retire a prime.
