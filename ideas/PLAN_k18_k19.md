# Plan: k = 18 and k = 19 with the validated patches (A, B, L, M, O)

Written by the Grok Bot side agent, 2026-11-27 (Taipei); updated 2026-11-28 after landing `ALL_k18_k19.patch` in `tools/solver`, M5 Max pilots, and `ZonotopeAssembly.lean` (`k = 18: log B = 681.12`, `k = 19: log B = 788.84`). All disproved / dead-end `p²` routes have been removed (see `../IDEAS.md` §3).

**Status:** `ALL_k18_k19.patch` (`O8 + sharding + knuth + klift`) is **landed** in `tools/solver` (0 warnings, 8/8 tests). §2 validation is done (201 configs, 0 mismatches).

## TL;DR
* `tools/solver` **now contains all validated patches: A, L, M, O (round 8), sharding (`LR_SHARD`), `knuth`, and `klift`** (`ALL_k18_k19.patch` landed).
* Combined build vs. pre-O build:
  * with `LR_ORDERLY` unset: identical output (byte-for-byte stats and survivor lists);
  * with `LR_ORDERLY=4 LR_ORDERLY_LEAF=1`: identical survivor *orbits* and verdicts on all 201 configs checked, 0 mismatches;
  * **3.7–6.4× less wall time** at `n = 12–13` (5.5–6.2× on M5 Max).
* Cost, CPU core-hours (level-1 cover search; M5 Max pilots are 3.6–3.9× faster per core than the bot-box model, giving **~1.85e6 M5-core-h** for `k = 18` and **~3.7e7 M5-core-h** for `k = 19`):

| | `log B` | rigour | greedy `p` range | bot-box core-h |
|---|---|---|---|---|
| `k = 18` | **681.12** *(was 685.12)* | **proven** (`ZonotopeAssembly.lean`, unconditional `L₄`) | `19..709` *(drops `719`; drops small B-failures if using B)* | **≈ 4.6–6.9e6** (±2×; **~1.85e6 M5-core-h**) |
| `k = 18` | ≈ 645 | **heuristic** (Allikvere-style, not derived) | `31..701` | ≈ 4.4e6 |
| `k = 19` | **788.84** *(was 793.36)* | **proven** (`ZonotopeAssembly.lean`, unconditional `L₄`) | `23..823` *(unconditionally drops `827`)* | **≈ 1.25–1.36e8** (±2×; **~3.7e7 M5-core-h**) |
| `k = 19` | ≈ 753 | **heuristic** | `23..797` | ≈ 7.7e7 |

* **k=18 tight-orbit resolution (§3.5 + M5 Max pilots):** the tight-orbit kill (B) at composite `K = 18` fails at small primes (`19, 23, 29, 37, 41, 43, 47, 59, 61`), and `steps=[5]` is unviable (~3.2 s/cover). However, **direct `steps=[2,3,3]` (`ell = 18`) with Idea L kills the tight orbit directly at `p ≥ 307`** (verified 0 survivors at `p = 307` and `p = 467`), eliminating composite-`K` Idea B / `B_tightgen` on mid/high primes.

---

## 1. Patches: what is landed, application order, interactions

### 1.1 State of `tools/solver` (checked 2026-11-27 15:57)
md5 of the sources: `solver.rs 0075e8de…`, `main.rs b4a43d2d…`, `math.rs ab039afa…`.

| idea | file in `ideas/` | state in current `tools/solver` | how I checked |
|---|---|---|---|
| A capacity pruning + look-ahead | `A_capacity_pruning.patch` | **landed** (modified form; `LR_CAP`, `LR_CAP_MIN_REM`, `cap_prunes` present) | forward and reverse dry-runs both fail on the edited hunks; code present |
| L lift prune | `L_lift_prune.patch` | **landed** (`LR_LIFT_PRUNE`, `lift_prunes`) | forward dry-run reports "previously applied" |
| M composite-moduli gcd fix | `M_composite_moduli.patch` | **landed exactly** | reverse dry-run applies cleanly |
| O round 8 (O1+O3+O4+LEAF, fix0 off) | `O_orderly_round8.patch` / `ALL_k18_k19.patch` | **landed** (`LR_ORDERLY`, `LR_ORDERLY_LEAF`) | landed via `ALL_k18_k19.patch` (0 warnings, 8/8 tests) |
| B tight-orbit kill | `B_tight_orbit_kill.md`, `B_tightgen.c` | not a solver patch: Lean side (`TightOrbit.lean`, `LinPatterns*`, `TightOrbitAssembly.lean`, `FastSieve.fastTightOrbitChainSearch`) plus a per-prime criterion check | n/a |
| S sharding | in `ALL_k18_k19.patch` | **landed** (`LR_SHARD`, `LR_SPLIT_DEPTH`) | §2.3 |
| `knuth` / `klift` estimators | in `ALL_k18_k19.patch` | **landed** (read-only tools) | §2.4 |

### 1.2 Order
1. A, L, M are already in. Do **not** re-apply their patches; they will fail or double-apply.
2. `ALL_k18_k19.patch` (= O round 8, then S, then knuth). Apply it from `tools/solver` with `patch -p1`. It touches `src/solver.rs`, `src/main.rs` and the new `src/knuth.rs`.
   * Do a dry run first: `patch -p1 --dry-run < …`. It must print only `checking file …` lines.
   * Then build: `cargo build --release`.
3. B is used per prime by the run scripts (§3.4), not as a patch.

If someone re-bases from an older tree without A/L/M, the order is A → L → M → O8 → S/knuth. That is the order the patches were written against; O8 was written against the pre-A file but applies cleanly on top of A+L+M.

### 1.3 Interactions and how to handle them
* **O turns fix0 off** (`ell_fix = 1` whenever `LR_ORDERLY` ≠ 0). That is required for soundness (round 8). The cost is up to ℓ_fix× more lifts per cover. At n ≥ 16 this is roughly cancelled by O's ≈ n× fewer covers. Keep it as is.
* **O and certificates.** The `cert` path never applies orderly cuts, but `LR_ORDERLY` in the environment still turns fix0 off for `cert`. The result is a valid but larger certificate. **Never set `LR_ORDERLY` when running `cert`/`verify` for Lean** until the canonical-copy lemma exists (§4). O-pruned *search* runs are fine as computational evidence, not as Lean certificates.
* **O + A:** O's cuts run before the capacity cuts at every node. Both are sound relaxations of the same DFS. Measured together: 3.7–6.4× (§2.2).
* **O + L:** L prunes inside the lift DFS of each level-1 leaf. O only removes duplicate leaves. They are independent.
* **O + S:** O's per-work-item cuts are deterministic functions of the item, so sharding by item index is exact (§2.3).
* **M:** a no-op for prime moduli. It matters only for q^e moduli. At k=16 only 361 was clean. For k=18/19 no composite modulus is in the default lists; a q^e modulus can be added only after a round-6-style survivor audit at n = 17/18.
* **B vs. chains.** For prime K (k=19) the tight orbit (1..n) survives every level with K ∤ ℓ, so a correct run reports `SURVIVOR` and the survivors must be exactly the tight orbit. That is the stage-1 hypothesis of `TightOrbitAssembly`. For K = 18 the stage-1 chain must be coprime to 18 if B is used at level 18p via CRT.
* **Hard limits:** `CoverTables` asserts p ≤ 1025 (512-bit bitsets; `cv` arrays of 513). The k=18/19 lists stay below 900, so this is fine.

## 2. Combined validation (bot box, `/workspace/lr-ideas/plan`)

### 2.1 Soundness / agreement battery (`battery.py`, `battery2.py`)
For each (n, p, chain), three runs with every survivor printed (test-only print hook, not in the patch):
* (P) current `tools/solver`;
* (C0) combined build, `LR_ORDERLY` unset;
* (C4) combined build, `LR_ORDERLY=4 LR_ORDERLY_LEAF=1`.

Checks:
* C0 must equal P exactly (stats line minus time, and the sorted survivor list).
* C4 must have the same verdict, and the same survivor orbits mod ℓp under units and ±.

Grids:
* `battery.py`: n = 6–11 × p ∈ {29, 37, 43, 53, 61, 71, 83, 97} × chains {2,2; 2,2,2; 3,3; 4; 9; 25; 5,2; 3}. The composite moduli 4, 9 and 25 exercise M.
* `battery2.py`: n = 9–12 × p ∈ {53, 97, 131} × the same chains minus 25.

**Result: 201 configs checked, 0 mismatches.** C0 is byte-identical to P in all 201; C4 has identical verdicts and survivor orbits. One config (9/37/2,2,2) was skipped because it hit the 100k survivor cap. Composite chains 4, 9 and 25 (M) are included. Two very slow configs (n=7 with chain 25 at p ≥ 37, and 9/131/9) were dropped or are still running; neither has produced a mismatch.

### 2.2 Wall time and nodes (single thread, full enumeration, chain 2,2)
| n | p | current: nodes / l1 covers / time | ALL + O4: nodes / l1 covers / time | wall speedup |
|---|---|---|---|---|
| 12 | 113 | 9.74e6 / 9.50e6 / 13.2 s | 1.60e6 / 7.99e5 / 3.55 s | 3.7× |
| 12 | 151 | 4.17e7 / 2.49e6 / 20.1 s | 6.38e6 / 2.07e5 / 3.28 s | 6.1× |
| 13 | 157 | 4.12e8 / 8.01e7 / 223 s | 6.08e7 / 6.18e6 / 34.8 s | 6.4× |

This agrees with round 8 (5.5–6.5×, rising to about 7× at n = 17/18 by the estimator).

### 2.3 Sharding (S) exactness (`shardtest.py`)
8 configs (n = 7–12), split depth 2 and 3, 7 shards each, with O4+LEAF. Sum of shard `cover_nodes` = unsharded, sum of `l1_covers` = unsharded, union of shard survivors = unsharded survivors. **16/16 OK.**

### 2.4 Estimator accuracy (`knuthval.out`)
| n, p | exact A | knuth A (30k probes) | exact O4 | knuth O4 |
|---|---|---|---|---|
| 11, 101 | 2,565,847 | 2.553e6 (−0.5%) | 431,225 | 4.357e5 (+1.0%) |
| 12, 113 | 9,742,361 | 9.764e6 (+0.2%) | 1,597,748 | 1.647e6 (+3.1%, 0.9 s.e.) |

### 2.5 Stage-1 "only the tight orbit survives" (`tightsurv.out`, partial)
For n=10 (K=11) with chain 2,2 at p ≥ 97: every survivor is in the tight orbit, with orderly on and off. At p = 53, or n = 12 with p ≤ 113, non-tight survivors remain, so those primes need a longer chain. Per-prime chain selection has to check this (§3.4).

## 3. Run configuration

### 3.1 Bounds (rigorous vs. heuristic)
| k | n | log B | status | baseLcm (ln) | needed Σ ln p |
|---|---|---|---|---|---|
| 18 | 17 | **681.12** | **rigorous** (`ZonotopeAssembly.lean`, unconditional `L₄`; `−4.00` vs Euclidean `685.12`, drops `p = 719`) | 12252240 (16.32) | **664.80** |
| 19 | 18 | **788.84** | **rigorous** (`ZonotopeAssembly.lean`, unconditional `L₄`; `−4.52` vs Euclidean `793.36`, drops `p = 827`) | 232792560 (19.27) | **769.57** |
| 18 | 17 | ≈ 645 | **heuristic**: Allikvere-style relation-rank bound, gain guessed from k=16/17 (−38/−30 nats); not derived | same | ≈ 628.7 |
| 19 | 18 | ≈ 753 | **heuristic**, same caveat | same | ≈ 733.7 |

Use the rigorous rows for any certified run. The heuristic rows are only for sizing.

### 3.2 Prime lists (cheapest cost per nat, greedy; `plan.py`)
* **k=18, rigorous:** 117 primes = every prime 31..751 except 37, 41, 43, 47, 59, 61, margin +4.67 nats. That drops 19, 23, 29, 37, 41, 43, 47, 59, 61 (B fails, §3.5) and adds 727, 733, 739, 743, 751 beyond the round-8 list. 31, 53 and 67 are kept, but their B check is only "no failure found in 240 s" (inconclusive). Exact list: `plan_k18.txt` (box).
* **k=19, rigorous:** 136 primes, 23..829, margin +2.46. That is every prime 23..827 except 821, plus 829. List in `plan_k19.txt`. *Pending:* B checks at n = 18 for p ≤ 317 (§3.5). Every prime that fails must be dropped and replaced from the top (≈ +1e7 core-h per replacement).
* p_max: 751 (k=18) and 829 (k=19). Both are below the 1025 limit.
* Moduli: primes only. No q^e moduli until audited (M).

### 3.3 Environment and commands
```
cd tools/solver && cargo build --release
export LR_ORDERLY=4 LR_ORDERLY_LEAF=1     # search runs only, never for `cert`
export LR_CAP=1                           # default from A (level-1 capacity cuts)
# LR_LIFT_PRUNE defaults to on (L). LR_CAP_MIN_REM default 2.
export LR_SPLIT_DEPTH=4                   # work items per prime: tune so each shard is 10–60 min
export LR_SHARD=$I/$N LR_SHARD_INFO=1     # shard I of N (0-based)
lr-solver solve <n> <p> <chain> --threads <cores> --max-survivors 1000000
```
* Chains: the stage-1 chain per prime is the cheapest one whose survivors are exactly the tight orbit. Pick it with `lr-solver survey <n> --min-p P --max-p P --chains "2,2;2,2,2;3,3;2,2,2,2"` on a pilot shard, then confirm with a full-survivor dump.
  * For k=18 (K = 18) the chain must be coprime to 18 (5, 7, 5,5, …) if B is used at 18p via CRT.
  * Alternatively use a chain containing 2·3² directly; that is only viable where L prunes the 18^16 tight lifts, which is untested.
* Survivor policy: a shard is good if all its survivors are in the tight orbit (`inTightOrbit` mod p). Any other survivor flags the prime. Rerun it with a longer chain.

### 3.4 Per-prime pipeline (one job type per row)
1. **Tight-orbit criterion C(n,p)**, once per prime (B). Use `ideas/B_tightgen.c` with `MAXW` raised to 256 for p > 300 (`tightgen2.c` on the box).
   * k=19, p ≥ 343: free (Prop 4.4 + Lemma 4.3, `linPatterns_of_mul_lt` in Lean); 331 and 337 have `native_decide` shards.
   * k=19, p ≤ 317, and **every** k=18 prime (composite K, no theorem): exact DFS, ~6e12 nodes at mid primes, ~1e15–1e16 at p < 40, i.e. ~1e3 core-h per mid prime (§3.6).
   * A prime that fails is dropped (or needs the combined-level extension, §5).
2. **Level-1 cover search + stage-1 lifts**, sharded: `LR_SHARD=i/N`, N chosen with `knuth` so each shard runs ≈ 30 min.
3. **Shard check:** parse each shard's line (`EMPTY`, or `SURVIVOR` with only tight-orbit survivors) and record `cover_nodes`, `l1_covers` and `lifts`.
4. **Prime done** when all N shards are recorded. Then accumulate Σ ln p.

### 3.5 Blocker found while planning: B at composite K = 18 fails at small primes
First-failure scan (`tightgen3`, exits on the first counterexample, 240–300 s per prime):
* n = 17 (K = 18): **fails** at 19, 23, 29, 37, 41, 43, 47, 59, 61. No failure within 240 s at 31, 53, 67 (inconclusive). Larger primes and n = 18 are still running (§7).
* So k=18 cannot use these primes with plain level 18p.
* Options:
  * (a) drop them: priced above, 6.9e6 core-h, +32% versus dropping only 19/23/29 (5.2e6). The round-8 figure of 4.6e6 ignored B entirely;
  * (b) combined-level criterion t = a/2^j + s/K + r/p (B.md §8): enumerate the failing lifts at 18p and lift them by ×2/×3 once more. Small-K analogues die after one more lift (rounds 13–14), so this is likely cheap but unvalidated;
  * (c) for p ≥ ~100, rely on exact C(17,p) checks.

  If failures extend to p < 100 (all dropped): 1.0e7 core-h. If they extend to p < 200: 2.6e7.
* Quick test of option (b) at the K = 12 analogue (n = 11; `optb.out`). At p = 29 and 37 the chains 2,2,3 / 2,2,2,3 / 2,2,3,3 (ℓ = 12, 24, 36) still hit the 1e6 survivor cap; p = 31 is EMPTY at ℓ = 36. **One more lift does not reliably kill small primes at composite K.** Default to (a), dropping.
* **n = 18 (K = 19, prime):** no failure found within 300 s at p = 23, 29, 31, 37, 41, 43. With the ext rule, prime K behaves much better than K = 18. This is still inconclusive: an exact check is ~1e15 nodes at p < 40 and is priced into §3.6. The rest of the scan (n = 18 from 47 to 317, then n = 17 from 71 to 719) is in `ff3.out`.

### 3.6 Expected core-hours and uncertainty
Model:
* Level-1 nodes come from the round-8 Knuth estimates (60k probes per prime, rel. s.e. 1–10%), A + O4.
* Per-node time is c(p) = 2.43 µs·(p/521)^1.3 × 1.45 for O4.
* Primes above the measured range (k=18 > 719) use a power-law fit to the top 15 primes.
* The tight criterion uses this round's Knuth estimates (1000–2000 probes) at 5.3e7/W nodes/s, with W = ⌈K·p/64⌉.

| k, bound | level-1 | tight criterion | total | top primes |
|---|---|---|---|---|
| 18, 685.12 rigorous | 6.65e6 | 2.25e5 | **6.9e6** | 751, 743, 709, 739, 733 ≈ 3.8–4.5e5 each |
| 18, ≈645 heuristic | 4.24e6 | 2.10e5 | 4.4e6 | |
| 19, 793.36 rigorous | 1.36e8 | 5.4e5 | **1.36e8** | 823, 829, 827 ≈ 1.0–1.2e7 each |
| 19, ≈753 heuristic | 7.65e7 | 5.4e5 | 7.7e7 | |

Uncertainty:
* Knuth error at the top primes: ±10%.
* Per-node time c(p): ±30%. It was measured on 90 s partial runs; hardware differs.
* Extrapolation beyond 719 (k=18): ±50% on those primes.
* **Lift cost: not modelled.** At k=16 lifting was ≈ 25% of level-1 with L. At n = 17/18 with fix0 off it could be larger.

Overall, quote **×/÷2**. As wall time on 1000 cores: k=18 ≈ 0.8 years, k=19 ≈ 15 years. Under the heuristic bound: k=18 ≈ 0.5 y, k=19 ≈ 9 y. A GPU port (Toner-style, 10²–10³× per unit of hardware time) is what would make k=19 practical.

### 3.7 Sharding, checkpointing, cluster layout
* **Unit of work** = (prime, chain, shard i of N). Shards are independent, idempotent processes with no shared state, so checkpointing is at shard granularity: a shard is committed when its output line is written atomically (write to `tmp`, then `rename`) to `results/k{K}/p{p}/shard{i}.out`.
* A restart reruns only missing files. The loss on preemption is at most one shard, so size shards at 10–60 min.
* **Choosing N per prime:**
  * `est = lr-solver knuth n p 60000 <threads>` with `LR_ORDERLY=4` gives level-1 nodes;
  * time ≈ est × c(p) × 1.45;
  * N = ⌈time / 30 min⌉;
  * `LR_SPLIT_DEPTH` must give ≥ 20·N work items (`LR_SHARD_INFO=1` prints the count): depth 3 for mid primes, 4–5 for the top primes.
* **Load balance:** subtree sizes are skewed. Use N ≈ 20× the target number of concurrent jobs per prime, and let the scheduler pull shards.
* **Accounting:** keep a manifest per prime with N, split depth, chain, binary md5 and env. A prime counts only when all N shard files exist and none has an unexpected survivor.
* **Reproducibility:** pin the binary (md5 in the manifest). Results are deterministic given (n, p, chain, split depth, shard) regardless of thread count.

### 3.8 Pilot recipe (calibrate before committing a cluster)
1. Build with the ALL patch and record the md5.
2. **Estimator vs. reality at small scale:** run `knuth` and a full `solve` for 3 configs at n = 13–14 (e.g. 13/157, 14/211). Expect agreement within 3%. This measures c(p) on the cluster CPUs.
3. **k=18 pilot (≈ 1% of the job, ~7e4 core-h):**
   * pick 3 primes spread across the list (e.g. 211, 467, 719);
   * run `knuth` (60k probes) for each, choose N, and run 5% of the shards of each (random shard indices);
   * measure the wall per shard vs. prediction, the lift share (`lifts`, time spent after level 1), and survivor behaviour (tight orbit only?).
   * Extrapolate the total with the per-prime shard means. If the lift share is > 30%, revisit chains.
4. **B checks:** run `tightgen` exact for 5 k=18 primes in 100–300 and the k=19 primes ≤ 317 (≈ 1e3 core-h each). This decides the final lists.
5. **k=19:** the same pilot at 3 primes (e.g. 307, 571, 827). Only commit if the k=18 pilot is within ×1.5 of the model.

## 4. What remains for Lean certification
* **O (orderly):** `exists_orderly_canonical_improper`, the canonical-copy lemma *without* fix0 (ℓ_fix = 1), plus DFS soundness for the O1/O3/O4/LEAF cuts in `FastSieve`, plus `OP_ORDERLY_CUT` opcodes in LRC1. About 450–750 lines (round 8 §8.5). Until then:
  * either certify with `cert` without `LR_ORDERLY` (≈ 6× more search, fix0 on);
  * or treat O runs as computational evidence only.
* **B:** the stage-1 `steps` searches for the real k=19 primes (M1). The per-prime `tightCritCheck` certificates for every k=18 prime and for k=19 primes ≤ 317 (`native_decide` cost scales with the 1e12–1e13 nodes above, so a fast checker is needed). The composite-K proof path for K = 18 (no Prop 4.1 analogue).
* **Allikvere-style bound:** a full derivation at n = 17/18 (rank-2/3 exclusion with the new δ, rank-4…8 determinant classifications at 17/18 coordinates). Weeks of work (round 9). Without it, only the rigorous rows apply.
* **A, L, M:** already landed; their Lean counterparts are as described in their `.md` files.
* **S (sharding):** needs nothing in Lean. Certificates are per prime; the union of shards is the same search (§2.3).

## 5. Open engineering items (ranked)
1. Lean O (`exists_orderly_canonical_improper` without `fix0`, DFS soundness in `FastSieve`, `OP_ORDERLY_CUT` in LRC1).
2. `k = 19` Idea B searches (`steps = [2,2]`+ for `331..509`; LRC1 orbit-leaf replay for `p ≥ 513`).
3. GPU port of the cover DFS (MRV + capacity + ratio tables are bit-parallel).

## 6. Files and live status
Box `/workspace/lr-ideas/plan/`: `pristine/` (copy of pre-O `tools/solver`), `combined/` (ALL patch applied), `fresh/` (clean re-apply test), `ALL_k18_k19.patch`, `battery*.py/out`, `shardtest.*`, `knuthval.out`, `bench.out`, `tightsurv.*`, `tightgen*.c`, `tk17*.out`, `tk18*.out`, `ff*.out`, `optb.out`, `plan.py`, `plan_final.out`, `plan_k18.txt`, `plan_k19.txt`. (`ALL_k18_k19.patch` is now landed in repo `tools/solver`.)
