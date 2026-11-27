# Idea A: capacity (counting) pruning in the level-1 cover search

Status: **LANDED** in `tools/solver` (`LR_CAP=0/1/2`, default 2; `LR_CAP_MIN_REM`) and Lean
`FastSieve.capOK` / `LonelyRunner/Sieve/CapPrune.lean`. The patch here is kept as reference.

Originally: **VALIDATED** (sound by a 3-line argument; outputs bit-identical to the unpatched solver on ~860 runs; 5–100× fewer
nodes; wall-clock 5–8× at n = 10–11 with the round-3 look-ahead cut).

Indexing: Lean `k` = total runners, `n = k-1` moving speeds.

## 1. Why it matters for k = 16/17

At large p, level 1 (`I(n,ℓ=1,p)`) is tiny (basically the tight orbit), so **nearly all the time goes into proving that no
cover exists**. Unpatched `cover_dfs` nodes grow ≈ p^(n-2) (fitted exponents 4.0/4.9/6.1/6.2 for n = 6/7/8/9). The Lean
checker `coverSearchAux` (CoverChecker.lean:897) runs the *same* search, so it gets the same blow-up under `native_decide`.
A prunes both.

## 1b. Prior art (found online in round 2)

Allikvere, *Fourteen and fifteen lonely runners* (arXiv 2609.02604, Sept 2026), §4.1, already uses cut 1 ("discard a
branch if the remaining classes, even at best, cannot cover all uncovered times"). It adds:
* a **private-time bound**, Lemma 4.1: in a cover with s classes, some class covers ≥ q_s = ⌈max(0, 2·half − s·m)/s⌉
  times privately, with m = ⌊(p−1)/(n+1)⌋;
* a two-branch split (irredundant n-class covers vs. covers on ≤ n−1 classes);
* a lexicographic-min dedupe.

So cut 1 is known to work at k = 14/15 scale. What is new here:
* cut 2 (the closed-form LP dual);
* the measurements on *this* solver;
* the Lean soundness plan.

The project already has `exists_low_mult_private_class` (Multiplicity.lean), so the private-time normalization of the root
(scale the max-private class to 1) is the natural companion. It removes most of the n× orbit duplication.

## 2. Math

State of a DFS node: uncovered times `U ⊆ {1..half}`, `rem` = number of speeds still to choose, allowed set
`A = {v ∈ 1..half : v ∉ forb}`. For v ∈ A let `c_v = |mask_v ∩ U|`.

Any completion picks speeds v_1..v_rem ∈ A (repeats allowed, they don't help) and must cover U, so
`|U| ≤ Σ_j |mask_{v_j} ∩ U| ≤ Σ_j c_{v_j}`.

* **Cut 1 (capacity).** Prune if `Σ (rem largest c_v) < |U|`.
* **Cut 2 (weighted dual / LP).** Put `y_t = 1 / max_{v∈A, t∈mask_v} c_v` for t ∈ U, and prune at once if some t ∈ U has no
  allowed coverer. For every v ∈ A, `Σ_{t ∈ mask_v ∩ U} y_t ≤ c_v · (1/c_v) = 1`. So y is feasible for the dual of the
  fractional set cover, and #speeds ≥ Σ_t y_t. Prune if `Σ_t y_t > rem`.
  * Integer version for Lean: pick M (e.g. 2^20) and use `y_t = ⌊M / maxc_t⌋`. Then `Σ_{t∈mask_v∩U} y_t ≤ c_v⌊M/c_v⌋ ≤ M`,
    and you prune if `Σ_t y_t > rem·M`.

Both cuts are sound for the existing soundness proof. In that proof the remaining coordinates of an improper `u` reduce to
allowed v's (they avoid `forb`, see `hne_all`) whose masks must cover every uncovered time, by `exists_unmatched_coverer`.

The full LP (HiGHS, offline) at rem = 4 pruned ~100% of the sampled surviving nodes (n = 10, 11), and at rem = 5 only
3–20%. Cut 2 is the cheap closed-form part of that LP.

## 3. Solver change (`A_capacity_pruning.patch`, ~120 lines)

* `tools/solver/src/solver.rs`:
  * statics `CAP_PRUNE` (default 2) and `CAP_MIN_REM` (default 2);
  * a `cap_prunes` stat;
  * the block above, inserted in `cover_dfs` right before `match pick_mrv_time(...)`.
* `main.rs`: reads the env vars `LR_CAP` (0 = off, 1 = cut 1, 2 = cuts 1+2) and `LR_CAP_MIN_REM`.
* Round 3 addition, the **look-ahead cut**. It is on whenever the cap block ran. While branching on child v, the parent's
  numbers give the child's cut 1 for free: `need − c_v > Σ top[0..rem−1]` ⇒ skip the child. It is sound because the
  child's uncovered set is `U \ mask_v`, its allowed set ⊆ ours, and its counts are ≤ ours. Cost is O(1) per child.

`collect_work_items` and `cover_cert_rec` are untouched, so certificate output is unchanged. Turning cuts on there would
need the Lean change in §6.

Apply it to a scratch copy of the project (the patch paths are `a/tools/solver/src/...`):
```
# from the project root (copies only tools/solver, not .lake):
mkdir -p /tmp/lr-scratch/tools && cp -r tools/solver /tmp/lr-scratch/tools/ && rm -rf /tmp/lr-scratch/tools/solver/target
(cd /tmp/lr-scratch && patch -p1 < "$OLDPWD/ideas/A_capacity_pruning.patch")
cd /tmp/lr-scratch/tools/solver
cargo build --release
```
(`git apply --check -p1` on a copy: applies cleanly.)

## 4. Validation done (bot box, 8 threads)

**Equivalence.** I compared the unpatched binary against `LR_CAP=2`, ignoring timing, `cover_nodes` and the thread-order
dependent "example survivor". Status, `l1_covers`, `lifts`, `fast/full/gcd/few_ext` and the survivor count were identical:

| sweep | configs | diffs |
|---|---:|---:|
| `solve`, n = 6..9 × 20 primes 7..151 × steps {1,2,3,2,2,3,3,2,2,2,5} | 560 | **0** |
| `solve`, n = 10..11 × p 43..211 × steps {1,2,2,2,2,2,2,2,2,2} (partial) | 60+ | **0** |
| `orbit-crt 10 p 2,2,2,2 11`, p ∈ {19,31,43,53,97,103,151,199,251} | 9 | **0** |

The only differences seen were runs that hit `--max-survivors` (search stopped early in a different order). That is
expected.

**Speed.** All rows have identical `l1_covers`. Nodes are given as unpatched → `LR_CAP=2`:

| case | nodes | wall |
|---|---|---|
| n=8 p=503 `solve … 2` | 2.72e9 → 1.79e7 | 33.2 s → 1.76 s |
| n=10 p=251 orbit-crt stage 1 | 1.93e9 → 3.34e7 (58×) | 14.6 s → 2.36 s |
| n=10 p=199 orbit-crt stage 1 | 3.9e8 → 4.6e7 | 2.79 → 2.09 s |
| n=11 p=251 `solve … 1` | 1.04e10 → 1.67e8 (62×) | 65.7 s → 12.3 s |
| n=12 p=251 `solve … 1` | >6.5e10 (timed out at 390 s, incomplete) → 1.77e9 | >390 s → 118 s |
| n=12 p=211 `solve … 1` | 1.33e10 → 1.37e9 | 76 s → 53 s (5.1M L1 covers, so leaf work dominates) |

Round 3, look-ahead cut. Nodes and wall are given as `CAP=2` → `CAP=2` + look-ahead; `l1_covers` were identical:

| case | nodes | wall |
|---|---|---|
| n=10 p=251 orbit-crt stage 1 | 3.34e7 → 1.93e7 | 2.45 → 1.81 s (14.3 s unpatched ⇒ **7.9×**) |
| n=11 p=251 `solve … 1` | 1.67e8 → 9.9e7 | 12.5 → 8.9 s (65.7 s unpatched ⇒ **7.4×**) |
| n=12 p=251 `solve … 1` | 1.77e9 → 9.8e8 | 115 → 86 s (unpatched > 390 s) |
| n=13 p=211 `solve … 1` (`CAP=2`, no look-ahead) | 6.1e10 → 7.6e9 | 349 → 263 s; 9.0e7 genuine L1 covers dominate |

Look-ahead equivalence vs. unpatched:
* 231 configs (n = 6..8 × 11 primes × 7 step chains): 0 diffs.
* Part of n = 9: 0 diffs. One pair differed only because the 50 s timeout cut it short. Rerun to completion
  (`solve 9 61 5`), both give identical `l1_covers`=190203, lifts and survivors.

Ablation at n=10 p=251:

| setting | wall |
|---|---|
| `CAP=1` | 4.38 s |
| `CAP=2` | 2.36 s |
| `CAP=2`, `MIN_REM=3` | 2.84 s |
| `CAP=2`, `MIN_REM=4` | 13.1 s |

So most of the value comes at rem = 2–3, so keep `MIN_REM=2`.

**Per-node overhead.** A pruned-tree node costs ~10× an unpatched node (recomputing all c_v is `half × nw` popcounts), so
wall-clock speedups are about 1/10 of the node ratio. That points to the next step.

## 5. Next engineering steps

Measured in round 3:
* **Incremental c_v is not a clear win at p ≤ 512.** The full recompute is half × nw ≈ 125 × 2 popcounts at p = 251. An
  incremental update costs |removed| × degree ≈ 22 × 23 decrements, about the same. The look-ahead cut gave the
  per-node saving instead (+35%). The cost per node stays ≈0.6–0.75 µs·thread, vs 0.06 µs unpatched.
* **Private-time root bound (Allikvere Lemma 4.1, `LR_PRIV`): no gain.** q_n = ⌈(2·half − n·m)/n⌉ is only ≈3 at
  n=10, p=251. Nodes 1.9305e7 → 1.9295e7.
* **Irredundancy prune (`LR_IRR`): no gain.** Valid when τ(p) ≥ n. Every chosen class must keep a private time. Nodes
  -0.0003% at n=10 p=251, n=11 p=251, n=10 p=401, n=11 p=307, because MRV already only adds classes that cover a new time.
* **τ(p) ≥ n certificate is cheap** (`LR_TAU`: search covers with ≤ n−1 classes). It takes 650k nodes / 0.08 s at n=10
  p=251, 3.2e6 / 0.4 s at n=11 p=251, 4.0e6 at n=10 p=401, 8.0e6 at n=11 p=307 (all τ ≥ n). At n=12 p=251, 22 covers
  with ≤ 11 classes exist, so τ < n there. This matters only for Allikvere-style two-branch splitting, which already
  exists in Lean (`two_branch_orbit_decomp`, FastSieve §5b).

(Code for `LR_PRIV` / `LR_IRR` / `LR_TAU`: `/workspace/lr-ideas/solver4` on the bot box. These are not in the patch.)

Remaining ideas:

1. Vectorize the c_v loop and the cut-2 loop (both are branch-free AND + popcount over ≤ 512-bit rows). Expect ≈2×.
2. Apply cut 2 only at rem ≥ 3 nodes whose cut 1 slack is small (`tot − need` < some threshold), to skip the float loop.
3. Incremental c_v only pays at larger p / nw (p ≈ 700–840 for k = 17 has nw = 6–7); re-measure there.
4. Optional full LP at rem = 4 (HiGHS or a tiny dual simplex) only if it costs < ~20 µs/node. Measured: it would remove
   ~95% of the remaining rem = 4 subtrees.
5. Orbit dedupe: each cover orbit is found n times, but that only affects the leaves. Dead-end search dominates and is
   not reduced (see the private-time measurement above).

## 6. Lean plan

Files: `LonelyRunner/Sieve/CoverChecker.lean` (search + soundness), optionally `FastCertChecker.lean` (fast chain search).

1. Add `capOK (half rem covered forb : ℕ) (masks : Array ℕ) : Bool`. It computes `U := fullMask &&& ~~~covered`,
   `need := popcount U`, `c v := popcount (masks[v] &&& U)` for v ∈ 1..half not in forb, and returns
   `need ≤ sumTop rem (list of c v)`. Use a `popcount` defined as a `List.range half` count of `testBit`, or `Nat.popcount`
   if available.
2. In `coverSearchAux`, case `rem' + 2`, use `if !capOK … then true else (existing match)`. Also case `1`: with rem = 1,
   the existing code already only tries the coverers of one uncovered t.
3. Soundness lemma `capOK_of_cover`: if there is a list `ws` of length ≤ rem with every `w ∈ A` and
   `covered ||| ⋃ masks[w] = fullMask`, then `capOK = true`. Proof:
   * `popcount U ≤ Σ_{w∈ws} popcount(mask_w ∧ U)` (a popcount subadditivity lemma, proved by induction on ws using
     `testBit_or`);
   * `Σ_{w∈ws} c_w ≤ sumTop rem c` (sum of any ≤ rem entries ≤ sum of the rem largest: sort, or induct with
     `List.sum_le_sum`, `List.Sorted`).
4. In `coverSearchAux_sound`, rem'+2 branch: from the improper `u`, the remaining coordinates give such a list. This is
   the same witness the proof already builds through `exists_unmatched_coverer` and `hforb`/`hne_all`. Then `capOK = true`,
   so the `if` reduces to the existing branch and the old proof goes through unchanged.
5. Look-ahead cut: the same `capOK` lemma applied to the child, plus monotonicity (child counts ≤ parent counts,
   child allowed set ⊆ parent's). A few lines.
6. (Optional) cut 2, integer version as in §2. Its lemma is `Σ_t ⌊M/maxc_t⌋ ≤ M · |ws|`, by swapping sums and using
   `⌊M/maxc_t⌋ ≤ ⌊M/c_w⌋` for t ∈ mask_w. ~150 more lines.

Estimated size: 150–300 lines. Payoff: the `native_decide` replay of the cover search shrinks by the same node factor
(10–60× now).

## 7. Re-run commands (bot box paths; adapt as needed)
```
O=tools/solver/target/release/lr-solver            # unpatched
N=/tmp/lr-scratch/tools/solver/target/release/lr-solver   # patched (see §3)
$O orbit-crt 10 251 2,2,2,2 11 --threads 8 ; LR_CAP=2 $N orbit-crt 10 251 2,2,2,2 11 --threads 8
LR_CAP=0 $N solve 11 251 1 --threads 8 --max-survivors 1000000000   # ablation (=unpatched behaviour)
LR_CAP=2 $N solve 11 251 1 --threads 8 --max-survivors 1000000000
```
Equivalence sweep script: `/workspace/lr-ideas/work/equiv.sh` on the bot box (compares normalized output lines).

## 8. Cost outlook for k=16/17

With cut 1 and cut 2 (no incremental yet), nodes at p≈251 are 1.6e7 / 3.3e7 / 1.7e8 / 1.8e9 for n = 9/10/11/12, which is
roughly ×5–10 per extra n. Extrapolated to n = 15 at p ≈ 520, that is ~1e12–1e13 nodes. At ~0.6 µs/node-thread now
(≈0.1 µs with incremental updates), that is O(10^2–10^3) core-hours for the largest k=16 prime. It is still the binding
cost, so combine it with smaller p_max (ideas C/E in IDEAS.md) and the incremental version.

Note: `CoverTables` asserts p ≤ 1025 (512-bit BitSet). That is fine for k=17's p_max ≈ 700–840.
