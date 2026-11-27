# L. Lift-subtree prune in `lift_step_search` (validated, Grok Bot side agent)

**Status:** **LANDED** in `tools/solver` (default on; `LR_LIFT_PRUNE=0` disables) and
`LonelyRunner/Sieve/LiftPrune.lean` (`hasTimeWitness_of_lift_suffix` / `not_isImproper_of_lift_suffix`).
The original patch is kept in `L_lift_prune.patch` for reference.

## Problem

After the level-1 cover search, every level-1 cover v (mod p) is lifted one step at a time. A step with factor c
enumerates all c^(n−1) residue lifts (`fix0` keeps coordinate 0), and each leaf gets a fast 256-time witness filter,
then a full witness/gcd check. At k=16 the mid primes (97–260) produce ≈1.6e11 level-1 covers. A ×2 step costs 2^14
leaves per cover, ≈220 µs, so ≈1e4 core-hours.

## Idea

`coord_rec` already carries m, the set of fast-filter witness times that are good for every coordinate chosen so far.
For each coordinate j of the parent tuple, precompute

  AG_j = ∩_{a=0}^{c−1} good4(v_j + a·q_old),

the witness times that are good for **every** lift of coordinate j, and the suffix intersections S_j = ∩_{j' ≥ j} AG_{j'}.

On entering `coord_rec` at `coord`, if m ∩ S_coord ≠ ∅, there is a time t that is good for the chosen coordinates and
for every possible lift of each remaining coordinate. So t witnesses properness of **every** completion of this
subtree, and the subtree is skipped.

## Soundness

Let t ∈ m ∩ S_coord. For any completion u (u_j any lift of v_j for j ≥ coord), t is good for u_j when j < coord (t ∈ m)
and when j ≥ coord (t ∈ AG_j). So t is a grid-time witness at the new level, and `hasTimeWitness` holds. The
unpatched code would also reject every such leaf, at the fast-filter test, or else at the gcd or few-exception test,
which are only reached after the witness test fails. So survivors, and therefore every downstream result, are
unchanged.

Cost: n·c ANDs of 4×u64 per cover, plus one test per internal node.

## Validation

`LR_LIFT_PRUNE=0` vs `1` on the same binary (A patch + prune), comparing `l1_covers`, EMPTY/SURVIVOR and the full
survivor count:

* 18/18 configs SAME in the broad sweep (n = 6..10, p = 29..103, steps [2], [2,2], [2,2,2], [3], [3,3], [5], [5,2],
  [2,3]). The rest of that sweep was still running when this file was written, with output on the bot box in
  `/workspace/lr-ideas/work/equivLP.out`.
* Timed configs, all with identical survivor counts:

| n | p | steps | survivors | off | on | speed-up |
|---|---|---|---|---|---|---|
| 10 | 97 | [2] | 5533 | 344 ms | 65 ms | 5.3× |
| 11 | 113 | [2] | 77076 | 9.8 s | 0.81 s | 12× |
| 9 | 61 | [3] | 26356 | 3.2 s | 0.57 s | 5.6× |
| 10 | 101 | [2,3] | 10 | 7.8 s | 0.45 s | 17× |
| 12 | 157 | [2] | 2,653,493 | 675 s | 34.9 s | 19× |
| 13 | 113 | [2] (first 1.7e7 covers) | capped 3e6 | 122 s | 9.9 s | 12.4× |
| 14 | 113 | [2] (first ~1.2e7 covers) | capped 3e6 | 162 µs/cover | 5.1 µs/cover | 32× |

Lift checks per cover drop from c^(n−1) to tens. Examples: n=11 p=113 went from 2.15e9 to 1.5e6 checks; n=13 p=113
from 4,100 to 4.7 per cover.

## Expected effect at k = 16

Measured cost per level-1 cover at n=13, p=113, including the cover search:

| steps | prune off | prune on |
|---|---|---|
| [2] | 55 µs | 2.9 µs |
| [2,2] | — | 3.5 µs |

At n=15 the unpruned ×2 step is 4× larger (2^14), while the pruned cost is dominated by the precompute and survivors.
Measured per-cover cost with the prune grows ≈1.75× per n (2.9 → 5.1 µs from n=13 to 14), against 2–3× without it. So n=15 is ≈8–9 µs vs ≈330 µs unpruned, i.e. ≈1.6e11 × 8.5e-6 s ≈ **≈380 core-hours instead of ≈1.5e4** for the
mid-prime lifts. This also makes multi-step chains like [2,2,2] affordable at the mid primes.

## How to apply

Landed in `tools/solver` (default on). Disable with `LR_LIFT_PRUNE=0`. The patch is kept as reference:

```
LR_LIFT_PRUNE=0 ./tools/solver/target/release/lr-solver solve 10 97 2 --max-survivors 100000000
./tools/solver/target/release/lr-solver solve 10 97 2 --max-survivors 100000000
```

## Lean plan

FastSieve's lift enumeration (`fastCoverChainSearch` / the step search) can use the same rule. The lemma needed is:

  t good for every lift of every remaining coordinate ⇒ every completion has `hasTimeWitness`.

That is a two-line consequence of the definition. As a certificate it costs one witness time per pruned subtree, which
the checker re-verifies with the existing `gap_holds` tables.

## Possible next steps

* Use all witness chunks, not just the first 256 fast-filter times, in AG_j for the top 2–3 suffix levels.
* Add a capacity-style cut on the lift DFS: if the remaining coordinates' max |bad ∩ m| sums to less than |m|, prune.
  This is the same counting cut as in A.
