# Idea M: composite moduli m = q^e in the prime gate (k=16): audit, fix, and which moduli pay

Status: **LANDED** in `tools/solver/src/math.rs` (`CoverTables` odd modulus; `ell_primes = prime_divisors(ell * p)`).
* Fix: **VALIDATED** by brute force, 0 missing Lean-improper classes in 31 configs.
* Usable moduli at k=16: **only 361 = 19²**. 81, 125, 243, 289 and 343 have infeasible genuine survivors.

The original patch is kept in `M_composite_moduli.patch` for reference.

## 1. Background

`PrimePowerGate.dvd_speedProd_of_no_extImproper_pow` accepts any modulus p > 0:
* if `∀ w, ¬ isExtImproper ell p w`, then p ∣ speedProd v;
* ℓ needs no coprimality with p.

With m = q^e and q^{e−1} already in `baseLcm`/extras, this adds ln q to log lcm. `extraPrimePowersFifteen`
(25, 27, 32, 49, 121, 169) is certified separately, +10.31 nats, not yet folded into D.

## 2. Soundness audit of `lr-solver` for composite m

| item | Lean | solver (before) | effect for m = q^e |
|---|---|---|---|
| `inB` | x < ℓm ∧ m ∤ x | speeds 1..(m−1)/2, ± symmetric, lifts v + j·m | same |
| time witness | ∃ t < ℓm, all ‖t w_i/(ℓm)‖ ≥ 1/(n+1) | masks/good4 tables over all t | same |
| gcd obstruction | gcd(gcdExcept w i, ℓm) ≠ 1 | only primes of ℓ | **misses d = q** |
| few-exception | any prime d ∣ ℓm | only primes of ℓ | **misses d = q** |
| root v=1 / sorting / fix0 | unit scaling, ±, permutation | v0 = 1, sorted, fix0 on 2-prefix | fine (some coordinate is a unit mod q, else gcd fails) |
| repeated speeds | `hI` ranges over **all** w, including non-injective | "covered, rem ≥ 1" branch completes with already-used speeds | correct; this is the n=5 m=49 "quirk" (271 = multiset brute force) |

* The missing d = q rules only add survivors: the improper set is a superset, so EMPTY verdicts are sound. But they create
  spurious survivors.
* At n=7, steps [2,2,2], m = 121, 289 and 361 are reported SURVIVOR without the fix and EMPTY with it.
* For prime p the extra d = p never fires, because all coordinates are units mod p. 9 prime configs at n=6–11 give
  byte-identical counters.

**Fix (the patch):**
* `let ell_primes = prime_divisors(ell * p);` in `LevelTables::new`;
* relax `CoverTables::new` to assert an odd p ≥ 3 instead of a prime p.

**Validation:**
* `bfm.c` is an exhaustive brute force of Lean `isExtImproper`: classes under units, ± and permutation, multisets
  included.
* It was compared with the solver's survivor list in 31 configs: n=4–6; m ∈ {25, 27, 31, 37, 49, 81, 121, 125}; steps
  1, 2, 3, 5, 7, 2·3, 2·5, 3·2, 2·2·3, 3·3, 5·2, 7·2.
* After the fix: **0 missing, 0 extra**. Before the fix: 0 missing, with extras in 5 configs.
* The patched original solver also matches the box copy on 12 composite and prime configs.

**Lean note:** the Rust certificate (`cert.rs`) checks that d divides the level, so a d = q few-exception or gcd step
should be accepted. Check whether the Lean CoverChecker replay assumes a prime p before relying on it.

## 3. Which composite moduli die at k=16? (the real question)

### 3.1 The n=7 analogue (K=8)

Steps [2,2,2], fixed solver:
* EMPTY: 49, 121, 169, 289, 343, 361, and every prime 47–149.
* SURVIVOR: 25, 27, 81, 125, 243.
  * They survive ×2, ×2×2, ×5 and ×7.
  * They die **only after a ×q step**: [2,2,2,3] for 27, 81 and 243; [2,2,2,5] for 25 and 125. The brute force
    agrees on q-steps.

### 3.2 The n=15 Knuth sample with lifting

The sampler is `lr-solver klift`, in `/workspace/lr-ideas/solver8` (`src/knuth.rs::run_lift`). It samples
level-1 cover leaves with Knuth weights and runs the real lift on each. Calibration at n=7 m=81: 3.4e4 ± 0.3e4 survivors
vs exact 36,297.

| m | L1 covers | survivors after [2,2,2,2] | verdict |
|---|---|---|---|
| 81 | 3.2e9 | ≥ 1e14 | needs ×3 (3^14 per survivor): infeasible |
| 125 | 1.7e9 | ~4e11 | needs ×5 (5^14 ≈ 6e9 per survivor): infeasible |
| 243 | 3.3e11 | ~2e14 | infeasible |
| 289 | 4.3e9 | ≥ 5e11 (1e6 probes: heavy leaves, every one capped at 2e5) | infeasible |
| 343 | 4.1e9 | ≥ 3e14 (capped) | infeasible |
| **361** | ~8e6 | **0** (6e6 probes) | **usable**; cost = cover search ≈ 9.8e11 nodes |

**Why (the q-block).** Survivors carry a block of ≤ 8 coordinates that are multiples of q, plus ≥ max_e+1 unit
coordinates. Example at 289: (1, 92, 38, 56, 6, 115, 70 ; 17·{1..8}).
* Even (1, 17·(1..8), 1,1,1,1,1,1) is a level-1 cover with ≥ 1e6 lifted survivors at L = 16·289.
* Lifted survivors were checked IMPROPER by an independent Python implementation of `isExtImproper` (`leancheck.py`).
* Few-exception at d = q only kills ≤ max_e(15, q) unit coordinates (q=3: 2, 5: 4, 7: 6, 17: 5, 19: 6), so at n=15
  the block fits.
* For 361 a targeted search does find block covers with 19·(1..8), but all of them die at ×16. A sweep over all blocks
  S ⊆ 19·{1..9} with |S| = 5–8 is in `/workspace/lr-ideas/work/m/block361.out`.

## 4. Budget consequence (k=16)

Exact knapsack over the 92 Knuth prime costs, using 4.6e4 core-hours for 9.5e13 nodes:

| added | dropped | p_max | core-hours |
|---|---|---|---|
| nothing | — | 521 | 4.6e4 |
| extras (+10.31) | 179, 499 | 521 | 4.2e4 (−9%) |
| **extras + 361** | **499, 521** | **509** | **3.85e4 (−16%)** |

## 5. How to use

1. The solver fix is already in `tools/solver/src/math.rs`. It is a no-op for primes and prevents wrong
   survivor counts for composites.
2. Run `lr-solver solve 15 361 2,2,2,2 --threads T` (k=16 tight orbit needs 16 | ℓ anyway).
   * Expected: EMPTY, at about the cost of a prime near 509 (9.8e11 level-1 nodes).
   * If it reports SURVIVOR, look at the survivors for a 19-block. 361 is then not usable.
3. Add 361 and the certified extras to the k=16 modulus list. Drop 499 and 521; the margin is about 0.03 nats, so
   recompute with the exact log B.
4. Don't use 81, 125, 243, 289 or 343 at k=16 unless a structural argument kills the q-block. A candidate is a q-block
   analogue of Idea B's polynomial method. It would need its own proof.

## 6. Side result (Rust only): fix0 on more steps

`compute_fix0_schedule` turns fix0 off entirely when a later step shares a prime with m. For example,
[2,2,2,3] at m=243 gives `ell_fix = 1`. Two observations:
1. For a step ×c whose primes all divide the current level L, every u = 1 + jL is a unit mod cL. Those u fix every
   reduction mod L and move coordinate 0 (= 1) to any of its c lifts, so fix0 is valid on that step.
2. The leading q-prefix lemma does not need `Coprime ell_rem (q^k p)`: units of Z/NM surject onto units of Z/N.

`LR_FIX0_EXT=1` in `/workspace/lr-ideas/solver8` implements both. Brute force agrees in 21/21 configs, 0 missing.
For Lean, `Symmetry.exists_canonical_extImproper_primePow` would need the generalisation.
