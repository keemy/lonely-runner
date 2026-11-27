module

public import LonelyRunner.Basic
public import LonelyRunner.Sharpness
public import LonelyRunner.UniversalBounds
public import LonelyRunner.Kronecker
public import LonelyRunner.Reductions
public import LonelyRunner.SmallCases
public import LonelyRunner.SixRunners
public import LonelyRunner.SevenRunners
public import LonelyRunner.EightRunners
public import LonelyRunner.NineRunners
public import LonelyRunner.TenRunners
public import LonelyRunner.ElevenRunners
public import LonelyRunner.TwelveRunners
public import LonelyRunner.ThirteenRunners

/-!
# Lonely Runner Conjecture Formalization in Lean 4

Root module re-exporting all verified results:
* `LonelyRunner.Basic`: `distToInt`, `LonelyRunnerConjecture`, `LonelyRunnerGap`, equivalences,
  sign-symmetry/deduplication, and trivial cases `k = 0, 1`.
* `LonelyRunner.Sharpness`: Dirichlet's pigeonhole proof that `1 / k` is sharp for all `k ≥ 2`,
  and achievability at `t = 1 / k` for speeds `0, 1, ..., k - 1`.
* `LonelyRunner.UniversalBounds`: elementary open-interval covering and quadratic pre-run bounds
  for all `n` (Wills's `1 / (2n)`, improved `2 / (4n - 1)`, and exact `1 / (n + √(n² - 2n + 2))`).
* `LonelyRunner.Kronecker`: full `d`-dimensional continuous Kronecker approximation theorem.
* `LonelyRunner.Reductions`: interval-hit lemma, lacunary induction lemma, and the general
  Bohman–Holzman–Kleitman real-to-integer reduction for all `n`.
* `LonelyRunner.SmallCases`: full real-speed proofs of `LonelyRunnerConjecture k` for all `k ≤ 5`.
* `LonelyRunner.SixRunners`: full real-speed proof of `LonelyRunnerConjecture 6` and
  `lonelyRunnerConjecture_le_six` (`∀ k ≤ 6, LonelyRunnerConjecture k`).
* `LonelyRunner.SevenRunners`: sieve proof of `LonelyRunnerConjecture 7` and
  `lonelyRunnerConjecture_le_seven`.
* `LonelyRunner.EightRunners`: sieve proof of `LonelyRunnerConjecture 8` and
  `lonelyRunnerConjecture_le_eight`.
* `LonelyRunner.NineRunners`: sieve proof of `LonelyRunnerConjecture 9` and
  `lonelyRunnerConjecture_le_nine`.
* `LonelyRunner.TenRunners`: sieve proof of `LonelyRunnerConjecture 10` and
  `lonelyRunnerConjecture_le_ten`.
* `LonelyRunner.ElevenRunners`: sieve proof of `LonelyRunnerConjecture 11` and
  `lonelyRunnerConjecture_le_eleven` (hybrid: emptiness `[2,2,2,2,11]` on small
  primes, idea-B orbit shards for `p > 110`).
* `LonelyRunner.TwelveRunners`: sieve proof of `LonelyRunnerConjecture 12` and
  `lonelyRunnerConjecture_le_twelve` (rust-trust emptiness `[2,2,3]` on
  `primesElevenTrust`; glue proved).
* `LonelyRunner.ThirteenRunners`: sieve proof of `LonelyRunnerConjecture 13` and
  `lonelyRunnerConjecture_le_thirteen` (rust-trust tight-only `[2,2,2,2]` on
  `primesTwelveTrust`, DualCap threshold, idea B; glue proved).
-/
