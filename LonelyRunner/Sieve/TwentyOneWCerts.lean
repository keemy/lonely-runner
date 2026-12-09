module

public import LonelyRunner.Sieve.TwentyOneWCerts.TrackP
public import LonelyRunner.Sieve.TwentyOneWCerts.TrackG

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 21` (`n = 20`) Certificates

Unified entry point re-exporting the parallel-compiled Track `P` (`TwentyOneWCerts.TrackP`)
and Track `G` (`TwentyOneWCerts.TrackG`) unconditional `FlagDispatch.WIntervalChainRat`
certificates (`M = 2048` dyadic, `r_hi = 11`, exact rational radii across all `0 ≤ s < j`,
ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 999`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `144` primes `[23..919]`,
  `ln(D · ∏ Q) = 850.1464 > B_tgt = 818.0000` (`12` `W`-intervals, `max_B = 817.6550`).
- **Track `G` (`GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20`):**
  `140` primes `[23..881]`, `ln(D · ∏ Q) = 822.9749 > B_tgt = 808.0000`
  (`8` `W`-intervals, `max_B = 807.9900`).

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.TwentyOneWCerts

open LonelyRunner LonelyRunner.WeightedRounding

/-! ## §1  Prime-Free Unconditional Bound -/

abbrev B_pf_twenty_W : ℚ := TrackP.B_pf_twenty_W

/-- **Unconditional Prime-Free Multi-Rank `W`-Sliced Log Bound for `n = 20` (`k = 21`):**
Proves `Real.log (speedProd v : ℝ) < 999` with ZERO `GenumCaps` and ZERO `hcell`/`hcoloop`. -/
theorem log_speedProd_lt_twenty_multirank_W
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 20 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_pf_twenty_W : ℝ) :=
  TrackP.log_speedProd_lt_twenty_multirank_W hprev v hv hprim

/-! ## §2  Track `P` (Pure-Kernel, Zero `GenumCaps`) -/

abbrev B_tgt_twenty_W_P : ℚ := TrackP.B_tgt_twenty_W_P
abbrev primes_twenty_W_P : List ℕ := TrackP.primes_twenty_W_P
abbrev NQ_twenty_W_P : ℕ := TrackP.NQ_twenty_W_P
abbrev modulus_twenty_W_P : ℕ := TrackP.modulus_twenty_W_P

theorem primes_twenty_W_P_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_twenty_W_P primes_twenty_W_P
      818 0 0 1 modulus_twenty_W_P = true :=
  TrackP.primes_twenty_W_P_primeCert_ok

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 20` (`k = 21`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_twenty_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  TrackP.posInt_twenty_multirank_W_P_of_primeDivs hprev hprime_divs

/-! ## §3  Track `G` (`GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20`) -/

abbrev B_tgt_twenty_W_G : ℚ := TrackG.B_tgt_twenty_W_G
abbrev primes_twenty_W_G : List ℕ := TrackG.primes_twenty_W_G
abbrev NQ_twenty_W_G : ℕ := TrackG.NQ_twenty_W_G
abbrev modulus_twenty_W_G : ℕ := TrackG.modulus_twenty_W_G

theorem primes_twenty_W_G_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_twenty_W_G primes_twenty_W_G
      808 0 0 1 modulus_twenty_W_G = true :=
  TrackG.primes_twenty_W_G_primeCert_ok

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` Endpoint for `n = 20` (`k = 21`):**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20`
(Stage 1 `FastGenum` plugs in as a one-liner), ZERO `hcell₁`/`hcell₂`/`hcoloop`,
strictly standard Lean axioms. -/
theorem posInt_twenty_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20)
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  TrackG.posInt_twenty_multirank_W_G_of_primeDivs hprev hgenum hprime_divs

end LonelyRunner.TwentyOneWCerts
