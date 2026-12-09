module

public import LonelyRunner.Sieve.TwentyWCerts.TrackP
public import LonelyRunner.Sieve.TwentyWCerts.TrackG

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 20` (`n = 19`) Certificates

Unified entry point re-exporting the parallel-compiled Track `P` (`TwentyWCerts.TrackP`)
and Track `G` (`TwentyWCerts.TrackG`) unconditional `FlagDispatch.WIntervalChainRat`
certificates (`M = 2048` dyadic, `r_hi = 11`, exact rational radii across all `0 ≤ s < j`,
ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 874`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `128` primes `[23..797]`,
  `ln(D · ∏ Q) = 742.4881 > B_tgt = 714.0000` (`11` `W`-intervals, `max_B = 713.8250`).
- **Track `G` (`GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19`):**
  `124` primes `[23..769]`, `ln(D · ∏ Q) = 716.0083 > B_tgt = 706.0000`
  (`8` `W`-intervals, `max_B = 705.6600`).

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.TwentyWCerts

open LonelyRunner LonelyRunner.WeightedRounding

/-! ## §1  Prime-Free Unconditional Bound -/

abbrev B_pf_nineteen_W : ℚ := TrackP.B_pf_nineteen_W

/-- **Unconditional Prime-Free Multi-Rank `W`-Sliced Log Bound for `n = 19` (`k = 20`):**
Proves `Real.log (speedProd v : ℝ) < 874` with ZERO `GenumCaps` and ZERO `hcell`/`hcoloop`. -/
theorem log_speedProd_lt_nineteen_multirank_W
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 19 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_pf_nineteen_W : ℝ) :=
  TrackP.log_speedProd_lt_nineteen_multirank_W hprev v hv hprim

/-! ## §2  Track `P` (Pure-Kernel, Zero `GenumCaps`) -/

abbrev B_tgt_nineteen_W_P : ℚ := TrackP.B_tgt_nineteen_W_P
abbrev primes_nineteen_W_P : List ℕ := TrackP.primes_nineteen_W_P
abbrev NQ_nineteen_W_P : ℕ := TrackP.NQ_nineteen_W_P
abbrev modulus_nineteen_W_P : ℕ := TrackP.modulus_nineteen_W_P

theorem primes_nineteen_W_P_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_nineteen_W_P primes_nineteen_W_P
      714 0 0 1 modulus_nineteen_W_P = true :=
  TrackP.primes_nineteen_W_P_primeCert_ok

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 19` (`k = 20`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_nineteen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_nineteen_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  TrackP.posInt_nineteen_multirank_W_P_of_primeDivs hprev hprime_divs

/-! ## §3  Track `G` (`GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19`) -/

abbrev B_tgt_nineteen_W_G : ℚ := TrackG.B_tgt_nineteen_W_G
abbrev primes_nineteen_W_G : List ℕ := TrackG.primes_nineteen_W_G
abbrev NQ_nineteen_W_G : ℕ := TrackG.NQ_nineteen_W_G
abbrev modulus_nineteen_W_G : ℕ := TrackG.modulus_nineteen_W_G

theorem primes_nineteen_W_G_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_nineteen_W_G primes_nineteen_W_G
      706 0 0 1 modulus_nineteen_W_G = true :=
  TrackG.primes_nineteen_W_G_primeCert_ok

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` Endpoint for `n = 19` (`k = 20`):**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19`
(Stage 1 `FastGenum` plugs in as a one-liner), ZERO `hcell₁`/`hcell₂`/`hcoloop`,
strictly standard Lean axioms. -/
theorem posInt_nineteen_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19)
    (hprime_divs : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_nineteen_W_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  TrackG.posInt_nineteen_multirank_W_G_of_primeDivs hprev hgenum hprime_divs

end LonelyRunner.TwentyWCerts
