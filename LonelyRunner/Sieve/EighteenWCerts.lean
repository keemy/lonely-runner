module

public import LonelyRunner.Sieve.EighteenWCerts.TrackP
public import LonelyRunner.Sieve.EighteenWCerts.TrackG

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 18` (`n = 17`) Certificates

Unified entry point re-exporting the parallel-compiled Track `P` (`EighteenWCerts.TrackP`)
and Track `G` (`EighteenWCerts.TrackG`) unconditional `FlagDispatch.WIntervalChainRat`
certificates (`M = 2048` dyadic, `r_hi = 11`, exact rational radii across all `0 ≤ s < j`,
ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 655`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `100` primes `[19..617]`,
  `ln(D · ∏ Q) = 555.1021 > B_tgt = 536.5000` (`10` `W`-intervals, `max_B = 536.3850`).
- **Track `G` (`GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17`):**
  `96` primes `[19..587]` (drops `593`), `ln(D · ∏ Q) = 528.1486 > B_tgt = 527.5000`
  (`8` `W`-intervals, `max_B = 527.4450`).

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.EighteenWCerts

open LonelyRunner LonelyRunner.WeightedRounding

/-! ## §1  Prime-Free Unconditional Bound -/

abbrev B_pf_seventeen_W : ℚ := TrackP.B_pf_seventeen_W

/-- **Unconditional Prime-Free Multi-Rank `W`-Sliced Log Bound for `n = 17` (`k = 18`):**
Proves `Real.log (speedProd v : ℝ) < 655` with ZERO `GenumCaps` and ZERO `hcell`/`hcoloop`. -/
theorem log_speedProd_lt_seventeen_multirank_W
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_pf_seventeen_W : ℝ) :=
  TrackP.log_speedProd_lt_seventeen_multirank_W hprev v hv hprim

/-! ## §2  Track `P` (Pure-Kernel, Zero `GenumCaps`) -/

abbrev B_tgt_seventeen_W_P : ℚ := TrackP.B_tgt_seventeen_W_P
abbrev primes_seventeen_W_P : List ℕ := TrackP.primes_seventeen_W_P
abbrev NQ_seventeen_W_P : ℕ := TrackP.NQ_seventeen_W_P
abbrev modulus_seventeen_W_P : ℕ := TrackP.modulus_seventeen_W_P

theorem primes_seventeen_W_P_primeCert_ok :
    StagedCells.checkPrimeCert 12252240 B_tgt_seventeen_W_P primes_seventeen_W_P
      537 0 0 1 modulus_seventeen_W_P = true :=
  TrackP.primes_seventeen_W_P_primeCert_ok

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 17` (`k = 18`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_seventeen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  TrackP.posInt_seventeen_multirank_W_P_of_primeDivs hprev hprime_divs

/-! ## §3  Track `G` (`GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17`) -/

abbrev B_tgt_seventeen_W_G : ℚ := TrackG.B_tgt_seventeen_W_G
abbrev primes_seventeen_W_G : List ℕ := TrackG.primes_seventeen_W_G
abbrev NQ_seventeen_W_G : ℕ := TrackG.NQ_seventeen_W_G
abbrev modulus_seventeen_W_G : ℕ := TrackG.modulus_seventeen_W_G

theorem primes_seventeen_W_G_primeCert_ok :
    StagedCells.checkPrimeCert 12252240 B_tgt_seventeen_W_G primes_seventeen_W_G
      528 0 0 1 modulus_seventeen_W_G = true :=
  TrackG.primes_seventeen_W_G_primeCert_ok

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` Endpoint for `n = 17` (`k = 18`):**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17`
(Stage 1 `FastGenum` plugs in as a one-liner), ZERO `hcell₁`/`hcell₂`/`hcoloop`,
strictly standard Lean axioms. -/
theorem posInt_seventeen_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17)
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) :=
  TrackG.posInt_seventeen_multirank_W_G_of_primeDivs hprev hgenum hprime_divs

end LonelyRunner.EighteenWCerts
