module

public import LonelyRunner.Sieve.NineteenWCerts.TrackP
public import LonelyRunner.Sieve.NineteenWCerts.TrackGSetI
public import LonelyRunner.Sieve.NineteenWCerts.TrackGSetII

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 19` (`n = 18`) Certificates

Unified entry point re-exporting the parallel-compiled Track `P` (`NineteenWCerts.TrackP`),
Track `G` `SetI` (`NineteenWCerts.TrackGSetI`), and Track `G` `SetII` (`NineteenWCerts.TrackGSetII`)
unconditional `FlagDispatch.WIntervalChainRat` certificates (`M = 128`, `r_hi = 11`,
exact rational radii across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 762`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `113` primes `[29..677]`,
  `ln(D · ∏ Q) = 646.9991 > B_tgt = 646.9700` (`1` `W`-interval, `max_B = 646.4400`).
- **Track `G` `SetI` (`GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI`):**
  `109` primes `[23..659]`, `ln(D · ∏ Q) = 619.1368 > B_tgt = 619.1100`
  (`3` `W`-intervals, `max_B = 618.9650`).
- **Track `G` `SetII` (`GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetII`):**
  `109` primes `[23..661]`, `ln(D · ∏ Q) = 619.1676 > B_tgt = 619.1400`
  (`3` `W`-intervals, `max_B = 618.9650`).

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.NineteenWCerts

open LonelyRunner LonelyRunner.WeightedRounding

/-! ## §1  Prime-Free Unconditional Bound -/

abbrev B_pf_eighteen_W : ℚ := TrackP.B_pf_eighteen_W

/-- **Unconditional Prime-Free Multi-Rank `W`-Sliced Log Bound for `n = 18` (`k = 19`):**
Proves `Real.log (speedProd v : ℝ) < 762` with ZERO `GenumCaps` and ZERO `hcell`/`hcoloop`. -/
theorem log_speedProd_lt_eighteen_multirank_W
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_pf_eighteen_W : ℝ) :=
  TrackP.log_speedProd_lt_eighteen_multirank_W hprev v hv hprim

/-! ## §2  Track `P` (Pure-Kernel, Zero `GenumCaps`) -/

abbrev B_tgt_eighteen_W_P : ℚ := TrackP.B_tgt_eighteen_W_P
abbrev primes_eighteen_W_P : List ℕ := TrackP.primes_eighteen_W_P
abbrev NQ_eighteen_W_P : ℕ := TrackP.NQ_eighteen_W_P
abbrev modulus_eighteen_W_P : ℕ := TrackP.modulus_eighteen_W_P

theorem primes_eighteen_W_P_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_eighteen_W_P primes_eighteen_W_P
      647 1 3 100 modulus_eighteen_W_P = true :=
  TrackP.primes_eighteen_W_P_primeCert_ok

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 18` (`k = 19`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_eighteen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  TrackP.posInt_eighteen_multirank_W_P_of_primeDivs hprev hprime_divs

/-! ## §3  Track `G` `SetI` (`GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI`) -/

abbrev B_tgt_eighteen_W_G_SetI : ℚ := TrackGSetI.B_tgt_eighteen_W_G
abbrev primes_eighteen_W_G_SetI : List ℕ := TrackGSetI.primes_eighteen_W_G
abbrev NQ_eighteen_W_G_SetI : ℕ := TrackGSetI.NQ_eighteen_W_G
abbrev modulus_eighteen_W_G_SetI : ℕ := TrackGSetI.modulus_eighteen_W_G

theorem primes_eighteen_W_G_SetI_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_eighteen_W_G_SetI primes_eighteen_W_G_SetI
      620 16 556 10000 modulus_eighteen_W_G_SetI = true :=
  TrackGSetI.primes_eighteen_W_G_primeCert_ok

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` (`SetI`) Endpoint for `n = 18` (`k = 19`):**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI`,
ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_eighteen_multirank_W_G_SetI_of_primeDivs
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI)
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_G_SetI.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  TrackGSetI.posInt_eighteen_multirank_W_G_of_primeDivs hprev hgenum hprime_divs

/-! ## §4  Track `G` `SetII` (`GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetII`) -/

abbrev B_tgt_eighteen_W_G_SetII : ℚ := TrackGSetII.B_tgt_eighteen_W_G
abbrev primes_eighteen_W_G_SetII : List ℕ := TrackGSetII.primes_eighteen_W_G
abbrev NQ_eighteen_W_G_SetII : ℕ := TrackGSetII.NQ_eighteen_W_G
abbrev modulus_eighteen_W_G_SetII : ℕ := TrackGSetII.modulus_eighteen_W_G

theorem primes_eighteen_W_G_SetII_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_eighteen_W_G_SetII primes_eighteen_W_G_SetII
      620 16 537 10000 modulus_eighteen_W_G_SetII = true :=
  TrackGSetII.primes_eighteen_W_G_primeCert_ok

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` (`SetII`) Endpoint for `n = 18` (`k = 19`):**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetII`,
ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_eighteen_multirank_W_G_SetII_of_primeDivs
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetII)
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_G_SetII.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  TrackGSetII.posInt_eighteen_multirank_W_G_of_primeDivs hprev hgenum hprime_divs

/-! ## §5  Canonical Track `G` Aliases (pointing to `SetII`) -/

abbrev B_tgt_eighteen_W_G : ℚ := B_tgt_eighteen_W_G_SetII
abbrev primes_eighteen_W_G : List ℕ := primes_eighteen_W_G_SetII
abbrev NQ_eighteen_W_G : ℕ := NQ_eighteen_W_G_SetII
abbrev modulus_eighteen_W_G : ℕ := modulus_eighteen_W_G_SetII

theorem primes_eighteen_W_G_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_eighteen_W_G primes_eighteen_W_G
      620 16 537 10000 modulus_eighteen_W_G = true :=
  primes_eighteen_W_G_SetII_primeCert_ok

/-- Canonical Track `G` alias for `n = 18` (`k = 19`, `SetII`). -/
theorem posInt_eighteen_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetII)
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  posInt_eighteen_multirank_W_G_SetII_of_primeDivs hprev hgenum hprime_divs

end LonelyRunner.NineteenWCerts
