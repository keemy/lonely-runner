import LonelyRunner.Sieve.StagedCellsN2Delta19_535

/-!
# Canonical `k = 19` (`n = 18`) Wave N2 Endpoint (`B_target = 535.90`)

Thin re-export wrapper over the verified `535.90` (`5359 / 10`) ladder in
`LonelyRunner.Sieve.StagedCellsN2Delta19_535` (`-6.10` nats below `542.00`),
using the `lr-genum`-verified `r = 5` caps in
`LonelyRunner.Sieve.GenumCapsN2_K19_R5_729`.
-/

namespace LonelyRunner.StagedCellsN2Delta19

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.QuarticColoopBridge

abbrev B_target_n2_18 : ℚ := StagedCellsN2Delta19_535.B_target_n2_18
abbrev B_ign_n2_18 : ℚ := StagedCellsN2Delta19_535.B_ign_n2_18
abbrev capN2_18 : ℕ → ℕ → ℕ := StagedCellsN2Delta19_535.capN2_18
abbrev facs_n2_18 : List (ℕ × ℕ) := StagedCellsN2Delta19_535.facs_n2_18
abbrev NQ_floor_n2_18 : ℕ := StagedCellsN2Delta19_535.NQ_floor_n2_18
abbrev pddCtx_n2_18 : Option (ℕ × List (ℕ × ℕ)) := StagedCellsN2Delta19_535.pddCtx_n2_18

theorem lonelyRunnerPosInt_N2_18_of_primeCert
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_R5_729.genumCaps18_n2_r5_729)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_18 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  StagedCellsN2Delta19_535.lonelyRunnerPosInt_N2_18_of_primeCert
    hprev hgen pc hpcD hB_cert hprime hD hq

theorem lonelyRunnerPosInt_N2_18_of_primeCert_noImproper
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_R5_729.genumCaps18_n2_r5_729)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_18 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 18 → ℕ, ¬ isImproper (18 + 1) q w) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  StagedCellsN2Delta19_535.lonelyRunnerPosInt_N2_18_of_primeCert_noImproper
    hprev hgen pc hpcD hB_cert hprime hD hnoImp

end LonelyRunner.StagedCellsN2Delta19
