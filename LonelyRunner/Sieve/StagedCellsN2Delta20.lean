import LonelyRunner.Sieve.StagedCellsN2Delta20_614

/-!
# Canonical `k = 20` (`n = 19`) Wave N2 Endpoint (`B_target = 614.95`)

Thin re-export wrapper over the verified `614.95` (`12299 / 20`) ladder in
`LonelyRunner.Sieve.StagedCellsN2Delta20_614` (`-3.14` nats below `618.09`,
`-13.05` nats below `628.00`), using the `lr-genum`-verified `r = 5` caps in
`LonelyRunner.Sieve.GenumCapsN2_K20_R5_199`.
-/

namespace LonelyRunner.StagedCellsN2Delta20

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.QuarticColoopBridge

abbrev B_target_n2_19 : ℚ := StagedCellsN2Delta20_614.B_target_n2_19
abbrev B_ign_n2_19 : ℚ := StagedCellsN2Delta20_614.B_ign_n2_19
abbrev capN2_19 : ℕ → ℕ → ℕ := StagedCellsN2Delta20_614.capN2_19
abbrev facs_n2_19 : List (ℕ × ℕ) := StagedCellsN2Delta20_614.facs_n2_19
abbrev NQ_floor_n2_19 : ℕ := StagedCellsN2Delta20_614.NQ_floor_n2_19
abbrev pddCtx_n2_19 : Option (ℕ × List (ℕ × ℕ)) := StagedCellsN2Delta20_614.pddCtx_n2_19

theorem lonelyRunnerPosInt_N2_19_of_primeCert
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_R5_199.genumCaps19_n2_r5_199)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_19 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  StagedCellsN2Delta20_614.lonelyRunnerPosInt_N2_19_of_primeCert
    hprev hgen pc hpcD hB_cert hprime hD hq

theorem lonelyRunnerPosInt_N2_19_of_primeCert_noImproper
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_R5_199.genumCaps19_n2_r5_199)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_19 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 19 → ℕ, ¬ isImproper (19 + 1) q w) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  StagedCellsN2Delta20_614.lonelyRunnerPosInt_N2_19_of_primeCert_noImproper
    hprev hgen pc hpcD hB_cert hprime hD hnoImp

end LonelyRunner.StagedCellsN2Delta20
