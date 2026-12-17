import LonelyRunner.Sieve.StagedCellsN2Delta20_625

/-!
# Canonical `k = 20` (`n = 19`) Wave N2 Endpoint (`B_target = 625.60`)

Thin re-export wrapper over the verified `625.60` (`3128 / 5`) ladder in
`LonelyRunner.Sieve.StagedCellsN2Delta20_625` (`-2.40` nats below the earlier `628.00` ladder).
-/

namespace LonelyRunner.StagedCellsN2Delta20

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.QuarticColoopBridge

abbrev B_target_n2_19 : ℚ := StagedCellsN2Delta20_625.B_target_n2_19
abbrev B_ign_n2_19 : ℚ := StagedCellsN2Delta20_625.B_ign_n2_19
abbrev capN2_19 : ℕ → ℕ → ℕ := StagedCellsN2Delta20_625.capN2_19
abbrev facs_n2_19 : List (ℕ × ℕ) := StagedCellsN2Delta20_625.facs_n2_19
abbrev NQ_floor_n2_19 : ℕ := StagedCellsN2Delta20_625.NQ_floor_n2_19
abbrev pddCtx_n2_19 : Option (ℕ × List (ℕ × ℕ)) := StagedCellsN2Delta20_625.pddCtx_n2_19

theorem lonelyRunnerPosInt_N2_19_of_primeCert
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2.genumCaps19_n2)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_19 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  StagedCellsN2Delta20_625.lonelyRunnerPosInt_N2_19_625_of_primeCert
    hprev hgen pc hpcD hB_cert hprime hD hq

theorem lonelyRunnerPosInt_N2_19_of_primeCert_noImproper
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2.genumCaps19_n2)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_19 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 19 → ℕ, ¬ isImproper (19 + 1) q w) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  StagedCellsN2Delta20_625.lonelyRunnerPosInt_N2_19_625_of_primeCert_noImproper
    hprev hgen pc hpcD hB_cert hprime hD hnoImp

end LonelyRunner.StagedCellsN2Delta20
