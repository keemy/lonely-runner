import LonelyRunner.Sieve.StagedCellsN2Delta21_718

/-!
# Canonical `k = 21` (`n = 20`) Wave N2 Endpoint (`B_target = 718.75`)

Thin re-export wrapper over the verified `718.75` (`2875 / 4`) ladder in
`LonelyRunner.Sieve.StagedCellsN2Delta21_718` (`-1.25` nats below `720.00`,
`-6.25` nats below `725.00`), unlocking removal of `827` on either branch of `667 = 23 * 29`.
-/

namespace LonelyRunner.StagedCellsN2Delta21

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.QuarticColoopBridge

abbrev B_target_n2_20 : ℚ := StagedCellsN2Delta21_718.B_target_n2_20
abbrev B_ign_n2_20 : ℚ := StagedCellsN2Delta21_718.B_ign_n2_20
abbrev capN2_20 : ℕ → ℕ → ℕ := StagedCellsN2Delta21_718.capN2_20
abbrev facs_n2_20 : List (ℕ × ℕ) := StagedCellsN2Delta21_718.facs_n2_20
abbrev NQ_floor_n2_20 : ℕ := StagedCellsN2Delta21_718.NQ_floor_n2_20
abbrev pddCtx_n2_20 : Option (ℕ × List (ℕ × ℕ)) := StagedCellsN2Delta21_718.pddCtx_n2_20

theorem lonelyRunnerPosInt_N2_20_of_primeCert
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2.genumCaps20_n2)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_20 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  StagedCellsN2Delta21_718.lonelyRunnerPosInt_N2_20_718_of_primeCert
    hprev hgen pc hpcD hB_cert hprime hD hq

theorem lonelyRunnerPosInt_N2_20_of_primeCert_noImproper
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2.genumCaps20_n2)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_20 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 20 → ℕ, ¬ isImproper (20 + 1) q w) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  StagedCellsN2Delta21_718.lonelyRunnerPosInt_N2_20_718_of_primeCert_noImproper
    hprev hgen pc hpcD hB_cert hprime hD hnoImp

end LonelyRunner.StagedCellsN2Delta21
