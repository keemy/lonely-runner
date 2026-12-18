import LonelyRunner.Sieve.StagedCellsN2Delta21_708

/-!
# Canonical `k = 21` (`n = 20`) Wave N2 Endpoint (`B_target = 708.88`)

Thin re-export wrapper over the verified `708.88` (`17722 / 25`) ladder in
`LonelyRunner.Sieve.StagedCellsN2Delta21_708` (`-6.62` nats below `715.50`,
`-16.12` nats below `725.00`), using the pure-kernel `r = 5` `199`-plateau caps in
`LonelyRunner.Sieve.GenumCapsN2_K21_R5_199` (`a = 9..20 → 199`, preserving `(5, 8) = 139`)
and `LonelyRunner.Sieve.SpecConeV5R6Hi` (`(6, 19..20) → 30000`).
Retires top prime `839` cleanly without requiring `667 = 23 * 29` (`p_max = 829`).
-/

namespace LonelyRunner.StagedCellsN2Delta21

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.QuarticColoopBridge

abbrev B_target_n2_20 : ℚ := StagedCellsN2Delta21_708.B_target_n2_20
abbrev B_ign_n2_20 : ℚ := StagedCellsN2Delta21_708.B_ign_n2_20
abbrev capN2_20 : ℕ → ℕ → ℕ := StagedCellsN2Delta21_708.capN2_20
abbrev facs_n2_20 : List (ℕ × ℕ) := StagedCellsN2Delta21_708.facs_n2_20
abbrev NQ_floor_n2_20 : ℕ := StagedCellsN2Delta21_708.NQ_floor_n2_20
abbrev pddCtx_n2_20 : Option (ℕ × List (ℕ × ℕ)) := StagedCellsN2Delta21_708.pddCtx_n2_20

theorem lonelyRunnerPosInt_N2_20_of_primeCert
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2_K21_R5_199.genumCaps20_n2_r5_199)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_20 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  StagedCellsN2Delta21_708.lonelyRunnerPosInt_N2_20_of_primeCert
    hprev hgen pc hpcD hB_cert hprime hD hq

theorem lonelyRunnerPosInt_N2_20_of_primeCert_noImproper
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2_K21_R5_199.genumCaps20_n2_r5_199)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_20 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 20 → ℕ, ¬ isImproper (20 + 1) q w) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  StagedCellsN2Delta21_708.lonelyRunnerPosInt_N2_20_of_primeCert_noImproper
    hprev hgen pc hpcD hB_cert hprime hD hnoImp

end LonelyRunner.StagedCellsN2Delta21
