import LonelyRunner.Sieve.StagedCellsN2Delta21_705

/-!
# Canonical `k = 21` (`n = 20`) Wave N2 Endpoint (`B_target = 705.25`)

Thin re-export wrapper over the verified `705.25` (`2821 / 4`) ladder in
`LonelyRunner.Sieve.StagedCellsN2Delta21_705` (`-3.63` nats below `708.88`,
`-10.25` nats below `715.50`), using the pure-kernel caps in
`LonelyRunner.Sieve.GenumCapsN2_K21_702` (`(5, 9..20) = 199`, `(6, 7) = 749`, `(6, 9) = 8155`)
and `LonelyRunner.Sieve.SpecConeV5R6K21` (`(6, 15..16) = 21000`, `(6, 17..18) = 23500`, `(6, 19..20) = 25312`).
Retires `p = 829` via `667 = 23 * 29` (`p_max = 827`).
-/

namespace LonelyRunner.StagedCellsN2Delta21

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.QuarticColoopBridge

abbrev B_target_n2_20 : ℚ := StagedCellsN2Delta21_705.B_target_n2_20
abbrev B_ign_n2_20 : ℚ := StagedCellsN2Delta21_705.B_ign_n2_20
abbrev capN2_20 : ℕ → ℕ → ℕ := StagedCellsN2Delta21_705.capN2_20
abbrev facs_n2_20 : List (ℕ × ℕ) := StagedCellsN2Delta21_705.facs_n2_20
abbrev NQ_floor_n2_20 : ℕ := StagedCellsN2Delta21_705.NQ_floor_n2_20
abbrev pddCtx_n2_20 : Option (ℕ × List (ℕ × ℕ)) := StagedCellsN2Delta21_705.pddCtx_n2_20

theorem lonelyRunnerPosInt_N2_20_of_primeCert
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2_K21_702.genumCaps20_n2_k21_702)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_20 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  StagedCellsN2Delta21_705.lonelyRunnerPosInt_N2_20_of_primeCert
    hprev hgen pc hpcD hB_cert hprime hD hq

theorem lonelyRunnerPosInt_N2_20_of_primeCert_noImproper
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 20 GenumCapsN2_K21_702.genumCaps20_n2_k21_702)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_20 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 20 → ℕ, ¬ isImproper (20 + 1) q w) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) :=
  StagedCellsN2Delta21_705.lonelyRunnerPosInt_N2_20_of_primeCert_noImproper
    hprev hgen pc hpcD hB_cert hprime hD hnoImp

end LonelyRunner.StagedCellsN2Delta21
