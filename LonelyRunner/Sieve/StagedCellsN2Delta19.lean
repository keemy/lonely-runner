import LonelyRunner.Sieve.StagedCellsN2Delta19_532
import LonelyRunner.Sieve.StagedCellsN2Delta19_532_d512
import LonelyRunner.Sieve.StagedCellsN3Delta19_n3_532_d512

/-!
# Canonical `k = 19` (`n = 18`) Wave N2 Endpoints (`B_target = 532.90`)

Thin re-export wrapper over:
- `LonelyRunner.Sieve.StagedCellsN2Delta19_532`: pure `D = 232,792,560` (`B = 532.90`, `90` primes, `p_max = 661`), using `GenumCapsN2_K19_532`.
- `LonelyRunner.Sieve.StagedCellsN2Delta19_532_d512`: `D_512 = 7,449,361,920 = 32 * 232,792,560` (`B = 532.90`, `89` primes, `p_max = 659` — retires `p = 661` via already-closed `512 = 2^9`), using `GenumCapsN2_K19_529` + `SpecConeV5R6K19`.
-/

namespace LonelyRunner.StagedCellsN2Delta19

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.QuarticColoopBridge

abbrev B_target_n2_18 : ℚ := StagedCellsN2Delta19_532.B_target_n2_18
abbrev B_ign_n2_18 : ℚ := StagedCellsN2Delta19_532.B_ign_n2_18
abbrev capN2_18 : ℕ → ℕ → ℕ := StagedCellsN2Delta19_532.capN2_18
abbrev facs_n2_18 : List (ℕ × ℕ) := StagedCellsN2Delta19_532.facs_n2_18
abbrev NQ_floor_n2_18 : ℕ := StagedCellsN2Delta19_532.NQ_floor_n2_18
abbrev pddCtx_n2_18 : Option (ℕ × List (ℕ × ℕ)) := StagedCellsN2Delta19_532.pddCtx_n2_18

theorem lonelyRunnerPosInt_N2_18_of_primeCert
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_532.genumCaps18_n2_532)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_18 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  StagedCellsN2Delta19_532.lonelyRunnerPosInt_N2_18_of_primeCert
    hprev hgen pc hpcD hB_cert hprime hD hq

theorem lonelyRunnerPosInt_N2_18_of_primeCert_noImproper
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_532.genumCaps18_n2_532)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_18 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 18 → ℕ, ¬ isImproper (18 + 1) q w) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  StagedCellsN2Delta19_532.lonelyRunnerPosInt_N2_18_of_primeCert_noImproper
    hprev hgen pc hpcD hB_cert hprime hD hnoImp

theorem lonelyRunnerPosInt_N2_18_of_primeCert_d512
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_529.genumCaps18_n2_529)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 7449361920)
    (hB_cert : StagedCellsN2Delta19_532_d512.B_target_n2_18 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  StagedCellsN2Delta19_532_d512.lonelyRunnerPosInt_N2_18_of_primeCert
    hprev hgen pc hpcD hB_cert hprime hD hq

theorem lonelyRunnerPosInt_N2_18_of_primeCert_noImproper_d512
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_529.genumCaps18_n2_529)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 7449361920)
    (hB_cert : StagedCellsN2Delta19_532_d512.B_target_n2_18 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 18 → ℕ, ¬ isImproper (18 + 1) q w) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  StagedCellsN2Delta19_532_d512.lonelyRunnerPosInt_N2_18_of_primeCert_noImproper
    hprev hgen pc hpcD hB_cert hprime hD hnoImp

/-! ### Wave N3 `D_512` endpoint (`B = 532.00`, `-0.90` nats below `532.90`, `90` chunks) -/

theorem lonelyRunnerPosInt_N3_18_of_primeCert_d512
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_529.genumCaps18_n2_529)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 7449361920)
    (hB_cert : StagedCellsN3Delta19_n3_532_d512.B_target_n3_18 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  StagedCellsN3Delta19_n3_532_d512.lonelyRunnerPosInt_N3_18_of_primeCert
    hprev hgen pc hpcD hB_cert hprime hD hq

theorem lonelyRunnerPosInt_N3_18_of_primeCert_noImproper_d512
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 18 GenumCapsN2_K19_529.genumCaps18_n2_529)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 7449361920)
    (hB_cert : StagedCellsN3Delta19_n3_532_d512.B_target_n3_18 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 18 → ℕ, ¬ isImproper (18 + 1) q w) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) :=
  StagedCellsN3Delta19_n3_532_d512.lonelyRunnerPosInt_N3_18_of_primeCert_noImproper
    hprev hgen pc hpcD hB_cert hprime hD hnoImp

end LonelyRunner.StagedCellsN2Delta19
