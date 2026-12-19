import LonelyRunner.Sieve.StagedCellsN2Delta20_611
import LonelyRunner.Sieve.StagedCellsN3Delta20_n3_611

/-!
# Canonical `k = 20` (`n = 19`) Wave N2 Endpoint (`B_target = 611.50`)

Thin re-export wrapper over the verified `611.50` (`1223 / 2`) ladder in
`LonelyRunner.Sieve.StagedCellsN2Delta20_611` (`-3.45` nats below `614.95`,
`-16.50` nats below `628.00`), using the pure-kernel caps in
`LonelyRunner.Sieve.GenumCapsN2_K20_611` (`(5, 8..19) = 199`, `(6, 9) = 7560`)
and `LonelyRunner.Sieve.SpecConeV5R6K20` (`(6, 15..16) = 24000`, `(6, 17) = 26000`, `(6, 18..19) = 28500`).
Retires `p = 719` via `529 = 23²` (`103p`, `p_max = 709`).
-/

namespace LonelyRunner.StagedCellsN2Delta20

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.QuarticColoopBridge

abbrev B_target_n2_19 : ℚ := StagedCellsN2Delta20_611.B_target_n2_19
abbrev B_ign_n2_19 : ℚ := StagedCellsN2Delta20_611.B_ign_n2_19
abbrev capN2_19 : ℕ → ℕ → ℕ := StagedCellsN2Delta20_611.capN2_19
abbrev facs_n2_19 : List (ℕ × ℕ) := StagedCellsN2Delta20_611.facs_n2_19
abbrev NQ_floor_n2_19 : ℕ := StagedCellsN2Delta20_611.NQ_floor_n2_19
abbrev pddCtx_n2_19 : Option (ℕ × List (ℕ × ℕ)) := StagedCellsN2Delta20_611.pddCtx_n2_19

theorem lonelyRunnerPosInt_N2_19_of_primeCert
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_611.genumCaps19_n2_k20_611)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_19 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  StagedCellsN2Delta20_611.lonelyRunnerPosInt_N2_19_of_primeCert
    hprev hgen pc hpcD hB_cert hprime hD hq

theorem lonelyRunnerPosInt_N2_19_of_primeCert_noImproper
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_611.genumCaps19_n2_k20_611)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : B_target_n2_19 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 19 → ℕ, ¬ isImproper (19 + 1) q w) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  StagedCellsN2Delta20_611.lonelyRunnerPosInt_N2_19_of_primeCert_noImproper
    hprev hgen pc hpcD hB_cert hprime hD hnoImp

/-! ### Wave N3 endpoint (`B = 611.00`, `-0.50` nats below `611.50`, pure `D_0`, `122` chunks) -/

theorem lonelyRunnerPosInt_N3_19_of_primeCert
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_611.genumCaps19_n2_k20_611)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : StagedCellsN3Delta20_n3_611.B_target_n3_19 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  StagedCellsN3Delta20_n3_611.lonelyRunnerPosInt_N3_19_of_primeCert
    hprev hgen pc hpcD hB_cert hprime hD hq

theorem lonelyRunnerPosInt_N3_19_of_primeCert_noImproper
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps 19 GenumCapsN2_K20_611.genumCaps19_n2_k20_611)
    (pc : W17QuarticPrimeCert)
    (hpcD : pc.D = 232792560)
    (hB_cert : StagedCellsN3Delta20_n3_611.B_target_n3_19 ≤ pc.B_cert)
    (hprime : pc.check = true)
    (hD : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin 19 → ℕ, ¬ isImproper (19 + 1) q w) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) :=
  StagedCellsN3Delta20_n3_611.lonelyRunnerPosInt_N3_19_of_primeCert_noImproper
    hprev hgen pc hpcD hB_cert hprime hD hnoImp

end LonelyRunner.StagedCellsN2Delta20
