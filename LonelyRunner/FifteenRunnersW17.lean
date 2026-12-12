module

public import LonelyRunner.FourteenRunnersW17
public import LonelyRunner.Sieve.StagedCellsW17Sound15
public import LonelyRunner.Sieve.RustTrustV2

@[expose] public section

/-!
# Standardized 100%-Sound `W17Quartic` Proof for `k = 15` (`n = 14`, Gap `1/15`)

Zero `hcell`, zero `hcone`: wires
- `StagedCellsW17Sound15.lonelyRunnerPosInt_W17Sound_14` (pure-kernel `HKZ-3`, sound coloop-bounded
  `R++` with `s = 0` always checked, `r_hi = 9`, `B_target = 301.68 ≤ 301.70`, Track `G` via
  `SpecConeSound.scCapCone14Full_sound` + `GenumCapsDeg2Low.genumCaps14_deg2`),
- `RustTrustV2.bundleCert_W17_k15` (`51` audited `EMPTY` primes at `ell = 30`, `D = 360360`,
  `B_cert = 302.0014`), and
- `FourteenRunnersW17` (`k ≤ 14`).
-/

namespace LonelyRunner

open scoped BigOperators

theorem posInt_lt_fourteen_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2) :
    ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_thirteen_W17 hgen12 m hlt
  · exact lonelyRunnerPosInt_13_W17 hgen12 hgen13

theorem bundleCert_W17_k15_B_pdd_le :
    StagedCellsW17Sound15.B_pdd_W17Sound_14 ≤ bundleCert_W17_k15.B_cert := by
  decide +kernel

/-- **Modular `k = 15` (`n = 14`) integer theorem parameterized only on `hprev` and `hgen14`:**
ZERO `hcell`, ZERO `hcone`. -/
theorem lonelyRunnerPosInt_14_W17_of_prev
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) := by
  refine StagedCellsW17Sound15.lonelyRunnerPosInt_W17Sound_14 hprev hgen14
    bundleCert_W17_k15 bundleCert_W17_k15_check rfl bundleCert_W17_k15_B_pdd_le ?_ ?_
  · intro v hv _
    rw [show bundleCert_W17_k15.D = baseLcm 14 from highBaseLcm_14.symm]
    exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv
  · intro v hv _ q hq
    have hmem : q ∈ bundleCert_W17_k15.primes := List.mem_toFinset.mp hq
    have hqpos : 0 < q := by
      have hall : ∀ p ∈ bundleCert_W17_k15.primes, 0 < p := by decide
      exact hall q hmem
    exact dvd_speedProd_of_rustEmptyV2 (bundleCert_W17_k15_mem_log q hmem)
      (by omega) (by omega) hqpos hprev
      (injective_of_counterexample_of_prev_W17 hprev hv) hv.1 hv.2

/-- **Modular `k = 15` Lonely Runner Conjecture parameterized only on `hprev` and `hgen14`.** -/
theorem lonelyRunnerConjecture_15_W17_of_prev
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2) :
    LonelyRunnerConjecture 15 := by
  apply lonelyRunnerConjecture_of_posInt 14
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp hm with hlt | rfl
  · exact hprev m hlt
  · exact lonelyRunnerPosInt_14_W17_of_prev hprev hgen14

/-- **Chained `k = 15` (`n = 14`) integer theorem wired through `FourteenRunnersW17` to `ElevenRunners`.** -/
theorem lonelyRunnerPosInt_14_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) :=
  lonelyRunnerPosInt_14_W17_of_prev (posInt_lt_fourteen_W17 hgen12 hgen13) hgen14

/-- **Chained `k = 15` Lonely Runner Conjecture wired through `FourteenRunnersW17` to `ElevenRunners`.** -/
theorem lonelyRunnerConjecture_15_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2) :
    LonelyRunnerConjecture 15 :=
  lonelyRunnerConjecture_15_W17_of_prev (posInt_lt_fourteen_W17 hgen12 hgen13) hgen14

/-- **Chained `LonelyRunnerConjecture k` for all `k ≤ 15`.** -/
theorem lonelyRunnerConjecture_le_15_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2)
    {k : ℕ} (hk : k ≤ 15) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_14_W17 hgen12 hgen13 (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_15_W17 hgen12 hgen13 hgen14

end LonelyRunner
