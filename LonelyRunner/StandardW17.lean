module

public import LonelyRunner.TwelveRunnersW17
public import LonelyRunner.ThirteenRunnersW17
public import LonelyRunner.FourteenRunnersW17
public import LonelyRunner.FifteenRunnersW17
public import LonelyRunner.SixteenRunnersW17
public import LonelyRunner.SeventeenRunnersW17

@[expose] public section

/-!
# Unified Standardized 100%-Sound `W17Quartic` Chain (`k ≤ 17`)

Single unified entry point chaining the 100%-sound `W17Quartic` proofs from `ElevenRunners`
(`k ≤ 11`) through `TwelveRunnersW17`, `ThirteenRunnersW17`, `FourteenRunnersW17`,
`FifteenRunnersW17`, `SixteenRunnersW17`, and `SeventeenRunnersW17`:

* **`k ≤ 11`**: `ElevenRunners` (pure Lean + `ElevenRunners` trust base).
* **`k = 12`**: `TwelveRunnersW17` (Track `P`, ZERO `HasRelationCellCaps`, `RustTrustV2.rustEmptyLogV2_sound`).
* **`k = 13`**: `ThirteenRunnersW17` (Track `G` with `GenumCapsDeg2Low.genumCaps12_deg2`, `RustTrustV2.rustTightLogV2_sound`).
* **`k = 14`**: `FourteenRunnersW17` (Track `G` with `GenumCapsDeg2Low.genumCaps13_deg2`, `RustTrustV2.rustEmptyLogV2_sound`).
* **`k = 15`**: `FifteenRunnersW17` (Track `G` with `GenumCapsDeg2Low.genumCaps14_deg2`, `RustTrustV2.rustEmptyLogV2_sound`).
* **`k = 16`**: `SixteenRunnersW17` (Track `G` with `GenumCapsDeg2Low.genumCaps15_deg2`, `RustTrustV2.rustEmptyLogV2_sound`).
* **`k = 17`**: `SeventeenRunnersW17` (Track `G` with `GenumCapsDeg2Low.genumCaps16_deg2`, `RustTrustV2.rustTightLiftLogV2_sound` + `RustTrustV2.rustPrimePowEmptyLogV2_sound`).

Zero `hcell`, zero `hcone`, zero legacy `RustTrust`, zero `sorry`, zero `native_decide`.
-/

namespace LonelyRunner

/-- All `m < 15` moving-runner integer theorems chained through `FifteenRunnersW17` to
`ElevenRunners`. -/
theorem posInt_lt_fifteen_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2) :
    ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_fourteen_W17 hgen12 hgen13 m hlt
  · exact lonelyRunnerPosInt_14_W17 hgen12 hgen13 hgen14

/-- **Chained `k = 16` (`n = 15`) integer theorem wired through `FifteenRunnersW17` to
`ElevenRunners`.** -/
theorem lonelyRunnerPosInt_15_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2)
    (hgen15 : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2) :
    LonelyRunnerPosInt 15 ((1 : ℝ) / (15 + 1)) :=
  lonelyRunnerPosInt_15_W17_of_prev (posInt_lt_fifteen_W17 hgen12 hgen13 hgen14) hgen15

/-- **Chained `k = 16` Lonely Runner Conjecture wired through `FifteenRunnersW17` to
`ElevenRunners`.** -/
theorem lonelyRunnerConjecture_16_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2)
    (hgen15 : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2) :
    LonelyRunnerConjecture 16 :=
  lonelyRunnerConjecture_16_W17_of_prev (posInt_lt_fifteen_W17 hgen12 hgen13 hgen14) hgen15

/-- **Chained `LonelyRunnerConjecture k` for all `k ≤ 16`.** -/
theorem lonelyRunnerConjecture_le_16_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2)
    (hgen15 : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2)
    {k : ℕ} (hk : k ≤ 16) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_15_W17 hgen12 hgen13 hgen14 (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_16_W17 hgen12 hgen13 hgen14 hgen15

/-- All `m < 16` moving-runner integer theorems chained through `SixteenRunnersW17` to
`ElevenRunners`. -/
theorem posInt_lt_sixteen_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2)
    (hgen15 : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2) :
    ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  intro m hm
  rcases Nat.le_iff_lt_or_eq.mp (Nat.le_of_lt_succ hm) with hlt | rfl
  · exact posInt_lt_fifteen_W17 hgen12 hgen13 hgen14 m hlt
  · exact lonelyRunnerPosInt_15_W17 hgen12 hgen13 hgen14 hgen15

/-- **Chained `k = 17` (`n = 16`) integer theorem wired through `SixteenRunnersW17` to
`ElevenRunners`.** -/
theorem lonelyRunnerPosInt_16_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2)
    (hgen15 : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2)
    (hgen16 : GenumCaps.HasRelationCellCaps 16 GenumCapsDeg2Low.genumCaps16_deg2) :
    LonelyRunnerPosInt 16 ((1 : ℝ) / (16 + 1)) :=
  lonelyRunnerPosInt_16_W17_of_prev (posInt_lt_sixteen_W17 hgen12 hgen13 hgen14 hgen15) hgen16

/-- **Chained `k = 17` Lonely Runner Conjecture wired through `SixteenRunnersW17` to
`ElevenRunners`.** -/
theorem lonelyRunnerConjecture_17_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2)
    (hgen15 : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2)
    (hgen16 : GenumCaps.HasRelationCellCaps 16 GenumCapsDeg2Low.genumCaps16_deg2) :
    LonelyRunnerConjecture 17 :=
  lonelyRunnerConjecture_17_W17_of_prev (posInt_lt_sixteen_W17 hgen12 hgen13 hgen14 hgen15) hgen16

/-- **Chained `LonelyRunnerConjecture k` for all `k ≤ 17`.** -/
theorem lonelyRunnerConjecture_le_17_W17
    (hgen12 : GenumCaps.HasRelationCellCaps 12 GenumCapsDeg2Low.genumCaps12_deg2)
    (hgen13 : GenumCaps.HasRelationCellCaps 13 GenumCapsDeg2Low.genumCaps13_deg2)
    (hgen14 : GenumCaps.HasRelationCellCaps 14 GenumCapsDeg2Low.genumCaps14_deg2)
    (hgen15 : GenumCaps.HasRelationCellCaps 15 GenumCapsDeg2Low.genumCaps15_deg2)
    (hgen16 : GenumCaps.HasRelationCellCaps 16 GenumCapsDeg2Low.genumCaps16_deg2)
    {k : ℕ} (hk : k ≤ 17) :
    LonelyRunnerConjecture k := by
  rcases Nat.le_iff_lt_or_eq.mp hk with hlt | rfl
  · exact lonelyRunnerConjecture_le_16_W17 hgen12 hgen13 hgen14 hgen15 (Nat.le_of_lt_succ hlt)
  · exact lonelyRunnerConjecture_17_W17 hgen12 hgen13 hgen14 hgen15 hgen16

end LonelyRunner
