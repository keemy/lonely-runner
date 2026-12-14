module

public import LonelyRunner.Sieve.SpecConeV5Shards.HiRank
public import LonelyRunner.Sieve.SpecConeV5Shards.Theorems
public import LonelyRunner.Sieve.SpecConeV5Shards.GramBase
public import LonelyRunner.Sieve.SpecConeV5Shards.Gram5
public import LonelyRunner.Sieve.SpecConeV5Shards.Cells17
public import LonelyRunner.Sieve.SpecConeV5Shards.Cells18
public import LonelyRunner.Sieve.SpecConeV5Shards.Cells19
public import LonelyRunner.Sieve.SpecConeV5Shards.Cells20

@[expose] public section

/-!
# Pure-Kernel `SpecConeV5` Caps (`n = 17, 18, 19, 20`)

Drop-in strengthening of `SpecConeSound.scCapConeV3_{n}Full` (matching its
`QuarticColoopBridge.HasCapSound` interface).

## Contents

1. **High-rank `r = 12, 13` caps** (`SpecConeV5Shards.HiRank`): `scCapHi_{n}` proven via
   `checkCapRowRangeConeUltra` with one `decide +kernel` line per `(n, r)`, replacing the
   `hadamardCap` overflow fallback of `scCapConeV3_{n}Full` on `r ∈ {12, 13}`.
2. **Structural `SpecConeV5` theorems** (`SpecConeV5Shards.Theorems`), re-exported in this namespace:
   `dedup_exact_mk_sound`, `normSq_two_false`, `normSq_four_imp_ternary_even`,
   `normSq_six_sum_odd_ternary_imp_E6`, `orth3_at_least_two_disjoint_pairs`,
   `orth3_overlap2_sum_ternary_imp_E`, `orth3_pm1_overlap_nonternary`, `o5_unique_supp`,
   `e4_sum_o5_ternary_imp_E6`, `orth4_at_least_four_disjoint_pairs`,
   `orth4_disj_pair_hit_of_overlap`, `riesz_T3_se_agg_lower`.
3. **`G_5` Schur-complement certifier** (`SpecConeV5Shards.Gram5`): `exactGram5Core`
   (alias `exactGram5_sym_v5`) with master soundness theorem `exactGram5Core_sound`.
4. **Generic pointwise-`min` combinator** `minCapOnRange` with soundness
   `hasCapSound_minOnRange`, used to stack any rank-range-sound table on top of a full
   `HasCapSound` cap.
5. **Exported caps** `scCapConeV5_{n}Full` and `scCapConeV5_{n}Full_sound : HasCapSound n _`.

All theorems use strictly `[propext, Classical.choice, Quot.sound]`: zero `sorry`,
zero `native_decide`.
-/

namespace LonelyRunner.RelationCapsSpecConeV5

open LonelyRunner LonelyRunner.QuarticColoopBridge LonelyRunner.SpecConeSound

/-! ## §1. Pointwise-`min` Stacking of Rank-Range-Sound Caps -/

/-- On ranks `r ∈ [lo, hi]` take the pointwise `min` of `base` and `extra`; elsewhere keep `base`. -/
def minCapOnRange (lo hi : ℕ) (base extra : ℕ → ℕ → ℕ) (r a : ℕ) : ℕ :=
  if lo ≤ r ∧ r ≤ hi then min (base r a) (extra r a) else base r a

/-- If `base` is fully sound and `extra` is sound on ranks `[lo, hi]`, then their pointwise
`min` on `[lo, hi]` is fully sound: both caps are nonzero there, and the basis witnessing the
smaller of the two caps satisfies the `det ≤ min` bound. -/
theorem hasCapSound_minOnRange {n lo hi : ℕ} {base extra : ℕ → ℕ → ℕ}
    (hbase : HasCapSound n base) (hextra : HasCapSoundRange n lo hi extra) :
    HasCapSound n (minCapOnRange lo hi base extra) := by
  intro v hv_pos hv_inj hce r a h hh hsupp
  unfold minCapOnRange
  split_ifs with hr
  · obtain ⟨hne1, b1, hb1_li, hb1_orth, hb1_span, hb1_det⟩ := hbase v hv_pos hv_inj hce r a h hh hsupp
    obtain ⟨hne2, b2, hb2_li, hb2_orth, hb2_span, hb2_det⟩ :=
      hextra v hv_pos hv_inj hce r a h hr.1 hr.2 hh hsupp
    refine ⟨by rw [Nat.min_def]; split_ifs <;> assumption, ?_⟩
    by_cases hle : base r a ≤ extra r a
    · refine ⟨b1, hb1_li, hb1_orth, hb1_span, ?_⟩
      rw [min_eq_left hle]; exact hb1_det
    · refine ⟨b2, hb2_li, hb2_orth, hb2_span, ?_⟩
      rw [min_eq_right (le_of_lt (not_le.mp hle))]; exact hb2_det
  · exact hbase v hv_pos hv_inj hce r a h hh hsupp

/-- The stacked cap never exceeds `base`. -/
theorem minCapOnRange_le_base (lo hi : ℕ) (base extra : ℕ → ℕ → ℕ) (r a : ℕ) :
    minCapOnRange lo hi base extra r a ≤ base r a := by
  unfold minCapOnRange; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-! ## §2. Exported `SpecConeV5` Caps & Drop-In Soundness Theorems -/

/-- `SpecConeV5` cap for `n = 17` (`k = 18`): stacks `r = 12, 13` (`scCapHi_17`) and `r = 6, 7` (`scCapV5_17_r67`). -/
def scCapConeV5_17Full : ℕ → ℕ → ℕ :=
  minCapOnRange 6 7 (minCapOnRange 12 13 scCapConeV3_17Full scCapHi_17) scCapV5_17_r67

/-- `SpecConeV5` cap for `n = 18` (`k = 19`): stacks `r = 12, 13` (`scCapHi_18`) and `r = 6, 7` (`scCapV5_18_r67`). -/
def scCapConeV5_18Full : ℕ → ℕ → ℕ :=
  minCapOnRange 6 7 (minCapOnRange 12 13 scCapConeV3_18Full scCapHi_18) scCapV5_18_r67

/-- `SpecConeV5` cap for `n = 19` (`k = 20`): stacks `r = 12, 13` (`scCapHi_19`) and `r = 6, 7` (`scCapV5_19_r67`). -/
def scCapConeV5_19Full : ℕ → ℕ → ℕ :=
  minCapOnRange 6 7 (minCapOnRange 12 13 scCapConeV3_19Full scCapHi_19) scCapV5_19_r67

/-- `SpecConeV5` cap for `n = 20` (`k = 21`): stacks `r = 12, 13` (`scCapHi_20`) and `r = 6, 7` (`scCapV5_20_r67`). -/
def scCapConeV5_20Full : ℕ → ℕ → ℕ :=
  minCapOnRange 6 7 (minCapOnRange 12 13 scCapConeV3_20Full scCapHi_20) scCapV5_20_r67

theorem scCapConeV5_17Full_sound : HasCapSound 17 scCapConeV5_17Full :=
  hasCapSound_minOnRange
    (hasCapSound_minOnRange scCapConeV3_17Full_sound scCapHi_17_sound_range)
    scCapV5_17_r67_sound_range

theorem scCapConeV5_18Full_sound : HasCapSound 18 scCapConeV5_18Full :=
  hasCapSound_minOnRange
    (hasCapSound_minOnRange scCapConeV3_18Full_sound scCapHi_18_sound_range)
    scCapV5_18_r67_sound_range

theorem scCapConeV5_19Full_sound : HasCapSound 19 scCapConeV5_19Full :=
  hasCapSound_minOnRange
    (hasCapSound_minOnRange scCapConeV3_19Full_sound scCapHi_19_sound_range)
    scCapV5_19_r67_sound_range

theorem scCapConeV5_20Full_sound : HasCapSound 20 scCapConeV5_20Full :=
  hasCapSound_minOnRange
    (hasCapSound_minOnRange scCapConeV3_20Full_sound scCapHi_20_sound_range)
    scCapV5_20_r67_sound_range

/-- Dominance: every `SpecConeV5` cap is at most the corresponding `SpecConeV3` cap. -/
theorem scCapConeV5_17Full_le (r a : ℕ) : scCapConeV5_17Full r a ≤ scCapConeV3_17Full r a :=
  (minCapOnRange_le_base _ _ _ _ r a).trans (minCapOnRange_le_base _ _ _ _ r a)
theorem scCapConeV5_18Full_le (r a : ℕ) : scCapConeV5_18Full r a ≤ scCapConeV3_18Full r a :=
  (minCapOnRange_le_base _ _ _ _ r a).trans (minCapOnRange_le_base _ _ _ _ r a)
theorem scCapConeV5_19Full_le (r a : ℕ) : scCapConeV5_19Full r a ≤ scCapConeV3_19Full r a :=
  (minCapOnRange_le_base _ _ _ _ r a).trans (minCapOnRange_le_base _ _ _ _ r a)
theorem scCapConeV5_20Full_le (r a : ℕ) : scCapConeV5_20Full r a ≤ scCapConeV3_20Full r a :=
  (minCapOnRange_le_base _ _ _ _ r a).trans (minCapOnRange_le_base _ _ _ _ r a)

end LonelyRunner.RelationCapsSpecConeV5
