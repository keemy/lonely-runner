module

public import LonelyRunner.Sieve.Rank3DeepShiftN3
public import LonelyRunner.Sieve.QuarticN2Kernel

@[expose] public section

/-!
# Wave N3-W3: Dual `(s2Skip, s3Skip)` Isotropic `s = 0` & Coloop-`λ` Tangent Checkers (`Rank3DeepShiftN3W3`)

100% strictly additive, pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`,
zero `admit`, zero `native_decide`, zero `unsafe`) module extending Wave N3-W2 (`Rank3DeepShiftN3`)
with dual `(s2Skip, s3Skip)` flat exclusion on isotropic `R++` rows:

1. **`checkRppS0TangSkip3Q` & `checkRppS0TangSkip3Q_sound` (`s = 0`):**
   - Extends `QuarticN2Kernel.checkRppS0TangSkipQ` to skip BOTH `(ρ = 2 ∧ s2Skip ≤ k)` AND
     `(ρ = 3 ∧ s3Skip ≤ k)` (handed off to `s0Rank2` / `s0Rank3` via `checkDeepFlatCascadeQ`).
2. **`checkColoopLambdaTangCellSkip3Q`, `checkColoopLambdaTangRowSkip3Q`, & Soundness (`1 ≤ s < j`):**
   - Extends `QuarticN2Kernel.checkColoopLambdaTangCellSkipQ` and `checkColoopLambdaTangRowSkipQ`
     to skip BOTH `(ρ = 2 ∧ s2Skip ≤ k)` AND `(ρ = 3 ∧ s3Skip ≤ k)` (handed off to
     `row.s2Rank2` / `row.s3Rank3` via `checkDeepFlatCascadeQ`), both for `1 ≤ s ≤ sDirectMax`
     coloop rows AND for `.iso` cells in the `s = j - 3` row.
3. **Backward-Compatibility Equalities:**
   - `checkRppS0TangSkip3Q_eq_skip2_of_ge`: when `n ≤ s3Skip`, equals `checkRppS0TangSkipQ`.
   - `checkColoopLambdaTangCellSkip3Q_eq_skip2_of_ge`: when `n - s ≤ s3Skip`, equals
     `checkColoopLambdaTangCellSkipQ`.
-/

namespace LonelyRunner.Rank3DeepShiftN3W3

open scoped BigOperators Matrix RealInnerProductSpace
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.Staged
open LonelyRunner.FlagGeometry
open LonelyRunner.LinearMetricW
open LonelyRunner.Hkz3Pooling
open LonelyRunner.TorusRpp
open LonelyRunner.ColoopLambdaShift
open LonelyRunner.QuarticSharpCore
open LonelyRunner.QuarticIgnitionBridge
open LonelyRunner.QuarticN2Kernel
open LonelyRunner.Rank3FlatShiftN3
open LonelyRunner.Rank3DeepShiftN3

set_option maxHeartbeats 800000

/-! ## §1  Private Quadratic / Cauchy–Schwarz Helpers -/

section HelpersW3

private theorem quad_le_of_checkQuadLeQ_w3 {r2_4 α B ρ c lo hi rhsSq : ℚ}
    (hchk : checkQuadLeQ r2_4 α B ρ c lo hi rhsSq = true)
    (hr2 : 0 ≤ (r2_4 : ℝ)) (hB : 0 < (B : ℝ)) (hc : 0 ≤ (c : ℝ))
    {w : ℝ} (hlo : (lo : ℝ) ≤ w) (hhi : w ≤ (hi : ℝ)) :
    (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w)) ≤ (rhsSq : ℝ) := by
  unfold checkQuadLeQ at hchk
  dsimp only at hchk
  have h1t : (decide (r2_4 * ((α + B * lo) * (ρ - c * lo)) ≤ rhsSq) &&
      decide (r2_4 * ((α + B * hi) * (ρ - c * hi)) ≤ rhsSq)) = true := by
    by_contra h1
    have h1f := Bool.eq_false_iff.mpr h1
    rw [h1f] at hchk; simp at hchk
  have hvLo_hi : (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * (lo : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) ∧
      (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * (hi : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (hi : ℝ))) ≤ (rhsSq : ℝ) := by
    have h1 := h1t
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  rw [h1t] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hc0 : (c : ℝ) = 0
  · have hlin : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
        max (((α : ℝ) + (B : ℝ) * (lo : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)))
            (((α : ℝ) + (B : ℝ) * (hi : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (hi : ℝ))) := by
      rw [hc0]; simp only [zero_mul, sub_zero]
      rcases le_total (ρ : ℝ) 0 with hρ | hρ
      · exact (mul_le_mul_of_nonpos_right (by nlinarith) hρ).trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonneg_right (by nlinarith) hρ).trans (le_max_right _ _)
    rcases le_max_iff.mp hlin with h | h
    · exact (mul_le_mul_of_nonneg_left h hr2).trans hvLo_hi.1
    · exact (mul_le_mul_of_nonneg_left h hr2).trans hvLo_hi.2
  · have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne hc (Ne.symm hc0)
    have hcond : (decide (c ≤ 0) || decide (B ≤ 0)) = false := by
      have hc_not : ¬(c ≤ 0) := fun h => not_lt_of_ge (show (c : ℝ) ≤ 0 by exact_mod_cast h) hc_pos
      have hB_not : ¬(B ≤ 0) := fun h => not_lt_of_ge (show (B : ℝ) ≤ 0 by exact_mod_cast h) hB
      simp [hc_not, hB_not]
    rw [hcond] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    set xStar : ℝ := ((B : ℝ) * (ρ : ℝ) - (α : ℝ) * (c : ℝ)) / (2 * (B : ℝ) * (c : ℝ))
    have hquad_id : ∀ x : ℝ, ((α : ℝ) + (B : ℝ) * x) * ((ρ : ℝ) - (c : ℝ) * x) =
        ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ^ 2 / (4 * (B : ℝ) * (c : ℝ)) -
          (B : ℝ) * (c : ℝ) * (x - xStar) ^ 2 := by
      intro x; dsimp [xStar]; field_simp [hB.ne', hc_pos.ne']; ring
    by_cases hmid : (lo : ℝ) < xStar ∧ xStar < (hi : ℝ)
    · have hmidQ : (decide (lo * (2 * B * c) < B * ρ - α * c) &&
          decide (B * ρ - α * c < hi * (2 * B * c))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have h2Bc : (0 : ℝ) < 2 * (B : ℝ) * (c : ℝ) := by positivity
        have h1 : (lo : ℝ) * (2 * (B : ℝ) * (c : ℝ)) < (B : ℝ) * (ρ : ℝ) - (α : ℝ) * (c : ℝ) :=
          (lt_div_iff₀ h2Bc).mp hmid.1
        have h2 : (B : ℝ) * (ρ : ℝ) - (α : ℝ) * (c : ℝ) < (hi : ℝ) * (2 * (B : ℝ) * (c : ℝ)) :=
          (div_lt_iff₀ h2Bc).mp hmid.2
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      rw [hmidQ] at hchk
      simp only [↓reduceIte, decide_eq_true_eq] at hchk
      have hpeak : (r2_4 : ℝ) * (((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ^ 2 / (4 * (B : ℝ) * (c : ℝ))) ≤ (rhsSq : ℝ) := by
        have h1 : (r2_4 : ℝ) * ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) * ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ≤
            4 * (B : ℝ) * (c : ℝ) * (rhsSq : ℝ) := by exact_mod_cast hchk
        have h4Bc : 0 < 4 * (B : ℝ) * (c : ℝ) := by positivity
        rw [← mul_div_assoc, div_le_iff₀ h4Bc]
        nlinarith [sq ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ))]
      have hvw : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
          ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ^ 2 / (4 * (B : ℝ) * (c : ℝ)) := by
        rw [hquad_id w]; nlinarith [sq_nonneg (w - xStar), mul_pos hB hc_pos]
      exact (mul_le_mul_of_nonneg_left hvw hr2).trans hpeak
    · push Not at hmid
      rcases le_or_gt xStar (lo : ℝ) with hxlo | hxlo
      · have hvw : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
            ((α : ℝ) + (B : ℝ) * (lo : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)) := by
          rw [hquad_id w, hquad_id (lo : ℝ)]
          have : ((lo : ℝ) - xStar) ^ 2 ≤ (w - xStar) ^ 2 := by nlinarith
          nlinarith [mul_pos hB hc_pos]
        exact (mul_le_mul_of_nonneg_left hvw hr2).trans hvLo_hi.1
      · have hxhi : (hi : ℝ) ≤ xStar := hmid hxlo
        have hvw : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
            ((α : ℝ) + (B : ℝ) * (hi : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (hi : ℝ)) := by
          rw [hquad_id w, hquad_id (hi : ℝ)]
          have : ((hi : ℝ) - xStar) ^ 2 ≤ (w - xStar) ^ 2 := by nlinarith
          nlinarith [mul_pos hB hc_pos]
        exact (mul_le_mul_of_nonneg_left hvw hr2).trans hvLo_hi.2

private theorem checkTangQuadPairQ_sound_w3 {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    {A : Finset (Fin n)} {hasK0 : Bool} (hK0 : hasK0 = true → k₀ ∈ A)
    {r ρ c lo hi rhsSq : ℚ} (hc : 0 ≤ c) (hrhs : 0 ≤ rhsSq)
    (hlo : (lo : ℝ) ≤ ∑ i ∈ A, rppWQuartic (u i))
    (hhi : ∑ i ∈ A, rppWQuartic (u i) ≤ (hi : ℝ))
    (hchk : checkTangQuadPairQ hasK0 A.card r ρ c lo hi rhsSq = true) :
    4 * (r : ℝ) ^ 2 * ((∑ i ∈ A, speedWeightQuartic (u i)) *
      ((ρ : ℝ) - (c : ℝ) * ∑ i ∈ A, rppWQuartic (u i))) ≤ (rhsSq : ℝ) := by
  have hc_nn : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hrhs_nn : 0 ≤ (rhsSq : ℝ) := by exact_mod_cast hrhs
  have hlo_le_hi : lo ≤ hi := by exact_mod_cast hlo.trans hhi
  have hnot_lt : ¬(hi < lo) := not_lt.mpr hlo_le_hi
  unfold checkTangQuadPairQ at hchk
  simp only [hnot_lt, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
  set W_G : ℝ := ∑ i ∈ A, rppWQuartic (u i)
  set Q_G : ℝ := ∑ i ∈ A, speedWeightQuartic (u i)
  have hQ_le_2k : Q_G ≤ 2 * (A.card : ℝ) := by
    have h1 : Q_G ≤ ∑ _i ∈ A, (2 : ℝ) := Finset.sum_le_sum fun i _ => speedWeightQuartic_le_qMax (hu i).2
    simpa [mul_comm] using h1
  by_cases hHneg : (ρ : ℝ) - (c : ℝ) * W_G ≤ 0
  · have hQ_nn : 0 ≤ Q_G := Finset.sum_nonneg fun i _ => (speedWeightQuartic_pos (u i)).le
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hQ_nn hHneg)).trans hrhs_nn
  · push Not at hHneg
    have hH_le_lo : (ρ : ℝ) - (c : ℝ) * W_G ≤ (ρ : ℝ) - (c : ℝ) * (lo : ℝ) := by nlinarith
    have hHlo_pos : 0 < (ρ : ℝ) - (c : ℝ) * (lo : ℝ) := lt_of_lt_of_le hHneg hH_le_lo
    have hHlo_not_le : ¬(ρ - c * lo ≤ 0) := fun h =>
      not_lt_of_ge (show (ρ : ℝ) - (c : ℝ) * (lo : ℝ) ≤ 0 by exact_mod_cast h) hHlo_pos
    simp only [hHlo_not_le, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases h2k : decide (4 * r * r * ((2 * A.card : ℕ) : ℚ) * (ρ - c * lo) ≤ rhsSq) = true
    · simp only [decide_eq_true_eq] at h2k
      have h2kR : 4 * (r : ℝ) ^ 2 * ((2 * (A.card : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) := by
        have h2k' : 4 * (r : ℝ) * (r : ℝ) * ((2 * A.card : ℕ) : ℝ) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)) ≤ (rhsSq : ℝ) := by
          exact_mod_cast h2k
        push_cast at h2k'; linarith [sq (r : ℝ)]
      have h1 : Q_G * ((ρ : ℝ) - (c : ℝ) * W_G) ≤ (2 * (A.card : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)) :=
        mul_le_mul hQ_le_2k hH_le_lo hHneg.le (by positivity)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2kR
    · have h2kf := Bool.eq_false_iff.mpr h2k
      rw [h2kf] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hk1 : hasK0 = true ∧ A.card = 1
      · rcases hk1 with ⟨rfl, hcard1⟩
        simp only [hcard1, Bool.true_and, decide_true, ↓reduceIte, decide_eq_true_eq] at hchk
        have h1 : 4 * (r : ℝ) ^ 2 * (2 * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) := by
          have h1' : 4 * (r : ℝ) * (r : ℝ) * (2 * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) := by
            exact_mod_cast hchk
          linarith [sq (r : ℝ)]
        have hQ_eq : Q_G = 2 := by
          have hsub : {k₀} ⊆ A := Finset.singleton_subset_iff.mpr (hK0 rfl)
          have heq : {k₀} = A := Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
          dsimp [Q_G]; rw [← heq]; simp [hk₀, speedWeightQuartic_one]
        rw [hQ_eq]; nlinarith [sq_nonneg (r : ℝ)]
      · have hcond : (hasK0 && decide (A.card = 1)) = false := by cases hasK0 <;> simp_all
        rw [hcond] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        rcases List.any_eq_true.mp hchk with ⟨ab, hab_mem, hquad⟩
        have htan := fun i => speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le
        have hB_pos : 0 < (ab.2 : ℝ) := (speedWeightQuartic_le_tangent_ab hab_mem le_rfl).2.1
        set αQ : ℚ := if hasK0 then 2 + ((A.card - 1 : ℕ) : ℚ) * ab.1 - ab.2 / 2 else (A.card : ℚ) * ab.1
        have hQ_le : Q_G ≤ (αQ : ℝ) + (ab.2 : ℝ) * W_G := by
          cases hasK0 with
          | false =>
            have hsum : Q_G ≤ ∑ i ∈ A, ((ab.1 : ℝ) + (ab.2 : ℝ) * rppWQuartic (u i)) :=
              Finset.sum_le_sum fun i _ => (htan i).2.2
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
            simpa [αQ, W_G] using hsum
          | true =>
            have hk0G := hK0 rfl
            have hGe : (A.erase k₀).card = A.card - 1 := Finset.card_erase_of_mem hk0G
            have hq0 : speedWeightQuartic (u k₀) = 2 := by rw [hk₀]; exact speedWeightQuartic_one
            have hw0 : rppWQuartic (u k₀) = 1 / 2 := by rw [hk₀]; exact rppWQuartic_one
            have hsumQ : Q_G = 2 + ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) := by
              have := Finset.add_sum_erase A (fun i => speedWeightQuartic (u i)) hk0G; linarith
            have hsumW : W_G = 1 / 2 + ∑ i ∈ A.erase k₀, rppWQuartic (u i) := by
              have := Finset.add_sum_erase A (fun i => rppWQuartic (u i)) hk0G; linarith
            have hsum_er : ∑ i ∈ A.erase k₀, speedWeightQuartic (u i) ≤
                ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * ∑ i ∈ A.erase k₀, rppWQuartic (u i) := by
              have h1 := Finset.sum_le_sum fun i (_ : i ∈ A.erase k₀) => (htan i).2.2
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hGe] at h1
              exact h1
            have hα : (αQ : ℝ) = 2 + ((A.card - 1 : ℕ) : ℝ) * (ab.1 : ℝ) - (ab.2 : ℝ) / 2 := by
              dsimp [αQ]; push_cast; ring
            rw [hα]; nlinarith
        have hr_eq : ((4 * r * r : ℚ) : ℝ) = 4 * (r : ℝ) ^ 2 := by push_cast; ring
        have hstep1 : 4 * (r : ℝ) ^ 2 * (Q_G * ((ρ : ℝ) - (c : ℝ) * W_G)) ≤
            ((4 * r * r : ℚ) : ℝ) * (((αQ : ℝ) + (ab.2 : ℝ) * W_G) * ((ρ : ℝ) - (c : ℝ) * W_G)) := by
          rw [hr_eq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ_le hHneg.le) (by positivity)
        have hr2_nn : 0 ≤ ((4 * r * r : ℚ) : ℝ) := by rw [hr_eq]; positivity
        exact hstep1.trans (quad_le_of_checkQuadLeQ_w3 hquad hr2_nn hB_pos hc_nn hlo hhi)

private theorem margin_sum_le_of_prod_sq_w3 {n : ℕ} {A : Finset (Fin n)}
    {q h : Fin n → ℝ} (hq : ∀ i ∈ A, 0 ≤ q i) (hh : ∀ i ∈ A, 0 ≤ h i)
    {g r ρ : ℝ} (hr : 0 ≤ r) (hdiff : 0 ≤ ρ - 2 * (A.card : ℝ) * g)
    (hsq : 4 * r ^ 2 * ((∑ i ∈ A, q i) * (∑ i ∈ A, h i)) ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2) :
    ∑ i ∈ A, (2 * g + 2 * r * Real.sqrt (q i * h i)) ≤ ρ := by
  have hCS : (∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 ≤ (∑ i ∈ A, q i) * (∑ i ∈ A, h i) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq A (fun i => Real.sqrt (q i)) (fun i => Real.sqrt (h i))
    have hL : ∑ i ∈ A, Real.sqrt (q i) * Real.sqrt (h i) = ∑ i ∈ A, Real.sqrt (q i * h i) :=
      Finset.sum_congr rfl fun i hi => (Real.sqrt_mul (hq i hi) (h i)).symm
    have hR1 : ∑ i ∈ A, Real.sqrt (q i) ^ 2 = ∑ i ∈ A, q i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hq i hi)
    have hR2 : ∑ i ∈ A, Real.sqrt (h i) ^ 2 = ∑ i ∈ A, h i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hh i hi)
    rw [hL, hR1, hR2] at h1; exact h1
  have h2r_sq : (2 * r * ∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2 := by
    calc (2 * r * ∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2
        = 4 * r ^ 2 * (∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 := by ring
      _ ≤ 4 * r ^ 2 * ((∑ i ∈ A, q i) * (∑ i ∈ A, h i)) := mul_le_mul_of_nonneg_left hCS (by positivity)
      _ ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2 := hsq
  have h2r_nn : 0 ≤ 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  have h2r_le : 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) ≤ ρ - 2 * (A.card : ℝ) * g := by nlinarith
  have hsum_eq : ∑ i ∈ A, (2 * g + 2 * r * Real.sqrt (q i * h i)) =
      2 * (A.card : ℝ) * g + 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  linarith

end HelpersW3

/-! ## §2  Dual `(s2Skip, s3Skip)` `s = 0` Tangent Checker (`checkRppS0TangSkip3Q`) -/

section S0TangSkip3

/-- **Dual `(s2Skip, s3Skip)` `s = 0` tangent checker (`checkRppS0TangSkip3Q`):**
Skips BOTH `(ρ = 2 ∧ s2Skip ≤ k)` (discharged by `s0Rank2`) AND `(ρ = 3 ∧ s3Skip ≤ k)`
(discharged by `s0Rank3` in `checkDeepFlatCascadeQ`). -/
def checkRppS0TangSkip3Q (n j : ℕ) (g r W_lo W_hi : ℚ) (s2Skip s3Skip : ℕ) : Bool :=
  let okBasic := decide (0 ≤ g ∧ 0 ≤ r ∧ 0 < W_lo ∧ W_lo ≤ W_hi)
  let okFull :=
    decide (2 * (n : ℚ) * g ≤ ((j + 1 : ℕ) : ℚ)) &&
    checkTangEdgeQ true n r W_hi (j : ℚ) ((((j + 1 : ℕ) : ℚ) - 2 * (n : ℚ) * g) ^ 2)
  let okInter :=
    (List.range (j + 1 - 2)).all fun dr =>
      let ρ := 2 + dr
      let kMax := min (n - 1) (n + ρ - (j + 2))
      (List.range kMax).all fun dk =>
        let k := dk + 1
        if (ρ == 2 && s2Skip ≤ k) || (ρ == 3 && s3Skip ≤ k) then true
        else if k + j + 2 ≤ n + ρ then
          let wgMin := max 0 (W_lo - ((n - k : ℕ) : ℚ) / 2)
          let wgMax := min ((k : ℚ) / 2) W_hi
          if wgMax < wgMin then true
          else
            let rhsSq := ((ρ : ℚ) - 2 * (k : ℚ) * g) ^ 2
            let c := 1 / W_hi
            decide (2 * (k : ℚ) * g ≤ (ρ : ℚ)) &&
            checkTangQuadPairQ false k r (ρ : ℚ) c wgMin (min wgMax (W_hi - 1 / 2)) rhsSq &&
            checkTangQuadPairQ true k r (ρ : ℚ) c (max wgMin (1 / 2)) wgMax rhsSq
        else true
  okBasic && okFull && okInter

/-- Backward compatibility: when `n ≤ s3Skip`, `checkRppS0TangSkip3Q` reduces identically to
`QuarticN2Kernel.checkRppS0TangSkipQ`. -/
theorem checkRppS0TangSkip3Q_eq_skip2_of_ge {n j s2Skip s3Skip : ℕ} {g r W_lo W_hi : ℚ}
    (hs3 : n ≤ s3Skip) :
    checkRppS0TangSkip3Q n j g r W_lo W_hi s2Skip s3Skip =
      checkRppS0TangSkipQ n j g r W_lo W_hi s2Skip := by
  unfold checkRppS0TangSkip3Q checkRppS0TangSkipQ
  dsimp only
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range]
  constructor <;> intro h dr hdr dk hdk
  · have h' := h dr hdr dk hdk
    have hnot3 : ¬ (s3Skip ≤ dk + 1) := by omega
    simpa [hnot3] using h'
  · have h' := h dr hdr dk hdk
    have hnot3 : ¬ (s3Skip ≤ dk + 1) := by omega
    simpa [hnot3] using h'

/-- **Soundness of `checkRppS0TangSkip3Q` (`checkRppS0TangSkip3Q_sound`):**
When `coloopSet V = ∅`, any subset `G` with `2 ≤ matroidRank V G`,
`¬ (matroidRank V G = 2 ∧ s2Skip ≤ G.card)`, and `¬ (matroidRank V G = 3 ∧ s3Skip ≤ G.card)`
satisfies the isotropic tangent margin bound `∑ k ∈ G, (2g + 2r √(q_k h_k)) ≤ matroidRank V G`. -/
theorem checkRppS0TangSkip3Q_sound {n j s2Skip s3Skip : ℕ} {g r W_lo W_hi : ℚ}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hS_emp : coloopSet V = ∅)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hchk : checkRppS0TangSkip3Q n j g r W_lo W_hi s2Skip s3Skip = true) :
    ∀ G : Finset (Fin n), 2 ≤ matroidRank V G →
      ¬ (matroidRank V G = 2 ∧ s2Skip ≤ G.card) →
      ¬ (matroidRank V G = 3 ∧ s3Skip ≤ G.card) →
      ∑ k ∈ G, (2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) *
          leverageScore (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
            (fun _ => speedWeightQuartic_pos _)
            (V ⊓ wOrthogonal (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)))
              (fun i => (v i : ℝ))) k)) ≤ (matroidRank V G : ℝ) := by
  unfold checkRppS0TangSkip3Q at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨hg0, hr0, hWlo_pos, hWlo_hi⟩, ⟨hfull_g, hfull_edge⟩⟩, hinter⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq_pos : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let L := V ⊓ wOrthogonal q (fun i => (v i : ℝ))
  have hv_ne0 : (fun i : Fin n => (v i : ℝ)) ≠ 0 := fun h =>
    (Nat.cast_pos.mpr (hv k₀)).ne' (congrFun h k₀)
  have hW_pos : 0 < totalWQuartic u := lt_of_lt_of_le (by exact_mod_cast hWlo_pos) hW_lo
  have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
  have hsum_all_lev : ∑ k : Fin n, leverageScore q hq_pos L k = (j : ℝ) := by
    have h := sum_leverageScore_projOff_eq q hq_pos V hvV hv_ne0
    rw [hV_dim] at h; push_cast at h; linarith
  intro G hG2 hnot_skip2 hnot_skip3
  have hG_rk_le : matroidRank V G ≤ j + 1 := by
    rw [← hV_dim]; exact Submodule.finrank_map_le (restrictToF G) V
  by_cases hfull : matroidRank V G = j + 1
  · have hq_le_all : ∑ k ∈ G, q k ≤ ∑ k : Fin n, q k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun k _ _ => (hq_pos k).le
    have hh_le_j : ∑ k ∈ G, leverageScore q hq_pos L k ≤ (j : ℝ) := by
      rw [← hsum_all_lev]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        fun k _ _ => leverageScore_nonneg q hq_pos L k
    have hcard_le : (G.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ G).trans_eq (Fintype.card_fin n)
    have hg0R : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
    have hfull_gR : 2 * (n : ℝ) * (g : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hfull_g
    have hG_eq : (matroidRank V G : ℝ) = ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hfull
    have h2g : 2 * (G.card : ℝ) * (g : ℝ) ≤ 2 * (n : ℝ) * (g : ℝ) := by nlinarith
    have hdiff : 0 ≤ (matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ) := by linarith
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
    have hedge := checkTangEdgeQ_sound_n2 hu hk₀ huniv_ne (fun _ => Finset.mem_univ k₀)
      (Nat.cast_nonneg j) (by simpa [totalWQuartic] using hW_hi)
      (by simpa [Finset.card_univ, Fintype.card_fin] using hfull_edge)
    have hsq_mono : (((j + 1 : ℕ) : ℝ) - 2 * (n : ℝ) * (g : ℝ)) ^ 2 ≤
        ((matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by nlinarith
    have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k)) ≤
        ((matroidRank V G : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by
      have h1 : (∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k) ≤
          (∑ k : Fin n, q k) * (j : ℝ) :=
        mul_le_mul hq_le_all hh_le_j (Finset.sum_nonneg fun k _ => leverageScore_nonneg q hq_pos L k)
          (Finset.sum_nonneg fun k _ => (hq_pos k).le)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * (r : ℝ) ^ 2 by positivity)
      have h3 : 4 * (r : ℝ) ^ 2 * ((∑ k : Fin n, q k) * (j : ℝ)) ≤
          (((j + 1 : ℕ) : ℝ) - 2 * (n : ℝ) * (g : ℝ)) ^ 2 := by
        push_cast at hedge ⊢; linarith
      exact h2.trans (h3.trans hsq_mono)
    exact margin_sum_le_of_prod_sq_w3 (fun k _ => (hq_pos k).le)
      (fun k _ => leverageScore_nonneg q hq_pos L k) (by exact_mod_cast hr0) hdiff hprod_le
  · set ρ : ℕ := matroidRank V G
    have hρ_lt : ρ < j + 1 := lt_of_le_of_ne hG_rk_le hfull
    have hG_ne : G.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ρ = 0 := by dsimp [ρ]; rw [hempty, matroidRank_empty]
      omega
    have hS_card0 : (coloopSet V).card = 0 := by rw [hS_emp]; rfl
    have hG_sub_compl : G ⊆ (coloopSet V)ᶜ := by rw [hS_emp, Finset.compl_empty]; exact Finset.subset_univ G
    have ht7 := subspace_proper_flat_card_le V hV_dim hS_card0.symm (Nat.zero_le j) hG_sub_compl rfl (by omega)
    have hdr_lt : ρ - 2 < j + 1 - 2 := by omega
    have hdk_lt : G.card - 1 < min (n - 1) (n + (2 + (ρ - 2)) - (j + 2)) := by
      have hpos := hG_ne.card_pos; omega
    have hpair := hinter (ρ - 2) hdr_lt (G.card - 1) hdk_lt
    have hρ_eq : 2 + (ρ - 2) = ρ := by omega
    have hk_eq : G.card - 1 + 1 = G.card := Nat.sub_add_cancel hG_ne.card_pos
    have hcond : G.card + j + 2 ≤ n + ρ := by omega
    have hskip_false :
        ¬ ((((ρ == 2) = true ∧ s2Skip ≤ G.card) ∨ ((ρ == 3) = true ∧ s3Skip ≤ G.card))) := by
      rintro (⟨h2, hk⟩ | ⟨h3, hk⟩)
      · exact hnot_skip2 ⟨beq_iff_eq.mp h2, hk⟩
      · exact hnot_skip3 ⟨beq_iff_eq.mp h3, hk⟩
    rw [hρ_eq, hk_eq] at hpair
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hskip_false, ↓reduceIte, hcond] at hpair
    set WG : ℝ := ∑ i ∈ G, rppWQuartic (u i)
    set wgMin : ℚ := max 0 (W_lo - ((n - G.card : ℕ) : ℚ) / 2)
    set wgMax : ℚ := min ((G.card : ℚ) / 2) W_hi
    have hWG_nn : 0 ≤ WG := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
    have hWG_ge_min : (wgMin : ℝ) ≤ WG := by
      dsimp [wgMin]; rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]
      refine max_le hWG_nn ?_
      have hcompl_card : Gᶜ.card = n - G.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hcompl_le : ∑ i ∈ Gᶜ, rppWQuartic (u i) ≤ ((n - G.card : ℕ) : ℝ) / 2 := by
        calc ∑ i ∈ Gᶜ, rppWQuartic (u i)
            ≤ ∑ _i ∈ Gᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = ((n - G.card : ℕ) : ℝ) / 2 := by simp [hcompl_card, div_eq_mul_inv]
      have hsplit : WG + ∑ i ∈ Gᶜ, rppWQuartic (u i) = totalWQuartic u :=
        Finset.sum_add_sum_compl G (fun i => rppWQuartic (u i))
      push_cast; linarith
    have hWG_le_max : WG ≤ (wgMax : ℝ) := by
      dsimp [wgMax]; rw [Rat.cast_min, Rat.cast_div, Rat.cast_natCast]
      refine le_min ?_ ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
        fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
      calc WG ≤ ∑ _i ∈ G, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (G.card : ℝ) / 2 := by simp [div_eq_mul_inv]
        _ = (G.card : ℝ) / ((2 : ℚ) : ℝ) := by norm_num
    have hmin_le_max : wgMin ≤ wgMax := by exact_mod_cast (hWG_ge_min.trans hWG_le_max)
    have hnot_lt : ¬ wgMax < wgMin := not_lt.mpr hmin_le_max
    change (if wgMax < wgMin then true else _) = true at hpair
    simp only [hnot_lt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpair
    rcases hpair with ⟨⟨hg_q, hchk_noK0⟩, hchk_hasK0⟩
    have hh_sub : ∑ k ∈ G, leverageScore q hq_pos L k ≤ (ρ : ℝ) - ((1 / W_hi : ℚ) : ℝ) * WG := by
      have h1 := sum_leverageScore_projOff_subset_le q hq_pos V hvV hv_ne0 G
      have hscale : (∑ k ∈ G, (v k : ℝ) ^ 2 / q k) / (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) =
          WG / totalWQuartic u := by
        have hv_eq : (fun k => (v k : ℝ)) = M_v • u := by
          ext k; simp [u, mul_div_cancel₀ _ hMv_pos.ne']
        have hws := weightShare_smul q hMv_pos.ne' u G
        rw [← hv_eq] at hws
        simpa [WG, totalWQuartic, rppWQuartic] using hws
      rw [hscale] at h1
      have hdiv_le : ((1 / W_hi : ℚ) : ℝ) * WG ≤ WG / totalWQuartic u := by
        push_cast; rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hWG_nn hW_pos hW_hi
      exact h1.trans (by dsimp only [ρ, matroidRank]; linarith)
    have hdiff : 0 ≤ (ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ) := by
      have h : 2 * (G.card : ℝ) * (g : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hg_q
      linarith
    have hc_nn : (0 : ℚ) ≤ 1 / W_hi := div_nonneg zero_le_one hWhi_pos.le
    have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (G.card : ℚ) * g) ^ 2 := sq_nonneg _
    have hquad_ok : 4 * (r : ℝ) ^ 2 * ((∑ i ∈ G, q i) * ((ρ : ℝ) - ((1 / W_hi : ℚ) : ℝ) * WG)) ≤
        ((ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by
      have hcast_rhs : ((((ρ : ℚ) - 2 * (G.card : ℚ) * g) ^ 2 : ℚ) : ℝ) =
          ((ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by push_cast; rfl
      rw [← hcast_rhs]
      by_cases hk0G : k₀ ∈ G
      · have hWG_ge_half : ((max wgMin (1 / 2) : ℚ) : ℝ) ≤ WG := by
          rw [Rat.cast_max]; refine max_le hWG_ge_min ?_
          have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0G
          rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
        simpa [q, WG] using checkTangQuadPairQ_sound_w3 hu hk₀ (fun _ => hk0G) hc_nn hrhs_nn
          hWG_ge_half hWG_le_max hchk_hasK0
      · have hWG_le_sub : WG ≤ ((min wgMax (W_hi - 1 / 2) : ℚ) : ℝ) := by
          rw [Rat.cast_min]; refine le_min hWG_le_max ?_
          have hsub : insert k₀ G ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
          rw [Finset.sum_insert hk0G, hk₀, rppWQuartic_one] at hle
          have hW_hi' : ∑ i : Fin n, rppWQuartic (u i) ≤ (W_hi : ℝ) := hW_hi
          push_cast; linarith
        simpa [q, WG] using checkTangQuadPairQ_sound_w3 hu hk₀ (fun h => by cases h) hc_nn hrhs_nn
          hWG_ge_min hWG_le_sub hchk_noK0
    have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k)) ≤
        ((ρ : ℝ) - 2 * (G.card : ℝ) * (g : ℝ)) ^ 2 := by
      have h1 : (∑ k ∈ G, q k) * (∑ k ∈ G, leverageScore q hq_pos L k) ≤
          (∑ k ∈ G, q k) * ((ρ : ℝ) - ((1 / W_hi : ℚ) : ℝ) * WG) :=
        mul_le_mul_of_nonneg_left hh_sub (Finset.sum_nonneg fun k _ => (hq_pos k).le)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hquad_ok
    exact margin_sum_le_of_prod_sq_w3 (fun k _ => (hq_pos k).le)
      (fun k _ => leverageScore_nonneg q hq_pos L k) (by exact_mod_cast hr0) hdiff hprod_le

end S0TangSkip3

/-! ## §3  Dual `(s2Skip, s3Skip)` Coloop-`λ` Cell & Row Checkers (`checkColoopLambdaTangRowSkip3Q`) -/

section ColoopLambdaTangSkip3

/-- **Dual `(s2Skip, s3Skip)` coloop-`λ` cell checker (`checkColoopLambdaTangCellSkip3Q`):**
Extends `QuarticN2Kernel.checkColoopLambdaTangCellSkipQ` (`1 ≤ s < j`) to skip BOTH
`(ρ = 2 ∧ s2Skip ≤ k)` AND `(ρ = 3 ∧ s3Skip ≤ k)`. -/
def checkColoopLambdaTangCellSkip3Q (n j s : ℕ) (g r W_hi : ℚ) (s2Skip s3Skip : ℕ)
    (caseA : Bool) (cell : ColoopWfCell) : Bool :=
  let kF := n - s
  let wCap : ℚ := if caseA then max 0 (min (1 / 2) (W_hi - cell.wfLo)) else 1 / 2
  let alpha : ℚ := coloopAlphaQ cell.lam cell.wfLo W_hi
  let okColoop : Bool :=
    if !caseA then
      decide (r ^ 2 * 2 ≤ (1 / 2 - g) ^ 2 ∧ r ^ 2 * 2 * (1 + (1 / 2) * alpha) ≤ (1 / 2 - g) ^ 2)
    else
      quarticTangents.any fun ab =>
        let qC := min 2 (ab.1 + ab.2 * wCap)
        decide (r ^ 2 * qC ≤ (1 / 2 - g) ^ 2 ∧ r ^ 2 * qC * (1 + wCap * alpha) ≤ (1 / 2 - g) ^ 2)
  let hF : ℚ := ((j - s : ℕ) : ℚ) + (1 - cell.lam) ^ 2 * max 0 (1 - cell.wfLo / W_hi)
  let okEdge : Bool :=
    decide (2 * (kF : ℚ) * g ≤ ((j - s + 1 : ℕ) : ℚ)) &&
    checkTangEdgeQ caseA kF r cell.wfHi hF ((((j - s + 1 : ℕ) : ℚ) - 2 * (kF : ℚ) * g) ^ 2)
  let cSlope : ℚ := (1 - (1 - cell.lam) ^ 2) / cell.wfHi + (1 - cell.lam) ^ 2 / W_hi
  let okInter : Bool :=
    (List.range (j - s + 1 - 2)).all fun dr =>
      let ρ := 2 + dr
      let kMax := min (kF - 1) (n + ρ - (j + 2))
      (List.range kMax).all fun dk =>
        let k := dk + 1
        if (ρ == 2 && s2Skip ≤ k) || (ρ == 3 && s3Skip ≤ k) then true
        else if k + j + 2 ≤ n + ρ then
          let whMin := max 0 (cell.wfLo - ((kF - k : ℕ) : ℚ) / 2)
          let whMax := min ((k : ℚ) / 2) cell.wfHi
          if whMax < whMin then true
          else
            let rhsSq := ((ρ : ℚ) - 2 * (k : ℚ) * g) ^ 2
            decide (2 * (k : ℚ) * g ≤ (ρ : ℚ)) &&
            if !caseA then
              checkTangQuadPairQ false k r (ρ : ℚ) cSlope whMin whMax rhsSq
            else
              checkTangQuadPairQ false k r (ρ : ℚ) cSlope whMin (min whMax (cell.wfHi - 1 / 2)) rhsSq &&
              checkTangQuadPairQ true k r (ρ : ℚ) cSlope (max whMin (1 / 2)) whMax rhsSq
        else true
  decide (0 ≤ cell.wfLo ∧ cell.wfLo ≤ cell.wfHi ∧ 0 < cell.wfHi ∧
    0 ≤ cell.lam ∧ cell.lam ≤ 1 ∧ (cell.lam = 0 ∨ 0 < cell.wfLo)) &&
  okColoop && okEdge && okInter

/-- Backward compatibility: when `n - s ≤ s3Skip`, `checkColoopLambdaTangCellSkip3Q` reduces
identically to `QuarticN2Kernel.checkColoopLambdaTangCellSkipQ`. -/
theorem checkColoopLambdaTangCellSkip3Q_eq_skip2_of_ge {n j s s2Skip s3Skip : ℕ}
    {g r W_hi : ℚ} {caseA : Bool} {cell : ColoopWfCell} (hs3 : n - s ≤ s3Skip) :
    checkColoopLambdaTangCellSkip3Q n j s g r W_hi s2Skip s3Skip caseA cell =
      checkColoopLambdaTangCellSkipQ n j s g r W_hi s2Skip caseA cell := by
  unfold checkColoopLambdaTangCellSkip3Q checkColoopLambdaTangCellSkipQ
  dsimp only
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range]
  constructor <;> intro h dr hdr dk hdk
  · have h' := h dr hdr dk hdk
    have hnot3 : ¬ (s3Skip ≤ dk + 1) := by omega
    simpa [hnot3] using h'
  · have h' := h dr hdr dk hdk
    have hnot3 : ¬ (s3Skip ≤ dk + 1) := by omega
    simpa [hnot3] using h'

/-- **Dual `(s2Skip, s3Skip)` coloop-`λ` row checker (`checkColoopLambdaTangRowSkip3Q`):**
Verifies `W_F` covers for Case A (`k₀ ∈ F`) and Case B (`k₀ ∉ F`) using
`checkColoopLambdaTangCellSkip3Q` with BOTH `s2Skip` and `s3Skip`. -/
def checkColoopLambdaTangRowSkip3Q (n j s : ℕ) (g r W_lo W_hi wfFloor : ℚ) (s2Skip s3Skip : ℕ)
    (cellsA cellsB : List ColoopWfCell) : Bool :=
  let kF := n - s
  let wfMinA := max (max (1 / 2) wfFloor) (W_lo - (s : ℚ) / 2)
  let wfMaxA := min ((kF : ℚ) / 2) W_hi
  let wfMinB := max (max 0 wfFloor) (W_lo - (s : ℚ) / 2)
  let wfMaxB := min ((kF : ℚ) / 2) (W_hi - 1 / 2)
  decide (1 ≤ s ∧ s < j ∧ j ≤ n - 2 ∧ 0 ≤ g ∧ 2 * g ≤ 1 ∧ 0 ≤ r ∧ 0 < W_lo ∧ W_lo ≤ W_hi) &&
  checkCellsCoverQ wfMinA wfMaxA cellsA &&
  cellsA.all (checkColoopLambdaTangCellSkip3Q n j s g r W_hi s2Skip s3Skip true) &&
  checkCellsCoverQ wfMinB wfMaxB cellsB &&
  cellsB.all (checkColoopLambdaTangCellSkip3Q n j s g r W_hi s2Skip s3Skip false)

/-- **Soundness of `checkColoopLambdaTangCellSkip3Q` (`checkColoopLambdaTangCellSkip3Q_sound`):** -/
theorem checkColoopLambdaTangCellSkip3Q_sound {n j s2Skip s3Skip : ℕ}
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hS1 : 1 ≤ (coloopSet V).card) (hSj : (coloopSet V).card < j) (hjn : j ≤ n - 2)
    {caseA : Bool} (hcaseA : (k₀ ∈ (coloopSet V)ᶜ) ↔ caseA = true)
    {g r W_hi : ℚ} (hg0 : 0 ≤ g) (hg2 : 2 * g ≤ 1) (hr0 : 0 ≤ r) (hWhi_pos : 0 < W_hi)
    {cell : ColoopWfCell}
    (hWF_lo : (cell.wfLo : ℝ) ≤ subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ)
    (hWF_hi : subsetWeight (fun i => speedWeightQuartic (u i)) u (coloopSet V)ᶜ ≤ (cell.wfHi : ℝ))
    (hW_hi : wNormSq (fun i => speedWeightQuartic (u i)) u ≤ (W_hi : ℝ))
    (hchk : checkColoopLambdaTangCellSkip3Q n j (coloopSet V).card g r W_hi s2Skip s3Skip caseA cell = true) :
    let S := coloopSet V
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos (u i)
    ((0 : ℝ) ≤ (cell.lam : ℝ) ∧ (cell.lam : ℝ) ≤ 1) ∧
    (∀ i ∈ S,
      (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) ≤ 1 / 2 - (g : ℝ)) ∧
    (∀ H : Finset (Fin n), H ⊆ Sᶜ → 2 ≤ matroidRank V H →
      ¬ (matroidRank V H = 2 ∧ s2Skip ≤ H.card) →
      ¬ (matroidRank V H = 3 ∧ s3Skip ≤ H.card) →
      ∑ k ∈ H, (2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
          (matroidRank V H : ℝ)) := by
  intro S q hq
  change 1 ≤ S.card at hS1
  change S.card < j at hSj
  have hS_col : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V := fun i hi => mem_coloopSet.mp hi
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hF_ne : Sᶜ.Nonempty := by rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  have hu_pos : ∀ i, 0 < u i := fun i => (hu i).1
  have hWF_pos : 0 < subsetWeight q u Sᶜ := subsetWeight_pos hq hu_pos hF_ne
  have hWS_pos : 0 < subsetWeight q u S := subsetWeight_pos hq hu_pos hS_ne
  have hW_eq : wNormSq q u = subsetWeight q u Sᶜ + subsetWeight q u S := by
    have h := wNormSq_eq_subsetWeight_add_compl q u S; linarith
  have hW_pos : 0 < wNormSq q u := by linarith
  have hcoord_eq : ∀ i, coordWeight q u i = rppWQuartic (u i) := fun i => by
    unfold coordWeight rppWQuartic; ring
  have hsubW_eq : ∀ A : Finset (Fin n), subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := fun A => by
    unfold subsetWeight; exact Finset.sum_congr rfl fun i _ => hcoord_eq i
  unfold checkColoopLambdaTangCellSkip3Q at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨hwfLo0, hwf_le, hwfHi_pos, hlam0, hlam1, hlam_wf⟩, hcol_ok⟩, ⟨hedge_g, hedge_ok⟩⟩, hinter⟩
  have hlam0R : (0 : ℝ) ≤ (cell.lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (cell.lam : ℝ) ≤ 1 := by exact_mod_cast hlam1
  have hcoloop : ∀ i ∈ S,
      (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) ≤ 1 / 2 - (g : ℝ) := by
    intro i hi
    have hlev_i := shiftedLeverage_mem_coloop q hq V huV S hS_col hWF_pos hWS_pos (cell.lam : ℝ) hi
    set wCap : ℚ := if caseA then max 0 (min (1 / 2) (W_hi - cell.wfLo)) else 1 / 2
    have hwi_le_wCap : coordWeight q u i ≤ (wCap : ℝ) := by
      have hwi_max : coordWeight q u i ≤ (1 / 2 : ℝ) := by
        rw [hcoord_eq i]; exact (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      cases caseA with
      | false => simpa [wCap] using hwi_max
      | true =>
        simp only [wCap, ↓reduceIte, Rat.cast_max, Rat.cast_zero, Rat.cast_min, Rat.cast_sub]
        refine le_max_of_le_right (le_min (by simpa using hwi_max) ?_)
        have hwi_le_WS : coordWeight q u i ≤ subsetWeight q u S :=
          Finset.single_le_sum (fun j _ => coordWeight_nonneg hq u j) hi
        linarith
    have hlam_wfR : (cell.lam : ℝ) = 0 ∨ 0 < (cell.wfLo : ℝ) := by
      rcases hlam_wf with h0 | hpos
      · left; exact_mod_cast h0
      · right; exact_mod_cast hpos
    have halpha_cast :
        ((coloopAlphaQ cell.lam cell.wfLo W_hi : ℚ) : ℝ) =
          if (cell.lam : ℝ) = 0 then -(1 / (W_hi : ℝ))
          else (cell.lam : ℝ) ^ 2 / (cell.wfLo : ℝ) - (1 - (cell.lam : ℝ)) ^ 2 / (W_hi : ℝ) := by
      unfold coloopAlphaQ
      by_cases h0 : cell.lam = 0
      · simp [h0]
      · have h0R : (cell.lam : ℝ) ≠ 0 := by exact_mod_cast h0
        simp [h0, h0R]
    have hex_qCap : ∃ qCap : ℚ, q i ≤ (qCap : ℝ) ∧
        (r : ℝ) ^ 2 * (qCap : ℝ) ≤ (1 / 2 - (g : ℝ)) ^ 2 ∧
        (r : ℝ) ^ 2 * (qCap : ℝ) * (1 + (wCap : ℝ) * ((coloopAlphaQ cell.lam cell.wfLo W_hi : ℚ) : ℝ)) ≤
          (1 / 2 - (g : ℝ)) ^ 2 := by
      cases caseA with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hcol_ok
        refine ⟨2, by simpa [q] using speedWeightQuartic_le_qMax (hu i).2, ?_, ?_⟩
        · have h := Rat.cast_le (K := ℝ).mpr hcol_ok.1; push_cast at h; exact h
        · have h := Rat.cast_le (K := ℝ).mpr hcol_ok.2; push_cast at h; simpa [wCap] using h
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at hcol_ok
        rcases hcol_ok with ⟨⟨A0, B0⟩, hab_mem, hbase, hcap⟩
        have htan := speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le
        set qC : ℚ := min 2 (A0 + B0 * wCap)
        refine ⟨qC, ?_, ?_, ?_⟩
        · dsimp [qC]; rw [Rat.cast_min]; refine le_min (by simpa [q] using speedWeightQuartic_le_qMax (hu i).2) ?_
          push_cast
          have h1 : rppWQuartic (u i) ≤ (wCap : ℝ) := hcoord_eq i ▸ hwi_le_wCap
          have h2 : (B0 : ℝ) * rppWQuartic (u i) ≤ (B0 : ℝ) * (wCap : ℝ) :=
            mul_le_mul_of_nonneg_left h1 htan.2.1.le
          linarith [htan.2.2]
        · have h : ((r ^ 2 * qC : ℚ) : ℝ) ≤ (((1 / 2 - g) ^ 2 : ℚ) : ℝ) := Rat.cast_le (K := ℝ).mpr hbase
          simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
        · have h : ((r ^ 2 * qC * (1 + wCap * coloopAlphaQ cell.lam cell.wfLo W_hi) : ℚ) : ℝ) ≤
              (((1 / 2 - g) ^ 2 : ℚ) : ℝ) := Rat.cast_le (K := ℝ).mpr hcap
          simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
    rcases hex_qCap with ⟨qCap, hqi_le, hbaseR, hcapR⟩
    rw [halpha_cast] at hcapR
    have hmono := coloop_leverage_mono_bound (hq i) hqi_le (coordWeight_nonneg hq u i)
      hwi_le_wCap hW_pos hW_hi hWF_pos hWF_lo hlam_wfR hbaseR hcapR
    rw [← hlev_i] at hmono
    have hsq_le : ((r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i)) ^ 2 ≤
        (1 / 2 - (g : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V u Sᶜ _ i))]; linarith
    have hrhs_nn : 0 ≤ 1 / 2 - (g : ℝ) := by
      have hg2R : 2 * (g : ℝ) ≤ 1 := by exact_mod_cast hg2
      linarith
    have hlhs_nn : 0 ≤ (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) :=
      mul_nonneg (by exact_mod_cast hr0) (Real.sqrt_nonneg _)
    nlinarith
  have hedge : ∑ k ∈ Sᶜ, (2 * (g : ℝ) +
      2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
        ((j - S.card + 1 : ℕ) : ℝ) := by
    have hF_card : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hhF_eq := sum_shiftedLeverage_compl_eq q hq V huV S hS_col hWF_pos hWS_pos hV_dim hSj.le (cell.lam : ℝ)
    set hFQ : ℚ := ((j - S.card : ℕ) : ℚ) + (1 - cell.lam) ^ 2 * max 0 (1 - cell.wfLo / W_hi)
    have hhFQ_nn : (0 : ℚ) ≤ hFQ := by dsimp [hFQ]; positivity
    have hhF_le : ∑ k ∈ Sᶜ, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k ≤ (hFQ : ℝ) := by
      rw [hhF_eq]; dsimp [hFQ]; push_cast
      have hwfLoR : (0 : ℝ) ≤ (cell.wfLo : ℝ) := by exact_mod_cast hwfLo0
      have homw_le : 1 - subsetWeight q u Sᶜ / wNormSq q u ≤ ((max 0 (1 - cell.wfLo / W_hi) : ℚ) : ℝ) := by
        rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one, Rat.cast_div]
        refine le_max_of_le_right ?_
        have hdiv : (cell.wfLo : ℝ) / (W_hi : ℝ) ≤ subsetWeight q u Sᶜ / wNormSq q u :=
          (div_le_div_of_nonneg_left hwfLoR hW_pos hW_hi).trans (div_le_div_of_nonneg_right hWF_lo hW_pos.le)
        linarith
      have hmul := mul_le_mul_of_nonneg_left homw_le (sq_nonneg (1 - (cell.lam : ℝ)))
      push_cast at hmul; linarith
    have hedge_sq := checkTangEdgeQ_sound_n2 hu hk₀ hF_ne (fun h => hcaseA.mpr h) hhFQ_nn
      (hsubW_eq Sᶜ ▸ hWF_hi) (by simpa [hF_card] using hedge_ok)
    have hdiff : 0 ≤ ((j - S.card + 1 : ℕ) : ℝ) - 2 * (Sᶜ.card : ℝ) * (g : ℝ) := by
      rw [hF_card]
      have h : 2 * ((n - S.card : ℕ) : ℝ) * (g : ℝ) ≤ ((j - S.card + 1 : ℕ) : ℝ) := by exact_mod_cast hedge_g
      linarith
    have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ Sᶜ, q k) * (∑ k ∈ Sᶜ, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
        (((j - S.card + 1 : ℕ) : ℝ) - 2 * (Sᶜ.card : ℝ) * (g : ℝ)) ^ 2 := by
      have h1 : (∑ k ∈ Sᶜ, q k) * (∑ k ∈ Sᶜ, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k) ≤
          (∑ k ∈ Sᶜ, q k) * (hFQ : ℝ) :=
        mul_le_mul_of_nonneg_left hhF_le (Finset.sum_nonneg fun k _ => (hq k).le)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * (r : ℝ) ^ 2 by positivity)
      rw [hF_card]
      have h3 : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ Sᶜ, q k) * (hFQ : ℝ)) ≤
          (((j - S.card + 1 : ℕ) : ℝ) - 2 * ((n - S.card : ℕ) : ℝ) * (g : ℝ)) ^ 2 := by
        push_cast at hedge_sq ⊢; linarith
      exact h2.trans h3
    exact margin_sum_le_of_prod_sq_w3 (fun k _ => (hq k).le)
      (fun k _ => shiftedLeverage_nonneg q hq V u Sᶜ (cell.lam : ℝ) k) (by exact_mod_cast hr0) hdiff hprod_le
  refine ⟨⟨hlam0R, hlam1R⟩, hcoloop, ?_⟩
  intro H hHF hH_rk_ge hnot_skip2 hnot_skip3
  have hcr := matroidRank_compl_coloops V
  have hcompl_rk : matroidRank V Sᶜ = j - S.card + 1 := by dsimp only [S] at *; rw [hV_dim] at hcr; omega
  have hH_rk_le : matroidRank V H ≤ j - S.card + 1 := hcompl_rk ▸ matroidRank_mono V hHF
  rcases eq_or_lt_of_le hH_rk_le with hH_eq | hH_lt
  · rw [hH_eq]
    have hterm_nn : ∀ k ∈ Sᶜ, 0 ≤ 2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k) := by
      intro k _
      have hgR : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
      have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      positivity
    exact (Finset.sum_le_sum_of_subset_of_nonneg hHF fun k hk _ => hterm_nn k hk).trans hedge
  · by_cases hH_emp : H = ∅
    · simp [hH_emp]
    · have hH_ne : H.Nonempty := Finset.ne_empty_iff_nonempty.mp hH_emp
      have ht7 := subspace_proper_flat_card_le V hV_dim rfl hSj.le hHF rfl hH_lt
      have hF_card : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      set ρ := matroidRank V H
      have hdr_lt : ρ - 2 < j - S.card + 1 - 2 := by omega
      have hdk_lt : H.card - 1 < min (n - S.card - 1) (n + (2 + (ρ - 2)) - (j + 2)) := by
        have := hH_ne.card_pos; omega
      have hpair := hinter (ρ - 2) hdr_lt (H.card - 1) hdk_lt
      have hρ_eq : 2 + (ρ - 2) = ρ := by omega
      have hk_eq : H.card - 1 + 1 = H.card := Nat.sub_add_cancel hH_ne.card_pos
      have hcond : H.card + j + 2 ≤ n + ρ := by omega
      have hskip_false :
          ¬ ((((ρ == 2) = true ∧ s2Skip ≤ H.card) ∨ ((ρ == 3) = true ∧ s3Skip ≤ H.card))) := by
        rintro (⟨h2, hk⟩ | ⟨h3, hk⟩)
        · exact hnot_skip2 ⟨beq_iff_eq.mp h2, hk⟩
        · exact hnot_skip3 ⟨beq_iff_eq.mp h3, hk⟩
      rw [hρ_eq, hk_eq] at hpair
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hskip_false, ↓reduceIte, hcond] at hpair
      set WH : ℝ := ∑ i ∈ H, rppWQuartic (u i)
      set whMin : ℚ := max 0 (cell.wfLo - ((n - S.card - H.card : ℕ) : ℚ) / 2)
      set whMax : ℚ := min ((H.card : ℚ) / 2) cell.wfHi
      have hWH_eq : subsetWeight q u H = WH := hsubW_eq H
      have hWH_nn : 0 ≤ WH := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
      have hWH_ge_min : (whMin : ℝ) ≤ WH := by
        dsimp [whMin]; rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast]
        refine max_le hWH_nn ?_
        have hcompl_card : (Sᶜ \ H).card = n - S.card - H.card := by rw [Finset.card_sdiff_of_subset hHF, hF_card]
        have hdiff_le : subsetWeight q u (Sᶜ \ H) ≤ ((n - S.card - H.card : ℕ) : ℝ) / 2 := by
          rw [hsubW_eq]
          calc ∑ i ∈ Sᶜ \ H, rppWQuartic (u i)
              ≤ ∑ _i ∈ Sᶜ \ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
            _ = ((n - S.card - H.card : ℕ) : ℝ) / 2 := by simp [hcompl_card, div_eq_mul_inv]
        have hsplit : subsetWeight q u H + subsetWeight q u (Sᶜ \ H) = subsetWeight q u Sᶜ := by
          unfold subsetWeight; rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hHF]
        push_cast; linarith [hWF_lo, hWH_eq]
      have hWH_le_max : WH ≤ (whMax : ℝ) := by
        dsimp [whMax]; rw [Rat.cast_min, Rat.cast_div, Rat.cast_natCast]
        refine le_min ?_ (hWH_eq ▸ (subsetWeight_mono hq u hHF).trans hWF_hi)
        calc WH ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          _ = (H.card : ℝ) / ((2 : ℚ) : ℝ) := by norm_num
      have hmin_le_max : whMin ≤ whMax := by exact_mod_cast (hWH_ge_min.trans hWH_le_max)
      have hnot_lt : ¬ whMax < whMin := not_lt.mpr hmin_le_max
      change (if whMax < whMin then true else _) = true at hpair
      simp only [hnot_lt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpair
      rcases hpair with ⟨hg_q, hquad_pair⟩
      set cSlope : ℚ := (1 - (1 - cell.lam) ^ 2) / cell.wfHi + (1 - cell.lam) ^ 2 / W_hi
      have h1ml2_le1 : (1 - cell.lam) ^ 2 ≤ 1 := by nlinarith
      have hcSlope_nn : (0 : ℚ) ≤ cSlope :=
        add_nonneg (div_nonneg (sub_nonneg.mpr h1ml2_le1) hwfHi_pos.le) (div_nonneg (sq_nonneg _) hWhi_pos.le)
      have hh_sub : ∑ k ∈ H, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k ≤ (ρ : ℝ) - (cSlope : ℝ) * WH := by
        have h32 := (sum_shiftedLeverage_subset_le q hq V huV S hS_col hWF_pos hWS_pos hV_dim hSj.le (cell.lam : ℝ) hHF).2
        have hmin_le : min ((ρ : ℝ) - subsetWeight q u H / subsetWeight q u Sᶜ) ((j - S.card : ℕ) : ℝ) ≤
            (ρ : ℝ) - subsetWeight q u H / subsetWeight q u Sᶜ := min_le_left _ _
        have hrew : ((ρ : ℝ) - WH / subsetWeight q u Sᶜ) +
            (1 - (cell.lam : ℝ)) ^ 2 * (WH / subsetWeight q u Sᶜ) * (1 - subsetWeight q u Sᶜ / wNormSq q u) =
            (ρ : ℝ) - ((1 - (1 - (cell.lam : ℝ)) ^ 2) / subsetWeight q u Sᶜ +
              (1 - (cell.lam : ℝ)) ^ 2 / wNormSq q u) * WH := by
          field_simp [hWF_pos.ne', hW_pos.ne']; ring
        have hc_le : (cSlope : ℝ) ≤ (1 - (1 - (cell.lam : ℝ)) ^ 2) / subsetWeight q u Sᶜ +
            (1 - (cell.lam : ℝ)) ^ 2 / wNormSq q u := by
          dsimp [cSlope]; push_cast
          have h1 : (1 - (1 - (cell.lam : ℝ)) ^ 2) / (cell.wfHi : ℝ) ≤
              (1 - (1 - (cell.lam : ℝ)) ^ 2) / subsetWeight q u Sᶜ :=
            div_le_div_of_nonneg_left (by nlinarith) hWF_pos hWF_hi
          have h2 : (1 - (cell.lam : ℝ)) ^ 2 / (W_hi : ℝ) ≤ (1 - (cell.lam : ℝ)) ^ 2 / wNormSq q u :=
            div_le_div_of_nonneg_left (sq_nonneg _) hW_pos hW_hi
          linarith
        have hmul := mul_le_mul_of_nonneg_right hc_le hWH_nn
        rw [hWH_eq] at hmin_le h32
        linarith
      have hdiff : 0 ≤ (ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ) := by
        have h : 2 * (H.card : ℝ) * (g : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hg_q
        linarith
      have hrhs_nn : (0 : ℚ) ≤ ((ρ : ℚ) - 2 * (H.card : ℚ) * g) ^ 2 := sq_nonneg _
      have hquad_ok : 4 * (r : ℝ) ^ 2 * ((∑ i ∈ H, q i) * ((ρ : ℝ) - (cSlope : ℝ) * WH)) ≤
          ((ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ)) ^ 2 := by
        have hcast_rhs : ((((ρ : ℚ) - 2 * (H.card : ℚ) * g) ^ 2 : ℚ) : ℝ) =
            ((ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ)) ^ 2 := by push_cast; rfl
        rw [← hcast_rhs]
        cases caseA with
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at hquad_pair
          simpa [q, WH] using checkTangQuadPairQ_sound_w3 hu hk₀ (fun h => by cases h) hcSlope_nn hrhs_nn
            hWH_ge_min hWH_le_max hquad_pair
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hquad_pair
          by_cases hk0H : k₀ ∈ H
          · have hWH_ge_half : ((max whMin (1 / 2) : ℚ) : ℝ) ≤ WH := by
              rw [Rat.cast_max]; refine max_le hWH_ge_min ?_
              have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0H
              rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
            simpa [q, WH] using checkTangQuadPairQ_sound_w3 hu hk₀ (fun _ => hk0H) hcSlope_nn hrhs_nn
              hWH_ge_half hWH_le_max hquad_pair.2
          · have hWH_le_sub : WH ≤ ((min whMax (cell.wfHi - 1 / 2) : ℚ) : ℝ) := by
              rw [Rat.cast_min]; refine le_min hWH_le_max ?_
              have hk0F : k₀ ∈ Sᶜ := hcaseA.mpr rfl
              have hsub : insert k₀ H ⊆ Sᶜ := Finset.insert_subset_iff.mpr ⟨hk0F, hHF⟩
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
              rw [Finset.sum_insert hk0H, hk₀, rppWQuartic_one] at hle
              have hWF_hi' : ∑ i ∈ Sᶜ, rppWQuartic (u i) ≤ (cell.wfHi : ℝ) := hsubW_eq Sᶜ ▸ hWF_hi
              push_cast; linarith
            simpa [q, WH] using checkTangQuadPairQ_sound_w3 hu hk₀ (fun h => by cases h) hcSlope_nn hrhs_nn
              hWH_ge_min hWH_le_sub hquad_pair.1
      have hprod_le : 4 * (r : ℝ) ^ 2 * ((∑ k ∈ H, q k) * (∑ k ∈ H, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
          ((ρ : ℝ) - 2 * (H.card : ℝ) * (g : ℝ)) ^ 2 := by
        have h1 : (∑ k ∈ H, q k) * (∑ k ∈ H, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k) ≤
            (∑ k ∈ H, q k) * ((ρ : ℝ) - (cSlope : ℝ) * WH) :=
          mul_le_mul_of_nonneg_left hh_sub (Finset.sum_nonneg fun k _ => (hq k).le)
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hquad_ok
      exact margin_sum_le_of_prod_sq_w3 (fun k _ => (hq k).le)
        (fun k _ => shiftedLeverage_nonneg q hq V u Sᶜ (cell.lam : ℝ) k) (by exact_mod_cast hr0) hdiff hprod_le

/-- **Row-level Soundness of `checkColoopLambdaTangRowSkip3Q` (`checkColoopLambdaTangRowSkip3Q_sound`):**
Combines `checkCellsCoverQ` (Case A / Case B) with `checkColoopLambdaTangCellSkip3Q_sound` and
both `hno_big2` / `hno_big3` exclusions to directly yield the coloop-`λ` shift hypothesis needed by
`rpp_closure_of_coloopLambda_qC`. -/
theorem checkColoopLambdaTangRowSkip3Q_sound {n j s2Skip s3Skip : ℕ}
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    {g r W_lo W_hi wfFloor : ℚ}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic u)
    (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (hwf_fl : (wfFloor : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i))
    (hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < s2Skip)
    (hno_big3 : ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < s3Skip)
    {cellsA cellsB : List ColoopWfCell}
    (hchk : checkColoopLambdaTangRowSkip3Q n j (coloopSet V).card g r W_lo W_hi wfFloor s2Skip s3Skip
      cellsA cellsB = true) :
    let S := coloopSet V
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos (u i)
    ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      (∀ i ∈ S,
        (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ lam i) ≤ 1 / 2 - (g : ℝ)) ∧
      (∀ H : Finset (Fin n), H ⊆ Sᶜ → 2 ≤ matroidRank V H →
        ∑ k ∈ H, (2 * (g : ℝ) +
          2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ lam k)) ≤
            (matroidRank V H : ℝ)) := by
  intro S q hq
  unfold checkColoopLambdaTangRowSkip3Q at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hS1, hSj, hjn, hg0, hg2, hr0, hWlo_pos, hWlo_hi⟩, hcovA⟩, hallA⟩, hcovB⟩, hallB⟩
  have hWhi_pos : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
  have hWF_eq : subsetWeight q u Sᶜ = ∑ i ∈ Sᶜ, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_eq_tot : wNormSq q u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hF_card : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hWF_ge_W : (W_lo : ℝ) - (S.card : ℝ) / 2 ≤ ∑ i ∈ Sᶜ, rppWQuartic (u i) := by
    have hS_le_w : ∑ i ∈ S, rppWQuartic (u i) ≤ (S.card : ℝ) / 2 := by
      calc ∑ i ∈ S, rppWQuartic (u i)
          ≤ ∑ _i ∈ S, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (S.card : ℝ) / 2 := by simp [div_eq_mul_inv]
    have hsplit : ∑ i ∈ S, rppWQuartic (u i) + ∑ i ∈ Sᶜ, rppWQuartic (u i) = totalWQuartic u :=
      Finset.sum_add_sum_compl S (fun i => rppWQuartic (u i))
    linarith
  have hWF_le_kF : ∑ i ∈ Sᶜ, rppWQuartic (u i) ≤ ((n - S.card : ℕ) : ℝ) / 2 := by
    calc ∑ i ∈ Sᶜ, rppWQuartic (u i)
        ≤ ∑ _i ∈ Sᶜ, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      _ = ((n - S.card : ℕ) : ℝ) / 2 := by simp [hF_card, div_eq_mul_inv]
  by_cases hk0F : k₀ ∈ Sᶜ
  · have hWF_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ Sᶜ, rppWQuartic (u i) := by
      have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0F
      rw [hk₀, rppWQuartic_one] at h1; exact h1
    have hloA : ((max (max (1 / 2) wfFloor) (W_lo - (S.card : ℚ) / 2) : ℚ) : ℝ) ≤
        subsetWeight q u Sᶜ := by
      rw [hWF_eq, Rat.cast_max, Rat.cast_max]
      exact max_le (max_le (by push_cast; exact hWF_ge_half) hwf_fl) (by push_cast; exact hWF_ge_W)
    have hhiA : subsetWeight q u Sᶜ ≤ ((min (((n - S.card : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
      rw [hWF_eq, Rat.cast_min]; exact le_min (by push_cast; exact hWF_le_kF)
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
    rcases exists_cell_of_checkCellsCoverQ hcovA hloA hhiA with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
    have hres := checkColoopLambdaTangCellSkip3Q_sound hu hk₀ V huV hV_dim hS1 hSj hjn
      (caseA := true) ⟨fun _ => rfl, fun _ => hk0F⟩ hg0 hg2 hr0 hWhi_pos hc_lo hc_hi (hW_eq_tot.symm ▸ hW_hi)
      (hallA cell hcell_mem)
    refine ⟨(cell.lam : ℝ), hres.1, hres.2.1, fun H hHF hH2 => ?_⟩
    exact hres.2.2 H hHF hH2
      (fun h => by have := hno_big2 H hHF h.1; omega)
      (fun h => by have := hno_big3 H hHF h.1; omega)
  · have hWF_le_sub : subsetWeight q u Sᶜ ≤ (W_hi : ℝ) - 1 / 2 := by
      rw [hWF_eq]
      have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
      rw [hk₀, rppWQuartic_one] at h1
      have hsub : Sᶜ ⊆ Finset.univ.erase k₀ := fun i hi =>
        Finset.mem_erase.mpr ⟨fun h => hk0F (h ▸ hi), Finset.mem_univ i⟩
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
      unfold totalWQuartic at hW_hi; linarith
    have hloB : ((max (max 0 wfFloor) (W_lo - (S.card : ℚ) / 2) : ℚ) : ℝ) ≤
        subsetWeight q u Sᶜ := by
      rw [hWF_eq, Rat.cast_max, Rat.cast_max, Rat.cast_zero]
      exact max_le (max_le (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hwf_fl) (by push_cast; exact hWF_ge_W)
    have hhiB : subsetWeight q u Sᶜ ≤ ((min (((n - S.card : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
      rw [Rat.cast_min]; exact le_min (by rw [hWF_eq]; push_cast; exact hWF_le_kF) (by push_cast; exact hWF_le_sub)
    rcases exists_cell_of_checkCellsCoverQ hcovB hloB hhiB with ⟨cell, hcell_mem, hc_lo, hc_hi⟩
    have hres := checkColoopLambdaTangCellSkip3Q_sound hu hk₀ V huV hV_dim hS1 hSj hjn
      (caseA := false) ⟨fun h => (hk0F h).elim, fun h => by cases h⟩ hg0 hg2 hr0 hWhi_pos hc_lo hc_hi
      (hW_eq_tot.symm ▸ hW_hi) (hallB cell hcell_mem)
    refine ⟨(cell.lam : ℝ), hres.1, hres.2.1, fun H hHF hH2 => ?_⟩
    exact hres.2.2 H hHF hH2
      (fun h => by have := hno_big2 H hHF h.1; omega)
      (fun h => by have := hno_big3 H hHF h.1; omega)

end ColoopLambdaTangSkip3

/-! ## §4  Fast `decide +kernel` Unit Tests (Strict `s3Skip` Gain Verification) -/

section SmokeTestsW3

/-- Concrete `k = 19` (`n = 18`), `j = 8`, `W ∈ [1.28, 1.45]` test showing `s3Skip` strictly unlocks
higher `r_rad` on BOTH `s = 0` (`checkRppS0TangSkip3Q`) and `s = 1` (`checkColoopLambdaTangRowSkip3Q`):
at `r = 13/100`, `s2Skip = 8` without `s3Skip` FAILS on `ρ = 3, k_h ≥ 10`, while `s3Skip = 10` PASSES! -/
theorem smoke_n3w3_s3skip_strict_gain :
    checkRppS0TangSkipQ 18 8 (1 / 19) (13 / 100) (32 / 25) (29 / 20) 8 = false ∧
    checkRppS0TangSkip3Q 18 8 (1 / 19) (13 / 100) (32 / 25) (29 / 20) 8 10 = true ∧
    checkRppS0TangSkip3Q 18 8 (1 / 19) (13 / 100) (32 / 25) (29 / 20) 8 19 =
      checkRppS0TangSkipQ 18 8 (1 / 19) (13 / 100) (32 / 25) (29 / 20) 8 ∧
    checkColoopLambdaTangRowSkipQ 18 8 1 (1 / 19) (13 / 100) (32 / 25) (29 / 20) 0 8
      [⟨1 / 2, 29 / 20, 0⟩] [⟨0, 19 / 20, 0⟩] = false ∧
    checkColoopLambdaTangRowSkip3Q 18 8 1 (1 / 19) (13 / 100) (32 / 25) (29 / 20) 0 8 10
      [⟨1 / 2, 29 / 20, 0⟩] [⟨0, 19 / 20, 0⟩] = true := by
  decide +kernel

end SmokeTestsW3

end LonelyRunner.Rank3DeepShiftN3W3
