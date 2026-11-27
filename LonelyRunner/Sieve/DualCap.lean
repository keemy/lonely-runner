module

public import LonelyRunner.Sieve.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Dual-relation cap `t_d ≤ 1/3` (idea D)

Munim / Allikvere: the dual of `π_{vS⊥}(S·ℤⁿ)` is `{S⁻¹ h : h · v = 0}`. Distinct
positive speeds have no integer relation of squared length `≤ 2`, so
`Σ h_k² ≥ 3`. With `q_k ≥ 1` (e.g. `shapeQ`) one has `Σ q_k h_k² ≥ 3`, hence the
last Gram–Schmidt length satisfies `t_d = 1 / ‖dual‖² ≤ 1/3`.

This file lands that inequality. It does **not** splice the cap into
`prod_ge_of_prefix_and_ratio_le` or recertify `H₀` (`ProductBound` is claimed).
-/

namespace LonelyRunner

open scoped BigOperators
open Finset

/-- `1 + 2x − x² ≥ 1` on `[0, 1]` (same polynomial as `ProductBound.shapeQ`). -/
theorem dualShapeQ_ge_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 ≤ 1 + 2 * x - x ^ 2 := by
  nlinarith

/-- Distinct positive speeds admit no nonzero integer relation of squared length `≤ 2`. -/
theorem integer_relation_sq_ge_three {n : ℕ} {v : Fin n → ℕ}
    (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    {h : Fin n → ℤ}
    (hdot : ∑ i, h i * (v i : ℤ) = 0)
    (hne : ∃ i, h i ≠ 0) :
    3 ≤ ∑ i, h i * h i := by
  by_contra hlt
  have hsum2 : ∑ i, h i * h i ≤ 2 := by
    have : ¬ 3 ≤ ∑ i, h i * h i := hlt
    omega
  have hnn : ∀ i, 0 ≤ h i * h i := fun i => mul_self_nonneg (h i)
  have hterm_le : ∀ i, h i * h i ≤ 2 := fun i =>
    le_trans (single_le_sum (fun j _ => hnn j) (mem_univ i)) hsum2
  have h01 : ∀ i, h i = -1 ∨ h i = 0 ∨ h i = 1 := by
    intro i
    have hi := hterm_le i
    have hle : h i ≤ 1 := by
      by_contra hgt
      have : (2 : ℤ) ≤ h i := by omega
      nlinarith
    have hge : -1 ≤ h i := by
      by_contra hgt
      have : h i ≤ (-2 : ℤ) := by omega
      nlinarith
    omega
  have hsq1 : ∀ i, h i ≠ 0 → h i * h i = 1 := by
    intro i hi
    rcases h01 i with him | h0 | hip
    · simp [him]
    · exact (hi h0).elim
    · simp [hip]
  obtain ⟨i0, hi0⟩ := hne
  by_cases huniq : ∀ j : Fin n, j ≠ i0 → h j = 0
  · have hsumv : ∑ i, h i * (v i : ℤ) = h i0 * (v i0 : ℤ) :=
      sum_eq_single_of_mem i0 (mem_univ i0) fun j _ hj => by simp [huniq j hj]
    have hvpos : (0 : ℤ) < v i0 := Int.natCast_pos.mpr (hpos i0)
    have : h i0 * (v i0 : ℤ) = 0 := hsumv ▸ hdot
    rcases h01 i0 with him | h0 | hip
    · simp [him] at this
      linarith [hvpos]
    · exact hi0 h0
    · simp [hip] at this
      linarith [hvpos]
  · push Not at huniq
    obtain ⟨j0, hj0ne, hj0⟩ := huniq
    have hthird : ∀ k, k ≠ i0 → k ≠ j0 → h k = 0 := by
      intro k hki hkj
      by_contra hk
      have hmem : i0 ∉ ({j0, k} : Finset (Fin n)) := by
        simp [mem_insert, mem_singleton, hj0ne.symm, hki.symm]
      have hsum3 :
          ∑ x ∈ ({i0, j0, k} : Finset (Fin n)), h x * h x =
            h i0 * h i0 + h j0 * h j0 + h k * h k := by
        rw [sum_insert hmem, sum_pair hkj.symm, add_assoc]
      have hle :
          ∑ x ∈ ({i0, j0, k} : Finset (Fin n)), h x * h x ≤ ∑ x, h x * h x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hnn x
      have : (3 : ℤ) ≤ ∑ x, h x * h x := by
        have : (3 : ℤ) ≤ h i0 * h i0 + h j0 * h j0 + h k * h k := by
          linarith [hsq1 i0 hi0, hsq1 j0 hj0, hsq1 k hk]
        linarith
      omega
    have hsumv : ∑ i, h i * (v i : ℤ) = h i0 * (v i0 : ℤ) + h j0 * (v j0 : ℤ) := by
      have hsub : ({i0, j0} : Finset (Fin n)) ⊆ univ := subset_univ _
      have hvanish : ∀ i ∈ univ, i ∉ ({i0, j0} : Finset (Fin n)) →
          h i * (v i : ℤ) = 0 := by
        intro i _ hi
        have : i ≠ i0 ∧ i ≠ j0 := by simpa [mem_insert, mem_singleton] using hi
        simp [hthird i this.1 this.2]
      have hpair : ∑ i ∈ ({i0, j0} : Finset (Fin n)), h i * (v i : ℤ) =
          h i0 * (v i0 : ℤ) + h j0 * (v j0 : ℤ) :=
        sum_pair hj0ne.symm
      exact ((sum_subset hsub hvanish).symm).trans hpair
    have hrel : h i0 * (v i0 : ℤ) + h j0 * (v j0 : ℤ) = 0 := hsumv ▸ hdot
    have hv0 : (0 : ℤ) < v i0 := Int.natCast_pos.mpr (hpos i0)
    have hvj : (0 : ℤ) < v j0 := Int.natCast_pos.mpr (hpos j0)
    have hi0pm : h i0 = 1 ∨ h i0 = -1 := by
      rcases h01 i0 with him | h0 | hip
      · exact Or.inr him
      · exact (hi0 h0).elim
      · exact Or.inl hip
    have hj0pm : h j0 = 1 ∨ h j0 = -1 := by
      rcases h01 j0 with him | h0 | hip
      · exact Or.inr him
      · exact (hj0 h0).elim
      · exact Or.inl hip
    rcases hi0pm with hi1 | him <;> rcases hj0pm with hj1 | hjm
    · simp [hi1, hj1] at hrel
      linarith [hv0, hvj]
    · simp [hi1, hjm] at hrel
      have : v i0 = v j0 := by
        have : (v i0 : ℤ) = v j0 := by omega
        exact_mod_cast this
      exact hj0ne (hinj this.symm)
    · simp [him, hj1] at hrel
      have : v i0 = v j0 := by
        have : (v i0 : ℤ) = v j0 := by omega
        exact_mod_cast this
      exact hj0ne (hinj this.symm)
    · simp [him, hjm] at hrel
      linarith [hv0, hvj]

/-- Real form of `integer_relation_sq_ge_three`. -/
theorem integer_relation_normSq_ge_three {n : ℕ} {h : Fin n → ℤ}
    (hge : 3 ≤ ∑ i, h i * h i) :
    (3 : ℝ) ≤ ∑ i, (h i : ℝ) ^ 2 := by
  have hcast : ((∑ i, h i * h i : ℤ) : ℝ) = ∑ i, (h i : ℝ) ^ 2 := by
    simp [Int.cast_sum, sq]
  have : (3 : ℝ) ≤ ((∑ i, h i * h i : ℤ) : ℝ) := Int.cast_le.mpr hge
  linarith

/-- With diagonal weights `q_k ≥ 1` (e.g. `shapeQ`), a relation still has dual-norm² `≥ 3`. -/
theorem weighted_dual_sq_ge_three {n : ℕ} (q : Fin n → ℝ) (h : Fin n → ℤ)
    (hq : ∀ i, (1 : ℝ) ≤ q i)
    (hge : 3 ≤ ∑ i, h i * h i) :
    (3 : ℝ) ≤ ∑ i, q i * (h i : ℝ) ^ 2 := by
  have h1 : (3 : ℝ) ≤ ∑ i, (h i : ℝ) ^ 2 := integer_relation_normSq_ge_three hge
  have h2 : ∑ i, (h i : ℝ) ^ 2 ≤ ∑ i, q i * (h i : ℝ) ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    have : 0 ≤ (h i : ℝ) ^ 2 := sq_nonneg _
    nlinarith [hq i]
  linarith

/-- Last Gram–Schmidt length: `t_d = 1 / ‖S⁻¹ h‖² ≤ 1/3`. -/
theorem dual_td_le_one_third {n : ℕ} (q : Fin n → ℝ) (h : Fin n → ℤ)
    (hq : ∀ i, (1 : ℝ) ≤ q i)
    (hge : 3 ≤ ∑ i, h i * h i) :
    (∑ i, q i * (h i : ℝ) ^ 2)⁻¹ ≤ (1 / 3 : ℝ) := by
  have hs : (3 : ℝ) ≤ ∑ i, q i * (h i : ℝ) ^ 2 :=
    weighted_dual_sq_ge_three q h hq hge
  have hpos : (0 : ℝ) < ∑ i, q i * (h i : ℝ) ^ 2 :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hs
  have := (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 3)).mpr hs
  simpa [one_div] using this

end LonelyRunner
