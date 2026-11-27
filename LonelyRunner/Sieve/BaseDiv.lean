module

public import LonelyRunner.Sieve.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Base divisibility (Rosenfeld Lemma 4)

If an `n`-tuple of integer speeds fails the lonely-runner property, then every
`j ∈ {2, …, n+1}` divides some speed, hence `lcm(2, …, n+1)` divides the product.
-/

namespace LonelyRunner

open scoped BigOperators

/-- `lcm {2, …, n+1}`. Empty when `n = 0`, in which case the value is `1`. -/
def baseLcm (n : ℕ) : ℕ :=
  (Finset.Icc 2 (n + 1)).lcm id

/-- If `j` does not divide `v`, then `‖v / j‖ ≥ 1/j`. -/
theorem distToInt_div_of_not_dvd {v j : ℕ} (hj : 1 < j) (h : ¬ j ∣ v) :
    (1 : ℝ) / j ≤ distToInt ((v : ℝ) / j) := by
  have hj0 : 0 < j := by omega
  rw [distToInt_nat_div v j hj0]
  have hmod : v % j ≠ 0 := mt Nat.dvd_of_mod_eq_zero h
  have hpos : 1 ≤ v % j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hmod)
  have hpos' : 1 ≤ j - v % j := Nat.le_sub_of_add_le (by
    have : v % j < j := Nat.mod_lt v hj0
    omega)
  have hmin : 1 ≤ min (v % j) (j - v % j) := le_min hpos hpos'
  have hminR : (1 : ℝ) ≤ (min (v % j) (j - v % j) : ℕ) := by exact_mod_cast hmin
  have hjR : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right hminR hjR

/-- If no coordinate is divisible by `j ∈ {2, …, n+1}`, then `t = 1/j` is a lonely time. -/
theorem hasLR_of_not_dvd {n j : ℕ} (hj : 2 ≤ j) (hjle : j ≤ n + 1)
    {v : Fin n → ℕ} (h : ∀ i, ¬ j ∣ v i) : HasLR v := by
  have hj0 : 0 < j := by omega
  refine ⟨(1 : ℝ) / j, div_pos one_pos (Nat.cast_pos.mpr hj0), fun i => ?_⟩
  have hmul : (v i : ℝ) * (1 / j) = (v i : ℝ) / j := by
    field_simp
  rw [hmul]
  have hgap : (1 : ℝ) / (n + 1) ≤ 1 / j := by
    refine one_div_le_one_div_of_le (Nat.cast_pos.mpr hj0) ?_
    have : (j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hjle
    simpa [Nat.cast_add, Nat.cast_one] using this
  exact le_trans hgap (distToInt_div_of_not_dvd (by omega) (h i))

/-- **Rosenfeld Lemma 4 (local form).** A counterexample is divisible by every
`j ∈ {2, …, n+1}` in at least one coordinate. -/
theorem exists_dvd_of_not_hasLR {n : ℕ} {v : Fin n → ℕ} (h : ¬ HasLR v)
    {j : ℕ} (hj : 2 ≤ j) (hjle : j ≤ n + 1) : ∃ i, j ∣ v i := by
  by_contra hnone
  rw [not_exists] at hnone
  exact h (hasLR_of_not_dvd hj hjle hnone)

/-- **Rosenfeld Lemma 4.** -/
theorem baseLcm_dvd_speedProd_of_not_hasLR {n : ℕ} {v : Fin n → ℕ}
    (h : ¬ HasLR v) : baseLcm n ∣ speedProd v := by
  apply Finset.lcm_dvd
  intro j hj
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjle : j ≤ n + 1 := (Finset.mem_Icc.mp hj).2
  obtain ⟨i, hi⟩ := exists_dvd_of_not_hasLR h hj2 hjle
  exact dvd_speedProd hi

end LonelyRunner
