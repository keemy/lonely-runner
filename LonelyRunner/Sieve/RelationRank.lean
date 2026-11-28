module

public import LonelyRunner.Sieve.DualCap
public import LonelyRunner.Sieve.ProductBound
public import LonelyRunner.Sieve.ProductBoundExt
public import LonelyRunner.Sieve.ProductBoundExtHigh
public import LonelyRunner.Sieve.ZonotopeL4
public import LonelyRunner.Sieve.ZonotopeAssembly
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
# Relation-Rank Speed-Product Bounds (Tier A — Modular for Tier B)

This module formalizes unconditional relation-rank speed-product bounds for the
Lonely Runner Conjecture, using strictly standard axioms
`[propext, Classical.choice, Quot.sound]`, zero `sorry`, and zero `native_decide`.

## Modular Architecture (Tier A now, Tier B plug-in ready)
1. **Section 1 — Exact Discrete-Sum Riesz Product Inequality:**
   Proves `riesz_ternary_sum_lt_zero` and `riesz_odd_sub_even_gt_delta` via finite
   averaging over `t = k / N` (`N = (∑ v_i) + 1`, zero `MeasureTheory`), together
   with degree-6 Taylor lower bounds on `rieszDelta n`.
2. **Section 2 — General Dual-Sublattice Orthogonal Splitting + Cauchy–Binet `Q`-Coupling:**
   Proves `det_gram_weighted_le` (Cauchy–Binet) and `weighted_flag_bound_of_dual_sublattice`
   for ANY `r` linearly independent integer relations `h_0, …, h_{r-1} ∈ ℤ^n ∩ v^⊥`.
   *(Reused directly by Tier B Gram-determinant classifications later.)*
3. **Section 3 — Reduced Shape Factor `H_{0,r}` (`ellipsoid_bound_of_dual_sublattice`):**
   Uses `shapeQ(u_j) ≤ shapeQ(u_2)` on the `r - 2` dropped indices together with `K = 10`
   AM-GM + single-bracket unimodal `pair_u2` certificates for `k = 17, 18, 19`.
4. **Section 4 — Tier A `𝔽_2` Saturated Lattice + Even-Elimination + Schur Parity + `[3,3,3]` + DP:**
   Pure elementary combinatorics over the odd-only greedy basis of `O`, certified by
   pure-kernel `by decide`.
5. **Section 5 — Unconditional `k = 17, 18, 19` Speed-Product Bounds & Assemblers:**
   Tightened prime lists `primesSixteenRR` (`p ≤ 607`, drops `617, 613`),
   `primesSeventeenRR` (`p ≤ 701`, drops `719, 709`), and
   `primesEighteenRR` (`p ≤ 821`, drops `827, 823`) with ready-to-use `posInt_*_rr_of_primeDivs`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace LonelyRunner

open scoped BigOperators Matrix

/-! ### Section 1: Exact Discrete-Sum Riesz Product Inequality (Zero MeasureTheory) -/

section RieszProduct

/-- The finite set of all ternary vectors `{-1, 0, 1}^n`. -/
def ternaryBox (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ))

theorem mem_ternaryBox {n : ℕ} {h : Fin n → ℤ} :
    h ∈ ternaryBox n ↔ ∀ i : Fin n, h i = -1 ∨ h i = 0 ∨ h i = 1 := by
  simp [ternaryBox, Fintype.mem_piFinset]

/-- The `ℓ₁` weight (number of nonzero entries) of a vector `h : Fin n → ℤ`. -/
def l1Weight {n : ℕ} (h : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (h i).natAbs

/-- The finite set of ternary integer relations `T = {h ∈ {-1, 0, 1}^n : h · v = 0}`. -/
def ternaryRels {n : ℕ} (v : Fin n → ℕ) : Finset (Fin n → ℤ) :=
  (ternaryBox n).filter (fun h => ∑ i : Fin n, h i * (v i : ℤ) = 0)

theorem mem_ternaryRels {n : ℕ} {v : Fin n → ℕ} {h : Fin n → ℤ} :
    h ∈ ternaryRels v ↔
      (∀ i : Fin n, h i = -1 ∨ h i = 0 ∨ h i = 1) ∧ ∑ i : Fin n, h i * (v i : ℤ) = 0 := by
  simp [ternaryRels, mem_ternaryBox]

theorem l1Weight_eq_sum_sq {n : ℕ} {h : Fin n → ℤ} (hh : h ∈ ternaryBox n) :
    (l1Weight h : ℤ) = ∑ i : Fin n, h i * h i := by
  rw [l1Weight, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (mem_ternaryBox.mp hh) i with hi | hi | hi <;> simp [hi]

theorem l1Weight_eq_card_support {n : ℕ} {h : Fin n → ℤ} (hh : h ∈ ternaryBox n) :
    l1Weight h = (Finset.univ.filter (fun i : Fin n => h i ≠ 0)).card := by
  rw [l1Weight, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (mem_ternaryBox.mp hh) i with hi | hi | hi <;> simp [hi]

theorem l1Weight_neg {n : ℕ} (h : Fin n → ℤ) : l1Weight (-h) = l1Weight h := by
  simp [l1Weight]

theorem l1Weight_zero (n : ℕ) : l1Weight (0 : Fin n → ℤ) = 0 := by
  simp [l1Weight]

theorem l1Weight_eq_zero_iff {n : ℕ} {h : Fin n → ℤ} : l1Weight h = 0 ↔ h = 0 := by
  constructor
  · intro h0
    funext i
    have hi : (h i).natAbs = 0 :=
      (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
    exact Int.natAbs_eq_zero.mp hi
  · rintro rfl; exact l1Weight_zero n

theorem l1Weight_le_n {n : ℕ} {h : Fin n → ℤ} (hh : h ∈ ternaryBox n) :
    l1Weight h ≤ n := by
  rw [l1Weight_eq_card_support hh]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

theorem l1Weight_ge_three_of_ne_zero {n : ℕ} {v : Fin n → ℕ}
    (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    {h : Fin n → ℤ} (hh : h ∈ ternaryRels v) (hne : h ≠ 0) :
    3 ≤ l1Weight h := by
  obtain ⟨hbox, hdot⟩ := mem_ternaryRels.mp hh
  have hex : ∃ i, h i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hsq : 3 ≤ ∑ i, h i * h i := integer_relation_sq_ge_three hinj hpos hdot hex
  have heq := l1Weight_eq_sum_sq (mem_ternaryBox.mpr hbox)
  omega

/-- `ε_n = 1 - cos(2π / (n + 1))`. -/
noncomputable def rieszEps (n : ℕ) : ℝ :=
  1 - Real.cos (2 * Real.pi / ((n : ℝ) + 1))

/-- `δ_n = 1 / ε_n - (n + 1) / 2`. -/
noncomputable def rieszDelta (n : ℕ) : ℝ :=
  1 / rieszEps n - ((n : ℝ) + 1) / 2

theorem rieszEps_pos {n : ℕ} (hn : 2 ≤ n) : 0 < rieszEps n := by
  unfold rieszEps
  have h0 : 0 < 2 * Real.pi / ((n : ℝ) + 1) := by positivity
  have hlt : 2 * Real.pi / ((n : ℝ) + 1) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hcos : Real.cos (2 * Real.pi / ((n : ℝ) + 1)) < 1 := by
    have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt h0, le_of_lt hlt⟩ h0
    simpa [Real.cos_zero] using this
  linarith

theorem rieszEps_le_two (n : ℕ) : rieszEps n ≤ 2 := by
  unfold rieszEps
  linarith [Real.neg_one_le_cos (2 * Real.pi / ((n : ℝ) + 1))]

theorem cos_two_pi_eq_cos_distToInt (x : ℝ) :
    Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * distToInt x) := by
  have hfrac : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * Int.fract x) := by
    have hx : 2 * Real.pi * x = 2 * Real.pi * Int.fract x + (⌊x⌋ : ℤ) * (2 * Real.pi) := by
      have hff := Int.fract_add_floor x
      calc 2 * Real.pi * x = 2 * Real.pi * (Int.fract x + (⌊x⌋ : ℤ)) := by rw [hff]
        _ = 2 * Real.pi * Int.fract x + (⌊x⌋ : ℤ) * (2 * Real.pi) := by ring
    rw [hx, Real.cos_add_int_mul_two_pi]
  rw [hfrac]
  unfold distToInt
  by_cases h : Int.fract x ≤ 1 - Int.fract x
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h)]
    have h1 : 2 * Real.pi * (1 - Int.fract x) = -(2 * Real.pi * Int.fract x) + 2 * Real.pi := by ring
    rw [h1, Real.cos_add_two_pi, Real.cos_neg]

theorem one_sub_cos_lt_rieszEps {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hdist : distToInt x < 1 / ((n : ℝ) + 1)) :
    1 - Real.cos (2 * Real.pi * x) < rieszEps n := by
  rw [cos_two_pi_eq_cos_distToInt]
  unfold rieszEps
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : 0 ≤ 2 * Real.pi * distToInt x := mul_nonneg (by positivity) (distToInt_nonneg x)
  have hb : 2 * Real.pi / ((n : ℝ) + 1) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hlt : 2 * Real.pi * distToInt x < 2 * Real.pi / ((n : ℝ) + 1) := by
    have h1 := mul_lt_mul_of_pos_left hdist (by positivity : 0 < 2 * Real.pi)
    rw [mul_one_div] at h1
    exact h1
  have hcos := Real.strictAntiOn_cos ⟨ha, le_trans (le_of_lt hlt) hb⟩
    ⟨le_trans ha (le_of_lt hlt), hb⟩ hlt
  linarith

/-- Pointwise Riesz-product inequality at any time `t : ℝ`. -/
theorem riesz_pointwise_le {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℕ}
    (_hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v) (t : ℝ) :
    (2 / rieszEps n - 1) * (∏ j : Fin n, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) ≤
      ∑ i : Fin n, (1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
        (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) := by
  have hce_t : ∃ i : Fin n, distToInt ((v i : ℝ) * t) < 1 / ((n : ℝ) + 1) := by
    by_contra hall; push Not at hall
    apply hce
    exact exists_pos_time_of_exists (v := fun i => (v i : ℝ)) (by positivity) ⟨t, hall⟩
  obtain ⟨i0, hi0⟩ := hce_t
  have hc_nn : ∀ j : Fin n, 0 ≤ 1 - Real.cos (2 * Real.pi * (v j : ℝ) * t) := fun j => by
    linarith [Real.cos_le_one (2 * Real.pi * (v j : ℝ) * t)]
  have hp_nn : ∀ j : Fin n, 0 ≤ 1 + Real.cos (2 * Real.pi * (v j : ℝ) * t) := fun j => by
    linarith [Real.neg_one_le_cos (2 * Real.pi * (v j : ℝ) * t)]
  have hterm_nn : ∀ i : Fin n, 0 ≤ (1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
      ∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) := fun i =>
    mul_nonneg (hp_nn i) (Finset.prod_nonneg fun j _ => hc_nn j)
  have hci0 : 1 - Real.cos (2 * Real.pi * (v i0 : ℝ) * t) < rieszEps n := by
    have := one_sub_cos_lt_rieszEps hn hi0
    simpa [mul_assoc] using this
  have heps_pos : 0 < rieszEps n := rieszEps_pos hn
  have hfac : (2 / rieszEps n - 1) * (1 - Real.cos (2 * Real.pi * (v i0 : ℝ) * t)) ≤
      1 + Real.cos (2 * Real.pi * (v i0 : ℝ) * t) := by
    have hmul : (2 / rieszEps n) * (1 - Real.cos (2 * Real.pi * (v i0 : ℝ) * t)) < 2 := by
      have h1 := mul_lt_mul_of_pos_left hci0 (div_pos (by norm_num : (0 : ℝ) < 2) heps_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt heps_pos)] at h1
    linarith
  have hprod_split :
      (∏ j : Fin n, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) =
        (1 - Real.cos (2 * Real.pi * (v i0 : ℝ) * t)) *
          ∏ j ∈ Finset.univ.erase i0, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)).symm
  rw [hprod_split, ← mul_assoc]
  calc (2 / rieszEps n - 1) * (1 - Real.cos (2 * Real.pi * (v i0 : ℝ) * t)) *
        ∏ j ∈ Finset.univ.erase i0, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))
      ≤ (1 + Real.cos (2 * Real.pi * (v i0 : ℝ) * t)) *
          ∏ j ∈ Finset.univ.erase i0, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) :=
        mul_le_mul_of_nonneg_right hfac (Finset.prod_nonneg fun j _ => hc_nn j)
    _ ≤ ∑ i : Fin n, (1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
          ∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) :=
        Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i0)

/-- Strict pointwise Riesz inequality whenever `1 - cos(2π v_j t) > 0` for all `j`. -/
theorem riesz_pointwise_lt {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℕ}
    (_hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v) (t : ℝ)
    (hpos_all : ∀ j : Fin n, 0 < 1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) :
    (2 / rieszEps n - 1) * (∏ j : Fin n, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) <
      ∑ i : Fin n, (1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
        (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) := by
  have hce_t : ∃ i : Fin n, distToInt ((v i : ℝ) * t) < 1 / ((n : ℝ) + 1) := by
    by_contra hall; push Not at hall
    apply hce
    exact exists_pos_time_of_exists (v := fun i => (v i : ℝ)) (by positivity) ⟨t, hall⟩
  obtain ⟨i0, hi0⟩ := hce_t
  have hp_nn : ∀ j : Fin n, 0 ≤ 1 + Real.cos (2 * Real.pi * (v j : ℝ) * t) := fun j => by
    linarith [Real.neg_one_le_cos (2 * Real.pi * (v j : ℝ) * t)]
  have hterm_nn : ∀ i : Fin n, 0 ≤ (1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
      ∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) := fun i =>
    mul_nonneg (hp_nn i) (Finset.prod_nonneg fun j _ => le_of_lt (hpos_all j))
  have hci0 : 1 - Real.cos (2 * Real.pi * (v i0 : ℝ) * t) < rieszEps n := by
    have := one_sub_cos_lt_rieszEps hn hi0
    simpa [mul_assoc] using this
  have heps_pos : 0 < rieszEps n := rieszEps_pos hn
  have hfac : (2 / rieszEps n - 1) * (1 - Real.cos (2 * Real.pi * (v i0 : ℝ) * t)) <
      1 + Real.cos (2 * Real.pi * (v i0 : ℝ) * t) := by
    have hmul : (2 / rieszEps n) * (1 - Real.cos (2 * Real.pi * (v i0 : ℝ) * t)) < 2 := by
      have h1 := mul_lt_mul_of_pos_left hci0 (div_pos (by norm_num : (0 : ℝ) < 2) heps_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt heps_pos)] at h1
    linarith
  have hprod_split :
      (∏ j : Fin n, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) =
        (1 - Real.cos (2 * Real.pi * (v i0 : ℝ) * t)) *
          ∏ j ∈ Finset.univ.erase i0, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)).symm
  rw [hprod_split, ← mul_assoc]
  calc (2 / rieszEps n - 1) * (1 - Real.cos (2 * Real.pi * (v i0 : ℝ) * t)) *
        ∏ j ∈ Finset.univ.erase i0, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))
      < (1 + Real.cos (2 * Real.pi * (v i0 : ℝ) * t)) *
          ∏ j ∈ Finset.univ.erase i0, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) :=
        mul_lt_mul_of_pos_right hfac (Finset.prod_pos fun j _ => hpos_all j)
    _ ≤ ∑ i : Fin n, (1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
          ∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) :=
        Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i0)

/-- Complex exponential expansion of `1 - cos(θ)`. -/
private theorem one_sub_cos_eq_sum_exp (θ : ℝ) :
    ((1 - Real.cos θ : ℝ) : ℂ) =
      ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
        ((-1 / 2 : ℂ) ^ a.natAbs) * Complex.exp ((a : ℂ) * ((θ : ℂ) * Complex.I)) := by
  have hcos : Complex.cos (θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
    rw [Complex.cos, neg_mul]
  have hset : ({-1, 0, 1} : Finset ℤ) = insert (-1 : ℤ) (insert (0 : ℤ) {(1 : ℤ)}) := rfl
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast
  rw [hcos]
  simp only [pow_one, pow_zero, one_mul, zero_mul, Complex.exp_zero, neg_mul]
  ring

/-- Complex exponential expansion of `1 + cos(θ)`. -/
private theorem one_add_cos_eq_sum_exp (θ : ℝ) :
    ((1 + Real.cos θ : ℝ) : ℂ) =
      ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
        ((1 / 2 : ℂ) ^ a.natAbs) * Complex.exp ((a : ℂ) * ((θ : ℂ) * Complex.I)) := by
  have hcos : Complex.cos (θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
    rw [Complex.cos, neg_mul]
  have hset : ({-1, 0, 1} : Finset ℤ) = insert (-1 : ℤ) (insert (0 : ℤ) {(1 : ℤ)}) := rfl
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast
  rw [hcos]
  simp only [pow_one, pow_zero, one_mul, zero_mul, Complex.exp_zero, neg_mul]
  ring

/-- Fourier expansion of `∏_j (1 - cos(2π v_j t))`. -/
private theorem prod_one_sub_cos_eq_sum {n : ℕ} (v : Fin n → ℕ) (t : ℝ) :
    ((∏ j : Fin n, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) : ℝ) : ℂ) =
      ∑ h ∈ ternaryBox n,
        ((-1 / 2 : ℂ) ^ l1Weight h) *
          Complex.exp (((∑ j : Fin n, h j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
  rw [Complex.ofReal_prod]
  simp_rw [one_sub_cos_eq_sum_exp]
  rw [Finset.prod_univ_sum]
  change (∑ h ∈ ternaryBox n, _) = _
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Complex.exp_sum]
  congr 1
  congr 1
  rw [Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- Fourier expansion of `(1 + cos(2π v_i t)) * ∏_{j ≠ i} (1 - cos(2π v_j t))`. -/
private theorem single_riesz_term_eq_sum {n : ℕ} (v : Fin n → ℕ) (t : ℝ) (i : Fin n) :
    (((1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
      (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) : ℂ) =
      ∑ h ∈ ternaryBox n,
        (if h i = 0 then (1 : ℂ) else (-1 : ℂ)) *
          ((-1 / 2 : ℂ) ^ l1Weight h) *
          Complex.exp (((∑ j : Fin n, h j * (v j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * t * Complex.I)) := by
  have hprod :
      ((1 + Real.cos (2 * Real.pi * (v i : ℝ) * t)) *
        (∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * t))) : ℝ) =
        ∏ j : Fin n, (if j = i then 1 + Real.cos (2 * Real.pi * (v j : ℝ) * t)
          else 1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  rw [hprod, Complex.ofReal_prod]
  have hfac : ∀ j : Fin n,
      (((if j = i then 1 + Real.cos (2 * Real.pi * (v j : ℝ) * t)
          else 1 - Real.cos (2 * Real.pi * (v j : ℝ) * t)) : ℝ) : ℂ) =
        ∑ a ∈ ({-1, 0, 1} : Finset ℤ),
          ((if j = i then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) ^ a.natAbs) *
            Complex.exp ((a : ℂ) * (((2 * Real.pi * (v j : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
    intro j; split_ifs
    · exact one_add_cos_eq_sum_exp _
    · exact one_sub_cos_eq_sum_exp _
  simp_rw [hfac]
  rw [Finset.prod_univ_sum]
  change (∑ h ∈ ternaryBox n, _) = _
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 1
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have herase : (∏ j ∈ Finset.univ.erase i,
        (if j = i then (1 / 2 : ℂ) else (-1 / 2 : ℂ)) ^ (h j).natAbs) =
        (-1 / 2 : ℂ) ^ (∑ j ∈ Finset.univ.erase i, (h j).natAbs) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [Finset.ne_of_mem_erase hj]
    rw [herase]
    have hw : l1Weight h = (h i).natAbs + ∑ j ∈ Finset.univ.erase i, (h j).natAbs := by
      unfold l1Weight
      exact (Finset.add_sum_erase Finset.univ (fun j => (h j).natAbs) (Finset.mem_univ i)).symm
    rw [hw, pow_add]
    rcases (mem_ternaryBox.mp hh) i with hi | hi | hi <;> simp [hi] <;> ring
  · congr 1
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring

/-- Triangle inequality for `Int.natAbs` over a `Finset`. -/
private theorem int_natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- Exact finite-grid Fourier orthogonality: for `|m| < N`,
`∑_{k : Fin N} exp(2π i m k / N) = if m = 0 then N else 0`. -/
private theorem sum_exp_grid {N : ℕ} (hN : 0 < N) (m : ℤ) (hm : m.natAbs < N) :
    (∑ k : Fin N, Complex.exp ((m : ℂ) * (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I))) =
      if m = 0 then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hterm : ∀ k : Fin N,
      Complex.exp ((m : ℂ) * (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) = ζ ^ (k : ℕ) := by
    intro k
    dsimp only [ζ]
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  by_cases hm0 : m = 0
  · subst hm0
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1]
  · simp only [hm0, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have hdiv : (m : ℂ) / (N : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc (2 * Real.pi * Complex.I) * ((m : ℂ) / (N : ℂ))
            = 2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
      have hmulC : (m : ℂ) = (q : ℂ) * (N : ℂ) := (div_eq_iff hN_ne).mp hdiv
      have hmulZ : m = q * (N : ℤ) := by exact_mod_cast hmulC
      have hdvd : N ∣ m.natAbs := by
        refine ⟨q.natAbs, ?_⟩
        rw [hmulZ, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
      have hpos_m : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
      exact not_lt_of_ge (Nat.le_of_dvd hpos_m hdvd) hm
    rw [geom_sum_eq hζ_ne]
    have hpow : ζ ^ N = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_natCast_mul]
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have hexp : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hpow, sub_self, zero_div]

/-- **Exact Discrete-Sum Riesz Product Inequality (Zero MeasureTheory):**
For any counterexample `v : Fin n → ℕ` (`n ≥ 2`, `0 < v i`, `¬ HasLR v`),
$$\sum_{h \in T} \bigl(\delta_n + \|h\|_1\bigr) \left(-\frac{1}{2}\right)^{\|h\|_1} < 0.$$ -/
theorem riesz_ternary_sum_lt_zero {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    ∑ h ∈ ternaryRels v, (rieszDelta n + (l1Weight h : ℝ)) * ((-1 / 2 : ℝ) ^ l1Weight h) < 0 := by
  let N : ℕ := (∑ i : Fin n, v i) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt_one : 1 < N := by
    have h0 : 0 < ∑ i : Fin n, v i :=
      Finset.sum_pos (fun i _ => hv_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    omega
  -- Define LHS(t) and RHS(t) on the grid t_k = k / N
  let gridT : Fin N → ℝ := fun k => ((k : ℕ) : ℝ) / (N : ℝ)
  let L : Fin N → ℝ := fun k =>
    (2 / rieszEps n - 1) * ∏ j : Fin n, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * gridT k))
  let R : Fin N → ℝ := fun k =>
    ∑ i : Fin n, (1 + Real.cos (2 * Real.pi * (v i : ℝ) * gridT k)) *
      ∏ j ∈ Finset.univ.erase i, (1 - Real.cos (2 * Real.pi * (v j : ℝ) * gridT k))
  -- Strict sum inequality on Fin N (strict at k = 1!)
  have hsum_lt : ∑ k : Fin N, L k < ∑ k : Fin N, R k := by
    refine Finset.sum_lt_sum (fun k _ => riesz_pointwise_le hn hv_pos hce (gridT k)) ?_
    refine ⟨⟨1, hN_gt_one⟩, Finset.mem_univ _, ?_⟩
    apply riesz_pointwise_lt hn hv_pos hce (gridT ⟨1, hN_gt_one⟩)
    intro j
    have hvj_lt : (v j : ℝ) < (N : ℝ) := by
      have hle : v j ≤ ∑ i : Fin n, v i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (v i)) (Finset.mem_univ j)
      have : v j < N := by omega
      exact_mod_cast this
    have hvj_pos : (0 : ℝ) < (v j : ℝ) := Nat.cast_pos.mpr (hv_pos j)
    have hθ_pos : 0 < 2 * Real.pi * (v j : ℝ) * gridT ⟨1, hN_gt_one⟩ := by
      dsimp only [gridT]; positivity
    have hθ_lt : 2 * Real.pi * (v j : ℝ) * gridT ⟨1, hN_gt_one⟩ < 2 * Real.pi := by
      dsimp only [gridT]
      have hdiv : (v j : ℝ) * ((1 : ℝ) / (N : ℝ)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]; exact hvj_lt
      nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (2 * Real.pi * (v j : ℝ) * gridT ⟨1, hN_gt_one⟩) < 1 := by
      by_cases hpi : 2 * Real.pi * (v j : ℝ) * gridT ⟨1, hN_gt_one⟩ ≤ Real.pi
      · have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
          ⟨le_of_lt hθ_pos, hpi⟩ hθ_pos
        simpa [Real.cos_zero] using this
      · push Not at hpi
        have h2 : 2 * Real.pi - 2 * Real.pi * (v j : ℝ) * gridT ⟨1, hN_gt_one⟩ ∈
            Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
        have h2pos : 0 < 2 * Real.pi - 2 * Real.pi * (v j : ℝ) * gridT ⟨1, hN_gt_one⟩ := by linarith
        have hcos_eq : Real.cos (2 * Real.pi * (v j : ℝ) * gridT ⟨1, hN_gt_one⟩) =
            Real.cos (2 * Real.pi - 2 * Real.pi * (v j : ℝ) * gridT ⟨1, hN_gt_one⟩) := by
          have : 2 * Real.pi - 2 * Real.pi * (v j : ℝ) * gridT ⟨1, hN_gt_one⟩ =
              -(2 * Real.pi * (v j : ℝ) * gridT ⟨1, hN_gt_one⟩) + 2 * Real.pi := by ring
          rw [this, Real.cos_add_two_pi, Real.cos_neg]
        rw [hcos_eq]
        have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos)) h2 h2pos
        simpa [Real.cos_zero] using this
    linarith
  -- Evaluate ∑_k (R k - L k) via Complex Fourier expansion!
  have hdiff_eval :
      ((∑ k : Fin N, (R k - L k) : ℝ) : ℂ) =
        (N : ℂ) * ∑ h ∈ ternaryRels v,
          ((-2 : ℂ) * ((rieszDelta n : ℂ) + (l1Weight h : ℂ))) * ((-1 / 2 : ℂ) ^ l1Weight h) := by
    rw [Complex.ofReal_sum]
    have hpt : ∀ k : Fin N, ((R k - L k : ℝ) : ℂ) =
        ∑ h ∈ ternaryBox n,
          (((-2 : ℂ) * ((rieszDelta n : ℂ) + (l1Weight h : ℂ))) * ((-1 / 2 : ℂ) ^ l1Weight h)) *
            Complex.exp (((∑ j : Fin n, h j * (v j : ℤ) : ℤ) : ℂ) *
              (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) := by
      intro k
      rw [Complex.ofReal_sub]
      dsimp only [R, L, gridT]
      rw [Complex.ofReal_sum, Complex.ofReal_mul]
      simp_rw [single_riesz_term_eq_sum]
      rw [prod_one_sub_cos_eq_sum, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h hh => ?_
      have hcnt : (∑ i : Fin n, (if h i = 0 then (1 : ℂ) else (-1 : ℂ))) =
          (n : ℂ) - 2 * (l1Weight h : ℂ) := by
        have h1 : ∀ i : Fin n,
            (if h i = 0 then (1 : ℂ) else (-1 : ℂ)) = (1 : ℂ) - 2 * ((h i).natAbs : ℂ) := by
          intro i
          rcases (mem_ternaryBox.mp hh) i with hi | hi | hi <;> simp [hi] <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Nat.cast_sum]
        rfl
      have hcast_div : (((((k : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ) = (((k : ℕ) : ℝ) : ℂ) / ((N : ℝ) : ℂ) := by
        push_cast; rfl
      have hsum_i :
          (∑ i : Fin n, (if h i = 0 then (1 : ℂ) else (-1 : ℂ)) * ((-1 / 2 : ℂ) ^ l1Weight h) *
            Complex.exp (((∑ j : Fin n, h j * (v j : ℤ) : ℤ) : ℂ) *
              (2 * Real.pi * (((((k : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I))) =
          ((n : ℂ) - 2 * (l1Weight h : ℂ)) * ((-1 / 2 : ℂ) ^ l1Weight h) *
            Complex.exp (((∑ j : Fin n, h j * (v j : ℤ) : ℤ) : ℂ) *
              (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hcnt, hcast_div]
        congr 2; ring
      rw [hsum_i, hcast_div]
      have hexp_eq :
          (2 * (Real.pi : ℂ) * ((((k : ℕ) : ℝ) : ℂ) / ((N : ℝ) : ℂ)) * Complex.I) =
          (2 * (Real.pi : ℂ) * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I) := by ring
      rw [hexp_eq]
      have hcoeff : ((n : ℂ) - 2 * (l1Weight h : ℂ)) - (((2 / rieszEps n - 1 : ℝ) : ℂ)) =
          (-2 : ℂ) * ((rieszDelta n : ℂ) + (l1Weight h : ℂ)) := by
        unfold rieszDelta
        push_cast
        ring
      calc ((n : ℂ) - 2 * (l1Weight h : ℂ)) * (-1 / 2 : ℂ) ^ l1Weight h *
              Complex.exp (((∑ j : Fin n, h j * (v j : ℤ) : ℤ) : ℂ) *
                (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) -
            (((2 / rieszEps n - 1 : ℝ) : ℂ)) *
              ((-1 / 2 : ℂ) ^ l1Weight h *
                Complex.exp (((∑ j : Fin n, h j * (v j : ℤ) : ℤ) : ℂ) *
                  (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)))
          = (((n : ℂ) - 2 * (l1Weight h : ℂ)) - (((2 / rieszEps n - 1 : ℝ) : ℂ))) *
              (-1 / 2 : ℂ) ^ l1Weight h *
              Complex.exp (((∑ j : Fin n, h j * (v j : ℤ) : ℤ) : ℂ) *
                (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I)) := by ring
        _ = _ := by rw [hcoeff]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hinner : ∀ h ∈ ternaryBox n,
        (∑ k : Fin N,
          ((-2 : ℂ) * ((rieszDelta n : ℂ) + (l1Weight h : ℂ)) * (-1 / 2 : ℂ) ^ l1Weight h) *
            Complex.exp (((∑ j : Fin n, h j * (v j : ℤ) : ℤ) : ℂ) *
              (2 * Real.pi * ((k : ℕ) : ℝ) / (N : ℝ) * Complex.I))) =
        if ∑ j : Fin n, h j * (v j : ℤ) = 0 then
          (N : ℂ) * ((-2 : ℂ) * ((rieszDelta n : ℂ) + (l1Weight h : ℂ)) * (-1 / 2 : ℂ) ^ l1Weight h)
        else 0 := by
      intro h hh
      rw [← Finset.mul_sum]
      have hm_lt : (∑ j : Fin n, h j * (v j : ℤ)).natAbs < N := by
        have hle : (∑ j : Fin n, h j * (v j : ℤ)).natAbs ≤ ∑ j : Fin n, v j := by
          calc (∑ j : Fin n, h j * (v j : ℤ)).natAbs
              ≤ ∑ j : Fin n, (h j * (v j : ℤ)).natAbs := int_natAbs_sum_le _ _
            _ = ∑ j : Fin n, (h j).natAbs * v j := by
                refine Finset.sum_congr rfl fun j _ => by rw [Int.natAbs_mul, Int.natAbs_natCast]
            _ ≤ ∑ j : Fin n, v j := by
                refine Finset.sum_le_sum fun j _ => ?_
                rcases (mem_ternaryBox.mp hh) j with hi | hi | hi <;> simp [hi]
        omega
      rw [sum_exp_grid hN_pos _ hm_lt]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum]
    rfl
  -- Take real part and finish!
  have hreal_eq :
      ∑ k : Fin N, (R k - L k) =
        (N : ℝ) * (-2 : ℝ) *
          ∑ h ∈ ternaryRels v, (rieszDelta n + (l1Weight h : ℝ)) * ((-1 / 2 : ℝ) ^ l1Weight h) := by
    have hre := congrArg Complex.re hdiff_eval
    simp only [Complex.ofReal_re] at hre
    have hrhs : ((N : ℂ) * ∑ h ∈ ternaryRels v,
        ((-2 : ℂ) * ((rieszDelta n : ℂ) + (l1Weight h : ℂ))) * ((-1 / 2 : ℂ) ^ l1Weight h)) =
        (((N : ℝ) * (-2 : ℝ) *
          ∑ h ∈ ternaryRels v, (rieszDelta n + (l1Weight h : ℝ)) * ((-1 / 2 : ℝ) ^ l1Weight h) : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => by ring
    rw [hrhs, Complex.ofReal_re] at hre
    exact hre
  have hdiff_pos : 0 < ∑ k : Fin N, (R k - L k) := by
    rw [Finset.sum_sub_distrib]; linarith
  rw [hreal_eq] at hdiff_pos
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  nlinarith

/-- Odd/even split form of `riesz_ternary_sum_lt_zero`:
$$\sum_{h \in O} \frac{\delta_n + \|h\|_1}{2^{\|h\|_1}} -
  \sum_{h \in E} \frac{\delta_n + \|h\|_1}{2^{\|h\|_1}} > \delta_n,$$
where `O = {h ∈ T : Odd ‖h‖₁}` and `E = {h ∈ T : h ≠ 0 ∧ Even ‖h‖₁}`.
(Every `{h, -h}` pair contributes `2 * (δ + w) / 2^w = (δ + w) / 2^{w - 1}`.) -/
theorem riesz_odd_sub_even_gt_delta {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    rieszDelta n <
      (∑ h ∈ (ternaryRels v).filter (fun h => Odd (l1Weight h)),
          (rieszDelta n + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h) -
      (∑ h ∈ (ternaryRels v).filter (fun h => h ≠ 0 ∧ Even (l1Weight h)),
          (rieszDelta n + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h) := by
  have hlt := riesz_ternary_sum_lt_zero hn hv_pos hce
  have h0_mem : (0 : Fin n → ℤ) ∈ ternaryRels v := by
    rw [mem_ternaryRels]; exact ⟨fun _ => Or.inr (Or.inl rfl), by simp⟩
  rw [← Finset.add_sum_erase _ _ h0_mem] at hlt
  have h0_val : (rieszDelta n + (l1Weight (0 : Fin n → ℤ) : ℝ)) *
      ((-1 / 2 : ℝ) ^ l1Weight (0 : Fin n → ℤ)) = rieszDelta n := by
    simp [l1Weight_zero]
  rw [h0_val] at hlt
  let Tnz := (ternaryRels v).erase 0
  have hpart :
      ∑ h ∈ Tnz, (rieszDelta n + (l1Weight h : ℝ)) * ((-1 / 2 : ℝ) ^ l1Weight h) =
        (∑ h ∈ Tnz.filter (fun h => Even (l1Weight h)),
            (rieszDelta n + (l1Weight h : ℝ)) * ((-1 / 2 : ℝ) ^ l1Weight h)) +
        (∑ h ∈ Tnz.filter (fun h => ¬ Even (l1Weight h)),
            (rieszDelta n + (l1Weight h : ℝ)) * ((-1 / 2 : ℝ) ^ l1Weight h)) :=
    (Finset.sum_filter_add_sum_filter_not Tnz (fun h => Even (l1Weight h)) _).symm
  rw [hpart] at hlt
  have heven_set : Tnz.filter (fun h => Even (l1Weight h)) =
      (ternaryRels v).filter (fun h => h ≠ 0 ∧ Even (l1Weight h)) := by
    ext h; simp [Tnz, and_left_comm, and_comm]
  have hodd_set : Tnz.filter (fun h => ¬ Even (l1Weight h)) =
      (ternaryRels v).filter (fun h => Odd (l1Weight h)) := by
    ext h
    simp only [Tnz, Finset.mem_filter, Finset.mem_erase, Nat.not_even_iff_odd]
    constructor
    · rintro ⟨⟨_, hm⟩, ho⟩; exact ⟨hm, ho⟩
    · rintro ⟨hm, ho⟩
      refine ⟨⟨?_, hm⟩, ho⟩
      rintro rfl
      rw [l1Weight_zero] at ho
      exact Nat.not_odd_zero ho
  rw [heven_set, hodd_set] at hlt
  have heven_eq :
      ∑ h ∈ (ternaryRels v).filter (fun h => h ≠ 0 ∧ Even (l1Weight h)),
        (rieszDelta n + (l1Weight h : ℝ)) * ((-1 / 2 : ℝ) ^ l1Weight h) =
      ∑ h ∈ (ternaryRels v).filter (fun h => h ≠ 0 ∧ Even (l1Weight h)),
        (rieszDelta n + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h := by
    refine Finset.sum_congr rfl fun h hh => ?_
    have hev : Even (l1Weight h) := (Finset.mem_filter.mp hh).2.2
    rw [show (-1 / 2 : ℝ) = (-1 : ℝ) * (2 : ℝ)⁻¹ by ring, mul_pow, hev.neg_one_pow, one_mul,
      inv_pow, div_eq_mul_inv]
  have hodd_eq :
      ∑ h ∈ (ternaryRels v).filter (fun h => Odd (l1Weight h)),
        (rieszDelta n + (l1Weight h : ℝ)) * ((-1 / 2 : ℝ) ^ l1Weight h) =
      -(∑ h ∈ (ternaryRels v).filter (fun h => Odd (l1Weight h)),
        (rieszDelta n + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hod : Odd (l1Weight h) := (Finset.mem_filter.mp hh).2
    rw [show (-1 / 2 : ℝ) = (-1 : ℝ) * (2 : ℝ)⁻¹ by ring, mul_pow, hod.neg_one_pow,
      inv_pow, div_eq_mul_inv]
    ring
  rw [heven_eq, hodd_eq] at hlt
  linarith

/-- Helper: if `f 0 = 0` and `f' ≥ 0` on `[0, ∞)`, then `f t ≥ 0` for all `t ≥ 0`. -/
private theorem nonneg_of_deriv_nonneg_Ici {f f' : ℝ → ℝ}
    (hd : ∀ u, HasDerivAt f (f' u) u) (hnn : ∀ u, 0 ≤ u → 0 ≤ f' u) (h0 : f 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Ici] at hu
        rw [(hd u).deriv]
        exact hnn u (le_of_lt hu))
  have hle := hm (Set.self_mem_Ici (a := (0 : ℝ))) ht ht
  linarith

/-- Degree-6 Taylor lower bound `1 - x²/2 + x⁴/24 - x⁶/720 ≤ cos x` for `x ≥ 0`. -/
theorem taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht =>
    nonneg_of_deriv_nonneg_Ici
      (f := fun u => u - Real.sin u) (f' := fun u => 1 - Real.cos u)
      (fun u => (hasDerivAt_id u).sub (Real.hasDerivAt_sin u))
      (fun u _ => by linarith [Real.cos_le_one u]) (by simp) ht
  have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht =>
    nonneg_of_deriv_nonneg_Ici
      (f := fun u => Real.cos u - (1 - u ^ 2 / 2)) (f' := fun u => u - Real.sin u)
      (fun u => by
        have h := (Real.hasDerivAt_cos u).sub ((hasDerivAt_const u (1 : ℝ)).sub
          ((hasDerivAt_pow 2 u).div_const 2))
        convert h using 1; norm_num; ring)
      h1 (by simp) ht
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht =>
    nonneg_of_deriv_nonneg_Ici
      (f := fun u => Real.sin u - (u - u ^ 3 / 6)) (f' := fun u => Real.cos u - (1 - u ^ 2 / 2))
      (fun u => by
        have h : HasDerivAt (fun z => Real.sin z - (z - z ^ 3 / 6))
            (Real.cos u - (1 - (3 : ℕ) * u ^ (3 - 1) / 6)) u :=
          (Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6))
        convert h using 1; norm_num; ring)
      h2 (by simp) ht
  have h4 : ∀ t, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht =>
    nonneg_of_deriv_nonneg_Ici
      (f := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
      (f' := fun u => Real.sin u - (u - u ^ 3 / 6))
      (fun u => by
        have h : HasDerivAt (fun z => (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z)
            ((0 - (2 : ℕ) * u ^ (2 - 1) / 2 + (4 : ℕ) * u ^ (4 - 1) / 24) - (-Real.sin u)) u :=
          (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
            ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u)
        convert h using 1; norm_num; ring)
      h3 (by simp) ht
  have h5 : ∀ t, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht =>
    nonneg_of_deriv_nonneg_Ici
      (f := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
      (f' := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
      (fun u => by
        have h : HasDerivAt (fun z => (z - z ^ 3 / 6 + z ^ 5 / 120) - Real.sin z)
            ((1 - (3 : ℕ) * u ^ (3 - 1) / 6 + (5 : ℕ) * u ^ (5 - 1) / 120) - Real.cos u) u :=
          (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
            ((hasDerivAt_pow 5 u).div_const 120)).sub (Real.hasDerivAt_sin u)
        convert h using 1; norm_num; ring)
      h4 (by simp) ht
  have h6 : 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    nonneg_of_deriv_nonneg_Ici
      (f := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
      (f' := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
      (fun u => by
        have h : HasDerivAt (fun z => Real.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720))
            ((-Real.sin u) - (0 - (2 : ℕ) * u ^ (2 - 1) / 2 + (4 : ℕ) * u ^ (4 - 1) / 24 -
              (6 : ℕ) * u ^ (6 - 1) / 720)) u :=
          (Real.hasDerivAt_cos u).sub
            ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
              ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 6 u).div_const 720))
        convert h using 1; norm_num; ring)
      h5 (by simp) hx
  linarith

/-- Helper: rational lower bound on `rieszDelta n` from `x = 2π/(n+1) ≤ x_hi`. -/
theorem rieszDelta_ge_of_hi {n : ℕ} (hn : 2 ≤ n) {x_hi d_lo : ℚ}
    (hx_pos : (0 : ℝ) < (x_hi : ℝ))
    (hx_le : 2 * Real.pi / ((n : ℝ) + 1) ≤ (x_hi : ℝ))
    (hx_lt1 : (x_hi : ℝ) ≤ 1)
    (hcheck : (d_lo + ((n : ℚ) + 1) / 2) * (x_hi ^ 2 / 2 - x_hi ^ 4 / 24 + x_hi ^ 6 / 720) ≤ 1)
    (hden_pos : (0 : ℚ) < x_hi ^ 2 / 2 - x_hi ^ 4 / 24 + x_hi ^ 6 / 720) :
    (d_lo : ℝ) ≤ rieszDelta n := by
  let x : ℝ := 2 * Real.pi / ((n : ℝ) + 1)
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have htay : rieszEps n ≤ x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 := by
    unfold rieszEps
    have := taylor6_le_cos hx0
    linarith
  have hg_mono : x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 ≤
      (x_hi : ℝ) ^ 2 / 2 - (x_hi : ℝ) ^ 4 / 24 + (x_hi : ℝ) ^ 6 / 720 := by
    have hm : MonotoneOn (fun t : ℝ => t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720) (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => by fun_prop)
        (fun t _ => by fun_prop)
        (fun t ht => by
          rw [interior_Icc] at ht
          have ht0 : 0 ≤ t := le_of_lt ht.1
          have ht1 : t ≤ 1 := le_of_lt ht.2
          have hd : HasDerivAt (fun u : ℝ => u ^ 2 / 2 - u ^ 4 / 24 + u ^ 6 / 720)
              (t * (1 - t ^ 2 / 6 + t ^ 4 / 120)) t := by
            have := (((hasDerivAt_pow 2 t).div_const 2).sub
              ((hasDerivAt_pow 4 t).div_const 24)).add ((hasDerivAt_pow 6 t).div_const 720)
            convert this using 1; norm_num; ring
          rw [hd.deriv]
          have hsq : t ^ 2 ≤ 1 := by nlinarith
          have h4 : 0 ≤ t ^ 4 := by positivity
          nlinarith)
    exact hm ⟨hx0, le_trans hx_le hx_lt1⟩ ⟨le_of_lt hx_pos, hx_lt1⟩ hx_le
  have heps_le : rieszEps n ≤ (x_hi : ℝ) ^ 2 / 2 - (x_hi : ℝ) ^ 4 / 24 + (x_hi : ℝ) ^ 6 / 720 :=
    le_trans htay hg_mono
  have heps_pos : 0 < rieszEps n := rieszEps_pos hn
  have hdenR_pos : (0 : ℝ) < (x_hi : ℝ) ^ 2 / 2 - (x_hi : ℝ) ^ 4 / 24 + (x_hi : ℝ) ^ 6 / 720 := by
    exact_mod_cast hden_pos
  have hcheckR : ((d_lo : ℝ) + ((n : ℝ) + 1) / 2) *
      ((x_hi : ℝ) ^ 2 / 2 - (x_hi : ℝ) ^ 4 / 24 + (x_hi : ℝ) ^ 6 / 720) ≤ 1 := by
    have h := Rat.cast_le (K := ℝ).mpr hcheck
    simpa [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow] using h
  have hinv : 1 / ((x_hi : ℝ) ^ 2 / 2 - (x_hi : ℝ) ^ 4 / 24 + (x_hi : ℝ) ^ 6 / 720) ≤
      1 / rieszEps n :=
    one_div_le_one_div_of_le heps_pos heps_le
  have h1 : (d_lo : ℝ) + ((n : ℝ) + 1) / 2 ≤
      1 / ((x_hi : ℝ) ^ 2 / 2 - (x_hi : ℝ) ^ 4 / 24 + (x_hi : ℝ) ^ 6 / 720) := by
    rw [le_div_iff₀ hdenR_pos]; linarith
  unfold rieszDelta
  linarith

theorem rieszDelta_sixteen_ge : (((6308 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 16 := by
  refine rieszDelta_ge_of_hi (n := 16) (x_hi := 6283186 / 17000000) (d_lo := 6308 / 1000) (by omega)
    (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
  have hpi := Real.pi_lt_d6
  push_cast; linarith

theorem rieszDelta_seventeen_ge : (((7581 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 17 := by
  refine rieszDelta_ge_of_hi (n := 17) (x_hi := 6283186 / 18000000) (d_lo := 7581 / 1000) (by omega)
    (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
  have hpi := Real.pi_lt_d6
  push_cast; linarith

theorem rieszDelta_eighteen_ge : (((8956 / 1000 : ℚ)) : ℝ) ≤ rieszDelta 18 := by
  refine rieszDelta_ge_of_hi (n := 18) (x_hi := 6283186 / 19000000) (d_lo := 8956 / 1000) (by omega)
    (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
  have hpi := Real.pi_lt_d6
  push_cast; linarith

end RieszProduct

/-! ### Section 2: Cauchy–Binet `Q`-Coupling, Gram Bounds, and Dual-Sublattice Splitting

This section is completely general and reusable directly by Tier B Gram-determinant
classifications later. -/

section DualSublattice

/-- **Cauchy–Binet formula** for `A : Matrix (Fin r) (Fin n) ℝ`, `B : Matrix (Fin n) (Fin r) ℝ`. -/
theorem det_mul_cauchy_binet {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    (A * B).det =
      ∑ I ∈ (Finset.powersetCard r (Finset.univ : Finset (Fin n))).attach,
        (A.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det *
        (B.submatrix (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id).det := by
  -- Step 1: Expand `(A * B).det` via `(A * B)ᵀ.det` and `Fintype.prod_sum`
  have h1 : (A * B).det =
      ∑ f : Fin r → Fin n, (∏ a : Fin r, A a (f a)) * (B.submatrix f id).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    have hstep : ∀ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a : Fin r, (A * B)ᵀ (σ a) a =
        ∑ f : Fin r → Fin n,
          (∏ a : Fin r, A a (f a)) * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a : Fin r, B (f a) (σ a)) := by
      intro σ
      have hprod : (∏ a : Fin r, (A * B)ᵀ (σ a) a) =
          ∑ f : Fin r → Fin n, ∏ a : Fin r, (A a (f a) * B (f a) (σ a)) := by
        have hmul : ∀ a : Fin r, (A * B)ᵀ (σ a) a = ∑ j : Fin n, A a j * B j (σ a) := fun a => by
          rw [Matrix.transpose_apply, Matrix.mul_apply]
        simp_rw [hmul]
        exact Fintype.prod_sum (fun a j => A a j * B j (σ a))
      rw [hprod, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => by rfl
  rw [h1]
  -- Step 2: Restrict `f` to injective maps (non-injective `f` has repeated rows in `B.submatrix f id`)
  have hfilt : (∑ f : Fin r → Fin n, (∏ a : Fin r, A a (f a)) * (B.submatrix f id).det) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin r → Fin n => Function.Injective f),
        (∏ a : Fin r, A a (f a)) * (B.submatrix f id).det := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with h
    · rfl
    · have hnot : ¬ Function.Injective f := h
      unfold Function.Injective at hnot
      push Not at hnot
      obtain ⟨a, b, hab, hne⟩ := hnot
      have hdet0 : (B.submatrix f id).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by funext j; simp [Matrix.submatrix_apply, hab])
      rw [hdet0, mul_zero]
  rw [hfilt]
  -- Step 3: Reindex injective `f` by `(I, τ)` where `I = image f`, `f = emb_I ∘ τ`
  let S := (Finset.powersetCard r (Finset.univ : Finset (Fin n))).attach
  have hbij :
      (∑ f ∈ Finset.univ.filter (fun f : Fin r → Fin n => Function.Injective f),
        (∏ a : Fin r, A a (f a)) * (B.submatrix f id).det) =
      ∑ p ∈ S ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin r))),
        (∏ a : Fin r, A a ((p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2) (p.2 a))) *
          (B.submatrix (fun a => (p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2) (p.2 a)) id).det := by
    symm
    refine Finset.sum_bij
      (fun p _ => fun a => (p.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.1.2).2) (p.2 a))
      (fun p _ => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (p.1.1.orderEmbOfFin _).injective.comp p.2.injective)
      (fun p1 _ p2 _ heq => by
        have hI : p1.1.1 = p2.1.1 := by
          ext x
          have h1m : x ∈ p1.1.1 ↔ ∃ a, p1.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p1.1.2).2 (p1.2 a) = x := by
            constructor
            · intro hx
              obtain ⟨b, hb⟩ := (p1.1.1.orderIsoOfFin (Finset.mem_powersetCard.mp p1.1.2).2).surjective ⟨x, hx⟩
              refine ⟨p1.2.symm b, ?_⟩
              simp [Finset.orderEmbOfFin, hb]
            · rintro ⟨a, rfl⟩
              exact Finset.orderEmbOfFin_mem p1.1.1 _ _
          have h2m : x ∈ p2.1.1 ↔ ∃ a, p2.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp p2.1.2).2 (p2.2 a) = x := by
            constructor
            · intro hx
              obtain ⟨b, hb⟩ := (p2.1.1.orderIsoOfFin (Finset.mem_powersetCard.mp p2.1.2).2).surjective ⟨x, hx⟩
              refine ⟨p2.2.symm b, ?_⟩
              simp [Finset.orderEmbOfFin, hb]
            · rintro ⟨a, rfl⟩
              exact Finset.orderEmbOfFin_mem p2.1.1 _ _
          rw [h1m, h2m]
          exact exists_congr fun a => by rw [congrFun heq a]
        have hp1 : p1.1 = p2.1 := Subtype.ext hI
        have hp2 : p1.2 = p2.2 := by
          apply Equiv.ext
          intro a
          have hfa := congrFun heq a
          cases p1 with | mk I1 τ1 =>
          cases p2 with | mk I2 τ2 =>
          dsimp only at hp1 hfa ⊢
          subst hp1
          exact (I1.1.orderEmbOfFin _).injective hfa
        exact Prod.ext hp1 hp2)
      (fun f hf => by
        have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
        let I : Finset (Fin n) := Finset.univ.image f
        have hI_card : I.card = r := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        have hI_mem : I ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI_card⟩
        let e1 : Fin r ≃ I := Equiv.ofBijective
          (fun a => ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
          ⟨fun a b h => hinj (congrArg Subtype.val h),
           fun ⟨x, hx⟩ => by
             rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
             exact ⟨a, rfl⟩⟩
        let τ : Equiv.Perm (Fin r) := e1.trans (I.orderIsoOfFin hI_card).toEquiv.symm
        refine ⟨(⟨I, hI_mem⟩, τ), Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩
        funext a
        change (I.orderIsoOfFin hI_card ((I.orderIsoOfFin hI_card).symm (e1 a))).1 = f a
        rw [OrderIso.apply_symm_apply]
        rfl)
      (fun _ _ => rfl)
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun I _ => ?_
  let emb := I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2
  have hperm : ∀ τ : Equiv.Perm (Fin r),
      (B.submatrix (fun a => emb (τ a)) id).det =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * (B.submatrix emb id).det := fun τ => by
    have hsub : B.submatrix (fun a => emb (τ a)) id = (B.submatrix emb id).submatrix τ id := rfl
    rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute',
      Matrix.det_transpose]
  have hsum_perm :
      (∑ τ : Equiv.Perm (Fin r),
        (∏ a : Fin r, A a (emb (τ a))) * (B.submatrix (fun a => emb (τ a)) id).det) =
      (∑ τ : Equiv.Perm (Fin r), ((Equiv.Perm.sign τ : ℤ) : ℝ) * (∏ a : Fin r, A a (emb (τ a)))) *
        (B.submatrix emb id).det := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => by rw [hperm τ]; ring
  rw [hsum_perm]
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- **Cauchy–Binet `Q`-Coupling Inequality:**
For any `H : Matrix (Fin r) (Fin n) ℝ`, nonnegative diagonal weights `q : Fin n → ℝ`,
and `Qmax` bounding every `r`-subset product `∏_{j ∈ I} q j ≤ Qmax`,
$$\det(H \operatorname{diag}(q) H^T) \le Q_{\max} \cdot \det(H H^T).$$ -/
theorem det_gram_weighted_le {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) ℝ) (q : Fin n → ℝ) (_hq : ∀ j, 0 ≤ q j)
    (Qmax : ℝ) (hQmax : ∀ I : Finset (Fin n), I.card = r → (∏ j ∈ I, q j) ≤ Qmax) :
    ((H * Matrix.diagonal q) * Hᵀ).det ≤ Qmax * (H * Hᵀ).det := by
  rw [det_mul_cauchy_binet (H * Matrix.diagonal q) Hᵀ, det_mul_cauchy_binet H Hᵀ, Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  have hIcard : I.1.card = r := (Finset.mem_powersetCard.mp I.2).2
  let emb := I.1.orderEmbOfFin hIcard
  have hsub_mul : (H * Matrix.diagonal q).submatrix id emb =
      (H.submatrix id emb) * Matrix.diagonal (fun a => q (emb a)) := by
    ext a b
    rw [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.submatrix_apply]
  have hsubT : (Hᵀ.submatrix emb id).det = (H.submatrix id emb).det := by
    have : Hᵀ.submatrix emb id = (H.submatrix id emb)ᵀ := rfl
    rw [this, Matrix.det_transpose]
  rw [hsub_mul, Matrix.det_mul, Matrix.det_diagonal, hsubT]
  have hprod_eq : (∏ a : Fin r, q (emb a)) = ∏ j ∈ I.1, q j := by
    refine Finset.prod_bij (fun a _ => emb a)
      (fun a _ => Finset.orderEmbOfFin_mem I.1 hIcard a)
      (fun a _ b _ h => emb.injective h)
      (fun j hj => by
        obtain ⟨a, ha⟩ := (I.1.orderIsoOfFin hIcard).surjective ⟨j, hj⟩
        exact ⟨a, Finset.mem_univ _, by
          change (I.1.orderIsoOfFin hIcard a).1 = j
          rw [ha]⟩)
      (fun _ _ => rfl)
  rw [hprod_eq]
  have hsq : 0 ≤ (H.submatrix id emb).det * (H.submatrix id emb).det := mul_self_nonneg _
  have hqI := hQmax I.1 hIcard
  calc (H.submatrix id emb).det * (∏ j ∈ I.1, q j) * (H.submatrix id emb).det
      = (∏ j ∈ I.1, q j) * ((H.submatrix id emb).det * (H.submatrix id emb).det) := by ring
    _ ≤ Qmax * ((H.submatrix id emb).det * (H.submatrix id emb).det) :=
        mul_le_mul_of_nonneg_right hqI hsq
    _ = Qmax * ((H.submatrix id emb).det * (H.submatrix id emb).det) := rfl

/-- Gram matrix of `r` vectors in `ℝ^n`: `(gramMat w) a b = dotVec (w a) (w b)`. -/
def gramMat {r n : ℕ} (w : Fin r → Fin n → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun a b => dotVec (w a) (w b)

theorem gramMat_eq_mul_transpose {r n : ℕ} (w : Fin r → Fin n → ℝ) :
    gramMat w = (Matrix.of w) * (Matrix.of w)ᵀ := by
  ext a b; rfl

/-- Gram determinant equals product of squared Gram–Schmidt norms for linearly independent vectors. -/
theorem gramMat_det_eq_prod_gs {r n : ℕ} {w : Fin r → Fin n → ℝ}
    (hw : LinearIndependent ℝ w) :
    (gramMat w).det = ∏ a : Fin r, normSq (gramSchmidt w a) := by
  let U : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun a b => if b < a then gsCoeff w a b else if b = a then 1 else 0
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun a => normSq (gramSchmidt w a))
  have hU_lt : U.BlockTriangular OrderDual.toDual := by
    intro a b hab
    have hgt : a < b := hab
    have h1 : ¬ b < a := not_lt_of_gt hgt
    have h2 : b ≠ a := ne_of_gt hgt
    simp [U, h1, h2]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_lt]
    exact Finset.prod_eq_one fun a _ => by simp [U]
  have hfact : gramMat w = U * D * Uᵀ := by
    ext a b
    have hwa : w a = ∑ c : Fin r, U a c • gramSchmidt w c := by
      rw [eq_sum_gramSchmidt w a]
      have hsplit : (∑ c : Fin r, U a c • gramSchmidt w c) =
          U a a • gramSchmidt w a + ∑ c ∈ Finset.univ.erase a, U a c • gramSchmidt w c :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)).symm
      rw [hsplit]
      have haa : U a a = 1 := by simp [U]
      rw [haa, one_smul]
      congr 1
      have h1 : (∑ c ∈ Finset.univ.erase a, U a c • gramSchmidt w c) =
          ∑ c : Fin r, (if c = a then 0 else U a c • gramSchmidt w c) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun c hc => by simp [Finset.ne_of_mem_erase hc]
      rw [h1]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hca : c.1 < a.1
      · have hne : c ≠ a := fun h => by subst h; omega
        have hlt : c < a := hca
        simp [U, hne, hlt, hca]
      · by_cases heq : c = a
        · simp [heq]
        · have hnotlt : ¬ c < a := hca
          simp [U, heq, hnotlt, hca]
    have hwb : w b = ∑ c : Fin r, U b c • gramSchmidt w c := by
      rw [eq_sum_gramSchmidt w b]
      have hsplit : (∑ c : Fin r, U b c • gramSchmidt w c) =
          U b b • gramSchmidt w b + ∑ c ∈ Finset.univ.erase b, U b c • gramSchmidt w c :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)).symm
      rw [hsplit]
      have hbb : U b b = 1 := by simp [U]
      rw [hbb, one_smul]
      congr 1
      have h1 : (∑ c ∈ Finset.univ.erase b, U b c • gramSchmidt w c) =
          ∑ c : Fin r, (if c = b then 0 else U b c • gramSchmidt w c) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun c hc => by simp [Finset.ne_of_mem_erase hc]
      rw [h1]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hcb : c.1 < b.1
      · have hne : c ≠ b := fun h => by subst h; omega
        have hlt : c < b := hcb
        simp [U, hne, hlt, hcb]
      · by_cases heq : c = b
        · simp [heq]
        · have hnotlt : ¬ c < b := hcb
          simp [U, heq, hnotlt, hcb]
    change dotVec (w a) (w b) = (U * D * Uᵀ) a b
    rw [hwa, hwb, dotVec_sum_left]
    simp_rw [dotVec_sum_right, dotVec_smul_left, dotVec_smul_right]
    have horth : ∀ c : Fin r,
        (∑ d : Fin r, U a c * (U b d * dotVec (gramSchmidt w c) (gramSchmidt w d))) =
        U a c * normSq (gramSchmidt w c) * U b c := fun c => by
      rw [Finset.sum_eq_single c]
      · unfold normSq; ring
      · intro d _ hdc
        rw [gramSchmidt_orthog hw (Ne.symm hdc), mul_zero, mul_zero]
      · intro hc; exact (hc (Finset.mem_univ c)).elim
    simp_rw [horth]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU_det, one_mul, mul_one,
    Matrix.det_diagonal]

/-- **Hadamard's inequality** for any `r` vectors in `ℝ^n`: `det(Gram w) ≤ ∏_a ‖w_a‖²`. -/
theorem gramMat_det_le_prod_normSq {r n : ℕ} (w : Fin r → Fin n → ℝ) :
    (gramMat w).det ≤ ∏ a : Fin r, normSq (w a) := by
  by_cases hw : LinearIndependent ℝ w
  · rw [gramMat_det_eq_prod_gs hw]
    refine prod_le_prod_nonneg Finset.univ (fun a _ => normSq_nonneg _) fun a _ => ?_
    have hdecomp := eq_sum_gramSchmidt w a
    let rem : Fin n → ℝ := ∑ j : Fin r, if j.1 < a.1 then gsCoeff w a j • gramSchmidt w j else 0
    have hnorm : normSq (w a) = normSq (gramSchmidt w a) + normSq rem := by
      have hw_eq : w a = gramSchmidt w a + rem := hdecomp
      rw [hw_eq, normSq_add]
      have horth : dotVec (gramSchmidt w a) rem = 0 := by
        dsimp only [rem]
        rw [dotVec_sum_right]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hlt
        · have hne : a ≠ j := fun h => by subst h; omega
          rw [dotVec_smul_right, gramSchmidt_orthog hw hne, mul_zero]
        · exact dotVec_zero_right _
      linarith
    linarith [normSq_nonneg rem]
  · have hdet0 : (gramMat w).det = 0 := by
      rw [Fintype.linearIndependent_iff] at hw
      push Not at hw
      obtain ⟨c, hc_sum, a0, ha0⟩ := hw
      by_contra hne
      have hinj : Function.Injective (gramMat w).mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hne))
      have hmul0 : (gramMat w).mulVec c = 0 := by
        funext a
        simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, Pi.zero_apply]
        have hdot : ∑ b : Fin r, dotVec (w a) (w b) * c b = dotVec (w a) (∑ b : Fin r, c b • w b) := by
          rw [dotVec_sum_right]
          refine Finset.sum_congr rfl fun b _ => by rw [dotVec_smul_right]; ring
        rw [hdot, hc_sum, dotVec_zero_right]
      have hc0 : c = 0 := hinj (by rw [hmul0, Matrix.mulVec_zero])
      exact ha0 (congrFun hc0 a0)
    rw [hdet0]
    exact Finset.prod_nonneg fun a _ => normSq_nonneg (w a)

/-- **Schur-Complement Hadamard Inequality** (pivoting on `w 0`):
For `w : Fin (m + 1) → Fin n → ℝ` with `w 0 ≠ 0`,
$$\det(\operatorname{Gram}(w)) \le \|w_0\|^2 \prod_{j : \text{Fin } m} \left(\|w_{j+1}\|^2 - \frac{(w_{j+1} \cdot w_0)^2}{\|w_0\|^2}\right).$$ -/
theorem gramMat_det_le_schur_first {m n : ℕ} (w : Fin (m + 1) → Fin n → ℝ)
    (hw0 : w 0 ≠ 0) :
    (gramMat w).det ≤ normSq (w 0) *
      ∏ j : Fin m, (normSq (w j.succ) - (dotVec (w j.succ) (w 0)) ^ 2 / normSq (w 0)) := by
  have hw0_pos : 0 < normSq (w 0) := normSq_pos hw0
  have hproj_nn : ∀ j : Fin m, 0 ≤ normSq (w j.succ) - (dotVec (w j.succ) (w 0)) ^ 2 / normSq (w 0) := by
    intro j
    have hcs := cauchy_schwarz_sq (w j.succ) (w 0)
    rw [sub_nonneg, div_le_iff₀ hw0_pos]
    exact hcs
  by_cases hw : LinearIndependent ℝ w
  · rw [gramMat_det_eq_prod_gs hw, Fin.prod_univ_succ, gramSchmidt_zero]
    refine mul_le_mul_of_nonneg_left ?_ (normSq_nonneg _)
    refine prod_le_prod_nonneg Finset.univ (fun j _ => normSq_nonneg _) fun j _ => ?_
    let proj : Fin n → ℝ := w j.succ - (dotVec (w j.succ) (w 0) / normSq (w 0)) • w 0
    have hproj_norm : normSq proj =
        normSq (w j.succ) - (dotVec (w j.succ) (w 0)) ^ 2 / normSq (w 0) := by
      dsimp only [proj]
      rw [normSq_sub, dotVec_smul_right, normSq_smul]
      field_simp [ne_of_gt hw0_pos]
      ring
    rw [← hproj_norm]
    have hdecomp := eq_sum_gramSchmidt w j.succ
    have hgs0_coeff : gsCoeff w j.succ 0 = dotVec (w j.succ) (w 0) / normSq (w 0) := by
      unfold gsCoeff; rw [gramSchmidt_zero]
    let rem : Fin n → ℝ := ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)),
      if k.1 < j.succ.1 then gsCoeff w j.succ k • gramSchmidt w k else 0
    have hproj_eq : proj = gramSchmidt w j.succ + rem := by
      have hsplit : (∑ k : Fin (m + 1), if k.1 < j.succ.1 then gsCoeff w j.succ k • gramSchmidt w k else 0) =
          (dotVec (w j.succ) (w 0) / normSq (w 0)) • w 0 + rem := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
        have h0lt : (0 : Fin (m + 1)).1 < j.succ.1 := Fin.succ_pos j
        simp only [h0lt, ↓reduceIte, hgs0_coeff, gramSchmidt_zero]
        rfl
      have hws : w j.succ = gramSchmidt w j.succ +
          ((dotVec (w j.succ) (w 0) / normSq (w 0)) • w 0 + rem) := by
        rw [← hsplit]; exact hdecomp
      calc proj = w j.succ - (dotVec (w j.succ) (w 0) / normSq (w 0)) • w 0 := rfl
        _ = (gramSchmidt w j.succ + ((dotVec (w j.succ) (w 0) / normSq (w 0)) • w 0 + rem)) -
              (dotVec (w j.succ) (w 0) / normSq (w 0)) • w 0 :=
            congrArg (fun z => z - (dotVec (w j.succ) (w 0) / normSq (w 0)) • w 0) hws
        _ = gramSchmidt w j.succ + rem := by abel
    have horth : dotVec (gramSchmidt w j.succ) rem = 0 := by
      dsimp only [rem]
      rw [dotVec_sum_right]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hlt
      · have hne : j.succ ≠ k := fun h => by subst h; omega
        rw [dotVec_smul_right, gramSchmidt_orthog hw hne, mul_zero]
      · exact dotVec_zero_right _
    have hns : normSq proj = normSq (gramSchmidt w j.succ) + normSq rem := by
      rw [hproj_eq, normSq_add, horth]; ring
    linarith [normSq_nonneg rem]
  · have hdet0 : (gramMat w).det = 0 := by
      rw [Fintype.linearIndependent_iff] at hw
      push Not at hw
      obtain ⟨c, hc_sum, a0, ha0⟩ := hw
      by_contra hne
      have hinj : Function.Injective (gramMat w).mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hne))
      have hmul0 : (gramMat w).mulVec c = 0 := by
        funext a
        simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, Pi.zero_apply]
        have hdot : ∑ b : Fin (m + 1), dotVec (w a) (w b) * c b =
            dotVec (w a) (∑ b : Fin (m + 1), c b • w b) := by
          rw [dotVec_sum_right]
          refine Finset.sum_congr rfl fun b _ => by rw [dotVec_smul_right]; ring
        rw [hdot, hc_sum, dotVec_zero_right]
      have hc0 : c = 0 := hinj (by rw [hmul0, Matrix.mulVec_zero])
      exact ha0 (congrFun hc0 a0)
    rw [hdet0]
    exact mul_nonneg (normSq_nonneg _) (Finset.prod_nonneg fun j _ => hproj_nn j)

/-- Helper: integer unimodular matrix annihilating the first `d - r` columns of any `r × d`
integer matrix `A` (`r ≤ d`). -/
theorem exists_unimodular_annihilating :
    ∀ {r d : ℕ}, r ≤ d → ∀ A : Matrix (Fin r) (Fin d) ℤ,
      ∃ U : Matrix (Fin d) (Fin d) ℤ, |U.det| = 1 ∧
        ∀ (a : Fin r) (j : Fin (d - r)), (A * U) a ⟨j.1, by omega⟩ = 0 := by
  intro r
  induction r with
  | zero =>
    intro d _ A
    exact ⟨1, by simp, fun a => Fin.elim0 a⟩
  | succ r ih =>
    intro d hrd A
    let Ainit : Matrix (Fin r) (Fin d) ℤ := fun a j => A ⟨a.1, by omega⟩ j
    obtain ⟨U1, hU1_det, hU1_zero⟩ := ih (by omega) Ainit
    let m : ℕ := d - r
    have hm_pos : 0 < m := by omega
    let w : Fin m → ℤ := fun j => (A * U1) ⟨r, by omega⟩ ⟨j.1, by omega⟩
    by_cases hw0 : ∀ j : Fin m, w j = 0
    · refine ⟨U1, hU1_det, fun a j => ?_⟩
      by_cases ha : a.1 < r
      · exact hU1_zero ⟨a.1, ha⟩ ⟨j.1, by omega⟩
      · have har : a = ⟨r, by omega⟩ := Fin.ext (by have := a.2; dsimp; omega)
        rw [har]
        exact hw0 ⟨j.1, by omega⟩
    · push Not at hw0
      obtain ⟨j0, hj0⟩ := hw0
      set g : ℕ := Finset.univ.gcd (fun j : Fin m => (w j).natAbs)
      have hg_pos : 0 < g := by
        refine Nat.pos_of_ne_zero ?_
        intro hg0
        have hdvd : g ∣ (w j0).natAbs := Finset.gcd_dvd (Finset.mem_univ j0)
        rw [hg0, zero_dvd_iff] at hdvd
        exact hj0 (Int.natAbs_eq_zero.mp hdvd)
      have hg_dvd : ∀ j : Fin m, (g : ℤ) ∣ w j := fun j =>
        Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ j) (f := fun j : Fin m => (w j).natAbs))
      let w' : Fin m → ℤ := fun j => w j / (g : ℤ)
      have hw_eq : ∀ j : Fin m, w j = (g : ℤ) * w' j := fun j =>
        (Int.mul_ediv_cancel' (hg_dvd j)).symm
      have hw'_prim : Finset.univ.gcd (fun j : Fin m => (w' j).natAbs) = 1 := by
        set g' := Finset.univ.gcd (fun j : Fin m => (w' j).natAbs)
        have hmul_dvd : g * g' ∣ g := by
          refine Finset.dvd_gcd fun j _ => ?_
          have hj : (w j).natAbs = g * (w' j).natAbs := by
            rw [hw_eq j, Int.natAbs_mul, Int.natAbs_natCast]
          rw [hj]
          exact Nat.mul_dvd_mul_left g (Finset.gcd_dvd (Finset.mem_univ j))
        have hg'_le : g * g' ≤ g := Nat.le_of_dvd hg_pos hmul_dvd
        have hg'_pos : 0 < g' := by
          refine Nat.pos_of_ne_zero fun h0 => ?_
          have h1 : g' ∣ (w' j0).natAbs := Finset.gcd_dvd (Finset.mem_univ j0)
          rw [h0, zero_dvd_iff] at h1
          have hw'0 : w' j0 = 0 := Int.natAbs_eq_zero.mp h1
          have hwj0 := hw_eq j0
          rw [hw'0, mul_zero] at hwj0
          exact hj0 hwj0
        nlinarith
      obtain ⟨V, hV_det, hV_col0⟩ := exists_unimodular_with_first_col hm_pos w' hw'_prim
      have hV_sq : V.det * V.det = 1 := by
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hV_det with h | h <;> simp [h]
      let Vinv : Matrix (Fin m) (Fin m) ℤ := V.det • V.adjugate
      have hV_mul : V * Vinv = 1 := by
        dsimp only [Vinv]
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hV_sq, one_smul]
      have hVinv_det : |Vinv.det| = 1 := by
        have h1 : V.det * Vinv.det = 1 := by
          have := congrArg Matrix.det hV_mul
          simpa [Matrix.det_mul, Matrix.det_one] using this
        have h2 : |V.det| * |Vinv.det| = 1 := by rw [← abs_mul, h1]; simp
        rw [hV_det, one_mul] at h2
        exact h2
      -- Swap col 0 and col (m - 1) in `Vinvᵀ` so columns `0 .. m - 2` are orthogonal to `w'`
      let sw : Equiv.Perm (Fin m) := Equiv.swap ⟨0, hm_pos⟩ ⟨m - 1, by omega⟩
      let Q : Matrix (Fin m) (Fin m) ℤ := Vinvᵀ.submatrix id sw
      have hQ_det : |Q.det| = 1 := by
        dsimp only [Q]
        rw [Matrix.det_permute', Matrix.det_transpose, abs_mul, abs_unit_intCast, one_mul, hVinv_det]
      have hQ_orth : ∀ j : Fin (m - 1), ∑ k : Fin m, w' k * Q k ⟨j.1, by omega⟩ = 0 := by
        intro j
        have hne : sw ⟨j.1, by omega⟩ ≠ ⟨0, hm_pos⟩ := by
          dsimp only [sw]
          by_cases hj0' : j.1 = 0
          · have : (⟨j.1, by omega⟩ : Fin m) = ⟨0, hm_pos⟩ := Fin.ext hj0'
            rw [this, Equiv.swap_apply_left]
            intro h
            have := congrArg Fin.val h
            dsimp at this; omega
          · have h1 : (⟨j.1, by omega⟩ : Fin m) ≠ ⟨0, hm_pos⟩ := fun h => hj0' (congrArg Fin.val h)
            have h2 : (⟨j.1, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            exact h1
        have hrow0 : (Vᵀ * Vinvᵀ) ⟨0, hm_pos⟩ (sw ⟨j.1, by omega⟩) = 0 := by
          have hT : Vᵀ * Vinvᵀ = (Vinv * V)ᵀ := (Matrix.transpose_mul Vinv V).symm
          have hVV : Vinv * V = 1 := by
            dsimp only [Vinv]
            rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hV_sq, one_smul]
          rw [hT, hVV, Matrix.transpose_one, Matrix.one_apply_ne hne.symm]
        rw [Matrix.mul_apply] at hrow0
        refine Eq.trans ?_ hrow0
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [Q]
        rw [Matrix.transpose_apply, hV_col0 k, Matrix.submatrix_apply]
        rfl
      -- Embed `Q` as top-left `m × m` block in `GL_d(ℤ)` via `finSumFinEquiv`
      have hmr : m + r = d := by omega
      let eD : Fin m ⊕ Fin r ≃ Fin d := finSumFinEquiv.trans (finCongr hmr)
      let Qblock : Matrix (Fin d) (Fin d) ℤ :=
        Matrix.reindex eD eD (Matrix.fromBlocks Q 0 0 (1 : Matrix (Fin r) (Fin r) ℤ))
      have hQblock_det : |Qblock.det| = 1 := by
        dsimp only [Qblock]
        rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
        exact hQ_det
      have hQblock_left : ∀ (k : Fin d) (j : Fin m),
          Qblock k ⟨j.1, by omega⟩ = if hk : k.1 < m then Q ⟨k.1, hk⟩ j else 0 := by
        intro k j
        dsimp only [Qblock]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply]
        have hj_eq : eD.symm ⟨j.1, by omega⟩ = Sum.inl j := by
          apply eD.injective; apply Fin.ext; simp [eD, finSumFinEquiv_apply_left]
        rw [hj_eq]
        by_cases hk : k.1 < m
        · have hk_eq : eD.symm k = Sum.inl ⟨k.1, hk⟩ := by
            apply eD.injective; apply Fin.ext; simp [eD, finSumFinEquiv_apply_left]
          rw [hk_eq]; simp [hk]
        · have hk_eq : eD.symm k = Sum.inr ⟨k.1 - m, by omega⟩ := by
            apply eD.injective; apply Fin.ext; simp [eD, finSumFinEquiv_apply_right]; omega
          rw [hk_eq]; simp [hk]
      refine ⟨U1 * Qblock, ?_, ?_⟩
      · rw [Matrix.det_mul, abs_mul, hU1_det, hQblock_det, mul_one]
      · intro a j
        rw [← Matrix.mul_assoc, Matrix.mul_apply]
        have hj_lt : j.1 < m := by omega
        have hsum_m : (∑ k : Fin d, (A * U1) a k * Qblock k ⟨j.1, by omega⟩) =
            ∑ k : Fin m, (A * U1) a ⟨k.1, by omega⟩ * Q k ⟨j.1, hj_lt⟩ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k.1 < m)]
          have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬ k.1 < m),
              (A * U1) a k * Qblock k ⟨j.1, by omega⟩) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hnot : ¬ k.1 < m := (Finset.mem_filter.mp hk).2
            rw [hQblock_left k ⟨j.1, hj_lt⟩]; simp [hnot]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun k1 _ k2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
            (fun k hk => by
              have hlt : k.1 < m := (Finset.mem_filter.mp hk).2
              rw [hQblock_left k ⟨j.1, hj_lt⟩]; simp [hlt])
        rw [hsum_m]
        by_cases ha : a.1 < r
        · refine Finset.sum_eq_zero fun k _ => ?_
          have hz : (A * U1) a ⟨k.1, by omega⟩ = 0 := hU1_zero ⟨a.1, ha⟩ k
          rw [hz, zero_mul]
        · have har : a = ⟨r, by omega⟩ := Fin.ext (by have := a.2; dsimp; omega)
          rw [har]
          have hgw : (∑ k : Fin m, (A * U1) ⟨r, by omega⟩ ⟨k.1, by omega⟩ * Q k ⟨j.1, hj_lt⟩) =
              (g : ℤ) * ∑ k : Fin m, w' k * Q k ⟨j.1, hj_lt⟩ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            change w k * Q k ⟨j.1, hj_lt⟩ = (g : ℤ) * (w' k * Q k ⟨j.1, hj_lt⟩)
            rw [hw_eq k, mul_assoc]
          rw [hgw, hQ_orth ⟨j.1, by omega⟩, mul_zero]

/-- Partial Euclidean flag product `flagKSub n r = ∏_{j=0}^{n-2-r} flagC n j`. -/
def flagKSub (n r : ℕ) : ℚ :=
  ∏ j : Fin (n - 1 - r), flagC n j.1

/-- **General Dual-Sublattice Orthogonal Splitting Bound (Reusable by Tier B!):**
Given ANY `r` linearly independent integer relations `h : Fin r → Fin n → ℤ`
orthogonal to a primitive counterexample `v` (`1 ≤ r < n - 1`), and diagonal weights `q > 0`
satisfying the pairwise ellipsoid inclusion `hpw`,
$$\left(\prod_{i} q_i\right) \left(\sum_{i} \frac{v_i^2}{q_i}\right) \operatorname{flagKSub}(n, r)
  < \det\bigl(H \operatorname{diag}(q) H^T\bigr).$$ -/
theorem weighted_flag_bound_of_dual_sublattice {n r : ℕ} (hn : 3 ≤ n)
    (hr1 : 1 ≤ r) (hr_lt : r < n - 1)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hc_pos : ∀ j : Fin (n - 1), 0 < flagC n j.1)
    (hc_ratio : ∀ j : Fin (n - 1), ∀ _hj : j.1 + 1 < n - 1,
      (4 : ℚ) / 3 * flagC n j.1 ≤ flagC n (j.1 + 1))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2)
    {h : Fin r → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0) :
    (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (flagKSub n r : ℝ) <
      (((Matrix.of fun a i => (h a i : ℝ)) * Matrix.diagonal q) *
        (Matrix.of fun a i => (h a i : ℝ))ᵀ).det := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd_ge2 : 2 ≤ d := by omega
  let m : ℕ := d - r
  have hm1 : 1 ≤ m := by omega
  have hmr : m + r = d := by omega
  have hce_all : ∀ τ : ℝ, ∃ i : Fin (d + 1),
      distToInt ((v i : ℝ) * τ) < (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) := by
    intro τ
    by_contra hall; push Not at hall
    exact hce (exists_pos_time_of_exists (v := fun i => (v i : ℝ)) (by positivity) ⟨τ, hall⟩)
  let vZ : Fin (d + 1) → ℤ := fun i => (v i : ℤ)
  let vR : Fin (d + 1) → ℝ := fun i => (v i : ℝ)
  let rQ : Fin (d + 1) → ℝ := fun i => Real.sqrt (q i)
  have hrQ_pos : ∀ i, 0 < rQ i := fun i => Real.sqrt_pos.mpr (hq_pos i)
  have hrQ_sq : ∀ i, (rQ i) ^ 2 = q i := fun i => Real.sq_sqrt (le_of_lt (hq_pos i))
  let s : Fin (d + 1) → ℝ := fun i => (rQ i)⁻¹
  have hs_pos : ∀ i, 0 < s i := fun i => inv_pos.mpr (hrQ_pos i)
  have hs_sq : ∀ i, (s i) ^ 2 = (q i)⁻¹ := fun i => by dsimp only [s]; rw [inv_pow, hrQ_sq i]
  have hrQ_mul_s : ∀ i, rQ i * s i = 1 := fun i => mul_inv_cancel₀ (ne_of_gt (hrQ_pos i))
  let vS : Fin (d + 1) → ℝ := fun i => s i * vR i
  have hvS_ne : vS ≠ 0 := by
    intro h0
    have h0' : vS 0 = 0 := congrFun h0 0
    have hposR : (0 : ℝ) < vS 0 := mul_pos (hs_pos 0) (Nat.cast_pos.mpr (hv_pos 0))
    linarith
  have hvS_norm_pos : 0 < normSq vS := normSq_pos hvS_ne
  have hvS_norm_eq : normSq vS = ∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i := by
    unfold normSq dotVec
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [vS, vR]
    have h1 : (s i * (v i : ℝ)) * (s i * (v i : ℝ)) = (s i) ^ 2 * (v i : ℝ) ^ 2 := by ring
    rw [h1, hs_sq i, div_eq_inv_mul]
  have hvZ_prim : Finset.univ.gcd (fun i : Fin (d + 1) => (vZ i).natAbs) = 1 := by
    simpa [vZ, speedGcd] using hprim
  -- Step 1: Unimodular `W` with col 0 = `vZ`
  obtain ⟨W, hW_det, hW_col0⟩ := exists_unimodular_with_first_col (Nat.succ_pos d) vZ hvZ_prim
  let projVS : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) :=
    fun u => u - (dotVec u vS / normSq vS) • vS
  have hprojVS_orth : ∀ u, dotVec (projVS u) vS = 0 := fun u => by
    dsimp only [projVS]
    rw [dotVec_sub_left, dotVec_smul_left]
    change dotVec u vS - dotVec u vS / normSq vS * normSq vS = 0
    rw [div_mul_cancel₀ _ (ne_of_gt hvS_norm_pos), sub_self]
  let zR : Fin d → Fin (d + 1) → ℝ := fun j i => (W i j.succ : ℝ)
  let zS : Fin d → Fin (d + 1) → ℝ := fun j i => s i * zR j i
  let e : Fin d → Fin (d + 1) → ℝ := fun j => projVS (zS j)
  let WR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal s * W.map Int.cast
  have hWR_det_ne : WR.det ≠ 0 := by
    dsimp only [WR]
    rw [Matrix.det_mul, Matrix.det_diagonal]
    have hmap : (W.map Int.cast : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).det = (W.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det W).symm
    rw [hmap]
    refine mul_ne_zero (ne_of_gt (Finset.prod_pos fun i _ => hs_pos i)) ?_
    intro h0
    have hW0 : W.det = 0 := Int.cast_eq_zero.mp h0
    rw [hW0, abs_zero] at hW_det; omega
  have hWR_col_li : LinearIndependent ℝ (fun j i => WR i j) :=
    Matrix.linearIndependent_cols_of_det_ne_zero hWR_det_ne
  have he_li : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c0 : ℝ := -(∑ j : Fin d, c j * (dotVec (zS j) vS / normSq vS))
    let cfull : Fin (d + 1) → ℝ := Fin.cons c0 c
    have hlin : ∑ j : Fin (d + 1), cfull j • (fun i => WR i j) = 0 := by
      rw [Fin.sum_univ_succ]
      have hcol0_eq : (fun i => WR i 0) = vS := by
        funext i; dsimp only [WR, vS, vR]; rw [Matrix.diagonal_mul]
        change s i * (W i ⟨0, Nat.succ_pos d⟩ : ℝ) = s i * (v i : ℝ)
        rw [hW_col0 i]; simp [vZ]
      have hcolS_eq : ∀ j : Fin d, (fun i => WR i j.succ) = zS j := fun j => by
        funext i; dsimp only [WR, zS, zR]; rw [Matrix.diagonal_mul]; rfl
      simp only [cfull, Fin.cons_zero, Fin.cons_succ]
      rw [hcol0_eq]
      have hsumS : (∑ j : Fin d, c j • (fun i => WR i j.succ)) = ∑ j : Fin d, c j • zS j :=
        Finset.sum_congr rfl fun j _ => by rw [hcolS_eq j]
      rw [hsumS]
      have h1 : (∑ j : Fin d, c j • e j) = (∑ j : Fin d, c j • zS j) + c0 • vS := by
        dsimp only [e, projVS, c0]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul, neg_smul]
        abel
      rw [add_comm (c0 • vS), ← h1]; exact hc
    intro j
    simpa [cfull] using Fintype.linearIndependent_iff.mp hWR_col_li cfull hlin j.succ
  -- Step 2: Unimodular `U` annihilating `A = H * W_{·, 1..d}` on columns `0 .. m - 1`,
  -- then KZ-reduce ONLY the first `m = d - r` vectors!
  let A : Matrix (Fin r) (Fin d) ℤ := fun a j => ∑ i : Fin (d + 1), h a i * W i j.succ
  obtain ⟨U, hU_det, hU_zero⟩ := exists_unimodular_annihilating (by omega : r ≤ d) A
  let e' : Fin d → Fin (d + 1) → ℝ := fun j => ∑ k : Fin d, (U k j : ℝ) • e k
  have he'_li : LinearIndependent ℝ e' := linearIndependent_mul_unimodular he_li hU_det
  let e'_sub : Fin m → Fin (d + 1) → ℝ := fun j => e' ⟨j.1, by omega⟩
  have he'_sub_li : LinearIndependent ℝ e'_sub := by
    let emb : Fin m ↪ Fin d := ⟨fun j => ⟨j.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    exact he'_li.comp emb emb.injective
  obtain ⟨K, hK_det, hK_kz⟩ := exists_kz_basis e'_sub he'_sub_li
  let eD : Fin m ⊕ Fin r ≃ Fin d := finSumFinEquiv.trans (finCongr hmr)
  let Kblock : Matrix (Fin d) (Fin d) ℤ :=
    Matrix.reindex eD eD (Matrix.fromBlocks K 0 0 (1 : Matrix (Fin r) (Fin r) ℤ))
  have hKblock_det : |Kblock.det| = 1 := by
    dsimp only [Kblock]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hK_det
  let T : Matrix (Fin d) (Fin d) ℤ := U * Kblock
  have hT_det : |T.det| = 1 := by
    dsimp only [T]; rw [Matrix.det_mul, abs_mul, hU_det, hKblock_det, mul_one]
  let b : Fin d → Fin (d + 1) → ℝ := fun j => ∑ k : Fin d, (T k j : ℝ) • e k
  have hb_li : LinearIndependent ℝ b := linearIndependent_mul_unimodular he_li hT_det
  -- Verify `b` on `0 .. m - 1` equals the KZ basis `bsub` of `e'_sub`!
  let bsub : Fin m → Fin (d + 1) → ℝ := fun j => ∑ k : Fin m, (K k j : ℝ) • e'_sub k
  have hKblock_left : ∀ (k : Fin d) (j : Fin m),
      Kblock k ⟨j.1, by omega⟩ = if hk : k.1 < m then K ⟨k.1, hk⟩ j else 0 := by
    intro k j
    dsimp only [Kblock]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hj_eq : eD.symm ⟨j.1, by omega⟩ = Sum.inl j := by
      apply eD.injective; apply Fin.ext; simp [eD, finSumFinEquiv_apply_left]
    rw [hj_eq]
    by_cases hk : k.1 < m
    · have hk_eq : eD.symm k = Sum.inl ⟨k.1, hk⟩ := by
        apply eD.injective; apply Fin.ext; simp [eD, finSumFinEquiv_apply_left]
      rw [hk_eq]; simp [hk]
    · have hk_eq : eD.symm k = Sum.inr ⟨k.1 - m, by omega⟩ := by
        apply eD.injective; apply Fin.ext; simp [eD, finSumFinEquiv_apply_right]; omega
      rw [hk_eq]; simp [hk]
  have hb_eq_sub : ∀ j : Fin m, b ⟨j.1, by omega⟩ = bsub j := by
    intro j
    funext i
    dsimp only [b, bsub, e'_sub, e', T]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Int.cast_sum,
      Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin d => y.1 < m)]
    have hzero : (∑ y ∈ Finset.univ.filter (fun y : Fin d => ¬ y.1 < m),
        ∑ x : Fin d, (U x y : ℝ) * (Kblock y ⟨j.1, by omega⟩ : ℝ) * e x i) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hnot : ¬ y.1 < m := (Finset.mem_filter.mp hy).2
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hKblock_left y j]; simp [hnot]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun y hy => ⟨y.1, (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun y _ => ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      (fun y hy => by
        have hlt : y.1 < m := (Finset.mem_filter.mp hy).2
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hKblock_left y j]; simp only [hlt, ↓reduceDIte]; ring)
  have hgs_eq_sub : ∀ j : Fin m, gramSchmidt b ⟨j.1, by omega⟩ = gramSchmidt bsub j := by
    suffices ∀ k (hk : k < m), gramSchmidt b ⟨k, by omega⟩ = gramSchmidt bsub ⟨k, hk⟩ by
      intro j; exact this j.1 j.2
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [gramSchmidt_eq, gramSchmidt_eq, hb_eq_sub ⟨k, hk⟩]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin d => l.1 < k)]
      have hzero_d : (∑ l ∈ Finset.univ.filter (fun l : Fin d => ¬ l.1 < k),
          if l.1 < k then gsCoeff b ⟨k, by omega⟩ l • gramSchmidt b l else 0) = 0 :=
        Finset.sum_eq_zero fun l hl => by simp [(Finset.mem_filter.mp hl).2]
      rw [hzero_d, add_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin m => l.1 < k)]
      have hzero_m : (∑ l ∈ Finset.univ.filter (fun l : Fin m => ¬ l.1 < k),
          if l.1 < k then gsCoeff bsub ⟨k, hk⟩ l • gramSchmidt bsub l else 0) = 0 :=
        Finset.sum_eq_zero fun l hl => by simp [(Finset.mem_filter.mp hl).2]
      rw [hzero_m, add_zero]
      refine Finset.sum_bij (fun l hl => ⟨l.1, by have := (Finset.mem_filter.mp hl).2; omega⟩)
        (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun l hl => ⟨⟨l.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩, rfl⟩)
        (fun l hl => by
          have hlt : l.1 < k := (Finset.mem_filter.mp hl).2
          have hih := ih l.1 hlt (by omega)
          simp only [hlt, ↓reduceIte]
          dsimp only [gsCoeff]
          rw [hb_eq_sub ⟨k, hk⟩, hih])
  -- Step 3: Lift `T` to unimodular `Zmat = W * diag(1, T)` and get `hdet_id` & `hpref_strict`
  let e_idx : Fin 1 ⊕ Fin d ≃ Fin (d + 1) := finOneSumEquiv d
  let T_block : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    Matrix.reindex e_idx e_idx (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 T)
  let Zmat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := W * T_block
  have hT_block_det : T_block.det = T.det := by
    dsimp only [T_block]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hZmat_det : |Zmat.det| = 1 := by
    dsimp only [Zmat]
    rw [Matrix.det_mul, abs_mul, hW_det, hT_block_det, hT_det, mul_one]
  let Zcol : Fin (d + 1) → Fin (d + 1) → ℝ := fun j i => (Zmat i j : ℝ)
  let ZcolS : Fin (d + 1) → Fin (d + 1) → ℝ := fun j i => s i * Zcol j i
  have hZcol0 : Zcol 0 = vR := by
    funext i; dsimp only [Zcol, Zmat]; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h00 : T_block 0 0 = 1 := by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have : e_idx.symm 0 = Sum.inl 0 := rfl
      rw [this]; simp
    have hs0 : ∀ k : Fin d, T_block k.succ 0 = 0 := fun k => by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h1 : e_idx.symm k.succ = Sum.inr k := rfl
      have h2 : e_idx.symm 0 = Sum.inl 0 := rfl
      rw [h1, h2]; simp
    have hW0 : W i 0 = vZ i := hW_col0 i
    simp [h00, hs0, hW0, vZ, vR]
  have hZcolS0 : ZcolS 0 = vS := by funext i; dsimp only [ZcolS, vS]; rw [hZcol0]
  have hZmat_succ : ∀ (j : Fin d) (i : Fin (d + 1)),
      Zmat i j.succ = ∑ k : Fin d, W i k.succ * T k j := by
    intro j i
    dsimp only [Zmat]; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h0j : T_block 0 j.succ = 0 := by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h1 : e_idx.symm 0 = Sum.inl 0 := rfl
      have h2 : e_idx.symm j.succ = Sum.inr j := rfl
      rw [h1, h2]; simp
    have hkj : ∀ k : Fin d, T_block k.succ j.succ = T k j := fun k => by
      dsimp only [T_block]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have h1 : e_idx.symm k.succ = Sum.inr k := rfl
      have h2 : e_idx.symm j.succ = Sum.inr j := rfl
      rw [h1, h2]; simp
    simp [h0j, hkj]
  have hZcol_succ : ∀ j : Fin d, Zcol j.succ = ∑ k : Fin d, (T k j : ℝ) • zR k := by
    intro j; funext i; dsimp only [Zcol, zR]; rw [hZmat_succ j i]
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hZcolS_succ : ∀ j : Fin d, ZcolS j.succ = ∑ k : Fin d, (T k j : ℝ) • zS k := by
    intro j; funext i; dsimp only [ZcolS, zS]; rw [hZcol_succ j]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hZ_decomp : ∀ j : Fin d, ∃ α : ℝ, ZcolS j.succ = b j + α • ZcolS 0 := by
    intro j
    refine ⟨∑ k : Fin d, (T k j : ℝ) * (dotVec (zS k) vS / normSq vS), ?_⟩
    rw [hZcolS_succ j, hZcolS0]
    dsimp only [b, e, projVS]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul]
    abel
  have hb_orth0 : ∀ j : Fin d, dotVec (b j) (ZcolS 0) = 0 := by
    intro j; rw [hZcolS0]; dsimp only [b, e]; rw [dotVec_sum_left]
    exact Finset.sum_eq_zero fun k _ => by rw [dotVec_smul_left, hprojVS_orth _, mul_zero]
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal s * Zmat.map Int.cast
  have hM_col : (fun j i => M i j) = ZcolS := by
    funext j i; dsimp only [M, ZcolS, Zcol]; rw [Matrix.diagonal_mul]; rfl
  have hM_det_sq : (M.det) ^ 2 = ∏ i : Fin (d + 1), (q i)⁻¹ := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_diagonal, mul_pow]
    have hmap : (Zmat.map Int.cast : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).det = (Zmat.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det Zmat).symm
    rw [hmap, mul_comm, ← sq_abs (Zmat.det : ℝ)]
    have habs : |(Zmat.det : ℝ)| = 1 := by exact_mod_cast hZmat_det
    rw [habs, one_pow, one_mul, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => hs_sq i
  have hZcolS_li : LinearIndependent ℝ ZcolS := by
    rw [← hM_col]
    apply Matrix.linearIndependent_cols_of_det_ne_zero (A := M)
    intro h0; rw [h0, zero_pow (by norm_num)] at hM_det_sq
    have hpos : 0 < ∏ i : Fin (d + 1), (q i)⁻¹ := Finset.prod_pos fun i _ => inv_pos.mpr (hq_pos i)
    linarith
  let t : Fin d → ℝ := fun j => normSq (gramSchmidt b j)
  have ht_pos : ∀ j : Fin d, 0 < t j := gramSchmidt_normSq_pos hb_li
  have hgs_Z_succ := gramSchmidt_cons_orthog hZcolS_li b hZ_decomp hb_orth0
  have hdet_id : (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
      (∏ j : Fin d, t j) = 1 := by
    have h1 : (M.det) ^ 2 = ∏ j : Fin (d + 1), normSq (gramSchmidt ZcolS j) := by
      have h' := gramSchmidt_det_sq M (by rw [hM_col]; exact hZcolS_li)
      simpa [hM_col] using h'
    rw [hM_det_sq] at h1
    have h2 : (∏ j : Fin (d + 1), normSq (gramSchmidt ZcolS j)) =
        (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * ∏ j : Fin d, t j := by
      rw [Fin.prod_univ_succ, gramSchmidt_zero, hZcolS0, hvS_norm_eq]
      congr 1; exact Finset.prod_congr rfl fun j _ => by rw [hgs_Z_succ j]
    have hprod_inv : (∏ i : Fin (d + 1), q i) * (∏ i : Fin (d + 1), (q i)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (ne_of_gt (hq_pos i))
    calc (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * (∏ j : Fin d, t j)
        = (∏ i : Fin (d + 1), q i) * ((∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * (∏ j : Fin d, t j)) := by ring
      _ = (∏ i : Fin (d + 1), q i) * (∏ i : Fin (d + 1), (q i)⁻¹) := by rw [← h2, ← h1]
      _ = 1 := hprod_inv
  -- Step 4: Prefix inequalities on `0 .. m - 1` (identical to `ProductBound.weighted_flag_bound`!)
  let tsub : Fin m → ℝ := fun j => t ⟨j.1, by omega⟩
  have htsub_pos : ∀ j : Fin m, 0 < tsub j := fun j => ht_pos ⟨j.1, by omega⟩
  have htsub_ratio : ∀ j : Fin m, ∀ hj : j.1 + 1 < m, (3 : ℝ) / 4 * tsub j ≤ tsub ⟨j.1 + 1, hj⟩ := by
    intro j hj
    dsimp only [tsub, t]
    rw [hgs_eq_sub j, hgs_eq_sub ⟨j.1 + 1, hj⟩]
    exact hK_kz j hj
  have hpref_sub : ∀ r0 : Fin m,
      prefSum (fun j : Fin m => (flagC (d + 1) j.1 : ℝ)) r0.1 < prefSum tsub r0.1 := by
    intro r0
    have hpref_c : prefSum (fun j : Fin m => (flagC (d + 1) j.1 : ℝ)) r0.1 =
        (flagB (d + 1) (r0.1 + 1) : ℝ) := by
      have h := prefSum_flagC (d + 1) ⟨r0.1, by omega⟩
      have heq : prefSum (fun j : Fin m => (flagC (d + 1) j.1 : ℝ)) r0.1 =
          prefSum (fun j : Fin d => (flagC (d + 1) j.1 : ℝ)) r0.1 := by
        unfold prefSum
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ => (⟨j.1, by omega⟩ : Fin d))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [heq]; simpa using h
    rw [hpref_c]
    let qdim : ℕ := r0.1 + 2
    have hq_le : qdim ≤ d + 1 := by omega
    let colQ : Fin qdim → Fin (d + 1) → ℚ := fun l i => (Zmat i ⟨l.1, by omega⟩ : ℚ)
    let MQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := Zmat.map Int.cast
    have hMQ_det_ne : MQ.det ≠ 0 := by
      have hmap : MQ.det = (Zmat.det : ℚ) := ((Int.castRingHom ℚ).map_det Zmat).symm
      rw [hmap]; intro h0; have hZ0 : Zmat.det = 0 := Int.cast_eq_zero.mp h0
      rw [hZ0, abs_zero] at hZmat_det; omega
    have hcolQ_li : LinearIndependent ℚ colQ := by
      have hfull := Matrix.linearIndependent_cols_of_det_ne_zero hMQ_det_ne
      let emb : Fin qdim ↪ Fin (d + 1) := ⟨fun l => ⟨l.1, by omega⟩, fun a b h =>
        Fin.ext (by simpa using congrArg Fin.val h)⟩
      exact hfull.comp emb emb.injective
    let Vr : Submodule ℚ (Fin (d + 1) → ℚ) := Submodule.span ℚ (Set.range colQ)
    have hVr_dim : Module.finrank ℚ Vr = qdim := by
      rw [finrank_span_eq_card hcolQ_li, Fintype.card_fin]
    have hVr_novan : ∀ i : Fin (d + 1), ∃ y ∈ Vr, y i ≠ 0 := fun i => by
      refine ⟨colQ 0, Submodule.subset_span ⟨0, rfl⟩, ?_⟩
      have h0 : colQ 0 i = (v i : ℚ) := by
        have hZ0 := congrFun hZcol0 i
        dsimp only [Zcol, vR] at hZ0
        have hZ0Z : Zmat i 0 = (v i : ℤ) := by exact_mod_cast hZ0
        dsimp only [colQ]; change (Zmat i 0 : ℚ) = (v i : ℚ); rw [hZ0Z]; simp
      rw [h0]; exact Nat.cast_ne_zero.mpr (ne_of_gt (hv_pos i))
    have hprev_r : ∀ k ≤ (d + 1) + 1 - qdim, LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)) :=
      fun k hk => hprev k (by have := r0.2; dsimp only [qdim] at hk; omega)
    obtain ⟨k, c, yQ, hyQ_mem, hyQ_dist⟩ :=
      exists_separated_on_rational_subspace (by omega) hq_le hprev_r Vr hVr_dim hVr_novan
    have hrep : ∀ j : Fin k, ∃ coeff : Fin qdim → ℚ, yQ j = ∑ l : Fin qdim, coeff l • colQ l := by
      intro j
      have hmem := hyQ_mem j
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      obtain ⟨f, hf⟩ := hmem
      refine ⟨fun l => f l, ?_⟩
      rw [← hf]; exact Finsupp.sum_fintype f (fun l a => a • colQ l) (fun l => zero_smul ℚ (colQ l))
    let coeffQ : Fin k → Fin qdim → ℚ := fun j => Classical.choose (hrep j)
    have hcoeffQ_eq : ∀ j : Fin k, yQ j = ∑ l : Fin qdim, coeffQ j l • colQ l :=
      fun j => Classical.choose_spec (hrep j)
    let a : Fin qdim → ℝ := fun l => ∑ j : Fin k, c j * (coeffQ j l : ℝ)
    have hs_eq : ∀ i : Fin (d + 1),
        (∑ j : Fin k, c j * (yQ j i : ℝ)) =
        a 0 * vR i + ∑ l : Fin (r0.1 + 1), a l.succ * Zcol ⟨l.1 + 1, by omega⟩ i := by
      intro i
      have h1 : (∑ j : Fin k, c j * (yQ j i : ℝ)) = ∑ l : Fin qdim, a l * (colQ l i : ℝ) := by
        have hterm : ∀ j : Fin k, c j * (yQ j i : ℝ) =
            ∑ l : Fin qdim, (c j * (coeffQ j l : ℝ)) * (colQ l i : ℝ) := fun j => by
          rw [hcoeffQ_eq j]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        simp_rw [hterm]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
      rw [h1]
      change (∑ l : Fin ((r0.1 + 1) + 1), a l * (colQ l i : ℝ)) = _
      rw [Fin.sum_univ_succ]
      have hcol0 : (colQ 0 i : ℝ) = vR i := by
        have h0 : Zcol 0 i = vR i := congrFun hZcol0 i
        simpa [colQ, Zcol] using h0
      rw [hcol0]; congr 1
    obtain ⟨kZ, θ, hθ_le, hbabai⟩ := babai_round b (r0.1 + 1) (by omega) (fun l : Fin (r0.1 + 1) => a l.succ)
    let evecS : Fin (d + 1) → ℝ := ∑ l : Fin (r0.1 + 1), (a l.succ - (kZ l : ℝ)) • b ⟨l.1, by omega⟩
    have hevecS_norm : normSq evecS ≤ (1 / 4) * prefSum tsub r0.1 := by
      have hevec_gs : evecS = ∑ l : Fin (r0.1 + 1), θ l • gramSchmidt b ⟨l.1, by omega⟩ := hbabai
      rw [hevec_gs, normSq_sum_orthog]
      · have h1 : (∑ l : Fin (r0.1 + 1), normSq (θ l • gramSchmidt b ⟨l.1, by omega⟩)) ≤
            ∑ l : Fin (r0.1 + 1), (1 / 4) * tsub ⟨l.1, by omega⟩ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [normSq_smul]
          have hsq : (θ l) ^ 2 ≤ 1 / 4 := by
            have h' := sq_le_sq' (by linarith [abs_nonneg (θ l), hθ_le l]) (hθ_le l)
            rw [sq_abs] at h'; linarith
          exact mul_le_mul_of_nonneg_right hsq (normSq_nonneg _)
        rw [← Finset.mul_sum] at h1
        have hpref_t : ∑ l : Fin (r0.1 + 1), tsub ⟨l.1, by omega⟩ = prefSum tsub r0.1 := by
          unfold prefSum; rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun (l : Fin (r0.1 + 1)) _ => (⟨l.1, by omega⟩ : Fin m))
            (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun a1 _ a2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rwa [hpref_t] at h1
      · intro i _ j _ hij
        rw [dotVec_smul_left, dotVec_smul_right, gramSchmidt_orthog hb_li (by
          intro h'; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h')), mul_zero, mul_zero]
    let evec : Fin (d + 1) → ℝ := fun i => rQ i * evecS i
    have hevec_wsq : (∑ i : Fin (d + 1), (evec i) ^ 2 / q i) = normSq evecS := by
      unfold normSq dotVec
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [evec]; rw [mul_pow, hrQ_sq i, mul_div_cancel_left₀ _ (ne_of_gt (hq_pos i)), sq]
    obtain ⟨cshift, hcshift⟩ := exists_shift_abs_le_of_weighted_normSq (Nat.succ_pos d)
      (v := vR) (q := q) (e := evec) (fun i => Nat.cast_pos.mpr (hv_pos i)) hq_pos hpw
    let α : Fin d → ℝ := fun l => Classical.choose (hZ_decomp l)
    have hα_eq : ∀ l : Fin d, ZcolS l.succ = b l + α l • vS := fun l => by
      rw [← hZcolS0]; exact Classical.choose_spec (hZ_decomp l)
    have hZ_unscaled : ∀ l : Fin d, ∀ i : Fin (d + 1),
        Zcol l.succ i = rQ i * b l i + α l * vR i := fun l i => by
      have h1 := congrFun (hα_eq l) i
      dsimp only [ZcolS, vS, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h2 := congrArg (fun x => rQ i * x) h1
      have hL : rQ i * (s i * Zcol l.succ i) = Zcol l.succ i := by rw [← mul_assoc, hrQ_mul_s i, one_mul]
      have hR : rQ i * (b l i + α l * (s i * vR i)) = rQ i * b l i + α l * vR i := by
        calc rQ i * (b l i + α l * (s i * vR i)) = rQ i * b l i + α l * ((rQ i * s i) * vR i) := by ring
          _ = rQ i * b l i + α l * vR i := by rw [hrQ_mul_s i, one_mul]
      linarith
    let τ₀ : ℝ := a 0 + ∑ l : Fin (r0.1 + 1), (a l.succ - (kZ l : ℝ)) * α ⟨l.1, by omega⟩
    let τ : ℝ := τ₀ - cshift
    let mZ : Fin (d + 1) → ℤ := fun i => ∑ l : Fin (r0.1 + 1), kZ l * Zmat i ⟨l.1 + 1, by omega⟩
    have hsplit_s : ∀ i : Fin (d + 1),
        (∑ j : Fin k, c j * (yQ j i : ℝ)) =
        (mZ i : ℝ) + ((v i : ℝ) * τ + (evec i + cshift * vR i)) := fun i => by
      rw [hs_eq i]
      have hmZ_cast : (mZ i : ℝ) = ∑ l : Fin (r0.1 + 1), (kZ l : ℝ) * Zcol ⟨l.1 + 1, by omega⟩ i := by
        dsimp only [mZ, Zcol]; push_cast; rfl
      have hdiff_sum : (∑ l : Fin (r0.1 + 1), a l.succ * Zcol ⟨l.1 + 1, by omega⟩ i) - (mZ i : ℝ) =
          evec i + (∑ l : Fin (r0.1 + 1), (a l.succ - (kZ l : ℝ)) * α ⟨l.1, by omega⟩) * vR i := by
        rw [hmZ_cast, ← Finset.sum_sub_distrib, Finset.sum_mul]
        dsimp only [evec, evecS]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hZl : Zcol ⟨l.1 + 1, by omega⟩ i =
            rQ i * b ⟨l.1, by omega⟩ i + α ⟨l.1, by omega⟩ * vR i := by
          simpa [Fin.succ] using hZ_unscaled ⟨l.1, by omega⟩ i
        rw [hZl]; ring
      dsimp only [τ, τ₀, vR] at hdiff_sum ⊢; linarith
    obtain ⟨i₀, hi₀_lt⟩ := hce_all τ
    have hdist_s : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) ≤
        distToInt (∑ j : Fin k, c j * (yQ j i₀ : ℝ)) := hyQ_dist i₀
    rw [hsplit_s i₀, distToInt_intCast_add] at hdist_s
    have htri : distToInt ((v i₀ : ℝ) * τ + (evec i₀ + cshift * vR i₀)) ≤
        distToInt ((v i₀ : ℝ) * τ) + |evec i₀ + cshift * vR i₀| :=
      le_trans (distToInt_add_le _ _) (add_le_add le_rfl (distToInt_le_abs _))
    have hgap_sub : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) -
        (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) < |evec i₀ + cshift * vR i₀| := by linarith
    have hlhs_eq : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) -
        (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) =
        ((r0.1 + 1 : ℕ) : ℝ) /
          ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r0.1 + 1 : ℕ) : ℝ))) := by
      have hsub_nat : (d + 1) + 2 - qdim = (d + 1 + 1) - (r0.1 + 1) := by dsimp only [qdim]; omega
      rw [hsub_nat]
      have hcast_sub : (((d + 1 + 1) - (r0.1 + 1) : ℕ) : ℝ) =
          (((d + 1 : ℕ) : ℝ) + 1) - ((r0.1 + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast_sub]
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + 1 := by positivity
      have hd2_pos : (0 : ℝ) < (((d + 1 : ℕ) : ℝ) + 1) - ((r0.1 + 1 : ℕ) : ℝ) := by
        have : (r0.1 + 1 : ℝ) < (d + 1 : ℝ) + 1 := by exact_mod_cast (show r0.1 + 1 < d + 2 by omega)
        push_cast at this ⊢; linarith
      field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos]; ring
    rw [hlhs_eq] at hgap_sub
    have hgap_pos : (0 : ℝ) < ((r0.1 + 1 : ℕ) : ℝ) /
        ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r0.1 + 1 : ℕ) : ℝ))) := by
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + 1 := by positivity
      have hd2_pos : (0 : ℝ) < (((d + 1 : ℕ) : ℝ) + 1) - ((r0.1 + 1 : ℕ) : ℝ) := by
        have : (r0.1 + 1 : ℝ) < (d + 1 : ℝ) + 1 := by exact_mod_cast (show r0.1 + 1 < d + 2 by omega)
        push_cast at this ⊢; linarith
      positivity
    have hsq_lt : (((r0.1 + 1 : ℕ) : ℝ) /
        ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r0.1 + 1 : ℕ) : ℝ)))) ^ 2 <
        (evec i₀ + cshift * vR i₀) ^ 2 := by
      have h1 := sq_lt_sq' (by linarith [abs_nonneg (evec i₀ + cshift * vR i₀)]) hgap_sub
      rwa [sq_abs] at h1
    have hle_shift : (evec i₀ + cshift * vR i₀) ^ 2 ≤ normSq evecS := by
      have h1 := hcshift i₀
      rw [hevec_wsq] at h1
      have h2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (normSq evecS), abs_nonneg (evec i₀ + cshift * vR i₀)]) h1
      rw [sq_abs, Real.sq_sqrt (normSq_nonneg evecS)] at h2
      exact h2
    have hflagB_eq : (flagB (d + 1) (r0.1 + 1) : ℝ) =
        4 * (((r0.1 + 1 : ℕ) : ℝ) /
          ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r0.1 + 1 : ℕ) : ℝ)))) ^ 2 := by
      unfold flagB; push_cast; ring
    rw [hflagB_eq]
    linarith [hsq_lt, hle_shift, hevecS_norm]
  -- Apply `prod_gt_of_strict_prefix_and_ratio` to the first `m` Gram–Schmidt lengths!
  have hprod_sub_gt : (flagKSub (d + 1) r : ℝ) < ∏ j : Fin m, tsub j := by
    have hKsub_eq : (flagKSub (d + 1) r : ℝ) = ∏ j : Fin m, (flagC (d + 1) j.1 : ℝ) := by
      unfold flagKSub
      have hsub : d + 1 - 1 - r = m := by omega
      rw [Rat.cast_prod]
      refine Finset.prod_bij (fun j _ => (⟨j.1, by omega⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hKsub_eq]
    exact prod_gt_of_strict_prefix_and_ratio hm1
      (fun j => Rat.cast_pos.mpr (hc_pos ⟨j.1, by omega⟩))
      (fun j hj => by
        have h := hc_ratio ⟨j.1, by omega⟩ (by dsimp; omega)
        have hR := Rat.cast_le (K := ℝ).mpr h
        simpa [Rat.cast_mul, Rat.cast_div] using hR)
      htsub_pos htsub_ratio hpref_sub
  -- Step 5: Dual Gram–Schmidt determinant identity on the LAST `r` indices!
  let u : Fin r → Fin (d + 1) → ℝ := fun a i => rQ i * (h a i : ℝ)
  have hu_orth_vS : ∀ a : Fin r, dotVec (u a) vS = 0 := fun a => by
    unfold dotVec
    have h1 : (∑ i : Fin (d + 1), u a i * vS i) = ∑ i : Fin (d + 1), (h a i : ℝ) * (v i : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [u, vS, vR]
      calc rQ i * (h a i : ℝ) * (s i * (v i : ℝ)) = (rQ i * s i) * ((h a i : ℝ) * (v i : ℝ)) := by ring
        _ = (h a i : ℝ) * (v i : ℝ) := by rw [hrQ_mul_s i, one_mul]
    rw [h1]
    have hZ := hh_orth a
    have hR : ((∑ i : Fin (d + 1), h a i * (v i : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hZ
    simpa [Int.cast_sum, Int.cast_mul] using hR
  have hu_dot_b : ∀ (a : Fin r) (j : Fin d), dotVec (u a) (b j) = ((A * T) a j : ℝ) := by
    intro a j
    obtain ⟨α, hα⟩ := hZ_decomp j
    have hb_eq : b j = ZcolS j.succ - α • vS := by rw [← hZcolS0]; exact eq_sub_of_add_eq hα.symm
    rw [hb_eq, dotVec_sub_right, dotVec_smul_right, hu_orth_vS a, mul_zero, sub_zero]
    unfold dotVec
    have h1 : (∑ i : Fin (d + 1), u a i * ZcolS j.succ i) =
        ∑ i : Fin (d + 1), (h a i : ℝ) * (Zmat i j.succ : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [u, ZcolS, Zcol]
      calc rQ i * (h a i : ℝ) * (s i * (Zmat i j.succ : ℝ))
          = (rQ i * s i) * ((h a i : ℝ) * (Zmat i j.succ : ℝ)) := by ring
        _ = (h a i : ℝ) * (Zmat i j.succ : ℝ) := by rw [hrQ_mul_s i, one_mul]
    rw [h1]
    have hZ : ∑ i : Fin (d + 1), h a i * Zmat i j.succ = (A * T) a j := by
      simp_rw [hZmat_succ j]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [A]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ((∑ i : Fin (d + 1), h a i * Zmat i j.succ : ℤ) : ℝ) = ((A * T) a j : ℝ) :=
      congrArg Int.cast hZ
    simpa [Int.cast_sum, Int.cast_mul] using hR
  have hAT_left : ∀ (a : Fin r) (j : Fin m), (A * T) a ⟨j.1, by omega⟩ = 0 := by
    intro a j
    dsimp only [T]
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hKblock_left k j]
    split_ifs with hk
    · rw [hU_zero a ⟨k.1, hk⟩, zero_mul]
    · rw [mul_zero]
  have hu_orth_b_left : ∀ (a : Fin r) (j : Fin m), dotVec (u a) (b ⟨j.1, by omega⟩) = 0 := fun a j => by
    rw [hu_dot_b a ⟨j.1, by omega⟩, hAT_left a j, Int.cast_zero]
  have hu_orth_gs_left : ∀ (a : Fin r) (j : Fin m),
      dotVec (u a) (gramSchmidt b ⟨j.1, by omega⟩) = 0 := by
    intro a
    suffices ∀ k (hk : k < m), dotVec (u a) (gramSchmidt b ⟨k, by omega⟩) = 0 by
      intro j; exact this j.1 j.2
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rw [gramSchmidt_eq, dotVec_sub_right, hu_orth_b_left a ⟨k, hk⟩, zero_sub, neg_eq_zero,
        dotVec_sum_right]
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs with hlt
      · have hlt' : l.1 < k := hlt
        rw [dotVec_smul_right, ih l.1 hlt' (by omega), mul_zero]
      · exact dotVec_zero_right _
  -- Orthogonal basis `g = Fin.cons vS (gramSchmidt b)` of `ℝ^{d+1}` => Parseval for `u a, u b`!
  let g : Fin (d + 1) → Fin (d + 1) → ℝ := Fin.cons vS (gramSchmidt b)
  have hgs_vS : ∀ k : Fin d, dotVec (gramSchmidt b k) vS = 0 := by
    suffices ∀ c (hc : c < d), dotVec (gramSchmidt b ⟨c, hc⟩) vS = 0 by
      intro k; exact this k.1 k.2
    intro c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro hc
      rw [gramSchmidt_eq, dotVec_sub_left]
      have hbk : dotVec (b ⟨c, hc⟩) vS = 0 := by rw [← hZcolS0]; exact hb_orth0 ⟨c, hc⟩
      rw [hbk, zero_sub, neg_eq_zero, dotVec_sum_left]
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs with hlt
      · rw [dotVec_smul_left, ih l.1 hlt l.2, mul_zero]
      · exact dotVec_zero_left _
  have hg_orth : ∀ p q' : Fin (d + 1), p ≠ q' → dotVec (g p) (g q') = 0 := by
    intro p q' hpq
    cases p using Fin.cases with
    | zero =>
      cases q' using Fin.cases with
      | zero => exact (hpq rfl).elim
      | succ j =>
        simp only [g, Fin.cons_zero, Fin.cons_succ]
        rw [dotVec_comm]
        exact hgs_vS j
    | succ i =>
      cases q' using Fin.cases with
      | zero =>
        simp only [g, Fin.cons_zero, Fin.cons_succ]
        exact hgs_vS i
      | succ j =>
        simp only [g, Fin.cons_succ]
        exact gramSchmidt_orthog hb_li (fun h => hpq (congrArg Fin.succ h))
  have hg_pos : ∀ p : Fin (d + 1), 0 < normSq (g p) := fun p => by
    cases p using Fin.cases with
    | zero => exact hvS_norm_pos
    | succ j => exact ht_pos j
  have hg_li : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hdot := congrArg (fun x => dotVec x (g p)) hc
    rw [dotVec_sum_left, dotVec_zero_left] at hdot
    have hsingle : (∑ q' : Fin (d + 1), dotVec (c q' • g q') (g p)) = c p * normSq (g p) := by
      rw [Finset.sum_eq_single p]
      · rw [dotVec_smul_left]; rfl
      · intro q' _ hqp; rw [dotVec_smul_left, hg_orth q' p hqp, mul_zero]
      · intro hp; exact (hp (Finset.mem_univ p)).elim
    rw [hsingle] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right (ne_of_gt (hg_pos p))
  have hg_span : Submodule.span ℝ (Set.range g) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hg_li, Module.finrank_fin_fun, Fintype.card_fin]
  have hu_expand : ∀ a : Fin r,
      u a = ∑ l : Fin r, (dotVec (u a) (gramSchmidt b ⟨m + l.1, by omega⟩) / t ⟨m + l.1, by omega⟩) •
        gramSchmidt b ⟨m + l.1, by omega⟩ := by
    intro a
    have hmem : u a ∈ Submodule.span ℝ (Set.range g) := hg_span ▸ Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨f, hf⟩ := hmem
    have hu_eq : u a = ∑ p : Fin (d + 1), f p • g p := by
      rw [← hf]; exact Finsupp.sum_fintype f (fun p x => x • g p) (fun _ => zero_smul ℝ _)
    have hf_val : ∀ p : Fin (d + 1), f p = dotVec (u a) (g p) / normSq (g p) := fun p => by
      have hdot : dotVec (u a) (g p) = f p * normSq (g p) := by
        rw [hu_eq, dotVec_sum_left, Finset.sum_eq_single p]
        · rw [dotVec_smul_left]; rfl
        · intro q' _ hqp; rw [dotVec_smul_left, hg_orth q' p hqp, mul_zero]
        · intro hp; exact (hp (Finset.mem_univ p)).elim
      exact (eq_div_iff (ne_of_gt (hg_pos p))).mpr hdot.symm
    have hf0 : f 0 = 0 := by
      rw [hf_val 0]; simp only [g, Fin.cons_zero]; rw [hu_orth_vS a, zero_div]
    have hsplit_d : (∑ j : Fin d, f j.succ • g j.succ) =
        ∑ l : Fin r, f (Fin.succ ⟨m + l.1, by omega⟩) • gramSchmidt b ⟨m + l.1, by omega⟩ := by
      have hfilt_d : (∑ j : Fin d, f j.succ • g j.succ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => m ≤ j.1), f j.succ • g j.succ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rfl
        · have hjlt : j.1 < m := by omega
          have hfj : f j.succ = 0 := by
            rw [hf_val j.succ]; simp only [g, Fin.cons_succ]
            have hjeq : j = ⟨j.1, by omega⟩ := Fin.ext rfl
            rw [hjeq, hu_orth_gs_left a ⟨j.1, hjlt⟩, zero_div]
          rw [hfj, zero_smul]
      rw [hfilt_d]
      refine Finset.sum_bij (fun j hj => ⟨j.1 - m, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a1 ha1 a2 ha2 h => Fin.ext (by
          have h1 := (Finset.mem_filter.mp ha1).2
          have h2 := (Finset.mem_filter.mp ha2).2
          have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun l _ => ⟨⟨m + l.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun j hj => by
          have hjm := (Finset.mem_filter.mp hj).2
          have hidx : (⟨m + (j.1 - m), by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
          simp [g, hidx])
    calc u a = ∑ p : Fin (d + 1), f p • g p := hu_eq
      _ = f 0 • g 0 + ∑ j : Fin d, f j.succ • g j.succ := Fin.sum_univ_succ _
      _ = ∑ l : Fin r, f (Fin.succ ⟨m + l.1, by omega⟩) • gramSchmidt b ⟨m + l.1, by omega⟩ := by
          rw [hf0, zero_smul, zero_add, hsplit_d]
      _ = ∑ l : Fin r, (dotVec (u a) (gramSchmidt b ⟨m + l.1, by omega⟩) / t ⟨m + l.1, by omega⟩) •
            gramSchmidt b ⟨m + l.1, by omega⟩ := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hf_val]; simp only [g, Fin.cons_succ]; rfl
  -- Define `C_{a, l} = dotVec (u a) (b_{m+l}^*)`, `B_{a, l} = (A * T) a (m + l) ∈ ℤ`
  let C : Matrix (Fin r) (Fin r) ℝ := fun a l => dotVec (u a) (gramSchmidt b ⟨m + l.1, by omega⟩)
  let B : Matrix (Fin r) (Fin r) ℤ := fun a l => (A * T) a ⟨m + l.1, by omega⟩
  let L : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun l1 l2 =>
      if l1 < l2 then gsCoeff b ⟨m + l2.1, by omega⟩ ⟨m + l1.1, by omega⟩
      else if l1 = l2 then 1 else 0
  have hL_ut : L.BlockTriangular id := by
    intro l1 l2 hgt
    have h1 : ¬ l1 < l2 := not_lt_of_gt hgt
    have h2 : l1 ≠ l2 := ne_of_gt hgt
    simp [L, h1, h2]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL_ut]
    exact Finset.prod_eq_one fun l _ => by simp [L]
  have hB_eq_CL : B.map (Int.cast : ℤ → ℝ) = C * L := by
    ext a l2
    change ((A * T) a ⟨m + l2.1, by omega⟩ : ℝ) = ∑ l1 : Fin r, C a l1 * L l1 l2
    rw [← hu_dot_b a ⟨m + l2.1, by omega⟩, eq_sum_gramSchmidt b ⟨m + l2.1, by omega⟩,
      dotVec_add_right, dotVec_sum_right]
    have hsum_split :
        (∑ j : Fin d, dotVec (u a)
          (if j.1 < m + l2.1 then gsCoeff b ⟨m + l2.1, by omega⟩ j • gramSchmidt b j else 0)) =
        ∑ l1 ∈ Finset.univ.filter (fun l1 : Fin r => l1 < l2),
          C a l1 * gsCoeff b ⟨m + l2.1, by omega⟩ ⟨m + l1.1, by omega⟩ := by
      have hfilt :
          (∑ j : Fin d, dotVec (u a)
            (if j.1 < m + l2.1 then gsCoeff b ⟨m + l2.1, by omega⟩ j • gramSchmidt b j else 0)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => m ≤ j.1 ∧ j.1 < m + l2.1),
            dotVec (u a) (gsCoeff b ⟨m + l2.1, by omega⟩ j • gramSchmidt b j) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : j.1 < m + l2.1
        · by_cases hmj : m ≤ j.1
          · simp [hlt, hmj]
          · have hjlt : j.1 < m := by omega
            simp only [hlt, ↓reduceIte, hmj, false_and, dotVec_smul_right]
            have hjeq : j = ⟨j.1, by omega⟩ := Fin.ext rfl
            rw [hjeq, hu_orth_gs_left a ⟨j.1, hjlt⟩, mul_zero]
        · simp [hlt, dotVec_zero_right]
      rw [hfilt]
      refine Finset.sum_bij (fun j hj => ⟨j.1 - m, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hj).2; change j.1 - m < l2.1; omega⟩)
        (fun a1 ha1 a2 ha2 h => Fin.ext (by
          have h1 := (Finset.mem_filter.mp ha1).2.1
          have h2 := (Finset.mem_filter.mp ha2).2.1
          have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun l1 hl1 => ⟨⟨m + l1.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, by
            have : l1.1 < l2.1 := (Finset.mem_filter.mp hl1).2; dsimp; omega⟩⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun j hj => by
          have h1 := (Finset.mem_filter.mp hj).2.1
          have hidx : (⟨m + (j.1 - m), by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
          rw [dotVec_smul_right]; dsimp only [C]; rw [hidx]; ring)
    rw [hsum_split]
    have hCL_split : (∑ l1 : Fin r, C a l1 * L l1 l2) =
        C a l2 + ∑ l1 ∈ Finset.univ.filter (fun l1 : Fin r => l1 < l2),
          C a l1 * gsCoeff b ⟨m + l2.1, by omega⟩ ⟨m + l1.1, by omega⟩ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l2)]
      have hl22 : L l2 l2 = 1 := by simp [L]
      rw [hl22, mul_one]; congr 1
      rw [Finset.sum_filter]
      have h1 : (∑ l1 ∈ Finset.univ.erase l2, C a l1 * L l1 l2) =
          ∑ l1 : Fin r, if l1 = l2 then 0 else C a l1 * L l1 l2 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l2)]
        simp only [↓reduceIte, add_zero]
        exact Finset.sum_congr rfl fun l1 hl1 => by simp [Finset.ne_of_mem_erase hl1]
      rw [h1]
      refine Finset.sum_congr rfl fun l1 _ => ?_
      by_cases hlt : l1 < l2
      · simp [L, ne_of_lt hlt, hlt]
      · by_cases heq : l1 = l2
        · simp [heq]
        · simp [L, heq, hlt]
    rw [hCL_split]
  -- Prove `B.det ≠ 0` from `hh_li`!
  have hBmap_det : (B.map (Int.cast : ℤ → ℝ)).det = (B.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det B).symm
  have hB_det_ne : B.det ≠ 0 := by
    intro hB0
    have hBR0 : (B.map (Int.cast : ℤ → ℝ)).det = 0 := by rw [hBmap_det, hB0, Int.cast_zero]
    have hC0 : C.det = 0 := by
      rw [hB_eq_CL, Matrix.det_mul, hL_det, mul_one] at hBR0; exact hBR0
    have hCT0 : Cᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hC0
    have hnotinj : ¬ Function.Injective Cᵀ.mulVec := by
      intro hinj
      have hu := Matrix.isUnit_iff_isUnit_det Cᵀ |>.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
      rw [hCT0] at hu
      exact not_isUnit_zero hu
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨x, y, hxy, hne_xy⟩ := hnotinj
    let c : Fin r → ℝ := x - y
    have hc_ne : c ≠ 0 := sub_ne_zero.mpr hne_xy
    have hcC : Cᵀ.mulVec c = 0 := by
      dsimp only [c]; rw [Matrix.mulVec_sub, hxy, sub_self]
    have ha0_ex : ∃ a0 : Fin r, c a0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hc_ne (funext hall)
    obtain ⟨a0, ha0⟩ := ha0_ex
    have hcu : ∑ a : Fin r, c a • u a = 0 := by
      have h1 : ∑ a : Fin r, c a • u a =
          ∑ l : Fin r, ((∑ a : Fin r, c a * C a l) / t ⟨m + l.1, by omega⟩) •
            gramSchmidt b ⟨m + l.1, by omega⟩ := by
        calc ∑ a : Fin r, c a • u a
            = ∑ a : Fin r, c a • ∑ l : Fin r, (C a l / t ⟨m + l.1, by omega⟩) •
                gramSchmidt b ⟨m + l.1, by omega⟩ := by
              refine Finset.sum_congr rfl fun a _ => by rw [hu_expand a]
          _ = ∑ a : Fin r, ∑ l : Fin r, (c a * (C a l / t ⟨m + l.1, by omega⟩)) •
                gramSchmidt b ⟨m + l.1, by omega⟩ := by
              refine Finset.sum_congr rfl fun a _ => by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun l _ => by rw [smul_smul]
          _ = ∑ l : Fin r, ∑ a : Fin r, (c a * (C a l / t ⟨m + l.1, by omega⟩)) •
                gramSchmidt b ⟨m + l.1, by omega⟩ := Finset.sum_comm
          _ = ∑ l : Fin r, ((∑ a : Fin r, c a * C a l) / t ⟨m + l.1, by omega⟩) •
                gramSchmidt b ⟨m + l.1, by omega⟩ := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.sum_smul]
              congr 1
              rw [div_eq_mul_inv, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => by rw [div_eq_mul_inv]; ring
      rw [h1]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hcl : ∑ a : Fin r, c a * C a l = 0 := by
        have hl := congrFun hcC l
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hl
        refine Eq.trans ?_ hl
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hcl, zero_div, zero_smul]
    have hch : ∑ a : Fin r, c a • (fun i => (h a i : ℝ)) = 0 := by
      funext i
      have hi := congrFun hcu i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u] at hi ⊢
      have hfac : rQ i * (∑ a : Fin r, c a * (h a i : ℝ)) = 0 := by
        rw [Finset.mul_sum]
        refine Eq.trans ?_ hi
        exact Finset.sum_congr rfl fun a _ => by ring
      exact (mul_eq_zero.mp hfac).resolve_left (ne_of_gt (hrQ_pos i))
    exact ha0 (Fintype.linearIndependent_iff.mp hh_li c hch a0)
  -- Express `H * diag(q) * Hᵀ = C * diag(1/t_{m+l}) * Cᵀ` and take determinants!
  let HQHt : Matrix (Fin r) (Fin r) ℝ :=
    ((Matrix.of fun a i => (h a i : ℝ)) * Matrix.diagonal q) * (Matrix.of fun a i => (h a i : ℝ))ᵀ
  let Dinv : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun l : Fin r => (t ⟨m + l.1, by omega⟩)⁻¹)
  have hHQHt_eq : HQHt = C * Dinv * Cᵀ := by
    ext a b'
    have hLhs : HQHt a b' = dotVec (u a) (u b') := by
      dsimp only [HQHt, u, dotVec]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal, Matrix.of_apply, Matrix.transpose_apply, Matrix.of_apply]
      calc (h a i : ℝ) * q i * (h b' i : ℝ) = (rQ i) ^ 2 * (h a i : ℝ) * (h b' i : ℝ) := by rw [hrQ_sq i]; ring
        _ = (rQ i * (h a i : ℝ)) * (rQ i * (h b' i : ℝ)) := by ring
    rw [hLhs, hu_expand a, hu_expand b', dotVec_sum_left]
    simp_rw [dotVec_sum_right, dotVec_smul_left, dotVec_smul_right]
    have hdiag : ∀ l1 : Fin r,
        (∑ l2 : Fin r,
          (C a l1 / t ⟨m + l1.1, by omega⟩) *
            ((C b' l2 / t ⟨m + l2.1, by omega⟩) *
              dotVec (gramSchmidt b ⟨m + l1.1, by omega⟩) (gramSchmidt b ⟨m + l2.1, by omega⟩))) =
        C a l1 * (t ⟨m + l1.1, by omega⟩)⁻¹ * C b' l1 := fun l1 => by
      rw [Finset.sum_eq_single l1]
      · have hpos := ht_pos ⟨m + l1.1, by omega⟩
        change (C a l1 / t ⟨m + l1.1, by omega⟩) * ((C b' l1 / t ⟨m + l1.1, by omega⟩) * t ⟨m + l1.1, by omega⟩) = _
        field_simp [ne_of_gt hpos]
      · intro l2 _ hl
        have hne : (⟨m + l1.1, by omega⟩ : Fin d) ≠ ⟨m + l2.1, by omega⟩ := fun h' =>
          hl (Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)).symm
        rw [gramSchmidt_orthog hb_li hne, mul_zero, mul_zero]
      · intro hl1; exact (hl1 (Finset.mem_univ l1)).elim
    refine Eq.trans (Finset.sum_congr rfl fun l1 _ => hdiag l1) ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l1 _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hHQHt_det : HQHt.det * (∏ l : Fin r, t ⟨m + l.1, by omega⟩) = ((B.det : ℝ) ^ 2) := by
    have hCdet : C.det = (B.det : ℝ) := by
      have h1 := congrArg Matrix.det hB_eq_CL
      rw [Matrix.det_mul, hL_det, mul_one, hBmap_det] at h1
      exact h1.symm
    rw [hHQHt_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hCdet]
    have hprod_inv : (∏ l : Fin r, (t ⟨m + l.1, by omega⟩)⁻¹) * (∏ l : Fin r, t ⟨m + l.1, by omega⟩) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun l _ => inv_mul_cancel₀ (ne_of_gt (ht_pos ⟨m + l.1, by omega⟩))
    calc (B.det : ℝ) * (∏ l : Fin r, (t ⟨m + l.1, by omega⟩)⁻¹) * (B.det : ℝ) *
          (∏ l : Fin r, t ⟨m + l.1, by omega⟩)
        = (B.det : ℝ) ^ 2 *
          ((∏ l : Fin r, (t ⟨m + l.1, by omega⟩)⁻¹) * (∏ l : Fin r, t ⟨m + l.1, by omega⟩)) := by ring
      _ = (B.det : ℝ) ^ 2 := by rw [hprod_inv, mul_one]
  have hB_sq_ge1 : (1 : ℝ) ≤ (B.det : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ B.det * B.det := by
      have habs : (1 : ℤ) ≤ |B.det| := Int.one_le_abs hB_det_ne
      nlinarith [sq_abs B.det]
    have h2 : (1 : ℝ) ≤ ((B.det * B.det : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [sq] using h2
  have hprod_split : (∏ j : Fin d, t j) = (∏ j : Fin m, tsub j) * (∏ l : Fin r, t ⟨m + l.1, by omega⟩) := by
    have h1 : (∏ j : Fin d, t j) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < m), t j) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin d => ¬ j.1 < m), t j) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin d => j.1 < m) t).symm
    rw [h1]
    congr 1
    · refine Finset.prod_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.prod_bij (fun j hj => ⟨j.1 - m, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun l _ => ⟨⟨m + l.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          congr 1; exact Fin.ext (by dsimp; omega))
  -- Combine `hdet_id`, `hprod_split`, `hprod_sub_gt`, and `hHQHt_det ≥ 1`!
  have htail_pos : 0 < ∏ l : Fin r, t ⟨m + l.1, by omega⟩ :=
    Finset.prod_pos fun l _ => ht_pos ⟨m + l.1, by omega⟩
  have hQ_pos : 0 < (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) :=
    mul_pos (Finset.prod_pos fun i _ => hq_pos i) (by rw [← hvS_norm_eq]; exact hvS_norm_pos)
  have hstep1 : (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
      (flagKSub (d + 1) r : ℝ) * (∏ l : Fin r, t ⟨m + l.1, by omega⟩) < 1 := by
    calc (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
          (flagKSub (d + 1) r : ℝ) * (∏ l : Fin r, t ⟨m + l.1, by omega⟩)
        < (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
          (∏ j : Fin m, tsub j) * (∏ l : Fin r, t ⟨m + l.1, by omega⟩) := by
          have h1 := mul_lt_mul_of_pos_left hprod_sub_gt hQ_pos
          exact mul_lt_mul_of_pos_right h1 htail_pos
      _ = (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
          (∏ j : Fin d, t j) := by rw [hprod_split]; ring
      _ = 1 := hdet_id
  have hstep2 : (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
      (flagKSub (d + 1) r : ℝ) * (∏ l : Fin r, t ⟨m + l.1, by omega⟩) <
      HQHt.det * (∏ l : Fin r, t ⟨m + l.1, by omega⟩) := by
    linarith [hHQHt_det, hB_sq_ge1]
  exact lt_of_mul_lt_mul_right hstep2 (le_of_lt htail_pos)

end DualSublattice

/-! ### Section 3: Reduced Shape Factor `H_{0,r}` (`ellipsoid_bound_of_dual_sublattice`) -/

section ReducedShapeFactor

/-- Derivative numerator polynomial for `(n² - 2nx - x²)^n / ((shapeQ x)^r * (n - 2x)^(2(n-1)))`
(divided by `2`): degree 4 in `x`. -/
def pairU2DerivPoly (n r : ℕ) (x : ℝ) : ℝ :=
  (-((n : ℝ) * ((n : ℝ) + x))) * shapeQ x * ((n : ℝ) - 2 * x) -
    (r : ℝ) * (1 - x) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) * ((n : ℝ) - 2 * x) +
    (2 * (n : ℝ) - 2) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) * shapeQ x

/-- Single-bracket unimodal helper for
`C * (shapeQ x)^r * (n - 2x)^(2(n-1)) ≤ (n² - 2nx - x²)^n` on `(0, 1]`. -/
theorem pair_u2_bound_of_bracket {n r : ℕ} {C : ℚ} {zl zh : ℝ}
    (hn : 3 ≤ n) (hr : 1 ≤ r) (hC_nn : (0 : ℝ) ≤ (C : ℝ))
    (hzl0 : 0 < zl) (hzlh : zl ≤ zh) (hzh1 : zh ≤ 1)
    (hneg : ∀ x : ℝ, 0 ≤ x → x ≤ zl → pairU2DerivPoly n r x ≤ 0)
    (hpos : ∀ x : ℝ, zh ≤ x → x ≤ 1 → 0 ≤ pairU2DerivPoly n r x)
    (hbox : (C : ℝ) * (shapeQ zh) ^ r * ((n : ℝ) - 2 * zl) ^ (2 * (n - 1)) ≤
      ((n : ℝ) ^ 2 - 2 * (n : ℝ) * zh - zh ^ 2) ^ n) :
    ∀ x : ℝ, 0 < x → x ≤ 1 →
      (C : ℝ) * (shapeQ x) ^ r * ((n : ℝ) - 2 * x) ^ (2 * (n - 1)) ≤
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ n := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hQpos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < shapeQ x := fun x hx0 hx1 => by
    unfold shapeQ; nlinarith
  have hLpos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < (n : ℝ) - 2 * x := fun x _ hx1 => by linarith
  have hApos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < (n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2 := fun x hx0 hx1 => by
    nlinarith
  let f : ℝ → ℝ := fun x =>
    ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ n /
      ((shapeQ x) ^ r * ((n : ℝ) - 2 * x) ^ (2 * (n - 1)))
  let f' : ℝ → ℝ := fun x =>
    2 * (((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ (n - 1) /
      ((shapeQ x) ^ (r + 1) * ((n : ℝ) - 2 * x) ^ (2 * (n - 1) + 1))) *
      pairU2DerivPoly n r x
  have hderiv : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → HasDerivAt f (f' x) x := by
    intro x hx0 hx1
    obtain ⟨n', hn'⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨r', hr'⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have hA_d : HasDerivAt (fun t : ℝ => (n : ℝ) ^ 2 - 2 * (n : ℝ) * t - t ^ 2) (-2 * (n : ℝ) - 2 * x) x := by
      have h := ((hasDerivAt_const x ((n : ℝ) ^ 2)).sub ((hasDerivAt_id x).const_mul (2 * (n : ℝ)))).sub
        (hasDerivAt_pow 2 x)
      convert h using 1
      · funext t; simp
      · norm_num
    have hQ_d : HasDerivAt shapeQ (2 - 2 * x) x := hasDerivAt_shapeQ x
    have hL_d : HasDerivAt (fun t : ℝ => (n : ℝ) - 2 * t) (-2) x := by
      have h := (hasDerivAt_const x (n : ℝ)).sub ((hasDerivAt_id x).const_mul 2)
      convert h using 1
      · funext t; simp
      · ring
    have hnum_d := hA_d.pow n
    have hden_d := (hQ_d.pow r).mul (hL_d.pow (2 * (n - 1)))
    have hden_ne : (shapeQ x) ^ r * ((n : ℝ) - 2 * x) ^ (2 * (n - 1)) ≠ 0 :=
      ne_of_gt (mul_pos (pow_pos (hQpos x hx0 hx1) r) (pow_pos (hLpos x hx0 hx1) _))
    convert hnum_d.div hden_d hden_ne using 1
    have hQp : shapeQ x ≠ 0 := ne_of_gt (hQpos x hx0 hx1)
    have hLp : (n : ℝ) - 2 * x ≠ 0 := ne_of_gt (hLpos x hx0 hx1)
    have hAp : (n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2 ≠ 0 := ne_of_gt (hApos x hx0 hx1)
    have hA_pow : ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ n =
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ (n - 1) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hQ_pow : (shapeQ x) ^ r = (shapeQ x) ^ (r - 1) * shapeQ x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hL_pow : ((n : ℝ) - 2 * x) ^ (2 * (n - 1)) =
        ((n : ℝ) - 2 * x) ^ (2 * (n - 1) - 1) * ((n : ℝ) - 2 * x) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    dsimp only [f', pairU2DerivPoly]
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [pow_succ (shapeQ x) r, pow_succ ((n : ℝ) - 2 * x) (2 * (n - 1))]
    rw [hA_pow, hQ_pow, hL_pow]
    push_cast
    rw [hcast_n1]
    field_simp [hQp, hLp, hAp]
    ring
  have hbox_on : ∀ x : ℝ, zl ≤ x → x ≤ zh →
      (C : ℝ) * (shapeQ x) ^ r * ((n : ℝ) - 2 * x) ^ (2 * (n - 1)) ≤
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ n := by
    intro x hxl hxh
    have hQ_le : (shapeQ x) ^ r ≤ (shapeQ zh) ^ r :=
      pow_le_pow_left₀ (le_of_lt (hQpos x (by linarith) (by linarith))) (shapeQ_mono hxh hzh1) r
    have hL_le : ((n : ℝ) - 2 * x) ^ (2 * (n - 1)) ≤ ((n : ℝ) - 2 * zl) ^ (2 * (n - 1)) :=
      pow_le_pow_left₀ (le_of_lt (hLpos x (by linarith) (by linarith))) (by linarith) _
    have hA_le : ((n : ℝ) ^ 2 - 2 * (n : ℝ) * zh - zh ^ 2) ^ n ≤
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ n :=
      pow_le_pow_left₀ (le_of_lt (hApos zh (by linarith) hzh1)) (by nlinarith) n
    have h1 : (shapeQ x) ^ r * ((n : ℝ) - 2 * x) ^ (2 * (n - 1)) ≤
        (shapeQ zh) ^ r * ((n : ℝ) - 2 * zl) ^ (2 * (n - 1)) :=
      mul_le_mul hQ_le hL_le (pow_nonneg (le_of_lt (hLpos x (by linarith) (by linarith))) _)
        (pow_nonneg (le_of_lt (hQpos zh (by linarith) hzh1)) _)
    calc (C : ℝ) * (shapeQ x) ^ r * ((n : ℝ) - 2 * x) ^ (2 * (n - 1))
        = (C : ℝ) * ((shapeQ x) ^ r * ((n : ℝ) - 2 * x) ^ (2 * (n - 1))) := by ring
      _ ≤ (C : ℝ) * ((shapeQ zh) ^ r * ((n : ℝ) - 2 * zl) ^ (2 * (n - 1))) :=
          mul_le_mul_of_nonneg_left h1 hC_nn
      _ = (C : ℝ) * (shapeQ zh) ^ r * ((n : ℝ) - 2 * zl) ^ (2 * (n - 1)) := by ring
      _ ≤ ((n : ℝ) ^ 2 - 2 * (n : ℝ) * zh - zh ^ 2) ^ n := hbox
      _ ≤ ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ n := hA_le
  have hC_zl : (C : ℝ) ≤ f zl := by
    rw [le_div_iff₀ (mul_pos (pow_pos (hQpos zl (le_of_lt hzl0) (le_trans hzlh hzh1)) r)
      (pow_pos (hLpos zl (le_of_lt hzl0) (le_trans hzlh hzh1)) _))]
    have h := hbox_on zl le_rfl hzlh
    simpa [mul_assoc] using h
  have hC_zh : (C : ℝ) ≤ f zh := by
    rw [le_div_iff₀ (mul_pos (pow_pos (hQpos zh (by linarith) hzh1) r)
      (pow_pos (hLpos zh (by linarith) hzh1) _))]
    have h := hbox_on zh hzlh le_rfl
    simpa [mul_assoc] using h
  have hanti : AntitoneOn f (Set.Icc 0 zl) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 zl)
      (fun x hx => (hderiv x hx.1 (le_trans hx.2 (le_trans hzlh hzh1))).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hderiv x (le_of_lt hx.1) (le_trans (le_of_lt hx.2) (le_trans hzlh hzh1))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        have hx0 := le_of_lt hx.1
        have hx1 := le_trans (le_of_lt hx.2) (le_trans hzlh hzh1)
        rw [(hderiv x hx0 hx1).deriv]
        have hfac_nn : 0 ≤ 2 * (((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ (n - 1) /
            ((shapeQ x) ^ (r + 1) * ((n : ℝ) - 2 * x) ^ (2 * (n - 1) + 1))) := by
          have := hApos x hx0 hx1
          have := hQpos x hx0 hx1
          have := hLpos x hx0 hx1
          positivity
        exact mul_nonpos_of_nonneg_of_nonpos hfac_nn (hneg x hx0 (le_of_lt hx.2)))
  have hmono : MonotoneOn f (Set.Icc zh 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc zh 1)
      (fun x hx => (hderiv x (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hderiv x (by linarith [hx.1]) (le_of_lt hx.2)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        have hx0 : 0 ≤ x := by linarith [hx.1]
        have hx1 := le_of_lt hx.2
        rw [(hderiv x hx0 hx1).deriv]
        have hfac_nn : 0 ≤ 2 * (((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ (n - 1) /
            ((shapeQ x) ^ (r + 1) * ((n : ℝ) - 2 * x) ^ (2 * (n - 1) + 1))) := by
          have := hApos x hx0 hx1
          have := hQpos x hx0 hx1
          have := hLpos x hx0 hx1
          positivity
        exact mul_nonneg hfac_nn (hpos x (le_of_lt hx.1) hx1))
  intro x hx0 hx1
  by_cases h1 : x ≤ zl
  · have hfx : (C : ℝ) ≤ f x := le_trans hC_zl (hanti ⟨le_of_lt hx0, h1⟩ ⟨le_of_lt hzl0, le_rfl⟩ h1)
    rw [le_div_iff₀ (mul_pos (pow_pos (hQpos x (le_of_lt hx0) hx1) r)
      (pow_pos (hLpos x (le_of_lt hx0) hx1) _))] at hfx
    simpa [mul_assoc] using hfx
  · by_cases h2 : x ≤ zh
    · exact hbox_on x (le_of_not_ge h1) h2
    · have hzhx : zh ≤ x := le_of_not_ge h2
      have hfx : (C : ℝ) ≤ f x := le_trans hC_zh (hmono ⟨le_rfl, hzh1⟩ ⟨hzhx, hx1⟩ hzhx)
      rw [le_div_iff₀ (mul_pos (pow_pos (hQpos x (le_of_lt hx0) hx1) r)
        (pow_pos (hLpos x (le_of_lt hx0) hx1) _))] at hfx
      simpa [mul_assoc] using hfx

/-- Cleared `ℕ` helper for `mid_bound_of_brackets` box check (pure kernel `decide`). -/
theorem mid_hbox_of_nat (A B Cm rln rld rhn rhd : ℕ)
    (hrld : 0 < rld) (hrhd : 0 < rhd) (hrl : rln ≤ rld)
    (h : Cm * rhn ^ B * (rld ^ 2) ^ A ≤
      rhd ^ B * (rld * rld + 2 * rln * rld - rln * rln) ^ A) :
    (Cm : ℝ) * (((rhn : ℝ) / (rhd : ℝ)) ^ B) ≤ (shapeQ ((rln : ℝ) / (rld : ℝ))) ^ A := by
  unfold shapeQ
  have hQle : rln * rln ≤ rld * rld + 2 * rln * rld :=
    le_trans (Nat.mul_le_mul hrl hrl) (Nat.le_add_right _ _)
  have hQcast : (1 : ℝ) + 2 * ((rln : ℝ) / (rld : ℝ)) - ((rln : ℝ) / (rld : ℝ)) ^ 2 =
      ((rld * rld + 2 * rln * rld - rln * rln : ℕ) : ℝ) / (rld : ℝ) ^ 2 := by
    have hrldR : (0 : ℝ) < rld := Nat.cast_pos.mpr hrld
    rw [Nat.cast_sub hQle]; push_cast; field_simp
  have hrhdR : (0 : ℝ) < rhd := Nat.cast_pos.mpr hrhd
  have hrldR : (0 : ℝ) < rld := Nat.cast_pos.mpr hrld
  rw [div_pow, hQcast, div_pow]
  rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hrhdR B) (pow_pos (sq_pos_of_pos hrldR) A)]
  rw [mul_comm (((rld * rld + 2 * rln * rld - rln * rln : ℕ) : ℝ) ^ A)]
  exact_mod_cast h

/-- Cleared `ℕ` helper for `pair_u2_bound_of_bracket` box check (pure kernel `decide`). -/
theorem pair_u2_hbox_of_nat (n r cpn cpd zln zld zhn zhd : ℕ)
    (hcpd : 0 < cpd) (hzld : 0 < zld) (hzhd : 0 < zhd) (hzh : zhn ≤ zhd)
    (hL : 2 * zln < n * zld)
    (hR : zhn * zhn + 2 * n * zhn * zhd < n * n * zhd * zhd)
    (h : cpn * (zhd * zhd + 2 * zhn * zhd - zhn * zhn) ^ r *
          (n * zld - 2 * zln) ^ (2 * (n - 1)) * (zhd ^ 2) ^ n ≤
        cpd * (zhd ^ 2) ^ r * zld ^ (2 * (n - 1)) *
          (n * n * zhd * zhd - 2 * n * zhn * zhd - zhn * zhn) ^ n) :
    (((cpn : ℚ) / (cpd : ℚ) : ℚ) : ℝ) * (shapeQ ((zhn : ℝ) / (zhd : ℝ))) ^ r *
        ((n : ℝ) - 2 * ((zln : ℝ) / (zld : ℝ))) ^ (2 * (n - 1)) ≤
      ((n : ℝ) ^ 2 - 2 * (n : ℝ) * ((zhn : ℝ) / (zhd : ℝ)) - ((zhn : ℝ) / (zhd : ℝ)) ^ 2) ^ n := by
  unfold shapeQ
  have hQle : zhn * zhn ≤ zhd * zhd + 2 * zhn * zhd :=
    le_trans (Nat.mul_le_mul hzh hzh) (Nat.le_add_right _ _)
  have hLle : 2 * zln ≤ n * zld := Nat.le_of_lt hL
  have hRle : zhn * zhn + 2 * n * zhn * zhd ≤ n * n * zhd * zhd := Nat.le_of_lt hR
  have hzldR : (0 : ℝ) < zld := Nat.cast_pos.mpr hzld
  have hzhdR : (0 : ℝ) < zhd := Nat.cast_pos.mpr hzhd
  have hcpdR : (0 : ℝ) < cpd := Nat.cast_pos.mpr hcpd
  have hQcast : (1 : ℝ) + 2 * ((zhn : ℝ) / (zhd : ℝ)) - ((zhn : ℝ) / (zhd : ℝ)) ^ 2 =
      ((zhd * zhd + 2 * zhn * zhd - zhn * zhn : ℕ) : ℝ) / (zhd : ℝ) ^ 2 := by
    rw [Nat.cast_sub hQle]; push_cast; field_simp
  have hLcast : (n : ℝ) - 2 * ((zln : ℝ) / (zld : ℝ)) =
      ((n * zld - 2 * zln : ℕ) : ℝ) / (zld : ℝ) := by
    rw [Nat.cast_sub hLle]; push_cast; field_simp
  have hRcast : (n : ℝ) ^ 2 - 2 * (n : ℝ) * ((zhn : ℝ) / (zhd : ℝ)) - ((zhn : ℝ) / (zhd : ℝ)) ^ 2 =
      ((n * n * zhd * zhd - 2 * n * zhn * zhd - zhn * zhn : ℕ) : ℝ) / (zhd : ℝ) ^ 2 := by
    have hform : n * n * zhd * zhd - 2 * n * zhn * zhd - zhn * zhn =
        n * n * zhd * zhd - (2 * n * zhn * zhd + zhn * zhn) := Nat.sub_sub _ _ _
    have hsumle : 2 * n * zhn * zhd + zhn * zhn ≤ n * n * zhd * zhd := by
      simpa [add_comm] using hRle
    rw [hform, Nat.cast_sub hsumle]; push_cast; field_simp; ring
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, hQcast, hLcast, hRcast, div_pow, div_pow, div_pow]
  field_simp
  exact_mod_cast h

/-- Cleared `ℕ` helper for the AM-GM constant inequality `hH` (pure kernel `decide`). -/
theorem hH_k10_of_nat (n r K p₁ pm Cm cpn cpd H₀r : ℕ) (hcpd : 0 < cpd)
    (h : H₀r ^ (n * K) * 2 ^ p₁ * p₁ ^ p₁ * (2 * K) ^ (2 * K) * K ^ ((r - 2) * K) *
          pm ^ ((n - r - 1) * pm) * cpd ^ K ≤
        (n * K) ^ (n * K) * Cm ^ (n - r - 1) * cpn ^ K) :
    (H₀r : ℚ) ^ (n * K) *
        ((2 : ℚ) ^ p₁ * (p₁ : ℚ) ^ p₁ * ((2 * K : ℕ) : ℚ) ^ (2 * K) *
          (K : ℚ) ^ ((r - 2) * K) * (pm : ℚ) ^ ((n - r - 1) * pm)) ≤
      ((n * K : ℕ) : ℚ) ^ (n * K) * (Cm : ℚ) ^ (n - r - 1) * ((cpn : ℚ) / (cpd : ℚ)) ^ K := by
  have hcpdQ : (0 : ℚ) < cpd := Nat.cast_pos.mpr hcpd
  rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hcpdQ K)]
  have hQ : ((H₀r ^ (n * K) * 2 ^ p₁ * p₁ ^ p₁ * (2 * K) ^ (2 * K) * K ^ ((r - 2) * K) *
      pm ^ ((n - r - 1) * pm) * cpd ^ K : ℕ) : ℚ) ≤
      (((n * K) ^ (n * K) * Cm ^ (n - r - 1) * cpn ^ K : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at hQ ⊢
  linarith

/-- **Master Reduced-Ellipsoid Bound for Dual Sublattices (`r ≥ 2`, `p₂ = 2K`, `p_drop = K`, `u_j ≤ u_2`):**
Combines `weighted_flag_bound_of_dual_sublattice` + Cauchy–Binet `Q`-coupling (`det_gram_weighted_le`)
+ `shapeQ(u_j) ≤ shapeQ(u_2)` on the `r - 2` dropped indices + `C1` interval cut!
*(Reusable directly by Tier B!)* -/
theorem ellipsoid_bound_of_dual_sublattice {n r K p₁ pm : ℕ}
    (hn : 3 ≤ n) (hr2 : 2 ≤ r) (hr_lt : r < n - 1)
    (hK : 1 ≤ K) (hp1 : 0 < p₁) (hpm : 0 < pm) (hpm_le : pm ≤ K)
    (hsum_p : p₁ + r * K + (n - r - 1) * pm = n * K)
    {Cm Cp' H₀r : ℚ} (hCm_pos : 0 < Cm) (hCp'_pos : 0 < Cp') (hH₀r_pos : 0 < H₀r)
    (hmid : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cm : ℝ) * x ^ (2 * K - 2 * pm) ≤ (shapeQ x) ^ (n * K - pm))
    (hpair : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cp' : ℝ) * (shapeQ x) ^ r * ((n : ℝ) - 2 * x) ^ (2 * (n - 1)) ≤
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ n)
    (hH : H₀r ^ (n * K) *
        ((2 : ℚ) ^ p₁ * (p₁ : ℚ) ^ p₁ * ((2 * K : ℕ) : ℚ) ^ (2 * K) *
          (K : ℚ) ^ ((r - 2) * K) * (pm : ℚ) ^ ((n - r - 1) * pm)) ≤
      ((n * K : ℕ) : ℚ) ^ (n * K) * Cm ^ (n - r - 1) * Cp' ^ K)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hc_pos : ∀ j : Fin (n - 1), 0 < flagC n j.1)
    (hc_ratio : ∀ j : Fin (n - 1), ∀ _hj : j.1 + 1 < n - 1,
      (4 : ℚ) / 3 * flagC n j.1 ≤ flagC n (j.1 + 1))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin r → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * ((H₀r * flagKSub n r / D) ^ n) < 1 := by
  let M : ℕ := n * K
  have hM_pos : 0 < M := Nat.mul_pos (by omega) hK
  have hpm_le_M : pm ≤ M := calc pm ≤ K := hpm_le
    _ = 1 * K := (one_mul K).symm
    _ ≤ n * K := Nat.mul_le_mul_right K (by omega)
  obtain ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, hall_mid, hC1⟩ :=
    counterexample_interval_cut hn hv_pos hce
  have hv1_pos : (0 : ℝ) < (v i₁ : ℝ) := Nat.cast_pos.mpr (hv_pos i₁)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v i₁ : ℝ)
  have hu_pos : ∀ i, 0 < u i := fun i => div_pos (Nat.cast_pos.mpr (hv_pos i)) hv1_pos
  have hu_le1 : ∀ i, u i ≤ 1 := fun i => (div_le_one hv1_pos).mpr (by exact_mod_cast hall_max i)
  have hu1 : u i₁ = 1 := div_self (ne_of_gt hv1_pos)
  have hu_mid : ∀ i, i ≠ i₁ → u iₙ ≤ u i ∧ u i ≤ u i₂ := fun i hi =>
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast (hall_mid i hi).1) (le_of_lt hv1_pos),
     div_le_div_of_nonneg_right (by exact_mod_cast (hall_mid i hi).2) (le_of_lt hv1_pos)⟩
  let q : Fin n → ℝ := fun i => shapeQ (u i)
  have hq_pos : ∀ i, 0 < q i := fun i => shapeQ_pos (hu_pos i) (hu_le1 i)
  have hq_le1 : ∀ i, q i ≤ q i₁ := fun i => shapeQ_mono (by rw [hu1]; exact hu_le1 i) (by rw [hu1])
  have hq_mid : ∀ i, i ≠ i₁ → q iₙ ≤ q i ∧ q i ≤ q i₂ := fun i hi =>
    ⟨shapeQ_mono (hu_mid i hi).1 (hu_le1 i), shapeQ_mono (hu_mid i hi).2 (hu_le1 i₂)⟩
  have hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2 := by
    intro i j _
    have h1 := shapeQ_pairwise (le_of_lt (hu_pos i)) (hu_le1 i) (le_of_lt (hu_pos j)) (hu_le1 j)
    have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (v i₁ : ℝ))
    have hvi : u i * (v i₁ : ℝ) = (v i : ℝ) := div_mul_cancel₀ _ (ne_of_gt hv1_pos)
    have hvj : u j * (v i₁ : ℝ) = (v j : ℝ) := div_mul_cancel₀ _ (ne_of_gt hv1_pos)
    calc q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2
        = (q i * (u j) ^ 2 + q j * (u i) ^ 2) * (v i₁ : ℝ) ^ 2 := by
          dsimp only [q]; rw [← hvi, ← hvj]; ring
      _ ≤ (u i + u j) ^ 2 * (v i₁ : ℝ) ^ 2 := hmul
      _ = ((v i : ℝ) + (v j : ℝ)) ^ 2 := by rw [← hvi, ← hvj]; ring
  -- Step 1: Pick an `r`-subset `I₁` with `i₁ ∈ I₁`, `i₂ ∈ I₁`, `iₙ ∉ I₁` maximizing `∏_{j ∈ I} q j`!
  have hne_pc : (Finset.powersetCard r (Finset.univ : Finset (Fin n))).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simp; omega
  obtain ⟨I₀, hI₀_mem, hI₀_max⟩ := Finset.exists_max_image _ (fun I => ∏ j ∈ I, q j) hne_pc
  have hI₀_card : I₀.card = r := (Finset.mem_powersetCard.mp hI₀_mem).2
  -- Helper: swapping `a ∈ I` for `b ∉ I` with `q a ≤ q b` preserves card and does not decrease `∏ q`!
  have hswap : ∀ (I : Finset (Fin n)) (a b : Fin n), a ∈ I → b ∉ I → q a ≤ q b →
      ((insert b (I.erase a)).card = I.card) ∧ (∏ j ∈ I, q j ≤ ∏ j ∈ insert b (I.erase a), q j) := by
    intro I a b ha hb hqab
    have hb' : b ∉ I.erase a := fun h => hb (Finset.mem_of_mem_erase h)
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hb', Finset.card_erase_of_mem ha]
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    · rw [Finset.prod_insert hb', ← Finset.mul_prod_erase I q ha]
      exact mul_le_mul_of_nonneg_right hqab (Finset.prod_nonneg fun j _ => le_of_lt (hq_pos j))
  -- Swap 1: ensure `i₁ ∈ Ia`
  obtain ⟨Ia, hIa_card, hIa_1, hIa_ge⟩ :
      ∃ Ia : Finset (Fin n), Ia.card = r ∧ i₁ ∈ Ia ∧ ∏ j ∈ I₀, q j ≤ ∏ j ∈ Ia, q j := by
    by_cases h1 : i₁ ∈ I₀
    · exact ⟨I₀, hI₀_card, h1, le_rfl⟩
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < I₀.card)
      obtain ⟨hc, hp⟩ := hswap I₀ x i₁ hx h1 (hq_le1 x)
      exact ⟨insert i₁ (I₀.erase x), hc.trans hI₀_card, Finset.mem_insert_self _ _, hp⟩
  -- Swap 2: ensure `i₁ ∈ Ib ∧ i₂ ∈ Ib`
  obtain ⟨Ib, hIb_card, hIb_1, hIb_2, hIb_ge⟩ :
      ∃ Ib : Finset (Fin n), Ib.card = r ∧ i₁ ∈ Ib ∧ i₂ ∈ Ib ∧ ∏ j ∈ Ia, q j ≤ ∏ j ∈ Ib, q j := by
    by_cases h2 : i₂ ∈ Ia
    · exact ⟨Ia, hIa_card, hIa_1, h2, le_rfl⟩
    · have hcard_er : 0 < (Ia.erase i₁).card := by
        rw [Finset.card_erase_of_mem hIa_1, hIa_card]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_er
      have hy_ne1 : y ≠ i₁ := Finset.ne_of_mem_erase hy
      have hy_mem : y ∈ Ia := Finset.mem_of_mem_erase hy
      obtain ⟨hc, hp⟩ := hswap Ia y i₂ hy_mem h2 (hq_mid y hy_ne1).2
      refine ⟨insert i₂ (Ia.erase y), hc.trans hIa_card, ?_, Finset.mem_insert_self _ _, hp⟩
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy_ne1.symm, hIa_1⟩)
  -- Swap 3: ensure `i₁ ∈ I₁ ∧ i₂ ∈ I₁ ∧ iₙ ∉ I₁`
  obtain ⟨I₁, hI₁_card, hI₁_1, hI₁_2, hI₁_n, hI₁_ge⟩ :
      ∃ I₁ : Finset (Fin n), I₁.card = r ∧ i₁ ∈ I₁ ∧ i₂ ∈ I₁ ∧ iₙ ∉ I₁ ∧
        ∏ j ∈ Ib, q j ≤ ∏ j ∈ I₁, q j := by
    by_cases hn_mem : iₙ ∈ Ib
    · have hcomp_pos : 0 < (Finset.univ \ Ib).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIb_card]
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hcomp_pos
      have hz_notin : z ∉ Ib := (Finset.mem_sdiff.mp hz).2
      have hz_ne1 : z ≠ i₁ := fun h => hz_notin (h ▸ hIb_1)
      obtain ⟨hc, hp⟩ := hswap Ib iₙ z hn_mem hz_notin (hq_mid z hz_ne1).1
      refine ⟨insert z (Ib.erase iₙ), hc.trans hIb_card, ?_, ?_, ?_, hp⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h1n, hIb_1⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2n, hIb_2⟩)
      · intro hmem
        rcases Finset.mem_insert.mp hmem with hzn | her
        · exact hz_notin (hzn ▸ hn_mem)
        · exact (Finset.mem_erase.mp her).1 rfl
    · exact ⟨Ib, hIb_card, hIb_1, hIb_2, hn_mem, le_rfl⟩
  have hQmax : ∀ I : Finset (Fin n), I.card = r → ∏ j ∈ I, q j ≤ ∏ j ∈ I₁, q j := fun I hI =>
    le_trans (hI₀_max I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩))
      (le_trans hIa_ge (le_trans hIb_ge hI₁_ge))
  -- Step 2: Combine `weighted_flag_bound_of_dual_sublattice` + `det_gram_weighted_le` and cancel `∏_{j ∈ I₁} q j`!
  have hwf := weighted_flag_bound_of_dual_sublattice hn (by omega) hr_lt hprev hc_pos hc_ratio
    hv_pos hprim hce hq_pos hpw hh_li hh_orth
  have hcb := det_gram_weighted_le (Matrix.of fun a i => (h a i : ℝ)) q (fun i => le_of_lt (hq_pos i))
    (∏ j ∈ I₁, q j) hQmax
  have hgram_eq : ((Matrix.of fun a i => (h a i : ℝ)) * (Matrix.of fun a i => (h a i : ℝ))ᵀ) =
      gramMat (fun a i => (h a i : ℝ)) := (gramMat_eq_mul_transpose _).symm
  rw [hgram_eq] at hcb
  have hI₁_pos : 0 < ∏ j ∈ I₁, q j := Finset.prod_pos fun j _ => hq_pos j
  have hdet_lt : (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (flagKSub n r : ℝ) <
      (∏ j ∈ I₁, q j) * (D : ℝ) := by
    calc (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (flagKSub n r : ℝ)
        < (((Matrix.of fun a i => (h a i : ℝ)) * Matrix.diagonal q) *
            (Matrix.of fun a i => (h a i : ℝ))ᵀ).det := hwf
      _ ≤ (∏ j ∈ I₁, q j) * (gramMat (fun a i => (h a i : ℝ))).det := hcb
      _ ≤ (∏ j ∈ I₁, q j) * (D : ℝ) := mul_le_mul_of_nonneg_left hD_det (le_of_lt hI₁_pos)
  let sKeep : Finset (Fin n) := Finset.univ \ I₁
  have hprod_q_split : (∏ i : Fin n, q i) = (∏ j ∈ I₁, q j) * (∏ j ∈ sKeep, q j) := by
    have hdisj : Disjoint I₁ sKeep := Finset.disjoint_sdiff
    have hunion : I₁ ∪ sKeep = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [← Finset.prod_union hdisj, hunion]
  rw [hprod_q_split] at hdet_lt
  have hwf_red : (∏ j ∈ sKeep, q j) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) *
      (flagKSub n r : ℝ) < (D : ℝ) := by
    have hsum_scale : (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) =
        (v i₁ : ℝ) ^ 2 * (∑ i : Fin n, shapeW (u i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [shapeW, q, u]
      field_simp [ne_of_gt hv1_pos, ne_of_gt (hq_pos i)]
    rw [hsum_scale] at hdet_lt
    have hmul_lt : (∏ j ∈ I₁, q j) * ((∏ j ∈ sKeep, q j) *
        ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) * (flagKSub n r : ℝ)) <
        (∏ j ∈ I₁, q j) * (D : ℝ) := by linarith
    exact lt_of_mul_lt_mul_left hmul_lt (le_of_lt hI₁_pos)
  -- Step 3: Partition `s = univ.erase iₙ` into `{i₁}`, `{i₂}`, `sdrop`, `smid` and apply AM-GM!
  let s : Finset (Fin n) := Finset.univ.erase iₙ
  have hi1_s : i₁ ∈ s := Finset.mem_erase.mpr ⟨h1n, Finset.mem_univ _⟩
  have hi2_s : i₂ ∈ s := Finset.mem_erase.mpr ⟨h2n, Finset.mem_univ _⟩
  let sdrop : Finset (Fin n) := (I₁.erase i₁).erase i₂
  let smid : Finset (Fin n) := sKeep.erase iₙ
  have hiₙ_keep : iₙ ∈ sKeep := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hI₁_n⟩
  have hsdrop_card : sdrop.card = r - 2 := by
    have h1 : (I₁.erase i₁).card = r - 1 := by rw [Finset.card_erase_of_mem hI₁_1, hI₁_card]
    have h2 : i₂ ∈ I₁.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hI₁_2⟩
    rw [Finset.card_erase_of_mem h2, h1]; omega
  have hsmid_card : smid.card = n - r - 1 := by
    have h1 : sKeep.card = n - r := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI₁_card]
    rw [Finset.card_erase_of_mem hiₙ_keep, h1]
  have hsdrop_sub : sdrop ⊆ (s.erase i₁).erase i₂ := by
    intro j hj
    have hj2 : j ≠ i₂ := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjI : j ∈ I₁ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)
    have hjn : j ≠ iₙ := fun h => hI₁_n (h ▸ hjI)
    exact Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_erase.mpr ⟨hjn, Finset.mem_univ _⟩⟩⟩
  have hsmid_sub : smid ⊆ (s.erase i₁).erase i₂ := by
    intro j hj
    have hjn : j ≠ iₙ := (Finset.mem_erase.mp hj).1
    have hjK : j ∉ I₁ := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj)).2
    have hj1 : j ≠ i₁ := fun h => hjK (h ▸ hI₁_1)
    have hj2 : j ≠ i₂ := fun h => hjK (h ▸ hI₁_2)
    exact Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_erase.mpr ⟨hjn, Finset.mem_univ _⟩⟩⟩
  have hdisj_dm : Disjoint sdrop smid := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj2)).2
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj1))
  have hunion_dm : sdrop ∪ smid = (s.erase i₁).erase i₂ := by
    ext j
    simp only [Finset.mem_union, sdrop, smid, sKeep, s, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro (⟨h2, h1, hI⟩ | ⟨hn', hnotI⟩)
      · exact ⟨h2, h1, fun h => hI₁_n (h ▸ hI)⟩
      · exact ⟨fun h => hnotI (h ▸ hI₁_2), fun h => hnotI (h ▸ hI₁_1), hn'⟩
    · rintro ⟨h2, h1, hn'⟩
      by_cases hI : j ∈ I₁
      · exact Or.inl ⟨h2, h1, hI⟩
      · exact Or.inr ⟨hn', hI⟩
  let p : Fin n → ℕ := fun i =>
    if i = i₁ then p₁ else if i = i₂ then 2 * K else if i ∈ I₁ then K else pm
  have hp_pos : ∀ i ∈ s, 0 < p i := fun i _ => by dsimp only [p]; split_ifs <;> omega
  have hw_pos : ∀ i, 0 < shapeW (u i) := fun i => div_pos (sq_pos_of_pos (hu_pos i)) (hq_pos i)
  have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
  have hp_sum : ∑ i ∈ s, p i = M := by
    rw [← Finset.add_sum_erase s p hi1_s, ← Finset.add_sum_erase (s.erase i₁) p hi2_s',
      ← hunion_dm, Finset.sum_union hdisj_dm]
    have hp1_eq : p i₁ = p₁ := by simp [p]
    have hp2_eq : p i₂ = 2 * K := by simp [p, h12.symm]
    have hdrop_eq : ∑ i ∈ sdrop, p i = (r - 2) * K := by
      have hc : ∀ i ∈ sdrop, p i = K := fun i hi => by
        have h2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have h1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hI : i ∈ I₁ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
        simp [p, h1, h2, hI]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hsdrop_card, smul_eq_mul]
    have hmid_eq : ∑ i ∈ smid, p i = (n - r - 1) * pm := by
      have hc : ∀ i ∈ smid, p i = pm := fun i hi => by
        have hnotI : i ∉ I₁ := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).2
        have h1 : i ≠ i₁ := fun h => hnotI (h ▸ hI₁_1)
        have h2 : i ≠ i₂ := fun h => hnotI (h ▸ hI₁_2)
        simp [p, h1, h2, hnotI]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hsmid_card, smul_eq_mul]
    rw [hp1_eq, hp2_eq, hdrop_eq, hmid_eq]
    have hrk : 2 * K + (r - 2) * K = r * K := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hr2]
    omega
  have hamgm := weighted_amgm_finset s p (fun i => shapeW (u i)) hp_pos (fun i _ => hw_pos i) ⟨i₁, hi1_s⟩
  have hp_sumR : (∑ i ∈ s, (p i : ℝ)) = (M : ℝ) := by rw [← Nat.cast_sum, hp_sum]
  rw [hp_sum, hp_sumR] at hamgm
  have hamgm_univ : (M : ℝ) ^ M * (∏ i ∈ s, (shapeW (u i) / (p i : ℝ)) ^ (p i)) ≤
      (∑ i : Fin n, shapeW (u i)) ^ M :=
    le_trans hamgm (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => le_of_lt (hw_pos i)) M)
  -- Split products over `i₁`, `i₂`, `sdrop`, `smid`, `iₙ`
  have hprod_w : (∏ i ∈ s, (shapeW (u i) / (p i : ℝ)) ^ (p i)) =
      ((1 / 2) ^ p₁ * (shapeW (u i₂)) ^ (2 * K) *
        (∏ i ∈ sdrop, (shapeW (u i)) ^ K) * (∏ i ∈ smid, (shapeW (u i)) ^ pm)) /
        ((p₁ : ℝ) ^ p₁ * ((2 * K : ℕ) : ℝ) ^ (2 * K) * (K : ℝ) ^ ((r - 2) * K) *
          (pm : ℝ) ^ ((n - r - 1) * pm)) := by
    rw [← Finset.mul_prod_erase s _ hi1_s, ← Finset.mul_prod_erase (s.erase i₁) _ hi2_s',
      ← hunion_dm, Finset.prod_union hdisj_dm]
    have h1 : (shapeW (u i₁) / (p i₁ : ℝ)) ^ (p i₁) = (1 / 2) ^ p₁ / (p₁ : ℝ) ^ p₁ := by
      simp [p, hu1, shapeW_one, div_pow]
    have h2 : (shapeW (u i₂) / (p i₂ : ℝ)) ^ (p i₂) =
        (shapeW (u i₂)) ^ (2 * K) / ((2 * K : ℕ) : ℝ) ^ (2 * K) := by
      simp [p, h12.symm, div_pow]
    have h3 : (∏ i ∈ sdrop, (shapeW (u i) / (p i : ℝ)) ^ (p i)) =
        (∏ i ∈ sdrop, (shapeW (u i)) ^ K) / (K : ℝ) ^ ((r - 2) * K) := by
      have hc : ∀ i ∈ sdrop, (shapeW (u i) / (p i : ℝ)) ^ (p i) =
          (shapeW (u i)) ^ K / (K : ℝ) ^ K := fun i hi => by
        have h2' : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have h1' : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hI : i ∈ I₁ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
        simp [p, h1', h2', hI, div_pow]
      rw [Finset.prod_congr rfl hc, Finset.prod_div_distrib, Finset.prod_const, hsdrop_card, ← pow_mul, mul_comm]
    have h4 : (∏ i ∈ smid, (shapeW (u i) / (p i : ℝ)) ^ (p i)) =
        (∏ i ∈ smid, (shapeW (u i)) ^ pm) / (pm : ℝ) ^ ((n - r - 1) * pm) := by
      have hc : ∀ i ∈ smid, (shapeW (u i) / (p i : ℝ)) ^ (p i) =
          (shapeW (u i)) ^ pm / (pm : ℝ) ^ pm := fun i hi => by
        have hnotI : i ∉ I₁ := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi)).2
        have h1' : i ≠ i₁ := fun h => hnotI (h ▸ hI₁_1)
        have h2' : i ≠ i₂ := fun h => hnotI (h ▸ hI₁_2)
        simp [p, h1', h2', hnotI, div_pow]
      rw [Finset.prod_congr rfl hc, Finset.prod_div_distrib, Finset.prod_const, hsmid_card, ← pow_mul, mul_comm]
    rw [h1, h2, h3, h4]; ring
  have hprod_q : (∏ j ∈ sKeep, q j) ^ M = (∏ j ∈ smid, (q j) ^ M) * (q iₙ) ^ M := by
    rw [← Finset.mul_prod_erase sKeep q hiₙ_keep, mul_pow, Finset.prod_pow, mul_comm]
  have hprod_u : (∏ i : Fin n, u i) ^ (2 * K) =
      (u i₂) ^ (2 * K) * (∏ i ∈ sdrop, (u i) ^ (2 * K)) *
        (∏ i ∈ smid, (u i) ^ (2 * K)) * (u iₙ) ^ (2 * K) := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ iₙ),
      ← Finset.mul_prod_erase s u hi1_s, ← Finset.mul_prod_erase (s.erase i₁) u hi2_s',
      ← hunion_dm, Finset.prod_union hdisj_dm, hu1, one_mul, mul_pow, mul_pow, mul_pow,
      Finset.prod_pow, Finset.prod_pow]
    ring
  -- Bound `sdrop`: `∏_{j ∈ sdrop} u_j^(2K) ≤ (q i₂)^((r - 2) * K) * ∏_{j ∈ sdrop} (shapeW u_j)^K`
  have hdrop_prod : (∏ i ∈ sdrop, (u i) ^ (2 * K)) ≤
      (q i₂) ^ ((r - 2) * K) * (∏ i ∈ sdrop, (shapeW (u i)) ^ K) := by
    have hconst : (q i₂) ^ ((r - 2) * K) = ∏ _i ∈ sdrop, (q i₂) ^ K := by
      rw [Finset.prod_const, hsdrop_card, ← pow_mul, mul_comm]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine prod_le_prod_nonneg sdrop (fun i _ => pow_nonneg (le_of_lt (hu_pos i)) _) fun i hi => ?_
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hq_le : (q i) ^ K ≤ (q i₂) ^ K := pow_le_pow_left₀ (le_of_lt (hq_pos i)) (hq_mid i hi1).2 K
    have hW_eq : (q i) ^ K * (shapeW (u i)) ^ K = (u i) ^ (2 * K) := by
      dsimp only [shapeW, q]
      rw [div_pow, mul_div_cancel₀ _ (ne_of_gt (pow_pos (hq_pos i) K)), ← pow_mul]
    rw [← hW_eq]
    exact mul_le_mul_of_nonneg_right hq_le (pow_nonneg (le_of_lt (hw_pos i)) K)
  -- Bound `smid` via `hmid`
  have hmid_prod : (Cm : ℝ) ^ (n - r - 1) * (∏ i ∈ smid, (u i) ^ (2 * K)) ≤
      (∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M) := by
    rw [← Finset.prod_mul_distrib]
    have hconst : (Cm : ℝ) ^ (n - r - 1) = ∏ _i ∈ smid, (Cm : ℝ) := by
      rw [Finset.prod_const, hsmid_card]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine prod_le_prod_nonneg smid (fun i _ => mul_nonneg (Rat.cast_nonneg.mpr (le_of_lt hCm_pos))
      (pow_nonneg (le_of_lt (hu_pos i)) _)) fun i _ => ?_
    have h1 := hmid (u i) (hu_pos i) (hu_le1 i)
    have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt (hu_pos i)) (2 * pm))
    have hL : (Cm : ℝ) * (u i) ^ (2 * K - 2 * pm) * (u i) ^ (2 * pm) = (Cm : ℝ) * (u i) ^ (2 * K) := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    have hR : (shapeQ (u i)) ^ (M - pm) * (u i) ^ (2 * pm) = (shapeW (u i)) ^ pm * (q i) ^ M :=
      shapeW_mul_shapeQ_pow (hu_pos i) (hu_le1 i) hpm_le_M
    linarith
  -- Bound `(u i₂, u iₙ)` via `C1` + `shapeA_antitoneOn` + `hpair`
  have hpair_prod : (Cp' : ℝ) ^ K * (q i₂) ^ ((r - 2) * K) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K) ≤
      (shapeW (u i₂)) ^ (2 * K) * (q iₙ) ^ M := by
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden2_pos : 0 < (n : ℝ) - 2 * u i₂ := by linarith [hu_le1 i₂]
    let y₂ : ℝ := u i₂ / ((n : ℝ) - 2 * u i₂)
    have hy2_pos : 0 < y₂ := div_pos (hu_pos i₂) hden2_pos
    have hy2_le : y₂ ≤ 1 / ((n : ℝ) - 2) := by
      dsimp only [y₂]; rw [div_le_div_iff₀ hden2_pos (by linarith)]; nlinarith [hu_le1 i₂]
    have hanti := shapeA_antitoneOn hn
      ⟨hu_pos iₙ, le_trans (le_of_lt hC1) hy2_le⟩ ⟨hy2_pos, hy2_le⟩ (le_of_lt hC1)
    have hanti_K : ((shapeQ y₂) ^ n / y₂ ^ 2) ^ K ≤ ((shapeQ (u iₙ)) ^ n / (u iₙ) ^ 2) ^ K :=
      pow_le_pow_left₀ (by
        have hy2_le1 : y₂ ≤ 1 := le_trans hy2_le (by rw [div_le_one (by linarith)]; linarith)
        exact div_nonneg (pow_nonneg (le_of_lt (shapeQ_pos hy2_pos hy2_le1)) n) (sq_nonneg _)) hanti K
    have hLHS_y2 : ((shapeQ y₂) ^ n / y₂ ^ 2) ^ K =
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
          ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1))) :=
      shapeQ_C1_pow_eq hn (hu_pos i₂) (hu_le1 i₂)
    have hRHS_un : ((shapeQ (u iₙ)) ^ n / (u iₙ) ^ 2) ^ K = (q iₙ) ^ M / (u iₙ) ^ (2 * K) := by
      dsimp only [q, M]; rw [div_pow, ← pow_mul, ← pow_mul]
    rw [hLHS_y2, hRHS_un] at hanti_K
    have hpK : (Cp' : ℝ) ^ K * (q i₂) ^ (r * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) ≤
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M := by
      have hp1 := hpair (u i₂) (hu_pos i₂) (hu_le1 i₂)
      have hpow := pow_le_pow_left₀
        (mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (le_of_lt hCp'_pos))
          (pow_nonneg (le_of_lt (hq_pos i₂)) r)) (pow_nonneg (le_of_lt hden2_pos) _)) hp1 K
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow
      have h2k : 2 * (n - 1) * K = 2 * K * (n - 1) := by ring
      rwa [h2k] at hpow
    have hW2_eq : (shapeW (u i₂)) ^ (2 * K) = (u i₂) ^ (4 * K) / (q i₂) ^ (2 * K) := by
      dsimp only [shapeW, q]; rw [div_pow, ← pow_mul]
      have h4k : 2 * (2 * K) = 4 * K := by ring
      rw [h4k]
    rw [hW2_eq]
    have hq2_pos : 0 < (q i₂) ^ (2 * K) := pow_pos (hq_pos i₂) _
    have hun_pos : 0 < (u iₙ) ^ (2 * K) := pow_pos (hu_pos iₙ) _
    have hu2_pos : 0 < (u i₂) ^ (2 * K) := pow_pos (hu_pos i₂) _
    have hL2_pos : 0 < ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) := pow_pos hden2_pos _
    have hq2_split : (q i₂) ^ (r * K) = (q i₂) ^ ((r - 2) * K) * (q i₂) ^ (2 * K) := by
      rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel hr2]
    have hu2_4k : (u i₂) ^ (4 * K) = (u i₂) ^ (2 * K) * (u i₂) ^ (2 * K) := by
      rw [← pow_add]; congr 1; omega
    have hstep1 : (Cp' : ℝ) ^ K * (q i₂) ^ (r * K) ≤
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M / ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) :=
      (le_div_iff₀ hL2_pos).mpr hpK
    have hstep2 : ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
          ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) ≤
        (u i₂) ^ (2 * K) * ((q iₙ) ^ M / (u iₙ) ^ (2 * K)) := by
      rw [← div_le_iff₀' hu2_pos, div_div, mul_comm _ ((u i₂) ^ (2 * K))]
      exact hanti_K
    have hstep3 : (Cp' : ℝ) ^ K * (q i₂) ^ ((r - 2) * K) * (q i₂) ^ (2 * K) ≤
        (u i₂) ^ (2 * K) * ((q iₙ) ^ M / (u iₙ) ^ (2 * K)) := by
      rw [mul_assoc, ← hq2_split]; exact le_trans hstep1 hstep2
    have hstep4 := mul_le_mul_of_nonneg_right hstep3 (le_of_lt (mul_pos hu2_pos hun_pos))
    have hstep5 : (Cp' : ℝ) ^ K * (q i₂) ^ ((r - 2) * K) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K) *
        (q i₂) ^ (2 * K) ≤ (u i₂) ^ (4 * K) * (q iₙ) ^ M := by
      have hL : (Cp' : ℝ) ^ K * (q i₂) ^ ((r - 2) * K) * (q i₂) ^ (2 * K) *
          ((u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K)) =
          (Cp' : ℝ) ^ K * (q i₂) ^ ((r - 2) * K) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K) *
            (q i₂) ^ (2 * K) := by ring
      have hR : (u i₂) ^ (2 * K) * ((q iₙ) ^ M / (u iₙ) ^ (2 * K)) *
          ((u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K)) = (u i₂) ^ (4 * K) * (q iₙ) ^ M := by
        rw [hu2_4k]; field_simp [ne_of_gt hun_pos]
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hq2_pos]
    exact hstep5
  -- Step 4: Multiply everything together to get `(H₀r : ℝ)^M * (∏ u_i)^(2K) ≤ (∏_{j ∈ sKeep} q j)^M * (∑ shapeW)^M`!
  have hshape_M : (H₀r : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K) ≤
      (∏ j ∈ sKeep, q j) ^ M * (∑ i : Fin n, shapeW (u i)) ^ M := by
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ p₁ * (p₁ : ℝ) ^ p₁ * ((2 * K : ℕ) : ℝ) ^ (2 * K) *
        (K : ℝ) ^ ((r - 2) * K) * (pm : ℝ) ^ ((n - r - 1) * pm) := by positivity
    have hHR : (H₀r : ℝ) ^ M * ((2 : ℝ) ^ p₁ * (p₁ : ℝ) ^ p₁ * ((2 * K : ℕ) : ℝ) ^ (2 * K) *
        (K : ℝ) ^ ((r - 2) * K) * (pm : ℝ) ^ ((n - r - 1) * pm)) ≤
        (M : ℝ) ^ M * (Cm : ℝ) ^ (n - r - 1) * (Cp' : ℝ) ^ K := by
      have h1 := Rat.cast_le (K := ℝ).mpr hH
      simpa [M, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using h1
    have hq2_drop_pos : 0 < (q i₂) ^ ((r - 2) * K) := pow_pos (hq_pos i₂) _
    have hcomb1 : (Cm : ℝ) ^ (n - r - 1) * (Cp' : ℝ) ^ K * (q i₂) ^ ((r - 2) * K) *
        (∏ i : Fin n, u i) ^ (2 * K) ≤
        (q i₂) ^ ((r - 2) * K) * ((shapeW (u i₂)) ^ (2 * K) * (∏ i ∈ sdrop, (shapeW (u i)) ^ K) *
          (∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ j ∈ sKeep, q j) ^ M) := by
      rw [hprod_u, hprod_q]
      have h1 := mul_le_mul hpair_prod hmid_prod
        (mul_nonneg (pow_nonneg (Rat.cast_nonneg.mpr (le_of_lt hCm_pos)) _)
          (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hu_pos i)) _))
        (mul_nonneg (pow_nonneg (le_of_lt (hw_pos i₂)) _) (pow_nonneg (le_of_lt (hq_pos iₙ)) _))
      have h2 := mul_le_mul h1 hdrop_prod
        (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hu_pos i)) _)
        (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt (hw_pos i₂)) _) (pow_nonneg (le_of_lt (hq_pos iₙ)) _))
          (mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hw_pos i)) _)
            (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hq_pos i)) _)))
      linarith
    have hcomb : (Cm : ℝ) ^ (n - r - 1) * (Cp' : ℝ) ^ K * (∏ i : Fin n, u i) ^ (2 * K) ≤
        (shapeW (u i₂)) ^ (2 * K) * (∏ i ∈ sdrop, (shapeW (u i)) ^ K) *
          (∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ j ∈ sKeep, q j) ^ M := by
      have h' : (q i₂) ^ ((r - 2) * K) * ((Cm : ℝ) ^ (n - r - 1) * (Cp' : ℝ) ^ K *
          (∏ i : Fin n, u i) ^ (2 * K)) ≤
          (q i₂) ^ ((r - 2) * K) * ((shapeW (u i₂)) ^ (2 * K) * (∏ i ∈ sdrop, (shapeW (u i)) ^ K) *
            (∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ j ∈ sKeep, q j) ^ M) := by linarith
      exact le_of_mul_le_mul_left h' hq2_drop_pos
    have hstep_amgm : (M : ℝ) ^ M * ((shapeW (u i₂)) ^ (2 * K) * (∏ i ∈ sdrop, (shapeW (u i)) ^ K) *
          (∏ i ∈ smid, (shapeW (u i)) ^ pm)) ≤
        ((2 : ℝ) ^ p₁ * (p₁ : ℝ) ^ p₁ * ((2 * K : ℕ) : ℝ) ^ (2 * K) *
          (K : ℝ) ^ ((r - 2) * K) * (pm : ℝ) ^ ((n - r - 1) * pm)) *
        (∑ i : Fin n, shapeW (u i)) ^ M := by
      rw [hprod_w] at hamgm_univ
      have hden2_pos : (0 : ℝ) < (p₁ : ℝ) ^ p₁ * ((2 * K : ℕ) : ℝ) ^ (2 * K) *
          (K : ℝ) ^ ((r - 2) * K) * (pm : ℝ) ^ ((n - r - 1) * pm) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hamgm_univ (le_of_lt (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) p₁) hden2_pos))
      have hL : (M : ℝ) ^ M * (((1 / 2 : ℝ) ^ p₁ * (shapeW (u i₂)) ^ (2 * K) *
            (∏ i ∈ sdrop, (shapeW (u i)) ^ K) * (∏ i ∈ smid, (shapeW (u i)) ^ pm)) /
            ((p₁ : ℝ) ^ p₁ * ((2 * K : ℕ) : ℝ) ^ (2 * K) * (K : ℝ) ^ ((r - 2) * K) *
              (pm : ℝ) ^ ((n - r - 1) * pm))) *
          ((2 : ℝ) ^ p₁ * ((p₁ : ℝ) ^ p₁ * ((2 * K : ℕ) : ℝ) ^ (2 * K) *
            (K : ℝ) ^ ((r - 2) * K) * (pm : ℝ) ^ ((n - r - 1) * pm))) =
          (M : ℝ) ^ M * ((shapeW (u i₂)) ^ (2 * K) * (∏ i ∈ sdrop, (shapeW (u i)) ^ K) *
            (∏ i ∈ smid, (shapeW (u i)) ^ pm)) := by
        have h2half : (1 / 2 : ℝ) ^ p₁ * (2 : ℝ) ^ p₁ = 1 := by
          rw [← mul_pow]; norm_num
        field_simp [ne_of_gt hden2_pos]
        calc ((1 / 2 : ℝ) ^ p₁ * (shapeW (u i₂)) ^ (2 * K) *
              (∏ i ∈ sdrop, (shapeW (u i)) ^ K) * (∏ i ∈ smid, (shapeW (u i)) ^ pm)) * (2 : ℝ) ^ p₁
            = ((shapeW (u i₂)) ^ (2 * K) * (∏ i ∈ sdrop, (shapeW (u i)) ^ K) *
              (∏ i ∈ smid, (shapeW (u i)) ^ pm)) * ((1 / 2 : ℝ) ^ p₁ * (2 : ℝ) ^ p₁) := by ring
          _ = _ := by rw [h2half, mul_one]
      linarith
    have hmul_den : ((2 : ℝ) ^ p₁ * (p₁ : ℝ) ^ p₁ * ((2 * K : ℕ) : ℝ) ^ (2 * K) *
          (K : ℝ) ^ ((r - 2) * K) * (pm : ℝ) ^ ((n - r - 1) * pm)) *
        ((H₀r : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K)) ≤
        ((2 : ℝ) ^ p₁ * (p₁ : ℝ) ^ p₁ * ((2 * K : ℕ) : ℝ) ^ (2 * K) *
          (K : ℝ) ^ ((r - 2) * K) * (pm : ℝ) ^ ((n - r - 1) * pm)) *
        ((∏ j ∈ sKeep, q j) ^ M * (∑ i : Fin n, shapeW (u i)) ^ M) := by
      have hprod_u_nn : 0 ≤ (∏ i : Fin n, u i) ^ (2 * K) :=
        pow_nonneg (Finset.prod_nonneg fun i _ => le_of_lt (hu_pos i)) _
      have h1 : (H₀r : ℝ) ^ M * ((2 : ℝ) ^ p₁ * (p₁ : ℝ) ^ p₁ * ((2 * K : ℕ) : ℝ) ^ (2 * K) *
            (K : ℝ) ^ ((r - 2) * K) * (pm : ℝ) ^ ((n - r - 1) * pm)) * (∏ i : Fin n, u i) ^ (2 * K) ≤
          (M : ℝ) ^ M * ((Cm : ℝ) ^ (n - r - 1) * (Cp' : ℝ) ^ K * (∏ i : Fin n, u i) ^ (2 * K)) := by
        have := mul_le_mul_of_nonneg_right hHR hprod_u_nn; linarith
      have h2 := mul_le_mul_of_nonneg_left hcomb (pow_nonneg (Nat.cast_nonneg M) M)
      have h3 := mul_le_mul_of_nonneg_right hstep_amgm (pow_nonneg (Finset.prod_nonneg (s := sKeep) fun j _ => le_of_lt (hq_pos j)) M)
      linarith
    exact le_of_mul_le_mul_left hmul_den hden_pos
  -- Step 5: Combine `hshape_M` with `hwf_red ^ M` to conclude `speedProd^2 * (H₀r * flagKSub / D)^n < 1`!
  have hprod_v : (∏ i : Fin n, u i) = (speedProd v : ℝ) / (v i₁ : ℝ) ^ n := by
    dsimp only [u, speedProd]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_prod]
  have hKsub_pos : (0 : ℝ) < (flagKSub n r : ℝ) := by
    unfold flagKSub; rw [Rat.cast_prod]
    exact Finset.prod_pos fun j _ => Rat.cast_pos.mpr (hc_pos ⟨j.1, by omega⟩)
  have hDR_pos : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hD_pos
  have hwf_pow : ((∏ j ∈ sKeep, q j) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i))) ^ M *
      ((flagKSub n r : ℝ) / (D : ℝ)) ^ M < 1 := by
    have hlt1 : ((∏ j ∈ sKeep, q j) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i))) *
        ((flagKSub n r : ℝ) / (D : ℝ)) < 1 := by
      rw [mul_div_assoc', div_lt_one hDR_pos]; exact hwf_red
    have hnn : 0 ≤ ((∏ j ∈ sKeep, q j) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i))) *
        ((flagKSub n r : ℝ) / (D : ℝ)) := by
      have h1 : 0 ≤ ∏ j ∈ sKeep, q j := Finset.prod_nonneg fun j _ => le_of_lt (hq_pos j)
      have h2 : 0 ≤ ∑ i : Fin n, shapeW (u i) := Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i)
      positivity
    rw [← mul_pow]
    exact pow_lt_one₀ hnn hlt1 (ne_of_gt hM_pos)
  have hfinal_K : (((speedProd v : ℝ) ^ 2) * (((H₀r : ℝ) * (flagKSub n r : ℝ) / (D : ℝ)) ^ n)) ^ K < 1 := by
    have hlhs_eq : (((speedProd v : ℝ) ^ 2) * (((H₀r : ℝ) * (flagKSub n r : ℝ) / (D : ℝ)) ^ n)) ^ K =
        ((H₀r : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K)) *
          ((v i₁ : ℝ) ^ 2) ^ M * ((flagKSub n r : ℝ) / (D : ℝ)) ^ M := by
      simp only [hprod_v, mul_pow, div_pow, ← pow_mul]
      have hnv : n * (2 * K) = 2 * M := by dsimp only [M]; ring
      have hnk : n * K = M := rfl
      have hv_ne : (v i₁ : ℝ) ^ (2 * M) ≠ 0 := ne_of_gt (pow_pos hv1_pos _)
      have hD_ne : (D : ℝ) ^ M ≠ 0 := ne_of_gt (pow_pos hDR_pos _)
      rw [hnv, hnk]
      field_simp [hv_ne, hD_ne]
    rw [hlhs_eq]
    have hle1 : ((H₀r : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K)) *
        ((v i₁ : ℝ) ^ 2) ^ M * ((flagKSub n r : ℝ) / (D : ℝ)) ^ M ≤
        ((∏ j ∈ sKeep, q j) ^ M * (∑ i : Fin n, shapeW (u i)) ^ M) *
          ((v i₁ : ℝ) ^ 2) ^ M * ((flagKSub n r : ℝ) / (D : ℝ)) ^ M :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hshape_M (pow_nonneg (sq_nonneg _) M))
        (pow_nonneg (le_of_lt (div_pos hKsub_pos hDR_pos)) M)
    have hrearr : ((∏ j ∈ sKeep, q j) ^ M * (∑ i : Fin n, shapeW (u i)) ^ M) *
        ((v i₁ : ℝ) ^ 2) ^ M * ((flagKSub n r : ℝ) / (D : ℝ)) ^ M =
        ((∏ j ∈ sKeep, q j) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i))) ^ M *
          ((flagKSub n r : ℝ) / (D : ℝ)) ^ M := by
      rw [mul_pow, mul_pow]; ring
    linarith
  have hfinal_R : ((speedProd v : ℝ) ^ 2) * (((H₀r : ℝ) * (flagKSub n r : ℝ) / (D : ℝ)) ^ n) < 1 := by
    by_contra hge
    push Not at hge
    have hpow := one_le_pow₀ hge (n := K)
    linarith
  have hcast : ((((speedProd v : ℚ) ^ 2) * ((H₀r * flagKSub n r / D) ^ n) : ℚ) : ℝ) < (1 : ℚ) := by
    simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hfinal_R
  exact Rat.cast_lt.mp hcast


/-! #### Certified `K = 10` Middle & Pair Bounds for `n = 16, 17, 18`, `r = 3..8` -/

theorem hmid_k10_sixteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    (343207397864648818069868050427 : ℝ) * x ^ 18 ≤ (shapeQ x) ^ 159 := by
  exact mid_bound_of_brackets (A := 159) (B := 18)
    (r₁l := (3443 / 50000 : ℝ)) (r₁h := (861 / 12500 : ℝ))
    (r₂l := (871 / 1000 : ℝ)) (r₂h := (1089 / 1250 : ℝ))
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := le_of_lt hx0
      have hb : 0 ≤ (3443 / 50000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (3443 / 50000 : ℝ) ^ 2 := by norm_num
      suffices h : (3443 / 50000 : ℝ) ^ 2 * (-(2 * (159 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((159 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
        simpa using nonpos_of_mul_nonpos_right h hpos
      have hid : (3443 / 50000 : ℝ) ^ 2 * (-(2 * (159 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((159 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          -((18 : ℝ) * ((3443 / 50000 : ℝ) - x) ^ 2 + (414537 / 25000 : ℝ) * ((3443 / 50000 : ℝ) - x) * x + (99747 / 25000000 : ℝ) * x ^ 2) := by ring
      rw [hid]; have hnn : 0 ≤ (18 : ℝ) * ((3443 / 50000 : ℝ) - x) ^ 2 + (414537 / 25000 : ℝ) * ((3443 / 50000 : ℝ) - x) * x + (99747 / 25000000 : ℝ) * x ^ 2 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (861 / 12500 : ℝ) := by linarith
      have hb : 0 ≤ (871 / 1000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (20053 / 25000 : ℝ) ^ 2 := by norm_num
      suffices h : 0 ≤ (20053 / 25000 : ℝ) ^ 2 * (-(2 * (159 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((159 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) by
        exact nonneg_of_mul_nonneg_right h hpos
      have hid : (20053 / 25000 : ℝ) ^ 2 * (-(2 * (159 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((159 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          (1287 / 1562500 : ℝ) * ((871 / 1000 : ℝ) - x) ^ 2 + (3016398 / 15625 : ℝ) * ((871 / 1000 : ℝ) - x) * (x - (861 / 12500 : ℝ)) + (297 / 10000 : ℝ) * (x - (861 / 12500 : ℝ)) ^ 2 := by ring
      rw [hid]; positivity)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (1089 / 1250 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (161 / 1250 : ℝ) ^ 2 := by norm_num
      suffices h : (161 / 1250 : ℝ) ^ 2 * (-(2 * (159 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((159 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
        simpa using nonpos_of_mul_nonpos_right h hpos
      have hid : (161 / 1250 : ℝ) ^ 2 * (-(2 * (159 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((159 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          -((288 / 15625 : ℝ) * ((1 : ℝ) - x) ^ 2 + (19401 / 625 : ℝ) * ((1 : ℝ) - x) * (x - (1089 / 1250 : ℝ)) + (36 : ℝ) * (x - (1089 / 1250 : ℝ)) ^ 2) := by ring
      rw [hid]; have hnn : 0 ≤ (288 / 15625 : ℝ) * ((1 : ℝ) - x) ^ 2 + (19401 / 625 : ℝ) * ((1 : ℝ) - x) * (x - (1089 / 1250 : ℝ)) + (36 : ℝ) * (x - (1089 / 1250 : ℝ)) ^ 2 := by positivity
      linarith)
    (mid_hbox_of_nat 159 18 343207397864648818069868050427 3443 50000 861 12500
      (by omega) (by omega) (by omega) (by decide))
    (mid_hbox_of_nat 159 18 343207397864648818069868050427 871 1000 1089 1250
      (by omega) (by omega) (by omega) (by decide))
    (by exact_mod_cast (by decide : 343207397864648818069868050427 ≤ 2 ^ 159))

theorem hpair_u2_sixteen_r3 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((57817 / 500 : ℚ) : ℝ) * (shapeQ x) ^ 3 * ((16 : ℝ) - 2 * x) ^ 30 ≤
      ((16 : ℝ) ^ 2 - 2 * (16 : ℝ) * x - x ^ 2) ^ 16 := by
  have h := pair_u2_bound_of_bracket (n := 16) (r := 3) (C := (57817 / 500 : ℚ))
    (zl := (963 / 2000 : ℝ)) (zh := (241 / 500 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (963 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (963 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (963 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 16 3 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (963 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 16 3 x =
          -((8704 : ℝ) * ((963 / 2000 : ℝ) - x) ^ 4 + (3038468 / 125 : ℝ) * ((963 / 2000 : ℝ) - x) ^ 3 * x + (45203459007 / 2000000 : ℝ) * ((963 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (28007145193219 / 4000000000 : ℝ) * ((963 / 2000 : ℝ) - x) * x ^ 3 + (14343165956839 / 4000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (8704 : ℝ) * ((963 / 2000 : ℝ) - x) ^ 4 + (3038468 / 125 : ℝ) * ((963 / 2000 : ℝ) - x) ^ 3 * x + (45203459007 / 2000000 : ℝ) * ((963 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (28007145193219 / 4000000000 : ℝ) * ((963 / 2000 : ℝ) - x) * x ^ 3 + (14343165956839 / 4000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (241 / 500 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (259 / 500 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (259 / 500 : ℝ) ^ 4 * pairU2DerivPoly 16 3 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (259 / 500 : ℝ) ^ 4 * pairU2DerivPoly 16 3 x =
          (57318373311 / 15625000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (470511483051 / 62500000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (241 / 500 : ℝ)) + (1293150959 / 62500 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (241 / 500 : ℝ)) ^ 2 + (4732403 / 250 : ℝ) * ((1 : ℝ) - x) * (x - (241 / 500 : ℝ)) ^ 3 + (5764 : ℝ) * (x - (241 / 500 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 16 3 57817 500 963 2000 241 500
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_sixteen_r3
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 3 → Fin 16 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 3, ∑ i : Fin 16, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((374 : ℚ) * flagKSub 16 3 / D) ^ 16) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 16) (r := 3) (K := 10) (p₁ := 118) (pm := 1)
    (Cm := 343207397864648818069868050427) (Cp' := 57817 / 500) (H₀r := 374)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_sixteen hpair_u2_sixteen_r3
    (hH_k10_of_nat 16 3 10 118 1 343207397864648818069868050427 57817 500 374 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_sixteen_r4 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((16191 / 250 : ℚ) : ℝ) * (shapeQ x) ^ 4 * ((16 : ℝ) - 2 * x) ^ 30 ≤
      ((16 : ℝ) ^ 2 - 2 * (16 : ℝ) * x - x ^ 2) ^ 16 := by
  have h := pair_u2_bound_of_bracket (n := 16) (r := 4) (C := (16191 / 250 : ℚ))
    (zl := (1173 / 2000 : ℝ)) (zh := (587 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1173 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1173 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1173 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 16 4 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1173 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 16 4 x =
          -((12800 : ℝ) * ((1173 / 2000 : ℝ) - x) ^ 4 + (4424668 / 125 : ℝ) * ((1173 / 2000 : ℝ) - x) ^ 3 * x + (65166998631 / 2000000 : ℝ) * ((1173 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (19990019130109 / 2000000000 : ℝ) * ((1173 / 2000 : ℝ) - x) * x ^ 3 + (65154454596877 / 8000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (12800 : ℝ) * ((1173 / 2000 : ℝ) - x) ^ 4 + (4424668 / 125 : ℝ) * ((1173 / 2000 : ℝ) - x) ^ 3 * x + (65166998631 / 2000000 : ℝ) * ((1173 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (19990019130109 / 2000000000 : ℝ) * ((1173 / 2000 : ℝ) - x) * x ^ 3 + (65154454596877 / 8000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (587 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (413 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (413 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 16 4 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (413 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 16 4 x =
          (173445725283 / 500000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (1753382068687 / 250000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (587 / 1000 : ℝ)) + (9863005973 / 500000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (587 / 1000 : ℝ)) ^ 2 + (2309582 / 125 : ℝ) * ((1 : ℝ) - x) * (x - (587 / 1000 : ℝ)) ^ 3 + (5764 : ℝ) * (x - (587 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 16 4 16191 250 1173 2000 587 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_sixteen_r4
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin 16 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 4, ∑ i : Fin 16, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((293 : ℚ) * flagKSub 16 4 / D) ^ 16) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 16) (r := 4) (K := 10) (p₁ := 109) (pm := 1)
    (Cm := 343207397864648818069868050427) (Cp' := 16191 / 250) (H₀r := 293)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_sixteen hpair_u2_sixteen_r4
    (hH_k10_of_nat 16 4 10 109 1 343207397864648818069868050427 16191 250 293 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_sixteen_r5 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((34841 / 1000 : ℚ) : ℝ) * (shapeQ x) ^ 5 * ((16 : ℝ) - 2 * x) ^ 30 ≤
      ((16 : ℝ) ^ 2 - 2 * (16 : ℝ) * x - x ^ 2) ^ 16 := by
  have h := pair_u2_bound_of_bracket (n := 16) (r := 5) (C := (34841 / 1000 : ℚ))
    (zl := (1317 / 2000 : ℝ)) (zh := (659 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1317 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1317 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1317 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 16 5 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1317 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 16 5 x =
          -((16896 : ℝ) * ((1317 / 2000 : ℝ) - x) ^ 4 + (5808732 / 125 : ℝ) * ((1317 / 2000 : ℝ) - x) ^ 3 * x + (3401724663 / 80000 : ℝ) * ((1317 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (51798847275903 / 4000000000 : ℝ) * ((1317 / 2000 : ℝ) - x) * x ^ 3 + (1010610860379 / 2000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (16896 : ℝ) * ((1317 / 2000 : ℝ) - x) ^ 4 + (5808732 / 125 : ℝ) * ((1317 / 2000 : ℝ) - x) ^ 3 * x + (3401724663 / 80000 : ℝ) * ((1317 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (51798847275903 / 4000000000 : ℝ) * ((1317 / 2000 : ℝ) - x) * x ^ 3 + (1010610860379 / 2000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (659 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (341 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (341 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 16 5 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (341 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 16 5 x =
          (1165471974711 / 125000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (673928347763 / 100000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (659 / 1000 : ℝ)) + (1198528617 / 62500 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (659 / 1000 : ℝ)) ^ 2 + (1821039 / 100 : ℝ) * ((1 : ℝ) - x) * (x - (659 / 1000 : ℝ)) ^ 3 + (5764 : ℝ) * (x - (659 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 16 5 34841 1000 1317 2000 659 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_sixteen_r5
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 5 → Fin 16 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 5, ∑ i : Fin 16, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((228 : ℚ) * flagKSub 16 5 / D) ^ 16) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 16) (r := 5) (K := 10) (p₁ := 100) (pm := 1)
    (Cm := 343207397864648818069868050427) (Cp' := 34841 / 1000) (H₀r := 228)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_sixteen hpair_u2_sixteen_r5
    (hH_k10_of_nat 16 5 10 100 1 343207397864648818069868050427 34841 1000 228 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_sixteen_r6 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((18329 / 1000 : ℚ) : ℝ) * (shapeQ x) ^ 6 * ((16 : ℝ) - 2 * x) ^ 30 ≤
      ((16 : ℝ) ^ 2 - 2 * (16 : ℝ) * x - x ^ 2) ^ 16 := by
  have h := pair_u2_bound_of_bracket (n := 16) (r := 6) (C := (18329 / 1000 : ℚ))
    (zl := (1419 / 2000 : ℝ)) (zh := (71 / 100 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1419 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1419 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1419 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 16 6 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1419 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 16 6 x =
          -((20992 : ℝ) * ((1419 / 2000 : ℝ) - x) ^ 4 + (7198244 / 125 : ℝ) * ((1419 / 2000 : ℝ) - x) ^ 3 * x + (105111158871 / 2000000 : ℝ) * ((1419 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (15969861974743 / 1000000000 : ℝ) * ((1419 / 2000 : ℝ) - x) * x ^ 3 + (9120834888079 / 1600000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (20992 : ℝ) * ((1419 / 2000 : ℝ) - x) ^ 4 + (7198244 / 125 : ℝ) * ((1419 / 2000 : ℝ) - x) ^ 3 * x + (105111158871 / 2000000 : ℝ) * ((1419 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (15969861974743 / 1000000000 : ℝ) * ((1419 / 2000 : ℝ) - x) * x ^ 3 + (9120834888079 / 1600000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (71 / 100 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (29 / 100 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (29 / 100 : ℝ) ^ 4 * pairU2DerivPoly 16 6 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (29 / 100 : ℝ) ^ 4 * pairU2DerivPoly 16 6 x =
          (55353921 / 10000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (408601479 / 62500 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (71 / 100 : ℝ)) + (18797879 / 1000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (71 / 100 : ℝ)) ^ 2 + (450743 / 25 : ℝ) * ((1 : ℝ) - x) * (x - (71 / 100 : ℝ)) ^ 3 + (5764 : ℝ) * (x - (71 / 100 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 16 6 18329 1000 1419 2000 71 100
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_sixteen_r6
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 6 → Fin 16 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 6, ∑ i : Fin 16, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((176 : ℚ) * flagKSub 16 6 / D) ^ 16) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 16) (r := 6) (K := 10) (p₁ := 91) (pm := 1)
    (Cm := 343207397864648818069868050427) (Cp' := 18329 / 1000) (H₀r := 176)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_sixteen hpair_u2_sixteen_r6
    (hH_k10_of_nat 16 6 10 91 1 343207397864648818069868050427 18329 1000 176 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_sixteen_r7 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((1189 / 125 : ℚ) : ℝ) * (shapeQ x) ^ 7 * ((16 : ℝ) - 2 * x) ^ 30 ≤
      ((16 : ℝ) ^ 2 - 2 * (16 : ℝ) * x - x ^ 2) ^ 16 := by
  have h := pair_u2_bound_of_bracket (n := 16) (r := 7) (C := (1189 / 125 : ℚ))
    (zl := (187 / 250 : ℝ)) (zh := (1497 / 2000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (187 / 250 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (187 / 250 : ℝ) ^ 4 := by norm_num
      suffices hs : (187 / 250 : ℝ) ^ 4 * pairU2DerivPoly 16 7 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (187 / 250 : ℝ) ^ 4 * pairU2DerivPoly 16 7 x =
          -((25088 : ℝ) * ((187 / 250 : ℝ) - x) ^ 4 + (8588576 / 125 : ℝ) * ((187 / 250 : ℝ) - x) ^ 3 * x + (1955883343 / 31250 : ℝ) * ((187 / 250 : ℝ) - x) ^ 2 * x ^ 2 + (29643196391 / 1562500 : ℝ) * ((187 / 250 : ℝ) - x) * x ^ 3 + (112391371 / 488281250 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (25088 : ℝ) * ((187 / 250 : ℝ) - x) ^ 4 + (8588576 / 125 : ℝ) * ((187 / 250 : ℝ) - x) ^ 3 * x + (1955883343 / 31250 : ℝ) * ((187 / 250 : ℝ) - x) ^ 2 * x ^ 2 + (29643196391 / 1562500 : ℝ) * ((187 / 250 : ℝ) - x) * x ^ 3 + (112391371 / 488281250 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (1497 / 2000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (503 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (503 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 16 7 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (503 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 16 7 x =
          (49793011609243 / 4000000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (25703072982947 / 4000000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (1497 / 2000 : ℝ)) + (18561187003 / 1000000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (1497 / 2000 : ℝ)) ^ 2 + (17911819 / 1000 : ℝ) * ((1 : ℝ) - x) * (x - (1497 / 2000 : ℝ)) ^ 3 + (5764 : ℝ) * (x - (1497 / 2000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 16 7 1189 125 187 250 1497 2000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_sixteen_r7
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 7 → Fin 16 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 7, ∑ i : Fin 16, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((135 : ℚ) * flagKSub 16 7 / D) ^ 16) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 16) (r := 7) (K := 10) (p₁ := 82) (pm := 1)
    (Cm := 343207397864648818069868050427) (Cp' := 1189 / 125) (H₀r := 135)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_sixteen hpair_u2_sixteen_r7
    (hH_k10_of_nat 16 7 10 82 1 343207397864648818069868050427 1189 125 135 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_sixteen_r8 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((4893 / 1000 : ℚ) : ℝ) * (shapeQ x) ^ 8 * ((16 : ℝ) - 2 * x) ^ 30 ≤
      ((16 : ℝ) ^ 2 - 2 * (16 : ℝ) * x - x ^ 2) ^ 16 := by
  have h := pair_u2_bound_of_bracket (n := 16) (r := 8) (C := (4893 / 1000 : ℚ))
    (zl := (311 / 400 : ℝ)) (zh := (389 / 500 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (311 / 400 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (311 / 400 : ℝ) ^ 4 := by norm_num
      suffices hs : (311 / 400 : ℝ) ^ 4 * pairU2DerivPoly 16 8 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (311 / 400 : ℝ) ^ 4 * pairU2DerivPoly 16 8 x =
          -((29184 : ℝ) * ((311 / 400 : ℝ) - x) ^ 4 + (1996596 / 25 : ℝ) * ((311 / 400 : ℝ) - x) ^ 3 * x + (5815060143 / 80000 : ℝ) * ((311 / 400 : ℝ) - x) ^ 2 * x ^ 2 + (352244155061 / 16000000 : ℝ) * ((311 / 400 : ℝ) - x) * x ^ 3 + (22168505913 / 12800000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (29184 : ℝ) * ((311 / 400 : ℝ) - x) ^ 4 + (1996596 / 25 : ℝ) * ((311 / 400 : ℝ) - x) ^ 3 * x + (5815060143 / 80000 : ℝ) * ((311 / 400 : ℝ) - x) ^ 2 * x ^ 2 + (352244155061 / 16000000 : ℝ) * ((311 / 400 : ℝ) - x) * x ^ 3 + (22168505913 / 12800000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (389 / 500 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (111 / 500 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (111 / 500 : ℝ) ^ 4 * pairU2DerivPoly 16 8 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (111 / 500 : ℝ) ^ 4 * pairU2DerivPoly 16 8 x =
          (388081326287 / 31250000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (197852576927 / 31250000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (389 / 500 : ℝ)) + (2297128233 / 125000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (389 / 500 : ℝ)) ^ 2 + (2227766 / 125 : ℝ) * ((1 : ℝ) - x) * (x - (389 / 500 : ℝ)) ^ 3 + (5764 : ℝ) * (x - (389 / 500 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 16 8 4893 1000 311 400 389 500
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_sixteen_r8
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 8 → Fin 16 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 8, ∑ i : Fin 16, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((103 : ℚ) * flagKSub 16 8 / D) ^ 16) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 16) (r := 8) (K := 10) (p₁ := 73) (pm := 1)
    (Cm := 343207397864648818069868050427) (Cp' := 4893 / 1000) (H₀r := 103)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_sixteen hpair_u2_sixteen_r8
    (hH_k10_of_nat 16 8 10 73 1 343207397864648818069868050427 4893 1000 103 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hmid_k10_seventeen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    (1146962545550781297980145584828 : ℝ) * x ^ 18 ≤ (shapeQ x) ^ 169 := by
  exact mid_bound_of_brackets (A := 169) (B := 18)
    (r₁l := (799 / 12500 : ℝ)) (r₁h := (3197 / 50000 : ℝ))
    (r₂l := (4399 / 5000 : ℝ)) (r₂h := (22 / 25 : ℝ))
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := le_of_lt hx0
      have hb : 0 ≤ (799 / 12500 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (799 / 12500 : ℝ) ^ 2 := by norm_num
      suffices h : (799 / 12500 : ℝ) ^ 2 * (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
        simpa using nonpos_of_mul_nonpos_right h hpos
      have hid : (799 / 12500 : ℝ) ^ 2 * (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          -((18 : ℝ) * ((799 / 12500 : ℝ) - x) ^ 2 + (104351 / 6250 : ℝ) * ((799 / 12500 : ℝ) - x) * x + (14083 / 3906250 : ℝ) * x ^ 2) := by ring
      rw [hid]; have hnn : 0 ≤ (18 : ℝ) * ((799 / 12500 : ℝ) - x) ^ 2 + (104351 / 6250 : ℝ) * ((799 / 12500 : ℝ) - x) * x + (14083 / 3906250 : ℝ) * x ^ 2 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (3197 / 50000 : ℝ) := by linarith
      have hb : 0 ≤ (4399 / 5000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (40793 / 50000 : ℝ) ^ 2 := by norm_num
      suffices h : 0 ≤ (40793 / 50000 : ℝ) ^ 2 * (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) by
        exact nonneg_of_mul_nonneg_right h hpos
      have hid : (40793 / 50000 : ℝ) ^ 2 * (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          (25257 / 15625000 : ℝ) * ((4399 / 5000 : ℝ) - x) ^ 2 + (665645801 / 3125000 : ℝ) * ((4399 / 5000 : ℝ) - x) * (x - (3197 / 50000 : ℝ)) + (1321 / 312500 : ℝ) * (x - (3197 / 50000 : ℝ)) ^ 2 := by ring
      rw [hid]; positivity)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (22 / 25 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (3 / 25 : ℝ) ^ 2 := by norm_num
      suffices h : (3 / 25 : ℝ) ^ 2 * (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
        simpa using nonpos_of_mul_nonpos_right h hpos
      have hid : (3 / 25 : ℝ) ^ 2 * (-(2 * (169 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((169 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          -((6 / 125 : ℝ) * ((1 : ℝ) - x) ^ 2 + (786 / 25 : ℝ) * ((1 : ℝ) - x) * (x - (22 / 25 : ℝ)) + (36 : ℝ) * (x - (22 / 25 : ℝ)) ^ 2) := by ring
      rw [hid]; have hnn : 0 ≤ (6 / 125 : ℝ) * ((1 : ℝ) - x) ^ 2 + (786 / 25 : ℝ) * ((1 : ℝ) - x) * (x - (22 / 25 : ℝ)) + (36 : ℝ) * (x - (22 / 25 : ℝ)) ^ 2 := by positivity
      linarith)
    (mid_hbox_of_nat 169 18 1146962545550781297980145584828 799 12500 3197 50000
      (by omega) (by omega) (by omega) (by decide))
    (mid_hbox_of_nat 169 18 1146962545550781297980145584828 4399 5000 22 25
      (by omega) (by omega) (by omega) (by decide))
    (by exact_mod_cast (by decide : 1146962545550781297980145584828 ≤ 2 ^ 169))

theorem hpair_u2_seventeen_r3 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((131407 / 1000 : ℚ) : ℝ) * (shapeQ x) ^ 3 * ((17 : ℝ) - 2 * x) ^ 32 ≤
      ((17 : ℝ) ^ 2 - 2 * (17 : ℝ) * x - x ^ 2) ^ 17 := by
  have h := pair_u2_bound_of_bracket (n := 17) (r := 3) (C := (131407 / 1000 : ℚ))
    (zl := (957 / 2000 : ℝ)) (zh := (479 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (957 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (957 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (957 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 17 3 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (957 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 17 3 x =
          -((10404 : ℝ) * ((957 / 2000 : ℝ) - x) ^ 4 + (29137677 / 1000 : ℝ) * ((957 / 2000 : ℝ) - x) ^ 3 * x + (6794019603 / 250000 : ℝ) * ((957 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (1352167249473 / 160000000 : ℝ) * ((957 / 2000 : ℝ) - x) * x ^ 3 + (33736809434199 / 4000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (10404 : ℝ) * ((957 / 2000 : ℝ) - x) ^ 4 + (29137677 / 1000 : ℝ) * ((957 / 2000 : ℝ) - x) ^ 3 * x + (6794019603 / 250000 : ℝ) * ((957 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (1352167249473 / 160000000 : ℝ) * ((957 / 2000 : ℝ) - x) * x ^ 3 + (33736809434199 / 4000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (479 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (521 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (521 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 17 3 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (521 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 17 3 x =
          (89816934981 / 250000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (4581050774437 / 500000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (479 / 1000 : ℝ)) + (12631698501 / 500000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (479 / 1000 : ℝ)) ^ 2 + (579434 / 25 : ℝ) * ((1 : ℝ) - x) * (x - (479 / 1000 : ℝ)) ^ 3 + (7076 : ℝ) * (x - (479 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 17 3 131407 1000 957 2000 479 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_seventeen_r3
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 3 → Fin 17 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 3, ∑ i : Fin 17, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((441 : ℚ) * flagKSub 17 3 / D) ^ 17) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 17) (r := 3) (K := 10) (p₁ := 127) (pm := 1)
    (Cm := 1146962545550781297980145584828) (Cp' := 131407 / 1000) (H₀r := 441)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_seventeen hpair_u2_seventeen_r3
    (hH_k10_of_nat 17 3 10 127 1 1146962545550781297980145584828 131407 1000 441 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_seventeen_r4 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((73697 / 1000 : ℚ) : ℝ) * (shapeQ x) ^ 4 * ((17 : ℝ) - 2 * x) ^ 32 ≤
      ((17 : ℝ) ^ 2 - 2 * (17 : ℝ) * x - x ^ 2) ^ 17 := by
  have h := pair_u2_bound_of_bracket (n := 17) (r := 4) (C := (73697 / 1000 : ℚ))
    (zl := (1169 / 2000 : ℝ)) (zh := (117 / 200 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1169 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1169 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1169 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 17 4 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1169 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 17 4 x =
          -((15317 : ℝ) * ((1169 / 2000 : ℝ) - x) ^ 4 + (84956157 / 2000 : ℝ) * ((1169 / 2000 : ℝ) - x) ^ 3 * x + (156831771799 / 4000000 : ℝ) * ((1169 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (96401290896809 / 8000000000 : ℝ) * ((1169 / 2000 : ℝ) - x) * x ^ 3 + (20772831908837 / 8000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (15317 : ℝ) * ((1169 / 2000 : ℝ) - x) ^ 4 + (84956157 / 2000 : ℝ) * ((1169 / 2000 : ℝ) - x) ^ 3 * x + (156831771799 / 4000000 : ℝ) * ((1169 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (96401290896809 / 8000000000 : ℝ) * ((1169 / 2000 : ℝ) - x) * x ^ 3 + (20772831908837 / 8000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (117 / 200 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (83 / 200 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (83 / 200 : ℝ) ^ 4 * pairU2DerivPoly 17 4 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (83 / 200 : ℝ) ^ 4 * pairU2DerivPoly 17 4 x =
          (6160284863 / 800000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (68603296299 / 8000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (117 / 200 : ℝ)) + (482622793 / 20000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (117 / 200 : ℝ)) ^ 2 + (90557 / 4 : ℝ) * ((1 : ℝ) - x) * (x - (117 / 200 : ℝ)) ^ 3 + (7076 : ℝ) * (x - (117 / 200 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 17 4 73697 1000 1169 2000 117 200
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_seventeen_r4
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin 17 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 4, ∑ i : Fin 17, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((350 : ℚ) * flagKSub 17 4 / D) ^ 17) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 17) (r := 4) (K := 10) (p₁ := 118) (pm := 1)
    (Cm := 1146962545550781297980145584828) (Cp' := 73697 / 1000) (H₀r := 350)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_seventeen hpair_u2_seventeen_r4
    (hH_k10_of_nat 17 4 10 118 1 1146962545550781297980145584828 73697 1000 350 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_seventeen_r5 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((19841 / 500 : ℚ) : ℝ) * (shapeQ x) ^ 5 * ((17 : ℝ) - 2 * x) ^ 32 ≤
      ((17 : ℝ) ^ 2 - 2 * (17 : ℝ) * x - x ^ 2) ^ 17 := by
  have h := pair_u2_bound_of_bracket (n := 17) (r := 5) (C := (19841 / 500 : ℚ))
    (zl := (1313 / 2000 : ℝ)) (zh := (657 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1313 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1313 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1313 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 17 5 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1313 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 17 5 x =
          -((20230 : ℝ) * ((1313 / 2000 : ℝ) - x) ^ 4 + (13957799 / 250 : ℝ) * ((1313 / 2000 : ℝ) - x) ^ 3 * x + (102541682527 / 2000000 : ℝ) * ((1313 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (15671566687093 / 1000000000 : ℝ) * ((1313 / 2000 : ℝ) - x) * x ^ 3 + (870778073039 / 2000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (20230 : ℝ) * ((1313 / 2000 : ℝ) - x) ^ 4 + (13957799 / 250 : ℝ) * ((1313 / 2000 : ℝ) - x) ^ 3 * x + (102541682527 / 2000000 : ℝ) * ((1313 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (15671566687093 / 1000000000 : ℝ) * ((1313 / 2000 : ℝ) - x) * x ^ 3 + (870778073039 / 2000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (657 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (343 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (343 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 17 5 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (343 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 17 5 x =
          (1437063592201 / 125000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (205739336311 / 25000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (657 / 1000 : ℝ)) + (11728703837 / 500000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (657 / 1000 : ℝ)) ^ 2 + (1115761 / 50 : ℝ) * ((1 : ℝ) - x) * (x - (657 / 1000 : ℝ)) ^ 3 + (7076 : ℝ) * (x - (657 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 17 5 19841 500 1313 2000 657 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_seventeen_r5
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 5 → Fin 17 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 5, ∑ i : Fin 17, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((275 : ℚ) * flagKSub 17 5 / D) ^ 17) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 17) (r := 5) (K := 10) (p₁ := 109) (pm := 1)
    (Cm := 1146962545550781297980145584828) (Cp' := 19841 / 500) (H₀r := 275)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_seventeen hpair_u2_seventeen_r5
    (hH_k10_of_nat 17 5 10 109 1 1146962545550781297980145584828 19841 500 275 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_seventeen_r6 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((20889 / 1000 : ℚ) : ℝ) * (shapeQ x) ^ 6 * ((17 : ℝ) - 2 * x) ^ 32 ≤
      ((17 : ℝ) ^ 2 - 2 * (17 : ℝ) * x - x ^ 2) ^ 17 := by
  have h := pair_u2_bound_of_bracket (n := 17) (r := 6) (C := (20889 / 1000 : ℚ))
    (zl := (177 / 250 : ℝ)) (zh := (1417 / 2000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (177 / 250 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (177 / 250 : ℝ) ^ 4 := by norm_num
      suffices hs : (177 / 250 : ℝ) ^ 4 * pairU2DerivPoly 17 6 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (177 / 250 : ℝ) ^ 4 * pairU2DerivPoly 17 6 x =
          -((25143 : ℝ) * ((177 / 250 : ℝ) - x) ^ 4 + (3460911 / 50 : ℝ) * ((177 / 250 : ℝ) - x) ^ 3 * x + (3962488167 / 62500 : ℝ) * ((177 / 250 : ℝ) - x) ^ 2 * x ^ 2 + (301994400399 / 15625000 : ℝ) * ((177 / 250 : ℝ) - x) * x ^ 3 + (52568121 / 97656250 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (25143 : ℝ) * ((177 / 250 : ℝ) - x) ^ 4 + (3460911 / 50 : ℝ) * ((177 / 250 : ℝ) - x) ^ 3 * x + (3962488167 / 62500 : ℝ) * ((177 / 250 : ℝ) - x) ^ 2 * x ^ 2 + (301994400399 / 15625000 : ℝ) * ((177 / 250 : ℝ) - x) * x ^ 3 + (52568121 / 97656250 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (1417 / 2000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (583 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (583 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 17 6 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (583 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 17 6 x =
          (20971109068521 / 1600000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (64048218406681 / 8000000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (1417 / 2000 : ℝ)) + (46041575121 / 2000000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (1417 / 2000 : ℝ)) ^ 2 + (4420759 / 200 : ℝ) * ((1 : ℝ) - x) * (x - (1417 / 2000 : ℝ)) ^ 3 + (7076 : ℝ) * (x - (1417 / 2000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 17 6 20889 1000 177 250 1417 2000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_seventeen_r6
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 6 → Fin 17 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 6, ∑ i : Fin 17, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((215 : ℚ) * flagKSub 17 6 / D) ^ 17) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 17) (r := 6) (K := 10) (p₁ := 100) (pm := 1)
    (Cm := 1146962545550781297980145584828) (Cp' := 20889 / 1000) (H₀r := 215)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_seventeen hpair_u2_seventeen_r6
    (hH_k10_of_nat 17 6 10 100 1 1146962545550781297980145584828 20889 1000 215 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_seventeen_r7 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((5423 / 500 : ℚ) : ℝ) * (shapeQ x) ^ 7 * ((17 : ℝ) - 2 * x) ^ 32 ≤
      ((17 : ℝ) ^ 2 - 2 * (17 : ℝ) * x - x ^ 2) ^ 17 := by
  have h := pair_u2_bound_of_bracket (n := 17) (r := 7) (C := (5423 / 500 : ℚ))
    (zl := (373 / 500 : ℝ)) (zh := (1493 / 2000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (373 / 500 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (373 / 500 : ℝ) ^ 4 := by norm_num
      suffices hs : (373 / 500 : ℝ) ^ 4 * pairU2DerivPoly 17 7 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (373 / 500 : ℝ) ^ 4 * pairU2DerivPoly 17 7 x =
          -((30056 : ℝ) * ((373 / 500 : ℝ) - x) ^ 4 + (20664979 / 250 : ℝ) * ((373 / 500 : ℝ) - x) ^ 3 * x + (945580601 / 12500 : ℝ) * ((373 / 500 : ℝ) - x) ^ 2 * x ^ 2 + (1441335857959 / 62500000 : ℝ) * ((373 / 500 : ℝ) - x) * x ^ 3 + (236330103827 / 15625000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (30056 : ℝ) * ((373 / 500 : ℝ) - x) ^ 4 + (20664979 / 250 : ℝ) * ((373 / 500 : ℝ) - x) ^ 3 * x + (945580601 / 12500 : ℝ) * ((373 / 500 : ℝ) - x) ^ 2 * x ^ 2 + (1441335857959 / 62500000 : ℝ) * ((373 / 500 : ℝ) - x) * x ^ 3 + (236330103827 / 15625000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (1493 / 2000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (507 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (507 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 17 7 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (507 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 17 7 x =
          (1152258294203 / 4000000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (31256591405729 / 4000000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (1493 / 2000 : ℝ)) + (9073651737 / 400000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (1493 / 2000 : ℝ)) ^ 2 + (1097311 / 50 : ℝ) * ((1 : ℝ) - x) * (x - (1493 / 2000 : ℝ)) ^ 3 + (7076 : ℝ) * (x - (1493 / 2000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 17 7 5423 500 373 500 1493 2000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_seventeen_r7
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 7 → Fin 17 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 7, ∑ i : Fin 17, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((168 : ℚ) * flagKSub 17 7 / D) ^ 17) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 17) (r := 7) (K := 10) (p₁ := 91) (pm := 1)
    (Cm := 1146962545550781297980145584828) (Cp' := 5423 / 500) (H₀r := 168)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_seventeen hpair_u2_seventeen_r7
    (hH_k10_of_nat 17 7 10 91 1 1146962545550781297980145584828 5423 500 168 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_seventeen_r8 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((5581 / 1000 : ℚ) : ℝ) * (shapeQ x) ^ 8 * ((17 : ℝ) - 2 * x) ^ 32 ≤
      ((17 : ℝ) ^ 2 - 2 * (17 : ℝ) * x - x ^ 2) ^ 17 := by
  have h := pair_u2_bound_of_bracket (n := 17) (r := 8) (C := (5581 / 1000 : ℚ))
    (zl := (97 / 125 : ℝ)) (zh := (1553 / 2000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (97 / 125 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (97 / 125 : ℝ) ^ 4 := by norm_num
      suffices hs : (97 / 125 : ℝ) ^ 4 * pairU2DerivPoly 17 8 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (97 / 125 : ℝ) ^ 4 * pairU2DerivPoly 17 8 x =
          -((34969 : ℝ) * ((97 / 125 : ℝ) - x) ^ 4 + (12011469 / 125 : ℝ) * ((97 / 125 : ℝ) - x) ^ 3 * x + (1372615208 / 15625 : ℝ) * ((97 / 125 : ℝ) - x) ^ 2 * x ^ 2 + (10444172178 / 390625 : ℝ) * ((97 / 125 : ℝ) - x) * x ^ 3 + (1802451316 / 244140625 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (34969 : ℝ) * ((97 / 125 : ℝ) - x) ^ 4 + (12011469 / 125 : ℝ) * ((97 / 125 : ℝ) - x) ^ 3 * x + (1372615208 / 15625 : ℝ) * ((97 / 125 : ℝ) - x) ^ 2 * x ^ 2 + (10444172178 / 390625 : ℝ) * ((97 / 125 : ℝ) - x) * x ^ 3 + (1802451316 / 244140625 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (1553 / 2000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (447 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (447 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 17 8 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (447 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 17 8 x =
          (78579548082367 / 8000000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (61829012758627 / 8000000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (1553 / 2000 : ℝ)) + (44979848169 / 2000000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (1553 / 2000 : ℝ)) ^ 2 + (4369417 / 200 : ℝ) * ((1 : ℝ) - x) * (x - (1553 / 2000 : ℝ)) ^ 3 + (7076 : ℝ) * (x - (1553 / 2000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 17 8 5581 1000 97 125 1553 2000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_seventeen_r8
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 8 → Fin 17 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 8, ∑ i : Fin 17, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((130 : ℚ) * flagKSub 17 8 / D) ^ 17) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 17) (r := 8) (K := 10) (p₁ := 82) (pm := 1)
    (Cm := 1146962545550781297980145584828) (Cp' := 5581 / 1000) (H₀r := 130)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_seventeen hpair_u2_seventeen_r8
    (hH_k10_of_nat 17 8 10 82 1 1146962545550781297980145584828 5581 1000 130 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hmid_k10_eighteen : ∀ x : ℝ, 0 < x → x ≤ 1 →
    (3550581615136454113283028730952 : ℝ) * x ^ 18 ≤ (shapeQ x) ^ 179 := by
  exact mid_bound_of_brackets (A := 179) (B := 18)
    (r₁l := (1491 / 25000 : ℝ)) (r₁h := (2983 / 50000 : ℝ))
    (r₂l := (4437 / 5000 : ℝ)) (r₂h := (2219 / 2500 : ℝ))
    (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := le_of_lt hx0
      have hb : 0 ≤ (1491 / 25000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1491 / 25000 : ℝ) ^ 2 := by norm_num
      suffices h : (1491 / 25000 : ℝ) ^ 2 * (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
        simpa using nonpos_of_mul_nonpos_right h hpos
      have hid : (1491 / 25000 : ℝ) ^ 2 * (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          -((18 : ℝ) * ((1491 / 25000 : ℝ) - x) ^ 2 + (209949 / 12500 : ℝ) * ((1491 / 25000 : ℝ) - x) * x + (164877 / 31250000 : ℝ) * x ^ 2) := by ring
      rw [hid]; have hnn : 0 ≤ (18 : ℝ) * ((1491 / 25000 : ℝ) - x) ^ 2 + (209949 / 12500 : ℝ) * ((1491 / 25000 : ℝ) - x) * x + (164877 / 31250000 : ℝ) * x ^ 2 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (2983 / 50000 : ℝ) := by linarith
      have hb : 0 ≤ (4437 / 5000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (41387 / 50000 : ℝ) ^ 2 := by norm_num
      suffices h : 0 ≤ (41387 / 50000 : ℝ) ^ 2 * (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) by
        exact nonneg_of_mul_nonneg_right h hpos
      have hid : (41387 / 50000 : ℝ) ^ 2 * (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          (44087 / 125000000 : ℝ) * ((4437 / 5000 : ℝ) - x) ^ 2 + (1455953543 / 6250000 : ℝ) * ((4437 / 5000 : ℝ) - x) * (x - (2983 / 50000 : ℝ)) + (27 / 1250000 : ℝ) * (x - (2983 / 50000 : ℝ)) ^ 2 := by ring
      rw [hid]; positivity)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (2219 / 2500 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (281 / 2500 : ℝ) ^ 2 := by norm_num
      suffices h : (281 / 2500 : ℝ) ^ 2 * (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
        simpa using nonpos_of_mul_nonpos_right h hpos
      have hid : (281 / 2500 : ℝ) ^ 2 * (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
          -((17587 / 312500 : ℝ) * ((1 : ℝ) - x) ^ 2 + (39701 / 1250 : ℝ) * ((1 : ℝ) - x) * (x - (2219 / 2500 : ℝ)) + (36 : ℝ) * (x - (2219 / 2500 : ℝ)) ^ 2) := by ring
      rw [hid]; have hnn : 0 ≤ (17587 / 312500 : ℝ) * ((1 : ℝ) - x) ^ 2 + (39701 / 1250 : ℝ) * ((1 : ℝ) - x) * (x - (2219 / 2500 : ℝ)) + (36 : ℝ) * (x - (2219 / 2500 : ℝ)) ^ 2 := by positivity
      linarith)
    (mid_hbox_of_nat 179 18 3550581615136454113283028730952 1491 25000 2983 50000
      (by omega) (by omega) (by omega) (by decide))
    (mid_hbox_of_nat 179 18 3550581615136454113283028730952 4437 5000 2219 2500
      (by omega) (by omega) (by omega) (by decide))
    (by exact_mod_cast (by decide : 3550581615136454113283028730952 ≤ 2 ^ 179))

theorem hpair_u2_eighteen_r3 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((18523 / 125 : ℚ) : ℝ) * (shapeQ x) ^ 3 * ((18 : ℝ) - 2 * x) ^ 34 ≤
      ((18 : ℝ) ^ 2 - 2 * (18 : ℝ) * x - x ^ 2) ^ 18 := by
  have h := pair_u2_bound_of_bracket (n := 18) (r := 3) (C := (18523 / 125 : ℚ))
    (zl := (953 / 2000 : ℝ)) (zh := (477 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (953 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (953 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (953 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 18 3 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (953 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 18 3 x =
          -((12312 : ℝ) * ((953 / 2000 : ℝ) - x) ^ 4 + (17273511 / 500 : ℝ) * ((953 / 2000 : ℝ) - x) ^ 3 * x + (16136953211 / 500000 : ℝ) * ((953 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (4016026009219 / 400000000 : ℝ) * ((953 / 2000 : ℝ) - x) * x ^ 3 + (3897560602319 / 4000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (12312 : ℝ) * ((953 / 2000 : ℝ) - x) ^ 4 + (17273511 / 500 : ℝ) * ((953 / 2000 : ℝ) - x) ^ 3 * x + (16136953211 / 500000 : ℝ) * ((953 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (4016026009219 / 400000000 : ℝ) * ((953 / 2000 : ℝ) - x) * x ^ 3 + (3897560602319 / 4000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (477 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (523 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (523 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 18 3 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (523 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 18 3 x =
          (2388590690841 / 250000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (2762201519577 / 250000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (477 / 1000 : ℝ)) + (7621979747 / 250000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (477 / 1000 : ℝ)) ^ 2 + (3502546 / 125 : ℝ) * ((1 : ℝ) - x) * (x - (477 / 1000 : ℝ)) ^ 3 + (8572 : ℝ) * (x - (477 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 18 3 18523 125 953 2000 477 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_eighteen_r3
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 3 → Fin 18 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 3, ∑ i : Fin 18, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((515 : ℚ) * flagKSub 18 3 / D) ^ 18) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 18) (r := 3) (K := 10) (p₁ := 136) (pm := 1)
    (Cm := 3550581615136454113283028730952) (Cp' := 18523 / 125) (H₀r := 515)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_eighteen hpair_u2_eighteen_r3
    (hH_k10_of_nat 18 3 10 136 1 3550581615136454113283028730952 18523 125 515 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_eighteen_r4 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((20801 / 250 : ℚ) : ℝ) * (shapeQ x) ^ 4 * ((18 : ℝ) - 2 * x) ^ 34 ≤
      ((18 : ℝ) ^ 2 - 2 * (18 : ℝ) * x - x ^ 2) ^ 18 := by
  have h := pair_u2_bound_of_bracket (n := 18) (r := 4) (C := (20801 / 250 : ℚ))
    (zl := (233 / 400 : ℝ)) (zh := (583 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (233 / 400 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (233 / 400 : ℝ) ^ 4 := by norm_num
      suffices hs : (233 / 400 : ℝ) ^ 4 * pairU2DerivPoly 18 4 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (233 / 400 : ℝ) ^ 4 * pairU2DerivPoly 18 4 x =
          -((18144 : ℝ) * ((233 / 400 : ℝ) - x) ^ 4 + (1009053 / 20 : ℝ) * ((233 / 400 : ℝ) - x) ^ 3 * x + (3735619199 / 80000 : ℝ) * ((233 / 400 : ℝ) - x) ^ 2 * x ^ 2 + (115109981957 / 8000000 : ℝ) * ((233 / 400 : ℝ) - x) * x ^ 3 + (18777404637 / 12800000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (18144 : ℝ) * ((233 / 400 : ℝ) - x) ^ 4 + (1009053 / 20 : ℝ) * ((233 / 400 : ℝ) - x) ^ 3 * x + (3735619199 / 80000 : ℝ) * ((233 / 400 : ℝ) - x) ^ 2 * x ^ 2 + (115109981957 / 8000000 : ℝ) * ((233 / 400 : ℝ) - x) * x ^ 3 + (18777404637 / 12800000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (583 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (417 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (417 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 18 4 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (417 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 18 4 x =
          (5438114168963 / 500000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (645973182127 / 62500000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (583 / 1000 : ℝ)) + (2912868411 / 100000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (583 / 1000 : ℝ)) ^ 2 + (3421976 / 125 : ℝ) * ((1 : ℝ) - x) * (x - (583 / 1000 : ℝ)) ^ 3 + (8572 : ℝ) * (x - (583 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 18 4 20801 250 233 400 583 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_eighteen_r4
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin 18 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 4, ∑ i : Fin 18, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((412 : ℚ) * flagKSub 18 4 / D) ^ 18) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 18) (r := 4) (K := 10) (p₁ := 127) (pm := 1)
    (Cm := 3550581615136454113283028730952) (Cp' := 20801 / 250) (H₀r := 412)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_eighteen hpair_u2_eighteen_r4
    (hH_k10_of_nat 18 4 10 127 1 3550581615136454113283028730952 20801 250 412 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_eighteen_r5 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((11209 / 250 : ℚ) : ℝ) * (shapeQ x) ^ 5 * ((18 : ℝ) - 2 * x) ^ 34 ≤
      ((18 : ℝ) ^ 2 - 2 * (18 : ℝ) * x - x ^ 2) ^ 18 := by
  have h := pair_u2_bound_of_bracket (n := 18) (r := 5) (C := (11209 / 250 : ℚ))
    (zl := (1309 / 2000 : ℝ)) (zh := (131 / 200 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1309 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1309 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1309 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 18 5 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1309 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 18 5 x =
          -((23976 : ℝ) * ((1309 / 2000 : ℝ) - x) ^ 4 + (33190407 / 500 : ℝ) * ((1309 / 2000 : ℝ) - x) ^ 3 * x + (61168822273 / 1000000 : ℝ) * ((1309 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (37545707622961 / 2000000000 : ℝ) * ((1309 / 2000 : ℝ) - x) * x ^ 3 + (14755059823639 / 2000000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (23976 : ℝ) * ((1309 / 2000 : ℝ) - x) ^ 4 + (33190407 / 500 : ℝ) * ((1309 / 2000 : ℝ) - x) ^ 3 * x + (61168822273 / 1000000 : ℝ) * ((1309 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (37545707622961 / 2000000000 : ℝ) * ((1309 / 2000 : ℝ) - x) * x ^ 3 + (14755059823639 / 2000000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (131 / 200 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (69 / 200 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (69 / 200 : ℝ) ^ 4 * pairU2DerivPoly 18 5 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (69 / 200 : ℝ) ^ 4 * pairU2DerivPoly 18 5 x =
          (1387688021 / 200000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (19807604609 / 2000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (131 / 200 : ℝ)) + (70775043 / 2500 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (131 / 200 : ℝ)) ^ 2 + (674626 / 25 : ℝ) * ((1 : ℝ) - x) * (x - (131 / 200 : ℝ)) ^ 3 + (8572 : ℝ) * (x - (131 / 200 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 18 5 11209 250 1309 2000 131 200
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_eighteen_r5
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 5 → Fin 18 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 5, ∑ i : Fin 18, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((328 : ℚ) * flagKSub 18 5 / D) ^ 18) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 18) (r := 5) (K := 10) (p₁ := 118) (pm := 1)
    (Cm := 3550581615136454113283028730952) (Cp' := 11209 / 250) (H₀r := 328)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_eighteen hpair_u2_eighteen_r5
    (hH_k10_of_nat 18 5 10 118 1 3550581615136454113283028730952 11209 250 328 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_eighteen_r6 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((4723 / 200 : ℚ) : ℝ) * (shapeQ x) ^ 6 * ((18 : ℝ) - 2 * x) ^ 34 ≤
      ((18 : ℝ) ^ 2 - 2 * (18 : ℝ) * x - x ^ 2) ^ 18 := by
  have h := pair_u2_bound_of_bracket (n := 18) (r := 6) (C := (4723 / 200 : ℚ))
    (zl := (1413 / 2000 : ℝ)) (zh := (707 / 1000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (1413 / 2000 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (1413 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : (1413 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 18 6 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (1413 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 18 6 x =
          -((29808 : ℝ) * ((1413 / 2000 : ℝ) - x) ^ 4 + (41163633 / 500 : ℝ) * ((1413 / 2000 : ℝ) - x) ^ 3 * x + (151323722829 / 2000000 : ℝ) * ((1413 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (1446569357841 / 62500000 : ℝ) * ((1413 / 2000 : ℝ) - x) * x ^ 3 + (36609757839 / 1600000000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (29808 : ℝ) * ((1413 / 2000 : ℝ) - x) ^ 4 + (41163633 / 500 : ℝ) * ((1413 / 2000 : ℝ) - x) ^ 3 * x + (151323722829 / 2000000 : ℝ) * ((1413 / 2000 : ℝ) - x) ^ 2 * x ^ 2 + (1446569357841 / 62500000 : ℝ) * ((1413 / 2000 : ℝ) - x) * x ^ 3 + (36609757839 / 1600000000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (707 / 1000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (293 / 1000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (293 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 18 6 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (293 / 1000 : ℝ) ^ 4 * pairU2DerivPoly 18 6 x =
          (1635405571601 / 100000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (1207559228651 / 125000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (707 / 1000 : ℝ)) + (13906256737 / 500000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (707 / 1000 : ℝ)) ^ 2 + (668508 / 25 : ℝ) * ((1 : ℝ) - x) * (x - (707 / 1000 : ℝ)) ^ 3 + (8572 : ℝ) * (x - (707 / 1000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 18 6 4723 200 1413 2000 707 1000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_eighteen_r6
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 6 → Fin 18 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 6, ∑ i : Fin 18, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((260 : ℚ) * flagKSub 18 6 / D) ^ 18) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 18) (r := 6) (K := 10) (p₁ := 109) (pm := 1)
    (Cm := 3550581615136454113283028730952) (Cp' := 4723 / 200) (H₀r := 260)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_eighteen hpair_u2_eighteen_r6
    (hH_k10_of_nat 18 6 10 109 1 3550581615136454113283028730952 4723 200 260 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_eighteen_r7 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((6133 / 500 : ℚ) : ℝ) * (shapeQ x) ^ 7 * ((18 : ℝ) - 2 * x) ^ 34 ≤
      ((18 : ℝ) ^ 2 - 2 * (18 : ℝ) * x - x ^ 2) ^ 18 := by
  have h := pair_u2_bound_of_bracket (n := 18) (r := 7) (C := (6133 / 500 : ℚ))
    (zl := (149 / 200 : ℝ)) (zh := (1491 / 2000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (149 / 200 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (149 / 200 : ℝ) ^ 4 := by norm_num
      suffices hs : (149 / 200 : ℝ) ^ 4 * pairU2DerivPoly 18 7 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (149 / 200 : ℝ) ^ 4 * pairU2DerivPoly 18 7 x =
          -((35640 : ℝ) * ((149 / 200 : ℝ) - x) ^ 4 + (4916691 / 50 : ℝ) * ((149 / 200 : ℝ) - x) ^ 3 * x + (225704077 / 2500 : ℝ) * ((149 / 200 : ℝ) - x) ^ 2 * x ^ 2 + (55194983367 / 2000000 : ℝ) * ((149 / 200 : ℝ) - x) * x ^ 3 + (2393700197 / 400000000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (35640 : ℝ) * ((149 / 200 : ℝ) - x) ^ 4 + (4916691 / 50 : ℝ) * ((149 / 200 : ℝ) - x) ^ 3 * x + (225704077 / 2500 : ℝ) * ((149 / 200 : ℝ) - x) ^ 2 * x ^ 2 + (55194983367 / 2000000 : ℝ) * ((149 / 200 : ℝ) - x) * x ^ 3 + (2393700197 / 400000000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (1491 / 2000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (509 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (509 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 18 7 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (509 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 18 7 x =
          (50072406211683 / 4000000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (18932089000659 / 2000000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (1491 / 2000 : ℝ)) + (27444992741 / 1000000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (1491 / 2000 : ℝ)) ^ 2 + (3320427 / 125 : ℝ) * ((1 : ℝ) - x) * (x - (1491 / 2000 : ℝ)) ^ 3 + (8572 : ℝ) * (x - (1491 / 2000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 18 7 6133 500 149 200 1491 2000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_eighteen_r7
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 7 → Fin 18 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 7, ∑ i : Fin 18, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((205 : ℚ) * flagKSub 18 7 / D) ^ 18) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 18) (r := 7) (K := 10) (p₁ := 100) (pm := 1)
    (Cm := 3550581615136454113283028730952) (Cp' := 6133 / 500) (H₀r := 205)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_eighteen hpair_u2_eighteen_r7
    (hH_k10_of_nat 18 7 10 100 1 3550581615136454113283028730952 6133 500 205 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

theorem hpair_u2_eighteen_r8 : ∀ x : ℝ, 0 < x → x ≤ 1 →
    ((3157 / 500 : ℚ) : ℝ) * (shapeQ x) ^ 8 * ((18 : ℝ) - 2 * x) ^ 34 ≤
      ((18 : ℝ) ^ 2 - 2 * (18 : ℝ) * x - x ^ 2) ^ 18 := by
  have h := pair_u2_bound_of_bracket (n := 18) (r := 8) (C := (3157 / 500 : ℚ))
    (zl := (31 / 40 : ℝ)) (zh := (1551 / 2000 : ℝ)) (by omega) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x := hx0
      have hb : 0 ≤ (31 / 40 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (31 / 40 : ℝ) ^ 4 := by norm_num
      suffices hs : (31 / 40 : ℝ) ^ 4 * pairU2DerivPoly 18 8 x ≤ 0 by
        exact nonpos_of_mul_nonpos_right hs hpos
      have hid : (31 / 40 : ℝ) ^ 4 * pairU2DerivPoly 18 8 x =
          -((41472 : ℝ) * ((31 / 40 : ℝ) - x) ^ 4 + (1143567 / 10 : ℝ) * ((31 / 40 : ℝ) - x) ^ 3 * x + (83934731 / 800 : ℝ) * ((31 / 40 : ℝ) - x) ^ 2 * x ^ 2 + (51264461 / 1600 : ℝ) * ((31 / 40 : ℝ) - x) * x ^ 3 + (1950553 / 1280000 : ℝ) * x ^ 4) := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; have hnn : 0 ≤ (41472 : ℝ) * ((31 / 40 : ℝ) - x) ^ 4 + (1143567 / 10 : ℝ) * ((31 / 40 : ℝ) - x) ^ 3 * x + (83934731 / 800 : ℝ) * ((31 / 40 : ℝ) - x) ^ 2 * x ^ 2 + (51264461 / 1600 : ℝ) * ((31 / 40 : ℝ) - x) * x ^ 3 + (1950553 / 1280000 : ℝ) * x ^ 4 := by positivity
      linarith)
    (fun x hx0 hx1 => by
      have ha : 0 ≤ x - (1551 / 2000 : ℝ) := by linarith
      have hb : 0 ≤ (1 : ℝ) - x := by linarith
      have hpos : (0 : ℝ) < (449 / 2000 : ℝ) ^ 4 := by norm_num
      suffices hs : 0 ≤ (449 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 18 8 x by
        exact nonneg_of_mul_nonneg_right hs hpos
      have hid : (449 / 2000 : ℝ) ^ 4 * pairU2DerivPoly 18 8 x =
          (153117488518407 / 8000000000000 : ℝ) * ((1 : ℝ) - x) ^ 4 + (2338212372243 / 250000000 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (1551 / 2000 : ℝ)) + (54409634731 / 2000000 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (1551 / 2000 : ℝ)) ^ 2 + (3305384 / 125 : ℝ) * ((1 : ℝ) - x) * (x - (1551 / 2000 : ℝ)) ^ 3 + (8572 : ℝ) * (x - (1551 / 2000 : ℝ)) ^ 4 := by unfold pairU2DerivPoly shapeQ; ring
      rw [hid]; positivity)
    (pair_u2_hbox_of_nat 18 8 3157 500 31 40 1551 2000
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide))
  simpa using h

theorem ellipsoid_bound_dual_eighteen_r8
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 8 → Fin 18 → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin 8, ∑ i : Fin 18, h a i * (v i : ℤ) = 0)
    {D : ℚ} (hD_pos : 0 < D)
    (hD_det : (gramMat (fun a i => (h a i : ℝ))).det ≤ (D : ℝ)) :
    ((speedProd v : ℚ) ^ 2) * (((160 : ℚ) * flagKSub 18 8 / D) ^ 18) < 1 := by
  exact ellipsoid_bound_of_dual_sublattice (n := 18) (r := 8) (K := 10) (p₁ := 91) (pm := 1)
    (Cm := 3550581615136454113283028730952) (Cp' := 3157 / 500) (H₀r := 160)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num)
    hmid_k10_eighteen hpair_u2_eighteen_r8
    (hH_k10_of_nat 18 8 10 91 1 3550581615136454113283028730952 3157 500 160 (by omega) (by decide))
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega))
    hv_pos hprim hce hh_li hh_orth hD_pos hD_det

end ReducedShapeFactor

/-! ### Section 4: Tier A Combinatorics (`𝔽_2` Saturated Lattice, Even-Elimination, Schur Parity, `[3,3,3]`, Pure-Kernel DP) -/

section TierACombinatorics

/-- Cast an integer relation vector to `ℚ^n`. -/
def vecQ {n : ℕ} (h : Fin n → ℤ) : Fin n → ℚ := fun i => (h i : ℚ)

/-- Cast an integer relation vector to `ℝ^n`. -/
def vecR {n : ℕ} (h : Fin n → ℤ) : Fin n → ℝ := fun i => (h i : ℝ)

/-- Support finset `{i | h i ≠ 0}` of an integer vector. -/
def supp {n : ℕ} (h : Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun i => h i ≠ 0

/-- Mod-2 reduction `h ↦ (h mod 2) ∈ (ZMod 2)^n` (an additive group homomorphism!). -/
def suppVec {n : ℕ} (h : Fin n → ℤ) : Fin n → ZMod 2 := fun i => (h i : ZMod 2)

/-- Parity of a mod-2 vector (`∑ i, u i : ZMod 2`). -/
def mod2Parity {n : ℕ} (u : Fin n → ZMod 2) : ZMod 2 := ∑ i : Fin n, u i

/-- Mod-2 dot product `∑ i, u i * w i : ZMod 2`. -/
def mod2Dot {n : ℕ} (u w : Fin n → ZMod 2) : ZMod 2 := ∑ i : Fin n, u i * w i

theorem suppVec_zero (n : ℕ) : suppVec (0 : Fin n → ℤ) = 0 := by
  funext i; simp [suppVec]

theorem suppVec_add {n : ℕ} (a b : Fin n → ℤ) : suppVec (a + b) = suppVec a + suppVec b := by
  funext i; simp [suppVec]

theorem suppVec_neg {n : ℕ} (a : Fin n → ℤ) : suppVec (-a) = suppVec a := by
  funext i
  simp only [suppVec, Pi.neg_apply, Int.cast_neg]
  exact CharTwo.neg_eq _

theorem suppVec_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℤ) :
    suppVec (∑ a ∈ s, f a) = ∑ a ∈ s, suppVec (f a) := by
  funext i
  simp [suppVec, Finset.sum_apply]

theorem suppVec_smul {n : ℕ} (c : ℤ) (a : Fin n → ℤ) :
    suppVec (c • a) = (c : ZMod 2) • suppVec a := by
  funext i; simp [suppVec]

theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

theorem suppVec_ne_zero_iff_mem_supp {n : ℕ} {h : Fin n → ℤ} (hh : h ∈ ternaryBox n) (i : Fin n) :
    suppVec h i ≠ 0 ↔ i ∈ supp h := by
  simp only [suppVec, supp, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases mem_ternaryBox.mp hh i with h' | h' | h' <;> simp [h']

theorem suppVec_eq_iff_supp_eq {n : ℕ} {a b : Fin n → ℤ}
    (ha : a ∈ ternaryBox n) (hb : b ∈ ternaryBox n) :
    suppVec a = suppVec b ↔ supp a = supp b := by
  constructor
  · intro h
    ext i
    rw [← suppVec_ne_zero_iff_mem_supp ha i, ← suppVec_ne_zero_iff_mem_supp hb i, h]
  · intro h
    funext i
    have hmem : i ∈ supp a ↔ i ∈ supp b := by rw [h]
    rcases mem_ternaryBox.mp ha i with ha' | ha' | ha' <;>
      rcases mem_ternaryBox.mp hb i with hb' | hb' | hb' <;>
      simp [suppVec, supp, ha', hb'] at hmem ⊢

theorem supp_card_eq_l1Weight {n : ℕ} {h : Fin n → ℤ} (hh : h ∈ ternaryBox n) :
    (supp h).card = l1Weight h := (l1Weight_eq_card_support hh).symm

theorem mod2Parity_suppVec {n : ℕ} {h : Fin n → ℤ} (hh : h ∈ ternaryBox n) :
    mod2Parity (suppVec h) = (l1Weight h : ZMod 2) := by
  unfold mod2Parity l1Weight
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases mem_ternaryBox.mp hh i with h' | h' | h' <;> simp [suppVec, h']

theorem mod2Parity_eq_one_iff_odd {n : ℕ} {h : Fin n → ℤ} (hh : h ∈ ternaryBox n) :
    mod2Parity (suppVec h) = 1 ↔ Odd (l1Weight h) := by
  rw [mod2Parity_suppVec hh]
  have h20 : (2 : ZMod 2) = 0 := by decide
  constructor
  · intro h1
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    rcases hnot with ⟨k, hk⟩
    rw [hk] at h1
    have h0 : ((k + k : ℕ) : ZMod 2) = 0 := by
      rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat, h20, zero_mul]
    rw [h0] at h1
    exact absurd h1 (by decide)
  · rintro ⟨k, hk⟩
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h20, zero_mul, zero_add, Nat.cast_one]

theorem mod2Parity_eq_zero_iff_even {n : ℕ} {h : Fin n → ℤ} (hh : h ∈ ternaryBox n) :
    mod2Parity (suppVec h) = 0 ↔ Even (l1Weight h) := by
  rw [← Nat.not_odd_iff_even, ← mod2Parity_eq_one_iff_odd hh]
  rcases zmod2_cases (mod2Parity (suppVec h)) with hz | hz <;> rw [hz] <;> decide

theorem mod2Dot_suppVec_self {n : ℕ} {h : Fin n → ℤ} :
    mod2Dot (suppVec h) (suppVec h) = mod2Parity (suppVec h) := by
  unfold mod2Dot mod2Parity
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (suppVec h i) with hz | hz <;> rw [hz] <;> decide

theorem mod2Dot_suppVec_eq_cast {n : ℕ} (a b : Fin n → ℤ) :
    mod2Dot (suppVec a) (suppVec b) = ((∑ i : Fin n, a i * b i : ℤ) : ZMod 2) := by
  unfold mod2Dot suppVec
  push_cast
  rfl

theorem abs_dotVec_ge_one_of_mod2Dot_one {n : ℕ} {a b : Fin n → ℤ}
    (h1 : mod2Dot (suppVec a) (suppVec b) = 1) :
    (1 : ℝ) ≤ (dotVec (vecR a) (vecR b)) ^ 2 := by
  set s : ℤ := ∑ i : Fin n, a i * b i
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [mod2Dot_suppVec_eq_cast] at h1
    change (s : ZMod 2) = 1 at h1
    rw [hs0, Int.cast_zero] at h1
    exact absurd h1 (by decide)
  have hs_sq : (1 : ℤ) ≤ s ^ 2 := by
    have : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs_ne
    have hsq : 1 ≤ s.natAbs * s.natAbs := Nat.mul_le_mul this this
    have : (s.natAbs * s.natAbs : ℤ) = s ^ 2 := by
      rw [← Int.natAbs_sq, sq]
    omega
  have hdot : dotVec (vecR a) (vecR b) = (s : ℝ) := by
    unfold dotVec vecR s; push_cast; rfl
  rw [hdot]
  exact_mod_cast hs_sq

theorem normSq_vecR_eq_l1Weight {n : ℕ} {h : Fin n → ℤ} (hh : h ∈ ternaryBox n) :
    normSq (vecR h) = (l1Weight h : ℝ) := by
  unfold normSq dotVec vecR
  have hsq : ∑ i : Fin n, (h i : ℝ) * (h i : ℝ) = ((∑ i : Fin n, h i * h i : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hsq, ← l1Weight_eq_sum_sq hh]
  simp

theorem neg_mem_ternaryRels {n : ℕ} {v : Fin n → ℕ} {h : Fin n → ℤ}
    (hh : h ∈ ternaryRels v) : -h ∈ ternaryRels v := by
  rw [mem_ternaryRels] at hh ⊢
  refine ⟨fun i => ?_, ?_⟩
  · rcases hh.1 i with h' | h' | h' <;> simp [h']
  · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hh.2, neg_zero]

theorem vecQ_add {n : ℕ} (a b : Fin n → ℤ) : vecQ (a + b) = vecQ a + vecQ b := by
  funext i; simp [vecQ]

theorem vecQ_neg {n : ℕ} (a : Fin n → ℤ) : vecQ (-a) = -vecQ a := by
  funext i; simp [vecQ]

theorem vecQ_smul {n : ℕ} (c : ℤ) (a : Fin n → ℤ) : vecQ (c • a) = (c : ℚ) • vecQ a := by
  funext i; simp [vecQ]

theorem vecQ_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℤ) :
    vecQ (∑ a ∈ s, f a) = ∑ a ∈ s, vecQ (f a) := by
  funext i; simp [vecQ, Finset.sum_apply]

/-- `ℚ`-linear independence of integer vectors implies `ℝ`-linear independence (via positive-definite Gram matrix). -/
theorem linearIndependent_real_of_rat {r n : ℕ} {h : Fin r → Fin n → ℤ}
    (hli : LinearIndependent ℚ (fun a => vecQ (h a))) :
    LinearIndependent ℝ (fun a => vecR (h a)) := by
  let GQ : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun a b => ∑ i : Fin n, (h a i : ℚ) * (h b i : ℚ)
  have hGQ_inj : Function.Injective GQ.mulVec := by
    intro c₁ c₂ heq
    have hdiff : GQ.mulVec (c₁ - c₂) = 0 := by
      rw [Matrix.mulVec_sub, heq, sub_self]
    let d : Fin r → ℚ := c₁ - c₂
    have hquad : ∑ i : Fin n, (∑ a : Fin r, d a * (h a i : ℚ)) ^ 2 = 0 := by
      have h1 : ∑ a : Fin r, d a * (GQ.mulVec d) a = 0 := by
        simp [d, hdiff]
      have h2 : ∑ a : Fin r, d a * (GQ.mulVec d) a =
          ∑ i : Fin n, (∑ a : Fin r, d a * (h a i : ℚ)) ^ 2 := by
        simp only [Matrix.mulVec, dotProduct, GQ, Matrix.of_apply]
        calc ∑ a : Fin r, d a * ∑ b : Fin r, (∑ i : Fin n, (h a i : ℚ) * (h b i : ℚ)) * d b
            = ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin n, (d a * (h a i : ℚ)) * (d b * (h b i : ℚ)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ a : Fin r, ∑ i : Fin n, ∑ b : Fin r, (d a * (h a i : ℚ)) * (d b * (h b i : ℚ)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : Fin n, ∑ a : Fin r, ∑ b : Fin r, (d a * (h a i : ℚ)) * (d b * (h b i : ℚ)) :=
              Finset.sum_comm
          _ = ∑ i : Fin n, (∑ a : Fin r, d a * (h a i : ℚ)) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [sq, Finset.sum_mul_sum]
      linarith
    have hzero_coord : ∀ i : Fin n, ∑ a : Fin r, d a * (h a i : ℚ) = 0 := by
      intro i
      have hle : (∑ a : Fin r, d a * (h a i : ℚ)) ^ 2 ≤
          ∑ j : Fin n, (∑ a : Fin r, d a * (h a j : ℚ)) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin n => (∑ a : Fin r, d a * (h a j : ℚ)) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq0 : (∑ a : Fin r, d a * (h a i : ℚ)) ^ 2 = 0 :=
        le_antisymm (hquad ▸ hle) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hcomb : ∑ a : Fin r, d a • vecQ (h a) = 0 := by
      funext i
      simpa [vecQ, Finset.sum_apply] using hzero_coord i
    have hd0 : ∀ a, d a = 0 := Fintype.linearIndependent_iff.mp hli d hcomb
    funext a
    exact sub_eq_zero.mp (hd0 a)
  have hGQ_det_ne : GQ.det ≠ 0 := by
    have hu := Matrix.mulVec_injective_iff_isUnit.mp hGQ_inj
    exact (isUnit_iff_ne_zero).mp ((Matrix.isUnit_iff_isUnit_det GQ).mp hu)
  have hGR_eq : gramMat (fun a => vecR (h a)) = GQ.map (Rat.castHom ℝ) := by
    ext a b
    simp [gramMat, dotVec, vecR, GQ, Matrix.map_apply]
  have hGR_det_ne : (gramMat (fun a => vecR (h a))).det ≠ 0 := by
    rw [hGR_eq]
    change ((Rat.castHom ℝ).mapMatrix GQ).det ≠ 0
    rw [← RingHom.map_det]
    exact Rat.cast_ne_zero.mpr hGQ_det_ne
  rw [Fintype.linearIndependent_iff]
  intro c hc a0
  have hmul : (gramMat (fun a => vecR (h a))).mulVec c = 0 := by
    funext a
    simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, Pi.zero_apply]
    have hdot : ∑ b : Fin r, dotVec (vecR (h a)) (vecR (h b)) * c b =
        dotVec (vecR (h a)) (∑ b : Fin r, c b • vecR (h b)) := by
      rw [dotVec_sum_right]
      refine Finset.sum_congr rfl fun b _ => by rw [dotVec_smul_right]; ring
    rw [hdot, hc, dotVec_zero_right]
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hGR_det_ne))
  have hc0 : c = 0 := hinj (by rw [hmul, Matrix.mulVec_zero])
  exact congrFun hc0 a0

/-! #### 4.1 Greedy Odd-Only Basis Existence -/

/-- Helper: extend a partial greedy basis of `S ⊆ ℤ^n` to a full greedy basis spanning `S` over `ℚ`. -/
theorem exists_greedy_basis_aux {n : ℕ} (S : Finset (Fin n → ℤ)) :
    ∀ (m k : ℕ), m = n - k → k ≤ n →
    ∀ (h : Fin k → Fin n → ℤ),
      (∀ a : Fin k, h a ∈ S) →
      LinearIndependent ℚ (fun a => vecQ (h a)) →
      (∀ a b : Fin k, a ≤ b → l1Weight (h a) ≤ l1Weight (h b)) →
      (∀ (j : Fin k) (x : Fin n → ℤ), x ∈ S →
        vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
        l1Weight (h j) ≤ l1Weight x) →
      ∃ (R : ℕ) (h' : Fin R → Fin n → ℤ),
        R ≤ n ∧
        (∀ a : Fin R, h' a ∈ S) ∧
        LinearIndependent ℚ (fun a => vecQ (h' a)) ∧
        (∀ a b : Fin R, a ≤ b → l1Weight (h' a) ≤ l1Weight (h' b)) ∧
        (∀ x ∈ S, vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h' a))) ∧
        (∀ (j : Fin R) (x : Fin n → ℤ), x ∈ S →
          vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h' ⟨a.1, by omega⟩)) →
          l1Weight (h' j) ≤ l1Weight x) := by
  intro m
  induction m with
  | zero =>
    intro k hmk hkn h hhS hli hmono hgreedy
    have hkeq : k = n := by omega
    refine ⟨k, h, hkn, hhS, hli, hmono, ?_, hgreedy⟩
    intro x _
    have hfin : Module.finrank ℚ (Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h a))) =
        Module.finrank ℚ (Fin n → ℚ) := by
      rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun, hkeq]
    have htop : Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h a)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq hfin
    rw [htop]
    exact Submodule.mem_top
  | succ m ih =>
    intro k hmk hkn h hhS hli hmono hgreedy
    classical
    let V := Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h a))
    let rem : Finset (Fin n → ℤ) := S.filter fun x => vecQ x ∉ V
    by_cases hrem : rem.Nonempty
    · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := Finset.exists_min_image rem l1Weight hrem
      have hx₀S : x₀ ∈ S := (Finset.mem_filter.mp hx₀_mem).1
      have hx₀V : vecQ x₀ ∉ V := (Finset.mem_filter.mp hx₀_mem).2
      let h1 : Fin (k + 1) → Fin n → ℤ := Fin.snoc h x₀
      have hh1_S : ∀ a : Fin (k + 1), h1 a ∈ S := by
        intro a
        refine Fin.lastCases ?_ (fun j => ?_) a
        · simpa [h1] using hx₀S
        · simpa [h1] using hhS j
      have hh1_li : LinearIndependent ℚ (fun a : Fin (k + 1) => vecQ (h1 a)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum : (∑ j : Fin k, c j.castSucc • vecQ (h j)) + c (Fin.last k) • vecQ x₀ = 0 := by
          rw [Fin.sum_univ_castSucc] at hc
          simpa [h1] using hc
        have hclast : c (Fin.last k) = 0 := by
          by_contra hcne
          have hmem : vecQ x₀ ∈ V := by
            have h1' : vecQ x₀ = (-(c (Fin.last k))⁻¹) • ∑ j : Fin k, c j.castSucc • vecQ (h j) := by
              have h2 : c (Fin.last k) • vecQ x₀ = -(∑ j : Fin k, c j.castSucc • vecQ (h j)) :=
                eq_neg_of_add_eq_zero_right hsum
              rw [← inv_smul_smul₀ hcne (vecQ x₀), h2, smul_neg, neg_smul]
            rw [h1']
            exact Submodule.smul_mem V _ (Submodule.sum_mem V fun j _ =>
              Submodule.smul_mem V _ (Submodule.subset_span ⟨j, rfl⟩))
          exact hx₀V hmem
        rw [hclast, zero_smul, add_zero] at hsum
        have hcinit : ∀ j : Fin k, c j.castSucc = 0 :=
          Fintype.linearIndependent_iff.mp hli _ hsum
        intro a
        exact Fin.lastCases hclast hcinit a
      have hh1_mono : ∀ a b : Fin (k + 1), a ≤ b → l1Weight (h1 a) ≤ l1Weight (h1 b) := by
        intro a b
        refine Fin.lastCases ?_ (fun b' => ?_) b
        · refine Fin.lastCases (fun _ => le_rfl) (fun a' _ => ?_) a
          · simp only [h1, Fin.snoc_castSucc, Fin.snoc_last]
            apply hgreedy a' x₀ hx₀S
            intro hx_in
            apply hx₀V
            refine Submodule.span_mono ?_ hx_in
            rintro _ ⟨i, rfl⟩
            exact ⟨⟨i.1, by omega⟩, rfl⟩
        · refine Fin.lastCases (fun hle => ?_) (fun a' hle => ?_) a
          · exfalso; have := b'.2; rw [Fin.le_iff_val_le_val] at hle; simp at hle; omega
          · simp only [h1, Fin.snoc_castSucc]
            exact hmono a' b' (Fin.le_iff_val_le_val.mpr (by simpa using Fin.le_iff_val_le_val.mp hle))
      have hh1_greedy : ∀ (j : Fin (k + 1)) (x : Fin n → ℤ), x ∈ S →
          vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h1 ⟨a.1, by omega⟩)) →
          l1Weight (h1 j) ≤ l1Weight x := by
        intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro x hxS hxnot
          simp only [h1, Fin.snoc_last]
          have hspan_eq : Submodule.span ℚ (Set.range fun a : Fin (Fin.last k).1 =>
              vecQ (h1 ⟨a.1, by omega⟩)) = V := by
            congr 1; ext y; simp only [Set.mem_range]
            constructor
            · rintro ⟨a, rfl⟩
              have ha2 : a.1 < k := a.2
              refine ⟨⟨a.1, ha2⟩, ?_⟩
              have heq : (⟨a.1, by omega⟩ : Fin (k + 1)) = (⟨a.1, ha2⟩ : Fin k).castSucc := rfl
              rw [heq]; simp [h1]
            · rintro ⟨a, rfl⟩
              have ha2 : a.1 < (Fin.last k).1 := a.2
              refine ⟨⟨a.1, ha2⟩, ?_⟩
              have heq : (⟨a.1, by omega⟩ : Fin (k + 1)) = a.castSucc := rfl
              rw [heq]; simp [h1]
          rw [hspan_eq] at hxnot
          exact hx₀_min x (Finset.mem_filter.mpr ⟨hxS, hxnot⟩)
        · intro x hxS hxnot
          simp only [h1, Fin.snoc_castSucc]
          apply hgreedy j' x hxS
          intro hmem
          apply hxnot
          have hspan_eq : Submodule.span ℚ (Set.range fun a : Fin j'.castSucc.1 =>
              vecQ (h1 ⟨a.1, by omega⟩)) =
              Submodule.span ℚ (Set.range fun a : Fin j'.1 => vecQ (h ⟨a.1, by omega⟩)) := by
            congr 1; ext y; simp only [Set.mem_range]
            constructor
            · rintro ⟨a, rfl⟩
              have ha2 : a.1 < j'.1 := a.2
              refine ⟨⟨a.1, ha2⟩, ?_⟩
              have heq : (⟨a.1, by omega⟩ : Fin (k + 1)) = (⟨a.1, by omega⟩ : Fin k).castSucc := rfl
              rw [heq]; dsimp only [h1]; rw [Fin.snoc_castSucc]
            · rintro ⟨a, rfl⟩
              have ha2 : a.1 < j'.castSucc.1 := a.2
              refine ⟨⟨a.1, ha2⟩, ?_⟩
              have heq : (⟨a.1, by omega⟩ : Fin (k + 1)) = (⟨a.1, by omega⟩ : Fin k).castSucc := rfl
              rw [heq]; dsimp only [h1]; rw [Fin.snoc_castSucc]
          rwa [hspan_eq]
      exact ih (k + 1) (by omega) (by omega) h1 hh1_S hh1_li hh1_mono hh1_greedy
    · refine ⟨k, h, hkn, hhS, hli, hmono, ?_, hgreedy⟩
      intro x hxS
      by_contra hnot
      exact hrem ⟨x, Finset.mem_filter.mpr ⟨hxS, hnot⟩⟩

/-- Existence of a greedy odd-only basis `h : Fin R → Fin n → ℤ` of `O = {h ∈ T : Odd ‖h‖₁}`. -/
theorem exists_greedy_odd_basis {n : ℕ} (v : Fin n → ℕ) :
    let O := (ternaryRels v).filter fun h => Odd (l1Weight h)
    ∃ (R : ℕ) (h : Fin R → Fin n → ℤ),
      R ≤ n ∧
      (∀ a : Fin R, h a ∈ O) ∧
      LinearIndependent ℚ (fun a => vecQ (h a)) ∧
      (∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b)) ∧
      (∀ x ∈ O, vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a))) ∧
      (∀ (j : Fin R) (x : Fin n → ℤ), x ∈ O →
        vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
        l1Weight (h j) ≤ l1Weight x) := by
  intro O
  exact exists_greedy_basis_aux O n 0 (by omega) (Nat.zero_le n) Fin.elim0
    (fun a => Fin.elim0 a) (linearIndependent_empty_type) (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)

/-! #### 4.2 Exact Mod-2 Lattice Coset Counts via Unimodular Annihilation -/

/-- Exact mod-2 lattice image `L(h) = {suppVec z | z ∈ ℤ^n, vecQ z ∈ span_ℚ(h)}`:
reusing `exists_unimodular_annihilating`, `L(h)` is the image of an injective `𝔽_2`-linear map
from `(Fin k → ZMod 2)`, so `|L(h)| = 2^k` **EXACTLY**! -/
theorem exists_mod2_param_of_rat_li {k n : ℕ} (hkn : k ≤ n) {h : Fin k → Fin n → ℤ}
    (hli : LinearIndependent ℚ (fun a => vecQ (h a))) :
    ∃ Φ : (Fin k → ZMod 2) → (Fin n → ZMod 2),
      Function.Injective Φ ∧
      (∀ c d, Φ (c + d) = Φ c + Φ d) ∧
      Φ 0 = 0 ∧
      (∀ z : Fin n → ℤ,
        vecQ z ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h a)) →
        ∃ c : Fin k → ZMod 2, Φ c = suppVec z) ∧
      (∀ c : Fin k → ZMod 2, ∃ z : Fin n → ℤ,
        vecQ z ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h a)) ∧
        suppVec z = Φ c) := by
  let H : Matrix (Fin k) (Fin n) ℤ := Matrix.of h
  obtain ⟨U, hU_det, hU_zero⟩ := exists_unimodular_annihilating hkn H
  have hU_sq : U.det * U.det = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU_det with h1 | h1 <;> simp [h1]
  let Uinv : Matrix (Fin n) (Fin n) ℤ := U.det • U.adjugate
  have hUUinv : U * Uinv = 1 := by
    dsimp only [Uinv]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hU_sq, one_smul]
  have hUinvU : Uinv * U = 1 := by
    dsimp only [Uinv]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hU_sq, one_smul]
  let b : Fin k → Fin n → ℤ := fun j i => Uinv ⟨n - k + j.1, by omega⟩ i
  have hb_orth_U : ∀ (j m : Fin k),
      ∑ i : Fin n, b j i * U i ⟨n - k + m.1, by omega⟩ = if j = m then 1 else 0 := by
    intro j m
    have h1 := congrFun (congrFun hUinvU ⟨n - k + j.1, by omega⟩) ⟨n - k + m.1, by omega⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, b] at h1 ⊢
    by_cases hjm : j = m
    · subst hjm; simp at h1 ⊢; exact h1
    · have hne : (⟨n - k + j.1, by omega⟩ : Fin n) ≠ ⟨n - k + m.1, by omega⟩ := by
        intro heq; apply hjm; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      simp [hjm, hne] at h1 ⊢; exact h1
  -- Express every `h a` as an integer combination of `b 0 .. b (k - 1)`
  let A : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun a j => (H * U) a ⟨n - k + j.1, by omega⟩
  have hh_eq : ∀ a : Fin k, h a = ∑ j : Fin k, A a j • b j := by
    intro a
    funext i
    have hHU : (H * U) * Uinv = H := by rw [Matrix.mul_assoc, hUUinv, Matrix.mul_one]
    have hval : ∑ x : Fin n, (H * U) a x * Uinv x i = h a i := by
      have h1 := congrFun (congrFun hHU a) i
      rw [Matrix.mul_apply] at h1
      simpa [H, Matrix.of_apply] using h1
    rw [← hval, Finset.sum_apply]
    have hsplit : ∑ x : Fin n, (H * U) a x * Uinv x i =
        (∑ x ∈ Finset.univ.filter (fun x : Fin n => x.1 < n - k), (H * U) a x * Uinv x i) +
        (∑ x ∈ Finset.univ.filter (fun x : Fin n => ¬ x.1 < n - k), (H * U) a x * Uinv x i) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hfirst0 : ∑ x ∈ Finset.univ.filter (fun x : Fin n => x.1 < n - k), (H * U) a x * Uinv x i = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxlt : x.1 < n - k := (Finset.mem_filter.mp hx).2
      have hz := hU_zero a ⟨x.1, hxlt⟩
      change (H * U) a x = 0 at hz
      rw [hz, zero_mul]
    rw [hfirst0, zero_add]
    refine Finset.sum_bij (fun x hx => (⟨x.1 - (n - k), by
        have := (Finset.mem_filter.mp hx).2; omega⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        have hv := congrArg Fin.val heq; dsimp at hv
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨n - k + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun x hx => by
        have hge : ¬ x.1 < n - k := (Finset.mem_filter.mp hx).2
        have hidx : (⟨n - k + (x.1 - (n - k)), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
        simp only [A, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, b, hidx])
  -- Show `span_ℚ(h) = span_ℚ(b)` via invertibility of `A` over `ℚ`!
  let AQ : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun a j => (A a j : ℚ)
  have hAQ_t_inj : Function.Injective AQᵀ.mulVec := by
    intro c₁ c₂ heq
    have hd : AQᵀ.mulVec (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    let d := c₁ - c₂
    have hcomb : ∑ a : Fin k, d a • vecQ (h a) = 0 := by
      have h1 : ∀ a : Fin k, vecQ (h a) = ∑ j : Fin k, (A a j : ℚ) • vecQ (b j) := fun a => by
        rw [hh_eq a, vecQ_sum]
        refine Finset.sum_congr rfl fun j _ => vecQ_smul _ _
      simp_rw [h1, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_smul]
      have hdj : ∑ a : Fin k, d a * (A a j : ℚ) = 0 := by
        have hdj' := congrFun hd j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, AQ, Matrix.of_apply,
          Pi.zero_apply] at hdj'
        dsimp only [d]; simpa [mul_comm] using hdj'
      rw [hdj, zero_smul]
    have hd0 := Fintype.linearIndependent_iff.mp hli d hcomb
    funext a; exact sub_eq_zero.mp (hd0 a)
  have hAQ_unit : IsUnit AQ := by
    have ht : IsUnit AQᵀ := Matrix.mulVec_injective_iff_isUnit.mp hAQ_t_inj
    rw [Matrix.isUnit_iff_isUnit_det] at ht ⊢
    simpa [Matrix.det_transpose] using ht
  have hspan_eq : Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h a)) =
      Submodule.span ℚ (Set.range fun j : Fin k => vecQ (b j)) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      change vecQ (h a) ∈ _
      rw [hh_eq a, vecQ_sum]
      exact Submodule.sum_mem _ fun j _ => by
        rw [vecQ_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      let AQinv := AQ⁻¹
      have hmul : AQinv * AQ = 1 := Matrix.nonsing_inv_mul AQ ((Matrix.isUnit_iff_isUnit_det AQ).mp hAQ_unit)
      have hbj : vecQ (b j) = ∑ a : Fin k, AQinv j a • vecQ (h a) := by
        have h1 : ∀ a : Fin k, vecQ (h a) = ∑ m : Fin k, AQ a m • vecQ (b m) := fun a => by
          rw [hh_eq a, vecQ_sum]
          refine Finset.sum_congr rfl fun m _ => vecQ_smul _ _
        simp_rw [h1, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hcoef : ∀ m : Fin k, (∑ a : Fin k, AQinv j a * AQ a m) = if j = m then 1 else 0 := fun m => by
          have := congrFun (congrFun hmul j) m
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        simp_rw [← Finset.sum_smul, hcoef]
        simp
      change vecQ (b j) ∈ _
      rw [hbj]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  -- Define `Φ(c) = ∑ j, c j • suppVec (b j)` and verify all 5 properties!
  let Φ : (Fin k → ZMod 2) → (Fin n → ZMod 2) := fun c => ∑ j : Fin k, c j • suppVec (b j)
  have hΦ_orth : ∀ (c : Fin k → ZMod 2) (m : Fin k),
      ∑ i : Fin n, Φ c i * (U i ⟨n - k + m.1, by omega⟩ : ZMod 2) = c m := by
    intro c m
    dsimp only [Φ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin k,
        ∑ i : Fin n, c j * suppVec (b j) i * (U i ⟨n - k + m.1, by omega⟩ : ZMod 2) =
          c j * (if j = m then 1 else 0) := by
      intro j
      have h1 : ∑ i : Fin n, c j * suppVec (b j) i * (U i ⟨n - k + m.1, by omega⟩ : ZMod 2) =
          c j * ∑ i : Fin n, ((b j i * U i ⟨n - k + m.1, by omega⟩ : ℤ) : ZMod 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [suppVec, mul_assoc]
      rw [h1, ← Int.cast_sum, hb_orth_U j m]
      split_ifs <;> simp
    simp_rw [hinner]
    simp
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ heq
    funext m
    rw [← hΦ_orth c₁ m, ← hΦ_orth c₂ m, heq]
  · intro c d
    dsimp only [Φ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, add_smul]
  · simp [Φ]
  · intro z hz
    rw [hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨q, hq⟩ := hz
    -- Prove `q m = ∑ i, z i * U i (n - k + m)` is an integer!
    let d : Fin k → ℤ := fun m => ∑ i : Fin n, z i * U i ⟨n - k + m.1, by omega⟩
    have hqd : ∀ m : Fin k, q m = (d m : ℚ) := by
      intro m
      have hdot : ∑ i : Fin n, vecQ z i * (U i ⟨n - k + m.1, by omega⟩ : ℚ) = (d m : ℚ) := by
        dsimp only [d, vecQ]; push_cast; rfl
      rw [← hdot, ← hq]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin k,
          ∑ i : Fin n, q j * vecQ (b j) i * (U i ⟨n - k + m.1, by omega⟩ : ℚ) =
            q j * (if j = m then 1 else 0) := by
        intro j
        have h1 : ∑ i : Fin n, q j * vecQ (b j) i * (U i ⟨n - k + m.1, by omega⟩ : ℚ) =
            q j * ((∑ i : Fin n, b j i * U i ⟨n - k + m.1, by omega⟩ : ℤ) : ℚ) := by
          rw [Int.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by simp [vecQ, mul_assoc]
        rw [h1, hb_orth_U j m]
        split_ifs <;> simp
      simp_rw [hinner]
      simp
    have hz_int : z = ∑ j : Fin k, d j • b j := by
      funext i
      have h1 := congrFun hq i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] at h1 ⊢
      have h2 : (∑ j : Fin k, (d j : ℚ) * (b j i : ℚ)) = (z i : ℚ) := by
        simpa [hqd] using h1
      exact_mod_cast h2.symm
    refine ⟨fun j => (d j : ZMod 2), ?_⟩
    rw [hz_int, suppVec_sum]
    refine Finset.sum_congr rfl fun j _ => (suppVec_smul (d j) (b j)).symm
  · intro c
    let z : Fin n → ℤ := ∑ j : Fin k, ((c j).val : ℤ) • b j
    refine ⟨z, ?_, ?_⟩
    · rw [hspan_eq]
      dsimp only [z]
      rw [vecQ_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [vecQ_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · dsimp only [z, Φ]
      rw [suppVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [suppVec_smul]
      simp

/-- Exact count of a linear predicate `{c : Fin k → ZMod 2 | ψ c = 1}` when `ψ` is additive and hits `1`. -/
theorem card_filter_zmod2_addHom {k : ℕ} (ψ : (Fin k → ZMod 2) → ZMod 2)
    (hadd : ∀ a b, ψ (a + b) = ψ a + ψ b) {c₁ : Fin k → ZMod 2} (hc₁ : ψ c₁ = 1) :
    2 * (Finset.univ.filter fun c : Fin k → ZMod 2 => ψ c = 1).card = 2 ^ k := by
  let S1 := Finset.univ.filter fun c : Fin k → ZMod 2 => ψ c = 1
  let S0 := Finset.univ.filter fun c : Fin k → ZMod 2 => ψ c = 0
  have hadd_self : ∀ x : Fin k → ZMod 2, x + x = 0 := fun x => by
    funext i; exact CharTwo.add_self_eq_zero (x i)
  have hdisj : Disjoint S1 S0 := by
    rw [Finset.disjoint_left]
    intro c h1 h0
    have h1' := (Finset.mem_filter.mp h1).2
    have h0' := (Finset.mem_filter.mp h0).2
    rw [h1'] at h0'; exact absurd h0' (by decide)
  have hunion : S1 ∪ S0 = Finset.univ := by
    ext c
    simp only [S1, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases zmod2_cases (ψ c) with h | h <;> simp [h]
  have hcard_eq : S0.card = S1.card := by
    refine Finset.card_bij (fun c _ => c + c₁) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, by rw [hadd, hc.2, hc₁, zero_add]⟩
    · intro a _ b _ heq
      have h1 : a + c₁ + c₁ = b + c₁ + c₁ := by rw [heq]
      simpa [add_assoc, hadd_self] using h1
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨c + c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hadd, hc.2, hc₁]; decide
      · rw [add_assoc, hadd_self, add_zero]
  have hsum : S1.card + S0.card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  change 2 * S1.card = 2 ^ k
  omega

/-- Exact count of `{c : Fin k → ZMod 2 | ψ₁ c = 1 ∧ ψ₂ c = 0}` is `≤ 2^(k - 2)` when `ψ₁ c₁ = 1`
and `ψ₂ c₁ = 1` (`k ≥ 2`). -/
theorem card_filter_zmod2_pair_le {k : ℕ} (hk : 2 ≤ k)
    (ψ₁ ψ₂ : (Fin k → ZMod 2) → ZMod 2)
    (hadd₁ : ∀ a b, ψ₁ (a + b) = ψ₁ a + ψ₁ b)
    (hadd₂ : ∀ a b, ψ₂ (a + b) = ψ₂ a + ψ₂ b)
    {c₁ : Fin k → ZMod 2} (h1 : ψ₁ c₁ = 1) (h2 : ψ₂ c₁ = 1) :
    (Finset.univ.filter fun c : Fin k → ZMod 2 => ψ₁ c = 1 ∧ ψ₂ c = 0).card ≤ 2 ^ (k - 2) := by
  let S10 := Finset.univ.filter fun c : Fin k → ZMod 2 => ψ₁ c = 1 ∧ ψ₂ c = 0
  change S10.card ≤ 2 ^ (k - 2)
  have hadd_self : ∀ x : Fin k → ZMod 2, x + x = 0 := fun x => by
    funext i; exact CharTwo.add_self_eq_zero (x i)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases hne : S10.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hne
    have hc₀1 : ψ₁ c₀ = 1 := (Finset.mem_filter.mp hc₀).2.1
    have hc₀2 : ψ₂ c₀ = 0 := (Finset.mem_filter.mp hc₀).2.2
    let S11 := Finset.univ.filter fun c : Fin k → ZMod 2 => ψ₁ c = 1 ∧ ψ₂ c = 1
    let S01 := Finset.univ.filter fun c : Fin k → ZMod 2 => ψ₁ c = 0 ∧ ψ₂ c = 1
    let S00 := Finset.univ.filter fun c : Fin k → ZMod 2 => ψ₁ c = 0 ∧ ψ₂ c = 0
    have hbij : ∀ (d : Fin k → ZMod 2) (a₁ a₂ : ZMod 2),
        ψ₁ d = a₁ → ψ₂ d = a₂ →
        S10.card = (Finset.univ.filter fun c => ψ₁ c = 1 + a₁ ∧ ψ₂ c = 0 + a₂).card := by
      intro d a₁ a₂ hd1 hd2
      refine Finset.card_bij (fun c _ => c + d) ?_ ?_ ?_
      · intro c hc
        rw [Finset.mem_filter] at hc ⊢
        exact ⟨Finset.mem_univ _, by rw [hadd₁, hc.2.1, hd1], by rw [hadd₂, hc.2.2, hd2]⟩
      · intro a _ b _ heq
        have := congrArg (· + d) heq
        simpa [add_assoc, hadd_self] using this
      · intro c hc
        rw [Finset.mem_filter] at hc
        refine ⟨c + d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · rw [hadd₁, hc.2.1, hd1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · rw [hadd₂, hc.2.2, hd2, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · rw [add_assoc, hadd_self, add_zero]
    have h10_11 : S10.card = S11.card := by
      have := hbij (c₀ + c₁) 0 1 (by rw [hadd₁, hc₀1, h1, h11]) (by rw [hadd₂, hc₀2, h2, zero_add])
      simpa [S11] using this
    have h10_01 : S10.card = S01.card := by
      have := hbij c₁ 1 1 h1 h2
      simpa [S01, h11] using this
    have h10_00 : S10.card = S00.card := by
      have := hbij c₀ 1 0 hc₀1 hc₀2
      simpa [S00, h11] using this
    have htot : S10.card + S11.card + S01.card + S00.card = 2 ^ k := by
      have hA : S10.card + S11.card = (Finset.univ.filter fun c => ψ₁ c = 1).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext c
          simp only [S10, S11, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases zmod2_cases (ψ₂ c) with hz | hz <;> simp [h, hz]
        · rw [Finset.disjoint_left]; intro c h1' h2'
          have := (Finset.mem_filter.mp h1').2.2
          have := (Finset.mem_filter.mp h2').2.2
          rw [‹ψ₂ c = 0›] at ‹ψ₂ c = 1›; exact absurd ‹(0 : ZMod 2) = 1› (by decide)
      have hB : S01.card + S00.card = (Finset.univ.filter fun c => ψ₁ c = 0).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext c
          simp only [S01, S00, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases zmod2_cases (ψ₂ c) with hz | hz <;> simp [h, hz]
        · rw [Finset.disjoint_left]; intro c h1' h2'
          have := (Finset.mem_filter.mp h1').2.2
          have := (Finset.mem_filter.mp h2').2.2
          rw [‹ψ₂ c = 1›] at ‹ψ₂ c = 0›; exact absurd ‹(1 : ZMod 2) = 0› (by decide)
      have h01 : (Finset.univ.filter fun c => ψ₁ c = 1).card +
          (Finset.univ.filter fun c => ψ₁ c = 0).card = 2 ^ k := by
        rw [← Finset.card_union_of_disjoint]
        · have hu : (Finset.univ.filter fun c => ψ₁ c = 1) ∪ (Finset.univ.filter fun c => ψ₁ c = 0) =
              Finset.univ := by
            ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rcases zmod2_cases (ψ₁ c) with hz | hz <;> simp [hz]
          rw [hu, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
        · rw [Finset.disjoint_left]; intro c h1' h2'
          have := (Finset.mem_filter.mp h1').2
          have := (Finset.mem_filter.mp h2').2
          rw [‹ψ₁ c = 1›] at ‹ψ₁ c = 0›; exact absurd ‹(1 : ZMod 2) = 0› (by decide)
      omega
    have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
      have : k = (k - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Exact mod-2 odd-coset finset `oddCosets h` of `span_ℚ(h)`: has card `2^(k - 1)` when `h` has an odd vector. -/
noncomputable def mod2Lattice {k n : ℕ} (h : Fin k → Fin n → ℤ) : Finset (Fin n → ZMod 2) := by
  classical
  exact Finset.univ.filter fun u =>
    ∃ z : Fin n → ℤ, vecQ z ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h a)) ∧ suppVec z = u

noncomputable def oddCosets {k n : ℕ} (h : Fin k → Fin n → ℤ) : Finset (Fin n → ZMod 2) := by
  classical
  exact (mod2Lattice h).filter fun u => mod2Parity u = 1

theorem mem_mod2Lattice {k n : ℕ} {h : Fin k → Fin n → ℤ} {u : Fin n → ZMod 2} :
    u ∈ mod2Lattice h ↔
      ∃ z : Fin n → ℤ, vecQ z ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h a)) ∧ suppVec z = u := by
  classical
  simp [mod2Lattice]

theorem mem_oddCosets {k n : ℕ} {h : Fin k → Fin n → ℤ} {u : Fin n → ZMod 2} :
    u ∈ oddCosets h ↔ u ∈ mod2Lattice h ∧ mod2Parity u = 1 := by
  classical
  simp [oddCosets]

theorem card_mod2Lattice_eq {k n : ℕ} (hkn : k ≤ n) {h : Fin k → Fin n → ℤ}
    (hli : LinearIndependent ℚ (fun a => vecQ (h a))) :
    (mod2Lattice h).card = 2 ^ k := by
  classical
  obtain ⟨Φ, hΦ_inj, _, _, hΦ_mem, hΦ_surj⟩ := exists_mod2_param_of_rat_li hkn hli
  have heq : mod2Lattice h = Finset.univ.image Φ := by
    ext u
    rw [mem_mod2Lattice, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, hc⟩ := hΦ_mem z hz
      exact ⟨c, Finset.mem_univ c, hc⟩
    · rintro ⟨c, _, rfl⟩
      exact hΦ_surj c
  rw [heq, Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

theorem card_oddCosets_eq {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {h : Fin k → Fin n → ℤ}
    (hli : LinearIndependent ℚ (fun a => vecQ (h a)))
    {z₀ : Fin n → ℤ} (hz₀ : vecQ z₀ ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h a)))
    (hodd : mod2Parity (suppVec z₀) = 1) :
    (oddCosets h).card = 2 ^ (k - 1) := by
  classical
  obtain ⟨Φ, hΦ_inj, hΦ_add, _, hΦ_mem, hΦ_surj⟩ := exists_mod2_param_of_rat_li hkn hli
  obtain ⟨c₁, hc₁⟩ := hΦ_mem z₀ hz₀
  let ψ : (Fin k → ZMod 2) → ZMod 2 := fun c => mod2Parity (Φ c)
  have hψ_add : ∀ a b, ψ (a + b) = ψ a + ψ b := fun a b => by
    simp only [ψ, hΦ_add, mod2Parity, Pi.add_apply, Finset.sum_add_distrib]
  have hψ_c1 : ψ c₁ = 1 := by simp [ψ, hc₁, hodd]
  have heq : oddCosets h = (Finset.univ.filter fun c => ψ c = 1).image Φ := by
    ext u
    rw [mem_oddCosets, mem_mod2Lattice, Finset.mem_image]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hp⟩
      obtain ⟨c, hc⟩ := hΦ_mem z hz
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ψ, hc, hp]⟩, hc⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨hΦ_surj c, (Finset.mem_filter.mp hc).2⟩
  rw [heq, Finset.card_image_of_injective _ hΦ_inj]
  have h2 := card_filter_zmod2_addHom ψ hψ_add hψ_c1
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  omega

theorem card_oddCosets_dot_zero_le {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {h : Fin k → Fin n → ℤ}
    (hli : LinearIndependent ℚ (fun a => vecQ (h a)))
    {z₀ : Fin n → ℤ} (hz₀_box : z₀ ∈ ternaryBox n)
    (hz₀ : vecQ z₀ ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h a)))
    (hodd : Odd (l1Weight z₀)) :
    ((oddCosets h).filter fun u => mod2Dot u (suppVec z₀) = 0).card ≤ 2 ^ (k - 2) := by
  classical
  obtain ⟨Φ, hΦ_inj, hΦ_add, _, hΦ_mem, hΦ_surj⟩ := exists_mod2_param_of_rat_li hkn hli
  obtain ⟨c₁, hc₁⟩ := hΦ_mem z₀ hz₀
  let ψ₁ : (Fin k → ZMod 2) → ZMod 2 := fun c => mod2Parity (Φ c)
  let ψ₂ : (Fin k → ZMod 2) → ZMod 2 := fun c => mod2Dot (Φ c) (suppVec z₀)
  have hψ₁_add : ∀ a b, ψ₁ (a + b) = ψ₁ a + ψ₁ b := fun a b => by
    simp only [ψ₁, hΦ_add, mod2Parity, Pi.add_apply, Finset.sum_add_distrib]
  have hψ₂_add : ∀ a b, ψ₂ (a + b) = ψ₂ a + ψ₂ b := fun a b => by
    simp only [ψ₂, hΦ_add, mod2Dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hpar : mod2Parity (suppVec z₀) = 1 := (mod2Parity_eq_one_iff_odd hz₀_box).mpr hodd
  have hψ₁_c1 : ψ₁ c₁ = 1 := by simp [ψ₁, hc₁, hpar]
  have hψ₂_c1 : ψ₂ c₁ = 1 := by simp [ψ₂, hc₁, mod2Dot_suppVec_self, hpar]
  have heq : ((oddCosets h).filter fun u => mod2Dot u (suppVec z₀) = 0) =
      (Finset.univ.filter fun c => ψ₁ c = 1 ∧ ψ₂ c = 0).image Φ := by
    ext u
    simp only [Finset.mem_filter, mem_oddCosets, mem_mod2Lattice, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨z, hz, rfl⟩, hp⟩, hd⟩
      obtain ⟨c, hc⟩ := hΦ_mem z hz
      exact ⟨c, ⟨by simp [ψ₁, hc, hp], by simp [ψ₂, hc, hd]⟩, hc⟩
    · rintro ⟨c, ⟨h1', h2'⟩, rfl⟩
      exact ⟨⟨hΦ_surj c, h1'⟩, h2'⟩
  rw [heq, Finset.card_image_of_injective _ hΦ_inj]
  exact card_filter_zmod2_pair_le hk ψ₁ ψ₂ hψ₁_add hψ₂_add hψ₁_c1 hψ₂_c1

/-! #### 4.3 Pivot Bound `|H_S| ≤ 2^k` and Splitting Bounds -/

/-- Coordinate pivot lemma (15 lines by induction on `k`):
every `k`-generated subspace `span_ℚ(w) ⊆ ℚ^n` is determined by at most `k` coordinates `P`. -/
theorem exists_pivot_coords {n : ℕ} :
    ∀ (k : ℕ) (w : Fin k → Fin n → ℚ),
      ∃ P : Finset (Fin n), P.card ≤ k ∧
        ∀ u ∈ Submodule.span ℚ (Set.range w), (∀ i ∈ P, u i = 0) → u = 0 := by
  intro k
  induction k with
  | zero =>
    intro w
    refine ⟨∅, by simp, fun u hu _ => ?_⟩
    have hbot : Submodule.span ℚ (Set.range w) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [hbot] at hu
    exact hu
  | succ k ih =>
    intro w
    let w' : Fin k → Fin n → ℚ := fun j => w j.castSucc
    let v : Fin n → ℚ := w (Fin.last k)
    obtain ⟨P', hP'_card, hP'_det⟩ := ih w'
    let V := Submodule.span ℚ (Set.range w)
    let V' := Submodule.span ℚ (Set.range w')
    have hsplit : ∀ u ∈ V, ∃ u' ∈ V', ∃ c : ℚ, u = u' + c • v := by
      intro u hu
      rw [Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨c, rfl⟩ := hu
      rw [Fin.sum_univ_castSucc]
      refine ⟨∑ i : Fin k, c i.castSucc • w' i, ?_, c (Fin.last k), rfl⟩
      exact Submodule.sum_mem V' fun i _ => Submodule.smul_mem V' _ (Submodule.subset_span ⟨i, rfl⟩)
    by_cases hex : ∃ u₀ ∈ V, (∀ i ∈ P', u₀ i = 0) ∧ u₀ ≠ 0
    · obtain ⟨u₀, hu₀V, hu₀P, hu₀_ne⟩ := hex
      have hex_i : ∃ i₀ : Fin n, u₀ i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu₀_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex_i
      obtain ⟨u₀', hu₀'V, c₀, hu₀_eq⟩ := hsplit u₀ hu₀V
      have hc₀_ne : c₀ ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul, add_zero] at hu₀_eq
        exact hu₀_ne (hP'_det u₀ (hu₀_eq ▸ hu₀'V) hu₀P)
      refine ⟨insert i₀ P', le_trans (Finset.card_insert_le _ _) (by omega), fun u huV huP => ?_⟩
      obtain ⟨u', hu'V, c, hu_eq⟩ := hsplit u huV
      have hdiff_in : u - (c / c₀) • u₀ ∈ V' := by
        have h1 : u - (c / c₀) • u₀ = u' - (c / c₀) • u₀' := by
          rw [hu_eq, hu₀_eq, smul_add, smul_smul, div_mul_cancel₀ _ hc₀_ne]
          abel
        rw [h1]
        exact Submodule.sub_mem V' hu'V (Submodule.smul_mem V' _ hu₀'V)
      have hdiff_P : ∀ i ∈ P', (u - (c / c₀) • u₀) i = 0 := by
        intro i hi
        simp [huP i (Finset.mem_insert_of_mem hi), hu₀P i hi]
      have hdiff0 : u - (c / c₀) • u₀ = 0 := hP'_det _ hdiff_in hdiff_P
      have hu_sc : u = (c / c₀) • u₀ := sub_eq_zero.mp hdiff0
      have hi₀_eq : (c / c₀) * u₀ i₀ = 0 := by
        have := congrFun hu_sc i₀
        simpa [huP i₀ (Finset.mem_insert_self _ _)] using this.symm
      have hcc0 : c / c₀ = 0 := (mul_eq_zero.mp hi₀_eq).resolve_right hi₀
      rw [hu_sc, hcc0, zero_smul]
    · push Not at hex
      exact ⟨P', le_trans hP'_card (Nat.le_succ k), hex⟩

/-- **Pivot Bound (`|H_S| ≤ 2^k`):** for any fixed mod-2 support `u` and any `k`-generated subspace
`span_ℚ(w)`, at most `2^k` ternary vectors in `span_ℚ(w)` can have `suppVec h = u`. -/
theorem card_H_S_le_two_pow {k n : ℕ} (w : Fin k → Fin n → ℚ) (u : Fin n → ZMod 2)
    (H : Finset (Fin n → ℤ))
    (hH_box : ∀ h ∈ H, h ∈ ternaryBox n)
    (hH_supp : ∀ h ∈ H, suppVec h = u)
    (hH_span : ∀ h ∈ H, vecQ h ∈ Submodule.span ℚ (Set.range w)) :
    H.card ≤ 2 ^ k := by
  classical
  obtain ⟨P, hP_card, hP_det⟩ := exists_pivot_coords k w
  let φ : (Fin n → ℤ) → (P → Bool) := fun h i => decide (h i.1 = 1)
  have hinj : Set.InjOn φ H := by
    intro h₁ hh₁ h₂ hh₂ heq
    have hdiff_in : vecQ h₁ - vecQ h₂ ∈ Submodule.span ℚ (Set.range w) :=
      Submodule.sub_mem _ (hH_span h₁ hh₁) (hH_span h₂ hh₂)
    have hdiff_P : ∀ i ∈ P, (vecQ h₁ - vecQ h₂) i = 0 := by
      intro i hi
      have hbi : decide (h₁ i = 1) = decide (h₂ i = 1) := congrFun heq ⟨i, hi⟩
      have hsi : suppVec h₁ i = suppVec h₂ i := by rw [hH_supp h₁ hh₁, hH_supp h₂ hh₂]
      simp only [Pi.sub_apply, vecQ, sub_eq_zero]
      rcases mem_ternaryBox.mp (hH_box h₁ hh₁) i with h' | h' | h' <;>
        rcases mem_ternaryBox.mp (hH_box h₂ hh₂) i with g' | g' | g' <;>
        simp [h', g', suppVec] at hbi hsi ⊢
    have hdiff0 : vecQ h₁ - vecQ h₂ = 0 := hP_det _ hdiff_in hdiff_P
    funext i
    have hq := congrFun (sub_eq_zero.mp hdiff0) i
    dsimp only [vecQ] at hq
    exact_mod_cast hq
  calc H.card = (H.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (P → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ P.card := by simp [Fintype.card_bool]
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hP_card

/-- Helper: for two distinct ternary vectors `h₀, h ∈ ternaryRels v` with the same support
(`suppVec h = suppVec h₀`), both `(h₀ + h)/2` and `(h₀ - h)/2` are ternary relations in `ternaryRels v`
with disjoint supports partitioning `supp h₀`. -/
def halfSum {n : ℕ} (h₀ h : Fin n → ℤ) : Fin n → ℤ := fun i => (h₀ i + h i) / 2
def halfDiff {n : ℕ} (h₀ h : Fin n → ℤ) : Fin n → ℤ := fun i => (h₀ i - h i) / 2

theorem halfSum_halfDiff_props {n : ℕ} {v : Fin n → ℕ} {h₀ h : Fin n → ℤ}
    (hh₀ : h₀ ∈ ternaryRels v) (hh : h ∈ ternaryRels v) (hsupp : suppVec h = suppVec h₀) :
    halfSum h₀ h ∈ ternaryRels v ∧
    halfDiff h₀ h ∈ ternaryRels v ∧
    l1Weight (halfSum h₀ h) + l1Weight (halfDiff h₀ h) = l1Weight h₀ ∧
    (halfSum h₀ h = 0 ↔ h = -h₀) ∧
    (halfDiff h₀ h = 0 ↔ h = h₀) ∧
    (∀ i, halfSum h₀ h i ≠ 0 → halfSum h₀ h i = h₀ i) ∧
    (∀ i, halfDiff h₀ h i ≠ 0 → halfDiff h₀ h i = h₀ i) ∧
    h = (2 : ℤ) • halfSum h₀ h - h₀ ∧
    h = h₀ - (2 : ℤ) • halfDiff h₀ h := by
  have hb₀ := (mem_ternaryRels.mp hh₀).1
  have hb := (mem_ternaryRels.mp hh).1
  have h2eq : ∀ i, 2 * halfSum h₀ h i = h₀ i + h i ∧ 2 * halfDiff h₀ h i = h₀ i - h i := by
    intro i
    have hsi := congrFun hsupp i
    rcases hb₀ i with a | a | a <;> rcases hb i with b | b | b <;>
      simp [suppVec, halfSum, halfDiff, a, b] at hsi ⊢
  have hbox_s : ∀ i, halfSum h₀ h i = -1 ∨ halfSum h₀ h i = 0 ∨ halfSum h₀ h i = 1 := by
    intro i; have hsi := congrFun hsupp i
    rcases hb₀ i with a | a | a <;> rcases hb i with b | b | b <;>
      simp [suppVec, halfSum, a, b] at hsi ⊢
  have hbox_d : ∀ i, halfDiff h₀ h i = -1 ∨ halfDiff h₀ h i = 0 ∨ halfDiff h₀ h i = 1 := by
    intro i; have hsi := congrFun hsupp i
    rcases hb₀ i with a | a | a <;> rcases hb i with b | b | b <;>
      simp [suppVec, halfDiff, a, b] at hsi ⊢
  have horth_s : ∑ i : Fin n, halfSum h₀ h i * (v i : ℤ) = 0 := by
    have h2 : 2 * ∑ i : Fin n, halfSum h₀ h i * (v i : ℤ) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin n, 2 * (halfSum h₀ h i * (v i : ℤ))
          = ∑ i : Fin n, (h₀ i + h i) * (v i : ℤ) :=
            Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, (h2eq i).1]
        _ = (∑ i : Fin n, h₀ i * (v i : ℤ)) + (∑ i : Fin n, h i * (v i : ℤ)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
        _ = 0 := by rw [(mem_ternaryRels.mp hh₀).2, (mem_ternaryRels.mp hh).2, add_zero]
    omega
  have horth_d : ∑ i : Fin n, halfDiff h₀ h i * (v i : ℤ) = 0 := by
    have h2 : 2 * ∑ i : Fin n, halfDiff h₀ h i * (v i : ℤ) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin n, 2 * (halfDiff h₀ h i * (v i : ℤ))
          = ∑ i : Fin n, (h₀ i - h i) * (v i : ℤ) :=
            Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, (h2eq i).2]
        _ = (∑ i : Fin n, h₀ i * (v i : ℤ)) - (∑ i : Fin n, h i * (v i : ℤ)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
        _ = 0 := by rw [(mem_ternaryRels.mp hh₀).2, (mem_ternaryRels.mp hh).2, sub_self]
    omega
  have hw_sum : l1Weight (halfSum h₀ h) + l1Weight (halfDiff h₀ h) = l1Weight h₀ := by
    unfold l1Weight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsi := congrFun hsupp i
    rcases hb₀ i with a | a | a <;> rcases hb i with b | b | b <;>
      simp [suppVec, halfSum, halfDiff, a, b] at hsi ⊢
  refine ⟨mem_ternaryRels.mpr ⟨hbox_s, horth_s⟩, mem_ternaryRels.mpr ⟨hbox_d, horth_d⟩, hw_sum,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hs0; funext i
      have h1 := (h2eq i).1; have h0 := congrFun hs0 i; simp at h0; rw [h0] at h1; simp only [Pi.neg_apply]; omega
    · intro heq; funext i; subst heq; simp [halfSum]
  · constructor
    · intro hd0; funext i
      have h1 := (h2eq i).2; have h0 := congrFun hd0 i; simp at h0; rw [h0] at h1; omega
    · intro heq; funext i; subst heq; simp [halfDiff]
  · intro i hne; have hsi := congrFun hsupp i
    rcases hb₀ i with a | a | a <;> rcases hb i with b | b | b <;>
      simp [suppVec, halfSum, a, b] at hsi hne ⊢
  · intro i hne; have hsi := congrFun hsupp i
    rcases hb₀ i with a | a | a <;> rcases hb i with b | b | b <;>
      simp [suppVec, halfDiff, a, b] at hsi hne ⊢
  · funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; have := (h2eq i).1; omega
  · funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; have := (h2eq i).2; omega

/-- **Weight `≤ 5` Uniqueness (`|H_S| ≤ 2`):** for ANY support `u` of size `≤ 5` (including `3, 4, 5`),
at most 2 ternary relations (`{h₀, -h₀}`) can have `suppVec h = u`! -/
theorem card_H_S_le_two_of_le_five {n : ℕ} {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (u : Fin n → ZMod 2)
    (H : Finset (Fin n → ℤ))
    (hH_rels : ∀ h ∈ H, h ∈ ternaryRels v)
    (hH_supp : ∀ h ∈ H, suppVec h = u)
    (hH_wt : ∀ h ∈ H, l1Weight h ≤ 5) :
    H.card ≤ 2 := by
  classical
  by_cases hne : H.Nonempty
  · obtain ⟨h₀, hh₀⟩ := hne
    have hsub : H ⊆ ({h₀, -h₀} : Finset (Fin n → ℤ)) := by
      intro h hh
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hprops := halfSum_halfDiff_props (hH_rels h₀ hh₀) (hH_rels h hh)
        (by rw [hH_supp h hh, hH_supp h₀ hh₀])
      have hs_ne : halfSum h₀ h ≠ 0 := mt hprops.2.2.2.1.mp hnot.2
      have hd_ne : halfDiff h₀ h ≠ 0 := mt hprops.2.2.2.2.1.mp hnot.1
      have hws : 3 ≤ l1Weight (halfSum h₀ h) :=
        l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.1 hs_ne
      have hwd : 3 ≤ l1Weight (halfDiff h₀ h) :=
        l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.2.1 hd_ne
      have hw0 : l1Weight h₀ ≤ 5 := hH_wt h₀ hh₀
      omega
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]; omega

/-- **Vector-Count Splitting Bound (Zero `±` Quotients!):**
For an odd support `u` of size `s`, any `h₀ ∈ H_u`, and any subset `G : Finset ℕ` of even weights:
$$|H_u| \le 2 + \sum_{j \in G,\ 4 \le j \le s - s_1} |E_j| + \sum_{j \notin G,\ 4 \le j \le s - s_1} |O_{s - j}|,$$
where `s_1` is any lower bound on `l1Weight` of elements of `O`. -/
theorem card_H_S_split_bound {n : ℕ} {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (u : Fin n → ZMod 2) (s s₁ : ℕ) (hs_odd : Odd s)
    (hs1_le : ∀ x ∈ (ternaryRels v).filter (fun h => Odd (l1Weight h)), s₁ ≤ l1Weight x)
    (H : Finset (Fin n → ℤ))
    (hH_rels : ∀ h ∈ H, h ∈ ternaryRels v)
    (hH_supp : ∀ h ∈ H, suppVec h = u)
    (hH_wt : ∀ h ∈ H, l1Weight h = s)
    (G : Finset ℕ) :
    let E_wt : ℕ → Finset (Fin n → ℤ) := fun j =>
      (ternaryRels v).filter fun x => x ≠ 0 ∧ l1Weight x = j
    let O_wt : ℕ → Finset (Fin n → ℤ) := fun w =>
      (ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = w
    let js : Finset ℕ := (Finset.range (s + 1)).filter fun j => Even j ∧ 4 ≤ j ∧ j + s₁ ≤ s
    H.card ≤ 2 +
      (∑ j ∈ js.filter (fun j => j ∈ G), (E_wt j).card) +
      (∑ j ∈ js.filter (fun j => j ∉ G), (O_wt (s - j)).card) := by
  classical
  intro E_wt O_wt js
  by_cases hne : H.Nonempty
  · obtain ⟨h₀, hh₀⟩ := hne
    let Hrem := (H.erase h₀).erase (-h₀)
    have hH_le : H.card ≤ 2 + Hrem.card := by
      have h1 : H ⊆ {h₀, -h₀} ∪ Hrem := by
        intro h hh
        by_cases h1' : h = h₀
        · simp [h1']
        · by_cases h2' : h = -h₀
          · simp [h2']
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', hh⟩⟩)
      exact le_trans (Finset.card_le_card h1) (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right Finset.card_le_two _))
    -- Define `splitEven` and `splitOdd` on `Hrem`
    let splitEven : (Fin n → ℤ) → Fin n → ℤ := fun h =>
      if Odd (l1Weight (halfSum h₀ h)) then halfDiff h₀ h else halfSum h₀ h
    let splitOdd : (Fin n → ℤ) → Fin n → ℤ := fun h =>
      if Odd (l1Weight (halfSum h₀ h)) then halfSum h₀ h else halfDiff h₀ h
    have hsplit_props : ∀ h ∈ Hrem,
        splitEven h ∈ ternaryRels v ∧ splitEven h ≠ 0 ∧ Even (l1Weight (splitEven h)) ∧
        splitOdd h ∈ ternaryRels v ∧ splitOdd h ≠ 0 ∧ Odd (l1Weight (splitOdd h)) ∧
        l1Weight (splitEven h) + l1Weight (splitOdd h) = s ∧
        l1Weight (splitEven h) ∈ js ∧
        (∀ i, splitEven h i ≠ 0 → splitEven h i = h₀ i) ∧
        (∀ i, splitOdd h i ≠ 0 → splitOdd h i = h₀ i) ∧
        (h = (2 : ℤ) • splitEven h - h₀ ∨ h = h₀ - (2 : ℤ) • splitEven h) ∧
        (h = (2 : ℤ) • splitOdd h - h₀ ∨ h = h₀ - (2 : ℤ) • splitOdd h) := by
      intro h hh
      have hhH : h ∈ H := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh)
      have hne_neg : h ≠ -h₀ := (Finset.mem_erase.mp hh).1
      have hne_pos : h ≠ h₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1
      have hp := halfSum_halfDiff_props (hH_rels h₀ hh₀) (hH_rels h hhH)
        (by rw [hH_supp h hhH, hH_supp h₀ hh₀])
      have hws_sum : l1Weight (halfSum h₀ h) + l1Weight (halfDiff h₀ h) = s := by
        rw [hp.2.2.1, hH_wt h₀ hh₀]
      have hs_ne : halfSum h₀ h ≠ 0 := mt hp.2.2.2.1.mp hne_neg
      have hd_ne : halfDiff h₀ h ≠ 0 := mt hp.2.2.2.2.1.mp hne_pos
      have hws3 : 3 ≤ l1Weight (halfSum h₀ h) := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hp.1 hs_ne
      have hwd3 : 3 ≤ l1Weight (halfDiff h₀ h) := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hp.2.1 hd_ne
      by_cases hodd_s : Odd (l1Weight (halfSum h₀ h))
      · have hev_d : Even (l1Weight (halfDiff h₀ h)) := by
          rcases hs_odd with ⟨a, ha⟩; rcases hodd_s with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
        have hwd4 : 4 ≤ l1Weight (halfDiff h₀ h) := by rcases hev_d with ⟨k, hk⟩; omega
        have hws_s1 : s₁ ≤ l1Weight (halfSum h₀ h) :=
          hs1_le _ (Finset.mem_filter.mpr ⟨hp.1, hodd_s⟩)
        simp only [splitEven, splitOdd, hodd_s, ↓reduceIte]
        refine ⟨hp.2.1, hd_ne, hev_d, hp.1, hs_ne, trivial, by omega, ?_,
          hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.1, Or.inr hp.2.2.2.2.2.2.2.2, Or.inl hp.2.2.2.2.2.2.2.1⟩
        simp only [js, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hev_d, hwd4, by omega⟩
      · have hev_s : Even (l1Weight (halfSum h₀ h)) := Nat.not_odd_iff_even.mp hodd_s
        have hodd_d : Odd (l1Weight (halfDiff h₀ h)) := by
          rcases hs_odd with ⟨a, ha⟩; rcases hev_s with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
        have hws4 : 4 ≤ l1Weight (halfSum h₀ h) := by rcases hev_s with ⟨k, hk⟩; omega
        have hwd_s1 : s₁ ≤ l1Weight (halfDiff h₀ h) :=
          hs1_le _ (Finset.mem_filter.mpr ⟨hp.2.1, hodd_d⟩)
        simp only [splitEven, splitOdd, hodd_s, ↓reduceIte]
        refine ⟨hp.1, hs_ne, hev_s, hp.2.1, hd_ne, hodd_d, hws_sum, ?_,
          hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, Or.inl hp.2.2.2.2.2.2.2.1, Or.inr hp.2.2.2.2.2.2.2.2⟩
        simp only [js, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hev_s, hws4, by omega⟩
    -- Helper: if `f : A → B` has every fiber of size `≤ 2` and `Im(f)` is disjoint from `-Im(f)` inside `B`
    -- (closed under negation), then `|A| ≤ |B|`!
    have hfiber_bound : ∀ (A B : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → Fin n → ℤ),
        (∀ h ∈ A, f h ∈ B) →
        (∀ b ∈ B, -b ∈ B) →
        (∀ h ∈ A, f h ≠ 0 ∧ ∀ i, f h i ≠ 0 → f h i = h₀ i) →
        (∀ h ∈ A, h = (2 : ℤ) • f h - h₀ ∨ h = h₀ - (2 : ℤ) • f h) →
        A.card ≤ B.card := by
      intro A B f hfB hBneg hf_sign hf_inv
      let Im := A.image f
      have hA_le : A.card ≤ 2 * Im.card := by
        have hsub : A ⊆ Im.biUnion (fun b => ({(2 : ℤ) • b - h₀, h₀ - (2 : ℤ) • b} : Finset (Fin n → ℤ))) := by
          intro h hh
          rw [Finset.mem_biUnion]
          refine ⟨f h, Finset.mem_image_of_mem f hh, ?_⟩
          rcases hf_inv h hh with h1 | h1
          · exact Finset.mem_insert.mpr (Or.inl h1)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h1))
        calc A.card ≤ (Im.biUnion fun b => ({(2 : ℤ) • b - h₀, h₀ - (2 : ℤ) • b} : Finset (Fin n → ℤ))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ b ∈ Im, ({(2 : ℤ) • b - h₀, h₀ - (2 : ℤ) • b} : Finset (Fin n → ℤ)).card := Finset.card_biUnion_le
          _ ≤ ∑ _b ∈ Im, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
          _ = 2 * Im.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hIm_disj : Disjoint Im (Im.image (- ·)) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp hb1
        obtain ⟨b₂, hb₂, hb2eq⟩ := Finset.mem_image.mp hb2
        obtain ⟨h₂, hh₂, rfl⟩ := Finset.mem_image.mp hb₂
        have hne0 := (hf_sign h₁ hh₁).1
        obtain ⟨i, hi⟩ : ∃ i, f h₁ i ≠ 0 := by
          by_contra hall; push Not at hall; exact hne0 (funext hall)
        have h1i : f h₁ i = h₀ i := (hf_sign h₁ hh₁).2 i hi
        have h2i_eq : -(f h₂ i) = f h₁ i := congrFun hb2eq i
        have h2i_ne : f h₂ i ≠ 0 := fun h0 => hi (by rw [← h2i_eq, h0, neg_zero])
        have h2i : f h₂ i = h₀ i := (hf_sign h₂ hh₂).2 i h2i_ne
        have h0i : h₀ i = 0 := by omega
        exact hi (h1i.trans h0i)
      have hIm_sub : Im ∪ Im.image (- ·) ⊆ B := by
        intro b hb
        rcases Finset.mem_union.mp hb with hb1 | hb2
        · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hb1; exact hfB h hh
        · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb2
          obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hb'; exact hBneg _ (hfB h hh)
      have hneg_card : (Im.image (- ·)).card = Im.card :=
        Finset.card_image_of_injective Im neg_injective
      have h2Im_le : 2 * Im.card ≤ B.card := by
        calc 2 * Im.card = Im.card + (Im.image (- ·)).card := by rw [hneg_card]; ring
          _ = (Im ∪ Im.image (- ·)).card := (Finset.card_union_of_disjoint hIm_disj).symm
          _ ≤ B.card := Finset.card_le_card hIm_sub
      exact le_trans hA_le h2Im_le
    -- Partition `Hrem` by `j = l1Weight (splitEven h) ∈ js`
    have hHrem_eq : Hrem.card = ∑ j ∈ js, (Hrem.filter fun h => l1Weight (splitEven h) = j).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext h
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hh => ⟨l1Weight (splitEven h), (hsplit_props h hh).2.2.2.2.2.2.2.1, hh, rfl⟩,
          fun ⟨_, _, hh, _⟩ => hh⟩
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro h h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.sum_filter_add_sum_filter_not js (fun j => j ∈ G)] at hHrem_eq
    have hG_le : ∑ j ∈ js.filter (fun j => j ∈ G),
        (Hrem.filter fun h => l1Weight (splitEven h) = j).card ≤
        ∑ j ∈ js.filter (fun j => j ∈ G), (E_wt j).card := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine hfiber_bound _ (E_wt j) splitEven ?_ ?_ ?_ ?_
      · intro h hh
        have hhR := (Finset.mem_filter.mp hh).1
        have hwj := (Finset.mem_filter.mp hh).2
        have hp := hsplit_props h hhR
        exact Finset.mem_filter.mpr ⟨hp.1, hp.2.1, hwj⟩
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbR, hb0, hbw⟩
        exact Finset.mem_filter.mpr ⟨neg_mem_ternaryRels hbR, neg_ne_zero.mpr hb0, by rw [l1Weight_neg, hbw]⟩
      · intro h hh
        have hp := hsplit_props h (Finset.mem_filter.mp hh).1
        exact ⟨hp.2.1, hp.2.2.2.2.2.2.2.2.1⟩
      · intro h hh
        exact (hsplit_props h (Finset.mem_filter.mp hh).1).2.2.2.2.2.2.2.2.2.2.1
    have hnotG_le : ∑ j ∈ js.filter (fun j => j ∉ G),
        (Hrem.filter fun h => l1Weight (splitEven h) = j).card ≤
        ∑ j ∈ js.filter (fun j => j ∉ G), (O_wt (s - j)).card := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine hfiber_bound _ (O_wt (s - j)) splitOdd ?_ ?_ ?_ ?_
      · intro h hh
        have hhR := (Finset.mem_filter.mp hh).1
        have hwj := (Finset.mem_filter.mp hh).2
        have hp := hsplit_props h hhR
        exact Finset.mem_filter.mpr ⟨hp.2.2.2.1, hp.2.2.2.2.2.1, by omega⟩
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbR, hbOdd, hbw⟩
        exact Finset.mem_filter.mpr ⟨neg_mem_ternaryRels hbR, by rw [l1Weight_neg]; exact hbOdd,
          by rw [l1Weight_neg, hbw]⟩
      · intro h hh
        have hp := hsplit_props h (Finset.mem_filter.mp hh).1
        exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1⟩
      · intro h hh
        exact (hsplit_props h (Finset.mem_filter.mp hh).1).2.2.2.2.2.2.2.2.2.2.2
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]; omega

/-! #### 4.4 Elementary `[3, 3, 3]` Cap `Riesz(T_3) ≤ (5/8)δ + 7/4` -/

/-- For two weight-3 ternary relations with overlap 2 (`S₁ ∩ S₂ = {a, b}`), their signs on `{a, b}`
must be one equal and one opposite (`h₁(a) h₂(a) + h₁(b) h₂(b) = 0`), else `h₁ ± h₂` has weight 2! -/
theorem overlap_two_signs {n : ℕ} {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h₁ h₂ : Fin n → ℤ} (hh₁ : h₁ ∈ ternaryRels v) (hh₂ : h₂ ∈ ternaryRels v)
    (hw₁ : l1Weight h₁ = 3) (hw₂ : l1Weight h₂ = 3)
    {a b : Fin n} (hab : a ≠ b)
    (ha₁ : a ∈ supp h₁) (hb₁ : b ∈ supp h₁)
    (ha₂ : a ∈ supp h₂) (hb₂ : b ∈ supp h₂)
    (hinter : supp h₁ ∩ supp h₂ = {a, b}) :
    h₁ a * h₂ a + h₁ b * h₂ b = 0 := by
  have hbox₁ := (mem_ternaryRels.mp hh₁).1
  have hbox₂ := (mem_ternaryRels.mp hh₂).1
  have h1a : h₁ a = -1 ∨ h₁ a = 1 := by
    have := (Finset.mem_filter.mp ha₁).2; rcases hbox₁ a with h | h | h <;> tauto
  have h1b : h₁ b = -1 ∨ h₁ b = 1 := by
    have := (Finset.mem_filter.mp hb₁).2; rcases hbox₁ b with h | h | h <;> tauto
  have h2a : h₂ a = -1 ∨ h₂ a = 1 := by
    have := (Finset.mem_filter.mp ha₂).2; rcases hbox₂ a with h | h | h <;> tauto
  have h2b : h₂ b = -1 ∨ h₂ b = 1 := by
    have := (Finset.mem_filter.mp hb₂).2; rcases hbox₂ b with h | h | h <;> tauto
  by_contra hne0
  let ε : ℤ := h₁ a * h₂ a
  have hε_eq : h₁ b * h₂ b = ε := by
    rcases h1a with ha1' | ha1' <;> rcases h1b with hb1' | hb1' <;>
      rcases h2a with ha2' | ha2' <;> rcases h2b with hb2' | hb2' <;>
      simp [ε, ha1', hb1', ha2', hb2'] at hne0 ⊢
  let u : Fin n → ℤ := fun i => h₁ i - ε * h₂ i
  have hu_box : ∀ i, u i = -1 ∨ u i = 0 ∨ u i = 1 := by
    intro i
    by_cases hia : i = a
    · subst hia; dsimp only [u, ε]
      rcases h1a with h | h <;> rcases h2a with g | g <;> simp [h, g]
    · by_cases hib : i = b
      · subst hib; dsimp only [u]; rw [← hε_eq]
        rcases h1b with h | h <;> rcases h2b with g | g <;> simp [h, g]
      · have hnotboth : ¬ (i ∈ supp h₁ ∧ i ∈ supp h₂) := by
          intro hboth
          have hmem : i ∈ supp h₁ ∩ supp h₂ := Finset.mem_inter.mpr hboth
          rw [hinter] at hmem; simp [hia, hib] at hmem
        by_cases hi1 : i ∈ supp h₁
        · have hi2 : h₂ i = 0 := by
            by_contra hne; exact hnotboth ⟨hi1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
          dsimp only [u]; rw [hi2, mul_zero, sub_zero]; exact hbox₁ i
        · have hi10 : h₁ i = 0 := by
            by_contra hne; exact hi1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          dsimp only [u]; rw [hi10, zero_sub]
          rcases h1a with ha1' | ha1' <;> rcases h2a with ha2' | ha2' <;>
            rcases hbox₂ i with h | h | h <;> simp [ε, ha1', ha2', h]
  have hu_orth : ∑ i : Fin n, u i * (v i : ℤ) = 0 := by
    calc ∑ i : Fin n, (h₁ i - ε * h₂ i) * (v i : ℤ)
        = (∑ i : Fin n, h₁ i * (v i : ℤ)) - ε * (∑ i : Fin n, h₂ i * (v i : ℤ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [(mem_ternaryRels.mp hh₁).2, (mem_ternaryRels.mp hh₂).2]; ring
  have hu_rel : u ∈ ternaryRels v := mem_ternaryRels.mpr ⟨hu_box, hu_orth⟩
  have hu_supp_sub : supp u ⊆ (supp h₁ \ {a, b}) ∪ (supp h₂ \ {a, b}) := by
    intro i hi
    have hui : u i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hia : i ≠ a := by
      intro h; subst h; apply hui; dsimp only [u, ε]
      rcases h1a with ha1' | ha1' <;> rcases h2a with ha2' | ha2' <;> simp [ha1', ha2']
    have hib : i ≠ b := by
      intro h; subst h; apply hui; dsimp only [u]; rw [← hε_eq]
      rcases h1b with hb1' | hb1' <;> rcases h2b with hb2' | hb2' <;> simp [hb1', hb2']
    by_cases h10 : h₁ i = 0
    · have h20 : h₂ i ≠ 0 := by intro h20; apply hui; simp [u, h10, h20]
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h20⟩, by simp [hia, hib]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h10⟩, by simp [hia, hib]⟩)
  have hc1 : (supp h₁ \ {a, b}).card = 1 := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ supp h₁ := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab,
      supp_card_eq_l1Weight (mem_ternaryBox.mpr hbox₁), hw₁]
  have hc2 : (supp h₂ \ {a, b}).card = 1 := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ supp h₂ := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab,
      supp_card_eq_l1Weight (mem_ternaryBox.mpr hbox₂), hw₂]
  have hu_wt_le : l1Weight u ≤ 2 := by
    rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr hu_box)]
    exact le_trans (Finset.card_le_card hu_supp_sub) (le_trans (Finset.card_union_le _ _) (by omega))
  -- Also `u ≠ 0` because `supp h₁ \ {a, b}` has an element `c ∉ supp h₂`!
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (supp h₁ \ {a, b}).card)
  have hc1' : c ∈ supp h₁ := (Finset.mem_sdiff.mp hc).1
  have hc_not : c ∉ ({a, b} : Finset (Fin n)) := (Finset.mem_sdiff.mp hc).2
  have hc2_not : c ∉ supp h₂ := fun hc2' => hc_not (hinter ▸ Finset.mem_inter.mpr ⟨hc1', hc2'⟩)
  have huc : u c ≠ 0 := by
    have h2c : h₂ c = 0 := by by_contra hne; exact hc2_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have h1c : h₁ c ≠ 0 := (Finset.mem_filter.mp hc1').2
    simp [u, h2c, h1c]
  have hu_ne : u ≠ 0 := fun h0 => huc (congrFun h0 c)
  have hu_ge3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hu_rel hu_ne
  omega

/-- Elementary even-vector counts on `E_{ij} = S_i △ S_j` from two weight-3 relations:
- `|S_i ∩ S_j| = 0` produces `≥ 4` vectors (`±(h_i + h_j)`, `±(h_i - h_j)`) in `T_3` of weight `6`;
- `|S_i ∩ S_j| = 1` produces `≥ 2` vectors (`±(h_i - ε h_j)`) in `T_3` of weight `4`. -/
theorem pair_weight3_even_counts {n : ℕ} {v : Fin n → ℕ}
    {h₁ h₂ : Fin n → ℤ} (hh₁ : h₁ ∈ ternaryRels v) (hh₂ : h₂ ∈ ternaryRels v)
    (hw₁ : l1Weight h₁ = 3) (hw₂ : l1Weight h₂ = 3) :
    ((supp h₁ ∩ supp h₂).card = 0 →
      ∃ S : Finset (Fin n → ℤ), S.card = 4 ∧
        ∀ x ∈ S, x ∈ ternaryRels v ∧ suppVec x = suppVec h₁ + suppVec h₂ ∧
          vecQ x ∈ Submodule.span ℚ ({vecQ h₁, vecQ h₂} : Set (Fin n → ℚ)) ∧ l1Weight x = 6) ∧
    ((supp h₁ ∩ supp h₂).card = 1 →
      ∃ S : Finset (Fin n → ℤ), S.card = 2 ∧
        ∀ x ∈ S, x ∈ ternaryRels v ∧ suppVec x = suppVec h₁ + suppVec h₂ ∧
          vecQ x ∈ Submodule.span ℚ ({vecQ h₁, vecQ h₂} : Set (Fin n → ℚ)) ∧ l1Weight x = 4) := by
  classical
  let u₁₂ := suppVec h₁ + suppVec h₂
  have hb₁ := (mem_ternaryRels.mp hh₁).1
  have hb₂ := (mem_ternaryRels.mp hh₂).1
  have hwt_u : ∀ x, x ∈ ternaryBox n → suppVec x = u₁₂ →
      l1Weight x = 6 - 2 * (supp h₁ ∩ supp h₂).card := by
    intro x hxb hxs
    have hsymm : supp x = symmDiff (supp h₁) (supp h₂) := by
      ext i
      rw [← suppVec_ne_zero_iff_mem_supp hxb i, hxs, Finset.mem_symmDiff,
        ← suppVec_ne_zero_iff_mem_supp (mem_ternaryBox.mpr hb₁) i,
        ← suppVec_ne_zero_iff_mem_supp (mem_ternaryBox.mpr hb₂) i]
      dsimp only [u₁₂]; rw [Pi.add_apply]
      rcases zmod2_cases (suppVec h₁ i) with h1 | h1 <;>
        rcases zmod2_cases (suppVec h₂ i) with h2 | h2 <;>
        rw [h1, h2] <;> decide
    rw [← supp_card_eq_l1Weight hxb, hsymm]
    have h1 : (symmDiff (supp h₁) (supp h₂)).card + 2 * (supp h₁ ∩ supp h₂).card =
        (supp h₁).card + (supp h₂).card := by
      rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
        Finset.card_sdiff, Finset.card_sdiff]
      have hle1 : (supp h₂ ∩ supp h₁).card ≤ (supp h₁).card := Finset.card_le_card Finset.inter_subset_right
      have hle2 : (supp h₁ ∩ supp h₂).card ≤ (supp h₂).card := Finset.card_le_card Finset.inter_subset_right
      rw [Finset.inter_comm (supp h₂) (supp h₁)] at hle1 ⊢
      omega
    rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hb₁), supp_card_eq_l1Weight (mem_ternaryBox.mpr hb₂),
      hw₁, hw₂] at h1
    omega
  constructor
  · intro h0
    have hdisj : Disjoint (supp h₁) (supp h₂) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    have hmk : ∀ ε₁ ε₂ : ℤ, (ε₁ = -1 ∨ ε₁ = 1) → (ε₂ = -1 ∨ ε₂ = 1) →
        (ε₁ • h₁ + ε₂ • h₂) ∈ ternaryRels v ∧ suppVec (ε₁ • h₁ + ε₂ • h₂) = u₁₂ ∧
        vecQ (ε₁ • h₁ + ε₂ • h₂) ∈ Submodule.span ℚ ({vecQ h₁, vecQ h₂} : Set (Fin n → ℚ)) ∧
        l1Weight (ε₁ • h₁ + ε₂ • h₂) = 6 := by
      intro ε₁ ε₂ hε₁ hε₂
      have hbox : ∀ i, (ε₁ • h₁ + ε₂ • h₂) i = -1 ∨ (ε₁ • h₁ + ε₂ • h₂) i = 0 ∨ (ε₁ • h₁ + ε₂ • h₂) i = 1 := by
        intro i
        by_cases hi1 : i ∈ supp h₁
        · have hi2 : h₂ i = 0 := by
            by_contra hne; exact Finset.disjoint_left.mp hdisj hi1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi2, mul_zero, add_zero]
          rcases hε₁ with rfl | rfl <;> rcases hb₁ i with h | h | h <;> simp [h]
        · have hi10 : h₁ i = 0 := by
            by_contra hne; exact hi1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi10, mul_zero, zero_add]
          rcases hε₂ with rfl | rfl <;> rcases hb₂ i with h | h | h <;> simp [h]
      have horth : ∑ i : Fin n, (ε₁ • h₁ + ε₂ • h₂) i * (v i : ℤ) = 0 := by
        calc ∑ i : Fin n, (ε₁ * h₁ i + ε₂ * h₂ i) * (v i : ℤ)
            = ε₁ * (∑ i : Fin n, h₁ i * (v i : ℤ)) + ε₂ * (∑ i : Fin n, h₂ i * (v i : ℤ)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [(mem_ternaryRels.mp hh₁).2, (mem_ternaryRels.mp hh₂).2]; ring
      have hsp : suppVec (ε₁ • h₁ + ε₂ • h₂) = u₁₂ := by
        rw [suppVec_add, suppVec_smul, suppVec_smul]
        rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp [u₁₂]
      have hspan : vecQ (ε₁ • h₁ + ε₂ • h₂) ∈ Submodule.span ℚ ({vecQ h₁, vecQ h₂} : Set (Fin n → ℚ)) := by
        rw [vecQ_add, vecQ_smul, vecQ_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hwt := hwt_u _ (mem_ternaryBox.mpr hbox) hsp
      exact ⟨mem_ternaryRels.mpr ⟨hbox, horth⟩, hsp, hspan, by omega⟩
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hb₁), hw₁]; omega)
    obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hb₂), hw₂]; omega)
    have h1i1 : h₁ i₁ ≠ 0 := (Finset.mem_filter.mp hi₁).2
    have h2i1 : h₂ i₁ = 0 := by by_contra hne; exact Finset.disjoint_left.mp hdisj hi₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have h2i2 : h₂ i₂ ≠ 0 := (Finset.mem_filter.mp hi₂).2
    have h1i2 : h₁ i₂ = 0 := by by_contra hne; exact Finset.disjoint_right.mp hdisj hi₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    let f : Bool × Bool → Fin n → ℤ := fun p =>
      (if p.1 then (1 : ℤ) else -1) • h₁ + (if p.2 then (1 : ℤ) else -1) • h₂
    have hf_inj : Function.Injective f := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      have h1 := congrFun heq i₁; have h2 := congrFun heq i₂
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2i1, h1i2, mul_zero, add_zero, zero_add] at h1 h2
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp at h1 h2 <;> try rfl
      all_goals omega
    refine ⟨Finset.univ.image f, ?_, fun x hx => ?_⟩
    · rw [Finset.card_image_of_injective _ hf_inj]; decide
    · obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hx
      exact hmk _ _ (by cases a <;> simp) (by cases b <;> simp)
  · intro h1
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp h1
    have hc1 : c ∈ supp h₁ := (Finset.mem_inter.mp (hc_eq ▸ Finset.mem_singleton_self c)).1
    have hc2 : c ∈ supp h₂ := (Finset.mem_inter.mp (hc_eq ▸ Finset.mem_singleton_self c)).2
    have h1c : h₁ c = -1 ∨ h₁ c = 1 := by
      have := (Finset.mem_filter.mp hc1).2; rcases hb₁ c with h | h | h <;> tauto
    have h2c : h₂ c = -1 ∨ h₂ c = 1 := by
      have := (Finset.mem_filter.mp hc2).2; rcases hb₂ c with h | h | h <;> tauto
    let ε : ℤ := -(h₁ c * h₂ c)
    let w : Fin n → ℤ := h₁ + ε • h₂
    have hw_props : w ∈ ternaryRels v ∧ suppVec w = u₁₂ ∧
        vecQ w ∈ Submodule.span ℚ ({vecQ h₁, vecQ h₂} : Set (Fin n → ℚ)) ∧ l1Weight w = 4 := by
      have hbox : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1 := by
        intro i
        by_cases hic : i = c
        · subst hic; dsimp only [w, ε]
          rcases h1c with h | h <;> rcases h2c with g | g <;> simp [h, g]
        · have hnotboth : ¬ (i ∈ supp h₁ ∧ i ∈ supp h₂) := by
            intro hb'; have := Finset.mem_inter.mpr hb'; rw [hc_eq] at this; simp [hic] at this
          by_cases hi1 : i ∈ supp h₁
          · have hi2 : h₂ i = 0 := by by_contra hne; exact hnotboth ⟨hi1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
            simp [w, hi2]; exact hb₁ i
          · have hi10 : h₁ i = 0 := by by_contra hne; exact hi1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi10, zero_add]
            rcases h1c with hc1' | hc1' <;> rcases h2c with hc2' | hc2' <;>
              rcases hb₂ i with h | h | h <;> simp [ε, hc1', hc2', h]
      have horth : ∑ i : Fin n, w i * (v i : ℤ) = 0 := by
        calc ∑ i : Fin n, (h₁ i + ε * h₂ i) * (v i : ℤ)
            = (∑ i : Fin n, h₁ i * (v i : ℤ)) + ε * (∑ i : Fin n, h₂ i * (v i : ℤ)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [(mem_ternaryRels.mp hh₁).2, (mem_ternaryRels.mp hh₂).2]; ring
      have hsp : suppVec w = u₁₂ := by
        dsimp only [w]
        rw [suppVec_add, suppVec_smul]
        rcases h1c with h | h <;> rcases h2c with g | g <;> simp [ε, h, g, u₁₂]
      have hspan : vecQ w ∈ Submodule.span ℚ ({vecQ h₁, vecQ h₂} : Set (Fin n → ℚ)) := by
        dsimp only [w]; rw [vecQ_add, vecQ_smul]
        exact Submodule.add_mem _ (Submodule.subset_span (by simp))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hwt := hwt_u w (mem_ternaryBox.mpr hbox) hsp
      exact ⟨mem_ternaryRels.mpr ⟨hbox, horth⟩, hsp, hspan, by omega⟩
    have hw_ne : w ≠ -w := by
      intro heq
      have hw0 : w = 0 := by funext i; have := congrFun heq i; simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; omega
      have := hw_props.2.2.2; rw [hw0, l1Weight_zero] at this; omega
    refine ⟨{w, -w}, Finset.card_pair hw_ne, fun x hx => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hw_props
    · exact ⟨neg_mem_ternaryRels hw_props.1, by rw [suppVec_neg, hw_props.2.1],
        by rw [vecQ_neg]; exact Submodule.neg_mem _ hw_props.2.2.1,
        by rw [l1Weight_neg, hw_props.2.2.2]⟩

open Classical in
/-- **Elementary `[3, 3, 3]` Cap (`Riesz(T_3) ≤ (5/8)δ + 7/4` + `T_3` even caps):**
If `h : Fin 3 → Fin n → ℤ` are 3 linearly independent weight-3 ternary relations, then inside
`T_3 = {x ∈ T | vecQ x ∈ span_ℚ(h)}`:
1. `∑_{x ∈ O_3} (δ + ‖x‖₁)/2^‖x‖₁ - ∑_{x ∈ E_3} (δ + ‖x‖₁)/2^‖x‖₁ ≤ (5/8)δ + 7/4` for all `δ ≥ 0`;
2. `|E_{3, 4}| ≤ 6`, `|E_{3, 6}| ≤ 24`, `|E_{3, 8}| ≤ 24`, and `∀ x ∈ T_3, l1Weight x ≤ 9`. -/
theorem riesz_T3_bound {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin 3 → Fin n → ℤ}
    (hh_rels : ∀ a : Fin 3, h a ∈ ternaryRels v)
    (hh_wt : ∀ a : Fin 3, l1Weight (h a) = 3)
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let V3 := Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h a))
    let T3 := (ternaryRels v).filter fun x => vecQ x ∈ V3
    let O3 := T3.filter fun x => Odd (l1Weight x)
    let E3 := T3.filter fun x => x ≠ 0 ∧ Even (l1Weight x)
    ((∑ x ∈ O3, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
     (∑ x ∈ E3, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤ (5 / 8 : ℝ) * δ + 7 / 4) ∧
    ((E3.filter fun x => l1Weight x = 4).card ≤ 6) ∧
    ((E3.filter fun x => l1Weight x = 6).card ≤ 24) ∧
    ((E3.filter fun x => l1Weight x = 8).card ≤ 24) ∧
    (∀ x ∈ T3, l1Weight x ≤ 9) := by
  classical
  intro V3 T3 O3 E3
  let h0 := h 0; let h1 := h 1; let h2 := h 2
  let S0 := supp h0; let S1 := supp h1; let S2 := supp h2
  let u0 := suppVec h0; let u1 := suppVec h1; let u2 := suppVec h2
  have hb0 := mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 0)).1
  have hb1 := mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 1)).1
  have hb2 := mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 2)).1
  have hcS0 : S0.card = 3 := by rw [supp_card_eq_l1Weight hb0, hh_wt 0]
  have hcS1 : S1.card = 3 := by rw [supp_card_eq_l1Weight hb1, hh_wt 1]
  have hcS2 : S2.card = 3 := by rw [supp_card_eq_l1Weight hb2, hh_wt 2]
  -- Pairwise `u0, u1, u2` are distinct (else `|H_S| ≤ 2` gives `h_i = ±h_j`, contradicting `hh_li`!)
  have hu_ne : ∀ a b : Fin 3, a ≠ b → suppVec (h a) ≠ suppVec (h b) := by
    intro a b hab heq
    have hcard := card_H_S_le_two_of_le_five hv_pos hv_inj (suppVec (h a)) ({h a, -h a, h b} : Finset _)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl; exact hh_rels a; exact neg_mem_ternaryRels (hh_rels a); exact hh_rels b)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl; rfl; exact suppVec_neg _; exact heq.symm)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl; rw [hh_wt a]; omega; rw [l1Weight_neg, hh_wt a]; omega; rw [hh_wt b]; omega)
    have hne_neg : h a ≠ -h a := by
      intro hneg; have h0' : h a = 0 := by funext i; have := congrFun hneg i; simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; omega
      have := hh_wt a; rw [h0', l1Weight_zero] at this; omega
    have hnot_ab : h b ≠ h a ∧ h b ≠ -h a := by
      constructor <;> intro heq'
      · have h0 := Fintype.linearIndependent_iff.mp hh_li
          (fun i => if i = b then (1 : ℚ) else if i = a then -1 else 0)
          (by fin_cases a <;> fin_cases b <;> simp_all [Fin.sum_univ_three]) b
        simp at h0
      · have h0 := Fintype.linearIndependent_iff.mp hh_li
          (fun i => if i = b then (1 : ℚ) else if i = a then 1 else 0)
          (by fin_cases a <;> fin_cases b <;> simp_all [Fin.sum_univ_three, vecQ_neg]) b
        simp at h0
    have h3 : ({h a, -h a, h b} : Finset (Fin n → ℤ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h' => hnot_ab.2 h'.symm
      · simp [hne_neg, hnot_ab.1.symm]
    omega
  have hu01 : u0 ≠ u1 := hu_ne 0 1 (by decide)
  have hu02 : u0 ≠ u2 := hu_ne 0 2 (by decide)
  have hu12 : u1 ≠ u2 := hu_ne 1 2 (by decide)
  -- `u0, u1, u2` are `𝔽_2`-independent because `u0 + u1 + u2` has odd parity `1 ≠ 0`!
  have hp0 : mod2Parity u0 = 1 := (mod2Parity_eq_one_iff_odd hb0).mpr (by rw [hh_wt 0]; decide)
  have hp1 : mod2Parity u1 = 1 := (mod2Parity_eq_one_iff_odd hb1).mpr (by rw [hh_wt 1]; decide)
  have hp2 : mod2Parity u2 = 1 := (mod2Parity_eq_one_iff_odd hb2).mpr (by rw [hh_wt 2]; decide)
  have hpar_add : ∀ a b : Fin n → ZMod 2, mod2Parity (a + b) = mod2Parity a + mod2Parity b :=
    fun a b => by simp [mod2Parity, Pi.add_apply, Finset.sum_add_distrib]
  let u3 := u0 + u1 + u2
  let e01 := u0 + u1
  let e02 := u0 + u2
  let e12 := u1 + u2
  have hadd_self : ∀ x : Fin n → ZMod 2, x + x = 0 := fun x => by
    funext i; exact CharTwo.add_self_eq_zero (x i)
  have hmemT3 : ∀ {x}, x ∈ T3 ↔ x ∈ ternaryRels v ∧ vecQ x ∈ V3 := fun {x} => Finset.mem_filter
  -- Show all 8 vectors `{0, u0, u1, u2, u3, e01, e02, e12}` are distinct and equal `mod2Lattice h`!
  have hmem_L : ∀ u ∈ ({0, u0, u1, u2, u3, e01, e02, e12} : Finset (Fin n → ZMod 2)), u ∈ mod2Lattice h := by
    intro u hu
    rw [mem_mod2Lattice]
    have h0V : vecQ h0 ∈ V3 := Submodule.subset_span ⟨0, rfl⟩
    have h1V : vecQ h1 ∈ V3 := Submodule.subset_span ⟨1, rfl⟩
    have h2V : vecQ h2 ∈ V3 := Submodule.subset_span ⟨2, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by rw [show vecQ (0 : Fin n → ℤ) = 0 from by funext i; simp [vecQ]]; exact Submodule.zero_mem _, suppVec_zero n⟩
    · exact ⟨h0, h0V, rfl⟩
    · exact ⟨h1, h1V, rfl⟩
    · exact ⟨h2, h2V, rfl⟩
    · exact ⟨h0 + h1 + h2, by rw [vecQ_add, vecQ_add]; exact Submodule.add_mem _ (Submodule.add_mem _ h0V h1V) h2V,
        by simp [suppVec_add, u3, u0, u1, u2]⟩
    · exact ⟨h0 + h1, by rw [vecQ_add]; exact Submodule.add_mem _ h0V h1V, by simp [suppVec_add, e01, u0, u1]⟩
    · exact ⟨h0 + h2, by rw [vecQ_add]; exact Submodule.add_mem _ h0V h2V, by simp [suppVec_add, e02, u0, u2]⟩
    · exact ⟨h1 + h2, by rw [vecQ_add]; exact Submodule.add_mem _ h1V h2V, by simp [suppVec_add, e12, u1, u2]⟩
  have hpar_all : mod2Parity (0 : Fin n → ZMod 2) = 0 ∧ mod2Parity u3 = 1 ∧
      mod2Parity e01 = 0 ∧ mod2Parity e02 = 0 ∧ mod2Parity e12 = 0 := by
    refine ⟨by simp [mod2Parity], ?_, ?_, ?_, ?_⟩
    · simp [u3, hpar_add, hp0, hp1, hp2]; decide
    · simp [e01, hpar_add, hp0, hp1]; decide
    · simp [e02, hpar_add, hp0, hp2]; decide
    · simp [e12, hpar_add, hp1, hp2]; decide
  have hne_u0_0 : u0 ≠ 0 := fun h' => by rw [h', hpar_all.1] at hp0; exact absurd hp0 (by decide)
  have hne_u1_0 : u1 ≠ 0 := fun h' => by rw [h', hpar_all.1] at hp1; exact absurd hp1 (by decide)
  have hne_u2_0 : u2 ≠ 0 := fun h' => by rw [h', hpar_all.1] at hp2; exact absurd hp2 (by decide)
  have hne_u3_u0 : u3 ≠ u0 := fun h' => hu12 (by
    funext i; have hi := congrFun h' i; simp only [u3, Pi.add_apply] at hi
    rcases zmod2_cases (u0 i) with z0 | z0 <;> rcases zmod2_cases (u1 i) with z1 | z1 <;>
      rcases zmod2_cases (u2 i) with z2 | z2 <;> simp [z0, z1, z2] at hi ⊢)
  have hne_u3_u1 : u3 ≠ u1 := fun h' => hu02 (by
    funext i; have hi := congrFun h' i; simp only [u3, Pi.add_apply] at hi
    rcases zmod2_cases (u0 i) with z0 | z0 <;> rcases zmod2_cases (u1 i) with z1 | z1 <;>
      rcases zmod2_cases (u2 i) with z2 | z2 <;> simp [z0, z1, z2] at hi ⊢)
  have hne_u3_u2 : u3 ≠ u2 := fun h' => hu01 (by
    funext i; have hi := congrFun h' i; simp only [u3, Pi.add_apply] at hi
    rcases zmod2_cases (u0 i) with z0 | z0 <;> rcases zmod2_cases (u1 i) with z1 | z1 <;>
      rcases zmod2_cases (u2 i) with z2 | z2 <;> simp [z0, z1, z2] at hi ⊢)
  have hne_e01_0 : e01 ≠ 0 := fun h' => hu01 (by
    have h1 := congrArg (· + u1) h'; simpa [e01, add_assoc, hadd_self] using h1)
  have hne_e02_0 : e02 ≠ 0 := fun h' => hu02 (by
    have h1 := congrArg (· + u2) h'; simpa [e02, add_assoc, hadd_self] using h1)
  have hne_e12_0 : e12 ≠ 0 := fun h' => hu12 (by
    have h1 := congrArg (· + u2) h'; simpa [e12, add_assoc, hadd_self] using h1)
  have hne_e01_e02 : e01 ≠ e02 := fun h' => hu12 (by
    funext i; have hi := congrFun h' i; simp only [e01, e02, Pi.add_apply] at hi
    rcases zmod2_cases (u0 i) with z0 | z0 <;> rcases zmod2_cases (u1 i) with z1 | z1 <;>
      rcases zmod2_cases (u2 i) with z2 | z2 <;> simp [z0, z1, z2] at hi ⊢)
  have hne_e01_e12 : e01 ≠ e12 := fun h' => hu02 (by
    funext i; have hi := congrFun h' i; simp only [e01, e12, Pi.add_apply] at hi
    rcases zmod2_cases (u0 i) with z0 | z0 <;> rcases zmod2_cases (u1 i) with z1 | z1 <;>
      rcases zmod2_cases (u2 i) with z2 | z2 <;> simp [z0, z1, z2] at hi ⊢)
  have hne_e02_e12 : e02 ≠ e12 := fun h' => hu01 (by
    funext i; have hi := congrFun h' i; simp only [e02, e12, Pi.add_apply] at hi
    rcases zmod2_cases (u0 i) with z0 | z0 <;> rcases zmod2_cases (u1 i) with z1 | z1 <;>
      rcases zmod2_cases (u2 i) with z2 | z2 <;> simp [z0, z1, z2] at hi ⊢)
  have hodd_set : oddCosets h = {u0, u1, u2, u3} := by
    have hsub : ({u0, u1, u2, u3} : Finset _) ⊆ oddCosets h := by
      intro u hu; rw [mem_oddCosets]
      simp at hu; rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨hmem_L _ (by simp), hp0⟩
      · exact ⟨hmem_L _ (by simp), hp1⟩
      · exact ⟨hmem_L _ (by simp), hp2⟩
      · exact ⟨hmem_L _ (by simp), hpar_all.2.1⟩
    have hcard4 : ({u0, u1, u2, u3} : Finset _).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · exact hne_u3_u2.symm
      · simp [hu12, hne_u3_u1.symm]
      · simp [hu01, hu02, hne_u3_u0.symm]
    have hcard_odd : (oddCosets h).card = 4 := by
      have := card_oddCosets_eq (by omega) hn hh_li (z₀ := h0) (Submodule.subset_span ⟨0, rfl⟩) hp0
      simpa using this
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have heven_set : (mod2Lattice h).filter (fun u => u ≠ 0 ∧ mod2Parity u = 0) = {e01, e02, e12} := by
    have hsub : ({e01, e02, e12} : Finset _) ⊆ (mod2Lattice h).filter (fun u => u ≠ 0 ∧ mod2Parity u = 0) := by
      intro u hu; rw [Finset.mem_filter]
      simp at hu; rcases hu with rfl | rfl | rfl
      · exact ⟨hmem_L _ (by simp), hne_e01_0, hpar_all.2.2.1⟩
      · exact ⟨hmem_L _ (by simp), hne_e02_0, hpar_all.2.2.2.1⟩
      · exact ⟨hmem_L _ (by simp), hne_e12_0, hpar_all.2.2.2.2⟩
    have hcard3 : ({e01, e02, e12} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact hne_e02_e12
      · simp [hne_e01_e02, hne_e01_e12]
    have hcard_L : (mod2Lattice h).card = 8 := by simpa using card_mod2Lattice_eq hn hh_li
    have hcard_odd : (oddCosets h).card = 4 := by
      have := card_oddCosets_eq (by omega) hn hh_li (z₀ := h0) (Submodule.subset_span ⟨0, rfl⟩) hp0
      simpa using this
    have h0_mem : (0 : Fin n → ZMod 2) ∈ mod2Lattice h := hmem_L 0 (by simp)
    have hcard_ev : ((mod2Lattice h).filter (fun u => u ≠ 0 ∧ mod2Parity u = 0)).card = 3 := by
      have hpart : (mod2Lattice h).card = (oddCosets h).card + 1 +
          ((mod2Lattice h).filter (fun u => u ≠ 0 ∧ mod2Parity u = 0)).card := by
        have hdisj1 : Disjoint (oddCosets h) ({0} : Finset _) := by
          rw [Finset.disjoint_singleton_right, mem_oddCosets]; intro h'; rw [hpar_all.1] at h'; exact absurd h'.2 (by decide)
        have hdisj2 : Disjoint (oddCosets h ∪ {0}) ((mod2Lattice h).filter (fun u => u ≠ 0 ∧ mod2Parity u = 0)) := by
          rw [Finset.disjoint_left]; intro u hu1' hu2'
          have h2' := (Finset.mem_filter.mp hu2').2
          rcases Finset.mem_union.mp hu1' with ho | hz
          · have h1' := (mem_oddCosets.mp ho).2; rw [h2'.2] at h1'; exact absurd h1' (by decide)
          · exact h2'.1 (Finset.mem_singleton.mp hz)
        have hunion : (oddCosets h ∪ {0}) ∪ ((mod2Lattice h).filter (fun u => u ≠ 0 ∧ mod2Parity u = 0)) = mod2Lattice h := by
          ext u
          simp only [Finset.mem_union, mem_oddCosets, Finset.mem_singleton, Finset.mem_filter]
          constructor
          · rintro ((⟨hm, _⟩ | rfl) | ⟨hm, _, _⟩); exact hm; exact h0_mem; exact hm
          · intro hm
            by_cases hu0' : u = 0
            · exact Or.inl (Or.inr hu0')
            · rcases zmod2_cases (mod2Parity u) with hp | hp
              · exact Or.inr ⟨hm, hu0', hp⟩
              · exact Or.inl (Or.inl ⟨hm, hp⟩)
        conv_lhs => rw [← hunion]
        rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
          Finset.card_singleton]
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Every `x ∈ T3` has `supp x ⊆ S0 ∪ S1 ∪ S2`, hence `l1Weight x ≤ 9`!
  have hwt_le9 : ∀ x ∈ T3, l1Weight x ≤ 9 := by
    intro x hx
    have hxR := (hmemT3.mp hx).1
    have hxV := (hmemT3.mp hx).2
    have hxb := mem_ternaryBox.mpr (mem_ternaryRels.mp hxR).1
    have hsub : supp x ⊆ S0 ∪ S1 ∪ S2 := by
      intro i hi
      rw [Submodule.mem_span_range_iff_exists_fun] at hxV
      obtain ⟨c, hc⟩ := hxV
      have hxi : vecQ x i ≠ 0 := by
        dsimp only [vecQ]; exact_mod_cast (Finset.mem_filter.mp hi).2
      rw [← congrFun hc i] at hxi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Fin.sum_univ_three] at hxi
      by_contra hnot
      simp only [Finset.mem_union, not_or, S0, S1, S2, supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not, h0, h1, h2] at hnot
      rw [hnot.1.1, hnot.1.2, hnot.2] at hxi; simp at hxi
    rw [← supp_card_eq_l1Weight hxb]
    calc (supp x).card ≤ (S0 ∪ S1 ∪ S2).card := Finset.card_le_card hsub
      _ ≤ (S0 ∪ S1).card + S2.card := Finset.card_union_le _ _
      _ ≤ S0.card + S1.card + S2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = 9 := by omega
  -- Even caps `|E3_4| ≤ 6`, `|E3_6| ≤ 24`, `|E3_8| ≤ 24`!
  let H3 : (Fin n → ZMod 2) → Finset (Fin n → ℤ) := fun u => T3.filter fun x => suppVec x = u
  have hmemH3 : ∀ {u x}, x ∈ H3 u ↔ x ∈ T3 ∧ suppVec x = u := fun {_ _} => Finset.mem_filter
  have hH3_pivot : ∀ u, (H3 u).card ≤ 8 := fun u => by
    have := card_H_S_le_two_pow (fun a : Fin 3 => vecQ (h a)) u (H3 u)
      (fun x hx => mem_ternaryBox.mpr (mem_ternaryRels.mp (hmemT3.mp (hmemH3.mp hx).1).1).1)
      (fun x hx => (hmemH3.mp hx).2)
      (fun x hx => (hmemT3.mp (hmemH3.mp hx).1).2)
    simpa using this
  have hE3_part : E3 = H3 e01 ∪ H3 e02 ∪ H3 e12 := by
    ext x
    simp only [E3, H3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hxT, hx0, hxev⟩
      have hxR := (hmemT3.mp hxT).1
      have hxV := (hmemT3.mp hxT).2
      have hxb := mem_ternaryBox.mpr (mem_ternaryRels.mp hxR).1
      have hsu : suppVec x ∈ (mod2Lattice h).filter (fun u => u ≠ 0 ∧ mod2Parity u = 0) := by
        refine Finset.mem_filter.mpr ⟨mem_mod2Lattice.mpr ⟨x, hxV, rfl⟩, ?_,
          (mod2Parity_eq_zero_iff_even hxb).mpr hxev⟩
        intro hs0
        apply hx0; funext i
        have h1 := congrFun hs0 i
        rcases mem_ternaryBox.mp hxb i with h' | h' | h' <;> simp [suppVec, h'] at h1 ⊢
      rw [heven_set] at hsu; simp at hsu
      rcases hsu with h' | h' | h'
      · exact Or.inl (Or.inl ⟨hxT, h'⟩)
      · exact Or.inl (Or.inr ⟨hxT, h'⟩)
      · exact Or.inr ⟨hxT, h'⟩
    · rintro ((⟨hxT, h'⟩ | ⟨hxT, h'⟩) | ⟨hxT, h'⟩) <;>
      · have hxR := (hmemT3.mp hxT).1
        have hxb := mem_ternaryBox.mpr (mem_ternaryRels.mp hxR).1
        refine ⟨hxT, ?_, (mod2Parity_eq_zero_iff_even hxb).mp ?_⟩
        · intro hx0; rw [hx0, suppVec_zero] at h'
          first | exact hne_e01_0 h'.symm | exact hne_e02_0 h'.symm | exact hne_e12_0 h'.symm
        · rw [h']
          first | exact hpar_all.2.2.1 | exact hpar_all.2.2.2.1 | exact hpar_all.2.2.2.2
  have hE3_4 : (E3.filter fun x => l1Weight x = 4).card ≤ 6 := by
    have hsub : E3.filter (fun x => l1Weight x = 4) ⊆
        (H3 e01).filter (fun x => l1Weight x = 4) ∪
        (H3 e02).filter (fun x => l1Weight x = 4) ∪
        (H3 e12).filter (fun x => l1Weight x = 4) := by
      intro x hx; rw [Finset.mem_filter] at hx; rw [hE3_part] at hx
      simp only [Finset.mem_union, Finset.mem_filter] at hx ⊢
      rcases hx.1 with (h' | h') | h'
      · exact Or.inl (Or.inl ⟨h', hx.2⟩)
      · exact Or.inl (Or.inr ⟨h', hx.2⟩)
      · exact Or.inr ⟨h', hx.2⟩
    have hc : ∀ u, ((H3 u).filter fun x => l1Weight x = 4).card ≤ 2 := fun u =>
      card_H_S_le_two_of_le_five hv_pos hv_inj u _
        (fun x hx => (hmemT3.mp (hmemH3.mp (Finset.mem_filter.mp hx).1).1).1)
        (fun x hx => (hmemH3.mp (Finset.mem_filter.mp hx).1).2)
        (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
    calc (E3.filter fun x => l1Weight x = 4).card
        ≤ (((H3 e01).filter fun x => l1Weight x = 4) ∪
           ((H3 e02).filter fun x => l1Weight x = 4) ∪
           ((H3 e12).filter fun x => l1Weight x = 4)).card := Finset.card_le_card hsub
      _ ≤ _ := le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ 2 + 2 + 2 := Nat.add_le_add (Nat.add_le_add (hc e01) (hc e02)) (hc e12)
      _ = 6 := rfl
  have hE3_tot : E3.card ≤ 24 := by
    rw [hE3_part]
    calc (H3 e01 ∪ H3 e02 ∪ H3 e12).card
        ≤ (H3 e01).card + (H3 e02).card + (H3 e12).card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ 8 + 8 + 8 := Nat.add_le_add (Nat.add_le_add (hH3_pivot e01) (hH3_pivot e02)) (hH3_pivot e12)
      _ = 24 := rfl
  have hE3_6 : (E3.filter fun x => l1Weight x = 6).card ≤ 24 :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hE3_tot
  have hE3_8 : (E3.filter fun x => l1Weight x = 8).card ≤ 24 :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hE3_tot
  -- Now prove the main `[3, 3, 3]` Riesz cap `≤ (5/8)δ + 7/4`!
  refine ⟨?_, hE3_4, hE3_6, hE3_8, hwt_le9⟩
  -- Partition `O3` into `H3 u0, H3 u1, H3 u2, H3 u3` and `E3` into `H3 e01, H3 e02, H3 e12` (all pairwise disjoint!)
  have hdisj_H3 : ∀ a b, a ≠ b → Disjoint (H3 a) (H3 b) := fun a b hab => by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact hab ((hmemH3.mp h1).2.symm.trans (hmemH3.mp h2).2)
  have hO3_part : O3 = H3 u0 ∪ H3 u1 ∪ H3 u2 ∪ H3 u3 := by
    ext x; simp only [O3, H3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hxT, hxodd⟩
      have hxR := (hmemT3.mp hxT).1
      have hxV := (hmemT3.mp hxT).2
      have hxb := mem_ternaryBox.mpr (mem_ternaryRels.mp hxR).1
      have hsu : suppVec x ∈ oddCosets h :=
        mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hxV, rfl⟩, (mod2Parity_eq_one_iff_odd hxb).mpr hxodd⟩
      rw [hodd_set] at hsu; simp at hsu
      rcases hsu with h' | h' | h' | h'
      · exact Or.inl (Or.inl (Or.inl ⟨hxT, h'⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hxT, h'⟩))
      · exact Or.inl (Or.inr ⟨hxT, h'⟩)
      · exact Or.inr ⟨hxT, h'⟩
    · rintro (((⟨hxT, h'⟩ | ⟨hxT, h'⟩) | ⟨hxT, h'⟩) | ⟨hxT, h'⟩) <;>
      · have hxR := (hmemT3.mp hxT).1
        have hxb := mem_ternaryBox.mpr (mem_ternaryRels.mp hxR).1
        refine ⟨hxT, (mod2Parity_eq_one_iff_odd hxb).mp ?_⟩
        rw [h']
        first | exact hp0 | exact hp1 | exact hp2 | exact hpar_all.2.1
  let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
  have hwfn_nn : ∀ k, 0 ≤ wfn k := fun k => div_nonneg (by positivity) (by positivity)
  -- For `H3 u0, H3 u1, H3 u2`: each has card ≤ 2 and constant weight 3!
  have hsum_ui : ∀ a : Fin 3, ∑ x ∈ H3 (suppVec (h a)), wfn (l1Weight x) ≤ 2 * wfn 3 := by
    intro a
    have hwt_a : ∀ x ∈ H3 (suppVec (h a)), l1Weight x = 3 := by
      intro x hx
      have hxR := (hmemT3.mp (hmemH3.mp hx).1).1
      have hxb := mem_ternaryBox.mpr (mem_ternaryRels.mp hxR).1
      have hba := mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels a)).1
      have hseq := (suppVec_eq_iff_supp_eq hxb hba).mp (hmemH3.mp hx).2
      rw [← supp_card_eq_l1Weight hxb, hseq, supp_card_eq_l1Weight hba, hh_wt a]
    have hcard_a : (H3 (suppVec (h a))).card ≤ 2 :=
      card_H_S_le_two_of_le_five hv_pos hv_inj (suppVec (h a)) (H3 (suppVec (h a)))
        (fun x hx => (hmemT3.mp (hmemH3.mp hx).1).1)
        (fun x hx => (hmemH3.mp hx).2)
        (fun x hx => by rw [hwt_a x hx]; omega)
    rw [Finset.sum_congr rfl fun x hx => by rw [hwt_a x hx], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_a) (hwfn_nn 3)
  -- Define `S3 = symmDiff (symmDiff S0 S1) S2` and compute `|S3|` and overlaps `o01, o02, o12, o012`!
  let S3 : Finset (Fin n) := Finset.univ.filter fun i => u3 i ≠ 0
  have hwt_u3 : ∀ x ∈ H3 u3, l1Weight x = S3.card := by
    intro x hx
    have hxR := (hmemT3.mp (hmemH3.mp hx).1).1
    have hxb := mem_ternaryBox.mpr (mem_ternaryRels.mp hxR).1
    have hsx : supp x = S3 := by
      ext i; rw [← suppVec_ne_zero_iff_mem_supp hxb i, (hmemH3.mp hx).2]; simp [S3]
    rw [← supp_card_eq_l1Weight hxb, hsx]
  let o01 := (S0 ∩ S1).card
  let o02 := (S0 ∩ S2).card
  let o12 := (S1 ∩ S2).card
  let o012 := (S0 ∩ S1 ∩ S2).card
  have ho_le2 : o01 ≤ 2 ∧ o02 ≤ 2 ∧ o12 ≤ 2 := by
    have hlt : ∀ a b : Fin 3, a ≠ b → (supp (h a) ∩ supp (h b)).card ≤ 2 := by
      intro a b hab
      have hle : (supp (h a) ∩ supp (h b)).card ≤ 3 :=
        le_trans (Finset.card_le_card Finset.inter_subset_left)
          (by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels a)).1), hh_wt a])
      by_contra hgt
      have heq3 : (supp (h a) ∩ supp (h b)).card = 3 := by omega
      have hsub1 : supp (h a) ∩ supp (h b) = supp (h a) :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels a)).1), hh_wt a, heq3])
      have hsub2 : supp (h a) ∩ supp (h b) = supp (h b) :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels b)).1), hh_wt b, heq3])
      have hseq : supp (h a) = supp (h b) := hsub1.symm.trans hsub2
      exact hu_ne a b hab ((suppVec_eq_iff_supp_eq
        (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels a)).1)
        (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels b)).1)).mpr hseq)
    exact ⟨hlt 0 1 (by decide), hlt 0 2 (by decide), hlt 1 2 (by decide)⟩
  -- Inclusion-exclusion for `S3.card`: `S3.card + 2*(o01 + o02 + o12) = 9 + 4*o012`!
  have hS3_card_eq : S3.card + 2 * (o01 + o02 + o12) = 9 + 4 * o012 := by
    -- Pointwise identity on `i : Fin n`!
    have hpt : ∀ i : Fin n,
        (if i ∈ S3 then 1 else 0) +
        2 * ((if i ∈ S0 ∩ S1 then 1 else 0) + (if i ∈ S0 ∩ S2 then 1 else 0) + (if i ∈ S1 ∩ S2 then 1 else 0)) =
        (if i ∈ S0 then 1 else 0) + (if i ∈ S1 then 1 else 0) + (if i ∈ S2 then 1 else 0) +
        4 * (if i ∈ S0 ∩ S1 ∩ S2 then 1 else 0) := by
      intro i
      have h0' : i ∈ S0 ↔ u0 i ≠ 0 := (suppVec_ne_zero_iff_mem_supp hb0 i).symm
      have h1' : i ∈ S1 ↔ u1 i ≠ 0 := (suppVec_ne_zero_iff_mem_supp hb1 i).symm
      have h2' : i ∈ S2 ↔ u2 i ≠ 0 := (suppVec_ne_zero_iff_mem_supp hb2 i).symm
      have h3' : i ∈ S3 ↔ (u0 i + u1 i + u2 i) ≠ 0 := by simp [S3, u3]
      simp only [Finset.mem_inter, h0', h1', h2', h3']
      rcases zmod2_cases (u0 i) with z0 | z0 <;>
        rcases zmod2_cases (u1 i) with z1 | z1 <;>
        rcases zmod2_cases (u2 i) with z2 | z2 <;>
        rw [z0, z1, z2] <;> decide
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ) fun i _ => hpt i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
    have hcf : ∀ (A : Finset (Fin n)), (Finset.univ.filter fun i => i ∈ A).card = A.card := fun A => by
      congr 1; ext i; simp
    simp only [hcf] at hsum
    change S3.card + 2 * (o01 + o02 + o12) = S0.card + S1.card + S2.card + 4 * o012 at hsum
    omega
  -- Helper: lower bound on `∑_{x ∈ H3 e_ij} wfn(l1Weight x)` from `pair_weight3_even_counts`!
  have hE_lb : ∀ (a b : Fin 3), a ≠ b →
      let oab := (supp (h a) ∩ supp (h b)).card
      let Eab := H3 (suppVec (h a) + suppVec (h b))
      (oab = 0 → 4 * wfn 6 ≤ ∑ x ∈ Eab, wfn (l1Weight x)) ∧
      (oab = 1 → 2 * wfn 4 ≤ ∑ x ∈ Eab, wfn (l1Weight x)) := by
    intro a b hab oab Eab
    have hpc := pair_weight3_even_counts (hh_rels a) (hh_rels b) (hh_wt a) (hh_wt b)
    have hsub_of : ∀ (S' : Finset (Fin n → ℤ)),
        (∀ x ∈ S', x ∈ ternaryRels v ∧ suppVec x = suppVec (h a) + suppVec (h b) ∧
          vecQ x ∈ Submodule.span ℚ ({vecQ (h a), vecQ (h b)} : Set (Fin n → ℚ))) →
        S' ⊆ Eab := by
      intro S' hS' x hx
      rcases hS' x hx with ⟨hxR, hxs, hxsp⟩
      have hxV3 : vecQ x ∈ V3 := Submodule.span_mono (by
        intro y hy; simp at hy; rcases hy with rfl | rfl; exact ⟨a, rfl⟩; exact ⟨b, rfl⟩) hxsp
      exact hmemH3.mpr ⟨hmemT3.mpr ⟨hxR, hxV3⟩, hxs⟩
    constructor
    · intro h0
      obtain ⟨S', hS'c, hS'p⟩ := hpc.1 h0
      have hsub : S' ⊆ Eab := hsub_of S' fun x hx => ⟨(hS'p x hx).1, (hS'p x hx).2.1, (hS'p x hx).2.2.1⟩
      calc 4 * wfn 6 = (S'.card : ℝ) * wfn 6 := by rw [hS'c]; norm_num
        _ = ∑ x ∈ S', wfn (l1Weight x) := by
            rw [Finset.sum_congr rfl fun x hx => by rw [(hS'p x hx).2.2.2], Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Eab, wfn (l1Weight x) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hwfn_nn _
    · intro h1
      obtain ⟨S', hS'c, hS'p⟩ := hpc.2 h1
      have hsub : S' ⊆ Eab := hsub_of S' fun x hx => ⟨(hS'p x hx).1, (hS'p x hx).2.1, (hS'p x hx).2.2.1⟩
      calc 2 * wfn 4 = (S'.card : ℝ) * wfn 4 := by rw [hS'c]; norm_num
        _ = ∑ x ∈ S', wfn (l1Weight x) := by
            rw [Finset.sum_congr rfl fun x hx => by rw [(hS'p x hx).2.2.2], Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Eab, wfn (l1Weight x) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hwfn_nn _
  -- Helper: `o01 = o02 = o12 = 2` is IMPOSSIBLE!
  have hno_222 : ¬ (o01 = 2 ∧ o02 = 2 ∧ o12 = 2) := by
    rintro ⟨h01, h02, h12⟩
    have ho123_ge : 1 ≤ o012 := by
      have h1 : ((S0 ∩ S1) ∪ (S0 ∩ S2)).card ≤ S0.card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      have h2 := Finset.card_union_add_card_inter (S0 ∩ S1) (S0 ∩ S2)
      have hint : (S0 ∩ S1) ∩ (S0 ∩ S2) = S0 ∩ S1 ∩ S2 := by ext i; simp; tauto
      rw [hint] at h2; omega
    have ho123_le : o012 ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
    rcases (by omega : o012 = 1 ∨ o012 = 2) with h123_1 | h123_2
    · -- Wheel-3: `S0 ∩ S1 ∩ S2 = {a}`, `S0 ∩ S1 = {a, b}`, `S0 ∩ S2 = {a, c}`, `S1 ∩ S2 = {a, d}` => `3*v_a = 0`!
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h123_1
      have ha_mem : a ∈ S0 ∩ S1 ∩ S2 := ha_eq ▸ Finset.mem_singleton_self a
      have ha0 : a ∈ S0 := (Finset.mem_inter.mp (Finset.mem_inter.mp ha_mem).1).1
      have ha1 : a ∈ S1 := (Finset.mem_inter.mp (Finset.mem_inter.mp ha_mem).1).2
      have ha2 : a ∈ S2 := (Finset.mem_inter.mp ha_mem).2
      have hpair_ext : ∀ (A B : Finset (Fin n)), (A ∩ B).card = 2 → a ∈ A → a ∈ B →
          ∃ x, x ≠ a ∧ A ∩ B = {a, x} := by
        intro A B hc haA haB
        have haAB : a ∈ A ∩ B := Finset.mem_inter.mpr ⟨haA, haB⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem haAB, hc])
        have hxAB : x ∈ A ∩ B := Finset.mem_of_mem_erase (hx ▸ Finset.mem_singleton_self x)
        have hxa : x ≠ a := Finset.ne_of_mem_erase (hx ▸ Finset.mem_singleton_self x)
        refine ⟨x, hxa, ?_⟩
        ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hy; by_cases hya : y = a; exact Or.inl hya
          exact Or.inr (Finset.mem_singleton.mp (hx ▸ Finset.mem_erase.mpr ⟨hya, hy⟩))
        · rintro (rfl | rfl); exact haAB; exact hxAB
      obtain ⟨b, hba, hS01⟩ := hpair_ext S0 S1 h01 ha0 ha1
      obtain ⟨c, hca, hS02⟩ := hpair_ext S0 S2 h02 ha0 ha2
      obtain ⟨d, hda, hS12⟩ := hpair_ext S1 S2 h12 ha1 ha2
      have hb0 : b ∈ S0 := (Finset.mem_inter.mp (by rw [hS01]; simp)).1
      have hb1 : b ∈ S1 := (Finset.mem_inter.mp (by rw [hS01]; simp)).2
      have hc0 : c ∈ S0 := (Finset.mem_inter.mp (by rw [hS02]; simp)).1
      have hc2 : c ∈ S2 := (Finset.mem_inter.mp (by rw [hS02]; simp)).2
      have hd1 : d ∈ S1 := (Finset.mem_inter.mp (by rw [hS12]; simp)).1
      have hd2 : d ∈ S2 := (Finset.mem_inter.mp (by rw [hS12]; simp)).2
      have hbc : b ≠ c := by
        intro h; subst h; have : b ∈ S0 ∩ S1 ∩ S2 := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hb0, hb1⟩, hc2⟩
        rw [ha_eq] at this; exact hba (Finset.mem_singleton.mp this)
      have hbd : b ≠ d := by
        intro h; subst h; have : b ∈ S0 ∩ S1 ∩ S2 := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hb0, hb1⟩, hd2⟩
        rw [ha_eq] at this; exact hba (Finset.mem_singleton.mp this)
      have hcd : c ≠ d := by
        intro h; subst h; have : c ∈ S0 ∩ S1 ∩ S2 := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hc0, hd1⟩, hc2⟩
        rw [ha_eq] at this; exact hca (Finset.mem_singleton.mp this)
      have hS0_eq : S0 = {a, b, c} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
        · rw [hcS0, Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hba.symm, hca.symm]
      have hS1_eq : S1 = {a, b, d} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
        · rw [hcS1, Finset.card_insert_of_notMem, Finset.card_pair hbd]; simp [hba.symm, hda.symm]
      have hS2_eq : S2 = {a, c, d} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
        · rw [hcS2, Finset.card_insert_of_notMem, Finset.card_pair hcd]; simp [hca.symm, hda.symm]
      let g0 := h0 a • h0; let g1 := h1 a • h1; let g2 := h2 a • h2
      have hga : ∀ (x : Fin n → ℤ) (idx : Fin n), x ∈ ternaryBox n → idx ∈ supp x → x idx * x idx = 1 := by
        intro x idx hxb hidx; have := (Finset.mem_filter.mp hidx).2
        rcases mem_ternaryBox.mp hxb idx with h' | h' | h' <;> simp [h'] at this ⊢
      have hs01 := overlap_two_signs hv_pos hv_inj (hh_rels 0) (hh_rels 1) (hh_wt 0) (hh_wt 1) hba.symm ha0 hb0 ha1 hb1 hS01
      have hs02 := overlap_two_signs hv_pos hv_inj (hh_rels 0) (hh_rels 2) (hh_wt 0) (hh_wt 2) hca.symm ha0 hc0 ha2 hc2 hS02
      have hs12 := overlap_two_signs hv_pos hv_inj (hh_rels 1) (hh_rels 2) (hh_wt 1) (hh_wt 2) hda.symm ha1 hd1 ha2 hd2 hS12
      have h0a1 := hga h0 a (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 0)).1) ha0
      have h1a1 := hga h1 a (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 1)).1) ha1
      have h2a1 := hga h2 a (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 2)).1) ha2
      have h0b1 := hga h0 b (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 0)).1) hb0
      have h0c1 := hga h0 c (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 0)).1) hc0
      have h1d1 := hga h1 d (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 1)).1) hd1
      have hsum_all : ∀ i : Fin n, (g0 + g1 + g2) i = if i = a then 3 else 0 := by
        intro i
        have hz : ∀ (x : Fin n → ℤ), i ∉ supp x → x i = 0 := fun x hnot => by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        by_cases hia : i = a
        · subst hia; simp [g0, g1, g2]; linarith
        · simp only [hia, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g0, g1, g2]
          by_cases hib : i = b
          · have h2b : h2 i = 0 := hz h2 (by rw [hib, show supp h2 = S2 from rfl, hS2_eq]; simp [hba, hbc, hbd])
            rw [h2b, mul_zero, add_zero, hib]
            dsimp only [h0, h1] at h1a1 h0b1 ⊢
            linear_combination h 1 a * h 0 b * hs01 - h 0 a * h 0 b * h1a1 - h 1 a * h 1 b * h0b1
          · by_cases hic : i = c
            · have h1c : h1 i = 0 := hz h1 (by rw [hic, show supp h1 = S1 from rfl, hS1_eq]; simp [hca, hbc.symm, hcd])
              rw [h1c, mul_zero, add_zero, hic]
              dsimp only [h0, h2] at h2a1 h0c1 ⊢
              linear_combination h 2 a * h 0 c * hs02 - h 0 a * h 0 c * h2a1 - h 2 a * h 2 c * h0c1
            · by_cases hid : i = d
              · have h0d : h0 i = 0 := hz h0 (by rw [hid, show supp h0 = S0 from rfl, hS0_eq]; simp [hda, hbd.symm, hcd.symm])
                rw [h0d, mul_zero, zero_add, hid]
                dsimp only [h1, h2] at h2a1 h1d1 ⊢
                linear_combination h 2 a * h 1 d * hs12 - h 1 a * h 1 d * h2a1 - h 2 a * h 2 d * h1d1
              · have h0i : h0 i = 0 := hz h0 (by rw [show supp h0 = S0 from rfl, hS0_eq]; simp [hia, hib, hic])
                have h1i : h1 i = 0 := hz h1 (by rw [show supp h1 = S1 from rfl, hS1_eq]; simp [hia, hib, hid])
                have h2i : h2 i = 0 := hz h2 (by rw [show supp h2 = S2 from rfl, hS2_eq]; simp [hia, hic, hid])
                simp [h0i, h1i, h2i]
      have horth : ∑ i : Fin n, (g0 + g1 + g2) i * (v i : ℤ) = 0 := by
        calc ∑ i : Fin n, (h0 a * h0 i + h1 a * h1 i + h2 a * h2 i) * (v i : ℤ)
            = h0 a * (∑ i, h0 i * (v i : ℤ)) + h1 a * (∑ i, h1 i * (v i : ℤ)) +
              h2 a * (∑ i, h2 i * (v i : ℤ)) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [(mem_ternaryRels.mp (hh_rels 0)).2, (mem_ternaryRels.mp (hh_rels 1)).2, (mem_ternaryRels.mp (hh_rels 2)).2]; ring
      simp_rw [hsum_all] at horth
      simp at horth
      have hva : 0 < v a := hv_pos a
      omega
    · -- All 3 share `{a, b}`: product of 3 sign flips gives `+1 = -1`!
      obtain ⟨a, b, hab, h123_eq⟩ := Finset.card_eq_two.mp h123_2
      have hS01 : S0 ∩ S1 = {a, b} := by
        have hsub : ({a, b} : Finset (Fin n)) ⊆ S0 ∩ S1 := by rw [← h123_eq]; exact Finset.inter_subset_left
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; change o01 ≤ 2; omega)).symm
      have hS02 : S0 ∩ S2 = {a, b} := by
        have hsub : ({a, b} : Finset (Fin n)) ⊆ S0 ∩ S2 := by
          rw [← h123_eq]; intro x hx; rw [Finset.mem_inter] at hx ⊢; exact ⟨(Finset.mem_inter.mp hx.1).1, hx.2⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; change o02 ≤ 2; omega)).symm
      have hS12 : S1 ∩ S2 = {a, b} := by
        have hsub : ({a, b} : Finset (Fin n)) ⊆ S1 ∩ S2 := by
          rw [← h123_eq]; intro x hx; rw [Finset.mem_inter] at hx ⊢; exact ⟨(Finset.mem_inter.mp hx.1).2, hx.2⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; change o12 ≤ 2; omega)).symm
      have ha0 : a ∈ S0 := (Finset.mem_inter.mp (by rw [hS01]; simp)).1
      have hb0 : b ∈ S0 := (Finset.mem_inter.mp (by rw [hS01]; simp)).1
      have ha1 : a ∈ S1 := (Finset.mem_inter.mp (by rw [hS01]; simp)).2
      have hb1 : b ∈ S1 := (Finset.mem_inter.mp (by rw [hS01]; simp)).2
      have ha2 : a ∈ S2 := (Finset.mem_inter.mp (by rw [hS02]; simp)).2
      have hb2 : b ∈ S2 := (Finset.mem_inter.mp (by rw [hS02]; simp)).2
      have hs01 := overlap_two_signs hv_pos hv_inj (hh_rels 0) (hh_rels 1) (hh_wt 0) (hh_wt 1) hab ha0 hb0 ha1 hb1 hS01
      have hs02 := overlap_two_signs hv_pos hv_inj (hh_rels 0) (hh_rels 2) (hh_wt 0) (hh_wt 2) hab ha0 hb0 ha2 hb2 hS02
      have hs12 := overlap_two_signs hv_pos hv_inj (hh_rels 1) (hh_rels 2) (hh_wt 1) (hh_wt 2) hab ha1 hb1 ha2 hb2 hS12
      have hsq : ∀ (x : Fin n → ℤ) (i : Fin n), x ∈ ternaryBox n → i ∈ supp x → x i * x i = 1 := by
        intro x i hxb hi; have := (Finset.mem_filter.mp hi).2
        rcases mem_ternaryBox.mp hxb i with h' | h' | h' <;> simp [h'] at this ⊢
      have h0a := hsq h0 a (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 0)).1) ha0
      have h0b := hsq h0 b (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 0)).1) hb0
      have h1a := hsq h1 a (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 1)).1) ha1
      have h1b := hsq h1 b (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 1)).1) hb1
      have h2a := hsq h2 a (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 2)).1) ha2
      have h2b := hsq h2 b (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 2)).1) hb2
      have h12_eq : h1 a * h2 a = h1 b * h2 b := by
        have hm1 : (h0 a * h1 a) * (h0 a * h2 a) = (h0 b * h1 b) * (h0 b * h2 b) := by
          have e1 : h0 a * h1 a = -(h0 b * h1 b) := by linarith
          have e2 : h0 a * h2 a = -(h0 b * h2 b) := by linarith
          rw [e1, e2]; ring
        linear_combination hm1 - h1 a * h2 a * h0a + h1 b * h2 b * h0b
      have h12_zero : h1 a * h2 a = 0 := by linarith
      have h12_sq : (h1 a * h2 a) * (h1 a * h2 a) = 1 := by
        calc (h1 a * h2 a) * (h1 a * h2 a) = (h1 a * h1 a) * (h2 a * h2 a) := by ring
          _ = 1 := by rw [h1a, h2a, mul_one]
      rw [h12_zero, mul_zero] at h12_sq; omega
  -- Helper: if some pair `(i, j)` has overlap `2` and `o012 = 0`, then `H3 u3 = ∅`!
  have hH3_empty_of_disj2 : ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      (supp (h i) ∩ supp (h j)).card = 2 → o012 = 0 → H3 u3 = ∅ := by
    intro i j k hij hik hjk hoij h123_0
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hxT := (hmemH3.mp hx).1
    have hxu3 := (hmemH3.mp hx).2
    have hxR := (hmemT3.mp hxT).1
    have hxV := (hmemT3.mp hxT).2
    obtain ⟨a, b, hab, hSij⟩ := Finset.card_eq_two.mp hoij
    have hai : a ∈ supp (h i) := (Finset.mem_inter.mp (by rw [hSij]; simp)).1
    have hbi : b ∈ supp (h i) := (Finset.mem_inter.mp (by rw [hSij]; simp)).1
    have haj : a ∈ supp (h j) := (Finset.mem_inter.mp (by rw [hSij]; simp)).2
    have hbj : b ∈ supp (h j) := (Finset.mem_inter.mp (by rw [hSij]; simp)).2
    have hnotk : ∀ y, y ∈ supp (h i) ∩ supp (h j) → y ∉ supp (h k) := by
      intro y hy hyk
      have hmem : y ∈ S0 ∩ S1 ∩ S2 := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;>
          simp only [Finset.mem_inter] at hy ⊢ <;> tauto
      rw [Finset.card_eq_zero.mp h123_0] at hmem; exact Finset.notMem_empty y hmem
    have hak : a ∉ supp (h k) := hnotk a (by rw [hSij]; simp)
    have hbk : b ∉ supp (h k) := hnotk b (by rw [hSij]; simp)
    have hperm : ∀ y, (u3 y : ZMod 2) = suppVec (h i) y + suppVec (h j) y + suppVec (h k) y := by
      intro y
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;>
        simp [u3, u0, u1, u2] <;> ring
    have hxa0 : x a = 0 := by
      have h1 : suppVec x a = 0 := by
        rw [hxu3, hperm a]
        have hi1 : suppVec (h i) a = 1 := by
          have := (suppVec_ne_zero_iff_mem_supp (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels i)).1) a).mpr hai
          rcases zmod2_cases (suppVec (h i) a) with hz | hz <;> simp [hz] at this ⊢
        have hj1 : suppVec (h j) a = 1 := by
          have := (suppVec_ne_zero_iff_mem_supp (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels j)).1) a).mpr haj
          rcases zmod2_cases (suppVec (h j) a) with hz | hz <;> simp [hz] at this ⊢
        have hk0 : suppVec (h k) a = 0 := by
          have := mt (suppVec_ne_zero_iff_mem_supp (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels k)).1) a).mp hak
          push Not at this; exact this
        rw [hi1, hj1, hk0]; decide
      rcases (mem_ternaryRels.mp hxR).1 a with h' | h' | h' <;> simp [suppVec, h'] at h1 ⊢
    have hxb0 : x b = 0 := by
      have h1 : suppVec x b = 0 := by
        rw [hxu3, hperm b]
        have hi1 : suppVec (h i) b = 1 := by
          have := (suppVec_ne_zero_iff_mem_supp (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels i)).1) b).mpr hbi
          rcases zmod2_cases (suppVec (h i) b) with hz | hz <;> simp [hz] at this ⊢
        have hj1 : suppVec (h j) b = 1 := by
          have := (suppVec_ne_zero_iff_mem_supp (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels j)).1) b).mpr hbj
          rcases zmod2_cases (suppVec (h j) b) with hz | hz <;> simp [hz] at this ⊢
        have hk0 : suppVec (h k) b = 0 := by
          have := mt (suppVec_ne_zero_iff_mem_supp (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels k)).1) b).mp hbk
          push Not at this; exact this
        rw [hi1, hj1, hk0]; decide
      rcases (mem_ternaryRels.mp hxR).1 b with h' | h' | h' <;> simp [suppVec, h'] at h1 ⊢
    rw [Submodule.mem_span_range_iff_exists_fun] at hxV
    obtain ⟨c, hc⟩ := hxV
    have hsum_ijk : ∀ y, (x y : ℚ) = c i * (h i y : ℚ) + c j * (h j y : ℚ) + c k * (h k y : ℚ) := by
      intro y
      have h1 := congrFun hc y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] at h1
      rw [← h1]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;>
        simp [Fin.sum_univ_three] <;> ring
    have hka0 : h k a = 0 := by by_contra hne; exact hak (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hkb0 : h k b = 0 := by by_contra hne; exact hbk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have heqa : c i * (h i a : ℚ) + c j * (h j a : ℚ) = 0 := by
      have := hsum_ijk a; rw [hxa0, hka0] at this; push_cast at this; linarith
    have heqb : c i * (h i b : ℚ) + c j * (h j b : ℚ) = 0 := by
      have := hsum_ijk b; rw [hxb0, hkb0] at this; push_cast at this; linarith
    have hsign := overlap_two_signs hv_pos hv_inj (hh_rels i) (hh_rels j) (hh_wt i) (hh_wt j) hab hai hbi haj hbj hSij
    have hsignQ : (h i a : ℚ) * (h j a : ℚ) + (h i b : ℚ) * (h j b : ℚ) = 0 := by exact_mod_cast hsign
    have hsqQ : ∀ (a' : Fin 3) (y : Fin n), y ∈ supp (h a') → (h a' y : ℚ) * (h a' y : ℚ) = 1 := by
      intro a' y hy; have := (Finset.mem_filter.mp hy).2
      rcases (mem_ternaryRels.mp (hh_rels a')).1 y with h' | h' | h' <;> simp [h'] at this ⊢
    have hi_a2 := hsqQ i a hai; have hi_b2 := hsqQ i b hbi
    have hj_a2 := hsqQ j a haj; have hj_b2 := hsqQ j b hbj
    have hcj0 : c j = 0 := by
      have h2 : 2 * c j = 0 := by
        linear_combination (h j a : ℚ) * heqa + (h j b : ℚ) * heqb - c i * hsignQ - c j * hj_a2 - c j * hj_b2
      linarith
    have hci0 : c i = 0 := by
      rw [hcj0, zero_mul, add_zero] at heqa
      linear_combination (h i a : ℚ) * heqa - c i * hi_a2
    have hck_ne : c k ≠ 0 := by
      intro hck0
      have hx0 : x = 0 := by
        funext y; have := hsum_ijk y; rw [hci0, hcj0, hck0] at this; simp at this; exact_mod_cast this
      rw [hx0, suppVec_zero] at hxu3
      have := hpar_all.2.1; rw [← hxu3, hpar_all.1] at this; exact absurd this (by decide)
    have hsupp_eq : supp x = supp (h k) := by
      ext y
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      have hy := hsum_ijk y; rw [hci0, hcj0, zero_mul, zero_mul, add_zero, zero_add] at hy
      constructor
      · intro hxy hky; rw [hky, Int.cast_zero, mul_zero] at hy; exact hxy (by exact_mod_cast hy)
      · intro hky hxy; rw [hxy, Int.cast_zero] at hy
        exact hky (by exact_mod_cast (mul_eq_zero.mp hy.symm).resolve_left hck_ne)
    have hu_eq : u3 = suppVec (h k) := by
      rw [← hxu3]
      exact (suppVec_eq_iff_supp_eq (mem_ternaryBox.mpr (mem_ternaryRels.mp hxR).1)
        (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels k)).1)).mpr hsupp_eq
    fin_cases k
    · exact hne_u3_u0 hu_eq
    · exact hne_u3_u1 hu_eq
    · exact hne_u3_u2 hu_eq
  -- Helper: if `(o_ij, o_ik, o_jk) = (2, 2, 1)` and `o012 = 1`, then `H3 u3 = ∅`!
  have hH3_empty_of_221 : ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      (supp (h i) ∩ supp (h j)).card = 2 → (supp (h i) ∩ supp (h k)).card = 2 →
      (supp (h j) ∩ supp (h k)).card = 1 → o012 = 1 → H3 u3 = ∅ := by
    intro i j k hij hik hjk hoij hoik hojk h123_1
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hxT := (hmemH3.mp hx).1
    have hxu3 := (hmemH3.mp hx).2
    have hxR := (hmemT3.mp hxT).1
    have hxV := (hmemT3.mp hxT).2
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h123_1
    have ha_mem : a ∈ S0 ∩ S1 ∩ S2 := ha_eq ▸ Finset.mem_singleton_self a
    have ha_all : a ∈ supp (h i) ∧ a ∈ supp (h j) ∧ a ∈ supp (h k) := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;>
        simp only [Finset.mem_inter] at ha_mem <;> tauto
    have hpair_a : ∀ (A B : Finset (Fin n)), (A ∩ B).card = 2 → a ∈ A → a ∈ B →
        ∃ y, y ≠ a ∧ A ∩ B = {a, y} := by
      intro A B hc haA haB
      have haAB : a ∈ A ∩ B := Finset.mem_inter.mpr ⟨haA, haB⟩
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem haAB, hc])
      refine ⟨y, Finset.ne_of_mem_erase (hy ▸ Finset.mem_singleton_self y), ?_⟩
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz; by_cases hza : z = a; exact Or.inl hza
        exact Or.inr (Finset.mem_singleton.mp (hy ▸ Finset.mem_erase.mpr ⟨hza, hz⟩))
      · rintro (hza | hzy)
        · rw [hza]; exact haAB
        · rw [hzy]; exact Finset.mem_of_mem_erase (hy ▸ Finset.mem_singleton_self y)
    obtain ⟨b, hba, hSij⟩ := hpair_a (supp (h i)) (supp (h j)) hoij ha_all.1 ha_all.2.1
    obtain ⟨c, hca, hSik⟩ := hpair_a (supp (h i)) (supp (h k)) hoik ha_all.1 ha_all.2.2
    have hSjk : supp (h j) ∩ supp (h k) = {a} := by
      have ha_jk : a ∈ supp (h j) ∩ supp (h k) := Finset.mem_inter.mpr ⟨ha_all.2.1, ha_all.2.2⟩
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ha_jk)
        (by rw [Finset.card_singleton]; omega)).symm
    have hbi : b ∈ supp (h i) := (Finset.mem_inter.mp (by rw [hSij]; simp)).1
    have hbj : b ∈ supp (h j) := (Finset.mem_inter.mp (by rw [hSij]; simp)).2
    have hbk : b ∉ supp (h k) := fun hbk' => hba (Finset.mem_singleton.mp (hSjk ▸ Finset.mem_inter.mpr ⟨hbj, hbk'⟩))
    have hci : c ∈ supp (h i) := (Finset.mem_inter.mp (by rw [hSik]; simp)).1
    have hck : c ∈ supp (h k) := (Finset.mem_inter.mp (by rw [hSik]; simp)).2
    have hcj : c ∉ supp (h j) := fun hcj' => hca (Finset.mem_singleton.mp (hSjk ▸ Finset.mem_inter.mpr ⟨hcj', hck⟩))
    -- Pick `d ∈ supp (h j) \ {a, b}` (`d` only in `S_j`)
    have hcard_d : (supp (h j) \ {a, b}).card = 1 := by
      have hsub : ({a, b} : Finset (Fin n)) ⊆ supp (h j) := by intro y hy; simp at hy; rcases hy with rfl | rfl; exact ha_all.2.1; exact hbj
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hba.symm,
        supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels j)).1), hh_wt j]
    obtain ⟨d, hd_mem⟩ := Finset.card_pos.mp (by omega : 0 < (supp (h j) \ {a, b}).card)
    have hdj : d ∈ supp (h j) := (Finset.mem_sdiff.mp hd_mem).1
    have hd_notab : d ≠ a ∧ d ≠ b := by have := (Finset.mem_sdiff.mp hd_mem).2; simp at this; exact this
    have hdi : d ∉ supp (h i) := fun hdi' => by
      have := hSij ▸ Finset.mem_inter.mpr ⟨hdi', hdj⟩; simp [hd_notab.1, hd_notab.2] at this
    have hdk : d ∉ supp (h k) := fun hdk' => hd_notab.1 (Finset.mem_singleton.mp (hSjk ▸ Finset.mem_inter.mpr ⟨hdj, hdk'⟩))
    have hperm : ∀ y, (u3 y : ZMod 2) = suppVec (h i) y + suppVec (h j) y + suppVec (h k) y := by
      intro y; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;>
        simp [u3, u0, u1, u2] <;> ring
    have hsv1 : ∀ (a' : Fin 3) (y : Fin n), y ∈ supp (h a') → suppVec (h a') y = 1 := fun a' y hy => by
      have := (suppVec_ne_zero_iff_mem_supp (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels a')).1) y).mpr hy
      rcases zmod2_cases (suppVec (h a') y) with hz | hz <;> simp [hz] at this ⊢
    have hsv0 : ∀ (a' : Fin 3) (y : Fin n), y ∉ supp (h a') → suppVec (h a') y = 0 := fun a' y hy => by
      have := mt (suppVec_ne_zero_iff_mem_supp (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels a')).1) y).mp hy
      push Not at this; exact this
    have hxb0 : x b = 0 := by
      have h1 : suppVec x b = 0 := by rw [hxu3, hperm b, hsv1 i b hbi, hsv1 j b hbj, hsv0 k b hbk]; decide
      rcases (mem_ternaryRels.mp hxR).1 b with h' | h' | h' <;> simp [suppVec, h'] at h1 ⊢
    have hxc0 : x c = 0 := by
      have h1 : suppVec x c = 0 := by rw [hxu3, hperm c, hsv1 i c hci, hsv0 j c hcj, hsv1 k c hck]; decide
      rcases (mem_ternaryRels.mp hxR).1 c with h' | h' | h' <;> simp [suppVec, h'] at h1 ⊢
    have hxd_ne : x d ≠ 0 := by
      have h1 : suppVec x d = 1 := by rw [hxu3, hperm d, hsv0 i d hdi, hsv1 j d hdj, hsv0 k d hdk]; decide
      intro h0'; rw [show suppVec x d = (x d : ZMod 2) from rfl, h0', Int.cast_zero] at h1; exact absurd h1 (by decide)
    rw [Submodule.mem_span_range_iff_exists_fun] at hxV
    obtain ⟨cf, hcf⟩ := hxV
    have hsum_ijk : ∀ y, (x y : ℚ) = cf i * (h i y : ℚ) + cf j * (h j y : ℚ) + cf k * (h k y : ℚ) := by
      intro y; have h1 := congrFun hcf y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] at h1
      rw [← h1]; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;>
        simp [Fin.sum_univ_three] <;> ring
    have hz : ∀ (a' : Fin 3) (y : Fin n), y ∉ supp (h a') → h a' y = 0 := fun a' y hy => by
      by_contra hne; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hsqQ : ∀ (a' : Fin 3) (y : Fin n), y ∈ supp (h a') → (h a' y : ℚ) * (h a' y : ℚ) = 1 := fun a' y hy => by
      have := (Finset.mem_filter.mp hy).2
      rcases (mem_ternaryRels.mp (hh_rels a')).1 y with h' | h' | h' <;> simp [h'] at this ⊢
    have hxd_sq : (x d : ℚ) * (x d : ℚ) = 1 := by
      rcases (mem_ternaryRels.mp hxR).1 d with h' | h' | h' <;> simp [h'] at hxd_ne ⊢
    have hcfj_sq : cf j * cf j = 1 := by
      have hd_eq : (x d : ℚ) = cf j * (h j d : ℚ) := by
        have := hsum_ijk d; rw [hz i d hdi, hz k d hdk] at this; simp at this; exact this
      have hdj2 := hsqQ j d hdj
      calc cf j * cf j = (cf j * (h j d : ℚ)) * (cf j * (h j d : ℚ)) := by
            linear_combination -cf j * cf j * hdj2
        _ = (x d : ℚ) * (x d : ℚ) := by rw [← hd_eq]
        _ = 1 := hxd_sq
    have hsij := overlap_two_signs hv_pos hv_inj (hh_rels i) (hh_rels j) (hh_wt i) (hh_wt j) hba.symm ha_all.1 hbi ha_all.2.1 hbj hSij
    have hsik := overlap_two_signs hv_pos hv_inj (hh_rels i) (hh_rels k) (hh_wt i) (hh_wt k) hca.symm ha_all.1 hci ha_all.2.2 hck hSik
    have hsijQ : (h i a : ℚ) * (h j a : ℚ) + (h i b : ℚ) * (h j b : ℚ) = 0 := by exact_mod_cast hsij
    have hsikQ : (h i a : ℚ) * (h k a : ℚ) + (h i c : ℚ) * (h k c : ℚ) = 0 := by exact_mod_cast hsik
    have heqb : cf i * (h i b : ℚ) + cf j * (h j b : ℚ) = 0 := by
      have := hsum_ijk b; rw [hxb0, hz k b hbk] at this; simp at this; linarith
    have heqc : cf i * (h i c : ℚ) + cf k * (h k c : ℚ) = 0 := by
      have := hsum_ijk c; rw [hxc0, hz j c hcj] at this; simp at this; linarith
    have hi_a2 := hsqQ i a ha_all.1; have hi_b2 := hsqQ i b hbi; have hi_c2 := hsqQ i c hci
    have hj_a2 := hsqQ j a ha_all.2.1; have hj_b2 := hsqQ j b hbj
    have hk_a2 := hsqQ k a ha_all.2.2; have hk_c2 := hsqQ k c hck
    have hcj_eq : cf j * (h j a : ℚ) = cf i * (h i a : ℚ) := by
      have h1 : cf i * (h i b : ℚ) * (h j b : ℚ) + cf j = 0 := by
        linear_combination (h j b : ℚ) * heqb - cf j * hj_b2
      have h2 : cf i * (h i a : ℚ) * (h j a : ℚ) = cf j := by
        linear_combination -h1 + cf i * hsijQ
      linear_combination (h j a : ℚ) * h2.symm + cf i * (h i a : ℚ) * hj_a2
    have hck_eq : cf k * (h k a : ℚ) = cf i * (h i a : ℚ) := by
      have h1 : cf i * (h i c : ℚ) * (h k c : ℚ) + cf k = 0 := by
        linear_combination (h k c : ℚ) * heqc - cf k * hk_c2
      have h2 : cf i * (h i a : ℚ) * (h k a : ℚ) = cf k := by
        linear_combination -h1 + cf i * hsikQ
      linear_combination (h k a : ℚ) * h2.symm + cf i * (h i a : ℚ) * hk_a2
    have hxa_eq : (x a : ℚ) = 3 * (cf i * (h i a : ℚ)) := by
      have := hsum_ijk a; linarith
    have hsq1 : (cf i * (h i a : ℚ)) * (cf i * (h i a : ℚ)) = 1 := by
      rw [← hcj_eq]
      calc (cf j * (h j a : ℚ)) * (cf j * (h j a : ℚ))
          = (cf j * cf j) * ((h j a : ℚ) * (h j a : ℚ)) := by ring
        _ = 1 := by rw [hcfj_sq, hj_a2, mul_one]
    have hxa_sq : (x a : ℚ) * (x a : ℚ) = 9 := by
      rw [hxa_eq]; linear_combination 9 * hsq1
    rcases (mem_ternaryRels.mp hxR).1 a with h' | h' | h' <;> simp [h'] at hxa_sq
  -- Split the `O3` and `E3` sums cleanly into `u0, u1, u2, u3` and `e01, e02, e12`!
  have hO3_sum : ∑ x ∈ O3, wfn (l1Weight x) ≤ 6 * wfn 3 + ∑ x ∈ H3 u3, wfn (l1Weight x) := by
    rw [hO3_part, Finset.sum_union, Finset.sum_union, Finset.sum_union]
    · have h0' := hsum_ui 0; have h1' := hsum_ui 1; have h2' := hsum_ui 2
      dsimp only [u0, u1, u2] at *; linarith
    · exact hdisj_H3 _ _ hu01
    · exact Finset.disjoint_union_left.mpr ⟨hdisj_H3 _ _ hu02, hdisj_H3 _ _ hu12⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨hdisj_H3 _ _ hne_u3_u0.symm, hdisj_H3 _ _ hne_u3_u1.symm⟩, hdisj_H3 _ _ hne_u3_u2.symm⟩
  have hE3_sum : ∑ x ∈ E3, wfn (l1Weight x) =
      (∑ x ∈ H3 e01, wfn (l1Weight x)) + (∑ x ∈ H3 e02, wfn (l1Weight x)) + (∑ x ∈ H3 e12, wfn (l1Weight x)) := by
    rw [hE3_part, Finset.sum_union, Finset.sum_union]
    · exact hdisj_H3 _ _ hne_e01_e02
    · exact Finset.disjoint_union_left.mpr ⟨hdisj_H3 _ _ hne_e01_e12, hdisj_H3 _ _ hne_e02_e12⟩
  have hE_nn : 0 ≤ ∑ x ∈ H3 e01, wfn (l1Weight x) ∧ 0 ≤ ∑ x ∈ H3 e02, wfn (l1Weight x) ∧
      0 ≤ ∑ x ∈ H3 e12, wfn (l1Weight x) :=
    ⟨Finset.sum_nonneg fun _ _ => hwfn_nn _, Finset.sum_nonneg fun _ _ => hwfn_nn _,
     Finset.sum_nonneg fun _ _ => hwfn_nn _⟩
  have hE01 := hE_lb 0 1 (by decide)
  have hE02 := hE_lb 0 2 (by decide)
  have hE12 := hE_lb 1 2 (by decide)
  have hH3_u3_le2 : S3.card ≤ 5 → (H3 u3).card ≤ 2 := fun hs5 =>
    card_H_S_le_two_of_le_five hv_pos hv_inj u3 (H3 u3)
      (fun x hx => (hmemT3.mp (hmemH3.mp hx).1).1)
      (fun x hx => (hmemH3.mp hx).2)
      (fun x hx => by rw [hwt_u3 x hx]; exact hs5)
  have hH3_u3_sum : ∀ c : ℕ, (H3 u3).card ≤ c →
      ∑ x ∈ H3 u3, wfn (l1Weight x) ≤ (c : ℝ) * wfn S3.card := fun c hc => by
    rw [Finset.sum_congr rfl fun x hx => by rw [hwt_u3 x hx], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hwfn_nn _)
  -- Now finish ALL valid `(o01, o02, o12, o012)` cases by `interval_cases`!
  have ho01_le : o01 ≤ 2 := ho_le2.1
  have ho02_le : o02 ≤ 2 := ho_le2.2.1
  have ho12_le : o12 ≤ 2 := ho_le2.2.2
  have ho012_le : o012 ≤ o01 ∧ o012 ≤ o02 ∧ o012 ≤ o12 :=
    ⟨Finset.card_le_card Finset.inter_subset_left,
     Finset.card_le_card (fun x hx => by rw [Finset.mem_inter] at hx ⊢; exact ⟨(Finset.mem_inter.mp hx.1).1, hx.2⟩),
     Finset.card_le_card (fun x hx => by rw [Finset.mem_inter] at hx ⊢; exact ⟨(Finset.mem_inter.mp hx.1).2, hx.2⟩)⟩
  -- Also `o01 + o02 ≤ 3 + o012` (since `(S0 ∩ S1) ∪ (S0 ∩ S2) ⊆ S0`) and symmetrically!
  have htri0 : o01 + o02 ≤ 3 + o012 := by
    have h1 := Finset.card_union_add_card_inter (S0 ∩ S1) (S0 ∩ S2)
    have h2 : ((S0 ∩ S1) ∪ (S0 ∩ S2)).card ≤ S0.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have h3 : (S0 ∩ S1) ∩ (S0 ∩ S2) = S0 ∩ S1 ∩ S2 := by
      ext i; simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨p, q⟩, ⟨_, r⟩⟩ => ⟨⟨p, q⟩, r⟩, fun ⟨⟨p, q⟩, r⟩ => ⟨⟨p, q⟩, ⟨p, r⟩⟩⟩
    rw [h3] at h1; omega
  have htri1 : o01 + o12 ≤ 3 + o012 := by
    have h1 := Finset.card_union_add_card_inter (S0 ∩ S1) (S1 ∩ S2)
    have h2 : ((S0 ∩ S1) ∪ (S1 ∩ S2)).card ≤ S1.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left)
    have h3 : (S0 ∩ S1) ∩ (S1 ∩ S2) = S0 ∩ S1 ∩ S2 := by
      ext i; simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨p, q⟩, ⟨_, r⟩⟩ => ⟨⟨p, q⟩, r⟩, fun ⟨⟨p, q⟩, r⟩ => ⟨⟨p, q⟩, ⟨q, r⟩⟩⟩
    rw [h3] at h1; omega
  have htri2 : o02 + o12 ≤ 3 + o012 := by
    have h1 := Finset.card_union_add_card_inter (S0 ∩ S2) (S1 ∩ S2)
    have h2 : ((S0 ∩ S2) ∪ (S1 ∩ S2)).card ≤ S2.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have h3 : (S0 ∩ S2) ∩ (S1 ∩ S2) = S0 ∩ S1 ∩ S2 := by
      ext i; simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨p, r⟩, ⟨q, _⟩⟩ => ⟨⟨p, q⟩, r⟩, fun ⟨⟨p, q⟩, r⟩ => ⟨⟨p, r⟩, ⟨q, r⟩⟩⟩
    rw [h3] at h1; omega
  -- Fast case dispatch on `(o01, o02, o12, o012)` (avoiding slow `interval_cases` on `let`-defs)!
  have hclose_empty : H3 u3 = ∅ →
      (2 * wfn 4 ≤ ∑ x ∈ E3, wfn (l1Weight x) ∨ 8 * wfn 6 ≤ ∑ x ∈ E3, wfn (l1Weight x)) →
      (∑ x ∈ O3, wfn (l1Weight x)) - (∑ x ∈ E3, wfn (l1Weight x)) ≤ (5 / 8 : ℝ) * δ + 7 / 4 := by
    intro hemp hE
    have h0' : ∑ x ∈ H3 u3, wfn (l1Weight x) = 0 := by rw [hemp, Finset.sum_empty]
    rcases hE with hE4 | hE6
    · dsimp only [wfn] at hO3_sum hE4 ⊢; norm_num at hO3_sum hE4 ⊢; linarith only [hO3_sum, h0', hE4, hδ]
    · dsimp only [wfn] at hO3_sum hE6 ⊢; norm_num at hO3_sum hE6 ⊢; linarith only [hO3_sum, h0', hE6, hδ]
  have hS3_le1_empty : S3.card ≤ 2 → H3 u3 = ∅ := fun hs2 => by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hxR := (hmemT3.mp (hmemH3.mp hx).1).1
    have hx_ne : x ≠ 0 := by
      intro h0'; have h1 := (hmemH3.mp hx).2; rw [h0', suppVec_zero] at h1
      have := hpar_all.2.1; rw [← h1, hpar_all.1] at this; exact absurd this (by decide)
    have hge3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hxR hx_ne
    have hwt := hwt_u3 x hx
    omega
  -- Direct case split on `o01, o02, o12, o012` using `Nat` values!
  have hdispatch : ∀ a01 a02 a12 a123 : ℕ,
      o01 = a01 → o02 = a02 → o12 = a12 → o012 = a123 →
      a01 ≤ 2 → a02 ≤ 2 → a12 ≤ 2 → a123 ≤ a01 → a123 ≤ a02 → a123 ≤ a12 →
      a01 + a02 ≤ 3 + a123 → a01 + a12 ≤ 3 + a123 → a02 + a12 ≤ 3 + a123 →
      (∑ x ∈ O3, wfn (l1Weight x)) - (∑ x ∈ E3, wfn (l1Weight x)) ≤ (5 / 8 : ℝ) * δ + 7 / 4 := by
    intro a01 a02 a12 a123 ha01 ha02 ha12 ha123 h1 h2 h3 h4 h5 h6 h7 h8 h9
    by_cases h222 : a01 = 2 ∧ a02 = 2 ∧ a12 = 2
    · exfalso; exact hno_222 ⟨ha01.trans h222.1, ha02.trans h222.2.1, ha12.trans h222.2.2⟩
    let n1 : ℕ := (if a01 = 1 then 1 else 0) + (if a02 = 1 then 1 else 0) + (if a12 = 1 then 1 else 0)
    let n0 : ℕ := (if a01 = 0 then 1 else 0) + (if a02 = 0 then 1 else 0) + (if a12 = 0 then 1 else 0)
    let n2 : ℕ := (if a01 = 2 then 1 else 0) + (if a02 = 2 then 1 else 0) + (if a12 = 2 then 1 else 0)
    have hpart : ∀ x : ℕ, x ≤ 2 →
        (if x = 0 then 1 else 0) + (if x = 1 then 1 else 0) + (if x = 2 then 1 else 0) = 1 ∧
        (if x = 1 then 1 else 0) + 2 * (if x = 2 then 1 else 0) = x := fun x hx => by
      interval_cases x <;> decide
    have hn_rel : n0 + n1 + n2 = 3 ∧ n1 + 2 * n2 = a01 + a02 + a12 := by
      have p01 := hpart a01 h1; have p02 := hpart a02 h2; have p12 := hpart a12 h3
      dsimp only [n0, n1, n2]; omega
    have hn_tri : a123 = 0 → n2 ≤ 1 := by
      intro h0
      dsimp only [n2]
      by_cases c01 : a01 = 2 <;> by_cases c02 : a02 = 2 <;> by_cases c12 : a12 = 2 <;>
        simp only [c01, c02, c12, ↓reduceIte] <;> omega
    have hn1_eq3 : n1 = 3 ↔ (a01 = 1 ∧ a02 = 1 ∧ a12 = 1) := by
      dsimp only [n1]
      by_cases c01 : a01 = 1 <;> by_cases c02 : a02 = 1 <;> by_cases c12 : a12 = 1 <;>
        simp [c01, c02, c12]
    have hE_sum_lb : (2 * (n1 : ℝ)) * wfn 4 + (4 * (n0 : ℝ)) * wfn 6 ≤ ∑ x ∈ E3, wfn (l1Weight x) := by
      have hb01 : (if a01 = 1 then (2 : ℝ) * wfn 4 else 0) + (if a01 = 0 then (4 : ℝ) * wfn 6 else 0) ≤
          ∑ x ∈ H3 e01, wfn (l1Weight x) := by
        by_cases c1 : a01 = 1
        · simp [c1]; exact hE01.2 (ha01.trans c1)
        · by_cases c0 : a01 = 0
          · simp [c0]; exact hE01.1 (ha01.trans c0)
          · simp [c1, c0]; exact hE_nn.1
      have hb02 : (if a02 = 1 then (2 : ℝ) * wfn 4 else 0) + (if a02 = 0 then (4 : ℝ) * wfn 6 else 0) ≤
          ∑ x ∈ H3 e02, wfn (l1Weight x) := by
        by_cases c1 : a02 = 1
        · simp [c1]; exact hE02.2 (ha02.trans c1)
        · by_cases c0 : a02 = 0
          · simp [c0]; exact hE02.1 (ha02.trans c0)
          · simp [c1, c0]; exact hE_nn.2.1
      have hb12 : (if a12 = 1 then (2 : ℝ) * wfn 4 else 0) + (if a12 = 0 then (4 : ℝ) * wfn 6 else 0) ≤
          ∑ x ∈ H3 e12, wfn (l1Weight x) := by
        by_cases c1 : a12 = 1
        · simp [c1]; exact hE12.2 (ha12.trans c1)
        · by_cases c0 : a12 = 0
          · simp [c0]; exact hE12.1 (ha12.trans c0)
          · simp [c1, c0]; exact hE_nn.2.2
      have hcast1 : (n1 : ℝ) = (if a01 = 1 then 1 else 0) + (if a02 = 1 then 1 else 0) + (if a12 = 1 then 1 else 0) := by
        dsimp only [n1]; push_cast; rfl
      have hcast0 : (n0 : ℝ) = (if a01 = 0 then 1 else 0) + (if a02 = 0 then 1 else 0) + (if a12 = 0 then 1 else 0) := by
        dsimp only [n0]; push_cast; rfl
      have hf : ∀ (P : Prop) [Decidable P] (c : ℝ), (if P then (1 : ℝ) else 0) * c = if P then c else 0 := by
        intro P _ c; by_cases hP : P <;> simp [hP]
      have h1_id : (2 * (n1 : ℝ)) * wfn 4 =
          (if a01 = 1 then (2 : ℝ) * wfn 4 else 0) + (if a02 = 1 then (2 : ℝ) * wfn 4 else 0) +
          (if a12 = 1 then (2 : ℝ) * wfn 4 else 0) := by
        rw [hcast1]
        calc (2 * ((if a01 = 1 then (1 : ℝ) else 0) + (if a02 = 1 then 1 else 0) + (if a12 = 1 then 1 else 0))) * wfn 4
            = (if a01 = 1 then (1 : ℝ) else 0) * (2 * wfn 4) + (if a02 = 1 then (1 : ℝ) else 0) * (2 * wfn 4) +
              (if a12 = 1 then (1 : ℝ) else 0) * (2 * wfn 4) := by ring
          _ = _ := by rw [hf, hf, hf]
      have h0_id : (4 * (n0 : ℝ)) * wfn 6 =
          (if a01 = 0 then (4 : ℝ) * wfn 6 else 0) + (if a02 = 0 then (4 : ℝ) * wfn 6 else 0) +
          (if a12 = 0 then (4 : ℝ) * wfn 6 else 0) := by
        rw [hcast0]
        calc (4 * ((if a01 = 0 then (1 : ℝ) else 0) + (if a02 = 0 then 1 else 0) + (if a12 = 0 then 1 else 0))) * wfn 6
            = (if a01 = 0 then (1 : ℝ) else 0) * (4 * wfn 6) + (if a02 = 0 then (1 : ℝ) else 0) * (4 * wfn 6) +
              (if a12 = 0 then (1 : ℝ) else 0) * (4 * wfn 6) := by ring
          _ = _ := by rw [hf, hf, hf]
      rw [hE3_sum, h1_id, h0_id]
      linarith only [hb01, hb02, hb12]
    have hS3_eq : S3.card + 2 * (a01 + a02 + a12) = 9 + 4 * a123 := by omega
    have h4nn := hwfn_nn 4; have h6nn := hwfn_nn 6
    by_cases hS1 : S3.card ≤ 2
    · apply hclose_empty (hS3_le1_empty hS1)
      left
      have hn1_ge1 : 1 ≤ n1 := by
        have h0' : a123 = 0 := by omega
        have := hn_tri h0'
        omega
      have hn1R : (1 : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast hn1_ge1
      have h1' : 2 * wfn 4 ≤ (2 * (n1 : ℝ)) * wfn 4 := by nlinarith only [hn1R, h4nn]
      have h2' : (0 : ℝ) ≤ (4 * (n0 : ℝ)) * wfn 6 := by positivity
      linarith only [h1', h2', hE_sum_lb]
    · by_cases hS3 : S3.card = 3
      · by_cases h111 : a01 = 1 ∧ a02 = 1 ∧ a12 = 1
        · have hu3s := hH3_u3_sum 2 (hH3_u3_le2 (by omega))
          rw [hS3] at hu3s
          have hn1_3 : n1 = 3 := by simp [n1, h111.1, h111.2.1, h111.2.2]
          have hn0_0 : n0 = 0 := by omega
          rw [hn1_3, hn0_0] at hE_sum_lb
          dsimp only [wfn] at hO3_sum hu3s hE_sum_lb ⊢; norm_num at hO3_sum hu3s hE_sum_lb ⊢
          linarith only [hO3_sum, hu3s, hE_sum_lb, hδ]
        · have hemp : H3 u3 = ∅ := by
            by_cases h123_0 : a123 = 0
            · have hhas2 : a01 = 2 ∨ a02 = 2 ∨ a12 = 2 := by omega
              rcases hhas2 with h2' | h2' | h2'
              · exact hH3_empty_of_disj2 0 1 2 (by decide) (by decide) (by decide) (ha01.trans h2') (ha123.trans h123_0)
              · exact hH3_empty_of_disj2 0 2 1 (by decide) (by decide) (by decide) (ha02.trans h2') (ha123.trans h123_0)
              · exact hH3_empty_of_disj2 1 2 0 (by decide) (by decide) (by decide) (ha12.trans h2') (ha123.trans h123_0)
            · have h123_1 : a123 = 1 := by omega
              have hcases : (a01 = 2 ∧ a02 = 2 ∧ a12 = 1) ∨ (a01 = 2 ∧ a12 = 2 ∧ a02 = 1) ∨ (a02 = 2 ∧ a12 = 2 ∧ a01 = 1) := by omega
              rcases hcases with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
              · exact hH3_empty_of_221 0 1 2 (by decide) (by decide) (by decide) (ha01.trans c1) (ha02.trans c2) (ha12.trans c3) (ha123.trans h123_1)
              · exact hH3_empty_of_221 1 0 2 (by decide) (by decide) (by decide) (by rw [Finset.inter_comm]; exact ha01.trans c1) (ha12.trans c2) (ha02.trans c3) (ha123.trans h123_1)
              · exact hH3_empty_of_221 2 0 1 (by decide) (by decide) (by decide) (by rw [Finset.inter_comm]; exact ha02.trans c1) (by rw [Finset.inter_comm]; exact ha12.trans c2) (ha01.trans c3) (ha123.trans h123_1)
          apply hclose_empty hemp
          left
          have hn1_ge1 : 1 ≤ n1 := by
            have hn1_ne3 : n1 ≠ 3 := mt hn1_eq3.mp h111
            by_cases h0' : a123 = 0
            · have := hn_tri h0'; omega
            · omega
          have hn1R : (1 : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast hn1_ge1
          have h1' : 2 * wfn 4 ≤ (2 * (n1 : ℝ)) * wfn 4 := by nlinarith only [hn1R, h4nn]
          have h2' : (0 : ℝ) ≤ (4 * (n0 : ℝ)) * wfn 6 := by positivity
          linarith only [h1', h2', hE_sum_lb]
      · by_cases hS5 : S3.card = 5
        · by_cases hn1_2 : n1 = 2
          · have hu3s := hH3_u3_sum 2 (hH3_u3_le2 (by omega))
            rw [hS5] at hu3s
            rw [hn1_2] at hE_sum_lb
            have h2' : (0 : ℝ) ≤ (4 * (n0 : ℝ)) * wfn 6 := by positivity
            have hEs : 4 * wfn 4 ≤ ∑ x ∈ E3, wfn (l1Weight x) := by norm_num at hE_sum_lb; linarith only [h2', hE_sum_lb]
            dsimp only [wfn] at hO3_sum hu3s hEs ⊢; norm_num at hO3_sum hu3s hEs ⊢
            linarith only [hO3_sum, hu3s, hEs, hδ]
          · have h123_0 : a123 = 0 := by
              by_contra hne0
              have hn0_0 : n0 = 0 := by
                dsimp only [n0]; simp [show a01 ≠ 0 by omega, show a02 ≠ 0 by omega, show a12 ≠ 0 by omega]
              omega
            have hhas2 : a01 = 2 ∨ a02 = 2 ∨ a12 = 2 := by
              have hn2_1 : n2 = 1 := by omega
              dsimp only [n2] at hn2_1
              by_cases c01 : a01 = 2 <;> by_cases c02 : a02 = 2 <;> by_cases c12 : a12 = 2 <;>
                simp [c01, c02, c12] at hn2_1 ⊢
            have hemp : H3 u3 = ∅ := by
              rcases hhas2 with h2' | h2' | h2'
              · exact hH3_empty_of_disj2 0 1 2 (by decide) (by decide) (by decide) (ha01.trans h2') (ha123.trans h123_0)
              · exact hH3_empty_of_disj2 0 2 1 (by decide) (by decide) (by decide) (ha02.trans h2') (ha123.trans h123_0)
              · exact hH3_empty_of_disj2 1 2 0 (by decide) (by decide) (by decide) (ha12.trans h2') (ha123.trans h123_0)
            apply hclose_empty hemp
            right
            have hn0_2 : n0 = 2 := by omega
            have hn1_0 : n1 = 0 := by omega
            rw [hn1_0, hn0_2] at hE_sum_lb
            norm_num at hE_sum_lb; linarith only [hE_sum_lb]
        · by_cases hS7 : S3.card = 7
          · have hu3s := hH3_u3_sum 8 (hH3_pivot u3)
            rw [hS7] at hu3s
            by_cases h111 : a01 = 1 ∧ a02 = 1 ∧ a12 = 1
            · have hn1_3 : n1 = 3 := by simp [n1, h111.1, h111.2.1, h111.2.2]
              have hn0_0 : n0 = 0 := by omega
              rw [hn1_3, hn0_0] at hE_sum_lb
              dsimp only [wfn] at hO3_sum hu3s hE_sum_lb ⊢; norm_num at hO3_sum hu3s hE_sum_lb ⊢
              linarith only [hO3_sum, hu3s, hE_sum_lb, hδ]
            · have hn1_1 : n1 = 1 := by omega
              have hn0_2 : n0 = 2 := by omega
              rw [hn1_1, hn0_2] at hE_sum_lb
              dsimp only [wfn] at hO3_sum hu3s hE_sum_lb ⊢; norm_num at hO3_sum hu3s hE_sum_lb ⊢
              linarith only [hO3_sum, hu3s, hE_sum_lb, hδ]
          · have hS9 : S3.card = 9 := by omega
            have hu3s := hH3_u3_sum 8 (hH3_pivot u3)
            rw [hS9] at hu3s
            have hn0_3 : n0 = 3 := by omega
            have hn1_0 : n1 = 0 := by omega
            rw [hn1_0, hn0_3] at hE_sum_lb
            dsimp only [wfn] at hO3_sum hu3s hE_sum_lb ⊢; norm_num at hO3_sum hu3s hE_sum_lb ⊢
            linarith only [hO3_sum, hu3s, hE_sum_lb, hδ]
  exact hdispatch o01 o02 o12 o012 rfl rfl rfl rfl ho01_le ho02_le ho12_le
    ho012_le.1 ho012_le.2.1 ho012_le.2.2 htri0 htri1 htri2

end TierACombinatorics


section TierADP

/-! #### 4.5 Pure-`Nat`/`Bool` Computable Odd-Only DP (Pure-Kernel `by decide`) -/

@[inline] def natMin (a b : ℕ) : ℕ := if Nat.ble a b then a else b
@[inline] def natMax (a b : ℕ) : ℕ := if Nat.ble a b then b else a

def dpScale : ℕ := 131072

def pow2 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | _ => 0

def wScaledA : ℕ → ℕ
  | 3 => 32768 | 4 => 16384 | 5 => 8192 | 6 => 4096 | 7 => 2048 | 8 => 1024
  | 9 => 512   | 10 => 256  | 11 => 128 | 12 => 64  | 13 => 32  | 14 => 16
  | 15 => 8    | 16 => 4    | 17 => 2   | 18 => 1   | _ => 0

def wScaledB (s : ℕ) : ℕ := s * wScaledA s

def lfLeDlo (a1 b1 a2 b2 d_num d_den : ℕ) : Bool :=
  Nat.ble a1 a2 && Nat.ble (a1 * d_num + b1 * d_den) (a2 * d_num + b2 * d_den)

def lfPasses (a b d_num d_den : ℕ) : Bool :=
  Nat.ble a dpScale && Nat.ble (a * d_num + b * d_den) (dpScale * d_num)

def countLe : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, w => if Nat.ble x w then countLe xs w + 1 else countLe xs w

def countLeTake : List ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 0
  | [], _, _ => 0
  | x :: xs, k + 1, w => if Nat.ble x w then countLeTake xs k w + 1 else countLeTake xs k w

def listGetD : List ℕ → ℕ → ℕ → ℕ
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, k + 1, d => listGetD xs k d

def oddListGo (n s : ℕ) : ℕ → List ℕ
  | 0 => []
  | fuel + 1 => if Nat.ble s n then s :: oddListGo n (s + 2) fuel else []

def oddList (n : ℕ) : List ℕ := oddListGo n 3 9

def evenListGo (hi j : ℕ) : ℕ → List ℕ
  | 0 => []
  | fuel + 1 => if Nat.ble j hi then j :: evenListGo hi (j + 2) fuel else []

def evenList (hi : ℕ) : List ℕ := evenListGo hi 4 9

def memNat : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: xs, y => if Nat.beq x y then true else memNat xs y

def lookupOdd : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (w, c) :: xs, u => if Nat.beq w u then c else lookupOdd xs u

def sumOddBelow : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (w, c) :: xs, hi => if Nat.ble w hi then c + sumOddBelow xs hi else sumOddBelow xs hi

def buildNOddGo (seq : List ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | w :: ws, acc =>
    let kw := countLe seq w
    let nw :=
      if Nat.beq kw 0 then 0
      else if Nat.ble w 5 then pow2 (kw - 1)
      else
        let sPrev := sumOddBelow acc (w - 4)
        let mw := natMin (1 + sPrev) (pow2 (kw - 1))
        pow2 (kw - 1) * mw
    buildNOddGo seq ws ((w, nw) :: acc)

def buildNOdd (seq : List ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  buildNOddGo seq (oddList n) []

def sumLayersGo : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, _, aa, ab => (aa, ab)
  | sk :: xs, k, kLo, aa, ab =>
    if Nat.ble (kLo + 1) k then
      let numNew := if Nat.beq k 1 then 1 else pow2 (k - 2)
      sumLayersGo xs (k + 1) kLo (aa + numNew * wScaledA sk) (ab + numNew * wScaledB sk)
    else
      sumLayersGo xs (k + 1) kLo aa ab

def aCoeffGen (seq : List ℕ) (n j : ℕ) : ℕ × ℕ :=
  let s1 := listGetD seq 0 0
  let thresh := j + s1
  let kLo := countLe seq thresh
  let (baseA, baseB) :=
    if Nat.ble 1 kLo && Nat.ble thresh n then
      let m35 := countLeTake seq kLo 5
      let availLo := pow2 (kLo - 1) - m35
      (availLo * wScaledA thresh, availLo * wScaledB thresh)
    else (0, 0)
  sumLayersGo seq 1 kLo baseA baseB

def aCoeff333 (seq : List ℕ) (n j : ℕ) : ℕ × ℕ :=
  let thresh := j + 3
  let kLo := natMax 3 (countLe seq thresh)
  let (baseA, baseB) :=
    if Nat.ble thresh n then
      let availLo := pow2 (kLo - 1) - 4
      (availLo * wScaledA thresh, availLo * wScaledB thresh)
    else (0, 0)
  sumLayersGo seq 1 kLo baseA baseB

def sumNonG (nOdd : List (ℕ × ℕ)) (gSet : List ℕ) (s : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | j :: js, acc =>
    if memNat gSet j then sumNonG nOdd gSet s js acc
    else sumNonG nOdd gSet s js (acc + lookupOdd nOdd (s - j))

def cosetEntry (seq : List ℕ) (nOdd : List (ℕ × ℕ)) (s1 : ℕ) (gSet : List ℕ) (s : ℕ) : ℕ × ℕ :=
  let kw := countLe seq s
  if Nat.beq kw 0 then (0, 0)
  else
    let nonG := if Nat.ble (s1 + 4) s then sumNonG nOdd gSet s (evenList (s - s1)) 0 else 0
    let mk := natMin (1 + nonG) (pow2 (kw - 1))
    (mk * wScaledA s, mk * wScaledB s)

def buildCosetTable (seq : List ℕ) (nOdd : List (ℕ × ℕ)) (n s1 : ℕ) (gSet : List ℕ) :
    List (ℕ × ℕ × ℕ) :=
  (oddList n).map fun s =>
    let (a, b) := cosetEntry seq nOdd s1 gSet s
    (s, a, b)

def bestCosetGo (loS : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], ma, mb => (ma, mb)
  | (s, a, b) :: xs, ma, mb =>
    if Nat.ble loS s then bestCosetGo loS xs (natMax ma a) (natMax mb b)
    else bestCosetGo loS xs ma mb

def bestCosetFromTable (tbl : List (ℕ × ℕ × ℕ)) (loS : ℕ) : ℕ × ℕ :=
  bestCosetGo loS tbl 0 0

def suffixMaxList : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: xs =>
    match suffixMaxList xs with
    | [] => [x]
    | m :: ms => natMax x m :: m :: ms

def abelCapSumAux : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | [c], [d] => c * d
  | c :: cs, d :: d' :: ds => c * (d - d') + abelCapSumAux cs (d' :: ds)
  | c :: _, [d] => c * d

def prodSliceGo : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _, acc => acc
  | x :: xs, idx, lo, hi, acc =>
    if Nat.ble lo idx && Nat.ble (idx + 1) hi then
      prodSliceGo xs (idx + 1) lo hi (acc * x)
    else
      prodSliceGo xs (idx + 1) lo hi acc

def anyNatRange (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 => if f lo then true else anyNatRange f (lo + 1) fuel

def findNatRange (f : ℕ → Bool) (lo : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 => if f lo then some lo else findNatRange f (lo + 1) fuel

def schurKills (seq : List ℕ) (Dmax : ℕ → ℕ) (s1 W0 k t kw0 : ℕ) : Bool :=
  let R := seq.length
  let loR := natMax (natMax k kw0) 3
  if Nat.ble loR R then
    anyNatRange (fun r =>
      let pRest := prodSliceGo seq 0 (t + 1) r 1
      Nat.ble ((s1 * W0 - 1) ^ t * pRest) (Dmax r * s1 ^ (t - 1))) loR (R - loR + 1)
  else false

def schurCapK (seq : List ℕ) (Dmax : ℕ → ℕ) (s1 W0 k kw0 : ℕ) : ℕ :=
  let qMax :=
    if Nat.ble 2 k then
      match findNatRange (fun t => schurKills seq Dmax s1 W0 k t kw0) 1 (k - 1) with
      | some t => pow2 (t - 1) - 1
      | none => pow2 (k - 1) - 1
    else pow2 (k - 1) - 1
  natMin (pow2 (k - 1) - 1) (pow2 (k - 2) + qMax)

def sumTail333 (tbl : List (ℕ × ℕ × ℕ)) : List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, ta, tb => (ta, tb)
  | sk :: xs, k, ta, tb =>
    if Nat.ble 4 k then
      let numNew := pow2 (k - 2)
      let (ba, bb) := bestCosetFromTable tbl sk
      sumTail333 tbl xs (k + 1) (ta + numNew * ba) (tb + numNew * bb)
    else
      sumTail333 tbl xs (k + 1) ta tb

def checkSeq333 (n : ℕ) (seq : List ℕ) (d_num d_den : ℕ) : Bool :=
  let R := seq.length
  if Nat.beq R 3 then
    lfPasses (5 * 16384) (7 * 32768) d_num d_den
  else if Nat.ble (listGetD seq 3 0) 9 then
    false
  else
    let nOdd := buildNOdd seq n
    let gSet := (evenList (n - 3)).filter fun j =>
      let (aa, ab) := aCoeff333 seq n j
      lfLeDlo aa ab (wScaledA j) (wScaledB j) d_num d_den
    let tbl := buildCosetTable seq nOdd n 3 gSet
    let addE3 := fun (ta tb j cap : ℕ) =>
      if memNat gSet j then
        let (aa, ab) := aCoeff333 seq n j
        (ta + cap * aa, tb + cap * ab)
      else (ta, tb)
    let (e1a, e1b) := addE3 (5 * 16384) (7 * 32768) 4 3
    let (e2a, e2b) := addE3 e1a e1b 6 12
    let (e3a, e3b) := addE3 e2a e2b 8 12
    let (totA, totB) := sumTail333 tbl seq 1 e3a e3b
    lfPasses totA totB d_num d_den

def schurCollect (seq : List ℕ) (Dmax : ℕ → ℕ) (s1 W0 kw0 : ℕ)
    (tbl : List (ℕ × ℕ × ℕ)) : List ℕ → List (ℕ × ℕ) → ℕ →
    ℕ × ℕ × List ℕ × List ℕ × List ℕ
  | sk :: xs', (la, lb) :: vs', k =>
    let numNew := pow2 (k - 2)
    let forcedS := natMax sk (W0 + 2)
    let (ha, hb) := bestCosetFromTable tbl forcedS
    let cap := schurCapK seq Dmax s1 W0 k kw0
    let (ra, rb, caps, das, dbs) := schurCollect seq Dmax s1 W0 kw0 tbl xs' vs' (k + 1)
    (numNew * ha + ra, numNew * hb + rb, cap :: caps, (la - ha) :: das, (lb - hb) :: dbs)
  | _, _, _ => (0, 0, [], [], [])

def checkSeqSchurW0 (seq : List ℕ) (Dmax : ℕ → ℕ) (d_num d_den s1 : ℕ)
    (tbl : List (ℕ × ℕ × ℕ)) (vLo : List (ℕ × ℕ)) (W0 : ℕ) : Bool :=
  let kw0 := countLe seq W0
  match seq, vLo with
  | _ :: xs, (v1a, v1b) :: vs =>
    let (hiA, hiB, caps, dAs, dBs) := schurCollect seq Dmax s1 W0 kw0 tbl xs vs 2
    let totA := v1a + hiA + abelCapSumAux caps (suffixMaxList dAs)
    let totB := v1b + hiB + abelCapSumAux caps (suffixMaxList dBs)
    lfPasses totA totB d_num d_den
  | _, _ => false

def sumBaseGen : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, ta, tb => (ta, tb)
  | (ba, bb) :: xs, k, ta, tb =>
    let numNew := if Nat.beq k 1 then 1 else pow2 (k - 2)
    sumBaseGen xs (k + 1) (ta + numNew * ba) (tb + numNew * bb)

def trySchurW0 (n : ℕ) (seq : List ℕ) (Dmax : ℕ → ℕ) (d_num d_den s1 : ℕ)
    (tbl : List (ℕ × ℕ × ℕ)) (vLo : List (ℕ × ℕ)) (W0 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if Nat.ble (W0 + 1) n then
      if checkSeqSchurW0 seq Dmax d_num d_den s1 tbl vLo W0 then true
      else trySchurW0 n seq Dmax d_num d_den s1 tbl vLo (W0 + 2) fuel
    else false

def checkSeqGen (n : ℕ) (seq : List ℕ) (Dmax : ℕ → ℕ) (d_num d_den : ℕ) : Bool :=
  let s1 := listGetD seq 0 0
  let nOdd := buildNOdd seq n
  let gSet := (evenList (n - s1)).filter fun j =>
    let (aa, ab) := aCoeffGen seq n j
    lfLeDlo aa ab (wScaledA j) (wScaledB j) d_num d_den
  let tbl := buildCosetTable seq nOdd n s1 gSet
  let vLo := seq.map fun sk => bestCosetFromTable tbl sk
  let (baseA, baseB) := sumBaseGen vLo 1 0 0
  if lfPasses baseA baseB d_num d_den then
    true
  else if Nat.ble seq.length 1 then
    false
  else
    trySchurW0 n seq Dmax d_num d_den s1 tbl vLo s1 9

def checkSeq (n : ℕ) (seq : List ℕ) (Dmax : ℕ → ℕ) (d_num d_den : ℕ) : Bool :=
  match seq with
  | [] => true
  | 3 :: 3 :: 3 :: _ => checkSeq333 n seq d_num d_den
  | _ => checkSeqGen n seq Dmax d_num d_den

def allOddFrom (n s : ℕ) (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if Nat.ble s n then
      if f s then allOddFrom n (s + 2) f fuel else false
    else true

def checkOddDPAux (n : ℕ) (Dmax : ℕ → ℕ) (d_num d_den : ℕ)
    (seq : List ℕ) (r prodSoFar start : ℕ) : ℕ → Bool
  | 0 => checkSeq n seq Dmax d_num d_den
  | rem + 1 =>
    if checkSeq n seq Dmax d_num d_den then
      let nr := r + 1
      allOddFrom n start (fun s =>
        let np := prodSoFar * s
        if Nat.ble 3 nr && Nat.ble np (Dmax nr) then true
        else checkOddDPAux n Dmax d_num d_den (seq ++ [s]) nr np s rem) 9
    else false

def checkOddDP (n maxR : ℕ) (Dmax : ℕ → ℕ) (d_num d_den : ℕ) : Bool :=
  checkOddDPAux n Dmax d_num d_den [] 0 1 3 maxR

/-! #### 4.6 Basic Helper Specifications -/

theorem ble_iff (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]
theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]

theorem natMin_eq (a b : ℕ) : natMin a b = min a b := by
  unfold natMin
  cases h : Nat.ble a b
  · have hlt : b < a := by have := (ble_iff a b).not.mp (by simp [h]); omega
    simp [Nat.min_eq_right (le_of_lt hlt)]
  · have hle : a ≤ b := (ble_iff a b).mp h
    simp [Nat.min_eq_left hle]

theorem natMax_eq (a b : ℕ) : natMax a b = max a b := by
  unfold natMax
  cases h : Nat.ble a b
  · have hlt : b < a := by have := (ble_iff a b).not.mp (by simp [h]); omega
    simp [Nat.max_eq_left (le_of_lt hlt)]
  · have hle : a ≤ b := (ble_iff a b).mp h
    simp [Nat.max_eq_right hle]

theorem pow2_eq {k : ℕ} (hk : k ≤ 8) : pow2 k = 2 ^ k := by
  interval_cases k <;> decide

theorem wScaled_eq {s : ℕ} (hs3 : 3 ≤ s) (hs18 : s ≤ 18) (δ : ℝ) :
    ((wScaledA s : ℝ) * δ + (wScaledB s : ℝ)) / (dpScale : ℝ) =
      2 * ((δ + (s : ℝ)) / (2 : ℝ) ^ s) := by
  interval_cases s <;> simp [wScaledA, wScaledB, dpScale] <;> ring

theorem wScaled_anti {s₁ s₂ : ℕ} (h3 : 3 ≤ s₁) (hle : s₁ ≤ s₂) (h18 : s₂ ≤ 18) :
    wScaledA s₂ ≤ wScaledA s₁ ∧ wScaledB s₂ ≤ wScaledB s₁ := by
  have hs1 : s₁ ≤ 18 := by omega
  interval_cases s₁ <;> interval_cases s₂ <;> first | omega | decide

theorem lfLeDlo_sound {a1 b1 a2 b2 d_num d_den : ℕ} {δ : ℝ}
    (hden : 0 < d_den) (hδ : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    (hchk : lfLeDlo a1 b1 a2 b2 d_num d_den = true) :
    (a1 : ℝ) * δ + (b1 : ℝ) ≤ (a2 : ℝ) * δ + (b2 : ℝ) := by
  unfold lfLeDlo at hchk
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hchk
  have h1 : (a1 : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast hchk.1
  have h2 : (a1 : ℝ) * (d_num : ℝ) + (b1 : ℝ) * (d_den : ℝ) ≤
      (a2 : ℝ) * (d_num : ℝ) + (b2 : ℝ) * (d_den : ℝ) := by exact_mod_cast hchk.2
  have hdenR : (0 : ℝ) < (d_den : ℝ) := Nat.cast_pos.mpr hden
  have hmul : (d_num : ℝ) ≤ δ * (d_den : ℝ) := (div_le_iff₀ hdenR).mp hδ
  have hstep : ((a2 : ℝ) - (a1 : ℝ)) * (d_num : ℝ) ≤ ((a2 : ℝ) - (a1 : ℝ)) * (δ * (d_den : ℝ)) :=
    mul_le_mul_of_nonneg_left hmul (by linarith)
  nlinarith

theorem lfPasses_sound {a b d_num d_den : ℕ} {δ : ℝ}
    (hden : 0 < d_den) (hδ : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    (hchk : lfPasses a b d_num d_den = true) :
    ((a : ℝ) * δ + (b : ℝ)) / (dpScale : ℝ) ≤ δ := by
  have hle : lfLeDlo a b dpScale 0 d_num d_den = true := by
    unfold lfPasses at hchk; unfold lfLeDlo; simpa using hchk
  have h := lfLeDlo_sound hden hδ hle
  rw [div_le_iff₀ (by norm_num [dpScale] : (0 : ℝ) < (dpScale : ℝ))]
  simp only [Nat.cast_zero, add_zero] at h
  linarith

theorem memNat_iff (l : List ℕ) (y : ℕ) : memNat l y = true ↔ y ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons x xs ih =>
    unfold memNat
    cases h : Nat.beq x y
    · have hne : y ≠ x := fun heq => by
        have := (beq_iff x y).mpr heq.symm; rw [h] at this; cases this
      simp [ih, hne]
    · have heq : x = y := (beq_iff x y).mp h
      subst heq; simp

theorem listGetD_eq_getElem {l : List ℕ} {i d : ℕ} (hi : i < l.length) :
    listGetD l i d = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [listGetD, List.getElem_cons_succ]
      exact ih (by simpa using hi)

theorem listGetD_ofFn {R : ℕ} (f : Fin R → ℕ) {i d : ℕ} (hi : i < R) :
    listGetD (List.ofFn f) i d = f ⟨i, hi⟩ := by
  rw [listGetD_eq_getElem (by simp [hi]), List.getElem_ofFn]

theorem countLe_eq_countP (l : List ℕ) (w : ℕ) :
    countLe l w = l.countP (fun x => Nat.ble x w) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [countLe, List.countP_cons, ih]
    cases Nat.ble x w <;> simp

theorem countLe_ofFn {R : ℕ} (f : Fin R → ℕ) (w : ℕ) :
    countLe (List.ofFn f) w = (Finset.univ.filter fun a : Fin R => f a ≤ w).card := by
  induction R with
  | zero => simp [countLe]
  | succ R ih =>
    rw [List.ofFn_succ, countLe]
    have hcard : (Finset.univ.filter fun a : Fin (R + 1) => f a ≤ w).card =
        (if f 0 ≤ w then 1 else 0) +
        (Finset.univ.filter fun a : Fin R => f a.succ ≤ w).card := by
      let S := Finset.univ.filter fun a : Fin (R + 1) => f a ≤ w
      let S' := Finset.univ.filter fun a : Fin R => f a.succ ≤ w
      have hbij : (S.erase 0).card = S'.card := by
        refine Finset.card_bij (fun a ha => a.pred (Finset.mem_erase.mp ha).1) ?_ ?_ ?_
        · intro a ha
          have ha0 := (Finset.mem_erase.mp ha).1
          have haf := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simpa [Fin.succ_pred] using haf⟩
        · intro a ha b hb heq
          have ha0 := (Finset.mem_erase.mp ha).1
          have hb0 := (Finset.mem_erase.mp hb).1
          have := congrArg Fin.succ heq
          simpa [Fin.succ_pred, ha0, hb0] using this
        · intro b hb
          refine ⟨b.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero b,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩⟩, by simp⟩
      change S.card = (if f 0 ≤ w then 1 else 0) + S'.card
      by_cases h0 : f 0 ≤ w
      · have hmem : (0 : Fin (R + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        have hc := Finset.card_erase_add_one hmem
        simp [h0]; omega
      · have hnot : (0 : Fin (R + 1)) ∉ S := fun hm => h0 (Finset.mem_filter.mp hm).2
        rw [Finset.erase_eq_of_notMem hnot] at hbij
        simp [h0, hbij]
    rw [ih (fun a => f a.succ), hcard]
    cases hb : Nat.ble (f 0) w
    · have hnot : ¬ f 0 ≤ w := (ble_iff (f 0) w).not.mp (by simp [hb])
      simp [hnot]
    · have hle : f 0 ≤ w := (ble_iff (f 0) w).mp hb
      simp [hle]; omega

theorem countLeTake_eq_countLe_take (l : List ℕ) (k w : ℕ) :
    countLeTake l k w = countLe (l.take k) w := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [countLeTake, List.take_succ_cons, countLe, ih]

theorem countLeTake_ofFn {R : ℕ} (f : Fin R → ℕ) {k : ℕ} (hk : k ≤ R) (w : ℕ) :
    countLeTake (List.ofFn f) k w =
      (Finset.univ.filter fun a : Fin k => f ⟨a.1, by omega⟩ ≤ w).card := by
  rw [countLeTake_eq_countLe_take]
  have htake : (List.ofFn f).take k = List.ofFn (fun a : Fin k => f ⟨a.1, by omega⟩) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hk]
    · intro i h1 h2; simp
  rw [htake, countLe_ofFn]

theorem oddListGo_spec (n s fuel : ℕ) :
    (∀ x ∈ oddListGo n s fuel, s ≤ x ∧ x ≤ n ∧ x % 2 = s % 2) ∧
    (oddListGo n s fuel).Nodup ∧
    (∀ x, s ≤ x → x ≤ n → x % 2 = s % 2 → x < s + 2 * fuel → x ∈ oddListGo n s fuel) := by
  induction fuel generalizing s with
  | zero =>
    refine ⟨by simp [oddListGo], by simp [oddListGo], fun x h1 _ _ hlt => by omega⟩
  | succ fuel ih =>
    unfold oddListGo
    cases hb : Nat.ble s n
    · have hgt : n < s := by have := (ble_iff s n).not.mp (by simp [hb]); omega
      exact ⟨by simp, by simp, fun x h1 h2 _ _ => by omega⟩
    · have hle : s ≤ n := (ble_iff s n).mp hb
      simp only [↓reduceIte]
      have ⟨hmem, hnd, hcomp⟩ := ih (s + 2)
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨le_rfl, hle, rfl⟩
        · obtain ⟨a, b, c⟩ := hmem x hx'
          exact ⟨by omega, b, by omega⟩
      · rw [List.nodup_cons]
        refine ⟨fun hself => ?_, hnd⟩
        have := (hmem s hself).1; omega
      · intro x h1 h2 h3 hlt
        simp only [List.mem_cons]
        by_cases heq : x = s
        · exact Or.inl heq
        · exact Or.inr (hcomp x (by omega) h2 (by omega) (by omega))

theorem mem_oddList {n : ℕ} (hn : n ≤ 18) (x : ℕ) :
    x ∈ oddList n ↔ Odd x ∧ 3 ≤ x ∧ x ≤ n := by
  have ⟨hmem, _, hcomp⟩ := oddListGo_spec n 3 9
  constructor
  · intro hx
    obtain ⟨h1, h2, h3⟩ := hmem x hx
    exact ⟨Nat.odd_iff.mpr h3, h1, h2⟩
  · rintro ⟨hodd, h1, h2⟩
    exact hcomp x h1 h2 (Nat.odd_iff.mp hodd) (by omega)

theorem nodup_oddList (n : ℕ) : (oddList n).Nodup := (oddListGo_spec n 3 9).2.1

theorem evenListGo_spec (hi j fuel : ℕ) :
    (∀ x ∈ evenListGo hi j fuel, j ≤ x ∧ x ≤ hi ∧ x % 2 = j % 2) ∧
    (evenListGo hi j fuel).Nodup ∧
    (∀ x, j ≤ x → x ≤ hi → x % 2 = j % 2 → x < j + 2 * fuel → x ∈ evenListGo hi j fuel) := by
  induction fuel generalizing j with
  | zero =>
    refine ⟨by simp [evenListGo], by simp [evenListGo], fun x h1 _ _ hlt => by omega⟩
  | succ fuel ih =>
    unfold evenListGo
    cases hb : Nat.ble j hi
    · have hgt : hi < j := by have := (ble_iff j hi).not.mp (by simp [hb]); omega
      exact ⟨by simp, by simp, fun x h1 h2 _ _ => by omega⟩
    · have hle : j ≤ hi := (ble_iff j hi).mp hb
      simp only [↓reduceIte]
      have ⟨hmem, hnd, hcomp⟩ := ih (j + 2)
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ⟨le_rfl, hle, rfl⟩
        · obtain ⟨a, b, c⟩ := hmem x hx'
          exact ⟨by omega, b, by omega⟩
      · rw [List.nodup_cons]
        refine ⟨fun hself => ?_, hnd⟩
        have := (hmem j hself).1; omega
      · intro x h1 h2 h3 hlt
        simp only [List.mem_cons]
        by_cases heq : x = j
        · exact Or.inl heq
        · exact Or.inr (hcomp x (by omega) h2 (by omega) (by omega))

theorem mem_evenList {hi : ℕ} (hhi : hi ≤ 18) (j : ℕ) :
    j ∈ evenList hi ↔ Even j ∧ 4 ≤ j ∧ j ≤ hi := by
  have ⟨hmem, _, hcomp⟩ := evenListGo_spec hi 4 9
  constructor
  · intro hj
    obtain ⟨h1, h2, h3⟩ := hmem j hj
    exact ⟨Nat.even_iff.mpr h3, h1, h2⟩
  · rintro ⟨hev, h1, h2⟩
    exact hcomp j h1 h2 (Nat.even_iff.mp hev) (by omega)

theorem nodup_evenList (hi : ℕ) : (evenList hi).Nodup := (evenListGo_spec hi 4 9).2.1

theorem lookupOdd_spec {acc : List (ℕ × ℕ)} (hnd : (acc.map Prod.fst).Nodup)
    {w c : ℕ} (hmem : (w, c) ∈ acc) : lookupOdd acc w = c := by
  induction acc with
  | nil => simp at hmem
  | cons p xs ih =>
    rcases p with ⟨w', c'⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hmem
    unfold lookupOdd
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · simp
    · have hne : w' ≠ w := by
        intro heq; subst heq
        exact hnd.1 (List.mem_map.mpr ⟨(w', c), hmem', rfl⟩)
      cases hb : Nat.beq w' w
      · exact ih hnd.2 hmem'
      · exact absurd ((beq_iff w' w).mp hb) hne

theorem sumOddBelow_ge_sum {acc : List (ℕ × ℕ)} (hnd : (acc.map Prod.fst).Nodup)
    (f : ℕ → ℕ) (hf : ∀ p ∈ acc, f p.1 ≤ p.2) (hi : ℕ) :
    ∑ w ∈ (acc.map Prod.fst).toFinset.filter (· ≤ hi), f w ≤ sumOddBelow acc hi := by
  induction acc with
  | nil => simp [sumOddBelow]
  | cons p xs ih =>
    rcases p with ⟨w, c⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hwf : f w ≤ c := hf (w, c) (List.mem_cons_self ..)
    have hih := ih hnd.2 (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    have hnot : w ∉ (xs.map Prod.fst).toFinset := by simpa using hnd.1
    simp only [List.map_cons, List.toFinset_cons, Finset.filter_insert]
    unfold sumOddBelow
    cases hb : Nat.ble w hi
    · have hnotle : ¬ w ≤ hi := (ble_iff w hi).not.mp (by simp [hb])
      simp [hnotle]; exact hih
    · have hle : w ≤ hi := (ble_iff w hi).mp hb
      simp only [hle, ↓reduceIte]
      rw [Finset.sum_insert (fun hm => hnot (Finset.mem_filter.mp hm).1)]
      omega

theorem sumNonG_eq_add (nOdd : List (ℕ × ℕ)) (gSet : List ℕ) (s : ℕ) (js : List ℕ) (acc : ℕ) :
    sumNonG nOdd gSet s js acc = acc + sumNonG nOdd gSet s js 0 := by
  induction js generalizing acc with
  | nil => simp [sumNonG]
  | cons j js ih =>
    unfold sumNonG
    cases memNat gSet j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc + lookupOdd nOdd (s - j)), ih (0 + lookupOdd nOdd (s - j))]
      omega
    · simp only [↓reduceIte]
      exact ih acc

theorem sumNonG_ge_sum (nOdd : List (ℕ × ℕ)) (gSet : List ℕ) (s : ℕ)
    {js : List ℕ} (hnd : js.Nodup) (f : ℕ → ℕ)
    (hf : ∀ j ∈ js, memNat gSet j = false → f j ≤ lookupOdd nOdd (s - j)) :
    ∑ j ∈ js.toFinset.filter (fun j => memNat gSet j = false), f j ≤
      sumNonG nOdd gSet s js 0 := by
  induction js with
  | nil => simp [sumNonG]
  | cons j js ih =>
    rw [List.nodup_cons] at hnd
    have hih := ih hnd.2 (fun x hx hng => hf x (List.mem_cons_of_mem _ hx) hng)
    simp only [List.toFinset_cons, Finset.filter_insert]
    unfold sumNonG
    cases hg : memNat gSet j
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [sumNonG_eq_add, Finset.sum_insert (fun hm => hnd.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1))]
      have hfj := hf j (List.mem_cons_self ..) hg
      omega
    · simp only [↓reduceIte, Bool.true_eq_false]
      exact hih

theorem bestCosetGo_le_init (loS : ℕ) (tbl : List (ℕ × ℕ × ℕ)) (ma mb : ℕ) :
    ma ≤ (bestCosetGo loS tbl ma mb).1 ∧ mb ≤ (bestCosetGo loS tbl ma mb).2 := by
  induction tbl generalizing ma mb with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons e xs ih =>
    rcases e with ⟨s, a, b⟩
    unfold bestCosetGo
    cases Nat.ble loS s
    · exact ih ma mb
    · simp only [↓reduceIte, natMax_eq]
      have ⟨h1, h2⟩ := ih (max ma a) (max mb b)
      exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_left _ _) h2⟩

theorem bestCosetGo_mem_le (loS : ℕ) (tbl : List (ℕ × ℕ × ℕ)) (ma mb : ℕ)
    {s a b : ℕ} (hmem : (s, a, b) ∈ tbl) (hlo : loS ≤ s) :
    a ≤ (bestCosetGo loS tbl ma mb).1 ∧ b ≤ (bestCosetGo loS tbl ma mb).2 := by
  induction tbl generalizing ma mb with
  | nil => simp at hmem
  | cons e xs ih =>
    rcases e with ⟨s', a', b'⟩
    simp only [List.mem_cons] at hmem
    unfold bestCosetGo
    rcases hmem with heq | hmem'
    · rcases heq with ⟨rfl, rfl, rfl⟩
      have hb : Nat.ble loS s = true := (ble_iff loS s).mpr hlo
      rw [hb]; simp only [↓reduceIte, natMax_eq]
      have ⟨h1, h2⟩ := bestCosetGo_le_init loS xs (max ma a) (max mb b)
      exact ⟨le_trans (le_max_right _ _) h1, le_trans (le_max_right _ _) h2⟩
    · cases Nat.ble loS s'
      · exact ih ma mb hmem'
      · exact ih (natMax ma a') (natMax mb b') hmem'

theorem bestCosetGo_mono_init (loS : ℕ) (tbl : List (ℕ × ℕ × ℕ))
    {ma₁ mb₁ ma₂ mb₂ : ℕ} (ha : ma₁ ≤ ma₂) (hb : mb₁ ≤ mb₂) :
    (bestCosetGo loS tbl ma₁ mb₁).1 ≤ (bestCosetGo loS tbl ma₂ mb₂).1 ∧
    (bestCosetGo loS tbl ma₁ mb₁).2 ≤ (bestCosetGo loS tbl ma₂ mb₂).2 := by
  induction tbl generalizing ma₁ mb₁ ma₂ mb₂ with
  | nil => exact ⟨ha, hb⟩
  | cons e xs ih =>
    rcases e with ⟨s, a, b⟩
    unfold bestCosetGo
    cases Nat.ble loS s
    · exact ih ha hb
    · refine ih ?_ ?_
      · rw [natMax_eq, natMax_eq]; exact max_le_max_right a ha
      · rw [natMax_eq, natMax_eq]; exact max_le_max_right b hb

theorem bestCosetFromTable_anti (tbl : List (ℕ × ℕ × ℕ)) {lo₁ lo₂ : ℕ} (hle : lo₁ ≤ lo₂) :
    (bestCosetFromTable tbl lo₂).1 ≤ (bestCosetFromTable tbl lo₁).1 ∧
    (bestCosetFromTable tbl lo₂).2 ≤ (bestCosetFromTable tbl lo₁).2 := by
  suffices ∀ (ma₁ mb₁ ma₂ mb₂ : ℕ), ma₂ ≤ ma₁ → mb₂ ≤ mb₁ →
      (bestCosetGo lo₂ tbl ma₂ mb₂).1 ≤ (bestCosetGo lo₁ tbl ma₁ mb₁).1 ∧
      (bestCosetGo lo₂ tbl ma₂ mb₂).2 ≤ (bestCosetGo lo₁ tbl ma₁ mb₁).2 by
    exact this 0 0 0 0 le_rfl le_rfl
  induction tbl with
  | nil => intro ma₁ mb₁ ma₂ mb₂ ha hb; exact ⟨ha, hb⟩
  | cons e xs ih =>
    intro ma₁ mb₁ ma₂ mb₂ ha hb
    rcases e with ⟨s, a, b⟩
    unfold bestCosetGo
    cases h2 : Nat.ble lo₂ s
    · cases h1 : Nat.ble lo₁ s
      · exact ih ma₁ mb₁ ma₂ mb₂ ha hb
      · refine ih (natMax ma₁ a) (natMax mb₁ b) ma₂ mb₂ ?_ ?_
        · rw [natMax_eq]; exact le_trans ha (le_max_left _ _)
        · rw [natMax_eq]; exact le_trans hb (le_max_left _ _)
    · have h2le : lo₂ ≤ s := (ble_iff lo₂ s).mp h2
      have h1 : Nat.ble lo₁ s = true := (ble_iff lo₁ s).mpr (le_trans hle h2le)
      rw [h1]; simp only [↓reduceIte]
      refine ih (natMax ma₁ a) (natMax mb₁ b) (natMax ma₂ a) (natMax mb₂ b) ?_ ?_
      · rw [natMax_eq, natMax_eq]; exact max_le_max_right a ha
      · rw [natMax_eq, natMax_eq]; exact max_le_max_right b hb

/-- Antitone property for `suffixMaxList` (pure structural induction, zero `Fin`!). -/
def isAntitoneList : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => b ≤ a ∧ isAntitoneList (b :: xs)

theorem suffixMaxList_length (l : List ℕ) : (suffixMaxList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases hsm : suffixMaxList (y :: ys) with
      | nil => rw [hsm] at ih; simp at ih
      | cons m ms =>
        have hEq : suffixMaxList (x :: y :: ys) = natMax x m :: m :: ms := by
          simp [suffixMaxList, hsm]
        rw [hEq, List.length_cons, ← hsm, ih]; rfl

theorem suffixMaxList_props (l : List ℕ) :
    (suffixMaxList l).length = l.length ∧
    isAntitoneList (suffixMaxList l) ∧
    (∀ i (hi : i < l.length), l[i] ≤ (suffixMaxList l)[i]'(by rw [suffixMaxList_length]; exact hi)) := by
  induction l with
  | nil => exact ⟨rfl, trivial, fun _ hi => by simp at hi⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨rfl, trivial, fun i hi => ?_⟩
      simp at hi; subst hi; exact le_rfl
    | cons y ys =>
      obtain ⟨hlen, hanti, hpt⟩ := ih
      have hne : suffixMaxList (y :: ys) ≠ [] := by
        intro h0; rw [h0] at hlen; simp at hlen
      cases hsm : suffixMaxList (y :: ys) with
      | nil => exact absurd hsm hne
      | cons m ms =>
        have hanti' : isAntitoneList (m :: ms) := hsm ▸ hanti
        have hEq : suffixMaxList (x :: y :: ys) = natMax x m :: m :: ms := by
          simp [suffixMaxList, hsm]
        refine ⟨suffixMaxList_length (x :: y :: ys), ?_, ?_⟩
        · rw [hEq]; exact ⟨by rw [natMax_eq]; exact le_max_right x m, hanti'⟩
        · intro i hi
          cases i with
          | zero =>
            simp only [hEq, List.getElem_cons_zero, natMax_eq]
            exact le_max_left x m
          | succ k =>
            have hk : k < (y :: ys).length := by simpa using hi
            have hk' := hpt k hk
            simp only [hEq, List.getElem_cons_succ]
            simpa [hsm] using hk'

/-- **Exact 10-Line Abel Summation with Prefix Caps (`abel_sum_cap`):**
For any running prefix sum `S` and lists `P, cap, suf` of equal length with `suf` antitone
and `∀ i, S + (P.take (i+1)).sum ≤ cap[i]`,
`S * suf.headD 0 + (List.zipWith (· * ·) P suf).sum ≤ abelCapSumAux cap suf`. -/
theorem abel_sum_cap_aux : ∀ (P cap suf : List ℕ) (S : ℕ),
    P.length = cap.length → suf.length = cap.length →
    isAntitoneList suf →
    (∀ i (hi : i < cap.length), S + (P.take (i + 1)).sum ≤ cap[i]) →
    S * suf.headD 0 + (List.zipWith (· * ·) P suf).sum ≤ abelCapSumAux cap suf
  | [], [], [], _, _, _, _, _ => by simp [abelCapSumAux]
  | [p], [c], [d], S, _, _, _, hcap => by
    have h0 := hcap 0 (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
      List.getElem_cons_zero] at h0
    simp only [List.headD_cons, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
      List.sum_nil, add_zero, abelCapSumAux]
    calc S * d + p * d = (S + p) * d := by ring
      _ ≤ c * d := Nat.mul_le_mul_right d h0
  | p :: p' :: ps, c :: c' :: cs, d :: d' :: ds, S, hPc, hsc, hanti, hcap => by
    have hd_le : d' ≤ d := hanti.1
    have h0 := hcap 0 (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
      List.getElem_cons_zero] at h0
    have hih := abel_sum_cap_aux (p' :: ps) (c' :: cs) (d' :: ds) (S + p)
      (by simpa using hPc) (by simpa using hsc) hanti.2 (fun i hi => by
        have hi' := hcap (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ] at hi' ⊢
        omega)
    simp only [List.headD_cons, List.zipWith_cons_cons, List.sum_cons, abelCapSumAux] at hih ⊢
    have hdecomp : (S + p) * d = (S + p) * (d - d') + (S + p) * d' := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hd_le]
    have hmul : (S + p) * (d - d') ≤ c * (d - d') := Nat.mul_le_mul_right _ h0
    have hsp : S * d + p * d = (S + p) * d := by ring
    omega
  | [], _ :: _, _, _, hPc, _, _, _ => by simp at hPc
  | _ :: _, [], _, _, hPc, _, _, _ => by simp at hPc
  | [_], _ :: _ :: _, _, _, hPc, _, _, _ => by simp at hPc
  | _ :: _ :: _, [_], _, _, hPc, _, _, _ => by simp at hPc
  | [_], [_], [], _, _, hsc, _, _ => by simp at hsc
  | [_], [_], _ :: _ :: _, _, _, hsc, _, _ => by simp at hsc
  | _ :: _ :: _, _ :: _ :: _, [], _, _, hsc, _, _ => by simp at hsc
  | _ :: _ :: _, _ :: _ :: _, [_], _, _, hsc, _, _ => by simp at hsc

theorem abel_sum_cap (P cap Δ : List ℕ)
    (hPc : P.length = cap.length) (hDc : Δ.length = cap.length)
    (hcap : ∀ i (hi : i < cap.length), (P.take (i + 1)).sum ≤ cap[i]) :
    (List.zipWith (· * ·) P Δ).sum ≤ abelCapSumAux cap (suffixMaxList Δ) := by
  obtain ⟨hlen, hanti, hpt⟩ := suffixMaxList_props Δ
  have h1 := abel_sum_cap_aux P cap (suffixMaxList Δ) 0 hPc (hlen.trans hDc) hanti
    (fun i hi => by simpa using hcap i hi)
  simp only [zero_mul, zero_add] at h1
  have hzip_le : ∀ (A B C : List ℕ) (_hAB : A.length = B.length) (hBC : B.length = C.length),
      (∀ i (hi : i < B.length), B[i] ≤ C[i]'(by omega)) →
      (List.zipWith (· * ·) A B).sum ≤ (List.zipWith (· * ·) A C).sum := by
    intro A; induction A with
    | nil => intro B C _ _ _; simp
    | cons a as ih =>
      intro B C hAB hBC hle
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases C with
        | nil => simp at hBC
        | cons c cs =>
          simp only [List.zipWith_cons_cons, List.sum_cons]
          have h0 : b ≤ c := hle 0 (by simp)
          have hrest := ih bs cs (by simpa using hAB) (by simpa using hBC)
            (fun i hi => hle (i + 1) (by simp only [List.length_cons] at hi ⊢; omega))
          have hm : a * b ≤ a * c := Nat.mul_le_mul_left a h0
          omega
  exact le_trans (hzip_le P Δ (suffixMaxList Δ) (hPc.trans hDc.symm) hlen.symm hpt) h1

theorem anyNatRange_spec (f : ℕ → Bool) (lo fuel : ℕ)
    (h : anyNatRange f lo fuel = true) :
    ∃ r, lo ≤ r ∧ r < lo + fuel ∧ f r = true := by
  induction fuel generalizing lo with
  | zero => simp [anyNatRange] at h
  | succ fuel ih =>
    unfold anyNatRange at h
    cases hf : f lo
    · simp [hf] at h
      obtain ⟨r, h1, h2, h3⟩ := ih (lo + 1) h
      exact ⟨r, by omega, by omega, h3⟩
    · exact ⟨lo, le_rfl, by omega, hf⟩

theorem findNatRange_spec (f : ℕ → Bool) (lo fuel t : ℕ)
    (h : findNatRange f lo fuel = some t) :
    lo ≤ t ∧ t < lo + fuel ∧ f t = true := by
  induction fuel generalizing lo with
  | zero => simp [findNatRange] at h
  | succ fuel ih =>
    unfold findNatRange at h
    cases hf : f lo
    · simp [hf] at h
      obtain ⟨h1, h2, h3⟩ := ih (lo + 1) h
      exact ⟨by omega, by omega, h3⟩
    · simp [hf] at h; subst h
      exact ⟨le_rfl, by omega, hf⟩

theorem trySchurW0_spec (n : ℕ) (seq : List ℕ) (Dmax : ℕ → ℕ) (d_num d_den s1 : ℕ)
    (tbl : List (ℕ × ℕ × ℕ)) (vLo : List (ℕ × ℕ)) (W0 fuel : ℕ)
    (hodd : Odd W0)
    (h : trySchurW0 n seq Dmax d_num d_den s1 tbl vLo W0 fuel = true) :
    ∃ W, Odd W ∧ W0 ≤ W ∧ W < n ∧ checkSeqSchurW0 seq Dmax d_num d_den s1 tbl vLo W = true := by
  induction fuel generalizing W0 with
  | zero => simp [trySchurW0] at h
  | succ fuel ih =>
    unfold trySchurW0 at h
    cases hb : Nat.ble (W0 + 1) n
    · simp [hb] at h
    · have hlt : W0 < n := by have := (ble_iff (W0 + 1) n).mp hb; omega
      simp only [hb, ↓reduceIte] at h
      cases hc : checkSeqSchurW0 seq Dmax d_num d_den s1 tbl vLo W0
      · simp [hc] at h
        have hodd2 : Odd (W0 + 2) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m + 1, by ring⟩
        obtain ⟨W, ho, h1, h2, h3⟩ := ih (W0 + 2) hodd2 h
        exact ⟨W, ho, by omega, h2, h3⟩
      · exact ⟨W0, hodd, le_rfl, hlt, hc⟩

theorem allOddFrom_spec (n start : ℕ) (f : ℕ → Bool) (fuel : ℕ)
    (h : allOddFrom n start f fuel = true) :
    ∀ s, start ≤ s → s ≤ n → s % 2 = start % 2 → s < start + 2 * fuel → f s = true := by
  induction fuel generalizing start with
  | zero => intro s h1 _ _ hlt; omega
  | succ fuel ih =>
    unfold allOddFrom at h
    cases hb : Nat.ble start n
    · intro s h1 h2 _ _
      have := (ble_iff start n).not.mp (by simp [hb]); omega
    · simp only [hb, ↓reduceIte] at h
      cases hf : f start
      · simp [hf] at h
      · simp only [hf, ↓reduceIte] at h
        intro s h1 h2 h3 hlt
        by_cases heq : s = start
        · exact heq ▸ hf
        · exact ih (start + 2) h s (by omega) h2 (by omega) (by omega)

theorem prodSliceGo_mul (l : List ℕ) (idx lo hi acc : ℕ) :
    prodSliceGo l idx lo hi acc = acc * prodSliceGo l idx lo hi 1 := by
  induction l generalizing idx acc with
  | nil => simp [prodSliceGo]
  | cons x xs ih =>
    unfold prodSliceGo
    cases (Nat.ble lo idx && Nat.ble (idx + 1) hi)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (idx + 1) acc
    · simp only [↓reduceIte]
      rw [ih (idx + 1) (acc * x), ih (idx + 1) (1 * x)]
      ring

theorem prodSliceGo_ofFn {R : ℕ} (f : Fin R → ℕ) (lo hi : ℕ) :
    prodSliceGo (List.ofFn f) 0 lo hi 1 =
      ∏ a ∈ Finset.univ.filter (fun a : Fin R => lo ≤ a.1 ∧ a.1 < hi), f a := by
  suffices ∀ (k : ℕ) (g : Fin k → ℕ) (base : ℕ),
      prodSliceGo (List.ofFn g) base lo hi 1 =
        ∏ a ∈ Finset.univ.filter (fun a : Fin k => lo ≤ base + a.1 ∧ base + a.1 < hi), g a by
    simpa using this R f 0
  intro k
  induction k with
  | zero => intro g base; simp [prodSliceGo]
  | succ k ih =>
    intro g base
    rw [List.ofFn_succ, prodSliceGo]
    have hsplit : ∏ a ∈ Finset.univ.filter (fun a : Fin (k + 1) => lo ≤ base + a.1 ∧ base + a.1 < hi), g a =
        (if lo ≤ base ∧ base < hi then g 0 else 1) *
        ∏ a ∈ Finset.univ.filter (fun a : Fin k => lo ≤ (base + 1) + a.1 ∧ (base + 1) + a.1 < hi), g a.succ := by
      let S := Finset.univ.filter fun a : Fin (k + 1) => lo ≤ base + a.1 ∧ base + a.1 < hi
      let S' := Finset.univ.filter fun a : Fin k => lo ≤ (base + 1) + a.1 ∧ (base + 1) + a.1 < hi
      have hbij : ∏ a ∈ S.erase 0, g a = ∏ a ∈ S', g a.succ := by
        refine Finset.prod_bij (fun a ha => a.pred (Finset.mem_erase.mp ha).1) ?_ ?_ ?_ ?_
        · intro a ha
          have ha0 := (Finset.mem_erase.mp ha).1
          have hcond := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hv : (a.pred ha0).1 + 1 = a.1 := by
            cases a using Fin.cases with
            | zero => exact absurd rfl ha0
            | succ b => simp
          omega
        · intro a ha b hb heq
          have ha0 := (Finset.mem_erase.mp ha).1
          have hb0 := (Finset.mem_erase.mp hb).1
          have := congrArg Fin.succ heq
          simpa [Fin.succ_pred, ha0, hb0] using this
        · intro b hb
          have hcond := (Finset.mem_filter.mp hb).2
          refine ⟨b.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero b,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩, by simp⟩
        · intro a ha; simp [Fin.succ_pred]
      change ∏ a ∈ S, g a = (if lo ≤ base ∧ base < hi then g 0 else 1) * ∏ a ∈ S', g a.succ
      by_cases h0 : lo ≤ base ∧ base < hi
      · have hm : (0 : Fin (k + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h0⟩
        rw [← Finset.mul_prod_erase S g hm, hbij]; simp [h0]
      · have hnot : (0 : Fin (k + 1)) ∉ S := fun hm => h0 (by simpa using (Finset.mem_filter.mp hm).2)
        rw [Finset.erase_eq_of_notMem hnot] at hbij
        simp [h0]; exact hbij
    rw [hsplit, ← ih (fun a => g a.succ) (base + 1)]
    cases hb : (Nat.ble lo base && Nat.ble (base + 1) hi)
    · have hnot : ¬ (lo ≤ base ∧ base < hi) := by
        intro ⟨h1, h2⟩
        have ht : (Nat.ble lo base && Nat.ble (base + 1) hi) = true := by
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; omega
        rw [ht] at hb; cases hb
      simp [hnot]
    · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb
      have hcond : lo ≤ base ∧ base < hi := by omega
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte, one_mul]
      rw [prodSliceGo_mul]

/-! #### 4.7 Greedy Basis Geometry, `buildNOdd_sound`, Steinitz Exchange & Schur `m = 1` -/

/-- Exact helper: `sumLayersGo` sums `(if k = 1 then 1 else pow2 (k - 2)) * (wScaledA sk, wScaledB sk)`
for all `1 ≤ k ≤ R` with `kLo < k`. -/
theorem sumLayersGo_add (l : List ℕ) (k kLo aa ab : ℕ) :
    sumLayersGo l k kLo aa ab =
      (aa + (sumLayersGo l k kLo 0 0).1, ab + (sumLayersGo l k kLo 0 0).2) := by
  induction l generalizing k aa ab with
  | nil => simp [sumLayersGo]
  | cons sk xs ih =>
    unfold sumLayersGo
    cases Nat.ble (kLo + 1) k
    · exact ih (k + 1) aa ab
    · simp only [↓reduceIte]
      rw [ih (k + 1), ih (k + 1) (0 + _) (0 + _)]
      ext <;> dsimp <;> omega

theorem sumLayersGo_ofFn {R : ℕ} (f : Fin R → ℕ) (kLo : ℕ) :
    (sumLayersGo (List.ofFn f) 1 kLo 0 0).1 =
      ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
        (if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledA (f a) ∧
    (sumLayersGo (List.ofFn f) 1 kLo 0 0).2 =
      ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
        (if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledB (f a) := by
  suffices ∀ (m : ℕ) (g : Fin m → ℕ) (base : ℕ),
      (sumLayersGo (List.ofFn g) (base + 1) kLo 0 0).1 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => kLo ≤ base + a.1),
          (if base + a.1 = 0 then 1 else pow2 (base + a.1 - 1)) * wScaledA (g a) ∧
      (sumLayersGo (List.ofFn g) (base + 1) kLo 0 0).2 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => kLo ≤ base + a.1),
          (if base + a.1 = 0 then 1 else pow2 (base + a.1 - 1)) * wScaledB (g a) by
    simpa using this R f 0
  intro m
  induction m with
  | zero => intro g base; simp [sumLayersGo]
  | succ m ih =>
    intro g base
    have hsplit : ∀ (val : Fin (m + 1) → ℕ),
        ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => kLo ≤ base + a.1), val a =
          (if kLo ≤ base then val 0 else 0) +
          ∑ a ∈ Finset.univ.filter (fun a : Fin m => kLo ≤ (base + 1) + a.1), val a.succ := by
      intro val
      let S := Finset.univ.filter fun a : Fin (m + 1) => kLo ≤ base + a.1
      let S' := Finset.univ.filter fun a : Fin m => kLo ≤ (base + 1) + a.1
      have hbij : ∑ a ∈ S.erase 0, val a = ∑ a ∈ S', val a.succ := by
        refine Finset.sum_bij (fun a ha => a.pred (Finset.mem_erase.mp ha).1) ?_ ?_ ?_ ?_
        · intro a ha
          have ha0 := (Finset.mem_erase.mp ha).1
          have hcond := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hv : (a.pred ha0).1 + 1 = a.1 := by
            cases a using Fin.cases with
            | zero => exact absurd rfl ha0
            | succ b => simp
          omega
        · intro a ha b hb heq
          have ha0 := (Finset.mem_erase.mp ha).1
          have hb0 := (Finset.mem_erase.mp hb).1
          have := congrArg Fin.succ heq
          simpa [Fin.succ_pred, ha0, hb0] using this
        · intro b hb
          have hcond := (Finset.mem_filter.mp hb).2
          refine ⟨b.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero b,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩, by simp⟩
        · intro a ha; simp [Fin.succ_pred]
      change ∑ a ∈ S, val a = (if kLo ≤ base then val 0 else 0) + ∑ a ∈ S', val a.succ
      by_cases h0 : kLo ≤ base
      · have hm : (0 : Fin (m + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h0⟩
        rw [← Finset.add_sum_erase S val hm, hbij]; simp [h0]
      · have hnot : (0 : Fin (m + 1)) ∉ S := fun hm => h0 (by simpa using (Finset.mem_filter.mp hm).2)
        rw [Finset.erase_eq_of_notMem hnot] at hbij
        simp [h0]; exact hbij
    have hih := ih (fun a => g a.succ) (base + 1)
    rw [List.ofFn_succ, sumLayersGo]
    cases hb : Nat.ble (kLo + 1) (base + 1)
    · have hnot : ¬ kLo ≤ base := by have := (ble_iff (kLo + 1) (base + 1)).not.mp (by simp [hb]); omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rw [hih.1, hsplit]; simp [hnot]
      · rw [hih.2, hsplit]; simp [hnot]
    · have hle : kLo ≤ base := by have := (ble_iff (kLo + 1) (base + 1)).mp hb; omega
      simp only [↓reduceIte, zero_add]
      rw [sumLayersGo_add]
      constructor
      · dsimp; rw [hih.1, hsplit]; simp [hle]
      · dsimp; rw [hih.2, hsplit]; simp [hle]

theorem sumTail333_add (tbl : List (ℕ × ℕ × ℕ)) (l : List ℕ) (k ta tb : ℕ) :
    sumTail333 tbl l k ta tb =
      (ta + (sumTail333 tbl l k 0 0).1, tb + (sumTail333 tbl l k 0 0).2) := by
  induction l generalizing k ta tb with
  | nil => simp [sumTail333]
  | cons sk xs ih =>
    unfold sumTail333
    cases Nat.ble 4 k
    · exact ih (k + 1) ta tb
    · simp only [↓reduceIte]
      rw [ih (k + 1), ih (k + 1) (0 + _) (0 + _)]
      ext <;> dsimp <;> omega

theorem sumTail333_ofFn (tbl : List (ℕ × ℕ × ℕ)) {R : ℕ} (f : Fin R → ℕ) :
    (sumTail333 tbl (List.ofFn f) 1 0 0).1 =
      ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
        pow2 (a.1 - 1) * (bestCosetFromTable tbl (f a)).1 ∧
    (sumTail333 tbl (List.ofFn f) 1 0 0).2 =
      ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
        pow2 (a.1 - 1) * (bestCosetFromTable tbl (f a)).2 := by
  suffices ∀ (m : ℕ) (g : Fin m → ℕ) (base : ℕ),
      (sumTail333 tbl (List.ofFn g) (base + 1) 0 0).1 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ base + a.1),
          pow2 (base + a.1 - 1) * (bestCosetFromTable tbl (g a)).1 ∧
      (sumTail333 tbl (List.ofFn g) (base + 1) 0 0).2 =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ base + a.1),
          pow2 (base + a.1 - 1) * (bestCosetFromTable tbl (g a)).2 by
    simpa using this R f 0
  intro m
  induction m with
  | zero => intro g base; simp [sumTail333]
  | succ m ih =>
    intro g base
    have hsplit : ∀ (val : Fin (m + 1) → ℕ),
        ∑ a ∈ Finset.univ.filter (fun a : Fin (m + 1) => 3 ≤ base + a.1), val a =
          (if 3 ≤ base then val 0 else 0) +
          ∑ a ∈ Finset.univ.filter (fun a : Fin m => 3 ≤ (base + 1) + a.1), val a.succ := by
      intro val
      let S := Finset.univ.filter fun a : Fin (m + 1) => 3 ≤ base + a.1
      let S' := Finset.univ.filter fun a : Fin m => 3 ≤ (base + 1) + a.1
      have hbij : ∑ a ∈ S.erase 0, val a = ∑ a ∈ S', val a.succ := by
        refine Finset.sum_bij (fun a ha => a.pred (Finset.mem_erase.mp ha).1) ?_ ?_ ?_ ?_
        · intro a ha
          have ha0 := (Finset.mem_erase.mp ha).1
          have hcond := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hv : (a.pred ha0).1 + 1 = a.1 := by
            cases a using Fin.cases with
            | zero => exact absurd rfl ha0
            | succ b => simp
          omega
        · intro a ha b hb heq
          have ha0 := (Finset.mem_erase.mp ha).1
          have hb0 := (Finset.mem_erase.mp hb).1
          have := congrArg Fin.succ heq
          simpa [Fin.succ_pred, ha0, hb0] using this
        · intro b hb
          have hcond := (Finset.mem_filter.mp hb).2
          refine ⟨b.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero b,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩, by simp⟩
        · intro a ha; simp [Fin.succ_pred]
      change ∑ a ∈ S, val a = (if 3 ≤ base then val 0 else 0) + ∑ a ∈ S', val a.succ
      by_cases h0 : 3 ≤ base
      · have hm : (0 : Fin (m + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h0⟩
        rw [← Finset.add_sum_erase S val hm, hbij]; simp [h0]
      · have hnot : (0 : Fin (m + 1)) ∉ S := fun hm => h0 (by simpa using (Finset.mem_filter.mp hm).2)
        rw [Finset.erase_eq_of_notMem hnot] at hbij
        simp [h0, hbij]
    have hih := ih (fun a => g a.succ) (base + 1)
    rw [List.ofFn_succ, sumTail333]
    cases hb : Nat.ble 4 (base + 1)
    · have hnot : ¬ 3 ≤ base := by have := (ble_iff 4 (base + 1)).not.mp (by simp [hb]); omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rw [hih.1, hsplit]; simp [hnot]
      · rw [hih.2, hsplit]; simp [hnot]
    · have hle : 3 ≤ base := by have := (ble_iff 4 (base + 1)).mp hb; omega
      simp only [↓reduceIte, zero_add]
      rw [sumTail333_add]
      have hsub : base + 1 - 2 = base - 1 := by omega
      constructor
      · dsimp; rw [hih.1, hsplit]; simp [hle, hsub]
      · dsimp; rw [hih.2, hsplit]; simp [hle, hsub]

theorem sumBaseGen_add (l : List (ℕ × ℕ)) (k ta tb : ℕ) :
    sumBaseGen l k ta tb =
      (ta + (sumBaseGen l k 0 0).1, tb + (sumBaseGen l k 0 0).2) := by
  induction l generalizing k ta tb with
  | nil => simp [sumBaseGen]
  | cons p xs ih =>
    rcases p with ⟨ba, bb⟩
    unfold sumBaseGen
    rw [ih (k + 1), ih (k + 1) (0 + _) (0 + _)]
    ext <;> dsimp <;> omega

theorem sumBaseGen_ofFn {R : ℕ} (v : Fin R → ℕ × ℕ) :
    (sumBaseGen (List.ofFn v) 1 0 0).1 =
      ∑ a : Fin R, (if a.1 = 0 then 1 else pow2 (a.1 - 1)) * (v a).1 ∧
    (sumBaseGen (List.ofFn v) 1 0 0).2 =
      ∑ a : Fin R, (if a.1 = 0 then 1 else pow2 (a.1 - 1)) * (v a).2 := by
  suffices ∀ (m : ℕ) (g : Fin m → ℕ × ℕ) (base : ℕ),
      (sumBaseGen (List.ofFn g) (base + 1) 0 0).1 =
        ∑ a : Fin m, (if base + a.1 = 0 then 1 else pow2 (base + a.1 - 1)) * (g a).1 ∧
      (sumBaseGen (List.ofFn g) (base + 1) 0 0).2 =
        ∑ a : Fin m, (if base + a.1 = 0 then 1 else pow2 (base + a.1 - 1)) * (g a).2 by
    simpa using this R v 0
  intro m
  induction m with
  | zero => intro g base; simp [sumBaseGen]
  | succ m ih =>
    intro g base
    have hih := ih (fun a => g a.succ) (base + 1)
    rw [List.ofFn_succ, sumBaseGen]
    rw [sumBaseGen_add]
    constructor
    · dsimp; rw [hih.1, Fin.sum_univ_succ]; simp [Nat.add_comm, Nat.add_left_comm]
    · dsimp; rw [hih.2, Fin.sum_univ_succ]; simp [Nat.add_comm, Nat.add_left_comm]

/-- Weight-`≤ 5` basis vectors have pairwise distinct mod-2 supports (6 lines via `halfSum_halfDiff_props`). -/
theorem suppVec_inj_of_le_five {R n : ℕ} {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ} (hh_rels : ∀ a, h a ∈ ternaryRels v)
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    {a b : Fin R} (ha5 : l1Weight (h a) ≤ 5)
    (hsupp : suppVec (h a) = suppVec (h b)) : a = b := by
  by_contra hne
  have hnot_eq : h b ≠ h a := by
    intro heq
    have hcomb : (1 : ℚ) • vecQ (h b) + (-1 : ℚ) • vecQ (h a) = 0 := by rw [heq]; simp
    have hsum : ∑ i : Fin R, (if i = b then (1 : ℚ) else if i = a then -1 else 0) • vecQ (h i) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      have ha_er : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩
      rw [← Finset.add_sum_erase _ _ ha_er]
      have hrest : ∑ i ∈ (Finset.univ.erase b).erase a,
          (if i = b then (1 : ℚ) else if i = a then -1 else 0) • vecQ (h i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hia := (Finset.mem_erase.mp hi).1
        have hib := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [hib, hia]
      rw [hrest, add_zero]
      simp only [↓reduceIte, hne, hcomb]
    have h0 := Fintype.linearIndependent_iff.mp hh_li _ hsum b
    simp at h0
  have hnot_neg : h b ≠ -h a := by
    intro heq
    have hcomb : (1 : ℚ) • vecQ (h b) + (1 : ℚ) • vecQ (h a) = 0 := by rw [heq, vecQ_neg]; simp
    have hsum : ∑ i : Fin R, (if i = b then (1 : ℚ) else if i = a then 1 else 0) • vecQ (h i) = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      have ha_er : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩
      rw [← Finset.add_sum_erase _ _ ha_er]
      have hrest : ∑ i ∈ (Finset.univ.erase b).erase a,
          (if i = b then (1 : ℚ) else if i = a then 1 else 0) • vecQ (h i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hia := (Finset.mem_erase.mp hi).1
        have hib := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [hib, hia]
      rw [hrest, add_zero]
      simp only [↓reduceIte, hne, hcomb]
    have h0 := Fintype.linearIndependent_iff.mp hh_li _ hsum b
    simp at h0
  have hp := halfSum_halfDiff_props (hh_rels a) (hh_rels b) hsupp.symm
  have hs_ne : halfSum (h a) (h b) ≠ 0 := mt hp.2.2.2.1.mp hnot_neg
  have hd_ne : halfDiff (h a) (h b) ≠ 0 := mt hp.2.2.2.2.1.mp hnot_eq
  have hws : 3 ≤ l1Weight (halfSum (h a) (h b)) := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hp.1 hs_ne
  have hwd : 3 ≤ l1Weight (halfDiff (h a) (h b)) := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hp.2.1 hd_ne
  omega

/-- Greedy membership: for any `x ∈ O`, `vecQ x` lies in `span_ℚ(h 0 .. h (kw - 1))`
where `kw = countLe seq (l1Weight x)`. -/
theorem mem_span_countLe_of_greedy {R n : ℕ} {v : Fin n → ℕ}
    {h : Fin R → Fin n → ℤ}
    (hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    {x : Fin n → ℤ} (hx : x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    {w : ℕ} (hxw : l1Weight x ≤ w) :
    let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
    let kw := countLe seq w
    ∃ hkw : kw ≤ R,
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin kw => vecQ (h ⟨a.1, by omega⟩)) := by
  intro seq kw
  have hkw_eq : kw = (Finset.univ.filter fun a : Fin R => l1Weight (h a) ≤ w).card :=
    countLe_ofFn (fun a : Fin R => l1Weight (h a)) w
  have hkw_le : kw ≤ R := by
    rw [hkw_eq]
    calc (Finset.univ.filter fun a : Fin R => l1Weight (h a) ≤ w).card
        ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = R := by simp
  refine ⟨hkw_le, ?_⟩
  by_cases heq : kw = R
  · have hsp := hh_span x hx
    convert hsp using 2
    ext y; simp only [Set.mem_range]
    exact ⟨fun ⟨a, ha⟩ => ⟨⟨a.1, by omega⟩, ha⟩, fun ⟨a, ha⟩ => ⟨⟨a.1, by omega⟩, ha⟩⟩
  · have hlt : kw < R := by omega
    -- Show `l1Weight (h ⟨kw, hlt⟩) > w`!
    have hgt : w < l1Weight (h ⟨kw, hlt⟩) := by
      by_contra hle
      push Not at hle
      have hsub : (Finset.univ.filter fun a : Fin R => a.1 ≤ kw) ⊆
          Finset.univ.filter fun a : Fin R => l1Weight (h a) ≤ w := by
        intro a ha
        have ha_le : a.1 ≤ kw := (Finset.mem_filter.mp ha).2
        have hmon : l1Weight (h a) ≤ l1Weight (h ⟨kw, hlt⟩) :=
          hh_mono a ⟨kw, hlt⟩ (Fin.le_iff_val_le_val.mpr ha_le)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_trans hmon hle⟩
      have hcard_ge : kw + 1 ≤ (Finset.univ.filter fun a : Fin R => a.1 ≤ kw).card := by
        have hbij : (Finset.univ.filter fun a : Fin R => a.1 ≤ kw).card = (Finset.univ : Finset (Fin (kw + 1))).card := by
          refine Finset.card_bij (fun a ha => ⟨a.1, by have := (Finset.mem_filter.mp ha).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ heq' => Fin.ext (by simpa using congrArg Fin.val heq'))
            (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
        rw [hbij]; simp
      have hc := Finset.card_le_card hsub
      omega
    by_contra hnot
    have hgr := hh_greedy ⟨kw, hlt⟩ x hx hnot
    omega

/-- **Soundness of `buildNOdd` (`|O_w| ≤ 2 * lookupOdd (buildNOdd seq n) w`):**
Proved by strong induction along `oddList n`. -/
theorem buildNOdd_sound {R n : ℕ} (hn18 : n ≤ 18) (hR8 : R ≤ 8) {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hRn : R ≤ n) :
    let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
    let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
    ∀ w, Odd w → 3 ≤ w → w ≤ n →
      (O.filter fun x => l1Weight x = w).card ≤ 2 * lookupOdd (buildNOdd seq n) w := by
  classical
  intro O seq
  let Owt : ℕ → Finset (Fin n → ℤ) := fun w => O.filter fun x => l1Weight x = w
  -- Prove invariant of `buildNOddGo seq ws acc`:
  have hstep : ∀ (ws : List ℕ) (acc : List (ℕ × ℕ)),
      ws.Nodup →
      (acc.map Prod.fst).Nodup →
      (∀ w ∈ ws, Odd w ∧ 3 ≤ w ∧ w ≤ n) →
      (∀ w ∈ ws, w ∉ acc.map Prod.fst) →
      (∀ w ∈ ws, ∀ u, Odd u → 3 ≤ u → u + 4 ≤ w → u ∈ acc.map Prod.fst ∨ (u ∈ ws ∧ u < w)) →
      (∀ p ∈ acc, (Owt p.1).card ≤ 2 * p.2) →
      (∀ w ∈ ws, ∀ u ∈ ws, u < w → (∃ ws1 ws2, ws = ws1 ++ u :: ws2 ∧ w ∈ ws2)) →
      ((buildNOddGo seq ws acc).map Prod.fst).Nodup ∧
      (∀ p ∈ buildNOddGo seq ws acc, (Owt p.1).card ≤ 2 * p.2) ∧
      (∀ w ∈ ws, ∃ c, (w, c) ∈ buildNOddGo seq ws acc) ∧
      (∀ p ∈ acc, p ∈ buildNOddGo seq ws acc) := by
    intro ws
    induction ws with
    | nil =>
      intro acc _ hnd_acc _ _ _ hacc _
      exact ⟨hnd_acc, hacc, by simp, fun p hp => hp⟩
    | cons w ws' ih =>
      intro acc hnd_ws hnd_acc hws_odd hws_disj hprev_cov hacc hord
      rw [List.nodup_cons] at hnd_ws
      have hw_odd : Odd w := (hws_odd w (List.mem_cons_self ..)).1
      have hw_ge3 : 3 ≤ w := (hws_odd w (List.mem_cons_self ..)).2.1
      have hw_le : w ≤ n := (hws_odd w (List.mem_cons_self ..)).2.2
      -- Every odd `u` with `3 ≤ u ≤ w - 4` is ALREADY in `acc.map Prod.fst`!
      have hu_in_acc : ∀ u, Odd u → 3 ≤ u → u + 4 ≤ w → u ∈ acc.map Prod.fst := by
        intro u hu_odd hu3 hu4
        rcases hprev_cov w (List.mem_cons_self ..) u hu_odd hu3 hu4 with h1 | ⟨hmem, hlt⟩
        · exact h1
        · exfalso
          obtain ⟨ws1, ws2, hEq, hw2⟩ := hord w (List.mem_cons_self ..) u hmem hlt
          cases ws1 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hEq
            omega
          | cons a as =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            have hw_in_ws' : w ∈ ws' := by
              rw [hEq.2]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw2)
            exact hnd_ws.1 hw_in_ws'
      -- Bound `(Owt w).card ≤ 2 * nw`!
      let kw := countLe seq w
      let nw :=
        if Nat.beq kw 0 then 0
        else if Nat.ble w 5 then pow2 (kw - 1)
        else
          let sPrev := sumOddBelow acc (w - 4)
          let mw := natMin (1 + sPrev) (pow2 (kw - 1))
          pow2 (kw - 1) * mw
      have hnw_bound : (Owt w).card ≤ 2 * nw := by
        have hkw_le_R : kw ≤ R := by
          dsimp only [kw, seq]; rw [countLe_ofFn]
          calc (Finset.univ.filter fun a : Fin R => l1Weight (h a) ≤ w).card
              ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = R := by simp
        by_cases hkw0 : kw = 0
        · have hbeq : Nat.beq kw 0 = true := (beq_iff kw 0).mpr hkw0
          have hnw0 : nw = 0 := by dsimp only [nw]; rw [hbeq]; simp
          rw [hnw0, mul_zero]
          have hemp : Owt w = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            have hxO : x ∈ O := (Finset.mem_filter.mp hx).1
            have hxw : l1Weight x = w := (Finset.mem_filter.mp hx).2
            obtain ⟨_, hxV⟩ := mem_span_countLe_of_greedy hh_mono hh_span hh_greedy hxO (le_of_eq hxw)
            have hbot : Submodule.span ℚ (Set.range fun a : Fin kw => vecQ (h ⟨a.1, by omega⟩)) = ⊥ := by
              rw [Set.range_eq_empty_iff.mpr ⟨fun a => Fin.elim0 (hkw0 ▸ a)⟩, Submodule.span_empty]
            rw [hbot] at hxV
            have hx0 : x = 0 := by
              funext i; have := congrFun hxV i; dsimp only [vecQ, Pi.zero_apply] at this; exact_mod_cast this
            have hodd0 := (Finset.mem_filter.mp hxO).2
            rw [hx0, l1Weight_zero] at hodd0
            exact Nat.not_odd_zero hodd0
          rw [hemp, Finset.card_empty]
        · have hkw_pos : 1 ≤ kw := by omega
          have hbeq : Nat.beq kw 0 = false := by
            cases hb : Nat.beq kw 0; rfl; exact absurd ((beq_iff kw 0).mp hb) hkw0
          let hk : Fin kw → Fin n → ℤ := fun a => h ⟨a.1, by omega⟩
          have hk_li : LinearIndependent ℚ (fun a => vecQ (hk a)) :=
            hh_li.comp (fun a : Fin kw => (⟨a.1, by omega⟩ : Fin R)) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
          have hL_card : (oddCosets hk).card = 2 ^ (kw - 1) := by
            have h0_mem : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin kw => vecQ (hk a)) :=
              Submodule.subset_span ⟨⟨0, hkw_pos⟩, rfl⟩
            have h0_odd : mod2Parity (suppVec (h ⟨0, by omega⟩)) = 1 :=
              (mod2Parity_eq_one_iff_odd (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).1).1)).mpr
                (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).2
            exact card_oddCosets_eq hkw_pos (by omega) hk_li h0_mem h0_odd
          have hpow : pow2 (kw - 1) = 2 ^ (kw - 1) := pow2_eq (by omega)
          -- Partition `Owt w` by `u ∈ oddCosets hk`
          have hpart : (Owt w).card = ∑ u ∈ oddCosets hk, ((Owt w).filter fun x => suppVec x = u).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext x
              simp only [Finset.mem_biUnion, Finset.mem_filter]
              constructor
              · intro hx
                have hxO : x ∈ O := (Finset.mem_filter.mp hx).1
                have hxw : l1Weight x = w := (Finset.mem_filter.mp hx).2
                obtain ⟨_, hxV⟩ := mem_span_countLe_of_greedy hh_mono hh_span hh_greedy hxO (le_of_eq hxw)
                have hbox : x ∈ ternaryBox n := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
                refine ⟨suppVec x, mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hxV, rfl⟩,
                  (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩, hx, rfl⟩
              · rintro ⟨_, _, hx, _⟩; exact hx
            · intro u₁ _ u₂ _ hne
              change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          by_cases hw5 : w ≤ 5
          · have hble : Nat.ble w 5 = true := (ble_iff w 5).mpr hw5
            have hnw_eq : nw = 2 ^ (kw - 1) := by dsimp only [nw]; rw [hbeq, hble]; simp [hpow]
            rw [hnw_eq, hpart]
            calc ∑ u ∈ oddCosets hk, ((Owt w).filter fun x => suppVec x = u).card
                ≤ ∑ _u ∈ oddCosets hk, 2 := Finset.sum_le_sum fun u _ =>
                  card_H_S_le_two_of_le_five hv_pos hv_inj u _
                    (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
                    (fun x hx => (Finset.mem_filter.mp hx).2)
                    (fun x hx => by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2; omega)
              _ = 2 * 2 ^ (kw - 1) := by rw [Finset.sum_const, smul_eq_mul, hL_card, mul_comm]
          · have hble : Nat.ble w 5 = false := by
              cases hb : Nat.ble w 5; rfl; exact absurd ((ble_iff w 5).mp hb) hw5
            have hnw_eq : nw = 2 ^ (kw - 1) * min (1 + sumOddBelow acc (w - 4)) (2 ^ (kw - 1)) := by
              dsimp only [nw]; rw [hbeq, hble]; simp [natMin_eq, hpow]
            rw [hnw_eq, hpart]
            have hfiber : ∀ u ∈ oddCosets hk,
                ((Owt w).filter fun x => suppVec x = u).card ≤
                  2 * min (1 + sumOddBelow acc (w - 4)) (2 ^ (kw - 1)) := by
              intro u _
              let Hu := (Owt w).filter fun x => suppVec x = u
              have h1 : Hu.card ≤ 2 * 2 ^ (kw - 1) := by
                have hpiv := card_H_S_le_two_pow (fun a : Fin kw => vecQ (hk a)) u Hu
                  (fun x hx => mem_ternaryBox.mpr (mem_ternaryRels.mp
                    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1)
                  (fun x hx => (Finset.mem_filter.mp hx).2)
                  (fun x hx => by
                    have hxO := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
                    have hxw := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
                    exact (mem_span_countLe_of_greedy hh_mono hh_span hh_greedy hxO (le_of_eq hxw)).2)
                have h2k : 2 ^ kw = 2 * 2 ^ (kw - 1) := by
                  have : kw = (kw - 1) + 1 := by omega
                  conv_lhs => rw [this, pow_succ, mul_comm]
                omega
              have h2 : Hu.card ≤ 2 * (1 + sumOddBelow acc (w - 4)) := by
                have hsplit := card_H_S_split_bound hv_pos hv_inj u w 3 hw_odd
                  (fun x hx => by
                    have hxR := (Finset.mem_filter.mp hx).1
                    have hxOdd := (Finset.mem_filter.mp hx).2
                    have hx_ne : x ≠ 0 := by rintro rfl; rw [l1Weight_zero] at hxOdd; exact Nat.not_odd_zero hxOdd
                    exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos hxR hx_ne)
                  Hu
                  (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
                  (fun x hx => (Finset.mem_filter.mp hx).2)
                  (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)
                  ∅
                dsimp only at hsplit
                simp only [Finset.notMem_empty, Finset.filter_false, Finset.sum_empty, add_zero,
                  not_false_eq_true, Finset.filter_true] at hsplit
                -- Reindex `j ↦ w - j` into `(acc.map Prod.fst).toFinset.filter (· ≤ w - 4)`!
                have hsum_le :
                    ∑ j ∈ (Finset.range (w + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ w),
                      ((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = w - j).card ≤
                    ∑ u' ∈ (acc.map Prod.fst).toFinset.filter (· ≤ w - 4), (Owt u').card := by
                  have hsub : ((Finset.range (w + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ w)).image (fun j => w - j) ⊆
                      (acc.map Prod.fst).toFinset.filter (· ≤ w - 4) := by
                    intro u' hu'
                    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu'
                    rcases (Finset.mem_filter.mp hj).2 with ⟨hj_ev, hj4, hjw⟩
                    have hu_odd : Odd (w - j) := by
                      rcases hw_odd with ⟨a, ha⟩; rcases hj_ev with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
                    rw [Finset.mem_filter, List.mem_toFinset]
                    exact ⟨hu_in_acc (w - j) hu_odd (by omega) (by omega), by omega⟩
                  have hinj : Set.InjOn (fun j => w - j)
                      ((Finset.range (w + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ w)) := by
                    intro j₁ hj₁ j₂ hj₂ heq
                    have h1' := (Finset.mem_filter.mp hj₁).2.2.2
                    have h2' := (Finset.mem_filter.mp hj₂).2.2.2
                    dsimp only at heq; omega
                  calc ∑ j ∈ (Finset.range (w + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ w),
                          ((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = w - j).card
                      = ∑ j ∈ (Finset.range (w + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ w),
                          (Owt (w - j)).card := by
                        refine Finset.sum_congr rfl fun j _ => ?_
                        congr 1; ext x; simp [Owt, O, and_assoc]
                    _ = ∑ u' ∈ ((Finset.range (w + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ w)).image (fun j => w - j),
                          (Owt u').card :=
                        (Finset.sum_image (f := fun u' => (Owt u').card) (fun a ha b hb h => hinj ha hb h)).symm
                    _ ≤ ∑ u' ∈ (acc.map Prod.fst).toFinset.filter (· ≤ w - 4), (Owt u').card :=
                        Finset.sum_le_sum_of_subset hsub
                have hsum2 : ∑ u' ∈ (acc.map Prod.fst).toFinset.filter (· ≤ w - 4), (Owt u').card ≤
                    2 * sumOddBelow acc (w - 4) := by
                  have hsb := sumOddBelow_ge_sum hnd_acc (fun u' => ((Owt u').card + 1) / 2)
                    (fun p hp => by have := hacc p hp; omega) (w - 4)
                  have h2x : ∑ u' ∈ (acc.map Prod.fst).toFinset.filter (· ≤ w - 4), (Owt u').card ≤
                      ∑ u' ∈ (acc.map Prod.fst).toFinset.filter (· ≤ w - 4), 2 * (((Owt u').card + 1) / 2) :=
                    Finset.sum_le_sum fun u' _ => by omega
                  rw [← Finset.mul_sum] at h2x
                  omega
                omega
              by_cases hcmp : 1 + sumOddBelow acc (w - 4) ≤ 2 ^ (kw - 1)
              · rw [Nat.min_eq_left hcmp]; exact h2
              · rw [Nat.min_eq_right (by omega)]; exact h1
            calc ∑ u ∈ oddCosets hk, ((Owt w).filter fun x => suppVec x = u).card
                ≤ ∑ _u ∈ oddCosets hk, (2 * min (1 + sumOddBelow acc (w - 4)) (2 ^ (kw - 1))) :=
                  Finset.sum_le_sum hfiber
              _ = 2 * (2 ^ (kw - 1) * min (1 + sumOddBelow acc (w - 4)) (2 ^ (kw - 1))) := by
                  rw [Finset.sum_const, smul_eq_mul, hL_card]; ring
      -- Step inductive hypothesis to `ws'` and `(w, nw) :: acc`!
      have hih := ih ((w, nw) :: acc) hnd_ws.2
        (by rw [List.map_cons, List.nodup_cons]; exact ⟨hws_disj w (List.mem_cons_self ..), hnd_acc⟩)
        (fun x hx => hws_odd x (List.mem_cons_of_mem _ hx))
        (fun x hx => by
          rw [List.map_cons, List.mem_cons]; push Not
          exact ⟨fun heq => by subst heq; exact hnd_ws.1 hx, hws_disj x (List.mem_cons_of_mem _ hx)⟩)
        (fun x hx u hu_odd hu3 hu4 => by
          rcases hprev_cov x (List.mem_cons_of_mem _ hx) u hu_odd hu3 hu4 with h1 | ⟨hmem, hlt⟩
          · exact Or.inl (by rw [List.map_cons]; exact List.mem_cons_of_mem _ h1)
          · simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · exact Or.inl (by rw [List.map_cons]; exact List.mem_cons_self ..)
            · exact Or.inr ⟨hmem', hlt⟩)
        (fun p hp => by
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact hnw_bound
          · exact hacc p hp')
        (fun x hx u hu hlt => by
          obtain ⟨ws1, ws2, hEq, hx2⟩ := hord x (List.mem_cons_of_mem _ hx) u (List.mem_cons_of_mem _ hu) hlt
          cases ws1 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hEq
            exact absurd (hEq.1 ▸ hu) hnd_ws.1
          | cons a as =>
            simp only [List.cons_append, List.cons.injEq] at hEq
            exact ⟨as, ws2, hEq.2, hx2⟩)
      unfold buildNOddGo
      refine ⟨hih.1, hih.2.1, ?_, fun p hp => hih.2.2.2 p (List.mem_cons_of_mem _ hp)⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨nw, hih.2.2.2 (x, nw) (List.mem_cons_self ..)⟩
      · exact hih.2.2.1 x hx'
  -- Order property of `oddListGo`: strictly increasing!
  have hord_go : ∀ (s fuel : ℕ),
      ∀ w ∈ oddListGo n s fuel, ∀ u ∈ oddListGo n s fuel, u < w →
        ∃ ws1 ws2, oddListGo n s fuel = ws1 ++ u :: ws2 ∧ w ∈ ws2 := by
    intro s fuel
    induction fuel generalizing s with
    | zero => intro w hw; simp [oddListGo] at hw
    | succ fuel ih =>
      unfold oddListGo
      cases hb : Nat.ble s n
      · intro w hw; simp at hw
      · simp only [↓reduceIte]
        intro w hw u hu hlt
        simp only [List.mem_cons] at hw hu
        rcases hu with rfl | hu'
        · rcases hw with rfl | hw'
          · omega
          · exact ⟨[], oddListGo n (u + 2) fuel, rfl, hw'⟩
        · rcases hw with rfl | hw'
          · have := ((oddListGo_spec n (w + 2) fuel).1 u hu').1; omega
          · obtain ⟨ws1, ws2, hEq, hw2⟩ := ih (s + 2) w hw' u hu' hlt
            exact ⟨s :: ws1, ws2, by simp [hEq], hw2⟩
  have hmain := hstep (oddList n) [] (nodup_oddList n) (by simp)
    (fun w hw => (mem_oddList hn18 w).mp hw)
    (fun _ _ => by simp)
    (fun w hw u hu_odd hu3 hu4 => by
      have hw_le := ((mem_oddList hn18 w).mp hw).2.2
      exact Or.inr ⟨(mem_oddList hn18 u).mpr ⟨hu_odd, hu3, by omega⟩, by omega⟩)
    (by simp)
    (hord_go 3 9)
  intro w hw_odd hw3 hwn
  obtain ⟨c, hc⟩ := hmain.2.2.1 w ((mem_oddList hn18 w).mpr ⟨hw_odd, hw3, hwn⟩)
  unfold buildNOdd
  rw [lookupOdd_spec hmain.1 hc]
  exact hmain.2.1 (w, c) hc

/-- **Steinitz Exchange with Order-Preserving Index Bound (`exists_steinitz_extend`):**
Given `ℚ`-LI `h : Fin r → Fin n → ℤ` and `ℚ`-LI `w : Fin m → Fin n → ℤ` inside `span_ℚ(h)` (`m ≤ r`),
there exists a strictly monotone embedding `e : Fin (r - m) ↪o Fin r` such that:
1. the concatenated family `Fin.append w (h ∘ e)` (of length `m + (r - m) = r`) is `ℚ`-LI;
2. `∀ i : Fin (r - m), (e i).1 ≤ m + i.1`. -/
theorem exists_steinitz_extend {r m n : ℕ} (hmr : m ≤ r)
    {h : Fin r → Fin n → ℤ} (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    {w : Fin m → Fin n → ℤ} (hw_li : LinearIndependent ℚ (fun a => vecQ (w a)))
    (hw_span : ∀ a : Fin m, vecQ (w a) ∈ Submodule.span ℚ (Set.range fun j : Fin r => vecQ (h j))) :
    ∃ (e : Fin (r - m) ↪o Fin r),
      LinearIndependent ℚ (fun a : Fin (m + (r - m)) =>
        vecQ (Fin.append w (fun i => h (e i)) a)) ∧
      (∀ i : Fin (r - m), (e i).1 ≤ m + i.1) := by
  classical
  -- Step 1: inductively pick `d = r - m` distinct indices `J : Finset (Fin r)` extending `w` to a `ℚ`-LI family!
  have hpick : ∀ (d : ℕ) (k : ℕ), d + k = r →
      ∀ (u : Fin k → Fin n → ℤ) (J : Finset (Fin r)),
        LinearIndependent ℚ (fun a => vecQ (u a)) →
        (∀ a : Fin k, vecQ (u a) ∈ Submodule.span ℚ (Set.range fun j : Fin r => vecQ (h j))) →
        (∀ j ∈ J, vecQ (h j) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (u a))) →
        ∃ (J' : Finset (Fin r)), Disjoint J J' ∧ J'.card = d ∧
          ∀ (e' : Fin d ≃ J'),
            LinearIndependent ℚ (fun a : Fin (k + d) =>
              vecQ (Fin.append u (fun i => h (e' i).1) a)) := by
    intro d
    induction d with
    | zero =>
      intro k hk u J hu_li _ _
      refine ⟨∅, Finset.disjoint_empty_right J, by simp, fun e' => ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      have ha_lt : a.1 < k := by have := a.2; omega
      have hsum : ∑ j : Fin k, c ⟨j.1, by omega⟩ • vecQ (u j) = 0 := by
        rw [← hc]
        refine Finset.sum_bij (fun j _ => (⟨j.1, by omega⟩ : Fin (k + 0)))
          (fun _ _ => Finset.mem_univ _)
          (fun a1 _ a2 _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ => by
            have heq : (⟨j.1, by omega⟩ : Fin (k + 0)) = Fin.castAdd 0 j := Fin.ext rfl
            rw [heq, Fin.append_left])
      exact Fintype.linearIndependent_iff.mp hu_li _ hsum ⟨a.1, ha_lt⟩
    | succ d ih =>
      intro k hk u J hu_li hu_span hJ_in
      let Vh := Submodule.span ℚ (Set.range fun j : Fin r => vecQ (h j))
      let Vu := Submodule.span ℚ (Set.range fun a : Fin k => vecQ (u a))
      have hex : ∃ j₀ : Fin r, vecQ (h j₀) ∉ Vu := by
        by_contra hall
        push Not at hall
        have hle : Vh ≤ Vu := by
          rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hall j
        have hfr1 : Module.finrank ℚ Vh = r := by rw [finrank_span_eq_card hh_li, Fintype.card_fin]
        have hfr2 : Module.finrank ℚ Vu = k := by rw [finrank_span_eq_card hu_li, Fintype.card_fin]
        have hfr_le : Module.finrank ℚ Vh ≤ Module.finrank ℚ Vu := Submodule.finrank_mono hle
        omega
      obtain ⟨j₀, hj₀_not⟩ := hex
      have hj₀_notJ : j₀ ∉ J := fun hm => hj₀_not (hJ_in j₀ hm)
      let u1 : Fin (k + 1) → Fin n → ℤ := Fin.snoc u (h j₀)
      have hu1_li : LinearIndependent ℚ (fun a => vecQ (u1 a)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_castSucc] at hc
        have hlast : c (Fin.last k) = 0 := by
          by_contra hcne
          apply hj₀_not
          have h1 : vecQ (h j₀) = (-(c (Fin.last k))⁻¹) • ∑ i : Fin k, c i.castSucc • vecQ (u i) := by
            have h2 : c (Fin.last k) • vecQ (h j₀) = -(∑ i : Fin k, c i.castSucc • vecQ (u i)) :=
              eq_neg_of_add_eq_zero_right (by simpa [u1] using hc)
            rw [← inv_smul_smul₀ hcne (vecQ (h j₀)), h2, smul_neg, neg_smul]
          rw [h1]
          exact Submodule.smul_mem Vu _ (Submodule.sum_mem Vu fun i _ =>
            Submodule.smul_mem Vu _ (Submodule.subset_span ⟨i, rfl⟩))
        rw [hlast, zero_smul, add_zero] at hc
        have hinit : ∀ i : Fin k, c i.castSucc = 0 :=
          Fintype.linearIndependent_iff.mp hu_li _ (by simpa [u1] using hc)
        intro a; exact Fin.lastCases hlast hinit a
      have hu1_span : ∀ a : Fin (k + 1), vecQ (u1 a) ∈ Vh := fun a =>
        Fin.lastCases (by simpa [u1] using (Submodule.subset_span (Set.mem_range.mpr ⟨j₀, rfl⟩) : vecQ (h j₀) ∈ Vh))
          (fun i => by simpa [u1] using hu_span i) a
      have hVu_le : Vu ≤ Submodule.span ℚ (Set.range fun a : Fin (k + 1) => vecQ (u1 a)) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, by simp [u1]⟩
      obtain ⟨J1, hdisj1, hcard1, hli1⟩ := ih (k + 1) (by omega) u1 (insert j₀ J) hu1_li hu1_span
        (fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hjJ
          · exact Submodule.subset_span ⟨Fin.last k, by simp [u1]⟩
          · exact hVu_le (hJ_in j hjJ))
      have hj₀_notJ1 : j₀ ∉ J1 := fun hm => Finset.disjoint_left.mp hdisj1 (Finset.mem_insert_self j₀ J) hm
      refine ⟨insert j₀ J1, ?_, by rw [Finset.card_insert_of_notMem hj₀_notJ1, hcard1], fun e' => ?_⟩
      · rw [Finset.disjoint_insert_right]
        exact ⟨hj₀_notJ, Finset.disjoint_of_subset_left (Finset.subset_insert j₀ J) hdisj1⟩
      · -- Permute `e'` so `j₀` is at index `0`, then reuse `hli1`!
        let idx₀ : Fin (d + 1) := e'.symm ⟨j₀, Finset.mem_insert_self j₀ J1⟩
        let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 idx₀
        let e1 : Fin d ≃ J1 :=
          { toFun := fun i =>
              let p := e' (σ i.succ)
              ⟨p.1, by
                have hne : p ≠ ⟨j₀, Finset.mem_insert_self j₀ J1⟩ := by
                  intro heq
                  have h1 : σ i.succ = idx₀ := e'.injective (heq.trans (e'.apply_symm_apply _).symm)
                  have h2 := congrArg σ.symm h1
                  rw [Equiv.symm_apply_apply] at h2
                  have h3 : σ.symm idx₀ = 0 := by simp [σ]
                  exact Fin.succ_ne_zero i (h2.trans h3)
                exact (Finset.mem_insert.mp p.2).resolve_left (fun h => hne (Subtype.ext h))⟩
            invFun := fun q =>
              let idx := σ.symm (e'.symm ⟨q.1, Finset.mem_insert_of_mem q.2⟩)
              idx.pred (by
                intro h0
                have h1 := congrArg σ h0
                dsimp only [idx] at h1
                rw [Equiv.apply_symm_apply] at h1
                simp only [σ, Equiv.swap_apply_left] at h1
                have h2 := congrArg e' h1
                simp only [idx₀, Equiv.apply_symm_apply] at h2
                have h3 : q.1 = j₀ := congrArg Subtype.val h2
                exact hj₀_notJ1 (h3 ▸ q.2))
            left_inv := fun i => by
              ext; dsimp
              rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              simp
            right_inv := fun q => by
              ext; dsimp
              have hne0 : σ.symm (e'.symm ⟨q.1, Finset.mem_insert_of_mem q.2⟩) ≠ 0 := by
                intro h0; have h1 := congrArg σ h0
                simp only [Equiv.apply_symm_apply, σ, Equiv.swap_apply_left] at h1
                have h2 := congrArg e' h1
                simp only [idx₀, Equiv.apply_symm_apply] at h2
                have h3 : q.1 = j₀ := congrArg Subtype.val h2
                exact hj₀_notJ1 (h3 ▸ q.2)
              rw [Fin.succ_pred _ hne0, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
        have hli_shifted := hli1 e1
        -- Build bijection `π : Fin (k + (d + 1)) ≃ Fin ((k + 1) + d)` matching the exact vectors!
        let fπ : Fin k ⊕ Fin (d + 1) → Fin ((k + 1) + d) := fun s =>
          match s with
          | Sum.inl i => Fin.castAdd d i.castSucc
          | Sum.inr j =>
            if hj : j = 0 then Fin.castAdd d (Fin.last k)
            else Fin.natAdd (k + 1) (j.pred hj)
        let π : Fin (k + (d + 1)) ≃ Fin ((k + 1) + d) :=
          (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin k)) σ.symm)).trans
            (Equiv.ofBijective fπ (by
              constructor
              · intro s₁ s₂ heq
                cases s₁ with
                | inl i₁ =>
                  cases s₂ with
                  | inl i₂ =>
                    dsimp only [fπ] at heq
                    have := congrArg Fin.val heq; simp at this; exact congrArg Sum.inl (Fin.ext this)
                  | inr j₂ =>
                    dsimp only [fπ] at heq
                    by_cases h2 : j₂ = 0 <;> simp only [h2, ↓reduceDIte] at heq
                    · have := congrArg Fin.val heq; simp at this; omega
                    · have := congrArg Fin.val heq; simp at this; omega
                | inr j₁ =>
                  cases s₂ with
                  | inl i₂ =>
                    dsimp only [fπ] at heq
                    by_cases h1 : j₁ = 0 <;> simp only [h1, ↓reduceDIte] at heq
                    · have := congrArg Fin.val heq; simp at this; omega
                    · have := congrArg Fin.val heq; simp at this; omega
                  | inr j₂ =>
                    dsimp only [fπ] at heq
                    by_cases h1 : j₁ = 0 <;> by_cases h2 : j₂ = 0 <;> simp only [h1, h2, ↓reduceDIte] at heq
                    · rw [h1, h2]
                    · have := congrArg Fin.val heq; simp at this; omega
                    · have := congrArg Fin.val heq; simp at this; omega
                    · have := congrArg Fin.val heq; simp only [Fin.val_natAdd] at this
                      have hpred : j₁.pred h1 = j₂.pred h2 := Fin.ext (by omega)
                      have := congrArg Fin.succ hpred
                      simp only [Fin.succ_pred] at this; rw [this]
              · intro y
                by_cases hy : y.1 < k
                · exact ⟨Sum.inl ⟨y.1, hy⟩, Fin.ext (by simp [fπ])⟩
                · by_cases hyk : y.1 = k
                  · exact ⟨Sum.inr 0, Fin.ext (by simp [fπ, hyk])⟩
                  · refine ⟨Sum.inr ⟨y.1 - k, by omega⟩, ?_⟩
                    have hne : (⟨y.1 - k, by omega⟩ : Fin (d + 1)) ≠ 0 := fun h => by
                      have := congrArg Fin.val h; dsimp at this; omega
                    dsimp only [fπ]; simp only [hne, ↓reduceDIte]
                    exact Fin.ext (by simp; omega)))
        have hcomp : (fun a : Fin (k + (d + 1)) => vecQ (Fin.append u (fun i => h (e' i).1) a)) =
            (fun b : Fin ((k + 1) + d) => vecQ (Fin.append u1 (fun i => h (e1 i).1) b)) ∘ π := by
          funext a
          simp only [Function.comp_apply, π, Equiv.trans_apply]
          change vecQ (Fin.append u (fun i => h (e' i).1) a) =
            vecQ (Fin.append u1 (fun i => h (e1 i).1)
              (fπ ((Equiv.refl (Fin k)).sumCongr σ.symm (finSumFinEquiv.symm a))))
          cases hs : finSumFinEquiv.symm a with
          | inl i =>
            have ha : a = Fin.castAdd (d + 1) i := by
              have h1 := congrArg finSumFinEquiv hs
              rw [Equiv.apply_symm_apply] at h1
              exact h1.trans (finSumFinEquiv_apply_left i)
            rw [ha, Fin.append_left]
            simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, fπ, Fin.append_left, u1, Fin.snoc_castSucc]
          | inr j =>
            have ha : a = Fin.natAdd k j := by
              have h1 := congrArg finSumFinEquiv hs
              rw [Equiv.apply_symm_apply] at h1
              exact h1.trans (finSumFinEquiv_apply_right j)
            rw [ha, Fin.append_right]
            simp only [Equiv.sumCongr_apply, Sum.map_inr, fπ]
            split_ifs with hj0
            · rw [Fin.append_left]; simp only [u1, Fin.snoc_last]
              have hjeq : j = idx₀ := by
                have := congrArg σ hj0; simpa [σ] using this
              rw [hjeq]; simp [idx₀]
            · rw [Fin.append_right]
              change vecQ (h (e' j).1) = vecQ (h (e' (σ (((Equiv.symm σ) j).pred hj0).succ)).1)
              rw [Fin.succ_pred _ hj0, Equiv.apply_symm_apply]
        rw [hcomp]
        exact hli_shifted.comp π π.injective
  obtain ⟨J, _, hJ_card, hJ_li⟩ := hpick (r - m) m (by omega) w ∅ hw_li hw_span (by simp)
  let e : Fin (r - m) ↪o Fin r := J.orderEmbOfFin hJ_card
  let eEquiv : Fin (r - m) ≃ J :=
    { toFun := fun i => ⟨e i, Finset.orderEmbOfFin_mem J hJ_card i⟩
      invFun := fun q => (J.orderIsoOfFin hJ_card).symm q
      left_inv := fun i => (J.orderIsoOfFin hJ_card).symm_apply_apply i
      right_inv := fun q => (J.orderIsoOfFin hJ_card).apply_symm_apply q }
  refine ⟨e, hJ_li eEquiv, ?_⟩
  · -- Prove `(e i).1 ≤ m + i.1` by downward induction on `r - m - 1 - i.1`!
    have hdown : ∀ (k : ℕ) (i : Fin (r - m)), r - m - 1 - i.1 = k → (e i).1 + k ≤ r - 1 := by
      intro k; induction k with
      | zero => intro i _; have := (e i).2; omega
      | succ k ih =>
        intro i hi
        have hnext_lt : i.1 + 1 < r - m := by omega
        have hlt : (e i).1 < (e ⟨i.1 + 1, hnext_lt⟩).1 :=
          e.strictMono (Fin.lt_def.mpr (by dsimp; omega))
        have h2 := ih ⟨i.1 + 1, hnext_lt⟩ (by dsimp; omega)
        omega
    intro i
    have h1 := hdown (r - m - 1 - i.1) i rfl
    omega

/-- **Schur `m = 1` Coset Cap or Low-Determinant Dual Sublattice (`schur_m1_or_low_det`):**
If NO `r`-tuple (`3 ≤ r ≤ 8`) in `ternaryRels v` has `LinearIndependent ℝ` and `det Gram ≤ Dmax r`,
then for every `W0`, `2 ≤ k ≤ R`, `kw0 = countLe seq W0`, the number of odd cosets in
`oddCosets(h 0 .. h (k-1)) \ {suppVec (h 0)}` realized in `O` with weight `≤ W0` is
`≤ schurCapK seq Dmax s1 W0 k kw0`! -/
theorem schur_m1_or_low_det {R n : ℕ} (hRn : R ≤ n) (hR8 : R ≤ 8) {v : Fin n → ℕ}
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (Dmax : ℕ → ℕ)
    (hno_det : ∀ (r : ℕ), 3 ≤ r → r ≤ 8 →
      ∀ (g : Fin r → Fin n → ℤ), (∀ a, g a ∈ ternaryRels v) →
        LinearIndependent ℝ (fun a => vecR (g a)) →
        (Dmax r : ℝ) < (gramMat (fun a => vecR (g a))).det)
    (W0 k : ℕ) (hk2 : 2 ≤ k) (hkR : k ≤ R) :
    let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
    let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
    let s1 := l1Weight (h ⟨0, by omega⟩)
    let kw0 := countLe seq W0
    let Lk := oddCosets (fun a : Fin k => h ⟨a.1, by omega⟩)
    (Lk.filter fun u => u ≠ suppVec (h ⟨0, by omega⟩) ∧
      ∃ x ∈ O, suppVec x = u ∧ l1Weight x ≤ W0).card ≤
      schurCapK seq Dmax s1 W0 k kw0 := by
  classical
  intro O seq s1 kw0 Lk
  let hk : Fin k → Fin n → ℤ := fun a => h ⟨a.1, by omega⟩
  have hk_li : LinearIndependent ℚ (fun a => vecQ (hk a)) :=
    hh_li.comp (fun a : Fin k => (⟨a.1, by omega⟩ : Fin R))
      (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
  have hh0_O := hh_O ⟨0, by omega⟩
  have hh0_rel : h ⟨0, by omega⟩ ∈ ternaryRels v := (Finset.mem_filter.mp hh0_O).1
  have hh0_box : h ⟨0, by omega⟩ ∈ ternaryBox n := mem_ternaryBox.mpr (mem_ternaryRels.mp hh0_rel).1
  have hh0_odd : Odd (l1Weight (h ⟨0, by omega⟩)) := (Finset.mem_filter.mp hh0_O).2
  have hh0_in_k : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (hk a)) :=
    Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
  have hLk_card : Lk.card = 2 ^ (k - 1) :=
    card_oddCosets_eq (by omega) (by omega) hk_li hh0_in_k ((mod2Parity_eq_one_iff_odd hh0_box).mpr hh0_odd)
  have hu0_mem : suppVec (h ⟨0, by omega⟩) ∈ Lk :=
    mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨h ⟨0, by omega⟩, hh0_in_k, rfl⟩,
      (mod2Parity_eq_one_iff_odd hh0_box).mpr hh0_odd⟩
  let S := Lk.filter fun u => u ≠ suppVec (h ⟨0, by omega⟩) ∧
    ∃ x ∈ O, suppVec x = u ∧ l1Weight x ≤ W0
  have hS_le_tot : S.card ≤ 2 ^ (k - 1) - 1 := by
    have hsub : S ⊆ Lk.erase (suppVec (h ⟨0, by omega⟩)) := by
      intro u hu
      have hf := Finset.mem_filter.mp hu
      exact Finset.mem_erase.mpr ⟨hf.2.1, hf.1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu0_mem, hLk_card] at hc
    exact hc
  -- Split `S` into `mod2Dot u u0 = 0` (at most `2^(k-2)`) and `mod2Dot u u0 = 1` (`Q`)!
  let S0 := S.filter fun u => mod2Dot u (suppVec (h ⟨0, by omega⟩)) = 0
  let Q := S.filter fun u => mod2Dot u (suppVec (h ⟨0, by omega⟩)) = 1
  have hS_split : S.card = S0.card + Q.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext u; simp only [S0, Q, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hu; rcases zmod2_cases (mod2Dot u (suppVec (h ⟨0, by omega⟩))) with hz | hz <;> simp [hu, hz]
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · rw [Finset.disjoint_left]; intro u h1 h2
      have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; exact absurd e2 (by decide)
  have hS0_le : S0.card ≤ 2 ^ (k - 2) := by
    have hsub : S0 ⊆ Lk.filter fun u => mod2Dot u (suppVec (h ⟨0, by omega⟩)) = 0 := by
      intro u hu; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1, (Finset.mem_filter.mp hu).2⟩
    exact le_trans (Finset.card_le_card hsub)
      (card_oddCosets_dot_zero_le hk2 (by omega) hk_li hh0_box hh0_in_k hh0_odd)
  -- Unfold `schurCapK`
  change S.card ≤ schurCapK seq Dmax s1 W0 k kw0
  unfold schurCapK
  have hk2_ble : Nat.ble 2 k = true := (ble_iff 2 k).mpr hk2
  simp only [hk2_ble, ↓reduceIte, natMin_eq, pow2_eq (by omega : k - 1 ≤ 8),
    pow2_eq (by omega : k - 2 ≤ 8)]
  cases hfind : findNatRange (fun t => schurKills seq Dmax s1 W0 k t kw0) 1 (k - 1) with
  | none =>
    dsimp only
    exact le_min hS_le_tot (by omega)
  | some t =>
    dsimp only
    obtain ⟨ht1, htk, hkills⟩ := findNatRange_spec _ 1 (k - 1) t hfind
    have ht_lt : t < k := by omega
    rw [pow2_eq (by omega : t - 1 ≤ 8)]
    refine le_min hS_le_tot ?_
    -- Show `Q.card ≤ 2^(t - 1) - 1` by contradiction using `schurKills`!
    suffices hQ_le : Q.card ≤ 2 ^ (t - 1) - 1 by omega
    by_contra hQ_big
    push Not at hQ_big
    have hQ_ge : 2 ^ (t - 1) ≤ Q.card := by
      have : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by omega); omega
    -- Extract `r` from `schurKills`
    unfold schurKills at hkills
    have hlenR : seq.length = R := by simp [seq]
    rw [hlenR, natMax_eq, natMax_eq] at hkills
    set loR := max (max k kw0) 3
    cases hlo : Nat.ble loR R
    · simp [hlo] at hkills
    · have hloR : loR ≤ R := (ble_iff loR R).mp hlo
      simp only [hlo, ↓reduceIte] at hkills
      obtain ⟨r, hr_lo, hr_lt, hdet_chk⟩ := anyNatRange_spec _ loR (R - loR + 1) hkills
      have hrR : r ≤ R := by omega
      have hr3 : 3 ≤ r := le_trans (le_max_right _ _) hr_lo
      have hrk : k ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr_lo
      have hrkw0 : kw0 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr_lo
      have hdet_nat : (s1 * W0 - 1) ^ t * prodSliceGo seq 0 (t + 1) r 1 ≤ Dmax r * s1 ^ (t - 1) :=
        (ble_iff _ _).mp hdet_chk
      -- Choose representative `rep u ∈ O` for each `u ∈ Q`
      have hrep_ex : ∀ u ∈ Q, ∃ x ∈ O, suppVec x = u ∧ l1Weight x ≤ W0 := fun u hu =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.2
      -- Inductively pick `t` vectors `b : Fin t → Fin n → ℤ` from `Q` so `Fin.cons (h 0) b` is `ℚ`-LI!
      have hpick_t : ∀ (m : ℕ), m ≤ t →
          ∃ b : Fin m → Fin n → ℤ,
            (∀ i : Fin m, b i ∈ O ∧ suppVec (b i) ∈ Q ∧ l1Weight (b i) ≤ W0) ∧
            LinearIndependent ℚ (fun a : Fin (m + 1) =>
              vecQ ((Fin.cons (h ⟨0, by omega⟩) b : Fin (m + 1) → Fin n → ℤ) a)) := by
        intro m; induction m with
        | zero =>
          intro _
          refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
          rw [Fintype.linearIndependent_iff]
          intro c hc a
          have ha0 : a = 0 := Fin.eq_zero a
          subst ha0
          rw [Fin.sum_univ_one] at hc
          have hne0 : vecQ (h ⟨0, by omega⟩) ≠ 0 := by
            intro h0
            have hz : h ⟨0, by omega⟩ = 0 := by
              funext i; have := congrFun h0 i; dsimp [vecQ] at this; exact_mod_cast this
            rw [hz, l1Weight_zero] at hh0_odd; exact Nat.not_odd_zero hh0_odd
          exact (smul_eq_zero.mp (by simpa using hc)).resolve_right hne0
        | succ m ih =>
          intro hmt
          obtain ⟨b, hb_props, hb_li⟩ := ih (by omega)
          let w : Fin (m + 1) → Fin n → ℤ := Fin.cons (h ⟨0, by omega⟩) b
          have hw_card : (oddCosets w).card = 2 ^ m := by
            have h0m : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin (m + 1) => vecQ (w a)) :=
              Submodule.subset_span ⟨0, rfl⟩
            exact card_oddCosets_eq (by omega) (by omega) hb_li h0m
              ((mod2Parity_eq_one_iff_odd hh0_box).mpr hh0_odd)
          have hu0_in_w : suppVec (h ⟨0, by omega⟩) ∈ oddCosets w :=
            mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨h ⟨0, by omega⟩, Submodule.subset_span ⟨0, rfl⟩, rfl⟩,
              (mod2Parity_eq_one_iff_odd hh0_box).mpr hh0_odd⟩
          have hu0_not_Q : suppVec (h ⟨0, by omega⟩) ∉ Q := fun hm =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1 rfl
          have hQ_sdiff_pos : 0 < (Q \ oddCosets w).card := by
            have hsub : Q ∩ oddCosets w ⊆ (oddCosets w).erase (suppVec (h ⟨0, by omega⟩)) := by
              intro u hu
              have ⟨huQ, huW⟩ := Finset.mem_inter.mp hu
              exact Finset.mem_erase.mpr ⟨fun heq => hu0_not_Q (heq ▸ huQ), huW⟩
            have hcap : (Q ∩ oddCosets w).card ≤ 2 ^ m - 1 := by
              have := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hu0_in_w, hw_card] at this; exact this
            have hpow_le : 2 ^ m ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have h1pow : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
            have hcard_sdiff := Finset.card_sdiff_add_card_inter Q (oddCosets w)
            omega
          obtain ⟨u, hu_sdiff⟩ := Finset.card_pos.mp hQ_sdiff_pos
          have huQ : u ∈ Q := (Finset.mem_sdiff.mp hu_sdiff).1
          have hu_notW : u ∉ oddCosets w := (Finset.mem_sdiff.mp hu_sdiff).2
          obtain ⟨x, hxO, hxu, hxW0⟩ := hrep_ex u huQ
          have hx_notSpan : vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin (m + 1) => vecQ (w a)) := by
            intro hin
            apply hu_notW
            have hbox : x ∈ ternaryBox n := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
            exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hin, hxu⟩,
              hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
          let b' : Fin (m + 1) → Fin n → ℤ := Fin.snoc b x
          refine ⟨b', fun i => Fin.lastCases (by simpa [b'] using ⟨hxO, hxu.symm ▸ huQ, hxW0⟩)
            (fun j => by simpa [b'] using hb_props j) i, ?_⟩
          have hcons_eq : (Fin.cons (h ⟨0, by omega⟩) b' : Fin (m + 2) → Fin n → ℤ) =
              (Fin.snoc w x : Fin (m + 2) → Fin n → ℤ) := by
            funext a
            refine Fin.cases ?_ (fun j => ?_) a
            · simp [b', w]
            · refine Fin.lastCases ?_ (fun j' => ?_) j
              · simp [b', w]
              · dsimp only [b', w]
                rw [Fin.cons_succ, Fin.snoc_castSucc,
                  show j'.castSucc.succ = j'.succ.castSucc from Fin.ext rfl,
                  Fin.snoc_castSucc, Fin.cons_succ]
          rw [hcons_eq]
          rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [Fin.sum_univ_castSucc] at hc
          have hlast : c (Fin.last (m + 1)) = 0 := by
            by_contra hcne
            apply hx_notSpan
            have h1 : vecQ x = (-(c (Fin.last (m + 1)))⁻¹) • ∑ i : Fin (m + 1), c i.castSucc • vecQ (w i) := by
              have h2 : c (Fin.last (m + 1)) • vecQ x = -(∑ i : Fin (m + 1), c i.castSucc • vecQ (w i)) :=
                eq_neg_of_add_eq_zero_right (by simpa using hc)
              rw [← inv_smul_smul₀ hcne (vecQ x), h2, smul_neg, neg_smul]
            rw [h1]
            exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
          rw [hlast, zero_smul, add_zero] at hc
          have hinit : ∀ i : Fin (m + 1), c i.castSucc = 0 :=
            Fintype.linearIndependent_iff.mp hb_li _ (by simpa using hc)
          intro a; exact Fin.lastCases hlast hinit a
      obtain ⟨b, hb_props, hb_li⟩ := hpick_t t le_rfl
      -- Every `b i` lies in `V_r` (since `l1Weight (b i) ≤ W0` ⇒ `vecQ (b i) ∈ V_{kw0} ≤ V_r`!)
      let hr_vec : Fin r → Fin n → ℤ := fun a => h ⟨a.1, by omega⟩
      have hr_li : LinearIndependent ℚ (fun a => vecQ (hr_vec a)) :=
        hh_li.comp (fun a : Fin r => (⟨a.1, by omega⟩ : Fin R))
          (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
      have hw_in_Vr : ∀ a : Fin (t + 1),
          vecQ ((Fin.cons (h ⟨0, by omega⟩) b : Fin (t + 1) → Fin n → ℤ) a) ∈
            Submodule.span ℚ (Set.range fun j : Fin r => vecQ (hr_vec j)) := by
        intro a
        refine Fin.cases ?_ (fun i => ?_) a
        · exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
        · obtain ⟨_, hkw_in⟩ := mem_span_countLe_of_greedy hh_mono hh_span hh_greedy (hb_props i).1 (hb_props i).2.2
          refine Submodule.span_mono ?_ hkw_in
          rintro _ ⟨j, rfl⟩
          dsimp only [kw0, seq] at hrkw0
          exact ⟨⟨j.1, by omega⟩, rfl⟩
      -- Extend `Fin.cons (h 0) b` to `r` `ℚ`-LI vectors in `ternaryRels v` using `exists_steinitz_extend`!
      obtain ⟨e, he_li, he_idx⟩ := exists_steinitz_extend (by omega : t + 1 ≤ r) hr_li hb_li hw_in_Vr
      let castEq : (t + 1) + (r - (t + 1)) = r := by omega
      let g : Fin r → Fin n → ℤ := fun a =>
        Fin.append (Fin.cons (h ⟨0, by omega⟩) b : Fin (t + 1) → Fin n → ℤ) (fun i => hr_vec (e i)) (Fin.cast castEq.symm a)
      have hg_rels : ∀ a : Fin r, g a ∈ ternaryRels v := by
        intro a
        dsimp only [g]
        generalize hb' : Fin.cast castEq.symm a = idx
        refine Fin.addCases (fun j => ?_) (fun i => ?_) idx
        · rw [Fin.append_left]
          refine Fin.cases hh0_rel (fun i' => (Finset.mem_filter.mp (hb_props i').1).1) j
        · rw [Fin.append_right]
          exact (Finset.mem_filter.mp (hh_O ⟨(e i).1, by omega⟩)).1
      have hg_liQ : LinearIndependent ℚ (fun a : Fin r => vecQ (g a)) :=
        he_li.comp (Fin.cast castEq.symm) (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
      have hg_liR : LinearIndependent ℝ (fun a : Fin r => vecR (g a)) :=
        linearIndependent_real_of_rat hg_liQ
      -- Apply `gramMat_det_le_schur_first` to `g` (pivoting on `g 0 = h 0`)!
      let g' : Fin ((r - 1) + 1) → Fin n → ℤ := fun a => g ⟨a.1, by omega⟩
      have hg'_0 : g' 0 = h ⟨0, by omega⟩ := by
        dsimp only [g', g]
        have heq : Fin.cast castEq.symm (⟨(0 : Fin ((r - 1) + 1)).1, by omega⟩ : Fin r) =
            Fin.castAdd (r - (t + 1)) 0 := Fin.ext rfl
        rw [heq, Fin.append_left]; rfl
      have hdet_eq : (gramMat (fun a : Fin r => vecR (g a))).det =
          (gramMat (fun a : Fin ((r - 1) + 1) => vecR (g' a))).det := by
        let eqR : Fin ((r - 1) + 1) ≃ Fin r := finCongr (by omega)
        have hre : gramMat (fun a : Fin ((r - 1) + 1) => vecR (g' a)) =
            Matrix.reindex eqR.symm eqR.symm (gramMat (fun a : Fin r => vecR (g a))) := by
          ext a b; rfl
        rw [hre, Matrix.det_reindex_self]
      have hg'0_ne : vecR (g' 0) ≠ 0 := by
        intro h0; rw [hg'_0] at h0
        have hz : h ⟨0, by omega⟩ = 0 := by
          funext i; have := congrFun h0 i; dsimp [vecR] at this; exact_mod_cast this
        rw [hz, l1Weight_zero] at hh0_odd; exact Nat.not_odd_zero hh0_odd
      have hschur := gramMat_det_le_schur_first (fun a : Fin ((r - 1) + 1) => vecR (g' a)) hg'0_ne
      rw [← hdet_eq, hg'_0, normSq_vecR_eq_l1Weight hh0_box] at hschur
      have hs1_pos : (0 : ℝ) < (s1 : ℝ) := by
        have hpos : 0 < s1 := by
          by_contra h0; push Not at h0
          have hs0 : l1Weight (h ⟨0, by omega⟩) = 0 := by omega
          rw [hs0] at hh0_odd; exact Nat.not_odd_zero hh0_odd
        exact Nat.cast_pos.mpr hpos
      have hs1_ge1 : 1 ≤ s1 := by
        by_contra h0; push Not at h0
        have hs0 : l1Weight (h ⟨0, by omega⟩) = 0 := by omega
        rw [hs0] at hh0_odd; exact Nat.not_odd_zero hh0_odd
      have hW0_ge1 : 1 ≤ W0 := by
        have h0_in_b := (hb_props ⟨0, by omega⟩).2.2
        have hb0_odd := (Finset.mem_filter.mp (hb_props ⟨0, by omega⟩).1).2
        have hb0_pos : 1 ≤ l1Weight (b ⟨0, by omega⟩) := by
          by_contra h0; push Not at h0
          have : l1Weight (b ⟨0, by omega⟩) = 0 := by omega
          rw [this] at hb0_odd; exact Nat.not_odd_zero hb0_odd
        omega
      -- Split product over `j : Fin (r - 1)` into `j.1 < t` (from `b`) and `t ≤ j.1` (from `h ∘ e`)!
      have hprod_bound :
          ∏ j : Fin (r - 1), (normSq (vecR (g' j.succ)) - (dotVec (vecR (g' j.succ)) (vecR (h ⟨0, by omega⟩))) ^ 2 / (s1 : ℝ)) ≤
            (((s1 * W0 - 1 : ℕ) : ℝ) / (s1 : ℝ)) ^ t *
              ((prodSliceGo seq 0 (t + 1) r 1 : ℕ) : ℝ) := by
        -- Upper bound each factor!
        let f : Fin (r - 1) → ℝ := fun j =>
          if hjt : j.1 < t then ((s1 * W0 - 1 : ℕ) : ℝ) / (s1 : ℝ)
          else (l1Weight (h ⟨j.1 + 1, by omega⟩) : ℝ)
        have hfac_le : ∀ j : Fin (r - 1),
            normSq (vecR (g' j.succ)) - (dotVec (vecR (g' j.succ)) (vecR (h ⟨0, by omega⟩))) ^ 2 / (s1 : ℝ) ≤ f j := by
          intro j
          dsimp only [f]
          split_ifs with hjt
          · -- `g' j.succ = b ⟨j.1, hjt⟩`!
            have hgj : g' j.succ = b ⟨j.1, hjt⟩ := by
              dsimp only [g', g]
              have heq : Fin.cast castEq.symm (⟨j.succ.1, by omega⟩ : Fin r) =
                  Fin.castAdd (r - (t + 1)) (⟨j.1 + 1, by omega⟩ : Fin (t + 1)) := Fin.ext rfl
              rw [heq, Fin.append_left]; rfl
            rw [hgj]
            have hbp := hb_props ⟨j.1, hjt⟩
            have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hbp.1).1).1
            rw [normSq_vecR_eq_l1Weight hbox]
            have hdot1 : (1 : ℝ) ≤ (dotVec (vecR (b ⟨j.1, hjt⟩)) (vecR (h ⟨0, by omega⟩))) ^ 2 :=
              abs_dotVec_ge_one_of_mod2Dot_one (Finset.mem_filter.mp hbp.2.1).2
            have hW_le : (l1Weight (b ⟨j.1, hjt⟩) : ℝ) ≤ (W0 : ℝ) := by exact_mod_cast hbp.2.2
            have hdiv_ge : 1 / (s1 : ℝ) ≤ (dotVec (vecR (b ⟨j.1, hjt⟩)) (vecR (h ⟨0, by omega⟩))) ^ 2 / (s1 : ℝ) :=
              div_le_div_of_nonneg_right hdot1 (le_of_lt hs1_pos)
            have hsub_cast : ((s1 * W0 - 1 : ℕ) : ℝ) = (s1 : ℝ) * (W0 : ℝ) - 1 := by
              have h1 : 1 ≤ s1 * W0 := Nat.mul_le_mul hs1_ge1 hW0_ge1
              rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]
            rw [hsub_cast, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hs1_pos)]
            linarith
          · -- `g' j.succ = h (e ⟨j.1 - t, _⟩)`!
            have hgj : g' j.succ = hr_vec (e ⟨j.1 - t, by omega⟩) := by
              dsimp only [g', g]
              have heq : Fin.cast castEq.symm (⟨j.succ.1, by omega⟩ : Fin r) =
                  Fin.natAdd (t + 1) (⟨j.1 - t, by omega⟩ : Fin (r - (t + 1))) := Fin.ext (by simp; omega)
              rw [heq, Fin.append_right]
            rw [hgj]
            have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨(e ⟨j.1 - t, by omega⟩).1, by omega⟩)).1).1
            rw [normSq_vecR_eq_l1Weight hbox]
            have hsq_nn : 0 ≤ (dotVec (vecR (hr_vec (e ⟨j.1 - t, by omega⟩))) (vecR (h ⟨0, by omega⟩))) ^ 2 / (s1 : ℝ) := by
              positivity
            have hidx_le : (e ⟨j.1 - t, by omega⟩).1 ≤ j.1 + 1 := by
              have := he_idx ⟨j.1 - t, by omega⟩; dsimp at this; omega
            have hwt_le : l1Weight (hr_vec (e ⟨j.1 - t, by omega⟩)) ≤ l1Weight (h ⟨j.1 + 1, by omega⟩) :=
              hh_mono ⟨(e ⟨j.1 - t, by omega⟩).1, by omega⟩ ⟨j.1 + 1, by omega⟩ (Fin.le_iff_val_le_val.mpr hidx_le)
            have hwt_leR : (l1Weight (hr_vec (e ⟨j.1 - t, by omega⟩)) : ℝ) ≤ (l1Weight (h ⟨j.1 + 1, by omega⟩) : ℝ) := by
              exact_mod_cast hwt_le
            linarith
        have hfac_nn : ∀ j : Fin (r - 1),
            0 ≤ normSq (vecR (g' j.succ)) - (dotVec (vecR (g' j.succ)) (vecR (h ⟨0, by omega⟩))) ^ 2 / (s1 : ℝ) := by
          intro j
          have hcs := cauchy_schwarz_sq (vecR (g' j.succ)) (vecR (h ⟨0, by omega⟩))
          rw [normSq_vecR_eq_l1Weight hh0_box] at hcs
          rw [sub_nonneg, div_le_iff₀ hs1_pos]; exact hcs
        have hprod1 : ∏ j : Fin (r - 1), (normSq (vecR (g' j.succ)) - (dotVec (vecR (g' j.succ)) (vecR (h ⟨0, by omega⟩))) ^ 2 / (s1 : ℝ)) ≤
            ∏ j : Fin (r - 1), f j :=
          prod_le_prod_nonneg Finset.univ (fun j _ => hfac_nn j) (fun j _ => hfac_le j)
        -- Evaluate `∏ j, f j`!
        have hf_eq : ∏ j : Fin (r - 1), f j =
            (((s1 * W0 - 1 : ℕ) : ℝ) / (s1 : ℝ)) ^ t * ((prodSliceGo seq 0 (t + 1) r 1 : ℕ) : ℝ) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (r - 1) => j.1 < t)]
          congr 1
          · have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin (r - 1) => j.1 < t), f j =
                ∏ _j ∈ Finset.univ.filter (fun j : Fin (r - 1) => j.1 < t),
                  (((s1 * W0 - 1 : ℕ) : ℝ) / (s1 : ℝ)) :=
              Finset.prod_congr rfl fun j hj => by dsimp only [f]; simp [(Finset.mem_filter.mp hj).2]
            rw [h1, Finset.prod_const]
            have hcard : (Finset.univ.filter (fun j : Fin (r - 1) => j.1 < t)).card = t := by
              have hbij : (Finset.univ.filter (fun j : Fin (r - 1) => j.1 < t)).card = (Finset.univ : Finset (Fin t)).card :=
                Finset.card_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
                  (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
              rw [hbij]; simp
            rw [hcard]
          · dsimp only [seq]
            rw [prodSliceGo_ofFn, Nat.cast_prod]
            refine Finset.prod_bij (fun j hj => (⟨j.1 + 1, by omega⟩ : Fin R))
              (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩)
              (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
              (fun a ha => ⟨⟨a.1 - 1, by have := (Finset.mem_filter.mp ha).2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp ha).2; dsimp; omega⟩,
                Fin.ext (by have := (Finset.mem_filter.mp ha).2; dsimp; omega)⟩)
              (fun j hj => by
                have hnot : ¬ j.1 < t := (Finset.mem_filter.mp hj).2
                dsimp only [f]; simp [hnot])
        exact le_trans hprod1 (le_of_eq hf_eq)
      -- Combine `hschur`, `hprod_bound`, `hdet_nat`, and `hno_det` for contradiction!
      have hdet_le : (gramMat (fun a : Fin r => vecR (g a))).det ≤ (Dmax r : ℝ) := by
        have hstep1 := le_trans hschur (mul_le_mul_of_nonneg_left hprod_bound (le_of_lt hs1_pos))
        have hdet_R : (((s1 * W0 - 1 : ℕ) : ℝ) ^ t) * ((prodSliceGo seq 0 (t + 1) r 1 : ℕ) : ℝ) ≤
            (Dmax r : ℝ) * (s1 : ℝ) ^ (t - 1) := by exact_mod_cast hdet_nat
        have hpow_id : (s1 : ℝ) * ((((s1 * W0 - 1 : ℕ) : ℝ) / (s1 : ℝ)) ^ t *
            ((prodSliceGo seq 0 (t + 1) r 1 : ℕ) : ℝ)) =
            (((s1 * W0 - 1 : ℕ) : ℝ) ^ t * ((prodSliceGo seq 0 (t + 1) r 1 : ℕ) : ℝ)) /
              (s1 : ℝ) ^ (t - 1) := by
          have hs1_ne : (s1 : ℝ) ≠ 0 := ne_of_gt hs1_pos
          have hpow_s1 : (s1 : ℝ) ^ t = (s1 : ℝ) * (s1 : ℝ) ^ (t - 1) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm]
          rw [div_pow, hpow_s1]
          field_simp [hs1_ne]
        rw [hpow_id] at hstep1
        have hdiv_le : (((s1 * W0 - 1 : ℕ) : ℝ) ^ t * ((prodSliceGo seq 0 (t + 1) r 1 : ℕ) : ℝ)) /
            (s1 : ℝ) ^ (t - 1) ≤ (Dmax r : ℝ) :=
          (div_le_iff₀ (pow_pos hs1_pos _)).mpr hdet_R
        exact le_trans hstep1 hdiv_le
      have hgt := hno_det r hr3 (by omega) g hg_rels hg_liR
      linarith

/-! #### 4.8 Even-Elimination Master Inequality, `[3, 3, 3]` & General Soundness, and `exists_low_det_of_checkOddDP` -/

/-- Shared per-coset splitting bound for a nonempty odd coset `u` of weight `s`:
`∑_{x ∈ H_u} wfn (l1Weight x) ≤ ((a_s * δ + b_s) / dpScale) + ∑_{j ∈ js(s) ∩ G} |E_j| * wfn s`,
where `(a_s, b_s) = cosetEntry seq nOdd s1 gSet s`. -/
theorem cosetEntry_sound {R n : ℕ} (hn18 : n ≤ 18) (hR8 : R ≤ 8) (hRn : R ≤ n) {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hR_pos : 1 ≤ R)
    (gSet : List ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (u : Fin n → ZMod 2) (s : ℕ) (hs_odd : Odd s) (hs3 : 3 ≤ s) (hsn : s ≤ n)
    (H : Finset (Fin n → ℤ))
    (hH_sub : ∀ x ∈ H, x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hH_supp : ∀ x ∈ H, suppVec x = u)
    (hH_wt : ∀ x ∈ H, l1Weight x = s) :
    let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
    let s1 := l1Weight (h ⟨0, hR_pos⟩)
    let nOdd := buildNOdd seq n
    let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
    let E_wt : ℕ → Finset (Fin n → ℤ) := fun j =>
      (ternaryRels v).filter fun x => x ≠ 0 ∧ l1Weight x = j
    let entry := cosetEntry seq nOdd s1 gSet s
    ∑ x ∈ H, wfn (l1Weight x) ≤
      (((entry.1 : ℝ) * δ + (entry.2 : ℝ)) / (dpScale : ℝ)) +
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ s ∧ j ∈ gSet),
        ((E_wt j).card : ℝ) * wfn s := by
  classical
  intro seq s1 nOdd wfn E_wt entry
  have hwfn_nn : ∀ k, 0 ≤ wfn k := fun k => by dsimp only [wfn]; positivity
  by_cases hne : H.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀O := hH_sub x₀ hx₀
    have hx₀_wt : l1Weight x₀ = s := hH_wt x₀ hx₀
    -- Every `x ∈ O` has `s1 ≤ l1Weight x`!
    have hs1_le : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), s1 ≤ l1Weight x := by
      intro x hx
      apply hh_greedy ⟨0, hR_pos⟩ x hx
      have hbot : Submodule.span ℚ (Set.range fun a : Fin 0 => vecQ (h ⟨a.1, by omega⟩)) = ⊥ := by
        rw [Set.range_eq_empty, Submodule.span_empty]
      rw [hbot]; intro h0
      have hx0 : x = 0 := by funext i; have := congrFun h0 i; dsimp [vecQ] at this; exact_mod_cast this
      have hodd := (Finset.mem_filter.mp hx).2; rw [hx0, l1Weight_zero] at hodd; exact Nat.not_odd_zero hodd
    have hs1_le_s : s1 ≤ s := hx₀_wt ▸ hs1_le x₀ hx₀O
    have hkw_pos : 1 ≤ countLe seq s := by
      dsimp only [seq]; rw [countLe_ofFn]
      exact Finset.card_pos.mpr ⟨⟨0, hR_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1_le_s⟩⟩
    have hkw_le_R : countLe seq s ≤ R := by
      dsimp only [seq]; rw [countLe_ofFn]
      calc (Finset.univ.filter fun a : Fin R => l1Weight (h a) ≤ s).card
          ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = R := by simp
    -- Unfold `entry = cosetEntry seq nOdd s1 gSet s`
    set kw := countLe seq s
    have hkw_beq : Nat.beq kw 0 = false := by
      cases hb : Nat.beq kw 0; rfl; have := (beq_iff kw 0).mp hb; omega
    let nonG := if Nat.ble (s1 + 4) s then sumNonG nOdd gSet s (evenList (s - s1)) 0 else 0
    have hpow : pow2 (kw - 1) = 2 ^ (kw - 1) := pow2_eq (by omega)
    have hentry_eq : entry = (min (1 + nonG) (2 ^ (kw - 1)) * wScaledA s,
        min (1 + nonG) (2 ^ (kw - 1)) * wScaledB s) := by
      dsimp only [entry, cosetEntry]
      change (if Nat.beq kw 0 then (0, 0) else
        let mk := natMin (1 + nonG) (pow2 (kw - 1))
        (mk * wScaledA s, mk * wScaledB s)) = _
      rw [hkw_beq]; simp [natMin_eq, hpow]
    -- Bound 1 (Pivot): `H.card ≤ 2 * 2^(kw - 1)`
    have hpiv : H.card ≤ 2 * 2 ^ (kw - 1) := by
      have h1 := card_H_S_le_two_pow (fun a : Fin kw => vecQ (h ⟨a.1, by omega⟩)) u H
        (fun x hx => mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hH_sub x hx)).1).1)
        hH_supp
        (fun x hx => (mem_span_countLe_of_greedy hh_mono hh_span hh_greedy (hH_sub x hx) (le_of_eq (hH_wt x hx))).2)
      have h2k : 2 ^ kw = 2 * 2 ^ (kw - 1) := by
        have : kw = (kw - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      omega
    -- Bound 2 (Splitting): `H.card ≤ 2 * (1 + nonG) + ∑_{j ∈ js ∩ G} |E_j|`
    let Gfin : Finset ℕ := gSet.toFinset
    let jsG : Finset ℕ := (Finset.range (n + 1)).filter fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ s ∧ j ∈ gSet
    have hsplit_card : H.card ≤ 2 * (1 + nonG) + ∑ j ∈ jsG, (E_wt j).card := by
      have hsp := card_H_S_split_bound hv_pos hv_inj u s s1 hs_odd hs1_le H
        (fun x hx => (Finset.mem_filter.mp (hH_sub x hx)).1) hH_supp hH_wt Gfin
      dsimp only at hsp
      set js := (Finset.range (s + 1)).filter fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ s
      have hG_eq : js.filter (fun j => j ∈ Gfin) = jsG := by
        ext j
        simp only [js, jsG, Gfin, Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
        constructor
        · rintro ⟨⟨_, hev, h4, hjs⟩, hg⟩; exact ⟨by omega, hev, h4, hjs, hg⟩
        · rintro ⟨_, hev, h4, hjs, hg⟩; exact ⟨⟨by omega, hev, h4, hjs⟩, hg⟩
      rw [hG_eq] at hsp
      -- Show `∑_{j ∈ js \ Gfin} |O_{s - j}| ≤ 2 * nonG`!
      have hnonG_le : ∑ j ∈ js.filter (fun j => j ∉ Gfin),
          ((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = s - j).card ≤ 2 * nonG := by
        by_cases h4s : s1 + 4 ≤ s
        · have hble : Nat.ble (s1 + 4) s = true := (ble_iff (s1 + 4) s).mpr h4s
          have hnonG_eq : nonG = sumNonG nOdd gSet s (evenList (s - s1)) 0 := by
            dsimp only [nonG]; rw [hble]; simp
          rw [hnonG_eq]
          have hset_eq : js.filter (fun j => j ∉ Gfin) =
              (evenList (s - s1)).toFinset.filter (fun j => memNat gSet j = false) := by
            ext j
            simp only [js, Gfin, Finset.mem_filter, Finset.mem_range, List.mem_toFinset,
              mem_evenList (by omega : s - s1 ≤ 18)]
            have hm : j ∉ gSet ↔ memNat gSet j = false := by
              rw [← memNat_iff]; cases memNat gSet j <;> simp
            rw [hm]; constructor
            · rintro ⟨⟨_, hev, h4, hjs⟩, hng⟩; exact ⟨⟨hev, h4, by omega⟩, hng⟩
            · rintro ⟨⟨hev, h4, hjs⟩, hng⟩; exact ⟨⟨by omega, hev, h4, by omega⟩, hng⟩
          rw [hset_eq]
          have hnb := buildNOdd_sound hn18 hR8 hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy hRn
          have hsum_half := sumNonG_ge_sum nOdd gSet s (nodup_evenList (s - s1))
            (fun j => (((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = s - j).card + 1) / 2)
            (fun j hj _ => by
              obtain ⟨hj_ev, hj4, hjle⟩ := (mem_evenList (by omega : s - s1 ≤ 18) j).mp hj
              have hsj_odd : Odd (s - j) := by
                rcases hs_odd with ⟨a, ha⟩; rcases hj_ev with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
              have hs1_3 : 3 ≤ s1 := by
                have h0r := (Finset.mem_filter.mp (hh_O ⟨0, hR_pos⟩)).1
                have h0o := (Finset.mem_filter.mp (hh_O ⟨0, hR_pos⟩)).2
                have h0ne : h ⟨0, hR_pos⟩ ≠ 0 := by rintro h0'; rw [h0', l1Weight_zero] at h0o; exact Nat.not_odd_zero h0o
                exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos h0r h0ne
              have hb' := hnb (s - j) hsj_odd (by omega) (by omega)
              have hcard_eq : ((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = s - j).card =
                  (((ternaryRels v).filter fun z => Odd (l1Weight z)).filter fun x => l1Weight x = s - j).card := by
                congr 1; ext x; simp [and_assoc]
              dsimp only [nOdd, seq]; rw [hcard_eq]; omega)
          have h2x : ∑ j ∈ (evenList (s - s1)).toFinset.filter (fun j => memNat gSet j = false),
                ((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = s - j).card ≤
              ∑ j ∈ (evenList (s - s1)).toFinset.filter (fun j => memNat gSet j = false),
                2 * ((((ternaryRels v).filter fun x => Odd (l1Weight x) ∧ l1Weight x = s - j).card + 1) / 2) :=
            Finset.sum_le_sum fun j _ => by omega
          rw [← Finset.mul_sum] at h2x
          omega
        · have hemp : js.filter (fun j => j ∉ Gfin) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro j hj; have := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2; omega
          rw [hemp, Finset.sum_empty]; omega
      dsimp only [E_wt]; omega
    -- Combine Bound 1 and Bound 2 with `min`!
    have hcard_comb : H.card ≤ 2 * min (1 + nonG) (2 ^ (kw - 1)) + ∑ j ∈ jsG, (E_wt j).card := by
      by_cases hcmp : 1 + nonG ≤ 2 ^ (kw - 1)
      · rw [Nat.min_eq_left hcmp]; exact hsplit_card
      · rw [Nat.min_eq_right (by omega)]; omega
    -- Convert to `ℝ` and multiply by `wfn s`!
    have hsum_H : ∑ x ∈ H, wfn (l1Weight x) = (H.card : ℝ) * wfn s := by
      calc ∑ x ∈ H, wfn (l1Weight x) = ∑ _x ∈ H, wfn s := Finset.sum_congr rfl fun x hx => by rw [hH_wt x hx]
        _ = (H.card : ℝ) * wfn s := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcardR : (H.card : ℝ) ≤
        ((min (1 + nonG) (2 ^ (kw - 1)) : ℕ) : ℝ) * 2 + ∑ j ∈ jsG, ((E_wt j).card : ℝ) := by
      have h1 : (H.card : ℝ) ≤ ((2 * min (1 + nonG) (2 ^ (kw - 1)) + ∑ j ∈ jsG, (E_wt j).card : ℕ) : ℝ) := by
        exact_mod_cast hcard_comb
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at h1
      linarith only [h1]
    have hmul := mul_le_mul_of_nonneg_right hcardR (hwfn_nn s)
    rw [add_mul, Finset.sum_mul, mul_assoc] at hmul
    rw [hsum_H, hentry_eq]
    have hscaled : (((min (1 + nonG) (2 ^ (kw - 1)) * wScaledA s : ℕ) : ℝ) * δ +
        ((min (1 + nonG) (2 ^ (kw - 1)) * wScaledB s : ℕ) : ℝ)) / (dpScale : ℝ) =
        ((min (1 + nonG) (2 ^ (kw - 1)) : ℕ) : ℝ) * (2 * wfn s) := by
      simp only [Nat.cast_mul]
      rw [mul_assoc, ← mul_add, mul_div_assoc, wScaled_eq hs3 (by omega) δ]
    rw [hscaled]; exact hmul
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty]
    have h1 : (0 : ℝ) ≤ ((entry.1 : ℝ) * δ + (entry.2 : ℝ)) / (dpScale : ℝ) := by
      have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
      positivity
    have h2 : (0 : ℝ) ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ s ∧ j ∈ gSet),
        ((E_wt j).card : ℝ) * wfn s :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hwfn_nn s)
    linarith only [h1, h2]

/-- Soundness of `aCoeffGen` (`2 * ∑_{u ∈ L_R, H_u ≠ ∅, j+s1 ≤ wt u} wfn(wt u) ≤ (aa * δ + ab) / dpScale`). -/
theorem aCoeffGen_sound {R n : ℕ} (hn18 : n ≤ 18) (hR8 : R ≤ 8) (hRn : R ≤ n) {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (_hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hR_pos : 1 ≤ R)
    {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) (hj4 : 4 ≤ j) :
    let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
    let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
    let s1 := l1Weight (h ⟨0, hR_pos⟩)
    let LR := oddCosets h
    let wt : (Fin n → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin n => u i ≠ 0).card
    let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
    let ac := aCoeffGen seq n j
    ∑ u ∈ LR.filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + s1 ≤ wt u),
        2 * wfn (wt u) ≤
      ((ac.1 : ℝ) * δ + (ac.2 : ℝ)) / (dpScale : ℝ) := by
  classical
  intro O seq s1 LR wt wfn ac
  -- Every `u` in the filtered sum has `j + s1 ≤ wt u ≤ n` and `3 ≤ wt u`!
  have hs1_3 : 3 ≤ s1 := by
    have h0r := (Finset.mem_filter.mp (hh_O ⟨0, hR_pos⟩)).1
    have h0o := (Finset.mem_filter.mp (hh_O ⟨0, hR_pos⟩)).2
    have h0ne : h ⟨0, hR_pos⟩ ≠ 0 := by rintro h0'; rw [h0', l1Weight_zero] at h0o; exact Nat.not_odd_zero h0o
    exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos h0r h0ne
  have hwt_le_n : ∀ u : Fin n → ZMod 2, wt u ≤ n := fun u =>
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
  have hwt_eq_l1 : ∀ x ∈ O, wt (suppVec x) = l1Weight x := fun x hx => by
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
    rw [← supp_card_eq_l1Weight hbox]
    dsimp only [wt]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact suppVec_ne_zero_iff_mem_supp hbox i
  -- Unfold `ac = aCoeffGen seq n j`
  set thresh := j + s1
  set kLo := countLe seq thresh
  have hkLo_le : kLo ≤ R := by
    dsimp only [kLo, seq]; rw [countLe_ofFn]
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
  have hs1_getD : listGetD seq 0 0 = s1 := listGetD_ofFn (fun a : Fin R => l1Weight (h a)) hR_pos
  -- Sub-cosets `Lsub k = oddCosets (h 0 .. h (k-1))`
  let Lsub : ∀ k, k ≤ R → Finset (Fin n → ZMod 2) := fun k hk =>
    oddCosets (fun a : Fin k => h ⟨a.1, by omega⟩)
  have hLsub_eq : ∀ {k₁ k₂} (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ = k₂ → Lsub k₁ h1 = Lsub k₂ h2 := by
    rintro _ _ _ _ rfl; rfl
  have hLsub_mono : ∀ k₁ k₂ (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ ≤ k₂ → Lsub k₁ h1 ⊆ Lsub k₂ h2 := by
    intro k₁ k₂ h1 h2 hle u hu
    rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
    rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩
    refine ⟨⟨z, ?_, rfl⟩, hp⟩
    refine Submodule.span_mono ?_ hz
    rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, rfl⟩
  have hLsub_card : ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ R), (Lsub k hkR).card = 2 ^ (k - 1) := by
    intro k hk1 hkR
    have hli_k : LinearIndependent ℚ (fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      hh_li.comp (fun a : Fin k => (⟨a.1, by omega⟩ : Fin R))
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have h0_mem : vecQ (h ⟨0, hR_pos⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      Submodule.subset_span ⟨⟨0, hk1⟩, rfl⟩
    have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, hR_pos⟩)).1).1
    exact card_oddCosets_eq hk1 (by omega) hli_k h0_mem
      ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp (hh_O ⟨0, hR_pos⟩)).2)
  have hLsub_R : Lsub R le_rfl = LR := rfl
  have hLsub_0 : Lsub 0 (Nat.zero_le R) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    rcases (mem_oddCosets.mp hu) with ⟨hz, hp⟩
    obtain ⟨z, hz_in, rfl⟩ := mem_mod2Lattice.mp hz
    have hbot : Submodule.span ℚ (Set.range fun a : Fin 0 => vecQ (h ⟨a.1, by omega⟩)) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [hbot] at hz_in
    have hz0 : z = 0 := by funext i; have := congrFun hz_in i; dsimp [vecQ] at this; exact_mod_cast this
    rw [hz0, suppVec_zero] at hp; simp [mod2Parity] at hp
  -- Partition `U := LR.filter (...)` into `U ∩ Lsub kLo` and `U ∩ (Lsub (a+1) \ Lsub a)` for `kLo ≤ a < R`!
  let U := LR.filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ thresh ≤ wt u)
  let U0 := U ∩ Lsub kLo hkLo_le
  let Ulay : Fin R → Finset (Fin n → ZMod 2) := fun a =>
    U ∩ (Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
  have hU_part : ∑ u ∈ U, 2 * wfn (wt u) =
      (∑ u ∈ U0, 2 * wfn (wt u)) +
      ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1), ∑ u ∈ Ulay a, 2 * wfn (wt u) := by
    -- Telescope `LR = Lsub kLo ∪ ⋃_{a ≥ kLo} (Lsub (a+1) \ Lsub a)`!
    have hcover : U = U0 ∪ (Finset.univ.filter (fun a : Fin R => kLo ≤ a.1)).biUnion Ulay := by
      ext u
      simp only [U0, Ulay, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · intro hu
        by_cases h0 : u ∈ Lsub kLo hkLo_le
        · exact Or.inl ⟨hu, h0⟩
        · right
          have huR : u ∈ Lsub R le_rfl := (Finset.mem_filter.mp hu).1
          -- Pick smallest `k ≤ R` with `u ∈ Lsub k`
          have hex : ∃ k : ℕ, ∃ hk : k ≤ R, u ∈ Lsub k hk := ⟨R, le_rfl, huR⟩
          set kmin := Nat.find hex
          have hkmin_spec := Nat.find_spec hex
          obtain ⟨hkmin_le, hu_in⟩ := hkmin_spec
          have hkmin_gt : kLo < kmin := by
            by_contra hle; push Not at hle
            exact h0 (hLsub_mono kmin kLo hkmin_le hkLo_le hle hu_in)
          have hnot_prev : u ∉ Lsub (kmin - 1) (by omega) := by
            intro hprev
            have := Nat.find_min hex (show kmin - 1 < kmin by omega)
            exact this ⟨by omega, hprev⟩
          refine ⟨⟨kmin - 1, by omega⟩, by dsimp; omega, hu, ?_, hnot_prev⟩
          rw [hLsub_eq (by dsimp; omega) hkmin_le (by dsimp; omega)]
          exact hu_in
      · rintro (⟨hu, _⟩ | ⟨a, _, hu, _, _⟩) <;> exact hu
    have hdisj0 : Disjoint U0 ((Finset.univ.filter (fun a : Fin R => kLo ≤ a.1)).biUnion Ulay) := by
      rw [Finset.disjoint_left]; intro u h0 h1
      have hu0 : u ∈ Lsub kLo hkLo_le := (Finset.mem_inter.mp h0).2
      obtain ⟨a, ha, hua⟩ := Finset.mem_biUnion.mp h1
      have ha_ge : kLo ≤ a.1 := (Finset.mem_filter.mp ha).2
      have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2).2
      exact hnot (hLsub_mono kLo a.1 hkLo_le (by omega) ha_ge hu0)
    have hdisj_lay : Set.PairwiseDisjoint
        (Finset.univ.filter (fun a : Fin R => kLo ≤ a.1) : Set (Fin R)) Ulay := by
      intro a _ b _ hab
      change Disjoint (Ulay a) (Ulay b)
      rw [Finset.disjoint_left]; intro u hua hub
      have ha' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2
      have hb' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hub).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact hb'.2 (hLsub_mono (a.1 + 1) b.1 (by omega) (by omega) (by omega) ha'.1)
      · exact ha'.2 (hLsub_mono (b.1 + 1) a.1 (by omega) (by omega) (by omega) hb'.1)
    rw [hcover, Finset.sum_union hdisj0, Finset.sum_biUnion hdisj_lay]
  -- Bound 1: `U0` term ≤ `(baseA * δ + baseB) / dpScale`!
  let baseA := if Nat.ble 1 kLo && Nat.ble thresh n then (pow2 (kLo - 1) - countLeTake seq kLo 5) * wScaledA thresh else 0
  let baseB := if Nat.ble 1 kLo && Nat.ble thresh n then (pow2 (kLo - 1) - countLeTake seq kLo 5) * wScaledB thresh else 0
  have hU0_bound : ∑ u ∈ U0, 2 * wfn (wt u) ≤ ((baseA : ℝ) * δ + (baseB : ℝ)) / (dpScale : ℝ) := by
    by_cases hcond : 1 ≤ kLo ∧ thresh ≤ n
    · have hble : (Nat.ble 1 kLo && Nat.ble thresh n) = true := by
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact hcond
      have hbA : baseA = (2 ^ (kLo - 1) - countLeTake seq kLo 5) * wScaledA thresh := by
        dsimp only [baseA]; rw [hble, pow2_eq (by omega : kLo - 1 ≤ 8)]; simp
      have hbB : baseB = (2 ^ (kLo - 1) - countLeTake seq kLo 5) * wScaledB thresh := by
        dsimp only [baseB]; rw [hble, pow2_eq (by omega : kLo - 1 ≤ 8)]; simp
      -- Show `U0.card ≤ 2^(kLo - 1) - countLeTake seq kLo 5` using `suppVec_inj_of_le_five`!
      let S35 := (Finset.univ.filter fun a : Fin kLo => l1Weight (h ⟨a.1, by omega⟩) ≤ 5).image
        (fun a : Fin kLo => suppVec (h ⟨a.1, by omega⟩))
      have hS35_sub : S35 ⊆ Lsub kLo hkLo_le := by
        intro u hu
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨a.1, by omega⟩)).1).1
        exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨h ⟨a.1, by omega⟩, Submodule.subset_span ⟨a, rfl⟩, rfl⟩,
          (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp (hh_O ⟨a.1, by omega⟩)).2⟩
      have hS35_disj : Disjoint U0 S35 := by
        rw [Finset.disjoint_left]; intro u hu0 hu35
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu35
        have ha5 : l1Weight (h ⟨a.1, by omega⟩) ≤ 5 := (Finset.mem_filter.mp ha).2
        have hwt_a : wt (suppVec (h ⟨a.1, by omega⟩)) = l1Weight (h ⟨a.1, by omega⟩) :=
          hwt_eq_l1 _ (hh_O ⟨a.1, by omega⟩)
        have hge := (Finset.mem_filter.mp (Finset.mem_inter.mp hu0).1).2.2
        omega
      have hS35_card : S35.card = countLeTake seq kLo 5 := by
        dsimp only [seq]; rw [countLeTake_ofFn _ hkLo_le 5]
        refine Finset.card_image_of_injOn fun a ha b hb heq => ?_
        have ha5 : l1Weight (h ⟨a.1, by omega⟩) ≤ 5 := (Finset.mem_filter.mp ha).2
        have heqR := suppVec_inj_of_le_five hv_pos hv_inj (fun i => (Finset.mem_filter.mp (hh_O i)).1) hh_li ha5 heq
        exact Fin.ext (by simpa using congrArg Fin.val heqR)
      have hU0_card' : U0.card ≤ 2 ^ (kLo - 1) - countLeTake seq kLo 5 := by
        have hsub : U0 ∪ S35 ⊆ Lsub kLo hkLo_le := Finset.union_subset Finset.inter_subset_right hS35_sub
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hS35_disj, hS35_card, hLsub_card kLo hcond.1 hkLo_le] at hc
        omega
      -- Every `u ∈ U0` has `2 * wfn (wt u) ≤ (wScaledA thresh * δ + wScaledB thresh) / dpScale`!
      have hterm : ∀ u ∈ U0, 2 * wfn (wt u) ≤ ((wScaledA thresh : ℝ) * δ + (wScaledB thresh : ℝ)) / (dpScale : ℝ) := by
        intro u hu
        have hge : thresh ≤ wt u := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2.2
        have hle18 : wt u ≤ 18 := le_trans (hwt_le_n u) hn18
        rw [← wScaled_eq (by omega) hle18 δ]
        have ⟨ha, hb⟩ := wScaled_anti (by omega) hge hle18
        have haR : (wScaledA (wt u) : ℝ) ≤ (wScaledA thresh : ℝ) := by exact_mod_cast ha
        have hbR : (wScaledB (wt u) : ℝ) ≤ (wScaledB thresh : ℝ) := by exact_mod_cast hb
        have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
        exact div_le_div_of_nonneg_right (by nlinarith only [haR, hbR, hδ]) (le_of_lt hS)
      calc ∑ u ∈ U0, 2 * wfn (wt u)
          ≤ ∑ _u ∈ U0, ((wScaledA thresh : ℝ) * δ + (wScaledB thresh : ℝ)) / (dpScale : ℝ) := Finset.sum_le_sum hterm
        _ = (U0.card : ℝ) * (((wScaledA thresh : ℝ) * δ + (wScaledB thresh : ℝ)) / (dpScale : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ (kLo - 1) - countLeTake seq kLo 5 : ℕ) : ℝ) *
              (((wScaledA thresh : ℝ) * δ + (wScaledB thresh : ℝ)) / (dpScale : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hU0_card') ?_
            have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
            positivity
        _ = ((baseA : ℝ) * δ + (baseB : ℝ)) / (dpScale : ℝ) := by
            rw [hbA, hbB]; push_cast; ring
    · -- Either `kLo = 0` (so `Lsub 0 = ∅` ⇒ `U0 = ∅`) or `n < thresh` (so `U = ∅` ⇒ `U0 = ∅`)!
      have hU0_emp : U0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
        by_cases hk0 : kLo = 0
        · have huL : u ∈ Lsub kLo hkLo_le := (Finset.mem_inter.mp hu).2
          have : Lsub kLo hkLo_le = ∅ := (hLsub_eq hkLo_le (Nat.zero_le R) hk0).trans hLsub_0
          rw [this] at huL; exact Finset.notMem_empty u huL
        · have hnt : n < thresh := by omega
          have hge := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2.2
          have hle := hwt_le_n u
          omega
      rw [hU0_emp, Finset.sum_empty]
      have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
      positivity
  -- Bound 2: Layer `a ≥ kLo` terms ≤ `(sumLayersGo seq 1 kLo 0 0)`!
  have hLay_bound : ∀ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
      ∑ u ∈ Ulay a, 2 * wfn (wt u) ≤
        ((((if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledA (l1Weight (h a)) : ℕ) : ℝ) * δ +
         (((if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledB (l1Weight (h a)) : ℕ) : ℝ)) / (dpScale : ℝ) := by
    intro a _
    have hcard_lay : (Ulay a).card ≤ if a.1 = 0 then 1 else pow2 (a.1 - 1) := by
      have hsub : Ulay a ⊆ Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega) := Finset.inter_subset_right
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub_mono a.1 (a.1 + 1) (by omega) (by omega) (by omega)),
        hLsub_card (a.1 + 1) (by omega) (by omega)] at hc
      by_cases ha0 : a.1 = 0
      · have h0e : Lsub a.1 (by omega) = ∅ := (hLsub_eq (by omega) (Nat.zero_le R) ha0).trans hLsub_0
        rw [h0e, Finset.card_empty, ha0] at hc
        simpa [ha0] using hc
      · rw [hLsub_card a.1 (by omega) (by omega)] at hc
        simp only [ha0, ↓reduceIte, pow2_eq (by omega : a.1 - 1 ≤ 8)]
        simp only [Nat.add_sub_cancel] at hc
        have h2a : 2 ^ a.1 = 2 * 2 ^ (a.1 - 1) := by
          have : a.1 = (a.1 - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ, mul_comm]
        omega
    have ha_wt3 : 3 ≤ l1Weight (h a) := by
      have h0r := (Finset.mem_filter.mp (hh_O a)).1
      have h0o := (Finset.mem_filter.mp (hh_O a)).2
      have h0ne : h a ≠ 0 := by rintro h0'; rw [h0', l1Weight_zero] at h0o; exact Nat.not_odd_zero h0o
      exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos h0r h0ne
    have hterm : ∀ u ∈ Ulay a,
        2 * wfn (wt u) ≤ ((wScaledA (l1Weight (h a)) : ℝ) * δ + (wScaledB (l1Weight (h a)) : ℝ)) / (dpScale : ℝ) := by
      intro u hu
      have huU := (Finset.mem_inter.mp hu).1
      have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp huU).2.1
      have hxO := (Finset.mem_filter.mp hx).1
      have hxu := (Finset.mem_filter.mp hx).2
      have hx_notV : vecQ x ∉ Submodule.span ℚ (Set.range fun i : Fin a.1 => vecQ (h ⟨i.1, by omega⟩)) := by
        intro hin; apply hnot
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
        exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hin, hxu⟩,
          hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
      have hwt_ge : l1Weight (h a) ≤ wt u := by
        rw [← hxu, hwt_eq_l1 x hxO]
        exact hh_greedy a x hxO hx_notV
      have hle18 : wt u ≤ 18 := le_trans (hwt_le_n u) hn18
      rw [← wScaled_eq (by omega) hle18 δ]
      have ⟨hA, hB⟩ := wScaled_anti ha_wt3 hwt_ge hle18
      have hAR : (wScaledA (wt u) : ℝ) ≤ (wScaledA (l1Weight (h a)) : ℝ) := by exact_mod_cast hA
      have hBR : (wScaledB (wt u) : ℝ) ≤ (wScaledB (l1Weight (h a)) : ℝ) := by exact_mod_cast hB
      have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
      exact div_le_div_of_nonneg_right (by nlinarith only [hAR, hBR, hδ]) (le_of_lt hS)
    calc ∑ u ∈ Ulay a, 2 * wfn (wt u)
        ≤ ∑ _u ∈ Ulay a, ((wScaledA (l1Weight (h a)) : ℝ) * δ + (wScaledB (l1Weight (h a)) : ℝ)) / (dpScale : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((Ulay a).card : ℝ) * (((wScaledA (l1Weight (h a)) : ℝ) * δ + (wScaledB (l1Weight (h a)) : ℝ)) / (dpScale : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((if a.1 = 0 then 1 else pow2 (a.1 - 1) : ℕ) : ℝ) *
            (((wScaledA (l1Weight (h a)) : ℝ) * δ + (wScaledB (l1Weight (h a)) : ℝ)) / (dpScale : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lay) ?_
          have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
          positivity
      _ = _ := by push_cast; ring
  -- Combine `hU_part`, `hU0_bound`, `hLay_bound`, and `sumLayersGo_ofFn`!
  have hac_eq : ac = (baseA + (sumLayersGo seq 1 kLo 0 0).1, baseB + (sumLayersGo seq 1 kLo 0 0).2) := by
    dsimp only [ac, aCoeffGen]
    rw [hs1_getD]
    have h1 : (if (Nat.ble 1 kLo && Nat.ble thresh n) = true then
        ((pow2 (kLo - 1) - countLeTake seq kLo 5) * wScaledA thresh,
         (pow2 (kLo - 1) - countLeTake seq kLo 5) * wScaledB thresh) else (0, 0)).1 = baseA := by
      dsimp only [baseA]; split_ifs <;> rfl
    have h2 : (if (Nat.ble 1 kLo && Nat.ble thresh n) = true then
        ((pow2 (kLo - 1) - countLeTake seq kLo 5) * wScaledA thresh,
         (pow2 (kLo - 1) - countLeTake seq kLo 5) * wScaledB thresh) else (0, 0)).2 = baseB := by
      dsimp only [baseB]; split_ifs <;> rfl
    change sumLayersGo seq 1 kLo _ _ = _
    rw [h1, h2]
    exact sumLayersGo_add seq 1 kLo baseA baseB
  have hsumL := sumLayersGo_ofFn (fun a : Fin R => l1Weight (h a)) kLo
  rw [hU_part, hac_eq]
  have hsum_lay : ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1), ∑ u ∈ Ulay a, 2 * wfn (wt u) ≤
      (((sumLayersGo seq 1 kLo 0 0).1 : ℝ) * δ + ((sumLayersGo seq 1 kLo 0 0).2 : ℝ)) / (dpScale : ℝ) := by
    calc ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1), ∑ u ∈ Ulay a, 2 * wfn (wt u)
        ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
            ((((if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledA (l1Weight (h a)) : ℕ) : ℝ) * δ +
             (((if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledB (l1Weight (h a)) : ℕ) : ℝ)) / (dpScale : ℝ) :=
          Finset.sum_le_sum hLay_bound
      _ = (((∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
              (if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledA (l1Weight (h a)) : ℕ) : ℝ) * δ +
           ((∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
              (if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledB (l1Weight (h a)) : ℕ) : ℝ)) / (dpScale : ℝ) := by
          simp only [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
          simp only [Nat.cast_sum]
      _ = (((sumLayersGo seq 1 kLo 0 0).1 : ℝ) * δ + ((sumLayersGo seq 1 kLo 0 0).2 : ℝ)) / (dpScale : ℝ) := by
          dsimp only [seq]; rw [hsumL.1, hsumL.2]
  have hadd : ((baseA : ℝ) * δ + (baseB : ℝ)) / (dpScale : ℝ) +
      (((sumLayersGo seq 1 kLo 0 0).1 : ℝ) * δ + ((sumLayersGo seq 1 kLo 0 0).2 : ℝ)) / (dpScale : ℝ) =
      (((baseA + (sumLayersGo seq 1 kLo 0 0).1 : ℕ) : ℝ) * δ +
       ((baseB + (sumLayersGo seq 1 kLo 0 0).2 : ℕ) : ℝ)) / (dpScale : ℝ) := by
    push_cast; ring
  linarith only [hU0_bound, hsum_lay, hadd]

/-- Soundness of `aCoeff333` (`2 * ∑_{u ∈ L_R \ L_3, H_u ≠ ∅, j+3 ≤ wt u} wfn(wt u) ≤ (aa * δ + ab) / dpScale`). -/
theorem aCoeff333_sound {R n : ℕ} (hn18 : n ≤ 18) (hR8 : R ≤ 8) (hRn : R ≤ n) {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hR3 : 3 ≤ R)
    {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) (hj4 : 4 ≤ j) :
    let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
    let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
    let LR := oddCosets h
    let L3 := oddCosets (fun a : Fin 3 => h ⟨a.1, by omega⟩)
    let wt : (Fin n → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin n => u i ≠ 0).card
    let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
    let ac := aCoeff333 seq n j
    ∑ u ∈ (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + 3 ≤ wt u),
        2 * wfn (wt u) ≤
      ((ac.1 : ℝ) * δ + (ac.2 : ℝ)) / (dpScale : ℝ) := by
  classical
  intro O seq LR L3 wt wfn ac
  have hwt_le_n : ∀ u : Fin n → ZMod 2, wt u ≤ n := fun u =>
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
  have hwt_eq_l1 : ∀ x ∈ O, wt (suppVec x) = l1Weight x := fun x hx => by
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
    rw [← supp_card_eq_l1Weight hbox]
    dsimp only [wt]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact suppVec_ne_zero_iff_mem_supp hbox i
  set thresh := j + 3
  set kLo := natMax 3 (countLe seq thresh)
  have hkLo_eq : kLo = max 3 (countLe seq thresh) := natMax_eq 3 _
  have hkLo_ge3 : 3 ≤ kLo := by rw [hkLo_eq]; exact le_max_left _ _
  have hkLo_le : kLo ≤ R := by
    rw [hkLo_eq]
    refine max_le hR3 ?_
    dsimp only [seq]; rw [countLe_ofFn]
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
  let Lsub : ∀ k, k ≤ R → Finset (Fin n → ZMod 2) := fun k hk =>
    oddCosets (fun a : Fin k => h ⟨a.1, by omega⟩)
  have hLsub_eq : ∀ {k₁ k₂} (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ = k₂ → Lsub k₁ h1 = Lsub k₂ h2 := by
    rintro _ _ _ _ rfl; rfl
  have hLsub_mono : ∀ k₁ k₂ (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ ≤ k₂ → Lsub k₁ h1 ⊆ Lsub k₂ h2 := by
    intro k₁ k₂ h1 h2 hle u hu
    rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
    rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩
    refine ⟨⟨z, Submodule.span_mono ?_ hz, rfl⟩, hp⟩
    rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, rfl⟩
  have hLsub_card : ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ R), (Lsub k hkR).card = 2 ^ (k - 1) := by
    intro k hk1 hkR
    have hli_k : LinearIndependent ℚ (fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      hh_li.comp (fun a : Fin k => (⟨a.1, by omega⟩ : Fin R))
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have h0_mem : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      Submodule.subset_span ⟨⟨0, hk1⟩, rfl⟩
    have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).1).1
    exact card_oddCosets_eq hk1 (by omega) hli_k h0_mem
      ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).2)
  let U := (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ thresh ≤ wt u)
  let U0 := U ∩ Lsub kLo hkLo_le
  let Ulay : Fin R → Finset (Fin n → ZMod 2) := fun a =>
    U ∩ (Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
  have hU_part : ∑ u ∈ U, 2 * wfn (wt u) =
      (∑ u ∈ U0, 2 * wfn (wt u)) +
      ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1), ∑ u ∈ Ulay a, 2 * wfn (wt u) := by
    have hcover : U = U0 ∪ (Finset.univ.filter (fun a : Fin R => kLo ≤ a.1)).biUnion Ulay := by
      ext u
      simp only [U0, Ulay, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · intro hu
        by_cases h0 : u ∈ Lsub kLo hkLo_le
        · exact Or.inl ⟨hu, h0⟩
        · right
          have huR : u ∈ Lsub R le_rfl := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
          have hex : ∃ k : ℕ, ∃ hk : k ≤ R, u ∈ Lsub k hk := ⟨R, le_rfl, huR⟩
          set kmin := Nat.find hex
          obtain ⟨hkmin_le, hu_in⟩ := Nat.find_spec hex
          have hkmin_gt : kLo < kmin := by
            by_contra hle; push Not at hle
            exact h0 (hLsub_mono kmin kLo hkmin_le hkLo_le hle hu_in)
          have hnot_prev : u ∉ Lsub (kmin - 1) (by omega) := fun hp =>
            Nat.find_min hex (show kmin - 1 < kmin by omega) ⟨by omega, hp⟩
          refine ⟨⟨kmin - 1, by omega⟩, by dsimp; omega, hu, ?_, hnot_prev⟩
          rw [hLsub_eq (by dsimp; omega) hkmin_le (by dsimp; omega)]
          exact hu_in
      · rintro (⟨hu, _⟩ | ⟨a, _, hu, _, _⟩) <;> exact hu
    have hdisj0 : Disjoint U0 ((Finset.univ.filter (fun a : Fin R => kLo ≤ a.1)).biUnion Ulay) := by
      rw [Finset.disjoint_left]; intro u h0 h1
      have hu0 : u ∈ Lsub kLo hkLo_le := (Finset.mem_inter.mp h0).2
      obtain ⟨a, ha, hua⟩ := Finset.mem_biUnion.mp h1
      have ha_ge : kLo ≤ a.1 := (Finset.mem_filter.mp ha).2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2).2 (hLsub_mono kLo a.1 hkLo_le (by omega) ha_ge hu0)
    have hdisj_lay : Set.PairwiseDisjoint
        (Finset.univ.filter (fun a : Fin R => kLo ≤ a.1) : Set (Fin R)) Ulay := by
      intro a _ b _ hab
      change Disjoint (Ulay a) (Ulay b)
      rw [Finset.disjoint_left]; intro u hua hub
      have ha' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2
      have hb' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hub).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact hb'.2 (hLsub_mono (a.1 + 1) b.1 (by omega) (by omega) (by omega) ha'.1)
      · exact ha'.2 (hLsub_mono (b.1 + 1) a.1 (by omega) (by omega) (by omega) hb'.1)
    rw [hcover, Finset.sum_union hdisj0, Finset.sum_biUnion hdisj_lay]
  let baseA := if Nat.ble thresh n then (pow2 (kLo - 1) - 4) * wScaledA thresh else 0
  let baseB := if Nat.ble thresh n then (pow2 (kLo - 1) - 4) * wScaledB thresh else 0
  have hU0_bound : ∑ u ∈ U0, 2 * wfn (wt u) ≤ ((baseA : ℝ) * δ + (baseB : ℝ)) / (dpScale : ℝ) := by
    by_cases htn : thresh ≤ n
    · have hble : Nat.ble thresh n = true := (ble_iff thresh n).mpr htn
      have hbA : baseA = (2 ^ (kLo - 1) - 4) * wScaledA thresh := by
        dsimp only [baseA]; rw [hble, pow2_eq (by omega : kLo - 1 ≤ 8)]; simp
      have hbB : baseB = (2 ^ (kLo - 1) - 4) * wScaledB thresh := by
        dsimp only [baseB]; rw [hble, pow2_eq (by omega : kLo - 1 ≤ 8)]; simp
      have hU0_card : U0.card ≤ 2 ^ (kLo - 1) - 4 := by
        have hsub : U0 ⊆ Lsub kLo hkLo_le \ L3 := by
          intro u hu
          have h1 := Finset.mem_inter.mp hu
          exact Finset.mem_sdiff.mpr ⟨h1.2, (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1.1).1).2⟩
        have hc := Finset.card_le_card hsub
        have hL3_sub : L3 ⊆ Lsub kLo hkLo_le := hLsub_mono 3 kLo hR3 hkLo_le hkLo_ge3
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hL3_sub,
          hLsub_card kLo (by omega) hkLo_le, hLsub_card 3 (by omega) hR3] at hc
        norm_num at hc; exact hc
      have hterm : ∀ u ∈ U0, 2 * wfn (wt u) ≤ ((wScaledA thresh : ℝ) * δ + (wScaledB thresh : ℝ)) / (dpScale : ℝ) := by
        intro u hu
        have hge : thresh ≤ wt u := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2.2
        have hle18 : wt u ≤ 18 := le_trans (hwt_le_n u) hn18
        rw [← wScaled_eq (by omega) hle18 δ]
        have ⟨hA, hB⟩ := wScaled_anti (by omega) hge hle18
        have hAR : (wScaledA (wt u) : ℝ) ≤ (wScaledA thresh : ℝ) := by exact_mod_cast hA
        have hBR : (wScaledB (wt u) : ℝ) ≤ (wScaledB thresh : ℝ) := by exact_mod_cast hB
        have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
        exact div_le_div_of_nonneg_right (by nlinarith only [hAR, hBR, hδ]) (le_of_lt hS)
      calc ∑ u ∈ U0, 2 * wfn (wt u)
          ≤ ∑ _u ∈ U0, ((wScaledA thresh : ℝ) * δ + (wScaledB thresh : ℝ)) / (dpScale : ℝ) := Finset.sum_le_sum hterm
        _ = (U0.card : ℝ) * (((wScaledA thresh : ℝ) * δ + (wScaledB thresh : ℝ)) / (dpScale : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ (kLo - 1) - 4 : ℕ) : ℝ) *
              (((wScaledA thresh : ℝ) * δ + (wScaledB thresh : ℝ)) / (dpScale : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hU0_card) ?_
            have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
            positivity
        _ = ((baseA : ℝ) * δ + (baseB : ℝ)) / (dpScale : ℝ) := by rw [hbA, hbB]; push_cast; ring
    · have hemp : U0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
        have hge := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2.2
        have hle := hwt_le_n u; omega
      rw [hemp, Finset.sum_empty]
      have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
      positivity
  have hLay_bound : ∀ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
      ∑ u ∈ Ulay a, 2 * wfn (wt u) ≤
        ((((if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledA (l1Weight (h a)) : ℕ) : ℝ) * δ +
         (((if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledB (l1Weight (h a)) : ℕ) : ℝ)) / (dpScale : ℝ) := by
    intro a ha
    have ha_ge3 : 3 ≤ a.1 := le_trans hkLo_ge3 (Finset.mem_filter.mp ha).2
    have hcard_lay : (Ulay a).card ≤ if a.1 = 0 then 1 else pow2 (a.1 - 1) := by
      have hc := Finset.card_le_card (Finset.inter_subset_right : Ulay a ⊆ Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub_mono a.1 (a.1 + 1) (by omega) (by omega) (by omega)),
        hLsub_card (a.1 + 1) (by omega) (by omega), hLsub_card a.1 (by omega) (by omega)] at hc
      have ha_ne0 : a.1 ≠ 0 := by omega
      simp only [ha_ne0, ↓reduceIte, pow2_eq (by omega : a.1 - 1 ≤ 8)]
      simp only [Nat.add_sub_cancel] at hc
      have h2a : 2 ^ a.1 = 2 * 2 ^ (a.1 - 1) := by
        have : a.1 = (a.1 - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      dsimp only [Ulay]; omega
    have ha_wt3 : 3 ≤ l1Weight (h a) := by
      have h0r := (Finset.mem_filter.mp (hh_O a)).1
      have h0o := (Finset.mem_filter.mp (hh_O a)).2
      have h0ne : h a ≠ 0 := by rintro h0'; rw [h0', l1Weight_zero] at h0o; exact Nat.not_odd_zero h0o
      exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos h0r h0ne
    have hterm : ∀ u ∈ Ulay a,
        2 * wfn (wt u) ≤ ((wScaledA (l1Weight (h a)) : ℝ) * δ + (wScaledB (l1Weight (h a)) : ℝ)) / (dpScale : ℝ) := by
      intro u hu
      have huU := (Finset.mem_inter.mp hu).1
      have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp huU).2.1
      have hxO := (Finset.mem_filter.mp hx).1
      have hxu := (Finset.mem_filter.mp hx).2
      have hx_notV : vecQ x ∉ Submodule.span ℚ (Set.range fun i : Fin a.1 => vecQ (h ⟨i.1, by omega⟩)) := by
        intro hin; apply hnot
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
        exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hin, hxu⟩,
          hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
      have hwt_ge : l1Weight (h a) ≤ wt u := by
        rw [← hxu, hwt_eq_l1 x hxO]; exact hh_greedy a x hxO hx_notV
      have hle18 : wt u ≤ 18 := le_trans (hwt_le_n u) hn18
      rw [← wScaled_eq (by omega) hle18 δ]
      have ⟨hA, hB⟩ := wScaled_anti ha_wt3 hwt_ge hle18
      have hAR : (wScaledA (wt u) : ℝ) ≤ (wScaledA (l1Weight (h a)) : ℝ) := by exact_mod_cast hA
      have hBR : (wScaledB (wt u) : ℝ) ≤ (wScaledB (l1Weight (h a)) : ℝ) := by exact_mod_cast hB
      have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
      exact div_le_div_of_nonneg_right (by nlinarith only [hAR, hBR, hδ]) (le_of_lt hS)
    calc ∑ u ∈ Ulay a, 2 * wfn (wt u)
        ≤ ∑ _u ∈ Ulay a, ((wScaledA (l1Weight (h a)) : ℝ) * δ + (wScaledB (l1Weight (h a)) : ℝ)) / (dpScale : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((Ulay a).card : ℝ) * (((wScaledA (l1Weight (h a)) : ℝ) * δ + (wScaledB (l1Weight (h a)) : ℝ)) / (dpScale : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((if a.1 = 0 then 1 else pow2 (a.1 - 1) : ℕ) : ℝ) *
            (((wScaledA (l1Weight (h a)) : ℝ) * δ + (wScaledB (l1Weight (h a)) : ℝ)) / (dpScale : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lay) ?_
          have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
          positivity
      _ = _ := by push_cast; ring
  have hac_eq : ac = (baseA + (sumLayersGo seq 1 kLo 0 0).1, baseB + (sumLayersGo seq 1 kLo 0 0).2) := by
    dsimp only [ac, aCoeff333]
    have h1 : (if Nat.ble thresh n = true then
        ((pow2 (kLo - 1) - 4) * wScaledA thresh, (pow2 (kLo - 1) - 4) * wScaledB thresh) else (0, 0)).1 = baseA := by
      dsimp only [baseA]; split_ifs <;> rfl
    have h2 : (if Nat.ble thresh n = true then
        ((pow2 (kLo - 1) - 4) * wScaledA thresh, (pow2 (kLo - 1) - 4) * wScaledB thresh) else (0, 0)).2 = baseB := by
      dsimp only [baseB]; split_ifs <;> rfl
    change sumLayersGo seq 1 kLo _ _ = _
    rw [h1, h2]
    exact sumLayersGo_add seq 1 kLo baseA baseB
  have hsumL := sumLayersGo_ofFn (fun a : Fin R => l1Weight (h a)) kLo
  rw [hU_part, hac_eq]
  have hsum_lay : ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1), ∑ u ∈ Ulay a, 2 * wfn (wt u) ≤
      (((sumLayersGo seq 1 kLo 0 0).1 : ℝ) * δ + ((sumLayersGo seq 1 kLo 0 0).2 : ℝ)) / (dpScale : ℝ) := by
    calc ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1), ∑ u ∈ Ulay a, 2 * wfn (wt u)
        ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
            ((((if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledA (l1Weight (h a)) : ℕ) : ℝ) * δ +
             (((if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledB (l1Weight (h a)) : ℕ) : ℝ)) / (dpScale : ℝ) :=
          Finset.sum_le_sum hLay_bound
      _ = (((∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
              (if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledA (l1Weight (h a)) : ℕ) : ℝ) * δ +
           ((∑ a ∈ Finset.univ.filter (fun a : Fin R => kLo ≤ a.1),
              (if a.1 = 0 then 1 else pow2 (a.1 - 1)) * wScaledB (l1Weight (h a)) : ℕ) : ℝ)) / (dpScale : ℝ) := by
          simp only [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
          simp only [Nat.cast_sum]
      _ = (((sumLayersGo seq 1 kLo 0 0).1 : ℝ) * δ + ((sumLayersGo seq 1 kLo 0 0).2 : ℝ)) / (dpScale : ℝ) := by
          dsimp only [seq]; rw [hsumL.1, hsumL.2]
  have hadd : ((baseA : ℝ) * δ + (baseB : ℝ)) / (dpScale : ℝ) +
      (((sumLayersGo seq 1 kLo 0 0).1 : ℝ) * δ + ((sumLayersGo seq 1 kLo 0 0).2 : ℝ)) / (dpScale : ℝ) =
      (((baseA + (sumLayersGo seq 1 kLo 0 0).1 : ℕ) : ℝ) * δ +
       ((baseB + (sumLayersGo seq 1 kLo 0 0).2 : ℕ) : ℝ)) / (dpScale : ℝ) := by
    push_cast; ring
  linarith only [hU0_bound, hsum_lay, hadd]

/-- **Soundness of `checkSeq333` (`Riesz(T) ≤ δ`):**
Combines `riesz_T3_bound` + `10 ≤ seq[3]` disjointness from `L_3` + `cosetEntry_sound` + `aCoeff333_sound`! -/
theorem checkSeq333_sound {R n : ℕ} (hn3 : 3 ≤ n) (hn18 : n ≤ 18) (hR3 : 3 ≤ R) (hR8 : R ≤ 8) (hRn : R ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (h333 : l1Weight (h ⟨0, by omega⟩) = 3 ∧ l1Weight (h ⟨1, by omega⟩) = 3 ∧ l1Weight (h ⟨2, by omega⟩) = 3)
    {d_num d_den : ℕ} {δ : ℝ} (hden : 0 < d_den) (hδ_nn : 0 ≤ δ)
    (hδ_ge : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    (hchk : checkSeq333 n (List.ofFn fun a : Fin R => l1Weight (h a)) d_num d_den = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
    (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤ δ := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
  let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
  have hwfn_nn : ∀ k, 0 ≤ wfn k := fun k => by dsimp only [wfn]; positivity
  -- Apply `riesz_T3_bound` to `h 0, h 1, h 2`!
  let h3 : Fin 3 → Fin n → ℤ := fun a => h ⟨a.1, by omega⟩
  have hh3_rels : ∀ a : Fin 3, h3 a ∈ ternaryRels v := fun a => (Finset.mem_filter.mp (hh_O ⟨a.1, by omega⟩)).1
  have hh3_wt : ∀ a : Fin 3, l1Weight (h3 a) = 3 := fun a => by
    fin_cases a
    · exact h333.1
    · exact h333.2.1
    · exact h333.2.2
  have hh3_li : LinearIndependent ℚ (fun a : Fin 3 => vecQ (h3 a)) :=
    hh_li.comp (fun a : Fin 3 => (⟨a.1, by omega⟩ : Fin R))
      (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
  have hT3 := riesz_T3_bound hn3 hv_pos hv_inj hh3_rels hh3_wt hh3_li hδ_nn
  dsimp only at hT3
  let V3 := Submodule.span ℚ (Set.range fun a : Fin 3 => vecQ (h3 a))
  let T3 := (ternaryRels v).filter fun x => vecQ x ∈ V3
  let O3 := T3.filter fun x => Odd (l1Weight x)
  let E3 := T3.filter fun x => x ≠ 0 ∧ Even (l1Weight x)
  have hO3_sub : O3 ⊆ O := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
  have hE3_sub : E3 ⊆ E := fun x hx =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
  have hlenR : seq.length = R := by simp [seq]
  unfold checkSeq333 at hchk
  change (if Nat.beq seq.length 3 then _ else _) = true at hchk
  rw [hlenR] at hchk
  by_cases hR_eq3 : R = 3
  · have hbeq : Nat.beq R 3 = true := (beq_iff R 3).mpr hR_eq3
    rw [hbeq] at hchk; simp only [↓reduceIte] at hchk
    have hO_eq : O = O3 := by
      refine Finset.Subset.antisymm (fun x hx => ?_) hO3_sub
      have hxsp := hh_span x hx
      have hxV3 : vecQ x ∈ V3 := by
        convert hxsp using 2; ext y; simp only [Set.mem_range]
        exact ⟨fun ⟨a, ha⟩ => ⟨⟨a.1, by omega⟩, ha⟩, fun ⟨a, ha⟩ => ⟨⟨a.1, by omega⟩, ha⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hxV3⟩,
        (Finset.mem_filter.mp hx).2⟩
    have hE_ge : ∑ x ∈ E3, wfn (l1Weight x) ≤ ∑ x ∈ E, wfn (l1Weight x) :=
      Finset.sum_le_sum_of_subset_of_nonneg hE3_sub (fun _ _ _ => hwfn_nn _)
    have hpass := lfPasses_sound hden hδ_ge hchk
    have hid : ((5 * 16384 : ℕ) * δ + (7 * 32768 : ℕ)) / (dpScale : ℝ) = (5 / 8 : ℝ) * δ + 7 / 4 := by
      norm_num [dpScale]; ring
    change (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤ δ
    rw [hO_eq]
    linarith only [hT3.1, hE_ge, hpass, hid]
  · have hR4 : 4 ≤ R := by omega
    have hbeq : Nat.beq R 3 = false := by cases hb : Nat.beq R 3; rfl; have := (beq_iff R 3).mp hb; omega
    rw [hbeq] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hs3_get : listGetD seq 3 0 = l1Weight (h ⟨3, by omega⟩) := listGetD_ofFn _ (by omega)
    change (if Nat.ble (listGetD seq 3 0) 9 then false else _) = true at hchk
    cases hble9 : Nat.ble (listGetD seq 3 0) 9
    · rw [hble9] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hs3_ge10 : 10 ≤ l1Weight (h ⟨3, by omega⟩) := by
        rw [hs3_get] at hble9
        have hnot := (ble_iff (l1Weight (h ⟨3, by omega⟩)) 9).not.mp (by rw [hble9]; decide)
        omega
      -- Split `O = O3 ∪ (O \ O3)` and `E = E3 ∪ (E \ E3)`!
      have hO_split : ∑ x ∈ O, wfn (l1Weight x) = (∑ x ∈ O3, wfn (l1Weight x)) + ∑ x ∈ O \ O3, wfn (l1Weight x) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hO3_sub]
      have hE_split : ∑ x ∈ E, wfn (l1Weight x) = (∑ x ∈ E3, wfn (l1Weight x)) + ∑ x ∈ E \ E3, wfn (l1Weight x) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hE3_sub]
      -- Every `x ∈ O \ O3` has `l1Weight x ≥ 10` (by greedy at index 3), hence `suppVec x ∈ LR \ L3`!
      let LR := oddCosets h
      let L3 := oddCosets h3
      let wt : (Fin n → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin n => u i ≠ 0).card
      have hwt_eq_l1 : ∀ x ∈ O, wt (suppVec x) = l1Weight x := fun x hx => by
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
        rw [← supp_card_eq_l1Weight hbox]
        dsimp only [wt]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact suppVec_ne_zero_iff_mem_supp hbox i
      have hL3_wt_le9 : ∀ u ∈ L3, wt u ≤ 9 := by
        intro u hu
        obtain ⟨z, hzV, rfl⟩ := mem_mod2Lattice.mp (mem_oddCosets.mp hu).1
        have hsub : (Finset.univ.filter fun i : Fin n => suppVec z i ≠ 0) ⊆ supp (h3 0) ∪ supp (h3 1) ∪ supp (h3 2) := by
          intro i hi
          have hzi_ne : z i ≠ 0 := by
            intro h0; have := (Finset.mem_filter.mp hi).2; simp [suppVec, h0] at this
          rw [Submodule.mem_span_range_iff_exists_fun] at hzV
          obtain ⟨c, hc⟩ := hzV
          have hqi : vecQ z i ≠ 0 := by dsimp [vecQ]; exact_mod_cast hzi_ne
          rw [← congrFun hc i] at hqi
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Fin.sum_univ_three] at hqi
          by_contra hnot
          simp only [Finset.mem_union, not_or, supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          rw [hnot.1.1, hnot.1.2, hnot.2] at hqi; simp at hqi
        have hc0 : (supp (h3 0)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 0)).1), hh3_wt 0]
        have hc1 : (supp (h3 1)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 1)).1), hh3_wt 1]
        have hc2 : (supp (h3 2)).card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh3_rels 2)).1), hh3_wt 2]
        calc wt (suppVec z) ≤ (supp (h3 0) ∪ supp (h3 1) ∪ supp (h3 2)).card := Finset.card_le_card hsub
          _ ≤ (supp (h3 0) ∪ supp (h3 1)).card + (supp (h3 2)).card := Finset.card_union_le _ _
          _ ≤ (supp (h3 0)).card + (supp (h3 1)).card + (supp (h3 2)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ = 9 := by omega
      have hOrem_supp : ∀ x ∈ O \ O3, suppVec x ∈ LR \ L3 := by
        intro x hx
        have hxO : x ∈ O := (Finset.mem_sdiff.mp hx).1
        have hx_not3 : x ∉ O3 := (Finset.mem_sdiff.mp hx).2
        have hx_notV3 : vecQ x ∉ V3 := fun hv3 =>
          hx_not3 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxO).1, hv3⟩,
            (Finset.mem_filter.mp hxO).2⟩)
        have hwt10 : 10 ≤ l1Weight x := le_trans hs3_ge10 (hh_greedy ⟨3, by omega⟩ x hxO hx_notV3)
        have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
        refine Finset.mem_sdiff.mpr ⟨mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hh_span x hxO, rfl⟩,
          (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩, fun hL3 => ?_⟩
        have hle9 := hL3_wt_le9 (suppVec x) hL3
        rw [hwt_eq_l1 x hxO] at hle9; omega
      -- Also for `u ∈ LR \ L3`, `O.filter (suppVec · = u) = (O \ O3).filter (suppVec · = u)`!
      have hHu_eq : ∀ u ∈ LR \ L3, (O \ O3).filter (fun x => suppVec x = u) = O.filter (fun x => suppVec x = u) := by
        intro u hu
        ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hxO, _⟩, hxu⟩; exact ⟨hxO, hxu⟩
        · rintro ⟨hxO, hxu⟩
          refine ⟨⟨hxO, fun hx3 => ?_⟩, hxu⟩
          have hxV3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx3).1).2
          have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
          exact (Finset.mem_sdiff.mp hu).2 (mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hxV3, hxu⟩,
            hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩)
      -- Partition `O \ O3` by `u ∈ LR \ L3` and apply `cosetEntry_sound` to each `u`!
      let nOdd := buildNOdd seq n
      let gSet := (evenList (n - 3)).filter fun j =>
        let (aa, ab) := aCoeff333 seq n j
        lfLeDlo aa ab (wScaledA j) (wScaledB j) d_num d_den
      let tbl := buildCosetTable seq nOdd n 3 gSet
      let E_wt : ℕ → Finset (Fin n → ℤ) := fun j => (ternaryRels v).filter fun x => x ≠ 0 ∧ l1Weight x = j
      let E3_wt : ℕ → Finset (Fin n → ℤ) := fun j => E3.filter fun x => l1Weight x = j
      let Erem_wt : ℕ → Finset (Fin n → ℤ) := fun j => (E \ E3).filter fun x => l1Weight x = j
      have hEwt_split : ∀ j, Even j → (E_wt j).card = (E3_wt j).card + (Erem_wt j).card := fun j hj => by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [E_wt, E3_wt, Erem_wt, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨hxR, hx0, hxw⟩
            have hxE : x ∈ E := Finset.mem_filter.mpr ⟨hxR, hx0, hxw.symm ▸ hj⟩
            by_cases hx3 : x ∈ E3
            · exact Or.inl ⟨hx3, hxw⟩
            · exact Or.inr ⟨⟨hxE, hx3⟩, hxw⟩
          · rintro (⟨hx3, hxw⟩ | ⟨⟨hxE, _⟩, hxw⟩)
            · exact ⟨(Finset.mem_filter.mp (hE3_sub hx3)).1, (Finset.mem_filter.mp (hE3_sub hx3)).2.1, hxw⟩
            · exact ⟨(Finset.mem_filter.mp hxE).1, (Finset.mem_filter.mp hxE).2.1, hxw⟩
        · rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      -- Partition sum over `O \ O3` by `u ∈ LR \ L3`:
      have hOrem_part : ∑ x ∈ O \ O3, wfn (l1Weight x) =
          ∑ u ∈ (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty),
            ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hx
            have hxO := (Finset.mem_sdiff.mp hx).1
            exact ⟨suppVec x, ⟨hOrem_supp x hx, ⟨x, Finset.mem_filter.mpr ⟨hxO, rfl⟩⟩⟩, hxO, rfl⟩
          · rintro ⟨u, ⟨hu, _⟩, hxO, hxu⟩
            have hx' := (hHu_eq u hu).symm ▸ Finset.mem_filter.mpr ⟨hxO, hxu⟩
            exact (Finset.mem_filter.mp hx').1
        · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro x h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      -- Apply `cosetEntry_sound` on every nonempty `u ∈ LR \ L3`!
      let Une := (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty)
      have hcoset_all : ∀ u ∈ Une,
          ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x) ≤
            (((cosetEntry seq nOdd 3 gSet (wt u)).1 : ℝ) * δ +
             ((cosetEntry seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale : ℝ) +
            ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ wt u ∧ j ∈ gSet),
              ((E_wt j).card : ℝ) * wfn (wt u) := by
        intro u hu
        obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hu).2
        have hx₀O := (Finset.mem_filter.mp hx₀).1
        have hx₀u := (Finset.mem_filter.mp hx₀).2
        have hwt_u : wt u = l1Weight x₀ := by rw [← hx₀u, hwt_eq_l1 x₀ hx₀O]
        have hs_odd : Odd (wt u) := hwt_u ▸ (Finset.mem_filter.mp hx₀O).2
        have hs3 : 3 ≤ wt u := by
          rw [hwt_u]
          have hne0 : x₀ ≠ 0 := by
            rintro rfl
            have ho := (Finset.mem_filter.mp hx₀O).2
            rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
          exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hx₀O).1 hne0
        have hsn : wt u ≤ n := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
        have hcs := cosetEntry_sound hn18 hR8 hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
          (by omega) gSet hδ_nn u (wt u) hs_odd hs3 hsn (O.filter fun x => suppVec x = u)
          (fun x hx => (Finset.mem_filter.mp hx).1) (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun x hx => by rw [← hwt_eq_l1 x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2])
        dsimp only at hcs; rw [h333.1] at hcs; exact hcs
      -- Sum over `u ∈ Une`, swap `(u, j)` sum, and cancel `Erem_wt j` + bound `E3_wt j`!
      let Gfin : Finset ℕ := (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j ∈ gSet)
      have hG_cancel : ∀ j ∈ Gfin,
          ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) ≤ wfn j ∧
          ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), 2 * wfn (wt u) ≤
            (((aCoeff333 seq n j).1 : ℝ) * δ + ((aCoeff333 seq n j).2 : ℝ)) / (dpScale : ℝ) := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨hj_ev, hj4, hjg⟩
        have hj_mem := List.mem_filter.mp hjg
        have hj_le : j ≤ n - 3 := ((mem_evenList (by omega : n - 3 ≤ 18) j).mp hj_mem.1).2.2
        have hlf := lfLeDlo_sound hden hδ_ge hj_mem.2
        have ha333 := aCoeff333_sound hn18 hR8 hRn hv_pos hv_inj hh_O hh_li hh_greedy hR3 hδ_nn j hj4
        dsimp only at ha333
        have hset_eq : Une.filter (fun u => j + 3 ≤ wt u) =
            (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + 3 ≤ wt u) := by
          ext u; simp [Une, and_assoc]
        rw [hset_eq]
        have h2le : ∑ u ∈ (LR \ L3).filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + 3 ≤ wt u),
            2 * wfn (wt u) ≤ 2 * wfn j := by
          have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
          have hdiv := div_le_div_of_nonneg_right hlf (le_of_lt hS)
          rw [wScaled_eq (by omega) (by omega) δ] at hdiv
          exact le_trans ha333 hdiv
        refine ⟨?_, ha333⟩
        rw [← Finset.mul_sum] at h2le; linarith only [h2le]
      -- Lower bound `∑_{x ∈ E \ E3} wfn (l1Weight x) ≥ ∑_{j ∈ Gfin} |Erem_wt j| * wfn j`!
      have hErem_lb : ∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * wfn j ≤ ∑ x ∈ E \ E3, wfn (l1Weight x) := by
        have hsub : Gfin.biUnion Erem_wt ⊆ E \ E3 := by
          intro x hx; obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_filter.mp hxj).1
        have hdisj : Set.PairwiseDisjoint (Gfin : Set ℕ) Erem_wt := by
          intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro x h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        calc ∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * wfn j
            = ∑ j ∈ Gfin, ∑ x ∈ Erem_wt j, wfn (l1Weight x) := Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]
          _ = ∑ x ∈ Gfin.biUnion Erem_wt, wfn (l1Weight x) := (Finset.sum_biUnion hdisj).symm
          _ ≤ ∑ x ∈ E \ E3, wfn (l1Weight x) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hwfn_nn _)
      -- Swap double sum of `|E_wt j| * wfn (wt u)` and eliminate `Erem_wt j`!
      have hswap : ∑ u ∈ Une, ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ wt u ∧ j ∈ gSet),
            ((E_wt j).card : ℝ) * wfn (wt u) =
          ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) := by
        have h1 : ∀ u ∈ Une,
            ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + 3 ≤ wt u ∧ j ∈ gSet),
              ((E_wt j).card : ℝ) * wfn (wt u) =
            ∑ j ∈ Gfin, if j + 3 ≤ wt u then ((E_wt j).card : ℝ) * wfn (wt u) else 0 := fun u _ => by
          rw [← Finset.sum_filter]; congr 1; ext j; simp [Gfin]; tauto
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
      -- Bound the surviving `E3_wt j` sum by the `(e3a, e3b) - (5*16384, 7*32768)` part!
      let addE3 := fun (ta tb j cap : ℕ) =>
        if memNat gSet j then
          let (aa, ab) := aCoeff333 seq n j
          (ta + cap * aa, tb + cap * ab)
        else (ta, tb)
      let e1 := addE3 (5 * 16384) (7 * 32768) 4 3
      let e2 := addE3 e1.1 e1.2 6 12
      let e3 := addE3 e2.1 e2.2 8 12
      have hE3_term_le : ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) ≤
          (((e3.1 - 5 * 16384 : ℕ) : ℝ) * δ + ((e3.2 - 7 * 32768 : ℕ) : ℝ)) / (dpScale : ℝ) := by
        -- Only `j ∈ {4, 6, 8}` can have `(E3_wt j).card ≠ 0` (since `∀ x ∈ T3, l1Weight x ≤ 9` and `j ≥ 4` even)!
        have hE3_zero : ∀ j ∈ Gfin, j ≠ 4 → j ≠ 6 → j ≠ 8 → (E3_wt j).card = 0 := by
          intro j hj h4 h6 h8
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro x hx
          have hxT3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          have hxw := (Finset.mem_filter.mp hx).2
          have hle9 := hT3.2.2.2.2 x hxT3
          rcases (Finset.mem_filter.mp hj).2.1 with ⟨m, hm⟩
          have hj4 := (Finset.mem_filter.mp hj).2.2.1
          omega
        have hterm_j : ∀ j (cap : ℕ), j ∈ ({4, 6, 8} : Finset ℕ) → (E3_wt j).card ≤ 2 * cap →
            (if j ∈ Gfin then ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) else 0) ≤
            if memNat gSet j then
              (((cap * (aCoeff333 seq n j).1 : ℕ) : ℝ) * δ + ((cap * (aCoeff333 seq n j).2 : ℕ) : ℝ)) / (dpScale : ℝ)
            else 0 := by
          intro j cap _ hcap
          by_cases hjG : j ∈ Gfin
          · have hmem : memNat gSet j = true := (memNat_iff gSet j).mpr (Finset.mem_filter.mp hjG).2.2.2
            simp only [hjG, hmem, ↓reduceIte]
            have h2sum := (hG_cancel j hjG).2
            rw [← Finset.mul_sum] at h2sum
            have hcardR : ((E3_wt j).card : ℝ) ≤ (cap : ℝ) * 2 := by
              have : ((E3_wt j).card : ℝ) ≤ ((2 * cap : ℕ) : ℝ) := by exact_mod_cast hcap
              push_cast at this; linarith only [this]
            have hsnn : 0 ≤ ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) :=
              Finset.sum_nonneg fun _ _ => hwfn_nn _
            calc ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)
                ≤ (cap : ℝ) * (2 * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) := by
                  nlinarith only [hcardR, hsnn]
              _ ≤ (cap : ℝ) * ((((aCoeff333 seq n j).1 : ℝ) * δ + ((aCoeff333 seq n j).2 : ℝ)) / (dpScale : ℝ)) :=
                  mul_le_mul_of_nonneg_left h2sum (Nat.cast_nonneg cap)
              _ = (((cap * (aCoeff333 seq n j).1 : ℕ) : ℝ) * δ + ((cap * (aCoeff333 seq n j).2 : ℕ) : ℝ)) / (dpScale : ℝ) := by
                  push_cast; ring
          · simp only [hjG, ↓reduceIte]
            split_ifs
            · have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
              positivity
            · exact le_rfl
        have hsum_468 : ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) =
            (if 4 ∈ Gfin then ((E3_wt 4).card : ℝ) * ∑ u ∈ Une.filter (fun u => 4 + 3 ≤ wt u), wfn (wt u) else 0) +
            (if 6 ∈ Gfin then ((E3_wt 6).card : ℝ) * ∑ u ∈ Une.filter (fun u => 6 + 3 ≤ wt u), wfn (wt u) else 0) +
            (if 8 ∈ Gfin then ((E3_wt 8).card : ℝ) * ∑ u ∈ Une.filter (fun u => 8 + 3 ≤ wt u), wfn (wt u) else 0) := by
          have hfilt : ∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) =
              ∑ j ∈ ({4, 6, 8} : Finset ℕ),
                if j ∈ Gfin then ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) else 0 := by
            rw [← Finset.sum_filter]
            refine (Finset.sum_subset_zero_on_sdiff (fun j hj => (Finset.mem_filter.mp hj).2) (fun j hj => ?_) (fun _ _ => rfl)).symm
            have hjG := (Finset.mem_sdiff.mp hj).1
            have hnot := (Finset.mem_sdiff.mp hj).2
            have hne468 : j ≠ 4 ∧ j ≠ 6 ∧ j ≠ 8 := by
              refine ⟨fun h => hnot ?_, fun h => hnot ?_, fun h => hnot ?_⟩ <;>
                exact Finset.mem_filter.mpr ⟨by simp [h], hjG⟩
            rw [hE3_zero j hjG hne468.1 hne468.2.1 hne468.2.2]; simp
          rw [hfilt]
          simp only [Finset.sum_insert (by decide : (4 : ℕ) ∉ ({6, 8} : Finset ℕ)),
            Finset.sum_insert (by decide : (6 : ℕ) ∉ ({8} : Finset ℕ)), Finset.sum_singleton]
          ring
        have hb4 := hterm_j 4 3 (by decide) hT3.2.1
        have hb6 := hterm_j 6 12 (by decide) hT3.2.2.1
        have hb8 := hterm_j 8 12 (by decide) hT3.2.2.2.1
        -- Connect `e3.1 - 5*16384` and `e3.2 - 7*32768` to the 3 `if memNat gSet j` terms!
        have he3_eq :
            (((e3.1 - 5 * 16384 : ℕ) : ℝ) * δ + ((e3.2 - 7 * 32768 : ℕ) : ℝ)) / (dpScale : ℝ) =
            (if memNat gSet 4 then (((3 * (aCoeff333 seq n 4).1 : ℕ) : ℝ) * δ + ((3 * (aCoeff333 seq n 4).2 : ℕ) : ℝ)) / (dpScale : ℝ) else 0) +
            (if memNat gSet 6 then (((12 * (aCoeff333 seq n 6).1 : ℕ) : ℝ) * δ + ((12 * (aCoeff333 seq n 6).2 : ℕ) : ℝ)) / (dpScale : ℝ) else 0) +
            (if memNat gSet 8 then (((12 * (aCoeff333 seq n 8).1 : ℕ) : ℝ) * δ + ((12 * (aCoeff333 seq n 8).2 : ℕ) : ℝ)) / (dpScale : ℝ) else 0) := by
          dsimp only [e3, e2, e1, addE3]
          cases memNat gSet 4 <;> cases memNat gSet 6 <;> cases memNat gSet 8 <;>
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.sub_self] <;>
            (push_cast; ring)
        rw [hsum_468, he3_eq]; linarith only [hb4, hb6, hb8]
      -- Bound `∑_{u ∈ Une} cosetEntry(wt u)` by `sumTail333 tbl seq 1 0 0`!
      let Lsub : ∀ k, k ≤ R → Finset (Fin n → ZMod 2) := fun k hk =>
        oddCosets (fun a : Fin k => h ⟨a.1, by omega⟩)
      have hLsub_eq : ∀ {k₁ k₂} (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ = k₂ → Lsub k₁ h1 = Lsub k₂ h2 := by
        rintro _ _ _ _ rfl; rfl
      have hLsub_mono : ∀ k₁ k₂ (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ ≤ k₂ → Lsub k₁ h1 ⊆ Lsub k₂ h2 := by
        intro k₁ k₂ h1 h2 hle u hu
        rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
        rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩
        refine ⟨⟨z, Submodule.span_mono ?_ hz, rfl⟩, hp⟩
        rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, rfl⟩
      have hLsub_card : ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ R), (Lsub k hkR).card = 2 ^ (k - 1) := by
        intro k hk1 hkR
        have hli_k : LinearIndependent ℚ (fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
          hh_li.comp (fun a : Fin k => (⟨a.1, by omega⟩ : Fin R))
            (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
        have h0_mem : vecQ (h ⟨0, by omega⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
          Submodule.subset_span ⟨⟨0, hk1⟩, rfl⟩
        have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).1).1
        exact card_oddCosets_eq hk1 (by omega) hli_k h0_mem
          ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp (hh_O ⟨0, by omega⟩)).2)
      let Ulay : Fin R → Finset (Fin n → ZMod 2) := fun a =>
        Une ∩ (Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
      have hUne_cover : Une = (Finset.univ.filter (fun a : Fin R => 3 ≤ a.1)).biUnion Ulay := by
        ext u; simp only [Ulay, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · intro hu
          have huR : u ∈ Lsub R le_rfl := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
          have hu_not3 : u ∉ Lsub 3 hR3 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2
          have hex : ∃ k : ℕ, ∃ hk : k ≤ R, u ∈ Lsub k hk := ⟨R, le_rfl, huR⟩
          set kmin := Nat.find hex
          obtain ⟨hkmin_le, hu_in⟩ := Nat.find_spec hex
          have hkmin_gt : 3 < kmin := by
            by_contra hle; push Not at hle; exact hu_not3 (hLsub_mono kmin 3 hkmin_le hR3 hle hu_in)
          have hnot_prev : u ∉ Lsub (kmin - 1) (by omega) := fun hp =>
            Nat.find_min hex (show kmin - 1 < kmin by omega) ⟨by omega, hp⟩
          refine ⟨⟨kmin - 1, by omega⟩, by dsimp; omega, hu, ?_, hnot_prev⟩
          rw [hLsub_eq (by dsimp; omega) hkmin_le (by dsimp; omega)]
          exact hu_in
        · rintro ⟨_, _, hu, _, _⟩; exact hu
      have hdisj_lay : Set.PairwiseDisjoint
          (Finset.univ.filter (fun a : Fin R => 3 ≤ a.1) : Set (Fin R)) Ulay := by
        intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro u hua hub
        have ha' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2
        have hb' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hub).2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · exact hb'.2 (hLsub_mono (a.1 + 1) b.1 (by omega) (by omega) (by omega) ha'.1)
        · exact ha'.2 (hLsub_mono (b.1 + 1) a.1 (by omega) (by omega) (by omega) hb'.1)
      have htail_le : ∑ u ∈ Une,
          (((cosetEntry seq nOdd 3 gSet (wt u)).1 : ℝ) * δ + ((cosetEntry seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale : ℝ) ≤
          (((sumTail333 tbl seq 1 0 0).1 : ℝ) * δ + ((sumTail333 tbl seq 1 0 0).2 : ℝ)) / (dpScale : ℝ) := by
        rw [hUne_cover, Finset.sum_biUnion hdisj_lay]
        have hlay : ∀ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
            ∑ u ∈ Ulay a,
              (((cosetEntry seq nOdd 3 gSet (wt u)).1 : ℝ) * δ + ((cosetEntry seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale : ℝ) ≤
            (((pow2 (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).1 : ℕ) : ℝ) * δ +
             ((pow2 (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).2 : ℕ) : ℝ)) / (dpScale : ℝ) := by
          intro a ha
          have ha3 : 3 ≤ a.1 := (Finset.mem_filter.mp ha).2
          have hcard : (Ulay a).card ≤ pow2 (a.1 - 1) := by
            have hc := Finset.card_le_card (Finset.inter_subset_right : Ulay a ⊆ Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub_mono a.1 (a.1 + 1) (by omega) (by omega) (by omega)),
              hLsub_card (a.1 + 1) (by omega) (by omega), hLsub_card a.1 (by omega) (by omega)] at hc
            rw [pow2_eq (by omega : a.1 - 1 ≤ 8)]
            simp only [Nat.add_sub_cancel] at hc
            have h2a : 2 ^ a.1 = 2 * 2 ^ (a.1 - 1) := by
              have : a.1 = (a.1 - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ, mul_comm]
            dsimp only [Ulay]; omega
          have hterm : ∀ u ∈ Ulay a,
              (((cosetEntry seq nOdd 3 gSet (wt u)).1 : ℝ) * δ + ((cosetEntry seq nOdd 3 gSet (wt u)).2 : ℝ)) / (dpScale : ℝ) ≤
              (((bestCosetFromTable tbl (l1Weight (h a))).1 : ℝ) * δ +
               ((bestCosetFromTable tbl (l1Weight (h a))).2 : ℝ)) / (dpScale : ℝ) := by
            intro u hu
            have huUne := (Finset.mem_inter.mp hu).1
            have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2
            obtain ⟨x, hx⟩ := (Finset.mem_filter.mp huUne).2
            have hxO := (Finset.mem_filter.mp hx).1
            have hxu := (Finset.mem_filter.mp hx).2
            have hx_notV : vecQ x ∉ Submodule.span ℚ (Set.range fun i : Fin a.1 => vecQ (h ⟨i.1, by omega⟩)) := by
              intro hin; apply hnot
              have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
              exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hin, hxu⟩,
                hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
            have hwt_ge : l1Weight (h a) ≤ wt u := by rw [← hxu, hwt_eq_l1 x hxO]; exact hh_greedy a x hxO hx_notV
            have hwt_odd : Odd (wt u) := by rw [← hxu, hwt_eq_l1 x hxO]; exact (Finset.mem_filter.mp hxO).2
            have hwt3 : 3 ≤ wt u := by
              rw [← hxu, hwt_eq_l1 x hxO]
              have hne0 : x ≠ 0 := by
                rintro rfl
                have ho := (Finset.mem_filter.mp hxO).2
                rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
              exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hxO).1 hne0
            have hwt_n : wt u ≤ n := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
            have hmem_tbl : (wt u, (cosetEntry seq nOdd 3 gSet (wt u)).1, (cosetEntry seq nOdd 3 gSet (wt u)).2) ∈ tbl :=
              List.mem_map.mpr ⟨wt u, (mem_oddList hn18 (wt u)).mpr ⟨hwt_odd, hwt3, hwt_n⟩, rfl⟩
            have ⟨hA, hB⟩ := bestCosetGo_mem_le (l1Weight (h a)) tbl 0 0 hmem_tbl hwt_ge
            have hAR : ((cosetEntry seq nOdd 3 gSet (wt u)).1 : ℝ) ≤ ((bestCosetFromTable tbl (l1Weight (h a))).1 : ℝ) := by
              exact_mod_cast hA
            have hBR : ((cosetEntry seq nOdd 3 gSet (wt u)).2 : ℝ) ≤ ((bestCosetFromTable tbl (l1Weight (h a))).2 : ℝ) := by
              exact_mod_cast hB
            have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
            exact div_le_div_of_nonneg_right (by nlinarith only [hAR, hBR, hδ_nn]) (le_of_lt hS)
          calc ∑ u ∈ Ulay a, _
              ≤ ((Ulay a).card : ℝ) * ((((bestCosetFromTable tbl (l1Weight (h a))).1 : ℝ) * δ +
                  ((bestCosetFromTable tbl (l1Weight (h a))).2 : ℝ)) / (dpScale : ℝ)) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm
            _ ≤ ((pow2 (a.1 - 1) : ℕ) : ℝ) * _ := by
                refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ?_
                have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
                positivity
            _ = _ := by push_cast; ring
        have hst := sumTail333_ofFn tbl (fun a : Fin R => l1Weight (h a))
        calc ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1), ∑ u ∈ Ulay a, _
            ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
                (((pow2 (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).1 : ℕ) : ℝ) * δ +
                 ((pow2 (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).2 : ℕ) : ℝ)) / (dpScale : ℝ) :=
              Finset.sum_le_sum hlay
          _ = (((∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
                  pow2 (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).1 : ℕ) : ℝ) * δ +
               ((∑ a ∈ Finset.univ.filter (fun a : Fin R => 3 ≤ a.1),
                  pow2 (a.1 - 1) * (bestCosetFromTable tbl (l1Weight (h a))).2 : ℕ) : ℝ)) / (dpScale : ℝ) := by
              simp only [div_eq_mul_inv]
              rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
              simp only [Nat.cast_sum]
          _ = (((sumTail333 tbl seq 1 0 0).1 : ℝ) * δ + ((sumTail333 tbl seq 1 0 0).2 : ℝ)) / (dpScale : ℝ) := by
              dsimp only [seq]; rw [hst.1, hst.2]
      -- Put everything together with `lfPasses_sound`!
      have hpass := lfPasses_sound hden hδ_ge hchk
      have htot_eq := sumTail333_add tbl seq 1 e3.1 e3.2
      have he3_ge : 5 * 16384 ≤ e3.1 ∧ 7 * 32768 ≤ e3.2 := by
        dsimp only [e3, e2, e1, addE3]
        cases memNat gSet 4 <;> cases memNat gSet 6 <;> cases memNat gSet 8 <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hOrem_sub_Erem :
          (∑ x ∈ O \ O3, wfn (l1Weight x)) - (∑ x ∈ E \ E3, wfn (l1Weight x)) ≤
          (((sumTail333 tbl seq 1 0 0).1 : ℝ) * δ + ((sumTail333 tbl seq 1 0 0).2 : ℝ)) / (dpScale : ℝ) +
          (((e3.1 - 5 * 16384 : ℕ) : ℝ) * δ + ((e3.2 - 7 * 32768 : ℕ) : ℝ)) / (dpScale : ℝ) := by
        have hsum_all := Finset.sum_le_sum hcoset_all
        rw [Finset.sum_add_distrib, hswap, ← hOrem_part] at hsum_all
        have hG_split : ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u) ≤
            (∑ j ∈ Gfin, ((E3_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + 3 ≤ wt u), wfn (wt u)) +
            (∑ j ∈ Gfin, ((Erem_wt j).card : ℝ) * wfn j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_ev : Even j := (Finset.mem_filter.mp hj).2.1
          have hcard_eq : ((E_wt j).card : ℝ) = ((E3_wt j).card : ℝ) + ((Erem_wt j).card : ℝ) := by
            exact_mod_cast hEwt_split j hj_ev
          rw [hcard_eq, add_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hG_cancel j hj).1 (Nat.cast_nonneg _))
        linarith only [hsum_all, hG_split, hErem_lb, htail_le, hE3_term_le]
      have hT3_id : (5 / 8 : ℝ) * δ + 7 / 4 = (((5 * 16384 : ℕ) : ℝ) * δ + ((7 * 32768 : ℕ) : ℝ)) / (dpScale : ℝ) := by
        norm_num [dpScale]; ring
      have hsum_combine :
          (((5 * 16384 : ℕ) : ℝ) * δ + ((7 * 32768 : ℕ) : ℝ)) / (dpScale : ℝ) +
          (((e3.1 - 5 * 16384 : ℕ) : ℝ) * δ + ((e3.2 - 7 * 32768 : ℕ) : ℝ)) / (dpScale : ℝ) +
          (((sumTail333 tbl seq 1 0 0).1 : ℝ) * δ + ((sumTail333 tbl seq 1 0 0).2 : ℝ)) / (dpScale : ℝ) =
          (((sumTail333 tbl seq 1 e3.1 e3.2).1 : ℝ) * δ + ((sumTail333 tbl seq 1 e3.1 e3.2).2 : ℝ)) / (dpScale : ℝ) := by
        rw [htot_eq]; dsimp only
        have hc1 : ((5 * 16384 : ℕ) : ℝ) + ((e3.1 - 5 * 16384 : ℕ) : ℝ) = (e3.1 : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le he3_ge.1
        have hc2 : ((7 * 32768 : ℕ) : ℝ) + ((e3.2 - 7 * 32768 : ℕ) : ℝ) = (e3.2 : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le he3_ge.2
        calc (((5 * 16384 : ℕ) : ℝ) * δ + ((7 * 32768 : ℕ) : ℝ)) / (dpScale : ℝ) +
              (((e3.1 - 5 * 16384 : ℕ) : ℝ) * δ + ((e3.2 - 7 * 32768 : ℕ) : ℝ)) / (dpScale : ℝ) +
              (((sumTail333 tbl seq 1 0 0).1 : ℝ) * δ + ((sumTail333 tbl seq 1 0 0).2 : ℝ)) / (dpScale : ℝ)
            = ((((5 * 16384 : ℕ) : ℝ) + ((e3.1 - 5 * 16384 : ℕ) : ℝ) + ((sumTail333 tbl seq 1 0 0).1 : ℝ)) * δ +
               (((7 * 32768 : ℕ) : ℝ) + ((e3.2 - 7 * 32768 : ℕ) : ℝ) + ((sumTail333 tbl seq 1 0 0).2 : ℝ))) / (dpScale : ℝ) := by ring
          _ = (((e3.1 + (sumTail333 tbl seq 1 0 0).1 : ℕ) : ℝ) * δ +
               ((e3.2 + (sumTail333 tbl seq 1 0 0).2 : ℕ) : ℝ)) / (dpScale : ℝ) := by
              rw [hc1, hc2]; push_cast; ring
      change (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤ δ
      linarith only [hO_split, hE_split, hT3.1, hOrem_sub_Erem, hT3_id, hsum_combine, hpass]
    · rw [hble9] at hchk; simp at hchk

/-- Helper spec for `schurCollect`: relates the collected `(hiA, hiB, caps, dAs, dBs)` to layer sums! -/
theorem schurCollect_spec (seq : List ℕ) (Dmax : ℕ → ℕ) (s1 W0 kw0 : ℕ)
    (tbl : List (ℕ × ℕ × ℕ)) {m : ℕ} (base : ℕ) (xs : Fin m → ℕ) (vs : Fin m → ℕ × ℕ) :
    let res := schurCollect seq Dmax s1 W0 kw0 tbl (List.ofFn xs) (List.ofFn vs) base
    res.1 = ∑ i : Fin m, pow2 (base + i.1 - 2) * (bestCosetFromTable tbl (max (xs i) (W0 + 2))).1 ∧
    res.2.1 = ∑ i : Fin m, pow2 (base + i.1 - 2) * (bestCosetFromTable tbl (max (xs i) (W0 + 2))).2 ∧
    res.2.2.1 = List.ofFn (fun i : Fin m => schurCapK seq Dmax s1 W0 (base + i.1) kw0) ∧
    res.2.2.2.1 = List.ofFn (fun i : Fin m => (vs i).1 - (bestCosetFromTable tbl (max (xs i) (W0 + 2))).1) ∧
    res.2.2.2.2 = List.ofFn (fun i : Fin m => (vs i).2 - (bestCosetFromTable tbl (max (xs i) (W0 + 2))).2) := by
  induction m generalizing base with
  | zero => simp [schurCollect]
  | succ m ih =>
    have hih := ih (base + 1) (fun i => xs i.succ) (fun i => vs i.succ)
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [schurCollect, natMax_eq]
    dsimp only at hih ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, hih.1]; congr 1
      refine Finset.sum_congr rfl fun i _ => by congr 2; simp only [Fin.val_succ]; omega
    · rw [Fin.sum_univ_succ, hih.2.1]; congr 1
      refine Finset.sum_congr rfl fun i _ => by congr 2; simp only [Fin.val_succ]; omega
    · rw [List.ofFn_succ, hih.2.2.1]; congr 1
      exact congrArg List.ofFn (funext fun i => by simp only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1])
    · rw [List.ofFn_succ, hih.2.2.2.1]
    · rw [List.ofFn_succ, hih.2.2.2.2]

/-- **Soundness of `checkSeqGen` (`Riesz(T) ≤ δ` assuming no low-determinant dual sublattice):**
Handles BOTH the direct base check AND the Schur `m = 1` + Abel summation check! -/
theorem checkSeqGen_sound {R n : ℕ} (hn18 : n ≤ 18) (hR1 : 1 ≤ R) (hR8 : R ≤ 8) (hRn : R ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ a : Fin R, h a ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun a => vecQ (h a)))
    (hh_mono : ∀ a b : Fin R, a ≤ b → l1Weight (h a) ≤ l1Weight (h b))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun a : Fin j.1 => vecQ (h ⟨a.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (Dmax : ℕ → ℕ)
    (hno_det : ∀ (r : ℕ), 3 ≤ r → r ≤ 8 →
      ∀ (g : Fin r → Fin n → ℤ), (∀ a, g a ∈ ternaryRels v) →
        LinearIndependent ℝ (fun a => vecR (g a)) →
        (Dmax r : ℝ) < (gramMat (fun a => vecR (g a))).det)
    {d_num d_den : ℕ} {δ : ℝ} (hden : 0 < d_den) (hδ_nn : 0 ≤ δ)
    (hδ_ge : (d_num : ℝ) / (d_den : ℝ) ≤ δ)
    (hchk : checkSeqGen n (List.ofFn fun a : Fin R => l1Weight (h a)) Dmax d_num d_den = true) :
    (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
    (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤ δ := by
  classical
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
  let s1 := l1Weight (h ⟨0, hR1⟩)
  let wfn : ℕ → ℝ := fun k => (δ + (k : ℝ)) / (2 : ℝ) ^ k
  have hwfn_nn : ∀ k, 0 ≤ wfn k := fun k => by dsimp only [wfn]; positivity
  have hs1_getD : listGetD seq 0 0 = s1 := listGetD_ofFn (fun a : Fin R => l1Weight (h a)) hR1
  have hs1_3 : 3 ≤ s1 := by
    have h0r := (Finset.mem_filter.mp (hh_O ⟨0, hR1⟩)).1
    have h0o := (Finset.mem_filter.mp (hh_O ⟨0, hR1⟩)).2
    have h0ne : h ⟨0, hR1⟩ ≠ 0 := by rintro h0'; rw [h0', l1Weight_zero] at h0o; exact Nat.not_odd_zero h0o
    exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos h0r h0ne
  have hs1_odd : Odd s1 := (Finset.mem_filter.mp (hh_O ⟨0, hR1⟩)).2
  let nOdd := buildNOdd seq n
  let gSet := (evenList (n - s1)).filter fun j =>
    let (aa, ab) := aCoeffGen seq n j
    lfLeDlo aa ab (wScaledA j) (wScaledB j) d_num d_den
  let tbl := buildCosetTable seq nOdd n s1 gSet
  let LR := oddCosets h
  let wt : (Fin n → ZMod 2) → ℕ := fun u => (Finset.univ.filter fun i : Fin n => u i ≠ 0).card
  have hwt_eq_l1 : ∀ x ∈ O, wt (suppVec x) = l1Weight x := fun x hx => by
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
    rw [← supp_card_eq_l1Weight hbox]
    dsimp only [wt]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact suppVec_ne_zero_iff_mem_supp hbox i
  -- Step 1: Even-elimination master inequality on ALL `O` and `E`:
  -- `∑_O wfn - ∑_E wfn ≤ ∑_{u ∈ Une} (cosetEntry(wt u).1 * δ + cosetEntry(wt u).2) / dpScale`!
  let Une := LR.filter (fun u => (O.filter fun x => suppVec x = u).Nonempty)
  have hmaster : (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤
      ∑ u ∈ Une,
        (((cosetEntry seq nOdd s1 gSet (wt u)).1 : ℝ) * δ +
         ((cosetEntry seq nOdd s1 gSet (wt u)).2 : ℝ)) / (dpScale : ℝ) := by
    let E_wt : ℕ → Finset (Fin n → ℤ) := fun j => (ternaryRels v).filter fun x => x ≠ 0 ∧ l1Weight x = j
    have hO_part : ∑ x ∈ O, wfn (l1Weight x) =
        ∑ u ∈ Une, ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext x; simp only [Une, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hx
          have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hx).1).1
          exact ⟨suppVec x, ⟨mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hh_span x hx, rfl⟩,
            (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hx).2⟩,
            ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩, hx, rfl⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      · intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro x h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcoset_all : ∀ u ∈ Une,
        ∑ x ∈ O.filter (fun x => suppVec x = u), wfn (l1Weight x) ≤
          (((cosetEntry seq nOdd s1 gSet (wt u)).1 : ℝ) * δ +
           ((cosetEntry seq nOdd s1 gSet (wt u)).2 : ℝ)) / (dpScale : ℝ) +
          ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ wt u ∧ j ∈ gSet),
            ((E_wt j).card : ℝ) * wfn (wt u) := by
      intro u hu
      obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hu).2
      have hx₀O := (Finset.mem_filter.mp hx₀).1
      have hwt_u : wt u = l1Weight x₀ := by rw [← (Finset.mem_filter.mp hx₀).2, hwt_eq_l1 x₀ hx₀O]
      have hs_odd : Odd (wt u) := hwt_u ▸ (Finset.mem_filter.mp hx₀O).2
      have hs3 : 3 ≤ wt u := by
        rw [hwt_u]
        have hne0 : x₀ ≠ 0 := by
          rintro rfl
          have ho := (Finset.mem_filter.mp hx₀O).2
          rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
        exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hx₀O).1 hne0
      have hsn : wt u ≤ n := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
      exact cosetEntry_sound hn18 hR8 hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
        hR1 gSet hδ_nn u (wt u) hs_odd hs3 hsn (O.filter fun x => suppVec x = u)
        (fun x hx => (Finset.mem_filter.mp hx).1) (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun x hx => by rw [← hwt_eq_l1 x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2])
    let Gfin : Finset ℕ := (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j ∈ gSet)
    have hE_lb : ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * wfn j ≤ ∑ x ∈ E, wfn (l1Weight x) := by
      have hsub : Gfin.biUnion E_wt ⊆ E := by
        intro x hx; obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
        have hxj' := Finset.mem_filter.mp hxj
        exact Finset.mem_filter.mpr ⟨hxj'.1, hxj'.2.1, hxj'.2.2.symm ▸ (Finset.mem_filter.mp hj).2.1⟩
      have hdisj : Set.PairwiseDisjoint (Gfin : Set ℕ) E_wt := by
        intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro x h1 h2; exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      calc ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * wfn j
          = ∑ j ∈ Gfin, ∑ x ∈ E_wt j, wfn (l1Weight x) := Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2.2], Finset.sum_const, nsmul_eq_mul]
        _ = ∑ x ∈ Gfin.biUnion E_wt, wfn (l1Weight x) := (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ x ∈ E, wfn (l1Weight x) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hwfn_nn _)
    have hswap : ∑ u ∈ Une, ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ wt u ∧ j ∈ gSet),
          ((E_wt j).card : ℝ) * wfn (wt u) =
        ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + s1 ≤ wt u), wfn (wt u) := by
      have h1 : ∀ u ∈ Une,
          ∑ j ∈ (Finset.range (n + 1)).filter (fun j => Even j ∧ 4 ≤ j ∧ j + s1 ≤ wt u ∧ j ∈ gSet),
            ((E_wt j).card : ℝ) * wfn (wt u) =
          ∑ j ∈ Gfin, if j + s1 ≤ wt u then ((E_wt j).card : ℝ) * wfn (wt u) else 0 := fun u _ => by
        rw [← Finset.sum_filter]; congr 1; ext j; simp [Gfin]; tauto
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, ← Finset.sum_filter]
    have hG_cancel : ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * ∑ u ∈ Une.filter (fun u => j + s1 ≤ wt u), wfn (wt u) ≤
        ∑ j ∈ Gfin, ((E_wt j).card : ℝ) * wfn j := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rcases (Finset.mem_filter.mp hj).2 with ⟨_, hj4, hjg⟩
      have hj_mem := List.mem_filter.mp hjg
      have hj_le : j ≤ n - s1 := ((mem_evenList (by omega : n - s1 ≤ 18) j).mp hj_mem.1).2.2
      have hlf := lfLeDlo_sound hden hδ_ge hj_mem.2
      have haG := aCoeffGen_sound hn18 hR8 hRn hv_pos hv_inj hh_O hh_li hh_mono hh_greedy hR1 hδ_nn j hj4
      dsimp only at haG
      have hset_eq : Une.filter (fun u => j + s1 ≤ wt u) =
          LR.filter (fun u => (O.filter fun x => suppVec x = u).Nonempty ∧ j + s1 ≤ wt u) := by
        ext u; simp [Une, and_assoc]
      rw [hset_eq]
      have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
      have hdiv := div_le_div_of_nonneg_right hlf (le_of_lt hS)
      rw [wScaled_eq (by omega) (by omega) δ] at hdiv
      have h2le := le_trans haG hdiv
      rw [← Finset.mul_sum] at h2le; linarith only [h2le]
    have hsum_all := Finset.sum_le_sum hcoset_all
    rw [Finset.sum_add_distrib, hswap, ← hO_part] at hsum_all
    linarith only [hsum_all, hG_cancel, hE_lb]
  -- Step 2: Partition `Une` into layers `Ulay a = Une ∩ (Lsub (a+1) \ Lsub a)` for `a : Fin R`!
  let Lsub : ∀ k, k ≤ R → Finset (Fin n → ZMod 2) := fun k hk =>
    oddCosets (fun a : Fin k => h ⟨a.1, by omega⟩)
  have hLsub_eq : ∀ {k₁ k₂} (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ = k₂ → Lsub k₁ h1 = Lsub k₂ h2 := by
    rintro _ _ _ _ rfl; rfl
  have hLsub_mono : ∀ k₁ k₂ (h1 : k₁ ≤ R) (h2 : k₂ ≤ R), k₁ ≤ k₂ → Lsub k₁ h1 ⊆ Lsub k₂ h2 := by
    intro k₁ k₂ h1 h2 hle u hu
    rw [mem_oddCosets, mem_mod2Lattice] at hu ⊢
    rcases hu with ⟨⟨z, hz, rfl⟩, hp⟩
    refine ⟨⟨z, Submodule.span_mono ?_ hz, rfl⟩, hp⟩
    rintro _ ⟨a, rfl⟩; exact ⟨⟨a.1, by omega⟩, rfl⟩
  have hLsub_card : ∀ k (hk1 : 1 ≤ k) (hkR : k ≤ R), (Lsub k hkR).card = 2 ^ (k - 1) := by
    intro k hk1 hkR
    have hli_k : LinearIndependent ℚ (fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      hh_li.comp (fun a : Fin k => (⟨a.1, by omega⟩ : Fin R))
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have h0_mem : vecQ (h ⟨0, hR1⟩) ∈ Submodule.span ℚ (Set.range fun a : Fin k => vecQ (h ⟨a.1, by omega⟩)) :=
      Submodule.subset_span ⟨⟨0, hk1⟩, rfl⟩
    have h0_box := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, hR1⟩)).1).1
    exact card_oddCosets_eq hk1 (by omega) hli_k h0_mem
      ((mod2Parity_eq_one_iff_odd h0_box).mpr (Finset.mem_filter.mp (hh_O ⟨0, hR1⟩)).2)
  have hLsub_0 : Lsub 0 (Nat.zero_le R) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
    obtain ⟨z, hz_in, rfl⟩ := mem_mod2Lattice.mp (mem_oddCosets.mp hu).1
    have hbot : Submodule.span ℚ (Set.range fun a : Fin 0 => vecQ (h ⟨a.1, by omega⟩)) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [hbot] at hz_in
    have hz0 : z = 0 := by funext i; have := congrFun hz_in i; dsimp [vecQ] at this; exact_mod_cast this
    have hp := (mem_oddCosets.mp hu).2; rw [hz0, suppVec_zero] at hp; simp [mod2Parity] at hp
  let Ulay : Fin R → Finset (Fin n → ZMod 2) := fun a =>
    Une ∩ (Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
  have hUne_part : Une = Finset.univ.biUnion Ulay := by
    ext u; simp only [Ulay, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro hu
      have huR : u ∈ Lsub R le_rfl := (Finset.mem_filter.mp hu).1
      have hex : ∃ k : ℕ, ∃ hk : k ≤ R, u ∈ Lsub k hk := ⟨R, le_rfl, huR⟩
      set kmin := Nat.find hex
      obtain ⟨hkmin_le, hu_in⟩ := Nat.find_spec hex
      have hkmin_pos : 1 ≤ kmin := by
        by_contra h0; push Not at h0
        have hk0 : kmin = 0 := by omega
        have : Lsub kmin hkmin_le = ∅ := (hLsub_eq hkmin_le (Nat.zero_le R) hk0).trans hLsub_0
        rw [this] at hu_in; exact Finset.notMem_empty u hu_in
      have hnot_prev : u ∉ Lsub (kmin - 1) (by omega) := fun hp =>
        Nat.find_min hex (show kmin - 1 < kmin by omega) ⟨by omega, hp⟩
      refine ⟨⟨kmin - 1, by omega⟩, hu, ?_, hnot_prev⟩
      rw [hLsub_eq (by dsimp; omega) hkmin_le (by dsimp; omega)]
      exact hu_in
    · rintro ⟨_, hu, _, _⟩; exact hu
  have hdisj_lay : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin R)) : Set (Fin R)) Ulay := by
    intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro u hua hub
    have ha' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hua).2
    have hb' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hub).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hb'.2 (hLsub_mono (a.1 + 1) b.1 (by omega) (by omega) (by omega) ha'.1)
    · exact ha'.2 (hLsub_mono (b.1 + 1) a.1 (by omega) (by omega) (by omega) hb'.1)
  have hUlay_card : ∀ a : Fin R, (Ulay a).card ≤ if a.1 = 0 then 1 else pow2 (a.1 - 1) := by
    intro a
    have hc := Finset.card_le_card (Finset.inter_subset_right : Ulay a ⊆ Lsub (a.1 + 1) (by omega) \ Lsub a.1 (by omega))
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub_mono a.1 (a.1 + 1) (by omega) (by omega) (by omega)),
      hLsub_card (a.1 + 1) (by omega) (by omega)] at hc
    by_cases ha0 : a.1 = 0
    · have h0e : Lsub a.1 (by omega) = ∅ := (hLsub_eq (by omega) (Nat.zero_le R) ha0).trans hLsub_0
      rw [h0e, Finset.card_empty] at hc
      have h1 : 2 ^ (a.1 + 1 - 1) - 0 = 1 := by rw [ha0]; rfl
      rw [h1] at hc
      have hite : (if a.1 = 0 then 1 else pow2 (a.1 - 1)) = 1 := by simp [ha0]
      rw [hite]; dsimp only [Ulay]; rw [h0e]; exact hc
    · rw [hLsub_card a.1 (by omega) (by omega)] at hc
      simp only [ha0, ↓reduceIte, pow2_eq (by omega : a.1 - 1 ≤ 8)]
      simp only [Nat.add_sub_cancel] at hc
      have h2a : 2 ^ a.1 = 2 * 2 ^ (a.1 - 1) := by
        have : a.1 = (a.1 - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      dsimp only [Ulay]; omega
  have hUlay_entry_le : ∀ (a : Fin R) (u : Fin n → ZMod 2), u ∈ Ulay a → ∀ loS, loS ≤ wt u →
      (cosetEntry seq nOdd s1 gSet (wt u)).1 ≤ (bestCosetFromTable tbl loS).1 ∧
      (cosetEntry seq nOdd s1 gSet (wt u)).2 ≤ (bestCosetFromTable tbl loS).2 := by
    intro a u hu loS hlo
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
    have hxO := (Finset.mem_filter.mp hx).1
    have hxu := (Finset.mem_filter.mp hx).2
    have hwt_odd : Odd (wt u) := by rw [← hxu, hwt_eq_l1 x hxO]; exact (Finset.mem_filter.mp hxO).2
    have hwt3 : 3 ≤ wt u := by
      rw [← hxu, hwt_eq_l1 x hxO]
      have hne0 : x ≠ 0 := by
        rintro rfl
        have ho := (Finset.mem_filter.mp hxO).2
        rw [l1Weight_zero] at ho; exact Nat.not_odd_zero ho
      exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos (Finset.mem_filter.mp hxO).1 hne0
    have hwt_n : wt u ≤ n := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
    have hmem_tbl : (wt u, (cosetEntry seq nOdd s1 gSet (wt u)).1, (cosetEntry seq nOdd s1 gSet (wt u)).2) ∈ tbl :=
      List.mem_map.mpr ⟨wt u, (mem_oddList hn18 (wt u)).mpr ⟨hwt_odd, hwt3, hwt_n⟩, rfl⟩
    exact bestCosetGo_mem_le loS tbl 0 0 hmem_tbl hlo
  have hUlay_wt_ge : ∀ (a : Fin R) (u : Fin n → ZMod 2), u ∈ Ulay a → l1Weight (h a) ≤ wt u := by
    intro a u hu
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
    have hxO := (Finset.mem_filter.mp hx).1
    have hxu := (Finset.mem_filter.mp hx).2
    have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2
    have hx_notV : vecQ x ∉ Submodule.span ℚ (Set.range fun i : Fin a.1 => vecQ (h ⟨i.1, by omega⟩)) := by
      intro hin; apply hnot
      have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp hxO).1).1
      exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨x, hin, hxu⟩,
        hxu ▸ (mod2Parity_eq_one_iff_odd hbox).mpr (Finset.mem_filter.mp hxO).2⟩
    rw [← hxu, hwt_eq_l1 x hxO]; exact hh_greedy a x hxO hx_notV
  -- Unfold `checkSeqGen`!
  unfold checkSeqGen at hchk
  change (let s1' := listGetD seq 0 0; _) = true at hchk
  dsimp only at hchk
  rw [hs1_getD] at hchk
  let vLoFn : Fin R → ℕ × ℕ := fun a => bestCosetFromTable tbl (l1Weight (h a))
  have hvLo_eq : seq.map (fun sk => bestCosetFromTable tbl sk) = List.ofFn vLoFn := by
    dsimp only [seq, vLoFn]; rw [List.map_ofFn]; rfl
  change (if lfPasses (sumBaseGen (seq.map fun sk => bestCosetFromTable tbl sk) 1 0 0).1
            (sumBaseGen (seq.map fun sk => bestCosetFromTable tbl sk) 1 0 0).2 d_num d_den then true
          else if Nat.ble seq.length 1 then false
          else trySchurW0 n seq Dmax d_num d_den s1 tbl (seq.map fun sk => bestCosetFromTable tbl sk) s1 9) = true at hchk
  rw [hvLo_eq] at hchk
  -- Case 1: base check passed!
  cases hbase : lfPasses (sumBaseGen (List.ofFn vLoFn) 1 0 0).1 (sumBaseGen (List.ofFn vLoFn) 1 0 0).2 d_num d_den
  · -- Case 2: Schur `m = 1` + Abel summation passed!
    simp only [hbase, Bool.false_eq_true, ↓reduceIte] at hchk
    have hlenR : seq.length = R := by simp [seq]
    rw [hlenR] at hchk
    cases hRle1 : Nat.ble R 1
    · simp only [hRle1, Bool.false_eq_true, ↓reduceIte] at hchk
      have hR2 : 2 ≤ R := by have := (ble_iff R 1).not.mp (by simp [hRle1]); omega
      obtain ⟨W0, hW0_odd, _, _, hschur_chk⟩ := trySchurW0_spec n seq Dmax d_num d_den s1 tbl (List.ofFn vLoFn) s1 9 hs1_odd hchk
      -- Unpack `checkSeqSchurW0`!
      unfold checkSeqSchurW0 at hschur_chk
      have hseq_cons : seq = s1 :: List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)) := by
        apply List.ext_getElem
        · simp [seq]; omega
        · intro idx h1 h2
          cases idx with
          | zero => simp [seq, s1]
          | succ m => simp [seq]
      have hvLo_cons : List.ofFn vLoFn = vLoFn ⟨0, hR1⟩ :: List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩) := by
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          cases idx with
          | zero => simp
          | succ m => simp
      set kw0 := countLe seq W0
      dsimp only at hschur_chk
      have hchk' : lfPasses
          ((vLoFn ⟨0, hR1⟩).1 +
            (schurCollect seq Dmax s1 W0 kw0 tbl
              (List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)))
              (List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)) 2).1 +
            abelCapSumAux
              (schurCollect seq Dmax s1 W0 kw0 tbl
                (List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)))
                (List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)) 2).2.2.1
              (suffixMaxList (schurCollect seq Dmax s1 W0 kw0 tbl
                (List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)))
                (List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)) 2).2.2.2.1))
          ((vLoFn ⟨0, hR1⟩).2 +
            (schurCollect seq Dmax s1 W0 kw0 tbl
              (List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)))
              (List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)) 2).2.1 +
            abelCapSumAux
              (schurCollect seq Dmax s1 W0 kw0 tbl
                (List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)))
                (List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)) 2).2.2.1
              (suffixMaxList (schurCollect seq Dmax s1 W0 kw0 tbl
                (List.ofFn (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩)))
                (List.ofFn (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)) 2).2.2.2.2))
          d_num d_den = true := by
        have h1 := hschur_chk
        rw [hseq_cons, hvLo_cons] at h1
        dsimp only at h1
        rw [← hseq_cons] at h1
        exact h1
      have hpass := lfPasses_sound hden hδ_ge hchk'
      have hsc := schurCollect_spec seq Dmax s1 W0 kw0 tbl 2
        (fun i : Fin (R - 1) => l1Weight (h ⟨i.1 + 1, by omega⟩))
        (fun i : Fin (R - 1) => vLoFn ⟨i.1 + 1, by omega⟩)
      dsimp only at hsc
      -- Define `P_i = |(Ulay (i+1)).filter (wt · ≤ W0)|` for `i : Fin (R - 1)`!
      let Pfn : Fin (R - 1) → ℕ := fun i => ((Ulay ⟨i.1 + 1, by omega⟩).filter fun u => wt u ≤ W0).card
      let Plist := List.ofFn Pfn
      let capsList := List.ofFn (fun i : Fin (R - 1) => schurCapK seq Dmax s1 W0 (2 + i.1) kw0)
      let dAList := List.ofFn (fun i : Fin (R - 1) =>
        (vLoFn ⟨i.1 + 1, by omega⟩).1 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1)
      let dBList := List.ofFn (fun i : Fin (R - 1) =>
        (vLoFn ⟨i.1 + 1, by omega⟩).2 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2)
      -- Verify prefix cap condition `∀ m < R - 1, (Plist.take (m+1)).sum ≤ capsList[m]` via `schur_m1_or_low_det`!
      have hP_prefix : ∀ m (hm : m < capsList.length), (Plist.take (m + 1)).sum ≤ capsList[m] := by
        intro m hm
        have hmR : m < R - 1 := by simpa [capsList] using hm
        have htake_sum : (Plist.take (m + 1)).sum = ∑ i : Fin (m + 1), Pfn ⟨i.1, by omega⟩ := by
          have htk : Plist.take (m + 1) = List.ofFn (fun i : Fin (m + 1) => Pfn ⟨i.1, by omega⟩) := by
            apply List.ext_getElem; · simp [Plist]; omega
            · intro j h1 h2; simp only [Plist, List.getElem_take, List.getElem_ofFn]
          rw [htk, List.sum_ofFn]
        rw [htake_sum]
        have hcap_val : capsList[m] = schurCapK seq Dmax s1 W0 (2 + m) kw0 := by simp [capsList]
        rw [hcap_val]
        -- Show `∑_{i ≤ m} Pfn i ≤ |(Lsub (m+2)).filter (u ≠ u0 ∧ ∃ x ∈ O, suppVec x = u ∧ l1Weight x ≤ W0)|`!
        let S_m := (Lsub (2 + m) (by omega)).filter fun u =>
          u ≠ suppVec (h ⟨0, hR1⟩) ∧ ∃ x ∈ O, suppVec x = u ∧ l1Weight x ≤ W0
        have hL1_eq : Lsub 1 hR1 = {suppVec (h ⟨0, hR1⟩)} := by
          have hmem : suppVec (h ⟨0, hR1⟩) ∈ Lsub 1 hR1 := by
            have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨0, hR1⟩)).1).1
            exact mem_oddCosets.mpr ⟨mem_mod2Lattice.mpr ⟨h ⟨0, hR1⟩, Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩, rfl⟩,
              (mod2Parity_eq_one_iff_odd hbox).mpr hs1_odd⟩
          exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
            (by rw [Finset.card_singleton, hLsub_card 1 le_rfl hR1]; norm_num)).symm
        have hsub_union : (Finset.univ : Finset (Fin (m + 1))).biUnion
            (fun i => (Ulay ⟨i.1 + 1, by omega⟩).filter fun u => wt u ≤ W0) ⊆ S_m := by
          intro u hu
          obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
          have hu_lay := (Finset.mem_filter.mp hui).1
          have hu_W0 := (Finset.mem_filter.mp hui).2
          have hu_Une := (Finset.mem_inter.mp hu_lay).1
          have hu_sdiff := Finset.mem_sdiff.mp (Finset.mem_inter.mp hu_lay).2
          have hu_in_m : u ∈ Lsub (2 + m) (by omega) :=
            hLsub_mono (i.1 + 2) (2 + m) (by omega) (by omega) (by omega) hu_sdiff.1
          have hu_ne_u0 : u ≠ suppVec (h ⟨0, hR1⟩) := by
            intro heq; apply hu_sdiff.2
            have hu1 : u ∈ Lsub 1 hR1 := by rw [hL1_eq, heq]; exact Finset.mem_singleton_self _
            exact hLsub_mono 1 (i.1 + 1) hR1 (by omega) (by omega) hu1
          obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hu_Une).2
          have hxO := (Finset.mem_filter.mp hx).1
          have hxu := (Finset.mem_filter.mp hx).2
          refine Finset.mem_filter.mpr ⟨hu_in_m, hu_ne_u0, x, hxO, hxu, ?_⟩
          rwa [← hwt_eq_l1 x hxO, hxu]
        have hdisj_i : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1)))
            (fun i : Fin (m + 1) => (Ulay ⟨i.1 + 1, by omega⟩).filter fun u => wt u ≤ W0) := by
          intro i₁ _ i₂ _ hne; change Disjoint _ _
          have hd := hdisj_lay (Finset.mem_univ ⟨i₁.1 + 1, by omega⟩) (Finset.mem_univ ⟨i₂.1 + 1, by omega⟩)
            (fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)))
          exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd
        have hcard_le : ∑ i : Fin (m + 1), Pfn ⟨i.1, by omega⟩ ≤ S_m.card := by
          calc ∑ i : Fin (m + 1), Pfn ⟨i.1, by omega⟩
              = ((Finset.univ : Finset (Fin (m + 1))).biUnion
                  (fun i => (Ulay ⟨i.1 + 1, by omega⟩).filter fun u => wt u ≤ W0)).card :=
                (Finset.card_biUnion hdisj_i).symm
            _ ≤ S_m.card := Finset.card_le_card hsub_union
        exact le_trans hcard_le
          (schur_m1_or_low_det hRn hR8 hh_O hh_li hh_mono hh_span hh_greedy Dmax hno_det W0 (2 + m) (by omega) (by omega))
      -- Bound `∑_{u ∈ Une} (entry.1, entry.2)` componentwise via `abel_sum_cap`!
      have hA_bound : ∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).1 ≤
          (vLoFn ⟨0, hR1⟩).1 +
          (∑ i : Fin (R - 1), pow2 (2 + i.1 - 2) * (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1) +
          abelCapSumAux capsList (suffixMaxList dAList) := by
        rw [hUne_part, Finset.sum_biUnion hdisj_lay]
        -- Split `a = 0` and `a = i + 1`!
        have h0_le : ∑ u ∈ Ulay ⟨0, hR1⟩, (cosetEntry seq nOdd s1 gSet (wt u)).1 ≤ (vLoFn ⟨0, hR1⟩).1 := by
          calc ∑ u ∈ Ulay ⟨0, hR1⟩, (cosetEntry seq nOdd s1 gSet (wt u)).1
              ≤ ∑ _u ∈ Ulay ⟨0, hR1⟩, (vLoFn ⟨0, hR1⟩).1 := Finset.sum_le_sum fun u hu =>
                (hUlay_entry_le ⟨0, hR1⟩ u hu _ (hUlay_wt_ge ⟨0, hR1⟩ u hu)).1
            _ = (Ulay ⟨0, hR1⟩).card * (vLoFn ⟨0, hR1⟩).1 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 1 * (vLoFn ⟨0, hR1⟩).1 := Nat.mul_le_mul_right _ (by simpa using hUlay_card ⟨0, hR1⟩)
            _ = (vLoFn ⟨0, hR1⟩).1 := one_mul _
        have hsucc_le : ∀ i : Fin (R - 1),
            ∑ u ∈ Ulay ⟨i.1 + 1, by omega⟩, (cosetEntry seq nOdd s1 gSet (wt u)).1 ≤
              pow2 (2 + i.1 - 2) * (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1 +
              Pfn i * ((vLoFn ⟨i.1 + 1, by omega⟩).1 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1) := by
          intro i
          let a : Fin R := ⟨i.1 + 1, by omega⟩
          let lo := (vLoFn a).1
          let hi := (bestCosetFromTable tbl (max (l1Weight (h a)) (W0 + 2))).1
          have hhi_le : hi ≤ lo := (bestCosetFromTable_anti tbl (le_max_left (l1Weight (h a)) (W0 + 2))).1
          rw [← Finset.sum_filter_add_sum_filter_not (Ulay a) (fun u => wt u ≤ W0)]
          have h1 : ∑ u ∈ (Ulay a).filter (fun u => wt u ≤ W0), (cosetEntry seq nOdd s1 gSet (wt u)).1 ≤ Pfn i * lo := by
            calc _ ≤ ∑ _u ∈ (Ulay a).filter (fun u => wt u ≤ W0), lo := Finset.sum_le_sum fun u hu =>
                  (hUlay_entry_le a u (Finset.mem_filter.mp hu).1 _ (hUlay_wt_ge a u (Finset.mem_filter.mp hu).1)).1
              _ = Pfn i * lo := by rw [Finset.sum_const, smul_eq_mul]
          have h2 : ∑ u ∈ (Ulay a).filter (fun u => ¬ wt u ≤ W0), (cosetEntry seq nOdd s1 gSet (wt u)).1 ≤
              ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card * hi := by
            calc _ ≤ ∑ _u ∈ (Ulay a).filter (fun u => ¬ wt u ≤ W0), hi := Finset.sum_le_sum fun u hu => by
                  have hua := (Finset.mem_filter.mp hu).1
                  have hgt : W0 < wt u := by have := (Finset.mem_filter.mp hu).2; omega
                  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hua).1).2
                  have hodd_u : Odd (wt u) := by
                    rw [← (Finset.mem_filter.mp hx).2, hwt_eq_l1 x (Finset.mem_filter.mp hx).1]
                    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
                  have hW2 : W0 + 2 ≤ wt u := by
                    rcases hW0_odd with ⟨m1, hm1⟩; rcases hodd_u with ⟨m2, hm2⟩; omega
                  exact (hUlay_entry_le a u hua _ (max_le (hUlay_wt_ge a u hua) hW2)).1
              _ = _ := by rw [Finset.sum_const, smul_eq_mul]
          have hcard_tot : Pfn i + ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card = (Ulay a).card := by
            dsimp only [Pfn, a]
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h)]
            congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]
            by_cases hw : wt u ≤ W0 <;> simp [hw]
          have hcard_a : (Ulay a).card ≤ pow2 (2 + i.1 - 2) := by
            have := hUlay_card a; dsimp only [a] at this; simp at this
            have hsub : 2 + i.1 - 2 = i.1 := by omega
            rw [hsub]; exact this
          have hdecomp : Pfn i * lo = Pfn i * hi + Pfn i * (lo - hi) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hhi_le]
          have hmul : (Ulay a).card * hi ≤ pow2 (2 + i.1 - 2) * hi := Nat.mul_le_mul_right hi hcard_a
          have hcomb : Pfn i * hi + ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card * hi = (Ulay a).card * hi := by
            rw [← Nat.add_mul, hcard_tot]
          change _ ≤ pow2 (2 + i.1 - 2) * hi + Pfn i * (lo - hi)
          omega
        have hsplit_R : ∑ a : Fin R, ∑ u ∈ Ulay a, (cosetEntry seq nOdd s1 gSet (wt u)).1 =
            (∑ u ∈ Ulay ⟨0, hR1⟩, (cosetEntry seq nOdd s1 gSet (wt u)).1) +
            ∑ i : Fin (R - 1), ∑ u ∈ Ulay ⟨i.1 + 1, by omega⟩, (cosetEntry seq nOdd s1 gSet (wt u)).1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hR1⟩)]
          congr 1
          refine Finset.sum_bij (fun a ha => (⟨a.1 - 1, by
              have hne := (Finset.mem_erase.mp ha).1
              have hne0 : a.1 ≠ 0 := fun h0 => hne (Fin.ext h0); omega⟩ : Fin (R - 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb heq => by
              have ha0 : a.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp ha).1 (Fin.ext h0)
              have hb0 : b.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hb).1 (Fin.ext h0)
              have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
            (fun i _ => ⟨⟨i.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩, Fin.ext rfl⟩)
            (fun a ha => by
              have ha0 : a.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp ha).1 (Fin.ext h0)
              exact congrArg (fun x : Fin R => ∑ u ∈ Ulay x, (cosetEntry seq nOdd s1 gSet (wt u)).1)
                (Fin.ext (by dsimp; omega)))
        have hzip_eq : (List.zipWith (· * ·) Plist dAList).sum =
            ∑ i : Fin (R - 1), Pfn i * ((vLoFn ⟨i.1 + 1, by omega⟩).1 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1) := by
          have hz : List.zipWith (· * ·) Plist dAList =
              List.ofFn (fun i : Fin (R - 1) => Pfn i * ((vLoFn ⟨i.1 + 1, by omega⟩).1 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1)) := by
            apply List.ext_getElem
            · simp [Plist, dAList]
            · intro j h1 h2; simp [Plist, dAList]
          rw [hz, List.sum_ofFn]
        have habel := abel_sum_cap Plist capsList dAList (by simp [Plist, capsList]) (by simp [dAList, capsList]) hP_prefix
        have hsum_succ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (R - 1)))) fun i _ => hsucc_le i
        rw [Finset.sum_add_distrib, ← hzip_eq] at hsum_succ
        omega
      have hB_bound : ∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).2 ≤
          (vLoFn ⟨0, hR1⟩).2 +
          (∑ i : Fin (R - 1), pow2 (2 + i.1 - 2) * (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2) +
          abelCapSumAux capsList (suffixMaxList dBList) := by
        rw [hUne_part, Finset.sum_biUnion hdisj_lay]
        have h0_le : ∑ u ∈ Ulay ⟨0, hR1⟩, (cosetEntry seq nOdd s1 gSet (wt u)).2 ≤ (vLoFn ⟨0, hR1⟩).2 := by
          calc ∑ u ∈ Ulay ⟨0, hR1⟩, (cosetEntry seq nOdd s1 gSet (wt u)).2
              ≤ ∑ _u ∈ Ulay ⟨0, hR1⟩, (vLoFn ⟨0, hR1⟩).2 := Finset.sum_le_sum fun u hu =>
                (hUlay_entry_le ⟨0, hR1⟩ u hu _ (hUlay_wt_ge ⟨0, hR1⟩ u hu)).2
            _ = (Ulay ⟨0, hR1⟩).card * (vLoFn ⟨0, hR1⟩).2 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 1 * (vLoFn ⟨0, hR1⟩).2 := Nat.mul_le_mul_right _ (by simpa using hUlay_card ⟨0, hR1⟩)
            _ = (vLoFn ⟨0, hR1⟩).2 := one_mul _
        have hsucc_le : ∀ i : Fin (R - 1),
            ∑ u ∈ Ulay ⟨i.1 + 1, by omega⟩, (cosetEntry seq nOdd s1 gSet (wt u)).2 ≤
              pow2 (2 + i.1 - 2) * (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2 +
              Pfn i * ((vLoFn ⟨i.1 + 1, by omega⟩).2 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2) := by
          intro i
          let a : Fin R := ⟨i.1 + 1, by omega⟩
          let lo := (vLoFn a).2
          let hi := (bestCosetFromTable tbl (max (l1Weight (h a)) (W0 + 2))).2
          have hhi_le : hi ≤ lo := (bestCosetFromTable_anti tbl (le_max_left (l1Weight (h a)) (W0 + 2))).2
          rw [← Finset.sum_filter_add_sum_filter_not (Ulay a) (fun u => wt u ≤ W0)]
          have h1 : ∑ u ∈ (Ulay a).filter (fun u => wt u ≤ W0), (cosetEntry seq nOdd s1 gSet (wt u)).2 ≤ Pfn i * lo := by
            calc _ ≤ ∑ _u ∈ (Ulay a).filter (fun u => wt u ≤ W0), lo := Finset.sum_le_sum fun u hu =>
                  (hUlay_entry_le a u (Finset.mem_filter.mp hu).1 _ (hUlay_wt_ge a u (Finset.mem_filter.mp hu).1)).2
              _ = Pfn i * lo := by rw [Finset.sum_const, smul_eq_mul]
          have h2 : ∑ u ∈ (Ulay a).filter (fun u => ¬ wt u ≤ W0), (cosetEntry seq nOdd s1 gSet (wt u)).2 ≤
              ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card * hi := by
            calc _ ≤ ∑ _u ∈ (Ulay a).filter (fun u => ¬ wt u ≤ W0), hi := Finset.sum_le_sum fun u hu => by
                  have hua := (Finset.mem_filter.mp hu).1
                  have hgt : W0 < wt u := by have := (Finset.mem_filter.mp hu).2; omega
                  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hua).1).2
                  have hodd_u : Odd (wt u) := by
                    rw [← (Finset.mem_filter.mp hx).2, hwt_eq_l1 x (Finset.mem_filter.mp hx).1]
                    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
                  have hW2 : W0 + 2 ≤ wt u := by
                    rcases hW0_odd with ⟨m1, hm1⟩; rcases hodd_u with ⟨m2, hm2⟩; omega
                  exact (hUlay_entry_le a u hua _ (max_le (hUlay_wt_ge a u hua) hW2)).2
              _ = _ := by rw [Finset.sum_const, smul_eq_mul]
          have hcard_tot : Pfn i + ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card = (Ulay a).card := by
            dsimp only [Pfn, a]
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h)]
            congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]
            by_cases hw : wt u ≤ W0 <;> simp [hw]
          have hcard_a : (Ulay a).card ≤ pow2 (2 + i.1 - 2) := by
            have := hUlay_card a; dsimp only [a] at this; simp at this
            have hsub : 2 + i.1 - 2 = i.1 := by omega
            rw [hsub]; exact this
          have hdecomp : Pfn i * lo = Pfn i * hi + Pfn i * (lo - hi) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hhi_le]
          have hmul : (Ulay a).card * hi ≤ pow2 (2 + i.1 - 2) * hi := Nat.mul_le_mul_right hi hcard_a
          have hcomb : Pfn i * hi + ((Ulay a).filter (fun u => ¬ wt u ≤ W0)).card * hi = (Ulay a).card * hi := by
            rw [← Nat.add_mul, hcard_tot]
          change _ ≤ pow2 (2 + i.1 - 2) * hi + Pfn i * (lo - hi)
          omega
        have hsplit_R : ∑ a : Fin R, ∑ u ∈ Ulay a, (cosetEntry seq nOdd s1 gSet (wt u)).2 =
            (∑ u ∈ Ulay ⟨0, hR1⟩, (cosetEntry seq nOdd s1 gSet (wt u)).2) +
            ∑ i : Fin (R - 1), ∑ u ∈ Ulay ⟨i.1 + 1, by omega⟩, (cosetEntry seq nOdd s1 gSet (wt u)).2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hR1⟩)]
          congr 1
          refine Finset.sum_bij (fun a ha => (⟨a.1 - 1, by
              have hne := (Finset.mem_erase.mp ha).1
              have hne0 : a.1 ≠ 0 := fun h0 => hne (Fin.ext h0); omega⟩ : Fin (R - 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb heq => by
              have ha0 : a.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp ha).1 (Fin.ext h0)
              have hb0 : b.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hb).1 (Fin.ext h0)
              have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
            (fun i _ => ⟨⟨i.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩, Fin.ext rfl⟩)
            (fun a ha => by
              have ha0 : a.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp ha).1 (Fin.ext h0)
              exact congrArg (fun x : Fin R => ∑ u ∈ Ulay x, (cosetEntry seq nOdd s1 gSet (wt u)).2)
                (Fin.ext (by dsimp; omega)))
        have hzip_eq : (List.zipWith (· * ·) Plist dBList).sum =
            ∑ i : Fin (R - 1), Pfn i * ((vLoFn ⟨i.1 + 1, by omega⟩).2 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2) := by
          have hz : List.zipWith (· * ·) Plist dBList =
              List.ofFn (fun i : Fin (R - 1) => Pfn i * ((vLoFn ⟨i.1 + 1, by omega⟩).2 - (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2)) := by
            apply List.ext_getElem
            · simp [Plist, dBList]
            · intro j h1 h2; simp [Plist, dBList]
          rw [hz, List.sum_ofFn]
        have habel := abel_sum_cap Plist capsList dBList (by simp [Plist, capsList]) (by simp [dBList, capsList]) hP_prefix
        have hsum_succ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (R - 1)))) fun i _ => hsucc_le i
        rw [Finset.sum_add_distrib, ← hzip_eq] at hsum_succ
        omega
      -- Combine `hmaster`, `hA_bound`, `hB_bound`, `hsc`, and `hpass`!
      rw [hsc.1, hsc.2.1, hsc.2.2.1, hsc.2.2.2.1, hsc.2.2.2.2] at hpass
      have hA_R := (Nat.cast_le (α := ℝ)).mpr hA_bound
      have hB_R := (Nat.cast_le (α := ℝ)).mpr hB_bound
      have hsum_id : ∑ u ∈ Une,
          (((cosetEntry seq nOdd s1 gSet (wt u)).1 : ℝ) * δ + ((cosetEntry seq nOdd s1 gSet (wt u)).2 : ℝ)) / (dpScale : ℝ) =
          (((∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).1 : ℕ) : ℝ) * δ +
           ((∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).2 : ℕ) : ℝ)) / (dpScale : ℝ) := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
        simp only [Nat.cast_sum]
      have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
      have hdiv_le : (((∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).1 : ℕ) : ℝ) * δ +
          ((∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).2 : ℕ) : ℝ)) / (dpScale : ℝ) ≤
          ((((vLoFn ⟨0, hR1⟩).1 +
            (∑ i : Fin (R - 1), pow2 (2 + i.1 - 2) * (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).1) +
            abelCapSumAux capsList (suffixMaxList dAList) : ℕ) : ℝ) * δ +
           (((vLoFn ⟨0, hR1⟩).2 +
            (∑ i : Fin (R - 1), pow2 (2 + i.1 - 2) * (bestCosetFromTable tbl (max (l1Weight (h ⟨i.1 + 1, by omega⟩)) (W0 + 2))).2) +
            abelCapSumAux capsList (suffixMaxList dBList) : ℕ) : ℝ)) / (dpScale : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith only [hA_R, hB_R, hδ_nn]) (le_of_lt hS)
      change (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤ δ
      dsimp only [capsList, dAList, dBList] at hdiv_le
      linarith only [hmaster, hsum_id, hdiv_le, hpass]
    · simp [hRle1] at hchk
  · -- Base check passed!
    have hpass := lfPasses_sound hden hδ_ge hbase
    have hsb := sumBaseGen_ofFn vLoFn
    have hA_bound : ∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).1 ≤ (sumBaseGen (List.ofFn vLoFn) 1 0 0).1 := by
      rw [hUne_part, Finset.sum_biUnion hdisj_lay, hsb.1]
      refine Finset.sum_le_sum fun a _ => ?_
      calc ∑ u ∈ Ulay a, (cosetEntry seq nOdd s1 gSet (wt u)).1
          ≤ ∑ _u ∈ Ulay a, (vLoFn a).1 := Finset.sum_le_sum fun u hu =>
            (hUlay_entry_le a u hu _ (hUlay_wt_ge a u hu)).1
        _ = (Ulay a).card * (vLoFn a).1 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (if a.1 = 0 then 1 else pow2 (a.1 - 1)) * (vLoFn a).1 := Nat.mul_le_mul_right _ (hUlay_card a)
    have hB_bound : ∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).2 ≤ (sumBaseGen (List.ofFn vLoFn) 1 0 0).2 := by
      rw [hUne_part, Finset.sum_biUnion hdisj_lay, hsb.2]
      refine Finset.sum_le_sum fun a _ => ?_
      calc ∑ u ∈ Ulay a, (cosetEntry seq nOdd s1 gSet (wt u)).2
          ≤ ∑ _u ∈ Ulay a, (vLoFn a).2 := Finset.sum_le_sum fun u hu =>
            (hUlay_entry_le a u hu _ (hUlay_wt_ge a u hu)).2
        _ = (Ulay a).card * (vLoFn a).2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (if a.1 = 0 then 1 else pow2 (a.1 - 1)) * (vLoFn a).2 := Nat.mul_le_mul_right _ (hUlay_card a)
    have hA_R : ((∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).1 : ℕ) : ℝ) ≤
        ((sumBaseGen (List.ofFn vLoFn) 1 0 0).1 : ℝ) := by exact_mod_cast hA_bound
    have hB_R : ((∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).2 : ℕ) : ℝ) ≤
        ((sumBaseGen (List.ofFn vLoFn) 1 0 0).2 : ℝ) := by exact_mod_cast hB_bound
    have hsum_id : ∑ u ∈ Une,
        (((cosetEntry seq nOdd s1 gSet (wt u)).1 : ℝ) * δ + ((cosetEntry seq nOdd s1 gSet (wt u)).2 : ℝ)) / (dpScale : ℝ) =
        (((∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).1 : ℕ) : ℝ) * δ +
         ((∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).2 : ℕ) : ℝ)) / (dpScale : ℝ) := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [Nat.cast_sum]
    have hS : (0 : ℝ) < (dpScale : ℝ) := by norm_num [dpScale]
    have hdiv_le : (((∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).1 : ℕ) : ℝ) * δ +
        ((∑ u ∈ Une, (cosetEntry seq nOdd s1 gSet (wt u)).2 : ℕ) : ℝ)) / (dpScale : ℝ) ≤
        (((sumBaseGen (List.ofFn vLoFn) 1 0 0).1 : ℝ) * δ +
         ((sumBaseGen (List.ofFn vLoFn) 1 0 0).2 : ℝ)) / (dpScale : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith only [hA_R, hB_R, hδ_nn]) (le_of_lt hS)
    change (∑ x ∈ O, wfn (l1Weight x)) - (∑ x ∈ E, wfn (l1Weight x)) ≤ δ
    linarith only [hmaster, hsum_id, hdiv_le, hpass]

/-- **MASTER SECTION 4 THEOREM (`exists_low_det_of_checkOddDP`):**
For any `3 ≤ n ≤ 18`, `2 ≤ maxR ≤ 7`, `Dmax : ℕ → ℕ` with `n ^ (maxR + 1) ≤ Dmax (maxR + 1)`
(or for all odd `s ≤ n`, `s ^ (maxR + 1) ≤ Dmax (maxR + 1)`), rational lower bound
`d_num / d_den ≤ rieszDelta n`, and pure-kernel certificate `checkOddDP n maxR Dmax d_num d_den = true`:
every injective positive-integer counterexample `v : Fin n → ℕ` (`¬ HasLR v`) possesses a
rank-`r` dual sublattice (`3 ≤ r ≤ 8`) `h' : Fin r → Fin n → ℤ` in `ternaryRels v` with
`LinearIndependent ℝ (fun a i => (h' a i : ℝ))` and `(gramMat _).det ≤ (Dmax r : ℝ)`! -/
theorem exists_low_det_of_checkOddDP {n maxR : ℕ} (hn3 : 3 ≤ n) (hn18 : n ≤ 18)
    (hmaxR2 : 2 ≤ maxR) (hmaxR7 : maxR ≤ 7)
    (Dmax : ℕ → ℕ)
    (hmaxR_prune : ∀ s, Odd s → s ≤ n → s ^ (maxR + 1) ≤ Dmax (maxR + 1))
    {d_num d_den : ℕ} (hden : 0 < d_den) (hd_pos : 0 < d_num)
    (hδ_ge : (d_num : ℝ) / (d_den : ℝ) ≤ rieszDelta n)
    (hdp : checkOddDP n maxR Dmax d_num d_den = true)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v) :
    ∃ r : ℕ, 3 ≤ r ∧ r ≤ 8 ∧
      ∃ h' : Fin r → Fin n → ℤ,
        (∀ a : Fin r, h' a ∈ ternaryRels v) ∧
        LinearIndependent ℝ (fun a i => (h' a i : ℝ)) ∧
        (gramMat (fun a i => (h' a i : ℝ))).det ≤ (Dmax r : ℝ) := by
  classical
  by_contra hno
  push Not at hno
  have hno_det : ∀ (r : ℕ), 3 ≤ r → r ≤ 8 →
      ∀ (g : Fin r → Fin n → ℤ), (∀ a, g a ∈ ternaryRels v) →
        LinearIndependent ℝ (fun a => vecR (g a)) →
        (Dmax r : ℝ) < (gramMat (fun a => vecR (g a))).det := fun r hr3 hr8 g hg hli =>
    hno r hr3 hr8 g hg hli
  -- Obtain greedy odd-only basis `(R, h)` of `O`
  obtain ⟨R, h, hRn, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  let O := (ternaryRels v).filter (fun z => Odd (l1Weight z))
  let E := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
  have hh_wt_le : ∀ a : Fin R, l1Weight (h a) ≤ n := fun a => by
    have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O a)).1).1
    rw [← supp_card_eq_l1Weight hbox]
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
  have hh_wt_ge3 : ∀ a : Fin R, 3 ≤ l1Weight (h a) := fun a => by
    have hr := (Finset.mem_filter.mp (hh_O a)).1
    have ho := (Finset.mem_filter.mp (hh_O a)).2
    have hne : h a ≠ 0 := by rintro h0'; rw [h0', l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    exact l1Weight_ge_three_of_ne_zero hv_inj hv_pos hr hne
  -- Step 1: Hadamard pruning on every prefix `3 ≤ r ≤ min R 8` ⇒ `Dmax r < ∏_{a < r} l1Weight (h a)`!
  have hpref_gt : ∀ (r : ℕ) (_hr3 : 3 ≤ r) (hrR : r ≤ R) (_hr8 : r ≤ 8),
      Dmax r < ∏ a : Fin r, l1Weight (h ⟨a.1, by omega⟩) := by
    intro r hr3 hrR hr8
    let g : Fin r → Fin n → ℤ := fun a => h ⟨a.1, by omega⟩
    have hg_rels : ∀ a : Fin r, g a ∈ ternaryRels v := fun a => (Finset.mem_filter.mp (hh_O ⟨a.1, by omega⟩)).1
    have hg_liQ : LinearIndependent ℚ (fun a => vecQ (g a)) :=
      hh_li.comp (fun a : Fin r => (⟨a.1, by omega⟩ : Fin R))
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have hg_liR : LinearIndependent ℝ (fun a => vecR (g a)) := linearIndependent_real_of_rat hg_liQ
    have hgt := hno_det r hr3 hr8 g hg_rels hg_liR
    have hhad := gramMat_det_le_prod_normSq (fun a => vecR (g a))
    have hprod_eq : ∏ a : Fin r, normSq (vecR (g a)) = ((∏ a : Fin r, l1Weight (h ⟨a.1, by omega⟩) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun a _ =>
        normSq_vecR_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hg_rels a)).1)
    rw [hprod_eq] at hhad
    have hltR : (Dmax r : ℝ) < ((∏ a : Fin r, l1Weight (h ⟨a.1, by omega⟩) : ℕ) : ℝ) := lt_of_lt_of_le hgt hhad
    exact_mod_cast hltR
  -- Step 2: `R ≤ maxR` (else prefix of length `maxR + 1` contradicts `hmaxR_prune`)!
  have hR_le : R ≤ maxR := by
    by_contra hgt
    push Not at hgt
    have hp := hpref_gt (maxR + 1) (by omega) (by omega) (by omega)
    let smax := l1Weight (h ⟨maxR, by omega⟩)
    have hsmax_odd : Odd smax := (Finset.mem_filter.mp (hh_O ⟨maxR, by omega⟩)).2
    have hsmax_le : smax ≤ n := hh_wt_le ⟨maxR, by omega⟩
    have hprod_le : ∏ a : Fin (maxR + 1), l1Weight (h ⟨a.1, by omega⟩) ≤ smax ^ (maxR + 1) := by
      calc ∏ a : Fin (maxR + 1), l1Weight (h ⟨a.1, by omega⟩)
          ≤ ∏ _a : Fin (maxR + 1), smax := Finset.prod_le_prod fun a _ =>
            hh_mono ⟨a.1, by omega⟩ ⟨maxR, by omega⟩ (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
        _ = smax ^ (maxR + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpr := hmaxR_prune smax hsmax_odd hsmax_le
    omega
  -- Step 3: Walk `checkOddDPAux` down the actual greedy basis prefix `k = 0 .. R`!
  let seq := List.ofFn (fun a : Fin R => l1Weight (h a))
  have hwalk : ∀ k (hk : k ≤ R),
      checkOddDPAux n Dmax d_num d_den (seq.take k) k
        (∏ a : Fin k, l1Weight (h ⟨a.1, by omega⟩))
        (if hk0 : k = 0 then 3 else l1Weight (h ⟨k - 1, by omega⟩))
        (maxR - k) = true := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa [checkOddDP] using hdp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hrem_eq : maxR - k = (maxR - (k + 1)) + 1 := by omega
      rw [hrem_eq] at hprev
      unfold checkOddDPAux at hprev
      cases hcs : checkSeq n (seq.take k) Dmax d_num d_den
      · simp [hcs] at hprev
      · simp only [hcs, ↓reduceIte] at hprev
        let start := if hk0 : k = 0 then 3 else l1Weight (h ⟨k - 1, by omega⟩)
        let sk := l1Weight (h ⟨k, by omega⟩)
        have hstart_odd : start % 2 = 1 := by
          dsimp only [start]; split_ifs with hk0
          · rfl
          · exact Nat.odd_iff.mp (Finset.mem_filter.mp (hh_O ⟨k - 1, by omega⟩)).2
        have hstart_ge3 : 3 ≤ start := by
          dsimp only [start]; split_ifs with hk0
          · exact le_rfl
          · exact hh_wt_ge3 ⟨k - 1, by omega⟩
        have hsk_ge : start ≤ sk := by
          dsimp only [start, sk]; split_ifs with hk0
          · exact hh_wt_ge3 ⟨k, by omega⟩
          · exact hh_mono ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
        have hsk_le : sk ≤ n := hh_wt_le ⟨k, by omega⟩
        have hsk_odd : sk % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp (hh_O ⟨k, by omega⟩)).2
        have hstep := allOddFrom_spec n start _ 9 hprev sk hsk_ge hsk_le (by omega) (by omega)
        -- Show `¬ (3 ≤ k + 1 ∧ np ≤ Dmax (k + 1))` using `hpref_gt`!
        have hprod_succ : (∏ a : Fin k, l1Weight (h ⟨a.1, by omega⟩)) * sk =
            ∏ a : Fin (k + 1), l1Weight (h ⟨a.1, by omega⟩) := by
          rw [Fin.prod_univ_castSucc]; rfl
        have hnot_prune : (Nat.ble 3 (k + 1) && Nat.ble ((∏ a : Fin k, l1Weight (h ⟨a.1, by omega⟩)) * sk) (Dmax (k + 1))) = false := by
          cases hb : (Nat.ble 3 (k + 1) && Nat.ble ((∏ a : Fin k, l1Weight (h ⟨a.1, by omega⟩)) * sk) (Dmax (k + 1)))
          · rfl
          · exfalso
            rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb
            have hgt := hpref_gt (k + 1) hb.1 hk (by omega)
            rw [hprod_succ] at hb; omega
        simp only [hnot_prune, Bool.false_eq_true, ↓reduceIte] at hstep
        have htake_succ : seq.take k ++ [sk] = seq.take (k + 1) := by
          apply List.ext_getElem
          · simp [seq]; omega
          · intro i h1 h2
            by_cases hik : i < k
            · rw [List.getElem_append_left (by simp [seq]; omega)]; simp [seq]
            · have hik_eq : i = k := by simp [seq] at h1; omega
              subst i
              rw [List.getElem_append_right (by simp [seq, Nat.min_eq_left (show k ≤ R by omega)])]
              simp [seq, sk, Nat.min_eq_left (show k ≤ R by omega)]
        rw [htake_succ, hprod_succ] at hstep
        simpa [sk] using hstep
  have hdp_R := hwalk R le_rfl
  have htake_R : seq.take R = seq := List.take_of_length_le (by simp [seq])
  rw [htake_R] at hdp_R
  have hcheckSeq_true : checkSeq n seq Dmax d_num d_den = true := by
    cases hrem : maxR - R with
    | zero => rw [hrem] at hdp_R; exact hdp_R
    | succ rem =>
      rw [hrem] at hdp_R
      unfold checkOddDPAux at hdp_R
      cases hc : checkSeq n seq Dmax d_num d_den
      · simp [hc] at hdp_R
      · rfl
  -- Step 4: Dispatch `checkSeq n seq Dmax d_num d_den = true` to get `Riesz(T) ≤ rieszDelta n`!
  have hδ_pos : 0 < rieszDelta n := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hd_pos) (Nat.cast_pos.mpr hden)) hδ_ge
  have hδ_nn : 0 ≤ rieszDelta n := le_of_lt hδ_pos
  have hriesz_le :
      (∑ x ∈ O, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ E, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤ rieszDelta n := by
    by_cases hR0 : R = 0
    · -- `O = ∅` (since `V_0 = ⊥` spans `O`!)
      have hO_emp : O = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        have hsp := hh_span x hx
        have hbot : Submodule.span ℚ (Set.range fun a : Fin R => vecQ (h a)) = ⊥ := by
          rw [Set.range_eq_empty_iff.mpr ⟨fun a => Fin.elim0 (hR0 ▸ a)⟩, Submodule.span_empty]
        rw [hbot] at hsp
        have hx0 : x = 0 := by funext i; have := congrFun hsp i; dsimp [vecQ] at this; exact_mod_cast this
        have hodd0 := (Finset.mem_filter.mp hx).2
        rw [hx0, l1Weight_zero] at hodd0
        exact Nat.not_odd_zero hodd0
      rw [hO_emp, Finset.sum_empty, zero_sub]
      have hE_nn : 0 ≤ ∑ x ∈ E, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x :=
        Finset.sum_nonneg fun x _ => by positivity
      linarith only [hE_nn, hδ_nn]
    · have hR1 : 1 ≤ R := by omega
      unfold checkSeq at hcheckSeq_true
      cases hseq : seq with
      | nil =>
        have : seq.length = 0 := by rw [hseq]; rfl
        have : seq.length = R := by simp [seq]
        omega
      | cons a0 rest0 =>
        cases rest0 with
        | nil =>
          rw [hseq] at hcheckSeq_true
          have hchk' : checkSeqGen n seq Dmax d_num d_den = true := by
            rw [hseq]
            rcases a0 with _ | _ | _ | _ | _ <;> exact hcheckSeq_true
          exact checkSeqGen_sound hn18 hR1 (by omega) hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
            Dmax hno_det hden hδ_nn hδ_ge hchk'
        | cons a1 rest1 =>
          cases rest1 with
          | nil =>
            rw [hseq] at hcheckSeq_true
            have hchk' : checkSeqGen n seq Dmax d_num d_den = true := by
              rw [hseq]
              rcases a0 with _ | _ | _ | _ | _ <;> rcases a1 with _ | _ | _ | _ | _ <;> exact hcheckSeq_true
            exact checkSeqGen_sound hn18 hR1 (by omega) hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
              Dmax hno_det hden hδ_nn hδ_ge hchk'
          | cons a2 rest2 =>
            by_cases h333 : a0 = 3 ∧ a1 = 3 ∧ a2 = 3
            · obtain ⟨rfl, rfl, rfl⟩ := h333
              rw [hseq] at hcheckSeq_true
              have hR3 : 3 ≤ R := by
                have h1 : seq.length = R := by simp [seq]
                rw [hseq] at h1; simp at h1; omega
              have hwt0 : l1Weight (h ⟨0, by omega⟩) = 3 := by
                have := listGetD_ofFn (d := 0) (fun a : Fin R => l1Weight (h a)) (by omega : 0 < R)
                change listGetD seq 0 0 = _ at this; rw [hseq] at this; simpa [listGetD] using this.symm
              have hwt1 : l1Weight (h ⟨1, by omega⟩) = 3 := by
                have := listGetD_ofFn (d := 0) (fun a : Fin R => l1Weight (h a)) (by omega : 1 < R)
                change listGetD seq 1 0 = _ at this; rw [hseq] at this; simpa [listGetD] using this.symm
              have hwt2 : l1Weight (h ⟨2, by omega⟩) = 3 := by
                have := listGetD_ofFn (d := 0) (fun a : Fin R => l1Weight (h a)) (by omega : 2 < R)
                change listGetD seq 2 0 = _ at this; rw [hseq] at this; simpa [listGetD] using this.symm
              have hchk3 : checkSeq333 n (List.ofFn fun a : Fin R => l1Weight (h a)) d_num d_den = true := by
                change checkSeq333 n seq d_num d_den = true
                rw [hseq]; exact hcheckSeq_true
              exact checkSeq333_sound hn3 hn18 hR3 (by omega) hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
                ⟨hwt0, hwt1, hwt2⟩ hden hδ_nn hδ_ge hchk3
            · have hchk' : checkSeqGen n seq Dmax d_num d_den = true := by
                rw [hseq] at hcheckSeq_true ⊢
                match a0, a1, a2, h333, hcheckSeq_true with
                | 3, 3, 3, hnot, _ => exact absurd ⟨rfl, rfl, rfl⟩ hnot
                | 3, 3, 0, _, hc => exact hc
                | 3, 3, 1, _, hc => exact hc
                | 3, 3, 2, _, hc => exact hc
                | 3, 3, _ + 4, _, hc => exact hc
                | 3, 0, _, _, hc => exact hc
                | 3, 1, _, _, hc => exact hc
                | 3, 2, _, _, hc => exact hc
                | 3, _ + 4, _, _, hc => exact hc
                | 0, _, _, _, hc => exact hc
                | 1, _, _, _, hc => exact hc
                | 2, _, _, _, hc => exact hc
                | _ + 4, _, _, _, hc => exact hc
              exact checkSeqGen_sound hn18 hR1 (by omega) hRn hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy
                Dmax hno_det hden hδ_nn hδ_ge hchk'
  -- Step 5: Contradict `riesz_odd_sub_even_gt_delta`!
  have hgt := riesz_odd_sub_even_gt_delta (by omega) hv_pos hce
  linarith only [hriesz_le, hgt]

end TierADP

/-! ### Section 5: Unconditional Tier A Speed-Product Bounds, Thresholds & Assemblers (`k = 17, 18, 19`) -/

section UnconditionalRRInstances

set_option maxRecDepth 16384

/-- Any positive counterexample `¬ HasLR v` under `∀ m < n, LonelyRunnerPosInt m (1 / (m + 1))`
must be injective (duplicate speeds reduce to a strictly smaller `m < n` instance). -/
theorem injective_of_not_hasLR {n : ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v) :
    Function.Injective v := by
  classical
  by_contra hnot
  let S : Finset ℕ := Finset.univ.image v
  have hS_lt : S.card < n := by
    have hle : S.card ≤ n := by
      simpa using Finset.card_image_le (f := v) (s := (Finset.univ : Finset (Fin n)))
    have hne : S.card ≠ n := by
      intro heq
      have hinjOn : Set.InjOn v (Finset.univ : Finset (Fin n)) :=
        Finset.card_image_iff.mp (by simpa using heq)
      exact hnot fun i j hij => hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
    omega
  let e : Fin S.card ≃ S := S.equivFin.symm
  let w : Fin S.card → ℕ := fun j => (e j).1
  have hw_inj : Function.Injective w := fun a b hab => e.injective (Subtype.ext hab)
  have hw_pos : ∀ j : Fin S.card, 0 < w j := fun j => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e j).2
    simpa [w, ← hi] using hv_pos i
  have hLR_w : HasLR w := by
    have h := hprev S.card hS_lt
    rw [lonelyRunnerPosInt_iff_hasLR] at h
    exact h w hw_inj hw_pos
  apply hce
  obtain ⟨t, ht_pos, ht⟩ := hLR_w
  refine ⟨t, ht_pos, fun i => ?_⟩
  have hmem : v i ∈ S := Finset.mem_image_of_mem v (Finset.mem_univ i)
  let j : Fin S.card := e.symm ⟨v i, hmem⟩
  have hwj : w j = v i := by
    dsimp only [w, j]; rw [Equiv.apply_symm_apply]
  have hgap : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((S.card : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hS_lt
    linarith
  exact le_trans hgap (hwj ▸ ht j)

/-- Kernel-computable reduced `QPair` value of `flagKSub n r = ∏_{j < n - 1 - r} flagC n j`. -/
def flagKSubQPGo (n : ℕ) : ℕ → QPair → QPair
  | 0, acc => acc
  | m + 1, acc => flagKSubQPGo n m (QPair.reduce (QPair.mul acc (QPair.flagCQP n m)))

def flagKSubQP (n r : ℕ) : QPair :=
  flagKSubQPGo n (n - 1 - r) (QPair.ofNat 1)

theorem flagKSubQPGo_valid {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (hk : k ≤ n - 1)
    {acc : QPair} (hacc : acc.valid) :
    (flagKSubQPGo n k acc).valid := by
  induction k generalizing acc with
  | zero => exact hacc
  | succ m ih =>
    unfold flagKSubQPGo
    exact ih (by omega) (QPair.reduce_valid (QPair.mul_valid hacc (QPair.flagCQP_valid (by omega))))

theorem toRat_flagKSubQPGo {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (hk : k ≤ n - 1)
    {acc : QPair} (hacc : acc.valid) :
    (flagKSubQPGo n k acc).toRat = acc.toRat * ∏ i : Fin k, flagC n i.1 := by
  induction k generalizing acc with
  | zero => simp [flagKSubQPGo]
  | succ m ih =>
    unfold flagKSubQPGo
    have hstep := QPair.mul_valid hacc (QPair.flagCQP_valid (n := n) (r := m) (by omega))
    rw [ih (by omega) (QPair.reduce_valid hstep), QPair.toRat_reduce hstep,
      QPair.toRat_mul, QPair.toRat_flagCQP (n := n) (r := m) (by omega), Fin.prod_univ_castSucc]
    simp [mul_assoc, mul_comm, mul_left_comm]

theorem flagKSubQP_valid {n r : ℕ} (hn : 4 ≤ n) : (flagKSubQP n r).valid :=
  flagKSubQPGo_valid hn (n - 1 - r) (by omega) (QPair.ofNat_valid 1)

theorem toRat_flagKSubQP {n r : ℕ} (hn : 4 ≤ n) : (flagKSubQP n r).toRat = flagKSub n r := by
  unfold flagKSubQP flagKSub
  rw [toRat_flagKSubQPGo hn (n - 1 - r) (by omega) (QPair.ofNat_valid 1), QPair.toRat_ofNat]; simp

theorem flagKSub_pos {n r : ℕ} (hn : 2 ≤ n) : 0 < flagKSub n r := by
  unfold flagKSub
  exact Finset.prod_pos fun j _ => flagC_pos_all hn ⟨j.1, by omega⟩

/-- Reduced `QPair` for `(H0r : ℚ) * flagKSub n r / D` (`0 < D`). -/
def rrConstQP (n r H0r D : ℕ) : QPair :=
  QPair.reduce (QPair.mul (QPair.mkQ (H0r : ℤ) D) (flagKSubQP n r))

theorem rrConstQP_valid {n r H0r D : ℕ} (hn : 4 ≤ n) (hD : 0 < D) :
    (rrConstQP n r H0r D).valid :=
  QPair.reduce_valid (QPair.mul_valid hD (flagKSubQP_valid hn))

theorem toRat_rrConstQP {n r H0r D : ℕ} (hn : 4 ≤ n) (hD : 0 < D) :
    (rrConstQP n r H0r D).toRat = (H0r : ℚ) * flagKSub n r / (D : ℚ) := by
  unfold rrConstQP
  rw [QPair.toRat_reduce (QPair.mul_valid hD (flagKSubQP_valid hn)),
    QPair.toRat_mul, QPair.toRat_mkQ, toRat_flagKSubQP hn]
  push_cast; ring

theorem pow_le_pow_of_c_le {c1 c2 : ℚ} {n : ℕ} (h1 : 0 ≤ c1) (hle : c1 ≤ c2) :
    c1 ^ n ≤ c2 ^ n :=
  pow_le_pow_left₀ h1 hle n

/-! #### Tier A Unconditional Bound, Threshold & Assembler for `k = 17` (`n = 16`, `log B = 574.44`, drops `617, 613`) -/

def dmax16 : ℕ → ℕ
  | 3 => 13 | 4 => 327 | 5 => 13924 | 6 => 1001817 | 7 => 116760437 | 8 => 21445544600 | _ => 0

theorem checkOddDP_sixteen : checkOddDP 16 7 dmax16 6308 1000 = true := by decide

def cRR16 : ℚ := (293 : ℚ) * flagKSub 16 4 / 327
def effPowRR16 : ℚ := cRR16 ^ 16
def cRR16QP : QPair := rrConstQP 16 4 293 327
def effPowRR16QP : QPair := QPair.powNat cRR16QP 16

theorem cRR16_nonneg : 0 ≤ cRR16 := by
  unfold cRR16; have := le_of_lt (flagKSub_pos (n := 16) (r := 4) (by omega)); positivity

theorem effPowRR16_nonneg : 0 ≤ effPowRR16 := pow_nonneg cRR16_nonneg 16

theorem effPowRR16QP_valid : effPowRR16QP.valid :=
  QPair.powNat_valid (rrConstQP_valid (by omega) (by omega)) 16

theorem toRat_effPowRR16QP : effPowRR16QP.toRat = effPowRR16 := by
  unfold effPowRR16QP effPowRR16 cRR16QP cRR16
  rw [QPair.toRat_powNat, toRat_rrConstQP (by omega) (by omega)]; push_cast; rfl

/-- **UNCONDITIONAL Tier A Relation-Rank Speed-Product Bound for `k = 17` (`n = 16`):**
`log B = 574.44` (`−11.39` nats over Euclidean `585.83`, `−8.00` nats over `L₄` `582.44`),
using strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`. -/
theorem relation_rank_speed_product_bound_sixteen
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPowRR16 < 1 := by
  have hv_inj := injective_of_not_hasLR hprev hv_pos hce
  obtain ⟨r, hr3, hr8, h', hh'_rels, hh'_li, hh'_det⟩ :=
    exists_low_det_of_checkOddDP (n := 16) (maxR := 7) (by omega) (by omega) (by omega) (by omega)
      dmax16 (fun s hs hle => by
        have hs15 : s ≤ 15 := by rcases hs with ⟨m, hm⟩; omega
        calc s ^ 8 ≤ 15 ^ 8 := Nat.pow_le_pow_left hs15 8
          _ ≤ dmax16 8 := by decide)
      (by omega) (by omega) (by have h := rieszDelta_sixteen_ge; push_cast at h; exact h)
      checkOddDP_sixteen hv_pos hv_inj hce
  have hh'_orth : ∀ a : Fin r, ∑ i : Fin 16, h' a i * (v i : ℤ) = 0 := fun a => (mem_ternaryRels.mp (hh'_rels a)).2
  have hc_le : ∀ (r' H0r D : ℕ), 0 < D →
      QPair.leB cRR16QP (rrConstQP 16 r' H0r D) = true →
      effPowRR16 ≤ ((H0r : ℚ) * flagKSub 16 r' / (D : ℚ)) ^ 16 := fun r' H0r D hD hchk =>
    pow_le_pow_of_c_le cRR16_nonneg (le_of_qpair_le (rrConstQP_valid (by omega) (by omega))
      (rrConstQP_valid (by omega) hD) (by simpa [cRR16QP, cRR16] using toRat_rrConstQP (n := 16) (r := 4) (H0r := 293) (D := 327) (by omega) (by omega))
      (toRat_rrConstQP (by omega) hD) hchk)
  interval_cases r
  · exact bound_mono_const (hc_le 3 374 13 (by omega) (by decide))
      (ellipsoid_bound_dual_sixteen_r3 hprev hv_pos hprim hce hh'_li hh'_orth (D := 13) (by norm_num) (by simpa [dmax16] using hh'_det))
  · exact bound_mono_const (hc_le 4 293 327 (by omega) (by decide))
      (ellipsoid_bound_dual_sixteen_r4 hprev hv_pos hprim hce hh'_li hh'_orth (D := 327) (by norm_num) (by simpa [dmax16] using hh'_det))
  · exact bound_mono_const (hc_le 5 228 13924 (by omega) (by decide))
      (ellipsoid_bound_dual_sixteen_r5 hprev hv_pos hprim hce hh'_li hh'_orth (D := 13924) (by norm_num) (by simpa [dmax16] using hh'_det))
  · exact bound_mono_const (hc_le 6 176 1001817 (by omega) (by decide))
      (ellipsoid_bound_dual_sixteen_r6 hprev hv_pos hprim hce hh'_li hh'_orth (D := 1001817) (by norm_num) (by simpa [dmax16] using hh'_det))
  · exact bound_mono_const (hc_le 7 135 116760437 (by omega) (by decide))
      (ellipsoid_bound_dual_sixteen_r7 hprev hv_pos hprim hce hh'_li hh'_orth (D := 116760437) (by norm_num) (by simpa [dmax16] using hh'_det))
  · exact bound_mono_const (hc_le 8 103 21445544600 (by omega) (by decide))
      (ellipsoid_bound_dual_sixteen_r8 hprev hv_pos hprim hce hh'_li hh'_orth (D := 21445544600) (by norm_num) (by simpa [dmax16] using hh'_det))

def primesSixteenRR : List ℕ :=
  [
    19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
    89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
    173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
    263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
    359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
    457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
    569, 571, 577, 587, 593, 599, 601, 607]

def modulusSixteenRR : ℕ :=
    12252240 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 *
    79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 *
    157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 *
    239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 * 317 *
    331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 * 409 * 419 *
    421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 * 491 * 499 * 503 *
    509 * 521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 * 587 * 593 * 599 * 601 * 607

theorem extSieveLcm_primesSixteenRR :
    extSieveLcm 16 primesSixteenRR = modulusSixteenRR := by
  unfold extSieveLcm primesSixteenRR modulusSixteenRR
  rw [baseLcm_sixteen]
  decide

theorem flag_rr_threshold_sixteen :
    1 ≤ ((extSieveLcm 16 primesSixteenRR : ℚ) ^ 2) * effPowRR16 := by
  rw [extSieveLcm_primesSixteenRR]
  exact threshold_of_qpair effPowRR16QP_valid toRat_effPowRR16QP (by decide)

theorem posInt_sixteen_rr_of_primeDivs
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesSixteenRR, ∀ v : Fin 16 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 16 ((1 : ℝ) / ((16 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 16) (C := effPowRR16) (by omega) effPowRR16_nonneg
    primesSixteenRR hdiv
    (fun hv_pos hprim hce => relation_rank_speed_product_bound_sixteen hprev hv_pos hprim hce)
    flag_rr_threshold_sixteen

/-! #### Tier A Unconditional Bound, Threshold & Assembler for `k = 18` (`n = 17`, `log B = 673.30`, drops `719, 709`) -/

def dmax17 : ℕ → ℕ
  | 3 => 14 | 4 => 327 | 5 => 13596 | 6 => 949444 | 7 => 106832354 | 8 => 18600275941 | _ => 0

theorem checkOddDP_seventeen : checkOddDP 17 7 dmax17 7581 1000 = true := by decide

def cRR17 : ℚ := (350 : ℚ) * flagKSub 17 4 / 327
def effPowRR17 : ℚ := cRR17 ^ 17
def cRR17QP : QPair := rrConstQP 17 4 350 327
def effPowRR17QP : QPair := QPair.powNat cRR17QP 17

theorem cRR17_nonneg : 0 ≤ cRR17 := by
  unfold cRR17; have := le_of_lt (flagKSub_pos (n := 17) (r := 4) (by omega)); positivity

theorem effPowRR17_nonneg : 0 ≤ effPowRR17 := pow_nonneg cRR17_nonneg 17

theorem effPowRR17QP_valid : effPowRR17QP.valid :=
  QPair.powNat_valid (rrConstQP_valid (by omega) (by omega)) 17

theorem toRat_effPowRR17QP : effPowRR17QP.toRat = effPowRR17 := by
  unfold effPowRR17QP effPowRR17 cRR17QP cRR17
  rw [QPair.toRat_powNat, toRat_rrConstQP (by omega) (by omega)]; push_cast; rfl

/-- **UNCONDITIONAL Tier A Relation-Rank Speed-Product Bound for `k = 18` (`n = 17`):**
`log B = 673.30` (`−11.82` nats over Euclidean `685.12`, `−7.82` nats over `L₄` `681.12`),
using strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`. -/
theorem relation_rank_speed_product_bound_seventeen
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPowRR17 < 1 := by
  have hv_inj := injective_of_not_hasLR hprev hv_pos hce
  obtain ⟨r, hr3, hr8, h', hh'_rels, hh'_li, hh'_det⟩ :=
    exists_low_det_of_checkOddDP (n := 17) (maxR := 7) (by omega) (by omega) (by omega) (by omega)
      dmax17 (fun s _ hle => by
        calc s ^ 8 ≤ 17 ^ 8 := Nat.pow_le_pow_left hle 8
          _ ≤ dmax17 8 := by decide)
      (by omega) (by omega) (by have h := rieszDelta_seventeen_ge; push_cast at h; exact h)
      checkOddDP_seventeen hv_pos hv_inj hce
  have hh'_orth : ∀ a : Fin r, ∑ i : Fin 17, h' a i * (v i : ℤ) = 0 := fun a => (mem_ternaryRels.mp (hh'_rels a)).2
  have hc_le : ∀ (r' H0r D : ℕ), 0 < D →
      QPair.leB cRR17QP (rrConstQP 17 r' H0r D) = true →
      effPowRR17 ≤ ((H0r : ℚ) * flagKSub 17 r' / (D : ℚ)) ^ 17 := fun r' H0r D hD hchk =>
    pow_le_pow_of_c_le cRR17_nonneg (le_of_qpair_le (rrConstQP_valid (by omega) (by omega))
      (rrConstQP_valid (by omega) hD) (by simpa [cRR17QP, cRR17] using toRat_rrConstQP (n := 17) (r := 4) (H0r := 350) (D := 327) (by omega) (by omega))
      (toRat_rrConstQP (by omega) hD) hchk)
  interval_cases r
  · exact bound_mono_const (hc_le 3 441 14 (by omega) (by decide))
      (ellipsoid_bound_dual_seventeen_r3 hprev hv_pos hprim hce hh'_li hh'_orth (D := 14) (by norm_num) (by simpa [dmax17] using hh'_det))
  · exact bound_mono_const (hc_le 4 350 327 (by omega) (by decide))
      (ellipsoid_bound_dual_seventeen_r4 hprev hv_pos hprim hce hh'_li hh'_orth (D := 327) (by norm_num) (by simpa [dmax17] using hh'_det))
  · exact bound_mono_const (hc_le 5 275 13596 (by omega) (by decide))
      (ellipsoid_bound_dual_seventeen_r5 hprev hv_pos hprim hce hh'_li hh'_orth (D := 13596) (by norm_num) (by simpa [dmax17] using hh'_det))
  · exact bound_mono_const (hc_le 6 215 949444 (by omega) (by decide))
      (ellipsoid_bound_dual_seventeen_r6 hprev hv_pos hprim hce hh'_li hh'_orth (D := 949444) (by norm_num) (by simpa [dmax17] using hh'_det))
  · exact bound_mono_const (hc_le 7 168 106832354 (by omega) (by decide))
      (ellipsoid_bound_dual_seventeen_r7 hprev hv_pos hprim hce hh'_li hh'_orth (D := 106832354) (by norm_num) (by simpa [dmax17] using hh'_det))
  · exact bound_mono_const (hc_le 8 130 18600275941 (by omega) (by decide))
      (ellipsoid_bound_dual_seventeen_r8 hprev hv_pos hprim hce hh'_li hh'_orth (D := 18600275941) (by norm_num) (by simpa [dmax17] using hh'_det))

def primesSeventeenRR : List ℕ :=
  [
    19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
    89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
    173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
    263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
    359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
    457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
    569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
    659, 661, 673, 677, 683, 691, 701]

def modulusSeventeenRR : ℕ :=
    12252240 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 *
    79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 *
    157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 *
    239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 * 317 *
    331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 * 409 * 419 *
    421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 * 491 * 499 * 503 *
    509 * 521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 * 587 * 593 * 599 * 601 * 607 *
    613 * 617 * 619 * 631 * 641 * 643 * 647 * 653 * 659 * 661 * 673 * 677 * 683 * 691 * 701

theorem extSieveLcm_primesSeventeenRR :
    extSieveLcm 17 primesSeventeenRR = modulusSeventeenRR := by
  unfold extSieveLcm primesSeventeenRR modulusSeventeenRR
  rw [baseLcm_seventeen]
  decide

theorem flag_rr_threshold_seventeen :
    1 ≤ ((extSieveLcm 17 primesSeventeenRR : ℚ) ^ 2) * effPowRR17 := by
  rw [extSieveLcm_primesSeventeenRR]
  exact threshold_of_qpair effPowRR17QP_valid toRat_effPowRR17QP (by decide)

theorem posInt_seventeen_rr_of_primeDivs
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesSeventeenRR, ∀ v : Fin 17 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / ((17 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 17) (C := effPowRR17) (by omega) effPowRR17_nonneg
    primesSeventeenRR hdiv
    (fun hv_pos hprim hce => relation_rank_speed_product_bound_seventeen hprev hv_pos hprim hce)
    flag_rr_threshold_seventeen

/-! #### Tier A Unconditional Bound, Threshold & Assembler for `k = 19` (`n = 18`, `log B = 781.12`, drops `827, 823`) -/

def dmax18 : ℕ → ℕ
  | 3 => 14 | 4 => 327 | 5 => 13382 | 6 => 913381 | 7 => 99069076 | 8 => 16436308758 | _ => 0

theorem checkOddDP_eighteen : checkOddDP 18 7 dmax18 8956 1000 = true := by decide

def cRR18 : ℚ := (412 : ℚ) * flagKSub 18 4 / 327
def effPowRR18 : ℚ := cRR18 ^ 18
def cRR18QP : QPair := rrConstQP 18 4 412 327
def effPowRR18QP : QPair := QPair.powNat cRR18QP 18

theorem cRR18_nonneg : 0 ≤ cRR18 := by
  unfold cRR18; have := le_of_lt (flagKSub_pos (n := 18) (r := 4) (by omega)); positivity

theorem effPowRR18_nonneg : 0 ≤ effPowRR18 := pow_nonneg cRR18_nonneg 18

theorem effPowRR18QP_valid : effPowRR18QP.valid :=
  QPair.powNat_valid (rrConstQP_valid (by omega) (by omega)) 18

theorem toRat_effPowRR18QP : effPowRR18QP.toRat = effPowRR18 := by
  unfold effPowRR18QP effPowRR18 cRR18QP cRR18
  rw [QPair.toRat_powNat, toRat_rrConstQP (by omega) (by omega)]; push_cast; rfl

/-- **UNCONDITIONAL Tier A Relation-Rank Speed-Product Bound for `k = 19` (`n = 18`):**
`log B = 781.12` (`−12.24` nats over Euclidean `793.36`, `−7.73` nats over `L₄` `788.84`),
using strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`. -/
theorem relation_rank_speed_product_bound_eighteen
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPowRR18 < 1 := by
  have hv_inj := injective_of_not_hasLR hprev hv_pos hce
  obtain ⟨r, hr3, hr8, h', hh'_rels, hh'_li, hh'_det⟩ :=
    exists_low_det_of_checkOddDP (n := 18) (maxR := 7) (by omega) (by omega) (by omega) (by omega)
      dmax18 (fun s hs hle => by
        have hs17 : s ≤ 17 := by rcases hs with ⟨m, hm⟩; omega
        calc s ^ 8 ≤ 17 ^ 8 := Nat.pow_le_pow_left hs17 8
          _ ≤ dmax18 8 := by decide)
      (by omega) (by omega) (by have h := rieszDelta_eighteen_ge; push_cast at h; exact h)
      checkOddDP_eighteen hv_pos hv_inj hce
  have hh'_orth : ∀ a : Fin r, ∑ i : Fin 18, h' a i * (v i : ℤ) = 0 := fun a => (mem_ternaryRels.mp (hh'_rels a)).2
  have hc_le : ∀ (r' H0r D : ℕ), 0 < D →
      QPair.leB cRR18QP (rrConstQP 18 r' H0r D) = true →
      effPowRR18 ≤ ((H0r : ℚ) * flagKSub 18 r' / (D : ℚ)) ^ 18 := fun r' H0r D hD hchk =>
    pow_le_pow_of_c_le cRR18_nonneg (le_of_qpair_le (rrConstQP_valid (by omega) (by omega))
      (rrConstQP_valid (by omega) hD) (by simpa [cRR18QP, cRR18] using toRat_rrConstQP (n := 18) (r := 4) (H0r := 412) (D := 327) (by omega) (by omega))
      (toRat_rrConstQP (by omega) hD) hchk)
  interval_cases r
  · exact bound_mono_const (hc_le 3 515 14 (by omega) (by decide))
      (ellipsoid_bound_dual_eighteen_r3 hprev hv_pos hprim hce hh'_li hh'_orth (D := 14) (by norm_num) (by simpa [dmax18] using hh'_det))
  · exact bound_mono_const (hc_le 4 412 327 (by omega) (by decide))
      (ellipsoid_bound_dual_eighteen_r4 hprev hv_pos hprim hce hh'_li hh'_orth (D := 327) (by norm_num) (by simpa [dmax18] using hh'_det))
  · exact bound_mono_const (hc_le 5 328 13382 (by omega) (by decide))
      (ellipsoid_bound_dual_eighteen_r5 hprev hv_pos hprim hce hh'_li hh'_orth (D := 13382) (by norm_num) (by simpa [dmax18] using hh'_det))
  · exact bound_mono_const (hc_le 6 260 913381 (by omega) (by decide))
      (ellipsoid_bound_dual_eighteen_r6 hprev hv_pos hprim hce hh'_li hh'_orth (D := 913381) (by norm_num) (by simpa [dmax18] using hh'_det))
  · exact bound_mono_const (hc_le 7 205 99069076 (by omega) (by decide))
      (ellipsoid_bound_dual_eighteen_r7 hprev hv_pos hprim hce hh'_li hh'_orth (D := 99069076) (by norm_num) (by simpa [dmax18] using hh'_det))
  · exact bound_mono_const (hc_le 8 160 16436308758 (by omega) (by decide))
      (ellipsoid_bound_dual_eighteen_r8 hprev hv_pos hprim hce hh'_li hh'_orth (D := 16436308758) (by norm_num) (by simpa [dmax18] using hh'_det))

def primesEighteenRR : List ℕ :=
  [
    23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
    269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
    367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
    461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
    571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
    661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769,
    773, 787, 797, 809, 811, 821]

def modulusEighteenRR : ℕ :=
    232792560 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 *
    83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 * 157 *
    163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 * 239 *
    241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 * 317 * 331 *
    337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 * 409 * 419 * 421 *
    431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 * 491 * 499 * 503 * 509 *
    521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 * 587 * 593 * 599 * 601 * 607 * 613 *
    617 * 619 * 631 * 641 * 643 * 647 * 653 * 659 * 661 * 673 * 677 * 683 * 691 * 701 * 709 *
    719 * 727 * 733 * 739 * 743 * 751 * 757 * 761 * 769 * 773 * 787 * 797 * 809 * 811 * 821

theorem extSieveLcm_primesEighteenRR :
    extSieveLcm 18 primesEighteenRR = modulusEighteenRR := by
  unfold extSieveLcm primesEighteenRR modulusEighteenRR
  rw [baseLcm_eighteen]
  decide

theorem flag_rr_threshold_eighteen :
    1 ≤ ((extSieveLcm 18 primesEighteenRR : ℚ) ^ 2) * effPowRR18 := by
  rw [extSieveLcm_primesEighteenRR]
  exact threshold_of_qpair effPowRR18QP_valid toRat_effPowRR18QP (by decide)

theorem posInt_eighteen_rr_of_primeDivs
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesEighteenRR, ∀ v : Fin 18 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / ((18 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 18) (C := effPowRR18) (by omega) effPowRR18_nonneg
    primesEighteenRR hdiv
    (fun hv_pos hprim hce => relation_rank_speed_product_bound_eighteen hprev hv_pos hprim hce)
    flag_rr_threshold_eighteen

end UnconditionalRRInstances

end LonelyRunner
