module

public import LonelyRunner.Sieve.ZonotopeKannan
public import LonelyRunner.Sieve.KannanCover
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

set_option maxHeartbeats 8000000

@[expose] public section

/-!
# Freeze-6 ρ-splice into the speed-adapted ellipsoid (`n = 12`)

`ellipsoid_speed_product_bound_of_pack` is the Euclidean ellipsoid
with the packing constant `PackK` left free. `weighted_flag_bound_rho`
is the freeze-6 Kannan-2 / Helly packing (`s ≤ 6` Euclidean, `s > 6`
at `ρ = 4/5`), so
`ellipsoid_speed_product_bound_twelve_rho` replaces `flagK 12` by
`flagKRho6 12` and moves `log B`. Euclidean `weighted_flag_bound` is
untouched. This module does not recertify `H₀`.
-/

namespace LonelyRunner

open scoped BigOperators
open Finset

/-- Pair form of `starRResidual + λ v` is the pair form of `starRResidual`. -/
theorem pair_starR_add_smul {t ε : ℚ} {α lam : ℝ} {θ : ℕ → ℝ}
    (r : Fin 5) {v e : Fin 12 → ℝ}
    (hv : ∀ i, v i = α * twoScaleVOf t ε i)
    (he : ∀ i, e i = starRResidual (r.val + 5) θ i + lam * v i)
    (i j : Fin 12) :
    v i * e j - v j * e i =
      α * (twoScaleVOf t ε i * starRResidual (r.val + 5) θ j -
        twoScaleVOf t ε j * starRResidual (r.val + 5) θ i) := by
  have hi := he i
  have hj := he j
  have hvi := hv i
  have hvj := hv j
  rw [hi, hj, hvi, hvj]
  ring

/-- Freeze-6 Helly pairwise on a star leftover `starR + λ v` of a
two-scale speed vector, compared to any energy `E ≥ E_mid`. -/
theorem leftover_pair_le_rho80 {t ε : ℚ} {α lam : ℝ} {θ : ℕ → ℝ}
    (ht0 : 0 < t) (ht : t ≤ 1) (hε0 : 0 < ε) (hεt : ε ≤ t) (hα : 0 < α)
    (r : Fin 5)
    (hθ : ∀ k ∈ Icc 1 (r.val + 5), |θ k| ≤ (1 : ℝ) / 2)
    {v e : Fin 12 → ℝ}
    (hv : ∀ i, v i = α * twoScaleVOf t ε i)
    (he : ∀ i, e i = starRResidual (r.val + 5) θ i + lam * v i)
    {E : ℝ}
    (hEge : (twoScaleMidEnergyOf t (r.val + 5) : ℝ) ≤ E)
    (i j : Fin 12) :
    |v i * e j - v j * e i| ≤
      (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E * (v i + v j) := by
  have hlin := pair_starR_add_smul (t := t) (ε := ε) (α := α) (lam := lam)
    (θ := θ) r hv he i j
  have hfam := twoScale_high_pairwise ht0 ht hε0 hεt r θ hθ i j
  have hEmid : (0 : ℝ) ≤ (twoScaleMidEnergyOf t (r.val + 5) : ℝ) :=
    le_of_lt (Rat.cast_pos.mpr
      (twoScaleMidEnergyOf_pos_one (le_of_lt ht0) ht (familyHigh r)))
  have hE : (0 : ℝ) ≤ E := le_trans hEmid hEge
  have hsqrt : Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) ≤ Real.sqrt E :=
    Real.sqrt_le_sqrt hEge
  have hVi := twoScaleVOf_pos ht0 hε0 i
  have hVj := twoScaleVOf_pos ht0 hε0 j
  have hvsum : v i + v j = α * (twoScaleVOf t ε i + twoScaleVOf t ε j) := by
    rw [hv i, hv j]; ring
  have hαnn : (0 : ℝ) ≤ α := le_of_lt hα
  have habs : |v i * e j - v j * e i| =
      α * |twoScaleVOf t ε i * starRResidual (r.val + 5) θ j -
        twoScaleVOf t ε j * starRResidual (r.val + 5) θ i| := by
    rw [hlin, abs_mul, abs_of_nonneg hαnn]
  have hcap :
      (4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) *
          (twoScaleVOf t ε i + twoScaleVOf t ε j) ≤
        (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E *
          (twoScaleVOf t ε i + twoScaleVOf t ε j) := by
    have hnn : 0 ≤ twoScaleVOf t ε i + twoScaleVOf t ε j :=
      add_nonneg (le_of_lt hVi) (le_of_lt hVj)
    have hpos : 0 ≤ (4 / 5 : ℝ) * (1 / 2) := by norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hpos) hnn
  have hscale :
      α * ((4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) *
          (twoScaleVOf t ε i + twoScaleVOf t ε j)) =
        (4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) * (v i + v j) := by
    rw [hvsum]; ring
  have hscaleE :
      α * ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E *
          (twoScaleVOf t ε i + twoScaleVOf t ε j)) =
        (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E * (v i + v j) := by
    rw [hvsum]; ring
  have hfinal :
      α * ((4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) *
          (twoScaleVOf t ε i + twoScaleVOf t ε j)) ≤
        (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E * (v i + v j) :=
    calc
      α * ((4 / 5 : ℝ) * (1 / 2) *
            Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) *
            (twoScaleVOf t ε i + twoScaleVOf t ε j))
          ≤ α * ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E *
              (twoScaleVOf t ε i + twoScaleVOf t ε j)) :=
            mul_le_mul_of_nonneg_left hcap hαnn
      _ = (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E * (v i + v j) := hscaleE
  calc |v i * e j - v j * e i|
      = α * |twoScaleVOf t ε i * starRResidual (r.val + 5) θ j -
          twoScaleVOf t ε j * starRResidual (r.val + 5) θ i| := habs
    _ ≤ α * ((4 / 5 : ℝ) * (1 / 2) *
          Real.sqrt (twoScaleMidEnergyOf t (r.val + 5) : ℝ) *
          (twoScaleVOf t ε i + twoScaleVOf t ε j)) :=
        mul_le_mul_of_nonneg_left hfam hαnn
    _ ≤ (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E * (v i + v j) := hfinal

theorem leftover_beats_flagBRho6 {t ε : ℚ} {α lam : ℝ} {θ : ℕ → ℝ}
    (ht0 : 0 < t) (ht : t ≤ 1) (hε0 : 0 < ε) (hεt : ε ≤ t) (hα : 0 < α)
    (r : Fin 5)
    (hθ : ∀ k ∈ Icc 1 (r.val + 5), |θ k| ≤ (1 : ℝ) / 2)
    {v e : Fin 12 → ℝ}
    (hv : ∀ i, v i = α * twoScaleVOf t ε i)
    (he : ∀ i, e i = starRResidual (r.val + 5) θ i + lam * v i)
    {E : ℝ}
    (hEge : (twoScaleMidEnergyOf t (r.val + 5) : ℝ) ≤ E)
    (hgap : ((r.val + 7 : ℕ) : ℝ) /
        ((((12 : ℕ) : ℝ) + 1) * ((((12 : ℕ) : ℝ) + 1) -
          ((r.val + 7 : ℕ) : ℝ))) <
      (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) :
    (∃ c : ℝ, ∀ k : Fin 12,
        |e k + c * v k| ≤
          (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) ∧
      (flagBRho6 12 (r.val + 7) : ℝ) < E := by
  have hE : (0 : ℝ) ≤ E :=
    le_trans (le_of_lt (Rat.cast_pos.mpr
      (twoScaleMidEnergyOf_pos_one (le_of_lt ht0) ht (familyHigh r)))) hEge
  have hvpos : ∀ i, 0 < v i := fun i => by
    rw [hv i]
    exact mul_pos hα (twoScaleVOf_pos ht0 hε0 i)
  have hpair : ∀ i j : Fin 12,
      |v i * e j - v j * e i| ≤
        (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E * (v i + v j) :=
    fun i j => leftover_pair_le_rho80 ht0 ht hε0 hεt hα r hθ hv he hEge i j
  have hs : 6 < r.val + 7 := by omega
  have hsn : r.val + 7 < 12 + 1 := by omega
  exact helly_shift_beats_flagBRho6 (by omega) hs hsn hvpos hE hpair hgap

/-- Two-coordinate Cauchy–Schwarz: the pair form is controlled by
the leftover mass on those two speed coordinates. -/
theorem pair_form_le_two_coord {n : ℕ} (_hn : 0 < n)
    {v q e : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hq : ∀ i, 0 < q i)
    (hpw : ∀ i j, i ≠ j →
      q i * (v j) ^ 2 + q j * (v i) ^ 2 ≤ (v i + v j) ^ 2)
    (i j : Fin n) :
    |v i * e j - v j * e i| ≤
      (v i + v j) *
        Real.sqrt ((e i) ^ 2 / q i + (e j) ^ 2 / q j) := by
  let S2 : ℝ := (e i) ^ 2 / q i + (e j) ^ 2 / q j
  have hS2 : 0 ≤ S2 :=
    add_nonneg (div_nonneg (sq_nonneg _) (le_of_lt (hq i)))
      (div_nonneg (sq_nonneg _) (le_of_lt (hq j)))
  have hε : 0 ≤ Real.sqrt S2 := Real.sqrt_nonneg _
  have hvij : 0 ≤ v i + v j := add_nonneg (le_of_lt (hv i)) (le_of_lt (hv j))
  by_cases hij : i = j
  · subst hij
    simp only [mul_comm (v i), sub_self, abs_zero]
    exact mul_nonneg hvij hε
  · have hqi := hq i
    have hqj := hq j
    have hcs : (v j * e i - v i * e j) ^ 2 ≤
        (q i * (v j) ^ 2 + q j * (v i) ^ 2) * S2 := by
      have hmul : (q i * q j) *
          ((q i * (v j) ^ 2 + q j * (v i) ^ 2) * S2 -
            (v j * e i - v i * e j) ^ 2) =
          (q i * v j * e j + q j * v i * e i) ^ 2 := by
        dsimp [S2]
        field_simp [ne_of_gt hqi, ne_of_gt hqj]
        ring
      have hnn : 0 ≤ (q i * q j) *
          ((q i * (v j) ^ 2 + q j * (v i) ^ 2) * S2 -
            (v j * e i - v i * e j) ^ 2) := by
        rw [hmul]; exact sq_nonneg _
      have hdiff_nn : 0 ≤ (q i * (v j) ^ 2 + q j * (v i) ^ 2) * S2 -
          (v j * e i - v i * e j) ^ 2 :=
        nonneg_of_mul_nonneg_right hnn (mul_pos hqi hqj)
      linarith
    have hpw' : q i * (v j) ^ 2 + q j * (v i) ^ 2 ≤ (v i + v j) ^ 2 :=
      hpw i j hij
    have h1 : 0 ≤ q i * (v j) ^ 2 + q j * (v i) ^ 2 := by positivity
    have hle : (q i * (v j) ^ 2 + q j * (v i) ^ 2) * S2 ≤
        (v i + v j) ^ 2 * S2 :=
      mul_le_mul_of_nonneg_right hpw' hS2
    have hsq : (v j * e i - v i * e j) ^ 2 ≤ (v i + v j) ^ 2 * S2 :=
      le_trans hcs hle
    have hsq2 : (v i * e j - v j * e i) ^ 2 ≤
        ((v i + v j) * Real.sqrt S2) ^ 2 := by
      have hP : (v i * e j - v j * e i) ^ 2 =
          (v j * e i - v i * e j) ^ 2 := by ring
      rw [hP, mul_pow, Real.sq_sqrt hS2]
      exact hsq
    have hrhs : 0 ≤ (v i + v j) * Real.sqrt S2 := mul_nonneg hvij hε
    have hPsq : |v i * e j - v j * e i| ^ 2 ≤
        ((v i + v j) * Real.sqrt S2) ^ 2 := by
      rw [sq_abs]
      exact hsq2
    exact (sq_le_sq₀ (abs_nonneg _) hrhs).mp hPsq

/-- Pair form vs the Q-weighted 2-coordinate mass, before the `hpw` comparison. -/
theorem pair_form_sq_le_weighted {n : ℕ}
    {v q e : Fin n → ℝ} (hq : ∀ i, 0 < q i) (i j : Fin n) :
    (v j * e i - v i * e j) ^ 2 ≤
      (q i * (v j) ^ 2 + q j * (v i) ^ 2) *
        ((e i) ^ 2 / q i + (e j) ^ 2 / q j) := by
  have hqi := hq i
  have hqj := hq j
  have h1 : 0 ≤ q i * (v j) ^ 2 + q j * (v i) ^ 2 :=
    add_nonneg (mul_nonneg (le_of_lt hqi) (sq_nonneg _))
      (mul_nonneg (le_of_lt hqj) (sq_nonneg _))
  have h2 : 0 ≤ (e i) ^ 2 / q i + (e j) ^ 2 / q j :=
    add_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hqi))
      (div_nonneg (sq_nonneg _) (le_of_lt hqj))
  by_cases hij : i = j
  · subst hij
    have h0 : (v i * e i - v i * e i) ^ 2 = 0 := by ring
    rw [h0]
    exact mul_nonneg h1 h2
  · let S2 : ℝ := (e i) ^ 2 / q i + (e j) ^ 2 / q j
    have hmul : (q i * q j) *
        ((q i * (v j) ^ 2 + q j * (v i) ^ 2) * S2 -
          (v j * e i - v i * e j) ^ 2) =
        (q i * v j * e j + q j * v i * e i) ^ 2 := by
      dsimp [S2]
      field_simp [ne_of_gt hqi, ne_of_gt hqj]
      ring
    have hnn : 0 ≤ (q i * q j) *
        ((q i * (v j) ^ 2 + q j * (v i) ^ 2) * S2 -
          (v j * e i - v i * e j) ^ 2) := by
      rw [hmul]; exact sq_nonneg _
    have hdiff_nn : 0 ≤ (q i * (v j) ^ 2 + q j * (v i) ^ 2) * S2 -
        (v j * e i - v i * e j) ^ 2 :=
      nonneg_of_mul_nonneg_right hnn (mul_pos hqi hqj)
    linarith

theorem sqrt_rho80_sq_mul {E : ℝ} (_hE : 0 ≤ E) :
    Real.sqrt ((4 / 25 : ℝ) * E) =
      (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E := by
  have h : Real.sqrt (4 / 25 : ℝ) = (2 / 5 : ℝ) := by
    refine (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have hmul : (4 / 5 : ℝ) * (1 / 2) = (2 / 5 : ℝ) := by norm_num
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 25) E, h, ← hmul]

theorem sqrt_two_coord_le_rho80 {E a b : ℝ} (hE : 0 ≤ E)
    (h2 : a ^ 2 + b ^ 2 ≤ (4 / 25 : ℝ) * E) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤
      (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E := by
  have hsq := Real.sqrt_le_sqrt h2
  rwa [sqrt_rho80_sq_mul hE] at hsq

/-- Cauchy–Schwarz on `Fin n → ℝ`. -/
theorem dotVec_sq_le_normSq_mul {n : ℕ} (x y : Fin n → ℝ) :
    (dotVec x y) ^ 2 ≤ normSq x * normSq y := by
  unfold dotVec normSq
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) x y
  simp only [pow_two] at h ⊢
  exact h

/-- Two distinct coordinates cannot exceed the Euclidean mass. -/
theorem two_coord_sq_le_normSq {n : ℕ} (x : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    x i ^ 2 + x j ^ 2 ≤ normSq x := by
  unfold normSq dotVec
  have hnn : ∀ k : Fin n, 0 ≤ x k * x k := fun k => mul_self_nonneg _
  have hsub :
      ∑ k ∈ ({i, j} : Finset (Fin n)), x k * x k ≤
        ∑ k ∈ (univ : Finset (Fin n)), x k * x k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => hnn k)
  have hpair :
      ∑ k ∈ ({i, j} : Finset (Fin n)), x k * x k =
        x i * x i + x j * x j :=
    Finset.sum_pair hij
  calc x i ^ 2 + x j ^ 2
      = x i * x i + x j * x j := by ring
    _ = ∑ k ∈ ({i, j} : Finset (Fin n)), x k * x k := hpair.symm
    _ ≤ ∑ k ∈ (univ : Finset (Fin n)), x k * x k := hsub

/-- 2-sparse Helly-worst (`β`) vector on a coordinate pair. -/
def pairBeta {n : ℕ} (vS : Fin n → ℝ) (i j : Fin n) : Fin n → ℝ :=
  fun k => if k = i then -vS j else if k = j then vS i else 0

theorem pairBeta_off {n : ℕ} (vS : Fin n → ℝ) {i j k : Fin n}
    (hki : k ≠ i) (hkj : k ≠ j) :
    pairBeta vS i j k = 0 := by
  simp [pairBeta, hki, hkj]

theorem pairBeta_i {n : ℕ} (vS : Fin n → ℝ) (i j : Fin n) :
    pairBeta vS i j i = -vS j := by
  simp [pairBeta]

theorem pairBeta_j {n : ℕ} (vS : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    pairBeta vS i j j = vS i := by
  simp [pairBeta, Ne.symm hij]

theorem pairBeta_normSq {n : ℕ} (vS : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    normSq (pairBeta vS i j) = vS i ^ 2 + vS j ^ 2 := by
  unfold normSq dotVec
  have hf : ∀ k ∈ (univ : Finset (Fin n)),
      k ∉ ({i, j} : Finset (Fin n)) →
        pairBeta vS i j k * pairBeta vS i j k = 0 := by
    intro k _ hk
    have hki : k ≠ i := fun h => by subst h; exact hk (mem_insert_self _ _)
    have hkj : k ≠ j := fun h => by
      subst h; exact hk (mem_insert_of_mem (mem_singleton_self _))
    simp [pairBeta_off vS hki hkj]
  rw [← Finset.sum_subset (Finset.subset_univ _) hf, Finset.sum_pair hij]
  rw [pairBeta_i, pairBeta_j vS hij]
  ring

theorem pairBeta_dot {n : ℕ} (eS vS : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    dotVec eS (pairBeta vS i j) =
      eS i * (-vS j) + eS j * vS i := by
  unfold dotVec
  have hf : ∀ k ∈ (univ : Finset (Fin n)),
      k ∉ ({i, j} : Finset (Fin n)) →
        eS k * pairBeta vS i j k = 0 := by
    intro k _ hk
    have hki : k ≠ i := fun h => by subst h; exact hk (mem_insert_self _ _)
    have hkj : k ≠ j := fun h => by
      subst h; exact hk (mem_insert_of_mem (mem_singleton_self _))
    simp [pairBeta_off vS hki hkj]
  rw [← Finset.sum_subset (Finset.subset_univ _) hf, Finset.sum_pair hij]
  rw [pairBeta_i, pairBeta_j vS hij]

theorem pairBeta_dot_vS {n : ℕ} (vS : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) :
    dotVec (pairBeta vS i j) vS = 0 := by
  unfold dotVec
  have hf : ∀ k ∈ (univ : Finset (Fin n)),
      k ∉ ({i, j} : Finset (Fin n)) →
        pairBeta vS i j k * vS k = 0 := by
    intro k _ hk
    have hki : k ≠ i := fun h => by subst h; exact hk (mem_insert_self _ _)
    have hkj : k ≠ j := fun h => by
      subst h; exact hk (mem_insert_of_mem (mem_singleton_self _))
    simp [pairBeta_off vS hki hkj]
  rw [← Finset.sum_subset (Finset.subset_univ _) hf, Finset.sum_pair hij]
  rw [pairBeta_i, pairBeta_j vS hij]
  ring

/-- 2D identity: cross² + dot² = |a|² |x|². -/
theorem two_dim_cross_dot_sq (a b x y : ℝ) :
    (a * y - b * x) ^ 2 + (a * x + b * y) ^ 2 =
      (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by ring

/-- Pair form of the unscaled leftover is `rQᵢ rQⱼ` times the 2-sparse
wedge `eSᵢ (-vⱼ/rQⱼ) + eSⱼ (vᵢ/rQᵢ)`. -/
theorem pair_form_eq_rQ_wedge {n : ℕ} {rQ eS v : Fin n → ℝ}
    (i j : Fin n) (hrQ : ∀ k, 0 < rQ k) :
    |v i * (rQ j * eS j) - v j * (rQ i * eS i)| =
      rQ i * rQ j *
        |eS i * (-(v j / rQ j)) + eS j * (v i / rQ i)| := by
  have hrQi : rQ i ≠ 0 := ne_of_gt (hrQ i)
  have hrQj : rQ j ≠ 0 := ne_of_gt (hrQ j)
  have hnn : 0 ≤ rQ i * rQ j :=
    mul_nonneg (le_of_lt (hrQ i)) (le_of_lt (hrQ j))
  have hid :
      rQ i * rQ j * (eS j * (v i / rQ i) - eS i * (v j / rQ j)) =
        v i * (rQ j * eS j) - v j * (rQ i * eS i) := by
    field_simp [hrQi, hrQj]
  have hx :
      eS j * (v i / rQ i) - eS i * (v j / rQ j) =
        eS i * (-(v j / rQ j)) + eS j * (v i / rQ i) := by ring
  calc |v i * (rQ j * eS j) - v j * (rQ i * eS i)|
      = |rQ i * rQ j *
          (eS j * (v i / rQ i) - eS i * (v j / rQ j))| := by rw [hid]
    _ = rQ i * rQ j *
          |eS j * (v i / rQ i) - eS i * (v j / rQ j)| := by
        rw [abs_mul, abs_of_nonneg hnn]
    _ = rQ i * rQ j *
          |eS i * (-(v j / rQ j)) + eS j * (v i / rQ i)| := by
        rw [hx]

/-- α-dominant 2D leftover: `|α| ≥ |wedge|` and `twoC ≤ E/4` imply the
Helly wedge fits `ρ = 4/5`, since `E/8 ≤ (4/25) E`. -/
theorem wedge_sq_le_rho80_of_alpha_dom
    {α wedge twopl twoC E : ℝ}
    (hcross : wedge ^ 2 + α ^ 2 = twopl * twoC)
    (hαdom : α ^ 2 ≥ wedge ^ 2)
    (htwoC : twoC ≤ (1 / 4 : ℝ) * E)
    (_hE : 0 ≤ E) (_htwopl : 0 ≤ twopl) :
    wedge ^ 2 ≤ twopl * ((4 / 25 : ℝ) * E) := by
  have h18 : (1 / 8 : ℝ) ≤ 4 / 25 := by norm_num
  nlinarith

/-- If the leftover's 2-plane α-mass fills `twoC − (4/25) E`, the Helly
wedge is at most the ρ-cap. -/
theorem wedge_sq_le_rho80_of_alpha_big
    {α wedge twopl twoC E : ℝ}
    (hcross : wedge ^ 2 + α ^ 2 = twopl * twoC)
    (hαbig : α ^ 2 ≥ twopl * (twoC - (4 / 25 : ℝ) * E))
    (_htwopl : 0 ≤ twopl) :
    wedge ^ 2 ≤ twopl * ((4 / 25 : ℝ) * E) := by
  nlinarith

/-- Unscaled Helly pair form from a `vS`-wedge bound and the pairwise
shape inequality. Independent of leftover energy, so it applies to a
Kannan residual as well as to Babai. -/
theorem unscaled_pair_le_rho80_of_vs_wedge {n : ℕ}
    {vR q rQ vS eS : Fin n → ℝ} {E : ℝ}
    (hv : ∀ k, 0 < vR k) (hq : ∀ k, 0 < q k) (hrQ_pos : ∀ k, 0 < rQ k)
    (hrQ_sq : ∀ k, rQ k ^ 2 = q k)
    (hvS : ∀ k, vS k = vR k / rQ k)
    (hpw : ∀ i j, i ≠ j →
      q i * vR j ^ 2 + q j * vR i ^ 2 ≤ (vR i + vR j) ^ 2)
    (hE : 0 ≤ E) {i j : Fin n} (hij : i ≠ j)
    (hwedge : |vS i * eS j - vS j * eS i| ≤
      Real.sqrt (vS i ^ 2 + vS j ^ 2) *
        ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E)) :
    |vR i * (rQ j * eS j) - vR j * (rQ i * eS i)| ≤
      (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E * (vR i + vR j) := by
  have hDcap : (0 : ℝ) ≤ (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hvij : 0 ≤ vR i + vR j :=
    add_nonneg (le_of_lt (hv i)) (le_of_lt (hv j))
  have hPeq :=
    pair_form_eq_rQ_wedge (rQ := rQ) (eS := eS) (v := vR) i j hrQ_pos
  have hnn_rQ : 0 ≤ rQ i * rQ j :=
    mul_nonneg (le_of_lt (hrQ_pos i)) (le_of_lt (hrQ_pos j))
  have htwopl_nn : 0 ≤ vS i ^ 2 + vS j ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hwedge_abs :
      |eS i * (-vS j) + eS j * vS i| ≤
        Real.sqrt (vS i ^ 2 + vS j ^ 2) *
          ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) := by
    have : |eS i * (-vS j) + eS j * vS i| =
        |vS i * eS j - vS j * eS i| := by ring_nf
    rw [this]
    exact hwedge
  have hP :
      |vR i * (rQ j * eS j) - vR j * (rQ i * eS i)| ≤
        rQ i * rQ j *
          (Real.sqrt (vS i ^ 2 + vS j ^ 2) *
            ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E)) := by
    rw [hPeq]
    have habs :
        |eS i * (-(vR j / rQ j)) + eS j * (vR i / rQ i)| =
          |eS i * (-vS j) + eS j * vS i| := by
      rw [hvS i, hvS j]
    rw [habs]
    exact mul_le_mul_of_nonneg_left hwedge_abs hnn_rQ
  have hshape :
      rQ i * rQ j * Real.sqrt (vS i ^ 2 + vS j ^ 2) ≤ vR i + vR j := by
    have hsq :
        (rQ i * rQ j * Real.sqrt (vS i ^ 2 + vS j ^ 2)) ^ 2 ≤
          (vR i + vR j) ^ 2 := by
      have hrQi := ne_of_gt (hrQ_pos i)
      have hrQj := ne_of_gt (hrQ_pos j)
      have hL :
          (rQ i * rQ j * Real.sqrt (vS i ^ 2 + vS j ^ 2)) ^ 2 =
            q i * vR j ^ 2 + q j * vR i ^ 2 := by
        have hs := Real.sq_sqrt htwopl_nn
        rw [mul_pow, hs, hvS i, hvS j]
        field_simp [hrQi, hrQj]
        simp [hrQ_sq i, hrQ_sq j]
        ring
      have hpw' := hpw i j hij
      rw [hL]
      exact hpw'
    have hnn :
        0 ≤ rQ i * rQ j * Real.sqrt (vS i ^ 2 + vS j ^ 2) :=
      mul_nonneg hnn_rQ (Real.sqrt_nonneg _)
    exact (sq_le_sq₀ hnn hvij).mp hsq
  have h1 := hP
  have h2 := mul_le_mul_of_nonneg_right hshape hDcap
  have h3 : rQ i * rQ j *
      (Real.sqrt (vS i ^ 2 + vS j ^ 2) *
        ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E)) =
    (rQ i * rQ j * Real.sqrt (vS i ^ 2 + vS j ^ 2)) *
      ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) := by ring
  rw [h3] at h1
  have h5 : (vR i + vR j) * ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) =
      (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E * (vR i + vR j) := by ring
  exact le_trans h1 (le_trans h2 (le_of_eq h5))

theorem unscaled_pair_le_rho80_of_spread {n : ℕ} (hn : 0 < n)
    {vR q rQ eS : Fin n → ℝ} {E : ℝ}
    (hv : ∀ k, 0 < vR k) (hq : ∀ k, 0 < q k) (hrQ_pos : ∀ k, 0 < rQ k)
    (hrQ_sq : ∀ k, rQ k ^ 2 = q k)
    (hpw : ∀ i j, i ≠ j →
      q i * vR j ^ 2 + q j * vR i ^ 2 ≤ (vR i + vR j) ^ 2)
    (hE : 0 ≤ E) (i j : Fin n)
    (h2 : eS i ^ 2 + eS j ^ 2 ≤ (4 / 25 : ℝ) * E) :
    |vR i * (rQ j * eS j) - vR j * (rQ i * eS i)| ≤
      (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E * (vR i + vR j) := by
  let evec : Fin n → ℝ := fun k => rQ k * eS k
  have hcs :=
    pair_form_le_two_coord (n := n) hn (v := vR) (q := q) (e := evec)
      hv hq hpw i j
  have hmass :
      evec i ^ 2 / q i + evec j ^ 2 / q j = eS i ^ 2 + eS j ^ 2 := by
    dsimp [evec]
    rw [mul_pow, mul_pow, hrQ_sq i, hrQ_sq j,
      mul_div_cancel_left₀ _ (ne_of_gt (hq i)),
      mul_div_cancel_left₀ _ (ne_of_gt (hq j))]
  rw [hmass] at hcs
  have hvij : 0 ≤ vR i + vR j :=
    add_nonneg (le_of_lt (hv i)) (le_of_lt (hv j))
  have hsqrt := sqrt_two_coord_le_rho80 (a := eS i) (b := eS j) hE h2
  have hmul := mul_le_mul_of_nonneg_left hsqrt hvij
  have hcomm :
      (vR i + vR j) * ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) =
        (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E * (vR i + vR j) := by ring
  simpa [evec] using
    (le_trans hcs (le_trans hmul (le_of_eq hcomm)))

theorem unscaled_pair_le_rho80_of_alpha_big {n : ℕ}
    {vR q rQ vS eS : Fin n → ℝ} {E : ℝ}
    (hv : ∀ k, 0 < vR k) (hq : ∀ k, 0 < q k) (hrQ_pos : ∀ k, 0 < rQ k)
    (hrQ_sq : ∀ k, rQ k ^ 2 = q k)
    (hvS : ∀ k, vS k = vR k / rQ k)
    (hpw : ∀ i j, i ≠ j →
      q i * vR j ^ 2 + q j * vR i ^ 2 ≤ (vR i + vR j) ^ 2)
    (hE : 0 ≤ E) {i j : Fin n} (hij : i ≠ j)
    (hαbig : (vS i * eS i + vS j * eS j) ^ 2 ≥
      (vS i ^ 2 + vS j ^ 2) *
        (eS i ^ 2 + eS j ^ 2 - (4 / 25 : ℝ) * E)) :
    |vR i * (rQ j * eS j) - vR j * (rQ i * eS i)| ≤
      (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E * (vR i + vR j) := by
  have hcross := two_dim_cross_dot_sq (vS i) (vS j) (eS i) (eS j)
  have htwopl_nn : 0 ≤ vS i ^ 2 + vS j ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hβ := wedge_sq_le_rho80_of_alpha_big hcross hαbig htwopl_nn
  have hDcap : (0 : ℝ) ≤ (4 / 5 : ℝ) * (1 / 2) * Real.sqrt E :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hwedge :
      |vS i * eS j - vS j * eS i| ≤
        Real.sqrt (vS i ^ 2 + vS j ^ 2) *
          ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) := by
    have hL :
        |vS i * eS j - vS j * eS i| ^ 2 ≤
          (Real.sqrt (vS i ^ 2 + vS j ^ 2) *
            ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E)) ^ 2 := by
      have hrhs :
          (Real.sqrt (vS i ^ 2 + vS j ^ 2) *
            ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E)) ^ 2 =
            (vS i ^ 2 + vS j ^ 2) * ((4 / 25 : ℝ) * E) := by
        have hs1 := Real.sq_sqrt htwopl_nn
        have hs2 := Real.sq_sqrt hE
        have hmul : ((4 / 5 : ℝ) * (1 / 2)) ^ 2 = (4 / 25 : ℝ) := by
          norm_num
        calc (Real.sqrt (vS i ^ 2 + vS j ^ 2) *
                ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E)) ^ 2
            = (Real.sqrt (vS i ^ 2 + vS j ^ 2)) ^ 2 *
                (((4 / 5 : ℝ) * (1 / 2)) ^ 2 * (Real.sqrt E) ^ 2) := by
              ring
            _ = (vS i ^ 2 + vS j ^ 2) * ((4 / 25 : ℝ) * E) := by
              rw [hs1, hmul, hs2]
      rw [sq_abs]
      exact le_trans hβ (le_of_eq hrhs.symm)
    have hrhs0 :
        0 ≤ Real.sqrt (vS i ^ 2 + vS j ^ 2) *
          ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) :=
      mul_nonneg (Real.sqrt_nonneg _) hDcap
    exact (sq_le_sq₀ (abs_nonneg _) hrhs0).mp hL
  exact unscaled_pair_le_rho80_of_vs_wedge hv hq hrQ_pos hrQ_sq hvS hpw
    hE hij hwedge

/-- Pairwise Helly bound from a uniform unscaled cost cap. -/
theorem pairwise_le_of_unscaled_helly_sup {n : ℕ} (hn : 0 < n)
    {vR rQ eS : Fin n → ℝ} {D : ℝ}
    (hv : ∀ i, 0 < vR i)
    (hsup :
      ((univ : Finset (Fin n × Fin n)).sup'
          ⟨(⟨0, hn⟩, ⟨0, hn⟩), mem_univ _⟩
          (fun p =>
            |vR p.1 * (rQ p.2 * eS p.2) -
                vR p.2 * (rQ p.1 * eS p.1)| /
              (vR p.1 + vR p.2))) ≤ D) :
    ∀ i j : Fin n,
      |vR i * (rQ j * eS j) - vR j * (rQ i * eS i)| ≤
        D * (vR i + vR j) := by
  intro i j
  have hterm :=
    Finset.le_sup'
      (f := fun p : Fin n × Fin n =>
        |vR p.1 * (rQ p.2 * eS p.2) - vR p.2 * (rQ p.1 * eS p.1)| /
          (vR p.1 + vR p.2))
      (mem_univ (i, j))
  have hle :
      |vR i * (rQ j * eS j) - vR j * (rQ i * eS i)| /
        (vR i + vR j) ≤ D :=
    le_trans hterm hsup
  have hden : 0 < vR i + vR j := add_pos (hv i) (hv j)
  exact (div_le_iff₀ hden).mp hle

/-- Pair form of a 2-plane residual. -/
theorem leftover_wedge_sub_plane {n : ℕ}
    (eS b0 b1 vS : Fin n → ℝ) (δp δq : ℝ) (i j : Fin n) :
    vS i * (eS j - δp * b0 j - δq * b1 j) -
        vS j * (eS i - δp * b0 i - δq * b1 i) =
      (vS i * eS j - vS j * eS i) -
        δp * (vS i * b0 j - vS j * b0 i) -
        δq * (vS i * b1 j - vS j * b1 i) := by
  ring

/-- Convert a covered leftover pair-form into the unscaled Helly bound. -/
theorem unscaled_pair_le_rho80_of_covered_wedge {n : ℕ}
    {vR q rQ vS eS : Fin n → ℝ} {E : ℝ}
    (hv : ∀ k, 0 < vR k) (hq : ∀ k, 0 < q k) (hrQ_pos : ∀ k, 0 < rQ k)
    (hrQ_sq : ∀ k, rQ k ^ 2 = q k)
    (hvS : ∀ k, vS k = vR k / rQ k)
    (hpw : ∀ i j, i ≠ j →
      q i * vR j ^ 2 + q j * vR i ^ 2 ≤ (vR i + vR j) ^ 2)
    (hE : 0 ≤ E) {i j : Fin n} (hij : i ≠ j)
    (hwedge : |vS i * eS j - vS j * eS i| ≤
      Real.sqrt (vS i ^ 2 + vS j ^ 2) * rho80Cap E) :
    |vR i * (rQ j * eS j) - vR j * (rQ i * eS i)| ≤
      rho80Cap E * (vR i + vR j) := by
  have hcomm :
      Real.sqrt (vS i ^ 2 + vS j ^ 2) * rho80Cap E =
        Real.sqrt (vS i ^ 2 + vS j ^ 2) *
          ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt E) := by
    unfold rho80Cap; ring
  have h :=
    unscaled_pair_le_rho80_of_vs_wedge hv hq hrQ_pos hrQ_sq hvS hpw hE hij
      (by simpa [hcomm] using hwedge)
  simpa [rho80Cap] using h

/-- Pair form of a GS combination is the combination of pair forms. -/
theorem leftover_wedge_eq_gs_sum {n d r : ℕ}
    (b : Fin d → Fin n → ℝ) (θ : Fin r → ℝ) (_hr : r ≤ d)
    (vS : Fin n → ℝ) (i j : Fin n) :
    vS i *
          (∑ l : Fin r, θ l • gramSchmidt b ⟨l.1, by omega⟩) j -
        vS j *
          (∑ l : Fin r, θ l • gramSchmidt b ⟨l.1, by omega⟩) i =
      ∑ l : Fin r, θ l *
        (vS i * gramSchmidt b ⟨l.1, by omega⟩ j -
          vS j * gramSchmidt b ⟨l.1, by omega⟩ i) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => by ring

/-- A single nonnegative prefix term is at most the prefix sum. -/
theorem prefSum_term_le {d : ℕ} (t : Fin d → ℝ) {r j : Fin d}
    (hnn : ∀ k, 0 ≤ t k) (hj : j.1 ≤ r.1) :
    t j ≤ prefSum t r.1 := by
  unfold prefSum
  have hsub : ({j} : Finset (Fin d)) ⊆ univ := subset_univ _
  have hnn' : ∀ k ∈ univ, 0 ≤ (if k.1 ≤ r.1 then t k else 0) := fun k _ => by
    split_ifs
    · exact hnn k
    · exact le_rfl
  have hsingle :
      ∑ k ∈ ({j} : Finset (Fin d)), (if k.1 ≤ r.1 then t k else 0) = t j := by
    rw [Finset.sum_singleton, ite_eq_left hj]
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => hnn' k (mem_univ k))
  rwa [hsingle] at this

/-- Lovász `t_{j+1} ≥ (3/4) t_j` on a prefix forces every non-last
prefix vector to satisfy `t_j ≤ (4/7) E`. -/
theorem kz_lovasz_nonlast_t_le {d : ℕ} (t : Fin d → ℝ)
    (hnn : ∀ k, 0 ≤ t k)
    (hT : ∀ j : Fin d, ∀ hj : j.1 + 1 < d,
      (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩)
    {r j : Fin d} (hj : j.1 < r.1) :
    t j ≤ (4 / 7 : ℝ) * prefSum t r.1 := by
  have hj1 : j.1 + 1 < d :=
    Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj) r.isLt
  have hL := hT j hj1
  have hjle : j.1 ≤ r.1 := Nat.le_of_lt hj
  have hjs : j.1 + 1 ≤ r.1 := Nat.succ_le_of_lt hj
  let js : Fin d := ⟨j.1 + 1, hj1⟩
  have hne : j ≠ js :=
    Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self j.1))
  have htwo : t j + t js ≤ prefSum t r.1 := by
    unfold prefSum
    have hsub : ({j, js} : Finset (Fin d)) ⊆ univ := subset_univ _
    have hnn' : ∀ k ∈ univ, 0 ≤ (if k.1 ≤ r.1 then t k else 0) := fun k _ => by
      split_ifs
      · exact hnn k
      · exact le_rfl
    have hpair :
        ∑ k ∈ ({j, js} : Finset (Fin d)),
            (if k.1 ≤ r.1 then t k else 0) =
          t j + t js := by
      rw [sum_pair hne, ite_eq_left hjle, ite_eq_left hjs]
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => hnn' k (mem_univ k))
    rwa [hpair] at this
  nlinarith [hnn j, hL, htwo]

/-- Two distinct prefix Gram–Schmidt masses sit inside `prefSum`. -/
theorem prefSum_pair_le {d : ℕ} (t : Fin d → ℝ) (hnn : ∀ k, 0 ≤ t k)
    {r : ℕ} {p q : Fin d} (hp : p.1 ≤ r) (hq : q.1 ≤ r) (hne : p ≠ q) :
    t p + t q ≤ prefSum t r := by
  unfold prefSum
  have hsub : ({p, q} : Finset (Fin d)) ⊆ univ := subset_univ _
  have hnn' : ∀ k ∈ univ, 0 ≤ (if k.1 ≤ r then t k else 0) := fun k _ => by
    split_ifs
    · exact hnn k
    · exact le_rfl
  have hpair :
      ∑ k ∈ ({p, q} : Finset (Fin d)),
          (if k.1 ≤ r then t k else 0) =
        t p + t q := by
    rw [sum_pair hne, ite_eq_left hp, ite_eq_left hq]
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => hnn' k (mem_univ k))
  rwa [hpair] at this

/-- Prefix sum through `r-1` as a sum over `Fin (r+1)`. -/
theorem prefSum_pred_eq {d r : ℕ} (t : Fin d → ℝ) (hr : r < d) (_hr0 : 0 < r) :
    prefSum t (r - 1) =
      ∑ j : Fin (r + 1),
        (if j.1 < r then t ⟨j.1, by omega⟩ else 0) := by
  have hL :
      prefSum t (r - 1) =
        ∑ k ∈ univ.filter (fun k : Fin d => k.1 < r), t k := by
    unfold prefSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hlt : k.1 < r
    · have hle : k.1 ≤ r - 1 := Nat.le_sub_one_of_lt hlt
      simp [hlt, hle]
    · have hnle : ¬ k.1 ≤ r - 1 := by omega
      simp [hlt, hnle]
  have hR :
      ∑ j : Fin (r + 1),
          (if j.1 < r then t ⟨j.1, by omega⟩ else 0) =
        ∑ j ∈ univ.filter (fun j : Fin (r + 1) => j.1 < r),
          t ⟨j.1, by omega⟩ := by
    rw [← Finset.sum_filter]
  rw [hL, hR]
  refine (Finset.sum_bij
      (fun (j : Fin (r + 1)) (_hj : j ∈ univ.filter (fun j : Fin (r + 1) => j.1 < r)) =>
        (⟨j.1, by omega⟩ : Fin d))
      (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k hk =>
        ⟨⟨k.1, Nat.lt_succ_of_lt (mem_filter.mp hk).2⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩,
          Fin.ext rfl⟩)
      (fun _ _ => rfl)).symm

/-- Fourier energy with a vanishing last coefficient is charged to `prefSum (r-1)`. -/
theorem fourier_mass_drop_last {d r : ℕ} (t : Fin d → ℝ)
    (θ : Fin (r + 1) → ℝ) (hr : r < d) (hr0 : 0 < r)
    (hθ : ∀ j : Fin (r + 1), (θ j) ^ 2 ≤ (1 / 4 : ℝ))
    (hθL : θ ⟨r, Nat.lt_succ_self r⟩ = 0)
    (hnn : ∀ k, 0 ≤ t k) :
    ∑ j : Fin (r + 1), (θ j) ^ 2 * t ⟨j.1, by omega⟩ ≤
      (1 / 4 : ℝ) * prefSum t (r - 1) := by
  have hterm :
      ∑ j : Fin (r + 1), (θ j) ^ 2 * t ⟨j.1, by omega⟩ ≤
        ∑ j : Fin (r + 1),
          (if j.1 < r then (1 / 4 : ℝ) * t ⟨j.1, by omega⟩ else 0) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j.1 < r
    · have htnn := hnn ⟨j.1, by omega⟩
      have := hθ j
      simp [hj]
      nlinarith [this, htnn]
    · have hjr : j.1 = r :=
        le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.not_lt.mp hj)
      have hjL : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hjr
      simp [hjL, hθL]
  have hrhs :
      ∑ j : Fin (r + 1),
          (if j.1 < r then (1 / 4 : ℝ) * t ⟨j.1, by omega⟩ else 0) =
        (1 / 4 : ℝ) * prefSum t (r - 1) := by
    rw [prefSum_pred_eq t hr hr0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.1 < r <;> simp [hj]
  exact le_trans hterm (le_of_eq hrhs)

/-- Drop-last Fourier mass with `t_last ≥ 9/25 E` is at most the Helly cap. -/
theorem energy_le_rho80_of_drop_last {S E E' tr : ℝ}
    (hS : S ≤ (1 / 4 : ℝ) * E')
    (hsplit : E = E' + tr)
    (hge : (9 / 25 : ℝ) * E ≤ tr)
    (_hE'0 : 0 ≤ E') (_htr0 : 0 ≤ tr) :
    S ≤ (4 / 25 : ℝ) * E := by
  have hrest : E' ≤ (16 / 25 : ℝ) * E := by nlinarith
  nlinarith

/-- Consecutive last-in-support two-mode energy with `t_last ≤ 48/175 E`.
Lovász `3/4 t_p ≤ t_last` gives `S ≤ 7/12 t_last ≤ 4/25 E`. -/
theorem energy_le_rho80_of_consecutive_small {S tp tlast E : ℝ}
    (hS : S ≤ (1 / 4 : ℝ) * (tp + tlast))
    (hLov : (3 / 4 : ℝ) * tp ≤ tlast)
    (hsm : tlast ≤ (48 / 175 : ℝ) * E)
    (htp : 0 ≤ tp) (htl : 0 ≤ tlast) (hE : 0 ≤ E) :
    S ≤ (4 / 25 : ℝ) * E := by
  have hS' : S ≤ (7 / 12 : ℝ) * tlast := by nlinarith [hS, hLov, htp, htl]
  have hmul : (7 / 12 : ℝ) * ((48 / 175 : ℝ) * E) = (4 / 25 : ℝ) * E := by
    ring
  nlinarith [hS', hsm, htl, hE, hmul]

/-- Fourier coefficient of an orthogonal GS expansion. -/
theorem leftover_gs_dot {n d r : ℕ} {b : Fin d → Fin n → ℝ}
    (hb : LinearIndependent ℝ b) (θ : Fin r → ℝ) (_hr : r ≤ d)
    (l : Fin r) :
    dotVec (∑ j : Fin r, θ j • gramSchmidt b ⟨j.1, by omega⟩)
        (gramSchmidt b ⟨l.1, by omega⟩) =
      θ l * normSq (gramSchmidt b ⟨l.1, by omega⟩) := by
  rw [dotVec_sum_left]
  refine (Finset.sum_eq_single l ?_ ?_).trans ?_
  · intro j _ hne
    have hij : (⟨j.1, by omega⟩ : Fin d) ≠ ⟨l.1, by omega⟩ := by
      intro h
      exact hne (Fin.ext (by simpa using congrArg Fin.val h))
    rw [dotVec_smul_left, gramSchmidt_orthog hb hij, mul_zero]
  · intro hnu
    exact absurd (mem_univ l) hnu
  · rw [dotVec_smul_left]
    simp [normSq]

/-- Orthogonal GS expansions that are parallel to a single GS vector have
Fourier support on that vector alone. -/
theorem leftover_parallel_gs_unique_theta {n d r : ℕ}
    {b : Fin d → Fin n → ℝ} (hb : LinearIndependent ℝ b)
    (θ : Fin r → ℝ) (hr : r ≤ d) {c : ℝ} {l j : Fin r} (hne : j ≠ l)
    (hpar : (∑ k : Fin r, θ k • gramSchmidt b ⟨k.1, by omega⟩) =
      c • gramSchmidt b ⟨l.1, by omega⟩) :
    θ j = 0 := by
  have hdot := leftover_gs_dot hb θ hr j
  rw [hpar] at hdot
  have hij : (⟨j.1, by omega⟩ : Fin d) ≠ ⟨l.1, by omega⟩ := by
    intro h
    exact hne (Fin.ext (by simpa using congrArg Fin.val h))
  have horth := gramSchmidt_orthog hb hij
  rw [dotVec_smul_left, dotVec_comm, horth, mul_zero] at hdot
  have ht : normSq (gramSchmidt b ⟨j.1, by omega⟩) ≠ 0 :=
    ne_of_gt (gramSchmidt_normSq_pos hb ⟨j.1, by omega⟩)
  rcases (mul_eq_zero.mp hdot.symm) with hθ | ht0
  · exact hθ
  · exact False.elim (ht ht0)

/-- A 2-sparse vector orthogonal to `vS` is a multiple of `pairBeta`. -/
theorem two_sparse_eq_smul_pairBeta {n : ℕ} {vS x : Fin n → ℝ}
    {i j : Fin n} (hij : i ≠ j)
    (htwopl : 0 < vS i ^ 2 + vS j ^ 2)
    (hoff : ∀ k, k ≠ i → k ≠ j → x k = 0)
    (horth : dotVec x vS = 0) :
    x = (dotVec x (pairBeta vS i j) / (vS i ^ 2 + vS j ^ 2)) •
      pairBeta vS i j := by
  have hden : vS i ^ 2 + vS j ^ 2 ≠ 0 := ne_of_gt htwopl
  have hα : vS i * x i + vS j * x j = 0 := by
    have hf : ∀ k ∈ univ, k ∉ ({i, j} : Finset _) →
        x k * vS k = 0 := by
      intro k _ hk
      have hki : k ≠ i := fun h => by
        subst h; exact hk (mem_insert_self _ _)
      have hkj : k ≠ j := fun h => by
        subst h
        exact hk (mem_insert_of_mem (mem_singleton_self _))
      rw [hoff k hki hkj, zero_mul]
    have hsum :=
      (Finset.sum_subset (subset_univ ({i, j} : Finset (Fin n))) hf).symm
    unfold dotVec at horth
    rw [hsum, Finset.sum_pair hij] at horth
    linarith
  have hdot : dotVec x (pairBeta vS i j) =
      x i * (-vS j) + x j * vS i := by
    unfold dotVec
    have hf : ∀ k ∈ univ, k ∉ ({i, j} : Finset _) →
        x k * pairBeta vS i j k = 0 := by
      intro k _ hk
      have hki : k ≠ i := fun h => by
        subst h; exact hk (mem_insert_self _ _)
      have hkj : k ≠ j := fun h => by
        subst h
        exact hk (mem_insert_of_mem (mem_singleton_self _))
      simp [pairBeta_off vS hki hkj]
    rw [← Finset.sum_subset (subset_univ _) hf, Finset.sum_pair hij,
      pairBeta_i, pairBeta_j vS hij]
  have hxi : x i * (vS i ^ 2 + vS j ^ 2) =
      -vS j * (x i * (-vS j) + x j * vS i) := by
    have hx : x i * vS i = -x j * vS j := by linarith [hα]
    calc x i * (vS i ^ 2 + vS j ^ 2)
        = x i * vS i * vS i + x i * vS j * vS j := by ring
      _ = -x j * vS j * vS i + x i * vS j * vS j := by rw [hx]
      _ = -vS j * (x i * (-vS j) + x j * vS i) := by ring
  have hxj : x j * (vS i ^ 2 + vS j ^ 2) =
      vS i * (x i * (-vS j) + x j * vS i) := by
    have hx : x j * vS j = -x i * vS i := by linarith [hα]
    calc x j * (vS i ^ 2 + vS j ^ 2)
        = x j * vS i * vS i + x j * vS j * vS j := by ring
      _ = x j * vS i * vS i + -x i * vS i * vS j := by rw [hx]
      _ = vS i * (x i * (-vS j) + x j * vS i) := by ring
  funext k
  by_cases hki : k = i
  · subst hki
    simp only [Pi.smul_apply, smul_eq_mul, pairBeta_i]
    rw [mul_comm, ← mul_div_assoc]
    exact (eq_div_iff hden).mpr (by rw [hdot]; exact hxi)
  · by_cases hkj : k = j
    · subst hkj
      simp only [Pi.smul_apply, smul_eq_mul, pairBeta_j vS hij]
      rw [mul_comm, ← mul_div_assoc]
      exact (eq_div_iff hden).mpr (by rw [hdot]; exact hxj)
    · simp [hoff k hki hkj, pairBeta_off vS hki hkj, Pi.smul_apply]

/-- Two nonzero multiples of the same 1-dimensional `pairBeta` cannot be
orthogonal. -/
theorem two_smul_pairBeta_orthog_false {n : ℕ} {vS : Fin n → ℝ}
    {i j : Fin n} (hij : i ≠ j) {c1 c2 : ℝ}
    (htwopl : 0 < vS i ^ 2 + vS j ^ 2)
    (horth : dotVec (c1 • pairBeta vS i j) (c2 • pairBeta vS i j) = 0)
    (h1 : c1 • pairBeta vS i j ≠ 0)
    (h2 : c2 • pairBeta vS i j ≠ 0) :
    False := by
  rw [dotVec_smul_left, dotVec_smul_right] at horth
  have hN : dotVec (pairBeta vS i j) (pairBeta vS i j) =
      vS i ^ 2 + vS j ^ 2 := by
    simpa [normSq] using pairBeta_normSq (vS := vS) (i := i) (j := j) hij
  rw [hN] at horth
  have hc1 : c1 ≠ 0 := by
    intro h; apply h1; simp [h]
  have hc2 : c2 ≠ 0 := by
    intro h; apply h2; simp [h]
  exact (mul_ne_zero hc1 (mul_ne_zero hc2 (ne_of_gt htwopl))) horth

/-- `n = 12`, `s ≥ 8`: last-only concentrated energy `t_last > (16/25) E`
and the previous freeze-6 prefix force `E` past `flagBRho6`. -/
theorem flagBRho6_lt_of_last_only_prev {s : ℕ} (hs : 8 ≤ s) (hs11 : s ≤ 11)
    {E E' tr : ℝ} (hE'0 : 0 ≤ E') (htr0 : 0 ≤ tr)
    (hsum : E = E' + tr)
    (hE' : (flagBRho6 12 (s - 1) : ℝ) < E')
    (htr : (16 / 25 : ℝ) * E < tr) :
    (flagBRho6 12 s : ℝ) < E := by
  have hE : E = E' + tr := hsum
  interval_cases s <;> (
    dsimp [flagBRho6, flagB] at hE' ⊢
    push_cast at hE' ⊢
    nlinarith [hE'0, htr0, hE, hE', htr])

/-- `n = 12`, `s = 7`: last-only energy `t_last > flagB 7` plus the
Euclidean `s = 6` prefix force `E` past `flagBRho6 12 7 = flagB 6 + flagB 7`. -/
theorem flagBRho6_lt_of_last_only_s7
    {E E' tr : ℝ} (_hE'0 : 0 ≤ E') (_htr0 : 0 ≤ tr)
    (hsum : E = E' + tr)
    (hE' : (flagB 12 6 : ℝ) < E')
    (htrB : (flagB 12 7 : ℝ) < tr) :
    (flagBRho6 12 7 : ℝ) < E := by
  rw [flagBRho6_twelve_seven] at *
  push_cast
  linarith

theorem flagKRho6_pos_twelve : 0 < flagKRho6 12 :=
  Finset.prod_pos fun r _ => flagCRho6_pos_twelve r

theorem ellipsoid_speed_product_bound_of_pack {n K p₁ p₂ pm : ℕ}
    (hn : 3 ≤ n) (hK : 1 ≤ K) (hp1 : 0 < p₁) (hp2 : 0 < p₂) (hpm : 0 < pm)
    (hpm_le : pm ≤ K) (hp2_le : p₂ ≤ 2 * K)
    (hsum_p : p₁ + p₂ + (n - 3) * pm = n * K)
    {Cm Cp H₀ PackK : ℚ} (hCm_pos : 0 < Cm) (hCp_pos : 0 < Cp) (_hH₀_pos : 0 < H₀)
    (hPack_pos : 0 < PackK)
    (hmid : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cm : ℝ) * x ^ (2 * K - 2 * pm) ≤ (shapeQ x) ^ (n * K - pm))
    (hpair : ∀ x : ℝ, 0 < x → x ≤ 1 →
      (Cp : ℝ) * x ^ (4 * K - 2 * p₂) * ((n : ℝ) - 2 * x) ^ (2 * K * (n - 1)) ≤
        (shapeQ x) ^ (n * K - p₂) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * x - x ^ 2) ^ (n * K))
    (hH : H₀ ^ (n * K) * ((p₁ : ℚ) ^ p₁ * (p₂ : ℚ) ^ p₂ * (pm : ℚ) ^ ((n - 3) * pm)) ≤
      ((n * K : ℕ) : ℚ) ^ (n * K) * 2 ^ (n * K - p₁) * Cm ^ (n - 3) * Cp)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hce : ¬ HasLR v)
    (hpack : ∀ {q : Fin n → ℝ}, (∀ i, 0 < q i) →
      (∀ i j, i ≠ j →
        q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤
          ((v i : ℝ) + (v j : ℝ)) ^ 2) →
      (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) *
        (PackK : ℝ) < 1) :
    ((speedProd v : ℚ) ^ 2) * ((H₀ * PackK) ^ n) < 1 := by
  let M : ℕ := n * K
  have hM_pos : 0 < M := Nat.mul_pos (by omega) hK
  have hp1_le_M : p₁ ≤ M := by omega
  have hp2_le_M : p₂ ≤ M := by omega
  have hpm_le_M : pm ≤ M :=
    calc pm ≤ K := hpm_le
      _ = 1 * K := (one_mul K).symm
      _ ≤ n * K := Nat.mul_le_mul_right K (by omega)
  obtain ⟨i₁, i₂, iₙ, h12, h1n, h2n, hall_max, hall_mid, hC1⟩ :=
    counterexample_interval_cut hn hv_pos hce
  have hv1_pos : (0 : ℝ) < (v i₁ : ℝ) := Nat.cast_pos.mpr (hv_pos i₁)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v i₁ : ℝ)
  have hu_pos : ∀ i, 0 < u i := fun i => div_pos (Nat.cast_pos.mpr (hv_pos i)) hv1_pos
  have hu_le1 : ∀ i, u i ≤ 1 := fun i => (div_le_one hv1_pos).mpr (by exact_mod_cast hall_max i)
  have hu1 : u i₁ = 1 := div_self (ne_of_gt hv1_pos)
  let q : Fin n → ℝ := fun i => shapeQ (u i)
  have hq_pos : ∀ i, 0 < q i := fun i => shapeQ_pos (hu_pos i) (hu_le1 i)
  have hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2 := by
    intro i j _
    have h1 := shapeQ_pairwise (le_of_lt (hu_pos i)) (hu_le1 i) (le_of_lt (hu_pos j)) (hu_le1 j)
    have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (v i₁ : ℝ))
    have hvi : u i * (v i₁ : ℝ) = (v i : ℝ) := div_mul_cancel₀ _ (ne_of_gt hv1_pos)
    have hvj : u j * (v i₁ : ℝ) = (v j : ℝ) := div_mul_cancel₀ _ (ne_of_gt hv1_pos)
    have hL : (q i * (u j) ^ 2 + q j * (u i) ^ 2) * (v i₁ : ℝ) ^ 2 =
        q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 := by
      dsimp only [q]
      calc (shapeQ (u i) * (u j) ^ 2 + shapeQ (u j) * (u i) ^ 2) * (v i₁ : ℝ) ^ 2
          = shapeQ (u i) * (u j * (v i₁ : ℝ)) ^ 2 + shapeQ (u j) * (u i * (v i₁ : ℝ)) ^ 2 := by ring
        _ = shapeQ (u i) * (v j : ℝ) ^ 2 + shapeQ (u j) * (v i : ℝ) ^ 2 := by rw [hvi, hvj]
    have hR : (u i + u j) ^ 2 * (v i₁ : ℝ) ^ 2 = ((v i : ℝ) + (v j : ℝ)) ^ 2 := by
      calc (u i + u j) ^ 2 * (v i₁ : ℝ) ^ 2 = (u i * (v i₁ : ℝ) + u j * (v i₁ : ℝ)) ^ 2 := by ring
        _ = ((v i : ℝ) + (v j : ℝ)) ^ 2 := by rw [hvi, hvj]
    linarith
  have hwf := hpack hq_pos hpw
  have hsum_scale : (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) =
      (v i₁ : ℝ) ^ 2 * (∑ i : Fin n, shapeW (u i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [shapeW, q, u]
    field_simp [ne_of_gt hv1_pos, ne_of_gt (hq_pos i)]
  rw [hsum_scale] at hwf
  -- Step 1: Separate `∑ shapeW (u i)` via `weighted_amgm_finset` on `s = univ.erase iₙ`
  let s : Finset (Fin n) := Finset.univ.erase iₙ
  have hi1_s : i₁ ∈ s := Finset.mem_erase.mpr ⟨h1n, Finset.mem_univ _⟩
  have hi2_s : i₂ ∈ s := Finset.mem_erase.mpr ⟨h2n, Finset.mem_univ _⟩
  let smid : Finset (Fin n) := (s.erase i₁).erase i₂
  have hsmid_card : smid.card = n - 3 := by
    have h1 : (s.erase i₁).card = n - 2 := by
      rw [Finset.card_erase_of_mem hi1_s, Finset.card_erase_of_mem (Finset.mem_univ iₙ),
        Finset.card_univ, Fintype.card_fin]; omega
    have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
    rw [Finset.card_erase_of_mem hi2_s', h1]; omega
  let p : Fin n → ℕ := fun i => if i = i₁ then p₁ else if i = i₂ then p₂ else pm
  have hp_pos : ∀ i ∈ s, 0 < p i := fun i _ => by
    dsimp only [p]; split_ifs <;> assumption
  have hw_pos : ∀ i, 0 < shapeW (u i) := fun i =>
    div_pos (sq_pos_of_pos (hu_pos i)) (hq_pos i)
  have hp_sum : ∑ i ∈ s, p i = M := by
    have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
    rw [← Finset.add_sum_erase s p hi1_s, ← Finset.add_sum_erase (s.erase i₁) p hi2_s']
    have hp1_eq : p i₁ = p₁ := by simp [p]
    have hp2_eq : p i₂ = p₂ := by simp [p, h12.symm]
    have hmid_eq : ∑ i ∈ smid, p i = (n - 3) * pm := by
      have hcongr : ∀ i ∈ smid, p i = pm := fun i hi => by
        have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [p, hne1, hne2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hsmid_card, smul_eq_mul]
    rw [hp1_eq, hp2_eq, hmid_eq]; omega
  have hp_sumR : (∑ i ∈ s, (p i : ℝ)) = (M : ℝ) := by
    rw [← Nat.cast_sum, hp_sum]
  have hamgm := weighted_amgm_finset s p (fun i => shapeW (u i)) hp_pos
    (fun i _ => hw_pos i) ⟨i₁, hi1_s⟩
  rw [hp_sum, hp_sumR] at hamgm
  have hsum_le_univ : ∑ i ∈ s, shapeW (u i) ≤ ∑ i : Fin n, shapeW (u i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun i _ _ => le_of_lt (hw_pos i))
  have hamgm_univ : (M : ℝ) ^ M * (∏ i ∈ s, (shapeW (u i) / (p i : ℝ)) ^ (p i)) ≤
      (∑ i : Fin n, shapeW (u i)) ^ M :=
    le_trans hamgm (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i)) hsum_le_univ M)
  -- Step 2: Split products over `i₁`, `i₂`, `smid`, `iₙ`
  have hi2_s' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨h12.symm, hi2_s⟩
  have hprod_w : (∏ i ∈ s, (shapeW (u i) / (p i : ℝ)) ^ (p i)) =
      ((1 / 2) ^ p₁ * (shapeW (u i₂)) ^ p₂ * (∏ i ∈ smid, (shapeW (u i)) ^ pm)) /
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) := by
    rw [← Finset.mul_prod_erase s _ hi1_s, ← Finset.mul_prod_erase (s.erase i₁) _ hi2_s']
    have h1 : (shapeW (u i₁) / (p i₁ : ℝ)) ^ (p i₁) = (1 / 2) ^ p₁ / (p₁ : ℝ) ^ p₁ := by
      simp [p, hu1, shapeW_one, div_pow]
    have h2 : (shapeW (u i₂) / (p i₂ : ℝ)) ^ (p i₂) = (shapeW (u i₂)) ^ p₂ / (p₂ : ℝ) ^ p₂ := by
      simp [p, h12.symm, div_pow]
    have h3 : (∏ i ∈ smid, (shapeW (u i) / (p i : ℝ)) ^ (p i)) =
        (∏ i ∈ smid, (shapeW (u i)) ^ pm) / (pm : ℝ) ^ ((n - 3) * pm) := by
      have hc : ∀ i ∈ smid, (shapeW (u i) / (p i : ℝ)) ^ (p i) =
          (shapeW (u i)) ^ pm / (pm : ℝ) ^ pm := fun i hi => by
        have hne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        have hne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [p, hne1, hne2, div_pow]
      rw [Finset.prod_congr rfl hc, Finset.prod_div_distrib, Finset.prod_const, hsmid_card, ← pow_mul, mul_comm]
    rw [h1, h2, h3]
    ring
  have hprod_q : (∏ i : Fin n, q i) ^ M =
      (2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M := by
    rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ iₙ),
      ← Finset.mul_prod_erase s q hi1_s, ← Finset.mul_prod_erase (s.erase i₁) q hi2_s']
    have hq1 : q i₁ = 2 := by dsimp only [q]; rw [hu1, shapeQ_one]
    rw [hq1, mul_pow, mul_pow, mul_pow, Finset.prod_pow]
    ring
  have hprod_u : (∏ i : Fin n, u i) ^ (2 * K) =
      (u i₂) ^ (2 * K) * (∏ i ∈ smid, (u i) ^ (2 * K)) * (u iₙ) ^ (2 * K) := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ iₙ),
      ← Finset.mul_prod_erase s u hi1_s, ← Finset.mul_prod_erase (s.erase i₁) u hi2_s',
      hu1, one_mul, mul_pow, mul_pow, Finset.prod_pow]
    ring
  -- Step 3: Bound the middle coordinates via `hmid`
  have hmid_prod : (Cm : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ (2 * K)) ≤
      (∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M) := by
    rw [← Finset.prod_mul_distrib]
    have hconst : (Cm : ℝ) ^ (n - 3) = ∏ _i ∈ smid, (Cm : ℝ) := by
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
  -- Step 4: Bound `(u i₂, u iₙ)` via `C1` + `shapeA_antitoneOn` + `hpair`
  have hpair_prod : (Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K) ≤
      (shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M := by
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden2_pos : 0 < (n : ℝ) - 2 * u i₂ := by linarith [hu_le1 i₂]
    let y₂ : ℝ := u i₂ / ((n : ℝ) - 2 * u i₂)
    have hy2_pos : 0 < y₂ := div_pos (hu_pos i₂) hden2_pos
    have hy2_le : y₂ ≤ 1 / ((n : ℝ) - 2) := by
      dsimp only [y₂]
      rw [div_le_div_iff₀ hden2_pos (by linarith)]
      nlinarith [hu_le1 i₂]
    have hun_lt_y2 : u iₙ < y₂ := hC1
    have hanti := shapeA_antitoneOn hn
      ⟨hu_pos iₙ, le_trans (le_of_lt hun_lt_y2) hy2_le⟩ ⟨hy2_pos, hy2_le⟩ (le_of_lt hun_lt_y2)
    have hanti_K : ((shapeQ y₂) ^ n / y₂ ^ 2) ^ K ≤ ((shapeQ (u iₙ)) ^ n / (u iₙ) ^ 2) ^ K :=
      pow_le_pow_left₀ (by
        have hy2_le1 : y₂ ≤ 1 := le_trans hy2_le (by rw [div_le_one (by linarith)]; linarith)
        exact div_nonneg (pow_nonneg (le_of_lt (shapeQ_pos hy2_pos hy2_le1)) n) (sq_nonneg _))
        hanti K
    have hLHS_y2 : ((shapeQ y₂) ^ n / y₂ ^ 2) ^ K =
        ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
          ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1))) :=
      shapeQ_C1_pow_eq hn (hu_pos i₂) (hu_le1 i₂)
    have hRHS_un : ((shapeQ (u iₙ)) ^ n / (u iₙ) ^ 2) ^ K = (q iₙ) ^ M / (u iₙ) ^ (2 * K) := by
      dsimp only [q, M]
      rw [div_pow, ← pow_mul, ← pow_mul]
    rw [hLHS_y2, hRHS_un] at hanti_K
    have hp_ineq := hpair (u i₂) (hu_pos i₂) (hu_le1 i₂)
    -- Divide `hp_ineq` by `u₂^(2K - 2p₂) * (n - 2 u₂)^(2K(n-1))` and combine with `hanti_K`
    have hstep1 : (Cp : ℝ) * (u i₂) ^ (2 * K) ≤
        ((shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂)) *
        (((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
          ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))) := by
      have hden_all : 0 < (u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) :=
        mul_pos (pow_pos (hu_pos i₂) _) (pow_pos hden2_pos _)
      rw [mul_div_assoc', le_div_iff₀ hden_all]
      have hpow_u : (u i₂) ^ (4 * K - 2 * p₂) * (u i₂) ^ (2 * p₂) =
          (u i₂) ^ (2 * K) * (u i₂) ^ (2 * K) := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
        congr 1; omega
      calc (Cp : ℝ) * (u i₂) ^ (2 * K) * ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))
          = (Cp : ℝ) * ((u i₂) ^ (2 * K) * (u i₂) ^ (2 * K)) *
              ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) := by ring
        _ = (Cp : ℝ) * (u i₂) ^ (4 * K - 2 * p₂) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)) *
              (u i₂) ^ (2 * p₂) := by rw [← hpow_u]; ring
        _ ≤ (shapeQ (u i₂)) ^ (M - p₂) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M *
              (u i₂) ^ (2 * p₂) :=
            mul_le_mul_of_nonneg_right hp_ineq (pow_nonneg (le_of_lt (hu_pos i₂)) _)
        _ = (shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂) *
              ((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M := by ring
    have hstep2 : (shapeQ (u i₂)) ^ (M - p₂) * (u i₂) ^ (2 * p₂) =
        (shapeW (u i₂)) ^ p₂ * (q i₂) ^ M :=
      shapeW_mul_shapeQ_pow (hu_pos i₂) (hu_le1 i₂) hp2_le_M
    have hstep3 : (Cp : ℝ) * (u i₂) ^ (2 * K) ≤
        ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M) * ((q iₙ) ^ M / (u iₙ) ^ (2 * K)) := by
      calc (Cp : ℝ) * (u i₂) ^ (2 * K)
          ≤ ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M) *
            (((n : ℝ) ^ 2 - 2 * (n : ℝ) * u i₂ - (u i₂) ^ 2) ^ M /
              ((u i₂) ^ (2 * K) * ((n : ℝ) - 2 * u i₂) ^ (2 * K * (n - 1)))) := by
            rw [← hstep2]; exact hstep1
        _ ≤ ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M) * ((q iₙ) ^ M / (u iₙ) ^ (2 * K)) :=
            mul_le_mul_of_nonneg_left hanti_K (mul_nonneg (pow_nonneg (le_of_lt (hw_pos i₂)) _)
              (pow_nonneg (le_of_lt (hq_pos i₂)) _))
    rw [mul_div_assoc', le_div_iff₀ (pow_pos (hu_pos iₙ) _)] at hstep3
    linarith
  -- Step 5: Combine everything into `H₀^M * (∏ u_i)^(2K) ≤ (∑ w)^M * (∏ q)^M`
  have hH_R : (H₀ : ℝ) ^ M * ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) ≤
      (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hH
    simpa [M] using h
  have hden_p_pos : (0 : ℝ) < (p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm) := by
    have h1 : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp1
    have h2 : (0 : ℝ) < (p₂ : ℝ) := Nat.cast_pos.mpr hp2
    have h3 : (0 : ℝ) < (pm : ℝ) := Nat.cast_pos.mpr hpm
    positivity
  have hpow2 : ((1 / 2 : ℝ) ^ p₁) * (2 : ℝ) ^ M = (2 : ℝ) ^ (M - p₁) := by
    have h2eq : (2 : ℝ) ^ M = (2 : ℝ) ^ p₁ * (2 : ℝ) ^ (M - p₁) := by
      rw [← pow_add, Nat.add_sub_of_le hp1_le_M]
    rw [h2eq, one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero p₁ (by norm_num)), one_mul]
  have hbig_M : (H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K) ≤
      (∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M := by
    have h1 : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) *
        (∏ i : Fin n, u i) ^ (2 * K) ≤
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M) := by
      have hmul_q := mul_le_mul_of_nonneg_right hamgm_univ
        (pow_nonneg (Finset.prod_nonneg (s := Finset.univ) fun i _ => le_of_lt (hq_pos i)) M)
      rw [hprod_w, hprod_q] at hmul_q
      have hmul_den := mul_le_mul_of_nonneg_left hmul_q (le_of_lt hden_p_pos)
      have hL_simp : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
          ((M : ℝ) ^ M *
            (((1 / 2 : ℝ) ^ p₁ * (shapeW (u i₂)) ^ p₂ * (∏ i ∈ smid, (shapeW (u i)) ^ pm)) /
              ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm))) *
            ((2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M)) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            ((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
            ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M) := by
        field_simp [ne_of_gt hden_p_pos]
        rw [← hpow2]; ring
      rw [hL_simp] at hmul_den
      have hcomb : ((Cm : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ (2 * K))) *
          ((Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K)) ≤
          ((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
          ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M) :=
        mul_le_mul hmid_prod hpair_prod
          (mul_nonneg (mul_nonneg (by exact_mod_cast le_of_lt hCp_pos)
            (pow_nonneg (le_of_lt (hu_pos i₂)) _)) (pow_nonneg (le_of_lt (hu_pos iₙ)) _))
          (mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hw_pos i)) _)
            (Finset.prod_nonneg fun i _ => pow_nonneg (le_of_lt (hq_pos i)) _))
      have hcomb2 := mul_le_mul_of_nonneg_left hcomb
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg M) M)
          (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (M - p₁)))
      have hL_eq : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) * (Cm : ℝ) ^ (n - 3) * (Cp : ℝ) *
          (∏ i : Fin n, u i) ^ (2 * K) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            (((Cm : ℝ) ^ (n - 3) * (∏ i ∈ smid, (u i) ^ (2 * K))) *
              ((Cp : ℝ) * (u i₂) ^ (2 * K) * (u iₙ) ^ (2 * K))) := by
        rw [hprod_u]; ring
      have hR_eq : (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            (((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
              ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M)) =
          (M : ℝ) ^ M * (2 : ℝ) ^ (M - p₁) *
            ((∏ i ∈ smid, (shapeW (u i)) ^ pm) * (∏ i ∈ smid, (q i) ^ M)) *
            ((shapeW (u i₂)) ^ p₂ * (q i₂) ^ M * (q iₙ) ^ M) := by ring
      have hq_back : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
          ((∑ i : Fin n, shapeW (u i)) ^ M *
            ((2 : ℝ) ^ M * (q i₂) ^ M * (∏ i ∈ smid, (q i) ^ M) * (q iₙ) ^ M)) =
          ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
          ((∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M) := by rw [← hprod_q]
      linarith
    have h2 : ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K)) ≤
        ((p₁ : ℝ) ^ p₁ * (p₂ : ℝ) ^ p₂ * (pm : ℝ) ^ ((n - 3) * pm)) *
        ((∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M) := by
      have h3 := mul_le_mul_of_nonneg_right hH_R
        (pow_nonneg (Finset.prod_nonneg (s := Finset.univ) fun i _ => le_of_lt (hu_pos i)) (2 * K))
      linarith
    exact le_of_mul_le_mul_left h2 hden_p_pos
  -- Step 6: Take `K`-th root and combine with `hwf^n < 1`
  have hbig_n : (H₀ : ℝ) ^ n * (∏ i : Fin n, u i) ^ 2 ≤
      ((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n := by
    refine le_of_pow_le_pow_left₀ (by omega : K ≠ 0)
      (pow_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i))
        (Finset.prod_nonneg fun i _ => le_of_lt (hq_pos i))) n) ?_
    calc ((H₀ : ℝ) ^ n * (∏ i : Fin n, u i) ^ 2) ^ K
        = (H₀ : ℝ) ^ M * (∏ i : Fin n, u i) ^ (2 * K) := by
          dsimp only [M]; rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (∑ i : Fin n, shapeW (u i)) ^ M * (∏ i : Fin n, q i) ^ M := hbig_M
      _ = (((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n) ^ K := by
          dsimp only [M]; rw [← pow_mul, mul_pow]
  have hprod_v_eq : ((speedProd v : ℕ) : ℝ) = (v i₁ : ℝ) ^ n * (∏ i : Fin n, u i) := by
    unfold speedProd
    rw [Nat.cast_prod]
    have h1 : (v i₁ : ℝ) ^ n = ∏ _i : Fin n, (v i₁ : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [u]; field_simp [ne_of_gt hv1_pos]
  have hK_pos_R : (0 : ℝ) < (PackK : ℝ) := by exact_mod_cast hPack_pos
  have hwf_nn : 0 ≤ (∏ i : Fin n, q i) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) *
      (PackK : ℝ) := by
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => le_of_lt (hq_pos i))
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => le_of_lt (hw_pos i))))
      (le_of_lt hK_pos_R)
  have hfinal_R : (((speedProd v : ℕ) : ℝ) ^ 2) * (((H₀ : ℝ) * (PackK : ℝ)) ^ n) < 1 := by
    calc (((speedProd v : ℕ) : ℝ) ^ 2) * (((H₀ : ℝ) * (PackK : ℝ)) ^ n)
        = (v i₁ : ℝ) ^ (2 * n) * (PackK : ℝ) ^ n * ((H₀ : ℝ) ^ n * (∏ i : Fin n, u i) ^ 2) := by
          rw [hprod_v_eq, mul_pow, mul_pow, ← pow_mul, mul_comm n 2]; ring
      _ ≤ (v i₁ : ℝ) ^ (2 * n) * (PackK : ℝ) ^ n *
          ((∑ i : Fin n, shapeW (u i)) * (∏ i : Fin n, q i)) ^ n :=
          mul_le_mul_of_nonneg_left hbig_n
            (mul_nonneg (pow_nonneg (le_of_lt hv1_pos) _) (pow_nonneg (le_of_lt hK_pos_R) _))
      _ = ((∏ i : Fin n, q i) * ((v i₁ : ℝ) ^ 2 * ∑ i : Fin n, shapeW (u i)) * (PackK : ℝ)) ^ n := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
      _ < 1 := pow_lt_one₀ hwf_nn hwf (by omega)
  exact_mod_cast hfinal_R

/-- Sieve contradiction wrapper with a free packing constant `PackK`. -/
theorem hasLR_of_dvd_speedProd_ellipsoid_pack {n D : ℕ} {H₀ PackK : ℚ}
    (hH₀_pos : 0 < H₀) (hPack_pos : 0 < PackK)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    (hbound : ¬ HasLR v → ((speedProd v : ℚ) ^ 2) * ((H₀ * PackK) ^ n) < 1)
    (hdvd : D ∣ speedProd v)
    (hD : 1 ≤ ((D : ℚ) ^ 2) * ((H₀ * PackK) ^ n)) :
    HasLR v := by
  by_contra hce
  have hlt := hbound hce
  have hprod_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv_pos i
  have hD_leQ : (D : ℚ) ≤ (speedProd v : ℚ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd hprod_pos hdvd)
  have hK_nn : 0 ≤ (H₀ * PackK) ^ n :=
    pow_nonneg (mul_nonneg (le_of_lt hH₀_pos) (le_of_lt hPack_pos)) n
  have hsq_le : (D : ℚ) ^ 2 ≤ (speedProd v : ℚ) ^ 2 := by
    have hnn : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
    nlinarith
  have hmul_le : ((D : ℚ) ^ 2) * ((H₀ * PackK) ^ n) ≤
      ((speedProd v : ℚ) ^ 2) * ((H₀ * PackK) ^ n) :=
    mul_le_mul_of_nonneg_right hsq_le hK_nn
  linarith

theorem weighted_flag_bound_rho {n : ℕ} (hn : 2 ≤ n) (h12 : n = 12)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hc_pos : ∀ r : Fin (n - 1), 0 < flagCRho6 n r.1)
    (hc_ratio : ∀ r : Fin (n - 1), ∀ _hr : r.1 + 1 < n - 1,
      (4 : ℚ) / 3 * flagCRho6 n r.1 ≤ flagCRho6 n (r.1 + 1))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2) :
    (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (flagKRho6 n : ℝ) < 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hce_all : ∀ τ : ℝ, ∃ i : Fin (d + 1),
      distToInt ((v i : ℝ) * τ) < (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) := by
    intro τ
    by_contra hall
    push Not at hall
    apply hce
    exact exists_pos_time_of_exists (v := fun i => (v i : ℝ)) (by positivity) ⟨τ, hall⟩
  let vZ : Fin (d + 1) → ℤ := fun i => (v i : ℤ)
  let vR : Fin (d + 1) → ℝ := fun i => (v i : ℝ)
  let rQ : Fin (d + 1) → ℝ := fun i => Real.sqrt (q i)
  have hrQ_pos : ∀ i, 0 < rQ i := fun i => Real.sqrt_pos.mpr (hq_pos i)
  have hrQ_sq : ∀ i, (rQ i) ^ 2 = q i := fun i => Real.sq_sqrt (le_of_lt (hq_pos i))
  let s : Fin (d + 1) → ℝ := fun i => (rQ i)⁻¹
  have hs_pos : ∀ i, 0 < s i := fun i => inv_pos.mpr (hrQ_pos i)
  have hs_sq : ∀ i, (s i) ^ 2 = (q i)⁻¹ := fun i => by
    dsimp only [s]; rw [inv_pow, hrQ_sq i]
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
  -- Step 1: Unimodular extension `W` with column `0` equal to `vZ`, row-scaled by `s = Q^{-1/2}`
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
    rw [hW0, abs_zero] at hW_det
    omega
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
        funext i
        dsimp only [WR, vS, vR]
        rw [Matrix.diagonal_mul]
        change s i * (W i ⟨0, Nat.succ_pos d⟩ : ℝ) = s i * (v i : ℝ)
        rw [hW_col0 i]; simp [vZ]
      have hcolS_eq : ∀ j : Fin d, (fun i => WR i j.succ) = zS j := fun j => by
        funext i
        dsimp only [WR, zS, zR]
        rw [Matrix.diagonal_mul]
        rfl
      simp only [cfull, Fin.cons_zero, Fin.cons_succ]
      rw [hcol0_eq]
      have hsumS : (∑ j : Fin d, c j • (fun i => WR i j.succ)) = ∑ j : Fin d, c j • zS j :=
        Finset.sum_congr rfl fun j _ => by rw [hcolS_eq j]
      rw [hsumS]
      have h1 : (∑ j : Fin d, c j • e j) = (∑ j : Fin d, c j • zS j) + c0 • vS := by
        dsimp only [e, projVS, c0]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul, neg_smul]
        abel
      rw [add_comm (c0 • vS), ← h1]
      exact hc
    intro j
    simpa [cfull] using Fintype.linearIndependent_iff.mp hWR_col_li cfull hlin j.succ
  -- Step 2: KZ basis `T ∈ GL_d(ℤ)` for the `Q^{-1/2}`-scaled projected lattice `e`
  obtain ⟨T, hT_det, hT_kz⟩ := exists_kz_basis e he_li
  let b : Fin d → Fin (d + 1) → ℝ := fun j => ∑ k : Fin d, (T k j : ℝ) • e k
  have hb_li : LinearIndependent ℝ b := linearIndependent_mul_unimodular he_li hT_det
  -- Step 3: Lift `T` to unimodular `Zmat = W * diag(1, T)` and row-scaled `M = diag(s) * Zmat`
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
    funext i
    dsimp only [Zcol, Zmat]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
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
  have hZcolS0 : ZcolS 0 = vS := by
    funext i; dsimp only [ZcolS, vS]; rw [hZcol0]
  have hZcol_succ : ∀ j : Fin d, Zcol j.succ = ∑ k : Fin d, (T k j : ℝ) • zR k := by
    intro j
    funext i
    dsimp only [Zcol, Zmat]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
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
    simp only [h0j, mul_zero, zero_add, hkj, Int.cast_sum, Int.cast_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, zR]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hZcolS_succ : ∀ j : Fin d, ZcolS j.succ = ∑ k : Fin d, (T k j : ℝ) • zS k := by
    intro j
    funext i
    dsimp only [ZcolS, zS]
    rw [hZcol_succ j]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hZ_decomp : ∀ j : Fin d, ∃ α : ℝ, ZcolS j.succ = b j + α • ZcolS 0 := by
    intro j
    refine ⟨∑ k : Fin d, (T k j : ℝ) * (dotVec (zS k) vS / normSq vS), ?_⟩
    rw [hZcolS_succ j, hZcolS0]
    dsimp only [b, e, projVS]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul]
    abel
  have hb_orth0 : ∀ j : Fin d, dotVec (b j) (ZcolS 0) = 0 := by
    intro j
    rw [hZcolS0]
    dsimp only [b, e]
    rw [dotVec_sum_left]
    exact Finset.sum_eq_zero fun k _ => by rw [dotVec_smul_left, hprojVS_orth _, mul_zero]
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal s * Zmat.map Int.cast
  have hM_col : (fun j i => M i j) = ZcolS := by
    funext j i
    dsimp only [M, ZcolS, Zcol]
    rw [Matrix.diagonal_mul]
    rfl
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
    intro h0
    rw [h0, zero_pow (by norm_num)] at hM_det_sq
    have hpos : 0 < ∏ i : Fin (d + 1), (q i)⁻¹ :=
      Finset.prod_pos fun i _ => inv_pos.mpr (hq_pos i)
    linarith
  -- Step 4: Exact covolume identity `(∏ q_i) * (∑ v_i² / q_i) * ∏ t_j = 1`
  let t : Fin d → ℝ := fun j => normSq (gramSchmidt b j)
  have ht_pos : ∀ j : Fin d, 0 < t j := gramSchmidt_normSq_pos hb_li
  have hgs_Z_succ := gramSchmidt_cons_orthog hZcolS_li b hZ_decomp hb_orth0
  have hdet_id : (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
      (∏ j : Fin d, t j) = 1 := by
    have h1 : (M.det) ^ 2 = ∏ j : Fin (d + 1), normSq (gramSchmidt ZcolS j) := by
      have h := gramSchmidt_det_sq M (by rw [hM_col]; exact hZcolS_li)
      simpa [hM_col] using h
    rw [hM_det_sq] at h1
    have h2 : (∏ j : Fin (d + 1), normSq (gramSchmidt ZcolS j)) =
        (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * ∏ j : Fin d, t j := by
      rw [Fin.prod_univ_succ, gramSchmidt_zero, hZcolS0, hvS_norm_eq]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by rw [hgs_Z_succ j]
    have hprod_inv : (∏ i : Fin (d + 1), q i) * (∏ i : Fin (d + 1), (q i)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (ne_of_gt (hq_pos i))
    calc (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
          (∏ j : Fin d, t j)
        = (∏ i : Fin (d + 1), q i) *
          ((∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) * (∏ j : Fin d, t j)) := by ring
      _ = (∏ i : Fin (d + 1), q i) * (∏ i : Fin (d + 1), (q i)⁻¹) := by rw [← h2, ← h1]
      _ = 1 := hprod_inv
  -- Step 5: Prefix sum inequalities `flagB (d + 1) (r + 1) < ∑_{j ≤ r} t j`
  have hpref_strict : ∀ r : Fin d,
      prefSum (fun j : Fin d => (flagCRho6 (d + 1) j.1 : ℝ)) r.1 < prefSum t r.1 := by
    have hP : ∀ n : ℕ, ∀ r : Fin d, r.1 = n →
        prefSum (fun j : Fin d => (flagCRho6 (d + 1) j.1 : ℝ)) r.1 <
          prefSum t r.1 :=
      fun n => Nat.strongRecOn n fun n ih r hrn => by
        subst hrn
        have ih_pref : ∀ r' : Fin d, r'.1 < r.1 →
            prefSum (fun j : Fin d => (flagCRho6 (d + 1) j.1 : ℝ)) r'.1 <
              prefSum t r'.1 :=
          fun r' hlt => ih r'.1 hlt r' rfl
        have hpref_c : prefSum (fun j : Fin d => (flagCRho6 (d + 1) j.1 : ℝ)) r.1 =
            (flagBRho6 (d + 1) (r.1 + 1) : ℝ) := by
          have h := prefSum_flagCRho6 (d + 1) ⟨r.1, by omega⟩
          simpa using h
        rw [hpref_c]
        let qdim : ℕ := r.1 + 2
        have hq_le : qdim ≤ d + 1 := by omega
        let colQ : Fin qdim → Fin (d + 1) → ℚ := fun m i => (Zmat i ⟨m.1, by omega⟩ : ℚ)
        let MQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := Zmat.map Int.cast
        have hMQ_det_ne : MQ.det ≠ 0 := by
          have hmap : MQ.det = (Zmat.det : ℚ) := ((Int.castRingHom ℚ).map_det Zmat).symm
          rw [hmap]
          intro h0
          have hZ0 : Zmat.det = 0 := Int.cast_eq_zero.mp h0
          rw [hZ0, abs_zero] at hZmat_det
          omega
        have hcolQ_li : LinearIndependent ℚ colQ := by
          have hfull := Matrix.linearIndependent_cols_of_det_ne_zero hMQ_det_ne
          let emb : Fin qdim ↪ Fin (d + 1) := ⟨fun m => ⟨m.1, by omega⟩, fun a b h =>
            Fin.ext (by simpa using congrArg Fin.val h)⟩
          exact hfull.comp emb emb.injective
        let Vr : Submodule ℚ (Fin (d + 1) → ℚ) := Submodule.span ℚ (Set.range colQ)
        have hVr_dim : Module.finrank ℚ Vr = qdim := by
          rw [finrank_span_eq_card hcolQ_li, Fintype.card_fin]
        have hVr_novan : ∀ i : Fin (d + 1), ∃ y ∈ Vr, y i ≠ 0 := by
          intro i
          refine ⟨colQ 0, Submodule.subset_span ⟨0, rfl⟩, ?_⟩
          have h0 : colQ 0 i = (v i : ℚ) := by
            have hZ0 := congrFun hZcol0 i
            dsimp only [Zcol, vR] at hZ0
            have hZ0Z : Zmat i 0 = (v i : ℤ) := by exact_mod_cast hZ0
            dsimp only [colQ]
            change (Zmat i 0 : ℚ) = (v i : ℚ)
            rw [hZ0Z]; simp
          rw [h0]
          exact Nat.cast_ne_zero.mpr (ne_of_gt (hv_pos i))
        have hprev_r : ∀ m ≤ (d + 1) + 1 - qdim, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
          intro m hm
          exact hprev m (by omega)
        obtain ⟨k, c, yQ, hyQ_mem, hyQ_dist⟩ :=
          exists_separated_on_rational_subspace (by omega) hq_le hprev_r Vr hVr_dim hVr_novan
        have hrep : ∀ j : Fin k, ∃ coeff : Fin qdim → ℚ, yQ j = ∑ m : Fin qdim, coeff m • colQ m := by
          intro j
          have hmem := hyQ_mem j
          rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
          obtain ⟨f, hf⟩ := hmem
          refine ⟨fun m => f m, ?_⟩
          rw [← hf]
          exact Finsupp.sum_fintype f (fun m a => a • colQ m) (fun m => zero_smul ℚ (colQ m))
        let coeffQ : Fin k → Fin qdim → ℚ := fun j => Classical.choose (hrep j)
        have hcoeffQ_eq : ∀ j : Fin k, yQ j = ∑ m : Fin qdim, coeffQ j m • colQ m :=
          fun j => Classical.choose_spec (hrep j)
        let a : Fin qdim → ℝ := fun m => ∑ j : Fin k, c j * (coeffQ j m : ℝ)
        have hs_eq : ∀ i : Fin (d + 1),
            (∑ j : Fin k, c j * (yQ j i : ℝ)) =
            a 0 * vR i + ∑ l : Fin (r.1 + 1), a l.succ * Zcol ⟨l.1 + 1, by omega⟩ i := by
          intro i
          have h1 : (∑ j : Fin k, c j * (yQ j i : ℝ)) =
              ∑ m : Fin qdim, a m * (colQ m i : ℝ) := by
            have hterm : ∀ j : Fin k, c j * (yQ j i : ℝ) =
                ∑ m : Fin qdim, (c j * (coeffQ j m : ℝ)) * (colQ m i : ℝ) := by
              intro j
              rw [hcoeffQ_eq j]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
            simp_rw [hterm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
          rw [h1]
          change (∑ m : Fin ((r.1 + 1) + 1), a m * (colQ m i : ℝ)) = _
          rw [Fin.sum_univ_succ]
          have hcol0 : (colQ 0 i : ℝ) = vR i := by
            have h0 : Zcol 0 i = vR i := congrFun hZcol0 i
            simpa [colQ, Zcol] using h0
          rw [hcol0]
          congr 1
        -- Babai round the `r + 1` coefficients `a l.succ` against the scaled KZ basis `b`
        obtain ⟨kZ, θ, hθ_le, hbabai⟩ :=
          babai_round b (r.1 + 1) (by omega) (fun l : Fin (r.1 + 1) => a l.succ)
        let evecS : Fin (d + 1) → ℝ :=
          ∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) • b ⟨l.1, by omega⟩
        have hevecS_norm : normSq evecS ≤ (1 / 4) * prefSum t r.1 := by
          have hevec_gs : evecS = ∑ l : Fin (r.1 + 1), θ l • gramSchmidt b ⟨l.1, by omega⟩ := hbabai
          rw [hevec_gs, normSq_sum_orthog]
          · have h1 : (∑ l : Fin (r.1 + 1), normSq (θ l • gramSchmidt b ⟨l.1, by omega⟩)) ≤
                ∑ l : Fin (r.1 + 1), (1 / 4) * t ⟨l.1, by omega⟩ := by
              refine Finset.sum_le_sum fun l _ => ?_
              rw [normSq_smul]
              have hsq : (θ l) ^ 2 ≤ 1 / 4 := by
                have h := sq_le_sq' (by linarith [abs_nonneg (θ l), hθ_le l]) (hθ_le l)
                rw [sq_abs] at h; linarith
              exact mul_le_mul_of_nonneg_right hsq (normSq_nonneg _)
            rw [← Finset.mul_sum] at h1
            have hpref_t : ∑ l : Fin (r.1 + 1), t ⟨l.1, by omega⟩ = prefSum t r.1 := by
              unfold prefSum
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun (l : Fin (r.1 + 1)) _ => (⟨l.1, by omega⟩ : Fin d))
                (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
                (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
            rwa [hpref_t] at h1
          · intro i _ j _ hij
            rw [dotVec_smul_left, dotVec_smul_right, gramSchmidt_orthog hb_li (by
              intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h)), mul_zero, mul_zero]
        -- Unscale `evec i = √(q i) * evecS i` and shift along `vR` using Cauchy–Schwarz inclusion
        let evec : Fin (d + 1) → ℝ := fun i => rQ i * evecS i
        have hevec_wsq : (∑ i : Fin (d + 1), (evec i) ^ 2 / q i) = normSq evecS := by
          unfold normSq dotVec
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [evec]
          rw [mul_pow, hrQ_sq i, mul_div_cancel_left₀ _ (ne_of_gt (hq_pos i)), sq]
        obtain ⟨cshift, hcshift⟩ := exists_shift_abs_le_of_weighted_normSq (Nat.succ_pos d)
          (v := vR) (q := q) (e := evec) (fun i => Nat.cast_pos.mpr (hv_pos i)) hq_pos hpw
        let α : Fin d → ℝ := fun l => Classical.choose (hZ_decomp l)
        have hα_eq : ∀ l : Fin d, ZcolS l.succ = b l + α l • vS := fun l => by
          rw [← hZcolS0]; exact Classical.choose_spec (hZ_decomp l)
        have hZ_unscaled : ∀ l : Fin d, ∀ i : Fin (d + 1),
            Zcol l.succ i = rQ i * b l i + α l * vR i := by
          intro l i
          have h1 := congrFun (hα_eq l) i
          dsimp only [ZcolS, vS, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
          have h2 := congrArg (fun x => rQ i * x) h1
          have hL : rQ i * (s i * Zcol l.succ i) = Zcol l.succ i := by
            rw [← mul_assoc, hrQ_mul_s i, one_mul]
          have hR : rQ i * (b l i + α l * (s i * vR i)) = rQ i * b l i + α l * vR i := by
            calc rQ i * (b l i + α l * (s i * vR i))
                = rQ i * b l i + α l * ((rQ i * s i) * vR i) := by ring
              _ = rQ i * b l i + α l * vR i := by rw [hrQ_mul_s i, one_mul]
          linarith
        let τ₀ : ℝ := a 0 + ∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) * α ⟨l.1, by omega⟩
        let τ : ℝ := τ₀ - cshift
        let mZ : Fin (d + 1) → ℤ := fun i =>
          ∑ l : Fin (r.1 + 1), kZ l * Zmat i ⟨l.1 + 1, by omega⟩
        have hsplit_s : ∀ i : Fin (d + 1),
            (∑ j : Fin k, c j * (yQ j i : ℝ)) =
            (mZ i : ℝ) + ((v i : ℝ) * τ + (evec i + cshift * vR i)) := by
          intro i
          rw [hs_eq i]
          have hmZ_cast : (mZ i : ℝ) = ∑ l : Fin (r.1 + 1), (kZ l : ℝ) * Zcol ⟨l.1 + 1, by omega⟩ i := by
            dsimp only [mZ, Zcol]
            push_cast
            rfl
          have hdiff_sum : (∑ l : Fin (r.1 + 1), a l.succ * Zcol ⟨l.1 + 1, by omega⟩ i) -
              (mZ i : ℝ) =
              evec i + (∑ l : Fin (r.1 + 1), (a l.succ - (kZ l : ℝ)) * α ⟨l.1, by omega⟩) * vR i := by
            rw [hmZ_cast, ← Finset.sum_sub_distrib, Finset.sum_mul]
            dsimp only [evec, evecS]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hZl : Zcol ⟨l.1 + 1, by omega⟩ i =
                rQ i * b ⟨l.1, by omega⟩ i + α ⟨l.1, by omega⟩ * vR i := by
              simpa [Fin.succ] using hZ_unscaled ⟨l.1, by omega⟩ i
            rw [hZl]
            ring
          dsimp only [τ, τ₀, vR] at hdiff_sum ⊢
          linarith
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
            ((r.1 + 1 : ℕ) : ℝ) /
              ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))) := by
          have hsub_nat : (d + 1) + 2 - qdim = (d + 1 + 1) - (r.1 + 1) := by dsimp only [qdim]; omega
          rw [hsub_nat]
          have hcast_sub : (((d + 1 + 1) - (r.1 + 1) : ℕ) : ℝ) =
              (((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]
            push_cast
            ring
          rw [hcast_sub]
          have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + 1 := by positivity
          have hd2_pos : (0 : ℝ) < (((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ) := by
            have : (r.1 + 1 : ℝ) < (d + 1 : ℝ) + 1 := by exact_mod_cast (show r.1 + 1 < d + 2 by omega)
            push_cast at this ⊢; linarith
          field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos]
          ring
        rw [hlhs_eq] at hgap_sub
        have hgap_pos : (0 : ℝ) < ((r.1 + 1 : ℕ) : ℝ) /
            ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))) := by
          have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) + 1 := by positivity
          have hd2_pos : (0 : ℝ) < (((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ) := by
            have : (r.1 + 1 : ℝ) < (d + 1 : ℝ) + 1 := by exact_mod_cast (show r.1 + 1 < d + 2 by omega)
            push_cast at this ⊢; linarith
          exact div_pos (by positivity) (mul_pos hd1_pos hd2_pos)
        have hshift_le : |evec i₀ + cshift * vR i₀| ≤ Real.sqrt (normSq evecS) := by
          rw [← hevec_wsq]; exact hcshift i₀
        have hgap_lt_sqrt : ((r.1 + 1 : ℕ) : ℝ) /
            ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))) <
            Real.sqrt (normSq evecS) := lt_of_lt_of_le hgap_sub hshift_le
        have hsq_lt : (2 * (((r.1 + 1 : ℕ) : ℝ) /
            ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))))) ^ 2 <
            4 * normSq evecS := by
          have h1 : (2 * (((r.1 + 1 : ℕ) : ℝ) /
              ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))))) ^ 2 <
              (2 * Real.sqrt (normSq evecS)) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (normSq evecS)]
          have h2 : (2 * Real.sqrt (normSq evecS)) ^ 2 = 4 * normSq evecS := by
            rw [mul_pow, Real.sq_sqrt (normSq_nonneg evecS)]; ring
          linarith
        have hB_eq : (flagB (d + 1) (r.1 + 1) : ℝ) =
            (2 * (((r.1 + 1 : ℕ) : ℝ) /
              ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) - ((r.1 + 1 : ℕ) : ℝ))))) ^ 2 := by
          dsimp only [flagB]
          push_cast
          ring
        have hE0 : (0 : ℝ) ≤ prefSum t r.1 := by
          unfold prefSum
          exact Finset.sum_nonneg fun j _ => by
            split_ifs
            · exact le_of_lt (ht_pos j)
            · exact le_rfl
        by_cases hs6 : r.1 + 1 ≤ 6
        · have hEq : (flagBRho6 (d + 1) (r.1 + 1) : ℝ) =
              (flagB (d + 1) (r.1 + 1) : ℝ) := by
            exact_mod_cast (flagBRho6_le_six hs6)
          rw [hEq, hB_eq]
          linarith
        · have hs6' : 6 < r.1 + 1 := Nat.not_le.mp hs6
          have hsn : r.1 + 1 < (d + 1) + 1 := by omega
          have hd12 : d + 1 = 12 := h12
          by_cases hsmall :
              Real.sqrt (normSq evecS) ≤
                (4 / 5 : ℝ) * (1 / 2) * Real.sqrt (prefSum t r.1)
          · exact flagBRho6_lt_of_gap_lt_rho80 hs6' hsn hE0
              (Real.sqrt_nonneg _) hsmall hgap_lt_sqrt
          · by_cases hwit :
                |evec i₀ + cshift * vR i₀| ≤
                  (4 / 5 : ℝ) * (1 / 2) * Real.sqrt (prefSum t r.1)
            · exact flagBRho6_lt_of_gap_lt_rho80 hs6' hsn hE0
                (abs_nonneg _) hwit hgap_sub
            · have hd11 : d = 11 := by omega
              have hterm : ∀ i : Fin (d + 1), (evec i) ^ 2 / q i = evecS i ^ 2 :=
                fun i => by
                  dsimp [evec]
                  rw [mul_pow, hrQ_sq i, mul_div_cancel_left₀ _ (ne_of_gt (hq_pos i))]
              have hmass_of : ∀ i j : Fin (d + 1),
                  (evec i) ^ 2 / q i + (evec j) ^ 2 / q j =
                    evecS i ^ 2 + evecS j ^ 2 := fun i j => by
                rw [hterm i, hterm j]
              have hgs_orth_vS : ∀ j : Fin d, dotVec (gramSchmidt b j) vS = 0 := by
                intro j
                obtain ⟨μ, _, _, hgs⟩ := gramSchmidt_mem_span b j
                rw [hgs, ← hZcolS0, dotVec_sum_left]
                exact Finset.sum_eq_zero fun k _ => by
                  rw [dotVec_smul_left, hb_orth0 k, mul_zero]
              have horthS : dotVec evecS vS = 0 := by
                dsimp only [evecS]
                rw [← hZcolS0, dotVec_sum_left]
                exact Finset.sum_eq_zero fun l _ => by
                  rw [dotVec_smul_left, hb_orth0 ⟨l.1, by omega⟩, mul_zero]
              have hpair_cs : ∀ i j : Fin (d + 1),
                  |vR i * evec j - vR j * evec i| ≤
                    (vR i + vR j) *
                      Real.sqrt (evecS i ^ 2 + evecS j ^ 2) := fun i j => by
                have h := pair_form_le_two_coord (n := d + 1) (Nat.succ_pos d)
                  (v := vR) (q := q) (e := evec)
                  (fun i => Nat.cast_pos.mpr (hv_pos i)) hq_pos hpw i j
                simpa [hmass_of i j] using h
              by_cases hspread :
                  ∀ i j : Fin (d + 1),
                    evecS i ^ 2 + evecS j ^ 2 ≤
                      (4 / 25 : ℝ) * prefSum t r.1
              · have hεcap : 0 ≤ (4 / 5 : ℝ) * (1 / 2) * Real.sqrt (prefSum t r.1) :=
                  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
                have hpair : ∀ i j : Fin (d + 1),
                    |vR i * evec j - vR j * evec i| ≤
                      (4 / 5 : ℝ) * (1 / 2) * Real.sqrt (prefSum t r.1) *
                        (vR i + vR j) := by
                  intro i j
                  have hcs := hpair_cs i j
                  have h2 := hspread i j
                  have hvij : 0 ≤ vR i + vR j :=
                    add_nonneg (le_of_lt (Nat.cast_pos.mpr (hv_pos i)))
                      (le_of_lt (Nat.cast_pos.mpr (hv_pos j)))
                  have hsqrt := sqrt_two_coord_le_rho80 (a := evecS i) (b := evecS j) hE0 h2
                  have hmul := mul_le_mul_of_nonneg_left hsqrt hvij
                  have hcomm : (vR i + vR j) *
                      ((4 / 5 : ℝ) * (1 / 2) * Real.sqrt (prefSum t r.1)) =
                        (4 / 5 : ℝ) * (1 / 2) * Real.sqrt (prefSum t r.1) *
                          (vR i + vR j) := by ring
                  exact le_trans hcs (le_trans hmul (le_of_eq hcomm))
                obtain ⟨cHelly, hHelly⟩ :=
                  exists_shift_of_pairwise (Nat.succ_pos d)
                    (fun i => Nat.cast_pos.mpr (hv_pos i)) hεcap hpair
                let τ' : ℝ := τ₀ - cHelly
                have hsplit' : ∀ i : Fin (d + 1),
                    (∑ j : Fin k, c j * (yQ j i : ℝ)) =
                    (mZ i : ℝ) +
                      ((v i : ℝ) * τ' + (evec i + cHelly * vR i)) := by
                  intro i
                  have h := hsplit_s i
                  dsimp [τ, τ', vR] at h ⊢
                  linarith
                obtain ⟨i₁, hi₁_lt⟩ := hce_all τ'
                have hdist' : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) ≤
                    distToInt (∑ j : Fin k, c j * (yQ j i₁ : ℝ)) := hyQ_dist i₁
                rw [hsplit' i₁, distToInt_intCast_add] at hdist'
                have htri' : distToInt ((v i₁ : ℝ) * τ' + (evec i₁ + cHelly * vR i₁)) ≤
                    distToInt ((v i₁ : ℝ) * τ') + |evec i₁ + cHelly * vR i₁| :=
                  le_trans (distToInt_add_le _ _) (add_le_add le_rfl (distToInt_le_abs _))
                have hgap' : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) -
                    (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) <
                      |evec i₁ + cHelly * vR i₁| := by linarith
                rw [hlhs_eq] at hgap'
                have hshift' : |evec i₁ + cHelly * vR i₁| ≤
                    (4 / 5 : ℝ) * (1 / 2) * Real.sqrt (prefSum t r.1) :=
                  hHelly i₁
                have hgap_rho : ((r.1 + 1 : ℕ) : ℝ) /
                    ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) -
                      ((r.1 + 1 : ℕ) : ℝ))) <
                    (4 / 5 : ℝ) * (1 / 2) * Real.sqrt (prefSum t r.1) :=
                  lt_of_lt_of_le hgap' hshift'
                exact flagBRho6_lt_of_gap_lt_rho80 hs6' hsn hE0 hεcap le_rfl hgap_rho
              · -- Concentrated leftover: 2-coord CS on light pairs; on heavy
                -- pairs the leftover is α-aligned (`eS · vS = 0`), so the
                -- Helly wedge is the β-mass, which still fits the ρ-cap.
                have hnn_t_top : ∀ k : Fin d, 0 ≤ t k :=
                  fun k => le_of_lt (ht_pos k)
                have hr0_top : 0 < r.1 := by
                  have : 6 < r.1 + 1 := hs6'
                  omega
                by_cases hs7tr :
                    r.1 + 1 = 7 ∧
                      (flagB 12 7 : ℝ) < t ⟨r.1, r.isLt⟩
                · obtain ⟨hs7e, htrB⟩ := hs7tr
                  have hsplitE :
                      prefSum t r.1 =
                        prefSum t (r.1 - 1) +
                          t ⟨r.1, r.isLt⟩ := by
                    have hrlt : r.1 - 1 + 1 < d := by omega
                    simpa [Nat.sub_add_cancel hr0_top] using
                      (prefSum_succ t (r := r.1 - 1) hrlt)
                  let rprev : Fin d := ⟨r.1 - 1, by omega⟩
                  have hrprev : rprev.1 < r.1 :=
                    Nat.sub_lt hr0_top Nat.one_pos
                  have hE' := ih_pref rprev hrprev
                  have hE6 : (flagB 12 6 : ℝ) <
                      prefSum t (r.1 - 1) := by
                    have h6 : flagBRho6 12 6 = flagB 12 6 :=
                      flagBRho6_le_six (by omega)
                    have hpc :
                        prefSum (fun j : Fin d =>
                            (flagCRho6 (d + 1) j.1 : ℝ)) (r.1 - 1) =
                          (flagBRho6 (d + 1) (r.1 - 1 + 1) : ℝ) := by
                      have h := prefSum_flagCRho6 (d + 1)
                        ⟨r.1 - 1, by omega⟩
                      simpa using h
                    have hrp : r.1 - 1 + 1 = r.1 :=
                      Nat.sub_add_cancel hr0_top
                    have hr6 : r.1 = 6 := by omega
                    have hE'' := hE'
                    rw [(rfl : rprev.1 = r.1 - 1), hpc, hrp, hd12, hr6, h6]
                      at hE''
                    exact hE''
                  have hE7 := flagBRho6_lt_of_last_only_s7
                    (E := prefSum t r.1)
                    (E' := prefSum t (r.1 - 1))
                    (tr := t ⟨r.1, r.isLt⟩)
                    (by
                      unfold prefSum
                      exact Finset.sum_nonneg fun j _ => by
                        split_ifs
                        · exact hnn_t_top j
                        · exact le_rfl)
                    (hnn_t_top ⟨r.1, r.isLt⟩) hsplitE hE6 htrB
                  rw [← hs7e, ← hd12] at hE7
                  exact hE7
                by_cases htr_big :
                    8 ≤ r.1 + 1 ∧
                      (16 / 25 : ℝ) * prefSum t r.1 <
                        t ⟨r.1, r.isLt⟩
                · obtain ⟨hs8e, htr_gt⟩ := htr_big
                  have hsplitE :
                      prefSum t r.1 =
                        prefSum t (r.1 - 1) +
                          t ⟨r.1, r.isLt⟩ := by
                    have hrlt : r.1 - 1 + 1 < d := by omega
                    simpa [Nat.sub_add_cancel hr0_top] using
                      (prefSum_succ t (r := r.1 - 1) hrlt)
                  let rprev : Fin d := ⟨r.1 - 1, by omega⟩
                  have hrprev : rprev.1 < r.1 :=
                    Nat.sub_lt hr0_top Nat.one_pos
                  have hE' := ih_pref rprev hrprev
                  have hE'_flag :
                      (flagBRho6 (d + 1) r.1 : ℝ) <
                        prefSum t (r.1 - 1) := by
                    have hpc :
                        prefSum (fun j : Fin d =>
                            (flagCRho6 (d + 1) j.1 : ℝ)) (r.1 - 1) =
                          (flagBRho6 (d + 1) (r.1 - 1 + 1) : ℝ) := by
                      have h := prefSum_flagCRho6 (d + 1)
                        ⟨r.1 - 1, by omega⟩
                      simpa using h
                    have hrp : r.1 - 1 + 1 = r.1 :=
                      Nat.sub_add_cancel hr0_top
                    have hE'' := hE'
                    rw [(rfl : rprev.1 = r.1 - 1), hpc, hrp] at hE''
                    exact hE''
                  have hEgt :=
                    flagBRho6_lt_of_last_only_prev
                      (s := r.1 + 1) hs8e (by omega)
                      (E := prefSum t r.1)
                      (E' := prefSum t (r.1 - 1))
                      (tr := t ⟨r.1, r.isLt⟩)
                      (by
                        unfold prefSum
                        exact Finset.sum_nonneg fun j _ => by
                          split_ifs
                          · exact hnn_t_top j
                          · exact le_rfl)
                      (hnn_t_top ⟨r.1, r.isLt⟩) hsplitE
                      (by
                        have h := hE'_flag
                        rw [hd12] at h
                        exact h) htr_gt
                  rw [← hd12] at hEgt
                  exact hEgt
                · by_cases hlast_energy :
                    (∀ l : Fin (r.1 + 1), l.1 < r.1 → θ l = 0) ∧
                      ∃ i j : Fin (d + 1), i ≠ j ∧
                        (4 / 25 : ℝ) * prefSum t r.1 <
                          evecS i ^ 2 + evecS j ^ 2
                  · obtain ⟨hforall, hex⟩ := hlast_energy
                    obtain ⟨ic, jc, hpairc⟩ := hex
                    obtain ⟨hicj, h2gtc⟩ := hpairc
                    let hlast : Fin (r.1 + 1) :=
                      ⟨r.1, Nat.lt_succ_self r.1⟩
                    have hgs : evecS =
                        ∑ l : Fin (r.1 + 1),
                          θ l • gramSchmidt b ⟨l.1, by omega⟩ := hbabai
                    have hParseval : normSq evecS =
                        ∑ l : Fin (r.1 + 1), (θ l) ^ 2 *
                          t ⟨l.1, by omega⟩ := by
                      rw [hgs, normSq_sum_orthog]
                      · refine Finset.sum_congr rfl fun l _ => ?_
                        rw [normSq_smul]
                      · intro i _ j _ hij'
                        rw [dotVec_smul_left, dotVec_smul_right,
                          gramSchmidt_orthog hb_li (by
                            intro h
                            apply hij'
                            exact Fin.ext (by
                              simpa using congrArg Fin.val h)),
                          mul_zero, mul_zero]
                    have hθsq : (θ hlast) ^ 2 ≤ (1 / 4 : ℝ) := by
                      have h := abs_le.mp (hθ_le hlast)
                      nlinarith [sq_le_sq' h.1 h.2]
                    have honly :
                        ∑ l : Fin (r.1 + 1), (θ l) ^ 2 *
                            t ⟨l.1, by omega⟩ =
                          (θ hlast) ^ 2 * t ⟨r.1, r.isLt⟩ := by
                      rw [Finset.sum_eq_single hlast]
                      · intro l _ hne
                        have hlne : l.1 ≠ r.1 := by
                          intro h
                          apply hne
                          exact Fin.ext h
                        have hlt : l.1 < r.1 :=
                          Nat.lt_of_le_of_ne
                            (Nat.le_of_lt_succ l.isLt) hlne
                        simp [hforall l hlt]
                      · intro hnu
                        exact absurd (mem_univ hlast) hnu
                    have hS_last : normSq evecS =
                        (θ hlast) ^ 2 * t ⟨r.1, r.isLt⟩ := by
                      rw [hParseval, honly]
                    have hS_le : normSq evecS ≤
                        (1 / 4 : ℝ) * t ⟨r.1, r.isLt⟩ := by
                      rw [hS_last]
                      exact mul_le_mul_of_nonneg_right hθsq
                        (hnn_t_top ⟨r.1, r.isLt⟩)
                    have htwoC_le_S :
                        evecS ic ^ 2 + evecS jc ^ 2 ≤ normSq evecS :=
                      two_coord_sq_le_normSq evecS hicj
                    have hS := hevecS_norm
                    have htr_gt : (16 / 25 : ℝ) * prefSum t r.1 <
                        t ⟨r.1, r.isLt⟩ := by
                      nlinarith [hS_le, h2gtc, htwoC_le_S, hS]
                    have hsplitE :
                        prefSum t r.1 =
                          prefSum t (r.1 - 1) +
                            t ⟨r.1, r.isLt⟩ := by
                      have hrlt : r.1 - 1 + 1 < d := by omega
                      simpa [Nat.sub_add_cancel hr0_top] using
                        (prefSum_succ t (r := r.1 - 1) hrlt)
                    let rprev : Fin d := ⟨r.1 - 1, by omega⟩
                    have hrprev : rprev.1 < r.1 :=
                      Nat.sub_lt hr0_top Nat.one_pos
                    have hE' := ih_pref rprev hrprev
                    have hE'_flag :
                        (flagBRho6 (d + 1) r.1 : ℝ) <
                          prefSum t (r.1 - 1) := by
                      have hpc :
                          prefSum (fun j : Fin d =>
                              (flagCRho6 (d + 1) j.1 : ℝ)) (r.1 - 1) =
                            (flagBRho6 (d + 1) (r.1 - 1 + 1) : ℝ) := by
                        have h := prefSum_flagCRho6 (d + 1)
                          ⟨r.1 - 1, by omega⟩
                        simpa using h
                      have hrp : r.1 - 1 + 1 = r.1 :=
                        Nat.sub_add_cancel hr0_top
                      have hrpv : rprev.1 = r.1 - 1 := rfl
                      have hE'' := hE'
                      rw [hrpv] at hE''
                      rw [hpc, hrp] at hE''
                      exact hE''
                    by_cases hs8 : 8 ≤ r.1 + 1
                    · have hEgt :=
                        flagBRho6_lt_of_last_only_prev
                          (s := r.1 + 1) hs8 (by omega)
                          (E := prefSum t r.1)
                          (E' := prefSum t (r.1 - 1))
                          (tr := t ⟨r.1, r.isLt⟩)
                          (by
                            unfold prefSum
                            exact Finset.sum_nonneg fun j _ => by
                              split_ifs
                              · exact hnn_t_top j
                              · exact le_rfl)
                          (hnn_t_top ⟨r.1, r.isLt⟩) hsplitE
                          (by
                            have h := hE'_flag
                            rw [hd12] at h
                            exact h) htr_gt
                      have hEgt' := hEgt
                      rw [← hd12] at hEgt'
                      exact hEgt'
                    · have htr_flag : (flagB (d + 1) (r.1 + 1) : ℝ) <
                          t ⟨r.1, r.isLt⟩ := by
                        have h4S : (flagB (d + 1) (r.1 + 1) : ℝ) <
                            4 * normSq evecS := by
                          rw [hB_eq]; exact hsq_lt
                        nlinarith [h4S, hS_le]
                      have hE6 : (flagB 12 6 : ℝ) <
                          prefSum t (r.1 - 1) := by
                        have : r.1 = 6 := by omega
                        have h6 : flagBRho6 12 6 = flagB 12 6 :=
                          flagBRho6_le_six (by omega)
                        simpa [this, hd12, h6] using hE'_flag
                      have hs7eq : r.1 + 1 = 7 := by omega
                      have htr_flag12 : (flagB 12 7 : ℝ) <
                          t ⟨r.1, r.isLt⟩ := by
                        simpa [hd12, hs7eq] using htr_flag
                      have hE7 := flagBRho6_lt_of_last_only_s7
                        (E := prefSum t r.1)
                        (E' := prefSum t (r.1 - 1))
                        (tr := t ⟨r.1, r.isLt⟩)
                        (by
                          unfold prefSum
                          exact Finset.sum_nonneg fun j _ => by
                            split_ifs
                            · exact hnn_t_top j
                            · exact le_rfl)
                        (hnn_t_top ⟨r.1, r.isLt⟩) hsplitE hE6 htr_flag12
                      rw [← hs7eq, ← hd12] at hE7
                      exact hE7
                  ·
                    have hd0 : 0 < d := by omega
                    have hd1 : 1 < d := by omega
                    have hvS : ∀ k : Fin (d + 1), vS k = vR k / rQ k := fun k => by
                      dsimp [vS, s, vR]
                      field_simp [ne_of_gt (hrQ_pos k)]
                    have hvR : ∀ k : Fin (d + 1), 0 < vR k :=
                      fun k => Nat.cast_pos.mpr (hv_pos k)
                    have hεcap : 0 ≤
                        (4 / 5 : ℝ) * (1 / 2) * Real.sqrt (prefSum t r.1) :=
                      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
                    by_cases hαall :
                        ∀ i j : Fin (d + 1),
                          i = j ∨
                            evecS i ^ 2 + evecS j ^ 2 ≤
                                (4 / 25 : ℝ) * prefSum t r.1 ∨
                              (vS i * evecS i + vS j * evecS j) ^ 2 ≥
                                (vS i ^ 2 + vS j ^ 2) *
                                  (evecS i ^ 2 + evecS j ^ 2 -
                                    (4 / 25 : ℝ) * prefSum t r.1)
                    · have hpair : ∀ i j : Fin (d + 1),
                          |vR i * evec j - vR j * evec i| ≤
                            (4 / 5 : ℝ) * (1 / 2) * Real.sqrt (prefSum t r.1) *
                              (vR i + vR j) := by
                        intro i j
                        by_cases hij : i = j
                        · subst hij
                          simp [sub_self, abs_zero]
                          positivity
                        · have hor := Or.resolve_left (hαall i j) hij
                          rcases hor with h2 | hα
                          · simpa [evec] using
                              unscaled_pair_le_rho80_of_spread
                                (Nat.succ_pos d) hvR hq_pos hrQ_pos hrQ_sq hpw
                                hE0 i j h2
                          · simpa [evec] using
                              unscaled_pair_le_rho80_of_alpha_big hvR hq_pos
                                hrQ_pos hrQ_sq hvS hpw hE0 hij hα
                      obtain ⟨cHelly, hHelly⟩ :=
                        exists_shift_of_pairwise (Nat.succ_pos d) hvR hεcap
                          hpair
                      let τ' : ℝ := τ₀ - cHelly
                      have hsplit' : ∀ i : Fin (d + 1),
                          (∑ j : Fin k, c j * (yQ j i : ℝ)) =
                          (mZ i : ℝ) +
                            ((v i : ℝ) * τ' + (evec i + cHelly * vR i)) := by
                        intro i
                        have h := hsplit_s i
                        dsimp [τ, τ', vR] at h ⊢
                        linarith
                      obtain ⟨i₁, _⟩ := hce_all τ'
                      have hdist' : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) ≤
                          distToInt (∑ j : Fin k, c j * (yQ j i₁ : ℝ)) :=
                        hyQ_dist i₁
                      rw [hsplit' i₁, distToInt_intCast_add] at hdist'
                      have htri' : distToInt ((v i₁ : ℝ) * τ' +
                          (evec i₁ + cHelly * vR i₁)) ≤
                          distToInt ((v i₁ : ℝ) * τ') +
                            |evec i₁ + cHelly * vR i₁| :=
                        le_trans (distToInt_add_le _ _)
                          (add_le_add le_rfl (distToInt_le_abs _))
                      have hgap' : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) -
                          (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) <
                            |evec i₁ + cHelly * vR i₁| := by linarith
                      rw [hlhs_eq] at hgap'
                      have hshift' : |evec i₁ + cHelly * vR i₁| ≤
                          (4 / 5 : ℝ) * (1 / 2) * Real.sqrt (prefSum t r.1) :=
                        hHelly i₁
                      have hgap_rho : ((r.1 + 1 : ℕ) : ℝ) /
                          ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) -
                            ((r.1 + 1 : ℕ) : ℝ))) <
                          (4 / 5 : ℝ) * (1 / 2) * Real.sqrt (prefSum t r.1) :=
                        lt_of_lt_of_le hgap' hshift'
                      exact flagBRho6_lt_of_gap_lt_rho80 hs6' hsn hE0 hεcap
                        le_rfl hgap_rho
                    · obtain ⟨ic, hαall⟩ := not_forall.mp hαall
                      obtain ⟨jc, hαall⟩ := not_forall.mp hαall
                      have hicj : ic ≠ jc := fun h => hαall (Or.inl h)
                      have hnot2 :
                          ¬ (evecS ic ^ 2 + evecS jc ^ 2 ≤
                              (4 / 25 : ℝ) * prefSum t r.1) := fun h =>
                        hαall (Or.inr (Or.inl h))
                      have hnotα :
                          ¬ ((vS ic * evecS ic + vS jc * evecS jc) ^ 2 ≥
                              (vS ic ^ 2 + vS jc ^ 2) *
                                (evecS ic ^ 2 + evecS jc ^ 2 -
                                  (4 / 25 : ℝ) * prefSum t r.1)) := fun h =>
                        hαall (Or.inr (Or.inr h))
                      have hr4 : 4 ≤ r.1 + 1 := by omega
                      have hrd : r.1 + 1 ≤ d := by omega
                      have hT_t : ∀ j : Fin d, ∀ hj : j.1 + 1 < d,
                          (3 : ℝ) / 4 * t j ≤ t ⟨j.1 + 1, hj⟩ := by
                        intro j hj
                        simpa [t, b] using hT_kz j hj
                      have hnn_t : ∀ j : Fin d, 0 ≤ t j :=
                        fun j => le_of_lt (ht_pos j)
                      have ht0le :=
                        kz_t0_le_nine_twentyfive hd0 t hT_t hnn_t
                          (r := r) hs6'
                      let bSR := sizeReducePlanes b (r.1 + 1) hr4 hrd
                      let Dcap : ℝ :=
                        rho80Cap (prefSum t r.1)
                      have hDcap_eq : Dcap =
                          (4 / 5 : ℝ) * (1 / 2) * Real.sqrt (prefSum t r.1) :=
                        rfl
                      have hDcap0 : 0 ≤ Dcap := rho80Cap_nonneg hE0
                      let A0 : ℝ :=
                        vS ic * evecS jc - vS jc * evecS ic
                      have h2gt :
                          (4 / 25 : ℝ) * prefSum t r.1 <
                            evecS ic ^ 2 + evecS jc ^ 2 :=
                        lt_of_not_ge hnot2
                      have hcross :=
                        two_dim_cross_dot_sq (vS ic) (vS jc) (evecS ic)
                          (evecS jc)
                      have htwopl_nn :
                          0 ≤ vS ic ^ 2 + vS jc ^ 2 :=
                        add_nonneg (sq_nonneg _) (sq_nonneg _)
                      have hAgt :
                          Dcap * Real.sqrt (vS ic ^ 2 + vS jc ^ 2) < |A0| := by
                        have hαlt := lt_of_not_ge hnotα
                        have hgt :=
                          abs_wedge_gt_rho80_of_not_alpha_big hcross hαlt
                            h2gt hE0 htwopl_nn
                        simpa [A0, Dcap, rho80Cap] using hgt
                      have hg0 : b ⟨0, hd0⟩ = bSR ⟨0, hd0⟩ :=
                        (sizeReducePlanes_zero b hr4 hrd).symm
                      have hhi0 :=
                        step_hhi_of_t0 (b := b) hd0 vS evecS hicj hE0
                          (by simpa [t] using ht0le) rfl
                          (by
                            have : rho80Cap (prefSum t r.1) = Dcap := rfl
                            simpa [this, A0] using hAgt)
                      let u0 : ℝ :=
                        vS ic * bSR ⟨0, hd0⟩ jc -
                          vS jc * bSR ⟨0, hd0⟩ ic
                      have hu0eq : u0 =
                          vS ic * b ⟨0, hd0⟩ jc -
                            vS jc * b ⟨0, hd0⟩ ic := by
                        dsimp [u0]; rw [hg0]
                      rw [← hu0eq] at hhi0
                      have hcapβ : 0 ≤
                          Dcap * Real.sqrt (vS ic ^ 2 + vS jc ^ 2) :=
                        mul_nonneg hDcap0 (Real.sqrt_nonneg _)
                      let u1 : ℝ :=
                        vS ic * bSR ⟨1, hd1⟩ jc -
                          vS jc * bSR ⟨1, hd1⟩ ic
                      have hSR1 :=
                        kz_sr1_normSq_le_nine_twentyfive hb_li hr4 hrd t
                          (fun j => rfl) hT_t hnn_t (s := r) hs6'
                      have hhi1 :=
                        step_hhi_of_normSq_le (b := bSR ⟨1, hd1⟩)
                          (vS := vS) hicj hE0
                          (by simpa [bSR] using hSR1)
                          (by simpa [A0, Dcap] using hAgt)
                      have hr0pos : 0 < r.1 := by omega
                      have h1lt : 1 < r.1 + 1 := Nat.succ_lt_succ hr0pos
                      have hpen : r.1 - 1 < d := by omega
                      have hlast : r.1 < d := by omega
                      let hellyOf : (Fin (d + 1) → ℝ) → ℝ := fun eS =>
                        ((univ : Finset (Fin (d + 1) × Fin (d + 1))).sup'
                          ⟨(⟨0, Nat.succ_pos d⟩, ⟨0, Nat.succ_pos d⟩),
                            mem_univ _⟩
                          (fun p =>
                            |vR p.1 * (rQ p.2 * eS p.2) -
                                vR p.2 * (rQ p.1 * eS p.1)| /
                              (vR p.1 + vR p.2)))
                      let ePlane01 : ℤ → ℤ → Fin (d + 1) → ℝ :=
                        fun n0 n1 i =>
                          evecS i - n0 * bSR ⟨0, hd0⟩ i -
                            n1 * bSR ⟨1, hd1⟩ i
                      let ePlaneLast : ℤ → ℤ → Fin (d + 1) → ℝ :=
                        fun n0 n1 i =>
                          evecS i -
                            n0 * bSR ⟨r.1 - 1, hpen⟩ i -
                            n1 * bSR ⟨r.1, hlast⟩ i
                      let Q01 : ℤ → ℤ → ℝ :=
                        fun n0 n1 => hellyOf (ePlane01 n0 n1)
                      let Qlast : ℤ → ℤ → ℝ :=
                        fun n0 n1 => hellyOf (ePlaneLast n0 n1)
                      obtain ⟨iK0, jK0, hmin01⟩ := exists_kannan2_min Q01
                      obtain ⟨iKL, jKL, hminL⟩ := exists_kannan2_min Qlast
                      by_cases huse01 :
                          Q01 (kannan2Coord iK0) (kannan2Coord jK0) ≤
                            Qlast (kannan2Coord iKL) (kannan2Coord jKL)
                      · let iK := iK0
                        let jK := jK0
                        let δp := kannan2Coord iK
                        let δq := kannan2Coord jK
                        let eS' : Fin (d + 1) → ℝ :=
                          evecS - (δp : ℝ) • bSR ⟨0, hd0⟩ -
                            (δq : ℝ) • bSR ⟨1, hd1⟩
                        let evec' : Fin (d + 1) → ℝ :=
                          fun i => rQ i * eS' i
                        have hpair : ∀ i j : Fin (d + 1),
                            |vR i * evec' j - vR j * evec' i| ≤
                              Dcap * (vR i + vR j) := by
                          intro i j
                          by_cases hij : i = j
                          · subst hij
                            simp [sub_self, abs_zero]
                            exact mul_nonneg hDcap0
                              (add_nonneg (le_of_lt (hvR i))
                                (le_of_lt (hvR i)))
                          · have hwedge :
                                |vS i * eS' j - vS j * eS' i| ≤
                                  Real.sqrt (vS i ^ 2 + vS j ^ 2) *
                                    Dcap := by
                              by_cases hEucl :
                                  Real.sqrt (normSq eS') ≤ Dcap
                              · have hw0 :=
                                  wedge_le_of_norm_le_cap (e := eS')
                                    (vS := vS) hij hDcap0 hEucl
                                simpa [Dcap, rho80Cap, mul_comm] using hw0
                              · by_cases h2 :
                                  eS' i ^ 2 + eS' j ^ 2 ≤
                                    (4 / 25 : ℝ) * prefSum t r.1
                                · have hw0 :=
                                    vs_wedge_le_rho80_of_spread eS' vS
                                      hE0 h2
                                  simpa [Dcap, rho80Cap, mul_comm] using hw0
                                · by_cases hα :
                                      (vS i * eS' i + vS j * eS' j) ^ 2 ≥
                                        (vS i ^ 2 + vS j ^ 2) *
                                          (eS' i ^ 2 + eS' j ^ 2 -
                                            (4 / 25 : ℝ) * prefSum t r.1)
                                  · have hw0 :=
                                      vs_wedge_le_rho80_of_alpha_big eS' vS
                                        hE0 hα
                                    simpa [Dcap, rho80Cap, mul_comm] using hw0
                                  · by_cases hsame :
                                        (i = ic ∧ j = jc) ∨
                                          (i = jc ∧ j = ic)
                                    · have hform :
                                          vS ic * eS' jc -
                                              vS jc * eS' ic =
                                            A0 - (δp : ℝ) * u0 -
                                              (δq : ℝ) * u1 := by
                                        have heS'k : ∀ k,
                                            eS' k =
                                              evecS k -
                                                (δp : ℝ) * bSR ⟨0, hd0⟩ k -
                                                (δq : ℝ) * bSR ⟨1, hd1⟩ k :=
                                          fun k => by
                                            simp [eS', Pi.sub_apply,
                                              Pi.smul_apply, smul_eq_mul]
                                        rw [heS'k ic, heS'k jc]
                                        dsimp [A0, u0, u1]; ring
                                      by_cases hcov :
                                          |A0 - (δp : ℝ) * u0 -
                                              (δq : ℝ) * u1| ≤
                                            Dcap *
                                              Real.sqrt
                                                (vS ic ^ 2 + vS jc ^ 2)
                                      · rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
                                        · rw [hi, hj, hform]
                                          simpa [mul_comm] using hcov
                                        · rw [hi, hj]
                                          rw [abs_sub_comm, hform,
                                            add_comm (vS jc ^ 2)]
                                          simpa [mul_comm] using hcov
                                      · exact abs_wedge_le_norm_mul
                                          (e := eS') (vS := vS) hij
                                    · by_cases h4 :
                                          i ≠ ic ∧ i ≠ jc ∧
                                            j ≠ ic ∧ j ≠ jc
                                      · have hspreadB :
                                            evecS i ^ 2 + evecS j ^ 2 ≤
                                              (4 / 25 : ℝ) * prefSum t r.1 := by
                                          by_contra hgt
                                          exact not_two_disjoint_concentrated
                                            evecS hij hicj
                                            (le_trans
                                              (four_coord_sq_le_normSq evecS
                                                hij hicj h4.1 h4.2.1
                                                h4.2.2.1 h4.2.2.2)
                                              hevecS_norm)
                                            (lt_of_not_ge hgt) h2gt hE0
                                        have heS'k : ∀ k,
                                            eS' k =
                                              evecS k -
                                                (δp : ℝ) * bSR ⟨0, hd0⟩ k -
                                                (δq : ℝ) * bSR ⟨1, hd1⟩ k :=
                                          fun k => by
                                            simp [eS', Pi.sub_apply,
                                              Pi.smul_apply, smul_eq_mul]
                                        have hlin :=
                                          leftover_wedge_sub_plane evecS
                                            (bSR ⟨0, hd0⟩) (bSR ⟨1, hd1⟩) vS
                                            (δp : ℝ) (δq : ℝ) i j
                                        have hmass :=
                                          disjoint_pair_twoC_lt evecS hij
                                            hicj h4.1 h4.2.1 h4.2.2.1
                                            h4.2.2.2
                                            (le_trans
                                              (four_coord_sq_le_normSq evecS
                                                hij hicj h4.1 h4.2.1
                                                h4.2.2.1 h4.2.2.2)
                                              hevecS_norm)
                                            h2gt hE0
                                        by_cases hsh :
                                            |(δp : ℝ) *
                                                  (vS i * bSR ⟨0, hd0⟩ j -
                                                    vS j * bSR ⟨0, hd0⟩ i) +
                                                (δq : ℝ) *
                                                  (vS i * bSR ⟨1, hd1⟩ j -
                                                    vS j *
                                                      bSR ⟨1, hd1⟩ i)| ≤
                                              (1 / 10 : ℝ) *
                                                Real.sqrt (prefSum t r.1) *
                                                  Real.sqrt
                                                    (vS i ^ 2 + vS j ^ 2)
                                        · rw [heS'k i, heS'k j]
                                          have hle :=
                                            unscaled_wedge_le_rho80_of_shift_slack
                                              evecS (bSR ⟨0, hd0⟩)
                                              (bSR ⟨1, hd1⟩) vS hE0 hmass
                                              hsh
                                          simpa [Dcap, rho80Cap, mul_comm]
                                            using hle
                                        · rw [heS'k i, heS'k j, hlin]
                                          exact vs_wedge_le_rho80_of_spread
                                            evecS vS hE0 hspreadB
                                      · exact abs_wedge_le_norm_mul
                                          (e := eS') (vS := vS) hij
                            simpa [evec', Dcap, rho80Cap] using
                              unscaled_pair_le_rho80_of_vs_wedge hvR
                                hq_pos hrQ_pos hrQ_sq hvS hpw hE0 hij
                                (by simpa [Dcap, rho80Cap] using hwedge)
                        let m01 : ℤ :=
                          roundZ (gsCoeff b ⟨1, hd1⟩ ⟨0, hd0⟩)
                        let Δk : Fin (r.1 + 1) → ℤ := fun l =>
                          if l.1 = 0 then δp - δq * m01
                          else if l.1 = 1 then δq else 0
                        let kZ' : Fin (r.1 + 1) → ℤ := fun l => kZ l + Δk l
                        let τ₀' : ℝ :=
                          a 0 + ∑ l : Fin (r.1 + 1),
                            (a l.succ - (kZ' l : ℝ)) * α ⟨l.1, by omega⟩
                        let mZ' : Fin (d + 1) → ℤ := fun i =>
                          ∑ l : Fin (r.1 + 1),
                            kZ' l * Zmat i ⟨l.1 + 1, by omega⟩
                        have hsplit' : ∀ i : Fin (d + 1),
                            (∑ j : Fin k, c j * (yQ j i : ℝ)) =
                            (mZ' i : ℝ) +
                              ((v i : ℝ) * τ₀' + evec' i) := by
                          intro i
                          have h0 := hsplit_s i
                          have horig :
                              (∑ j : Fin k, c j * (yQ j i : ℝ)) =
                              (mZ i : ℝ) + (v i : ℝ) * τ₀ + evec i := by
                            dsimp [τ, vR] at h0
                            linarith
                          have hcomb :=
                            sizeReducePlanes_first_smul b hr4 hrd (δp : ℝ)
                              (δq : ℝ)
                          have hΔb :
                              ((δp : ℝ) • bSR ⟨0, hd0⟩ +
                                  (δq : ℝ) • bSR ⟨1, hd1⟩) i =
                                ((δp : ℝ) - (δq : ℝ) * (m01 : ℝ)) *
                                    b ⟨0, hd0⟩ i +
                                  (δq : ℝ) * b ⟨1, hd1⟩ i := by
                            have hfun := congrFun hcomb i
                            dsimp [bSR, m01] at hfun ⊢
                            simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                              using hfun
                          have hZ0 := hZ_unscaled ⟨0, hd0⟩ i
                          have hZ1 := hZ_unscaled ⟨1, hd1⟩ i
                          have hr0pos : 0 < r.1 := by omega
                          have h1lt : 1 < r.1 + 1 := Nat.succ_lt_succ hr0pos
                          have hval0 : (0 : Fin (r.1 + 1)).1 = 0 := rfl
                          have hval1 : (⟨1, h1lt⟩ : Fin (r.1 + 1)).1 = 1 :=
                            rfl
                          have hΔ0 : (Δk (0 : Fin (r.1 + 1)) : ℝ) =
                              (δp : ℝ) - (δq : ℝ) * (m01 : ℝ) := by
                            simp [Δk]
                          have hΔ1 : (Δk ⟨1, h1lt⟩ : ℝ) = (δq : ℝ) := by
                            simp [Δk]
                          have h01 : (0 : Fin (r.1 + 1)) ≠ ⟨1, h1lt⟩ := by
                            intro h
                            have : (0 : ℕ) = 1 :=
                              (congrArg Fin.val h).trans hval1
                            exact Nat.zero_ne_one this
                          have hΔrest :
                              ∀ l : Fin (r.1 + 1),
                                l ≠ (0 : Fin (r.1 + 1)) →
                                  l ≠ ⟨1, h1lt⟩ →
                                    (Δk l : ℝ) = 0 := by
                            intro l hl0 hl1
                            have hl' : l.1 ≠ 0 ∧ l.1 ≠ 1 := by
                              constructor
                              · intro h
                                exact hl0 (Fin.ext (h.trans hval0.symm))
                              · intro h
                                exact hl1 (Fin.ext (h.trans hval1.symm))
                            dsimp [Δk]
                            simp [hl'.1, hl'.2]
                          have he' :
                              evec' i =
                                evec i -
                                  (Δk (0 : Fin (r.1 + 1)) : ℝ) *
                                    (rQ i * b ⟨0, hd0⟩ i) -
                                  (Δk ⟨1, h1lt⟩ : ℝ) *
                                    (rQ i * b ⟨1, hd1⟩ i) := by
                            have heS'i :
                                eS' i =
                                  evecS i -
                                    ((δp : ℝ) • bSR ⟨0, hd0⟩ +
                                      (δq : ℝ) • bSR ⟨1, hd1⟩) i := by
                              simp [eS', Pi.sub_apply, Pi.add_apply,
                                Pi.smul_apply, smul_eq_mul]
                              ring
                            dsimp [evec', evec]
                            rw [heS'i, hΔb, hΔ0, hΔ1]
                            ring
                          have hmZcast :
                              (mZ' i : ℝ) =
                                (mZ i : ℝ) +
                                  (Δk (0 : Fin (r.1 + 1)) : ℝ) *
                                    Zcol ⟨1, by omega⟩ i +
                                  (Δk ⟨1, h1lt⟩ : ℝ) *
                                    Zcol ⟨2, by omega⟩ i := by
                            have hmZ_eq :
                                (mZ' i : ℝ) =
                                  ∑ l : Fin (r.1 + 1),
                                    ((kZ l : ℝ) + (Δk l : ℝ)) *
                                      (Zmat i ⟨l.1 + 1, by omega⟩ : ℝ) := by
                              dsimp [mZ', kZ']
                              push_cast
                              rfl
                            have hmul :
                                ∑ l : Fin (r.1 + 1),
                                    ((kZ l : ℝ) + (Δk l : ℝ)) *
                                      (Zmat i ⟨l.1 + 1, by omega⟩ : ℝ) =
                                  ∑ l : Fin (r.1 + 1),
                                      (kZ l : ℝ) *
                                        (Zmat i ⟨l.1 + 1, by omega⟩ : ℝ) +
                                    ∑ l : Fin (r.1 + 1),
                                      (Δk l : ℝ) *
                                        (Zmat i ⟨l.1 + 1, by omega⟩ : ℝ) := by
                              simp_rw [add_mul]
                              exact sum_add_distrib
                            have hmZ0 :
                                (mZ i : ℝ) =
                                  ∑ l : Fin (r.1 + 1),
                                    (kZ l : ℝ) *
                                      (Zmat i ⟨l.1 + 1, by omega⟩ : ℝ) := by
                              dsimp [mZ, Zcol]
                              push_cast
                              rfl
                            have hrest :=
                              sum_two_support
                                (f := fun l =>
                                  (Δk l : ℝ) *
                                    (Zmat i ⟨l.1 + 1, by omega⟩ : ℝ))
                                h01 (fun l hl0 hl1 => by
                                  have hz : (Δk l : ℝ) = 0 :=
                                    hΔrest l hl0 hl1
                                  simp [hz])
                            have hz1 : (0 : Fin (r.1 + 1)).1 + 1 = 1 := by
                              rw [hval0]
                            have hz2 : (⟨1, h1lt⟩ : Fin (r.1 + 1)).1 + 1 =
                                2 := by
                              rw [hval1]
                            rw [hmZ_eq, hmul, hmZ0, hrest]
                            simp [Zcol, Fin.val_mk, hz1, hz2, add_assoc]
                          have hτ :
                              τ₀' = τ₀ -
                                (Δk (0 : Fin (r.1 + 1)) : ℝ) * α ⟨0, hd0⟩ -
                                (Δk ⟨1, h1lt⟩ : ℝ) * α ⟨1, hd1⟩ := by
                            have hτeq :
                                τ₀' =
                                  a 0 +
                                    ∑ l : Fin (r.1 + 1),
                                      (a l.succ - ((kZ l : ℝ) + (Δk l : ℝ))) *
                                        α ⟨l.1, by omega⟩ := by
                              dsimp [τ₀', kZ']
                              push_cast
                              rfl
                            have hmul :
                                ∑ l : Fin (r.1 + 1),
                                    (a l.succ - ((kZ l : ℝ) + (Δk l : ℝ))) *
                                      α ⟨l.1, by omega⟩ =
                                  ∑ l : Fin (r.1 + 1),
                                      (a l.succ - (kZ l : ℝ)) *
                                        α ⟨l.1, by omega⟩ -
                                    ∑ l : Fin (r.1 + 1),
                                      (Δk l : ℝ) * α ⟨l.1, by omega⟩ := by
                              have hpt : ∀ l,
                                  (a l.succ - ((kZ l : ℝ) + (Δk l : ℝ))) *
                                      α ⟨l.1, by omega⟩ =
                                    (a l.succ - (kZ l : ℝ)) *
                                        α ⟨l.1, by omega⟩ -
                                      (Δk l : ℝ) * α ⟨l.1, by omega⟩ := by
                                intro l; ring
                              simp_rw [hpt]
                              exact Finset.sum_sub_distrib
                                (f := fun l : Fin (r.1 + 1) =>
                                  (a l.succ - (kZ l : ℝ)) *
                                    α ⟨l.1, by omega⟩)
                                (g := fun l : Fin (r.1 + 1) =>
                                  (Δk l : ℝ) * α ⟨l.1, by omega⟩)
                            have hτ0 :
                                τ₀ =
                                  a 0 +
                                    ∑ l : Fin (r.1 + 1),
                                      (a l.succ - (kZ l : ℝ)) *
                                        α ⟨l.1, by omega⟩ := rfl
                            have hrest :=
                              sum_two_support
                                (f := fun l =>
                                  (Δk l : ℝ) * α ⟨l.1, by omega⟩)
                                h01 (fun l hl0 hl1 => by
                                  have hz : (Δk l : ℝ) = 0 :=
                                    hΔrest l hl0 hl1
                                  simp [hz])
                            rw [hτeq, hmul, hτ0, hrest]
                            simp [add_assoc, sub_eq_add_neg]
                            abel
                          have hZ0' :
                              Zcol ⟨1, by omega⟩ i =
                                rQ i * b ⟨0, hd0⟩ i + α ⟨0, hd0⟩ * vR i := by
                            simpa [Fin.succ] using hZ0
                          have hZ1' :
                              Zcol ⟨2, by omega⟩ i =
                                rQ i * b ⟨1, hd1⟩ i + α ⟨1, hd1⟩ * vR i := by
                            simpa [Fin.succ] using hZ1
                          have hcancel :
                              (mZ' i : ℝ) + (v i : ℝ) * τ₀' + evec' i =
                                (mZ i : ℝ) + (v i : ℝ) * τ₀ + evec i := by
                            rw [hmZcast, hτ, he', hZ0', hZ1']
                            dsimp [vR]
                            ring
                          linarith [horig, hcancel]
                        obtain ⟨cHelly, hHelly⟩ :=
                          exists_shift_of_pairwise (Nat.succ_pos d) hvR
                            hDcap0 (by
                              intro i j
                              simpa [Dcap, rho80Cap] using hpair i j)
                        let τ' : ℝ := τ₀' - cHelly
                        have hsplitτ : ∀ i : Fin (d + 1),
                            (∑ j : Fin k, c j * (yQ j i : ℝ)) =
                            (mZ' i : ℝ) +
                              ((v i : ℝ) * τ' +
                                (evec' i + cHelly * vR i)) := by
                          intro i
                          have h := hsplit' i
                          dsimp [τ', vR] at h ⊢
                          linarith
                        obtain ⟨i₀', _⟩ := hce_all τ'
                        have hdist' : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) ≤
                            distToInt (∑ j : Fin k, c j * (yQ j i₀' : ℝ)) :=
                          hyQ_dist i₀'
                        rw [hsplitτ i₀', distToInt_intCast_add] at hdist'
                        have htri' : distToInt ((v i₀' : ℝ) * τ' +
                            (evec' i₀' + cHelly * vR i₀')) ≤
                            distToInt ((v i₀' : ℝ) * τ') +
                              |evec' i₀' + cHelly * vR i₀'| :=
                          le_trans (distToInt_add_le _ _)
                            (add_le_add le_rfl (distToInt_le_abs _))
                        have hgap' : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) -
                            (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) <
                              |evec' i₀' + cHelly * vR i₀'| := by linarith
                        rw [hlhs_eq] at hgap'
                        have hshift' : |evec' i₀' + cHelly * vR i₀'| ≤ Dcap :=
                          hHelly i₀'
                        have hgap_rho : ((r.1 + 1 : ℕ) : ℝ) /
                            ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) -
                              ((r.1 + 1 : ℕ) : ℝ))) < Dcap :=
                          lt_of_lt_of_le hgap' hshift'
                        exact flagBRho6_lt_of_gap_lt_rho80 hs6' hsn hE0
                          hDcap0 (le_of_eq hDcap_eq.symm) hgap_rho
                      · -- Last-two Helly min is cheaper than first-two.
                        let uP : ℝ :=
                          vS ic * bSR ⟨r.1 - 1, by omega⟩ jc -
                            vS jc * bSR ⟨r.1 - 1, by omega⟩ ic
                        let uL : ℝ :=
                          vS ic * bSR ⟨r.1, by omega⟩ jc -
                            vS jc * bSR ⟨r.1, by omega⟩ ic
                        let iK := iKL
                        let jK := jKL
                        let δp := kannan2Coord iK
                        let δq := kannan2Coord jK
                        let eS' : Fin (d + 1) → ℝ :=
                          evecS - (δp : ℝ) • bSR ⟨r.1 - 1, by omega⟩ -
                            (δq : ℝ) • bSR ⟨r.1, by omega⟩
                        let evec' : Fin (d + 1) → ℝ :=
                          fun i => rQ i * eS' i
                        have hpair : ∀ i j : Fin (d + 1),
                            |vR i * evec' j - vR j * evec' i| ≤
                              Dcap * (vR i + vR j) := by
                          intro i j
                          by_cases hij : i = j
                          · subst hij
                            simp [sub_self, abs_zero]
                            exact mul_nonneg hDcap0
                              (add_nonneg (le_of_lt (hvR i))
                                (le_of_lt (hvR i)))
                          · have hwedge :
                                |vS i * eS' j - vS j * eS' i| ≤
                                  Real.sqrt (vS i ^ 2 + vS j ^ 2) *
                                    Dcap := by
                              by_cases hEucl :
                                  Real.sqrt (normSq eS') ≤ Dcap
                              · have hw0 :=
                                  wedge_le_of_norm_le_cap (e := eS')
                                    (vS := vS) hij hDcap0 hEucl
                                simpa [Dcap, rho80Cap, mul_comm] using hw0
                              · by_cases h2 :
                                  eS' i ^ 2 + eS' j ^ 2 ≤
                                    (4 / 25 : ℝ) * prefSum t r.1
                                · have hw0 :=
                                    vs_wedge_le_rho80_of_spread eS' vS
                                      hE0 h2
                                  simpa [Dcap, rho80Cap, mul_comm] using hw0
                                · by_cases hα :
                                      (vS i * eS' i + vS j * eS' j) ^ 2 ≥
                                        (vS i ^ 2 + vS j ^ 2) *
                                          (eS' i ^ 2 + eS' j ^ 2 -
                                            (4 / 25 : ℝ) * prefSum t r.1)
                                  · have hw0 :=
                                      vs_wedge_le_rho80_of_alpha_big eS' vS
                                        hE0 hα
                                    simpa [Dcap, rho80Cap, mul_comm] using hw0
                                  · by_cases hsame :
                                        (i = ic ∧ j = jc) ∨
                                          (i = jc ∧ j = ic)
                                    · have hform :
                                          vS ic * eS' jc -
                                              vS jc * eS' ic =
                                            A0 - (δp : ℝ) * uP -
                                              (δq : ℝ) * uL := by
                                        have heS'k : ∀ k,
                                            eS' k =
                                              evecS k -
                                                (δp : ℝ) * bSR ⟨r.1 - 1, by omega⟩ k -
                                                (δq : ℝ) * bSR ⟨r.1, by omega⟩ k :=
                                          fun k => by
                                            simp [eS', Pi.sub_apply,
                                              Pi.smul_apply, smul_eq_mul]
                                        rw [heS'k ic, heS'k jc]
                                        dsimp [A0, uP, uL]; ring
                                      by_cases hcov :
                                          |A0 - (δp : ℝ) * uP -
                                              (δq : ℝ) * uL| ≤
                                            Dcap *
                                              Real.sqrt
                                                (vS ic ^ 2 + vS jc ^ 2)
                                      · rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
                                        · rw [hi, hj, hform]
                                          simpa [mul_comm] using hcov
                                        · rw [hi, hj]
                                          rw [abs_sub_comm, hform,
                                            add_comm (vS jc ^ 2)]
                                          simpa [mul_comm] using hcov
                                      · exact abs_wedge_le_norm_mul
                                          (e := eS') (vS := vS) hij
                                    · by_cases h4 :
                                          i ≠ ic ∧ i ≠ jc ∧
                                            j ≠ ic ∧ j ≠ jc
                                      · have hspreadB :
                                            evecS i ^ 2 + evecS j ^ 2 ≤
                                              (4 / 25 : ℝ) * prefSum t r.1 := by
                                          by_contra hgt
                                          exact not_two_disjoint_concentrated
                                            evecS hij hicj
                                            (le_trans
                                              (four_coord_sq_le_normSq evecS
                                                hij hicj h4.1 h4.2.1
                                                h4.2.2.1 h4.2.2.2)
                                              hevecS_norm)
                                            (lt_of_not_ge hgt) h2gt hE0
                                        have heS'k : ∀ k,
                                            eS' k =
                                              evecS k -
                                                (δp : ℝ) * bSR ⟨r.1 - 1, by omega⟩ k -
                                                (δq : ℝ) * bSR ⟨r.1, by omega⟩ k :=
                                          fun k => by
                                            simp [eS', Pi.sub_apply,
                                              Pi.smul_apply, smul_eq_mul]
                                        have hlin :=
                                          leftover_wedge_sub_plane evecS
                                            (bSR ⟨r.1 - 1, by omega⟩) (bSR ⟨r.1, by omega⟩) vS
                                            (δp : ℝ) (δq : ℝ) i j
                                        have hmass :=
                                          disjoint_pair_twoC_lt evecS hij
                                            hicj h4.1 h4.2.1 h4.2.2.1
                                            h4.2.2.2
                                            (le_trans
                                              (four_coord_sq_le_normSq evecS
                                                hij hicj h4.1 h4.2.1
                                                h4.2.2.1 h4.2.2.2)
                                              hevecS_norm)
                                            h2gt hE0
                                        by_cases hsh :
                                            |(δp : ℝ) *
                                                  (vS i * bSR ⟨r.1 - 1, by omega⟩ j -
                                                    vS j * bSR ⟨r.1 - 1, by omega⟩ i) +
                                                (δq : ℝ) *
                                                  (vS i * bSR ⟨r.1, by omega⟩ j -
                                                    vS j *
                                                      bSR ⟨r.1, by omega⟩ i)| ≤
                                              (1 / 10 : ℝ) *
                                                Real.sqrt (prefSum t r.1) *
                                                  Real.sqrt
                                                    (vS i ^ 2 + vS j ^ 2)
                                        · rw [heS'k i, heS'k j]
                                          have hle :=
                                            unscaled_wedge_le_rho80_of_shift_slack
                                              evecS (bSR ⟨r.1 - 1, by omega⟩)
                                              (bSR ⟨r.1, by omega⟩) vS hE0 hmass
                                              hsh
                                          simpa [Dcap, rho80Cap, mul_comm]
                                            using hle
                                        · rw [heS'k i, heS'k j, hlin]
                                          exact vs_wedge_le_rho80_of_spread
                                            evecS vS hE0 hspreadB
                                      · exact abs_wedge_le_norm_mul
                                          (e := eS') (vS := vS) hij
                            simpa [evec', Dcap, rho80Cap] using
                              unscaled_pair_le_rho80_of_vs_wedge hvR
                                hq_pos hrQ_pos hrQ_sq hvS hpw hE0 hij
                                (by simpa [Dcap, rho80Cap] using hwedge)
                        let mL : ℤ :=
                          roundZ (gsCoeff
                            (sizeReduceAgainst b ⟨1, hd1⟩ ⟨0, hd0⟩)
                            ⟨r.1, by omega⟩ ⟨r.1 - 1, by omega⟩)
                        let Δk : Fin (r.1 + 1) → ℤ := fun l =>
                          if l.1 = r.1 - 1 then δp - δq * mL
                          else if l.1 = r.1 then δq else 0
                        let kZ' : Fin (r.1 + 1) → ℤ := fun l => kZ l + Δk l
                        let τ₀' : ℝ :=
                          a 0 + ∑ l : Fin (r.1 + 1),
                            (a l.succ - (kZ' l : ℝ)) * α ⟨l.1, by omega⟩
                        let mZ' : Fin (d + 1) → ℤ := fun i =>
                          ∑ l : Fin (r.1 + 1),
                            kZ' l * Zmat i ⟨l.1 + 1, by omega⟩
                        have hsplit' : ∀ i : Fin (d + 1),
                            (∑ j : Fin k, c j * (yQ j i : ℝ)) =
                            (mZ' i : ℝ) +
                              ((v i : ℝ) * τ₀' + evec' i) := by
                          intro i
                          have h0 := hsplit_s i
                          have horig :
                              (∑ j : Fin k, c j * (yQ j i : ℝ)) =
                              (mZ i : ℝ) + (v i : ℝ) * τ₀ + evec i := by
                            dsimp [τ, vR] at h0
                            linarith
                          have hcomb :=
                            sizeReducePlanes_last_smul b hr4 hrd (δp : ℝ)
                              (δq : ℝ)
                          have hΔb :
                              ((δp : ℝ) • bSR ⟨r.1 - 1, by omega⟩ +
                                  (δq : ℝ) • bSR ⟨r.1, by omega⟩) i =
                                ((δp : ℝ) - (δq : ℝ) * (mL : ℝ)) *
                                    b ⟨r.1 - 1, by omega⟩ i +
                                  (δq : ℝ) * b ⟨r.1, by omega⟩ i := by
                            have hfun := congrFun hcomb i
                            dsimp [bSR, mL] at hfun ⊢
                            simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                              using hfun
                          have hZp := hZ_unscaled ⟨r.1 - 1, by omega⟩ i
                          have hZl := hZ_unscaled ⟨r.1, r.isLt⟩ i
                          have hpq :
                              (⟨r.1 - 1, by omega⟩ : Fin (r.1 + 1)) ≠
                                ⟨r.1, by omega⟩ := by
                            intro h
                            have : r.1 - 1 = r.1 := congrArg Fin.val h
                            omega
                          have hΔ0 : (Δk ⟨r.1 - 1, by omega⟩ : ℝ) =
                              (δp : ℝ) - (δq : ℝ) * (mL : ℝ) := by
                            simp [Δk]
                          have hΔ1 : (Δk ⟨r.1, by omega⟩ : ℝ) =
                              (δq : ℝ) := by
                            have hne : r.1 ≠ r.1 - 1 := by omega
                            simp [Δk, hne]
                          have hΔrest :
                              ∀ l : Fin (r.1 + 1),
                                l ≠ ⟨r.1 - 1, by omega⟩ →
                                  l ≠ ⟨r.1, by omega⟩ →
                                    (Δk l : ℝ) = 0 := by
                            intro l hl0 hl1
                            have hl' : l.1 ≠ r.1 - 1 ∧ l.1 ≠ r.1 := by
                              constructor
                              · intro h
                                apply hl0
                                ext
                                simpa using h
                              · intro h
                                apply hl1
                                ext
                                simpa using h
                            simp [Δk, hl'.1, hl'.2]
                          have he' :
                              evec' i =
                                evec i -
                                  (Δk ⟨r.1 - 1, by omega⟩ : ℝ) *
                                    (rQ i * b ⟨r.1 - 1, by omega⟩ i) -
                                  (Δk ⟨r.1, by omega⟩ : ℝ) *
                                    (rQ i * b ⟨r.1, by omega⟩ i) := by
                            have heS'i :
                                eS' i =
                                  evecS i -
                                    ((δp : ℝ) • bSR ⟨r.1 - 1, by omega⟩ +
                                      (δq : ℝ) • bSR ⟨r.1, by omega⟩) i := by
                              simp [eS', Pi.sub_apply, Pi.add_apply,
                                Pi.smul_apply, smul_eq_mul]
                              ring
                            dsimp [evec', evec]
                            rw [heS'i, hΔb, hΔ0, hΔ1]
                            ring
                          have hmZcast :
                              (mZ' i : ℝ) =
                                (mZ i : ℝ) +
                                  (Δk ⟨r.1 - 1, by omega⟩ : ℝ) *
                                    Zcol ⟨r.1, by omega⟩ i +
                                  (Δk ⟨r.1, by omega⟩ : ℝ) *
                                    Zcol ⟨r.1 + 1, by omega⟩ i := by
                            have hmZ_eq :
                                (mZ' i : ℝ) =
                                  ∑ l : Fin (r.1 + 1),
                                    ((kZ l : ℝ) + (Δk l : ℝ)) *
                                      (Zmat i ⟨l.1 + 1, by omega⟩ : ℝ) := by
                              dsimp [mZ', kZ']
                              push_cast
                              rfl
                            have hmul :
                                ∑ l : Fin (r.1 + 1),
                                    ((kZ l : ℝ) + (Δk l : ℝ)) *
                                      (Zmat i ⟨l.1 + 1, by omega⟩ : ℝ) =
                                  ∑ l : Fin (r.1 + 1),
                                      (kZ l : ℝ) *
                                        (Zmat i ⟨l.1 + 1, by omega⟩ : ℝ) +
                                    ∑ l : Fin (r.1 + 1),
                                      (Δk l : ℝ) *
                                        (Zmat i ⟨l.1 + 1, by omega⟩ : ℝ) := by
                              simp_rw [add_mul]
                              exact sum_add_distrib
                            have hmZ0 :
                                (mZ i : ℝ) =
                                  ∑ l : Fin (r.1 + 1),
                                    (kZ l : ℝ) *
                                      (Zmat i ⟨l.1 + 1, by omega⟩ : ℝ) := by
                              dsimp [mZ, Zcol]
                              push_cast
                              rfl
                            have hrest :=
                              sum_two_support
                                (f := fun l =>
                                  (Δk l : ℝ) *
                                    (Zmat i ⟨l.1 + 1, by omega⟩ : ℝ))
                                hpq (fun l hl0 hl1 => by
                                  have hz : (Δk l : ℝ) = 0 :=
                                    hΔrest l hl0 hl1
                                  simp [hz])
                            have hz1 : r.1 - 1 + 1 = r.1 :=
                              Nat.sub_add_cancel (by omega : 1 ≤ r.1)
                            have hz2 : r.1 + 1 = r.1 + 1 := rfl
                            rw [hmZ_eq, hmul, hmZ0, hrest]
                            simp [Zcol, Fin.val_mk, hz1, hz2, add_assoc]
                          have hτ :
                              τ₀' = τ₀ -
                                (Δk ⟨r.1 - 1, by omega⟩ : ℝ) *
                                  α ⟨r.1 - 1, by omega⟩ -
                                (Δk ⟨r.1, by omega⟩ : ℝ) *
                                  α ⟨r.1, r.isLt⟩ := by
                            have hτeq :
                                τ₀' =
                                  a 0 +
                                    ∑ l : Fin (r.1 + 1),
                                      (a l.succ -
                                          ((kZ l : ℝ) + (Δk l : ℝ))) *
                                        α ⟨l.1, by omega⟩ := by
                              dsimp [τ₀', kZ']
                              push_cast
                              rfl
                            have hmul :
                                ∑ l : Fin (r.1 + 1),
                                    (a l.succ -
                                        ((kZ l : ℝ) + (Δk l : ℝ))) *
                                      α ⟨l.1, by omega⟩ =
                                  ∑ l : Fin (r.1 + 1),
                                      (a l.succ - (kZ l : ℝ)) *
                                        α ⟨l.1, by omega⟩ -
                                    ∑ l : Fin (r.1 + 1),
                                      (Δk l : ℝ) *
                                        α ⟨l.1, by omega⟩ := by
                              have hpt : ∀ l,
                                  (a l.succ -
                                      ((kZ l : ℝ) + (Δk l : ℝ))) *
                                      α ⟨l.1, by omega⟩ =
                                    (a l.succ - (kZ l : ℝ)) *
                                        α ⟨l.1, by omega⟩ -
                                      (Δk l : ℝ) *
                                        α ⟨l.1, by omega⟩ := by
                                intro l; ring
                              simp_rw [hpt]
                              exact Finset.sum_sub_distrib
                                (f := fun l : Fin (r.1 + 1) =>
                                  (a l.succ - (kZ l : ℝ)) *
                                    α ⟨l.1, by omega⟩)
                                (g := fun l : Fin (r.1 + 1) =>
                                  (Δk l : ℝ) * α ⟨l.1, by omega⟩)
                            have hτ0 :
                                τ₀ =
                                  a 0 +
                                    ∑ l : Fin (r.1 + 1),
                                      (a l.succ - (kZ l : ℝ)) *
                                        α ⟨l.1, by omega⟩ := rfl
                            have hrest :=
                              sum_two_support
                                (f := fun l =>
                                  (Δk l : ℝ) * α ⟨l.1, by omega⟩)
                                hpq (fun l hl0 hl1 => by
                                  have hz : (Δk l : ℝ) = 0 :=
                                    hΔrest l hl0 hl1
                                  simp [hz])
                            rw [hτeq, hmul, hτ0, hrest]
                            simp [add_assoc, sub_eq_add_neg]
                            abel
                          have hsucc :
                              r.1 - 1 + 1 = r.1 :=
                            Nat.sub_add_cancel hr0pos
                          have hZp' :
                              Zcol ⟨r.1, by omega⟩ i =
                                rQ i * b ⟨r.1 - 1, by omega⟩ i +
                                  α ⟨r.1 - 1, by omega⟩ * vR i := by
                            simpa [Fin.succ, hsucc] using hZp
                          have hZl' :
                              Zcol ⟨r.1 + 1, by omega⟩ i =
                                rQ i * b ⟨r.1, r.isLt⟩ i +
                                  α ⟨r.1, r.isLt⟩ * vR i := by
                            simpa [Fin.succ] using hZl
                          have hcancel :
                              (mZ' i : ℝ) + (v i : ℝ) * τ₀' + evec' i =
                                (mZ i : ℝ) + (v i : ℝ) * τ₀ + evec i := by
                            rw [hmZcast, hτ, he', hZp', hZl']
                            dsimp [vR]
                            ring
                          linarith [horig, hcancel]
                        obtain ⟨cHelly, hHelly⟩ :=
                          exists_shift_of_pairwise (Nat.succ_pos d) hvR
                            hDcap0 (by
                              intro i j
                              simpa [Dcap, rho80Cap] using hpair i j)
                        let τ' : ℝ := τ₀' - cHelly
                        have hsplitτ : ∀ i : Fin (d + 1),
                            (∑ j : Fin k, c j * (yQ j i : ℝ)) =
                            (mZ' i : ℝ) +
                              ((v i : ℝ) * τ' +
                                (evec' i + cHelly * vR i)) := by
                          intro i
                          have h := hsplit' i
                          dsimp [τ', vR] at h ⊢
                          linarith
                        obtain ⟨i₀', _⟩ := hce_all τ'
                        have hdist' : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) ≤
                            distToInt (∑ j : Fin k, c j * (yQ j i₀' : ℝ)) :=
                          hyQ_dist i₀'
                        rw [hsplitτ i₀', distToInt_intCast_add] at hdist'
                        have htri' : distToInt ((v i₀' : ℝ) * τ' +
                            (evec' i₀' + cHelly * vR i₀')) ≤
                            distToInt ((v i₀' : ℝ) * τ') +
                              |evec' i₀' + cHelly * vR i₀'| :=
                          le_trans (distToInt_add_le _ _)
                            (add_le_add le_rfl (distToInt_le_abs _))
                        have hgap' : (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) -
                            (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) <
                              |evec' i₀' + cHelly * vR i₀'| := by linarith
                        rw [hlhs_eq] at hgap'
                        have hshift' : |evec' i₀' + cHelly * vR i₀'| ≤ Dcap :=
                          hHelly i₀'
                        have hgap_rho : ((r.1 + 1 : ℕ) : ℝ) /
                            ((((d + 1 : ℕ) : ℝ) + 1) * ((((d + 1 : ℕ) : ℝ) + 1) -
                              ((r.1 + 1 : ℕ) : ℝ))) < Dcap :=
                          lt_of_lt_of_le hgap' hshift'
                        exact flagBRho6_lt_of_gap_lt_rho80 hs6' hsn hE0
                          hDcap0 (le_of_eq hDcap_eq.symm) hgap_rho
    intro r
    exact hP r.1 r rfl
  -- Step 6: Strict product minimization (`prod_gt_of_strict_prefix_and_ratio`)
  have hc_pos_R : ∀ j : Fin d, 0 < (flagCRho6 (d + 1) j.1 : ℝ) := fun j => by
    have h := hc_pos ⟨j.1, by omega⟩
    dsimp only at h
    exact_mod_cast h
  have hc_ratio_R : ∀ j : Fin d, ∀ hj : j.1 + 1 < d,
      (4 : ℝ) / 3 * (flagCRho6 (d + 1) j.1 : ℝ) ≤ (flagCRho6 (d + 1) (j.1 + 1) : ℝ) := fun j hj => by
    have h := hc_ratio ⟨j.1, by omega⟩ (by dsimp; omega)
    dsimp only at h
    have hR : (((4 : ℚ) / 3 * flagCRho6 (d + 1) j.1 : ℚ) : ℝ) ≤ ((flagCRho6 (d + 1) (j.1 + 1) : ℚ) : ℝ) :=
      Rat.cast_le.mpr h
    simpa using hR
  have hprod_lt : (flagKRho6 (d + 1) : ℝ) < ∏ j : Fin d, t j := by
    have hK_eq : (flagKRho6 (d + 1) : ℝ) = ∏ j : Fin d, (flagCRho6 (d + 1) j.1 : ℝ) := by
      dsimp only [flagKRho6]
      rw [Rat.cast_prod]
      rfl
    rw [hK_eq]
    exact prod_gt_of_strict_prefix_and_ratio hd1 hc_pos_R hc_ratio_R ht_pos hT_kz hpref_strict
  have hfactor_pos : 0 < (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) :=
    mul_pos (Finset.prod_pos fun i _ => hq_pos i) (by rw [← hvS_norm_eq]; exact hvS_norm_pos)
  have hlt := mul_lt_mul_of_pos_left hprod_lt hfactor_pos
  linarith

theorem ellipsoid_speed_product_bound_twelve_rho
    (hprev : ∀ m < 12, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 12 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * (((659 : ℚ) * flagKRho6 12) ^ 12) < 1 := by
  refine ellipsoid_speed_product_bound_of_pack (K := 7) (p₁ := 71) (p₂ := 4) (pm := 1)
    (Cm := 1809479559609218286) (Cp := 58090504171036274652029867816479001659815) (H₀ := 659)
    (PackK := flagKRho6 12)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (flagKRho6_pos_twelve) ?_ ?_ (by norm_num)
    hv_pos hce (fun {q} hq_pos hpw =>
      weighted_flag_bound_rho (by omega) rfl hprev flagCRho6_pos_twelve'
        flagCRho6_ratio_twelve' hv_pos hprim hce hq_pos hpw)
  · -- Middle factor: `A = 83`, `B = 12`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 83) (B := 12) (r₁l := (11 / 117)) (r₁h := (8 / 85))
      (r₂l := (24 / 29)) (r₂h := (29 / 35)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (11 / 117 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (11 / 117 : ℝ) ^ 2 := by norm_num
        suffices h : (11 / 117 : ℝ) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (11 / 117 : ℝ) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            -((12 : ℝ) * ((11 / 117 : ℝ) - x) ^ 2 +
              (1246 / 117 : ℝ) * x * ((11 / 117 : ℝ) - x) +
              (148 / 13689 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (12 : ℝ) * ((11 / 117 : ℝ) - x) ^ 2 +
              (1246 / 117 : ℝ) * x * ((11 / 117 : ℝ) - x) +
              (148 / 13689 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (8 / 85 : ℝ) := by linarith
        have hb : 0 ≤ (24 / 29 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((24 / 29 : ℝ) - (8 / 85 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((24 / 29 : ℝ) - (8 / 85 : ℝ)) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((24 / 29 : ℝ) - (8 / 85 : ℝ)) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            (4 / 7225 : ℝ) * ((24 / 29 : ℝ) - x) ^ 2 +
              (204328 / 2465 : ℝ) * (x - (8 / 85 : ℝ)) * ((24 / 29 : ℝ) - x) +
              (36 / 841 : ℝ) * (x - (8 / 85 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (29 / 35 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (29 / 35 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (29 / 35 : ℝ)) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (29 / 35 : ℝ)) ^ 2 *
            (-(2 * (83 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((83 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            -((12 / 175 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (684 / 35 : ℝ) * (x - (29 / 35 : ℝ)) * ((1 : ℝ) - x) +
              (24 : ℝ) * (x - (29 / 35 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (12 / 175 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (684 / 35 : ℝ) * (x - (29 / 35 : ℝ)) * ((1 : ℝ) - x) +
              (24 : ℝ) * (x - (29 / 35 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 84`, `Ap = 80`, `Bp = 20`, `Cp = 154`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 12) (M := 84) (Ap := 80) (Bp := 20) (Cp := 154)
      (z₁l := (31 / 171)) (z₁h := (33 / 182)) (z₂l := (13 / 15)) (z₂h := (33 / 38))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (31 / 171 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (31 / 171 : ℝ) ^ 5 := by norm_num
        suffices h : (31 / 171 : ℝ) ^ 5 * pairDerivPoly 12 84 80 20 154 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (31 / 171 : ℝ) ^ 5 * pairDerivPoly 12 84 80 20 154 x =
            -((34560 : ℝ) * ((31 / 171 : ℝ) - x) ^ 5 +
              (2459840 / 19 : ℝ) * x * ((31 / 171 : ℝ) - x) ^ 4 +
              (1767701872 / 9747 : ℝ) * x ^ 2 * ((31 / 171 : ℝ) - x) ^ 3 +
              (3291429932 / 29241 : ℝ) * x ^ 3 * ((31 / 171 : ℝ) - x) ^ 2 +
              (22324137813424 / 855036081 : ℝ) * x ^ 4 * ((31 / 171 : ℝ) - x) +
              (29716110536 / 146211169851 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (34560 : ℝ) * ((31 / 171 : ℝ) - x) ^ 5 +
              (2459840 / 19 : ℝ) * x * ((31 / 171 : ℝ) - x) ^ 4 +
              (1767701872 / 9747 : ℝ) * x ^ 2 * ((31 / 171 : ℝ) - x) ^ 3 +
              (3291429932 / 29241 : ℝ) * x ^ 3 * ((31 / 171 : ℝ) - x) ^ 2 +
              (22324137813424 / 855036081 : ℝ) * x ^ 4 * ((31 / 171 : ℝ) - x) +
              (29716110536 / 146211169851 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (33 / 182 : ℝ) := by linarith
        have hb : 0 ≤ (13 / 15 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((13 / 15 : ℝ) - (33 / 182 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((13 / 15 : ℝ) - (33 / 182 : ℝ)) ^ 5 * pairDerivPoly 12 84 80 20 154 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((13 / 15 : ℝ) - (33 / 182 : ℝ)) ^ 5 * pairDerivPoly 12 84 80 20 154 x =
            (4507231851 / 1018827992 : ℝ) * ((13 / 15 : ℝ) - x) ^ 5 +
              (135382917640983 / 1371499220 : ℝ) * (x - (33 / 182 : ℝ)) * ((13 / 15 : ℝ) - x) ^ 4 +
              (31495942740193 / 113035650 : ℝ) * (x - (33 / 182 : ℝ)) ^ 2 * ((13 / 15 : ℝ) - x) ^ 3 +
              (2433333489107 / 9316125 : ℝ) * (x - (33 / 182 : ℝ)) ^ 3 * ((13 / 15 : ℝ) - x) ^ 2 +
              (53559675956 / 658125 : ℝ) * (x - (33 / 182 : ℝ)) ^ 4 * ((13 / 15 : ℝ) - x) +
              (53019736 / 759375 : ℝ) * (x - (33 / 182 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (33 / 38 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (33 / 38 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (33 / 38 : ℝ)) ^ 5 * pairDerivPoly 12 84 80 20 154 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (33 / 38 : ℝ)) ^ 5 * pairDerivPoly 12 84 80 20 154 x =
            -((2734184997 / 19808792 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (8502171435 / 521284 : ℝ) * (x - (33 / 38 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (908139525 / 13718 : ℝ) * (x - (33 / 38 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (36821595 / 361 : ℝ) * (x - (33 / 38 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (1328980 / 19 : ℝ) * (x - (33 / 38 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (17976 : ℝ) * (x - (33 / 38 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (2734184997 / 19808792 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (8502171435 / 521284 : ℝ) * (x - (33 / 38 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (908139525 / 13718 : ℝ) * (x - (33 / 38 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (36821595 / 361 : ℝ) * (x - (33 / 38 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (1328980 / 19 : ℝ) * (x - (33 / 38 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (17976 : ℝ) * (x - (33 / 38 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

end LonelyRunner
