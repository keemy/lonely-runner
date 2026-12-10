module

public import LonelyRunner.Sieve.StagedClosure
public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.WeightedRounding

@[expose] public section

/-!
# Higher-Dimensional HKZ (`γ₃³ = 2`) Pooling and 2D-Block Voronoi Covering Radius (`φ₂`)

Implements Breakthrough #3 from `ideas/BREAKTHROUGH_RESEARCH_MATH.md`:

* **§1  Exact 2D-Block Voronoi Covering Radius (Theorem 3B):**
  Elementary 4-line circumcenter identity (`voronoi2_unit_triangle`, `voronoi2_parallelogram`),
  exact circumradius formula `4 R² = (t₁ + μ² t₀)(t₁ + (1 - |μ|)² t₀) / t₁`, and sharp closed-form
  bounds `4 R² ≤ φ₂(t₀, t₁) := 2 t₀ / (1 + √(1 - t₁ / t₀)) ≤ 2 √(t₀ t₁)` for `(3/4) t₀ ≤ t₁ ≤ t₀`
  (`voronoi2_phi2_bound`, `phi2Voronoi_le_two_sqrt`, `voronoi2_gauss_bound`, `voronoi2_weighted_round`).
* **§2  3D Hermite Inequality (`γ₃³ = 2`) on HKZ-Reduced Dual Bases:**
  Combines 2D Voronoi rounding with the shortest-vector property of an HKZ basis to prove
  `t_i² ≤ 2 t_{i+1} t_{i+2}` (`hkz_triple_step_ineq`, `exists_hkz3_basis`,
  `exists_hkz3_flag_weighted`, `exists_hkz3_flag_weighted_ortho_dual`, `hkz_triple_ineq`)
  with zero measure theory and zero decoder change.
* **§3  Exact Single-Block HKZ-3 Extremal Theorem:**
  Defines the canonical backward HKZ-3 sequence `hkz3Seq` (`z₀ = 1, z₁ = 4/3, z_{k+2} = √(2 z_{k+1} z_k)`)
  and proves that every interior single-block minimizer of `∏ t_i` subject to `3 t_i ≤ 4 t_{i+1}`
  and `t_i² ≤ 2 t_{i+1} t_{i+2}` equals a scalar multiple of `hkz3Seq` in reverse order
  (`hkz3_single_block_min_eq_extremal`).
* **§4  Rational Dual/DP Verifier (`checkPoolHKZ3`) & Soundness (`prod_ge_of_checkPoolHKZ3`):**
  Pure rational certificate checker generalizing `Staged.checkPool` from 2-step HKZ (`γ₂² = 4/3`)
  to 3-step HKZ (`γ₃³ = 2`), with zero change to `NearestPlane` or Stage-2 `PddWaste`.
* **§5  Pure-Kernel `decide +kernel` Certificates for `ρ_eff(m, 3) ≥ 0.793` (`m = 11..14`):**
  Rational sandwich verification of `hkz3Seq` certifying `hkz3BlockConst m ≤ geomBlockConst m (793 / 1000)`
  and hence `ρ_eff(m, 3) ≥ 793 / 1000` for `m = 11, 12, 13, 14`, plus benchmark `checkPoolHKZ3`
  certificates for `k = 19, 20, 21, 22`.

All proofs use strictly standard axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.Hkz3Pooling

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.Staged
open LonelyRunner.FlagGeometry

/-! ## §1  Exact 2D-Block Voronoi Covering Radius (Theorem 3B) -/

section Voronoi2Theorem3B

/-- Exact 4-line circumcenter covering lemma on the unit triangle `{(x, y) : x, y ≥ 0, x + y ≤ 1}`
in a 2D lattice spanned by `u = g₀` (`‖g₀‖² = t₀`) and `v = g₁ + μ g₀` (`g₁ ⊥ g₀`, `‖g₁‖² = t₁`). -/
theorem voronoi2_unit_triangle {t0 t1 μ x y : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    ∃ δ0 δ1 : ℤ,
      (x + μ * y - (δ0 : ℝ) - (δ1 : ℝ) * μ) ^ 2 * t0 + (y - (δ1 : ℝ)) ^ 2 * t1 ≤
        ((t1 - μ * (1 - μ) * t0) ^ 2 + t0 * t1) / (4 * t1) := by
  let R2 : ℝ := ((t1 - μ * (1 - μ) * t0) ^ 2 + t0 * t1) / (4 * t1)
  let A0 : ℝ := (x + μ * y) ^ 2 * t0 + y ^ 2 * t1
  let A1 : ℝ := (x + μ * y - 1) ^ 2 * t0 + y ^ 2 * t1
  let A2 : ℝ := (x + μ * y - μ) ^ 2 * t0 + (y - 1) ^ 2 * t1
  have h4t1 : 0 < 4 * t1 := by linarith
  have hid :
      4 * t1 * ((1 - x - y) * (A0 - R2) + x * (A1 - R2) + y * (A2 - R2)) =
        -((2 * (x + μ * y) - 1) ^ 2 * (t0 * t1) +
          (2 * y * t1 - (t1 - μ * (1 - μ) * t0)) ^ 2) := by
    have h4R : 4 * t1 * R2 = (t1 - μ * (1 - μ) * t0) ^ 2 + t0 * t1 := by
      dsimp only [R2]
      exact mul_div_cancel₀ _ (ne_of_gt h4t1)
    dsimp only [A0, A1, A2]
    linear_combination -(1 - x - y + x + y) * h4R
  have hrhs_le :
      4 * t1 * ((1 - x - y) * (A0 - R2) + x * (A1 - R2) + y * (A2 - R2)) ≤ 0 := by
    rw [hid]
    have h1 : 0 ≤ (2 * (x + μ * y) - 1) ^ 2 * (t0 * t1) := by positivity
    have h2 : 0 ≤ (2 * y * t1 - (t1 - μ * (1 - μ) * t0)) ^ 2 := sq_nonneg _
    linarith
  have hcomb_le : (1 - x - y) * (A0 - R2) + x * (A1 - R2) + y * (A2 - R2) ≤ 0 := by
    nlinarith
  by_contra hall
  push Not at hall
  have h0 : R2 < A0 := by simpa [A0, R2] using hall 0 0
  have h1 : R2 < A1 := by simpa [A1, R2] using hall 1 0
  have h2 : R2 < A2 := by simpa [A2, R2] using hall 0 1
  have hpos_sum : 0 < (1 - x - y) * (A0 - R2) + x * (A1 - R2) + y * (A2 - R2) := by
    have hm : 0 < min (A0 - R2) (min (A1 - R2) (A2 - R2)) :=
      lt_min (sub_pos.mpr h0) (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
    set m := min (A0 - R2) (min (A1 - R2) (A2 - R2))
    have hm0 : m ≤ A0 - R2 := min_le_left _ _
    have hm1 : m ≤ A1 - R2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm2 : m ≤ A2 - R2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have h1xy : 0 ≤ 1 - x - y := by linarith
    have hsum_ge : m ≤ (1 - x - y) * (A0 - R2) + x * (A1 - R2) + y * (A2 - R2) := by
      nlinarith
    linarith
  linarith

/-- Full 2D lattice Voronoi covering for arbitrary coordinates `(a0, a1)` and arbitrary `μ ∈ ℝ`
by splitting the unit parallelogram into two congruent triangles. -/
theorem voronoi2_parallelogram {t0 t1 μ : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1) (a0 a1 : ℝ) :
    ∃ k0 k1 : ℤ,
      (a0 - (k0 : ℝ) - (k1 : ℝ) * μ) ^ 2 * t0 + (a1 - (k1 : ℝ)) ^ 2 * t1 ≤
        ((t1 - |μ| * (1 - |μ|) * t0) ^ 2 + t0 * t1) / (4 * t1) := by
  have hnonneg : ∀ (μ' b0 b1 : ℝ), 0 ≤ μ' →
      ∃ k0 k1 : ℤ,
        (b0 - (k0 : ℝ) - (k1 : ℝ) * μ') ^ 2 * t0 + (b1 - (k1 : ℝ)) ^ 2 * t1 ≤
          ((t1 - μ' * (1 - μ') * t0) ^ 2 + t0 * t1) / (4 * t1) := by
    intro μ' b0 b1 _
    let j1 : ℤ := ⌊b1⌋
    let y : ℝ := b1 - (j1 : ℝ)
    have hy0 : 0 ≤ y := sub_nonneg.mpr (Int.floor_le b1)
    have hy1 : y < 1 := by have := Int.lt_floor_add_one b1; dsimp only [y]; linarith
    let c0 : ℝ := b0 - (j1 : ℝ) * μ' - y * μ'
    let j0 : ℤ := ⌊c0⌋
    let x : ℝ := c0 - (j0 : ℝ)
    have hx0 : 0 ≤ x := sub_nonneg.mpr (Int.floor_le c0)
    have hx1 : x < 1 := by have := Int.lt_floor_add_one c0; dsimp only [x]; linarith
    have hx_id : x + μ' * y = b0 - (j0 : ℝ) - (j1 : ℝ) * μ' := by
      dsimp only [x, c0]; ring
    by_cases hxy : x + y ≤ 1
    · obtain ⟨δ0, δ1, hδ⟩ := voronoi2_unit_triangle (μ := μ') ht0 ht1 hx0 hy0 hxy
      refine ⟨j0 + δ0, j1 + δ1, ?_⟩
      have hA : b0 - ((j0 + δ0 : ℤ) : ℝ) - ((j1 + δ1 : ℤ) : ℝ) * μ' =
          x + μ' * y - (δ0 : ℝ) - (δ1 : ℝ) * μ' := by push_cast; linarith
      have hB : b1 - ((j1 + δ1 : ℤ) : ℝ) = y - (δ1 : ℝ) := by push_cast; dsimp only [y]; ring
      rw [hA, hB]
      exact hδ
    · let x' : ℝ := 1 - x
      let y' : ℝ := 1 - y
      have hx'0 : 0 ≤ x' := by dsimp only [x']; linarith
      have hy'0 : 0 ≤ y' := by dsimp only [y']; linarith
      have hxy' : x' + y' ≤ 1 := by dsimp only [x', y']; linarith
      obtain ⟨δ0, δ1, hδ⟩ := voronoi2_unit_triangle (μ := μ') ht0 ht1 hx'0 hy'0 hxy'
      refine ⟨j0 + (1 - δ0), j1 + (1 - δ1), ?_⟩
      have hA : b0 - ((j0 + (1 - δ0) : ℤ) : ℝ) - ((j1 + (1 - δ1) : ℤ) : ℝ) * μ' =
          -(x' + μ' * y' - (δ0 : ℝ) - (δ1 : ℝ) * μ') := by
        push_cast; dsimp only [x', y']; linarith
      have hB : b1 - ((j1 + (1 - δ1) : ℤ) : ℝ) = -(y' - (δ1 : ℝ)) := by
        push_cast; dsimp only [y', y]; ring
      rw [hA, hB, neg_sq, neg_sq]
      exact hδ
  by_cases hμ : 0 ≤ μ
  · rw [abs_of_nonneg hμ]
    exact hnonneg μ a0 a1 hμ
  · have hμ' : 0 ≤ -μ := by linarith
    rw [abs_of_neg (lt_of_not_ge hμ)]
    obtain ⟨k0, k1, hk⟩ := hnonneg (-μ) (-a0) a1 hμ'
    refine ⟨-k0, k1, ?_⟩
    have hA : a0 - ((-k0 : ℤ) : ℝ) - (k1 : ℝ) * μ = -((-a0) - (k0 : ℝ) - (k1 : ℝ) * (-μ)) := by
      push_cast; ring
    rw [hA, neg_sq]
    exact hk

/-- Exact 2D-block Voronoi covering radius squared function (Theorem 3B):
`φ₂(t₀, t₁) := 2 t₀ / (1 + √(1 - t₁ / t₀))`. -/
noncomputable def phi2Voronoi (t0 t1 : ℝ) : ℝ :=
  2 * t0 / (1 + Real.sqrt (1 - t1 / t0))

/-- Exact algebraic equivalence between the circumradius squared `4 R²` of the acute/right
fundamental triangle `(0, u, v)` and the factored formula
`t₀ (t₁ + μ² t₀) (t₁ + (1 - |μ|)² t₀) / (t₀ t₁)`. -/
theorem voronoi2_circumradius_eq {t0 t1 μ : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1) :
    ((t1 - |μ| * (1 - |μ|) * t0) ^ 2 + t0 * t1) / t1 =
      t0 * (t1 + μ ^ 2 * t0) * (t1 + (1 - |μ|) ^ 2 * t0) / (t0 * t1) := by
  have hsq : |μ| ^ 2 = μ ^ 2 := sq_abs μ
  field_simp [ht0.ne', ht1.ne']
  rw [← hsq]
  ring

/-- **Theorem 3B (Part 1 — Sharp `φ₂` Upper Bound on `4 R²`):**
For any Gauss/HKZ-reduced 2D basis (`0 < t₀`, `t₁ ≤ t₀`, `|μ| ≤ 1/2`, `t₀ ≤ t₁ + μ² t₀`),
the circumradius squared satisfies `4 R² ≤ φ₂(t₀, t₁) = 2 t₀ / (1 + √(1 - t₁ / t₀))`. -/
theorem voronoi2_phi2_bound {t0 t1 μ : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hle : t1 ≤ t0) (hμ : |μ| ≤ 1 / 2) (hgauss : t0 ≤ t1 + μ ^ 2 * t0) :
    ((t1 - |μ| * (1 - |μ|) * t0) ^ 2 + t0 * t1) / t1 ≤ phi2Voronoi t0 t1 := by
  set a : ℝ := |μ|
  have ha0 : 0 ≤ a := abs_nonneg μ
  have ha_sq : a ^ 2 = μ ^ 2 := sq_abs μ
  set r : ℝ := Real.sqrt (1 - t1 / t0)
  have hq_le1 : t1 / t0 ≤ 1 := (div_le_one ht0).mpr hle
  have h1mq_nn : 0 ≤ 1 - t1 / t0 := sub_nonneg.mpr hq_le1
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 1 - t1 / t0 := Real.sq_sqrt h1mq_nn
  have ht1_eq : t1 = (1 - r ^ 2) * t0 := by
    have h1 : t1 / t0 = 1 - r ^ 2 := by linarith
    calc t1 = (t1 / t0) * t0 := (div_mul_cancel₀ t1 ht0.ne').symm
      _ = (1 - r ^ 2) * t0 := by rw [h1]
  have h1mq_le_a2 : 1 - t1 / t0 ≤ a ^ 2 := by
    have hdiff : t0 - t1 ≤ a ^ 2 * t0 := by nlinarith
    have hdiv : (t0 - t1) / t0 ≤ a ^ 2 := (div_le_iff₀ ht0).mpr hdiff
    have hsub : (t0 - t1) / t0 = 1 - t1 / t0 := by field_simp [ht0.ne']
    linarith
  have hr_le_a : r ≤ a := by
    rw [← Real.sqrt_sq ha0]
    exact Real.sqrt_le_sqrt h1mq_le_a2
  have hr_le_half : r ≤ 1 / 2 := hr_le_a.trans hμ
  have hs_ge : r * (1 - r) ≤ a * (1 - a) := by
    have hdiff : a * (1 - a) - r * (1 - r) = (a - r) * (1 - a - r) := by ring
    have h1 : 0 ≤ a - r := sub_nonneg.mpr hr_le_a
    have h2 : 0 ≤ 1 - a - r := by linarith
    have hprod : 0 ≤ (a - r) * (1 - a - r) := mul_nonneg h1 h2
    linarith
  have hs_le : a * (1 - a) ≤ 1 / 4 := by nlinarith
  have ha2_le : a ^ 2 ≤ 1 / 4 := by nlinarith
  have ht1_ge34 : (3 / 4 : ℝ) * t0 ≤ t1 := by nlinarith
  have hdiff_nn : 0 ≤ t1 - a * (1 - a) * t0 := by nlinarith
  have hdiff_le : t1 - a * (1 - a) * t0 ≤ (1 - r) * t0 := by
    have h1 : (1 - r ^ 2) - r * (1 - r) = 1 - r := by ring
    nlinarith
  have hsq_le : (t1 - a * (1 - a) * t0) ^ 2 ≤ ((1 - r) * t0) ^ 2 :=
    pow_le_pow_left₀ hdiff_nn hdiff_le 2
  unfold phi2Voronoi
  change ((t1 - a * (1 - a) * t0) ^ 2 + t0 * t1) / t1 ≤ 2 * t0 / (1 + r)
  have h1pr_pos : 0 < 1 + r := by linarith
  rw [div_le_div_iff₀ ht1 h1pr_pos]
  have hid : (((1 - r) * t0) ^ 2 + t0 * ((1 - r ^ 2) * t0)) * (1 + r) =
      2 * t0 * ((1 - r ^ 2) * t0) := by ring
  nlinarith [ht1_eq, hsq_le, hid, h1pr_pos]

/-- **Theorem 3B (Part 2 — Geometric-Mean Dominance `φ₂(t₀, t₁) ≤ 2 √(t₀ t₁)`):**
For all `0 < t₀` and `(3/4) t₀ ≤ t₁ ≤ t₀`, `φ₂(t₀, t₁) ≤ 2 √(t₀ t₁)`. -/
theorem phi2Voronoi_le_two_sqrt {t0 t1 : ℝ} (ht0 : 0 < t0)
    (hlo : (3 / 4 : ℝ) * t0 ≤ t1) (hhi : t1 ≤ t0) :
    phi2Voronoi t0 t1 ≤ 2 * Real.sqrt (t0 * t1) := by
  have ht1 : 0 < t1 := by linarith
  set r : ℝ := Real.sqrt (1 - t1 / t0)
  have h1mq_nn : 0 ≤ 1 - t1 / t0 := sub_nonneg.mpr ((div_le_one ht0).mpr hhi)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 1 - t1 / t0 := Real.sq_sqrt h1mq_nn
  have h1mq_le : 1 - t1 / t0 ≤ 1 / 4 := by
    have : (3 / 4 : ℝ) ≤ t1 / t0 := (le_div_iff₀ ht0).mpr hlo
    linarith
  have hr_le : r ≤ 1 / 2 := by
    have h4 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), ← h4]
    exact Real.sqrt_le_sqrt h1mq_le
  have ht1_eq : t1 = (1 - r ^ 2) * t0 := by
    have h1 : t1 / t0 = 1 - r ^ 2 := by linarith
    calc t1 = (t1 / t0) * t0 := (div_mul_cancel₀ t1 ht0.ne').symm
      _ = (1 - r ^ 2) * t0 := by rw [h1]
  have h1pr_pos : 0 < 1 + r := by linarith
  unfold phi2Voronoi
  change 2 * t0 / (1 + r) ≤ 2 * Real.sqrt (t0 * t1)
  rw [div_le_iff₀ h1pr_pos]
  have hlhs_nn : 0 ≤ 2 * t0 := by linarith
  have hrhs_nn : 0 ≤ 2 * Real.sqrt (t0 * t1) * (1 + r) := by positivity
  rw [← sq_le_sq₀ hlhs_nn hrhs_nn]
  have hsq_rhs : (2 * Real.sqrt (t0 * t1) * (1 + r)) ^ 2 = 4 * (t0 * t1) * (1 + r) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos ht0 ht1).le]; ring
  rw [hsq_rhs, ht1_eq]
  have hpoly : 0 ≤ r * (2 - 2 * r ^ 2 - r ^ 3) := by
    have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
    have hr3 : r ^ 3 ≤ 1 / 8 := by nlinarith
    nlinarith
  have hid : 4 * (t0 * ((1 - r ^ 2) * t0)) * (1 + r) ^ 2 - (2 * t0) ^ 2 =
      4 * t0 ^ 2 * (r * (2 - 2 * r ^ 2 - r ^ 3)) := by ring
  have ht0sq : 0 ≤ 4 * t0 ^ 2 := by positivity
  nlinarith [mul_nonneg ht0sq hpoly, hid]

/-- **Theorem 3B (Combined Gauss-Reduced 2D Voronoi Covering Bound):**
For any Gauss/HKZ-reduced 2D lattice (`0 < t₀`, `t₁ ≤ t₀`, `|μ| ≤ 1/2`, `t₀ ≤ t₁ + μ² t₀`)
and any target coordinates `(a0, a1) ∈ ℝ²`, there exist integer shifts `k0, k1 : ℤ` such that
`4 * ((a0 - k0 - k1 * μ)² * t₀ + (a1 - k1)² * t₁) ≤ φ₂(t₀, t₁) ≤ 2 * √(t₀ * t₁)`. -/
theorem voronoi2_gauss_bound {t0 t1 μ : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hle : t1 ≤ t0) (hμ : |μ| ≤ 1 / 2) (hgauss : t0 ≤ t1 + μ ^ 2 * t0) (a0 a1 : ℝ) :
    ∃ k0 k1 : ℤ,
      4 * ((a0 - (k0 : ℝ) - (k1 : ℝ) * μ) ^ 2 * t0 + (a1 - (k1 : ℝ)) ^ 2 * t1) ≤
        phi2Voronoi t0 t1 ∧
      phi2Voronoi t0 t1 ≤ 2 * Real.sqrt (t0 * t1) := by
  obtain ⟨k0, k1, hk⟩ := voronoi2_parallelogram (μ := μ) ht0 ht1 a0 a1
  have h1 : 4 * ((a0 - (k0 : ℝ) - (k1 : ℝ) * μ) ^ 2 * t0 + (a1 - (k1 : ℝ)) ^ 2 * t1) ≤
      ((t1 - |μ| * (1 - |μ|) * t0) ^ 2 + t0 * t1) / t1 := by
    have h4 : 4 * (((t1 - |μ| * (1 - |μ|) * t0) ^ 2 + t0 * t1) / (4 * t1)) =
        ((t1 - |μ| * (1 - |μ|) * t0) ^ 2 + t0 * t1) / t1 := by
      field_simp [ht1.ne']
    linarith [mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 4)]
  have h2 := voronoi2_phi2_bound ht0 ht1 hle hμ hgauss
  have hlo : (3 / 4 : ℝ) * t0 ≤ t1 := by
    have hsq : μ ^ 2 ≤ 1 / 4 := by
      have := sq_le_sq' (by linarith [abs_nonneg μ]) hμ
      rw [sq_abs] at this; linarith
    nlinarith
  have h3 := phi2Voronoi_le_two_sqrt ht0 hlo hle
  exact ⟨k0, k1, h1.trans h2, h3⟩

/-- **Weighted 2D-Block Voronoi Rounding (`voronoi2_weighted_round`):**
For any `wInner q`-orthogonal pair `(g0, g1)` with `v = g1 + μ • g0`, `t₀ = wNormSq q g0 > 0`,
`t₁ = wNormSq q g1 > 0`, `t₁ ≤ t₀`, `|μ| ≤ 1/2`, and `t₀ ≤ t₁ + μ² t₀`, every target
`a0 • g0 + a1 • g1` admits integer shifts `k0, k1 : ℤ` such that
`4 * wNormSq q ((a0 • g0 + a1 • g1) - k0 • g0 - k1 • v) ≤ φ₂(t₀, t₁) ≤ 2 √(t₀ t₁)`. -/
theorem voronoi2_weighted_round {n : ℕ} {q : Fin n → ℝ} {g0 g1 : Fin n → ℝ} {μ : ℝ}
    (horth : wInner q g0 g1 = 0)
    (ht0 : 0 < wNormSq q g0) (ht1 : 0 < wNormSq q g1)
    (hle : wNormSq q g1 ≤ wNormSq q g0)
    (hμ : |μ| ≤ 1 / 2)
    (hgauss : wNormSq q g0 ≤ wNormSq q g1 + μ ^ 2 * wNormSq q g0)
    (a0 a1 : ℝ) :
    ∃ k0 k1 : ℤ,
      4 * wNormSq q ((a0 • g0 + a1 • g1) - (k0 : ℝ) • g0 - (k1 : ℝ) • (g1 + μ • g0)) ≤
        phi2Voronoi (wNormSq q g0) (wNormSq q g1) ∧
      phi2Voronoi (wNormSq q g0) (wNormSq q g1) ≤
        2 * Real.sqrt (wNormSq q g0 * wNormSq q g1) := by
  obtain ⟨k0, k1, hle1, hle2⟩ :=
    voronoi2_gauss_bound ht0 ht1 hle hμ hgauss a0 a1
  refine ⟨k0, k1, ?_, hle2⟩
  have hvec : (a0 • g0 + a1 • g1) - (k0 : ℝ) • g0 - (k1 : ℝ) • (g1 + μ • g0) =
      (a0 - (k0 : ℝ) - (k1 : ℝ) * μ) • g0 + (a1 - (k1 : ℝ)) • g1 := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hnorm : wNormSq q ((a0 - (k0 : ℝ) - (k1 : ℝ) * μ) • g0 + (a1 - (k1 : ℝ)) • g1) =
      (a0 - (k0 : ℝ) - (k1 : ℝ) * μ) ^ 2 * wNormSq q g0 +
      (a1 - (k1 : ℝ)) ^ 2 * wNormSq q g1 := by
    unfold wNormSq wInner
    have hcross : ∑ i : Fin n, g0 i * g1 i / q i = 0 := horth
    have hsum :
        ∑ i : Fin n,
          ((a0 - (k0 : ℝ) - (k1 : ℝ) * μ) * g0 i + (a1 - (k1 : ℝ)) * g1 i) *
          ((a0 - (k0 : ℝ) - (k1 : ℝ) * μ) * g0 i + (a1 - (k1 : ℝ)) * g1 i) / q i =
        (a0 - (k0 : ℝ) - (k1 : ℝ) * μ) ^ 2 * (∑ i : Fin n, g0 i * g0 i / q i) +
        2 * (a0 - (k0 : ℝ) - (k1 : ℝ) * μ) * (a1 - (k1 : ℝ)) * (∑ i : Fin n, g0 i * g1 i / q i) +
        (a1 - (k1 : ℝ)) ^ 2 * (∑ i : Fin n, g1 i * g1 i / q i) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcross] using hsum
  rw [hvec, hnorm]
  exact hle1

end Voronoi2Theorem3B

/-! ## §2  3D Hermite Inequality (`γ₃³ = 2`) on HKZ-Reduced Dual Bases -/

section Hermite3D

/-- **Elementary 3D Hermite Step (`γ₃³ = 2`):**
Given `t₀, t₁, t₂ > 0`, `|μ| ≤ 1/2`, the 2D HKZ inequalities `t₀ ≤ t₁ + μ² t₀` and `3 t₁ ≤ 4 t₂`,
and the 2D Voronoi shortest-vector inequality
`t₀ ≤ t₂ + ((t₁ - |μ|(1 - |μ|) t₀)² + t₀ t₁) / (4 t₁)`, we have `t₀² ≤ 2 t₁ t₂`. -/
theorem hkz_triple_step_ineq {t0 t1 t2 μ : ℝ} (ht0 : 0 < t0) (ht1 : 0 < t1) (_ht2 : 0 < t2)
    (hμ : |μ| ≤ 1 / 2)
    (hhkz01 : t0 ≤ t1 + μ ^ 2 * t0)
    (hlov12 : 3 * t1 ≤ 4 * t2)
    (hvor02 : t0 ≤ t2 + ((t1 - |μ| * (1 - |μ|) * t0) ^ 2 + t0 * t1) / (4 * t1)) :
    t0 ^ 2 ≤ 2 * t1 * t2 := by
  by_cases hle : t1 ≤ t0
  · set a : ℝ := |μ|
    have ha0 : 0 ≤ a := abs_nonneg μ
    have ha_sq : a ^ 2 = μ ^ 2 := sq_abs μ
    have hs_ge : a ^ 2 ≤ a * (1 - a) := by nlinarith
    have hs_le : a * (1 - a) ≤ 1 / 4 := by nlinarith
    have hlov01 : 3 * t0 ≤ 4 * t1 := by nlinarith
    have hdiff_nn : 0 ≤ t1 - a * (1 - a) * t0 := by nlinarith
    have hdiff_le : t1 - a * (1 - a) * t0 ≤ 2 * t1 - t0 := by nlinarith
    have hsq_le : (t1 - a * (1 - a) * t0) ^ 2 ≤ (2 * t1 - t0) ^ 2 :=
      pow_le_pow_left₀ hdiff_nn hdiff_le 2
    have h4t1 : 0 < 4 * t1 := by linarith
    have hmul : 4 * t0 * t1 ≤ 4 * t1 * t2 + ((t1 - a * (1 - a) * t0) ^ 2 + t0 * t1) := by
      have h1 := mul_le_mul_of_nonneg_left hvor02 h4t1.le
      have h2 : 4 * t1 * (t2 + ((t1 - a * (1 - a) * t0) ^ 2 + t0 * t1) / (4 * t1)) =
          4 * t1 * t2 + ((t1 - a * (1 - a) * t0) ^ 2 + t0 * t1) := by
        field_simp [ht1.ne']
      linarith
    have hid : 4 * t0 * t1 - (2 * t1 - t0) ^ 2 - t0 * t1 - 2 * t0 ^ 2 =
        (4 * t1 - 3 * t0) * (t0 - t1) := by ring
    have hfac_nn : 0 ≤ (4 * t1 - 3 * t0) * (t0 - t1) := by nlinarith
    linarith
  · push Not at hle
    have hsq : t0 ^ 2 < t1 ^ 2 := by nlinarith
    nlinarith

/-- **Full 3-Step HKZ Basis Existence (`exists_hkz3_basis`):**
Every linearly independent family `e : Fin d → Fin n → ℝ` admits a unimodular integer change of
basis `T ∈ GL_d(ℤ)` whose Gram–Schmidt squared lengths `t_j = normSq (gramSchmidt b j)` satisfy:
1. Full 2D HKZ shortest-first reduction (`∃ r : ℤ, |μ_{j+1,j} - r| ≤ 1/2 ∧ t_j ≤ t_{j+1} + (μ_{j+1,j} - r)² t_j`),
2. 2D Hermite / Lovász inequality `3 * t_j ≤ 4 * t_{j+1}` (`γ₂² = 4/3`),
3. 3D Hermite inequality `t_j² ≤ 2 * t_{j+1} * t_{j+2}` (`γ₃³ = 2`). -/
theorem exists_hkz3_basis :
    ∀ {d n : ℕ} (e : Fin d → Fin n → ℝ), LinearIndependent ℝ e →
      ∃ T : Matrix (Fin d) (Fin d) ℤ, |T.det| = 1 ∧
        let b : Fin d → Fin n → ℝ := fun l => ∑ k, (T k l : ℝ) • e k
        (∀ j : Fin d, ∀ hj : j.1 + 1 < d,
          ∃ r : ℤ,
            |gsCoeff b ⟨j.1 + 1, hj⟩ j - (r : ℝ)| ≤ 1 / 2 ∧
            normSq (gramSchmidt b j) ≤
              normSq (gramSchmidt b ⟨j.1 + 1, hj⟩) +
                (gsCoeff b ⟨j.1 + 1, hj⟩ j - (r : ℝ)) ^ 2 * normSq (gramSchmidt b j)) ∧
        (∀ j : Fin d, ∀ hj : j.1 + 1 < d,
          3 * normSq (gramSchmidt b j) ≤ 4 * normSq (gramSchmidt b ⟨j.1 + 1, hj⟩)) ∧
        (∀ j : Fin d, ∀ hj2 : j.1 + 2 < d,
          (normSq (gramSchmidt b j)) ^ 2 ≤
            2 * normSq (gramSchmidt b ⟨j.1 + 1, by omega⟩) *
              normSq (gramSchmidt b ⟨j.1 + 2, hj2⟩)) := by
  intro d
  induction d with
  | zero =>
    intro n e _
    exact ⟨1, by simp, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ m ih =>
    intro n e he
    obtain ⟨x₀, hx₀_ne, hx₀_min⟩ := exists_shortest_lattice_vec he
    have hx₀_prim : Finset.univ.gcd (fun k : Fin (m + 1) => (x₀ k).natAbs) = 1 := by
      set g := Finset.univ.gcd (fun k : Fin (m + 1) => (x₀ k).natAbs)
      have hg_pos : 0 < g := by
        by_contra h0
        have hgz : g = 0 := by omega
        apply hx₀_ne
        funext k
        have hdvd : (0 : ℕ) ∣ (x₀ k).natAbs := hgz ▸ Finset.gcd_dvd (Finset.mem_univ k)
        exact Int.natAbs_eq_zero.mp (zero_dvd_iff.mp hdvd)
      by_contra hne1
      have hg2 : 2 ≤ g := by omega
      let x₁ : Fin (m + 1) → ℤ := fun k => x₀ k / (g : ℤ)
      have hgx₁ : ∀ k, (g : ℤ) * x₁ k = x₀ k := fun k =>
        Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ k)))
      have hx₁_ne : x₁ ≠ 0 := by
        intro h0
        apply hx₀_ne
        funext k
        rw [← hgx₁ k, h0, Pi.zero_apply, mul_zero]
      have hvec : (∑ k, (x₀ k : ℝ) • e k) = (g : ℝ) • (∑ k, (x₁ k : ℝ) • e k) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hgx₁ k]
        push_cast
        rw [mul_smul]
      have hle := hx₀_min x₁ hx₁_ne
      rw [hvec, normSq_smul] at hle
      have hpos : 0 < normSq (∑ k, (x₁ k : ℝ) • e k) := by
        apply normSq_pos
        intro h0
        apply hx₁_ne
        funext k
        have hk := Fintype.linearIndependent_iff.mp he (fun j => (x₁ j : ℝ)) h0 k
        exact Int.cast_eq_zero.mp hk
      have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
      have hg2R : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
      nlinarith
    obtain ⟨U, hU_det, hU_col0⟩ := exists_unimodular_with_first_col (Nat.succ_pos m) x₀ hx₀_prim
    let f : Fin (m + 1) → Fin n → ℝ := fun l => ∑ k, (U k l : ℝ) • e k
    have hf_li : LinearIndependent ℝ f := linearIndependent_mul_unimodular he hU_det
    have hf0_ne : normSq (f 0) ≠ 0 := ne_of_gt (normSq_pos (hf_li.ne_zero 0))
    let α : Fin m → ℝ := fun l => dotVec (f l.succ) (f 0) / normSq (f 0)
    let e' : Fin m → Fin n → ℝ := fun l => f l.succ - α l • f 0
    have he'_orth : ∀ l : Fin m, dotVec (e' l) (f 0) = 0 := by
      intro l
      dsimp only [e', α]
      rw [dotVec_sub_left, dotVec_smul_left]
      change dotVec (f l.succ) (f 0) - dotVec (f l.succ) (f 0) / normSq (f 0) * normSq (f 0) = 0
      rw [div_mul_cancel₀ _ hf0_ne, sub_self]
    have he'_li : LinearIndependent ℝ e' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcomb : (-(∑ l : Fin m, c l * α l)) • f 0 + ∑ l : Fin m, c l • f l.succ = 0 := by
        have h1 : (∑ l : Fin m, c l • e' l) =
            (∑ l : Fin m, c l • f l.succ) - (∑ l : Fin m, c l * α l) • f 0 := by
          dsimp only [e']
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul]
        rw [hc] at h1
        rw [neg_smul, neg_add_eq_zero]
        exact (sub_eq_zero.mp h1.symm).symm
      let c_full : Fin (m + 1) → ℝ := Fin.cons (-(∑ l : Fin m, c l * α l)) c
      have hfull : ∑ i : Fin (m + 1), c_full i • f i = 0 := by
        rw [Fin.sum_univ_succ]
        simpa [c_full] using hcomb
      intro l
      simpa [c_full] using Fintype.linearIndependent_iff.mp hf_li c_full hfull l.succ
    obtain ⟨T', hT'_det, hT'_hkz2, hT'_lov, hT'_hkz3⟩ := ih e' he'_li
    let e_idx : Fin 1 ⊕ Fin m ≃ Fin (m + 1) := finOneSumEquiv m
    let T_block : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.reindex e_idx e_idx (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 T')
    let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := U * T_block
    have hT_block_det : T_block.det = T'.det := by
      dsimp only [T_block]
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    have hT_det : |T.det| = 1 := by
      dsimp only [T]
      rw [Matrix.det_mul, abs_mul, hU_det, hT_block_det, hT'_det, mul_one]
    let b : Fin (m + 1) → Fin n → ℝ := fun l => ∑ k, (T k l : ℝ) • e k
    let b' : Fin m → Fin n → ℝ := fun j => ∑ l, (T' l j : ℝ) • e' l
    have hb_li : LinearIndependent ℝ b := linearIndependent_mul_unimodular he hT_det
    have hb'_li : LinearIndependent ℝ b' := linearIndependent_mul_unimodular he'_li hT'_det
    have hb0 : b 0 = f 0 := by
      have hT_col0 : ∀ k : Fin (m + 1), T k 0 = U k 0 := by
        intro k
        dsimp only [T]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have h00 : T_block 0 0 = 1 := by
          dsimp only [T_block]
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          have : e_idx.symm 0 = Sum.inl 0 := rfl
          rw [this]; simp
        have hs0 : ∀ l : Fin m, T_block l.succ 0 = 0 := by
          intro l
          dsimp only [T_block]
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          have h1 : e_idx.symm l.succ = Sum.inr l := rfl
          have h2 : e_idx.symm 0 = Sum.inl 0 := rfl
          rw [h1, h2]; simp
        simp [h00, hs0]
      dsimp only [b, f]
      exact Finset.sum_congr rfl fun k _ => by rw [hT_col0 k]
    have hx0_vec : ∑ k, (x₀ k : ℝ) • e k = b 0 := by
      rw [hb0]
      dsimp only [f]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h0 : U k 0 = x₀ k := hU_col0 k
      rw [h0]
    have hb_succ : ∀ j : Fin m, b j.succ = ∑ l : Fin m, (T' l j : ℝ) • f l.succ := by
      intro j
      have hT_col : ∀ k : Fin (m + 1), T k j.succ = ∑ l : Fin m, U k l.succ * T' l j := by
        intro k
        dsimp only [T]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have h0j : T_block 0 j.succ = 0 := by
          dsimp only [T_block]
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          have h1 : e_idx.symm 0 = Sum.inl 0 := rfl
          have h2 : e_idx.symm j.succ = Sum.inr j := rfl
          rw [h1, h2]; simp
        have hlj : ∀ l : Fin m, T_block l.succ j.succ = T' l j := by
          intro l
          dsimp only [T_block]
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          have h1 : e_idx.symm l.succ = Sum.inr l := rfl
          have h2 : e_idx.symm j.succ = Sum.inr j := rfl
          rw [h1, h2]; simp
        simp [h0j, hlj]
      dsimp only [b, f]
      simp_rw [hT_col, Int.cast_sum, Int.cast_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_comm, mul_smul]
    have hb_decomp : ∀ j : Fin m, ∃ c : ℝ, b j.succ = b' j + c • b 0 := by
      intro j
      refine ⟨∑ l : Fin m, (T' l j : ℝ) * α l, ?_⟩
      rw [hb_succ j, hb0]
      dsimp only [b', e']
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul]
      abel
    have hb'_orth0 : ∀ j : Fin m, dotVec (b' j) (b 0) = 0 := by
      intro j
      rw [hb0]
      dsimp only [b']
      rw [dotVec_sum_left]
      exact Finset.sum_eq_zero fun l _ => by rw [dotVec_smul_left, he'_orth l, mul_zero]
    have hgs_succ := gramSchmidt_cons_orthog hb_li b' hb_decomp hb'_orth0
    have hgs'_orth0 : ∀ j : Fin m, dotVec (gramSchmidt b' j) (b 0) = 0 := by
      intro j
      obtain ⟨μ, _, _, hgs⟩ := gramSchmidt_mem_span b' j
      rw [hgs, dotVec_sum_left]
      exact Finset.sum_eq_zero fun l _ => by rw [dotVec_smul_left, hb'_orth0 l, mul_zero]
    -- Part 1: Full 2D HKZ shortest-first reduction
    have h2d : ∀ j : Fin (m + 1), ∀ hj : j.1 + 1 < m + 1,
        ∃ r : ℤ,
          |gsCoeff b ⟨j.1 + 1, hj⟩ j - (r : ℝ)| ≤ 1 / 2 ∧
          normSq (gramSchmidt b j) ≤
            normSq (gramSchmidt b ⟨j.1 + 1, hj⟩) +
              (gsCoeff b ⟨j.1 + 1, hj⟩ j - (r : ℝ)) ^ 2 * normSq (gramSchmidt b j) := by
      intro j
      refine Fin.cases ?_ ?_ j
      · intro hj
        have hm1 : 0 < m := by omega
        let i0 : Fin m := ⟨0, hm1⟩
        have hidx1 : (⟨(0 : Fin (m + 1)).1 + 1, hj⟩ : Fin (m + 1)) = i0.succ := rfl
        rw [hidx1, gramSchmidt_zero, hgs_succ i0]
        have hgs0 : gramSchmidt b' i0 = b' i0 := by
          rw [gramSchmidt_eq]
          have hz : (∑ l : Fin m, if l.1 < i0.1 then gsCoeff b' i0 l • gramSchmidt b' l else 0) = 0 :=
            Finset.sum_eq_zero fun l _ => by simp [i0]
          rw [hz, sub_zero]
        rw [hgs0]
        obtain ⟨c₀, hc₀⟩ := hb_decomp i0
        have hcoeff0 : gsCoeff b i0.succ 0 = c₀ := by
          dsimp only [gsCoeff]
          rw [gramSchmidt_zero, hc₀, dotVec_add_left, hb'_orth0 i0, zero_add, dotVec_smul_left]
          have hb0_ne : normSq (b 0) ≠ 0 := by rw [hb0]; exact hf0_ne
          change c₀ * normSq (b 0) / normSq (b 0) = c₀
          exact mul_div_cancel_right₀ c₀ hb0_ne
        rw [hcoeff0]
        let r : ℤ := ⌊c₀ + 1 / 2⌋
        have hrem : |c₀ - (r : ℝ)| ≤ 1 / 2 := by
          rw [abs_le]
          have h1 : (r : ℝ) ≤ c₀ + 1 / 2 := Int.floor_le _
          have h2 : c₀ + 1 / 2 < (r : ℝ) + 1 := Int.lt_floor_add_one _
          constructor <;> linarith
        let xw : Fin (m + 1) → ℤ := fun k => T k i0.succ - r * T k 0
        have hxw_ne : xw ≠ 0 := by
          intro h0
          have hcomb : b i0.succ - (r : ℝ) • b 0 = 0 := by
            dsimp only [b]
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hk : T k i0.succ - r * T k 0 = 0 := congrFun h0 k
            have hkR : (T k i0.succ : ℝ) - (r : ℝ) * (T k 0 : ℝ) = 0 := by exact_mod_cast hk
            rw [← mul_smul, ← sub_smul, hkR, zero_smul]
          let coeff : Fin (m + 1) → ℝ := fun l =>
            if l = i0.succ then 1 else if l = 0 then -(r : ℝ) else 0
          have hlin : ∑ l : Fin (m + 1), coeff l • b l = 0 := by
            rw [Fin.sum_univ_succ]
            have hne0 : (0 : Fin (m + 1)) ≠ i0.succ := (Fin.succ_ne_zero i0).symm
            have hfirst : coeff 0 • b 0 = -(r : ℝ) • b 0 := by simp [coeff, hne0]
            have hrest : ∑ l : Fin m, coeff l.succ • b l.succ = b i0.succ := by
              rw [Finset.sum_eq_single i0]
              · simp [coeff]
              · intro l _ hli
                have h1 : l.succ ≠ i0.succ := fun h => hli (Fin.succ_injective _ h)
                have h2 : l.succ ≠ 0 := Fin.succ_ne_zero l
                simp [coeff, h1, h2]
              · intro hi0'; exact absurd (Finset.mem_univ i0) hi0'
            rw [hfirst, hrest, neg_smul, add_comm, ← sub_eq_add_neg]
            exact hcomb
          have h10 := Fintype.linearIndependent_iff.mp hb_li coeff hlin i0.succ
          simp [coeff] at h10
        have hxw_vec : ∑ k, (xw k : ℝ) • e k = b' i0 + (c₀ - (r : ℝ)) • b 0 := by
          have h1 : ∑ k, (xw k : ℝ) • e k = b i0.succ - (r : ℝ) • b 0 := by
            dsimp only [xw, b]
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            push_cast
            rw [sub_smul, mul_smul]
          rw [h1, hc₀, sub_smul]
          abel
        have hmin := hx₀_min xw hxw_ne
        rw [hx0_vec, hxw_vec, normSq_add, dotVec_smul_right, hb'_orth0 i0, mul_zero, mul_zero,
          add_zero, normSq_smul] at hmin
        exact ⟨r, hrem, hmin⟩
      · intro l hj
        have hl : l.1 + 1 < m := by simp at hj; omega
        have hidx : (⟨l.succ.1 + 1, hj⟩ : Fin (m + 1)) = (⟨l.1 + 1, hl⟩ : Fin m).succ := by
          ext; simp
        rw [hidx, hgs_succ l, hgs_succ ⟨l.1 + 1, hl⟩]
        have hcoeff_eq : gsCoeff b (⟨l.1 + 1, hl⟩ : Fin m).succ l.succ =
            gsCoeff b' ⟨l.1 + 1, hl⟩ l := by
          dsimp only [gsCoeff]
          rw [hgs_succ l]
          obtain ⟨c₁, hc₁⟩ := hb_decomp ⟨l.1 + 1, hl⟩
          rw [hc₁, dotVec_add_left, dotVec_smul_left, dotVec_comm (b 0), hgs'_orth0 l,
            mul_zero, add_zero]
        rw [hcoeff_eq]
        exact hT'_hkz2 l hl
    -- Part 2: Lovász `3 * t_j ≤ 4 * t_{j+1}`
    have hlov : ∀ j : Fin (m + 1), ∀ hj : j.1 + 1 < m + 1,
        3 * normSq (gramSchmidt b j) ≤ 4 * normSq (gramSchmidt b ⟨j.1 + 1, hj⟩) := by
      intro j hj
      obtain ⟨r, hr_abs, hr_hkz⟩ := h2d j hj
      have hsq : (gsCoeff b ⟨j.1 + 1, hj⟩ j - (r : ℝ)) ^ 2 ≤ 1 / 4 := by
        have h := sq_le_sq' (by linarith [abs_nonneg (gsCoeff b ⟨j.1 + 1, hj⟩ j - (r : ℝ))]) hr_abs
        rw [sq_abs] at h; linarith
      have ht0_nn : 0 ≤ normSq (gramSchmidt b j) := normSq_nonneg _
      nlinarith
    -- Part 3: 3D Hermite `t_j² ≤ 2 * t_{j+1} * t_{j+2}`
    have h3d : ∀ j : Fin (m + 1), ∀ hj2 : j.1 + 2 < m + 1,
        (normSq (gramSchmidt b j)) ^ 2 ≤
          2 * normSq (gramSchmidt b ⟨j.1 + 1, by omega⟩) *
            normSq (gramSchmidt b ⟨j.1 + 2, hj2⟩) := by
      intro j
      refine Fin.cases ?_ ?_ j
      · intro hj2
        have hm2 : 1 < m := by omega
        let i0 : Fin m := ⟨0, by omega⟩
        let i1 : Fin m := ⟨1, hm2⟩
        have hidx1 : (⟨(0 : Fin (m + 1)).1 + 1, by omega⟩ : Fin (m + 1)) = i0.succ := rfl
        have hidx2 : (⟨(0 : Fin (m + 1)).1 + 2, hj2⟩ : Fin (m + 1)) = i1.succ := rfl
        rw [hidx1, hidx2, gramSchmidt_zero, hgs_succ i0, hgs_succ i1]
        have hgs0 : gramSchmidt b' i0 = b' i0 := by
          rw [gramSchmidt_eq]
          have hz : (∑ l : Fin m, if l.1 < i0.1 then gsCoeff b' i0 l • gramSchmidt b' l else 0) = 0 :=
            Finset.sum_eq_zero fun l _ => by simp [i0]
          rw [hz, sub_zero]
        have hlov12 : 3 * normSq (gramSchmidt b' i0) ≤ 4 * normSq (gramSchmidt b' i1) :=
          hT'_lov i0 hm2
        -- Obtain 2D HKZ parameter `r` at `(0, 1)`
        obtain ⟨r, hr_abs, hr_hkz⟩ := h2d 0 (by omega)
        obtain ⟨c₀, hc₀⟩ := hb_decomp i0
        obtain ⟨c₁, hc₁⟩ := hb_decomp i1
        have hcoeff0 : gsCoeff b i0.succ 0 = c₀ := by
          dsimp only [gsCoeff]
          rw [gramSchmidt_zero, hc₀, dotVec_add_left, hb'_orth0 i0, zero_add, dotVec_smul_left]
          have hb0_ne : normSq (b 0) ≠ 0 := by rw [hb0]; exact hf0_ne
          change c₀ * normSq (b 0) / normSq (b 0) = c₀
          exact mul_div_cancel_right₀ c₀ hb0_ne
        have hr_hkz' : normSq (b 0) ≤ normSq (b' i0) + (c₀ - (r : ℝ)) ^ 2 * normSq (b 0) := by
          rw [hidx1, gramSchmidt_zero, hgs_succ i0, hgs0, hcoeff0] at hr_hkz
          exact hr_hkz
        have hr_abs' : |c₀ - (r : ℝ)| ≤ 1 / 2 := by
          rw [hidx1, hcoeff0] at hr_abs
          exact hr_abs
        set μ : ℝ := c₀ - (r : ℝ)
        set g0 : Fin n → ℝ := b 0
        set g1 : Fin n → ℝ := b' i0
        set g2 : Fin n → ℝ := gramSchmidt b' i1
        have ht0 : 0 < normSq g0 := normSq_pos (hb_li.ne_zero 0)
        have ht1 : 0 < normSq g1 := by rw [← hgs0]; exact gramSchmidt_normSq_pos hb'_li i0
        have ht2 : 0 < normSq g2 := gramSchmidt_normSq_pos hb'_li i1
        -- Expand `b' i1 = g2 + μ₂₁ • g1`
        set μ21 : ℝ := gsCoeff b' i1 i0
        have hb'1_eq : b' i1 = g2 + μ21 • g1 := by
          have hsum := eq_sum_gramSchmidt b' i1
          have honly : (∑ l : Fin m, if l.1 < i1.1 then gsCoeff b' i1 l • gramSchmidt b' l else 0) =
              μ21 • g1 := by
            rw [Finset.sum_eq_single i0]
            · simp [i0, i1, μ21, g1, hgs0]
            · intro l _ hli0
              have hnot : ¬ l.1 < i1.1 := by
                intro hlt
                exact hli0 (Fin.ext (by dsimp [i0, i1] at hlt ⊢; omega))
              simp [hnot]
            · intro hi0'; exact absurd (Finset.mem_univ i0) hi0'
          rw [honly] at hsum
          exact hsum
        -- Pairwise orthogonality of `g0, g1, g2`
        have h01 : dotVec g1 g0 = 0 := hb'_orth0 i0
        have h02 : dotVec g2 g0 = 0 := hgs'_orth0 i1
        have h12 : dotVec g2 g1 = 0 := by
          rw [← hgs0]
          exact gramSchmidt_orthog hb'_li (by intro h; have := congrArg Fin.val h; simp [i0, i1] at this)
        -- Apply 2D Voronoi rounding to `(c₁, μ21)` with parameter `μ`
        obtain ⟨k0, k1, hpar⟩ := voronoi2_parallelogram (μ := μ) ht0 ht1 c₁ μ21
        -- Construct nonzero integer combination `b 2 - k1 • (b 1 - r • b 0) - k0 • b 0`
        let xw : Fin (m + 1) → ℤ := fun k =>
          T k i1.succ - k1 * (T k i0.succ - r * T k 0) - k0 * T k 0
        have hxw_ne : xw ≠ 0 := by
          intro h0
          have hcomb : b i1.succ - (k1 : ℝ) • b i0.succ + ((k1 * r - k0 : ℤ) : ℝ) • b 0 = 0 := by
            dsimp only [b]
            rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hk : T k i1.succ - k1 * (T k i0.succ - r * T k 0) - k0 * T k 0 = 0 := congrFun h0 k
            have hkR : (T k i1.succ : ℝ) - (k1 : ℝ) * (T k i0.succ : ℝ) +
                ((k1 * r - k0 : ℤ) : ℝ) * (T k 0 : ℝ) = 0 := by
              have h1 : (T k i1.succ : ℝ) - (k1 : ℝ) * ((T k i0.succ : ℝ) - (r : ℝ) * (T k 0 : ℝ)) -
                  (k0 : ℝ) * (T k 0 : ℝ) = 0 := by exact_mod_cast hk
              push_cast
              linarith
            have hsm : ((T k i1.succ : ℝ) • e k - (k1 : ℝ) • ((T k i0.succ : ℝ) • e k)) +
                ((k1 * r - k0 : ℤ) : ℝ) • ((T k 0 : ℝ) • e k) =
                ((T k i1.succ : ℝ) - (k1 : ℝ) * (T k i0.succ : ℝ) +
                  ((k1 * r - k0 : ℤ) : ℝ) * (T k 0 : ℝ)) • e k := by
              ext coord; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [hsm, hkR, zero_smul]
          let coeff : Fin (m + 1) → ℝ := fun l =>
            if l = i1.succ then 1
            else if l = i0.succ then -(k1 : ℝ)
            else if l = 0 then ((k1 * r - k0 : ℤ) : ℝ)
            else 0
          have hlin : ∑ l : Fin (m + 1), coeff l • b l = 0 := by
            rw [Fin.sum_univ_succ]
            have h0_ne1 : (0 : Fin (m + 1)) ≠ i1.succ := (Fin.succ_ne_zero i1).symm
            have h0_ne0 : (0 : Fin (m + 1)) ≠ i0.succ := (Fin.succ_ne_zero i0).symm
            have hfirst : coeff 0 • b 0 = ((k1 * r - k0 : ℤ) : ℝ) • b 0 := by
              simp [coeff, h0_ne1, h0_ne0]
            have hi01_ne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
            have hrest : ∑ l : Fin m, coeff l.succ • b l.succ =
                b i1.succ + (-(k1 : ℝ)) • b i0.succ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1)]
              have h1 : coeff i1.succ • b i1.succ = b i1.succ := by simp [coeff]
              have h2 : ∑ l ∈ Finset.univ.erase i1, coeff l.succ • b l.succ =
                  (-(k1 : ℝ)) • b i0.succ := by
                rw [Finset.sum_eq_single i0]
                · have hne : i0.succ ≠ i1.succ := fun h => hi01_ne (Fin.succ_injective _ h)
                  simp [coeff, hne]
                · intro l hl hli0
                  have hne1 : l.succ ≠ i1.succ := fun h =>
                    (Finset.mem_erase.mp hl).1 (Fin.succ_injective _ h)
                  have hne0 : l.succ ≠ i0.succ := fun h => hli0 (Fin.succ_injective _ h)
                  have hnez : l.succ ≠ 0 := Fin.succ_ne_zero l
                  simp [coeff, hne1, hne0, hnez]
                · intro hi0'; exact absurd (Finset.mem_erase.mpr ⟨hi01_ne, Finset.mem_univ i0⟩) hi0'
              rw [h1, h2]
            rw [hfirst, hrest]
            ext coord
            have hc := congrFun hcomb coord
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc ⊢
            linarith
          have h10 := Fintype.linearIndependent_iff.mp hb_li coeff hlin i1.succ
          simp [coeff] at h10
        have hxw_vec : ∑ k, (xw k : ℝ) • e k =
            g2 + (μ21 - (k1 : ℝ)) • g1 + (c₁ - (k0 : ℝ) - (k1 : ℝ) * μ) • g0 := by
          have h1 : ∑ k, (xw k : ℝ) • e k =
              b i1.succ - (k1 : ℝ) • (b i0.succ - (r : ℝ) • b 0) - (k0 : ℝ) • b 0 := by
            dsimp only [xw, b]
            ext coord
            simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Int.cast_sub, Int.cast_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [h1, hc₁, hc₀, hb'1_eq]
          ext coord
          simp only [g0, g1, g2, μ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hxw_norm : normSq (∑ k, (xw k : ℝ) • e k) =
            normSq g2 + (c₁ - (k0 : ℝ) - (k1 : ℝ) * μ) ^ 2 * normSq g0 +
              (μ21 - (k1 : ℝ)) ^ 2 * normSq g1 := by
          rw [hxw_vec, normSq_add, normSq_add]
          have hd1 : dotVec g2 ((μ21 - (k1 : ℝ)) • g1) = 0 := by
            rw [dotVec_smul_right, h12, mul_zero]
          have hd2 : dotVec (g2 + (μ21 - (k1 : ℝ)) • g1) ((c₁ - (k0 : ℝ) - (k1 : ℝ) * μ) • g0) = 0 := by
            rw [dotVec_add_left, dotVec_smul_left, dotVec_smul_right, dotVec_smul_right,
              h02, h01]
            ring
          rw [hd1, hd2, normSq_smul, normSq_smul]
          ring
        have hmin := hx₀_min xw hxw_ne
        rw [hx0_vec, hxw_norm] at hmin
        have hvor02 : normSq g0 ≤ normSq g2 +
            ((normSq g1 - |μ| * (1 - |μ|) * normSq g0) ^ 2 + normSq g0 * normSq g1) /
              (4 * normSq g1) := by
          linarith
        have hres := hkz_triple_step_ineq ht0 ht1 ht2 hr_abs' hr_hkz' (by rwa [hgs0] at hlov12) hvor02
        simpa [g0, g1, g2, hgs0] using hres
      · intro l hj2
        have hl2 : l.1 + 2 < m := by simp at hj2; omega
        have hidx1 : (⟨l.succ.1 + 1, by omega⟩ : Fin (m + 1)) = (⟨l.1 + 1, by omega⟩ : Fin m).succ := by
          ext; simp
        have hidx2 : (⟨l.succ.1 + 2, hj2⟩ : Fin (m + 1)) = (⟨l.1 + 2, hl2⟩ : Fin m).succ := by
          ext; simp
        rw [hidx1, hidx2, hgs_succ l, hgs_succ ⟨l.1 + 1, by omega⟩, hgs_succ ⟨l.1 + 2, hl2⟩]
        exact hT'_hkz3 l hl2
    exact ⟨T, hT_det, h2d, hlov, h3d⟩

/-! ### Weighted Dual-Flag Existence with Both 2D (`γ₂² = 4/3`) and 3D (`γ₃³ = 2`) HKZ -/

private theorem wProjOff_add' {n : ℕ} (q v x y : Fin n → ℝ) :
    wProjOff q v (x + y) = wProjOff q v x + wProjOff q v y := by
  ext k
  unfold wProjOff wInner
  have hnum : ∑ i : Fin n, (x i + y i) * v i / q i =
      (∑ i : Fin n, x i * v i / q i) + ∑ i : Fin n, y i * v i / q i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hnum]; ring

private theorem wProjOff_smul' {n : ℕ} (q v : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    wProjOff q v (c • x) = c • wProjOff q v x := by
  ext k
  unfold wProjOff wInner
  have hnum : ∑ i : Fin n, (c * x i) * v i / q i = c * ∑ i : Fin n, x i * v i / q i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  rw [hnum]; ring

private theorem wProjOff_sum' {n : ℕ} {ι : Type*} (s : Finset ι) (q v : Fin n → ℝ)
    (f : ι → Fin n → ℝ) :
    wProjOff q v (∑ i ∈ s, f i) = ∑ i ∈ s, wProjOff q v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext k; simp [wProjOff, wInner]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wProjOff_add', ih]

private theorem gramSchmidt_prefix_eq' {n m d : ℕ} (hmd : m ≤ d)
    (e : Fin d → Fin n → ℝ) (i : Fin m) :
    gramSchmidt (fun j : Fin m => e ⟨j.1, by omega⟩) i = gramSchmidt e ⟨i.1, by omega⟩ := by
  have main : ∀ (k : ℕ) (hk : k < m),
      gramSchmidt (fun j : Fin m => e ⟨j.1, by omega⟩) ⟨k, hk⟩ = gramSchmidt e ⟨k, by omega⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      ext coord
      rw [gramSchmidt_apply, gramSchmidt_apply]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.1 < m)]
      have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ j.1 < m),
          (if j.1 < k then
            gsCoeff e ⟨k, by omega⟩ j * gramSchmidt e j coord
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hge : ¬ j.1 < m := (Finset.mem_filter.mp hj).2
        have hnot : ¬ j.1 < k := by omega
        simp [hnot]
      rw [htail, add_zero]
      refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by
          by_cases hji : j.1 < k
          · simp only [hji, ↓reduceIte, gsCoeff]
            rw [ih j.1 hji j.isLt]
          · simp [hji])
  exact main i.1 i.isLt

/-- **Dual-Annihilating Weighted HKZ-3 Flag Existence (`exists_hkz3_flag_weighted_ortho_dual`):**
Direct upgrade of `FlagDispatch.exists_kz_flag_weighted_ortho_dual` that additionally exports the
**3D Hermite inequality (`γ₃³ = 2`)** on every consecutive triple of the first `m` Gram–Schmidt
vectors:
`(wNormSq q (bStar i)) ^ 2 ≤ 2 * wNormSq q (bStar (i + 1)) * wNormSq q (bStar (i + 2))`. -/
theorem exists_hkz3_flag_weighted_ortho_dual {n r m : ℕ} (hn : 2 ≤ n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (_hv : ∀ k, 0 < v k) (hprim : speedGcd v = 1)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (h : Fin r → Fin n → ℤ) :
    ∃ (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)),
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 ∧
      (∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0) ∧
      (∀ ⦃i k : Fin (n - 1)⦄, i < k → wInner q (bStar i) (bStar k) = 0) ∧
      (∀ k : Fin (n - 1),
        wProjOff q (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
          Submodule.span ℝ ((fun i =>
            wProjOff q (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k})) ∧
      (∀ (i : Fin m) (hi : i.1 + 1 < m),
        3 * wNormSq q (bStar ⟨i.1, by omega⟩) ≤ 4 * wNormSq q (bStar ⟨i.1 + 1, by omega⟩)) ∧
      (∀ (i : Fin m) (hi2 : i.1 + 2 < m),
        (wNormSq q (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
          2 * wNormSq q (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq q (bStar ⟨i.1 + 2, by omega⟩)) := by
  have hn1 : 1 ≤ n := by omega
  have hprimZ : Finset.univ.gcd (fun i : Fin n => ((v i : ℤ)).natAbs) = 1 := by
    simpa [speedGcd] using hprim
  obtain ⟨W, hW_det, hW_col0⟩ :=
    exists_unimodular_with_first_col hn1 (fun i => (v i : ℤ)) hprimZ
  let z₀ : Fin (n - 1) → Fin n → ℤ := fun j k => W k ⟨j.1 + 1, by omega⟩
  have hB0_eq : borderedBasis (fun k => (v k : ℝ)) (fun i k => (z₀ i k : ℝ)) =
      (W.map (Int.cast : ℤ → ℝ))ᵀ := by
    ext r₀ c₀
    unfold borderedBasis
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply]
    by_cases hr₀ : r₀.1 = 0
    · simp only [hr₀, ↓reduceDIte]
      have h0 : r₀ = ⟨0, hn1⟩ := Fin.ext hr₀
      rw [h0, hW_col0 c₀]; simp
    · simp only [hr₀, ↓reduceDIte, z₀]
      have hidx : (⟨r₀.1 - 1 + 1, by have := r₀.isLt; omega⟩ : Fin n) = r₀ :=
        Fin.ext (by dsimp; have := r₀.isLt; omega)
      rw [hidx]
  have hB0_det : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z₀ i k : ℝ))).det| = 1 := by
    rw [hB0_eq, Matrix.det_transpose]
    have hmap : (W.map (Int.cast : ℤ → ℝ)).det = (W.det : ℝ) := ((Int.castRingHom ℝ).map_det W).symm
    rw [hmap, ← Int.cast_abs, hW_det, Int.cast_one]
  let A : Matrix (Fin r) (Fin (n - 1)) ℤ := Matrix.of fun a j => ∑ k : Fin n, h a k * z₀ j k
  obtain ⟨U, hU_det, hU_ann⟩ := exists_unimodular_annihilating (r := r) (d := n - 1) (by omega) A
  let z₁ : Fin (n - 1) → Fin n → ℤ := fun l k => ∑ j : Fin (n - 1), U j l * z₀ j k
  have hz₁_ann : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z₁ ⟨j.1, by omega⟩ k = 0 := by
    intro a j
    have h1 := hU_ann a ⟨j.1, by omega⟩
    rw [Matrix.mul_apply] at h1
    have hEq : ∑ k : Fin n, h a k * z₁ ⟨j.1, by omega⟩ k =
        ∑ l : Fin (n - 1), A a l * U l ⟨j.1, by omega⟩ := by
      simp only [z₁, A, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hEq]
    exact h1
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hsq_pos : ∀ k, 0 < Real.sqrt (q k) := fun k => Real.sqrt_pos.mpr (hq k)
  let e₀ : Fin (n - 1) → Fin n → ℝ :=
    fun j k => wProjOff q vR (fun s => (z₀ j s : ℝ)) k / Real.sqrt (q k)
  have he₀_li : LinearIndependent ℝ e₀ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hproj0 : wProjOff q vR (∑ j : Fin (n - 1), c j • (fun s => (z₀ j s : ℝ))) = 0 := by
      ext k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e₀] at hk
      rw [wProjOff_sum']
      simp only [Finset.sum_apply, wProjOff_smul', Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hdiv : (∑ j : Fin (n - 1), c j * wProjOff q vR (fun s => (z₀ j s : ℝ)) k) /
          Real.sqrt (q k) = 0 := by
        rw [Finset.sum_div]; simpa [mul_div_assoc] using hk
      exact (div_eq_zero_iff.mp hdiv).resolve_right (hsq_pos k).ne'
    set y : Fin n → ℝ := ∑ j : Fin (n - 1), c j • (fun s => (z₀ j s : ℝ))
    set α : ℝ := wInner q y vR / wNormSq q vR
    have hy_eq : y = α • vR := by
      ext k
      have hk := congrFun hproj0 k
      simp only [wProjOff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      simp only [Pi.smul_apply, smul_eq_mul]; linarith
    let u : Fin n → ℝ := fun r₀ => if h0 : r₀.1 = 0 then -α else c ⟨r₀.1 - 1, by omega⟩
    have hu_vec : u ᵥ* borderedBasis vR (fun i k => (z₀ i k : ℝ)) = 0 := by
      ext k
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn1⟩ : Fin n))]
      have h0 : u ⟨0, hn1⟩ * borderedBasis vR (fun i k => (z₀ i k : ℝ)) ⟨0, hn1⟩ k = -α * vR k := by
        simp [u, borderedBasis]
      have hrest : ∑ r₀ ∈ Finset.univ.erase (⟨0, hn1⟩ : Fin n),
          u r₀ * borderedBasis vR (fun i k => (z₀ i k : ℝ)) r₀ k = y k := by
        simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_bij (fun r₀ hr₀ => ⟨r₀.1 - 1, by
            have : r₀.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr₀).1 (Fin.ext h0)
            have := r₀.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun r₁ hr₁ r₂ hr₂ h => by
            have h1 : r₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr₁).1 (Fin.ext h0)
            have h2 : r₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr₂).1 (Fin.ext h0)
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun j _ => ⟨⟨j.1 + 1, by omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩,
            Fin.ext (by simp)⟩)
          (fun r₀ hr₀ => by
            have h1 : r₀.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr₀).1 (Fin.ext h0)
            simp [u, borderedBasis, h1])
      rw [h0, hrest, hy_eq, Pi.smul_apply, smul_eq_mul]; ring
    have hu0 : u = 0 := by
      by_contra hne
      have hdet0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨u, hne, hu_vec⟩
      rw [hdet0, abs_zero] at hB0_det; norm_num at hB0_det
    intro j
    have hj := congrFun hu0 ⟨j.1 + 1, by omega⟩
    have hne : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
    simpa [u, hne] using hj
  let e₁ : Fin (n - 1) → Fin n → ℝ := fun l => ∑ j : Fin (n - 1), (U j l : ℝ) • e₀ j
  have he₁_li : LinearIndependent ℝ e₁ := linearIndependent_mul_unimodular he₀_li hU_det
  let e₁_head : Fin m → Fin n → ℝ := fun j => e₁ ⟨j.1, by omega⟩
  have he₁_head_li : LinearIndependent ℝ e₁_head :=
    he₁_li.comp (fun j : Fin m => ⟨j.1, by omega⟩) (fun a b h => Fin.ext (Fin.mk.inj h))
  -- Apply `exists_hkz3_basis` to the first `m` projected vectors!
  obtain ⟨Tm, hTm_det, _, hTm_lov, hTm_hkz3⟩ := exists_hkz3_basis e₁_head he₁_head_li
  let eMR : Fin m ⊕ Fin r ≃ Fin (n - 1) := finSumFinEquiv.trans (finCongr hmr)
  let T_blk : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
    Matrix.reindex eMR eMR (Matrix.fromBlocks Tm 0 0 (1 : Matrix (Fin r) (Fin r) ℤ))
  have hTblk_det : |T_blk.det| = 1 := by
    dsimp only [T_blk]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hTm_det
  have hTblk_head : ∀ (j : Fin (n - 1)) (l : Fin m),
      T_blk j ⟨l.1, by omega⟩ = if hj : j.1 < m then Tm ⟨j.1, hj⟩ l else 0 := by
    intro j l
    dsimp only [T_blk]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hl_eq : eMR.symm ⟨l.1, by omega⟩ = Sum.inl l := by
      apply eMR.injective; apply Fin.ext; simp [eMR, finSumFinEquiv_apply_left]
    rw [hl_eq]
    by_cases hj : j.1 < m
    · have hj_eq : eMR.symm j = Sum.inl ⟨j.1, hj⟩ := by
        apply eMR.injective; apply Fin.ext; simp [eMR, finSumFinEquiv_apply_left]
      rw [hj_eq]; simp [hj]
    · have hj_eq : eMR.symm j = Sum.inr ⟨j.1 - m, by omega⟩ := by
        apply eMR.injective; apply Fin.ext; simp [eMR, finSumFinEquiv_apply_right]; omega
      rw [hj_eq]; simp [hj]
  let T : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ := U * T_blk
  have hT_det : |T.det| = 1 := by
    rw [Matrix.det_mul, abs_mul, hU_det, hTblk_det, mul_one]
  let z : Fin (n - 1) → Fin n → ℤ := fun l k => ∑ j : Fin (n - 1), T j l * z₀ j k
  have hz_eq_z₁ : ∀ l k, z l k = ∑ j : Fin (n - 1), T_blk j l * z₁ j k := by
    intro l k
    simp only [z, z₁, T, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  let e : Fin (n - 1) → Fin n → ℝ := fun l => ∑ j : Fin (n - 1), (T j l : ℝ) • e₀ j
  have he_eq_e₁ : ∀ l, e l = ∑ j : Fin (n - 1), (T_blk j l : ℝ) • e₁ j := by
    intro l; ext k
    simp only [e, e₁, T, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  have he_head_eq : ∀ l : Fin m, e ⟨l.1, by omega⟩ = ∑ j : Fin m, (Tm j l : ℝ) • e₁_head j := by
    intro l
    rw [he_eq_e₁]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (n - 1) => j.1 < m)]
    have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => ¬ j.1 < m),
        (T_blk j ⟨l.1, by omega⟩ : ℝ) • e₁ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hge : ¬ j.1 < m := (Finset.mem_filter.mp hj).2
      rw [hTblk_head j l]; simp [hge]
    rw [htail, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      (fun j hj => by
        have hlt : j.1 < m := (Finset.mem_filter.mp hj).2
        rw [hTblk_head j l]; simp [hlt, e₁_head])
  let bStar : Fin (n - 1) → Fin n → ℝ := fun l k => gramSchmidt e l k * Real.sqrt (q k)
  have he_eq : ∀ (l : Fin (n - 1)) (k : Fin n),
      e l k = wProjOff q vR (fun s => (z l s : ℝ)) k / Real.sqrt (q k) := by
    intro l k
    have hz_eq : (fun s : Fin n => (z l s : ℝ)) =
        ∑ j : Fin (n - 1), (T j l : ℝ) • (fun s : Fin n => (z₀ j s : ℝ)) := by
      ext s; simp [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hz_eq, wProjOff_sum']
    simp only [e, e₀, Finset.sum_apply, wProjOff_smul', Pi.smul_apply, smul_eq_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have he_li : LinearIndependent ℝ e := linearIndependent_mul_unimodular he₀_li hT_det
  have hdet_z : |(borderedBasis vR (fun i k => (z i k : ℝ))).det| = 1 := by
    let BT : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r₀ c₀ =>
      if hr₀ : r₀.1 = 0 then (if c₀.1 = 0 then 1 else 0)
      else if hc₀ : c₀.1 = 0 then 0
      else (T ⟨c₀.1 - 1, by omega⟩ ⟨r₀.1 - 1, by omega⟩ : ℝ)
    have hmul : BT * borderedBasis vR (fun i k => (z₀ i k : ℝ)) =
        borderedBasis vR (fun i k => (z i k : ℝ)) := by
      ext r₀ k
      rw [Matrix.mul_apply]
      by_cases hr₀ : r₀.1 = 0
      · have hterm : ∀ c₀ : Fin n, BT r₀ c₀ * borderedBasis vR (fun i k => (z₀ i k : ℝ)) c₀ k =
            if c₀ = ⟨0, hn1⟩ then vR k else 0 := fun c₀ => by
          by_cases hc₀ : c₀.1 = 0
          · have hc0 : c₀ = ⟨0, hn1⟩ := Fin.ext hc₀
            subst hc0; simp [BT, hr₀, borderedBasis]
          · have hne : c₀ ≠ ⟨0, hn1⟩ := fun h => hc₀ (congrArg Fin.val h)
            simp [BT, hr₀, hc₀, hne]
        simp_rw [hterm]; simp [borderedBasis, hr₀]
      · simp only [borderedBasis, Matrix.of_apply, hr₀, ↓reduceDIte, z, Int.cast_sum, Int.cast_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn1⟩ : Fin n))]
        have h0 : BT r₀ ⟨0, hn1⟩ *
            (if h0 : (⟨0, hn1⟩ : Fin n).1 = 0 then vR else fun k => (z₀ ⟨(⟨0, hn1⟩ : Fin n).1 - 1, by omega⟩ k : ℝ)) k = 0 := by
          simp [BT, hr₀]
        rw [h0, zero_add]
        refine Finset.sum_bij (fun c₀ hc₀ => ⟨c₀.1 - 1, by
            have : c₀.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hc₀).1 (Fin.ext h0)
            have := c₀.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun c₁ hc₁ c₂ hc₂ h => by
            have h1 : c₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hc₁).1 (Fin.ext h0)
            have h2 : c₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hc₂).1 (Fin.ext h0)
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun j _ => ⟨⟨j.1 + 1, by omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩,
            Fin.ext (by simp)⟩)
          (fun c₀ hc₀ => by
            have h1 : c₀.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hc₀).1 (Fin.ext h0)
            simp only [BT, Matrix.of_apply, hr₀, h1, ↓reduceDIte])
    have hBT_det : |BT.det| = 1 := by
      have hsucc : n - 1 + 1 = n := by omega
      let eIdx : Fin (n - 1 + 1) ≃ Fin n := finCongr hsucc
      let BT' : Matrix (Fin (n - 1 + 1)) (Fin (n - 1 + 1)) ℝ := BT.submatrix eIdx eIdx
      have hdet_eq : BT'.det = BT.det := Matrix.det_reindex_self eIdx.symm BT
      rw [← hdet_eq, Matrix.det_succ_row_zero]
      have h0_only : ∀ j : Fin (n - 1 + 1),
          (-1 : ℝ) ^ (j : ℕ) * BT' 0 j * (BT'.submatrix Fin.succ j.succAbove).det =
          if j = 0 then (BT'.submatrix Fin.succ (0 : Fin (n - 1 + 1)).succAbove).det else 0 := by
        intro j
        by_cases hj : j = 0
        · subst hj
          have h00 : BT' 0 0 = 1 := by simp [BT', BT, eIdx]
          simp [h00]
        · have hjv : (eIdx j).1 ≠ 0 := fun h0 => hj (eIdx.injective (Fin.ext (by simpa [eIdx] using h0)))
          have h0j : BT' 0 j = 0 := by
            have h0v : (eIdx 0).1 = 0 := by simp [eIdx]
            simp only [BT', BT, Matrix.submatrix_apply, Matrix.of_apply, h0v, hjv, ↓reduceDIte, ↓reduceIte]
          simp [hj, h0j]
      simp only [h0_only, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsub_eq : BT'.submatrix Fin.succ (0 : Fin (n - 1 + 1)).succAbove =
          (T.map (Int.cast : ℤ → ℝ))ᵀ := by
        ext r₀ c₀
        have hrne : (eIdx r₀.succ).1 ≠ 0 := by simp [eIdx]
        have hcne : (eIdx c₀.succ).1 ≠ 0 := by simp [eIdx]
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, BT', BT, Matrix.of_apply,
          Matrix.transpose_apply, Matrix.map_apply, hrne, hcne, ↓reduceDIte]
        congr 1
      rw [hsub_eq, Matrix.det_transpose]
      have hmap : (T.map (Int.cast : ℤ → ℝ)).det = (T.det : ℝ) := ((Int.castRingHom ℝ).map_det T).symm
      rw [hmap, ← Int.cast_abs, hT_det, Int.cast_one]
    rw [← hmul, Matrix.det_mul, abs_mul, hBT_det, hB0_det, mul_one]
  have hwInner_bStar : ∀ i k : Fin (n - 1),
      wInner q (bStar i) (bStar k) = dotVec (gramSchmidt e i) (gramSchmidt e k) := by
    intro i k; unfold wInner dotVec
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [bStar]
    have hsq : Real.sqrt (q s) * Real.sqrt (q s) = q s := Real.mul_self_sqrt (hq s).le
    calc gramSchmidt e i s * Real.sqrt (q s) * (gramSchmidt e k s * Real.sqrt (q s)) / q s
        = gramSchmidt e i s * gramSchmidt e k s * (Real.sqrt (q s) * Real.sqrt (q s)) / q s := by ring
      _ = gramSchmidt e i s * gramSchmidt e k s := by rw [hsq, mul_div_cancel_right₀ _ (hq s).ne']
  have hwNormSq_bStar : ∀ i : Fin (n - 1), wNormSq q (bStar i) = normSq (gramSchmidt e i) :=
    fun i => hwInner_bStar i i
  have hfun : (fun j : Fin m => e ⟨j.1, by omega⟩) =
      (fun l : Fin m => ∑ j : Fin m, (Tm j l : ℝ) • e₁_head j) := funext he_head_eq
  refine ⟨z, bStar, hdet_z, ?_, ?_, ?_, ?_, ?_⟩
  · intro a l
    have hsum : ∑ k : Fin n, h a k * z ⟨l.1, by omega⟩ k =
        ∑ j : Fin (n - 1), T_blk j ⟨l.1, by omega⟩ * (∑ k : Fin n, h a k * z₁ j k) := by
      simp_rw [hz_eq_z₁, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hTblk_head j l]
    split_ifs with hj
    · rw [hz₁_ann a ⟨j.1, hj⟩, mul_zero]
    · simp
  · intro i k hik
    rw [hwInner_bStar, gramSchmidt_orthog he_li (Fin.ne_of_lt hik)]
  · intro k
    have hdiff_e : e k - gramSchmidt e k =
        ∑ i : Fin (n - 1), if i.1 < k.1 then gsCoeff e k i • gramSchmidt e i else 0 := by
      have h := eq_sum_gramSchmidt e k
      exact (eq_sub_of_add_eq' h.symm).symm
    have hmul_sqrt : wProjOff q vR (fun s => (z k s : ℝ)) - bStar k =
        ∑ i : Fin (n - 1), if i.1 < k.1 then
          gsCoeff e k i • (fun s => gramSchmidt e i s * Real.sqrt (q s)) else 0 := by
      ext s
      have hek : wProjOff q vR (fun m => (z k m : ℝ)) s = e k s * Real.sqrt (q s) := by
        rw [he_eq k s, div_mul_cancel₀ _ (hsq_pos s).ne']
      have hd := congrFun hdiff_e s
      simp only [Pi.sub_apply, Finset.sum_apply] at hd ⊢
      calc wProjOff q vR (fun m => (z k m : ℝ)) s - bStar k s
          = (e k s - gramSchmidt e k s) * Real.sqrt (q s) := by rw [hek]; dsimp [bStar]; ring
        _ = (∑ i : Fin (n - 1), (if i.1 < k.1 then gsCoeff e k i • gramSchmidt e i else 0) s) *
              Real.sqrt (q s) := by rw [hd]
        _ = ∑ i : Fin (n - 1),
              (if i.1 < k.1 then gsCoeff e k i • (fun m => gramSchmidt e i m * Real.sqrt (q m)) else 0) s := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hik : i.1 < k.1 <;> simp [hik, mul_assoc]
    rw [hmul_sqrt]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hik : i.1 < k.1
    · simp only [hik, ↓reduceIte]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨μ, _, hμ0, hgs_span⟩ := gramSchmidt_mem_span e i
      have hvec : (fun s : Fin n => gramSchmidt e i s * Real.sqrt (q s)) =
          ∑ j : Fin (n - 1), μ j • wProjOff q vR (fun m => (z j m : ℝ)) := by
        ext s
        have hgs_s := congrFun hgs_span s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgs_s ⊢
        rw [hgs_s, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [he_eq j s]; field_simp [(hsq_pos s).ne']
      rw [hvec]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hji : j.1 ≤ i.1
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨j, show j < k from Fin.lt_def.mpr (by omega), rfl⟩
      · rw [hμ0 j (by omega), zero_smul]; exact Submodule.zero_mem _
    · simp only [hik, ↓reduceIte]; exact Submodule.zero_mem _
  · intro i hi
    rw [hwNormSq_bStar, hwNormSq_bStar]
    have hpre1 := gramSchmidt_prefix_eq' (by omega : m ≤ n - 1) e i
    have hpre2 := gramSchmidt_prefix_eq' (by omega : m ≤ n - 1) e ⟨i.1 + 1, hi⟩
    rw [← hpre1, ← hpre2, hfun]
    exact hTm_lov i hi
  · intro i hi2
    rw [hwNormSq_bStar, hwNormSq_bStar, hwNormSq_bStar]
    have hpre0 := gramSchmidt_prefix_eq' (by omega : m ≤ n - 1) e i
    have hpre1 := gramSchmidt_prefix_eq' (by omega : m ≤ n - 1) e ⟨i.1 + 1, by omega⟩
    have hpre2 := gramSchmidt_prefix_eq' (by omega : m ≤ n - 1) e ⟨i.1 + 2, hi2⟩
    rw [← hpre0, ← hpre1, ← hpre2, hfun]
    exact hTm_hkz3 i hi2

/-- **Unconditional Weighted HKZ-3 Flag Existence (`r = 0`, `exists_hkz3_flag_weighted`):**
Direct upgrade of `FlagDispatch.exists_kz_flag_weighted` with the 3D Hermite inequality
`(wNormSq q (bStar i)) ^ 2 ≤ 2 * wNormSq q (bStar (i + 1)) * wNormSq q (bStar (i + 2))`. -/
theorem exists_hkz3_flag_weighted {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (hprim : speedGcd v = 1)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) :
    ∃ (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)),
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 ∧
      (∀ ⦃i k : Fin (n - 1)⦄, i < k → wInner q (bStar i) (bStar k) = 0) ∧
      (∀ k : Fin (n - 1),
        wProjOff q (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
          Submodule.span ℝ ((fun i =>
            wProjOff q (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k})) ∧
      (∀ (i : Fin (n - 1)) (h : i.1 + 1 < n - 1),
        3 * wNormSq q (bStar i) ≤ 4 * wNormSq q (bStar ⟨i.1 + 1, h⟩)) ∧
      (∀ (i : Fin (n - 1)) (h2 : i.1 + 2 < n - 1),
        (wNormSq q (bStar i)) ^ 2 ≤
          2 * wNormSq q (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq q (bStar ⟨i.1 + 2, h2⟩)) := by
  obtain ⟨z, bStar, hdet, _, horth, hspan, hlov, h3d⟩ :=
    exists_hkz3_flag_weighted_ortho_dual hn (r := 0) (m := n - 1) (by omega)
      v hv hprim q hq Fin.elim0
  exact ⟨z, bStar, hdet, horth, hspan, hlov, h3d⟩

/-- **Weighted 3D Hermite Triple Inequality (`hkz_triple_ineq`):**
Standalone weighted form of `γ₃³ = 2` for any HKZ-reduced projected triple `(bStar i, bStar (i+1), bStar (i+2))`
satisfying 2D HKZ shortest-first reduction at `(i, i+1)`, Lovász at `(i+1, i+2)`, and the 2D Voronoi
shortest-vector bound at `(i, i+2)` in the `wInner q` metric. -/
theorem hkz_triple_ineq {n m : ℕ} (q : Fin n → ℝ) (bStar : Fin m → Fin n → ℝ)
    (i : Fin m) (hi2 : i.1 + 2 < m) (μ : ℝ)
    (ht0 : 0 < wNormSq q (bStar i))
    (ht1 : 0 < wNormSq q (bStar ⟨i.1 + 1, by omega⟩))
    (ht2 : 0 < wNormSq q (bStar ⟨i.1 + 2, hi2⟩))
    (hμ : |μ| ≤ 1 / 2)
    (hhkz01 : wNormSq q (bStar i) ≤
      wNormSq q (bStar ⟨i.1 + 1, by omega⟩) + μ ^ 2 * wNormSq q (bStar i))
    (hlov12 : 3 * wNormSq q (bStar ⟨i.1 + 1, by omega⟩) ≤
      4 * wNormSq q (bStar ⟨i.1 + 2, hi2⟩))
    (hvor02 : wNormSq q (bStar i) ≤
      wNormSq q (bStar ⟨i.1 + 2, hi2⟩) +
        ((wNormSq q (bStar ⟨i.1 + 1, by omega⟩) - |μ| * (1 - |μ|) * wNormSq q (bStar i)) ^ 2 +
          wNormSq q (bStar i) * wNormSq q (bStar ⟨i.1 + 1, by omega⟩)) /
          (4 * wNormSq q (bStar ⟨i.1 + 1, by omega⟩))) :
    (wNormSq q (bStar i)) ^ 2 ≤
      2 * wNormSq q (bStar ⟨i.1 + 1, by omega⟩) * wNormSq q (bStar ⟨i.1 + 2, hi2⟩) :=
  hkz_triple_step_ineq ht0 ht1 ht2 hμ hhkz01 hlov12 hvor02

end Hermite3D

/-! ## §3  Exact Single-Block HKZ-3 Extremal Theorem -/

section SingleBlockHKZ3

/-- Canonical backward HKZ-3 extremal sequence:
`z 0 = 1`, `z 1 = 4 / 3`, `z (k + 2) = √(2 * z (k + 1) * z k)`. -/
noncomputable def hkz3Seq : ℕ → ℝ
  | 0 => 1
  | 1 => 4 / 3
  | k + 2 => Real.sqrt (2 * hkz3Seq (k + 1) * hkz3Seq k)

theorem hkz3Seq_pos : ∀ k : ℕ, 0 < hkz3Seq k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [hkz3Seq]
    | 1 => norm_num [hkz3Seq]
    | k + 2 =>
      rw [hkz3Seq]
      exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (ih (k + 1) (by omega)))
        (ih k (by omega)))

theorem hkz3Seq_sq (k : ℕ) : (hkz3Seq (k + 2)) ^ 2 = 2 * hkz3Seq (k + 1) * hkz3Seq k := by
  rw [hkz3Seq]
  exact Real.sq_sqrt (mul_pos (mul_pos (by norm_num) (hkz3Seq_pos (k + 1))) (hkz3Seq_pos k)).le

/-- Exact extremal HKZ-3 vector of length `m` (reversed `hkz3Seq`):
`y_i = hkz3Seq (m - 1 - i)`, satisfying `3 y_{m-2} = 4 y_{m-1}` and `y_i² = 2 y_{i+1} y_{i+2}`. -/
noncomputable def hkz3Vec (m : ℕ) (i : Fin m) : ℝ :=
  hkz3Seq (m - 1 - i.1)

theorem hkz3Vec_pos {m : ℕ} (i : Fin m) : 0 < hkz3Vec m i :=
  hkz3Seq_pos _

theorem hkz3Vec_last2 {m : ℕ} (hm : 2 ≤ m) :
    3 * hkz3Vec m ⟨m - 2, by omega⟩ = 4 * hkz3Vec m ⟨m - 1, by omega⟩ := by
  unfold hkz3Vec
  have h1 : m - 1 - (m - 2) = 1 := by omega
  have h0 : m - 1 - (m - 1) = 0 := by omega
  rw [h1, h0]
  norm_num [hkz3Seq]

theorem hkz3Vec_triple {m : ℕ} (i : Fin m) (hi2 : i.1 + 2 < m) :
    (hkz3Vec m i) ^ 2 = 2 * hkz3Vec m ⟨i.1 + 1, by omega⟩ * hkz3Vec m ⟨i.1 + 2, hi2⟩ := by
  unfold hkz3Vec
  have h1 : m - 1 - i.1 = (m - 1 - (i.1 + 2)) + 2 := by omega
  have h2 : m - 1 - (i.1 + 1) = (m - 1 - (i.1 + 2)) + 1 := by omega
  rw [h1, h2]
  exact hkz3Seq_sq (m - 1 - (i.1 + 2))

/-- Exact single-block HKZ-3 pooling constant `C_HKZ3(m) = (∑ y_i)^m / ∏ y_i`. -/
noncomputable def hkz3BlockConst (m : ℕ) : ℝ :=
  (∑ i : Fin m, hkz3Vec m i) ^ m / ∏ i : Fin m, hkz3Vec m i

theorem hkz3BlockConst_pos (m : ℕ) : 0 < hkz3BlockConst m := by
  unfold hkz3BlockConst
  cases m with
  | zero => simp
  | succ m₀ =>
    have hsum : 0 < ∑ i : Fin (m₀ + 1), hkz3Vec (m₀ + 1) i :=
      Finset.sum_pos (fun i _ => hkz3Vec_pos i) ⟨⟨0, Nat.succ_pos m₀⟩, Finset.mem_univ _⟩
    have hprod : 0 < ∏ i : Fin (m₀ + 1), hkz3Vec (m₀ + 1) i :=
      Finset.prod_pos fun i _ => hkz3Vec_pos i
    exact div_pos (pow_pos hsum _) hprod

theorem hkz3BlockConst_one : hkz3BlockConst 1 = 1 := by
  simp [hkz3BlockConst, hkz3Vec, hkz3Seq]

/-- Strict weighted Cauchy–Schwarz inequality for non-constant positive ratios:
`(∑ w_i)² < (∑ w_i r_i) (∑ w_i / r_i)`. -/
private theorem strict_cauchy_schwarz_pos {m : ℕ} (w r : Fin m → ℝ)
    (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 < r i)
    (hnc : ∃ i j : Fin m, r i ≠ r j) :
    (∑ i : Fin m, w i) ^ 2 < (∑ i : Fin m, w i * r i) * (∑ i : Fin m, w i / r i) := by
  let term : Fin m → Fin m → ℝ := fun i j => w i * w j * (r i - r j) ^ 2 / (r i * r j)
  have hterm_nn : ∀ i j : Fin m, 0 ≤ term i j := fun i j => by
    dsimp only [term]
    exact div_nonneg (mul_nonneg (mul_nonneg (hw i).le (hw j).le) (sq_nonneg _))
      (mul_pos (hr i) (hr j)).le
  rcases hnc with ⟨i₀, j₀, hne⟩
  have hterm_pos : 0 < term i₀ j₀ := by
    dsimp only [term]
    exact div_pos (mul_pos (mul_pos (hw i₀) (hw j₀)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
      (mul_pos (hr i₀) (hr j₀))
  have hsum_pos : 0 < ∑ i : Fin m, ∑ j : Fin m, term i j := by
    have hinner : 0 < ∑ j : Fin m, term i₀ j :=
      lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun j _ => hterm_nn i₀ j) (Finset.mem_univ j₀))
    exact lt_of_lt_of_le hinner
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j)
        (Finset.mem_univ i₀))
  have hexpand :
      ∑ i : Fin m, ∑ j : Fin m, term i j =
        2 * ((∑ i : Fin m, w i * r i) * (∑ j : Fin m, w j / r j) - (∑ i : Fin m, w i) ^ 2) := by
    have hpt : ∀ i j : Fin m,
        term i j = (w i * r i) * (w j / r j) + (w i / r i) * (w j * r j) - 2 * (w i * w j) := by
      intro i j
      dsimp only [term]
      field_simp [(hr i).ne', (hr j).ne']
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

/-- Local minimality predicate for the single-block HKZ-3 problem on `Fin m`. -/
private def IsLocalMinHKZ3 {m : ℕ} (tStar : Fin m → ℝ) : Prop :=
  (∀ i, 0 < tStar i) ∧
  (∀ (i : Fin m) (h : i.1 + 1 < m), 3 * tStar i ≤ 4 * tStar ⟨i.1 + 1, h⟩) ∧
  (∀ (i : Fin m) (h : i.1 + 2 < m),
    (tStar i) ^ 2 ≤ 2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) ∧
  ∃ δ : ℝ, 0 < δ ∧
    ∀ t' : Fin m → ℝ,
      (∀ i, |t' i - tStar i| ≤ δ) →
      (∑ i : Fin m, t' i = ∑ i : Fin m, tStar i) →
      (∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t' i ≤ 4 * t' ⟨i.1 + 1, h⟩) →
      (∀ (i : Fin m) (h : i.1 + 2 < m),
        (t' i) ^ 2 ≤ 2 * t' ⟨i.1 + 1, by omega⟩ * t' ⟨i.1 + 2, h⟩) →
      ∏ i : Fin m, tStar i ≤ ∏ i : Fin m, t' i

/-- Step 1 of the single-block HKZ-3 theorem: at any local minimizer `tStar`, every prefix average
is at least the overall average: `(s + 1) * S ≤ m * ∑_{i ≤ s} tStar_i`. -/
private theorem prefix_avg_ge_of_local_min {m : ℕ} {tStar : Fin m → ℝ}
    (hmin : IsLocalMinHKZ3 tStar) (s : Fin m) (hs : s.1 + 1 < m) :
    ((s.1 + 1 : ℕ) : ℝ) * (∑ i : Fin m, tStar i) ≤
      (m : ℝ) * ∑ i ∈ Finset.Iic s, tStar i := by
  rcases hmin with ⟨ht_pos, ht2, ht3, δ, hδ_pos, hloc⟩
  set S : ℝ := ∑ i : Fin m, tStar i
  set S₁ : ℝ := ∑ i ∈ Finset.Iic s, tStar i
  set S₂ : ℝ := ∑ i ∈ (Finset.Iic s)ᶜ, tStar i
  have hsR_ne : (Finset.Iic s)ᶜ.Nonempty := by
    refine ⟨⟨s.1 + 1, hs⟩, ?_⟩
    simp only [Finset.mem_compl, Finset.mem_Iic]
    change ¬ (s.1 + 1 ≤ s.1); omega
  have hS₁_pos : 0 < S₁ := Finset.sum_pos (fun i _ => ht_pos i) ⟨s, Finset.mem_Iic.mpr le_rfl⟩
  have hS₂_pos : 0 < S₂ := Finset.sum_pos (fun i _ => ht_pos i) hsR_ne
  have hS_eq : S₁ + S₂ = S := by
    dsimp only [S₁, S₂, S]
    rw [add_comm]
    exact Finset.sum_compl_add_sum (Finset.Iic s) tStar
  have hS_pos : 0 < S := by linarith
  by_contra hlt
  push Not at hlt
  -- Choose tiny `u > 0` so `t' i = (1 - u/S₁) tStar i` (i ≤ s), `(1 + u/S₂) tStar i` (i > s) is within `δ`
  set u : ℝ := min (S₁ / 2) (min (δ * S₁ / (2 * S)) (δ * S₂ / (2 * S)))
  have hu_pos : 0 < u := lt_min (by linarith) (lt_min (div_pos (mul_pos hδ_pos hS₁_pos) (by linarith))
    (div_pos (mul_pos hδ_pos hS₂_pos) (by linarith)))
  have hu_S₁ : u ≤ S₁ / 2 := min_le_left _ _
  have hu_d1 : u ≤ δ * S₁ / (2 * S) := (min_le_right _ _).trans (min_le_left _ _)
  have hu_d2 : u ≤ δ * S₂ / (2 * S) := (min_le_right _ _).trans (min_le_right _ _)
  have hf1_pos : 0 < 1 - u / S₁ := by
    have : u / S₁ ≤ 1 / 2 := (div_le_iff₀ hS₁_pos).mpr (by linarith)
    linarith
  have hf1_lt1 : 1 - u / S₁ < 1 := by
    have : 0 < u / S₁ := div_pos hu_pos hS₁_pos
    linarith
  have hf2_gt1 : 1 < 1 + u / S₂ := by
    have : 0 < u / S₂ := div_pos hu_pos hS₂_pos
    linarith
  let t' : Fin m → ℝ := fun i => if i ≤ s then (1 - u / S₁) * tStar i else (1 + u / S₂) * tStar i
  have ht'_close : ∀ i : Fin m, |t' i - tStar i| ≤ δ := by
    intro i
    have hti_le : tStar i ≤ S := Finset.single_le_sum (fun j _ => (ht_pos j).le) (Finset.mem_univ i)
    by_cases his : i ≤ s
    · simp only [t', his, ↓reduceIte]
      have hdiff : (1 - u / S₁) * tStar i - tStar i = -(u / S₁ * tStar i) := by ring
      rw [hdiff, abs_neg, abs_of_pos (mul_pos (div_pos hu_pos hS₁_pos) (ht_pos i))]
      have h1 : u / S₁ ≤ δ / (2 * S) := by
        rw [div_le_iff₀ hS₁_pos]
        calc u ≤ δ * S₁ / (2 * S) := hu_d1
          _ = δ / (2 * S) * S₁ := by ring
      calc u / S₁ * tStar i ≤ (δ / (2 * S)) * S :=
            mul_le_mul h1 hti_le (ht_pos i).le (div_nonneg hδ_pos.le (by linarith))
        _ = δ / 2 := by field_simp [hS_pos.ne']
        _ ≤ δ := by linarith
    · simp only [t', his, ↓reduceIte]
      have hdiff : (1 + u / S₂) * tStar i - tStar i = u / S₂ * tStar i := by ring
      rw [hdiff, abs_of_pos (mul_pos (div_pos hu_pos hS₂_pos) (ht_pos i))]
      have h1 : u / S₂ ≤ δ / (2 * S) := by
        rw [div_le_iff₀ hS₂_pos]
        calc u ≤ δ * S₂ / (2 * S) := hu_d2
          _ = δ / (2 * S) * S₂ := by ring
      calc u / S₂ * tStar i ≤ (δ / (2 * S)) * S :=
            mul_le_mul h1 hti_le (ht_pos i).le (div_nonneg hδ_pos.le (by linarith))
        _ = δ / 2 := by field_simp [hS_pos.ne']
        _ ≤ δ := by linarith
  have ht'_sum : ∑ i : Fin m, t' i = S := by
    rw [← Finset.sum_compl_add_sum (Finset.Iic s)]
    have hL : ∑ i ∈ Finset.Iic s, t' i = (1 - u / S₁) * S₁ := by
      have hpt : ∀ i ∈ Finset.Iic s, t' i = (1 - u / S₁) * tStar i := fun i hi => by
        simp [t', Finset.mem_Iic.mp hi]
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    have hR : ∑ i ∈ (Finset.Iic s)ᶜ, t' i = (1 + u / S₂) * S₂ := by
      have hpt : ∀ i ∈ (Finset.Iic s)ᶜ, t' i = (1 + u / S₂) * tStar i := fun i hi => by
        have hni : ¬ i ≤ s := by simpa using hi
        simp [t', hni]
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    rw [hL, hR]
    field_simp [hS₁_pos.ne', hS₂_pos.ne']
    linarith [hS_eq]
  have ht'_2 : ∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t' i ≤ 4 * t' ⟨i.1 + 1, h⟩ := by
    intro i h
    have hbase := ht2 i h
    by_cases h1 : i ≤ s <;> by_cases h2 : (⟨i.1 + 1, h⟩ : Fin m) ≤ s
    · simp only [t', h1, h2, ↓reduceIte]; nlinarith
    · simp only [t', h1, h2, ↓reduceIte]
      have : 3 * ((1 - u / S₁) * tStar i) ≤ 3 * tStar i := by nlinarith [ht_pos i]
      have : 4 * tStar ⟨i.1 + 1, h⟩ ≤ 4 * ((1 + u / S₂) * tStar ⟨i.1 + 1, h⟩) := by
        nlinarith [ht_pos ⟨i.1 + 1, h⟩]
      linarith
    · exfalso; exact h1 (le_trans (Nat.le_succ i.1) h2)
    · simp only [t', h1, h2, ↓reduceIte]; nlinarith
  have ht'_3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (t' i) ^ 2 ≤ 2 * t' ⟨i.1 + 1, by omega⟩ * t' ⟨i.1 + 2, h⟩ := by
    intro i h
    have hbase := ht3 i h
    by_cases h0 : i ≤ s <;> by_cases h1 : (⟨i.1 + 1, by omega⟩ : Fin m) ≤ s <;>
        by_cases h2 : (⟨i.1 + 2, h⟩ : Fin m) ≤ s
    · simp only [t', h0, h1, h2, ↓reduceIte]
      have : ((1 - u / S₁) * tStar i) ^ 2 = (1 - u / S₁) ^ 2 * (tStar i) ^ 2 := by ring
      have : 2 * ((1 - u / S₁) * tStar ⟨i.1 + 1, by omega⟩) *
          ((1 - u / S₁) * tStar ⟨i.1 + 2, h⟩) =
          (1 - u / S₁) ^ 2 * (2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) := by ring
      nlinarith [sq_nonneg (1 - u / S₁)]
    · simp only [t', h0, h1, h2, ↓reduceIte]
      have hfac : (1 - u / S₁) ^ 2 ≤ (1 - u / S₁) * (1 + u / S₂) := by nlinarith
      calc ((1 - u / S₁) * tStar i) ^ 2 = (1 - u / S₁) ^ 2 * (tStar i) ^ 2 := by ring
        _ ≤ (1 - u / S₁) * (1 + u / S₂) * (tStar i) ^ 2 :=
            mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
        _ ≤ (1 - u / S₁) * (1 + u / S₂) * (2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) :=
            mul_le_mul_of_nonneg_left hbase (mul_pos hf1_pos (by linarith)).le
        _ = 2 * ((1 - u / S₁) * tStar ⟨i.1 + 1, by omega⟩) *
              ((1 + u / S₂) * tStar ⟨i.1 + 2, h⟩) := by ring
    · exfalso; exact h1 (le_trans (Nat.le_succ (i.1 + 1)) h2)
    · simp only [t', h0, h1, h2, ↓reduceIte]
      have hfac : (1 - u / S₁) ^ 2 ≤ (1 + u / S₂) ^ 2 := by nlinarith
      calc ((1 - u / S₁) * tStar i) ^ 2 = (1 - u / S₁) ^ 2 * (tStar i) ^ 2 := by ring
        _ ≤ (1 + u / S₂) ^ 2 * (tStar i) ^ 2 := mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
        _ ≤ (1 + u / S₂) ^ 2 * (2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) :=
            mul_le_mul_of_nonneg_left hbase (sq_nonneg _)
        _ = 2 * ((1 + u / S₂) * tStar ⟨i.1 + 1, by omega⟩) *
              ((1 + u / S₂) * tStar ⟨i.1 + 2, h⟩) := by ring
    · exfalso; exact h0 (le_trans (Nat.le_succ i.1) h1)
    · exfalso; exact h0 (le_trans (Nat.le_succ i.1) h1)
    · exfalso; exact h0 (le_trans (by omega : i.1 ≤ i.1 + 2) h2)
    · simp only [t', h0, h1, h2, ↓reduceIte]
      have : ((1 + u / S₂) * tStar i) ^ 2 = (1 + u / S₂) ^ 2 * (tStar i) ^ 2 := by ring
      have : 2 * ((1 + u / S₂) * tStar ⟨i.1 + 1, by omega⟩) *
          ((1 + u / S₂) * tStar ⟨i.1 + 2, h⟩) =
          (1 + u / S₂) ^ 2 * (2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) := by ring
      nlinarith [sq_nonneg (1 + u / S₂)]
  have hopt := hloc t' ht'_close ht'_sum ht'_2 ht'_3
  -- Compute `∏ t' = (1 - u/S₁)^(s+1) * (1 + u/S₂)^(m-1-s) * ∏ tStar`
  have hcardL : (Finset.Iic s).card = s.1 + 1 := by
    have hbij : (Finset.Iic s).card = (Finset.range (s.1 + 1)).card := by
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => by
          have hxs : x ≤ s := Finset.mem_Iic.mp hx
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hxs))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_Iic.mpr (show k ≤ s.1 from Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), rfl⟩)
    rw [hbij, Finset.card_range]
  have hcardR : (Finset.Iic s)ᶜ.card = m - (s.1 + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, hcardL]
  have hprod_eq : ∏ i : Fin m, t' i =
      (1 - u / S₁) ^ (s.1 + 1) * (1 + u / S₂) ^ (m - (s.1 + 1)) * ∏ i : Fin m, tStar i := by
    rw [← Finset.prod_compl_mul_prod (Finset.Iic s) t',
        ← Finset.prod_compl_mul_prod (Finset.Iic s) tStar]
    have hL : ∏ i ∈ Finset.Iic s, t' i = (1 - u / S₁) ^ (s.1 + 1) * ∏ i ∈ Finset.Iic s, tStar i := by
      have hpt : ∀ i ∈ Finset.Iic s, t' i = (1 - u / S₁) * tStar i := fun i hi => by
        simp [t', Finset.mem_Iic.mp hi]
      rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_const, hcardL]
    have hR : ∏ i ∈ (Finset.Iic s)ᶜ, t' i =
        (1 + u / S₂) ^ (m - (s.1 + 1)) * ∏ i ∈ (Finset.Iic s)ᶜ, tStar i := by
      have hpt : ∀ i ∈ (Finset.Iic s)ᶜ, t' i = (1 + u / S₂) * tStar i := fun i hi => by
        have hni : ¬ i ≤ s := by simpa using hi
        simp [t', hni]
      rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_const, hcardR]
    rw [hL, hR]; ring
  have hprod_pos : 0 < ∏ i : Fin m, tStar i := Finset.prod_pos fun i _ => ht_pos i
  -- One-line `add_one_le_exp` contradiction!
  have hexp1 : (1 - u / S₁) ^ (s.1 + 1) ≤ Real.exp (-((s.1 + 1 : ℕ) : ℝ) * (u / S₁)) := by
    have h1 : 1 - u / S₁ ≤ Real.exp (-(u / S₁)) := by linarith [Real.add_one_le_exp (-(u / S₁))]
    calc (1 - u / S₁) ^ (s.1 + 1)
        ≤ (Real.exp (-(u / S₁))) ^ (s.1 + 1) := pow_le_pow_left₀ hf1_pos.le h1 _
      _ = Real.exp (-((s.1 + 1 : ℕ) : ℝ) * (u / S₁)) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
  have hexp2 : (1 + u / S₂) ^ (m - (s.1 + 1)) ≤ Real.exp (((m - (s.1 + 1) : ℕ) : ℝ) * (u / S₂)) := by
    have h2 : 1 + u / S₂ ≤ Real.exp (u / S₂) := by linarith [Real.add_one_le_exp (u / S₂)]
    calc (1 + u / S₂) ^ (m - (s.1 + 1))
        ≤ (Real.exp (u / S₂)) ^ (m - (s.1 + 1)) := pow_le_pow_left₀ (by linarith) h2 _
      _ = Real.exp (((m - (s.1 + 1) : ℕ) : ℝ) * (u / S₂)) := by
          rw [← Real.exp_natCast_mul]
  have hexp_neg : -((s.1 + 1 : ℕ) : ℝ) * (u / S₁) + ((m - (s.1 + 1) : ℕ) : ℝ) * (u / S₂) < 0 := by
    have hsub : ((m - (s.1 + 1) : ℕ) : ℝ) = (m : ℝ) - ((s.1 + 1 : ℕ) : ℝ) :=
      Nat.cast_sub (by omega)
    rw [hsub]
    have hnum : ((m : ℝ) - ((s.1 + 1 : ℕ) : ℝ)) * S₁ - ((s.1 + 1 : ℕ) : ℝ) * S₂ < 0 := by
      have hid : ((m : ℝ) - ((s.1 + 1 : ℕ) : ℝ)) * S₁ - ((s.1 + 1 : ℕ) : ℝ) * S₂ =
          (m : ℝ) * S₁ - ((s.1 + 1 : ℕ) : ℝ) * (S₁ + S₂) := by ring
      rw [hid, hS_eq]
      linarith
    have hfrac : -((s.1 + 1 : ℕ) : ℝ) * (u / S₁) + ((m : ℝ) - ((s.1 + 1 : ℕ) : ℝ)) * (u / S₂) =
        u * (((m : ℝ) - ((s.1 + 1 : ℕ) : ℝ)) * S₁ - ((s.1 + 1 : ℕ) : ℝ) * S₂) / (S₁ * S₂) := by
      field_simp [hS₁_pos.ne', hS₂_pos.ne']; ring
    rw [hfrac]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hu_pos hnum) (mul_pos hS₁_pos hS₂_pos)
  have hfac_lt1 : (1 - u / S₁) ^ (s.1 + 1) * (1 + u / S₂) ^ (m - (s.1 + 1)) < 1 := by
    calc (1 - u / S₁) ^ (s.1 + 1) * (1 + u / S₂) ^ (m - (s.1 + 1))
        ≤ Real.exp (-((s.1 + 1 : ℕ) : ℝ) * (u / S₁)) *
            Real.exp (((m - (s.1 + 1) : ℕ) : ℝ) * (u / S₂)) :=
          mul_le_mul hexp1 hexp2 (pow_nonneg (by linarith) _) (Real.exp_nonneg _)
      _ = Real.exp (-((s.1 + 1 : ℕ) : ℝ) * (u / S₁) + ((m - (s.1 + 1) : ℕ) : ℝ) * (u / S₂)) :=
          (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  rw [hprod_eq] at hopt
  nlinarith

/-- Subcase 2b of Step 2: when `3 t_k = 4 t_{k+1}` AND `t_k² = 2 t_{k+1} t_{k+2}`,
the rational perturbation `raw i = r t_i (i ≤ k), r² t_{k+1}, t_i (i ≥ k+2)` contradicts local minimality. -/
private theorem hkz2_strict_subcase_Bk_tight {m : ℕ} {tStar : Fin m → ℝ}
    (hmin : IsLocalMinHKZ3 tStar) (k : Fin m) (hk2 : k.1 + 2 < m)
    (heq : 3 * tStar k = 4 * tStar ⟨k.1 + 1, by omega⟩)
    (hBk_eq : (tStar k) ^ 2 = 2 * tStar ⟨k.1 + 1, by omega⟩ * tStar ⟨k.1 + 2, hk2⟩) : False := by
  have hmin_copy := hmin
  rcases hmin with ⟨ht_pos, ht2, ht3, δ, hδ_pos, hloc⟩
  let k1 : Fin m := ⟨k.1 + 1, by omega⟩
  let k2 : Fin m := ⟨k.1 + 2, hk2⟩
  change 3 * tStar k = 4 * tStar k1 at heq
  change (tStar k) ^ 2 = 2 * tStar k1 * tStar k2 at hBk_eq
  have h98 : 9 * tStar k2 = 8 * tStar k1 := by
    have hsq : (3 * tStar k) ^ 2 = (4 * tStar k1) ^ 2 := by rw [heq]
    have h1 : 16 * (tStar k1) ^ 2 = 18 * tStar k1 * tStar k2 := by nlinarith [hsq, hBk_eq]
    nlinarith [ht_pos k1]
  have hA1_strict : 3 * tStar k1 < 4 * tStar k2 := by nlinarith [ht_pos k1, h98]
  have hB1_strict : ∀ hk3 : k.1 + 3 < m,
      (tStar k1) ^ 2 < 2 * tStar k2 * tStar ⟨k.1 + 3, hk3⟩ := by
    intro hk3
    have hA2 := ht2 k2 hk3
    have h1 : 2 * tStar k1 ≤ 3 * tStar ⟨k.1 + 3, hk3⟩ := by linarith
    have h2 : 16 * (tStar k1) ^ 2 ≤ 27 * tStar k2 * tStar ⟨k.1 + 3, hk3⟩ := by
      nlinarith [h98, h1, ht_pos k1, ht_pos k2]
    nlinarith [sq_pos_of_pos (ht_pos k1)]
  set S : ℝ := ∑ i : Fin m, tStar i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => ht_pos i) ⟨k, Finset.mem_univ k⟩
  have hpref_k2 : ((k.1 + 3 : ℕ) : ℝ) * S ≤ (m : ℝ) * ∑ i ∈ Finset.Iic k2, tStar i := by
    by_cases hlast : k.1 + 3 < m
    · exact prefix_avg_ge_of_local_min hmin_copy k2 hlast
    · have hkm : k.1 + 3 = m := by omega
      have hIic_univ : Finset.Iic k2 = Finset.univ := by
        ext i; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
        change i.1 ≤ k.1 + 2; have := i.isLt; omega
      rw [hIic_univ, hkm]
  set P_k1 : ℝ := ∑ i ∈ Finset.Iic k1, tStar i
  have hsum_k2 : ∑ i ∈ Finset.Iic k2, tStar i = P_k1 + tStar k2 := by
    have hset : Finset.Iic k2 = insert k2 (Finset.Iic k1) := by
      ext i; simp only [Finset.mem_Iic, Finset.mem_insert]
      constructor
      · intro hi
        by_cases he : i = k2
        · exact Or.inl he
        · right; change i.1 ≤ k.1 + 1; change i.1 ≤ k.1 + 2 at hi
          have : i.1 ≠ k.1 + 2 := fun h => he (Fin.ext h)
          omega
      · rintro (rfl | hi)
        · exact le_rfl
        · exact le_trans hi (by change k.1 + 1 ≤ k.1 + 2; omega)
    have hnot : k2 ∉ Finset.Iic k1 := by
      simp only [Finset.mem_Iic]; change ¬ (k.1 + 2 ≤ k.1 + 1); omega
    rw [hset, Finset.sum_insert hnot, add_comm]
  set A : ℝ := (P_k1 + tStar k1) / S
  have hA_pos : 0 < A := div_pos
    (add_pos (Finset.sum_pos (fun i _ => ht_pos i) ⟨k1, Finset.mem_Iic.mpr le_rfl⟩) (ht_pos k1))
    hS_pos
  set c : ℝ := ((k.1 + 3 : ℕ) : ℝ)
  set d : ℝ := (m : ℝ) * A
  have hc_pos : 0 < c := Nat.cast_pos.mpr (by omega)
  have hcd_lt : c < d := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff : P_k1 + tStar k1 - (P_k1 + tStar k2) = tStar k1 / 9 := by linarith
    have hmA : d * S = (m : ℝ) * (P_k1 + tStar k1) := by
      dsimp only [d, A]; field_simp [hS_pos.ne']
    have hltS : c * S < d * S := by nlinarith [hpref_k2, hsum_k2, hdiff, hmA, hm_pos, ht_pos k1]
    exact lt_of_mul_lt_mul_right hltS hS_pos.le
  have hd_pos : 0 < d := lt_trans hc_pos hcd_lt
  let gA : ℝ := (4 * tStar k2 - 3 * tStar k1) / (9 * tStar k1)
  have hgA_pos : 0 < gA := div_pos (sub_pos.mpr hA1_strict) (by linarith [ht_pos k1])
  let gB : ℝ := if hk3 : k.1 + 3 < m then
      (2 * tStar k2 * tStar ⟨k.1 + 3, hk3⟩ - (tStar k1) ^ 2) / (15 * (tStar k1) ^ 2)
    else 1
  have hgB_pos : 0 < gB := by
    dsimp only [gB]
    split_ifs with hk3
    · exact div_pos (sub_pos.mpr (hB1_strict hk3)) (mul_pos (by norm_num) (sq_pos_of_pos (ht_pos k1)))
    · norm_num
  let gD : ℝ := δ / (6 * S)
  have hgD_pos : 0 < gD := div_pos hδ_pos (by linarith)
  let gE : ℝ := min (1 / (2 * c)) ((d - c) / (2 * c * d))
  have hgE_pos : 0 < gE := lt_min (div_pos one_pos (by linarith))
    (div_pos (sub_pos.mpr hcd_lt) (mul_pos (mul_pos (by norm_num) hc_pos) hd_pos))
  obtain ⟨ε, hε_pos, hε_le1, hε_gA, hε_gB, hε_gD, hε_gE⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ gA ∧ ε ≤ gB ∧ ε ≤ gD ∧ ε ≤ gE :=
    ⟨min 1 (min (min gA gB) (min gD gE)),
      lt_min one_pos (lt_min (lt_min hgA_pos hgB_pos) (lt_min hgD_pos hgE_pos)),
      min_le_left _ _,
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  let r : ℝ := 1 + ε
  have hr_gt1 : 1 < r := by dsimp only [r]; linarith
  have hr_le2 : r ≤ 2 := by dsimp only [r]; linarith
  let raw : Fin m → ℝ := fun i =>
    if i.1 ≤ k.1 then r * tStar i else if i.1 = k.1 + 1 then r ^ 2 * tStar i else tStar i
  have hraw_le : ∀ j : Fin m, j.1 ≤ k.1 → raw j = r * tStar j := fun j hj => by
    simp only [raw, hj, ↓reduceIte]
  have hraw_eq1 : ∀ j : Fin m, j.1 = k.1 + 1 → raw j = r ^ 2 * tStar j := fun j hj => by
    have hnot : ¬ j.1 ≤ k.1 := by omega
    dsimp only [raw]
    simp only [hnot, ↓reduceIte]
    simp only [hj, ↓reduceIte]
  have hraw_gt : ∀ j : Fin m, k.1 + 1 < j.1 → raw j = tStar j := fun j hj => by
    have hnot1 : ¬ j.1 ≤ k.1 := by omega
    have hnot2 : ¬ j.1 = k.1 + 1 := by omega
    simp only [raw, hnot1, hnot2, ↓reduceIte]
  have hraw_sum : ∑ i : Fin m, raw i = S + ε * (P_k1 + tStar k1) + ε ^ 2 * tStar k1 := by
    have hdiff_sum : ∑ i : Fin m, (raw i - tStar i) = ε * (P_k1 + tStar k1) + ε ^ 2 * tStar k1 := by
      have h1 : ∀ i : Fin m, raw i - tStar i =
          (if i ≤ k1 then ε * tStar i else 0) + (if i = k1 then (ε + ε ^ 2) * tStar i else 0) := by
        intro i
        by_cases hik : i.1 ≤ k.1
        · have hi1 : i ≤ k1 := by change i.1 ≤ k.1 + 1; omega
          have hne1 : i ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp [k1] at this; omega
          dsimp only [raw, r]
          simp only [hik, hi1, hne1, ↓reduceIte]; ring
        · by_cases hi1eq : i.1 = k.1 + 1
          · have he1 : i = k1 := Fin.ext hi1eq
            have hi1 : i ≤ k1 := he1 ▸ le_rfl
            have hraw_eq : raw i = r ^ 2 * tStar i := hraw_eq1 i hi1eq
            have h1' : (if i ≤ k1 then ε * tStar i else 0) = ε * tStar i := by simp [hi1]
            have h2' : (if i = k1 then (ε + ε ^ 2) * tStar i else 0) = (ε + ε ^ 2) * tStar i := by
              simp [he1]
            rw [hraw_eq, h1', h2']; dsimp only [r]; ring
          · have hni1 : ¬ i ≤ k1 := by change ¬ i.1 ≤ k.1 + 1; omega
            have hne1 : i ≠ k1 := fun h => hi1eq (congrArg Fin.val h)
            have hraw_eq : raw i = tStar i := hraw_gt i (by omega)
            rw [hraw_eq]; simp [hni1, hne1]
      simp_rw [h1, Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin m, (if i ≤ k1 then ε * tStar i else 0) = ε * P_k1 := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp [Finset.mem_filter, Finset.mem_Iic]
      have hs2 : ∑ i : Fin m, (if i = k1 then (ε + ε ^ 2) * tStar i else 0) =
          (ε + ε ^ 2) * tStar k1 := by
        simp [Finset.sum_ite_eq']
      rw [hs1, hs2]; ring
    rw [Finset.sum_sub_distrib] at hdiff_sum
    linarith
  set Sε : ℝ := ∑ i : Fin m, raw i
  have hSε_gt : S < Sε := by
    have hP1k1 : 0 < P_k1 + tStar k1 :=
      add_pos (Finset.sum_pos (fun i _ => ht_pos i) ⟨k1, Finset.mem_Iic.mpr le_rfl⟩) (ht_pos k1)
    have : Sε = S + ε * (P_k1 + tStar k1) + ε ^ 2 * tStar k1 := hraw_sum
    nlinarith [ht_pos k1]
  have hSε_pos : 0 < Sε := lt_trans hS_pos hSε_gt
  have hSε_le : Sε ≤ S * (1 + 3 * ε) := by
    have hP1_le : P_k1 ≤ S :=
      Finset.sum_le_univ_sum_of_nonneg (fun j => (ht_pos j).le)
    have hk1_le : tStar k1 ≤ S :=
      Finset.single_le_sum (fun j _ => (ht_pos j).le) (Finset.mem_univ k1)
    have : Sε = S + ε * (P_k1 + tStar k1) + ε ^ 2 * tStar k1 := hraw_sum
    nlinarith
  let t' : Fin m → ℝ := fun i => (S / Sε) * raw i
  have ht'_sum : ∑ i : Fin m, t' i = S := by
    dsimp only [t']; rw [← Finset.mul_sum]; exact div_mul_cancel₀ S hSε_pos.ne'
  have ht'_close : ∀ i : Fin m, |t' i - tStar i| ≤ δ := by
    intro i
    have hti_le : tStar i ≤ S := Finset.single_le_sum (fun j _ => (ht_pos j).le) (Finset.mem_univ i)
    have hr2_le : r ^ 2 ≤ 1 + 3 * ε := by dsimp only [r]; nlinarith [hε_pos, hε_le1]
    have hraw_lo : tStar i ≤ raw i := by
      dsimp only [raw]
      split_ifs
      · exact le_mul_of_one_le_left (ht_pos i).le hr_gt1.le
      · exact le_mul_of_one_le_left (ht_pos i).le (one_le_pow₀ hr_gt1.le)
      · exact le_rfl
    have hraw_hi : raw i ≤ (1 + 3 * ε) * tStar i := by
      dsimp only [raw]
      split_ifs
      · exact mul_le_mul_of_nonneg_right (by dsimp only [r]; linarith) (ht_pos i).le
      · exact mul_le_mul_of_nonneg_right hr2_le (ht_pos i).le
      · exact le_mul_of_one_le_left (ht_pos i).le (by linarith)
    have hdiff_le : |t' i - tStar i| ≤ 3 * ε * tStar i := by
      rw [abs_le]
      dsimp only [t']
      constructor
      · have h1 : S / Sε * tStar i ≤ S / Sε * raw i :=
          mul_le_mul_of_nonneg_left hraw_lo (div_pos hS_pos hSε_pos).le
        have h2 : (1 - 3 * ε) * Sε ≤ S := by
          by_cases hneg : 0 ≤ 1 - 3 * ε
          · have h3 : (1 - 3 * ε) * Sε ≤ (1 - 3 * ε) * (S * (1 + 3 * ε)) :=
              mul_le_mul_of_nonneg_left hSε_le hneg
            have h4 : (1 - 3 * ε) * (S * (1 + 3 * ε)) = S - 9 * ε ^ 2 * S := by ring
            have h5 : 0 ≤ 9 * ε ^ 2 * S := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg ε)) hS_pos.le
            linarith
          · have hneg' : 1 - 3 * ε ≤ 0 := le_of_not_ge hneg
            have h3 : (1 - 3 * ε) * Sε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg' hSε_pos.le
            linarith
        have h4 : 1 - 3 * ε ≤ S / Sε := (le_div_iff₀ hSε_pos).mpr h2
        have h5 : (1 - 3 * ε) * tStar i ≤ S / Sε * tStar i :=
          mul_le_mul_of_nonneg_right h4 (ht_pos i).le
        linarith
      · have h1 : S / Sε ≤ 1 := (div_le_one hSε_pos).mpr hSε_gt.le
        have hraw_nn : 0 ≤ raw i := le_trans (ht_pos i).le hraw_lo
        have h2 : S / Sε * raw i ≤ 1 * raw i := mul_le_mul_of_nonneg_right h1 hraw_nn
        linarith
    calc |t' i - tStar i| ≤ 3 * ε * tStar i := hdiff_le
      _ ≤ 3 * gD * S := mul_le_mul (by linarith) hti_le (ht_pos i).le (by linarith)
      _ = δ / 2 := by dsimp only [gD]; field_simp [hS_pos.ne']; ring
      _ ≤ δ := by linarith
  have ht'_2 : ∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t' i ≤ 4 * t' ⟨i.1 + 1, h⟩ := by
    intro i h
    dsimp only [t']
    suffices hraw2 : 3 * raw i ≤ 4 * raw ⟨i.1 + 1, h⟩ by
      have hfac : 0 ≤ S / Sε := (div_pos hS_pos hSε_pos).le
      nlinarith
    have hbase := ht2 i h
    by_cases hi : i.1 + 1 ≤ k.1
    · rw [hraw_le i (by omega), hraw_le ⟨i.1 + 1, h⟩ hi]; nlinarith
    · by_cases hieq : i.1 = k.1
      · rw [hraw_le i (le_of_eq hieq), hraw_eq1 ⟨i.1 + 1, h⟩ (by dsimp; omega)]
        have hr12 : r ≤ r ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right (by linarith) hr_gt1.le
        have h1 : 3 * (r * tStar i) ≤ 4 * (r * tStar ⟨i.1 + 1, h⟩) := by
          have := mul_le_mul_of_nonneg_left hbase (show 0 ≤ r by linarith); linarith
        have h2 : r * tStar ⟨i.1 + 1, h⟩ ≤ r ^ 2 * tStar ⟨i.1 + 1, h⟩ :=
          mul_le_mul_of_nonneg_right hr12 (ht_pos _).le
        linarith
      · by_cases hi1 : i.1 = k.1 + 1
        · rw [hraw_eq1 i hi1, hraw_gt ⟨i.1 + 1, h⟩ (by dsimp; omega)]
          have hik1 : i = k1 := Fin.ext hi1
          have hik2 : (⟨i.1 + 1, h⟩ : Fin m) = k2 := Fin.ext (by dsimp [k2]; omega)
          rw [hik2, hik1]
          have hr2 : r ^ 2 ≤ 1 + 3 * ε := by
            have hε2 : ε ^ 2 ≤ ε := by
              rw [sq]; exact mul_le_of_le_one_right hε_pos.le hε_le1
            have : r ^ 2 = 1 + 2 * ε + ε ^ 2 := by dsimp only [r]; ring
            linarith
          have hεb : 9 * ε * tStar k1 ≤ 4 * tStar k2 - 3 * tStar k1 := by
            have h1 := (le_div_iff₀ (by linarith [ht_pos k1] : (0 : ℝ) < 9 * tStar k1)).mp hε_gA
            linarith
          have h3 : 3 * (r ^ 2 * tStar k1) ≤ 3 * ((1 + 3 * ε) * tStar k1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr2 (ht_pos k1).le) (by norm_num)
          linarith
        · rw [hraw_gt i (by omega), hraw_gt ⟨i.1 + 1, h⟩ (by dsimp; omega)]
          exact hbase
  have ht'_3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (t' i) ^ 2 ≤ 2 * t' ⟨i.1 + 1, by omega⟩ * t' ⟨i.1 + 2, h⟩ := by
    intro i h
    dsimp only [t']
    suffices hraw3 : (raw i) ^ 2 ≤ 2 * raw ⟨i.1 + 1, by omega⟩ * raw ⟨i.1 + 2, h⟩ by
      have hfac : 0 ≤ (S / Sε) ^ 2 := sq_nonneg _
      have hL : (S / Sε * raw i) ^ 2 = (S / Sε) ^ 2 * (raw i) ^ 2 := by ring
      have hR : 2 * (S / Sε * raw ⟨i.1 + 1, by omega⟩) * (S / Sε * raw ⟨i.1 + 2, h⟩) =
          (S / Sε) ^ 2 * (2 * raw ⟨i.1 + 1, by omega⟩ * raw ⟨i.1 + 2, h⟩) := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hraw3 hfac
    have hbase := ht3 i h
    by_cases hi2 : i.1 + 2 ≤ k.1
    · rw [hraw_le i (by omega), hraw_le ⟨i.1 + 1, by omega⟩ (by dsimp; omega),
        hraw_le ⟨i.1 + 2, h⟩ hi2]
      have hL : (r * tStar i) ^ 2 = r ^ 2 * (tStar i) ^ 2 := by ring
      have hR : 2 * (r * tStar ⟨i.1 + 1, by omega⟩) * (r * tStar ⟨i.1 + 2, h⟩) =
          r ^ 2 * (2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hbase (sq_nonneg r)
    · by_cases hi1 : i.1 + 1 = k.1
      · rw [hraw_le i (by omega), hraw_le ⟨i.1 + 1, by omega⟩ (by dsimp; omega),
          hraw_eq1 ⟨i.1 + 2, h⟩ (by dsimp; omega)]
        have hr3 : r ^ 2 ≤ r ^ 3 := by
          calc r ^ 2 = r ^ 2 * 1 := (mul_one _).symm
            _ ≤ r ^ 2 * r := mul_le_mul_of_nonneg_left hr_gt1.le (sq_nonneg r)
            _ = r ^ 3 := by ring
        calc (r * tStar i) ^ 2 = r ^ 2 * (tStar i) ^ 2 := by ring
          _ ≤ r ^ 3 * (tStar i) ^ 2 := mul_le_mul_of_nonneg_right hr3 (sq_nonneg _)
          _ ≤ r ^ 3 * (2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) :=
              mul_le_mul_of_nonneg_left hbase (pow_nonneg (by linarith) 3)
          _ = 2 * (r * tStar ⟨i.1 + 1, by omega⟩) * (r ^ 2 * tStar ⟨i.1 + 2, h⟩) := by ring
      · by_cases hi0 : i.1 = k.1
        · rw [hraw_le i (le_of_eq hi0), hraw_eq1 ⟨i.1 + 1, by omega⟩ (by dsimp; omega),
            hraw_gt ⟨i.1 + 2, h⟩ (by dsimp; omega)]
          calc (r * tStar i) ^ 2 = r ^ 2 * (tStar i) ^ 2 := by ring
            _ ≤ r ^ 2 * (2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) :=
                mul_le_mul_of_nonneg_left hbase (sq_nonneg _)
            _ = 2 * (r ^ 2 * tStar ⟨i.1 + 1, by omega⟩) * tStar ⟨i.1 + 2, h⟩ := by ring
        · by_cases hi01 : i.1 = k.1 + 1
          · rw [hraw_eq1 i hi01, hraw_gt ⟨i.1 + 1, by omega⟩ (by dsimp; omega),
              hraw_gt ⟨i.1 + 2, h⟩ (by dsimp; omega)]
            have hk3 : k.1 + 3 < m := by omega
            have hik1 : i = k1 := Fin.ext hi01
            have hik2 : (⟨i.1 + 1, by omega⟩ : Fin m) = k2 := Fin.ext (by dsimp [k2]; omega)
            have hik3 : (⟨i.1 + 2, h⟩ : Fin m) = ⟨k.1 + 3, hk3⟩ := Fin.ext (by dsimp; omega)
            rw [hik3, hik2, hik1]
            have hr4 : r ^ 4 ≤ 1 + 15 * ε := by
              have hε2 : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right hε_pos.le hε_le1
              have hε3 : ε ^ 3 ≤ ε := by
                calc ε ^ 3 = ε ^ 2 * ε := by ring
                  _ ≤ ε * 1 := mul_le_mul hε2 hε_le1 hε_pos.le hε_pos.le
                  _ = ε := mul_one ε
              have hε4 : ε ^ 4 ≤ ε := by
                calc ε ^ 4 = ε ^ 3 * ε := by ring
                  _ ≤ ε * 1 := mul_le_mul hε3 hε_le1 hε_pos.le hε_pos.le
                  _ = ε := mul_one ε
              have hexp : r ^ 4 = 1 + 4 * ε + 6 * ε ^ 2 + 4 * ε ^ 3 + ε ^ 4 := by dsimp only [r]; ring
              linarith
            have hεb : 15 * ε * (tStar k1) ^ 2 ≤
                2 * tStar k2 * tStar ⟨k.1 + 3, hk3⟩ - (tStar k1) ^ 2 := by
              have hgb_eq : gB = (2 * tStar k2 * tStar ⟨k.1 + 3, hk3⟩ - (tStar k1) ^ 2) /
                  (15 * (tStar k1) ^ 2) := by simp [gB, hk3]
              rw [hgb_eq] at hε_gB
              have h1 := (le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos (ht_pos k1)))).mp hε_gB
              linarith
            have hsq : (r ^ 2 * tStar k1) ^ 2 = r ^ 4 * (tStar k1) ^ 2 := by ring
            rw [hsq]
            have hmul : r ^ 4 * (tStar k1) ^ 2 ≤ (1 + 15 * ε) * (tStar k1) ^ 2 :=
              mul_le_mul_of_nonneg_right hr4 (sq_nonneg _)
            linarith
          · rw [hraw_gt i (by omega), hraw_gt ⟨i.1 + 1, by omega⟩ (by dsimp; omega),
              hraw_gt ⟨i.1 + 2, h⟩ (by dsimp; omega)]
            exact hbase
  have hopt := hloc t' ht'_close ht'_sum ht'_2 ht'_3
  have hprod_raw : ∏ i : Fin m, raw i = r ^ (k.1 + 3) * ∏ i : Fin m, tStar i := by
    have hfactor : ∀ i : Fin m, raw i =
        (if i ≤ k1 then r else 1) * (if i = k1 then r else 1) * tStar i := by
      intro i
      by_cases hik : i.1 ≤ k.1
      · have hi1 : i ≤ k1 := by change i.1 ≤ k.1 + 1; omega
        have hne1 : i ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp [k1] at this; omega
        dsimp only [raw]; simp only [hik, hi1, hne1, ↓reduceIte]; ring
      · by_cases hi1eq : i.1 = k.1 + 1
        · have he1 : i = k1 := Fin.ext hi1eq
          have hi1 : i ≤ k1 := he1 ▸ le_rfl
          have hraw_eq : raw i = r ^ 2 * tStar i := hraw_eq1 i hi1eq
          have h1' : (if i ≤ k1 then r else 1) = r := by simp [hi1]
          have h2' : (if i = k1 then r else 1) = r := by simp [he1]
          rw [hraw_eq, h1', h2']; ring
        · have hni1 : ¬ i ≤ k1 := by change ¬ i.1 ≤ k.1 + 1; omega
          have hne1 : i ≠ k1 := fun h => hi1eq (congrArg Fin.val h)
          dsimp only [raw]; simp only [hik, hi1eq, hni1, hne1, ↓reduceIte]; ring
    simp_rw [hfactor, Finset.prod_mul_distrib]
    have hp1 : ∏ i : Fin m, (if i ≤ k1 then r else 1) = r ^ (k.1 + 2) := by
      rw [← Finset.prod_filter, Finset.prod_const]
      have hcard : (Finset.univ.filter fun i : Fin m => i ≤ k1).card = k.1 + 2 := by
        have hbij : (Finset.univ.filter fun i : Fin m => i ≤ k1).card =
            (Finset.range (k.1 + 2)).card := by
          refine Finset.card_bij (fun x _ => x.1)
            (fun x hx => Finset.mem_range.mpr (by
              have hle := (Finset.mem_filter.mp hx).2
              change x.1 ≤ k.1 + 1 at hle; omega))
            (fun _ _ _ _ h => Fin.ext h)
            (fun j hj => ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := Finset.mem_range.mp hj; change j ≤ k.1 + 1; omega⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      rw [hcard]
    have hp2 : ∏ i : Fin m, (if i = k1 then r else 1) = r := by
      simp [Finset.prod_ite_eq']
    rw [hp1, hp2, ← pow_succ]
  have hprod_t' : ∏ i : Fin m, t' i = (S / Sε) ^ m * r ^ (k.1 + 3) * ∏ i : Fin m, tStar i := by
    dsimp only [t']
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hprod_raw]
    ring
  have hpow_lt : r ^ (k.1 + 3) < (Sε / S) ^ m := by
    have hcε_lt1 : c * ε < 1 := by
      have h1 : ε ≤ 1 / (2 * c) := hε_gE.trans (min_le_left _ _)
      have h2 : c * ε ≤ c * (1 / (2 * c)) := mul_le_mul_of_nonneg_left h1 hc_pos.le
      have h3 : c * (1 / (2 * c)) = 1 / 2 := by field_simp [hc_pos.ne']
      linarith
    have hcdε : c * d * ε < d - c := by
      have h1 : ε ≤ (d - c) / (2 * c * d) := hε_gE.trans (min_le_right _ _)
      have h2 : c * d * ε ≤ c * d * ((d - c) / (2 * c * d)) :=
        mul_le_mul_of_nonneg_left h1 (mul_pos hc_pos hd_pos).le
      have h3 : c * d * ((d - c) / (2 * c * d)) = (d - c) / 2 := by
        field_simp [hc_pos.ne', hd_pos.ne']
      linarith
    have hexp_le : Real.exp (c * ε) ≤ (1 - c * ε)⁻¹ := by
      have h1 : 1 - c * ε ≤ Real.exp (-(c * ε)) := by linarith [Real.add_one_le_exp (-(c * ε))]
      rw [Real.exp_neg] at h1
      have hpos : 0 < 1 - c * ε := sub_pos.mpr hcε_lt1
      simpa using inv_anti₀ hpos h1
    have hinv_lt : (1 - c * ε)⁻¹ < 1 + d * ε := by
      have hpos : 0 < 1 - c * ε := sub_pos.mpr hcε_lt1
      rw [inv_lt_iff_one_lt_mul₀ hpos]
      have h1 : (1 + d * ε) * (1 - c * ε) = 1 + ε * ((d - c) - c * d * ε) := by ring
      have h2 : 0 < ε * ((d - c) - c * d * ε) := mul_pos hε_pos (sub_pos.mpr hcdε)
      linarith
    have hbern : 1 + d * ε ≤ (1 + A * ε) ^ m := by
      have h1 := one_add_mul_le_pow (by linarith [mul_pos hA_pos hε_pos] : (-2 : ℝ) ≤ A * ε) m
      dsimp only [d]; linarith
    have hSε_div : 1 + A * ε ≤ Sε / S := by
      rw [le_div_iff₀ hS_pos]
      have hAS : A * S = P_k1 + tStar k1 := div_mul_cancel₀ _ hS_pos.ne'
      have h1 : (1 + A * ε) * S = S + ε * (P_k1 + tStar k1) := by
        calc (1 + A * ε) * S = S + ε * (A * S) := by ring
          _ = S + ε * (P_k1 + tStar k1) := by rw [hAS]
      have h2 : 0 ≤ ε ^ 2 * tStar k1 := mul_nonneg (sq_nonneg ε) (ht_pos k1).le
      linarith
    have h1pe : r ≤ Real.exp ε := by dsimp only [r]; linarith [Real.add_one_le_exp ε]
    calc r ^ (k.1 + 3)
        ≤ (Real.exp ε) ^ (k.1 + 3) := pow_le_pow_left₀ (by linarith) h1pe _
      _ = Real.exp (c * ε) := by rw [← Real.exp_natCast_mul]
      _ ≤ (1 - c * ε)⁻¹ := hexp_le
      _ < 1 + d * ε := hinv_lt
      _ ≤ (1 + A * ε) ^ m := hbern
      _ ≤ (Sε / S) ^ m := pow_le_pow_left₀ (by positivity) hSε_div m
  have hfac_lt1 : (S / Sε) ^ m * r ^ (k.1 + 3) < 1 := by
    have hpos : 0 < (S / Sε) ^ m := pow_pos (div_pos hS_pos hSε_pos) m
    have hmul := mul_lt_mul_of_pos_left hpow_lt hpos
    have hcancel : (S / Sε) ^ m * (Sε / S) ^ m = 1 := by
      rw [← mul_pow]; field_simp [hS_pos.ne', hSε_pos.ne']; simp
    linarith
  have hprod_pos : 0 < ∏ i : Fin m, tStar i := Finset.prod_pos fun i _ => ht_pos i
  rw [hprod_t'] at hopt
  have hlt := mul_lt_mul_of_pos_right hfac_lt1 hprod_pos
  linarith

/-- Subcase 2a of Step 2: when `3 t_k = 4 t_{k+1}` AND `t_k² < 2 t_{k+1} t_{k+2}`,
every constraint straddling the cut `s = k + 1` is strictly slack, so two-sided block scaling
contradicts local minimality. -/
private theorem hkz2_strict_subcase_Bk_strict {m : ℕ} {tStar : Fin m → ℝ}
    (hmin : IsLocalMinHKZ3 tStar) (k : Fin m) (hk2 : k.1 + 2 < m)
    (heq : 3 * tStar k = 4 * tStar ⟨k.1 + 1, by omega⟩)
    (hBk_strict : (tStar k) ^ 2 < 2 * tStar ⟨k.1 + 1, by omega⟩ * tStar ⟨k.1 + 2, hk2⟩) : False := by
  rcases hmin with ⟨ht_pos, ht2, ht3, δ, hδ_pos, hloc⟩
  let k1 : Fin m := ⟨k.1 + 1, by omega⟩
  let k2 : Fin m := ⟨k.1 + 2, hk2⟩
  change 3 * tStar k = 4 * tStar k1 at heq
  change (tStar k) ^ 2 < 2 * tStar k1 * tStar k2 at hBk_strict
  have h89 : 8 * tStar k1 ≤ 9 * tStar k2 := by
    have hsq : (3 * tStar k) ^ 2 = (4 * tStar k1) ^ 2 := by rw [heq]
    have h1 : 16 * (tStar k1) ^ 2 ≤ 18 * tStar k1 * tStar k2 := by nlinarith [hsq, hBk_strict]
    nlinarith [ht_pos k1]
  have hA1_strict : 3 * tStar k1 < 4 * tStar k2 := by nlinarith [ht_pos k1, h89]
  have hB1_strict : ∀ hk3 : k.1 + 3 < m,
      (tStar k1) ^ 2 < 2 * tStar k2 * tStar ⟨k.1 + 3, hk3⟩ := by
    intro hk3
    have hA2 := ht2 k2 hk3
    have h1 : 2 * tStar k1 ≤ 3 * tStar ⟨k.1 + 3, hk3⟩ := by linarith
    have h2 : 16 * (tStar k1) ^ 2 ≤ 27 * tStar k2 * tStar ⟨k.1 + 3, hk3⟩ := by
      nlinarith [h89, h1, ht_pos k1, ht_pos k2]
    nlinarith [sq_pos_of_pos (ht_pos k1)]
  set S : ℝ := ∑ i : Fin m, tStar i
  set S₁ : ℝ := ∑ i ∈ Finset.Iic k1, tStar i
  set S₂ : ℝ := ∑ i ∈ (Finset.Iic k1)ᶜ, tStar i
  have hk2_mem : k2 ∈ (Finset.Iic k1)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_Iic]; change ¬ (k.1 + 2 ≤ k.1 + 1); omega
  have hS₁_pos : 0 < S₁ := Finset.sum_pos (fun i _ => ht_pos i) ⟨k1, Finset.mem_Iic.mpr le_rfl⟩
  have hS₂_pos : 0 < S₂ := Finset.sum_pos (fun i _ => ht_pos i) ⟨k2, hk2_mem⟩
  have hS_eq : S₁ + S₂ = S := by
    dsimp only [S₁, S₂, S]; rw [add_comm]; exact Finset.sum_compl_add_sum (Finset.Iic k1) tStar
  let tu : ℝ → Fin m → ℝ := fun u i =>
    if i ≤ k1 then (1 + u / S₁) * tStar i else (1 - u / S₂) * tStar i
  have hcont_tu : ∀ i : Fin m, Continuous (fun u : ℝ => tu u i) := fun i => by
    dsimp only [tu]; split_ifs <;> fun_prop
  have hEv_close : ∀ᶠ u in nhds (0 : ℝ), ∀ i : Fin m, |tu u i - tStar i| ≤ δ := by
    rw [Filter.eventually_all]
    intro i
    have h0 : |tu 0 i - tStar i| < δ := by
      have : tu 0 i = tStar i := by dsimp [tu]; split_ifs <;> ring
      rw [this, sub_self, abs_zero]; exact hδ_pos
    exact ((((hcont_tu i).sub continuous_const).abs.continuousAt).eventually (Iio_mem_nhds h0)).mono
      fun _ hu => le_of_lt hu
  have hEv_pos1 : ∀ᶠ u in nhds (0 : ℝ), 0 < 1 + u / S₁ := by
    have h0 : (0 : ℝ) < 1 + 0 / S₁ := by norm_num
    exact ((continuous_const.add (continuous_id.div_const S₁)).continuousAt).eventually (Ioi_mem_nhds h0)
  have hEv_pos2 : ∀ᶠ u in nhds (0 : ℝ), 0 < 1 - u / S₂ := by
    have h0 : (0 : ℝ) < 1 - 0 / S₂ := by norm_num
    exact ((continuous_const.sub (continuous_id.div_const S₂)).continuousAt).eventually (Ioi_mem_nhds h0)
  have hEv_A1 : ∀ᶠ u in nhds (0 : ℝ), 3 * tu u k1 ≤ 4 * tu u k2 := by
    have h0 : 3 * tu 0 k1 < 4 * tu 0 k2 := by
      have h1 : tu 0 k1 = tStar k1 := by simp [tu]
      have h2 : tu 0 k2 = tStar k2 := by simp [tu]
      rw [h1, h2]; exact hA1_strict
    have hc : Continuous (fun u => 4 * tu u k2 - 3 * tu u k1) :=
      (continuous_const.mul (hcont_tu k2)).sub (continuous_const.mul (hcont_tu k1))
    exact (hc.continuousAt.eventually (Ioi_mem_nhds (sub_pos.mpr h0))).mono fun _ hu => by linarith
  have hEv_Bk : ∀ᶠ u in nhds (0 : ℝ), (tu u k) ^ 2 ≤ 2 * tu u k1 * tu u k2 := by
    have h0 : (tu 0 k) ^ 2 < 2 * tu 0 k1 * tu 0 k2 := by
      have h1 : tu 0 k = tStar k := by simp [tu]
      have h2 : tu 0 k1 = tStar k1 := by simp [tu]
      have h3 : tu 0 k2 = tStar k2 := by simp [tu]
      rw [h1, h2, h3]; exact hBk_strict
    have hc : Continuous (fun u => 2 * tu u k1 * tu u k2 - (tu u k) ^ 2) :=
      ((continuous_const.mul (hcont_tu k1)).mul (hcont_tu k2)).sub ((hcont_tu k).pow 2)
    exact (hc.continuousAt.eventually (Ioi_mem_nhds (sub_pos.mpr h0))).mono fun _ hu => by linarith
  have hEv_B1 : ∀ᶠ u in nhds (0 : ℝ), ∀ hk3 : k.1 + 3 < m,
      (tu u k1) ^ 2 ≤ 2 * tu u k2 * tu u ⟨k.1 + 3, hk3⟩ := by
    by_cases hk3 : k.1 + 3 < m
    · have h0 : (tu 0 k1) ^ 2 < 2 * tu 0 k2 * tu 0 ⟨k.1 + 3, hk3⟩ := by
        have h1 : tu 0 k1 = tStar k1 := by simp [tu]
        have h2 : tu 0 k2 = tStar k2 := by simp [tu]
        have h3 : tu 0 ⟨k.1 + 3, hk3⟩ = tStar ⟨k.1 + 3, hk3⟩ := by simp [tu]
        rw [h1, h2, h3]; exact hB1_strict hk3
      have hc : Continuous (fun u => 2 * tu u k2 * tu u ⟨k.1 + 3, hk3⟩ - (tu u k1) ^ 2) :=
        ((continuous_const.mul (hcont_tu k2)).mul (hcont_tu ⟨k.1 + 3, hk3⟩)).sub ((hcont_tu k1).pow 2)
      exact (hc.continuousAt.eventually (Ioi_mem_nhds (sub_pos.mpr h0))).mono fun _ hu _ => by linarith
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk3
  have hEv_all := hEv_close.and (hEv_pos1.and (hEv_pos2.and (hEv_A1.and (hEv_Bk.and hEv_B1))))
  rcases Metric.eventually_nhds_iff.mp hEv_all with ⟨r₀, hr₀_pos, hr₀⟩
  set ε : ℝ := r₀ / 2
  have hε_pos : 0 < ε := by positivity
  have hfeas : ∀ u : ℝ, |u| = ε → ∏ i : Fin m, tStar i ≤ ∏ i : Fin m, tu u i := by
    intro u hu
    have hdist : dist u 0 < r₀ := by rw [Real.dist_eq, sub_zero, hu]; dsimp only [ε]; linarith
    rcases hr₀ hdist with ⟨hclose, hp1, hp2, hA1u, hBku, hB1u⟩
    refine hloc (tu u) hclose ?_ ?_ ?_
    · rw [← Finset.sum_compl_add_sum (Finset.Iic k1)]
      have hL : ∑ i ∈ Finset.Iic k1, tu u i = (1 + u / S₁) * S₁ := by
        have hpt : ∀ i ∈ Finset.Iic k1, tu u i = (1 + u / S₁) * tStar i := fun i hi => by
          simp [tu, Finset.mem_Iic.mp hi]
        rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      have hR : ∑ i ∈ (Finset.Iic k1)ᶜ, tu u i = (1 - u / S₂) * S₂ := by
        have hpt : ∀ i ∈ (Finset.Iic k1)ᶜ, tu u i = (1 - u / S₂) * tStar i := fun i hi => by
          have hni : ¬ i ≤ k1 := by simpa using hi
          simp [tu, hni]
        rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      rw [hL, hR]; field_simp [hS₁_pos.ne', hS₂_pos.ne']; linarith [hS_eq]
    · intro i hi
      by_cases h1 : i.1 < k1.1
      · have hi_le : i ≤ k1 := le_of_lt h1
        have his_le : (⟨i.1 + 1, hi⟩ : Fin m) ≤ k1 := h1
        simp only [tu, hi_le, his_le, ↓reduceIte]; nlinarith [ht2 i hi]
      · by_cases he : i = k1
        · subst he
          have hidx : (⟨k1.1 + 1, hi⟩ : Fin m) = k2 := Fin.ext (by dsimp [k1, k2])
          rw [hidx]; exact hA1u
        · have hi_gt : k1.1 < i.1 := by
            have : i.1 ≠ k1.1 := fun h => he (Fin.ext h); omega
          have hni : ¬ i ≤ k1 := by change ¬ i.1 ≤ k1.1; omega
          have hnis : ¬ (⟨i.1 + 1, hi⟩ : Fin m) ≤ k1 := by change ¬ i.1 + 1 ≤ k1.1; omega
          simp only [tu, hni, hnis, ↓reduceIte]; nlinarith [ht2 i hi]
    · intro i hi2
      by_cases h1 : i.1 + 2 ≤ k1.1
      · have h0' : i ≤ k1 := by change i.1 ≤ k1.1; omega
        have h1' : (⟨i.1 + 1, by omega⟩ : Fin m) ≤ k1 := by change i.1 + 1 ≤ k1.1; omega
        have h2' : (⟨i.1 + 2, hi2⟩ : Fin m) ≤ k1 := h1
        simp only [tu, h0', h1', h2', ↓reduceIte]
        have : ((1 + u / S₁) * tStar i) ^ 2 = (1 + u / S₁) ^ 2 * (tStar i) ^ 2 := by ring
        have : 2 * ((1 + u / S₁) * tStar ⟨i.1 + 1, by omega⟩) *
            ((1 + u / S₁) * tStar ⟨i.1 + 2, hi2⟩) =
            (1 + u / S₁) ^ 2 * (2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, hi2⟩) := by ring
        nlinarith [sq_nonneg (1 + u / S₁), ht3 i hi2]
      · by_cases hek : i = k
        · have hv : i.1 = k.1 := congrArg Fin.val hek
          have h1' : (⟨i.1 + 1, by omega⟩ : Fin m) = k1 := Fin.ext (by dsimp [k1]; omega)
          have h2' : (⟨i.1 + 2, hi2⟩ : Fin m) = k2 := Fin.ext (by dsimp [k2]; omega)
          rw [h1', h2', hek]; exact hBku
        · by_cases hek1 : i = k1
          · have hk3 : k.1 + 3 < m := by
              have : i.1 = k.1 + 1 := congrArg Fin.val hek1
              omega
            have h1' : (⟨i.1 + 1, by omega⟩ : Fin m) = k2 := Fin.ext (by
              have : i.1 = k.1 + 1 := congrArg Fin.val hek1; dsimp [k2]; omega)
            have h2' : (⟨i.1 + 2, hi2⟩ : Fin m) = ⟨k.1 + 3, hk3⟩ := Fin.ext (by
              have : i.1 = k.1 + 1 := congrArg Fin.val hek1; dsimp; omega)
            rw [h1', h2', hek1]; exact hB1u hk3
          · have hk1v : k1.1 = k.1 + 1 := rfl
            have hi_gt : k1.1 < i.1 := by
              have hne1 : i.1 ≠ k.1 := fun h => hek (Fin.ext h)
              have hne2 : i.1 ≠ k.1 + 1 := fun h => hek1 (Fin.ext (by dsimp [k1]; exact h))
              omega
            have h0' : ¬ i ≤ k1 := by change ¬ i.1 ≤ k1.1; omega
            have h1' : ¬ (⟨i.1 + 1, by omega⟩ : Fin m) ≤ k1 := by change ¬ i.1 + 1 ≤ k1.1; omega
            have h2' : ¬ (⟨i.1 + 2, hi2⟩ : Fin m) ≤ k1 := by change ¬ i.1 + 2 ≤ k1.1; omega
            simp only [tu, h0', h1', h2', ↓reduceIte]
            have : ((1 - u / S₂) * tStar i) ^ 2 = (1 - u / S₂) ^ 2 * (tStar i) ^ 2 := by ring
            have : 2 * ((1 - u / S₂) * tStar ⟨i.1 + 1, by omega⟩) *
                ((1 - u / S₂) * tStar ⟨i.1 + 2, hi2⟩) =
                (1 - u / S₂) ^ 2 * (2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, hi2⟩) := by ring
            nlinarith [sq_nonneg (1 - u / S₂), ht3 i hi2]
  have hopt_p := hfeas ε (abs_of_pos hε_pos)
  have hopt_m := hfeas (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
  have hp1p : 0 < 1 + ε / S₁ := by positivity
  have hp1m : 0 < 1 + (-ε) / S₁ := (hr₀ (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε_pos]; dsimp [ε]; linarith)).2.1
  have hp2p : 0 < 1 - ε / S₂ := (hr₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith)).2.2.1
  have hp2m : 0 < 1 - (-ε) / S₂ := by rw [neg_div, sub_neg_eq_add]; positivity
  have hpt_le : ∀ i : Fin m, tu ε i * tu (-ε) i ≤ (tStar i) ^ 2 := fun i => by
    dsimp only [tu]; split_ifs
    · have : (1 + ε / S₁) * tStar i * ((1 + (-ε) / S₁) * tStar i) =
          (tStar i) ^ 2 - (ε / S₁) ^ 2 * (tStar i) ^ 2 := by ring
      nlinarith [sq_nonneg (ε / S₁ * tStar i)]
    · have : (1 - ε / S₂) * tStar i * ((1 - (-ε) / S₂) * tStar i) =
          (tStar i) ^ 2 - (ε / S₂) ^ 2 * (tStar i) ^ 2 := by ring
      nlinarith [sq_nonneg (ε / S₂ * tStar i)]
  have hpt_pos : ∀ i : Fin m, 0 < tu ε i * tu (-ε) i := fun i => by
    dsimp only [tu]; split_ifs
    · exact mul_pos (mul_pos hp1p (ht_pos i)) (mul_pos hp1m (ht_pos i))
    · exact mul_pos (mul_pos hp2p (ht_pos i)) (mul_pos hp2m (ht_pos i))
  have hk1_lt : tu ε k1 * tu (-ε) k1 < (tStar k1) ^ 2 := by
    simp only [tu, le_rfl, ↓reduceIte]
    have : (1 + ε / S₁) * tStar k1 * ((1 + (-ε) / S₁) * tStar k1) =
        (tStar k1) ^ 2 - (ε / S₁) ^ 2 * (tStar k1) ^ 2 := by ring
    have : 0 < (ε / S₁) ^ 2 * (tStar k1) ^ 2 :=
      mul_pos (sq_pos_of_pos (div_pos hε_pos hS₁_pos)) (sq_pos_of_pos (ht_pos k1))
    linarith
  have hmul_lt : (∏ i : Fin m, tu ε i) * (∏ i : Fin m, tu (-ε) i) < (∏ i : Fin m, tStar i) ^ 2 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow,
        ← Finset.mul_prod_erase Finset.univ (fun i => tu ε i * tu (-ε) i) (Finset.mem_univ k1),
        ← Finset.mul_prod_erase Finset.univ (fun i => (tStar i) ^ 2) (Finset.mem_univ k1)]
    have her_le : ∏ i ∈ Finset.univ.erase k1, (tu ε i * tu (-ε) i) ≤
        ∏ i ∈ Finset.univ.erase k1, (tStar i) ^ 2 := by
      gcongr with i _
      · intro i _; exact (hpt_pos i).le
      · exact hpt_le i
    have her_pos : 0 < ∏ i ∈ Finset.univ.erase k1, (tStar i) ^ 2 :=
      Finset.prod_pos fun i _ => sq_pos_of_pos (ht_pos i)
    calc (tu ε k1 * tu (-ε) k1) * ∏ i ∈ Finset.univ.erase k1, (tu ε i * tu (-ε) i)
        ≤ (tu ε k1 * tu (-ε) k1) * ∏ i ∈ Finset.univ.erase k1, (tStar i) ^ 2 :=
          mul_le_mul_of_nonneg_left her_le (hpt_pos k1).le
      _ < (tStar k1) ^ 2 * ∏ i ∈ Finset.univ.erase k1, (tStar i) ^ 2 :=
          mul_lt_mul_of_pos_right hk1_lt her_pos
  have hmul_ge : (∏ i : Fin m, tStar i) ^ 2 ≤ (∏ i : Fin m, tu ε i) * (∏ i : Fin m, tu (-ε) i) := by
    rw [sq]
    exact mul_le_mul hopt_p hopt_m
      (Finset.prod_nonneg fun i _ => (ht_pos i).le)
      ((Finset.prod_nonneg fun i _ => (ht_pos i).le).trans hopt_p)
  linarith

/-- Step 2 of the single-block HKZ-3 theorem: at any local minimizer `tStar`, every non-final
2D HKZ constraint `3 * tStar k < 4 * tStar (k + 1)` (`k + 2 < m`) is strictly slack. -/
private theorem hkz2_strict_of_local_min {m : ℕ} {tStar : Fin m → ℝ}
    (hmin : IsLocalMinHKZ3 tStar) (k : Fin m) (hk2 : k.1 + 2 < m) :
    3 * tStar k < 4 * tStar ⟨k.1 + 1, by omega⟩ := by
  refine lt_of_le_of_ne (hmin.2.1 k (by omega)) fun heq => ?_
  by_cases hBk : (tStar k) ^ 2 = 2 * tStar ⟨k.1 + 1, by omega⟩ * tStar ⟨k.1 + 2, hk2⟩
  · exact hkz2_strict_subcase_Bk_tight hmin k hk2 heq hBk
  · exact hkz2_strict_subcase_Bk_strict hmin k hk2 heq
      (lt_of_le_of_ne (hmin.2.2.1 k hk2) hBk)

/-- **Step 3 — Exact Single-Block HKZ-3 Extremal Characterization (`hkz3_single_block_min_eq_extremal`):**
Every local minimizer `tStar : Fin m → ℝ` (`m ≥ 1`) of `∏ t_i` subject to fixed sum `S`, 2D HKZ
(`3 t_i ≤ 4 t_{i+1}`), and 3D HKZ (`t_i² ≤ 2 t_{i+1} t_{i+2}`) is a positive scalar multiple of
`hkz3Vec m`, and therefore satisfies `S ^ m = hkz3BlockConst m * ∏ i, tStar i`. -/
private theorem hkz3_single_block_min_eq_extremal {m : ℕ} (hm : 1 ≤ m) {tStar : Fin m → ℝ}
    (hmin : IsLocalMinHKZ3 tStar) :
    (∑ i : Fin m, tStar i) ^ m = hkz3BlockConst m * ∏ i : Fin m, tStar i := by
  have hmin_copy := hmin
  rcases hmin with ⟨ht_pos, ht2, ht3, δ, hδ_pos, hloc⟩
  let y : Fin m → ℝ := hkz3Vec m
  have hy_pos : ∀ i : Fin m, 0 < y i := hkz3Vec_pos
  let r : Fin m → ℝ := fun i => tStar i / y i
  have hr_pos : ∀ i : Fin m, 0 < r i := fun i => div_pos (ht_pos i) (hy_pos i)
  -- Show `r` is constant (`∀ i j, r i = r j`) via simplicial-cone perturbation + strict Cauchy–Schwarz!
  have hr_const : ∀ i j : Fin m, r i = r j := by
    by_contra hnc
    push Not at hnc
    set S : ℝ := ∑ i : Fin m, tStar i
    have hS_pos : 0 < S := Finset.sum_pos (fun i _ => ht_pos i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    -- Perturbation `tu u i = (S / ∑ tStar j * (r j)^u) * tStar i * (r i)^u` for `|u| < 1`
    let raw : ℝ → Fin m → ℝ := fun u i => tStar i * (r i) ^ u
    let Sraw : ℝ → ℝ := fun u => ∑ i : Fin m, raw u i
    let tu : ℝ → Fin m → ℝ := fun u i => (S / Sraw u) * raw u i
    have hSraw_pos : ∀ u : ℝ, 0 < Sraw u := fun u =>
      Finset.sum_pos (fun i _ => mul_pos (ht_pos i) (Real.rpow_pos_of_pos (hr_pos i) u))
        ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hcont_raw : ∀ i : Fin m, Continuous (fun u : ℝ => raw u i) := fun i =>
      continuous_const.mul (continuous_const.rpow continuous_id (fun _ => Or.inl (hr_pos i).ne'))
    have hcont_Sraw : Continuous Sraw := by
      have h : Continuous (∑ i : Fin m, fun u : ℝ => raw u i) :=
        Finset.sum_induction (fun i (u : ℝ) => raw u i) Continuous
          (fun _ _ hf hg => hf.add hg) continuous_const (fun i _ => hcont_raw i)
      have heq : Sraw = ∑ i : Fin m, fun u => raw u i := by ext u; simp [Sraw, Finset.sum_apply]
      rwa [heq]
    have hcont_tu : ∀ i : Fin m, Continuous (fun u : ℝ => tu u i) := fun i =>
      (continuous_const.div hcont_Sraw (fun u => (hSraw_pos u).ne')).mul (hcont_raw i)
    have htu0 : ∀ i : Fin m, tu 0 i = tStar i := fun i => by
      have hraw0 : ∀ j, raw 0 j = tStar j := fun j => by simp [raw]
      have hS0 : Sraw 0 = S := by dsimp [Sraw, S]; exact Finset.sum_congr rfl fun j _ => hraw0 j
      simp [tu, hS0, hraw0, div_self hS_pos.ne']
    -- Continuity gives neighborhood of `0` where `|tu u i - tStar i| ≤ δ` and all strict `A_i` (`i+2 < m`) hold
    have hEv_close : ∀ᶠ u in nhds (0 : ℝ), ∀ i : Fin m, |tu u i - tStar i| ≤ δ := by
      rw [Filter.eventually_all]
      intro i
      have h0 : |tu 0 i - tStar i| < δ := by rw [htu0 i, sub_self, abs_zero]; exact hδ_pos
      exact ((((hcont_tu i).sub continuous_const).abs.continuousAt).eventually (Iio_mem_nhds h0)).mono
        fun _ hu => le_of_lt hu
    have hEv_A : ∀ᶠ u in nhds (0 : ℝ), ∀ (i : Fin m) (hi2 : i.1 + 2 < m),
        3 * tu u i ≤ 4 * tu u ⟨i.1 + 1, by omega⟩ := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi2 : i.1 + 2 < m
      · have hstrict := hkz2_strict_of_local_min hmin_copy i hi2
        have h0 : 3 * tu 0 i < 4 * tu 0 ⟨i.1 + 1, by omega⟩ := by
          rw [htu0, htu0]; exact hstrict
        have hc : Continuous (fun u => 4 * tu u ⟨i.1 + 1, by omega⟩ - 3 * tu u i) :=
          (continuous_const.mul (hcont_tu ⟨i.1 + 1, by omega⟩)).sub (continuous_const.mul (hcont_tu i))
        exact (hc.continuousAt.eventually (Ioi_mem_nhds (sub_pos.mpr h0))).mono fun _ hu _ => by linarith
      · exact Filter.Eventually.of_forall fun _ h => absurd h hi2
    rcases Metric.eventually_nhds_iff.mp (hEv_close.and hEv_A) with ⟨r₀, hr₀_pos, hr₀⟩
    set ε : ℝ := min (1 / 2) (r₀ / 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hfeas : ∀ u : ℝ, |u| = ε → ∏ i : Fin m, tStar i ≤ ∏ i : Fin m, tu u i := by
      intro u hu
      have hdist : dist u 0 < r₀ := by
        rw [Real.dist_eq, sub_zero, hu]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      rcases hr₀ hdist with ⟨hclose, hAu⟩
      have h1pu_nn : 0 ≤ 1 + u := by
        have := (abs_le.mp (hu.le.trans hε_le1)).1; linarith
      refine hloc (tu u) hclose ?_ ?_ ?_
      · dsimp only [tu]; rw [← Finset.mul_sum]; exact div_mul_cancel₀ S (hSraw_pos u).ne'
      · intro i hi
        by_cases hi2 : i.1 + 2 < m
        · exact hAu i hi2
        · -- Last 2D constraint `i = m - 2`: preserved for ALL `|u| ≤ 1`!
          have hm2 : 2 ≤ m := by omega
          have hi_eq : i = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          have hi1_eq : (⟨i.1 + 1, hi⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have htu_i : tu u i = tu u ⟨m - 2, by omega⟩ := congrArg (tu u) hi_eq
          have htu_i1 : tu u ⟨i.1 + 1, hi⟩ = tu u ⟨m - 1, by omega⟩ := congrArg (tu u) hi1_eq
          rw [htu_i, htu_i1]
          dsimp only [tu, raw]
          suffices hraw_le :
              3 * (tStar ⟨m - 2, by omega⟩ * (r ⟨m - 2, by omega⟩) ^ u) ≤
                4 * (tStar ⟨m - 1, by omega⟩ * (r ⟨m - 1, by omega⟩) ^ u) by
            have hfac : 0 ≤ S / Sraw u := (div_pos hS_pos (hSraw_pos u)).le
            nlinarith
          let iA : Fin m := ⟨m - 2, by omega⟩
          let iB : Fin m := ⟨m - 1, by omega⟩
          have hr_le : r iA ≤ r iB := by
            dsimp only [r, y]
            rw [div_le_div_iff₀ (hkz3Vec_pos iA) (hkz3Vec_pos iB)]
            have hy2 : 3 * hkz3Vec m iA = 4 * hkz3Vec m iB := hkz3Vec_last2 hm2
            have ht2' : 3 * tStar iA ≤ 4 * tStar iB := by
              have hstep := ht2 iA (by dsimp [iA]; omega)
              have hiAB : (⟨iA.1 + 1, by dsimp [iA]; omega⟩ : Fin m) = iB :=
                Fin.ext (by dsimp [iA, iB]; omega)
              rwa [hiAB] at hstep
            have hmul : (3 * tStar iA) * (4 * hkz3Vec m iB) ≤ (4 * tStar iB) * (3 * hkz3Vec m iA) := by
              rw [← hy2]
              exact mul_le_mul_of_nonneg_right ht2' (mul_pos (by norm_num) (hkz3Vec_pos iA)).le
            linarith
          have hrpow_le : (r iA) ^ (1 + u) ≤ (r iB) ^ (1 + u) :=
            Real.rpow_le_rpow (hr_pos iA).le hr_le h1pu_nn
          have hL : tStar iA * (r iA) ^ u = y iA * (r iA) ^ (1 + u) := by
            rw [Real.rpow_add (hr_pos iA), Real.rpow_one]
            dsimp only [r]; field_simp [(hy_pos iA).ne']
          have hR : tStar iB * (r iB) ^ u = y iB * (r iB) ^ (1 + u) := by
            rw [Real.rpow_add (hr_pos iB), Real.rpow_one]
            dsimp only [r]; field_simp [(hy_pos iB).ne']
          rw [hL, hR]
          have hy2 : 3 * y iA = 4 * y iB := hkz3Vec_last2 hm2
          calc 3 * (y iA * (r iA) ^ (1 + u)) = (3 * y iA) * (r iA) ^ (1 + u) := by ring
            _ = (4 * y iB) * (r iA) ^ (1 + u) := by rw [hy2]
            _ ≤ (4 * y iB) * (r iB) ^ (1 + u) :=
                mul_le_mul_of_nonneg_left hrpow_le (mul_pos (by norm_num) (hy_pos iB)).le
            _ = 4 * (y iB * (r iB) ^ (1 + u)) := by ring
      · -- All 3D constraints `B_i`: preserved for ALL `|u| ≤ 1`!
        intro i hi2
        dsimp only [tu, raw]
        let i1 : Fin m := ⟨i.1 + 1, by omega⟩
        let i2 : Fin m := ⟨i.1 + 2, hi2⟩
        suffices hraw3 :
            (tStar i * (r i) ^ u) ^ 2 ≤
              2 * (tStar i1 * (r i1) ^ u) * (tStar i2 * (r i2) ^ u) by
          have hfac : 0 ≤ (S / Sraw u) ^ 2 := sq_nonneg _
          have hL : (S / Sraw u * (tStar i * (r i) ^ u)) ^ 2 =
              (S / Sraw u) ^ 2 * (tStar i * (r i) ^ u) ^ 2 := by ring
          have hR : 2 * (S / Sraw u * (tStar i1 * (r i1) ^ u)) *
              (S / Sraw u * (tStar i2 * (r i2) ^ u)) =
              (S / Sraw u) ^ 2 * (2 * (tStar i1 * (r i1) ^ u) * (tStar i2 * (r i2) ^ u)) := by ring
          rw [hL, hR]
          exact mul_le_mul_of_nonneg_left hraw3 hfac
        have hr_le : (r i) ^ 2 ≤ r i1 * r i2 := by
          dsimp only [r]
          have h1 : (tStar i / y i) ^ 2 = (tStar i) ^ 2 / (y i) ^ 2 := div_pow _ _ 2
          have h2 : (tStar i1 / y i1) * (tStar i2 / y i2) = (tStar i1 * tStar i2) / (y i1 * y i2) := by ring
          rw [h1, h2, div_le_div_iff₀ (sq_pos_of_pos (hy_pos i)) (mul_pos (hy_pos i1) (hy_pos i2))]
          have hy3 : (y i) ^ 2 = 2 * y i1 * y i2 := hkz3Vec_triple i hi2
          have ht3' : (tStar i) ^ 2 ≤ 2 * tStar i1 * tStar i2 := ht3 i hi2
          nlinarith [hy_pos i1, hy_pos i2]
        have hrpow_le : ((r i) ^ 2) ^ (1 + u) ≤ (r i1 * r i2) ^ (1 + u) :=
          Real.rpow_le_rpow (sq_nonneg _) hr_le h1pu_nn
        have hL : (tStar i * (r i) ^ u) ^ 2 = (y i) ^ 2 * ((r i) ^ 2) ^ (1 + u) := by
          have h1 : tStar i * (r i) ^ u = y i * (r i) ^ (1 + u) := by
            rw [Real.rpow_add (hr_pos i), Real.rpow_one]
            dsimp only [r]; field_simp [(hy_pos i).ne']
          rw [h1, mul_pow, ← Real.rpow_natCast ((r i) ^ (1 + u)) 2,
              ← Real.rpow_mul (hr_pos i).le, ← Real.rpow_natCast (r i) 2,
              ← Real.rpow_mul (hr_pos i).le]
          congr 2; push_cast; ring
        have hR : 2 * (tStar i1 * (r i1) ^ u) * (tStar i2 * (r i2) ^ u) =
            (2 * y i1 * y i2) * (r i1 * r i2) ^ (1 + u) := by
          have h1 : tStar i1 * (r i1) ^ u = y i1 * (r i1) ^ (1 + u) := by
            rw [Real.rpow_add (hr_pos i1), Real.rpow_one]
            dsimp only [r]; field_simp [(hy_pos i1).ne']
          have h2 : tStar i2 * (r i2) ^ u = y i2 * (r i2) ^ (1 + u) := by
            rw [Real.rpow_add (hr_pos i2), Real.rpow_one]
            dsimp only [r]; field_simp [(hy_pos i2).ne']
          rw [h1, h2, Real.mul_rpow (hr_pos i1).le (hr_pos i2).le]
          ring
        rw [hL, hR, hkz3Vec_triple i hi2]
        exact mul_le_mul_of_nonneg_left hrpow_le (mul_pos (mul_pos (by norm_num) (hy_pos i1)) (hy_pos i2)).le
    have hopt_p := hfeas ε (abs_of_pos hε_pos)
    have hopt_m := hfeas (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
    -- Strict Cauchy–Schwarz: `S^2 < Sraw ε * Sraw (-ε)`!
    have hnc_pow : ∃ i j : Fin m, (r i) ^ ε ≠ (r j) ^ ε := by
      rcases hnc with ⟨i, j, hij⟩
      refine ⟨i, j, fun heq => hij ?_⟩
      have h1 := congrArg (fun z : ℝ => z ^ (ε⁻¹)) heq
      rw [← Real.rpow_mul (hr_pos i).le, ← Real.rpow_mul (hr_pos j).le,
          mul_inv_cancel₀ hε_pos.ne', Real.rpow_one, Real.rpow_one] at h1
      exact h1
    have hcs := strict_cauchy_schwarz_pos tStar (fun i => (r i) ^ ε) ht_pos
      (fun i => Real.rpow_pos_of_pos (hr_pos i) ε) hnc_pow
    have hSraw_neg : ∑ i : Fin m, tStar i / (r i) ^ ε = Sraw (-ε) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [raw]
      rw [Real.rpow_neg (hr_pos i).le, div_eq_mul_inv]
    rw [hSraw_neg] at hcs
    have hcc_lt1 : (S / Sraw ε) * (S / Sraw (-ε)) < 1 := by
      rw [div_mul_div_comm, div_lt_one (mul_pos (hSraw_pos ε) (hSraw_pos (-ε)))]
      simpa [S, sq] using hcs
    have hprod_mul : (∏ i : Fin m, tu ε i) * (∏ i : Fin m, tu (-ε) i) =
        ((S / Sraw ε) * (S / Sraw (-ε))) ^ m * (∏ i : Fin m, tStar i) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      have hpt : ∀ i : Fin m, tu ε i * tu (-ε) i =
          ((S / Sraw ε) * (S / Sraw (-ε))) * (tStar i) ^ 2 := fun i => by
        dsimp only [tu, raw]
        have hmul_r : (r i) ^ ε * (r i) ^ (-ε) = 1 := by
          rw [← Real.rpow_add (hr_pos i), add_neg_cancel, Real.rpow_zero]
        calc (S / Sraw ε) * (tStar i * (r i) ^ ε) * ((S / Sraw (-ε)) * (tStar i * (r i) ^ (-ε)))
            = (S / Sraw ε) * (S / Sraw (-ε)) * (tStar i) ^ 2 * ((r i) ^ ε * (r i) ^ (-ε)) := by ring
          _ = (S / Sraw ε) * (S / Sraw (-ε)) * (tStar i) ^ 2 := by rw [hmul_r, mul_one]
      simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow]
      rw [← mul_pow]
    have hpow_lt1 : ((S / Sraw ε) * (S / Sraw (-ε))) ^ m < 1 :=
      pow_lt_one₀ (mul_pos (div_pos hS_pos (hSraw_pos ε)) (div_pos hS_pos (hSraw_pos (-ε)))).le
        hcc_lt1 (by omega)
    have hprod_pos : 0 < ∏ i : Fin m, tStar i := Finset.prod_pos fun i _ => ht_pos i
    have hmul_ge : (∏ i : Fin m, tStar i) ^ 2 ≤ (∏ i : Fin m, tu ε i) * (∏ i : Fin m, tu (-ε) i) := by
      rw [sq]
      exact mul_le_mul hopt_p hopt_m
        (Finset.prod_nonneg fun i _ => (ht_pos i).le)
        ((Finset.prod_nonneg fun i _ => (ht_pos i).le).trans hopt_p)
    rw [hprod_mul] at hmul_ge
    nlinarith [sq_pos_of_pos hprod_pos]
  -- Now `tStar i = c * y i` with `c = r ⟨0, hm⟩ > 0`!
  let i0 : Fin m := ⟨0, hm⟩
  set c : ℝ := r i0
  have hc_pos : 0 < c := hr_pos i0
  have ht_eq : ∀ i : Fin m, tStar i = c * y i := fun i => by
    have h1 : tStar i / y i = c := hr_const i i0
    exact (div_eq_iff (hy_pos i).ne').mp h1
  have hsum_eq : ∑ i : Fin m, tStar i = c * ∑ i : Fin m, y i := by
    simp_rw [ht_eq, ← Finset.mul_sum]
  have hprod_eq : ∏ i : Fin m, tStar i = c ^ m * ∏ i : Fin m, y i := by
    simp_rw [ht_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hy_prod_pos : 0 < ∏ i : Fin m, y i := Finset.prod_pos fun i _ => hy_pos i
  rw [hsum_eq, hprod_eq, mul_pow]
  unfold hkz3BlockConst
  change c ^ m * (∑ i : Fin m, y i) ^ m = ((∑ i : Fin m, y i) ^ m / ∏ i : Fin m, y i) * (c ^ m * ∏ i : Fin m, y i)
  field_simp [hy_prod_pos.ne']

end SingleBlockHKZ3

/-! ## §4  Rational Dual/DP Verifier (`checkPoolHKZ3`) & Soundness (`prod_ge_of_checkPoolHKZ3`) -/

section CheckPoolHKZ3

/-- Prefix threshold helper `F(a - 1)` extended with `F(-1) = 0` in `ℚ`. -/
def prevFQ {m : ℕ} (Fs : Fin m → ℚ) (a : Fin m) : ℚ :=
  if h : a.1 = 0 then 0 else Fs ⟨a.1 - 1, by omega⟩

/-- Prefix product helper `P(a - 1)` extended with `P(-1) = 1` in `ℚ`. -/
def prevPQ {m : ℕ} (Ps : Fin m → ℚ) (a : Fin m) : ℚ :=
  if h : a.1 = 0 then 1 else Ps ⟨a.1 - 1, by omega⟩

/-- Real prefix threshold helper `F(a - 1)` extended with `F(-1) = 0`. -/
def prevFR {m : ℕ} (F : Fin m → ℝ) (a : Fin m) : ℝ :=
  if h : a.1 = 0 then 0 else F ⟨a.1 - 1, by omega⟩

/-- Real prefix product helper `P(a - 1)` extended with `P(-1) = 1`. -/
def prevPR {m : ℕ} (P : Fin m → ℝ) (a : Fin m) : ℝ :=
  if h : a.1 = 0 then 1 else P ⟨a.1 - 1, by omega⟩

/-- **Rational HKZ-3 Pooling Verifier (`checkPoolHKZ3`):**
Given strictly increasing positive cumulative prefix lower bounds `Fs : Fin m → ℚ`, cumulative
product lower bounds `Ps : Fin m → ℚ`, and certified rational upper bounds `C_cert : ℕ → ℚ`
satisfying `hkz3BlockConst L ≤ C_cert L`, checks in pure kernel arithmetic:
1. `Fs` is strictly increasing with `0 < Fs 0` (`∀ j, prevFQ Fs j < Fs j`),
2. `∀ i, 0 < Ps i`,
3. For every block `a ≤ b` in `Fin m`:
   `Ps b * C_cert (b - a + 1) ≤ prevPQ Ps a * (Fs b - prevFQ Fs a) ^ (b - a + 1)`. -/
def checkPoolHKZ3 {m : ℕ} (Fs Ps : Fin m → ℚ) (C_cert : ℕ → ℚ) : Bool :=
  decide ((∀ j : Fin m, prevFQ Fs j < Fs j) ∧
    (∀ i : Fin m, 0 < Ps i) ∧
    (∀ a b : Fin m, a ≤ b →
      Ps b * C_cert (b.1 - a.1 + 1) ≤
        prevPQ Ps a * (Fs b - prevFQ Fs a) ^ (b.1 - a.1 + 1)))

/-- Convenience wrapper for `ds : Fin m → ℚ` (directly matching `Staged.gammaFromPool`):
sets `Ps j = ∏ i ∈ Finset.Iic j, ds i` so `∏ i, ds i = Ps (m - 1)`. -/
def checkPoolHKZ3Ds {m : ℕ} (Fs ds : Fin m → ℚ) (C_cert : ℕ → ℚ) : Bool :=
  checkPoolHKZ3 Fs (fun j => ∏ i ∈ Finset.Iic j, ds i) C_cert

private theorem continuous_finset_sum_apply' {M : ℕ} (s : Finset (Fin M)) :
    Continuous (fun t : Fin M → ℝ => ∑ i ∈ s, t i) := by
  have h : Continuous (∑ i ∈ s, fun t : Fin M → ℝ => t i) :=
    Finset.sum_induction (fun i (t : Fin M → ℝ) => t i) Continuous
      (fun _ _ hf hg => hf.add hg) continuous_const (fun i _ => continuous_apply i)
  have heq : (fun t : Fin M → ℝ => ∑ i ∈ s, t i) = ∑ i ∈ s, fun t => t i := by
    ext t; simp [Finset.sum_apply]
  rwa [heq]

private theorem continuous_finset_prod_apply' {M : ℕ} (s : Finset (Fin M)) :
    Continuous (fun t : Fin M → ℝ => ∏ i ∈ s, t i) := by
  have h : Continuous (∏ i ∈ s, fun t : Fin M → ℝ => t i) :=
    Finset.prod_induction (fun i (t : Fin M → ℝ) => t i) Continuous
      (fun _ _ hf hg => hf.mul hg) continuous_const (fun i _ => continuous_apply i)
  have heq : (fun t : Fin M → ℝ => ∏ i ∈ s, t i) = ∏ i ∈ s, fun t => t i := by
    ext t; simp [Finset.prod_apply]
  rwa [heq]

/-- Compactness for HKZ-3 prefix-sum minimization: if a feasible `t` satisfies `∏ t_i < P_tgt`,
there exists a global minimizer `tStar` over all HKZ-3 feasible sequences with `∏ tStar_i < P_tgt`. -/
private theorem exists_min_feasible_hkz3 {m₀ : ℕ}
    (t F : Fin (m₀ + 1) → ℝ) (hF0 : 0 < F ⟨0, Nat.succ_pos m₀⟩)
    (ht2 : ∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (ht3 : ∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    (hpref : ∀ k : Fin (m₀ + 1), F k ≤ ∑ i ∈ Finset.Iic k, t i)
    {P_tgt : ℝ} (hlt_prod : ∏ i : Fin (m₀ + 1), t i < P_tgt) :
    ∃ tStar : Fin (m₀ + 1) → ℝ,
      (∀ i, 0 < tStar i) ∧
      (∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * tStar i ≤ 4 * tStar ⟨i.1 + 1, h⟩) ∧
      (∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
        (tStar i) ^ 2 ≤ 2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) ∧
      (∀ k : Fin (m₀ + 1), F k ≤ ∑ i ∈ Finset.Iic k, tStar i) ∧
      (∏ i : Fin (m₀ + 1), tStar i < P_tgt) ∧
      (∀ t' : Fin (m₀ + 1) → ℝ,
        (∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t' i ≤ 4 * t' ⟨i.1 + 1, h⟩) →
        (∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
          (t' i) ^ 2 ≤ 2 * t' ⟨i.1 + 1, by omega⟩ * t' ⟨i.1 + 2, h⟩) →
        (∀ k : Fin (m₀ + 1), F k ≤ ∑ i ∈ Finset.Iic k, t' i) →
        ∏ i : Fin (m₀ + 1), tStar i ≤ ∏ i : Fin (m₀ + 1), t' i) := by
  let i0 : Fin (m₀ + 1) := ⟨0, Nat.succ_pos m₀⟩
  let L : ℝ := (3 / 4 : ℝ) ^ m₀ * F i0
  have hL_pos : 0 < L := mul_pos (by positivity) hF0
  let U : ℝ := P_tgt / L ^ m₀
  have hfeas_lower : ∀ t' : Fin (m₀ + 1) → ℝ,
      (∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * t' i ≤ 4 * t' ⟨i.1 + 1, h⟩) →
      (∀ k : Fin (m₀ + 1), F k ≤ ∑ i ∈ Finset.Iic k, t' i) →
      ∀ i : Fin (m₀ + 1), L ≤ t' i := by
    intro t' h2' hpr' i
    have h0 : F i0 ≤ t' i0 := by
      have hp0 := hpr' i0
      have hIic0 : Finset.Iic i0 = {i0} := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_singleton]
        exact ⟨fun hj => Fin.ext (Nat.eq_zero_of_le_zero hj), fun hj => hj ▸ le_rfl⟩
      simpa [hIic0] using hp0
    have hpow_i : ∀ n : ℕ, ∀ hn : n < m₀ + 1, (3 / 4 : ℝ) ^ n * F i0 ≤ t' ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero => intro hn; simpa [i0] using h0
      | succ n ihn =>
        intro hn
        have hprev := ihn (Nat.lt_of_succ_lt hn)
        have hstep := h2' ⟨n, Nat.lt_of_succ_lt hn⟩ hn
        calc (3 / 4 : ℝ) ^ (n + 1) * F i0 = (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ n * F i0) := by ring
          _ ≤ (3 / 4 : ℝ) * t' ⟨n, Nat.lt_of_succ_lt hn⟩ := by linarith
          _ ≤ t' ⟨n + 1, hn⟩ := by linarith
    have hpow_mono : (3 / 4 : ℝ) ^ m₀ ≤ (3 / 4 : ℝ) ^ i.1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt_succ i.isLt)
    exact (mul_le_mul_of_nonneg_right hpow_mono hF0.le).trans (hpow_i i.1 i.isLt)
  have hfeas_upper : ∀ t' : Fin (m₀ + 1) → ℝ,
      (∀ i : Fin (m₀ + 1), L ≤ t' i) → (∏ i : Fin (m₀ + 1), t' i ≤ P_tgt) →
      ∀ k : Fin (m₀ + 1), t' k ≤ U := by
    intro t' ht'L ht'P k
    have hLm_pos : 0 < L ^ m₀ := pow_pos hL_pos m₀
    rw [le_div_iff₀ hLm_pos]
    have herase : L ^ m₀ * t' k ≤ ∏ i : Fin (m₀ + 1), t' i := by
      rw [← Finset.mul_prod_erase Finset.univ t' (Finset.mem_univ k), mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hL_pos.le.trans (ht'L k))
      calc L ^ m₀ = ∏ _i ∈ Finset.univ.erase k, L := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
              Finset.card_univ, Fintype.card_fin]; simp
        _ ≤ ∏ i ∈ Finset.univ.erase k, t' i := by
            gcongr with i _
            exact ht'L i
    linarith
  let box : Set (Fin (m₀ + 1) → ℝ) := Set.pi Set.univ fun _ => Set.Icc L U
  let C1 : Set (Fin (m₀ + 1) → ℝ) :=
    ⋂ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), {t' | 3 * t' i ≤ 4 * t' ⟨i.1 + 1, h⟩}
  let C1b : Set (Fin (m₀ + 1) → ℝ) :=
    ⋂ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
      {t' | (t' i) ^ 2 ≤ 2 * t' ⟨i.1 + 1, by omega⟩ * t' ⟨i.1 + 2, h⟩}
  let C2 : Set (Fin (m₀ + 1) → ℝ) :=
    ⋂ k : Fin (m₀ + 1), {t' | F k ≤ ∑ i ∈ Finset.Iic k, t' i}
  let C3 : Set (Fin (m₀ + 1) → ℝ) := {t' | ∏ i : Fin (m₀ + 1), t' i ≤ P_tgt}
  let Sset : Set (Fin (m₀ + 1) → ℝ) := box ∩ (C1 ∩ (C1b ∩ (C2 ∩ C3)))
  have hS_comp : IsCompact Sset := by
    have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
    have hC1 : IsClosed C1 := isClosed_iInter fun i => isClosed_iInter fun h =>
      isClosed_le (continuous_const.mul (continuous_apply i))
        (continuous_const.mul (continuous_apply (⟨i.1 + 1, h⟩ : Fin (m₀ + 1))))
    have hC1b : IsClosed C1b := isClosed_iInter fun i => isClosed_iInter fun h =>
      isClosed_le ((continuous_apply i).pow 2)
        ((continuous_const.mul (continuous_apply (⟨i.1 + 1, by omega⟩ : Fin (m₀ + 1)))).mul
          (continuous_apply (⟨i.1 + 2, h⟩ : Fin (m₀ + 1))))
    have hC2 : IsClosed C2 := isClosed_iInter fun k =>
      isClosed_le continuous_const (continuous_finset_sum_apply' (Finset.Iic k))
    have hC3 : IsClosed C3 := isClosed_le (continuous_finset_prod_apply' Finset.univ) continuous_const
    exact hbox.inter_right (hC1.inter (hC1b.inter (hC2.inter hC3)))
  have ht_in_S : t ∈ Sset := by
    have htL := hfeas_lower t ht2 hpref
    have htU := hfeas_upper t htL hlt_prod.le
    refine ⟨fun i _ => ⟨htL i, htU i⟩, ?_, ?_, ?_, hlt_prod.le⟩
    · simp only [C1, Set.mem_iInter, Set.mem_ofPred_eq]; exact ht2
    · simp only [C1b, Set.mem_iInter, Set.mem_ofPred_eq]; exact ht3
    · simp only [C2, Set.mem_iInter, Set.mem_ofPred_eq]; exact hpref
  rcases hS_comp.exists_isMinOn ⟨t, ht_in_S⟩
      (continuous_finset_prod_apply' Finset.univ).continuousOn with ⟨tStar, htStarS, hmin⟩
  rcases htStarS with ⟨htStar_box, htStar_C1, htStar_C1b, htStar_C2, _⟩
  have htStar_2 : ∀ (i : Fin (m₀ + 1)) (h : i.1 + 1 < m₀ + 1), 3 * tStar i ≤ 4 * tStar ⟨i.1 + 1, h⟩ := by
    simpa [C1] using htStar_C1
  have htStar_3 : ∀ (i : Fin (m₀ + 1)) (h : i.1 + 2 < m₀ + 1),
      (tStar i) ^ 2 ≤ 2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩ := by
    simpa [C1b] using htStar_C1b
  have htStar_pref : ∀ k : Fin (m₀ + 1), F k ≤ ∑ i ∈ Finset.Iic k, tStar i := by
    simpa [C2] using htStar_C2
  have htStar_pos : ∀ i : Fin (m₀ + 1), 0 < tStar i :=
    fun i => hL_pos.trans_le (htStar_box i (Set.mem_univ i)).1
  have htStar_lt : ∏ i : Fin (m₀ + 1), tStar i < P_tgt :=
    (isMinOn_iff.mp hmin t ht_in_S).trans_lt hlt_prod
  refine ⟨tStar, htStar_pos, htStar_2, htStar_3, htStar_pref, htStar_lt, ?_⟩
  intro t' h2' h3' hpr'
  by_contra hlt'
  push Not at hlt'
  have ht'P : ∏ i : Fin (m₀ + 1), t' i ≤ P_tgt := (hlt'.trans htStar_lt).le
  have ht'L := hfeas_lower t' h2' hpr'
  have ht'U := hfeas_upper t' ht'L ht'P
  have ht'S : t' ∈ Sset := by
    refine ⟨fun i _ => ⟨ht'L i, ht'U i⟩, ?_, ?_, ?_, ht'P⟩
    · simp only [C1, Set.mem_iInter, Set.mem_ofPred_eq]; exact h2'
    · simp only [C1b, Set.mem_iInter, Set.mem_ofPred_eq]; exact h3'
    · simp only [C2, Set.mem_iInter, Set.mem_ofPred_eq]; exact hpr'
  linarith [isMinOn_iff.mp hmin t' ht'S]

/-- Core real-valued soundness theorem for HKZ-3 DP pooling (`prod_ge_of_dp_hkz3`). -/
theorem prod_ge_of_dp_hkz3 {m : ℕ} (hm : 0 < m)
    (F P : Fin m → ℝ) (C : ℕ → ℝ)
    (hF_strict : ∀ j : Fin m, prevFR F j < F j)
    (hP_pos : ∀ i : Fin m, 0 < P i)
    (hC : ∀ L : ℕ, 1 ≤ L → L ≤ m → hkz3BlockConst L ≤ C L)
    (hdp : ∀ a b : Fin m, a ≤ b →
      P b * C (b.1 - a.1 + 1) ≤ prevPR P a * (F b - prevFR F a) ^ (b.1 - a.1 + 1))
    (t : Fin m → ℝ) (_ht_pos : ∀ i, 0 < t i)
    (ht2 : ∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (ht3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    (hpref : ∀ k : Fin m, F k ≤ ∑ i ∈ Finset.Iic k, t i) :
    P ⟨m - 1, by omega⟩ ≤ ∏ i : Fin m, t i := by
  revert hm F P hF_strict hP_pos hC hdp t _ht_pos ht2 ht3 hpref
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm F P hF_strict hP_pos hC hdp t _ht_pos ht2 ht3 hpref
    cases m with
    | zero => omega
    | succ m₀ =>
      have hF0 : 0 < F ⟨0, Nat.succ_pos m₀⟩ := by
        simpa [prevFR] using hF_strict ⟨0, Nat.succ_pos m₀⟩
      have hF_pos : ∀ j : Fin (m₀ + 1), 0 < F j := by
        intro j
        induction j using Fin.inductionOn with
        | zero => exact hF0
        | succ j ihj =>
          have h1 := hF_strict j.succ
          have hprev : prevFR F j.succ = F j.castSucc := by
            unfold prevFR
            have hne : j.succ.1 ≠ 0 := Nat.succ_ne_zero j.1
            simp only [hne, ↓reduceDIte]
            congr 1
          rw [hprev] at h1
          exact lt_trans ihj h1
      by_contra hlt_prod
      push Not at hlt_prod
      have hlast_eq : (⟨m₀ + 1 - 1, by omega⟩ : Fin (m₀ + 1)) = ⟨m₀, Nat.lt_succ_self m₀⟩ := by
        ext; simp
      rw [hlast_eq] at hlt_prod
      rcases exists_min_feasible_hkz3 t F hF0 ht2 ht3 hpref hlt_prod with
        ⟨tStar, htStar_pos, htStar_2, htStar_3, htStar_pref, htStar_lt, htStar_opt⟩
      by_cases hact : ∃ k : Fin (m₀ + 1), k.1 + 1 < m₀ + 1 ∧ ∑ i ∈ Finset.Iic k, tStar i = F k
      · -- Case 1: Active strict prefix `k < m₀` ⇒ split into `[0..k]` and `[k+1..m₀]`!
        rcases hact with ⟨k, hk_lt, hk_eq⟩
        let m₁ : ℕ := k.1 + 1
        let m₂ : ℕ := (m₀ + 1) - m₁
        have hm₁_pos : 0 < m₁ := Nat.succ_pos _
        have hm₂_pos : 0 < m₂ := by omega
        have hm₁_lt : m₁ < m₀ + 1 := hk_lt
        have hm₂_lt : m₂ < m₀ + 1 := by omega
        let F₁ : Fin m₁ → ℝ := fun i => F ⟨i.1, i.isLt.trans hm₁_lt⟩
        let P₁ : Fin m₁ → ℝ := fun i => P ⟨i.1, i.isLt.trans hm₁_lt⟩
        let t₁ : Fin m₁ → ℝ := fun i => tStar ⟨i.1, i.isLt.trans hm₁_lt⟩
        let F₂ : Fin m₂ → ℝ := fun j => F ⟨m₁ + j.1, by omega⟩ - F k
        let P₂ : Fin m₂ → ℝ := fun j => P ⟨m₁ + j.1, by omega⟩ / P k
        let t₂ : Fin m₂ → ℝ := fun j => tStar ⟨m₁ + j.1, by omega⟩
        have hIic_left : ∀ (f : Fin (m₀ + 1) → ℝ) (i : Fin m₁),
            ∑ r ∈ Finset.Iic i, f ⟨r.1, r.isLt.trans hm₁_lt⟩ =
              ∑ r ∈ Finset.Iic ⟨i.1, i.isLt.trans hm₁_lt⟩, f r := by
          intro f i
          refine Finset.sum_bij (fun r _ => ⟨r.1, r.isLt.trans hm₁_lt⟩)
            (fun r hr => by simpa [Finset.mem_Iic] using hr)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun r hr => by
              have hr' : r.1 ≤ i.1 := Fin.le_def.mp (Finset.mem_Iic.mp hr)
              exact ⟨⟨r.1, Nat.lt_of_le_of_lt hr' i.isLt⟩, Finset.mem_Iic.mpr hr', rfl⟩)
            (fun _ _ => rfl)
        have hIic_right : ∀ (f : Fin (m₀ + 1) → ℝ) (j : Fin m₂),
            (∑ r ∈ Finset.Iic k, f r) + ∑ r ∈ Finset.Iic j, f ⟨m₁ + r.1, by omega⟩ =
              ∑ r ∈ Finset.Iic ⟨m₁ + j.1, by omega⟩, f r := by
          intro f j
          let top : Fin (m₀ + 1) := ⟨m₁ + j.1, by omega⟩
          let sL := (Finset.Iic top).filter fun x => x ≤ k
          let sR := (Finset.Iic top).filter fun x => ¬ (x ≤ k)
          have hpart : ∑ r ∈ Finset.Iic top, f r = (∑ r ∈ sL, f r) + ∑ r ∈ sR, f r :=
            (Finset.sum_filter_add_sum_filter_not (Finset.Iic top) (fun x => x ≤ k) f).symm
          have hsL_eq : sL = Finset.Iic k := by
            ext x; simp only [sL, top, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
            intro hxk; change x.1 ≤ m₁ + j.1; change x.1 ≤ k.1 at hxk; omega
          have hsR_sum : ∑ r ∈ Finset.Iic j, f ⟨m₁ + r.1, by omega⟩ = ∑ r ∈ sR, f r := by
            refine Finset.sum_bij (fun r _ => ⟨m₁ + r.1, by omega⟩)
              (fun r hr => by
                simp only [Finset.mem_Iic] at hr
                simp only [sR, top, Finset.mem_filter, Finset.mem_Iic]
                exact ⟨by change m₁ + r.1 ≤ m₁ + j.1; change r.1 ≤ j.1 at hr; omega,
                       by change ¬ (m₁ + r.1 ≤ k.1); omega⟩)
              (fun r₁ _ r₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun x hx => by
                simp only [sR, top, Finset.mem_filter, Finset.mem_Iic] at hx
                have hx1 : x.1 ≤ m₁ + j.1 := hx.1
                have hx2 : ¬ (x.1 ≤ k.1) := hx.2
                have hm1_def : m₁ = k.1 + 1 := rfl
                refine ⟨⟨x.1 - m₁, by omega⟩,
                  Finset.mem_Iic.mpr (show x.1 - m₁ ≤ j.1 by omega),
                  Fin.ext (by dsimp; omega)⟩)
              (fun _ _ => rfl)
          rw [hpart, hsL_eq, hsR_sum]
        -- Left block induction
        have hprod₁ : P₁ ⟨m₁ - 1, by omega⟩ ≤ ∏ i : Fin m₁, t₁ i :=
          ih m₁ hm₁_lt hm₁_pos F₁ P₁
            (fun j => by
              have hj := hF_strict ⟨j.1, j.isLt.trans hm₁_lt⟩
              by_cases h0 : j.1 = 0
              · simpa [prevFR, F₁, h0] using hj
              · simpa [prevFR, F₁, h0] using hj)
            (fun i => hP_pos _)
            (fun L hL1 hLm => hC L hL1 (hLm.trans hm₁_lt.le))
            (fun a b hab => by
              have hd := hdp ⟨a.1, a.isLt.trans hm₁_lt⟩ ⟨b.1, b.isLt.trans hm₁_lt⟩ hab
              by_cases h0 : a.1 = 0 <;> simpa [prevFR, prevPR, F₁, P₁, h0] using hd)
            t₁ (fun i => htStar_pos _)
            (fun i hi => htStar_2 ⟨i.1, i.isLt.trans hm₁_lt⟩ (hi.trans hm₁_lt))
            (fun i hi2 => htStar_3 ⟨i.1, i.isLt.trans hm₁_lt⟩ (hi2.trans hm₁_lt))
            (fun j => by rw [hIic_left tStar j]; exact htStar_pref _)
        -- Right block induction
        have hprod₂ : P₂ ⟨m₂ - 1, by omega⟩ ≤ ∏ j : Fin m₂, t₂ j :=
          ih m₂ hm₂_lt hm₂_pos F₂ P₂
            (fun j => by
              have hj := hF_strict ⟨m₁ + j.1, by omega⟩
              by_cases h0 : j.1 = 0
              · have hne : m₁ + j.1 ≠ 0 := by omega
                have hidx : (⟨m₁ + j.1 - 1, by omega⟩ : Fin (m₀ + 1)) = k := Fin.ext (by dsimp [m₁]; omega)
                have hj' : F k < F ⟨m₁ + j.1, by omega⟩ := by
                  simpa [prevFR, hne, hidx] using hj
                have hp0 : prevFR F₂ j = 0 := by simp [prevFR, h0]
                rw [hp0]; dsimp only [F₂]; linarith
              · have hne : m₁ + j.1 ≠ 0 := by omega
                have hidx : (⟨m₁ + j.1 - 1, by omega⟩ : Fin (m₀ + 1)) =
                    ⟨m₁ + (j.1 - 1), by omega⟩ := Fin.ext (by dsimp; omega)
                have hj' : F ⟨m₁ + (j.1 - 1), by omega⟩ < F ⟨m₁ + j.1, by omega⟩ := by
                  simpa [prevFR, hne, hidx] using hj
                have hp1 : prevFR F₂ j = F₂ ⟨j.1 - 1, by omega⟩ := by simp [prevFR, h0]
                rw [hp1]; dsimp only [F₂]; linarith)
            (fun j => div_pos (hP_pos _) (hP_pos k))
            (fun L hL1 hLm => hC L hL1 (hLm.trans hm₂_lt.le))
            (fun a b hab => by
              have hd := hdp ⟨m₁ + a.1, by omega⟩ ⟨m₁ + b.1, by omega⟩
                (by change m₁ + a.1 ≤ m₁ + b.1; change a.1 ≤ b.1 at hab; omega)
              have hlen : (m₁ + b.1) - (m₁ + a.1) + 1 = b.1 - a.1 + 1 := by omega
              have hne : m₁ + a.1 ≠ 0 := by omega
              rw [hlen] at hd
              have hFdiff : F₂ b - prevFR F₂ a =
                  F ⟨m₁ + b.1, by omega⟩ - prevFR F ⟨m₁ + a.1, by omega⟩ := by
                have hR : prevFR F ⟨m₁ + a.1, by omega⟩ = F ⟨m₁ + a.1 - 1, by omega⟩ := by
                  simp [prevFR]
                rw [hR]
                by_cases h0 : a.1 = 0
                · have hidx : (⟨m₁ + a.1 - 1, by omega⟩ : Fin (m₀ + 1)) = k :=
                    Fin.ext (by dsimp [m₁]; omega)
                  have hL : prevFR F₂ a = 0 := by simp [prevFR, h0]
                  rw [hL, hidx]; dsimp only [F₂]; ring
                · have hidx : (⟨m₁ + a.1 - 1, by omega⟩ : Fin (m₀ + 1)) =
                      ⟨m₁ + (a.1 - 1), by omega⟩ := Fin.ext (by dsimp; omega)
                  have hL : prevFR F₂ a = F₂ ⟨a.1 - 1, by omega⟩ := by simp [prevFR, h0]
                  rw [hL, hidx]; dsimp only [F₂]; ring
              have hPprev : prevPR P₂ a = prevPR P ⟨m₁ + a.1, by omega⟩ / P k := by
                have hR : prevPR P ⟨m₁ + a.1, by omega⟩ = P ⟨m₁ + a.1 - 1, by omega⟩ := by
                  simp [prevPR]
                rw [hR]
                by_cases h0 : a.1 = 0
                · have hidx : (⟨m₁ + a.1 - 1, by omega⟩ : Fin (m₀ + 1)) = k :=
                    Fin.ext (by dsimp [m₁]; omega)
                  have hL : prevPR P₂ a = 1 := by simp [prevPR, h0]
                  rw [hL, hidx, div_self (hP_pos k).ne']
                · have hidx : (⟨m₁ + a.1 - 1, by omega⟩ : Fin (m₀ + 1)) =
                      ⟨m₁ + (a.1 - 1), by omega⟩ := Fin.ext (by dsimp; omega)
                  have hL : prevPR P₂ a = P₂ ⟨a.1 - 1, by omega⟩ := by simp [prevPR, h0]
                  rw [hL, hidx]
              rw [hFdiff, hPprev]
              dsimp only [P₂]
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_right hd (hP_pos k).le)
            t₂ (fun j => htStar_pos _)
            (fun j hj => by
              have hstep := htStar_2 ⟨m₁ + j.1, by omega⟩ (by dsimp; omega)
              simpa [t₂, Nat.add_assoc] using hstep)
            (fun j hj2 => by
              have hstep := htStar_3 ⟨m₁ + j.1, by omega⟩ (by dsimp; omega)
              simpa [t₂, Nat.add_assoc] using hstep)
            (fun j => by
              have h1 := hIic_right tStar j
              have h2 := htStar_pref ⟨m₁ + j.1, by omega⟩
              dsimp only [F₂, t₂]; linarith)
        have hprod_split : ∏ r : Fin (m₀ + 1), tStar r =
            (∏ i : Fin m₁, t₁ i) * (∏ j : Fin m₂, t₂ j) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : Fin (m₀ + 1) => x ≤ k) tStar]
          congr 1
          · symm
            refine Finset.prod_bij (fun i _ => ⟨i.1, i.isLt.trans hm₁_lt⟩)
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.1 ≤ k.1; omega⟩)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun x hx => ⟨⟨x.1, by have := (Finset.mem_filter.mp hx).2; change x.1 ≤ k.1 at this; omega⟩,
                Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          · symm
            refine Finset.prod_bij (fun j _ => ⟨m₁ + j.1, by omega⟩)
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬ (m₁ + j.1 ≤ k.1); omega⟩)
              (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun x hx => ⟨⟨x.1 - m₁, by
                  have hnot := (Finset.mem_filter.mp hx).2
                  change ¬ (x.1 ≤ k.1) at hnot; have := x.isLt; omega⟩,
                Finset.mem_univ _, Fin.ext (by
                  have hnot := (Finset.mem_filter.mp hx).2
                  change ¬ (x.1 ≤ k.1) at hnot; simp; omega)⟩)
              (fun _ _ => rfl)
        have hP₁_eq : P₁ ⟨m₁ - 1, by omega⟩ = P k :=
          congrArg P (Fin.ext rfl)
        have hP₂_eq : P₂ ⟨m₂ - 1, by omega⟩ = P ⟨m₀, Nat.lt_succ_self m₀⟩ / P k := by
          dsimp only [P₂]
          have hidx : (⟨m₁ + (m₂ - 1), by omega⟩ : Fin (m₀ + 1)) = ⟨m₀, Nat.lt_succ_self m₀⟩ :=
            Fin.ext (by dsimp [m₂]; omega)
          rw [hidx]
        rw [hP₁_eq] at hprod₁
        rw [hP₂_eq] at hprod₂
        have hmul := mul_le_mul hprod₁ hprod₂
          (div_pos (hP_pos _) (hP_pos k)).le
          (Finset.prod_nonneg fun i _ => (htStar_pos _).le)
        rw [mul_div_cancel₀ _ (hP_pos k).ne', ← hprod_split] at hmul
        linarith
      · -- Case 2: NO strict prefix `k < m₀` is active!
        have hslack : ∀ k : Fin (m₀ + 1), k.1 + 1 < m₀ + 1 → F k < ∑ i ∈ Finset.Iic k, tStar i :=
          fun k hk => lt_of_le_of_ne (htStar_pref k) fun heq => hact ⟨k, hk, heq.symm⟩
        have hIic_last : ∀ f : Fin (m₀ + 1) → ℝ,
            ∑ i ∈ Finset.Iic ⟨m₀, Nat.lt_succ_self m₀⟩, f i = ∑ i : Fin (m₀ + 1), f i := fun f => by
          have hset : Finset.Iic (⟨m₀, Nat.lt_succ_self m₀⟩ : Fin (m₀ + 1)) = Finset.univ := by
            ext i; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]; exact Nat.le_of_lt_succ i.isLt
          rw [hset]
        -- Substep 2.1: Full sum is active (`∑ tStar = F m₀`) by scaling down!
        have hfull_eq : ∑ i : Fin (m₀ + 1), tStar i = F ⟨m₀, Nat.lt_succ_self m₀⟩ := by
          apply le_antisymm _ (by simpa [hIic_last] using htStar_pref ⟨m₀, Nat.lt_succ_self m₀⟩)
          by_contra hgt
          push Not at hgt
          have hall_lt : ∀ k : Fin (m₀ + 1), F k < ∑ i ∈ Finset.Iic k, tStar i := by
            intro k
            by_cases hk : k.1 + 1 < m₀ + 1
            · exact hslack k hk
            · have hkeq : k = ⟨m₀, Nat.lt_succ_self m₀⟩ := Fin.ext (by have := k.isLt; dsimp; omega)
              rw [hkeq, hIic_last]; exact hgt
          have hsum_pos : ∀ k : Fin (m₀ + 1), 0 < ∑ i ∈ Finset.Iic k, tStar i :=
            fun k => Finset.sum_pos (fun i _ => htStar_pos i) ⟨k, Finset.mem_Iic.mpr le_rfl⟩
          have hne : (Finset.univ : Finset (Fin (m₀ + 1))).Nonempty :=
            ⟨⟨0, Nat.succ_pos m₀⟩, Finset.mem_univ _⟩
          let α : ℝ := Finset.univ.sup' hne fun k => F k / ∑ i ∈ Finset.Iic k, tStar i
          have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hF0 (hsum_pos ⟨0, Nat.succ_pos m₀⟩))
            (Finset.le_sup' (fun k => F k / ∑ i ∈ Finset.Iic k, tStar i) (Finset.mem_univ _))
          have hα_lt1 : α < 1 := by
            rw [Finset.sup'_lt_iff]
            intro k _; exact (div_lt_one (hsum_pos k)).mpr (hall_lt k)
          let t' : Fin (m₀ + 1) → ℝ := fun i => α * tStar i
          have hopt := htStar_opt t'
            (fun i h => by dsimp [t']; nlinarith [htStar_2 i h])
            (fun i h => by
              dsimp [t']
              have : (α * tStar i) ^ 2 = α ^ 2 * (tStar i) ^ 2 := by ring
              have : 2 * (α * tStar ⟨i.1 + 1, by omega⟩) * (α * tStar ⟨i.1 + 2, h⟩) =
                  α ^ 2 * (2 * tStar ⟨i.1 + 1, by omega⟩ * tStar ⟨i.1 + 2, h⟩) := by ring
              nlinarith [sq_nonneg α, htStar_3 i h])
            (fun k => by
              have hle : F k / ∑ i ∈ Finset.Iic k, tStar i ≤ α :=
                Finset.le_sup' (fun r => F r / ∑ i ∈ Finset.Iic r, tStar i) (Finset.mem_univ k)
              simpa [t', Finset.mul_sum] using (div_le_iff₀ (hsum_pos k)).mp hle)
          have hprod_t' : ∏ i : Fin (m₀ + 1), t' i = α ^ (m₀ + 1) * ∏ i : Fin (m₀ + 1), tStar i := by
            simp only [t', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hpow_lt : α ^ (m₀ + 1) < 1 := pow_lt_one₀ hα_pos.le hα_lt1 (Nat.succ_ne_zero m₀)
          have hprod_pos : 0 < ∏ i : Fin (m₀ + 1), tStar i := Finset.prod_pos fun i _ => htStar_pos i
          rw [hprod_t'] at hopt
          nlinarith
        -- Substep 2.2: `tStar` satisfies `IsLocalMinHKZ3 tStar`!
        have hloc_min : IsLocalMinHKZ3 tStar := by
          refine ⟨htStar_pos, htStar_2, htStar_3, ?_⟩
          by_cases hm0 : m₀ = 0
          · refine ⟨1, one_pos, fun t' _ hsum' _ _ => ?_⟩
            subst hm0
            have ht'0 : t' 0 = tStar 0 := by simpa using hsum'
            simp [ht'0]
          · let strictSet : Finset (Fin (m₀ + 1)) := Finset.univ.filter fun k => k.1 + 1 < m₀ + 1
            have hstrict_ne : strictSet.Nonempty :=
              ⟨⟨0, Nat.succ_pos m₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
            set minSlack : ℝ := strictSet.inf' hstrict_ne fun k => (∑ i ∈ Finset.Iic k, tStar i) - F k
            have hms_pos : 0 < minSlack := by
              rw [Finset.lt_inf'_iff]
              intro k hk; exact sub_pos.mpr (hslack k (Finset.mem_filter.mp hk).2)
            refine ⟨minSlack / (2 * ((m₀ + 1 : ℕ) : ℝ)), by positivity, fun t' hclose hsum' h2' h3' => ?_⟩
            refine htStar_opt t' h2' h3' fun k => ?_
            by_cases hk : k.1 + 1 < m₀ + 1
            · have hk_mem : k ∈ strictSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
              have hms_le : minSlack ≤ (∑ i ∈ Finset.Iic k, tStar i) - F k := Finset.inf'_le _ hk_mem
              have hdiff : (∑ i ∈ Finset.Iic k, tStar i) - ∑ i ∈ Finset.Iic k, t' i ≤
                  ∑ i : Fin (m₀ + 1), |t' i - tStar i| := by
                rw [← Finset.sum_sub_distrib]
                calc ∑ i ∈ Finset.Iic k, (tStar i - t' i)
                    ≤ ∑ i ∈ Finset.Iic k, |t' i - tStar i| :=
                      Finset.sum_le_sum fun i _ => by rw [abs_sub_comm]; exact le_abs_self _
                  _ ≤ ∑ i : Fin (m₀ + 1), |t' i - tStar i| :=
                      Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
              have hsum_abs : ∑ i : Fin (m₀ + 1), |t' i - tStar i| ≤ minSlack / 2 := by
                calc ∑ i : Fin (m₀ + 1), |t' i - tStar i|
                    ≤ ∑ _i : Fin (m₀ + 1), (minSlack / (2 * ((m₀ + 1 : ℕ) : ℝ))) :=
                      Finset.sum_le_sum fun i _ => hclose i
                  _ = ((m₀ + 1 : ℕ) : ℝ) * (minSlack / (2 * ((m₀ + 1 : ℕ) : ℝ))) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  _ = minSlack / 2 := by
                      have hm_ne : ((m₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                      field_simp [hm_ne]
              linarith
            · have hkeq : k = ⟨m₀, Nat.lt_succ_self m₀⟩ := Fin.ext (by have := k.isLt; dsimp; omega)
              rw [hkeq, hIic_last, hsum', hfull_eq]
        -- Substep 2.3: Apply `hkz3_single_block_min_eq_extremal` + `hdp 0 m₀`!
        have hext := hkz3_single_block_min_eq_extremal (Nat.succ_pos m₀) hloc_min
        rw [hfull_eq] at hext
        have hdp_full := hdp ⟨0, Nat.succ_pos m₀⟩ ⟨m₀, Nat.lt_succ_self m₀⟩ (Fin.zero_le _)
        have hprevF0 : prevFR F ⟨0, Nat.succ_pos m₀⟩ = 0 := by simp [prevFR]
        have hprevP0 : prevPR P ⟨0, Nat.succ_pos m₀⟩ = 1 := by simp [prevPR]
        have hlen_full : (⟨m₀, Nat.lt_succ_self m₀⟩ : Fin (m₀ + 1)).1 -
            (⟨0, Nat.succ_pos m₀⟩ : Fin (m₀ + 1)).1 + 1 = m₀ + 1 := rfl
        rw [hprevF0, hprevP0, sub_zero, one_mul, hlen_full] at hdp_full
        have hC_ge := hC (m₀ + 1) (Nat.succ_pos m₀) le_rfl
        have hP_last_pos := hP_pos ⟨m₀, Nat.lt_succ_self m₀⟩
        have hC_pos := hkz3BlockConst_pos (m₀ + 1)
        have hle_mul : P ⟨m₀, Nat.lt_succ_self m₀⟩ * hkz3BlockConst (m₀ + 1) ≤
            hkz3BlockConst (m₀ + 1) * ∏ i : Fin (m₀ + 1), tStar i := by
          calc P ⟨m₀, Nat.lt_succ_self m₀⟩ * hkz3BlockConst (m₀ + 1)
              ≤ P ⟨m₀, Nat.lt_succ_self m₀⟩ * C (m₀ + 1) :=
                mul_le_mul_of_nonneg_left hC_ge hP_last_pos.le
            _ ≤ (F ⟨m₀, Nat.lt_succ_self m₀⟩) ^ (m₀ + 1) := hdp_full
            _ = hkz3BlockConst (m₀ + 1) * ∏ i : Fin (m₀ + 1), tStar i := hext
        have hle_final : P ⟨m₀, Nat.lt_succ_self m₀⟩ ≤ ∏ i : Fin (m₀ + 1), tStar i := by
          nlinarith
        linarith

/-- **Soundness of `checkPoolHKZ3` (`prod_ge_of_checkPoolHKZ3`):**
If `checkPoolHKZ3 Fs Ps C_cert = true` and `C_cert` upper-bounds `hkz3BlockConst L` for `1 ≤ L ≤ m`,
then EVERY positive HKZ-3 sequence `t : Fin m → ℝ` (`3 t_i ≤ 4 t_{i+1}`, `t_i² ≤ 2 t_{i+1} t_{i+2}`)
dominating the prefix thresholds `Fs` satisfies `(Ps ⟨m - 1, hm⟩ : ℝ) ≤ ∏ i : Fin m, t i`. -/
theorem prod_ge_of_checkPoolHKZ3 {m : ℕ} (hm : 0 < m)
    (Fs Ps : Fin m → ℚ) (C_cert : ℕ → ℚ)
    (hcheck : checkPoolHKZ3 Fs Ps C_cert = true)
    (hC : ∀ L : ℕ, 1 ≤ L → L ≤ m → hkz3BlockConst L ≤ (C_cert L : ℝ))
    (t : Fin m → ℝ) (ht_pos : ∀ i, 0 < t i)
    (ht2 : ∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (ht3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    (hpref : ∀ k : Fin m, (Fs k : ℝ) ≤ ∑ i ∈ Finset.Iic k, t i) :
    (Ps ⟨m - 1, by omega⟩ : ℝ) ≤ ∏ i : Fin m, t i := by
  unfold checkPoolHKZ3 at hcheck
  rcases decide_eq_true_eq.mp hcheck with ⟨hFs_inc, hPs_pos, hdp⟩
  have hprevF_cast : ∀ a : Fin m, prevFR (fun i => (Fs i : ℝ)) a = (prevFQ Fs a : ℝ) := by
    intro a; unfold prevFR prevFQ; split_ifs <;> simp
  have hprevP_cast : ∀ a : Fin m, prevPR (fun i => (Ps i : ℝ)) a = (prevPQ Ps a : ℝ) := by
    intro a; unfold prevPR prevPQ; split_ifs <;> simp
  refine prod_ge_of_dp_hkz3 hm (fun i => (Fs i : ℝ)) (fun i => (Ps i : ℝ)) (fun L => (C_cert L : ℝ))
    (fun j => by rw [hprevF_cast]; exact_mod_cast hFs_inc j)
    (fun i => by exact_mod_cast hPs_pos i)
    hC
    (fun a b hab => by
      rw [hprevF_cast, hprevP_cast]
      have hq := hdp a b hab
      exact_mod_cast hq)
    t ht_pos ht2 ht3 hpref

/-- **`ds`-Vector Wrapper (`prod_ge_of_checkPoolHKZ3Ds`):**
Drop-in HKZ-3 analogue of `Staged.kz_prod_ge_of_pooled` (`∏ ds_i ≤ ∏ t_i`) with zero change
to `NearestPlane` or Stage-2 `PddWaste`. -/
theorem prod_ge_of_checkPoolHKZ3Ds {m : ℕ} (hm : 0 < m)
    (Fs ds : Fin m → ℚ) (C_cert : ℕ → ℚ)
    (hcheck : checkPoolHKZ3Ds Fs ds C_cert = true)
    (hC : ∀ L : ℕ, 1 ≤ L → L ≤ m → hkz3BlockConst L ≤ (C_cert L : ℝ))
    (t : Fin m → ℝ) (ht_pos : ∀ i, 0 < t i)
    (ht2 : ∀ (i : Fin m) (h : i.1 + 1 < m), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (ht3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    (hpref : ∀ k : Fin m, (Fs k : ℝ) ≤ ∑ i ∈ Finset.Iic k, t i) :
    ∏ i : Fin m, (ds i : ℝ) ≤ ∏ i : Fin m, t i := by
  have h := prod_ge_of_checkPoolHKZ3 hm Fs (fun j => ∏ i ∈ Finset.Iic j, ds i) C_cert
    hcheck hC t ht_pos ht2 ht3 hpref
  have hIic : Finset.Iic (⟨m - 1, by omega⟩ : Fin m) = Finset.univ := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    change i.1 ≤ m - 1; have := i.isLt; omega
  rw [hIic, Rat.cast_prod] at h
  exact h

end CheckPoolHKZ3

/-! ## §5  Pure-Kernel Rational Sandwich & `ρ_eff(m, 3) ≥ 0.793` Certificates (`m = 11..14`) -/

section CertificatesHKZ3

/-- Pure integer-scaled sandwich verifier for the backward HKZ-3 sequence `hkz3Seq`:
certifies `lo[k] / D ≤ hkz3Seq k ≤ hi[k] / D` for all `k < M` with zero `ℚ` gcd overhead. -/
def checkHkz3IntSandwich {M : ℕ} (D : ℕ) (lo hi : Fin M → ℕ) : Bool :=
  decide (0 < D ∧
    (∀ k : Fin M, 0 < lo k ∧ lo k ≤ hi k) ∧
    (∀ h0 : 0 < M, lo ⟨0, h0⟩ ≤ D ∧ D ≤ hi ⟨0, h0⟩) ∧
    (∀ h1 : 1 < M, 3 * lo ⟨1, h1⟩ ≤ 4 * D ∧ 4 * D ≤ 3 * hi ⟨1, h1⟩) ∧
    (∀ (k : Fin M) (hk : k.1 + 2 < M),
      lo ⟨k.1 + 2, hk⟩ ^ 2 ≤ 2 * lo ⟨k.1 + 1, by omega⟩ * lo k ∧
      2 * hi ⟨k.1 + 1, by omega⟩ * hi k ≤ hi ⟨k.1 + 2, hk⟩ ^ 2))

/-- Soundness of `checkHkz3IntSandwich`: every entry `hkz3Seq k` lies in `[lo k / D, hi k / D]`. -/
theorem hkz3Seq_mem_intSandwich {M D : ℕ} {lo hi : Fin M → ℕ}
    (hcheck : checkHkz3IntSandwich D lo hi = true) :
    ∀ k : Fin M, (lo k : ℝ) / (D : ℝ) ≤ hkz3Seq k.1 ∧ hkz3Seq k.1 ≤ (hi k : ℝ) / (D : ℝ) := by
  unfold checkHkz3IntSandwich at hcheck
  rcases decide_eq_true_eq.mp hcheck with ⟨hD_pos, hpos_le, h0_ok, h1_ok, hrec_ok⟩
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  suffices hall : ∀ n : ℕ, ∀ hn : n < M,
      (lo ⟨n, hn⟩ : ℝ) / (D : ℝ) ≤ hkz3Seq n ∧ hkz3Seq n ≤ (hi ⟨n, hn⟩ : ℝ) / (D : ℝ) by
    intro k; exact hall k.1 k.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 =>
      rcases h0_ok hn with ⟨hlo, hhi⟩
      have hloR : (lo ⟨0, hn⟩ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hlo
      have hhiR : (D : ℝ) ≤ (hi ⟨0, hn⟩ : ℝ) := by exact_mod_cast hhi
      simp only [hkz3Seq]
      exact ⟨(div_le_one hDR).mpr hloR, (one_le_div hDR).mpr hhiR⟩
    | 1 =>
      rcases h1_ok hn with ⟨hlo, hhi⟩
      have hloR : (3 : ℝ) * (lo ⟨1, hn⟩ : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast hlo
      have hhiR : (4 : ℝ) * (D : ℝ) ≤ 3 * (hi ⟨1, hn⟩ : ℝ) := by exact_mod_cast hhi
      simp only [hkz3Seq]
      constructor
      · rw [div_le_div_iff₀ hDR (by norm_num : (0 : ℝ) < 3)]; linarith
      · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hDR]; linarith
    | n + 2 =>
      have hn1 : n + 1 < M := by omega
      have hn0 : n < M := by omega
      rcases ih (n + 1) (by omega) hn1 with ⟨hlo1, hhi1⟩
      rcases ih n (by omega) hn0 with ⟨hlo0, hhi0⟩
      rcases hrec_ok ⟨n, hn0⟩ hn with ⟨hlo_sq, hhi_sq⟩
      have hlo_sqR : ((lo ⟨n + 2, hn⟩ : ℝ) / (D : ℝ)) ^ 2 ≤
          2 * ((lo ⟨n + 1, hn1⟩ : ℝ) / (D : ℝ)) * ((lo ⟨n, hn0⟩ : ℝ) / (D : ℝ)) := by
        have hnat : (lo ⟨n + 2, hn⟩ : ℝ) ^ 2 ≤
            2 * (lo ⟨n + 1, hn1⟩ : ℝ) * (lo ⟨n, hn0⟩ : ℝ) := by exact_mod_cast hlo_sq
        have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := sq_pos_of_pos hDR
        have hL : ((lo ⟨n + 2, hn⟩ : ℝ) / (D : ℝ)) ^ 2 = (lo ⟨n + 2, hn⟩ : ℝ) ^ 2 / (D : ℝ) ^ 2 := by
          ring
        have hR : 2 * ((lo ⟨n + 1, hn1⟩ : ℝ) / (D : ℝ)) * ((lo ⟨n, hn0⟩ : ℝ) / (D : ℝ)) =
            (2 * (lo ⟨n + 1, hn1⟩ : ℝ) * (lo ⟨n, hn0⟩ : ℝ)) / (D : ℝ) ^ 2 := by ring
        rw [hL, hR]
        exact div_le_div_of_nonneg_right hnat hD2.le
      have hhi_sqR : 2 * ((hi ⟨n + 1, hn1⟩ : ℝ) / (D : ℝ)) * ((hi ⟨n, hn0⟩ : ℝ) / (D : ℝ)) ≤
          ((hi ⟨n + 2, hn⟩ : ℝ) / (D : ℝ)) ^ 2 := by
        have hnat : 2 * (hi ⟨n + 1, hn1⟩ : ℝ) * (hi ⟨n, hn0⟩ : ℝ) ≤
            (hi ⟨n + 2, hn⟩ : ℝ) ^ 2 := by exact_mod_cast hhi_sq
        have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := sq_pos_of_pos hDR
        have hL : 2 * ((hi ⟨n + 1, hn1⟩ : ℝ) / (D : ℝ)) * ((hi ⟨n, hn0⟩ : ℝ) / (D : ℝ)) =
            (2 * (hi ⟨n + 1, hn1⟩ : ℝ) * (hi ⟨n, hn0⟩ : ℝ)) / (D : ℝ) ^ 2 := by ring
        have hR : ((hi ⟨n + 2, hn⟩ : ℝ) / (D : ℝ)) ^ 2 = (hi ⟨n + 2, hn⟩ : ℝ) ^ 2 / (D : ℝ) ^ 2 := by
          ring
        rw [hL, hR]
        exact div_le_div_of_nonneg_right hnat hD2.le
      have hsq_eq : (hkz3Seq (n + 2)) ^ 2 = 2 * hkz3Seq (n + 1) * hkz3Seq n := hkz3Seq_sq n
      have hlo_nn : 0 ≤ (lo ⟨n + 2, hn⟩ : ℝ) / (D : ℝ) := by positivity
      have hhi_nn : 0 ≤ (hi ⟨n + 2, hn⟩ : ℝ) / (D : ℝ) := by positivity
      have hzk_nn : 0 ≤ hkz3Seq (n + 2) := (hkz3Seq_pos (n + 2)).le
      constructor
      · have hsq_le : ((lo ⟨n + 2, hn⟩ : ℝ) / (D : ℝ)) ^ 2 ≤ (hkz3Seq (n + 2)) ^ 2 := by
          rw [hsq_eq]
          calc ((lo ⟨n + 2, hn⟩ : ℝ) / (D : ℝ)) ^ 2
              ≤ 2 * ((lo ⟨n + 1, hn1⟩ : ℝ) / (D : ℝ)) * ((lo ⟨n, hn0⟩ : ℝ) / (D : ℝ)) := hlo_sqR
            _ ≤ 2 * hkz3Seq (n + 1) * hkz3Seq n := by
                have h1 : 2 * ((lo ⟨n + 1, hn1⟩ : ℝ) / (D : ℝ)) ≤ 2 * hkz3Seq (n + 1) := by linarith
                exact mul_le_mul h1 hlo0 (by positivity) (by linarith [hkz3Seq_pos (n + 1)])
        exact (sq_le_sq₀ hlo_nn hzk_nn).mp hsq_le
      · have hsq_le : (hkz3Seq (n + 2)) ^ 2 ≤ ((hi ⟨n + 2, hn⟩ : ℝ) / (D : ℝ)) ^ 2 := by
          rw [hsq_eq]
          calc 2 * hkz3Seq (n + 1) * hkz3Seq n
              ≤ 2 * ((hi ⟨n + 1, hn1⟩ : ℝ) / (D : ℝ)) * ((hi ⟨n, hn0⟩ : ℝ) / (D : ℝ)) := by
                have h1 : 2 * hkz3Seq (n + 1) ≤ 2 * ((hi ⟨n + 1, hn1⟩ : ℝ) / (D : ℝ)) := by linarith
                exact mul_le_mul h1 hhi0 (hkz3Seq_pos n).le (by positivity)
            _ ≤ ((hi ⟨n + 2, hn⟩ : ℝ) / (D : ℝ)) ^ 2 := hhi_sqR
        exact (sq_le_sq₀ hzk_nn hhi_nn).mp hsq_le

/-- Reversal invariance for sums and products of `hkz3Vec`:
`∑ i, hkz3Vec L i = ∑ i, hkz3Seq i.1` and `∏ i, hkz3Vec L i = ∏ i, hkz3Seq i.1`. -/
private theorem sum_hkz3Vec_eq_sum_seq (L : ℕ) :
    ∑ i : Fin L, hkz3Vec L i = ∑ i : Fin L, hkz3Seq i.1 := by
  refine Finset.sum_bij (fun i _ => (⟨L - 1 - i.1, by omega⟩ : Fin L))
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun j _ => ⟨⟨L - 1 - j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun _ _ => rfl)

private theorem prod_hkz3Vec_eq_prod_seq (L : ℕ) :
    ∏ i : Fin L, hkz3Vec L i = ∏ i : Fin L, hkz3Seq i.1 := by
  refine Finset.prod_bij (fun i _ => (⟨L - 1 - i.1, by omega⟩ : Fin L))
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun j _ => ⟨⟨L - 1 - j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun _ _ => rfl)

/-- **Homogeneous Upper Bound on `hkz3BlockConst L` from an Integer Sandwich:**
Because `D^L` cancels between `(∑ hi / D)^L` and `∏ (lo / D)`, any verified integer sandwich
yields the scale-free bound `hkz3BlockConst L ≤ (∑_{i < L} hi i)^L / ∏_{i < L} lo i`. -/
theorem hkz3BlockConst_le_of_intSandwich {M D : ℕ} {lo hi : Fin M → ℕ}
    (hcheck : checkHkz3IntSandwich D lo hi = true) (L : ℕ) (hLM : L ≤ M) :
    hkz3BlockConst L ≤
      (((∑ i : Fin L, hi ⟨i.1, i.isLt.trans_le hLM⟩) ^ L : ℕ) : ℝ) /
        ((∏ i : Fin L, lo ⟨i.1, i.isLt.trans_le hLM⟩ : ℕ) : ℝ) := by
  have hmem := hkz3Seq_mem_intSandwich hcheck
  unfold checkHkz3IntSandwich at hcheck
  rcases decide_eq_true_eq.mp hcheck with ⟨hD_pos, hpos_le, _, _, _⟩
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hD_pow_pos : (0 : ℝ) < (D : ℝ) ^ L := pow_pos hDR L
  have hsum_le : ∑ i : Fin L, hkz3Vec L i ≤
      ((∑ i : Fin L, hi ⟨i.1, i.isLt.trans_le hLM⟩ : ℕ) : ℝ) / (D : ℝ) := by
    rw [sum_hkz3Vec_eq_sum_seq, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (hmem ⟨i.1, i.isLt.trans_le hLM⟩).2
  have hprod_ge : ((∏ i : Fin L, lo ⟨i.1, i.isLt.trans_le hLM⟩ : ℕ) : ℝ) / (D : ℝ) ^ L ≤
      ∏ i : Fin L, hkz3Vec L i := by
    rw [prod_hkz3Vec_eq_prod_seq, Nat.cast_prod]
    have hD_prod : (D : ℝ) ^ L = ∏ _i : Fin L, (D : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hD_prod, ← Finset.prod_div_distrib]
    gcongr with i _
    exact (hmem ⟨i.1, i.isLt.trans_le hLM⟩).1
  have hlo_prod_pos : (0 : ℝ) < ((∏ i : Fin L, lo ⟨i.1, i.isLt.trans_le hLM⟩ : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun (i : Fin L) _ => (hpos_le ⟨i.1, i.isLt.trans_le hLM⟩).1
  have hsum_nn : 0 ≤ ∑ i : Fin L, hkz3Vec L i :=
    Finset.sum_nonneg fun i _ => (hkz3Vec_pos i).le
  have hnum_le : (∑ i : Fin L, hkz3Vec L i) ^ L ≤
      (((∑ i : Fin L, hi ⟨i.1, i.isLt.trans_le hLM⟩) ^ L : ℕ) : ℝ) / (D : ℝ) ^ L := by
    calc (∑ i : Fin L, hkz3Vec L i) ^ L
        ≤ (((∑ i : Fin L, hi ⟨i.1, i.isLt.trans_le hLM⟩ : ℕ) : ℝ) / (D : ℝ)) ^ L :=
          pow_le_pow_left₀ hsum_nn hsum_le L
      _ = (((∑ i : Fin L, hi ⟨i.1, i.isLt.trans_le hLM⟩) ^ L : ℕ) : ℝ) / (D : ℝ) ^ L := by
          rw [div_pow, Nat.cast_pow]
  have hden_pos : 0 < ((∏ i : Fin L, lo ⟨i.1, i.isLt.trans_le hLM⟩ : ℕ) : ℝ) / (D : ℝ) ^ L :=
    div_pos hlo_prod_pos hD_pow_pos
  unfold hkz3BlockConst
  calc (∑ i : Fin L, hkz3Vec L i) ^ L / ∏ i : Fin L, hkz3Vec L i
      ≤ ((((∑ i : Fin L, hi ⟨i.1, i.isLt.trans_le hLM⟩) ^ L : ℕ) : ℝ) / (D : ℝ) ^ L) /
          (((∏ i : Fin L, lo ⟨i.1, i.isLt.trans_le hLM⟩ : ℕ) : ℝ) / (D : ℝ) ^ L) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hprod_ge
    _ = (((∑ i : Fin L, hi ⟨i.1, i.isLt.trans_le hLM⟩) ^ L : ℕ) : ℝ) /
          ((∏ i : Fin L, lo ⟨i.1, i.isLt.trans_le hLM⟩ : ℕ) : ℝ) :=
        div_div_div_cancel_right₀ hD_pow_pos.ne' _ _

/-- Exact geometric single-block constant `G_m(ρ) = (∑_{i < m} ρ^i)^m / ρ^{m(m-1)/2}`,
defining the effective single-block ratio `ρ_eff(m, 3)` via `G_m(ρ_eff) = hkz3BlockConst m`. -/
noncomputable def geomBlockConstR (m : ℕ) (ρ : ℝ) : ℝ :=
  (∑ i : Fin m, ρ ^ i.1) ^ m / ρ ^ (m * (m - 1) / 2)

theorem geomBlockConstR_pos {m : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < geomBlockConstR m ρ := by
  unfold geomBlockConstR
  refine div_pos (pow_pos (Finset.sum_pos (fun i _ => pow_pos hρ i.1)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩) m) (pow_pos hρ _)

theorem geomBlockConstR_one (m : ℕ) : geomBlockConstR m 1 = (m : ℝ) ^ m := by
  simp [geomBlockConstR]

/-- Elementary identity: `x + x⁻¹` is strictly decreasing on `(0, 1)`. -/
private theorem add_inv_strictAntiOn {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    y + y⁻¹ < x + x⁻¹ := by
  have hy0 : 0 < y := lt_trans hx hxy
  have h1 : (x + x⁻¹) - (y + y⁻¹) = (y - x) * (1 - x * y) / (x * y) := by
    field_simp [hx.ne', hy0.ne']; ring
  have hxy1 : x * y < 1 := by
    calc x * y < 1 * 1 := mul_lt_mul'' (lt_trans hxy hy) hy hx.le hy0.le
      _ = 1 := one_mul 1
  have hpos : 0 < (y - x) * (1 - x * y) / (x * y) :=
    div_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hxy1)) (mul_pos hx hy0)
  linarith

/-- Symmetric expansion of `(∑_{i < m} ρ^i)^2 / ρ^{m-1}`:
equals `∑_{i, j} (if i ≤ j then ρ^(j - i) else (ρ^(i - j))⁻¹)`. -/
private theorem geom_sym_sum_eq (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∑ i : Fin m, ρ ^ i.1) ^ 2 / ρ ^ (m - 1) =
      ∑ i : Fin m, ∑ j : Fin m, if i.1 ≤ j.1 then ρ ^ (j.1 - i.1) else (ρ ^ (i.1 - j.1))⁻¹ := by
  have hrev : ∑ i : Fin m, ρ ^ i.1 = ∑ i : Fin m, ρ ^ (m - 1 - i.1) := by
    refine Finset.sum_bij (fun i _ => (⟨m - 1 - i.1, by omega⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j _ => ⟨⟨m - 1 - j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun i _ => by dsimp; congr 1; have := i.isLt; omega)
  have hsq : (∑ i : Fin m, ρ ^ i.1) ^ 2 =
      (∑ i : Fin m, ρ ^ (m - 1 - i.1)) * (∑ j : Fin m, ρ ^ j.1) := by
    rw [sq, ← hrev]
  rw [hsq, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i.1 ≤ j.1
  · simp only [hij, ↓reduceIte]
    rw [div_eq_iff (pow_ne_zero _ hρ.ne'), ← pow_add, ← pow_add]
    congr 1; have := i.isLt; have := j.isLt; omega
  · simp only [hij, ↓reduceIte]
    rw [div_eq_iff (pow_ne_zero _ hρ.ne')]
    have hmul : (ρ ^ (i.1 - j.1))⁻¹ * ρ ^ (m - 1) = ρ ^ (m - 1 - i.1) * ρ ^ j.1 := by
      rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hρ.ne'), ← pow_add, ← pow_add]
      congr 1; have := i.isLt; have := j.isLt; omega
    exact hmul.symm

/-- **Strict Antitonicity of `geomBlockConstR m` on `(0, 1)` for `m ≥ 2`:**
If `0 < ρ₁ < ρ₂ < 1`, then `geomBlockConstR m ρ₂ < geomBlockConstR m ρ₁`.
Hence `ρ_eff(m, 3)` is uniquely defined on `(0, 1)` and `hkz3BlockConst m ≤ geomBlockConstR m ρ₀`
certifies `ρ₀ ≤ ρ_eff(m, 3)`. -/
theorem geomBlockConstR_strictAntiOn {m : ℕ} (hm : 2 ≤ m) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (h12 : ρ₁ < ρ₂) (hρ₂ : ρ₂ < 1) :
    geomBlockConstR m ρ₂ < geomBlockConstR m ρ₁ := by
  have hρ₂_pos : 0 < ρ₂ := lt_trans hρ₁ h12
  have hm_pos : 0 < m := by omega
  let f : ℝ → Fin m → Fin m → ℝ := fun ρ i j =>
    if i.1 ≤ j.1 then ρ ^ (j.1 - i.1) else (ρ ^ (i.1 - j.1))⁻¹
  let S : ℝ → ℝ := fun ρ => (∑ i : Fin m, ρ ^ i.1) ^ 2 / ρ ^ (m - 1)
  have hS_eq : ∀ ρ : ℝ, 0 < ρ → S ρ = ∑ i : Fin m, ∑ j : Fin m, f ρ i j :=
    fun ρ hρ => geom_sym_sum_eq m hρ
  have h2S : ∀ ρ : ℝ, 0 < ρ →
      2 * S ρ = ∑ i : Fin m, ∑ j : Fin m, (f ρ i j + f ρ j i) := by
    intro ρ hρ
    rw [hS_eq ρ hρ, two_mul]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
  have hpair_le : ∀ i j : Fin m, f ρ₂ i j + f ρ₂ j i ≤ f ρ₁ i j + f ρ₁ j i := by
    intro i j
    rcases lt_trichotomy i.1 j.1 with hij | hij | hji
    · have hle : i.1 ≤ j.1 := hij.le
      have hnot : ¬ (j.1 ≤ i.1) := by omega
      simp only [f, hle, hnot, ↓reduceIte]
      have hd : j.1 - i.1 ≠ 0 := by omega
      have hpow_lt : ρ₁ ^ (j.1 - i.1) < ρ₂ ^ (j.1 - i.1) :=
        pow_lt_pow_left₀ h12 hρ₁.le hd
      have hpow_lt1 : ρ₂ ^ (j.1 - i.1) < 1 := pow_lt_one₀ hρ₂_pos.le hρ₂ hd
      exact (add_inv_strictAntiOn (pow_pos hρ₁ _) hpow_lt hpow_lt1).le
    · simp only [f, hij, le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, le_rfl]
    · have hle : j.1 ≤ i.1 := hji.le
      have hnot : ¬ (i.1 ≤ j.1) := by omega
      simp only [f, hle, hnot, ↓reduceIte]
      have hd : i.1 - j.1 ≠ 0 := by omega
      have hpow_lt : ρ₁ ^ (i.1 - j.1) < ρ₂ ^ (i.1 - j.1) :=
        pow_lt_pow_left₀ h12 hρ₁.le hd
      have hpow_lt1 : ρ₂ ^ (i.1 - j.1) < 1 := pow_lt_one₀ hρ₂_pos.le hρ₂ hd
      have hlt := add_inv_strictAntiOn (pow_pos hρ₁ _) hpow_lt hpow_lt1
      linarith
  have hpair_strict : f ρ₂ ⟨0, by omega⟩ ⟨1, by omega⟩ + f ρ₂ ⟨1, by omega⟩ ⟨0, by omega⟩ <
      f ρ₁ ⟨0, by omega⟩ ⟨1, by omega⟩ + f ρ₁ ⟨1, by omega⟩ ⟨0, by omega⟩ := by
    simp only [f, Nat.zero_le, ↓reduceIte, show ¬ (1 ≤ 0) by omega, Nat.sub_zero, pow_one]
    exact add_inv_strictAntiOn hρ₁ h12 hρ₂
  have h2S_lt : 2 * S ρ₂ < 2 * S ρ₁ := by
    rw [h2S ρ₂ hρ₂_pos, h2S ρ₁ hρ₁]
    refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => hpair_le i j)
      ⟨⟨0, by omega⟩, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ => hpair_le _ j)
        ⟨⟨1, by omega⟩, Finset.mem_univ _, hpair_strict⟩⟩
  have hS_lt : S ρ₂ < S ρ₁ := by linarith
  have hS_pos : 0 < S ρ₂ := div_pos
    (pow_pos (Finset.sum_pos (fun i _ => pow_pos hρ₂_pos i.1) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩) 2)
    (pow_pos hρ₂_pos _)
  have hsq_eq : ∀ ρ : ℝ, 0 < ρ → (geomBlockConstR m ρ) ^ 2 = (S ρ) ^ m := by
    intro ρ hρ
    unfold geomBlockConstR
    dsimp only [S]
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have h2div : m * (m - 1) / 2 * 2 = (m - 1) * m := by
      have heven : Even (m * (m - 1)) := Nat.even_mul_pred_self m
      rcases heven with ⟨k, hk⟩
      rw [mul_comm (m - 1) m, hk]; omega
    rw [h2div, show m * 2 = 2 * m by ring]
  have hsq_lt : (geomBlockConstR m ρ₂) ^ 2 < (geomBlockConstR m ρ₁) ^ 2 := by
    rw [hsq_eq ρ₂ hρ₂_pos, hsq_eq ρ₁ hρ₁]
    exact pow_lt_pow_left₀ hS_lt hS_pos.le (by omega)
  have hg1 : 0 ≤ geomBlockConstR m ρ₁ := (geomBlockConstR_pos hm_pos hρ₁).le
  have hg2 : 0 ≤ geomBlockConstR m ρ₂ := (geomBlockConstR_pos hm_pos hρ₂_pos).le
  by_contra hge
  push Not at hge
  have hsq_ge : (geomBlockConstR m ρ₁) ^ 2 ≤ (geomBlockConstR m ρ₂) ^ 2 :=
    pow_le_pow_left₀ hg1 hge 2
  linarith

/-- **Monotonicity Bridge for `ρ_eff(m, 3)`:**
If `geomBlockConstR m ρ_eff = hkz3BlockConst m` (`0 < ρ_eff < 1`) and
`hkz3BlockConst m ≤ geomBlockConstR m ρ₀` (`0 < ρ₀ < 1`), then `ρ₀ ≤ ρ_eff`. -/
theorem rho_eff_ge_of_hkz3BlockConst_le {m : ℕ} (hm : 2 ≤ m) {ρ₀ ρ_eff : ℝ}
    (_hρ₀_pos : 0 < ρ₀) (hρ₀_lt1 : ρ₀ < 1) (hρe_pos : 0 < ρ_eff) (_hρe_lt1 : ρ_eff < 1)
    (hdef : geomBlockConstR m ρ_eff = hkz3BlockConst m)
    (hle : hkz3BlockConst m ≤ geomBlockConstR m ρ₀) :
    ρ₀ ≤ ρ_eff := by
  by_contra hlt
  push Not at hlt
  have hgt := geomBlockConstR_strictAntiOn hm hρe_pos hlt hρ₀_lt1
  linarith

/-- For every `m ≥ 2`, `hkz3BlockConst m > m^m = geomBlockConstR m 1`, because the extremal
HKZ-3 vector `hkz3Vec m` is non-constant (`z_1 = 4/3 ≠ 1 = z_0`). -/
theorem pow_lt_hkz3BlockConst {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) ^ m < hkz3BlockConst m := by
  have hm_pos : 0 < m := by omega
  have hprod_pos : 0 < ∏ i : Fin m, hkz3Vec m i := Finset.prod_pos fun i _ => hkz3Vec_pos i
  unfold hkz3BlockConst
  rw [lt_div_iff₀ hprod_pos]
  let y : Fin m → ℝ := hkz3Vec m
  let S : ℝ := ∑ i : Fin m, y i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => hkz3Vec_pos i) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let x : Fin m → ℝ := fun i => (m : ℝ) * y i / S
  have hx_pos : ∀ i : Fin m, 0 < x i := fun i =>
    div_pos (mul_pos (Nat.cast_pos.mpr hm_pos) (hkz3Vec_pos i)) hS_pos
  have hx_sum : ∑ i : Fin m, (x i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hsum_x : ∑ i : Fin m, x i = (m : ℝ) := by
      dsimp only [x]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      exact mul_div_cancel_right₀ (m : ℝ) hS_pos.ne'
    linarith
  have hne_const : ∃ i : Fin m, x i ≠ 1 := by
    by_contra hall
    push Not at hall
    have h0 := hall ⟨m - 1, by omega⟩
    have h1 := hall ⟨m - 2, by omega⟩
    have hy0 : y ⟨m - 1, by omega⟩ = 1 := by
      dsimp only [y, hkz3Vec]; rw [Nat.sub_self]; rfl
    have hy1 : y ⟨m - 2, by omega⟩ = 4 / 3 := by
      dsimp only [y, hkz3Vec]
      have hidx : m - 1 - (m - 2) = 1 := by omega
      rw [hidx]; rfl
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have heq : y ⟨m - 1, by omega⟩ = y ⟨m - 2, by omega⟩ := by
      have h0' : (m : ℝ) * y ⟨m - 1, by omega⟩ = S := by
        have := (div_eq_one_iff_eq hS_pos.ne').mp h0; exact this
      have h1' : (m : ℝ) * y ⟨m - 2, by omega⟩ = S := by
        have := (div_eq_one_iff_eq hS_pos.ne').mp h1; exact this
      exact mul_left_cancel₀ hmR.ne' (h0'.trans h1'.symm)
    rw [hy0, hy1] at heq
    norm_num at heq
  rcases hne_const with ⟨i₀, hi₀⟩
  have hle_exp : ∀ i : Fin m, x i ≤ Real.exp (x i - 1) := fun i => by
    linarith [Real.add_one_le_exp (x i - 1)]
  have hlt_exp : x i₀ < Real.exp (x i₀ - 1) := by
    have hne : x i₀ - 1 ≠ 0 := sub_ne_zero.mpr hi₀
    linarith [Real.add_one_lt_exp hne]
  have hprod_lt : ∏ i : Fin m, x i < ∏ i : Fin m, Real.exp (x i - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i => Real.exp (x i - 1)) (Finset.mem_univ i₀)]
    have herase : ∏ i ∈ Finset.univ.erase i₀, x i ≤
        ∏ i ∈ Finset.univ.erase i₀, Real.exp (x i - 1) := by
      gcongr with i _
      · intro i _; exact (hx_pos i).le
      · exact hle_exp i
    have herase_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, Real.exp (x i - 1) :=
      Finset.prod_pos fun i _ => Real.exp_pos _
    calc x i₀ * ∏ i ∈ Finset.univ.erase i₀, x i
        ≤ x i₀ * ∏ i ∈ Finset.univ.erase i₀, Real.exp (x i - 1) :=
          mul_le_mul_of_nonneg_left herase (hx_pos i₀).le
      _ < Real.exp (x i₀ - 1) * ∏ i ∈ Finset.univ.erase i₀, Real.exp (x i - 1) :=
          mul_lt_mul_of_pos_right hlt_exp herase_pos
  rw [← Real.exp_sum, hx_sum, Real.exp_zero] at hprod_lt
  have hprod_x : ∏ i : Fin m, x i = ((m : ℝ) ^ m * ∏ i : Fin m, y i) / S ^ m := by
    simp only [x, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hprod_x, div_lt_one (pow_pos hS_pos m)] at hprod_lt
  exact hprod_lt

/-- **Unconditional Existence & Lower Bound on `ρ_eff(m, 3)`:**
If `hkz3BlockConst m ≤ geomBlockConstR m ρ₀` (`2 ≤ m`, `0 < ρ₀ < 1`), then there exists a
unique `ρ_eff ∈ [ρ₀, 1)` solving `geomBlockConstR m ρ_eff = hkz3BlockConst m`. -/
theorem exists_rho_eff_ge_of_hkz3BlockConst_le {m : ℕ} (hm : 2 ≤ m) {ρ₀ : ℝ}
    (hρ₀_pos : 0 < ρ₀) (hρ₀_lt1 : ρ₀ < 1)
    (hle : hkz3BlockConst m ≤ geomBlockConstR m ρ₀) :
    ∃ ρ_eff : ℝ, ρ₀ ≤ ρ_eff ∧ ρ_eff < 1 ∧ geomBlockConstR m ρ_eff = hkz3BlockConst m := by
  have hcont : ContinuousOn (geomBlockConstR m) (Set.Icc ρ₀ 1) := by
    unfold geomBlockConstR
    refine ContinuousOn.div ?_ ?_ ?_
    · refine ContinuousOn.pow ?_ m
      have hsum : Continuous (fun ρ : ℝ => ∑ i : Fin m, ρ ^ i.1) := by
        have h : Continuous (∑ i : Fin m, fun ρ : ℝ => ρ ^ i.1) := by
          refine Finset.sum_induction (fun (i : Fin m) (ρ : ℝ) => ρ ^ i.1) Continuous
            (fun _ _ hf hg => hf.add hg) continuous_const (fun i _ => continuous_pow i.1)
        have heq : (fun ρ : ℝ => ∑ i : Fin m, ρ ^ i.1) = ∑ i : Fin m, fun ρ : ℝ => ρ ^ i.1 := by
          ext ρ; simp [Finset.sum_apply]
        rwa [heq]
      exact hsum.continuousOn
    · exact (continuous_pow _).continuousOn
    · intro ρ hρ
      exact pow_ne_zero _ (lt_of_lt_of_le hρ₀_pos hρ.1).ne'
  have hgt1 : geomBlockConstR m 1 < hkz3BlockConst m := by
    rw [geomBlockConstR_one]; exact pow_lt_hkz3BlockConst hm
  have hmem : hkz3BlockConst m ∈ Set.Icc (geomBlockConstR m 1) (geomBlockConstR m ρ₀) :=
    ⟨hgt1.le, hle⟩
  obtain ⟨ρ_eff, hρ_mem, hρ_eq⟩ := intermediate_value_Icc' hρ₀_lt1.le hcont hmem
  have hρ_lt1 : ρ_eff < 1 := lt_of_le_of_ne hρ_mem.2 fun heq => by
    rw [heq] at hρ_eq; linarith
  exact ⟨ρ_eff, hρ_mem.1, hρ_lt1, hρ_eq⟩

/-- **Exact Rational Formula for `geomBlockConstR m (p / q)`:**
Clears all denominators so `hkz3BlockConst m ≤ geomBlockConstR m (p / q)` reduces to a single
pure-`ℕ` inequality check in `decide +kernel`. -/
theorem geomBlockConstR_div (m p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    geomBlockConstR m ((p : ℝ) / (q : ℝ)) =
      (((∑ i : Fin m, p ^ i.1 * q ^ (m - 1 - i.1)) ^ m : ℕ) : ℝ) /
        (((p * q) ^ (m * (m - 1) / 2) : ℕ) : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsum : ∑ i : Fin m, ((p : ℝ) / (q : ℝ)) ^ i.1 =
      ((∑ i : Fin m, p ^ i.1 * q ^ (m - 1 - i.1) : ℕ) : ℝ) / (q : ℝ) ^ (m - 1) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have hq_split : (q : ℝ) ^ (m - 1) = (q : ℝ) ^ i.1 * (q : ℝ) ^ (m - 1 - i.1) := by
      rw [← pow_add]; congr 1; have := i.isLt; omega
    rw [hq_split]
    have hne : (q : ℝ) ^ (m - 1 - i.1) ≠ 0 := pow_ne_zero _ hqR.ne'
    exact (mul_div_mul_right ((p : ℝ) ^ i.1) ((q : ℝ) ^ i.1) hne).symm
  unfold geomBlockConstR
  rw [hsum, div_pow, div_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, mul_pow, ← pow_mul]
  have hq_exp : (m - 1) * m = m * (m - 1) / 2 + m * (m - 1) / 2 := by
    have heven : Even (m * (m - 1)) := Nat.even_mul_pred_self m
    rcases heven with ⟨k, hk⟩
    rw [mul_comm (m - 1) m, hk]; omega
  rw [hq_exp, pow_add]
  have hqp : (q : ℝ) ^ (m * (m - 1) / 2) ≠ 0 := pow_ne_zero _ hqR.ne'
  have hpp : (p : ℝ) ^ (m * (m - 1) / 2) ≠ 0 := pow_ne_zero _ hpR.ne'
  field_simp [hqp, hpp]

/-- **Pure-`ℕ` Bridge Theorem (`hkz3BlockConst_le_geom_of_intCheck`):**
Combines `checkHkz3IntSandwich` with a single `ℕ` inequality to certify
`hkz3BlockConst m ≤ geomBlockConstR m (p / q)` in the kernel with zero `ℚ` gcd overhead. -/
theorem hkz3BlockConst_le_geom_of_intCheck {M D m p q : ℕ} {lo hi : Fin M → ℕ}
    (hcheck : checkHkz3IntSandwich D lo hi = true)
    (hmM : m ≤ M) (hp : 0 < p) (hq : 0 < q)
    (hineq : (∑ i : Fin m, hi ⟨i.1, i.isLt.trans_le hmM⟩) ^ m * (p * q) ^ (m * (m - 1) / 2) ≤
      (∏ i : Fin m, lo ⟨i.1, i.isLt.trans_le hmM⟩) *
        (∑ i : Fin m, p ^ i.1 * q ^ (m - 1 - i.1)) ^ m) :
    hkz3BlockConst m ≤ geomBlockConstR m ((p : ℝ) / (q : ℝ)) := by
  have hle := hkz3BlockConst_le_of_intSandwich hcheck m hmM
  unfold checkHkz3IntSandwich at hcheck
  rcases decide_eq_true_eq.mp hcheck with ⟨_, hpos_le, _, _, _⟩
  have hlo_pos : (0 : ℝ) < ((∏ i : Fin m, lo ⟨i.1, i.isLt.trans_le hmM⟩ : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun (i : Fin m) _ => (hpos_le ⟨i.1, i.isLt.trans_le hmM⟩).1
  have hpq_pos : (0 : ℝ) < (((p * q) ^ (m * (m - 1) / 2) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (Nat.mul_pos hp hq) _
  rw [geomBlockConstR_div m p q hp hq]
  refine hle.trans ?_
  rw [div_le_div_iff₀ hlo_pos hpq_pos, mul_comm (((∑ i : Fin m, p ^ i.1 * q ^ (m - 1 - i.1)) ^ m : ℕ) : ℝ)]
  exact_mod_cast hineq

/-- 14-entry integer lower table (`D = 30000`) for `hkz3Seq 0..13`. -/
def hkz3Lo14 : Fin 14 → ℕ
  | ⟨0, _⟩  => 30000
  | ⟨1, _⟩  => 40000
  | ⟨2, _⟩  => 48989
  | ⟨3, _⟩  => 62602
  | ⟨4, _⟩  => 78317
  | ⟨5, _⟩  => 99023
  | ⟨6, _⟩  => 124540
  | ⟨7, _⟩  => 157049
  | ⟨8, _⟩  => 197782
  | ⟨9, _⟩  => 249244
  | ⟨10, _⟩ => 313993
  | ⟨11, _⟩ => 395628
  | ⟨12, _⟩ => 498446
  | ⟨13, _⟩ => 628011

/-- 14-entry integer upper table (`D = 30000`) for `hkz3Seq 0..13`. -/
def hkz3Hi14 : Fin 14 → ℕ
  | ⟨0, _⟩  => 30000
  | ⟨1, _⟩  => 40000
  | ⟨2, _⟩  => 48990
  | ⟨3, _⟩  => 62604
  | ⟨4, _⟩  => 78320
  | ⟨5, _⟩  => 99027
  | ⟨6, _⟩  => 124546
  | ⟨7, _⟩  => 157057
  | ⟨8, _⟩  => 197792
  | ⟨9, _⟩  => 249258
  | ⟨10, _⟩ => 314011
  | ⟨11, _⟩ => 395651
  | ⟨12, _⟩ => 498476
  | ⟨13, _⟩ => 628049

/-- Pure-kernel verification that `(hkz3Lo14, hkz3Hi14)` with `D = 30000` is a valid sandwich
for `hkz3Seq 0..13`. -/
theorem hkz3_sandwich14_ok : checkHkz3IntSandwich 30000 hkz3Lo14 hkz3Hi14 = true := by
  decide +kernel

/-- Pure-kernel certificate: `hkz3BlockConst 11 ≤ geomBlockConstR 11 (793 / 1000)`
(actual certified `ρ_eff(11, 3) ≥ 0.7930062 > 0.793`). -/
theorem hkz3BlockConst_11_le_geom_0793 :
    hkz3BlockConst 11 ≤ geomBlockConstR 11 ((793 : ℝ) / 1000) := by
  have h := hkz3BlockConst_le_geom_of_intCheck (M := 14) (D := 30000) (m := 11)
    (p := 793) (q := 1000) hkz3_sandwich14_ok (by decide) (by decide) (by decide)
    (by decide +kernel)
  simpa using h

/-- Pure-kernel certificate: `hkz3BlockConst 12 ≤ geomBlockConstR 12 (793 / 1000)`
(actual certified `ρ_eff(12, 3) ≥ 0.7931327 > 0.793`). -/
theorem hkz3BlockConst_12_le_geom_0793 :
    hkz3BlockConst 12 ≤ geomBlockConstR 12 ((793 : ℝ) / 1000) := by
  have h := hkz3BlockConst_le_geom_of_intCheck (M := 14) (D := 30000) (m := 12)
    (p := 793) (q := 1000) hkz3_sandwich14_ok (by decide) (by decide) (by decide)
    (by decide +kernel)
  simpa using h

/-- Pure-kernel certificate: `hkz3BlockConst 13 ≤ geomBlockConstR 13 (793 / 1000)`
(actual certified `ρ_eff(13, 3) ≥ 0.7932302 > 0.793`). -/
theorem hkz3BlockConst_13_le_geom_0793 :
    hkz3BlockConst 13 ≤ geomBlockConstR 13 ((793 : ℝ) / 1000) := by
  have h := hkz3BlockConst_le_geom_of_intCheck (M := 14) (D := 30000) (m := 13)
    (p := 793) (q := 1000) hkz3_sandwich14_ok (by decide) (by decide) (by decide)
    (by decide +kernel)
  simpa using h

/-- Pure-kernel certificate: `hkz3BlockConst 14 ≤ geomBlockConstR 14 (793 / 1000)`
(actual certified `ρ_eff(14, 3) ≥ 0.7933052 > 0.793`). -/
theorem hkz3BlockConst_14_le_geom_0793 :
    hkz3BlockConst 14 ≤ geomBlockConstR 14 ((793 : ℝ) / 1000) := by
  have h := hkz3BlockConst_le_geom_of_intCheck (M := 14) (D := 30000) (m := 14)
    (p := 793) (q := 1000) hkz3_sandwich14_ok (by decide) (by decide) (by decide)
    (by decide +kernel)
  simpa using h

/-- **Certified `ρ_eff(11, 3) ≥ 0.793` (`k = 19, r = 6`):**
There exists `ρ_eff ∈ [0.793, 1)` solving `geomBlockConstR 11 ρ_eff = hkz3BlockConst 11`. -/
theorem exists_rho_eff_11_ge_0793 :
    ∃ ρ_eff : ℝ, (793 : ℝ) / 1000 ≤ ρ_eff ∧ ρ_eff < 1 ∧
      geomBlockConstR 11 ρ_eff = hkz3BlockConst 11 :=
  exists_rho_eff_ge_of_hkz3BlockConst_le (by omega) (by norm_num) (by norm_num)
    hkz3BlockConst_11_le_geom_0793

/-- **Certified `ρ_eff(12, 3) ≥ 0.793` (`k = 20, r = 6`):**
There exists `ρ_eff ∈ [0.793, 1)` solving `geomBlockConstR 12 ρ_eff = hkz3BlockConst 12`. -/
theorem exists_rho_eff_12_ge_0793 :
    ∃ ρ_eff : ℝ, (793 : ℝ) / 1000 ≤ ρ_eff ∧ ρ_eff < 1 ∧
      geomBlockConstR 12 ρ_eff = hkz3BlockConst 12 :=
  exists_rho_eff_ge_of_hkz3BlockConst_le (by omega) (by norm_num) (by norm_num)
    hkz3BlockConst_12_le_geom_0793

/-- **Certified `ρ_eff(13, 3) ≥ 0.793` (`k = 21, r = 6`):**
There exists `ρ_eff ∈ [0.793, 1)` solving `geomBlockConstR 13 ρ_eff = hkz3BlockConst 13`. -/
theorem exists_rho_eff_13_ge_0793 :
    ∃ ρ_eff : ℝ, (793 : ℝ) / 1000 ≤ ρ_eff ∧ ρ_eff < 1 ∧
      geomBlockConstR 13 ρ_eff = hkz3BlockConst 13 :=
  exists_rho_eff_ge_of_hkz3BlockConst_le (by omega) (by norm_num) (by norm_num)
    hkz3BlockConst_13_le_geom_0793

/-- **Certified `ρ_eff(14, 3) ≥ 0.793` (`k = 22, r = 6`):**
There exists `ρ_eff ∈ [0.793, 1)` solving `geomBlockConstR 14 ρ_eff = hkz3BlockConst 14`. -/
theorem exists_rho_eff_14_ge_0793 :
    ∃ ρ_eff : ℝ, (793 : ℝ) / 1000 ≤ ρ_eff ∧ ρ_eff < 1 ∧
      geomBlockConstR 14 ρ_eff = hkz3BlockConst 14 :=
  exists_rho_eff_ge_of_hkz3BlockConst_le (by omega) (by norm_num) (by norm_num)
    hkz3BlockConst_14_le_geom_0793

/-- Explicit certified upper-bound table `C_cert(L)` for `hkz3BlockConst L` (`1 ≤ L ≤ 14`),
with exact values `1` (`L = 1`) and `49/12` (`L = 2`) and relative slack `< 10⁻⁶` for `L = 3..14`. -/
def hkz3CertC14 : ℕ → ℚ
  | 1  => 1
  | 2  => 49 / 12
  | 3  => 35823 / 1250
  | 4  => 738717 / 2500
  | 5  => 1028879 / 250
  | 6  => 749338867 / 10000
  | 7  => 1737500
  | 8  => 50767708
  | 9  => 1852559191
  | 10 => 84149659974
  | 11 => 4746203859144
  | 12 => 332274225323762
  | 13 => 28875843235296767
  | 14 => 3117595285750683081
  | _  => 0

private def hkz3CertNum14 : Fin 14 → ℕ
  | ⟨0, _⟩  => 1
  | ⟨1, _⟩  => 49
  | ⟨2, _⟩  => 35823
  | ⟨3, _⟩  => 738717
  | ⟨4, _⟩  => 1028879
  | ⟨5, _⟩  => 749338867
  | ⟨6, _⟩  => 1737500
  | ⟨7, _⟩  => 50767708
  | ⟨8, _⟩  => 1852559191
  | ⟨9, _⟩  => 84149659974
  | ⟨10, _⟩ => 4746203859144
  | ⟨11, _⟩ => 332274225323762
  | ⟨12, _⟩ => 28875843235296767
  | ⟨13, _⟩ => 3117595285750683081

private def hkz3CertDen14 : Fin 14 → ℕ
  | ⟨0, _⟩  => 1
  | ⟨1, _⟩  => 12
  | ⟨2, _⟩  => 1250
  | ⟨3, _⟩  => 2500
  | ⟨4, _⟩  => 250
  | ⟨5, _⟩  => 10000
  | ⟨6, _⟩  => 1
  | ⟨7, _⟩  => 1
  | ⟨8, _⟩  => 1
  | ⟨9, _⟩  => 1
  | ⟨10, _⟩ => 1
  | ⟨11, _⟩ => 1
  | ⟨12, _⟩ => 1
  | ⟨13, _⟩ => 1

private theorem hkz3CertC14_eq_div (j : Fin 14) :
    hkz3CertC14 (j.1 + 1) = (hkz3CertNum14 j : ℚ) / (hkz3CertDen14 j : ℚ) := by
  fin_cases j <;> norm_num [hkz3CertC14, hkz3CertNum14, hkz3CertDen14]

private theorem hkz3Cert14_nat_ok :
    ∀ j : Fin 14,
      0 < hkz3CertDen14 j ∧
      (∑ i : Fin (j.1 + 1), hkz3Hi14 ⟨i.1, by omega⟩) ^ (j.1 + 1) * hkz3CertDen14 j ≤
        (∏ i : Fin (j.1 + 1), hkz3Lo14 ⟨i.1, by omega⟩) * hkz3CertNum14 j := by
  decide +kernel

/-- **Soundness of `hkz3CertC14` (`1 ≤ L ≤ 14`):**
Every entry `hkz3CertC14 L` (`1 ≤ L ≤ 14`) is a kernel-certified rational upper bound on
`hkz3BlockConst L`, ready for direct plug-in to `prod_ge_of_checkPoolHKZ3`. -/
theorem hkz3BlockConst_le_cert14 (L : ℕ) (hL1 : 1 ≤ L) (hL14 : L ≤ 14) :
    hkz3BlockConst L ≤ (hkz3CertC14 L : ℝ) := by
  let j : Fin 14 := ⟨L - 1, by omega⟩
  have hL_eq : L = j.1 + 1 := by dsimp [j]; omega
  rw [hL_eq, hkz3CertC14_eq_div j]
  have hle := hkz3BlockConst_le_of_intSandwich hkz3_sandwich14_ok (j.1 + 1) (by omega)
  have hok := hkz3Cert14_nat_ok j
  have hden_pos : (0 : ℝ) < (hkz3CertDen14 j : ℝ) := Nat.cast_pos.mpr hok.1
  have hlo_pos : (0 : ℝ) < ((∏ i : Fin (j.1 + 1), hkz3Lo14 ⟨i.1, by omega⟩ : ℕ) : ℝ) := by
    have hsw := hkz3_sandwich14_ok
    unfold checkHkz3IntSandwich at hsw
    rcases decide_eq_true_eq.mp hsw with ⟨_, hpos_le, _, _, _⟩
    exact_mod_cast Finset.prod_pos fun (i : Fin (j.1 + 1)) _ => (hpos_le ⟨i.1, by omega⟩).1
  refine hle.trans ?_
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_le_div_iff₀ hlo_pos hden_pos,
    mul_comm (hkz3CertNum14 j : ℝ)]
  exact_mod_cast hok.2

/-- Real Track G (`k = 19, n = 18, r = 6, m = 11`, `W ∈ [3.3, 3.4]`, Allikvere shifts)
prefix thresholds `Fs` scaled by `10^5` (sound floor of `10^5 · flagFdelta(18, j, a_j, 256)`). -/
def k19_m11_Fs : Fin 11 → ℚ
  | ⟨0, _⟩  => 30
  | ⟨1, _⟩  => 126
  | ⟨2, _⟩  => 272
  | ⟨3, _⟩  => 477
  | ⟨4, _⟩  => 755
  | ⟨5, _⟩  => 1141
  | ⟨6, _⟩  => 1660
  | ⟨7, _⟩  => 2330
  | ⟨8, _⟩  => 3193
  | ⟨9, _⟩  => 4297
  | ⟨10, _⟩ => 5736

/-- Pure-integer HKZ-3 DP product certificate `Ps` for `k19_m11_Fs`, achieving
`P_HKZ3 / P_HKZ2 = 1.1603×` (`+0.1487` log-product gain = `-1.338` nats on Track G). -/
def k19_m11_Ps : Fin 11 → ℚ
  | ⟨0, _⟩  => 30
  | ⟨1, _⟩  => 2880
  | ⟨2, _⟩  => 420480
  | ⟨3, _⟩  => 86198400
  | ⟨4, _⟩  => 23963155200
  | ⟨5, _⟩  => 9249777907200
  | ⟨6, _⟩  => 4800634733836800
  | ⟨7, _⟩  => 3202433944345638661
  | ⟨8, _⟩  => 2762918909634561177600
  | ⟨9, _⟩  => 3034408640153711691734652
  | ⟨10, _⟩ => 4366514033181191124406164228

/-- Pure-kernel verification of `checkPoolHKZ3` on the concrete `k = 19, m = 11` Track G slice. -/
theorem checkPoolHKZ3_k19_m11_ok :
    checkPoolHKZ3 k19_m11_Fs k19_m11_Ps hkz3CertC14 = true := by
  decide +kernel

/-- End-to-end pure-kernel concrete theorem for `k = 19, m = 11`: every positive HKZ-3 sequence
dominating `k19_m11_Fs` has product `≥ 4366514033181191124406164228` (`1.1603×` tighter than
exact HKZ-2 PAV `3763241975232959150000000000`, saving `1.338` nats on Track G). -/
theorem prod_ge_k19_m11_hkz3
    (t : Fin 11 → ℝ) (ht_pos : ∀ i, 0 < t i)
    (ht2 : ∀ (i : Fin 11) (h : i.1 + 1 < 11), 3 * t i ≤ 4 * t ⟨i.1 + 1, h⟩)
    (ht3 : ∀ (i : Fin 11) (h : i.1 + 2 < 11),
      (t i) ^ 2 ≤ 2 * t ⟨i.1 + 1, by omega⟩ * t ⟨i.1 + 2, h⟩)
    (hpref : ∀ k : Fin 11, (k19_m11_Fs k : ℝ) ≤ ∑ i ∈ Finset.Iic k, t i) :
    (k19_m11_Ps ⟨10, by omega⟩ : ℝ) ≤ ∏ i : Fin 11, t i :=
  prod_ge_of_checkPoolHKZ3 (by omega) k19_m11_Fs k19_m11_Ps hkz3CertC14
    checkPoolHKZ3_k19_m11_ok
    (fun L hL1 hL11 => hkz3BlockConst_le_cert14 L hL1 (by omega))
    t ht_pos ht2 ht3 hpref

end CertificatesHKZ3

end LonelyRunner.Hkz3Pooling
