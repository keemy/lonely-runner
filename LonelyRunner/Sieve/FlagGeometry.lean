module

public import Mathlib
public import LonelyRunner.Sieve.WeightedRounding
public import LonelyRunner.Sieve.StagedClosure

@[expose] public section

/-!
# Schur-Complement Covolume, Ellipsoidal Inclusion, and Section-Bound Bridge

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24662550`), specifically `lean/LRC17/LonelyRunner/FlagGeometry.lean`
(alongside the Schur-complement Gram–energy coupling of Allikvere `arXiv:2609.02604v2`), ported
and integrated into this repository's `LonelyRunner.WeightedRounding` and `LonelyRunner.Staged`
APIs:

1. **Ellipsoidal Inclusion (`EllipsoidalInclusion`):**
   * `two_coord_speedWeight_ineq`:
     `uⱼ² · speedWeight uᵢ + uᵢ² · speedWeight uⱼ ≤ (uᵢ + uⱼ)²` for `uᵢ, uⱼ ∈ [0, 1]`.
   * `ellipsoid_pair_diff_le`: `|uⱼ yᵢ - uᵢ yⱼ| ≤ (uᵢ + uⱼ) R` for `wNormSq q y ≤ R²`.
   * `ellipsoid_subset_avoidance`: any `y ∈ ℝⁿ` in the speed-weighted ellipsoid `wNormSq q y ≤ R²`
     admits a shift `t ∈ ℝ` with `‖y + t v‖_∞ ≤ R`.
   * `ellipsoid_avoidance_of_counterexample` and `sum_bStar_gt_last_prefix`: connects
     `ellipsoid_subset_avoidance` + `WeightedRounding.nearest_plane_weighted` + `Staged.flagB` to
     prove `((Staged.flagB n (n - 1) : ℚ) : ℝ) < ∑ i, wNormSq q (bStar i)` unconditionally for
     any counterexample (with `sum_bStar_gt_last_prefix_of_det` for unimodular integer lifts).

2. **Schur-Complement Determinant & Projected-Lattice Covolume (`SchurComplementDeterminant`):**
   * `matrix_det_lemma` (and `matrix_det_lemma_of`):
     `det (diag(d) + c • v vᵀ) = (∏ d_k) * (1 + c * ∑ v_k² / d_k)`.
   * `bordered_det_eq`: `det [[diag(d), v], [-vᵀ, 0]] = (∏ d_k) * (∑ v_k² / d_k)`.
   * `schur_complement_covol_sq`: for any basis `(b₀, …, b_{m-1})` of `v^⊥` completed by `w`
     with `⟨v, w⟩ = 1` and `|det [b | w]| = 1`, the `(m × m)` `q`-Gram matrix satisfies
     `det G = (∏ q_k) * (∑ v_k² / q_k)`.
   * `projected_covol_sq_eq` (and `projected_covol_sq_eq_bordered`): dual projected-lattice
     covolume identity `(∏ i, wNormSq q (bStar i)) * (∏ k, q k) * wNormSq q v = 1`.

3. **SectionBound Bridge (`SectionBoundBridge`):**
   * `one_le_dual_gram_mul_tail_prod`: for any `r` linearly independent integer relations
     orthogonal to `v` and `z₀, …, z_{m-1}`, `1 ≤ (A * Q * Aᵀ).det * ∏ l, wNormSq q (bStar (m + l))`.
   * `det_mul_cauchy_binet`, `det_gram_weighted_le`, `det_gram_schur_bound`: self-contained
     Cauchy–Binet & Schur-complement Gram–energy inequality.
   * `sectionBoundHolds_of_projected_covol`: connects `projected_covol_sq_eq` + KZ basis vectors
     `t_i = wNormSq q (bStar i)` (`3 * t_i ≤ 4 * t_{i+1}`) + `Staged.sectionBoundHolds_of_section_bound_R2`
     to `Staged.SectionBoundHolds v r m X tSum`, isolating cleanly the `twoR_sq * detAQA ≤ X`
     hypothesis.
   * `sectionBoundHolds_of_dual_lattice` and `sectionBoundHolds_of_dual_lattice_schur`:
     instantiations via `one_le_dual_gram_mul_tail_prod` and Schur shape factor `H_{0,r}` + cell
     Gram determinant bound `det (A * Aᵀ) ≤ D_cell`.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero
`sorry` and zero `native_decide`.
-/

namespace LonelyRunner.FlagGeometry

open scoped RealInnerProductSpace BigOperators Matrix

/-! ## §1  Ellipsoidal Inclusion & Avoidance Lower Bound (Allikvere Lemmas 3.1–3.2) -/

section EllipsoidalInclusion

open WeightedRounding

/-- Exact two-coordinate inequality for `speedWeight u = 1 + 2u - u²`:
`uⱼ² · speedWeight uᵢ + uᵢ² · speedWeight uⱼ ≤ (uᵢ + uⱼ)²` for `uᵢ, uⱼ ∈ [0, 1]`. -/
theorem two_coord_speedWeight_ineq {uᵢ uⱼ : ℝ} (hi0 : 0 ≤ uᵢ) (hi1 : uᵢ ≤ 1)
    (hj0 : 0 ≤ uⱼ) (hj1 : uⱼ ≤ 1) :
    uⱼ ^ 2 * speedWeight uᵢ + uᵢ ^ 2 * speedWeight uⱼ ≤ (uᵢ + uⱼ) ^ 2 := by
  unfold speedWeight
  have hfac : 0 ≤ 2 * uᵢ * uⱼ * ((1 - uᵢ) * (1 - uⱼ)) :=
    mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hi1) (sub_nonneg.mpr hj1))
  linarith

/-- Two-coordinate Cauchy–Schwarz difference bound inside the weighted ellipsoid
`wNormSq q y ≤ R²`: `|uⱼ yᵢ - uᵢ yⱼ| ≤ (uᵢ + uⱼ) R`. -/
theorem ellipsoid_pair_diff_le {n : ℕ} (u : Fin n → ℝ) (hu : ∀ k, 0 < u k ∧ u k ≤ 1)
    (y : Fin n → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hy : wNormSq (fun k => speedWeight (u k)) y ≤ R ^ 2) (i j : Fin n) :
    |u j * y i - u i * y j| ≤ (u i + u j) * R := by
  set q : Fin n → ℝ := fun k => speedWeight (u k)
  have hqi : 0 < q i := speedWeight_pos (hu i).1 (hu i).2
  have hqj : 0 < q j := speedWeight_pos (hu j).1 (hu j).2
  have hprod_pos : 0 < q i * q j := mul_pos hqi hqj
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, abs_zero]
    exact mul_nonneg (by linarith [(hu i).1]) hR
  · have hpair_sum : y i ^ 2 / q i + y j ^ 2 / q j ≤ wNormSq q y := by
      unfold wNormSq wInner
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ y k * y k / q k := fun k _ =>
        div_nonneg (mul_self_nonneg (y k)) (speedWeight_pos (hu k).1 (hu k).2).le
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hterm k (Finset.mem_univ k))
      rw [Finset.sum_pair hij] at hle
      simpa [sq] using hle
    have hpair_R : y i ^ 2 / q i + y j ^ 2 / q j ≤ R ^ 2 := hpair_sum.trans hy
    have hcs :
        (u j * y i - u i * y j) ^ 2 ≤
          (u j ^ 2 * q i + u i ^ 2 * q j) * (y i ^ 2 / q i + y j ^ 2 / q j) := by
      have hdiff :
          (u j ^ 2 * q i + u i ^ 2 * q j) * (y i ^ 2 / q i + y j ^ 2 / q j) -
            (u j * y i - u i * y j) ^ 2 =
              (u j * q i * y j + u i * q j * y i) ^ 2 / (q i * q j) := by
        field_simp [hqi.ne', hqj.ne']
        ring
      have hnonneg : 0 ≤ (u j * q i * y j + u i * q j * y i) ^ 2 / (q i * q j) :=
        div_nonneg (sq_nonneg _) hprod_pos.le
      linarith
    have htwo := two_coord_speedWeight_ineq (hu i).1.le (hu i).2 (hu j).1.le (hu j).2
    have hq_nonneg : 0 ≤ u j ^ 2 * q i + u i ^ 2 * q j :=
      add_nonneg (mul_nonneg (sq_nonneg _) hqi.le) (mul_nonneg (sq_nonneg _) hqj.le)
    have hsq_le : (u j * y i - u i * y j) ^ 2 ≤ ((u i + u j) * R) ^ 2 := by
      calc (u j * y i - u i * y j) ^ 2
          ≤ (u j ^ 2 * q i + u i ^ 2 * q j) * (y i ^ 2 / q i + y j ^ 2 / q j) := hcs
        _ ≤ (u j ^ 2 * q i + u i ^ 2 * q j) * R ^ 2 :=
            mul_le_mul_of_nonneg_left hpair_R hq_nonneg
        _ ≤ (u i + u j) ^ 2 * R ^ 2 :=
            mul_le_mul_of_nonneg_right htwo (sq_nonneg R)
        _ = ((u i + u j) * R) ^ 2 := by ring
    have hrhs_nonneg : 0 ≤ (u i + u j) * R := mul_nonneg (by linarith [(hu i).1, (hu j).1]) hR
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hrhs_nonneg)

/-- **Ellipsoidal Inclusion (`ellipsoid_subset_avoidance`, Allikvere Lemmas 3.1–3.2):**
For positive speeds `v : Fin n → ℕ` (`0 < n`) with maximum `v k₀` and weights
`q k = speedWeight (v k / v k₀)`, every `y : Fin n → ℝ` in the ellipsoid `wNormSq q y ≤ R²`
(`0 ≤ R`) can be shifted along `v` into the `L^∞` box `[-R, R]^n`:
`∃ t : ℝ, ∀ k, |y k + t * (v k : ℝ)| ≤ R`. -/
theorem ellipsoid_subset_avoidance {n : ℕ} (hn : 0 < n) (v : Fin n → ℕ) (hv : ∀ k, 0 < v k)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀) (y : Fin n → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hy : wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) y ≤ R ^ 2) :
    ∃ t : ℝ, ∀ k : Fin n, |y k + t * (v k : ℝ)| ≤ R := by
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  set u : Fin n → ℝ := fun k => (v k : ℝ) / M
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv k)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k))⟩
  have hinterval : ∀ i j : Fin n, (-y i - R) / (v i : ℝ) ≤ (-y j + R) / (v j : ℝ) := by
    intro i j
    have hvi : (0 : ℝ) < (v i : ℝ) := Nat.cast_pos.mpr (hv i)
    have hvj : (0 : ℝ) < (v j : ℝ) := Nat.cast_pos.mpr (hv j)
    have hpair := ellipsoid_pair_diff_le u hu y hR hy i j
    have hlower := (abs_le.mp hpair).1
    have hscaled : M * (-((u i + u j) * R)) ≤ M * (u j * y i - u i * y j) :=
      mul_le_mul_of_nonneg_left hlower hM_pos.le
    have hlhs_eq : M * (-((u i + u j) * R)) = -(((v i : ℝ) + (v j : ℝ)) * R) := by
      dsimp only [u]
      field_simp [hM_pos.ne']
    have hrhs_eq : M * (u j * y i - u i * y j) = (v j : ℝ) * y i - (v i : ℝ) * y j := by
      dsimp only [u]
      field_simp [hM_pos.ne']
    rw [hlhs_eq, hrhs_eq] at hscaled
    rw [div_le_div_iff₀ hvi hvj]
    have hsub : (-y j + R) * (v i : ℝ) - (-y i - R) * (v j : ℝ) =
        ((v j : ℝ) * y i - (v i : ℝ) * y j) - (-(((v i : ℝ) + (v j : ℝ)) * R)) := by ring
    linarith [hscaled, hsub]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set t : ℝ := Finset.univ.sup' hne (fun i => (-y i - R) / (v i : ℝ))
  refine ⟨t, fun k => ?_⟩
  have hvk : (0 : ℝ) < (v k : ℝ) := Nat.cast_pos.mpr (hv k)
  have hlo : (-y k - R) / (v k : ℝ) ≤ t :=
    Finset.le_sup' (fun i => (-y i - R) / (v i : ℝ)) (Finset.mem_univ k)
  have hhi : t ≤ (-y k + R) / (v k : ℝ) := by
    apply Finset.sup'_le hne
    intro i _
    exact hinterval i k
  have h1 : -y k - R ≤ t * (v k : ℝ) := (div_le_iff₀ hvk).mp hlo
  have h2 : t * (v k : ℝ) ≤ -y k + R := (le_div_iff₀ hvk).mp hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Primal-weight corollary: since `1 ≤ speedWeight (u k)`, any `y` satisfying the tighter
quadratic bound `∑ k, speedWeight (u k) * y k ^ 2 ≤ R ^ 2` automatically satisfies
`wNormSq (fun k => speedWeight (u k)) y ≤ R ^ 2` and hence the avoidance shift property. -/
theorem ellipsoid_primal_le_wNormSq {n : ℕ} (u : Fin n → ℝ) (hu : ∀ k, 0 < u k ∧ u k ≤ 1)
    (y : Fin n → ℝ) :
    wNormSq (fun k => speedWeight (u k)) y ≤ ∑ k : Fin n, speedWeight (u k) * y k ^ 2 := by
  unfold wNormSq wInner
  refine Finset.sum_le_sum fun k _ => ?_
  have hq1 : 1 ≤ speedWeight (u k) := one_le_speedWeight (hu k).1.le (hu k).2
  have hq0 : 0 < speedWeight (u k) := lt_of_lt_of_le zero_lt_one hq1
  rw [div_le_iff₀ hq0]
  have hsq : y k * y k ≤ speedWeight (u k) * y k ^ 2 * speedWeight (u k) := by
    have hqsq : 1 ≤ speedWeight (u k) * speedWeight (u k) := by nlinarith
    have heq : speedWeight (u k) * y k ^ 2 * speedWeight (u k) =
        (speedWeight (u k) * speedWeight (u k)) * (y k * y k) := by ring
    rw [heq]
    exact le_mul_of_one_le_left (mul_self_nonneg (y k)) hqsq
  exact hsq

/-- **Lonely Runner Avoidance Contrapositive:**
If `v : Fin n → ℕ` (`2 ≤ n`) is a counterexample (`IsCounterexample v`) and `z : Fin n → ℤ`,
`τ : ℝ`, then `wNormSq q (1/2 - z - τ v) > ((n - 1) / (2 * (n + 1))) ^ 2`. -/
theorem ellipsoid_avoidance_of_counterexample {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℕ}
    (hv : IsCounterexample v) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin n → ℤ) (τ : ℝ) :
    (((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) ^ 2 <
      wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ)))
        (fun k => (1 / 2 : ℝ) - (z k : ℝ) - τ * (v k : ℝ)) := by
  by_contra hle
  push Not at hle
  set R : ℝ := ((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR_nonneg : 0 ≤ R := div_nonneg (by linarith) (by positivity)
  set y : Fin n → ℝ := fun k => (1 / 2 : ℝ) - (z k : ℝ) - τ * (v k : ℝ)
  obtain ⟨t, ht⟩ := ellipsoid_subset_avoidance (by omega) v hv.1 k₀ hmax y hR_nonneg hle
  apply hv.2
  apply hasLR_of_exists_real_time
  refine ⟨τ - t, fun k => ?_⟩
  have hk := abs_le.mp (ht k)
  have heq : (τ - t) * (v k : ℝ) = ((1 / 2 : ℝ) - (y k + t * (v k : ℝ))) - (z k : ℤ) := by
    dsimp only [y]
    ring
  rw [heq, distToInt_sub_intCast]
  have h1 : ((0 : ℤ) : ℝ) + 1 / ((n : ℝ) + 1) ≤ (1 / 2 : ℝ) - (y k + t * (v k : ℝ)) := by
    have hR_eq : (1 / 2 : ℝ) - R = 1 / ((n : ℝ) + 1) := by
      dsimp only [R]; field_simp; ring
    simp only [Int.cast_zero, zero_add]
    linarith [hk.2]
  have h2 : (1 / 2 : ℝ) - (y k + t * (v k : ℝ)) ≤ ((0 : ℤ) : ℝ) + 1 - 1 / ((n : ℝ) + 1) := by
    have hR_eq : (1 / 2 : ℝ) + R = 1 - 1 / ((n : ℝ) + 1) := by
      dsimp only [R]; field_simp; ring
    simp only [Int.cast_zero, zero_add]
    linarith [hk.1]
  exact le_distToInt_of_mem_Icc 0 h1 h2

/-- **Unconditional Full-Rank Prefix Lower Bound (`sum_bStar_gt_last_prefix`):**
Combining `ellipsoid_avoidance_of_counterexample` with `WeightedRounding.nearest_plane_weighted`,
any `wInner q`-orthogonal Gram–Schmidt basis `bStar : Fin (n - 1) → (Fin n → ℝ)` of an integer
lattice lift `z` spanning `v^⊥` (with `span (insert vR (range zR)) = ⊤`) unconditionally
satisfies `((Staged.flagB n (n - 1) : ℚ) : ℝ) < ∑ i, wNormSq q (bStar i)` when
`IsCounterexample v`. -/
theorem sum_bStar_gt_last_prefix {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hspan : Submodule.span ℝ (insert (fun k => (v k : ℝ))
      (Set.range fun i : Fin (n - 1) => fun k => (z i k : ℝ))) = ⊤)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k})) :
    ((Staged.flagB n (n - 1) : ℚ) : ℝ) <
      ∑ i : Fin (n - 1), wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) := by
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  set q : Fin n → ℝ := fun k => speedWeight ((v k : ℝ) / M)
  have hq : ∀ k, 0 < q k := fun k =>
    speedWeight_pos (div_pos (Nat.cast_pos.mpr (hv.1 k)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k)))
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  set halfVec : Fin n → ℝ := fun _ => (1 / 2 : ℝ)
  have hzV : ∀ i : Fin (n - 1), (fun k => (z i k : ℝ)) ∈ (⊤ : Submodule ℝ (Fin n → ℝ)) :=
    fun _ => Submodule.mem_top
  have hV_le : (⊤ : Submodule ℝ (Fin n → ℝ)) ≤
      Submodule.span ℝ (insert vR (Set.range fun i : Fin (n - 1) => fun k => (z i k : ℝ))) := by
    rw [hspan]
  obtain ⟨z_sum, _, hnorm⟩ := nearest_plane_weighted q hq vR z ⊤ hzV hV_le bStar horth hgs
    (θ := halfVec) Submodule.mem_top
  set τ : ℝ := wInner q (halfVec - fun k => (z_sum k : ℝ)) vR / wNormSq q vR
  have hproj_eq : wProjOff q vR (halfVec - fun k => (z_sum k : ℝ)) =
      fun k => (1 / 2 : ℝ) - (z_sum k : ℝ) - τ * (v k : ℝ) := by
    ext k
    rfl
  rw [hproj_eq] at hnorm
  have hgt := ellipsoid_avoidance_of_counterexample hn hv k₀ hmax z_sum τ
  have hlt : (((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) ^ 2 <
      (1 / 4 : ℝ) * ∑ i : Fin (n - 1), wNormSq q (bStar i) :=
    lt_of_lt_of_le hgt hnorm
  have hB_eq : ((Staged.flagB n (n - 1) : ℚ) : ℝ) =
      4 * (((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) ^ 2 := by
    unfold Staged.flagB
    have hn1 : 1 ≤ n := by omega
    push_cast [Nat.cast_sub hn1]
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn_ne]
    ring
  rw [hB_eq]
  linarith

/-- **Clearance-Point Avoidance Contrapositive (`ellipsoid_clearance_avoidance_of_counterexample`):**
For any clearance point `θ : Fin n → ℝ` with `∀ k, c ≤ distToInt (θ k)` (`1 / (n + 1) ≤ c`) and
counterexample `v`, the weighted ellipsoid norm exceeds `(c - 1 / (n + 1)) ^ 2` for every `z, τ`. -/
theorem ellipsoid_clearance_avoidance_of_counterexample {n : ℕ} (hn : 1 ≤ n) {v : Fin n → ℕ}
    (hv : IsCounterexample v) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (θ : Fin n → ℝ) {c : ℝ} (hc : 1 / ((n : ℝ) + 1) ≤ c) (hθ : ∀ k, c ≤ distToInt (θ k))
    (z : Fin n → ℤ) (τ : ℝ) :
    (c - 1 / ((n : ℝ) + 1)) ^ 2 <
      wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ)))
        (fun k => θ k - (z k : ℝ) - τ * (v k : ℝ)) := by
  by_contra hle
  push Not at hle
  set R : ℝ := c - 1 / ((n : ℝ) + 1)
  have hR_nonneg : 0 ≤ R := sub_nonneg.mpr hc
  set y : Fin n → ℝ := fun k => θ k - (z k : ℝ) - τ * (v k : ℝ)
  obtain ⟨t, ht⟩ := ellipsoid_subset_avoidance hn v hv.1 k₀ hmax y hR_nonneg hle
  apply hv.2
  apply hasLR_of_exists_real_time
  refine ⟨τ - t, fun k => ?_⟩
  have hk : |y k + t * (v k : ℝ)| ≤ R := ht k
  have hθ_eq : θ k = (z k : ℤ) + ((τ - t) * (v k : ℝ) + (y k + t * (v k : ℝ))) := by
    dsimp only [y]; ring
  have hdist : distToInt (θ k) ≤ distToInt ((τ - t) * (v k : ℝ)) + |y k + t * (v k : ℝ)| := by
    rw [hθ_eq, distToInt_intCast_add]
    exact le_trans (distToInt_add_le _ _) (add_le_add le_rfl (distToInt_le_abs _))
  have hck := hθ k
  dsimp only [R] at hk hck hdist ⊢
  linarith

/-- **Subspace `L^2`-Center Prefix Lower Bound (`sum_bStar_gt_l2`):**
For any `θ ∈ span(vR, z₀, …, z_{m-1})` satisfying a weighted ellipsoid lower bound `C / 4 < wNormSq q (θ - z - τ v)`
on all integer translations `z` and speed shifts `τ`, `C < ∑ i : Fin m, wNormSq q (bStar i)`. -/
theorem sum_bStar_gt_l2 {n m : ℕ} (hm : m ≤ n - 1)
    {v : Fin n → ℕ} (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (θ : Fin n → ℝ)
    (hθ_span : θ ∈ Submodule.span ℝ (insert (fun k => (v k : ℝ))
      (Set.range fun i : Fin m => fun k => (z ⟨i.1, by omega⟩ k : ℝ))))
    {C : ℝ}
    (hl2 : ∀ (z_sum : Fin n → ℤ) (τ : ℝ), C / 4 <
      wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ)))
        (fun k => θ k - (z_sum k : ℝ) - τ * (v k : ℝ))) :
    C < ∑ i : Fin m, wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) := by
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  set q : Fin n → ℝ := fun k => speedWeight ((v k : ℝ) / M)
  have hq : ∀ k, 0 < q k := fun k =>
    speedWeight_pos (div_pos (Nat.cast_pos.mpr (hv k)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k)))
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  let z_sub : Fin m → (Fin n → ℤ) := fun i => z ⟨i.1, by omega⟩
  let bStar_sub : Fin m → (Fin n → ℝ) := fun i => bStar ⟨i.1, by omega⟩
  let V : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ (insert vR (Set.range fun i : Fin m => fun k => (z_sub i k : ℝ)))
  have hzV : ∀ i : Fin m, (fun k => (z_sub i k : ℝ)) ∈ V := fun i =>
    Submodule.subset_span (Set.mem_insert_of_mem vR ⟨i, rfl⟩)
  have horth_sub : ∀ ⦃i k : Fin m⦄, i < k → wInner q (bStar_sub i) (bStar_sub k) = 0 :=
    fun i k hik => horth (show (⟨i.1, by omega⟩ : Fin (n - 1)) < ⟨k.1, by omega⟩ from hik)
  have hgs_sub : ∀ k : Fin m,
      wProjOff q vR (fun m => (z_sub k m : ℝ)) - bStar_sub k ∈
        Submodule.span ℝ ((fun i => wProjOff q vR (fun m => (z_sub i m : ℝ))) '' {i : Fin m | i < k}) := by
    intro k
    have hk := hgs ⟨k.1, by omega⟩
    have himg :
        (fun i : Fin (n - 1) => wProjOff q vR (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < ⟨k.1, by omega⟩} =
          (fun i : Fin m => wProjOff q vR (fun m => (z_sub i m : ℝ))) '' {i : Fin m | i < k} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.1, by have : i.1 < k.1 := hi; omega⟩, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.1, by omega⟩, hi, rfl⟩
    rw [← himg]
    exact hk
  obtain ⟨z_sum, _, hnorm⟩ := nearest_plane_weighted q hq vR z_sub V hzV le_rfl
    bStar_sub horth_sub hgs_sub (θ := θ) hθ_span
  set τ : ℝ := wInner q (θ - fun k => (z_sum k : ℝ)) vR / wNormSq q vR
  have hproj_eq : wProjOff q vR (θ - fun k => (z_sum k : ℝ)) =
      fun k => θ k - (z_sum k : ℝ) - τ * (v k : ℝ) := by
    ext k; rfl
  rw [hproj_eq] at hnorm
  have hgt := hl2 z_sum τ
  linarith

/-- **Subspace Clearance Prefix Lower Bound (`sum_bStar_gt_clearance`):**
For any clearance point `θ ∈ span(vR, z₀, …, z_{m-1})` (`m ≤ n - 1`) satisfying
`∀ k, c ≤ distToInt (θ k)` with `1 / (n + 1) ≤ c`, weighted nearest-plane rounding on the first
`m` KZ-basis vectors `bStar` yields `4 * (c - 1 / (n + 1)) ^ 2 < ∑ i : Fin m, wNormSq q (bStar i)`.
Specializes to `1/4`-point (`c = 1/4`, `quarterBQP`) and `2/9`-point (`c = 2/9`) clearances. -/
theorem sum_bStar_gt_clearance {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (θ : Fin n → ℝ)
    (hθ_span : θ ∈ Submodule.span ℝ (insert (fun k => (v k : ℝ))
      (Set.range fun i : Fin m => fun k => (z ⟨i.1, by omega⟩ k : ℝ))))
    {c : ℝ} (hc : 1 / ((n : ℝ) + 1) ≤ c) (hθ_dist : ∀ k, c ≤ distToInt (θ k)) :
    4 * (c - 1 / ((n : ℝ) + 1)) ^ 2 <
      ∑ i : Fin m, wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) :=
  sum_bStar_gt_l2 hm hv.1 k₀ hmax z bStar horth hgs θ hθ_span (fun z_sum τ => by
    have hgt := ellipsoid_clearance_avoidance_of_counterexample hn hv k₀ hmax θ hc hθ_dist z_sum τ
    linarith)

/-! ### §1b  Exact Coordinatewise-Weight `qmax(t)` L²-Center Certificates (`ex1`, `ex2`, `ex3`) -/

/-- Exceptional `(4, 6, D = 48)` lattice kernel direction `x'`. -/
def ex1X : Fin 6 → ℤ := ![0, 1, 1, 1, 1, 2]

/-- Exceptional `(4, 6, D = 48)` lattice kernel direction `y'`. -/
def ex1Y : Fin 6 → ℤ := ![1, -1, 0, 1, 2, 1]

/-- Exceptional `(4, 6, D = 64)` first lattice kernel direction `x'`. -/
def ex2X : Fin 6 → ℤ := ![0, 1, 1, 1, 1, 2]

/-- Exceptional `(4, 6, D = 64)` first lattice kernel direction `y'`. -/
def ex2Y : Fin 6 → ℤ := ![1, -2, -1, 0, 1, 1]

/-- Exceptional `(4, 6, D = 64)` second lattice kernel direction `x'`. -/
def ex3X : Fin 6 → ℤ := ![0, 1, 1, 1, 1, 2]

/-- Exceptional `(4, 6, D = 64)` second lattice kernel direction `y'`. -/
def ex3Y : Fin 6 → ℤ := ![1, -1, 0, 1, 2, -1]

/-- Certified `qmax(t)` `ex1 (D = 48)` `L²`-floor numerators (`× 10⁻⁴`) for `n = 15..20`. -/
def ex1C : ℕ → ℕ
  | 15 => 760
  | 16 => 824
  | 17 => 864
  | 18 => 901
  | 19 => 935
  | 20 => 966
  | _ => 0

/-- Certified `ex2` / `ex3 (D = 64)` `L²`-floor numerators (`× 10⁻⁴`) for `n = 15..20`. -/
def ex23C : ℕ → ℕ
  | 15 => 1680
  | 16 => 1734
  | 17 => 1783
  | 18 => 1828
  | 19 => 1868
  | 20 => 1905
  | _ => 0

/-- Computable rational absolute value. -/
def absQ (x : ℚ) : ℚ := if x < 0 then -x else x

/-- Computable rational minimum. -/
def minQ (x y : ℚ) : ℚ := if x ≤ y then x else y

/-- Computable rational maximum. -/
def maxQ (x y : ℚ) : ℚ := if x ≤ y then y else x

/-- Computable rational distance-to-integer `min(a % den, den - a % den) / den` for `0 < den`. -/
def distToIntQ (a den : ℤ) : ℚ :=
  let r := a % den
  ((if r ≤ den - r then r else den - r : ℤ) : ℚ) / (den : ℚ)

/-- Computable `Fin 6 → ℚ` sum avoiding `Finset`/`Quotient` kernel overhead. -/
def sum6 (f : Fin 6 → ℚ) : ℚ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

/-- Computable `speedWeight` on `ℚ`. -/
def speedWeightQ (u : ℚ) : ℚ := 1 + 2 * u - u ^ 2

/-- Computable 2D quadratic Cauchy–Schwarz certificate checker on `Fin 6`. -/
def checkQuadCert6 (n C_num C_den : ℕ) (x' y' : Fin 6 → ℤ) (qm : Fin 6 → ℚ)
    (p1 p2 den : ℤ) : Bool :=
  let w : Fin 6 → ℚ := fun i => 1 / qm i
  let Aw : ℚ := sum6 fun i => w i * (x' i : ℚ) ^ 2
  let Bw : ℚ := sum6 fun i => w i * (x' i : ℚ) * (y' i : ℚ)
  let Cw : ℚ := sum6 fun i => w i * (y' i : ℚ) ^ 2
  decide (0 < den) &&
  decide (∀ j : Fin 6, 0 < qm j) &&
  decide (∀ j : Fin 6,
    let rj : ℚ := distToIntQ (p1 * x' j + p2 * y' j) den - 1 / ((n : ℚ) + 1)
    0 < rj ∧
    (C_num : ℚ) / (4 * (C_den : ℚ)) *
        ((y' j : ℚ) ^ 2 * Aw - 2 * (x' j : ℚ) * (y' j : ℚ) * Bw + (x' j : ℚ) ^ 2 * Cw) ≤
      (Aw * Cw - Bw ^ 2) * rj ^ 2)

/-- Interval piece for `ex1` `qmax(t)` certification (`isS = false` parametrizes `t = β / α ∈ [lo, hi]`;
`isS = true` parametrizes `s = α / β ∈ [lo, hi]`). -/
structure Ex1Piece where
  isS : Bool
  lo : ℚ
  hi : ℚ
  i0 : Fin 6
  p1 : ℤ
  p2 : ℤ
  den : ℤ
  deriving DecidableEq, Repr

/-- Endpoint value `s * x'_j + y'_j` (when `isS = true`) or `x'_j + t * y'_j` (when `isS = false`). -/
def ex1ValEnd (isS : Bool) (k : ℚ) (j : Fin 6) : ℚ :=
  if isS then k * (ex1X j : ℚ) + (ex1Y j : ℚ) else (ex1X j : ℚ) + k * (ex1Y j : ℚ)

/-- Guaranteed rational lower bound on `max_i |val_i|` across `[p.lo, p.hi]` from coordinate `p.i0`. -/
def ex1PieceLB (p : Ex1Piece) : ℚ :=
  minQ (absQ (ex1ValEnd p.isS p.lo p.i0)) (absQ (ex1ValEnd p.isS p.hi p.i0))

/-- Coordinatewise `speedWeight` upper bound `qm` on piece `p`. -/
def ex1QmaxOfPiece (p : Ex1Piece) : Fin 6 → ℚ :=
  let lb := ex1PieceLB p
  fun j =>
    speedWeightQ (minQ 1 (maxQ (absQ (ex1ValEnd p.isS p.lo j)) (absQ (ex1ValEnd p.isS p.hi j)) / lb))

/-- Computable validity and quadratic certificate check on one `Ex1Piece`. -/
def checkEx1Piece (n C_num C_den : ℕ) (p : Ex1Piece) : Bool :=
  let vlo := ex1ValEnd p.isS p.lo p.i0
  let vhi := ex1ValEnd p.isS p.hi p.i0
  decide (p.lo ≤ p.hi) &&
  decide ((0 ≤ vlo ∧ 0 ≤ vhi) ∨ (vlo ≤ 0 ∧ vhi ≤ 0)) &&
  decide (0 < ex1PieceLB p) &&
  checkQuadCert6 n C_num C_den ex1X ex1Y (ex1QmaxOfPiece p) p.p1 p.p2 p.den

/-- Computable interval coverage check on `[a, b]`. -/
def coversIcc (a b : ℚ) : List (ℚ × ℚ) → Bool
  | [] => decide (b < a)
  | (lo, hi) :: rest => decide (lo ≤ a) && (decide (b ≤ hi) || coversIcc hi b rest)

/-- Compact 4-piece partition of `s = α / β ∈ [-1/2, 1/2]` (`|t| ≥ 2`) for `ex1`. -/
def ex1SPieces : List Ex1Piece :=
  [ ⟨true, -1 / 2, -1 / 4, 4, 10, 39, 73⟩,
    ⟨true, -1 / 4, -1 / 12, 4, 10, 39, 73⟩,
    ⟨true, -1 / 12, 1 / 6, 4, 12, 5, 36⟩,
    ⟨true, 1 / 6, 1 / 2, 4, 10, 24, 73⟩ ]

/-- Compact 11-piece partition of `t = β / α ∈ [-2, 2]` for `ex1`. -/
def ex1TPieces : List Ex1Piece :=
  [ ⟨false, -2, -4 / 3, 1, 10, 39, 73⟩,
    ⟨false, -4 / 3, -13 / 12, 1, 24, 39, 73⟩,
    ⟨false, -13 / 12, -11 / 12, 1, 8, 30, 57⟩,
    ⟨false, -11 / 12, -3 / 4, 1, 34, 49, 73⟩,
    ⟨false, -3 / 4, -1 / 2, 1, 34, 49, 73⟩,
    ⟨false, -1 / 2, -1 / 4, 5, 34, 63, 73⟩,
    ⟨false, -1 / 4, -1 / 12, 5, 34, 63, 73⟩,
    ⟨false, -1 / 12, 1 / 6, 5, 5, 12, 36⟩,
    ⟨false, 1 / 6, 2 / 3, 5, 24, 10, 73⟩,
    ⟨false, 2 / 3, 11 / 6, 5, 10, 24, 73⟩,
    ⟨false, 11 / 6, 2, 4, 10, 24, 73⟩ ]

/-- Full computable checker verifying that `ex1SPieces` covers `[-1/2, 1/2]`, `ex1TPieces` covers
`[-2, 2]`, and all 15 pieces satisfy `checkEx1Piece n C_num C_den`. -/
def checkEx1Table (n C_num C_den : ℕ) : Bool :=
  coversIcc (-1 / 2) (1 / 2) (ex1SPieces.map fun p => (p.lo, p.hi)) &&
  coversIcc (-2) 2 (ex1TPieces.map fun p => (p.lo, p.hi)) &&
  ex1SPieces.all (fun p => p.isS && checkEx1Piece n C_num C_den p) &&
  ex1TPieces.all (fun p => !p.isS && checkEx1Piece n C_num C_den p)

private theorem chk_ex1_15 : checkEx1Table 15 760 10000 = true := by decide +kernel
private theorem chk_ex1_16 : checkEx1Table 16 824 10000 = true := by decide +kernel
private theorem chk_ex1_17 : checkEx1Table 17 864 10000 = true := by decide +kernel
private theorem chk_ex1_18 : checkEx1Table 18 901 10000 = true := by decide +kernel
private theorem chk_ex1_19 : checkEx1Table 19 935 10000 = true := by decide +kernel
private theorem chk_ex1_20 : checkEx1Table 20 966 10000 = true := by decide +kernel

private theorem chk_ex2_15 : checkQuadCert6 15 1680 10000 ex2X ex2Y (fun _ => 2) 9 20 24 = true := by decide +kernel
private theorem chk_ex2_16 : checkQuadCert6 16 1734 10000 ex2X ex2Y (fun _ => 2) 9 20 24 = true := by decide +kernel
private theorem chk_ex2_17 : checkQuadCert6 17 1783 10000 ex2X ex2Y (fun _ => 2) 9 20 24 = true := by decide +kernel
private theorem chk_ex2_18 : checkQuadCert6 18 1828 10000 ex2X ex2Y (fun _ => 2) 9 20 24 = true := by decide +kernel
private theorem chk_ex2_19 : checkQuadCert6 19 1868 10000 ex2X ex2Y (fun _ => 2) 9 20 24 = true := by decide +kernel
private theorem chk_ex2_20 : checkQuadCert6 20 1905 10000 ex2X ex2Y (fun _ => 2) 9 20 24 = true := by decide +kernel

private theorem chk_ex3_15 : checkQuadCert6 15 1680 10000 ex3X ex3Y (fun _ => 2) 4 15 24 = true := by decide +kernel
private theorem chk_ex3_16 : checkQuadCert6 16 1734 10000 ex3X ex3Y (fun _ => 2) 4 15 24 = true := by decide +kernel
private theorem chk_ex3_17 : checkQuadCert6 17 1783 10000 ex3X ex3Y (fun _ => 2) 4 15 24 = true := by decide +kernel
private theorem chk_ex3_18 : checkQuadCert6 18 1828 10000 ex3X ex3Y (fun _ => 2) 4 15 24 = true := by decide +kernel
private theorem chk_ex3_19 : checkQuadCert6 19 1868 10000 ex3X ex3Y (fun _ => 2) 4 15 24 = true := by decide +kernel
private theorem chk_ex3_20 : checkQuadCert6 20 1905 10000 ex3X ex3Y (fun _ => 2) 4 15 24 = true := by decide +kernel

private theorem speedWeight_mono_unit {u u' : ℝ} (_hu : 0 ≤ u) (huu' : u ≤ u') (hu' : u' ≤ 1) :
    speedWeight u ≤ speedWeight u' := by
  unfold speedWeight
  nlinarith

private theorem ratCast_absQ (x : ℚ) : ((absQ x : ℚ) : ℝ) = |(x : ℝ)| := by
  unfold absQ
  split_ifs with h
  · have hR : (x : ℝ) < 0 := by exact_mod_cast h
    rw [Rat.cast_neg, abs_of_neg hR]
  · have hR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast not_lt.mp h
    rw [abs_of_nonneg hR]

private theorem ratCast_minQ (x y : ℚ) : ((minQ x y : ℚ) : ℝ) = min (x : ℝ) (y : ℝ) := by
  unfold minQ
  split_ifs with h
  · exact (min_eq_left (Rat.cast_le.mpr h)).symm
  · exact (min_eq_right (Rat.cast_le.mpr (le_of_not_ge h))).symm

private theorem ratCast_maxQ (x y : ℚ) : ((maxQ x y : ℚ) : ℝ) = max (x : ℝ) (y : ℝ) := by
  unfold maxQ
  split_ifs with h
  · exact (max_eq_right (Rat.cast_le.mpr h)).symm
  · exact (max_eq_left (Rat.cast_le.mpr (le_of_not_ge h))).symm

private theorem distToInt_lin_rat_fg (p1 p2 x y den : ℤ) (hden : 0 < den) :
    distToInt (((p1 : ℝ) * (x : ℝ) + (p2 : ℝ) * (y : ℝ)) / (den : ℝ)) =
      ((distToIntQ (p1 * x + p2 * y) den : ℚ) : ℝ) := by
  set a : ℤ := p1 * x + p2 * y
  have hnum : (p1 : ℝ) * (x : ℝ) + (p2 : ℝ) * (y : ℝ) = (a : ℝ) := by
    dsimp only [a]; push_cast; rfl
  rw [hnum]
  have hbR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
  have hdiv : a = den * (a / den) + a % den := (Int.mul_ediv_add_emod a den).symm
  have heq : (a : ℝ) / (den : ℝ) = ((a / den : ℤ) : ℝ) + ((a % den : ℤ) : ℝ) / (den : ℝ) := by
    have hdivR : (a : ℝ) = (den : ℝ) * ((a / den : ℤ) : ℝ) + ((a % den : ℤ) : ℝ) := by
      exact_mod_cast hdiv
    field_simp [hbR.ne']
    linarith
  rw [heq, distToInt_intCast_add]
  have h0 : (0 : ℝ) ≤ ((a % den : ℤ) : ℝ) / (den : ℝ) :=
    div_nonneg (by exact_mod_cast Int.emod_nonneg a hden.ne') hbR.le
  have h1 : ((a % den : ℤ) : ℝ) / (den : ℝ) < 1 :=
    (div_lt_one hbR).mpr (Int.cast_lt.mpr (Int.emod_lt_of_pos a hden))
  unfold distToInt distToIntQ
  rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]
  dsimp only
  by_cases hle : a % den ≤ den - a % den
  · have hleR : ((a % den : ℤ) : ℝ) / (den : ℝ) ≤ 1 - ((a % den : ℤ) : ℝ) / (den : ℝ) := by
      rw [le_sub_iff_add_le, ← add_div, div_le_one hbR]
      exact_mod_cast (by omega : a % den + a % den ≤ den)
    rw [min_eq_left hleR]
    simp only [hle, ↓reduceIte]
    push_cast
    rfl
  · have hgeR : 1 - ((a % den : ℤ) : ℝ) / (den : ℝ) ≤ ((a % den : ℤ) : ℝ) / (den : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hbR, one_mul]
      exact_mod_cast (by omega : den ≤ a % den + a % den)
    rw [min_eq_right hgeR]
    simp only [hle, ↓reduceIte]
    push_cast
    field_simp [hbR.ne']

private theorem checkQuadCert6_sound {n C_num C_den : ℕ} {x' y' : Fin 6 → ℤ} {qm : Fin 6 → ℚ}
    {p1 p2 den : ℤ}
    (h : checkQuadCert6 n C_num C_den x' y' qm p1 p2 den = true) :
    0 < den ∧ (∀ j : Fin 6, 0 < qm j) ∧
    (∀ j : Fin 6,
      let w : Fin 6 → ℝ := fun i => 1 / (qm i : ℝ)
      let Aw := ∑ i : Fin 6, w i * (x' i : ℝ) ^ 2
      let Bw := ∑ i : Fin 6, w i * (x' i : ℝ) * (y' i : ℝ)
      let Cw := ∑ i : Fin 6, w i * (y' i : ℝ) ^ 2
      let rj := distToInt (((p1 : ℝ) * (x' j : ℝ) + (p2 : ℝ) * (y' j : ℝ)) / (den : ℝ)) - 1 / ((n : ℝ) + 1)
      0 < rj ∧
      (C_num : ℝ) / (4 * (C_den : ℝ)) *
          ((y' j : ℝ) ^ 2 * Aw - 2 * (x' j : ℝ) * (y' j : ℝ) * Bw + (x' j : ℝ) ^ 2 * Cw) ≤
        (Aw * Cw - Bw ^ 2) * rj ^ 2) := by
  unfold checkQuadCert6 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hden, hqm_pos⟩, hquad⟩ := h
  refine ⟨hden, hqm_pos, fun j => ?_⟩
  obtain ⟨hrj_q, hle_q⟩ := hquad j
  let wq : Fin 6 → ℚ := fun i => 1 / qm i
  let Awq : ℚ := sum6 fun i => wq i * (x' i : ℚ) ^ 2
  let Bwq : ℚ := sum6 fun i => wq i * (x' i : ℚ) * (y' i : ℚ)
  let Cwq : ℚ := sum6 fun i => wq i * (y' i : ℚ) ^ 2
  have hAw : (∑ i : Fin 6, (1 / (qm i : ℝ)) * (x' i : ℝ) ^ 2) = (Awq : ℝ) := by
    dsimp only [Awq, wq, sum6]
    simp only [Fin.sum_univ_six]
    push_cast
    rfl
  have hBw : (∑ i : Fin 6, (1 / (qm i : ℝ)) * (x' i : ℝ) * (y' i : ℝ)) = (Bwq : ℝ) := by
    dsimp only [Bwq, wq, sum6]
    simp only [Fin.sum_univ_six]
    push_cast
    rfl
  have hCw : (∑ i : Fin 6, (1 / (qm i : ℝ)) * (y' i : ℝ) ^ 2) = (Cwq : ℝ) := by
    dsimp only [Cwq, wq, sum6]
    simp only [Fin.sum_univ_six]
    push_cast
    rfl
  have hrj_eq :
      distToInt (((p1 : ℝ) * (x' j : ℝ) + (p2 : ℝ) * (y' j : ℝ)) / (den : ℝ)) - 1 / ((n : ℝ) + 1) =
        ((distToIntQ (p1 * x' j + p2 * y' j) den - 1 / ((n : ℚ) + 1) : ℚ) : ℝ) := by
    rw [distToInt_lin_rat_fg p1 p2 (x' j) (y' j) den hden]
    push_cast
    rfl
  dsimp only
  rw [hAw, hBw, hCw, hrj_eq]
  constructor
  · exact Rat.cast_pos.mpr hrj_q
  · have hqR : (((C_num : ℚ) / (4 * (C_den : ℚ)) *
        ((y' j : ℚ) ^ 2 * Awq - 2 * (x' j : ℚ) * (y' j : ℚ) * Bwq + (x' j : ℚ) ^ 2 * Cwq) : ℚ) : ℝ) ≤
        ((((Awq * Cwq - Bwq ^ 2) *
          (distToIntQ (p1 * x' j + p2 * y' j) den - 1 / ((n : ℚ) + 1)) ^ 2 : ℚ) : ℝ)) :=
      Rat.cast_le.mpr hle_q
    simpa [Awq, Bwq, Cwq] using hqR

/-- **Self-contained 2D `L²` Cauchy–Schwarz lemma on `Fin 6` (`l2_of_span2_6_fg`):**
Given an injective embedding `eS : Fin 6 → Fin n` and rank-4 relation rows `h` supported on `range eS`
whose `6`-coordinate kernel is `span(σ * x', σ * y')`, any `checkQuadCert6`-verified rational center
`(p1, p2, den)` against coordinatewise weight upper bounds `qm` yields an orthogonal `L²` center `θ`. -/
theorem l2_of_span2_6_fg {n C_num C_den : ℕ} (hn15 : 15 ≤ n)
    (hC_out : (C_num : ℝ) / (4 * (C_den : ℝ)) < 49 / 512)
    {eS : Fin 6 → Fin n} (heS : Function.Injective eS)
    {h : Fin 4 → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_supp : ∀ k i, i ∉ Set.range eS → h k i = 0)
    {x' y' σ : Fin 6 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hxy_orth : ∀ k : Fin 4,
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (x' j : ℝ)) = 0) ∧
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (y' j : ℝ)) = 0))
    (hxy_li : LinearIndependent ℝ ![fun j : Fin 6 => (σ j : ℝ) * (x' j : ℝ),
                                    fun j : Fin 6 => (σ j : ℝ) * (y' j : ℝ)])
    {q_orig : Fin n → ℝ} (hq_pos : ∀ i, 0 < q_orig i) (hq_le2 : ∀ i, q_orig i ≤ 2)
    {qm : Fin 6 → ℚ} (hqm_ge : ∀ j : Fin 6, q_orig (eS j) ≤ (qm j : ℝ))
    (p1 p2 den : ℤ)
    (hchk : checkQuadCert6 n C_num C_den x' y' qm p1 p2 den = true) :
    ∃ θ : Fin n → ℝ,
      (∀ k : Fin 4, ∑ i : Fin n, (h k i : ℝ) * θ i = 0) ∧
      (∀ e : Fin n → ℝ,
        (∀ k : Fin 4, ∑ i : Fin n, (h k i : ℝ) * e i = 0) →
        (∃ i : Fin n, distToInt (θ i) - 1 / ((n : ℝ) + 1) < |e i|) →
        (C_num : ℝ) / (4 * (C_den : ℝ)) < wNormSq q_orig e) := by
  classical
  obtain ⟨hden, hqm_pos, hcert⟩ := checkQuadCert6_sound hchk
  have hσ_sq : ∀ j, (σ j : ℝ) * (σ j : ℝ) = 1 := fun j => by
    rcases hσ j with h1 | h1 <;> rw [h1] <;> norm_num
  let S : Finset (Fin n) := Finset.univ.image eS
  let θS : Fin 6 → ℝ := fun j =>
    (σ j : ℝ) * (((p1 : ℝ) * (x' j : ℝ) + (p2 : ℝ) * (y' j : ℝ)) / (den : ℝ))
  let θ : Fin n → ℝ := fun i =>
    if hmem : i ∈ S then θS (Classical.choose (Finset.mem_image.mp hmem)) else 1 / 2
  have hθ_eS : ∀ j : Fin 6, θ (eS j) = θS j := fun j => by
    have hmem : eS j ∈ S := Finset.mem_image_of_mem eS (Finset.mem_univ j)
    have hj_eq : Classical.choose (Finset.mem_image.mp hmem) = j :=
      heS (Classical.choose_spec (Finset.mem_image.mp hmem)).2
    simp only [θ, hmem, ↓reduceDIte, hj_eq]
  have hsum_eq : ∀ (k : Fin 4) (f : Fin n → ℝ),
      ∑ i : Fin n, (h k i : ℝ) * f i = ∑ j : Fin 6, (h k (eS j) : ℝ) * f (eS j) := fun k f => by
    have hsub : ∑ i : Fin n, (h k i : ℝ) * f i = ∑ i ∈ S, (h k i : ℝ) * f i :=
      (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
        have h0 : h k i = 0 := hh_supp k i (by simpa [S] using hi)
        rw [h0, Int.cast_zero, zero_mul]).symm
    rw [hsub, show S = Finset.univ.image eS from rfl,
      Finset.sum_image (fun x _ y _ hxy => heS hxy)]
  refine ⟨θ, fun k => ?_, ?_⟩
  · rw [hsum_eq]
    calc ∑ j : Fin 6, (h k (eS j) : ℝ) * θ (eS j)
        = ∑ j : Fin 6, (h k (eS j) : ℝ) * θS j :=
            Finset.sum_congr rfl fun j _ => by rw [hθ_eS j]
      _ = ((p1 : ℝ) / (den : ℝ)) * (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (x' j : ℝ))) +
          ((p2 : ℝ) / (den : ℝ)) * (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (y' j : ℝ))) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by dsimp only [θS]; ring
      _ = 0 := by rw [(hxy_orth k).1, (hxy_orth k).2]; ring
  · intro e he_orth ⟨i, hgap⟩
    have hw_eq : wNormSq q_orig e = ∑ j : Fin n, e j ^ 2 / q_orig j := by
      unfold wNormSq wInner
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hw_eq]
    by_cases hi : i ∈ S
    · obtain ⟨j0, _, rfl⟩ := Finset.mem_image.mp hi
      have hH_li : LinearIndependent ℝ (fun k : Fin 4 => fun j : Fin 6 => (h k (eS j) : ℝ)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        refine Fintype.linearIndependent_iff.mp hh_li c (funext fun idx => ?_)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        by_cases hidx : idx ∈ Set.range eS
        · obtain ⟨j, rfl⟩ := hidx
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc j
        · exact Finset.sum_eq_zero fun k _ => by
            rw [hh_supp k idx hidx, Int.cast_zero, mul_zero]
      let M : Matrix (Fin 4) (Fin 6) ℝ := Matrix.of fun k j => (h k (eS j) : ℝ)
      have hrank : M.rank = 4 := by
        rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col]
        have hcol : Mᵀ.col = fun k j => (h k (eS j) : ℝ) := rfl
        rw [hcol, finrank_span_eq_card hH_li, Fintype.card_fin]
      have hker_dim : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
        rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin, hrank] at hrn
        omega
      let vx : Fin 6 → ℝ := fun j => (σ j : ℝ) * (x' j : ℝ)
      let vy : Fin 6 → ℝ := fun j => (σ j : ℝ) * (y' j : ℝ)
      have hvx_ker : vx ∈ LinearMap.ker M.mulVecLin := by
        rw [LinearMap.mem_ker]; funext k
        simpa [M, Matrix.mulVec, dotProduct, vx] using (hxy_orth k).1
      have hvy_ker : vy ∈ LinearMap.ker M.mulVecLin := by
        rw [LinearMap.mem_ker]; funext k
        simpa [M, Matrix.mulVec, dotProduct, vy] using (hxy_orth k).2
      have hli_ker :
          LinearIndependent ℝ ![ (⟨vx, hvx_ker⟩ : LinearMap.ker M.mulVecLin), ⟨vy, hvy_ker⟩ ] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        apply Fintype.linearIndependent_iff.mp hxy_li c
        funext j; simpa [Fin.sum_univ_two, vx, vy] using congrFun (congrArg Subtype.val hc) j
      have hspan_top :
          Submodule.span ℝ (Set.range ![ (⟨vx, hvx_ker⟩ : LinearMap.ker M.mulVecLin), ⟨vy, hvy_ker⟩ ]) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_span_eq_card hli_ker, Fintype.card_fin, hker_dim]
      have heS_ker : (fun j : Fin 6 => e (eS j)) ∈ LinearMap.ker M.mulVecLin := by
        rw [LinearMap.mem_ker]; funext k
        have h1 := he_orth k
        rw [hsum_eq k e] at h1
        simpa [M, Matrix.mulVec, dotProduct] using h1
      have hmem_span :
          (⟨fun j => e (eS j), heS_ker⟩ : LinearMap.ker M.mulVecLin) ∈
            Submodule.span ℝ (Set.range ![ (⟨vx, hvx_ker⟩ : LinearMap.ker M.mulVecLin), ⟨vy, hvy_ker⟩ ]) := by
        rw [hspan_top]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
      obtain ⟨c, hc⟩ := hmem_span
      let α : ℝ := c 0
      let β : ℝ := c 1
      have he_eq : ∀ j : Fin 6, e (eS j) = (σ j : ℝ) * (α * (x' j : ℝ) + β * (y' j : ℝ)) := fun j => by
        have h1 := congrFun (congrArg Subtype.val hc) j
        have h2 :
            (∑ a : Fin 2, c a • ![ (⟨vx, hvx_ker⟩ : LinearMap.ker M.mulVecLin), ⟨vy, hvy_ker⟩ ] a).1 j =
              c 0 * vx j + c 1 * vy j := by
          simp [Fin.sum_univ_two]
        rw [h2] at h1
        dsimp only [α, β, vx, vy] at h1 ⊢
        linarith
      let w : Fin 6 → ℝ := fun j => 1 / (qm j : ℝ)
      let Aw := ∑ j : Fin 6, w j * (x' j : ℝ) ^ 2
      let Bw := ∑ j : Fin 6, w j * (x' j : ℝ) * (y' j : ℝ)
      let Cw := ∑ j : Fin 6, w j * (y' j : ℝ) ^ 2
      have hqm_posR : ∀ j : Fin 6, (0 : ℝ) < (qm j : ℝ) := fun j => Rat.cast_pos.mpr (hqm_pos j)
      have hQ_le : Aw * α ^ 2 + 2 * Bw * α * β + Cw * β ^ 2 ≤ ∑ idx : Fin n, e idx ^ 2 / q_orig idx := by
        have hsub : ∑ idx ∈ S, e idx ^ 2 / q_orig idx ≤ ∑ idx : Fin n, e idx ^ 2 / q_orig idx :=
          Finset.sum_le_univ_sum_of_nonneg fun idx => div_nonneg (sq_nonneg _) (le_of_lt (hq_pos idx))
        have hS_eq : ∑ idx ∈ S, e idx ^ 2 / q_orig idx =
            ∑ j : Fin 6, (α * (x' j : ℝ) + β * (y' j : ℝ)) ^ 2 / q_orig (eS j) := by
          rw [show S = Finset.univ.image eS from rfl,
            Finset.sum_image (fun x _ y _ hxy => heS hxy)]
          refine Finset.sum_congr rfl fun j _ => by
            rw [he_eq j, mul_pow, show (σ j : ℝ) ^ 2 = 1 by rw [sq]; exact hσ_sq j, one_mul]
        have hge_w : ∑ j : Fin 6, w j * (α * (x' j : ℝ) + β * (y' j : ℝ)) ^ 2 ≤
            ∑ j : Fin 6, (α * (x' j : ℝ) + β * (y' j : ℝ)) ^ 2 / q_orig (eS j) :=
          Finset.sum_le_sum fun j _ => by
            dsimp only [w]; rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_left (sq_nonneg _) (hq_pos _) (hqm_ge j)
        have hquad : ∑ j : Fin 6, w j * (α * (x' j : ℝ) + β * (y' j : ℝ)) ^ 2 =
            Aw * α ^ 2 + 2 * Bw * α * β + Cw * β ^ 2 := by
          dsimp only [Aw, Bw, Cw]
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hCS : (Aw * Cw - Bw ^ 2) * (α * (x' j0 : ℝ) + β * (y' j0 : ℝ)) ^ 2 ≤
          ((y' j0 : ℝ) ^ 2 * Aw - 2 * (x' j0 : ℝ) * (y' j0 : ℝ) * Bw + (x' j0 : ℝ) ^ 2 * Cw) *
            (Aw * α ^ 2 + 2 * Bw * α * β + Cw * β ^ 2) := by
        have hdiff :
            ((y' j0 : ℝ) ^ 2 * Aw - 2 * (x' j0 : ℝ) * (y' j0 : ℝ) * Bw + (x' j0 : ℝ) ^ 2 * Cw) *
                (Aw * α ^ 2 + 2 * Bw * α * β + Cw * β ^ 2) -
              (Aw * Cw - Bw ^ 2) * (α * (x' j0 : ℝ) + β * (y' j0 : ℝ)) ^ 2 =
                ((Bw * α + Cw * β) * (x' j0 : ℝ) - (Aw * α + Bw * β) * (y' j0 : ℝ)) ^ 2 := by
          ring
        nlinarith [sq_nonneg ((Bw * α + Cw * β) * (x' j0 : ℝ) - (Aw * α + Bw * β) * (y' j0 : ℝ))]
      have hdist_σ :
          distToInt (θS j0) =
            distToInt (((p1 : ℝ) * (x' j0 : ℝ) + (p2 : ℝ) * (y' j0 : ℝ)) / (den : ℝ)) := by
        dsimp only [θS]
        rcases hσ j0 with h1 | h1 <;> rw [h1]
        · simp
        · simp [distToInt_neg]
      have habs_e : |e (eS j0)| = |α * (x' j0 : ℝ) + β * (y' j0 : ℝ)| := by
        rw [he_eq j0, abs_mul]
        rcases hσ j0 with h1 | h1 <;> rw [h1] <;> norm_num
      rw [hθ_eS j0, hdist_σ, habs_e] at hgap
      obtain ⟨hrj_pos, hcert_j0⟩ := hcert j0
      set rj0 :=
        distToInt (((p1 : ℝ) * (x' j0 : ℝ) + (p2 : ℝ) * (y' j0 : ℝ)) / (den : ℝ)) - 1 / ((n : ℝ) + 1)
      have hsq_lt : rj0 ^ 2 < (α * (x' j0 : ℝ) + β * (y' j0 : ℝ)) ^ 2 := by
        have h1 := sq_lt_sq' (by linarith [abs_nonneg (α * (x' j0 : ℝ) + β * (y' j0 : ℝ))]) hgap
        rwa [sq_abs] at h1
      have hdet_pos : 0 < Aw * Cw - Bw ^ 2 := by
        have hlag : 2 * (Aw * Cw - Bw ^ 2) =
            ∑ i1 : Fin 6, ∑ i2 : Fin 6,
              w i1 * w i2 * ((x' i1 : ℝ) * (y' i2 : ℝ) - (x' i2 : ℝ) * (y' i1 : ℝ)) ^ 2 := by
          dsimp only [Aw, Bw, Cw]
          have h1 : (∑ i1 : Fin 6, w i1 * (x' i1 : ℝ) ^ 2) * (∑ i2 : Fin 6, w i2 * (y' i2 : ℝ) ^ 2) =
              ∑ i1 : Fin 6, ∑ i2 : Fin 6, w i1 * w i2 * (x' i1 : ℝ) ^ 2 * (y' i2 : ℝ) ^ 2 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i2 _ => by ring
          have h2 : (∑ i1 : Fin 6, w i1 * (x' i1 : ℝ) * (y' i1 : ℝ)) ^ 2 =
              ∑ i1 : Fin 6, ∑ i2 : Fin 6,
                w i1 * w i2 * (x' i1 : ℝ) * (y' i1 : ℝ) * (x' i2 : ℝ) * (y' i2 : ℝ) := by
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i2 _ => by ring
          have h3 : ∑ i1 : Fin 6, ∑ i2 : Fin 6, w i1 * w i2 * (x' i2 : ℝ) ^ 2 * (y' i1 : ℝ) ^ 2 =
              ∑ i1 : Fin 6, ∑ i2 : Fin 6, w i1 * w i2 * (x' i1 : ℝ) ^ 2 * (y' i2 : ℝ) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => by ring
          have h4 :
              ∑ i1 : Fin 6, ∑ i2 : Fin 6,
                  w i1 * w i2 * ((x' i1 : ℝ) * (y' i2 : ℝ) - (x' i2 : ℝ) * (y' i1 : ℝ)) ^ 2 =
                (∑ i1 : Fin 6, ∑ i2 : Fin 6, w i1 * w i2 * (x' i1 : ℝ) ^ 2 * (y' i2 : ℝ) ^ 2) +
                (∑ i1 : Fin 6, ∑ i2 : Fin 6, w i1 * w i2 * (x' i2 : ℝ) ^ 2 * (y' i1 : ℝ) ^ 2) -
                2 * (∑ i1 : Fin 6, ∑ i2 : Fin 6,
                  w i1 * w i2 * (x' i1 : ℝ) * (y' i1 : ℝ) * (x' i2 : ℝ) * (y' i2 : ℝ)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i1 _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i2 _ => by ring
          linarith
        have hnn : ∀ i1 i2 : Fin 6,
            0 ≤ w i1 * w i2 * ((x' i1 : ℝ) * (y' i2 : ℝ) - (x' i2 : ℝ) * (y' i1 : ℝ)) ^ 2 :=
          fun i1 i2 =>
            mul_nonneg (mul_nonneg (one_div_nonneg.mpr (le_of_lt (hqm_posR i1)))
              (one_div_nonneg.mpr (le_of_lt (hqm_posR i2)))) (sq_nonneg _)
        by_contra hle
        have h0 :
            ∑ i1 : Fin 6, ∑ i2 : Fin 6,
                w i1 * w i2 * ((x' i1 : ℝ) * (y' i2 : ℝ) - (x' i2 : ℝ) * (y' i1 : ℝ)) ^ 2 = 0 :=
          le_antisymm (by linarith) (Finset.sum_nonneg fun i1 _ => Finset.sum_nonneg fun i2 _ => hnn i1 i2)
        have hall0 : ∀ i1 i2 : Fin 6, (x' i1 : ℝ) * (y' i2 : ℝ) - (x' i2 : ℝ) * (y' i1 : ℝ) = 0 :=
          fun i1 i2 => by
            have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
              Finset.sum_nonneg fun b _ => hnn a b).mp h0 i1 (Finset.mem_univ _)
            have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn i1 b).mp h1 i2 (Finset.mem_univ _)
            have hwpos : 0 < w i1 * w i2 :=
              mul_pos (one_div_pos.mpr (hqm_posR i1)) (one_div_pos.mpr (hqm_posR i2))
            exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left (ne_of_gt hwpos))
        by_cases hx0 : ∀ k : Fin 6, (x' k : ℝ) = 0
        · have hdep := Fintype.linearIndependent_iff.mp hxy_li ![1, 0] (by
            funext k; simp [Fin.sum_univ_two, hx0 k]) 0
          norm_num at hdep
        · push Not at hx0
          obtain ⟨i0, hi0⟩ := hx0
          have hdep := Fintype.linearIndependent_iff.mp hxy_li ![(y' i0 : ℝ), -(x' i0 : ℝ)] (by
            funext k
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            have := hall0 k i0
            calc (y' i0 : ℝ) * ((σ k : ℝ) * (x' k : ℝ)) + -(x' i0 : ℝ) * ((σ k : ℝ) * (y' k : ℝ))
                = (σ k : ℝ) * ((x' k : ℝ) * (y' i0 : ℝ) - (x' i0 : ℝ) * (y' k : ℝ)) := by ring
              _ = 0 := by rw [this, mul_zero]) 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero] at hdep
          exact hi0 hdep
      have hdenom_pos :
          0 < (y' j0 : ℝ) ^ 2 * Aw - 2 * (x' j0 : ℝ) * (y' j0 : ℝ) * Bw + (x' j0 : ℝ) ^ 2 * Cw := by
        have hAw_pos : 0 < Aw := by
          have hCw_nn : 0 ≤ Cw :=
            Finset.sum_nonneg fun j _ => mul_nonneg (one_div_nonneg.mpr (le_of_lt (hqm_posR j))) (sq_nonneg _)
          nlinarith [sq_nonneg Bw]
        have hid : Aw * ((y' j0 : ℝ) ^ 2 * Aw - 2 * (x' j0 : ℝ) * (y' j0 : ℝ) * Bw + (x' j0 : ℝ) ^ 2 * Cw) =
            (Aw * (y' j0 : ℝ) - Bw * (x' j0 : ℝ)) ^ 2 + (Aw * Cw - Bw ^ 2) * (x' j0 : ℝ) ^ 2 := by ring
        have hne0 : (x' j0 : ℝ) ≠ 0 ∨ (y' j0 : ℝ) ≠ 0 := by
          by_contra h0
          push Not at h0
          have hd0 : distToInt (0 : ℝ) = 0 := by
            unfold distToInt
            rw [Int.fract_zero]
            norm_num
          have hrj0_neg : rj0 < 0 := by
            dsimp only [rj0]
            rw [h0.1, h0.2]
            simp only [mul_zero, add_zero, zero_div, hd0, zero_sub]
            exact neg_lt_zero.mpr (by positivity)
          linarith
        rcases hne0 with hx | hy
        · have : 0 < (x' j0 : ℝ) ^ 2 := sq_pos_of_ne_zero hx
          nlinarith [sq_nonneg (Aw * (y' j0 : ℝ) - Bw * (x' j0 : ℝ))]
        · by_cases hx : (x' j0 : ℝ) = 0
          · rw [hx] at hid ⊢
            simp only [mul_zero, sub_zero, zero_pow (by omega : 2 ≠ 0), add_zero] at hid ⊢
            have : 0 < (Aw * (y' j0 : ℝ)) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hAw_pos) hy)
            nlinarith
          · have : 0 < (x' j0 : ℝ) ^ 2 := sq_pos_of_ne_zero hx
            nlinarith [sq_nonneg (Aw * (y' j0 : ℝ) - Bw * (x' j0 : ℝ))]
      have hmul_lt :
          (C_num : ℝ) / (4 * (C_den : ℝ)) *
              ((y' j0 : ℝ) ^ 2 * Aw - 2 * (x' j0 : ℝ) * (y' j0 : ℝ) * Bw + (x' j0 : ℝ) ^ 2 * Cw) <
            ((y' j0 : ℝ) ^ 2 * Aw - 2 * (x' j0 : ℝ) * (y' j0 : ℝ) * Bw + (x' j0 : ℝ) ^ 2 * Cw) *
              (Aw * α ^ 2 + 2 * Bw * α * β + Cw * β ^ 2) :=
        lt_of_le_of_lt hcert_j0 (lt_of_lt_of_le (mul_lt_mul_of_pos_left hsq_lt hdet_pos) hCS)
      have hlt_Q : (C_num : ℝ) / (4 * (C_den : ℝ)) < Aw * α ^ 2 + 2 * Bw * α * β + Cw * β ^ 2 :=
        lt_of_mul_lt_mul_left (by linarith) (le_of_lt hdenom_pos)
      linarith
    · have hθ_out : θ i = 1 / 2 := by simp only [θ, hi, ↓reduceDIte]
      rw [hθ_out] at hgap
      have hd : distToInt ((1 : ℝ) / 2) = 1 / 2 := by
        unfold distToInt
        rw [Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
        norm_num
      rw [hd] at hgap
      have h1n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 16 := by
        have hnR : (16 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 16 ≤ n + 1)
        exact one_div_le_one_div_of_le (by norm_num) hnR
      have hsingle : e i ^ 2 / q_orig i ≤ ∑ j : Fin n, e j ^ 2 / q_orig j :=
        Finset.single_le_sum (fun j _ => div_nonneg (sq_nonneg _) (le_of_lt (hq_pos j))) (Finset.mem_univ i)
      have hge2 : e i ^ 2 / 2 ≤ e i ^ 2 / q_orig i :=
        div_le_div_of_nonneg_left (sq_nonneg _) (hq_pos i) (hq_le2 i)
      have hsq : (7 : ℝ) / 16 < |e i| := by linarith
      nlinarith [sq_abs (e i)]

private theorem affine_abs_le_max_endpoints {a b lo hi t : ℝ} (hlo : lo ≤ t) (ht : t ≤ hi) :
    |a * t + b| ≤ max |a * lo + b| |a * hi + b| := by
  have h1 : min (a * lo + b) (a * hi + b) ≤ a * t + b := by
    by_cases ha : 0 ≤ a
    · exact le_trans (min_le_left _ _) (by nlinarith)
    · exact le_trans (min_le_right _ _) (by nlinarith)
  have h2 : a * t + b ≤ max (a * lo + b) (a * hi + b) := by
    by_cases ha : 0 ≤ a
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hlo_neg : -max |a * lo + b| |a * hi + b| ≤ a * lo + b := by
      have := neg_le_abs (a * lo + b)
      have := le_max_left |a * lo + b| |a * hi + b|
      linarith
    have hhi_neg : -max |a * lo + b| |a * hi + b| ≤ a * hi + b := by
      have := neg_le_abs (a * hi + b)
      have := le_max_right |a * lo + b| |a * hi + b|
      linarith
    exact le_trans (le_min hlo_neg hhi_neg) h1
  · have hlo_pos : a * lo + b ≤ max |a * lo + b| |a * hi + b| :=
      le_trans (le_abs_self _) (le_max_left _ _)
    have hhi_pos : a * hi + b ≤ max |a * lo + b| |a * hi + b| :=
      le_trans (le_abs_self _) (le_max_right _ _)
    exact le_trans h2 (max_le hlo_pos hhi_pos)

private theorem affine_min_abs_le {a b lo hi t : ℝ} (hlo : lo ≤ t) (ht : t ≤ hi)
    (hsign : (0 ≤ a * lo + b ∧ 0 ≤ a * hi + b) ∨ (a * lo + b ≤ 0 ∧ a * hi + b ≤ 0)) :
    min |a * lo + b| |a * hi + b| ≤ |a * t + b| := by
  rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]
    have ht_nn : min (a * lo + b) (a * hi + b) ≤ a * t + b := by
      by_cases ha : 0 ≤ a
      · exact le_trans (min_le_left _ _) (by nlinarith)
      · exact le_trans (min_le_right _ _) (by nlinarith)
    exact le_trans ht_nn (le_abs_self _)
  · rw [abs_of_nonpos h1, abs_of_nonpos h2]
    have ht_np : min (-(a * lo + b)) (-(a * hi + b)) ≤ -(a * t + b) := by
      by_cases ha : 0 ≤ a
      · exact le_trans (min_le_right _ _) (by nlinarith)
      · exact le_trans (min_le_left _ _) (by nlinarith)
    exact le_trans ht_np (neg_le_abs _)

private theorem coversIcc_sound (a b : ℚ) (L : List (ℚ × ℚ)) (hcov : coversIcc a b L = true)
    {x : ℝ} (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    ∃ p ∈ L, (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ) :=
  match L with
  | [] => by
    simp only [coversIcc, decide_eq_true_eq] at hcov
    have hlt : (b : ℝ) < (a : ℝ) := Rat.cast_lt.mpr hcov
    exact absurd (le_trans hxa hxb) (not_le_of_gt hlt)
  | (lo, hi) :: rest => by
    simp only [coversIcc, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨hlo_a, hrest⟩ := hcov
    have hlo_x : (lo : ℝ) ≤ x := le_trans (Rat.cast_le.mpr hlo_a) hxa
    rcases hrest with hb_hi | hcov_rest
    · exact ⟨(lo, hi), List.mem_cons_self, hlo_x, le_trans hxb (Rat.cast_le.mpr hb_hi)⟩
    · by_cases hle : x ≤ (hi : ℝ)
      · exact ⟨(lo, hi), List.mem_cons_self, hlo_x, hle⟩
      · have hhi_x : (hi : ℝ) ≤ x := le_of_not_ge hle
        obtain ⟨q, hq_mem, hq1, hq2⟩ := coversIcc_sound hi b rest hcov_rest hhi_x hxb
        exact ⟨q, List.mem_cons_of_mem _ hq_mem, hq1, hq2⟩

private theorem checkEx1Piece_sound {n C_num C_den : ℕ} {p : Ex1Piece}
    (hchk : checkEx1Piece n C_num C_den p = true)
    {t : ℝ} (hlo : (p.lo : ℝ) ≤ t) (ht : t ≤ (p.hi : ℝ))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {eS : Fin 6 → Fin n} {c : ℝ} (hc_pos : 0 < c)
    (hv_eq : ∀ j : Fin 6,
      (v (eS j) : ℝ) =
        c * |if p.isS then t * (ex1X j : ℝ) + (ex1Y j : ℝ) else (ex1X j : ℝ) + t * (ex1Y j : ℝ)|) :
    checkQuadCert6 n C_num C_den ex1X ex1Y (ex1QmaxOfPiece p) p.p1 p.p2 p.den = true ∧
    (∀ j : Fin 6,
      speedWeight ((v (eS j) : ℝ) / (v k₀ : ℝ)) ≤ ((ex1QmaxOfPiece p j : ℚ) : ℝ)) := by
  unfold checkEx1Piece at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨_, hsign_q⟩, hLB_pos⟩, hquad⟩ := hchk
  refine ⟨hquad, fun j => ?_⟩
  let a : Fin 6 → ℝ := fun idx => if p.isS then (ex1X idx : ℝ) else (ex1Y idx : ℝ)
  let b : Fin 6 → ℝ := fun idx => if p.isS then (ex1Y idx : ℝ) else (ex1X idx : ℝ)
  have hval_eq : ∀ (r : ℝ) (idx : Fin 6),
      (if p.isS then r * (ex1X idx : ℝ) + (ex1Y idx : ℝ) else (ex1X idx : ℝ) + r * (ex1Y idx : ℝ)) =
        a idx * r + b idx := fun r idx => by
    cases h : p.isS <;> simp [h, a, b] <;> ring
  have hval_cast : ∀ (k : ℚ) (idx : Fin 6),
      ((ex1ValEnd p.isS k idx : ℚ) : ℝ) = a idx * (k : ℝ) + b idx := fun k idx => by
    cases h : p.isS <;> simp [h, ex1ValEnd, a, b] <;> ring
  have hsign : (0 ≤ a p.i0 * (p.lo : ℝ) + b p.i0 ∧ 0 ≤ a p.i0 * (p.hi : ℝ) + b p.i0) ∨
      (a p.i0 * (p.lo : ℝ) + b p.i0 ≤ 0 ∧ a p.i0 * (p.hi : ℝ) + b p.i0 ≤ 0) := by
    rw [← hval_cast p.lo p.i0, ← hval_cast p.hi p.i0]
    rcases hsign_q with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨Rat.cast_nonneg.mpr h1, Rat.cast_nonneg.mpr h2⟩
    · right; exact ⟨Rat.cast_nonpos.mpr h1, Rat.cast_nonpos.mpr h2⟩
  have hLB_eq : (ex1PieceLB p : ℝ) = min |a p.i0 * (p.lo : ℝ) + b p.i0| |a p.i0 * (p.hi : ℝ) + b p.i0| := by
    unfold ex1PieceLB
    rw [ratCast_minQ, ratCast_absQ, ratCast_absQ, hval_cast, hval_cast]
  have hLB_le : (ex1PieceLB p : ℝ) ≤ |a p.i0 * t + b p.i0| := by
    rw [hLB_eq]
    exact affine_min_abs_le hlo ht hsign
  let Uq : ℚ := maxQ (absQ (ex1ValEnd p.isS p.lo j)) (absQ (ex1ValEnd p.isS p.hi j))
  have hU_eq : (Uq : ℝ) = max |a j * (p.lo : ℝ) + b j| |a j * (p.hi : ℝ) + b j| := by
    dsimp only [Uq]
    rw [ratCast_maxQ, ratCast_absQ, ratCast_absQ, hval_cast, hval_cast]
  have hU_le : |a j * t + b j| ≤ (Uq : ℝ) := by
    rw [hU_eq]
    exact affine_abs_le_max_endpoints hlo ht
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv_pos k₀)
  have hL_pos : (0 : ℝ) < (ex1PieceLB p : ℝ) := Rat.cast_pos.mpr hLB_pos
  have hcL_le_M : c * (ex1PieceLB p : ℝ) ≤ M := by
    calc c * (ex1PieceLB p : ℝ)
        ≤ c * |a p.i0 * t + b p.i0| := mul_le_mul_of_nonneg_left hLB_le hc_pos.le
      _ = (v (eS p.i0) : ℝ) := by rw [← hval_eq t p.i0, ← hv_eq p.i0]
      _ ≤ M := Nat.cast_le.mpr (hmax (eS p.i0))
  set uj : ℝ := (v (eS j) : ℝ) / M
  have huj_pos : 0 < uj := div_pos (Nat.cast_pos.mpr (hv_pos (eS j))) hM_pos
  have huj_le1 : uj ≤ 1 := (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (eS j)))
  have hU_nn : (0 : ℝ) ≤ (Uq : ℝ) := le_trans (abs_nonneg _) hU_le
  have huj_le_UL : uj ≤ (Uq : ℝ) / (ex1PieceLB p : ℝ) := by
    dsimp only [uj]
    rw [div_le_div_iff₀ hM_pos hL_pos]
    calc (v (eS j) : ℝ) * (ex1PieceLB p : ℝ)
        = (c * |a j * t + b j|) * (ex1PieceLB p : ℝ) := by rw [hv_eq j, hval_eq t j]
      _ ≤ (c * (Uq : ℝ)) * (ex1PieceLB p : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_le hc_pos.le) hL_pos.le
      _ = (Uq : ℝ) * (c * (ex1PieceLB p : ℝ)) := by ring
      _ ≤ (Uq : ℝ) * M := mul_le_mul_of_nonneg_left hcL_le_M hU_nn
  have huj_le_min : uj ≤ min 1 ((Uq : ℝ) / (ex1PieceLB p : ℝ)) := le_min huj_le1 huj_le_UL
  have hmono := speedWeight_mono_unit huj_pos.le huj_le_min (min_le_left _ _)
  have hqm_cast : ((ex1QmaxOfPiece p j : ℚ) : ℝ) =
      speedWeight (min 1 ((Uq : ℝ) / (ex1PieceLB p : ℝ))) := by
    have harg : ((minQ 1 (Uq / ex1PieceLB p) : ℚ) : ℝ) =
        min 1 ((Uq : ℝ) / (ex1PieceLB p : ℝ)) := by
      rw [ratCast_minQ, Rat.cast_one, Rat.cast_div]
    unfold ex1QmaxOfPiece speedWeightQ speedWeight
    push_cast
    dsimp only [Uq]
    rw [harg]
  rw [hqm_cast]
  exact hmono

private theorem ex_xy_li (x' y' σ : Fin 6 → ℤ) (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (j0 j1 : Fin 6) (hx0 : x' j0 = 0) (hy0 : y' j0 = 1) (hx1 : x' j1 = 1) (hy1 : y' j1 = 0) :
    LinearIndependent ℝ ![fun j : Fin 6 => (σ j : ℝ) * (x' j : ℝ),
                          fun j : Fin 6 => (σ j : ℝ) * (y' j : ℝ)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hσ_ne : ∀ j, (σ j : ℝ) ≠ 0 := fun j => by
    rcases hσ j with h | h <;> rw [h] <;> norm_num
  have hzero : ∀ j : Fin 6, c 0 * (x' j : ℝ) + c 1 * (y' j : ℝ) = 0 := fun j => by
    have hj := congrFun hc j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    have hfac : (σ j : ℝ) * (c 0 * (x' j : ℝ) + c 1 * (y' j : ℝ)) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left (hσ_ne j)
  have hc1 : c 1 = 0 := by
    have h := hzero j0
    rw [hx0, hy0] at h
    simpa using h
  have hc0 : c 0 = 0 := by
    have h := hzero j1
    rw [hx1, hy1] at h
    simpa using h
  intro a
  fin_cases a <;> assumption

/-- **True `qmax(t)` `L²`-Center Certificate for `ex1` (`D = 48`):**
For any `v : Fin n → ℕ` (`15 ≤ n`), rank-4 relation rows `h` supported on `range eS` whose `6`-coordinate
kernel is `span(σ * ex1X, σ * ex1Y)`, and any `checkEx1Table`-verified `(C_num, C_den)` with
`C_num / (4 * C_den) < 49 / 512`, partitions `t = β / α ∈ ℝ` into `[-2, 2]` and `s = α / β ∈ [-1/2, 1/2]`
using the true coordinatewise `speedWeight` bound `qmax(t)` to produce an orthogonal `L²` center `θ`. -/
theorem ex1_qmax_l2_cert {n C_num C_den : ℕ} (hn15 : 15 ≤ n)
    (hC_out : (C_num : ℝ) / (4 * (C_den : ℝ)) < 49 / 512)
    (hchk : checkEx1Table n C_num C_den = true)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {eS : Fin 6 → Fin n} (heS : Function.Injective eS)
    {h : Fin 4 → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_v : ∀ k : Fin 4, ∑ i : Fin n, h k i * (v i : ℤ) = 0)
    (hh_supp : ∀ k i, i ∉ Set.range eS → h k i = 0)
    {σ : Fin 6 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hxy_orth : ∀ k : Fin 4,
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex1X j : ℝ)) = 0) ∧
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex1Y j : ℝ)) = 0)) :
    ∃ θ : Fin n → ℝ,
      (∀ k : Fin 4, ∑ i : Fin n, (h k i : ℝ) * θ i = 0) ∧
      (∀ e : Fin n → ℝ,
        (∀ k : Fin 4, ∑ i : Fin n, (h k i : ℝ) * e i = 0) →
        (∃ i : Fin n, distToInt (θ i) - 1 / ((n : ℝ) + 1) < |e i|) →
        (C_num : ℝ) / (4 * (C_den : ℝ)) <
          wNormSq (fun i => speedWeight ((v i : ℝ) / (v k₀ : ℝ))) e) := by
  classical
  have hxy_li :
      LinearIndependent ℝ ![fun j : Fin 6 => (σ j : ℝ) * (ex1X j : ℝ),
                            fun j : Fin 6 => (σ j : ℝ) * (ex1Y j : ℝ)] :=
    ex_xy_li ex1X ex1Y σ hσ 0 2 rfl rfl rfl rfl
  let S : Finset (Fin n) := Finset.univ.image eS
  have hH_li : LinearIndependent ℝ (fun k : Fin 4 => fun j : Fin 6 => (h k (eS j) : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hh_li c (funext fun idx => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hidx : idx ∈ Set.range eS
    · obtain ⟨j, rfl⟩ := hidx
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc j
    · exact Finset.sum_eq_zero fun k _ => by
        rw [hh_supp k idx hidx, Int.cast_zero, mul_zero]
  let M : Matrix (Fin 4) (Fin 6) ℝ := Matrix.of fun k j => (h k (eS j) : ℝ)
  have hrank : M.rank = 4 := by
    rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col]
    have hcol : Mᵀ.col = fun k j => (h k (eS j) : ℝ) := rfl
    rw [hcol, finrank_span_eq_card hH_li, Fintype.card_fin]
  have hker_dim : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin, hrank] at hrn
    omega
  let vx : Fin 6 → ℝ := fun j => (σ j : ℝ) * (ex1X j : ℝ)
  let vy : Fin 6 → ℝ := fun j => (σ j : ℝ) * (ex1Y j : ℝ)
  have hvx_ker : vx ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker]; funext k
    simpa [M, Matrix.mulVec, dotProduct, vx] using (hxy_orth k).1
  have hvy_ker : vy ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker]; funext k
    simpa [M, Matrix.mulVec, dotProduct, vy] using (hxy_orth k).2
  have hli_ker :
      LinearIndependent ℝ ![ (⟨vx, hvx_ker⟩ : LinearMap.ker M.mulVecLin), ⟨vy, hvy_ker⟩ ] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    apply Fintype.linearIndependent_iff.mp hxy_li c
    funext j; simpa [Fin.sum_univ_two, vx, vy] using congrFun (congrArg Subtype.val hc) j
  have hspan_top :
      Submodule.span ℝ (Set.range ![ (⟨vx, hvx_ker⟩ : LinearMap.ker M.mulVecLin), ⟨vy, hvy_ker⟩ ]) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli_ker, Fintype.card_fin, hker_dim]
  have hv_ker : (fun j : Fin 6 => (v (eS j) : ℝ)) ∈ LinearMap.ker M.mulVecLin := by
    rw [LinearMap.mem_ker]; funext k
    have hk := hh_v k
    have hsub : ∑ i : Fin n, (h k i : ℝ) * (v i : ℝ) = ∑ i ∈ S, (h k i : ℝ) * (v i : ℝ) :=
      (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
        have h0 : h k i = 0 := hh_supp k i (by simpa [S] using hi)
        rw [h0, Int.cast_zero, zero_mul]).symm
    have hhkR : ∑ i : Fin n, (h k i : ℝ) * (v i : ℝ) = 0 := by exact_mod_cast hk
    rw [hsub, show S = Finset.univ.image eS from rfl,
      Finset.sum_image (fun x _ y _ hxy => heS hxy)] at hhkR
    simpa [M, Matrix.mulVec, dotProduct] using hhkR
  have hv_mem :
      (⟨fun j => (v (eS j) : ℝ), hv_ker⟩ : LinearMap.ker M.mulVecLin) ∈
        Submodule.span ℝ (Set.range ![ (⟨vx, hvx_ker⟩ : LinearMap.ker M.mulVecLin), ⟨vy, hvy_ker⟩ ]) := by
    rw [hspan_top]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  obtain ⟨c, hc⟩ := hv_mem
  let α : ℝ := c 0
  let β : ℝ := c 1
  have hv_lin : ∀ j : Fin 6,
      (v (eS j) : ℝ) = (σ j : ℝ) * (α * (ex1X j : ℝ) + β * (ex1Y j : ℝ)) := fun j => by
    have h1 := congrFun (congrArg Subtype.val hc) j
    have h2 :
        (∑ a : Fin 2, c a • ![ (⟨vx, hvx_ker⟩ : LinearMap.ker M.mulVecLin), ⟨vy, hvy_ker⟩ ] a).1 j =
          c 0 * vx j + c 1 * vy j := by
      simp [Fin.sum_univ_two]
    rw [h2] at h1
    dsimp only [α, β, vx, vy] at h1 ⊢
    linarith
  have hα_ne : α ≠ 0 := by
    intro h0
    have hv2 := hv_lin 2
    have hx2 : ex1X 2 = 1 := rfl
    have hy2 : ex1Y 2 = 0 := rfl
    rw [hx2, hy2, h0] at hv2
    simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_one] at hv2
    have hpos2 : (0 : ℝ) < (v (eS 2) : ℝ) := Nat.cast_pos.mpr (hv_pos (eS 2))
    linarith
  have hv_abs : ∀ j : Fin 6, (v (eS j) : ℝ) = |α * (ex1X j : ℝ) + β * (ex1Y j : ℝ)| := fun j => by
    have hposj : (0 : ℝ) ≤ (v (eS j) : ℝ) := Nat.cast_nonneg _
    rw [← abs_of_nonneg hposj, hv_lin j, abs_mul]
    rcases hσ j with h1 | h1 <;> rw [h1] <;> norm_num
  have hM_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv_pos k₀)
  let q_orig : Fin n → ℝ := fun i => speedWeight ((v i : ℝ) / (v k₀ : ℝ))
  have hq_pos : ∀ i, 0 < q_orig i := fun i =>
    speedWeight_pos (div_pos (Nat.cast_pos.mpr (hv_pos i)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax i)))
  have hq_le2 : ∀ i, q_orig i ≤ 2 := fun i =>
    speedWeight_le_two (div_pos (Nat.cast_pos.mpr (hv_pos i)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax i)))
  unfold checkEx1Table at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hcovS, hcovT⟩, hallS⟩, hallT⟩ := hchk
  by_cases hle2 : |β / α| ≤ 2
  · set t : ℝ := β / α
    have ht_bounds : ((-2 : ℚ) : ℝ) ≤ t ∧ t ≤ ((2 : ℚ) : ℝ) := by
      have hab := abs_le.mp hle2
      push_cast
      exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
    obtain ⟨q, hq_mem, hq1, hq2⟩ :=
      coversIcc_sound (-2) 2 (ex1TPieces.map fun p => (p.lo, p.hi)) hcovT ht_bounds.1 ht_bounds.2
    obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hq_mem
    have hp_ok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hallT p hp_mem)
    have hp_isS : p.isS = false := by
      simpa using hp_ok.1
    have hv_eq_p : ∀ j : Fin 6,
        (v (eS j) : ℝ) =
          |α| * |if p.isS then t * (ex1X j : ℝ) + (ex1Y j : ℝ) else (ex1X j : ℝ) + t * (ex1Y j : ℝ)| :=
      fun j => by
        simp only [hp_isS, Bool.false_eq_true, ↓reduceIte]
        rw [hv_abs j, ← abs_mul]
        congr 1
        dsimp only [t]
        field_simp [hα_ne]
    obtain ⟨hquad, hqm_ge⟩ :=
      checkEx1Piece_sound hp_ok.2 hq1 hq2 hv_pos k₀ hmax (abs_pos.mpr hα_ne) hv_eq_p
    exact l2_of_span2_6_fg hn15 hC_out heS hh_li hh_supp hσ hxy_orth hxy_li hq_pos hq_le2 hqm_ge
      p.p1 p.p2 p.den hquad
  · have hgt2 : 2 < |β / α| := lt_of_not_ge hle2
    have hβ_ne : β ≠ 0 := by
      intro h0
      rw [h0, zero_div, abs_zero] at hgt2
      linarith
    set s : ℝ := α / β
    have hs_abs : |s| ≤ 1 / 2 := by
      have hmul : |s| * |β / α| = 1 := by
        simp only [s, abs_div]
        field_simp [abs_ne_zero.mpr hα_ne, abs_ne_zero.mpr hβ_ne]
      have h2s : 2 * |s| ≤ 1 := by nlinarith [abs_nonneg s]
      linarith
    have hs_bounds : ((((-1 : ℚ) / 2 : ℚ) : ℝ) ≤ s ∧ s ≤ (((1 : ℚ) / 2 : ℚ) : ℝ)) := by
      have hab := abs_le.mp hs_abs
      push_cast
      exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
    obtain ⟨q, hq_mem, hq1, hq2⟩ :=
      coversIcc_sound _ _ _ hcovS
        (by simpa using hs_bounds.1) (by simpa using hs_bounds.2)
    obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hq_mem
    have hp_ok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hallS p hp_mem)
    have hp_isS : p.isS = true := hp_ok.1
    have hv_eq_p : ∀ j : Fin 6,
        (v (eS j) : ℝ) =
          |β| * |if p.isS then s * (ex1X j : ℝ) + (ex1Y j : ℝ) else (ex1X j : ℝ) + s * (ex1Y j : ℝ)| :=
      fun j => by
        simp only [hp_isS, ↓reduceIte]
        rw [hv_abs j, ← abs_mul]
        congr 1
        dsimp only [s]
        field_simp [hβ_ne]
    obtain ⟨hquad, hqm_ge⟩ :=
      checkEx1Piece_sound hp_ok.2 hq1 hq2 hv_pos k₀ hmax (abs_pos.mpr hβ_ne) hv_eq_p
    exact l2_of_span2_6_fg hn15 hC_out heS hh_li hh_supp hσ hxy_orth hxy_li hq_pos hq_le2 hqm_ge
      p.p1 p.p2 p.den hquad

private theorem ex23_l2_cert_aux {n C_num C_den : ℕ} (hn15 : 15 ≤ n)
    (hC_out : (C_num : ℝ) / (4 * (C_den : ℝ)) < 49 / 512)
    {x' y' : Fin 6 → ℤ}
    (hxy_li_fn : ∀ {σ : Fin 6 → ℤ}, (∀ j, σ j = 1 ∨ σ j = -1) →
      LinearIndependent ℝ ![fun j : Fin 6 => (σ j : ℝ) * (x' j : ℝ),
                            fun j : Fin 6 => (σ j : ℝ) * (y' j : ℝ)])
    (p1 p2 den : ℤ)
    (hchk : checkQuadCert6 n C_num C_den x' y' (fun _ => 2) p1 p2 den = true)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {eS : Fin 6 → Fin n} (heS : Function.Injective eS)
    {h : Fin 4 → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_supp : ∀ k i, i ∉ Set.range eS → h k i = 0)
    {σ : Fin 6 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hxy_orth : ∀ k : Fin 4,
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (x' j : ℝ)) = 0) ∧
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (y' j : ℝ)) = 0)) :
    ∃ θ : Fin n → ℝ,
      (∀ k : Fin 4, ∑ i : Fin n, (h k i : ℝ) * θ i = 0) ∧
      (∀ e : Fin n → ℝ,
        (∀ k : Fin 4, ∑ i : Fin n, (h k i : ℝ) * e i = 0) →
        (∃ i : Fin n, distToInt (θ i) - 1 / ((n : ℝ) + 1) < |e i|) →
        (C_num : ℝ) / (4 * (C_den : ℝ)) <
          wNormSq (fun i => speedWeight ((v i : ℝ) / (v k₀ : ℝ))) e) := by
  have hM_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv_pos k₀)
  let q_orig : Fin n → ℝ := fun i => speedWeight ((v i : ℝ) / (v k₀ : ℝ))
  have hq_pos : ∀ i, 0 < q_orig i := fun i =>
    speedWeight_pos (div_pos (Nat.cast_pos.mpr (hv_pos i)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax i)))
  have hq_le2 : ∀ i, q_orig i ≤ 2 := fun i =>
    speedWeight_le_two (div_pos (Nat.cast_pos.mpr (hv_pos i)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax i)))
  exact l2_of_span2_6_fg hn15 hC_out heS hh_li hh_supp hσ hxy_orth (hxy_li_fn hσ)
    hq_pos hq_le2 (fun j => by simpa using hq_le2 (eS j)) p1 p2 den hchk

/-- **`L²`-Center Certificate for `ex2` (`D = 64`, center `(9, 20, 24)`):**
Proves `ex23C n / (4 * 10000)` across `n = 15..20` (`1680, 1734, 1783, 1828, 1868, 1905 × 10⁻⁴`). -/
theorem ex2_l2_cert {n : ℕ} (hn15 : 15 ≤ n) (hn20 : n ≤ 20)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {eS : Fin 6 → Fin n} (heS : Function.Injective eS)
    {h : Fin 4 → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_supp : ∀ k i, i ∉ Set.range eS → h k i = 0)
    {σ : Fin 6 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hxy_orth : ∀ k : Fin 4,
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex2X j : ℝ)) = 0) ∧
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex2Y j : ℝ)) = 0)) :
    ∃ θ : Fin n → ℝ,
      (∀ k : Fin 4, ∑ i : Fin n, (h k i : ℝ) * θ i = 0) ∧
      (∀ e : Fin n → ℝ,
        (∀ k : Fin 4, ∑ i : Fin n, (h k i : ℝ) * e i = 0) →
        (∃ i : Fin n, distToInt (θ i) - 1 / ((n : ℝ) + 1) < |e i|) →
        ((ex23C n : ℚ) : ℝ) / (4 * 10000) <
          wNormSq (fun i => speedWeight ((v i : ℝ) / (v k₀ : ℝ))) e) := by
  have hli_fn : ∀ {τ : Fin 6 → ℤ}, (∀ j, τ j = 1 ∨ τ j = -1) →
      LinearIndependent ℝ ![fun j : Fin 6 => (τ j : ℝ) * (ex2X j : ℝ),
                            fun j : Fin 6 => (τ j : ℝ) * (ex2Y j : ℝ)] :=
    fun hτ => ex_xy_li ex2X ex2Y _ hτ 0 3 rfl rfl rfl rfl
  have hcases : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [ex23C] using ex23_l2_cert_aux (by omega) (by norm_num) hli_fn 9 20 24 chk_ex2_15
      hv_pos k₀ hmax heS hh_li hh_supp hσ hxy_orth
  · simpa [ex23C] using ex23_l2_cert_aux (by omega) (by norm_num) hli_fn 9 20 24 chk_ex2_16
      hv_pos k₀ hmax heS hh_li hh_supp hσ hxy_orth
  · simpa [ex23C] using ex23_l2_cert_aux (by omega) (by norm_num) hli_fn 9 20 24 chk_ex2_17
      hv_pos k₀ hmax heS hh_li hh_supp hσ hxy_orth
  · simpa [ex23C] using ex23_l2_cert_aux (by omega) (by norm_num) hli_fn 9 20 24 chk_ex2_18
      hv_pos k₀ hmax heS hh_li hh_supp hσ hxy_orth
  · simpa [ex23C] using ex23_l2_cert_aux (by omega) (by norm_num) hli_fn 9 20 24 chk_ex2_19
      hv_pos k₀ hmax heS hh_li hh_supp hσ hxy_orth
  · simpa [ex23C] using ex23_l2_cert_aux (by omega) (by norm_num) hli_fn 9 20 24 chk_ex2_20
      hv_pos k₀ hmax heS hh_li hh_supp hσ hxy_orth

/-- **`L²`-Center Certificate for `ex3` (`D = 64`, center `(4, 15, 24)`):**
Proves `ex23C n / (4 * 10000)` across `n = 15..20` (`1680, 1734, 1783, 1828, 1868, 1905 × 10⁻⁴`). -/
theorem ex3_l2_cert {n : ℕ} (hn15 : 15 ≤ n) (hn20 : n ≤ 20)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {eS : Fin 6 → Fin n} (heS : Function.Injective eS)
    {h : Fin 4 → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_supp : ∀ k i, i ∉ Set.range eS → h k i = 0)
    {σ : Fin 6 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hxy_orth : ∀ k : Fin 4,
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex3X j : ℝ)) = 0) ∧
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex3Y j : ℝ)) = 0)) :
    ∃ θ : Fin n → ℝ,
      (∀ k : Fin 4, ∑ i : Fin n, (h k i : ℝ) * θ i = 0) ∧
      (∀ e : Fin n → ℝ,
        (∀ k : Fin 4, ∑ i : Fin n, (h k i : ℝ) * e i = 0) →
        (∃ i : Fin n, distToInt (θ i) - 1 / ((n : ℝ) + 1) < |e i|) →
        ((ex23C n : ℚ) : ℝ) / (4 * 10000) <
          wNormSq (fun i => speedWeight ((v i : ℝ) / (v k₀ : ℝ))) e) := by
  have hli_fn : ∀ {τ : Fin 6 → ℤ}, (∀ j, τ j = 1 ∨ τ j = -1) →
      LinearIndependent ℝ ![fun j : Fin 6 => (τ j : ℝ) * (ex3X j : ℝ),
                            fun j : Fin 6 => (τ j : ℝ) * (ex3Y j : ℝ)] :=
    fun hτ => ex_xy_li ex3X ex3Y _ hτ 0 2 rfl rfl rfl rfl
  have hcases : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [ex23C] using ex23_l2_cert_aux (by omega) (by norm_num) hli_fn 4 15 24 chk_ex3_15
      hv_pos k₀ hmax heS hh_li hh_supp hσ hxy_orth
  · simpa [ex23C] using ex23_l2_cert_aux (by omega) (by norm_num) hli_fn 4 15 24 chk_ex3_16
      hv_pos k₀ hmax heS hh_li hh_supp hσ hxy_orth
  · simpa [ex23C] using ex23_l2_cert_aux (by omega) (by norm_num) hli_fn 4 15 24 chk_ex3_17
      hv_pos k₀ hmax heS hh_li hh_supp hσ hxy_orth
  · simpa [ex23C] using ex23_l2_cert_aux (by omega) (by norm_num) hli_fn 4 15 24 chk_ex3_18
      hv_pos k₀ hmax heS hh_li hh_supp hσ hxy_orth
  · simpa [ex23C] using ex23_l2_cert_aux (by omega) (by norm_num) hli_fn 4 15 24 chk_ex3_19
      hv_pos k₀ hmax heS hh_li hh_supp hσ hxy_orth
  · simpa [ex23C] using ex23_l2_cert_aux (by omega) (by norm_num) hli_fn 4 15 24 chk_ex3_20
      hv_pos k₀ hmax heS hh_li hh_supp hσ hxy_orth

/-- **Kernel-Subspace `L²`-Center Prefix Lower Bound (`sum_bStar_gt_ker_l2`):**
Given a full-rank integer lattice `(v, z)` and `r` linearly independent relations `h` orthogonal to
`v` and `z₀, …, z_{m-1}` (`m + r = n - 1`), any `θ ∈ ker h` satisfying an `L²` lower bound `C / 4 < wNormSq q e`
for all `e ∈ ker h` violating `distToInt (θ k) - 1 / (n + 1)` yields `C < ∑ i : Fin m, wNormSq q (bStar i)`. -/
theorem sum_bStar_gt_ker_l2 {n r m : ℕ} (hn : 2 ≤ n) (hmr : m + r = n - 1)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hspan_top : Submodule.span ℝ (insert (fun k => (v k : ℝ))
      (Set.range fun i : Fin (n - 1) => fun k => (z i k : ℝ))) = ⊤)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    (θ : Fin n → ℝ)
    (hθ_orth : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * θ k = 0)
    {C : ℝ}
    (hl2 : ∀ e : Fin n → ℝ,
      (∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * e k = 0) →
      (∃ k : Fin n, distToInt (θ k) - 1 / ((n : ℝ) + 1) < |e k|) →
      C / 4 < wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) e) :
    C < ∑ i : Fin m, wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) := by
  set M_v : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  set q : Fin n → ℝ := fun k => speedWeight ((v k : ℝ) / M_v)
  have hq : ∀ k, 0 < q k := fun k =>
    speedWeight_pos (div_pos (Nat.cast_pos.mpr (hv.1 k)) hM_pos)
      ((div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k)))
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  let z_sub : Fin m → (Fin n → ℤ) := fun i => z ⟨i.1, by omega⟩
  let bStar_sub : Fin m → (Fin n → ℝ) := fun i => bStar ⟨i.1, by omega⟩
  let V : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ (insert vR (Set.range fun i : Fin m => fun k => (z_sub i k : ℝ)))
  let Mh : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
  have hV_le_ker : V ≤ LinearMap.ker Mh.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker]
      funext a
      have ha : ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := by exact_mod_cast hh_v a
      simpa [Mh, Matrix.mulVec, dotProduct, vR] using ha
    · simp only [SetLike.mem_coe, LinearMap.mem_ker]
      funext a
      have ha : ∑ k : Fin n, (h a k : ℝ) * (z ⟨i.1, by omega⟩ k : ℝ) = 0 := by
        exact_mod_cast hh_z a i
      simpa [Mh, Matrix.mulVec, dotProduct, z_sub] using ha
  let fFull : Fin n → (Fin n → ℝ) := fun idx =>
    if h0 : idx.1 = 0 then vR else fun k => (z ⟨idx.1 - 1, by have := idx.isLt; omega⟩ k : ℝ)
  have hrange_full :
      Set.range fFull = insert vR (Set.range fun i : Fin (n - 1) => fun k => (z i k : ℝ)) := by
    ext x
    constructor
    · rintro ⟨idx, rfl⟩
      by_cases h0 : idx.1 = 0
      · left; simp [fFull, h0]
      · right; refine ⟨⟨idx.1 - 1, by have := idx.isLt; omega⟩, ?_⟩; simp [fFull, h0]
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [fFull]⟩
      · exact ⟨⟨i.1 + 1, by omega⟩, by simp [fFull]⟩
  have hspan_full : Submodule.span ℝ (Set.range fFull) = ⊤ := by
    rw [hrange_full]; exact hspan_top
  have hfull_li : LinearIndependent ℝ fFull :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan_full.ge (by simp)
  let f : Fin (m + 1) → (Fin n → ℝ) := fun idx =>
    if h0 : idx.1 = 0 then vR else fun k => (z_sub ⟨idx.1 - 1, by omega⟩ k : ℝ)
  have hf_li : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    let cFull : Fin n → ℝ := fun j => if hj : j.1 < m + 1 then c ⟨j.1, hj⟩ else 0
    have hcFull : ∑ j : Fin n, cFull j • fFull j = 0 := by
      have hsplit : ∑ j : Fin n, cFull j • fFull j =
          ∑ j ∈ (Finset.univ.filter fun j : Fin n => j.1 < m + 1), cFull j • fFull j := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hc0 : cFull j = 0 := by
          dsimp only [cFull]
          split_ifs
          rfl
        rw [hc0, zero_smul]
      rw [hsplit]
      have hbij :
          ∑ j ∈ (Finset.univ.filter fun j : Fin n => j.1 < m + 1), cFull j • fFull j =
            ∑ i : Fin (m + 1), c i • f i := by
        refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
          (fun j hj => by
            have hjlt : j.1 < m + 1 := (Finset.mem_filter.mp hj).2
            have hc_eq : cFull j = c ⟨j.1, hjlt⟩ := by
              dsimp only [cFull]
              split_ifs
              rfl
            have hf_eq : fFull j = f ⟨j.1, hjlt⟩ := by
              by_cases h0 : j.1 = 0 <;> simp [fFull, f, z_sub, h0]
            rw [hc_eq, hf_eq])
      rw [hbij, hc]
    have h0 := Fintype.linearIndependent_iff.mp hfull_li cFull hcFull ⟨idx.1, by omega⟩
    have h_eq : cFull ⟨idx.1, by omega⟩ = c idx := by
      dsimp only [cFull]
      split_ifs with hlt
      · rfl
      · exact absurd idx.isLt hlt
    exact h_eq.symm.trans h0
  have hrange_f : Set.range f = insert vR (Set.range fun i : Fin m => fun k => (z_sub i k : ℝ)) := by
    ext x
    constructor
    · rintro ⟨idx, rfl⟩
      by_cases h0 : idx.1 = 0
      · left; dsimp only [f]; simp [h0]
      · right; refine ⟨⟨idx.1 - 1, by omega⟩, ?_⟩; dsimp only [f]; simp [h0]
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, by dsimp only [f]; simp⟩
      · exact ⟨⟨i.1 + 1, by omega⟩, by dsimp only [f]; simp⟩
  have hV_dim : Module.finrank ℝ V = m + 1 := by
    have hs : V = Submodule.span ℝ (Set.range f) := by dsimp only [V]; rw [← hrange_f]
    rw [hs, finrank_span_eq_card hf_li, Fintype.card_fin]
  have hrank : Mh.rank = r := by
    rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col]
    have hcol : Mhᵀ.col = fun a k => (h a k : ℝ) := rfl
    rw [hcol, finrank_span_eq_card hh_li, Fintype.card_fin]
  have hker_dim : Module.finrank ℝ (LinearMap.ker Mh.mulVecLin) = m + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Mh.mulVecLin
    rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin, hrank] at hrn
    omega
  have hV_eq_ker : V = LinearMap.ker Mh.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hV_le_ker (by rw [hV_dim, hker_dim])
  have hθ_V : θ ∈ V := by
    rw [hV_eq_ker, LinearMap.mem_ker]
    funext a
    simpa [Mh, Matrix.mulVec, dotProduct] using hθ_orth a
  have hzV : ∀ i : Fin m, (fun k => (z_sub i k : ℝ)) ∈ V := fun i =>
    Submodule.subset_span (Set.mem_insert_of_mem vR ⟨i, rfl⟩)
  have hvV : vR ∈ V := Submodule.subset_span (Set.mem_insert vR _)
  have horth_sub : ∀ ⦃i k : Fin m⦄, i < k → wInner q (bStar_sub i) (bStar_sub k) = 0 :=
    fun i k hik => horth (show (⟨i.1, by omega⟩ : Fin (n - 1)) < ⟨k.1, by omega⟩ from hik)
  have hgs_sub : ∀ k : Fin m,
      wProjOff q vR (fun m => (z_sub k m : ℝ)) - bStar_sub k ∈
        Submodule.span ℝ ((fun i => wProjOff q vR (fun m => (z_sub i m : ℝ))) '' {i : Fin m | i < k}) := by
    intro k
    have hk := hgs ⟨k.1, by omega⟩
    have himg :
        (fun i : Fin (n - 1) => wProjOff q vR (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < ⟨k.1, by omega⟩} =
          (fun i : Fin m => wProjOff q vR (fun m => (z_sub i m : ℝ))) '' {i : Fin m | i < k} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.1, by have : i.1 < k.1 := hi; omega⟩, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.1, by omega⟩, hi, rfl⟩
    rw [← himg]
    exact hk
  obtain ⟨z_sum, hθ_z_V, hnorm⟩ :=
    nearest_plane_weighted q hq vR z_sub V hzV le_rfl bStar_sub horth_sub hgs_sub (θ := θ) hθ_V
  set τ : ℝ := wInner q (θ - fun k => (z_sum k : ℝ)) vR / wNormSq q vR
  let e : Fin n → ℝ := fun k => θ k - (z_sum k : ℝ) - τ * (v k : ℝ)
  have hproj_eq : wProjOff q vR (θ - fun k => (z_sum k : ℝ)) = e := by
    ext k; rfl
  rw [hproj_eq] at hnorm
  have he_V : e ∈ V := by
    have heq : e = (θ - fun k => (z_sum k : ℝ)) - τ • vR := by
      ext k; simp [e, vR]
    rw [heq]
    exact Submodule.sub_mem V hθ_z_V (Submodule.smul_mem V τ hvV)
  have he_orth : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * e k = 0 := by
    have he_ker : e ∈ LinearMap.ker Mh.mulVecLin := hV_eq_ker ▸ he_V
    rw [LinearMap.mem_ker] at he_ker
    intro a
    simpa [Mh, Matrix.mulVec, dotProduct] using congrFun he_ker a
  have hexists : ∃ k : Fin n, distToInt (θ k) - 1 / ((n : ℝ) + 1) < |e k| := by
    by_contra hnot
    push Not at hnot
    apply hv.2
    apply hasLR_of_exists_real_time
    refine ⟨τ, fun k => ?_⟩
    have hθ_eq : θ k = (z_sum k : ℤ) + (τ * (v k : ℝ) + e k) := by
      dsimp only [e]; ring
    have hdist : distToInt (θ k) ≤ distToInt (τ * (v k : ℝ)) + |e k| := by
      rw [hθ_eq, distToInt_intCast_add]
      exact le_trans (distToInt_add_le _ _) (add_le_add le_rfl (distToInt_le_abs _))
    have hk := hnot k
    linarith
  have hgt := hl2 e he_orth hexists
  linarith

/-- **Subspace Prefix Floor for `ex1` (`D = 48`, `ex1_last_F_floor`):**
Across `n = 15..20`, combines `ex1_qmax_l2_cert` and `sum_bStar_gt_ker_l2` to prove the strengthened
last-stage `F_floor` `ex1C n / 10000` (`760 / 824 / 864 / 901 / 935 / 966 × 10⁻⁴`). -/
theorem ex1_last_F_floor {n m : ℕ} (hn15 : 15 ≤ n) (hn20 : n ≤ 20) (hm : m + 4 = n - 1)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hspan_top : Submodule.span ℝ (insert (fun k => (v k : ℝ))
      (Set.range fun i : Fin (n - 1) => fun k => (z i k : ℝ))) = ⊤)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    {eS : Fin 6 → Fin n} (heS : Function.Injective eS)
    {h : Fin 4 → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_v : ∀ k : Fin 4, ∑ i : Fin n, h k i * (v i : ℤ) = 0)
    (hh_z : ∀ (k : Fin 4) (j : Fin m), ∑ i : Fin n, h k i * z ⟨j.1, by omega⟩ i = 0)
    (hh_supp : ∀ k i, i ∉ Set.range eS → h k i = 0)
    {σ : Fin 6 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hxy_orth : ∀ k : Fin 4,
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex1X j : ℝ)) = 0) ∧
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex1Y j : ℝ)) = 0)) :
    ((ex1C n : ℚ) : ℝ) / 10000 <
      ∑ i : Fin m, wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) := by
  have step (C_num : ℕ) (hC_eq : ex1C n = C_num)
      (hC_out : (C_num : ℝ) / (4 * (10000 : ℝ)) < 49 / 512)
      (hchk : checkEx1Table n C_num 10000 = true) :
      ((ex1C n : ℚ) : ℝ) / 10000 <
        ∑ i : Fin m, wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) := by
    obtain ⟨θ, hθ_orth, hl2⟩ :=
      ex1_qmax_l2_cert hn15 hC_out hchk hv.1 k₀ hmax heS hh_li hh_v hh_supp hσ hxy_orth
    have hl2' : ∀ e : Fin n → ℝ,
        (∀ a : Fin 4, ∑ i : Fin n, (h a i : ℝ) * e i = 0) →
        (∃ i : Fin n, distToInt (θ i) - 1 / ((n : ℝ) + 1) < |e i|) →
        (((ex1C n : ℚ) : ℝ) / 10000) / 4 <
          wNormSq (fun i => speedWeight ((v i : ℝ) / (v k₀ : ℝ))) e := by
      intro e he1 he2
      have hgt := hl2 e he1 he2
      rw [hC_eq]
      push_cast
      linarith
    exact sum_bStar_gt_ker_l2 (by omega) hm hv k₀ hmax z hspan_top bStar horth hgs h
      hh_li hh_v hh_z θ hθ_orth hl2'
  have hcases : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact step 760 rfl (by norm_num) chk_ex1_15
  · exact step 824 rfl (by norm_num) chk_ex1_16
  · exact step 864 rfl (by norm_num) chk_ex1_17
  · exact step 901 rfl (by norm_num) chk_ex1_18
  · exact step 935 rfl (by norm_num) chk_ex1_19
  · exact step 966 rfl (by norm_num) chk_ex1_20

/-- **Subspace Prefix Floor for `ex2` (`D = 64`, `ex2_last_F_floor`):**
Across `n = 15..20`, proves `ex23C n / 10000` (`1680 / 1734 / 1783 / 1828 / 1868 / 1905 × 10⁻⁴`). -/
theorem ex2_last_F_floor {n m : ℕ} (hn15 : 15 ≤ n) (hn20 : n ≤ 20) (hm : m + 4 = n - 1)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hspan_top : Submodule.span ℝ (insert (fun k => (v k : ℝ))
      (Set.range fun i : Fin (n - 1) => fun k => (z i k : ℝ))) = ⊤)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    {eS : Fin 6 → Fin n} (heS : Function.Injective eS)
    {h : Fin 4 → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_v : ∀ k : Fin 4, ∑ i : Fin n, h k i * (v i : ℤ) = 0)
    (hh_z : ∀ (k : Fin 4) (j : Fin m), ∑ i : Fin n, h k i * z ⟨j.1, by omega⟩ i = 0)
    (hh_supp : ∀ k i, i ∉ Set.range eS → h k i = 0)
    {σ : Fin 6 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hxy_orth : ∀ k : Fin 4,
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex2X j : ℝ)) = 0) ∧
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex2Y j : ℝ)) = 0)) :
    ((ex23C n : ℚ) : ℝ) / 10000 <
      ∑ i : Fin m, wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) := by
  obtain ⟨θ, hθ_orth, hl2⟩ :=
    ex2_l2_cert hn15 hn20 hv.1 k₀ hmax heS hh_li hh_supp hσ hxy_orth
  have hl2' : ∀ e : Fin n → ℝ,
      (∀ a : Fin 4, ∑ i : Fin n, (h a i : ℝ) * e i = 0) →
      (∃ i : Fin n, distToInt (θ i) - 1 / ((n : ℝ) + 1) < |e i|) →
      (((ex23C n : ℚ) : ℝ) / 10000) / 4 <
        wNormSq (fun i => speedWeight ((v i : ℝ) / (v k₀ : ℝ))) e := by
    intro e he1 he2
    have hgt := hl2 e he1 he2
    linarith
  exact sum_bStar_gt_ker_l2 (by omega) hm hv k₀ hmax z hspan_top bStar horth hgs h
    hh_li hh_v hh_z θ hθ_orth hl2'

/-- **Subspace Prefix Floor for `ex3` (`D = 64`, `ex3_last_F_floor`):**
Across `n = 15..20`, proves `ex23C n / 10000` (`1680 / 1734 / 1783 / 1828 / 1868 / 1905 × 10⁻⁴`). -/
theorem ex3_last_F_floor {n m : ℕ} (hn15 : 15 ≤ n) (hn20 : n ≤ 20) (hm : m + 4 = n - 1)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hspan_top : Submodule.span ℝ (insert (fun k => (v k : ℝ))
      (Set.range fun i : Fin (n - 1) => fun k => (z i k : ℝ))) = ⊤)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    {eS : Fin 6 → Fin n} (heS : Function.Injective eS)
    {h : Fin 4 → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_v : ∀ k : Fin 4, ∑ i : Fin n, h k i * (v i : ℤ) = 0)
    (hh_z : ∀ (k : Fin 4) (j : Fin m), ∑ i : Fin n, h k i * z ⟨j.1, by omega⟩ i = 0)
    (hh_supp : ∀ k i, i ∉ Set.range eS → h k i = 0)
    {σ : Fin 6 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hxy_orth : ∀ k : Fin 4,
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex3X j : ℝ)) = 0) ∧
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex3Y j : ℝ)) = 0)) :
    ((ex23C n : ℚ) : ℝ) / 10000 <
      ∑ i : Fin m, wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) := by
  obtain ⟨θ, hθ_orth, hl2⟩ :=
    ex3_l2_cert hn15 hn20 hv.1 k₀ hmax heS hh_li hh_supp hσ hxy_orth
  have hl2' : ∀ e : Fin n → ℝ,
      (∀ a : Fin 4, ∑ i : Fin n, (h a i : ℝ) * e i = 0) →
      (∃ i : Fin n, distToInt (θ i) - 1 / ((n : ℝ) + 1) < |e i|) →
      (((ex23C n : ℚ) : ℝ) / 10000) / 4 <
        wNormSq (fun i => speedWeight ((v i : ℝ) / (v k₀ : ℝ))) e := by
    intro e he1 he2
    have hgt := hl2 e he1 he2
    linarith
  exact sum_bStar_gt_ker_l2 (by omega) hm hv k₀ hmax z hspan_top bStar horth hgs h
    hh_li hh_v hh_z θ hθ_orth hl2'

end EllipsoidalInclusion

/-! ## §2  Schur-Complement Determinant & Gram-Matrix Identities (Allikvere Lemma 3.3) -/

section SchurComplementDeterminant

open WeightedRounding

private theorem det_fin_one_val {M : Matrix (Fin 1) (Fin 1) ℝ} : M.det = M 0 0 := by
  simp

/-- **Matrix Determinant Lemma (`matrix_det_lemma`):**
For any invertible diagonal matrix `diag(d)` (`∀ k, d k ≠ 0`), `v : Fin n → ℝ`, and `c : ℝ`:
`det (diag(d) + c • v vᵀ) = (∏ k, d k) * (1 + c * ∑ k, v k ^ 2 / d k)`. -/
theorem matrix_det_lemma {n : ℕ} (d v : Fin n → ℝ) (hd : ∀ k, d k ≠ 0) (c : ℝ) :
    (Matrix.diagonal d + c • Matrix.vecMulVec v v).det =
      (∏ k : Fin n, d k) * (1 + c * ∑ k : Fin n, v k ^ 2 / d k) := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let C_col : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _ => c * v i)
  let V_col : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _ => -(c * v i / d i))
  let R_row : Matrix (Fin 1) (Fin n) ℝ := Matrix.of (fun _ j => -v j)
  let S_row : Matrix (Fin 1) (Fin n) ℝ := Matrix.of (fun _ j => v j)
  let A : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := Matrix.fromBlocks D C_col R_row 1
  let U₁ : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 V_col 0 1
  let U₂ : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 0 S_row 1
  have hU₁_det : U₁.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hU₂_det : U₂.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hAU₁ : A * U₁ =
      Matrix.fromBlocks D 0 R_row
        (Matrix.of (fun _ _ => 1 + c * ∑ k : Fin n, v k ^ 2 / d k)) := by
    dsimp only [A, U₁]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext i j
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      dsimp only [D, C_col, V_col]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.zero_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Fin.sum_univ_one, Matrix.one_apply_eq, mul_one]
      rw [mul_neg, mul_div_cancel₀ _ (hd i)]
      ring
    · simp
    · ext i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst hi hj
      dsimp only [R_row, V_col]
      simp only [Matrix.add_apply, mul_one, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
        ↓reduceIte]
      have hsum : ∑ k : Fin n, (-v k) * -(c * v k / d k) = c * ∑ k : Fin n, v k ^ 2 / d k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hsum]
      ring
  have hAU₂ : A * U₂ = Matrix.fromBlocks (D + c • Matrix.vecMulVec v v) C_col 0 1 := by
    dsimp only [A, U₂]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext i j
      dsimp only [D, C_col, S_row]
      simp only [Matrix.add_apply, mul_one, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      ring
    · simp
    · ext i j
      dsimp only [R_row, S_row]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.zero_apply]
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp
    · simp
  have hdet1 : (A * U₁).det = (∏ k : Fin n, d k) * (1 + c * ∑ k : Fin n, v k ^ 2 / d k) := by
    rw [hAU₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, det_fin_one_val]
    rfl
  have hdet2 : (A * U₂).det = (D + c • Matrix.vecMulVec v v).det := by
    rw [hAU₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  calc (D + c • Matrix.vecMulVec v v).det
      = (A * U₂).det := hdet2.symm
    _ = A.det * U₂.det := Matrix.det_mul A U₂
    _ = A.det := by rw [hU₂_det, mul_one]
    _ = A.det * U₁.det := by rw [hU₁_det, mul_one]
    _ = (A * U₁).det := (Matrix.det_mul A U₁).symm
    _ = (∏ k : Fin n, d k) * (1 + c * ∑ k : Fin n, v k ^ 2 / d k) := hdet1

/-- Explicit entrywise `Matrix.of` variant of `matrix_det_lemma`. -/
theorem matrix_det_lemma_of {n : ℕ} (d v : Fin n → ℝ) (hd : ∀ k, d k ≠ 0) (c : ℝ) :
    (Matrix.diagonal d + c • Matrix.of fun i j => v i * v j).det =
      (∏ k : Fin n, d k) * (1 + c * ∑ k : Fin n, v k ^ 2 / d k) := by
  have heq : (Matrix.of fun i j => v i * v j) = Matrix.vecMulVec v v := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [heq]
  exact matrix_det_lemma d v hd c

/-- **Bordered Schur-Complement Determinant (`bordered_det_eq`):**
For any invertible diagonal `diag(d)` and `v : Fin n → ℝ`:
`det [[diag(d), v], [-vᵀ, 0]] = (∏ k, d k) * (∑ k, v k ^ 2 / d k)`. -/
theorem bordered_det_eq {n : ℕ} (d v : Fin n → ℝ) (hd : ∀ k, d k ≠ 0) :
    (Matrix.fromBlocks (Matrix.diagonal d) (Matrix.of (fun i _ => v i))
        (Matrix.of (fun _ j => -v j)) (0 : Matrix (Fin 1) (Fin 1) ℝ)).det =
      (∏ k : Fin n, d k) * (∑ k : Fin n, v k ^ 2 / d k) := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let C_col : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _ => v i)
  let V_col : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _ => -(v i / d i))
  let R_row : Matrix (Fin 1) (Fin n) ℝ := Matrix.of (fun _ j => -v j)
  let A : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := Matrix.fromBlocks D C_col R_row 0
  let U₁ : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 V_col 0 1
  have hU₁_det : U₁.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hAU₁ : A * U₁ =
      Matrix.fromBlocks D 0 R_row (Matrix.of (fun _ _ => ∑ k : Fin n, v k ^ 2 / d k)) := by
    dsimp only [A, U₁]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext i j
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      dsimp only [D, C_col, V_col]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.zero_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Fin.sum_univ_one, Matrix.one_apply_eq, mul_one]
      rw [mul_neg, mul_div_cancel₀ _ (hd i)]
      ring
    · simp
    · ext i j
      dsimp only [R_row, V_col]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
        zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  calc A.det = A.det * U₁.det := by rw [hU₁_det, mul_one]
    _ = (A * U₁).det := (Matrix.det_mul A U₁).symm
    _ = (∏ k : Fin n, d k) * (∑ k : Fin n, v k ^ 2 / d k) := by
          rw [hAU₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, det_fin_one_val]
          rfl

private theorem det_eq_det_topLeft_mul_last_of_col_zero {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hcol : ∀ i : Fin m, M (Fin.castSucc i) (Fin.last m) = 0) :
    M.det = (Matrix.of (fun i j : Fin m => M (Fin.castSucc i) (Fin.castSucc j))).det *
      M (Fin.last m) (Fin.last m) := by
  have hL : ∀ i : Fin m, Fin.castAdd 1 i = Fin.castSucc i := fun i => Fin.ext rfl
  have hR : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
  have heq : M.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks
        (Matrix.of fun i j : Fin m => M (Fin.castSucc i) (Fin.castSucc j))
        0
        (Matrix.of fun (_ : Fin 1) (j : Fin m) => M (Fin.last m) (Fin.castSucc j))
        (Matrix.of fun (_ _ : Fin 1) => M (Fin.last m) (Fin.last m)) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp [finSumFinEquiv, hL]
    · have hj : j = 0 := Fin.eq_zero j
      subst hj
      simpa [finSumFinEquiv, hL, hR] using hcol i
    · have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp [finSumFinEquiv, hL, hR]
    · have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst hi hj
      simp [finSumFinEquiv, hR]
  have hdet := Matrix.det_submatrix_equiv_self finSumFinEquiv M
  rw [← hdet, heq, Matrix.det_fromBlocks_zero₁₂, det_fin_one_val]
  rfl

/-- **Schur-Complement Gram-Matrix Covolume Identity (`schur_complement_covol_sq`,
Allikvere Lemma 3.3):**
For positive weights `q : Fin (m + 1) → ℝ`, vector `v : Fin (m + 1) → ℝ`, basis
`b : Fin m → (Fin (m + 1) → ℝ)` of `v^⊥` (`∀ i, ∑ k, v k * b i k = 0`), and `w` with
`∑ k, v k * w k = 1` completing `b` to a unimodular basis (`|det (Fin.snoc b w)| = 1`),
the `(m × m)` `q`-weighted Gram matrix `G_ij = ∑ k, q k * b i k * b j k` satisfies:
`det G = (∏ k, q k) * (∑ k, v k ^ 2 / q k)`. -/
theorem schur_complement_covol_sq {m : ℕ} (q : Fin (m + 1) → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin (m + 1) → ℝ) (b : Fin m → (Fin (m + 1) → ℝ))
    (hb : ∀ i : Fin m, ∑ k : Fin (m + 1), v k * b i k = 0)
    (w : Fin (m + 1) → ℝ) (hw : ∑ k : Fin (m + 1), v k * w k = 1)
    (hdet : |(Matrix.of (Fin.snoc b w)).det| = 1) :
    (Matrix.of (fun i j : Fin m => ∑ k : Fin (m + 1), q k * b i k * b j k)).det =
      (∏ k : Fin (m + 1), q k) * (∑ k : Fin (m + 1), v k ^ 2 / q k) := by
  let vDual : Fin (m + 1) → ℝ := fun k => v k / q k
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of (Fin.snoc b w)
  let R' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of (Fin.snoc b vDual)
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal q
  let G : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of (fun i j : Fin m => ∑ k : Fin (m + 1), q k * b i k * b j k)
  have hR_sq : R.det ^ 2 = 1 := by
    have h1 : |R.det| ^ 2 = 1 ^ 2 := by rw [hdet]
    simpa [sq_abs] using h1
  have hR_ne : R.det ≠ 0 := fun h => by rw [h] at hR_sq; norm_num at hR_sq
  have hv_sum_pos : 0 < ∑ k : Fin (m + 1), v k ^ 2 / q k := by
    by_contra hle
    have h0 : ∑ k : Fin (m + 1), v k ^ 2 / q k = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq k).le)
    have hv_zero : ∀ k, v k = 0 := fun k => by
      have hmem : v k ^ 2 / q k = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun j _ => div_nonneg (sq_nonneg _) (hq j).le) |>.mp h0 k
          (Finset.mem_univ k)
      have hsq0 : v k ^ 2 = 0 := (div_eq_zero_iff.mp hmem).resolve_right (hq k).ne'
      exact sq_eq_zero_iff.mp hsq0
    simp [hv_zero] at hw
  have hG_ne : G.det ≠ 0 := by
    intro hG0
    obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hG0
    have hquad : ∑ k : Fin (m + 1), q k * (∑ i : Fin m, x i * b i k) ^ 2 = 0 := by
      have hx_dot : x ⬝ᵥ (G *ᵥ x) = 0 := by rw [hx0, dotProduct_zero]
      have heq : x ⬝ᵥ (G *ᵥ x) = ∑ k : Fin (m + 1), q k * (∑ i : Fin m, x i * b i k) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply]
        calc ∑ i : Fin m, x i * ∑ j : Fin m, (∑ k : Fin (m + 1), q k * b i k * b j k) * x j
            = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin (m + 1),
                q k * (x i * b i k) * (x j * b j k) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ i : Fin m, ∑ k : Fin (m + 1), ∑ j : Fin m,
                q k * (x i * b i k) * (x j * b j k) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin (m + 1), ∑ i : Fin m, ∑ j : Fin m,
                q k * (x i * b i k) * (x j * b j k) := Finset.sum_comm
          _ = ∑ k : Fin (m + 1), q k * (∑ i : Fin m, x i * b i k) ^ 2 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [sq, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hlin : ∀ k : Fin (m + 1), ∑ i : Fin m, x i * b i k = 0 := fun k => by
      have hmem : q k * (∑ i : Fin m, x i * b i k) ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hq j).le (sq_nonneg _)) |>.mp
          hquad k (Finset.mem_univ k)
      have hsq0 : (∑ i : Fin m, x i * b i k) ^ 2 = 0 := (mul_eq_zero.mp hmem).resolve_left (hq k).ne'
      exact sq_eq_zero_iff.mp hsq0
    let x' : Fin (m + 1) → ℝ := Fin.snoc x 0
    have hx'0 : Rᵀ *ᵥ x' = 0 := by
      ext k
      simp only [Matrix.mulVec, Matrix.transpose_apply, R, Matrix.of_apply, dotProduct, x',
        Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, Pi.zero_apply]
      rw [Finset.sum_congr rfl fun i _ => mul_comm (b i k) (x i)]
      exact hlin k
    have hRt_unit : IsUnit Rᵀ.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hR_ne
    have hx'_eq0 : x' = 0 := by
      calc x' = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ x' := (Matrix.one_mulVec x').symm
        _ = (Rᵀ⁻¹ * Rᵀ) *ᵥ x' := by rw [Matrix.nonsing_inv_mul _ hRt_unit]
        _ = Rᵀ⁻¹ *ᵥ (Rᵀ *ᵥ x') := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hx'0, Matrix.mulVec_zero]
    apply hx_ne
    ext i
    have hi := congrFun hx'_eq0 (Fin.castSucc i)
    simpa [x'] using hi
  let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := R * D * R'ᵀ
  let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := R' * D * R'ᵀ
  have hM₁_det : M₁.det = G.det := by
    have h1 := det_eq_det_topLeft_mul_last_of_col_zero M₁ (fun i => by
      simp only [M₁, Matrix.mul_apply, Matrix.transpose_apply, R, D, R', Matrix.of_apply,
        Matrix.diagonal_apply, Fin.snoc_castSucc, Fin.snoc_last, vDual]
      calc ∑ x : Fin (m + 1), (∑ y : Fin (m + 1), b i y * (if y = x then q y else 0)) * (v x / q x)
          = ∑ x : Fin (m + 1), (b i x * q x) * (v x / q x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = ∑ x : Fin (m + 1), v x * b i x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              field_simp [(hq x).ne']
        _ = 0 := hb i)
    have htop : Matrix.of (fun i j : Fin m => M₁ (Fin.castSucc i) (Fin.castSucc j)) = G := by
      ext i j
      simp only [M₁, G, Matrix.mul_apply, Matrix.transpose_apply, R, D, R', Matrix.of_apply,
        Matrix.diagonal_apply, Fin.snoc_castSucc]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hlast : M₁ (Fin.last m) (Fin.last m) = 1 := by
      simp only [M₁, Matrix.mul_apply, Matrix.transpose_apply, R, D, R', Matrix.of_apply,
        Matrix.diagonal_apply, Fin.snoc_last, vDual]
      calc ∑ x : Fin (m + 1), (∑ y : Fin (m + 1), w y * (if y = x then q y else 0)) * (v x / q x)
          = ∑ x : Fin (m + 1), (w x * q x) * (v x / q x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = ∑ x : Fin (m + 1), v x * w x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              field_simp [(hq x).ne']
        _ = 1 := hw
    rw [h1, htop, hlast, mul_one]
  have hM₂_det : M₂.det = G.det * ∑ k : Fin (m + 1), v k ^ 2 / q k := by
    have h2 := det_eq_det_topLeft_mul_last_of_col_zero M₂ (fun i => by
      simp only [M₂, Matrix.mul_apply, Matrix.transpose_apply, D, R', Matrix.of_apply,
        Matrix.diagonal_apply, Fin.snoc_castSucc, Fin.snoc_last, vDual]
      calc ∑ x : Fin (m + 1), (∑ y : Fin (m + 1), b i y * (if y = x then q y else 0)) * (v x / q x)
          = ∑ x : Fin (m + 1), (b i x * q x) * (v x / q x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = ∑ x : Fin (m + 1), v x * b i x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              field_simp [(hq x).ne']
        _ = 0 := hb i)
    have htop : Matrix.of (fun i j : Fin m => M₂ (Fin.castSucc i) (Fin.castSucc j)) = G := by
      ext i j
      simp only [M₂, G, Matrix.mul_apply, Matrix.transpose_apply, D, R', Matrix.of_apply,
        Matrix.diagonal_apply, Fin.snoc_castSucc]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hlast : M₂ (Fin.last m) (Fin.last m) = ∑ k : Fin (m + 1), v k ^ 2 / q k := by
      simp only [M₂, Matrix.mul_apply, Matrix.transpose_apply, D, R', Matrix.of_apply,
        Matrix.diagonal_apply, Fin.snoc_last, vDual]
      calc ∑ x : Fin (m + 1),
              (∑ y : Fin (m + 1), (v y / q y) * (if y = x then q y else 0)) * (v x / q x)
          = ∑ x : Fin (m + 1), ((v x / q x) * q x) * (v x / q x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = ∑ x : Fin (m + 1), v x ^ 2 / q x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              field_simp [(hq x).ne']
    rw [h2, htop, hlast]
  have h1 : G.det = R.det * (∏ k : Fin (m + 1), q k) * R'.det := by
    rw [← hM₁_det]
    simp only [M₁, Matrix.det_mul, Matrix.det_transpose, D, Matrix.det_diagonal]
  have h2 : G.det * (∑ k : Fin (m + 1), v k ^ 2 / q k) =
      R'.det ^ 2 * (∏ k : Fin (m + 1), q k) := by
    rw [← hM₂_det]
    simp only [M₂, Matrix.det_mul, Matrix.det_transpose, D, Matrix.det_diagonal]
    ring
  have hR'_eq : R'.det = R.det * ∑ k : Fin (m + 1), v k ^ 2 / q k := by
    have hmul : G.det * R'.det = G.det * (R.det * ∑ k : Fin (m + 1), v k ^ 2 / q k) := by
      calc G.det * R'.det
          = R.det * (R'.det ^ 2 * (∏ k : Fin (m + 1), q k)) := by rw [h1]; ring
        _ = R.det * (G.det * ∑ k : Fin (m + 1), v k ^ 2 / q k) := by rw [h2]
        _ = G.det * (R.det * ∑ k : Fin (m + 1), v k ^ 2 / q k) := by ring
    exact mul_left_cancel₀ hG_ne hmul
  rw [hR'_eq] at h1
  calc G.det = R.det ^ 2 * (∏ k : Fin (m + 1), q k) * (∑ k : Fin (m + 1), v k ^ 2 / q k) := by
        rw [h1]; ring
    _ = (∏ k : Fin (m + 1), q k) * (∑ k : Fin (m + 1), v k ^ 2 / q k) := by
        rw [hR_sq, one_mul]

private theorem det_updateRow_add_mem_span {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    {w : Fin n → ℝ} (hw : w ∈ Submodule.span ℝ ((fun j => A j) '' {j : Fin n | j ≠ i})) :
    (A.updateRow i (A i + w)).det = A.det := by
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun u => (A.updateRow i u).det
    map_add' := fun u₁ u₂ => Matrix.det_updateRow_add A i u₁ u₂
    map_smul' := fun c u => by simpa using Matrix.det_updateRow_smul A i c u
  }
  have hker : Submodule.span ℝ ((fun j => A j) '' {j : Fin n | j ≠ i}) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    change (A.updateRow i (A j)).det = 0
    have hji : j ≠ i := hj
    exact Matrix.det_zero_of_row_eq hji (funext fun k => by simp [hji])
  have hφw : φ w = 0 := LinearMap.mem_ker.mp (hker hw)
  change φ (A i + w) = A.det
  rw [map_add, hφw, add_zero]
  change (A.updateRow i (A i)).det = A.det
  simp

/-- Uniform `n × n` matrix with row `0 = vR` and row `k + 1 = zR k` for `k : Fin (n - 1)`. -/
def borderedBasis {n : ℕ} (vR : Fin n → ℝ) (zR : Fin (n - 1) → (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => if _ : i.val = 0 then vR else zR ⟨i.val - 1, by have := i.isLt; omega⟩

theorem borderedBasis_succ {m : ℕ} (vR : Fin (m + 1) → ℝ) (zR : Fin m → (Fin (m + 1) → ℝ)) :
    borderedBasis vR zR = Matrix.of (Fin.cons vR zR) := by
  ext i k
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [borderedBasis]
  · simp [borderedBasis, Fin.cons_succ]

/-- Unimodularity `|det (borderedBasis vR zR)| = 1` implies `span (insert vR (range zR)) = ⊤`. -/
theorem span_eq_top_of_abs_det_eq_one {n : ℕ} (vR : Fin n → ℝ)
    (zR : Fin (n - 1) → (Fin n → ℝ))
    (hdet : |(borderedBasis vR zR).det| = 1) (hn : 1 ≤ n) :
    Submodule.span ℝ (insert vR (Set.range zR)) = ⊤ := by
  let R₀ : Matrix (Fin n) (Fin n) ℝ := borderedBasis vR zR
  have hdet_ne : R₀.det ≠ 0 := by
    intro h0
    have : |(0 : ℝ)| = 1 := h0 ▸ hdet
    norm_num at this
  have hRt_unit : IsUnit R₀ᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet_ne
  rw [eq_top_iff]
  intro y _
  let c : Fin n → ℝ := R₀ᵀ⁻¹ *ᵥ y
  have hy_eq : R₀ᵀ *ᵥ c = y := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRt_unit, Matrix.one_mulVec]
  have hy_sum : y = ∑ j : Fin n, c j • R₀ j := by
    ext k
    have hk := congrFun hy_eq k
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hk ⊢
    rw [← hk]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hy_sum]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (c j) (Submodule.subset_span ?_)
  by_cases hj : j.val = 0
  · left
    ext k
    dsimp only [R₀, borderedBasis]
    simp [hj]
  · right
    refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, ?_⟩
    ext k
    dsimp only [R₀, borderedBasis]
    simp [hj]

/-- `borderedBasis`-based version of `sum_bStar_gt_last_prefix`. -/
theorem sum_bStar_gt_last_prefix_of_det {n : ℕ} (hn : 2 ≤ n) {v : Fin n → ℕ}
    (hv : IsCounterexample v) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k})) :
    ((Staged.flagB n (n - 1) : ℚ) : ℝ) <
      ∑ i : Fin (n - 1), wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) :=
  sum_bStar_gt_last_prefix hn hv k₀ hmax z
    (span_eq_top_of_abs_det_eq_one (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ)) hdet (by omega))
    bStar horth hgs

/-- `borderedBasis`-based version of `sum_bStar_gt_ker_l2`. -/
theorem sum_bStar_gt_ker_l2_of_det {n r m : ℕ} (hn : 2 ≤ n) (hmr : m + r = n - 1)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    (θ : Fin n → ℝ)
    (hθ_orth : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * θ k = 0)
    {C : ℝ}
    (hl2 : ∀ e : Fin n → ℝ,
      (∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * e k = 0) →
      (∃ k : Fin n, distToInt (θ k) - 1 / ((n : ℝ) + 1) < |e k|) →
      C / 4 < wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) e) :
    C < ∑ i : Fin m, wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) :=
  sum_bStar_gt_ker_l2 hn hmr hv k₀ hmax z
    (span_eq_top_of_abs_det_eq_one (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ)) hdet (by omega))
    bStar horth hgs h hh_li hh_v hh_z θ hθ_orth hl2

/-- `borderedBasis`-based version of `ex1_last_F_floor`. -/
theorem ex1_last_F_floor_of_det {n m : ℕ} (hn15 : 15 ≤ n) (hn20 : n ≤ 20) (hm : m + 4 = n - 1)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    {eS : Fin 6 → Fin n} (heS : Function.Injective eS)
    {h : Fin 4 → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_v : ∀ k : Fin 4, ∑ i : Fin n, h k i * (v i : ℤ) = 0)
    (hh_z : ∀ (k : Fin 4) (j : Fin m), ∑ i : Fin n, h k i * z ⟨j.1, by omega⟩ i = 0)
    (hh_supp : ∀ k i, i ∉ Set.range eS → h k i = 0)
    {σ : Fin 6 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hxy_orth : ∀ k : Fin 4,
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex1X j : ℝ)) = 0) ∧
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex1Y j : ℝ)) = 0)) :
    ((ex1C n : ℚ) : ℝ) / 10000 <
      ∑ i : Fin m, wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) :=
  ex1_last_F_floor hn15 hn20 hm hv k₀ hmax z
    (span_eq_top_of_abs_det_eq_one (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ)) hdet (by omega))
    bStar horth hgs heS hh_li hh_v hh_z hh_supp hσ hxy_orth

/-- `borderedBasis`-based version of `ex2_last_F_floor`. -/
theorem ex2_last_F_floor_of_det {n m : ℕ} (hn15 : 15 ≤ n) (hn20 : n ≤ 20) (hm : m + 4 = n - 1)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    {eS : Fin 6 → Fin n} (heS : Function.Injective eS)
    {h : Fin 4 → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_v : ∀ k : Fin 4, ∑ i : Fin n, h k i * (v i : ℤ) = 0)
    (hh_z : ∀ (k : Fin 4) (j : Fin m), ∑ i : Fin n, h k i * z ⟨j.1, by omega⟩ i = 0)
    (hh_supp : ∀ k i, i ∉ Set.range eS → h k i = 0)
    {σ : Fin 6 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hxy_orth : ∀ k : Fin 4,
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex2X j : ℝ)) = 0) ∧
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex2Y j : ℝ)) = 0)) :
    ((ex23C n : ℚ) : ℝ) / 10000 <
      ∑ i : Fin m, wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) :=
  ex2_last_F_floor hn15 hn20 hm hv k₀ hmax z
    (span_eq_top_of_abs_det_eq_one (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ)) hdet (by omega))
    bStar horth hgs heS hh_li hh_v hh_z hh_supp hσ hxy_orth

/-- `borderedBasis`-based version of `ex3_last_F_floor`. -/
theorem ex3_last_F_floor_of_det {n m : ℕ} (hn15 : 15 ≤ n) (hn20 : n ≤ 20) (hm : m + 4 = n - 1)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    {eS : Fin 6 → Fin n} (heS : Function.Injective eS)
    {h : Fin 4 → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_v : ∀ k : Fin 4, ∑ i : Fin n, h k i * (v i : ℤ) = 0)
    (hh_z : ∀ (k : Fin 4) (j : Fin m), ∑ i : Fin n, h k i * z ⟨j.1, by omega⟩ i = 0)
    (hh_supp : ∀ k i, i ∉ Set.range eS → h k i = 0)
    {σ : Fin 6 → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (hxy_orth : ∀ k : Fin 4,
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex3X j : ℝ)) = 0) ∧
      (∑ j : Fin 6, (h k (eS j) : ℝ) * ((σ j : ℝ) * (ex3Y j : ℝ)) = 0)) :
    ((ex23C n : ℚ) : ℝ) / 10000 <
      ∑ i : Fin m, wNormSq (fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) :=
  ex3_last_F_floor hn15 hn20 hm hv k₀ hmax z
    (span_eq_top_of_abs_det_eq_one (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ)) hdet (by omega))
    bStar horth hgs heS hh_li hh_v hh_z hh_supp hσ hxy_orth

/-- **Dual Projected-Lattice Covolume Identity (`projected_covol_sq_eq`):**
For `q : Fin (m + 1) → ℝ` (`q k > 0`), `v : Fin (m + 1) → ℝ`, integer lift
`z : Fin m → (Fin (m + 1) → ℤ)` with `|det (Fin.cons v z)| = 1`, and `wInner q`-orthogonal
Gram–Schmidt vectors `bStar : Fin m → (Fin (m + 1) → ℝ)` of `b i = wProjOff q v (z i)`:
`(∏ i, wNormSq q (bStar i)) * (∏ k, q k) * (wNormSq q v) = 1`. -/
theorem projected_covol_sq_eq {m : ℕ} (q : Fin (m + 1) → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin (m + 1) → ℝ) (z : Fin m → (Fin (m + 1) → ℤ))
    (hdet : |(Matrix.of (Fin.cons v (fun i k => (z i k : ℝ)))).det| = 1)
    (bStar : Fin m → (Fin (m + 1) → ℝ))
    (horth : ∀ ⦃i k : Fin m⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin m,
      wProjOff q v (fun r => (z k r : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q v (fun r => (z i r : ℝ))) '' {i : Fin m | i < k})) :
    (∏ i : Fin m, wNormSq q (bStar i)) * (∏ k : Fin (m + 1), q k) * wNormSq q v = 1 := by
  let zR : Fin m → (Fin (m + 1) → ℝ) := fun i k => (z i k : ℝ)
  let b : Fin m → (Fin (m + 1) → ℝ) := fun i => wProjOff q v (zR i)
  have hb_orth : ∀ i : Fin m, b i ∈ wOrthogonal q v := fun i =>
    (wProjOff_mem_inf hq ⊤ trivial trivial).2
  have hbStar_orth : ∀ i : Fin m, bStar i ∈ wOrthogonal q v := by
    intro i
    have hmem : bStar i ∈ Submodule.span ℝ (b '' {j : Fin m | j ≤ i}) := by
      have hbi : b i ∈ Submodule.span ℝ (b '' {j : Fin m | j ≤ i}) :=
        Submodule.subset_span ⟨i, show i ≤ i from le_rfl, rfl⟩
      have hsub : b i - bStar i ∈ Submodule.span ℝ (b '' {j : Fin m | j ≤ i}) :=
        Submodule.span_mono (Set.image_mono (show {j : Fin m | j < i} ⊆ {j : Fin m | j ≤ i} from
          fun _ hj => Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hj)))) (hgs i)
      have heq : bStar i = b i - (b i - bStar i) := (sub_sub_cancel _ _).symm
      rw [heq]
      exact Submodule.sub_mem _ hbi hsub
    have hle : Submodule.span ℝ (b '' {j : Fin m | j ≤ i}) ≤ wOrthogonal q v := by
      rw [Submodule.span_le]
      rintro _ ⟨j, _, rfl⟩
      exact hb_orth j
    exact hle hmem
  let row0 : Fin (m + 1) → (Fin (m + 1) → ℝ) := Fin.cons v zR
  let rowF : Fin (m + 1) → (Fin (m + 1) → ℝ) := Fin.cons v bStar
  let R₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of row0
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of rowF
  have hprefix_det : ∀ r : ℕ, r ≤ m →
      (Matrix.of (fun i : Fin (m + 1) =>
        if i.val ≤ r then rowF i else row0 i)).det = R₀.det ∧
      ∀ (i : Fin m), i.val < r →
        zR i ∈ Submodule.span ℝ ((fun j : Fin (m + 1) =>
          if j.val ≤ r then rowF j else row0 j) '' {j : Fin (m + 1) | j.val ≤ r}) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨?_, fun i hi => by omega⟩
      congr 1
      ext i k
      by_cases hi0 : i.val ≤ 0
      · have heq0 : i = 0 := Fin.ext (by simp at hi0 ⊢; exact hi0)
        subst heq0
        simp [rowF, row0, R₀]
      · have hne0 : i ≠ 0 := fun h => hi0 (by simp [h])
        simp [hne0, R₀]
    | succ r ih =>
      obtain ⟨ih_det, ih_span⟩ := ih (by omega)
      let Mprev : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of (fun i : Fin (m + 1) => if i.val ≤ r then rowF i else row0 i)
      let idx : Fin (m + 1) := ⟨r + 1, by omega⟩
      let rFin : Fin m := ⟨r, hr⟩
      let S_prev : Set (Fin (m + 1) → ℝ) :=
        (fun j : Fin (m + 1) => Mprev j) '' {j : Fin (m + 1) | j.val ≤ r}
      have hv_mem : v ∈ Submodule.span ℝ S_prev := by
        refine Submodule.subset_span ⟨0, by simp, ?_⟩
        ext k
        simp [Mprev, rowF]
      have hz_mem : ∀ i : Fin m, i < rFin → zR i ∈ Submodule.span ℝ S_prev := fun i hi =>
        ih_span i hi
      have hb_mem : ∀ i : Fin m, i < rFin → b i ∈ Submodule.span ℝ S_prev := by
        intro i hi
        dsimp only [b, wProjOff]
        exact Submodule.sub_mem _ (hz_mem i hi) (Submodule.smul_mem _ _ hv_mem)
      have hdiff_mem : bStar rFin - zR rFin ∈ Submodule.span ℝ S_prev := by
        have h1 : bStar rFin - b rFin ∈ Submodule.span ℝ S_prev := by
          have hsub : Submodule.span ℝ (b '' {i : Fin m | i < rFin}) ≤ Submodule.span ℝ S_prev := by
            rw [Submodule.span_le]
            rintro _ ⟨i, hi, rfl⟩
            exact hb_mem i hi
          rw [← neg_sub]
          exact Submodule.neg_mem _ (hsub (hgs rFin))
        have h2 : b rFin - zR rFin ∈ Submodule.span ℝ S_prev := by
          dsimp only [b, wProjOff]
          have hsub_eq : zR rFin - (wInner q (zR rFin) v / wNormSq q v) • v - zR rFin =
              (-(wInner q (zR rFin) v / wNormSq q v)) • v := by
            ext k; simp
          rw [hsub_eq]
          exact Submodule.smul_mem _ _ hv_mem
        have heq : bStar rFin - zR rFin = (bStar rFin - b rFin) + (b rFin - zR rFin) := by
          abel
        rw [heq]
        exact Submodule.add_mem _ h1 h2
      have hdiff_ne : bStar rFin - zR rFin ∈
          Submodule.span ℝ ((fun j : Fin (m + 1) => Mprev j) '' {j : Fin (m + 1) | j ≠ idx}) := by
        have himg : {j : Fin (m + 1) | j.val ≤ r} ⊆ {j : Fin (m + 1) | j ≠ idx} := by
          intro j hj heq
          have hjv : j.val ≤ r := hj
          have hv1 := congrArg Fin.val heq
          dsimp [idx] at hv1
          omega
        exact Submodule.span_mono (Set.image_mono himg) hdiff_mem
      have hupd_eq : Mprev.updateRow idx (Mprev idx + (bStar rFin - zR rFin)) =
          Matrix.of (fun i : Fin (m + 1) => if i.val ≤ r + 1 then rowF i else row0 i) := by
        ext i k
        by_cases hi_eq : i = idx
        · subst hi_eq
          have hi_not : ¬ (idx.val ≤ r) := by dsimp [idx]; omega
          have hi_le : idx.val ≤ r + 1 := by dsimp [idx]; omega
          have hidx_succ : idx = Fin.succ rFin := by ext; simp [idx, rFin]
          simp only [Matrix.updateRow_self, Matrix.of_apply, Pi.add_apply, Pi.sub_apply,
            hi_not, ↓reduceIte, hi_le, Mprev]
          rw [hidx_succ]
          simp [row0, rowF, Fin.cons_succ]
        · have hival_ne : i.val ≠ r + 1 := fun h => hi_eq (Fin.ext h)
          have hle_iff : (i.val ≤ r + 1) ↔ (i.val ≤ r) := by omega
          simp only [Matrix.updateRow_ne hi_eq, Matrix.of_apply, Mprev, hle_iff]
      have hdet_eq :
          (Matrix.of (fun i : Fin (m + 1) =>
            if i.val ≤ r + 1 then rowF i else row0 i)).det = R₀.det := by
        rw [← hupd_eq, det_updateRow_add_mem_span Mprev idx hdiff_ne, ih_det]
      refine ⟨hdet_eq, fun i hi => ?_⟩
      let Mnext : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of (fun l : Fin (m + 1) => if l.val ≤ r + 1 then rowF l else row0 l)
      let S_next : Set (Fin (m + 1) → ℝ) :=
        (fun j : Fin (m + 1) => Mnext j) '' {j : Fin (m + 1) | j.val ≤ r + 1}
      have hS_sub : S_prev ⊆ S_next := by
        rintro _ ⟨j, hj, rfl⟩
        have hj_le : j.val ≤ r := hj
        have hj1 : j.val ≤ r + 1 := Nat.le_succ_of_le hj_le
        refine ⟨j, hj1, ?_⟩
        ext k
        simp [Mprev, Mnext, hj_le, hj1]
      have hprev_sub : Submodule.span ℝ S_prev ≤ Submodule.span ℝ S_next :=
        Submodule.span_mono hS_sub
      by_cases hir : i.val < r
      · exact hprev_sub (ih_span i hir)
      · have hieq : i = rFin := Fin.ext (by dsimp [rFin]; omega)
        have hidx_succ : idx = Fin.succ i := by
          ext
          change r + 1 = i.val + 1
          have : i.val = r := by omega
          omega
        have hrowF_mem : bStar i ∈ Submodule.span ℝ S_next := by
          refine Submodule.subset_span ⟨idx, by dsimp [idx]; omega, ?_⟩
          ext k
          have hi_le : idx.val ≤ r + 1 := by dsimp [idx]; omega
          simp only [Mnext, Matrix.of_apply, hi_le, ↓reduceIte]
          rw [hidx_succ]
          simp [rowF, Fin.cons_succ]
        have hdiff_i : bStar i - zR i ∈ Submodule.span ℝ S_next :=
          hprev_sub (hieq ▸ hdiff_mem)
        have heq : zR i = bStar i - (bStar i - zR i) := (sub_sub_cancel _ _).symm
        rw [heq]
        exact Submodule.sub_mem _ hrowF_mem hdiff_i
  have hR_eq_det : R.det = R₀.det := by
    have hfull := (hprefix_det m le_rfl).1
    have hR_eq : Matrix.of (fun i : Fin (m + 1) => if i.val ≤ m then rowF i else row0 i) = R := by
      ext i k
      have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
      simp [hi, R]
    rwa [hR_eq] at hfull
  have hR_sq : R.det ^ 2 = 1 := by
    rw [hR_eq_det]
    have h1 : |R₀.det| ^ 2 = 1 ^ 2 := by rw [hdet]
    simpa [sq_abs, R₀] using h1
  let Dinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal (fun k => (q k)⁻¹)
  let G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := R * Dinv * Rᵀ
  have hG_diag : G = Matrix.diagonal (Fin.cons (wNormSq q v) (fun i : Fin m => wNormSq q (bStar i))) := by
    ext i j
    have hentry : G i j = wInner q (rowF i) (rowF j) := by
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply, R, Dinv, Matrix.of_apply,
        Matrix.diagonal_apply, wInner]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hentry]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp [rowF, wNormSq]
    · simp only [rowF, Fin.cons_zero, Fin.cons_succ, Matrix.diagonal_apply,
        Ne.symm (Fin.succ_ne_zero _), ↓reduceIte]
      exact hbStar_orth j'
    · simp only [rowF, Fin.cons_zero, Fin.cons_succ, Matrix.diagonal_apply,
        Fin.succ_ne_zero, ↓reduceIte]
      rw [wInner_comm]
      exact hbStar_orth i'
    · simp only [rowF, Fin.cons_succ, Matrix.diagonal_apply, Fin.succ_inj]
      by_cases hij : i' = j'
      · subst hij; simp [wNormSq]
      · simp only [hij, ↓reduceIte]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact horth hlt
        · rw [wInner_comm]; exact horth hgt
  have hdet_eq : (∏ k : Fin (m + 1), (q k)⁻¹) =
      wNormSq q v * ∏ i : Fin m, wNormSq q (bStar i) := by
    have hG_det1 : G.det = (∏ k : Fin (m + 1), (q k)⁻¹) := by
      simp only [G, Matrix.det_mul, Matrix.det_transpose, Dinv, Matrix.det_diagonal]
      rw [show R.det * (∏ k : Fin (m + 1), (q k)⁻¹) * R.det =
        R.det ^ 2 * ∏ k : Fin (m + 1), (q k)⁻¹ by ring, hR_sq, one_mul]
    have hG_det2 : G.det = wNormSq q v * ∏ i : Fin m, wNormSq q (bStar i) := by
      rw [hG_diag, Matrix.det_diagonal, Fin.prod_univ_succ]
      simp
    exact hG_det1.symm.trans hG_det2
  have hmul : (∏ k : Fin (m + 1), (q k)⁻¹) * (∏ k : Fin (m + 1), q k) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => inv_mul_cancel₀ (hq k).ne'
  calc (∏ i : Fin m, wNormSq q (bStar i)) * (∏ k : Fin (m + 1), q k) * wNormSq q v
      = (wNormSq q v * ∏ i : Fin m, wNormSq q (bStar i)) * (∏ k : Fin (m + 1), q k) := by ring
    _ = (∏ k : Fin (m + 1), (q k)⁻¹) * (∏ k : Fin (m + 1), q k) := by rw [← hdet_eq]
    _ = 1 := hmul

/-- Arbitrary-`n ≥ 1` `borderedBasis` wrapper for `projected_covol_sq_eq`. -/
theorem projected_covol_sq_eq_bordered {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin n → ℝ) (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis v (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff q v (fun r => (z k r : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q v (fun r => (z i r : ℝ))) '' {i : Fin (n - 1) | i < k})) :
    (∏ i : Fin (n - 1), wNormSq q (bStar i)) * (∏ k : Fin n, q k) * wNormSq q v = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [borderedBasis_succ] at hdet
  exact projected_covol_sq_eq q hq v z hdet bStar horth hgs

/-- Strict positivity of every Gram–Schmidt squared norm `wNormSq q (bStar i)` deduced from
`projected_covol_sq_eq_bordered`. -/
theorem wNormSq_bStar_pos_of_projected_covol {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ)
    (hq : ∀ k, 0 < q k) (v : Fin n → ℝ) (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis v (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff q v (fun r => (z k r : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q v (fun r => (z i r : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (i : Fin (n - 1)) :
    0 < wNormSq q (bStar i) := by
  have hcov := projected_covol_sq_eq_bordered hn q hq v z hdet bStar horth hgs
  by_contra hle
  have h0 : wNormSq q (bStar i) = 0 :=
    le_antisymm (not_lt.mp hle) (wNormSq_nonneg hq (bStar i))
  have hprod0 : ∏ j : Fin (n - 1), wNormSq q (bStar j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) h0
  rw [hprod0, zero_mul, zero_mul] at hcov
  norm_num at hcov

end SchurComplementDeterminant

/-! ## §3  SectionBound Bridge (`Staged.SectionBoundHolds`, Dual Sublattice, & Schur Shape) -/

section SectionBoundBridge

open WeightedRounding

/-- **Cauchy–Binet formula** for `A : Matrix (Fin r) (Fin n) ℝ`, `B : Matrix (Fin n) (Fin r) ℝ`. -/
theorem det_mul_cauchy_binet {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    (A * B).det =
      ∑ I ∈ (Finset.powersetCard r (Finset.univ : Finset (Fin n))).attach,
        (A.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det *
        (B.submatrix (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id).det := by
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
    rfl
  rw [h1]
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
For any `H : Matrix (Fin r) (Fin n) ℝ`, diagonal weights `q : Fin n → ℝ`,
and `Qmax` bounding every `r`-subset product `∏_{j ∈ I} q j ≤ Qmax`,
`det (H * diag(q) * Hᵀ) ≤ Qmax * det (H * Hᵀ)`. -/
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
        exact ⟨a, Finset.mem_univ a, congrArg Subtype.val ha⟩)
      (fun _ _ => rfl)
  rw [hprod_eq]
  have hsq_nn : 0 ≤ (H.submatrix id emb).det * (H.submatrix id emb).det := mul_self_nonneg _
  have hqI := hQmax I.1 hIcard
  calc (H.submatrix id emb).det * (∏ j ∈ I.1, q j) * (H.submatrix id emb).det
      = (∏ j ∈ I.1, q j) * ((H.submatrix id emb).det * (H.submatrix id emb).det) := by ring
    _ ≤ Qmax * ((H.submatrix id emb).det * (H.submatrix id emb).det) :=
        mul_le_mul_of_nonneg_right hqI hsq_nn
    _ = Qmax * ((H.submatrix id emb).det * (H.submatrix id emb).det) := rfl

/-- **Schur-Complement Gram–Energy Inequality (Allikvere Lemma `schur-shape`):**
If `H : Matrix (Fin r) (Fin n) ℝ` (`1 ≤ n`) has linearly independent rows orthogonal to a
positive vector `u : Fin n → ℝ`, and `q : Fin n → ℝ` is positive with every `(r + 1)`-subset
product `∏_{j ∈ I} q j ≤ Qmax`, then
`det (H * diag(q) * Hᵀ) * (∑ i, u i ^ 2) ≤ (∑ i, u i ^ 2 / q i) * Qmax * det (H * Hᵀ)`. -/
theorem det_gram_schur_bound {r n : ℕ} (hn : 1 ≤ n)
    (H : Matrix (Fin r) (Fin n) ℝ)
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => H a i))
    (u : Fin n → ℝ) (hu_pos : ∀ i, 0 < u i)
    (hHu : ∀ a : Fin r, ∑ i : Fin n, H a i * u i = 0)
    (q : Fin n → ℝ) (hq_pos : ∀ i, 0 < q i)
    (Qmax : ℝ) (hQmax : ∀ I : Finset (Fin n), I.card = r + 1 → (∏ j ∈ I, q j) ≤ Qmax) :
    ((H * Matrix.diagonal q) * Hᵀ).det * (∑ i : Fin n, u i ^ 2) ≤
      (∑ i : Fin n, u i ^ 2 / q i) * Qmax * (H * Hᵀ).det := by
  let S2 : ℝ := ∑ i : Fin n, u i ^ 2
  let E2 : ℝ := ∑ i : Fin n, u i ^ 2 / q i
  have hS2_pos : 0 < S2 := Finset.sum_pos (fun i _ => sq_pos_of_pos (hu_pos i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hE2_pos : 0 < E2 := Finset.sum_pos (fun i _ => div_pos (sq_pos_of_pos (hu_pos i)) (hq_pos i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let G : Matrix (Fin r) (Fin r) ℝ := (H * Matrix.diagonal q) * Hᵀ
  have hG_entry : ∀ a b : Fin r, G a b = ∑ i : Fin n, H a i * q i * H b i := fun a b => by
    dsimp [G]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hG_quad : ∀ y : Fin r → ℝ,
      dotProduct y (G.mulVec y) = ∑ i : Fin n, q i * (∑ a : Fin r, y a * H a i) ^ 2 := by
    intro y
    simp only [dotProduct, Matrix.mulVec, hG_entry]
    have h1 : ∑ a : Fin r, y a * ∑ b : Fin r, (∑ i : Fin n, H a i * q i * H b i) * y b =
        ∑ i : Fin n, q i * ((∑ a : Fin r, y a * H a i) * (∑ b : Fin r, y b * H b i)) := by
      calc ∑ a : Fin r, y a * ∑ b : Fin r, (∑ i : Fin n, H a i * q i * H b i) * y b
          = ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin n, y a * (H a i * q i * H b i * y b) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ b : Fin r, ∑ a : Fin r, ∑ i : Fin n, y a * (H a i * q i * H b i * y b) :=
              Finset.sum_comm
        _ = ∑ b : Fin r, ∑ i : Fin n, ∑ a : Fin r, y a * (H a i * q i * H b i * y b) :=
              Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ b : Fin r, ∑ a : Fin r, y a * (H a i * q i * H b i * y b) :=
              Finset.sum_comm
        _ = ∑ i : Fin n, q i * ((∑ a : Fin r, y a * H a i) * (∑ b : Fin r, y b * H b i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    simpa only [sq] using h1
  have hG_inj : Function.Injective G.mulVec := by
    intro y1 y2 h12
    have h0 : G.mulVec (y1 - y2) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
    have hq0 : ∑ i : Fin n, q i * (∑ a : Fin r, (y1 - y2) a * H a i) ^ 2 = 0 := by
      rw [← hG_quad (y1 - y2), h0, dotProduct_zero]
    have hterm : ∀ i : Fin n, q i * (∑ a : Fin r, (y1 - y2) a * H a i) ^ 2 = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (le_of_lt (hq_pos j)) (sq_nonneg _)).mp hq0 i (Finset.mem_univ i)
    have hcomb : ∑ a : Fin r, (y1 - y2) a • (fun i : Fin n => H a i) = 0 := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hi := hterm i
      rcases mul_eq_zero.mp hi with hqi | hsq
      · exact absurd hqi (ne_of_gt (hq_pos i))
      · exact sq_eq_zero_iff.mp hsq
    have hsub0 : y1 - y2 = 0 := by
      ext a
      exact Fintype.linearIndependent_iff.mp hh_li (y1 - y2) hcomb a
    exact sub_eq_zero.mp hsub0
  have hG_det_ne : G.det ≠ 0 := by
    intro hd
    have hbi : Function.Bijective (Matrix.mulVecLin G) :=
      ⟨hG_inj, LinearMap.injective_iff_surjective.mp hG_inj⟩
    let e := LinearEquiv.ofBijective (Matrix.mulVecLin G) hbi
    let Ginv : Matrix (Fin r) (Fin r) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hGGinv : G * Ginv = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      ext x
      have h1 : Matrix.toLin' G = e.toLinearMap := rfl
      have h2 : Matrix.toLin' Ginv = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
      simp [h1, h2]
    have hdet1 : G.det * Ginv.det = 1 := by
      rw [← Matrix.det_mul, hGGinv, Matrix.det_one]
    rw [hd, zero_mul] at hdet1
    norm_num at hdet1
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG_det_ne
  have hG_det_nn : 0 ≤ G.det := by
    have hq_nn : ∀ i, 0 ≤ q i := fun i => le_of_lt (hq_pos i)
    rw [show G = (H * Matrix.diagonal (fun i => Real.sqrt (q i))) *
        (H * Matrix.diagonal (fun i => Real.sqrt (q i)))ᵀ from by
      ext a b
      rw [hG_entry a b, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.mul_diagonal]
      have hsq : Real.sqrt (q i) * Real.sqrt (q i) = q i := Real.mul_self_sqrt (hq_nn i)
      calc H a i * q i * H b i = H a i * (Real.sqrt (q i) * Real.sqrt (q i)) * H b i := by rw [hsq]
        _ = H a i * Real.sqrt (q i) * (H b i * Real.sqrt (q i)) := by ring]
    rw [det_mul_cauchy_binet]
    refine Finset.sum_nonneg fun I _ => ?_
    have hT : (((H * Matrix.diagonal (fun i => Real.sqrt (q i)))ᵀ).submatrix
        (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id).det =
        ((H * Matrix.diagonal (fun i => Real.sqrt (q i))).submatrix id
        (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det := by
      have : ((H * Matrix.diagonal (fun i => Real.sqrt (q i)))ᵀ).submatrix
          (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id =
          ((H * Matrix.diagonal (fun i => Real.sqrt (q i))).submatrix id
          (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2))ᵀ := rfl
      rw [this, Matrix.det_transpose]
    rw [hT]
    exact mul_self_nonneg _
  let A : Matrix (Fin r ⊕ Fin 1) (Fin n) ℝ := Matrix.of fun s i =>
    match s with
    | Sum.inl a => H a i
    | Sum.inr _ => u i
  have hAAt : A * Aᵀ = Matrix.fromBlocks (H * Hᵀ) 0 0 (Matrix.of fun _ _ => S2) := by
    ext s1 s2
    cases s1 with
    | inl a =>
      cases s2 with
      | inl b => simp [A, Matrix.mul_apply]
      | inr _ => simpa [A, Matrix.mul_apply] using hHu a
    | inr _ =>
      cases s2 with
      | inl b =>
        simp only [A, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have := hHu b
        simpa [mul_comm] using this
      | inr _ =>
        simp only [A, S2, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
          Matrix.fromBlocks_apply₂₂, sq]
  have hdet_AAt : (A * Aᵀ).det = (H * Hᵀ).det * S2 := by
    rw [hAAt, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one]
    rfl
  let b : Fin r → ℝ := fun a => ∑ i : Fin n, H a i * q i * u i
  let y : Fin r → ℝ := G⁻¹.mulVec b
  have hGy : G.mulVec y = b := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_unit, Matrix.one_mulVec]
  let L : Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun _ a => -y a) 1
  have hL_det : L.det = 1 := by
    dsimp [L]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  let w : Fin n → ℝ := fun i => u i - ∑ a : Fin r, y a * H a i
  have hLA : L * A = Matrix.of fun s i => match s with | Sum.inl a => H a i | Sum.inr _ => w i := by
    ext s i
    cases s with
    | inl a =>
      simp only [L, A, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Matrix.of_apply]
    | inr j =>
      rw [Fin.eq_zero j]
      simp only [L, A, w, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Fin.sum_univ_one, ↓reduceIte, one_mul,
        Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
      ring
  have hHw : ∀ a : Fin r, ∑ i : Fin n, H a i * q i * w i = 0 := by
    intro a
    have hba : (G.mulVec y) a = b a := congrFun hGy a
    have hsum : ∑ i : Fin n, H a i * q i * w i = b a - (G.mulVec y) a := by
      dsimp only [w, b, Matrix.mulVec, dotProduct]
      simp_rw [hG_entry]
      calc ∑ i : Fin n, H a i * q i * (u i - ∑ c : Fin r, y c * H c i)
          = (∑ i : Fin n, H a i * q i * u i) -
            ∑ i : Fin n, ∑ c : Fin r, H a i * q i * (y c * H c i) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by rw [mul_sub, Finset.mul_sum]
        _ = (∑ i : Fin n, H a i * q i * u i) -
            ∑ c : Fin r, (∑ i : Fin n, H a i * q i * H c i) * y c := by
              congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, hba, sub_self]
  have hSchur_blk : L * ((A * Matrix.diagonal q) * Aᵀ) * Lᵀ =
      Matrix.fromBlocks G 0 0 (Matrix.of fun _ _ => ∑ i : Fin n, q i * w i ^ 2) := by
    have hassoc : L * ((A * Matrix.diagonal q) * Aᵀ) * Lᵀ =
        ((L * A) * Matrix.diagonal q) * (L * A)ᵀ := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hassoc, hLA]
    ext s1 s2
    cases s1 with
    | inl a =>
      cases s2 with
      | inl c =>
        rw [Matrix.fromBlocks_apply₁₁, hG_entry a c, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
      | inr _ =>
        rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.mul_apply]
        simpa [Matrix.mul_diagonal, Matrix.transpose_apply] using hHw a
    | inr j =>
      cases s2 with
      | inl c =>
        rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.mul_apply]
        have heq : (∑ i : Fin n, ((Matrix.of fun (s : Fin r ⊕ Fin 1) (i : Fin n) =>
              match s with | Sum.inl a => H a i | Sum.inr _ => w i) *
            Matrix.diagonal q) (Sum.inr j) i *
            (Matrix.of fun (s : Fin r ⊕ Fin 1) (i : Fin n) =>
              match s with | Sum.inl a => H a i | Sum.inr _ => w i)ᵀ i (Sum.inl c)) =
            ∑ i : Fin n, H c i * q i * w i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_diagonal, Matrix.transpose_apply]; simp only [Matrix.of_apply]; ring
        rw [heq]; exact hHw c
      | inr _ =>
        rw [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]; simp only [Matrix.of_apply]; ring
  have hdet_AQA : ((A * Matrix.diagonal q) * Aᵀ).det = G.det * (∑ i : Fin n, q i * w i ^ 2) := by
    have h1 := congrArg Matrix.det hSchur_blk
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one] at h1
    exact h1
  have huw : ∑ i : Fin n, u i * w i = S2 := by
    dsimp only [w, S2]
    calc ∑ i : Fin n, u i * (u i - ∑ a : Fin r, y a * H a i)
        = (∑ i : Fin n, u i ^ 2) - ∑ i : Fin n, ∑ a : Fin r, u i * (y a * H a i) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by rw [mul_sub, Finset.mul_sum, sq]
      _ = (∑ i : Fin n, u i ^ 2) - ∑ a : Fin r, y a * (∑ i : Fin n, H a i * u i) := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, u i ^ 2 := by simp [hHu]
  have hCS : S2 ^ 2 ≤ E2 * (∑ i : Fin n, q i * w i ^ 2) := by
    have hrew : S2 = ∑ i : Fin n, (u i / Real.sqrt (q i)) * (Real.sqrt (q i) * w i) := by
      rw [← huw]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : Real.sqrt (q i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hq_pos i))
      field_simp [hsq]
    rw [hrew]
    have hle := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin n => u i / Real.sqrt (q i)) (fun i : Fin n => Real.sqrt (q i) * w i)
    have hL1 : (∑ i : Fin n, (u i / Real.sqrt (q i)) ^ 2) = E2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, Real.sq_sqrt (le_of_lt (hq_pos i))]
    have hR1 : (∑ i : Fin n, (Real.sqrt (q i) * w i) ^ 2) = ∑ i : Fin n, q i * w i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (le_of_lt (hq_pos i))]
    rw [hL1, hR1] at hle
    exact hle
  let e : Fin r ⊕ Fin 1 ≃ Fin (r + 1) := finSumFinEquiv
  let A' : Matrix (Fin (r + 1)) (Fin n) ℝ := A.submatrix e.symm id
  have hdet_eq1 : ((A' * Matrix.diagonal q) * A'ᵀ).det = ((A * Matrix.diagonal q) * Aᵀ).det := by
    have hsub : (A' * Matrix.diagonal q) * A'ᵀ =
        ((A * Matrix.diagonal q) * Aᵀ).submatrix e.symm e.symm := by
      ext a b
      simp only [A', Matrix.mul_apply, Matrix.submatrix_apply,
        Matrix.transpose_apply, id_eq]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hdet_eq2 : (A' * A'ᵀ).det = (A * Aᵀ).det := by
    have hsub : A' * A'ᵀ = (A * Aᵀ).submatrix e.symm e.symm := by
      ext a b
      simp only [A', Matrix.mul_apply, Matrix.submatrix_apply,
        Matrix.transpose_apply, id_eq]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hCB : ((A * Matrix.diagonal q) * Aᵀ).det ≤ Qmax * (A * Aᵀ).det := by
    rw [← hdet_eq1, ← hdet_eq2]
    exact det_gram_weighted_le A' q (fun i => le_of_lt (hq_pos i)) Qmax hQmax
  have hmain : G.det * S2 * S2 ≤ E2 * Qmax * (H * Hᵀ).det * S2 := by
    calc G.det * S2 * S2 = G.det * S2 ^ 2 := by ring
      _ ≤ G.det * (E2 * (∑ i : Fin n, q i * w i ^ 2)) :=
            mul_le_mul_of_nonneg_left hCS hG_det_nn
      _ = E2 * (G.det * (∑ i : Fin n, q i * w i ^ 2)) := by ring
      _ = E2 * ((A * Matrix.diagonal q) * Aᵀ).det := by rw [hdet_AQA]
      _ ≤ E2 * (Qmax * (A * Aᵀ).det) := mul_le_mul_of_nonneg_left hCB (le_of_lt hE2_pos)
      _ = E2 * Qmax * (H * Hᵀ).det * S2 := by rw [hdet_AAt]; ring
  exact le_of_mul_le_mul_right hmain hS2_pos

/-- **Dual-Lattice Tail Determinant Identity (`dual_gram_mul_tail_prod_eq`):**
Given `n = m + r + 1`, positive weights `q : Fin n → ℝ`, a unimodular completion `z` of `v` with
`wInner q`-orthogonal Gram–Schmidt vectors `bStar`, and `r` linearly independent integer relations
`h : Fin r → (Fin n → ℤ)` orthogonal to `v` and to the first `m` basis vectors `z₀, …, z_{m-1}`,
the weighted Gram determinant `det (A Q Aᵀ)` satisfies
`det (A Q Aᵀ) * ∏ l : Fin r, wNormSq q (bStar (m + l)) = (B.det : ℝ) ^ 2 ≥ 1`
for an invertible integer matrix `B : Matrix (Fin r) (Fin r) ℤ`. -/
private theorem dual_gram_mul_tail_prod_eq_aux {d r m : ℕ} (hmr : m + r = d)
    (q : Fin (d + 1) → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin (d + 1) → ℝ) (z : Fin d → (Fin (d + 1) → ℤ))
    (hdet : |(borderedBasis v (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin d → (Fin (d + 1) → ℝ))
    (horth : ∀ ⦃i k : Fin d⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin d,
      wProjOff q v (fun l => (z k l : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q v (fun l => (z i l : ℝ))) '' {i : Fin d | i < k}))
    (h : Fin r → (Fin (d + 1) → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin (d + 1) => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin (d + 1), (h a k : ℝ) * v k = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m),
      ∑ k : Fin (d + 1), h a k * z ⟨j.1, by omega⟩ k = 0) :
    let A : Matrix (Fin r) (Fin (d + 1)) ℝ := Matrix.of fun a k => (h a k : ℝ)
    let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal q
    let t_tail : Fin r → ℝ := fun l => wNormSq q (bStar ⟨m + l.1, by omega⟩)
    0 < (A * Q * Aᵀ).det ∧
      1 ≤ (A * Q * Aᵀ).det * ∏ l : Fin r, t_tail l ∧
      ∃ B : Matrix (Fin r) (Fin r) ℤ, B.det ≠ 0 ∧
        (A * Q * Aᵀ).det * (∏ l : Fin r, t_tail l) = (B.det : ℝ) ^ 2 := by
  let A : Matrix (Fin r) (Fin (d + 1)) ℝ := Matrix.of fun a k => (h a k : ℝ)
  let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal q
  let t_tail : Fin r → ℝ := fun l => wNormSq q (bStar ⟨m + l.1, by omega⟩)
  let zR : Fin d → (Fin (d + 1) → ℝ) := fun i k => (z i k : ℝ)
  let b : Fin d → (Fin (d + 1) → ℝ) := fun i => wProjOff q v (zR i)
  have hb_orth_v : ∀ i : Fin d, wInner q v (b i) = 0 := fun i =>
    (wProjOff_mem_inf hq ⊤ trivial trivial).2
  have hbStar_orth_v : ∀ i : Fin d, wInner q v (bStar i) = 0 := by
    intro i
    have hmem : bStar i ∈ Submodule.span ℝ (b '' {j : Fin d | j ≤ i}) := by
      have hbi : b i ∈ Submodule.span ℝ (b '' {j : Fin d | j ≤ i}) :=
        Submodule.subset_span ⟨i, show i ≤ i from le_rfl, rfl⟩
      have hsub : b i - bStar i ∈ Submodule.span ℝ (b '' {j : Fin d | j ≤ i}) :=
        Submodule.span_mono (Set.image_mono (show {j : Fin d | j < i} ⊆ {j : Fin d | j ≤ i} from
          fun _ hj => Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hj)))) (hgs i)
      have heq : bStar i = b i - (b i - bStar i) := (sub_sub_cancel _ _).symm
      rw [heq]
      exact Submodule.sub_mem _ hbi hsub
    have hle : Submodule.span ℝ (b '' {j : Fin d | j ≤ i}) ≤ wOrthogonal q v := by
      rw [Submodule.span_le]
      rintro _ ⟨j, _, rfl⟩
      exact hb_orth_v j
    exact hle hmem
  have ht_pos : ∀ i : Fin d, 0 < wNormSq q (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol (Nat.succ_pos d) q hq v z hdet bStar horth hgs
  have hcov := projected_covol_sq_eq_bordered (Nat.succ_pos d) q hq v z hdet bStar horth hgs
  have hv_pos : 0 < wNormSq q v := by
    by_contra hle
    have h0 : wNormSq q v = 0 := le_antisymm (not_lt.mp hle) (wNormSq_nonneg hq v)
    rw [h0, mul_zero] at hcov
    norm_num at hcov
  let rowF : Fin (d + 1) → (Fin (d + 1) → ℝ) := Fin.cons v bStar
  have hrowF_pos : ∀ p : Fin (d + 1), 0 < wNormSq q (rowF p) := by
    intro p
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨j, rfl⟩
    · simpa [rowF] using hv_pos
    · simpa [rowF] using ht_pos j
  have hrowF_orth : ∀ p q' : Fin (d + 1), p ≠ q' → wInner q (rowF p) (rowF q') = 0 := by
    intro p q' hpq
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ q' with rfl | ⟨j, rfl⟩
    · exact (hpq rfl).elim
    · simp only [rowF, Fin.cons_zero, Fin.cons_succ]
      exact hbStar_orth_v j
    · simp only [rowF, Fin.cons_zero, Fin.cons_succ]
      rw [wInner_comm]
      exact hbStar_orth_v i
    · simp only [rowF, Fin.cons_succ]
      have hij : i ≠ j := fun h => hpq (congrArg Fin.succ h)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact horth hlt
      · rw [wInner_comm]; exact horth hgt
  have hrowF_li : LinearIndependent ℝ rowF := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hw : wInner q (∑ q' : Fin (d + 1), c q' • rowF q') (rowF p) = 0 := by
      rw [hc]
      unfold wInner
      simp
    have hsum : wInner q (∑ q' : Fin (d + 1), c q' • rowF q') (rowF p) =
        ∑ q' : Fin (d + 1), c q' * wInner q (rowF q') (rowF p) := by
      unfold wInner
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, Finset.sum_eq_single p] at hw
    · have hnorm : wInner q (rowF p) (rowF p) = wNormSq q (rowF p) := rfl
      rw [hnorm] at hw
      exact (mul_eq_zero.mp hw).resolve_right (hrowF_pos p).ne'
    · intro q' _ hqp
      rw [hrowF_orth q' p hqp, mul_zero]
    · intro hp
      exact (hp (Finset.mem_univ p)).elim
  have hrowF_span : Submodule.span ℝ (Set.range rowF) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hrowF_li, Module.finrank_fin_fun, Fintype.card_fin]
  let u : Fin r → (Fin (d + 1) → ℝ) := fun a k => q k * A a k
  have hu_inner : ∀ (a : Fin r) (y : Fin (d + 1) → ℝ),
      wInner q (u a) y = ∑ k : Fin (d + 1), A a k * y k := by
    intro a y
    unfold wInner
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [u]
    field_simp [(hq k).ne']
  have hu_orth_v : ∀ a : Fin r, wInner q (u a) v = 0 := fun a => by
    rw [hu_inner]
    exact hh_v a
  have hu_orth_b_left : ∀ (a : Fin r) (j : Fin d), j.val < m → wInner q (u a) (b j) = 0 := by
    intro a j hjm
    dsimp only [b, wProjOff]
    rw [wInner_comm, wInner_sub_left, wInner_smul_left, wInner_comm q (zR j) (u a),
      wInner_comm q v (u a), hu_orth_v a, mul_zero, sub_zero, hu_inner]
    have hZ : ∑ k : Fin (d + 1), h a k * z j k = 0 := by
      have hj_eq : j = ⟨(⟨j.1, hjm⟩ : Fin m).1, by omega⟩ := Fin.ext rfl
      rw [hj_eq]
      exact hh_z a ⟨j.1, hjm⟩
    have hR : ((∑ k : Fin (d + 1), h a k * z j k : ℤ) : ℝ) = 0 := by exact_mod_cast hZ
    simpa [A, zR, Int.cast_sum, Int.cast_mul] using hR
  have hu_orth_bStar_left : ∀ (a : Fin r) (j : Fin d), j.val < m →
      wInner q (u a) (bStar j) = 0 := by
    intro a
    suffices ∀ k : ℕ, ∀ hk : k < d, k < m → wInner q (u a) (bStar ⟨k, hk⟩) = 0 by
      intro j hjm
      exact this j.1 j.2 hjm
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hkm
      let j₀ : Fin d := ⟨k, hk⟩
      have hdiff_orth : wInner q (u a) (b j₀ - bStar j₀) = 0 := by
        let K : Submodule ℝ (Fin (d + 1) → ℝ) := wOrthogonal q (u a)
        have hle : Submodule.span ℝ (b '' {i : Fin d | i < j₀}) ≤ K := by
          rw [Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          have hik : i.val < k := hi
          exact hu_orth_b_left a i (hik.trans hkm)
        exact hle (hgs j₀)
      have hb0 := hu_orth_b_left a j₀ hkm
      rw [wInner_comm, wInner_sub_left] at hdiff_orth
      rw [wInner_comm] at hb0 ⊢
      linarith
  have hu_expand : ∀ a : Fin r,
      u a = ∑ l : Fin r, (wInner q (u a) (bStar ⟨m + l.1, by omega⟩) / t_tail l) •
        bStar ⟨m + l.1, by omega⟩ := by
    intro a
    have hmem : u a ∈ Submodule.span ℝ (Set.range rowF) := hrowF_span ▸ Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨f, hf⟩ := hmem
    have hu_eq : u a = ∑ p : Fin (d + 1), f p • rowF p := by
      rw [← hf]
      exact Finsupp.sum_fintype f (fun p x => x • rowF p) (fun _ => zero_smul ℝ _)
    have hf_val : ∀ p : Fin (d + 1), f p = wInner q (u a) (rowF p) / wNormSq q (rowF p) := by
      intro p
      have hdot : wInner q (u a) (rowF p) = f p * wNormSq q (rowF p) := by
        rw [hu_eq]
        unfold wInner wNormSq
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.sum_div]
        rw [Finset.sum_comm]
        have hterm : ∀ q' : Fin (d + 1),
            (∑ k : Fin (d + 1), f q' * rowF q' k * rowF p k / q k) =
              f q' * wInner q (rowF q') (rowF p) := by
          intro q'
          unfold wInner
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hterm]
        exact Finset.sum_eq_single p
          (fun q' _ hqp => by rw [hrowF_orth q' p hqp, mul_zero])
          (fun hp => (hp (Finset.mem_univ p)).elim)
      exact (eq_div_iff (hrowF_pos p).ne').mpr hdot.symm
    have hf0 : f 0 = 0 := by
      rw [hf_val 0]
      simp only [rowF, Fin.cons_zero]
      rw [hu_orth_v a, zero_div]
    have hsplit : (∑ j : Fin d, f j.succ • bStar j) =
        ∑ l : Fin r, (wInner q (u a) (bStar ⟨m + l.1, by omega⟩) / t_tail l) •
          bStar ⟨m + l.1, by omega⟩ := by
      have hfilt : (∑ j : Fin d, f j.succ • bStar j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => m ≤ j.1), f j.succ • bStar j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rfl
        · have hfj : f j.succ = 0 := by
            rw [hf_val j.succ]
            simp only [rowF, Fin.cons_succ]
            rw [hu_orth_bStar_left a j (by omega), zero_div]
          rw [hfj, zero_smul]
      rw [hfilt]
      refine Finset.sum_bij
        (fun j hj => ⟨j.1 - m, by have := (Finset.mem_filter.mp hj).2; omega⟩)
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
          rw [hf_val j.succ]
          simp only [rowF, Fin.cons_succ, t_tail, hidx])
    calc u a = ∑ p : Fin (d + 1), f p • rowF p := hu_eq
      _ = f 0 • rowF 0 + ∑ j : Fin d, f j.succ • rowF j.succ := Fin.sum_univ_succ _
      _ = ∑ j : Fin d, f j.succ • bStar j := by simp [rowF, hf0]
      _ = ∑ l : Fin r, (wInner q (u a) (bStar ⟨m + l.1, by omega⟩) / t_tail l) •
            bStar ⟨m + l.1, by omega⟩ := hsplit
  let C : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun a l => wInner q (u a) (bStar ⟨m + l.1, by omega⟩)
  let Dinv : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun l : Fin r => (t_tail l)⁻¹)
  have hAQA_eq : A * Q * Aᵀ = C * Dinv * Cᵀ := by
    ext a b'
    have hLhs : (A * Q * Aᵀ) a b' = wInner q (u a) (u b') := by
      rw [Matrix.mul_apply]
      unfold wInner
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      dsimp only [u]
      field_simp [(hq k).ne']
    rw [hLhs, hu_expand a, hu_expand b']
    change wInner q
        (∑ l₁ : Fin r, (C a l₁ / t_tail l₁) • bStar ⟨m + l₁.1, by omega⟩)
        (∑ l₂ : Fin r, (C b' l₂ / t_tail l₂) • bStar ⟨m + l₂.1, by omega⟩) =
      (C * Dinv * Cᵀ) a b'
    have hsum_orth :
        wInner q
          (∑ l₁ : Fin r, (C a l₁ / t_tail l₁) • bStar ⟨m + l₁.1, by omega⟩)
          (∑ l₂ : Fin r, (C b' l₂ / t_tail l₂) • bStar ⟨m + l₂.1, by omega⟩) =
        ∑ l₁ : Fin r, C a l₁ * (t_tail l₁)⁻¹ * C b' l₁ := by
      unfold wInner
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.sum_comm]
      have hinner_l1 :
          (∑ l₂ : Fin r, ∑ k : Fin (d + 1),
            C a l₁ / t_tail l₁ * bStar ⟨m + l₁.1, by omega⟩ k *
              (C b' l₂ / t_tail l₂ * bStar ⟨m + l₂.1, by omega⟩ k) / q k) =
          ∑ l₂ : Fin r, (C a l₁ / t_tail l₁) * (C b' l₂ / t_tail l₂) *
            wInner q (bStar ⟨m + l₁.1, by omega⟩) (bStar ⟨m + l₂.1, by omega⟩) := by
        refine Finset.sum_congr rfl fun l₂ _ => ?_
        unfold wInner
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hinner_l1, Finset.sum_eq_single l₁]
      · have hpos := ht_pos ⟨m + l₁.1, by omega⟩
        change (C a l₁ / t_tail l₁) * (C b' l₁ / t_tail l₁) * t_tail l₁ =
          C a l₁ * (t_tail l₁)⁻¹ * C b' l₁
        field_simp [hpos.ne']
      · intro l₂ _ hl
        have hij : (⟨m + l₁.1, by omega⟩ : Fin d) ≠ ⟨m + l₂.1, by omega⟩ := fun h' =>
          hl (Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)).symm
        have h0 : wInner q (bStar ⟨m + l₁.1, by omega⟩) (bStar ⟨m + l₂.1, by omega⟩) = 0 := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact horth hlt
          · rw [wInner_comm]; exact horth hgt
        rw [h0, mul_zero]
      · intro hl1
        exact (hl1 (Finset.mem_univ l₁)).elim
    rw [hsum_orth, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hb_expand : ∀ k : Fin d,
      b k - bStar k ∈ Submodule.span ℝ (bStar '' {i : Fin d | i < k}) := by
    intro k
    by_cases hk0 : k.val = 0
    · have hset : {i : Fin d | i < k} = ∅ := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        change ¬ (i.val < k.val)
        omega
      have hmem : b k - bStar k ∈ Submodule.span ℝ (b '' {i : Fin d | i < k}) := hgs k
      rw [hset, Set.image_empty] at hmem ⊢
      exact hmem
    · let k' : Fin d := ⟨k.val - 1, by omega⟩
      have hset_eq : {i : Fin d | i < k} = {i : Fin d | i ≤ k'} := by
        ext i
        simp only [Set.mem_ofPred_eq]
        change i.val < k.val ↔ i.val ≤ k.val - 1
        omega
      have hmem : b k - bStar k ∈ Submodule.span ℝ (b '' {i : Fin d | i < k}) := hgs k
      rw [hset_eq, span_prefix_eq_span_bStar b bStar hgs k', ← hset_eq] at hmem
      exact hmem
  have hb_coeff_eq : ∀ k : Fin d,
      b k = bStar k + ∑ i : Fin d,
        (if i < k then wInner q (b k) (bStar i) / wNormSq q (bStar i) else 0) • bStar i := by
    intro k
    have hmem := hb_expand k
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
    obtain ⟨g, hg_supp, hg_sum⟩ := hmem
    rw [Finsupp.mem_supported] at hg_supp
    have hdiff_eq : b k - bStar k = ∑ i : Fin d, g i • bStar i := by
      rw [← hg_sum, Finsupp.linearCombination_apply]
      exact Finsupp.sum_fintype g (fun i x => x • bStar i) (fun _ => zero_smul ℝ _)
    have hg_val : ∀ i : Fin d,
        g i = if i < k then wInner q (b k) (bStar i) / wNormSq q (bStar i) else 0 := by
      intro i
      by_cases hik : i < k
      · simp only [hik, ↓reduceIte]
        have hdot : wInner q (b k - bStar k) (bStar i) = g i * wNormSq q (bStar i) := by
          rw [hdiff_eq]
          unfold wInner wNormSq
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.sum_div]
          rw [Finset.sum_comm]
          have hterm : ∀ j : Fin d,
              (∑ r : Fin (d + 1), g j * bStar j r * bStar i r / q r) =
                g j * wInner q (bStar j) (bStar i) := fun j => by
            unfold wInner
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
          simp_rw [hterm]
          exact Finset.sum_eq_single i
            (fun j _ hji => by
              have h0 : wInner q (bStar j) (bStar i) = 0 := by
                rcases lt_or_gt_of_ne hji with hlt | hgt
                · exact horth hlt
                · rw [wInner_comm]; exact horth hgt
              rw [h0, mul_zero])
            (fun hi => (hi (Finset.mem_univ i)).elim)
        have hbStar0 : wInner q (bStar k) (bStar i) = 0 := by
          rw [wInner_comm]
          exact horth hik
        rw [wInner_sub_left, hbStar0, sub_zero] at hdot
        exact (eq_div_iff (ht_pos i).ne').mpr hdot.symm
      · simp only [hik, ↓reduceIte]
        by_contra hne
        have hi_supp : i ∈ g.support := Finsupp.mem_support_iff.mpr hne
        exact hik (hg_supp hi_supp)
    have hsum_eq : ∑ i : Fin d, g i • bStar i =
        ∑ i : Fin d,
          (if i < k then wInner q (b k) (bStar i) / wNormSq q (bStar i) else 0) • bStar i :=
      Finset.sum_congr rfl fun i _ => by rw [hg_val i]
    rw [hsum_eq] at hdiff_eq
    exact eq_add_of_sub_eq' hdiff_eq
  let B : Matrix (Fin r) (Fin r) ℤ :=
    Matrix.of fun a l => ∑ k : Fin (d + 1), h a k * z ⟨m + l.1, by omega⟩ k
  let L : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun l₁ l₂ =>
      if l₁ < l₂ then
        wInner q (b ⟨m + l₂.1, by omega⟩) (bStar ⟨m + l₁.1, by omega⟩) / t_tail l₁
      else if l₁ = l₂ then 1 else 0
  have hL_ut : L.BlockTriangular id := by
    intro l₁ l₂ hgt
    have h1 : ¬ l₁ < l₂ := not_lt_of_gt hgt
    have h2 : l₁ ≠ l₂ := ne_of_gt hgt
    simp [L, h1, h2]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL_ut]
    exact Finset.prod_eq_one fun l _ => by simp [L]
  have hBmap_det : (B.map (Int.cast : ℤ → ℝ)).det = (B.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det B).symm
  have hB_eq_CL : B.map (Int.cast : ℤ → ℝ) = C * L := by
    ext a l₂
    have hB_entry : (B.map (Int.cast : ℤ → ℝ)) a l₂ = wInner q (u a) (b ⟨m + l₂.1, by omega⟩) := by
      dsimp only [B, b, wProjOff]
      rw [wInner_comm, wInner_sub_left, wInner_smul_left, wInner_comm q (zR ⟨m + l₂.1, by omega⟩) (u a),
        wInner_comm q v (u a), hu_orth_v a, mul_zero, sub_zero, hu_inner]
      simp only [Matrix.map_apply, Matrix.of_apply, Int.cast_sum, Int.cast_mul]
      rfl
    rw [hB_entry, hb_coeff_eq ⟨m + l₂.1, by omega⟩, wInner_add_right]
    have hsum_w :
        wInner q (u a)
          (∑ i : Fin d,
            (if i < ⟨m + l₂.1, by omega⟩ then
              wInner q (b ⟨m + l₂.1, by omega⟩) (bStar i) / wNormSq q (bStar i)
            else 0) • bStar i) =
        ∑ l₁ ∈ Finset.univ.filter (fun l₁ : Fin r => l₁ < l₂),
          C a l₁ * (wInner q (b ⟨m + l₂.1, by omega⟩) (bStar ⟨m + l₁.1, by omega⟩) / t_tail l₁) := by
      have hlin :
          wInner q (u a)
            (∑ i : Fin d,
              (if i < ⟨m + l₂.1, by omega⟩ then
                wInner q (b ⟨m + l₂.1, by omega⟩) (bStar i) / wNormSq q (bStar i)
              else 0) • bStar i) =
          ∑ i : Fin d,
            (if i < ⟨m + l₂.1, by omega⟩ then
              wInner q (b ⟨m + l₂.1, by omega⟩) (bStar i) / wNormSq q (bStar i)
            else 0) * wInner q (u a) (bStar i) := by
        unfold wInner
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_div]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hlin]
      have hfilt :
          (∑ i : Fin d,
            (if i < ⟨m + l₂.1, by omega⟩ then
              wInner q (b ⟨m + l₂.1, by omega⟩) (bStar i) / wNormSq q (bStar i)
            else 0) * wInner q (u a) (bStar i)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin d => m ≤ i.1 ∧ i.1 < m + l₂.1),
            (wInner q (b ⟨m + l₂.1, by omega⟩) (bStar i) / wNormSq q (bStar i)) *
              wInner q (u a) (bStar i) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hlt : i < ⟨m + l₂.1, by omega⟩
        · have hlt' : i.1 < m + l₂.1 := hlt
          by_cases hmi : m ≤ i.1
          · simp [hlt, hmi, hlt']
          · have him : i.1 < m := by omega
            simp [hlt, hmi, hu_orth_bStar_left a i him]
        · have hlt' : ¬ (i.1 < m + l₂.1) := hlt
          simp [hlt, hlt']
      rw [hfilt]
      refine Finset.sum_bij
        (fun i hi => ⟨i.1 - m, by have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hi).2; change i.1 - m < l₂.1; omega⟩)
        (fun a1 ha1 a2 ha2 h => Fin.ext (by
          have h1 := (Finset.mem_filter.mp ha1).2.1
          have h2 := (Finset.mem_filter.mp ha2).2.1
          have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun l₁ hl₁ => ⟨⟨m + l₁.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, by
            have : l₁.1 < l₂.1 := (Finset.mem_filter.mp hl₁).2; dsimp; omega⟩⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun i hi => by
          have h1 := (Finset.mem_filter.mp hi).2.1
          have hidx : (⟨m + (i.1 - m), by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
          simp only [C, t_tail, Matrix.of_apply, hidx]
          ring)
    have hCL_split : (C * L) a l₂ =
        C a l₂ + ∑ l₁ ∈ Finset.univ.filter (fun l₁ : Fin r => l₁ < l₂),
          C a l₁ * (wInner q (b ⟨m + l₂.1, by omega⟩) (bStar ⟨m + l₁.1, by omega⟩) / t_tail l₁) := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₂)]
      have hl22 : L l₂ l₂ = 1 := by simp [L]
      rw [hl22, mul_one]
      congr 1
      rw [Finset.sum_filter]
      have h1 : (∑ l₁ ∈ Finset.univ.erase l₂, C a l₁ * L l₁ l₂) =
          ∑ l₁ : Fin r, if l₁ = l₂ then 0 else C a l₁ * L l₁ l₂ := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l₂)]
        simp only [↓reduceIte, add_zero]
        exact Finset.sum_congr rfl fun l₁ hl₁ => by simp [Finset.ne_of_mem_erase hl₁]
      rw [h1]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      by_cases hlt : l₁ < l₂
      · simp [L, ne_of_lt hlt, hlt]
      · by_cases heq : l₁ = l₂
        · simp [heq]
        · simp [L, heq, hlt]
    rw [hsum_w, hCL_split]
    simp only [C, Matrix.of_apply]
  have hC_det : C.det = (B.det : ℝ) := by
    have h1 := congrArg Matrix.det hB_eq_CL
    rw [Matrix.det_mul, hL_det, mul_one, hBmap_det] at h1
    exact h1.symm
  have hprod_id : (A * Q * Aᵀ).det * (∏ l : Fin r, t_tail l) = (B.det : ℝ) ^ 2 := by
    rw [hAQA_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hC_det, Matrix.det_diagonal]
    have hprod_inv : (∏ l : Fin r, (t_tail l)⁻¹) * (∏ l : Fin r, t_tail l) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun l _ => inv_mul_cancel₀ (ht_pos ⟨m + l.1, by omega⟩).ne'
    calc (B.det : ℝ) * (∏ l : Fin r, (t_tail l)⁻¹) * (B.det : ℝ) * (∏ l : Fin r, t_tail l)
        = (B.det : ℝ) ^ 2 * ((∏ l : Fin r, (t_tail l)⁻¹) * (∏ l : Fin r, t_tail l)) := by ring
      _ = (B.det : ℝ) ^ 2 := by rw [hprod_inv, mul_one]
  have hB_det_ne : B.det ≠ 0 := by
    intro hB0
    have hC0 : C.det = 0 := by rw [hC_det, hB0, Int.cast_zero]
    have hCT0 : Cᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hC0
    obtain ⟨c, hc_ne, hcC⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hCT0
    have hcu : ∑ a : Fin r, c a • u a = 0 := by
      have h1 : ∑ a : Fin r, c a • u a =
          ∑ l : Fin r, ((∑ a : Fin r, c a * C a l) / t_tail l) •
            bStar ⟨m + l.1, by omega⟩ := by
        calc ∑ a : Fin r, c a • u a
            = ∑ a : Fin r, c a • ∑ l : Fin r, (C a l / t_tail l) •
                bStar ⟨m + l.1, by omega⟩ := by
              refine Finset.sum_congr rfl fun a _ => by
                rw [hu_expand a]
                simp only [C, Matrix.of_apply]
          _ = ∑ a : Fin r, ∑ l : Fin r, (c a * (C a l / t_tail l)) •
                bStar ⟨m + l.1, by omega⟩ := by
              refine Finset.sum_congr rfl fun a _ => by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun l _ => by rw [smul_smul]
          _ = ∑ l : Fin r, ∑ a : Fin r, (c a * (C a l / t_tail l)) •
                bStar ⟨m + l.1, by omega⟩ := Finset.sum_comm
          _ = ∑ l : Fin r, ((∑ a : Fin r, c a * C a l) / t_tail l) •
                bStar ⟨m + l.1, by omega⟩ := by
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
    have hch : ∑ a : Fin r, c a • (fun k => (h a k : ℝ)) = 0 := by
      funext k
      have hk := congrFun hcu k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u, A,
        Matrix.of_apply] at hk ⊢
      have hfac : q k * (∑ a : Fin r, c a * (h a k : ℝ)) = 0 := by
        rw [Finset.mul_sum]
        refine Eq.trans ?_ hk
        exact Finset.sum_congr rfl fun a _ => by ring
      exact (mul_eq_zero.mp hfac).resolve_left (hq k).ne'
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hh_li c hch))
  have hB_sq_ge1 : (1 : ℝ) ≤ (B.det : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ B.det * B.det := by
      have habs : (1 : ℤ) ≤ |B.det| := Int.one_le_abs hB_det_ne
      nlinarith [sq_abs B.det]
    have h2 : (1 : ℝ) ≤ ((B.det * B.det : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [sq] using h2
  have hge1 : 1 ≤ (A * Q * Aᵀ).det * ∏ l : Fin r, t_tail l := by
    rw [hprod_id]
    exact hB_sq_ge1
  have htail_pos : 0 < ∏ l : Fin r, t_tail l :=
    Finset.prod_pos fun l _ => ht_pos ⟨m + l.1, by omega⟩
  have hAQA_pos : 0 < (A * Q * Aᵀ).det := by
    by_contra hle
    have hmul_le : (A * Q * Aᵀ).det * ∏ l : Fin r, t_tail l ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) htail_pos.le
    linarith
  exact ⟨hAQA_pos, hge1, B, hB_det_ne, hprod_id⟩

theorem dual_gram_mul_tail_prod_eq {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin n → ℝ) (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis v (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff q v (fun l => (z k l : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q v (fun l => (z i l : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * v k = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m),
      ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0) :
    let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal q
    let t_tail : Fin r → ℝ := fun l => wNormSq q (bStar ⟨m + l.1, by omega⟩)
    0 < (A * Q * Aᵀ).det ∧
      1 ≤ (A * Q * Aᵀ).det * ∏ l : Fin r, t_tail l ∧
      ∃ B : Matrix (Fin r) (Fin r) ℤ, B.det ≠ 0 ∧
        (A * Q * Aᵀ).det * (∏ l : Fin r, t_tail l) = (B.det : ℝ) ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hmr' : m + r = d := by omega
  exact dual_gram_mul_tail_prod_eq_aux hmr' q hq v z hdet bStar horth hgs h hh_li hh_v hh_z

/-- Direct corollary of `dual_gram_mul_tail_prod_eq` yielding `1 ≤ (A * Q * Aᵀ).det * ∏ l, t_tail l`. -/
theorem one_le_dual_gram_mul_tail_prod {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin n → ℝ) (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis v (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k → wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff q v (fun l => (z k l : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q v (fun l => (z i l : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * v k = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m),
      ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0) :
    1 ≤ ((Matrix.of fun a k => (h a k : ℝ)) * Matrix.diagonal q *
        (Matrix.of fun a k => (h a k : ℝ))ᵀ).det *
      ∏ l : Fin r, wNormSq q (bStar ⟨m + l.1, by omega⟩) :=
  (dual_gram_mul_tail_prod_eq hn hmr q hq v z hdet bStar horth hgs h hh_li hh_v hh_z).2.1

/-- **SectionBound Bridge (`sectionBoundHolds_of_projected_covol`):**
Connects `projected_covol_sq_eq` + KZ basis vectors `t_i = wNormSq q (bStar i)` (`3 * t_i ≤ 4 * t_{i+1}`)
+ `Staged.sectionBoundHolds_of_section_bound_R2` to `Staged.SectionBoundHolds v r m X tSum`,
isolating the `twoR_sq * detAQA ≤ (X : ℝ)` hypothesis and normalized covolume bound. -/
theorem sectionBoundHolds_of_projected_covol {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (tSum : Fin m → ℝ)
    (htSum : ∀ j : Fin m,
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    {X : ℚ} {twoR_sq detAQA : ℝ}
    (hX_pos : 0 < (X : ℝ)) (htwoR : 0 ≤ twoR_sq) (hdetAQA : 0 ≤ detAQA)
    (hX_le : twoR_sq * detAQA ≤ (X : ℝ))
    (hbound :
      let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
      let q : Fin n → ℝ := fun k => speedWeight (u k)
      4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * detAQA *
          ((∏ k : Fin n, q k) * (∑ k : Fin n, u k ^ 2 / q k) *
            ∏ l : Fin r, wNormSq q (bStar ⟨m + l.1, by omega⟩))) :
    Staged.SectionBoundHolds v r m X tSum := by
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  set u : Fin n → ℝ := fun k => (v k : ℝ) / M
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv k)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k))⟩
  set q : Fin n → ℝ := fun k => speedWeight (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeight_pos (hu k).1 (hu k).2
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hcov_id := projected_covol_sq_eq_bordered hn q hq vR z hdet bStar horth hgs
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q hq vR z hdet bStar horth hgs
  let t : Fin m → ℝ := fun i => wNormSq q (bStar ⟨i.1, by omega⟩)
  let t_tail : Fin r → ℝ := fun l => wNormSq q (bStar ⟨m + l.1, by omega⟩)
  have ht_pos : ∀ i : Fin m, 0 < t i := fun i => hb_pos ⟨i.1, by omega⟩
  have hprod_split :
      (∏ i : Fin (n - 1), wNormSq q (bStar i)) = (∏ i : Fin m, t i) * (∏ l : Fin r, t_tail l) := by
    have h1 : (∏ i : Fin (n - 1), wNormSq q (bStar i)) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.1 < m), wNormSq q (bStar i)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => ¬ i.1 < m), wNormSq q (bStar i)) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin (n - 1) => i.1 < m) (fun i => wNormSq q (bStar i))).symm
    rw [h1]
    congr 1
    · symm
      refine Finset.prod_bij (fun i _ => (⟨i.1, by omega⟩ : Fin (n - 1)))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    · symm
      refine Finset.prod_bij (fun l _ => (⟨m + l.1, by omega⟩ : Fin (n - 1)))
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a _ b _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun _ _ => rfl)
  have hw_vR_eq : wNormSq q vR = M ^ 2 * ∑ k : Fin n, u k ^ 2 / q k := by
    unfold wNormSq wInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [u, vR]
    field_simp [hM_pos.ne']
  have hv_prod_eq : (∏ k : Fin n, (v k : ℝ)) = M ^ n * ∏ k : Fin n, u k := by
    have hMpow : M ^ n = ∏ _k : Fin n, M := by simp
    rw [hMpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp only [u]
    field_simp [hM_pos.ne']
  have hu_prod_pos : 0 < ∏ k : Fin n, u k := Finset.prod_pos fun k _ => (hu k).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hv_rpow_eq :
      (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) =
        M ^ 2 * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ)) := by
    rw [hv_prod_eq, Real.mul_rpow (pow_nonneg hM_pos.le n) hu_prod_pos.le]
    congr 1
    rw [← Real.rpow_natCast M n, ← Real.rpow_mul hM_pos.le]
    have hexp : (n : ℝ) * ((2 : ℝ) / (n : ℝ)) = (2 : ℝ) := by field_simp [hn_pos.ne']
    rw [hexp]
    norm_num
  have hcov_id' :
      (∏ i : Fin m, t i) * ((∏ l : Fin r, t_tail l) * (∏ k : Fin n, q k) *
        (M ^ 2 * ∑ k : Fin n, u k ^ 2 / q k)) = 1 := by
    rw [hprod_split, hw_vR_eq] at hcov_id
    linarith [hcov_id]
  have hden_pos : 0 < 4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i :=
    mul_pos (mul_pos (by norm_num) (pow_pos hn_pos 2)) (Finset.prod_pos fun i _ => ht_pos i)
  have hcovol :
      (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * detAQA / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i) := by
    rw [le_div_iff₀ hden_pos, hv_rpow_eq]
    have hmul_M2 :
        (M ^ 2 * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ))) * (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i) =
          (4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ))) *
            (M ^ 2 * ∏ i : Fin m, t i) := by
      ring
    have hbound_M2 := mul_le_mul_of_nonneg_right hbound (mul_nonneg (sq_nonneg M)
      (Finset.prod_nonneg (s := (Finset.univ : Finset (Fin m))) fun i _ => (ht_pos i).le))
    have hrhs_eq :
        (twoR_sq * detAQA *
          ((∏ k : Fin n, q k) * (∑ k : Fin n, u k ^ 2 / q k) * ∏ l : Fin r, t_tail l)) *
          (M ^ 2 * ∏ i : Fin m, t i) =
          twoR_sq * detAQA := by
      calc (twoR_sq * detAQA *
            ((∏ k : Fin n, q k) * (∑ k : Fin n, u k ^ 2 / q k) * ∏ l : Fin r, t_tail l)) *
            (M ^ 2 * ∏ i : Fin m, t i)
          = twoR_sq * detAQA *
              ((∏ i : Fin m, t i) * ((∏ l : Fin r, t_tail l) * (∏ k : Fin n, q k) *
                (M ^ 2 * ∑ k : Fin n, u k ^ 2 / q k))) := by ring
        _ = twoR_sq * detAQA * 1 := by rw [hcov_id']
        _ = twoR_sq * detAQA := mul_one _
    rw [hmul_M2]
    exact hbound_M2.trans_eq hrhs_eq
  exact Staged.sectionBoundHolds_of_section_bound_R2 hn hmr v hv t ht_pos ht_kz tSum htSum
    hX_pos htwoR hdetAQA hX_le hcovol

/-- **Dual-Lattice Instantiation (`sectionBoundHolds_of_dual_lattice`):**
Combines `sectionBoundHolds_of_projected_covol` with `one_le_dual_gram_mul_tail_prod` for any
`r` linearly independent integer relations `h : Fin r → (Fin n → ℤ)` orthogonal to `v` and
`z₀, …, z_{m-1}` with `(A * Q * Aᵀ).det ≤ detAQA`. -/
theorem sectionBoundHolds_of_dual_lattice {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (tSum : Fin m → ℝ)
    (htSum : ∀ j : Fin m,
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {X : ℚ} {twoR_sq detAQA : ℝ}
    (hX_pos : 0 < (X : ℝ)) (htwoR : 0 ≤ twoR_sq) (hdetAQA : 0 ≤ detAQA)
    (hX_le : twoR_sq * detAQA ≤ (X : ℝ))
    (htwoR_bound :
      let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
      let q : Fin n → ℝ := fun k => speedWeight (u k)
      4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * ((∏ k : Fin n, q k) * (∑ k : Fin n, u k ^ 2 / q k)))
    (hdet_bound :
      let q : Fin n → ℝ := fun k => speedWeight ((v k : ℝ) / (v k₀ : ℝ))
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Matrix.diagonal q * Aᵀ).det ≤ detAQA) :
    Staged.SectionBoundHolds v r m X tSum := by
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  set u : Fin n → ℝ := fun k => (v k : ℝ) / M
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv k)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k))⟩
  set q : Fin n → ℝ := fun k => speedWeight (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeight_pos (hu k).1 (hu k).2
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hh_vR : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * vR k = 0 := fun a => by
    have hZ : ((∑ k : Fin n, h a k * (v k : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_v a
    simpa [vR, Int.cast_sum, Int.cast_mul] using hZ
  have htail := one_le_dual_gram_mul_tail_prod hn hmr q hq vR z hdet bStar horth hgs h
    hh_li hh_vR hh_z
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q hq vR z hdet bStar horth hgs
  let t_tail : Fin r → ℝ := fun l => wNormSq q (bStar ⟨m + l.1, by omega⟩)
  have htail_pos : 0 < ∏ l : Fin r, t_tail l :=
    Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩
  have hdet_tail : 1 ≤ detAQA * ∏ l : Fin r, t_tail l :=
    htail.trans (mul_le_mul_of_nonneg_right hdet_bound htail_pos.le)
  have hq_sum_pos : 0 < (∏ k : Fin n, q k) * (∑ k : Fin n, u k ^ 2 / q k) := by
    refine mul_pos (Finset.prod_pos fun k _ => hq k) ?_
    exact Finset.sum_pos (fun k _ => div_pos (sq_pos_of_pos (hu k).1) (hq k))
      ⟨k₀, Finset.mem_univ k₀⟩
  refine sectionBoundHolds_of_projected_covol hn hmr v hv k₀ hmax z hdet bStar horth hgs
    ht_kz tSum htSum hX_pos htwoR hdetAQA hX_le ?_
  calc 4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ))
      ≤ twoR_sq * ((∏ k : Fin n, q k) * (∑ k : Fin n, u k ^ 2 / q k)) := htwoR_bound
    _ ≤ twoR_sq * ((∏ k : Fin n, q k) * (∑ k : Fin n, u k ^ 2 / q k)) *
          (detAQA * ∏ l : Fin r, t_tail l) :=
        le_mul_of_one_le_right (mul_nonneg htwoR hq_sum_pos.le) hdet_tail
    _ = twoR_sq * detAQA * ((∏ k : Fin n, q k) * (∑ k : Fin n, u k ^ 2 / q k) *
          ∏ l : Fin r, t_tail l) := by ring

/-- **`r = 0` Specialization (`sectionBoundHolds_of_projected_covol_r0`):**
Direct bridge when `r = 0` (`m = n - 1`, `detAQA = 1`) requiring no dual relation lattice. -/
theorem sectionBoundHolds_of_projected_covol_r0 {n : ℕ} (hn : 0 < n)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
      3 * wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (tSum : Fin (n - 1) → ℝ)
    (htSum : ∀ j : Fin (n - 1),
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i))
    {X : ℚ} {twoR_sq : ℝ}
    (hX_pos : 0 < (X : ℝ)) (htwoR : 0 ≤ twoR_sq) (hX_le : twoR_sq ≤ (X : ℝ))
    (htwoR_bound :
      let u : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
      let q : Fin n → ℝ := fun k => speedWeight (u k)
      4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * ((∏ k : Fin n, q k) * (∑ k : Fin n, u k ^ 2 / q k))) :
    Staged.SectionBoundHolds v 0 (n - 1) X tSum := by
  refine sectionBoundHolds_of_projected_covol hn (by omega) v hv k₀ hmax z hdet bStar horth hgs
    ht_kz tSum htSum (twoR_sq := twoR_sq) (detAQA := 1) hX_pos htwoR zero_le_one
    (by linarith) ?_
  simpa using htwoR_bound

/-- **Schur-Shape + Cell-Gram Instantiation (`sectionBoundHolds_of_dual_lattice_schur`):**
Connects `projected_covol_sq_eq`, `one_le_dual_gram_mul_tail_prod`, `det_gram_schur_bound`, and
`Staged.sectionBoundHolds_of_section_bound_R2` to `Staged.SectionBoundHolds v r m X tSum`,
explicitly factoring `twoR_sq` via the Schur shape factor `H_{0,r}` (`4 * n² / H_schur ≤ twoR_sq`)
and `detAQA` via the cell Gram determinant bound `det (A * Aᵀ) ≤ D_cell`. -/
theorem sectionBoundHolds_of_dual_lattice_schur {n r m : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (tSum : Fin m → ℝ)
    (htSum : ∀ j : Fin m,
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {X : ℚ} {H_schur D_cell twoR_sq : ℝ}
    (hX_pos : 0 < (X : ℝ)) (hH_pos : 0 < H_schur) (hD_nn : 0 ≤ D_cell)
    (htwoR_le : 4 * (n : ℝ) ^ 2 / H_schur ≤ twoR_sq)
    (hX_le : twoR_sq * D_cell ≤ (X : ℝ))
    (hH_schur : ∀ u' : Fin n → ℝ, u' ⟨0, hn⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) → Antitone u' →
      H_schur * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (∑ i : Fin n, u' i ^ 2) * ∏ j : Fin m, speedWeight (u' ⟨r + 1 + j.1, by omega⟩))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    Staged.SectionBoundHolds v r m X tSum := by
  classical
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => -(v i : ℤ))
  have hσ_anti : ∀ i j : Fin n, i ≤ j → v (σ j) ≤ v (σ i) := by
    intro i j hij
    have hm := Tuple.monotone_sort (fun k : Fin n => -(v k : ℤ)) hij
    dsimp [σ] at hm ⊢
    omega
  let i0 : Fin n := ⟨0, hn⟩
  have hv_max_eq : v (σ i0) = v k₀ := by
    apply le_antisymm (hmax (σ i0))
    have h1 := hσ_anti i0 (σ.symm k₀) (Fin.mk_le_mk.mpr (Nat.zero_le _))
    simpa using h1
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  let u_orig : Fin n → ℝ := fun k => (v k : ℝ) / M
  let q_orig : Fin n → ℝ := fun k => speedWeight (u_orig k)
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => speedWeight (u i)
  have hq_eq : ∀ i, q_orig (σ i) = q i := fun _ => rfl
  have hu0 : u i0 = 1 := by
    dsimp only [u, u_orig]
    rw [hv_max_eq]
    exact div_self hM_pos.ne'
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (σ i)))⟩
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeight_pos (hu_bounds i).1 (hu_bounds i).2
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => by
    have h1 := hq_pos (σ.symm k)
    rw [← hq_eq (σ.symm k), Equiv.apply_symm_apply] at h1
    exact h1
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij => by
    dsimp [q]; unfold speedWeight
    have := hu_anti hij
    nlinarith [(hu_bounds i).1, (hu_bounds i).2, (hu_bounds j).1, (hu_bounds j).2]
  let A_orig : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
  let Hperm : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a (σ i) : ℝ)
  have hHperm_li : LinearIndependent ℝ (fun a i => Hperm a i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    apply Fintype.linearIndependent_iff.mp hh_li g _ a
    funext j
    have h1 := congrFun hg (σ.symm j)
    simpa [Hperm, Finset.sum_apply, Pi.smul_apply] using h1
  have hHperm_u : ∀ a : Fin r, ∑ i : Fin n, Hperm a i * u i = 0 := by
    intro a
    have ho : ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := by exact_mod_cast hh_v a
    have hsum : ∑ i : Fin n, Hperm a i * u i = (∑ k : Fin n, (h a k : ℝ) * (v k : ℝ)) / M := by
      rw [div_eq_mul_inv, Finset.sum_mul,
        ← Equiv.sum_comp σ (fun k => (h a k : ℝ) * (v k : ℝ) * M⁻¹)]
      refine Finset.sum_congr rfl fun i _ => by dsimp [Hperm, u, u_orig]; ring
    rw [hsum, ho, zero_div]
  have hHperm_det : (Hperm * Hpermᵀ).det = (A_orig * A_origᵀ).det := by
    congr 1; ext a b
    simp only [Hperm, A_orig, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact Equiv.sum_comp σ (fun k => (h a k : ℝ) * (h b k : ℝ))
  have hHperm_Qdet : ((Hperm * Matrix.diagonal q) * Hpermᵀ).det =
      ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det := by
    congr 1; ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∀ i : Fin n, (Hperm * Matrix.diagonal q) a i * Hpermᵀ i b =
        (h a (σ i) : ℝ) * q_orig (σ i) * (h b (σ i) : ℝ) := fun i => by
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    have hR : ∀ k : Fin n, (A_orig * Matrix.diagonal q_orig) a k * A_origᵀ k b =
        (h a k : ℝ) * q_orig k * (h b k : ℝ) := fun k => by
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    simp_rw [hL, hR]
    exact Equiv.sum_comp σ (fun k => (h a k : ℝ) * q_orig k * (h b k : ℝ))
  let Qmax : ℝ := ∏ i : Fin (r + 1), q ⟨i.1, by omega⟩
  have hQmax : ∀ I : Finset (Fin n), I.card = r + 1 → (∏ j ∈ I, q j) ≤ Qmax := by
    intro I hIcard
    let emb := I.orderEmbOfFin hIcard
    have hprod_I : (∏ j ∈ I, q j) = ∏ a : Fin (r + 1), q (emb a) := by
      rw [← Finset.prod_attach I]
      refine Finset.prod_bij (fun (x : {y // y ∈ I}) _ => (I.orderIsoOfFin hIcard).symm x)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => (I.orderIsoOfFin hIcard).symm.injective h)
        (fun a _ => ⟨I.orderIsoOfFin hIcard a, Finset.mem_univ _, by simp⟩)
        (fun x _ => by
          have : emb ((I.orderIsoOfFin hIcard).symm x) = x.1 := by
            change ((I.orderIsoOfFin hIcard) ((I.orderIsoOfFin hIcard).symm x)).1 = x.1
            simp
          rw [this])
    rw [hprod_I]
    dsimp only [Qmax]
    gcongr with a _
    · exact fun _ _ => (hq_pos _).le
    have ha_le : (⟨a.1, by omega⟩ : Fin n) ≤ emb a := by
      have hmono : ∀ k : ℕ, ∀ hk : k < r + 1, k ≤ (emb ⟨k, hk⟩).1 := by
        intro k
        induction k with
        | zero => intro _; omega
        | succ k' ih =>
          intro hk
          have hlt := emb.strictMono (show (⟨k', by omega⟩ : Fin (r + 1)) < ⟨k' + 1, hk⟩ by
            exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self k'))
          have hprev := ih (by omega)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)
      exact hmono a.1 a.2
    exact hq_anti _ _ ha_le
  have hSchur := det_gram_schur_bound hn Hperm hHperm_li u (fun i => (hu_bounds i).1)
    hHperm_u q hq_pos Qmax hQmax
  have hq_prod_split : (∏ i : Fin n, q i) =
      Qmax * ∏ j : Fin m, q ⟨r + 1 + j.1, by omega⟩ := by
    have hsplit : ∀ (k : ℕ) (hk : k ≤ n),
        (∏ i : Fin k, q ⟨i.1, by omega⟩) =
        (∏ i : Fin (min k (r + 1)), q ⟨i.1, by omega⟩) *
        (∏ j : Fin (k - min k (r + 1)), q ⟨r + 1 + j.1, by omega⟩) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k' ih =>
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have hcast : ∀ (a b : ℕ) (hab : a = b) (g : Fin a → ℝ) (g' : Fin b → ℝ),
            (∀ x : Fin a, g x = g' ⟨x.1, by omega⟩) → (∏ x, g x) = ∏ y, g' y := by
          intro a b hab; subst hab; intro g g' hg; exact Finset.prod_congr rfl fun x _ => hg x
        by_cases hkr : k' < r + 1
        · have heq1 : (∏ i : Fin (min (k' + 1) (r + 1)), q ⟨i.1, by omega⟩) =
              (∏ i : Fin (min k' (r + 1)), q ⟨i.1, by omega⟩) * q ⟨k', by omega⟩ := by
            rw [hcast _ (min k' (r + 1) + 1) (by omega) _ (fun i => q ⟨i.1, by omega⟩) (fun _ => rfl)]
            rw [Fin.prod_univ_castSucc]; congr 1; congr 1; ext; dsimp; omega
          have hz1 : (∏ j : Fin (k' + 1 - min (k' + 1) (r + 1)), q ⟨r + 1 + j.1, by omega⟩) = 1 := by
            rw [Finset.prod_eq_one]; intro j _; have := j.2; omega
          have hz0 : (∏ j : Fin (k' - min k' (r + 1)), q ⟨r + 1 + j.1, by omega⟩) = 1 := by
            rw [Finset.prod_eq_one]; intro j _; have := j.2; omega
          rw [heq1, hz1, hz0]; ring
        · have heq1 : (∏ i : Fin (min (k' + 1) (r + 1)), q ⟨i.1, by omega⟩) =
              (∏ i : Fin (min k' (r + 1)), q ⟨i.1, by omega⟩) :=
            hcast _ _ (by omega) _ _ (fun _ => rfl)
          have heq2 : (∏ j : Fin (k' + 1 - min (k' + 1) (r + 1)), q ⟨r + 1 + j.1, by omega⟩) =
              (∏ j : Fin (k' - min k' (r + 1)), q ⟨r + 1 + j.1, by omega⟩) * q ⟨k', by omega⟩ := by
            rw [hcast _ ((k' - min k' (r + 1)) + 1) (by omega) _
              (fun j => q ⟨r + 1 + j.1, by omega⟩) (fun _ => rfl)]
            rw [Fin.prod_univ_castSucc]; congr 1; congr 1; ext; dsimp; omega
          rw [heq1, heq2]; ring
    have hall := hsplit n le_rfl
    have hcast : ∀ (a b : ℕ) (hab : a = b) (g : Fin a → ℝ) (g' : Fin b → ℝ),
        (∀ x : Fin a, g x = g' ⟨x.1, by omega⟩) → (∏ x, g x) = ∏ y, g' y := by
      intro a b hab; subst hab; intro g g' hg; exact Finset.prod_congr rfl fun x _ => hg x
    rw [hall]
    congr 1
    · exact hcast _ _ (Nat.min_eq_right (by omega)) _ _ (fun _ => rfl)
    · exact hcast _ _ (by rw [Nat.min_eq_right (by omega)]; omega) _ _ (fun _ => rfl)
  have hh_vR : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := fun a => by
    have hZ : ((∑ k : Fin n, h a k * (v k : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_v a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have htail := one_le_dual_gram_mul_tail_prod hn hmr q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs h hh_li hh_vR hh_z
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q_orig (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q_orig hq_orig_pos (fun k => (v k : ℝ))
      z hdet bStar horth hgs
  let t_tail : Fin r → ℝ := fun l => wNormSq q_orig (bStar ⟨m + l.1, by omega⟩)
  have htail_pos : 0 < ∏ l : Fin r, t_tail l :=
    Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩
  let S2 : ℝ := ∑ i : Fin n, u i ^ 2
  let E2 : ℝ := ∑ i : Fin n, u i ^ 2 / q i
  have hS2_pos : 0 < S2 :=
    Finset.sum_pos (fun i _ => sq_pos_of_pos (hu_bounds i).1) ⟨i0, Finset.mem_univ i0⟩
  have hE2_pos : 0 < E2 :=
    Finset.sum_pos (fun i _ => div_pos (sq_pos_of_pos (hu_bounds i).1) (hq_pos i))
      ⟨i0, Finset.mem_univ i0⟩
  have hQmax_pos : 0 < Qmax := Finset.prod_pos fun i _ => hq_pos _
  have hEQ_pos : 0 < E2 * Qmax := mul_pos hE2_pos hQmax_pos
  have hu_perm_prod : (∏ i : Fin n, u i) = ∏ k : Fin n, u_orig k := Equiv.prod_comp σ u_orig
  have hq_perm_prod : (∏ i : Fin n, q i) = ∏ k : Fin n, q_orig k := Equiv.prod_comp σ q_orig
  have hE2_eq : E2 = ∑ k : Fin n, u_orig k ^ 2 / q_orig k :=
    Equiv.sum_comp σ (fun k => u_orig k ^ 2 / q_orig k)
  have hH_cert := hH_schur u hu0 hu_bounds hu_anti
  have h1 :
      H_schur * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) * (E2 * Qmax) ≤
        S2 * (∏ k : Fin n, q_orig k) * E2 := by
    rw [← hu_perm_prod, ← hq_perm_prod, hq_prod_split]
    have hmul := mul_le_mul_of_nonneg_right hH_cert hEQ_pos.le
    calc H_schur * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ)) * (E2 * Qmax)
        ≤ (S2 * ∏ j : Fin m, q ⟨r + 1 + j.1, by omega⟩) * (E2 * Qmax) := hmul
      _ = S2 * (Qmax * ∏ j : Fin m, q ⟨r + 1 + j.1, by omega⟩) * E2 := by ring
  have hAQA_eq : ((Hperm * Matrix.diagonal q) * Hpermᵀ).det =
      (A_orig * Matrix.diagonal q_orig * A_origᵀ).det := by
    rw [hHperm_Qdet]
  have hq_orig_prod_nn : 0 ≤ ∏ k : Fin n, q_orig k :=
    Finset.prod_nonneg fun k _ => (hq_orig_pos k).le
  have h2 :
      S2 * (∏ k : Fin n, q_orig k) * E2 ≤
        (E2 * Qmax) * (D_cell * (∏ k : Fin n, q_orig k) * E2 * (∏ l : Fin r, t_tail l)) := by
    have hS2_prod :
        S2 * (∏ k : Fin n, q_orig k) * E2 ≤
          (S2 * ((A_orig * Matrix.diagonal q_orig * A_origᵀ).det * ∏ l : Fin r, t_tail l)) *
            ((∏ k : Fin n, q_orig k) * E2) := by
      have hfac := mul_le_mul_of_nonneg_left htail
        (mul_nonneg hS2_pos.le (mul_nonneg hq_orig_prod_nn hE2_pos.le))
      linarith
    have hSchur' :
        (A_orig * Matrix.diagonal q_orig * A_origᵀ).det * S2 ≤ E2 * Qmax * D_cell := by
      rw [← hAQA_eq]
      have h3 := mul_le_mul_of_nonneg_left hdetH_le (mul_nonneg hE2_pos.le hQmax_pos.le)
      rw [← hHperm_det] at h3
      exact hSchur.trans h3
    have hmul_rhs := mul_le_mul_of_nonneg_right hSchur'
      (mul_nonneg htail_pos.le (mul_nonneg hq_orig_prod_nn hE2_pos.le))
    calc S2 * (∏ k : Fin n, q_orig k) * E2
        ≤ (S2 * ((A_orig * Matrix.diagonal q_orig * A_origᵀ).det * ∏ l : Fin r, t_tail l)) *
            ((∏ k : Fin n, q_orig k) * E2) := hS2_prod
      _ = ((A_orig * Matrix.diagonal q_orig * A_origᵀ).det * S2) *
            ((∏ l : Fin r, t_tail l) * ((∏ k : Fin n, q_orig k) * E2)) := by ring
      _ ≤ (E2 * Qmax * D_cell) *
            ((∏ l : Fin r, t_tail l) * ((∏ k : Fin n, q_orig k) * E2)) := hmul_rhs
      _ = (E2 * Qmax) * (D_cell * (∏ k : Fin n, q_orig k) * E2 * (∏ l : Fin r, t_tail l)) := by
          ring
  have hcomb :
      (E2 * Qmax) * (H_schur * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) ≤
        (E2 * Qmax) * (D_cell * (∏ k : Fin n, q_orig k) * E2 * (∏ l : Fin r, t_tail l)) := by
    calc (E2 * Qmax) * (H_schur * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)))
        = H_schur * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) * (E2 * Qmax) := by ring
      _ ≤ S2 * (∏ k : Fin n, q_orig k) * E2 := h1
      _ ≤ (E2 * Qmax) * (D_cell * (∏ k : Fin n, q_orig k) * E2 * (∏ l : Fin r, t_tail l)) := h2
  have hred := le_of_mul_le_mul_left hcomb hEQ_pos
  have htwoR_nn : 0 ≤ twoR_sq :=
    le_trans (div_nonneg (by positivity) hH_pos.le) htwoR_le
  have hdiv_le :
      4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (4 * (n : ℝ) ^ 2 / H_schur) *
          (D_cell * ((∏ k : Fin n, q_orig k) * E2 * ∏ l : Fin r, t_tail l)) := by
    have hmul := mul_le_mul_of_nonneg_left hred
      (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2) hH_pos.le)
    have hlhs_eq :
        (4 * (n : ℝ) ^ 2 / H_schur) * (H_schur * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) =
          4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by
      field_simp [hH_pos.ne']
    have hrhs_eq :
        (4 * (n : ℝ) ^ 2 / H_schur) * (D_cell * (∏ k : Fin n, q_orig k) * E2 * ∏ l : Fin r, t_tail l) =
          (4 * (n : ℝ) ^ 2 / H_schur) *
            (D_cell * ((∏ k : Fin n, q_orig k) * E2 * ∏ l : Fin r, t_tail l)) := by
      ring
    linarith [hmul, hlhs_eq, hrhs_eq]
  have hrhs_nonneg :
      0 ≤ D_cell * ((∏ k : Fin n, q_orig k) * E2 * ∏ l : Fin r, t_tail l) :=
    mul_nonneg hD_nn
      (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ => (hq_orig_pos k).le) hE2_pos.le)
        htail_pos.le)
  have hfinal_bound :
      4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        twoR_sq * D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    rw [← hE2_eq]
    calc 4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))
        ≤ (4 * (n : ℝ) ^ 2 / H_schur) *
            (D_cell * ((∏ k : Fin n, q_orig k) * E2 * ∏ l : Fin r, t_tail l)) := hdiv_le
      _ ≤ twoR_sq * (D_cell * ((∏ k : Fin n, q_orig k) * E2 * ∏ l : Fin r, t_tail l)) :=
          mul_le_mul_of_nonneg_right htwoR_le hrhs_nonneg
      _ = twoR_sq * D_cell * ((∏ k : Fin n, q_orig k) * E2 * ∏ l : Fin r, t_tail l) := by ring
  exact sectionBoundHolds_of_projected_covol hn hmr v hv k₀ hmax z hdet bStar horth hgs
    ht_kz tSum htSum hX_pos htwoR_nn hD_nn hX_le hfinal_bound

end SectionBoundBridge

/-! ## §4  H₀-Free `W`-Cancelled AM-GM Bridge to `Staged.U_bound` -/

section H0FreeUBoundBridge

open WeightedRounding

private theorem prod_le_avg_pow_fg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ s.card := by
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  let w : ι → ℝ := fun _ => (s.card : ℝ)⁻¹
  have hw : ∀ i ∈ s, 0 ≤ w i := fun _ _ => inv_nonneg.mpr hs_pos.le
  have hw' : ∑ i ∈ s, w i = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hs_pos.ne']
  have ham := Real.geom_mean_le_arith_mean_weighted s w f hw hw' hf
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _) ham s.card
  have hlhs : (∏ i ∈ s, f i ^ w i) ^ s.card = ∏ i ∈ s, f i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i hi)]
    simp [w, inv_mul_cancel₀ hs_pos.ne']
  have hrhs : ∑ i ∈ s, w i * f i = (∑ i ∈ s, f i) / (s.card : ℝ) := by
    simp [w, ← Finset.mul_sum, div_eq_inv_mul]
  rw [hlhs, hrhs] at hpow
  exact hpow

/-- **`W`-Cancelled AM-GM Inequality (`prod_u_sq_div_q_W_le_amgm`):**
For positive normalized speeds `u : Fin n → ℝ` (`0 < u i ≤ 1`, `u k₀ = 1`), metric weights
`q i = speedWeight (u i)`, energy `W = ∑ i, u i ^ 2 / q i`, parallel class `C` (`|C| = k`,
`0 < k < n`, `e = n - k`), and `Staged.classWeightShare u C ≤ ρ_hi < 1`, the energy `W` cancels
identically between numerator AM-GM and dual covolume:
`(∏ i, (u i) ^ 2) / ((∏ i, q i) ^ n * W ^ n) ≤ (1 / (2 ^ (n - 1) * (e : ℝ) ^ n)) *
  (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k`. -/
theorem prod_u_sq_div_q_W_le_amgm {n k : ℕ} (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (k₀ : Fin n) (hk₀ : u k₀ = 1) (C : Finset (Fin n)) (hk_eq : C.card = k)
    (hk : 0 < k) (hkn : k < n) {ρ_hi : ℝ}
    (hρ_le : Staged.classWeightShare u C ≤ ρ_hi) (hρ_lt : ρ_hi < 1) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let W : ℝ := ∑ i : Fin n, (u i) ^ 2 / q i
    let e : ℕ := n - k
    (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      (1 / ((2 : ℝ) ^ (n - 1) * (e : ℝ) ^ n)) *
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
  intro q W e
  have hC_pos : 0 < C.card := hk_eq ▸ hk
  rcases Finset.card_pos.mp hC_pos with ⟨iC, hiC⟩
  have hCc_card : Cᶜ.card = e := by
    rw [Finset.card_compl, Fintype.card_fin, hk_eq]
  have hCc_pos : 0 < Cᶜ.card := by rw [hCc_card]; dsimp [e]; omega
  rcases Finset.card_pos.mp hCc_pos with ⟨iCc, hiCc⟩
  have hρC_bounds : 0 < Staged.classWeightShare u C ∧ Staged.classWeightShare u C < 1 :=
    Staged.classWeightShare_bounds u hu C ⟨iC, hiC⟩ ⟨iCc, hiCc⟩
  set ρ_C : ℝ := Staged.classWeightShare u C
  have hq_ge1 : ∀ i : Fin n, 1 ≤ q i := fun i => one_le_speedWeight (hu i).1.le (hu i).2
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
  have hqk0 : q k₀ = 2 := by
    change speedWeight (u k₀) = 2
    rw [hk₀]
    unfold speedWeight
    norm_num
  have hq_prod_ge2 : (2 : ℝ) ≤ ∏ i : Fin n, q i := by
    rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ k₀), hqk0]
    have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase k₀, q i :=
      Finset.prod_induction q (fun x => 1 ≤ x)
        (fun a b ha hb => by nlinarith) le_rfl (fun i _ => hq_ge1 i)
    linarith
  have hq_prod_pow_ge : (2 : ℝ) ^ (n - 1) ≤ (∏ i : Fin n, q i) ^ (n - 1) :=
    pow_le_pow_left₀ (by norm_num) hq_prod_ge2 (n - 1)
  have hq_prod_pos : 0 < ∏ i : Fin n, q i := Finset.prod_pos fun i _ => hq_pos i
  let w : Fin n → ℝ := fun i => (u i) ^ 2 / q i
  have hw_pos : ∀ i : Fin n, 0 < w i := fun i => div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)
  have hW_eq : W = ∑ i : Fin n, w i := rfl
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => hw_pos i) ⟨k₀, Finset.mem_univ k₀⟩
  have hX_eq : ∑ i ∈ C, w i = ρ_C * W := by
    change ∑ i ∈ C, (u i) ^ 2 / Staged.speedWeight (u i) =
      Staged.classWeightShare u C * W
    unfold Staged.classWeightShare
    have hW_ne : W ≠ 0 := hW_pos.ne'
    change (∑ i ∈ C, (u i) ^ 2 / q i) =
      ((∑ i ∈ C, (u i) ^ 2 / q i) / W) * W
    rw [div_mul_cancel₀ _ hW_ne]
  have hY_eq : ∑ i ∈ Cᶜ, w i = (1 - ρ_C) * W := by
    have htot := (Finset.sum_compl_add_sum C w).symm
    have h1 : W = ∑ i ∈ Cᶜ, w i + ρ_C * W := by rw [← hX_eq]; exact htot
    linarith
  have ham_C : ∏ i ∈ C, w i ≤ (ρ_C * W / (k : ℝ)) ^ k := by
    have h1 := prod_le_avg_pow_fg C ⟨iC, hiC⟩ w (fun i _ => (hw_pos i).le)
    rw [hk_eq, hX_eq] at h1
    exact h1
  have ham_Cc : ∏ i ∈ Cᶜ, w i ≤ ((1 - ρ_C) * W / (e : ℝ)) ^ e := by
    have h1 := prod_le_avg_pow_fg Cᶜ ⟨iCc, hiCc⟩ w (fun i _ => (hw_pos i).le)
    rw [hCc_card, hY_eq] at h1
    exact h1
  have hw_prod_split : (∏ i : Fin n, w i) = (∏ i ∈ Cᶜ, w i) * ∏ i ∈ C, w i :=
    (Finset.prod_compl_mul_prod C w).symm
  have hC_nn : 0 ≤ ∏ i ∈ C, w i := Finset.prod_nonneg fun i _ => (hw_pos i).le
  have hCc_ub_nn : 0 ≤ ((1 - ρ_C) * W / (e : ℝ)) ^ e := by
    have : 0 ≤ 1 - ρ_C := by linarith [hρC_bounds.2]
    positivity
  have hw_prod_le :
      ∏ i : Fin n, w i ≤ ((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k := by
    rw [hw_prod_split]
    exact mul_le_mul ham_Cc ham_C hC_nn hCc_ub_nn
  have hu_sq_eq : (∏ i : Fin n, (u i) ^ 2) = (∏ i : Fin n, q i) * ∏ i : Fin n, w i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [w]
    field_simp [(hq_pos i).ne']
  have hn1 : 1 ≤ n := by omega
  have hq_split : (∏ i : Fin n, q i) ^ n =
      (∏ i : Fin n, q i) * (∏ i : Fin n, q i) ^ (n - 1) := by
    calc (∏ i : Fin n, q i) ^ n
        = (∏ i : Fin n, q i) ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn1]
      _ = (∏ i : Fin n, q i) * (∏ i : Fin n, q i) ^ (n - 1) := by rw [pow_succ']
  have hlhs_rewrite :
      (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
        (∏ i : Fin n, w i) / ((∏ i : Fin n, q i) ^ (n - 1) * W ^ n) := by
    rw [hu_sq_eq, hq_split]
    have h1 : (∏ i : Fin n, q i) ≠ 0 := hq_prod_pos.ne'
    have h2 : (∏ i : Fin n, q i) ^ (n - 1) ≠ 0 := (pow_pos hq_prod_pos _).ne'
    have h3 : W ^ n ≠ 0 := (pow_pos hW_pos _).ne'
    field_simp [h1, h2, h3]
  have he_pos : (0 : ℝ) < (e : ℝ) := by dsimp [e]; exact Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1ρ_pos : 0 < 1 - ρ_C := sub_pos.mpr hρC_bounds.2
  have h1ρhi_pos : 0 < 1 - ρ_hi := sub_pos.mpr hρ_lt
  have he_pow_add : (e : ℝ) ^ n = (e : ℝ) ^ e * (e : ℝ) ^ k := by
    rw [← pow_add]; congr 1; dsimp [e]; omega
  have hW_pow_add : W ^ n = W ^ e * W ^ k := by
    rw [← pow_add]; congr 1; dsimp [e]; omega
  have hstep_frac :
      (((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k) /
          ((∏ i : Fin n, q i) ^ (n - 1) * W ^ n) =
        (1 / ((∏ i : Fin n, q i) ^ (n - 1) * (e : ℝ) ^ n)) *
          ((1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k) := by
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow, hW_pow_add, he_pow_add]
    field_simp [hq_prod_pos.ne', he_pos.ne', hk_pos.ne', hW_pos.ne']
  have h1ρ_pow_le1 : (1 - ρ_C) ^ e ≤ 1 := pow_le_one₀ h1ρ_pos.le (by linarith [hρC_bounds.1])
  have h1ρ_k_pos : 0 < (1 - ρ_C) ^ k := pow_pos h1ρ_pos k
  have h1ρ_k_le1 : (1 - ρ_C) ^ k ≤ 1 := pow_le_one₀ h1ρ_pos.le (by linarith [hρC_bounds.1])
  have hratio_mono : ρ_C / (1 - ρ_C) ≤ ρ_hi / (1 - ρ_hi) :=
    Staged.div_one_sub_mono hρC_bounds.1.le hρ_le hρ_lt
  have hρ_hi_pos : 0 < ρ_hi := hρC_bounds.1.trans_le hρ_le
  have hbase_le :
      (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) ≤ (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi)) := by
    rw [show (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) =
        ((e : ℝ) / (k : ℝ)) * (ρ_C / (1 - ρ_C)) by
        field_simp [hk_pos.ne', h1ρ_pos.ne'],
      show (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi)) =
        ((e : ℝ) / (k : ℝ)) * (ρ_hi / (1 - ρ_hi)) by
        field_simp [hk_pos.ne', h1ρhi_pos.ne']]
    exact mul_le_mul_of_nonneg_left hratio_mono (div_pos he_pos hk_pos).le
  have hbase_nn : 0 ≤ (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) :=
    div_nonneg (mul_nonneg he_pos.le hρC_bounds.1.le) (mul_nonneg hk_pos.le h1ρ_pos.le)
  have hbase_hi_nn : 0 ≤ (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi)) :=
    div_nonneg (mul_nonneg he_pos.le hρ_hi_pos.le) (mul_nonneg hk_pos.le h1ρhi_pos.le)
  have hterm0_nn : 0 ≤ ((e : ℝ) * ρ_C / (k : ℝ)) ^ k :=
    pow_nonneg (div_nonneg (mul_nonneg he_pos.le hρC_bounds.1.le) hk_pos.le) k
  have hk_term_le :
      ((1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k) ≤
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
    have h1 : (1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤
        1 * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_right h1ρ_pow_le1 hterm0_nn
    have h2 : ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤
        ((e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))) ^ k := by
      rw [show (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) =
          ((e : ℝ) * ρ_C / (k : ℝ)) / (1 - ρ_C) by
          field_simp [hk_pos.ne', h1ρ_pos.ne']]
      conv_rhs => rw [div_pow]
      exact (le_div_iff₀ h1ρ_k_pos).mpr
        (mul_le_of_le_one_right hterm0_nn h1ρ_k_le1)
    have h3 : ((e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))) ^ k ≤
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k :=
      pow_le_pow_left₀ hbase_nn hbase_le k
    linarith
  have hq_inv_le :
      (1 / ((∏ i : Fin n, q i) ^ (n - 1) * (e : ℝ) ^ n)) ≤
        (1 / ((2 : ℝ) ^ (n - 1) * (e : ℝ) ^ n)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact mul_le_mul_of_nonneg_right hq_prod_pow_ge (pow_nonneg he_pos.le n)
  have hprod_div_le :
      (∏ i : Fin n, w i) / ((∏ i : Fin n, q i) ^ (n - 1) * W ^ n) ≤
        (((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k) /
          ((∏ i : Fin n, q i) ^ (n - 1) * W ^ n) :=
    div_le_div_of_nonneg_right hw_prod_le (by positivity)
  rw [hlhs_rewrite]
  have hpow_hi_nn : 0 ≤ (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := pow_nonneg hbase_hi_nn k
  have hk_term_nn : 0 ≤ (1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k :=
    mul_nonneg (pow_nonneg h1ρ_pos.le e) hterm0_nn
  calc
    (∏ i : Fin n, w i) / ((∏ i : Fin n, q i) ^ (n - 1) * W ^ n)
        ≤ (((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k) /
            ((∏ i : Fin n, q i) ^ (n - 1) * W ^ n) := hprod_div_le
    _ = (1 / ((∏ i : Fin n, q i) ^ (n - 1) * (e : ℝ) ^ n)) *
          ((1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k) := hstep_frac
    _ ≤ (1 / ((2 : ℝ) ^ (n - 1) * (e : ℝ) ^ n)) *
          (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k :=
        mul_le_mul hq_inv_le hk_term_le hk_term_nn (by positivity)

/-- **Unconditional `H₀`-Free Projected-Covolume `U_bound` Bridge
(`log_prod_le_U_bound_of_projected_covol_amgm`):**
Given a unimodular KZ dual-projected basis `(z, bStar)` for primitive speeds `v`, pooled lower-bound
increments `(Fs, ds)` (`Staged.checkPool Fs ds = true`) giving `γ_prev := Staged.gammaFromPool n (n - 1) ds`,
and a parallel class `C` (`|C| = k`, `0 < k < n`) satisfying `Staged.lemma_X1_mass` at `d_div`,
proves unconditionally from `projected_covol_sq_eq_bordered` and `prod_u_sq_div_q_W_le_amgm` that:
`Real.log (speedProd v : ℝ) ≤ Staged.U_bound n k pref (Staged.flagK n : ℝ) th2 d_div`,
where `pref = 4 * n^2 / (γ_prev * 2^((n - 1) / n) * (n - k))` is strictly `H₀`-free and cancels the
energy denominator `W` identically. -/
theorem log_prod_le_U_bound_of_projected_covol_amgm {n k j : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hkn : k < n) (hj : 1 ≤ j)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun i m => (z i m : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i l : Fin (n - 1)⦄, i < l →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar l) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z l m : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (ht_kz : ∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
      3 * wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (Fs ds : Fin (n - 1) → ℚ)
    (hpool : Staged.checkPool Fs ds = true)
    (hsat : ∀ r : Fin (n - 1),
      (Fs r : ℝ) ≤ ∑ i ∈ Finset.Iic r,
        wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i))
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (t_sub : Fin j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
    {F η_sq d_div th2 : ℝ}
    (hF : 0 < F) (hη : 0 < η_sq) (hd : 0 < d_div)
    (hth2 : th2 = (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq)
    (hd_lt : d_div ^ 2 * th2 < 1)
    (hsum_sub : ∑ i : Fin j, t_sub i ≤ F)
    (hprod_sub : η_sq * (2 : ℝ) ^ (-(j : ℤ)) *
        Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / d_div ^ 2 ≤
      ∏ i : Fin j, t_sub i) :
    let γ_prev : ℝ := (Staged.gammaFromPool n (n - 1) ds : ℝ)
    let pref : ℝ := 4 * (n : ℝ) ^ 2 /
      (γ_prev * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) - (k : ℝ)))
    0 < pref ∧
      Real.log (speedProd v : ℝ) ≤ Staged.U_bound n k pref (Staged.flagK n : ℝ) th2 d_div := by
  intro γ_prev pref
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  set u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax i))⟩
  have hk₀ : u k₀ = 1 := div_self hM_pos.ne'
  set q : Fin n → ℝ := fun i => speedWeight (u i)
  have hq_pos : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
  set W : ℝ := ∑ i : Fin n, (u i) ^ 2 / q i
  set vR : Fin n → ℝ := fun i => (v i : ℝ)
  have hcov_id := projected_covol_sq_eq_bordered hn q hq_pos vR z hdet bStar horth hgs
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q hq_pos vR z hdet bStar horth hgs
  let t : Fin (n - 1) → ℝ := fun i => wNormSq q (bStar i)
  rcases (Staged.checkPool_iff Fs ds).mp hpool with ⟨hds_pos, hds_kz, hds_sum⟩
  have hpref_sum : ∀ r : Fin (n - 1),
      ∑ i ∈ Finset.Iic r, (ds i : ℝ) ≤ ∑ i ∈ Finset.Iic r, t i := by
    intro r
    have hset : (Finset.univ.filter fun i : Fin (n - 1) => i ≤ r) = Finset.Iic r := by
      ext i; simp
    have h1 := hds_sum r
    rw [hset] at h1
    exact h1.trans (hsat r)
  have hds_inc : ∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
      4 * (ds i : ℝ) ≤ 3 * (ds ⟨i.val + 1, h⟩ : ℝ) := fun i h => hds_kz i h
  have hprod_kz : ∏ i : Fin (n - 1), (ds i : ℝ) ≤ ∏ i : Fin (n - 1), t i :=
    Staged.kz_prod_ge_of_pooled t (fun i => (ds i : ℝ)) hb_pos hds_pos ht_kz hds_inc hpref_sum
  have hKn_eq : (Staged.flagK n : ℝ) = ∏ i : Fin (n - 1), (Staged.flagC n (i.val + 1) : ℝ) := by
    have hq := Staged.flagK_eq_prod_flagC_mul_flagTau (n := n) (m := n - 1) (r := 0) hn (by omega)
    have hτ : Staged.flagTau n 0 = 1 := by
      unfold Staged.flagTau
      have hempty : Finset.Icc (n - 0) (n - 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Nat.sub_zero, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.prod_empty]
    rw [hτ, mul_one] at hq
    exact_mod_cast hq
  have hc_pos : ∀ i : Fin (n - 1), (0 : ℝ) < (Staged.flagC n (i.val + 1) : ℝ) := fun i =>
    Staged.flagC_pos (Nat.succ_pos _) (by omega)
  have hc_prod_pos : 0 < ∏ i : Fin (n - 1), (Staged.flagC n (i.val + 1) : ℝ) :=
    Finset.prod_pos fun i _ => hc_pos i
  have hKn_pos : 0 < (Staged.flagK n : ℝ) := by rw [hKn_eq]; exact hc_prod_pos
  have hγ_eq : γ_prev = (∏ i : Fin (n - 1), (ds i : ℝ)) / (Staged.flagK n : ℝ) := by
    dsimp only [γ_prev]
    unfold Staged.gammaFromPool
    push_cast [← Finset.prod_div_distrib]
    rw [Finset.prod_div_distrib, ← hKn_eq]
  have hds_prod_pos : 0 < ∏ i : Fin (n - 1), (ds i : ℝ) := Finset.prod_pos fun i _ => hds_pos i
  have hγ_pos : 0 < γ_prev := by rw [hγ_eq]; exact div_pos hds_prod_pos hKn_pos
  have hγKn_le_t : γ_prev * (Staged.flagK n : ℝ) ≤ ∏ i : Fin (n - 1), t i := by
    rw [hγ_eq, div_mul_cancel₀ _ hKn_pos.ne']
    exact hprod_kz
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have h2r_pos : 0 < (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hpref_pos : 0 < pref := by
    dsimp only [pref]
    exact div_pos (by positivity) (mul_pos (mul_pos hγ_pos h2r_pos) hnk_pos)
  refine ⟨hpref_pos, ?_⟩
  have hX1 := Staged.lemma_X1_mass hj t_sub ht_sub hF hη hd hsum_sub hprod_sub
  have hρ_le : Staged.classWeightShare u C ≤ d_div ^ 2 * th2 := by
    rw [hth2]
    calc Staged.classWeightShare u C
        ≤ d_div ^ 2 * (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq := hX1
      _ = d_div ^ 2 * ((2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq) := by ring
  have hamgm := prod_u_sq_div_q_W_le_amgm u hu k₀ hk₀ C hk_eq hk hkn hρ_le hd_lt
  dsimp only at hamgm
  have hw_vR_eq : wNormSq q vR = M ^ 2 * W := by
    unfold wNormSq wInner W
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [u, vR]
    field_simp [hM_pos.ne']
  have hv_prod_sq : (∏ i : Fin n, (v i : ℝ)) ^ 2 = M ^ (2 * n) * ∏ i : Fin n, (u i) ^ 2 := by
    have hv_eq : (∏ i : Fin n, (v i : ℝ)) = M ^ n * ∏ i : Fin n, u i := by
      have hMp : M ^ n = ∏ _i : Fin n, M := by simp
      rw [hMp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [u]
      field_simp [hM_pos.ne']
    rw [hv_eq, mul_pow, ← pow_mul, mul_comm n 2, Finset.prod_pow]
  have hcov_1 : (∏ i : Fin (n - 1), t i) * (∏ i : Fin n, q i) * (M ^ 2 * W) = 1 := by
    rw [← hw_vR_eq]
    exact hcov_id
  have hcov_n :
      (∏ i : Fin (n - 1), t i) ^ n * (∏ i : Fin n, q i) ^ n * (M ^ (2 * n) * W ^ n) = 1 := by
    have h1 := congrArg (· ^ n) hcov_1
    have hp : (M ^ 2) ^ n = M ^ (2 * n) := (pow_mul M 2 n).symm
    rw [mul_pow, mul_pow, mul_pow, hp, one_pow] at h1
    nlinarith [h1]
  have hW_pos : 0 < W :=
    Finset.sum_pos (fun i _ => div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)) ⟨k₀, Finset.mem_univ k₀⟩
  have hq_prod_pos : 0 < ∏ i : Fin n, q i := Finset.prod_pos fun i _ => hq_pos i
  have ht_prod_pos : 0 < ∏ i : Fin (n - 1), t i := Finset.prod_pos fun i _ => hb_pos i
  have hv_sq_mul_t :
      (∏ i : Fin n, (v i : ℝ)) ^ 2 * (∏ i : Fin (n - 1), t i) ^ n =
        (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) := by
    have hden_ne : (∏ i : Fin n, q i) ^ n * W ^ n ≠ 0 :=
      (mul_pos (pow_pos hq_prod_pos n) (pow_pos hW_pos n)).ne'
    rw [eq_div_iff hden_ne, hv_prod_sq]
    calc (M ^ (2 * n) * ∏ i : Fin n, (u i) ^ 2) * (∏ i : Fin (n - 1), t i) ^ n *
          ((∏ i : Fin n, q i) ^ n * W ^ n)
        = ((∏ i : Fin (n - 1), t i) ^ n * (∏ i : Fin n, q i) ^ n * (M ^ (2 * n) * W ^ n)) *
            (∏ i : Fin n, (u i) ^ 2) := by ring
      _ = 1 * (∏ i : Fin n, (u i) ^ 2) := by rw [hcov_n]
      _ = ∏ i : Fin n, (u i) ^ 2 := one_mul _
  have hγKn_pow_le : (γ_prev * (Staged.flagK n : ℝ)) ^ n ≤ (∏ i : Fin (n - 1), t i) ^ n :=
    pow_le_pow_left₀ (mul_pos hγ_pos hKn_pos).le hγKn_le_t n
  have hγKn_pow_pos : 0 < (γ_prev * (Staged.flagK n : ℝ)) ^ n :=
    pow_pos (mul_pos hγ_pos hKn_pos) n
  have hv_sq_le :
      (∏ i : Fin n, (v i : ℝ)) ^ 2 ≤
        (1 / ((γ_prev * (Staged.flagK n : ℝ)) ^ n * (2 : ℝ) ^ (n - 1) * ((n - k : ℕ) : ℝ) ^ n)) *
          (((n : ℝ) - (k : ℝ)) * (d_div ^ 2 * th2) / ((k : ℝ) * (1 - d_div ^ 2 * th2))) ^ k := by
    have h1 : (∏ i : Fin n, (v i : ℝ)) ^ 2 * (γ_prev * (Staged.flagK n : ℝ)) ^ n ≤
        (∏ i : Fin n, (v i : ℝ)) ^ 2 * (∏ i : Fin (n - 1), t i) ^ n :=
      mul_le_mul_of_nonneg_left hγKn_pow_le (sq_nonneg _)
    have h2 : (∏ i : Fin n, (v i : ℝ)) ^ 2 ≤
        ((∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n)) /
          (γ_prev * (Staged.flagK n : ℝ)) ^ n := by
      rw [le_div_iff₀ hγKn_pow_pos, ← hv_sq_mul_t]
      exact h1
    have h3 := h2.trans (div_le_div_of_nonneg_right hamgm hγKn_pow_pos.le)
    have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
    rw [hnk_cast] at h3 ⊢
    refine h3.trans_eq ?_
    ring
  have hth2_pos : 0 < th2 := by rw [hth2]; positivity
  have hinner_pos :
      0 < ((n : ℝ) - (k : ℝ)) * (d_div ^ 2 * th2) / ((k : ℝ) * (1 - d_div ^ 2 * th2)) := by
    have : 0 < 1 - d_div ^ 2 * th2 := sub_pos.mpr hd_lt
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  set inner : ℝ :=
    ((n : ℝ) - (k : ℝ)) * (d_div ^ 2 * th2) / ((k : ℝ) * (1 - d_div ^ 2 * th2))
  set inside : ℝ :=
    pref * (inner ^ ((k : ℝ) / (n : ℝ))) / (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))
  have hinside_pos : 0 < inside := by
    dsimp only [inside]
    have : 0 < inner ^ ((k : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hinner_pos _
    positivity
  have hinside_pow :
      inside ^ n =
        (1 / ((γ_prev * (Staged.flagK n : ℝ)) ^ n * (2 : ℝ) ^ (n - 1) * ((n - k : ℕ) : ℝ) ^ n)) *
          inner ^ k := by
    have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
    have h2r_pow : ((2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ n = (2 : ℝ) ^ (n - 1) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) n,
        ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hn_pos.ne', ← Real.rpow_natCast (2 : ℝ) (n - 1),
        Nat.cast_sub hn]
      simp
    have hinner_pow : (inner ^ ((k : ℝ) / (n : ℝ))) ^ n = inner ^ k := by
      rw [← Real.rpow_natCast (inner ^ ((k : ℝ) / (n : ℝ))) n,
        ← Real.rpow_mul hinner_pos.le, div_mul_cancel₀ _ hn_pos.ne', Real.rpow_natCast]
    have hinside_simp :
        inside = (1 / (γ_prev * (Staged.flagK n : ℝ) * (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) *
            ((n : ℝ) - (k : ℝ)))) * (inner ^ ((k : ℝ) / (n : ℝ))) := by
      dsimp only [inside, pref]
      field_simp [hn_pos.ne', hγ_pos.ne', hKn_pos.ne', h2r_pos.ne', hnk_pos.ne']
    rw [hinside_simp, mul_pow, hinner_pow, div_pow, one_pow, mul_pow, mul_pow, mul_pow,
      h2r_pow, hnk_cast]
  have hv_sq_le_inside : (∏ i : Fin n, (v i : ℝ)) ^ 2 ≤ inside ^ n := by
    rw [hinside_pow]
    exact hv_sq_le
  have hv_prod_pos : 0 < ∏ i : Fin n, (v i : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hv i)
  have hv_sq_pos : 0 < (∏ i : Fin n, (v i : ℝ)) ^ 2 := sq_pos_of_pos hv_prod_pos
  have hlog := Real.log_le_log hv_sq_pos hv_sq_le_inside
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [Staged.cast_speedProd_eq_prod]
  unfold Staged.U_bound
  linarith

private lemma one_le_speedWeight_of_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 ≤ speedWeight x := by
  unfold speedWeight
  nlinarith

private lemma hasDerivAt_speedSq_div_pow (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasDerivAt (fun t : ℝ => t ^ 2 / (speedWeight t) ^ n)
      (2 * x * (((n : ℝ) - 1) * x ^ 2 - ((n : ℝ) - 2) * x + 1) / (speedWeight x) ^ (n + 1)) x := by
  have hq1 : 1 ≤ speedWeight x := one_le_speedWeight_of_Icc hx0 hx1
  have hq_pos : 0 < speedWeight x := lt_of_lt_of_le zero_lt_one hq1
  have hq_ne : speedWeight x ≠ 0 := hq_pos.ne'
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hbase : HasDerivAt speedWeight (2 - 2 * x) x := by
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + 2 * t) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_add (1 : ℝ)
    change HasDerivAt (fun t : ℝ => 1 + 2 * t - t ^ 2) (2 - 2 * x) x
    exact h1.sub hnum
  have hden : HasDerivAt (fun t : ℝ => (speedWeight t) ^ n)
      ((n : ℝ) * (speedWeight x) ^ (n - 1) * (2 - 2 * x)) x :=
    hbase.pow n
  have hdiv := hnum.div hden (pow_ne_zero n hq_ne)
  refine hdiv.congr_deriv ?_
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_sub, pow_zero, zero_mul, mul_zero, sub_zero, mul_one,
      pow_one, one_pow, div_one, zero_add]
    unfold speedWeight at hq_ne ⊢
    field_simp [hq_ne]
    ring
  · have hsub : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    have hqm_ne : (speedWeight x) ^ m ≠ 0 := pow_ne_zero m hq_ne
    have hpow_succ : (speedWeight x) ^ (m + 1) = (speedWeight x) ^ m * speedWeight x := pow_succ _ _
    have hpow_succ2 : (speedWeight x) ^ (m + 1 + 1) = (speedWeight x) ^ m * (speedWeight x) ^ 2 := by
      calc (speedWeight x) ^ (m + 1 + 1) = (speedWeight x) ^ (m + 2) := by ring_nf
        _ = (speedWeight x) ^ m * (speedWeight x) ^ 2 := pow_add _ _ _
    rw [hpow_succ, hpow_succ2]
    push_cast
    unfold speedWeight at hq_ne hqm_ne ⊢
    field_simp [hq_ne, hqm_ne]
    ring

private lemma speedSq_div_pow_continuousOn (n : ℕ) :
    ContinuousOn (fun t : ℝ => t ^ 2 / (speedWeight t) ^ n) (Set.Icc 0 1) := by
  refine ContinuousOn.div (continuous_pow 2).continuousOn ?_ ?_
  · exact ((continuous_const.add (continuous_const.mul continuous_id)).sub
      (continuous_pow 2)).pow n |>.continuousOn
  · intro x hx
    exact pow_ne_zero n (lt_of_lt_of_le zero_lt_one (one_le_speedWeight_of_Icc hx.1 hx.2)).ne'

private lemma speedWeight_mono_Icc {x y : ℝ} (_hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    speedWeight x ≤ speedWeight y := by
  unfold speedWeight
  nlinarith

theorem speedSq_div_speedWeight_pow_le_of_le_six
    (n : ℕ) (hn : n ≤ 6) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u ^ 2 / (speedWeight u) ^ n ≤ 1 / (2 : ℝ) ^ n := by
  let f : ℝ → ℝ := fun t => t ^ 2 / (speedWeight t) ^ n
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (speedSq_div_pow_continuousOn n) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_speedSq_div_pow n hx.1.le hx.2.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_speedSq_div_pow n hx.1.le hx.2.le).deriv]
      have hq_pos : 0 < speedWeight x :=
        lt_of_lt_of_le zero_lt_one (one_le_speedWeight_of_Icc hx.1.le hx.2.le)
      have hpoly : 0 ≤ ((n : ℝ) - 1) * x ^ 2 - ((n : ℝ) - 2) * x + 1 := by
        rcases le_or_gt n 1 with hn1 | hn2
        · have hnR : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
          have hx0_pos : 0 ≤ x := hx.1.le
          have hx1_sub : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
          have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx0_pos hx1_sub
          have hnx : (n : ℝ) * (x * (1 - x)) ≤ 1 * (x * (1 - x)) :=
            mul_le_mul_of_nonneg_right hnR hxx
          nlinarith [hx.1, hx.2]
        · have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have hn6R : (n : ℝ) ≤ 6 := by exact_mod_cast hn
          have hcomp :
              4 * ((n : ℝ) - 1) * (((n : ℝ) - 1) * x ^ 2 - ((n : ℝ) - 2) * x + 1) =
                (2 * ((n : ℝ) - 1) * x - ((n : ℝ) - 2)) ^ 2 + (8 * (n : ℝ) - (n : ℝ) ^ 2 - 8) := by
            ring
          have hdisc : 0 ≤ 8 * (n : ℝ) - (n : ℝ) ^ 2 - 8 := by nlinarith
          have hmul : 0 ≤ 4 * ((n : ℝ) - 1) * (((n : ℝ) - 1) * x ^ 2 - ((n : ℝ) - 2) * x + 1) := by
            nlinarith [sq_nonneg (2 * ((n : ℝ) - 1) * x - ((n : ℝ) - 2))]
          nlinarith
      exact div_nonneg (mul_nonneg (by linarith [hx.1]) hpoly) (pow_nonneg hq_pos.le _)
  have hf := hmono ⟨hu0.le, hu1⟩ ⟨zero_le_one, le_rfl⟩ hu1
  have hf1 : f 1 = 1 / (2 : ℝ) ^ n := by
    dsimp [f, speedWeight]
    norm_num
  simpa [f, hf1] using hf

theorem speedSq_div_speedWeight_pow_le_of_bracket
    (n : ℕ) (hn : 7 ≤ n) (u_lo u_hi M : ℚ)
    (hlo_nonneg : 0 ≤ u_lo) (hlo_le_hi : u_lo ≤ u_hi) (hhi_le : u_hi ≤ 1)
    (hmid : 2 * ((n : ℚ) - 1) * u_lo ≤ (n : ℚ) - 2)
    (hP_lo : 0 ≤ ((n : ℚ) - 1) * u_lo ^ 2 - ((n : ℚ) - 2) * u_lo + 1)
    (hP_hi : ((n : ℚ) - 1) * u_hi ^ 2 - ((n : ℚ) - 2) * u_hi + 1 ≤ 0)
    (hM_hi : u_hi ^ 2 / (1 + 2 * u_lo - u_lo ^ 2) ^ n ≤ M)
    (hM_one : 1 / (2 : ℚ) ^ n ≤ M)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u ^ 2 / (speedWeight u) ^ n ≤ (M : ℝ) := by
  let f : ℝ → ℝ := fun t => t ^ 2 / (speedWeight t) ^ n
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set Δ : ℝ := (n : ℝ) ^ 2 - 8 * (n : ℝ) + 8
  have hΔ_ge1 : 1 ≤ Δ := by dsimp [Δ]; nlinarith
  have hΔ_pos : 0 < Δ := by linarith
  set sΔ : ℝ := Real.sqrt Δ
  have hsΔ_sq : sΔ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  have hsΔ_pos : 0 < sΔ := Real.sqrt_pos.mpr hΔ_pos
  have hsΔ_lt : sΔ < (n : ℝ) - 2 := by
    have hlt : sΔ ^ 2 < ((n : ℝ) - 2) ^ 2 := by
      rw [hsΔ_sq]; dsimp [Δ]; nlinarith
    have hn2_nn : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
    nlinarith
  set um : ℝ := ((n : ℝ) - 2 - sΔ) / (2 * ((n : ℝ) - 1))
  set up : ℝ := ((n : ℝ) - 2 + sΔ) / (2 * ((n : ℝ) - 1))
  have hum_pos : 0 < um := div_pos (sub_pos.mpr hsΔ_lt) (by linarith)
  have hum_le_up : um ≤ up := by
    dsimp [um, up]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hup_lt1 : up < 1 := by
    dsimp [up]
    rw [div_lt_one (by linarith)]
    nlinarith
  have hfac : ∀ x : ℝ,
      ((n : ℝ) - 1) * x ^ 2 - ((n : ℝ) - 2) * x + 1 =
        ((n : ℝ) - 1) * (x - um) * (x - up) := by
    intro x
    dsimp [um, up]
    have hden : 2 * ((n : ℝ) - 1) ≠ 0 := by linarith
    rw [← sub_eq_zero]
    field_simp [hden]
    ring_nf
    rw [hsΔ_sq]
    dsimp [Δ]
    ring
  have hP_pos_left : ∀ x : ℝ, x ≤ um → 0 ≤ ((n : ℝ) - 1) * x ^ 2 - ((n : ℝ) - 2) * x + 1 := by
    intro x hx
    rw [hfac x, mul_assoc]
    exact mul_nonneg hn1_pos.le
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx) (sub_nonpos.mpr (hx.trans hum_le_up)))
  have hP_neg_mid : ∀ x : ℝ, um ≤ x → x ≤ up →
      ((n : ℝ) - 1) * x ^ 2 - ((n : ℝ) - 2) * x + 1 ≤ 0 := by
    intro x hx1 hx2
    rw [hfac x, mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos hn1_pos.le
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1) (sub_nonpos.mpr hx2))
  have hP_pos_right : ∀ x : ℝ, up ≤ x → 0 ≤ ((n : ℝ) - 1) * x ^ 2 - ((n : ℝ) - 2) * x + 1 := by
    intro x hx
    rw [hfac x, mul_assoc]
    exact mul_nonneg hn1_pos.le
      (mul_nonneg (sub_nonneg.mpr (hum_le_up.trans hx)) (sub_nonneg.mpr hx))
  have hmono1 : MonotoneOn f (Set.Icc (0 : ℝ) um) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 um)
      ((speedSq_div_pow_continuousOn n).mono (Set.Icc_subset_Icc_right (hum_le_up.trans hup_lt1.le)))
      ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_speedSq_div_pow n hx.1.le
        (hx.2.le.trans (hum_le_up.trans hup_lt1.le))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : x ≤ 1 := hx.2.le.trans (hum_le_up.trans hup_lt1.le)
      rw [(hasDerivAt_speedSq_div_pow n hx.1.le hx1).deriv]
      have hq_pos : 0 < speedWeight x := lt_of_lt_of_le zero_lt_one (one_le_speedWeight_of_Icc hx.1.le hx1)
      exact div_nonneg (mul_nonneg (by linarith [hx.1]) (hP_pos_left x hx.2.le)) (pow_nonneg hq_pos.le _)
  have hanti : AntitoneOn f (Set.Icc um up) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc um up)
      ((speedSq_div_pow_continuousOn n).mono (Set.Icc_subset_Icc hum_pos.le hup_lt1.le))
      ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_speedSq_div_pow n (hum_pos.le.trans hx.1.le)
        (hx.2.le.trans hup_lt1.le)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := hum_pos.le.trans hx.1.le
      have hx1 : x ≤ 1 := hx.2.le.trans hup_lt1.le
      rw [(hasDerivAt_speedSq_div_pow n hx0 hx1).deriv]
      have hq_pos : 0 < speedWeight x := lt_of_lt_of_le zero_lt_one (one_le_speedWeight_of_Icc hx0 hx1)
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hP_neg_mid x hx.1.le hx.2.le))
        (pow_nonneg hq_pos.le _)
  have hmono2 : MonotoneOn f (Set.Icc up (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc up 1)
      ((speedSq_div_pow_continuousOn n).mono (Set.Icc_subset_Icc_left (hum_pos.le.trans hum_le_up)))
      ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_speedSq_div_pow n ((hum_pos.le.trans hum_le_up).trans hx.1.le)
        hx.2.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := (hum_pos.le.trans hum_le_up).trans hx.1.le
      rw [(hasDerivAt_speedSq_div_pow n hx0 hx.2.le).deriv]
      have hq_pos : 0 < speedWeight x := lt_of_lt_of_le zero_lt_one (one_le_speedWeight_of_Icc hx0 hx.2.le)
      exact div_nonneg (mul_nonneg (by linarith) (hP_pos_right x hx.1.le)) (pow_nonneg hq_pos.le _)
  have hf_le_max : f u ≤ f um ∨ f u ≤ f 1 := by
    rcases le_or_gt u um with hu_um | hum_u
    · exact Or.inl (hmono1 ⟨hu0.le, hu_um⟩ ⟨hum_pos.le, le_rfl⟩ hu_um)
    · rcases le_or_gt u up with hu_up | hup_u
      · exact Or.inl (hanti ⟨le_rfl, hum_le_up⟩ ⟨hum_u.le, hu_up⟩ hum_u.le)
      · exact Or.inr (hmono2 ⟨hup_u.le, hu1⟩ ⟨hup_lt1.le, le_rfl⟩ hu1)
  have hf1_le : f 1 ≤ (M : ℝ) := by
    have hf1 : f 1 = (1 / (2 : ℚ) ^ n : ℚ) := by
      dsimp [f, speedWeight]; push_cast; norm_num
    rw [hf1]
    exact_mod_cast hM_one
  have hloR_nn : (0 : ℝ) ≤ (u_lo : ℝ) := by exact_mod_cast hlo_nonneg
  have hlo_le_hiR : (u_lo : ℝ) ≤ (u_hi : ℝ) := by exact_mod_cast hlo_le_hi
  have hhi_leR : (u_hi : ℝ) ≤ 1 := by exact_mod_cast hhi_le
  have hmidR : 2 * ((n : ℝ) - 1) * (u_lo : ℝ) ≤ (n : ℝ) - 2 := by exact_mod_cast hmid
  have hP_loR : 0 ≤ ((n : ℝ) - 1) * (u_lo : ℝ) ^ 2 - ((n : ℝ) - 2) * (u_lo : ℝ) + 1 := by
    exact_mod_cast hP_lo
  have hP_hiR : ((n : ℝ) - 1) * (u_hi : ℝ) ^ 2 - ((n : ℝ) - 2) * (u_hi : ℝ) + 1 ≤ 0 := by
    exact_mod_cast hP_hi
  have hlo_le_um : (u_lo : ℝ) ≤ um := by
    by_contra hlt
    have hum_lt : um < (u_lo : ℝ) := lt_of_not_ge hlt
    have hsum : um + up = ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
      dsimp [um, up]
      have hden : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
      field_simp [hden]
      ring
    have hlo_lt_up : (u_lo : ℝ) < up := by
      have hlo2 : (u_lo : ℝ) ≤ (um + up) / 2 := by
        rw [hsum, le_div_iff₀ (by norm_num), le_div_iff₀ hn1_pos]
        linarith [hmidR]
      linarith
    rw [hfac (u_lo : ℝ), mul_assoc] at hP_loR
    have hmul_neg : ((u_lo : ℝ) - um) * ((u_lo : ℝ) - up) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hum_lt) (sub_neg.mpr hlo_lt_up)
    have hneg : ((n : ℝ) - 1) * (((u_lo : ℝ) - um) * ((u_lo : ℝ) - up)) < 0 :=
      mul_neg_of_pos_of_neg hn1_pos hmul_neg
    linarith
  have hum_le_hi : um ≤ (u_hi : ℝ) := by
    by_contra hlt
    have hhi_lt : (u_hi : ℝ) < um := lt_of_not_ge hlt
    have hhi_lt_up : (u_hi : ℝ) < up := lt_of_lt_of_le hhi_lt hum_le_up
    rw [hfac (u_hi : ℝ), mul_assoc] at hP_hiR
    have hmul_pos : 0 < ((u_hi : ℝ) - um) * ((u_hi : ℝ) - up) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr hhi_lt) (sub_neg.mpr hhi_lt_up)
    have hpos : 0 < ((n : ℝ) - 1) * (((u_hi : ℝ) - um) * ((u_hi : ℝ) - up)) :=
      mul_pos hn1_pos hmul_pos
    linarith
  have hfum_le : f um ≤ (M : ℝ) := by
    have hq_lo_ge1 : 1 ≤ speedWeight (u_lo : ℝ) :=
      one_le_speedWeight_of_Icc hloR_nn (hlo_le_hiR.trans hhi_leR)
    have hq_lo_pos : 0 < speedWeight (u_lo : ℝ) := by linarith
    have hq_lo_le_um : speedWeight (u_lo : ℝ) ≤ speedWeight um :=
      speedWeight_mono_Icc hloR_nn hlo_le_um (hum_le_up.trans hup_lt1.le)
    have hpow_le : (speedWeight (u_lo : ℝ)) ^ n ≤ (speedWeight um) ^ n :=
      pow_le_pow_left₀ hq_lo_pos.le hq_lo_le_um n
    have hsq_le : um ^ 2 ≤ (u_hi : ℝ) ^ 2 :=
      pow_le_pow_left₀ hum_pos.le hum_le_hi 2
    have hbr1 : f um ≤ (u_hi : ℝ) ^ 2 / (speedWeight (u_lo : ℝ)) ^ n :=
      div_le_div₀ (by positivity) hsq_le (pow_pos hq_lo_pos n) hpow_le
    have hbr2 : (u_hi : ℝ) ^ 2 / (speedWeight (u_lo : ℝ)) ^ n ≤ (M : ℝ) := by
      have hcast : ((u_hi ^ 2 / (1 + 2 * u_lo - u_lo ^ 2) ^ n : ℚ) : ℝ) =
          (u_hi : ℝ) ^ 2 / (speedWeight (u_lo : ℝ)) ^ n := by
        unfold speedWeight
        push_cast
        ring
      rw [← hcast]
      exact_mod_cast hM_hi
    exact hbr1.trans hbr2
  rcases hf_le_max with h1 | h2
  · exact h1.trans hfum_le
  · exact h2.trans hf1_le

/-- **Sharp `Cᶜ` `W`-Cancelled AM-GM Inequality (`prod_u_sq_div_q_W_le_sharp`):**
When `ρ_hi < 1 / n`, `k₀ ∉ C` is forced because `w k₀ = 1/2` and `W ≤ n/2` implies
`w k₀ / W ≥ 1 / n > ρ_hi ≥ classWeightShare u C`. Thus `k₀ ∈ Cᶜ`, and the `n - k - 1` remaining
elements of `Cᶜ \ {k₀}` each contribute at most `M_n = sup_{x ∈ (0,1]} x^2 / (1 + 2x - x^2)^n`,
while `∑_{i ∈ Cᶜ} w i ≥ w k₀ = 1/2` cancels `q k₀ = 2`:
`(∏ i, u i ^ 2) / ((∏ i, q i) ^ n * W ^ n) ≤ (M_n ^ (n - k - 1) / (2 ^ k * (n - k) ^ k)) *
  (((n - k) * ρ_hi) / (k * (1 - ρ_hi))) ^ k`. -/
theorem prod_u_sq_div_q_W_le_sharp {n k : ℕ} (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (k₀ : Fin n) (hk₀ : u k₀ = 1) (C : Finset (Fin n)) (hk_eq : C.card = k)
    (hk : 0 < k) (hkn : k < n) {M_n ρ_hi : ℝ} (hM_pos : 0 < M_n)
    (hM_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (speedWeight x) ^ n ≤ M_n)
    (hρ_le : Staged.classWeightShare u C ≤ ρ_hi) (hρ_lt_inv_n : ρ_hi < 1 / (n : ℝ)) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let W : ℝ := ∑ i : Fin n, (u i) ^ 2 / q i
    let e : ℕ := n - k
    (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      (M_n ^ (e - 1) / ((2 : ℝ) ^ k * (e : ℝ) ^ k)) *
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
  intro q W e
  have hC_pos : 0 < C.card := hk_eq ▸ hk
  rcases Finset.card_pos.mp hC_pos with ⟨iC, hiC⟩
  have hCc_card : Cᶜ.card = e := by
    rw [Finset.card_compl, Fintype.card_fin, hk_eq]
  have hCc_pos : 0 < Cᶜ.card := by rw [hCc_card]; dsimp [e]; omega
  rcases Finset.card_pos.mp hCc_pos with ⟨iCc, hiCc⟩
  have hρC_bounds : 0 < Staged.classWeightShare u C ∧ Staged.classWeightShare u C < 1 :=
    Staged.classWeightShare_bounds u hu C ⟨iC, hiC⟩ ⟨iCc, hiCc⟩
  set ρ_C : ℝ := Staged.classWeightShare u C
  have hq_ge1 : ∀ i : Fin n, 1 ≤ q i := fun i => one_le_speedWeight (hu i).1.le (hu i).2
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
  have hqk0 : q k₀ = 2 := by
    change speedWeight (u k₀) = 2
    rw [hk₀]
    unfold speedWeight
    norm_num
  let w : Fin n → ℝ := fun i => (u i) ^ 2 / q i
  have hw_pos : ∀ i : Fin n, 0 < w i := fun i => div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)
  have hw_le_half : ∀ i : Fin n, w i ≤ 1 / 2 := by
    intro i
    dsimp [w]
    rw [div_le_div_iff₀ (hq_pos i) (by norm_num)]
    have hq_eq : q i = 1 + 2 * u i - (u i) ^ 2 := rfl
    nlinarith [(hu i).1, (hu i).2]
  have hwk0 : w k₀ = 1 / 2 := by
    dsimp [w]
    rw [hk₀, hqk0]
    norm_num
  have hW_eq : W = ∑ i : Fin n, w i := rfl
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => hw_pos i) ⟨k₀, Finset.mem_univ k₀⟩
  have hW_le : W ≤ (n : ℝ) / 2 := by
    calc W = ∑ _i : Fin n, (w _i) := rfl
      _ ≤ ∑ _i : Fin n, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => hw_le_half i
      _ = (n : ℝ) * (1 / 2) := by simp
      _ = (n : ℝ) / 2 := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0_not_mem_C : k₀ ∉ C := by
    intro hk0C
    have hwk0_le_C : w k₀ ≤ ∑ i ∈ C, w i :=
      Finset.single_le_sum (fun i _ => (hw_pos i).le) hk0C
    have hshare_eq : ρ_C = (∑ i ∈ C, w i) / W := rfl
    have hshare_ge : 1 / (n : ℝ) ≤ ρ_C := by
      have h1 : (1 / (n : ℝ)) * W ≤ 1 / 2 := by
        calc (1 / (n : ℝ)) * W ≤ (1 / (n : ℝ)) * ((n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hW_le (by positivity)
          _ = 1 / 2 := by field_simp [hn_pos.ne']
      rw [hshare_eq, le_div_iff₀ hW_pos]
      linarith [hwk0, hwk0_le_C]
    linarith [hρ_le, hρ_lt_inv_n]
  have hk0_mem_Cc : k₀ ∈ Cᶜ := Finset.mem_compl.mpr hk0_not_mem_C
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
    have : 2 ≤ n := by omega
    exact_mod_cast this
  have hρ_lt : ρ_hi < 1 := by
    have hinv_lt : 1 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    linarith
  have hX_eq : ∑ i ∈ C, w i = ρ_C * W := by
    change (∑ i ∈ C, (u i) ^ 2 / q i) = ((∑ i ∈ C, (u i) ^ 2 / q i) / W) * W
    rw [div_mul_cancel₀ _ hW_pos.ne']
  have hY_eq : ∑ i ∈ Cᶜ, w i = (1 - ρ_C) * W := by
    have htot := (Finset.sum_compl_add_sum C w).symm
    have h1 : W = ∑ i ∈ Cᶜ, w i + ρ_C * W := by rw [← hX_eq]; exact htot
    linarith
  have ham_C : ∏ i ∈ C, w i ≤ (ρ_C * W / (k : ℝ)) ^ k := by
    have h1 := prod_le_avg_pow_fg C ⟨iC, hiC⟩ w (fun i _ => (hw_pos i).le)
    rw [hk_eq, hX_eq] at h1
    exact h1
  have hY_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ Cᶜ, w i := by
    rw [← hwk0]
    exact Finset.single_le_sum (fun i _ => (hw_pos i).le) hk0_mem_Cc
  have hY_pow_ge : (1 / 2 : ℝ) ^ e ≤ ((1 - ρ_C) * W) ^ e := by
    rw [← hY_eq]
    exact pow_le_pow_left₀ (by norm_num) hY_ge_half e
  let rCc : Fin n → ℝ := fun i => (u i) ^ 2 / (q i) ^ n
  have hrCc_pos : ∀ i : Fin n, 0 < rCc i := fun i =>
    div_pos (sq_pos_of_pos (hu i).1) (pow_pos (hq_pos i) n)
  have hrCc_k0 : rCc k₀ = 1 / (2 : ℝ) ^ n := by
    dsimp [rCc]
    rw [hk₀, hqk0]
    norm_num
  have hrCc_le_M : ∀ i ∈ Cᶜ.erase k₀, rCc i ≤ M_n := fun i _ =>
    hM_bound (u i) (hu i).1 (hu i).2
  have hCc_erase_card : (Cᶜ.erase k₀).card = e - 1 := by
    rw [Finset.card_erase_of_mem hk0_mem_Cc, hCc_card]
  have hCc_prod_le : ∏ i ∈ Cᶜ, rCc i ≤ (1 / (2 : ℝ) ^ n) * M_n ^ (e - 1) := by
    rw [← Finset.mul_prod_erase Cᶜ rCc hk0_mem_Cc, hrCc_k0]
    have hrest : ∏ i ∈ Cᶜ.erase k₀, rCc i ≤ M_n ^ (e - 1) := by
      have hcard_gen : ∀ s : Finset (Fin n),
          (∀ i ∈ s, rCc i ≤ M_n) → ∏ i ∈ s, rCc i ≤ M_n ^ s.card := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          have ha_le : rCc a ≤ M_n := hs a (Finset.mem_insert_self a s)
          have hs_le : ∏ i ∈ s, rCc i ≤ M_n ^ s.card :=
            ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
          exact mul_le_mul ha_le hs_le (Finset.prod_nonneg fun i _ => (hrCc_pos i).le) hM_pos.le
      rw [← hCc_erase_card]
      exact hcard_gen (Cᶜ.erase k₀) hrCc_le_M
    exact mul_le_mul_of_nonneg_left hrest (by positivity)
  have hqC_ge1 : (1 : ℝ) ≤ ∏ i ∈ C, (q i) ^ (n - 1) :=
    Finset.prod_induction (fun i => (q i) ^ (n - 1)) (fun x => 1 ≤ x)
      (fun a b ha hb => by nlinarith) le_rfl (fun i _ => one_le_pow₀ (hq_ge1 i))
  have hqC1_pos : 0 < ∏ i ∈ C, (q i) ^ (n - 1) := lt_of_lt_of_le zero_lt_one hqC_ge1
  have hlhs_split :
      (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
        ((∏ i ∈ Cᶜ, rCc i) * (∏ i ∈ C, w i)) / ((∏ i ∈ C, (q i) ^ (n - 1)) * W ^ n) := by
    have hnum_split :
        ∏ i : Fin n, (u i) ^ 2 = (∏ i ∈ Cᶜ, (u i) ^ 2) * (∏ i ∈ C, (u i) ^ 2) :=
      (Finset.prod_compl_mul_prod C (fun i => (u i) ^ 2)).symm
    have hq_split :
        (∏ i : Fin n, q i) ^ n = (∏ i ∈ Cᶜ, (q i) ^ n) * (∏ i ∈ C, q i) * (∏ i ∈ C, (q i) ^ (n - 1)) := by
      rw [← Finset.prod_compl_mul_prod C q, mul_pow, Finset.prod_pow]
      have hC_pow : (∏ i ∈ C, q i) ^ n = (∏ i ∈ C, q i) * ∏ i ∈ C, (q i) ^ (n - 1) := by
        rw [Finset.prod_pow, ← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hC_pow]; ring
    have hCc_eq : ∏ i ∈ Cᶜ, rCc i = (∏ i ∈ Cᶜ, (u i) ^ 2) / ∏ i ∈ Cᶜ, (q i) ^ n := by
      dsimp [rCc]; rw [Finset.prod_div_distrib]
    have hwC_eq : ∏ i ∈ C, w i = (∏ i ∈ C, (u i) ^ 2) / ∏ i ∈ C, q i := by
      dsimp [w]; rw [Finset.prod_div_distrib]
    have hqCc_ne : ∏ i ∈ Cᶜ, (q i) ^ n ≠ 0 :=
      (Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne'
    have hqC_ne : ∏ i ∈ C, q i ≠ 0 := (Finset.prod_pos fun i _ => hq_pos i).ne'
    have hqC1_ne : ∏ i ∈ C, (q i) ^ (n - 1) ≠ 0 := hqC1_pos.ne'
    have hW_ne : W ^ n ≠ 0 := (pow_pos hW_pos n).ne'
    rw [hnum_split, hq_split, hCc_eq, hwC_eq]
    field_simp [hqCc_ne, hqC_ne, hqC1_ne, hW_ne]
  have hden_ge : (1 / 2 : ℝ) ^ e * W ^ k ≤ ((1 - ρ_C) ^ e * W ^ n) := by
    have hW_pow : W ^ n = W ^ e * W ^ k := by rw [← pow_add]; congr 1; dsimp [e]; omega
    rw [hW_pow, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right hY_pow_ge (pow_nonneg hW_pos.le k)
  have h1ρ_pos : 0 < 1 - ρ_C := sub_pos.mpr hρC_bounds.2
  have h1ρ_e_pos : 0 < (1 - ρ_C) ^ e := pow_pos h1ρ_pos e
  have h1ρ_k_pos : 0 < (1 - ρ_C) ^ k := pow_pos h1ρ_pos k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have he_pos : (0 : ℝ) < (e : ℝ) := by dsimp [e]; exact Nat.cast_pos.mpr (by omega)
  have h1ρhi_pos : 0 < 1 - ρ_hi := sub_pos.mpr hρ_lt
  have hratio_mono : ρ_C / (1 - ρ_C) ≤ ρ_hi / (1 - ρ_hi) :=
    Staged.div_one_sub_mono hρC_bounds.1.le hρ_le hρ_lt
  have hρ_hi_pos : 0 < ρ_hi := hρC_bounds.1.trans_le hρ_le
  have hstep1 :
      ((∏ i ∈ Cᶜ, rCc i) * (∏ i ∈ C, w i)) / ((∏ i ∈ C, (q i) ^ (n - 1)) * W ^ n) ≤
        ((1 / (2 : ℝ) ^ n * M_n ^ (e - 1)) * (ρ_C * W / (k : ℝ)) ^ k) /
          (1 * ((1 / 2 : ℝ) ^ e * W ^ k / (1 - ρ_C) ^ e)) := by
    have hnum_le : (∏ i ∈ Cᶜ, rCc i) * (∏ i ∈ C, w i) ≤
        (1 / (2 : ℝ) ^ n * M_n ^ (e - 1)) * (ρ_C * W / (k : ℝ)) ^ k :=
      mul_le_mul hCc_prod_le ham_C (Finset.prod_nonneg fun i _ => (hw_pos i).le) (by positivity)
    have hden_le : 1 * ((1 / 2 : ℝ) ^ e * W ^ k / (1 - ρ_C) ^ e) ≤
        (∏ i ∈ C, (q i) ^ (n - 1)) * W ^ n := by
      have hsub : (1 / 2 : ℝ) ^ e * W ^ k / (1 - ρ_C) ^ e ≤ W ^ n := by
        rw [div_le_iff₀ h1ρ_e_pos, mul_comm (W ^ n)]
        exact hden_ge
      exact mul_le_mul hqC_ge1 hsub (by positivity) hqC1_pos.le
    have hnum_rhs_nn : 0 ≤ (1 / (2 : ℝ) ^ n * M_n ^ (e - 1)) * (ρ_C * W / (k : ℝ)) ^ k :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hM_pos.le _))
        (pow_nonneg (div_nonneg (mul_nonneg hρC_bounds.1.le hW_pos.le) hk_pos.le) _)
    have hden_lhs_pos : 0 < 1 * ((1 / (2 : ℝ)) ^ e * W ^ k / (1 - ρ_C) ^ e) :=
      mul_pos one_pos (div_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos hW_pos _)) h1ρ_e_pos)
    exact div_le_div₀ hnum_rhs_nn hnum_le hden_lhs_pos hden_le
  have hstep2 :
      ((1 / (2 : ℝ) ^ n * M_n ^ (e - 1)) * (ρ_C * W / (k : ℝ)) ^ k) /
          (1 * ((1 / 2 : ℝ) ^ e * W ^ k / (1 - ρ_C) ^ e)) =
        (M_n ^ (e - 1) / ((2 : ℝ) ^ k * (e : ℝ) ^ k)) *
          ((1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k) := by
    have h2_split : (2 : ℝ) ^ n = (2 : ℝ) ^ e * (2 : ℝ) ^ k := by
      rw [← pow_add]; congr 1; dsimp [e]; omega
    simp only [one_div, inv_pow, div_pow, mul_pow]
    rw [h2_split]
    field_simp [hW_pos.ne', hk_pos.ne', he_pos.ne', h1ρ_pos.ne']
  have h1ρ_pow_le1 : (1 - ρ_C) ^ e ≤ 1 := pow_le_one₀ h1ρ_pos.le (by linarith [hρC_bounds.1])
  have h1ρ_k_le1 : (1 - ρ_C) ^ k ≤ 1 := pow_le_one₀ h1ρ_pos.le (by linarith [hρC_bounds.1])
  have hbase_le :
      (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) ≤ (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi)) := by
    rw [show (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) =
        ((e : ℝ) / (k : ℝ)) * (ρ_C / (1 - ρ_C)) by
        field_simp [hk_pos.ne', h1ρ_pos.ne'],
      show (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi)) =
        ((e : ℝ) / (k : ℝ)) * (ρ_hi / (1 - ρ_hi)) by
        field_simp [hk_pos.ne', h1ρhi_pos.ne']]
    exact mul_le_mul_of_nonneg_left hratio_mono (div_pos he_pos hk_pos).le
  have hbase_nn : 0 ≤ (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) :=
    div_nonneg (mul_nonneg he_pos.le hρC_bounds.1.le) (mul_nonneg hk_pos.le h1ρ_pos.le)
  have hterm0_nn : 0 ≤ ((e : ℝ) * ρ_C / (k : ℝ)) ^ k :=
    pow_nonneg (div_nonneg (mul_nonneg he_pos.le hρC_bounds.1.le) hk_pos.le) k
  have hk_term_le :
      (1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
    have h1 : (1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤
        1 * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_right h1ρ_pow_le1 hterm0_nn
    have h2 : ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤
        ((e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))) ^ k := by
      rw [show (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) =
          ((e : ℝ) * ρ_C / (k : ℝ)) / (1 - ρ_C) by
          field_simp [hk_pos.ne', h1ρ_pos.ne']]
      conv_rhs => rw [div_pow]
      exact (le_div_iff₀ h1ρ_k_pos).mpr
        (mul_le_of_le_one_right hterm0_nn h1ρ_k_le1)
    have h3 : ((e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))) ^ k ≤
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k :=
      pow_le_pow_left₀ hbase_nn hbase_le k
    linarith
  rw [hlhs_split]
  calc ((∏ i ∈ Cᶜ, rCc i) * (∏ i ∈ C, w i)) / ((∏ i ∈ C, (q i) ^ (n - 1)) * W ^ n)
      ≤ ((1 / (2 : ℝ) ^ n * M_n ^ (e - 1)) * (ρ_C * W / (k : ℝ)) ^ k) /
          (1 * ((1 / 2 : ℝ) ^ e * W ^ k / (1 - ρ_C) ^ e)) := hstep1
    _ = (M_n ^ (e - 1) / ((2 : ℝ) ^ k * (e : ℝ) ^ k)) *
          ((1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k) := hstep2
    _ ≤ (M_n ^ (e - 1) / ((2 : ℝ) ^ k * (e : ℝ) ^ k)) *
          (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k :=
        mul_le_mul_of_nonneg_left hk_term_le (by positivity)

/-- **Sharp `Cᶜ` Unconditional `H₀`-Free Projected-Covolume `U_bound` Bridge
(`log_prod_le_U_bound_of_projected_covol_sharp`):**
Given `M_n > 0` with `∀ x ∈ (0, 1], x ^ 2 / (speedWeight x) ^ n ≤ M_n`, and `d_div ^ 2 * th2 < 1 / n`
(forcing `k₀ ∈ Cᶜ`), upgrades `log_prod_le_U_bound_of_projected_covol_amgm` using
`prod_u_sq_div_q_W_le_sharp`. -/
theorem log_prod_le_U_bound_of_projected_covol_sharp {n k j : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hkn : k < n) (hj : 1 ≤ j)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun i m => (z i m : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i l : Fin (n - 1)⦄, i < l →
      wInner (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar l) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z l m : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (ht_kz : ∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
      3 * wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (Fs ds : Fin (n - 1) → ℚ)
    (hpool : Staged.checkPool Fs ds = true)
    (hsat : ∀ r : Fin (n - 1),
      (Fs r : ℝ) ≤ ∑ i ∈ Finset.Iic r,
        wNormSq (fun m => speedWeight ((v m : ℝ) / (v k₀ : ℝ))) (bStar i))
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (t_sub : Fin j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
    {M_n F η_sq d_div th2 : ℝ}
    (hM_pos : 0 < M_n)
    (hM_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (speedWeight x) ^ n ≤ M_n)
    (hF : 0 < F) (hη : 0 < η_sq) (hd : 0 < d_div)
    (hth2 : th2 = (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq)
    (hd_lt_inv_n : d_div ^ 2 * th2 < 1 / (n : ℝ))
    (hsum_sub : ∑ i : Fin j, t_sub i ≤ F)
    (hprod_sub : η_sq * (2 : ℝ) ^ (-(j : ℤ)) *
        Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / d_div ^ 2 ≤
      ∏ i : Fin j, t_sub i) :
    let γ_prev : ℝ := (Staged.gammaFromPool n (n - 1) ds : ℝ)
    let pref : ℝ := 4 * (n : ℝ) ^ 2 * M_n ^ (((n - k - 1 : ℕ) : ℝ) / (n : ℝ)) /
      (γ_prev * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / (n : ℝ)))
    0 < pref ∧
      Real.log (speedProd v : ℝ) ≤ Staged.U_bound n k pref (Staged.flagK n : ℝ) th2 d_div := by
  intro γ_prev pref
  set M : ℝ := (v k₀ : ℝ)
  have hM_val_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  set u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) hM_val_pos,
      (div_le_one hM_val_pos).mpr (Nat.cast_le.mpr (hmax i))⟩
  have hk₀ : u k₀ = 1 := div_self hM_val_pos.ne'
  set q : Fin n → ℝ := fun i => speedWeight (u i)
  have hq_pos : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
  set W : ℝ := ∑ i : Fin n, (u i) ^ 2 / q i
  set vR : Fin n → ℝ := fun i => (v i : ℝ)
  have hcov_id := projected_covol_sq_eq_bordered hn q hq_pos vR z hdet bStar horth hgs
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q hq_pos vR z hdet bStar horth hgs
  let t : Fin (n - 1) → ℝ := fun i => wNormSq q (bStar i)
  rcases (Staged.checkPool_iff Fs ds).mp hpool with ⟨hds_pos, hds_kz, hds_sum⟩
  have hpref_sum : ∀ r : Fin (n - 1),
      ∑ i ∈ Finset.Iic r, (ds i : ℝ) ≤ ∑ i ∈ Finset.Iic r, t i := by
    intro r
    have hset : (Finset.univ.filter fun i : Fin (n - 1) => i ≤ r) = Finset.Iic r := by
      ext i; simp
    have h1 := hds_sum r
    rw [hset] at h1
    exact h1.trans (hsat r)
  have hds_inc : ∀ (i : Fin (n - 1)) (h : i.val + 1 < n - 1),
      4 * (ds i : ℝ) ≤ 3 * (ds ⟨i.val + 1, h⟩ : ℝ) := fun i h => hds_kz i h
  have hprod_kz : ∏ i : Fin (n - 1), (ds i : ℝ) ≤ ∏ i : Fin (n - 1), t i :=
    Staged.kz_prod_ge_of_pooled t (fun i => (ds i : ℝ)) hb_pos hds_pos ht_kz hds_inc hpref_sum
  have hKn_eq : (Staged.flagK n : ℝ) = ∏ i : Fin (n - 1), (Staged.flagC n (i.val + 1) : ℝ) := by
    have hq := Staged.flagK_eq_prod_flagC_mul_flagTau (n := n) (m := n - 1) (r := 0) hn (by omega)
    have hτ : Staged.flagTau n 0 = 1 := by
      unfold Staged.flagTau
      have hempty : Finset.Icc (n - 0) (n - 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Nat.sub_zero, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.prod_empty]
    rw [hτ, mul_one] at hq
    exact_mod_cast hq
  have hc_pos : ∀ i : Fin (n - 1), (0 : ℝ) < (Staged.flagC n (i.val + 1) : ℝ) := fun i =>
    Staged.flagC_pos (Nat.succ_pos _) (by omega)
  have hc_prod_pos : 0 < ∏ i : Fin (n - 1), (Staged.flagC n (i.val + 1) : ℝ) :=
    Finset.prod_pos fun i _ => hc_pos i
  have hKn_pos : 0 < (Staged.flagK n : ℝ) := by rw [hKn_eq]; exact hc_prod_pos
  have hγ_eq : γ_prev = (∏ i : Fin (n - 1), (ds i : ℝ)) / (Staged.flagK n : ℝ) := by
    dsimp only [γ_prev]
    unfold Staged.gammaFromPool
    push_cast [← Finset.prod_div_distrib]
    rw [Finset.prod_div_distrib, ← hKn_eq]
  have hds_prod_pos : 0 < ∏ i : Fin (n - 1), (ds i : ℝ) := Finset.prod_pos fun i _ => hds_pos i
  have hγ_pos : 0 < γ_prev := by rw [hγ_eq]; exact div_pos hds_prod_pos hKn_pos
  have hγKn_le_t : γ_prev * (Staged.flagK n : ℝ) ≤ ∏ i : Fin (n - 1), t i := by
    rw [hγ_eq, div_mul_cancel₀ _ hKn_pos.ne']
    exact hprod_kz
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have hM_rpow_pos : 0 < M_n ^ (((n - k - 1 : ℕ) : ℝ) / (n : ℝ)) :=
    Real.rpow_pos_of_pos hM_pos _
  have h2_rpow_pos : 0 < (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hnk_rpow_pos : 0 < ((n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / (n : ℝ)) :=
    Real.rpow_pos_of_pos hnk_pos _
  have hpref_pos : 0 < pref := by
    dsimp only [pref]
    exact div_pos (by positivity) (mul_pos (mul_pos hγ_pos h2_rpow_pos) hnk_rpow_pos)
  refine ⟨hpref_pos, ?_⟩
  have hX1 := Staged.lemma_X1_mass hj t_sub ht_sub hF hη hd hsum_sub hprod_sub
  have hρ_le : Staged.classWeightShare u C ≤ d_div ^ 2 * th2 := by
    rw [hth2]
    calc Staged.classWeightShare u C
        ≤ d_div ^ 2 * (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq := hX1
      _ = d_div ^ 2 * ((2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq) := by ring
  have hamgm := prod_u_sq_div_q_W_le_sharp u hu k₀ hk₀ C hk_eq hk hkn hM_pos hM_bound hρ_le hd_lt_inv_n
  dsimp only at hamgm
  have hw_vR_eq : wNormSq q vR = M ^ 2 * W := by
    unfold wNormSq wInner W
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [u, vR]
    field_simp [hM_val_pos.ne']
  have hv_prod_sq : (∏ i : Fin n, (v i : ℝ)) ^ 2 = M ^ (2 * n) * ∏ i : Fin n, (u i) ^ 2 := by
    have hv_eq : (∏ i : Fin n, (v i : ℝ)) = M ^ n * ∏ i : Fin n, u i := by
      have hMp : M ^ n = ∏ _i : Fin n, M := by simp
      rw [hMp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [u]
      field_simp [hM_val_pos.ne']
    rw [hv_eq, mul_pow, ← pow_mul, mul_comm n 2, Finset.prod_pow]
  have hcov_1 : (∏ i : Fin (n - 1), t i) * (∏ i : Fin n, q i) * (M ^ 2 * W) = 1 := by
    rw [← hw_vR_eq]
    exact hcov_id
  have hcov_n :
      (∏ i : Fin (n - 1), t i) ^ n * (∏ i : Fin n, q i) ^ n * (M ^ (2 * n) * W ^ n) = 1 := by
    have h1 := congrArg (· ^ n) hcov_1
    have hp : (M ^ 2) ^ n = M ^ (2 * n) := (pow_mul M 2 n).symm
    rw [mul_pow, mul_pow, mul_pow, hp, one_pow] at h1
    nlinarith [h1]
  have hW_pos : 0 < W :=
    Finset.sum_pos (fun i _ => div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)) ⟨k₀, Finset.mem_univ k₀⟩
  have hq_prod_pos : 0 < ∏ i : Fin n, q i := Finset.prod_pos fun i _ => hq_pos i
  have hv_sq_mul_t :
      (∏ i : Fin n, (v i : ℝ)) ^ 2 * (∏ i : Fin (n - 1), t i) ^ n =
        (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) := by
    have hden_ne : (∏ i : Fin n, q i) ^ n * W ^ n ≠ 0 :=
      (mul_pos (pow_pos hq_prod_pos n) (pow_pos hW_pos n)).ne'
    rw [eq_div_iff hden_ne, hv_prod_sq]
    calc (M ^ (2 * n) * ∏ i : Fin n, (u i) ^ 2) * (∏ i : Fin (n - 1), t i) ^ n *
          ((∏ i : Fin n, q i) ^ n * W ^ n)
        = ((∏ i : Fin (n - 1), t i) ^ n * (∏ i : Fin n, q i) ^ n * (M ^ (2 * n) * W ^ n)) *
            (∏ i : Fin n, (u i) ^ 2) := by ring
      _ = 1 * (∏ i : Fin n, (u i) ^ 2) := by rw [hcov_n]
      _ = ∏ i : Fin n, (u i) ^ 2 := one_mul _
  have hγKn_pow_le : (γ_prev * (Staged.flagK n : ℝ)) ^ n ≤ (∏ i : Fin (n - 1), t i) ^ n :=
    pow_le_pow_left₀ (mul_pos hγ_pos hKn_pos).le hγKn_le_t n
  have hγKn_pow_pos : 0 < (γ_prev * (Staged.flagK n : ℝ)) ^ n :=
    pow_pos (mul_pos hγ_pos hKn_pos) n
  have hv_sq_le :
      (∏ i : Fin n, (v i : ℝ)) ^ 2 ≤
        (M_n ^ (n - k - 1) / ((γ_prev * (Staged.flagK n : ℝ)) ^ n * (2 : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ k)) *
          (((n : ℝ) - (k : ℝ)) * (d_div ^ 2 * th2) / ((k : ℝ) * (1 - d_div ^ 2 * th2))) ^ k := by
    have h1 : (∏ i : Fin n, (v i : ℝ)) ^ 2 * (γ_prev * (Staged.flagK n : ℝ)) ^ n ≤
        (∏ i : Fin n, (v i : ℝ)) ^ 2 * (∏ i : Fin (n - 1), t i) ^ n :=
      mul_le_mul_of_nonneg_left hγKn_pow_le (sq_nonneg _)
    have h2 : (∏ i : Fin n, (v i : ℝ)) ^ 2 ≤
        ((∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n)) /
          (γ_prev * (Staged.flagK n : ℝ)) ^ n := by
      rw [le_div_iff₀ hγKn_pow_pos, ← hv_sq_mul_t]
      exact h1
    have h3 := h2.trans (div_le_div_of_nonneg_right hamgm hγKn_pow_pos.le)
    have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
    rw [hnk_cast] at h3 ⊢
    refine h3.trans_eq ?_
    ring
  have hth2_pos : 0 < th2 := by rw [hth2]; positivity
  have hd_lt1 : d_div ^ 2 * th2 < 1 := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hinv_le1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn_ge1 (by positivity)
    linarith
  have hinner_pos :
      0 < ((n : ℝ) - (k : ℝ)) * (d_div ^ 2 * th2) / ((k : ℝ) * (1 - d_div ^ 2 * th2)) := by
    have : 0 < 1 - d_div ^ 2 * th2 := sub_pos.mpr hd_lt1
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  set inner : ℝ :=
    ((n : ℝ) - (k : ℝ)) * (d_div ^ 2 * th2) / ((k : ℝ) * (1 - d_div ^ 2 * th2))
  set inside : ℝ :=
    pref * (inner ^ ((k : ℝ) / (n : ℝ))) / (4 * (n : ℝ) ^ 2 * (Staged.flagK n : ℝ))
  have hinside_pos : 0 < inside := by
    dsimp only [inside]
    have : 0 < inner ^ ((k : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hinner_pos _
    positivity
  have hinside_pow :
      inside ^ n =
        (M_n ^ (n - k - 1) / ((γ_prev * (Staged.flagK n : ℝ)) ^ n * (2 : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ k)) *
          inner ^ k := by
    have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn.le
    have hM_pow : (M_n ^ (((n - k - 1 : ℕ) : ℝ) / (n : ℝ))) ^ n = M_n ^ (n - k - 1) := by
      rw [← Real.rpow_natCast (M_n ^ (((n - k - 1 : ℕ) : ℝ) / (n : ℝ))) n,
        ← Real.rpow_mul hM_pos.le, div_mul_cancel₀ _ hn_pos.ne', Real.rpow_natCast]
    have h2_pow : ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ))) ^ n = (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / (n : ℝ))) n,
        ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hn_pos.ne', Real.rpow_natCast]
    have hnk_pow : (((n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / (n : ℝ))) ^ n = ((n - k : ℕ) : ℝ) ^ k := by
      rw [← Real.rpow_natCast (((n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / (n : ℝ))) n,
        ← Real.rpow_mul hnk_pos.le, div_mul_cancel₀ _ hn_pos.ne', Real.rpow_natCast, hnk_cast]
    have hinner_pow : (inner ^ ((k : ℝ) / (n : ℝ))) ^ n = inner ^ k := by
      rw [← Real.rpow_natCast (inner ^ ((k : ℝ) / (n : ℝ))) n,
        ← Real.rpow_mul hinner_pos.le, div_mul_cancel₀ _ hn_pos.ne', Real.rpow_natCast]
    have hinside_simp :
        inside = (M_n ^ (((n - k - 1 : ℕ) : ℝ) / (n : ℝ)) /
            (γ_prev * (Staged.flagK n : ℝ) * (2 : ℝ) ^ ((k : ℝ) / (n : ℝ)) *
              ((n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / (n : ℝ)))) *
            (inner ^ ((k : ℝ) / (n : ℝ))) := by
      dsimp only [inside, pref]
      field_simp [hn_pos.ne', hγ_pos.ne', hKn_pos.ne', h2_rpow_pos.ne', hnk_rpow_pos.ne']
    rw [hinside_simp, mul_pow, hinner_pow, div_pow, hM_pow, mul_pow, mul_pow, mul_pow,
      h2_pow, hnk_pow]
  have hv_sq_le_inside : (∏ i : Fin n, (v i : ℝ)) ^ 2 ≤ inside ^ n := by
    rw [hinside_pow]
    exact hv_sq_le
  have hv_prod_pos : 0 < ∏ i : Fin n, (v i : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hv i)
  have hv_sq_pos : 0 < (∏ i : Fin n, (v i : ℝ)) ^ 2 := sq_pos_of_pos hv_prod_pos
  have hlog := Real.log_le_log hv_sq_pos hv_sq_le_inside
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [Staged.cast_speedProd_eq_prod]
  unfold Staged.U_bound
  linarith

private theorem prod_le_prod_fg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn := hf a (Finset.mem_insert_self a s)
    have ha_le := hfg a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs_le := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha_le hs_le hs_nn (ha_nn.trans ha_le)

private theorem prod_le_const_fg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfc : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card := by
  calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, c := prod_le_prod_fg s f (fun _ => c) hf hfc
    _ = c ^ s.card := Finset.prod_const c

/-- **Cell-Coupled Sharp `W`-Cancelled Inequality (`prod_u_sq_div_q_W_le_cell_sharp`):**
For any `r`-subset `J ⊆ Fin n` (`r = |J|`), exact `q_i^n` cancellation on `J` transforms
`(∏_{i ∈ J} q_i)^n * (∏_i u_i^2) / ((∏_i q_i)^n * W^n)` into
`(∏_{i ∈ J} u_i^2) * (∏_{i ∉ J} u_i^2 / q_i^n) / W^n`.
Under `ρ_hi < 1 / n` (giving `W ≥ (1/2) / (1 - ρ_C)`) and `2 * M_n ≤ 1`, maximizing
`|J ∩ Cᶜ|` at `a_max = min r e` (`e = n - k`) bounds the prefactor by
`2 ^ (e + r - a_max) * M_n ^ (e - a_max) / e ^ k`. -/
theorem prod_u_sq_div_q_W_le_cell_sharp {n k r : ℕ} (u : Fin n → ℝ)
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hr_eq : J.card = r)
    (hk : 0 < k) (hkn : k < n) {M_n ρ_hi : ℝ} (hM_pos : 0 < M_n) (hM_2le : 2 * M_n ≤ 1)
    (hM_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (speedWeight x) ^ n ≤ M_n)
    (hρ_le : Staged.classWeightShare u C ≤ ρ_hi) (hρ_lt_inv_n : ρ_hi < 1 / (n : ℝ)) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let W : ℝ := ∑ i : Fin n, (u i) ^ 2 / q i
    let e : ℕ := n - k
    let a := min r e
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      ((2 : ℝ) ^ (e + r - a) * M_n ^ (e - a) / (e : ℝ) ^ k) *
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
  intro q W e a_max
  have hC_pos : 0 < C.card := hk_eq ▸ hk
  rcases Finset.card_pos.mp hC_pos with ⟨iC, hiC⟩
  have hCc_card : Cᶜ.card = e := by rw [Finset.card_compl, Fintype.card_fin, hk_eq]
  have hCc_pos : 0 < Cᶜ.card := by rw [hCc_card]; dsimp [e]; omega
  rcases Finset.card_pos.mp hCc_pos with ⟨iCc, hiCc⟩
  have hρC_bounds : 0 < Staged.classWeightShare u C ∧ Staged.classWeightShare u C < 1 :=
    Staged.classWeightShare_bounds u hu C ⟨iC, hiC⟩ ⟨iCc, hiCc⟩
  set ρ_C : ℝ := Staged.classWeightShare u C
  have hq_ge1 : ∀ i : Fin n, 1 ≤ q i := fun i => one_le_speedWeight (hu i).1.le (hu i).2
  have hq_le2 : ∀ i : Fin n, q i ≤ 2 := fun i => speedWeight_le_two (hu i).1 (hu i).2
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
  have hqk0 : q k₀ = 2 := by
    change speedWeight (u k₀) = 2
    rw [hk₀]; unfold speedWeight; norm_num
  let w : Fin n → ℝ := fun i => (u i) ^ 2 / q i
  have hw_pos : ∀ i : Fin n, 0 < w i := fun i => div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)
  have hw_le_half : ∀ i : Fin n, w i ≤ 1 / 2 := by
    intro i; dsimp [w]
    rw [div_le_div_iff₀ (hq_pos i) (by norm_num)]
    have hq_eq : q i = 1 + 2 * u i - (u i) ^ 2 := rfl
    nlinarith [(hu i).1, (hu i).2]
  have hwk0 : w k₀ = 1 / 2 := by dsimp [w]; rw [hk₀, hqk0]; norm_num
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => hw_pos i) ⟨k₀, Finset.mem_univ k₀⟩
  have hW_le : W ≤ (n : ℝ) / 2 := by
    calc W = ∑ i : Fin n, w i := rfl
      _ ≤ ∑ _i : Fin n, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => hw_le_half i
      _ = (n : ℝ) / 2 := by simp; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0_not_mem_C : k₀ ∉ C := by
    intro hk0C
    have hwk0_le_C : w k₀ ≤ ∑ i ∈ C, w i :=
      Finset.single_le_sum (fun i _ => (hw_pos i).le) hk0C
    have hshare_eq : ρ_C = (∑ i ∈ C, w i) / W := rfl
    have hshare_ge : 1 / (n : ℝ) ≤ ρ_C := by
      have h1 : (1 / (n : ℝ)) * W ≤ 1 / 2 := by
        calc (1 / (n : ℝ)) * W ≤ (1 / (n : ℝ)) * ((n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hW_le (by positivity)
          _ = 1 / 2 := by field_simp [hn_pos.ne']
      rw [hshare_eq, le_div_iff₀ hW_pos]
      linarith [hwk0, hwk0_le_C]
    linarith [hρ_le, hρ_lt_inv_n]
  have hk0_mem_Cc : k₀ ∈ Cᶜ := Finset.mem_compl.mpr hk0_not_mem_C
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hρ_lt : ρ_hi < 1 := by
    have : 1 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    linarith
  have hX_eq : ∑ i ∈ C, w i = ρ_C * W := by
    change (∑ i ∈ C, (u i) ^ 2 / q i) = ((∑ i ∈ C, (u i) ^ 2 / q i) / W) * W
    rw [div_mul_cancel₀ _ hW_pos.ne']
  have hY_eq : ∑ i ∈ Cᶜ, w i = (1 - ρ_C) * W := by
    have htot := (Finset.sum_compl_add_sum C w).symm
    have h1 : W = ∑ i ∈ Cᶜ, w i + ρ_C * W := by rw [← hX_eq]; exact htot
    linarith
  have ham_C : ∏ i ∈ C, w i ≤ (ρ_C * W / (k : ℝ)) ^ k := by
    have h1 := prod_le_avg_pow_fg C ⟨iC, hiC⟩ w (fun i _ => (hw_pos i).le)
    rw [hk_eq, hX_eq] at h1
    exact h1
  have hY_ge_half : (1 / 2 : ℝ) ≤ ∑ i ∈ Cᶜ, w i := by
    rw [← hwk0]
    exact Finset.single_le_sum (fun i _ => (hw_pos i).le) hk0_mem_Cc
  have hY_pow_ge : (1 / 2 : ℝ) ^ e ≤ ((1 - ρ_C) * W) ^ e := by
    rw [← hY_eq]
    exact pow_le_pow_left₀ (by norm_num) hY_ge_half e
  -- Step 1: exact `q_i^n` cancellation on `J`
  let rOut : Fin n → ℝ := fun i => (u i) ^ 2 / (q i) ^ n
  have hrOut_pos : ∀ i : Fin n, 0 < rOut i := fun i =>
    div_pos (sq_pos_of_pos (hu i).1) (pow_pos (hq_pos i) n)
  have hq_split : (∏ i : Fin n, q i) ^ n = (∏ i ∈ J, (q i) ^ n) * (∏ i ∈ Jᶜ, (q i) ^ n) := by
    have h1 : (∏ i : Fin n, q i) = (∏ i ∈ J, q i) * (∏ i ∈ Jᶜ, q i) := by
      rw [mul_comm]; exact (Finset.prod_compl_mul_prod J q).symm
    rw [h1, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  have hcancel_q :
      (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
        ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)) / W ^ n := by
    have hu_split : (∏ i : Fin n, (u i) ^ 2) = (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2) := by
      rw [mul_comm]; exact (Finset.prod_compl_mul_prod J (fun i => (u i) ^ 2)).symm
    have hrOut_eq : ∏ i ∈ Jᶜ, rOut i = (∏ i ∈ Jᶜ, (u i) ^ 2) / (∏ i ∈ Jᶜ, (q i) ^ n) := by
      dsimp [rOut]; rw [Finset.prod_div_distrib]
    have hqJ_eq : (∏ j ∈ J, q j) ^ n = ∏ i ∈ J, (q i) ^ n := (Finset.prod_pow J n q).symm
    have hqJ_ne : (∏ i ∈ J, (q i) ^ n) ≠ 0 := (Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne'
    have hqJc_ne : (∏ i ∈ Jᶜ, (q i) ^ n) ≠ 0 := (Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne'
    have hW_ne : W ^ n ≠ 0 := (pow_pos hW_pos n).ne'
    rw [hu_split, hq_split, hrOut_eq, hqJ_eq]
    field_simp [hqJ_ne, hqJc_ne, hW_ne]
  -- Step 2: partition `J` and `Jᶜ` by `C` and `Cᶜ`
  let JC := J ∩ C
  let JCc := J ∩ Cᶜ
  let JcC := Jᶜ ∩ C
  let JcCc := Jᶜ ∩ Cᶜ
  have hJ_part : ∀ f : Fin n → ℝ, ∏ i ∈ J, f i = (∏ i ∈ JC, f i) * (∏ i ∈ JCc, f i) := fun f => by
    have h := (Finset.prod_filter_mul_prod_filter_not J (fun i => i ∈ C) f).symm
    have h1 : J.filter (fun i => i ∈ C) = JC := by ext x; simp [JC]
    have h2 : J.filter (fun i => i ∉ C) = JCc := by
      ext x; simp [JCc, Finset.mem_inter, Finset.mem_compl]
    rwa [h1, h2] at h
  have hJc_part : ∀ f : Fin n → ℝ, ∏ i ∈ Jᶜ, f i = (∏ i ∈ JcC, f i) * (∏ i ∈ JcCc, f i) := fun f => by
    have h := (Finset.prod_filter_mul_prod_filter_not Jᶜ (fun i => i ∈ C) f).symm
    have h1 : Jᶜ.filter (fun i => i ∈ C) = JcC := by ext x; simp [JcC]
    have h2 : Jᶜ.filter (fun i => i ∉ C) = JcCc := by
      ext x; simp [JcCc, Finset.mem_inter, Finset.mem_compl]
    rwa [h1, h2] at h
  have hC_part : ∀ f : Fin n → ℝ, ∏ i ∈ C, f i = (∏ i ∈ JC, f i) * (∏ i ∈ JcC, f i) := fun f => by
    have h := (Finset.prod_filter_mul_prod_filter_not C (fun i => i ∈ J) f).symm
    have h1 : C.filter (fun i => i ∈ J) = JC := by ext x; simp [JC, and_comm]
    have h2 : C.filter (fun i => i ∉ J) = JcC := by
      ext x; simp [JcC, Finset.mem_inter, Finset.mem_compl, and_comm]
    rwa [h1, h2] at h
  have hJC_le : ∏ i ∈ JC, (u i) ^ 2 ≤ (2 : ℝ) ^ JC.card * ∏ i ∈ JC, w i := by
    have h1 : ∏ i ∈ JC, (u i) ^ 2 = ∏ i ∈ JC, (q i * w i) :=
      Finset.prod_congr rfl fun i _ => by dsimp [w]; field_simp [(hq_pos i).ne']
    rw [h1, Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (hw_pos i).le)
    exact prod_le_const_fg JC q 2 (fun i _ => (hq_pos i).le) (fun i _ => hq_le2 i)
  have hJcC_le : ∏ i ∈ JcC, rOut i ≤ ∏ i ∈ JcC, w i := by
    refine prod_le_prod_fg JcC rOut w (fun i _ => (hrOut_pos i).le) fun i _ => ?_
    dsimp [rOut, w]
    have hqn1 : 1 ≤ (q i) ^ (n - 1) := one_le_pow₀ (hq_ge1 i)
    have hsplit : (q i) ^ n = q i * (q i) ^ (n - 1) := by
      have : n = n - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
      conv_lhs => rw [this, pow_succ']
    rw [hsplit, ← div_div]
    exact div_le_self (div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)).le hqn1
  have hJCc_le1 : ∏ i ∈ JCc, (u i) ^ 2 ≤ 1 := by
    have h1 : ∏ i ∈ JCc, (u i) ^ 2 ≤ (1 : ℝ) ^ JCc.card :=
      prod_le_const_fg JCc (fun i => (u i) ^ 2) 1 (fun i _ => sq_nonneg (u i))
        (fun i _ => pow_le_one₀ (hu i).1.le (hu i).2)
    simpa using h1
  have hJcCc_le : ∏ i ∈ JcCc, rOut i ≤ M_n ^ JcCc.card :=
    prod_le_const_fg JcCc rOut M_n (fun i _ => (hrOut_pos i).le)
      (fun i _ => hM_bound (u i) (hu i).1 (hu i).2)
  -- Cardinality relations: `JC.card + JCc.card = r`, `JCc.card + JcCc.card = e`
  have hcard_J : JC.card + JCc.card = r := by
    have hdisj : Disjoint JC JCc := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).2) (Finset.mem_inter.mp hx1).2
    have hun : JC ∪ JCc = J := by
      ext x; simp only [JC, JCc, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun, hr_eq]
  have hcard_Cc : JCc.card + JcCc.card = e := by
    have hdisj : Disjoint JCc JcCc := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).1) (Finset.mem_inter.mp hx1).1
    have hun : JCc ∪ JcCc = Cᶜ := by
      ext x; simp only [JCc, JcCc, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun, hCc_card]
  have ha_le_max : JCc.card ≤ a_max := by dsimp [a_max]; exact le_min (by omega) (by omega)
  have h2M_pow : (2 : ℝ) ^ JC.card * M_n ^ JcCc.card ≤ (2 : ℝ) ^ (r - a_max) * M_n ^ (e - a_max) := by
    have hJC_eq : JC.card = (r - a_max) + (a_max - JCc.card) := by omega
    have hJcCc_eq : JcCc.card = (e - a_max) + (a_max - JCc.card) := by omega
    rw [hJC_eq, hJcCc_eq, pow_add, pow_add]
    have hrearr :
        ((2 : ℝ) ^ (r - a_max) * (2 : ℝ) ^ (a_max - JCc.card)) *
          (M_n ^ (e - a_max) * M_n ^ (a_max - JCc.card)) =
          ((2 : ℝ) ^ (r - a_max) * M_n ^ (e - a_max)) * (2 * M_n) ^ (a_max - JCc.card) := by
      rw [mul_pow]; ring
    rw [hrearr]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hM_2le)
  have hnum_le :
      (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i) ≤
        ((2 : ℝ) ^ (r - a_max) * M_n ^ (e - a_max)) * (ρ_C * W / (k : ℝ)) ^ k := by
    rw [hJ_part, hJc_part]
    have hrearr :
        ((∏ i ∈ JC, (u i) ^ 2) * (∏ i ∈ JCc, (u i) ^ 2)) *
          ((∏ i ∈ JcC, rOut i) * (∏ i ∈ JcCc, rOut i)) =
          ((∏ i ∈ JC, (u i) ^ 2) * (∏ i ∈ JcC, rOut i)) *
            ((∏ i ∈ JCc, (u i) ^ 2) * (∏ i ∈ JcCc, rOut i)) := by ring
    rw [hrearr]
    have hC_comb :
        (∏ i ∈ JC, (u i) ^ 2) * (∏ i ∈ JcC, rOut i) ≤ (2 : ℝ) ^ JC.card * ∏ i ∈ C, w i := by
      calc (∏ i ∈ JC, (u i) ^ 2) * (∏ i ∈ JcC, rOut i)
          ≤ ((2 : ℝ) ^ JC.card * ∏ i ∈ JC, w i) * (∏ i ∈ JcC, w i) :=
            mul_le_mul hJC_le hJcC_le (Finset.prod_nonneg fun i _ => (hrOut_pos i).le)
              (mul_nonneg (pow_nonneg (by norm_num) _) (Finset.prod_nonneg fun i _ => (hw_pos i).le))
        _ = (2 : ℝ) ^ JC.card * ((∏ i ∈ JC, w i) * (∏ i ∈ JcC, w i)) := by ring
        _ = (2 : ℝ) ^ JC.card * ∏ i ∈ C, w i := by rw [← hC_part w]
    have hCc_comb :
        (∏ i ∈ JCc, (u i) ^ 2) * (∏ i ∈ JcCc, rOut i) ≤ M_n ^ JcCc.card := by
      calc (∏ i ∈ JCc, (u i) ^ 2) * (∏ i ∈ JcCc, rOut i)
          ≤ 1 * M_n ^ JcCc.card :=
            mul_le_mul hJCc_le1 hJcCc_le (Finset.prod_nonneg fun i _ => (hrOut_pos i).le) zero_le_one
        _ = M_n ^ JcCc.card := one_mul _
    calc ((∏ i ∈ JC, (u i) ^ 2) * (∏ i ∈ JcC, rOut i)) *
          ((∏ i ∈ JCc, (u i) ^ 2) * (∏ i ∈ JcCc, rOut i))
        ≤ ((2 : ℝ) ^ JC.card * ∏ i ∈ C, w i) * M_n ^ JcCc.card :=
          mul_le_mul hC_comb hCc_comb
            (mul_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg (u i))
              (Finset.prod_nonneg fun i _ => (hrOut_pos i).le))
            (mul_nonneg (pow_nonneg (by norm_num) _) (Finset.prod_nonneg fun i _ => (hw_pos i).le))
      _ = ((2 : ℝ) ^ JC.card * M_n ^ JcCc.card) * (∏ i ∈ C, w i) := by ring
      _ ≤ ((2 : ℝ) ^ (r - a_max) * M_n ^ (e - a_max)) * (ρ_C * W / (k : ℝ)) ^ k :=
          mul_le_mul h2M_pow ham_C (Finset.prod_nonneg fun i _ => (hw_pos i).le) (by positivity)
  have h1ρ_pos : 0 < 1 - ρ_C := sub_pos.mpr hρC_bounds.2
  have h1ρ_e_pos : 0 < (1 - ρ_C) ^ e := pow_pos h1ρ_pos e
  have h1ρ_k_pos : 0 < (1 - ρ_C) ^ k := pow_pos h1ρ_pos k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have he_pos : (0 : ℝ) < (e : ℝ) := by dsimp [e]; exact Nat.cast_pos.mpr (by omega)
  have h1ρhi_pos : 0 < 1 - ρ_hi := sub_pos.mpr hρ_lt
  have hden_ge : (1 / 2 : ℝ) ^ e * W ^ k / (1 - ρ_C) ^ e ≤ W ^ n := by
    have hW_pow : W ^ n = W ^ e * W ^ k := by rw [← pow_add]; congr 1; dsimp [e]; omega
    rw [div_le_iff₀ h1ρ_e_pos, hW_pow]
    calc (1 / 2 : ℝ) ^ e * W ^ k ≤ ((1 - ρ_C) * W) ^ e * W ^ k :=
          mul_le_mul_of_nonneg_right hY_pow_ge (pow_nonneg hW_pos.le k)
      _ = W ^ e * W ^ k * (1 - ρ_C) ^ e := by rw [mul_pow]; ring
  have hden_lhs_pos : 0 < (1 / 2 : ℝ) ^ e * W ^ k / (1 - ρ_C) ^ e := by positivity
  have hstep1 := div_le_div₀
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hM_pos.le _))
      (pow_nonneg (div_nonneg (mul_nonneg hρC_bounds.1.le hW_pos.le) hk_pos.le) _))
    hnum_le hden_lhs_pos hden_ge
  have h2_split : (2 : ℝ) ^ (e + r - a_max) = (2 : ℝ) ^ e * (2 : ℝ) ^ (r - a_max) := by
    rw [← pow_add]; congr 1; dsimp [a_max]; omega
  have hstep2 :
      (((2 : ℝ) ^ (r - a_max) * M_n ^ (e - a_max)) * (ρ_C * W / (k : ℝ)) ^ k) /
          ((1 / 2 : ℝ) ^ e * W ^ k / (1 - ρ_C) ^ e) =
        ((2 : ℝ) ^ (e + r - a_max) * M_n ^ (e - a_max) / (e : ℝ) ^ k) *
          ((1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k) := by
    rw [h2_split]
    simp only [one_div, inv_pow, div_pow, mul_pow]
    field_simp [hW_pos.ne', hk_pos.ne', he_pos.ne', h1ρ_pos.ne']
  have hratio_mono : ρ_C / (1 - ρ_C) ≤ ρ_hi / (1 - ρ_hi) :=
    Staged.div_one_sub_mono hρC_bounds.1.le hρ_le hρ_lt
  have h1ρ_pow_le1 : (1 - ρ_C) ^ e ≤ 1 := pow_le_one₀ h1ρ_pos.le (by linarith [hρC_bounds.1])
  have h1ρ_k_le1 : (1 - ρ_C) ^ k ≤ 1 := pow_le_one₀ h1ρ_pos.le (by linarith [hρC_bounds.1])
  have hbase_le :
      (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) ≤ (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi)) := by
    rw [show (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) = ((e : ℝ) / (k : ℝ)) * (ρ_C / (1 - ρ_C)) by
        field_simp [hk_pos.ne', h1ρ_pos.ne'],
      show (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi)) = ((e : ℝ) / (k : ℝ)) * (ρ_hi / (1 - ρ_hi)) by
        field_simp [hk_pos.ne', h1ρhi_pos.ne']]
    exact mul_le_mul_of_nonneg_left hratio_mono (div_pos he_pos hk_pos).le
  have hbase_nn : 0 ≤ (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) :=
    div_nonneg (mul_nonneg he_pos.le hρC_bounds.1.le) (mul_nonneg hk_pos.le h1ρ_pos.le)
  have hterm0_nn : 0 ≤ ((e : ℝ) * ρ_C / (k : ℝ)) ^ k :=
    pow_nonneg (div_nonneg (mul_nonneg he_pos.le hρC_bounds.1.le) hk_pos.le) k
  have hk_term_le :
      (1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
    have h1 : (1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤
        1 * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_right h1ρ_pow_le1 hterm0_nn
    have h2 : ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤
        ((e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))) ^ k := by
      rw [show (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) =
          ((e : ℝ) * ρ_C / (k : ℝ)) / (1 - ρ_C) by field_simp [hk_pos.ne', h1ρ_pos.ne']]
      conv_rhs => rw [div_pow]
      exact (le_div_iff₀ h1ρ_k_pos).mpr (mul_le_of_le_one_right hterm0_nn h1ρ_k_le1)
    have h3 : ((e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))) ^ k ≤
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k :=
      pow_le_pow_left₀ hbase_nn hbase_le k
    linarith
  rw [hcancel_q]
  calc ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)) / W ^ n
      ≤ (((2 : ℝ) ^ (r - a_max) * M_n ^ (e - a_max)) * (ρ_C * W / (k : ℝ)) ^ k) /
          ((1 / 2 : ℝ) ^ e * W ^ k / (1 - ρ_C) ^ e) := hstep1
    _ = ((2 : ℝ) ^ (e + r - a_max) * M_n ^ (e - a_max) / (e : ℝ) ^ k) *
          ((1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k) := hstep2
    _ ≤ ((2 : ℝ) ^ (e + r - a_max) * M_n ^ (e - a_max) / (e : ℝ) ^ k) *
          (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k :=
        mul_le_mul_of_nonneg_left hk_term_le (by positivity)

/-- **Cell-Coupled Fallback AM-GM Inequality (`prod_u_sq_div_q_W_le_cell_amgm`):**
For any `r`-subset `J ⊆ Fin n` (`r = |J|`) and any `ρ_hi < 1` (without requiring `ρ_hi < 1/n`):
`(∏_{j ∈ J} q_j)^n * (∏_i u_i^2) / ((∏_i q_i)^n * W^n) ≤ (2 ^ r / e ^ n) * (e * ρ_hi / (k * (1 - ρ_hi)))^k`. -/
theorem prod_u_sq_div_q_W_le_cell_amgm {n k r : ℕ} (u : Fin n → ℝ)
    (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (_hk₀ : u k₀ = 1)
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hr_eq : J.card = r)
    (hk : 0 < k) (hkn : k < n) {ρ_hi : ℝ}
    (hρ_le : Staged.classWeightShare u C ≤ ρ_hi) (hρ_lt : ρ_hi < 1) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let W : ℝ := ∑ i : Fin n, (u i) ^ 2 / q i
    let e : ℕ := n - k
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      ((2 : ℝ) ^ r / (e : ℝ) ^ n) * (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
  intro q W e
  have hC_pos : 0 < C.card := hk_eq ▸ hk
  rcases Finset.card_pos.mp hC_pos with ⟨iC, hiC⟩
  have hCc_card : Cᶜ.card = e := by rw [Finset.card_compl, Fintype.card_fin, hk_eq]
  have hCc_pos : 0 < Cᶜ.card := by rw [hCc_card]; dsimp [e]; omega
  rcases Finset.card_pos.mp hCc_pos with ⟨iCc, hiCc⟩
  have hρC_bounds : 0 < Staged.classWeightShare u C ∧ Staged.classWeightShare u C < 1 :=
    Staged.classWeightShare_bounds u hu C ⟨iC, hiC⟩ ⟨iCc, hiCc⟩
  set ρ_C : ℝ := Staged.classWeightShare u C
  have hq_ge1 : ∀ i : Fin n, 1 ≤ q i := fun i => one_le_speedWeight (hu i).1.le (hu i).2
  have hq_le2 : ∀ i : Fin n, q i ≤ 2 := fun i => speedWeight_le_two (hu i).1 (hu i).2
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
  let w : Fin n → ℝ := fun i => (u i) ^ 2 / q i
  have hw_pos : ∀ i : Fin n, 0 < w i := fun i => div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => hw_pos i) ⟨k₀, Finset.mem_univ k₀⟩
  have hX_eq : ∑ i ∈ C, w i = ρ_C * W := by
    change (∑ i ∈ C, (u i) ^ 2 / q i) = ((∑ i ∈ C, (u i) ^ 2 / q i) / W) * W
    rw [div_mul_cancel₀ _ hW_pos.ne']
  have hY_eq : ∑ i ∈ Cᶜ, w i = (1 - ρ_C) * W := by
    have htot := (Finset.sum_compl_add_sum C w).symm
    have h1 : W = ∑ i ∈ Cᶜ, w i + ρ_C * W := by rw [← hX_eq]; exact htot
    linarith
  have ham_C : ∏ i ∈ C, w i ≤ (ρ_C * W / (k : ℝ)) ^ k := by
    have h1 := prod_le_avg_pow_fg C ⟨iC, hiC⟩ w (fun i _ => (hw_pos i).le)
    rw [hk_eq, hX_eq] at h1; exact h1
  have ham_Cc : ∏ i ∈ Cᶜ, w i ≤ ((1 - ρ_C) * W / (e : ℝ)) ^ e := by
    have h1 := prod_le_avg_pow_fg Cᶜ ⟨iCc, hiCc⟩ w (fun i _ => (hw_pos i).le)
    rw [hCc_card, hY_eq] at h1; exact h1
  have hw_prod_split : (∏ i : Fin n, w i) = (∏ i ∈ Cᶜ, w i) * ∏ i ∈ C, w i :=
    (Finset.prod_compl_mul_prod C w).symm
  have hw_prod_le :
      ∏ i : Fin n, w i ≤ ((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k := by
    rw [hw_prod_split]
    exact mul_le_mul ham_Cc ham_C (Finset.prod_nonneg fun i _ => (hw_pos i).le) (by
      have : 0 ≤ 1 - ρ_C := by linarith [hρC_bounds.2]
      positivity)
  have hqJ_le : ∏ j ∈ J, q j ≤ (2 : ℝ) ^ r := by
    rw [← hr_eq]
    exact prod_le_const_fg J q 2 (fun j _ => (hq_pos j).le) (fun j _ => hq_le2 j)
  have hn_pos : 0 < n := by omega
  let rOut : Fin n → ℝ := fun i => (u i) ^ 2 / (q i) ^ n
  have hrOut_pos : ∀ i : Fin n, 0 < rOut i := fun i =>
    div_pos (sq_pos_of_pos (hu i).1) (pow_pos (hq_pos i) n)
  have hq_split : (∏ i : Fin n, q i) ^ n = (∏ i ∈ J, (q i) ^ n) * (∏ i ∈ Jᶜ, (q i) ^ n) := by
    have h1 : (∏ i : Fin n, q i) = (∏ i ∈ J, q i) * (∏ i ∈ Jᶜ, q i) := by
      rw [mul_comm]; exact (Finset.prod_compl_mul_prod J q).symm
    rw [h1, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  have hcancel_q :
      (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
        ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)) / W ^ n := by
    have hu_split : (∏ i : Fin n, (u i) ^ 2) = (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2) := by
      rw [mul_comm]; exact (Finset.prod_compl_mul_prod J (fun i => (u i) ^ 2)).symm
    have hrOut_eq : ∏ i ∈ Jᶜ, rOut i = (∏ i ∈ Jᶜ, (u i) ^ 2) / (∏ i ∈ Jᶜ, (q i) ^ n) := by
      dsimp [rOut]; rw [Finset.prod_div_distrib]
    have hqJ_eq : (∏ j ∈ J, q j) ^ n = ∏ i ∈ J, (q i) ^ n := (Finset.prod_pow J n q).symm
    have hqJ_ne : (∏ i ∈ J, (q i) ^ n) ≠ 0 := (Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne'
    have hqJc_ne : (∏ i ∈ Jᶜ, (q i) ^ n) ≠ 0 := (Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne'
    have hW_ne : W ^ n ≠ 0 := (pow_pos hW_pos n).ne'
    rw [hu_split, hq_split, hrOut_eq, hqJ_eq]
    field_simp [hqJ_ne, hqJc_ne, hW_ne]
  have hnum_le_w :
      (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i) ≤ (2 : ℝ) ^ r * ∏ i : Fin n, w i := by
    have h1 : ∏ i ∈ J, (u i) ^ 2 ≤ (2 : ℝ) ^ r * ∏ i ∈ J, w i := by
      have ha : ∏ i ∈ J, (u i) ^ 2 = ∏ i ∈ J, (q i * w i) :=
        Finset.prod_congr rfl fun i _ => by dsimp [w]; field_simp [(hq_pos i).ne']
      rw [ha, Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right hqJ_le (Finset.prod_nonneg fun i _ => (hw_pos i).le)
    have h2 : ∏ i ∈ Jᶜ, rOut i ≤ ∏ i ∈ Jᶜ, w i := by
      refine prod_le_prod_fg Jᶜ rOut w (fun i _ => (hrOut_pos i).le) fun i _ => ?_
      dsimp [rOut, w]
      have hqn1 : 1 ≤ (q i) ^ (n - 1) := one_le_pow₀ (hq_ge1 i)
      have hsp : (q i) ^ n = q i * (q i) ^ (n - 1) := by
        have : n = n - 1 + 1 := (Nat.sub_add_cancel hn_pos).symm
        conv_lhs => rw [this, pow_succ']
      rw [hsp, ← div_div]
      exact div_le_self (div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)).le hqn1
    calc (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)
        ≤ ((2 : ℝ) ^ r * ∏ i ∈ J, w i) * ∏ i ∈ Jᶜ, w i :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => (hrOut_pos i).le)
            (mul_nonneg (pow_nonneg (by norm_num) r) (Finset.prod_nonneg fun i _ => (hw_pos i).le))
      _ = (2 : ℝ) ^ r * ((∏ i ∈ Jᶜ, w i) * ∏ i ∈ J, w i) := by ring
      _ = (2 : ℝ) ^ r * ∏ i : Fin n, w i := by rw [(Finset.prod_compl_mul_prod J w).symm]
  have he_pos : (0 : ℝ) < (e : ℝ) := by dsimp [e]; exact Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1ρ_pos : 0 < 1 - ρ_C := sub_pos.mpr hρC_bounds.2
  have h1ρhi_pos : 0 < 1 - ρ_hi := sub_pos.mpr hρ_lt
  have he_pow_add : (e : ℝ) ^ n = (e : ℝ) ^ e * (e : ℝ) ^ k := by
    rw [← pow_add]; congr 1; dsimp [e]; omega
  have hW_pow_add : W ^ n = W ^ e * W ^ k := by
    rw [← pow_add]; congr 1; dsimp [e]; omega
  have hstep1 :
      ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, rOut i)) / W ^ n ≤
        ((2 : ℝ) ^ r * (((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k)) / W ^ n :=
    div_le_div_of_nonneg_right
      (hnum_le_w.trans (mul_le_mul_of_nonneg_left hw_prod_le (pow_nonneg (by norm_num) r)))
      (pow_pos hW_pos n).le
  have hstep2 :
      ((2 : ℝ) ^ r * (((1 - ρ_C) * W / (e : ℝ)) ^ e * (ρ_C * W / (k : ℝ)) ^ k)) / W ^ n =
        ((2 : ℝ) ^ r / (e : ℝ) ^ n) * ((1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k) := by
    simp only [div_pow, mul_pow]
    rw [hW_pow_add, he_pow_add]
    field_simp [he_pos.ne', hk_pos.ne', hW_pos.ne']
  have h1ρ_pow_le1 : (1 - ρ_C) ^ e ≤ 1 := pow_le_one₀ h1ρ_pos.le (by linarith [hρC_bounds.1])
  have h1ρ_k_pos : 0 < (1 - ρ_C) ^ k := pow_pos h1ρ_pos k
  have h1ρ_k_le1 : (1 - ρ_C) ^ k ≤ 1 := pow_le_one₀ h1ρ_pos.le (by linarith [hρC_bounds.1])
  have hratio_mono : ρ_C / (1 - ρ_C) ≤ ρ_hi / (1 - ρ_hi) :=
    Staged.div_one_sub_mono hρC_bounds.1.le hρ_le hρ_lt
  have hbase_le :
      (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) ≤ (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi)) := by
    rw [show (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) = ((e : ℝ) / (k : ℝ)) * (ρ_C / (1 - ρ_C)) by
        field_simp [hk_pos.ne', h1ρ_pos.ne'],
      show (e : ℝ) * ρ_hi / ((k : ℝ) * (1 - ρ_hi)) = ((e : ℝ) / (k : ℝ)) * (ρ_hi / (1 - ρ_hi)) by
        field_simp [hk_pos.ne', h1ρhi_pos.ne']]
    exact mul_le_mul_of_nonneg_left hratio_mono (div_pos he_pos hk_pos).le
  have hbase_nn : 0 ≤ (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) :=
    div_nonneg (mul_nonneg he_pos.le hρC_bounds.1.le) (mul_nonneg hk_pos.le h1ρ_pos.le)
  have hterm0_nn : 0 ≤ ((e : ℝ) * ρ_C / (k : ℝ)) ^ k :=
    pow_nonneg (div_nonneg (mul_nonneg he_pos.le hρC_bounds.1.le) hk_pos.le) k
  have hk_term_le :
      (1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k := by
    have h1 : (1 - ρ_C) ^ e * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤
        1 * ((e : ℝ) * ρ_C / (k : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_right h1ρ_pow_le1 hterm0_nn
    have h2 : ((e : ℝ) * ρ_C / (k : ℝ)) ^ k ≤
        ((e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))) ^ k := by
      rw [show (e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C)) =
          ((e : ℝ) * ρ_C / (k : ℝ)) / (1 - ρ_C) by field_simp [hk_pos.ne', h1ρ_pos.ne']]
      conv_rhs => rw [div_pow]
      exact (le_div_iff₀ h1ρ_k_pos).mpr (mul_le_of_le_one_right hterm0_nn h1ρ_k_le1)
    have h3 : ((e : ℝ) * ρ_C / ((k : ℝ) * (1 - ρ_C))) ^ k ≤
        (((e : ℝ) * ρ_hi) / ((k : ℝ) * (1 - ρ_hi))) ^ k :=
      pow_le_pow_left₀ hbase_nn hbase_le k
    linarith
  rw [hcancel_q]
  exact hstep1.trans_eq hstep2 |>.trans (mul_le_mul_of_nonneg_left hk_term_le (by positivity))

private theorem prod_tail_pos_of_covol {n m r : ℕ} (hmr : m + r = n - 1)
    (q : Fin n → ℝ) (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q (bStar i)) :
    (0 : ℝ) < ∏ l : Fin r, wNormSq q (bStar ⟨m + l.1, by omega⟩) :=
  Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩

private theorem prod_head_tail_eq {n m r : ℕ} (hmr : m + r = n - 1)
    (q : Fin n → ℝ) (bStar : Fin (n - 1) → (Fin n → ℝ)) :
    (∏ i : Fin (n - 1), wNormSq q (bStar i)) =
      (∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) *
      (∏ l : Fin r, wNormSq q (bStar ⟨m + l.1, by omega⟩)) := by
  have h1 : (∏ i : Fin (n - 1), wNormSq q (bStar i)) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => i.1 < m), wNormSq q (bStar i)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => ¬ i.1 < m), wNormSq q (bStar i)) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (n - 1) => i.1 < m) (fun i => wNormSq q (bStar i))).symm
  rw [h1]
  congr 1
  · symm
    refine Finset.prod_bij (fun i _ => (⟨i.1, by omega⟩ : Fin (n - 1)))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  · symm
    refine Finset.prod_bij (fun l _ => (⟨m + l.1, by omega⟩ : Fin (n - 1)))
      (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun a _ b _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun j hj => by
        have hj' := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ => rfl)

private theorem kz_prod_head_ge_of_pooled {n m r : ℕ} (hmr : m + r = n - 1)
    (q : Fin n → ℝ) (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q (bStar i))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq q (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq q (bStar ⟨i.1 + 1, by omega⟩))
    (Fs ds : Fin m → ℚ) (hpool : Staged.checkPool Fs ds = true)
    (hsat : ∀ j : Fin m,
      (Fs j : ℝ) ≤ ∑ i ∈ Finset.Iic j, wNormSq q (bStar ⟨i.1, by omega⟩)) :
    (0 : ℝ) < ∏ i : Fin m, (ds i : ℝ) ∧
      ∏ i : Fin m, (ds i : ℝ) ≤ ∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩) := by
  rcases (Staged.checkPool_iff Fs ds).mp hpool with ⟨hds_pos, hds_kz, hds_sum⟩
  refine ⟨Finset.prod_pos fun i _ => hds_pos i, ?_⟩
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hpref : ∀ j : Fin m,
        ∑ i ∈ Finset.Iic j, (ds i : ℝ) ≤ ∑ i ∈ Finset.Iic j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
      intro j
      have hset : (Finset.univ.filter fun i : Fin m => i ≤ j) = Finset.Iic j := by ext i; simp
      have h1 := hds_sum j
      rw [hset] at h1
      exact h1.trans (hsat j)
    exact Staged.kz_prod_ge_of_pooled (fun i => wNormSq q (bStar ⟨i.1, by omega⟩))
      (fun i => (ds i : ℝ)) (fun i => hb_pos ⟨i.1, by omega⟩) hds_pos ht_kz
      (fun i h => hds_kz i h) hpref

/-- **Cell-Coupled `H₀`-Free Sharp `log_prod` Bound (`log_prod_le_cell_sharp`):**
Combines `projected_covol_sq_eq_bordered`, `one_le_dual_gram_mul_tail_prod`, `det_gram_weighted_le`,
and `prod_u_sq_div_q_W_le_cell_sharp` (or `prod_u_sq_div_q_W_le_sharp` at `r = 0`) to prove
`Real.log (speedProd v : ℝ) ≤ (1 / 2) * Real.log (prefPowN * inner ^ k)` for any rank-`r` cell
with `D_cell / (∏ ds) ≤ lam` when `d_div ^ 2 * th2 < 1 / n`. -/
theorem log_prod_le_cell_sharp {n r m k j : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (hk : 0 < k) (hkn : k < n) (hj : 1 ≤ j)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun i s => (z i s : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i l : Fin (n - 1)⦄, i < l →
      wInner (fun s => speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar l) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (Fs ds : Fin m → ℚ)
    (hpool : Staged.checkPool Fs ds = true)
    (hsat : ∀ i : Fin m,
      (Fs i : ℝ) ≤ ∑ s ∈ Finset.Iic i,
        wNormSq (fun s => speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨s.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun s : Fin n => (h a s : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ s : Fin n, h a s * z ⟨l.1, by omega⟩ s = 0)
    {D_cell : ℕ} (hD_pos : 0 < D_cell) (hD_zero : r = 0 → D_cell = 1)
    (hD_le : ((Matrix.of fun a s => (h a s : ℝ)) *
      (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (D_cell : ℝ))
    {lam : ℝ} (hlam_ge : (D_cell : ℝ) / (∏ i : Fin m, (ds i : ℝ)) ≤ lam)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (t_sub : Fin j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
    {M_n F η_sq d_div th2 : ℝ}
    (hM_pos : 0 < M_n) (hM_2le : 2 * M_n ≤ 1)
    (hM_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (speedWeight x) ^ n ≤ M_n)
    (hF : 0 < F) (hη : 0 < η_sq) (hd : 0 < d_div)
    (hth2 : th2 = (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq)
    (hd_lt_inv_n : d_div ^ 2 * th2 < 1 / (n : ℝ))
    (hsum_sub : ∑ i : Fin j, t_sub i ≤ F)
    (hprod_sub : η_sq * (2 : ℝ) ^ (-(j : ℤ)) *
        Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / d_div ^ 2 ≤
      ∏ i : Fin j, t_sub i) :
    let e : ℕ := n - k
    let inner : ℝ := ((e : ℝ) * (d_div ^ 2 * th2)) / ((k : ℝ) * (1 - d_div ^ 2 * th2))
    let prefPowN : ℝ :=
      if r = 0 then lam ^ n * M_n ^ (e - 1) / ((2 : ℝ) ^ k * (e : ℝ) ^ k)
      else
        let a := min r e
        lam ^ n * (2 : ℝ) ^ (e + r - a) * M_n ^ (e - a) / (e : ℝ) ^ k
    Real.log (speedProd v : ℝ) ≤ ((1 : ℝ) / 2) * Real.log (prefPowN * inner ^ k) := by
  intro e inner prefPowN
  set M : ℝ := (v k₀ : ℝ)
  have hM_val_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  set u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) hM_val_pos,
      (div_le_one hM_val_pos).mpr (Nat.cast_le.mpr (hmax i))⟩
  have hk₀ : u k₀ = 1 := div_self hM_val_pos.ne'
  set q : Fin n → ℝ := fun i => speedWeight (u i)
  have hq_pos : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
  set W : ℝ := ∑ i : Fin n, (u i) ^ 2 / q i
  set vR : Fin n → ℝ := fun i => (v i : ℝ)
  have hcov_id := projected_covol_sq_eq_bordered hn q hq_pos vR z hdet bStar horth hgs
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q hq_pos vR z hdet bStar horth hgs
  rcases kz_prod_head_ge_of_pooled hmr q bStar hb_pos ht_kz Fs ds hpool hsat with
    ⟨hds_prod_pos, hprod_ds_le⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hD_pos) hds_prod_pos) hlam_ge
  have hX1 := Staged.lemma_X1_mass hj t_sub ht_sub hF hη hd hsum_sub hprod_sub
  have hρ_le : Staged.classWeightShare u C ≤ d_div ^ 2 * th2 := by
    rw [hth2]
    calc Staged.classWeightShare u C
        ≤ d_div ^ 2 * (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq := hX1
      _ = d_div ^ 2 * ((2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq) := by ring
  have hw_vR_eq : wNormSq q vR = M ^ 2 * W := by
    unfold wNormSq wInner W
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [u, vR]; field_simp [hM_val_pos.ne']
  have hv_prod_sq : (∏ i : Fin n, (v i : ℝ)) ^ 2 = M ^ (2 * n) * ∏ i : Fin n, (u i) ^ 2 := by
    have hv_eq : (∏ i : Fin n, (v i : ℝ)) = M ^ n * ∏ i : Fin n, u i := by
      have hMp : M ^ n = ∏ _i : Fin n, M := by simp
      rw [hMp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [u]; field_simp [hM_val_pos.ne']
    rw [hv_eq, mul_pow, ← pow_mul, mul_comm n 2, Finset.prod_pow]
  have hW_pos : 0 < W :=
    Finset.sum_pos (fun i _ => div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)) ⟨k₀, Finset.mem_univ k₀⟩
  have hq_prod_pos : 0 < ∏ i : Fin n, q i := Finset.prod_pos fun i _ => hq_pos i
  have ht_head_pos : 0 < ∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩) :=
    Finset.prod_pos fun i _ => hb_pos ⟨i.1, by omega⟩
  have he_pos : (0 : ℝ) < (e : ℝ) := by dsimp [e]; exact Nat.cast_pos.mpr (by omega)
  have hth2_pos : 0 < th2 := by rw [hth2]; positivity
  have hd_lt1 : d_div ^ 2 * th2 < 1 := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn_ge1 (by positivity)
    linarith
  have hinner_pos : 0 < inner := by
    have : 0 < 1 - d_div ^ 2 * th2 := sub_pos.mpr hd_lt1
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    dsimp only [inner, e]; positivity
  have hv_sq_le : (∏ i : Fin n, (v i : ℝ)) ^ 2 ≤ prefPowN * inner ^ k := by
    by_cases hr0 : r = 0
    · have hD1 : D_cell = 1 := hD_zero hr0
      have hlam_ge' : 1 / ∏ i : Fin m, (ds i : ℝ) ≤ lam := by simpa [hD1] using hlam_ge
      have htail_one : (∏ l : Fin r, wNormSq q (bStar ⟨m + l.1, by omega⟩)) = 1 := by
        subst hr0; simp
      have hcov_m :
          (∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) * (∏ i : Fin n, q i) * (M ^ 2 * W) = 1 := by
        rw [prod_head_tail_eq hmr q bStar, htail_one, mul_one, hw_vR_eq] at hcov_id
        exact hcov_id
      have hcov_m_n :
          (∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n *
            ((∏ i : Fin n, q i) ^ n * (M ^ (2 * n) * W ^ n)) = 1 := by
        have h1 := congrArg (· ^ n) hcov_m
        have hp : (M ^ 2) ^ n = M ^ (2 * n) := (pow_mul M 2 n).symm
        rw [mul_pow, mul_pow, mul_pow, hp, one_pow] at h1
        linarith
      have hlam_n_ge : (1 / ∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n ≤ lam ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        exact (one_div_le_one_div_of_le hds_prod_pos hprod_ds_le).trans hlam_ge'
      have hv_mul :
          (∏ i : Fin n, (v i : ℝ)) ^ 2 =
            (1 / ∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n *
              ((∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n)) := by
        have hden_ne : (∏ i : Fin n, q i) ^ n * W ^ n ≠ 0 :=
          (mul_pos (pow_pos hq_prod_pos n) (pow_pos hW_pos n)).ne'
        have ht_ne : (∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n ≠ 0 :=
          (pow_pos ht_head_pos n).ne'
        rw [hv_prod_sq, one_div, inv_pow]
        field_simp [hden_ne, ht_ne]
        calc (M ^ (2 * n) * ∏ x : Fin n, (u x) ^ 2) *
              (∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n *
                (∏ i : Fin n, q i) ^ n * W ^ n
            = (∏ i : Fin n, (u i) ^ 2) * M ^ (2 * n) *
                ((∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n *
                  ((∏ i : Fin n, q i) ^ n * (M ^ (2 * n) * W ^ n))) / M ^ (2 * n) := by
                have hM_ne : M ^ (2 * n) ≠ 0 := (pow_pos hM_val_pos _).ne'
                field_simp [hM_ne]
          _ = ∏ i : Fin n, (u i) ^ 2 := by
                rw [hcov_m_n, mul_one]
                have hM_ne : M ^ (2 * n) ≠ 0 := (pow_pos hM_val_pos _).ne'
                field_simp [hM_ne]
      have hamgm := prod_u_sq_div_q_W_le_sharp u hu k₀ hk₀ C hk_eq hk hkn hM_pos hM_bound hρ_le hd_lt_inv_n
      dsimp only at hamgm
      have hstep :
          (1 / ∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n *
              ((∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n)) ≤
            lam ^ n * ((M_n ^ (e - 1) / ((2 : ℝ) ^ k * (e : ℝ) ^ k)) * inner ^ k) :=
        mul_le_mul hlam_n_ge hamgm (by positivity) (by positivity)
      rw [hv_mul]
      refine hstep.trans_eq ?_
      dsimp only [prefPowN]
      simp only [hr0, ↓reduceIte]
      ring
    · have htail := one_le_dual_gram_mul_tail_prod hn hmr q hq_pos vR z hdet bStar horth hgs h
        hh_li hh_v hh_z
      have htail_pos : 0 < ∏ l : Fin r, wNormSq q (bStar ⟨m + l.1, by omega⟩) :=
        prod_tail_pos_of_covol hmr q bStar hb_pos
      have hr_le_n : r ≤ n := by omega
      have hne : (Finset.powersetCard r (Finset.univ : Finset (Fin n))).Nonempty :=
        Finset.powersetCard_nonempty.mpr (by simp [hr_le_n])
      obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image _ (fun I : Finset (Fin n) => ∏ j ∈ I, q j) hne
      have hJ_card : J.card = r := (Finset.mem_powersetCard.mp hJ_mem).2
      let H : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a s => (h a s : ℝ)
      have hCB : ((H * Matrix.diagonal q) * Hᵀ).det ≤ (∏ j ∈ J, q j) * (H * Hᵀ).det :=
        det_gram_weighted_le H q (fun j => (hq_pos j).le) (∏ j ∈ J, q j)
          fun I hI => hJ_max I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩)
      have hqJ_pos : 0 < ∏ j ∈ J, q j := Finset.prod_pos fun j _ => hq_pos j
      have hH_bound : ((H * Matrix.diagonal q) * Hᵀ).det ≤ (∏ j ∈ J, q j) * (D_cell : ℝ) :=
        hCB.trans (mul_le_mul_of_nonneg_left hD_le hqJ_pos.le)
      have hcov_det :
          (∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) * (∏ i : Fin n, q i) * (M ^ 2 * W) ≤
            (∏ j ∈ J, q j) * (D_cell : ℝ) := by
        have h1 : (∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) * (∏ i : Fin n, q i) * (M ^ 2 * W) ≤
            ((∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) * (∏ i : Fin n, q i) * (M ^ 2 * W)) *
              (((H * Matrix.diagonal q) * Hᵀ).det *
                ∏ l : Fin r, wNormSq q (bStar ⟨m + l.1, by omega⟩)) :=
          le_mul_of_one_le_right (by positivity) htail
        have h2 :
            ((∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) * (∏ i : Fin n, q i) * (M ^ 2 * W)) *
              (((H * Matrix.diagonal q) * Hᵀ).det *
                ∏ l : Fin r, wNormSq q (bStar ⟨m + l.1, by omega⟩)) =
              ((∏ i : Fin (n - 1), wNormSq q (bStar i)) * (∏ i : Fin n, q i) * wNormSq q vR) *
                ((H * Matrix.diagonal q) * Hᵀ).det := by
          rw [prod_head_tail_eq hmr q bStar, hw_vR_eq]; ring
        rw [h2, hcov_id, one_mul] at h1
        exact h1.trans hH_bound
      have hds_mul :
          (∏ i : Fin m, (ds i : ℝ)) * (∏ i : Fin n, q i) * (M ^ 2 * W) ≤
            (∏ j ∈ J, q j) * (D_cell : ℝ) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_ds_le hq_prod_pos.le)
          (by positivity)).trans hcov_det
      have hdiv_ds :
          (∏ i : Fin n, q i) * (M ^ 2 * W) ≤ lam * (∏ j ∈ J, q j) := by
        have h1 : (∏ i : Fin n, q i) * (M ^ 2 * W) ≤
            ((D_cell : ℝ) / (∏ i : Fin m, (ds i : ℝ))) * (∏ j ∈ J, q j) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hds_prod_pos]
          linarith [hds_mul]
        exact h1.trans (mul_le_mul_of_nonneg_right hlam_ge hqJ_pos.le)
      have hpow_n :
          (∏ i : Fin n, q i) ^ n * (M ^ (2 * n) * W ^ n) ≤ lam ^ n * (∏ j ∈ J, q j) ^ n := by
        have h1 := pow_le_pow_left₀ (by positivity) hdiv_ds n
        have hp : (M ^ 2) ^ n = M ^ (2 * n) := (pow_mul M 2 n).symm
        rw [mul_pow, mul_pow, hp, mul_pow] at h1
        exact h1
      have hv_div :
          (∏ i : Fin n, (v i : ℝ)) ^ 2 ≤
            lam ^ n * ((∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n)) := by
        have hden_pos : 0 < (∏ i : Fin n, q i) ^ n * W ^ n :=
          mul_pos (pow_pos hq_prod_pos n) (pow_pos hW_pos n)
        rw [hv_prod_sq, mul_div_assoc', le_div_iff₀ hden_pos]
        calc (M ^ (2 * n) * ∏ i : Fin n, (u i) ^ 2) * ((∏ i : Fin n, q i) ^ n * W ^ n)
            = ((∏ i : Fin n, q i) ^ n * (M ^ (2 * n) * W ^ n)) * (∏ i : Fin n, (u i) ^ 2) := by ring
          _ ≤ (lam ^ n * (∏ j ∈ J, q j) ^ n) * (∏ i : Fin n, (u i) ^ 2) :=
              mul_le_mul_of_nonneg_right hpow_n (Finset.prod_nonneg fun i _ => sq_nonneg (u i))
          _ = lam ^ n * ((∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2)) := by ring
      have hcell := prod_u_sq_div_q_W_le_cell_sharp u hu k₀ hk₀ C J hk_eq hJ_card hk hkn
        hM_pos hM_2le hM_bound hρ_le hd_lt_inv_n
      dsimp only at hcell
      refine hv_div.trans ((mul_le_mul_of_nonneg_left hcell (pow_nonneg hlam_pos.le n)).trans_eq ?_)
      dsimp only [prefPowN]
      simp only [hr0, ↓reduceIte]
      ring
  have hpref_pos : 0 < prefPowN := by
    dsimp only [prefPowN]
    split_ifs <;> positivity
  have hv_prod_pos : 0 < ∏ i : Fin n, (v i : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hv i)
  have hlog := Real.log_le_log (sq_pos_of_pos hv_prod_pos) hv_sq_le
  rw [Real.log_pow] at hlog
  rw [Staged.cast_speedProd_eq_prod]
  push_cast at hlog
  linarith

/-- **Cell-Coupled `H₀`-Free Fallback AM-GM `log_prod` Bound (`log_prod_le_cell_amgm`):**
Fallback counterpart to `log_prod_le_cell_sharp` under `d_div ^ 2 * th2 < 1` (without `< 1 / n`). -/
theorem log_prod_le_cell_amgm {n r m k j : ℕ} (hn : 0 < n) (hmr : m + r = n - 1)
    (hk : 0 < k) (hkn : k < n) (hj : 1 ≤ j)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun i s => (z i s : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i l : Fin (n - 1)⦄, i < l →
      wInner (fun s => speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar l) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeight ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (Fs ds : Fin m → ℚ)
    (hpool : Staged.checkPool Fs ds = true)
    (hsat : ∀ i : Fin m,
      (Fs i : ℝ) ≤ ∑ s ∈ Finset.Iic i,
        wNormSq (fun s => speedWeight ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨s.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun s : Fin n => (h a s : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ s : Fin n, (h a s : ℝ) * (v s : ℝ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ s : Fin n, h a s * z ⟨l.1, by omega⟩ s = 0)
    {D_cell : ℕ} (hD_pos : 0 < D_cell) (hD_zero : r = 0 → D_cell = 1)
    (hD_le : ((Matrix.of fun a s => (h a s : ℝ)) *
      (Matrix.of fun a s => (h a s : ℝ))ᵀ).det ≤ (D_cell : ℝ))
    {lam : ℝ} (hlam_ge : (D_cell : ℝ) / (∏ i : Fin m, (ds i : ℝ)) ≤ lam)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (t_sub : Fin j → ℝ) (ht_sub : ∀ i, 0 ≤ t_sub i)
    {F η_sq d_div th2 : ℝ}
    (hF : 0 < F) (hη : 0 < η_sq) (hd : 0 < d_div)
    (hth2 : th2 = (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq)
    (hd_lt : d_div ^ 2 * th2 < 1)
    (hsum_sub : ∑ i : Fin j, t_sub i ≤ F)
    (hprod_sub : η_sq * (2 : ℝ) ^ (-(j : ℤ)) *
        Staged.classWeightShare (fun i => (v i : ℝ) / (v k₀ : ℝ)) C / d_div ^ 2 ≤
      ∏ i : Fin j, t_sub i) :
    let e : ℕ := n - k
    let inner : ℝ := ((e : ℝ) * (d_div ^ 2 * th2)) / ((k : ℝ) * (1 - d_div ^ 2 * th2))
    let prefPowN : ℝ :=
      if r = 0 then lam ^ n / ((2 : ℝ) ^ (n - 1) * (e : ℝ) ^ n)
      else lam ^ n * (2 : ℝ) ^ r / (e : ℝ) ^ n
    Real.log (speedProd v : ℝ) ≤ ((1 : ℝ) / 2) * Real.log (prefPowN * inner ^ k) := by
  intro e inner prefPowN
  set M : ℝ := (v k₀ : ℝ)
  have hM_val_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  set u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) hM_val_pos,
      (div_le_one hM_val_pos).mpr (Nat.cast_le.mpr (hmax i))⟩
  have hk₀ : u k₀ = 1 := div_self hM_val_pos.ne'
  set q : Fin n → ℝ := fun i => speedWeight (u i)
  have hq_pos : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
  set W : ℝ := ∑ i : Fin n, (u i) ^ 2 / q i
  set vR : Fin n → ℝ := fun i => (v i : ℝ)
  have hcov_id := projected_covol_sq_eq_bordered hn q hq_pos vR z hdet bStar horth hgs
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q hq_pos vR z hdet bStar horth hgs
  rcases kz_prod_head_ge_of_pooled hmr q bStar hb_pos ht_kz Fs ds hpool hsat with
    ⟨hds_prod_pos, hprod_ds_le⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hD_pos) hds_prod_pos) hlam_ge
  have hX1 := Staged.lemma_X1_mass hj t_sub ht_sub hF hη hd hsum_sub hprod_sub
  have hρ_le : Staged.classWeightShare u C ≤ d_div ^ 2 * th2 := by
    rw [hth2]
    calc Staged.classWeightShare u C
        ≤ d_div ^ 2 * (2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq := hX1
      _ = d_div ^ 2 * ((2 : ℝ) ^ j * (F / (j : ℝ)) ^ j / η_sq) := by ring
  have hw_vR_eq : wNormSq q vR = M ^ 2 * W := by
    unfold wNormSq wInner W
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [u, vR]; field_simp [hM_val_pos.ne']
  have hv_prod_sq : (∏ i : Fin n, (v i : ℝ)) ^ 2 = M ^ (2 * n) * ∏ i : Fin n, (u i) ^ 2 := by
    have hv_eq : (∏ i : Fin n, (v i : ℝ)) = M ^ n * ∏ i : Fin n, u i := by
      have hMp : M ^ n = ∏ _i : Fin n, M := by simp
      rw [hMp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [u]; field_simp [hM_val_pos.ne']
    rw [hv_eq, mul_pow, ← pow_mul, mul_comm n 2, Finset.prod_pow]
  have hW_pos : 0 < W :=
    Finset.sum_pos (fun i _ => div_pos (sq_pos_of_pos (hu i).1) (hq_pos i)) ⟨k₀, Finset.mem_univ k₀⟩
  have hq_prod_pos : 0 < ∏ i : Fin n, q i := Finset.prod_pos fun i _ => hq_pos i
  have ht_head_pos : 0 < ∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩) :=
    Finset.prod_pos fun i _ => hb_pos ⟨i.1, by omega⟩
  have he_pos : (0 : ℝ) < (e : ℝ) := by dsimp [e]; exact Nat.cast_pos.mpr (by omega)
  have hth2_pos : 0 < th2 := by rw [hth2]; positivity
  have hinner_pos : 0 < inner := by
    have : 0 < 1 - d_div ^ 2 * th2 := sub_pos.mpr hd_lt
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    dsimp only [inner, e]; positivity
  have hv_sq_le : (∏ i : Fin n, (v i : ℝ)) ^ 2 ≤ prefPowN * inner ^ k := by
    by_cases hr0 : r = 0
    · have hD1 : D_cell = 1 := hD_zero hr0
      have hlam_ge' : 1 / ∏ i : Fin m, (ds i : ℝ) ≤ lam := by simpa [hD1] using hlam_ge
      have htail_one : (∏ l : Fin r, wNormSq q (bStar ⟨m + l.1, by omega⟩)) = 1 := by
        subst hr0; simp
      have hcov_m :
          (∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) * (∏ i : Fin n, q i) * (M ^ 2 * W) = 1 := by
        rw [prod_head_tail_eq hmr q bStar, htail_one, mul_one, hw_vR_eq] at hcov_id
        exact hcov_id
      have hcov_m_n :
          (∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n *
            ((∏ i : Fin n, q i) ^ n * (M ^ (2 * n) * W ^ n)) = 1 := by
        have h1 := congrArg (· ^ n) hcov_m
        have hp : (M ^ 2) ^ n = M ^ (2 * n) := (pow_mul M 2 n).symm
        rw [mul_pow, mul_pow, mul_pow, hp, one_pow] at h1
        linarith
      have hlam_n_ge : (1 / ∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n ≤ lam ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        exact (one_div_le_one_div_of_le hds_prod_pos hprod_ds_le).trans hlam_ge'
      have hv_mul :
          (∏ i : Fin n, (v i : ℝ)) ^ 2 =
            (1 / ∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n *
              ((∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n)) := by
        have hden_ne : (∏ i : Fin n, q i) ^ n * W ^ n ≠ 0 :=
          (mul_pos (pow_pos hq_prod_pos n) (pow_pos hW_pos n)).ne'
        have ht_ne : (∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n ≠ 0 :=
          (pow_pos ht_head_pos n).ne'
        rw [hv_prod_sq, one_div, inv_pow]
        field_simp [hden_ne, ht_ne]
        calc (M ^ (2 * n) * ∏ x : Fin n, (u x) ^ 2) *
              (∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n *
                (∏ i : Fin n, q i) ^ n * W ^ n
            = (∏ i : Fin n, (u i) ^ 2) * M ^ (2 * n) *
                ((∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n *
                  ((∏ i : Fin n, q i) ^ n * (M ^ (2 * n) * W ^ n))) / M ^ (2 * n) := by
                have hM_ne : M ^ (2 * n) ≠ 0 := (pow_pos hM_val_pos _).ne'
                field_simp [hM_ne]
          _ = ∏ i : Fin n, (u i) ^ 2 := by
                rw [hcov_m_n, mul_one]
                have hM_ne : M ^ (2 * n) ≠ 0 := (pow_pos hM_val_pos _).ne'
                field_simp [hM_ne]
      have hamgm := prod_u_sq_div_q_W_le_amgm u hu k₀ hk₀ C hk_eq hk hkn hρ_le hd_lt
      dsimp only at hamgm
      have hstep :
          (1 / ∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) ^ n *
              ((∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n)) ≤
            lam ^ n * ((1 / ((2 : ℝ) ^ (n - 1) * (e : ℝ) ^ n)) * inner ^ k) :=
        mul_le_mul hlam_n_ge hamgm (by positivity) (by positivity)
      rw [hv_mul]
      refine hstep.trans_eq ?_
      dsimp only [prefPowN]
      simp only [hr0, ↓reduceIte]
      ring
    · have htail := one_le_dual_gram_mul_tail_prod hn hmr q hq_pos vR z hdet bStar horth hgs h
        hh_li hh_v hh_z
      have htail_pos : 0 < ∏ l : Fin r, wNormSq q (bStar ⟨m + l.1, by omega⟩) :=
        prod_tail_pos_of_covol hmr q bStar hb_pos
      have hr_le_n : r ≤ n := by omega
      have hne : (Finset.powersetCard r (Finset.univ : Finset (Fin n))).Nonempty :=
        Finset.powersetCard_nonempty.mpr (by simp [hr_le_n])
      obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image _ (fun I : Finset (Fin n) => ∏ j ∈ I, q j) hne
      have hJ_card : J.card = r := (Finset.mem_powersetCard.mp hJ_mem).2
      let H : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a s => (h a s : ℝ)
      have hCB : ((H * Matrix.diagonal q) * Hᵀ).det ≤ (∏ j ∈ J, q j) * (H * Hᵀ).det :=
        det_gram_weighted_le H q (fun j => (hq_pos j).le) (∏ j ∈ J, q j)
          fun I hI => hJ_max I (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩)
      have hqJ_pos : 0 < ∏ j ∈ J, q j := Finset.prod_pos fun j _ => hq_pos j
      have hH_bound : ((H * Matrix.diagonal q) * Hᵀ).det ≤ (∏ j ∈ J, q j) * (D_cell : ℝ) :=
        hCB.trans (mul_le_mul_of_nonneg_left hD_le hqJ_pos.le)
      have hcov_det :
          (∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) * (∏ i : Fin n, q i) * (M ^ 2 * W) ≤
            (∏ j ∈ J, q j) * (D_cell : ℝ) := by
        have h1 : (∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) * (∏ i : Fin n, q i) * (M ^ 2 * W) ≤
            ((∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) * (∏ i : Fin n, q i) * (M ^ 2 * W)) *
              (((H * Matrix.diagonal q) * Hᵀ).det *
                ∏ l : Fin r, wNormSq q (bStar ⟨m + l.1, by omega⟩)) :=
          le_mul_of_one_le_right (by positivity) htail
        have h2 :
            ((∏ i : Fin m, wNormSq q (bStar ⟨i.1, by omega⟩)) * (∏ i : Fin n, q i) * (M ^ 2 * W)) *
              (((H * Matrix.diagonal q) * Hᵀ).det *
                ∏ l : Fin r, wNormSq q (bStar ⟨m + l.1, by omega⟩)) =
              ((∏ i : Fin (n - 1), wNormSq q (bStar i)) * (∏ i : Fin n, q i) * wNormSq q vR) *
                ((H * Matrix.diagonal q) * Hᵀ).det := by
          rw [prod_head_tail_eq hmr q bStar, hw_vR_eq]; ring
        rw [h2, hcov_id, one_mul] at h1
        exact h1.trans hH_bound
      have hds_mul :
          (∏ i : Fin m, (ds i : ℝ)) * (∏ i : Fin n, q i) * (M ^ 2 * W) ≤
            (∏ j ∈ J, q j) * (D_cell : ℝ) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_ds_le hq_prod_pos.le)
          (by positivity)).trans hcov_det
      have hdiv_ds :
          (∏ i : Fin n, q i) * (M ^ 2 * W) ≤ lam * (∏ j ∈ J, q j) := by
        have h1 : (∏ i : Fin n, q i) * (M ^ 2 * W) ≤
            ((D_cell : ℝ) / (∏ i : Fin m, (ds i : ℝ))) * (∏ j ∈ J, q j) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hds_prod_pos]
          linarith [hds_mul]
        exact h1.trans (mul_le_mul_of_nonneg_right hlam_ge hqJ_pos.le)
      have hpow_n :
          (∏ i : Fin n, q i) ^ n * (M ^ (2 * n) * W ^ n) ≤ lam ^ n * (∏ j ∈ J, q j) ^ n := by
        have h1 := pow_le_pow_left₀ (by positivity) hdiv_ds n
        have hp : (M ^ 2) ^ n = M ^ (2 * n) := (pow_mul M 2 n).symm
        rw [mul_pow, mul_pow, hp, mul_pow] at h1
        exact h1
      have hv_div :
          (∏ i : Fin n, (v i : ℝ)) ^ 2 ≤
            lam ^ n * ((∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n)) := by
        have hden_pos : 0 < (∏ i : Fin n, q i) ^ n * W ^ n :=
          mul_pos (pow_pos hq_prod_pos n) (pow_pos hW_pos n)
        rw [hv_prod_sq, mul_div_assoc', le_div_iff₀ hden_pos]
        calc (M ^ (2 * n) * ∏ i : Fin n, (u i) ^ 2) * ((∏ i : Fin n, q i) ^ n * W ^ n)
            = ((∏ i : Fin n, q i) ^ n * (M ^ (2 * n) * W ^ n)) * (∏ i : Fin n, (u i) ^ 2) := by ring
          _ ≤ (lam ^ n * (∏ j ∈ J, q j) ^ n) * (∏ i : Fin n, (u i) ^ 2) :=
              mul_le_mul_of_nonneg_right hpow_n (Finset.prod_nonneg fun i _ => sq_nonneg (u i))
          _ = lam ^ n * ((∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2)) := by ring
      have hcell := prod_u_sq_div_q_W_le_cell_amgm u hu k₀ hk₀ C J hk_eq hJ_card hk hkn hρ_le hd_lt
      dsimp only at hcell
      refine hv_div.trans ((mul_le_mul_of_nonneg_left hcell (pow_nonneg hlam_pos.le n)).trans_eq ?_)
      dsimp only [prefPowN]
      simp only [hr0, ↓reduceIte]
      ring
  have hpref_pos : 0 < prefPowN := by
    dsimp only [prefPowN]
    split_ifs <;> positivity
  have hv_prod_pos : 0 < ∏ i : Fin n, (v i : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hv i)
  have hlog := Real.log_le_log (sq_pos_of_pos hv_prod_pos) hv_sq_le
  rw [Real.log_pow] at hlog
  rw [Staged.cast_speedProd_eq_prod]
  push_cast at hlog
  linarith

/-- **Universal `scaled171` Clearance Margin (`scaled_clearance_ge_quarter_margin_of_ge_15`):**
For ALL `n ≥ 15` (`1 / (n + 1) ≤ 1 / 16`) and ALL `M_i ∈ [0, 1]`, the `checkScaledN` linear
lower bound `1/16 + (15/76) * M_i` strictly exceeds `1/(n+1) + (1/4 - 1/(n+1)) * M_i`:
since `1/16 - 1/(n+1) ≥ 0`, `1 - M_i ≥ 0`, and `15/76 + 1/16 = 79/304 > 1/4`
(margin `3/304 * M_i`), `(4, 7, 171)` achieves the full `q14(n)` avoidance floor for all `n ≥ 15`
without any `225/1444` cap. -/
theorem scaled_clearance_ge_quarter_margin_of_ge_15 {n : ℕ} (hn15 : 15 ≤ n)
    {M_i : ℝ} (hM0 : 0 ≤ M_i) (hM1 : M_i ≤ 1) :
    (1 : ℝ) / ((n : ℝ) + 1) + ((1 : ℝ) / 4 - 1 / ((n : ℝ) + 1)) * M_i ≤
      1 / 16 + 15 / 76 * M_i := by
  have hn15R : (16 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 16 ≤ n + 1)
  have h1n_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) hn15R
  have hrem1 : 0 ≤ ((1 : ℝ) / 16 - 1 / ((n : ℝ) + 1)) * (1 - M_i) :=
    mul_nonneg (sub_nonneg.mpr h1n_le) (sub_nonneg.mpr hM1)
  nlinarith [hrem1, hM0]

end H0FreeUBoundBridge

end LonelyRunner.FlagGeometry
