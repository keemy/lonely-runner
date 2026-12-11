module

public import Mathlib
public import LonelyRunner.Sieve.TorusRppClosure
public import LonelyRunner.Sieve.LemmaWPlus

@[expose] public section

/-!
# Breakthrough #1: Universal `Coloop λ-Shift R++` (`ColoopLambdaShift`)

Formalizes **Breakthrough #1 (`Coloop λ-Shift R++`)** generically for **any** positive
speed-weight metric `q : Fin n → ℝ` (`0 < q k ≤ Q_max`, `w_k = v_k² / q_k`) in Lean `v4.37.0-rc1`
using strictly standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`, and zero
`native_decide`.

## Contents

1. **§1  Linear Time-Shift `T_λ`, Shifted Leverage `h̃_k`, & `shiftedRounding_of_coloopSplit`:**
   - Given `V : Submodule ℝ (Fin n → ℝ)` with `v ∈ V`, subset `F : Finset (Fin n)`, and `λ ∈ ℝ`,
     defines the linear time-shift map `T_λ(y) = y - λ * (⟨y, v_F⟩_q / W_F) • v` on
     `L_j = V ⊓ wOrthogonal q v` (`τ'(y) = τ + λ * ⟨y, v_F⟩_q / W_F`) and the basis-independent
     shifted leverage score `h̃_k = ‖P_{Φ(L_j)}(e_k - λ (v_k / √q_k) / W_F • Φ(v_F))‖²`.
   - Proves `shiftedRounding_of_coloopSplit` and `shiftedRounding_projOff`:
     `|T_λ(y)_k| ≤ √(wNormSq q y) * √(q_k * h̃_k)` for all `y ∈ L_j`, plus `λ = 0` reduction and
     scale invariance in `v`.
2. **§2  Three-Piece Orthogonal Decomposition & Theorem 3.2 Exact Identities:**
   - For any coloop set `S` (`∀ i ∈ S, Pi.single i 1 ∈ V`, `F = Sᶜ`), proves the exact 3-piece
     `wInner q`-orthogonal decomposition `L_j = L_F ⊕_⊥ L_S ⊕_⊥ span(u_*)` where
     `L_F = contractSubspace V S ⊓ wOrthogonal q v_F`,
     `L_S = coloopCoordSubspace S ⊓ wOrthogonal q v_S`, and
     `u_* = √(W_F W_S / W) • (v_F / W_F - v_S / W_S)`.
   - Proves all four exact identities of **Theorem 3.2**:
     1. Subset & edge sum (`sum_shiftedLeverage_subset_le`, `sum_shiftedLeverage_compl_eq`):
        `∑_{k ∈ H} h̃_k ≤ min(ρ_H - W_H / W_F, j - s) + (1 - λ)² (W_H / W_F) (1 - W_F / W)`
        for every `H ⊆ F`, and `∑_{k ∈ F} h̃_k = (j - s) + (1 - λ)² (1 - W_F / W)`.
     2. Pointwise `L3+` contraction on `F` (`shiftedLeverage_le_one_sub_weight_div`,
        `shiftedLeverage_le_one_on_compl`): `∀ k ∈ F, h̃_k ≤ 1 - w_k / W ≤ 1`.
     3. Exact coloop leverage on `S` (`shiftedLeverage_mem_coloop`):
        `∀ i ∈ S, h̃_i = 1 + w_i * (λ² / W_F - (1 - λ)² / W)`.
     4. Monotonicity in `w_i ∈ [0, w_cap]` and `W ∈ [W_lo, W_hi]` (`coloop_leverage_mono_bound`).
3. **§3  `theorem_G_T3w_coloopLambda` & `rpp_closure_of_coloopLambda`:**
   - Generalizes `WeightedRounding.theorem_G_T1_at_point`, `WeightedRounding.theorem_G_T3w`,
     `TorusRpp.theorem_G_T3w_of_L3_plus`, and `FlagDispatch` coloop closure to accept an
     existential `∃ λ ∈ [0, 1]` per `W_F`, strictly preserving `L3+` contraction on `C ⊆ F`.
4. **§4  Zero-`Real.sqrt` Rational Per-Cell `λ_m` Checker (`checkColoopLambdaCellQ`) & Soundness:**
   - Metric-agnostic rational upper-bound interface `MetricUpperQ` / `MetricUpperSound` (ready
     for both `Mix(.60, 1/3)` / `CubeSharpCore` and `Mix(.50, 1/4)` / `QuarticSharpCore`).
   - Pure-rational `decide +kernel`-verifiable checkers `checkColoopLambdaCellQ`,
     `checkCellsCoverQ`, `checkColoopLambdaCaseQ`, and `checkColoopLambdaRowQ` with complete
     soundness (`checkColoopLambdaRowQ_sound`, `rpp_closure_of_checkColoopLambdaRowQ`) and
     kernel smoke tests for both `Mix(.60, 1/3)` and `Mix(.50, 1/4)`.
-/

namespace LonelyRunner.ColoopLambdaShift

open scoped RealInnerProductSpace BigOperators
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.TorusRpp
open LonelyRunner.LemmaWPlus

/-! ## §1  Weight Restriction, Linear Time-Shift `T_λ`, and Shifted Leverage `h̃_k` -/

section ShiftedLeverageDef

variable {n : ℕ}

/-- Coordinate restriction of a vector `v : Fin n → ℝ` onto `A : Finset (Fin n)` (zero outside `A`). -/
def restrictVec (A : Finset (Fin n)) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun k => if k ∈ A then v k else 0

/-- Per-coordinate speed weight `w_k = v_k² / q_k`. -/
noncomputable def coordWeight (q v : Fin n → ℝ) (k : Fin n) : ℝ :=
  (v k) ^ 2 / q k

/-- Subset speed-weight sum `W_A = ∑_{k ∈ A} v_k² / q_k`. -/
noncomputable def subsetWeight (q v : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ k ∈ A, coordWeight q v k

theorem restrictVec_add_compl (A : Finset (Fin n)) (v : Fin n → ℝ) :
    restrictVec A v + restrictVec Aᶜ v = v := by
  ext k
  simp only [Pi.add_apply, restrictVec, Finset.mem_compl]
  by_cases hk : k ∈ A <;> simp [hk]

theorem restrictVec_smul (A : Finset (Fin n)) (c : ℝ) (v : Fin n → ℝ) :
    restrictVec A (c • v) = c • restrictVec A v := by
  ext k
  simp only [restrictVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem coordWeight_nonneg {q : Fin n → ℝ} (hq : ∀ k, 0 < q k) (v : Fin n → ℝ) (k : Fin n) :
    0 ≤ coordWeight q v k :=
  div_nonneg (sq_nonneg (v k)) (hq k).le

theorem coordWeight_pos {q : Fin n → ℝ} (hq : ∀ k, 0 < q k) {v : Fin n → ℝ}
    (hv : ∀ k, 0 < v k) (k : Fin n) : 0 < coordWeight q v k :=
  div_pos (sq_pos_of_pos (hv k)) (hq k)

theorem coordWeight_smul (q : Fin n → ℝ) (c : ℝ) (v : Fin n → ℝ) (k : Fin n) :
    coordWeight q (c • v) k = c ^ 2 * coordWeight q v k := by
  unfold coordWeight
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem subsetWeight_nonneg {q : Fin n → ℝ} (hq : ∀ k, 0 < q k) (v : Fin n → ℝ)
    (A : Finset (Fin n)) : 0 ≤ subsetWeight q v A :=
  Finset.sum_nonneg fun k _ => coordWeight_nonneg hq v k

theorem subsetWeight_pos {q : Fin n → ℝ} (hq : ∀ k, 0 < q k) {v : Fin n → ℝ}
    (hv : ∀ k, 0 < v k) {A : Finset (Fin n)} (hA : A.Nonempty) :
    0 < subsetWeight q v A :=
  Finset.sum_pos (fun k _ => coordWeight_pos hq hv k) hA

theorem subsetWeight_smul (q : Fin n → ℝ) (c : ℝ) (v : Fin n → ℝ) (A : Finset (Fin n)) :
    subsetWeight q (c • v) A = c ^ 2 * subsetWeight q v A := by
  unfold subsetWeight
  simp_rw [coordWeight_smul]
  rw [← Finset.mul_sum]

theorem subsetWeight_mono {q : Fin n → ℝ} (hq : ∀ k, 0 < q k) (v : Fin n → ℝ)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    subsetWeight q v A ≤ subsetWeight q v B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun k _ _ => coordWeight_nonneg hq v k

theorem wNormSq_eq_subsetWeight_univ (q v : Fin n → ℝ) :
    wNormSq q v = subsetWeight q v Finset.univ := by
  unfold wNormSq wInner subsetWeight coordWeight
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem wNormSq_restrictVec (q v : Fin n → ℝ) (A : Finset (Fin n)) :
    wNormSq q (restrictVec A v) = subsetWeight q v A := by
  unfold wNormSq wInner subsetWeight coordWeight restrictVec
  have h1 : ∀ k : Fin n,
      (if k ∈ A then v k else 0) * (if k ∈ A then v k else 0) / q k =
        if k ∈ A then (v k) ^ 2 / q k else 0 := by
    intro k; split_ifs <;> ring
  simp_rw [h1]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun k => k ∈ A) = A := by ext k; simp
  rw [hfilt]

theorem wNormSq_eq_subsetWeight_add_compl (q v : Fin n → ℝ) (A : Finset (Fin n)) :
    wNormSq q v = subsetWeight q v A + subsetWeight q v Aᶜ := by
  rw [wNormSq_eq_subsetWeight_univ]
  unfold subsetWeight
  rw [add_comm, Finset.sum_compl_add_sum A]

theorem wInner_restrictVec_left (q x y : Fin n → ℝ) (A : Finset (Fin n)) :
    wInner q (restrictVec A x) y = ∑ k ∈ A, x k * y k / q k := by
  unfold wInner restrictVec
  have h1 : ∀ k : Fin n, (if k ∈ A then x k else 0) * y k / q k =
      if k ∈ A then x k * y k / q k else 0 := by
    intro k; split_ifs <;> ring
  simp_rw [h1]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun k => k ∈ A) = A := by ext k; simp
  rw [hfilt]

theorem wInner_restrictVec_right (q x y : Fin n → ℝ) (A : Finset (Fin n)) :
    wInner q x (restrictVec A y) = ∑ k ∈ A, x k * y k / q k := by
  rw [wInner_comm, wInner_restrictVec_left]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem wInner_restrictVec_self (q v : Fin n → ℝ) (A : Finset (Fin n)) :
    wInner q v (restrictVec A v) = subsetWeight q v A := by
  rw [wInner_restrictVec_right]
  unfold subsetWeight coordWeight
  exact Finset.sum_congr rfl fun k _ => by ring

theorem wInner_restrictVec_disjoint (q x y : Fin n → ℝ) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) :
    wInner q (restrictVec A x) (restrictVec B y) = 0 := by
  rw [wInner_restrictVec_left]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkB : k ∉ B := Finset.disjoint_left.mp hAB hk
  simp [restrictVec, hkB]

theorem wInner_eq_zero_of_disjoint_support (q x y : Fin n → ℝ) (S : Finset (Fin n))
    (hx : ∀ k ∈ S, x k = 0) (hy : ∀ k ∉ S, y k = 0) :
    wInner q x y = 0 := by
  unfold wInner
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ∈ S
  · simp [hx k hk]
  · simp [hy k hk]

/-- Linear time-shift scalar `Δτ(y) = λ * ⟨y, v_F⟩_q / W_F`. -/
noncomputable def coloopShiftTime (q v : Fin n → ℝ) (F : Finset (Fin n)) (lam : ℝ)
    (y : Fin n → ℝ) : ℝ :=
  lam * wInner q y (restrictVec F v) / subsetWeight q v F

/-- Linear time-shift operator `T_λ(y) = y - (λ * ⟨y, v_F⟩_q / W_F) • v` on `Fin n → ℝ`. -/
noncomputable def coloopShiftMap (q v : Fin n → ℝ) (F : Finset (Fin n)) (lam : ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y := y - coloopShiftTime q v F lam y • v
  map_add' x y := by
    ext k
    simp only [coloopShiftTime, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      wInner_add_left]
    ring
  map_smul' c x := by
    ext k
    simp only [coloopShiftTime, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      wInner_smul_left]
    ring

@[simp]
theorem coloopShiftMap_apply (q v : Fin n → ℝ) (F : Finset (Fin n)) (lam : ℝ) (y : Fin n → ℝ) :
    coloopShiftMap q v F lam y = y - coloopShiftTime q v F lam y • v := rfl

theorem coloopShiftMap_zero (q v : Fin n → ℝ) (F : Finset (Fin n)) (y : Fin n → ℝ) :
    coloopShiftMap q v F 0 y = y := by
  simp [coloopShiftMap, coloopShiftTime]

/-- Shifted dual test vector `e_k^{(λ)} = e_k - (λ * (v_k / √q_k) / W_F) • Φ(v_F)` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def shiftedDualVec (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (v : Fin n → ℝ)
    (F : Finset (Fin n)) (lam : ℝ) (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single k (1 : ℝ) -
    (lam * (v k / Real.sqrt (q k)) / subsetWeight q v F) • weightEquiv q hq (restrictVec F v)

/-- Basis-independent shifted leverage score `h̃_k = ‖P_{Φ(L_j)}(e_k^{(λ)})‖²` where
`L_j = V ⊓ wOrthogonal q v`. -/
noncomputable def shiftedLeverage (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (F : Finset (Fin n))
    (lam : ℝ) (k : Fin n) : ℝ :=
  ‖(weightedSubspace q hq (V ⊓ wOrthogonal q v)).starProjection
    (shiftedDualVec q hq v F lam k)‖ ^ 2

theorem shiftedLeverage_nonneg (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (F : Finset (Fin n))
    (lam : ℝ) (k : Fin n) :
    0 ≤ shiftedLeverage q hq V v F lam k :=
  sq_nonneg _

/-- At `λ = 0`, `shiftedLeverage` reduces identically to `WeightedRounding.leverageScore`. -/
theorem shiftedLeverage_zero (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (F : Finset (Fin n)) (k : Fin n) :
    shiftedLeverage q hq V v F 0 k = leverageScore q hq (V ⊓ wOrthogonal q v) k := by
  rw [leverageScore_eq_norm_sq]
  unfold shiftedLeverage shiftedDualVec
  simp

private theorem starProjection_congr_local
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K₁ K₂ : Submodule ℝ E} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (h : K₁ = K₂) (x : E) : K₁.starProjection x = K₂.starProjection x := by
  subst h; rfl

/-- Positive (or nonzero) scaling invariance of `shiftedLeverage` in `v`: replacing `v` by `c • v`
(`c ≠ 0`) leaves `shiftedLeverage` unchanged. -/
theorem shiftedLeverage_smul (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (F : Finset (Fin n))
    (lam : ℝ) {c : ℝ} (hc : c ≠ 0) (k : Fin n) :
    shiftedLeverage q hq V (c • v) F lam k = shiftedLeverage q hq V v F lam k := by
  have horth : wOrthogonal q (c • v) = wOrthogonal q v := by
    ext x
    change wInner q (c • v) x = 0 ↔ wInner q v x = 0
    rw [wInner_smul_left, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hc, Or.inr⟩
  have hdual : shiftedDualVec q hq (c • v) F lam k = shiftedDualVec q hq v F lam k := by
    unfold shiftedDualVec
    rw [restrictVec_smul, map_smul, smul_smul, subsetWeight_smul]
    congr 2
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hW : subsetWeight q v F = 0
    · simp [hW]
    · field_simp [hc, hW]
  have hsub : weightedSubspace q hq (V ⊓ wOrthogonal q (c • v)) =
      weightedSubspace q hq (V ⊓ wOrthogonal q v) := by
    rw [horth]
  unfold shiftedLeverage
  rw [hdual, starProjection_congr_local hsub]

private theorem inner_weightEquiv_shiftedDualVec (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin n → ℝ) (F : Finset (Fin n)) (lam : ℝ) (y : Fin n → ℝ) (k : Fin n) :
    inner ℝ (weightEquiv q hq y) (shiftedDualVec q hq v F lam k) =
      coloopShiftMap q v F lam y k / Real.sqrt (q k) := by
  unfold shiftedDualVec
  rw [inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
    ← wInner_eq_inner q hq]
  simp only [weightEquiv_apply, one_mul, coloopShiftMap_apply, coloopShiftTime,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial]
  ring

private theorem starProjection_perp_local (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n)) :
    ∀ z ∈ K, inner ℝ z (e - K.starProjection e) = 0 := by
  intro z hz
  exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal e) z hz

/-- **Coordinate Rounding Bound under Linear Time-Shift (`shiftedRounding_of_coloopSplit`):**
For EVERY `y ∈ V ⊓ wOrthogonal q v`, subset `F : Finset (Fin n)`, shift parameter `λ : ℝ`,
and coordinate `k : Fin n`:
`|T_λ(y)_k| ≤ √(wNormSq q y) * √(q_k * h̃_k)`. -/
theorem shiftedRounding_of_coloopSplit (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (F : Finset (Fin n)) (lam : ℝ)
    {y : Fin n → ℝ} (hy : y ∈ V ⊓ wOrthogonal q v) (k : Fin n) :
    |coloopShiftMap q v F lam y k| ≤
      Real.sqrt (wNormSq q y) * Real.sqrt (q k * shiftedLeverage q hq V v F lam k) := by
  set L := V ⊓ wOrthogonal q v
  set K := weightedSubspace q hq L
  set e := shiftedDualVec q hq v F lam k
  set p := K.starProjection e
  set z := weightEquiv q hq y
  have hz : z ∈ K := Submodule.mem_map_of_mem hy
  have hcore := rounding_core K e p z (Submodule.starProjection_apply_mem K e)
    (starProjection_perp_local K e) hz
  have hinner : inner ℝ z e = coloopShiftMap q v F lam y k / Real.sqrt (q k) :=
    inner_weightEquiv_shiftedDualVec q hq v F lam y k
  have hsq_pos : 0 < Real.sqrt (q k) := Real.sqrt_pos.mpr (hq k)
  have habs : |coloopShiftMap q v F lam y k| / Real.sqrt (q k) ≤ ‖z‖ * ‖p‖ := by
    have h1 := hcore.2.1
    rw [hinner, abs_div, abs_of_pos hsq_pos] at h1
    exact h1
  have hmul : |coloopShiftMap q v F lam y k| ≤ ‖z‖ * (Real.sqrt (q k) * ‖p‖) := by
    have h1 := (div_le_iff₀ hsq_pos).mp habs
    linarith
  have hz_eq : ‖z‖ = Real.sqrt (wNormSq q y) := by
    rw [wNormSq_eq_norm_sq q hq y, Real.sqrt_sq (norm_nonneg z)]
  have hp_eq : Real.sqrt (q k) * ‖p‖ = Real.sqrt (q k * shiftedLeverage q hq V v F lam k) := by
    unfold shiftedLeverage
    rw [Real.sqrt_mul (hq k).le, Real.sqrt_sq (norm_nonneg p)]
  rw [hz_eq, hp_eq] at hmul
  exact hmul

/-- **Shifted Rounding Bound on `wProjOff q v y` (`shiftedRounding_projOff`):**
For `y, v ∈ V`, with `y_perp = wProjOff q v y` and shifted time
`τ' = ⟨y, v⟩_q / ‖v‖_q² + λ * ⟨y_perp, v_F⟩_q / W_F`, we have `T_λ(y_perp) = y - τ' • v` and
`|y k - τ' * v k| ≤ √(wNormSq q y_perp) * √(q_k * h̃_k)`. -/
theorem shiftedRounding_projOff (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v y : Fin n → ℝ} (hv : v ∈ V) (hy : y ∈ V)
    (F : Finset (Fin n)) (lam : ℝ) :
    let y_perp := wProjOff q v y
    let τ' := wInner q y v / wNormSq q v + coloopShiftTime q v F lam y_perp
    coloopShiftMap q v F lam y_perp = y - τ' • v ∧
    ∀ k : Fin n,
      |y k - τ' * v k| ≤
        Real.sqrt (wNormSq q y_perp) * Real.sqrt (q k * shiftedLeverage q hq V v F lam k) := by
  intro y_perp τ'
  have heq : coloopShiftMap q v F lam y_perp = y - τ' • v := by
    ext k
    simp only [coloopShiftMap_apply, y_perp, wProjOff, τ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨heq, fun k => ?_⟩
  have hmem : y_perp ∈ V ⊓ wOrthogonal q v := wProjOff_mem_inf hq V hv hy
  have h := shiftedRounding_of_coloopSplit q hq V v F lam hmem k
  have hk : coloopShiftMap q v F lam y_perp k = y k - τ' * v k := congrFun heq k
  rwa [hk] at h

end ShiftedLeverageDef

/-! ## §2  Three-Piece Orthogonal Decomposition & Theorem 3.2 Exact Identities -/

section ColoopDecompAndTheorem32

variable {n : ℕ}

/-- Coordinate subspace `ℝ^S = {x : Fin n → ℝ | ∀ k ∉ S, x k = 0}` supported on `S`. -/
def coloopCoordSubspace (S : Finset (Fin n)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ k ∉ S, x k = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  smul_mem' c _ hx k hk := by simp [hx k hk]

@[simp]
theorem mem_coloopCoordSubspace {S : Finset (Fin n)} {x : Fin n → ℝ} :
    x ∈ coloopCoordSubspace S ↔ ∀ k ∉ S, x k = 0 := Iff.rfl

theorem coloopCoordSubspace_le_of_coloops {V : Submodule ℝ (Fin n → ℝ)} {S : Finset (Fin n)}
    (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V) :
    coloopCoordSubspace S ≤ V := by
  intro x hx
  have hx_eq : x = ∑ i ∈ S, x i • Pi.single i (1 : ℝ) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hk : k ∈ S
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik.symm]
      · intro hnot; exact (hnot hk).elim
    · rw [hx k hk]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hki : k ≠ i := fun h => hk (h ▸ hi)
      simp [hki]
  rw [hx_eq]
  exact Submodule.sum_mem V fun i hi => V.smul_mem (x i) (hS i hi)

theorem restrictVec_mem_coloopCoordSubspace (S : Finset (Fin n)) (v : Fin n → ℝ) :
    restrictVec S v ∈ coloopCoordSubspace S := by
  intro k hk
  simp [restrictVec, hk]

theorem restrictVec_compl_mem_contractSubspace {V : Submodule ℝ (Fin n → ℝ)} {S : Finset (Fin n)}
    (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V) {x : Fin n → ℝ} (hx : x ∈ V) :
    restrictVec Sᶜ x ∈ contractSubspace V S := by
  refine ⟨?_, fun i hi => by simp [restrictVec, hi]⟩
  have hsub : restrictVec Sᶜ x = x - restrictVec S x := by
    have h := restrictVec_add_compl S x
    ext k
    have hk := congrFun h k
    simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢
    linarith
  rw [hsub]
  exact V.sub_mem hx (coloopCoordSubspace_le_of_coloops hS (restrictVec_mem_coloopCoordSubspace S x))

/-- Cross-coupling unit vector `u_* = √(W_F W_S / W) • (v_F / W_F - v_S / W_S) ∈ L_j`. -/
noncomputable def crossCouplingVec (q v : Fin n → ℝ) (S : Finset (Fin n)) : Fin n → ℝ :=
  let WF := subsetWeight q v Sᶜ
  let WS := subsetWeight q v S
  let W := wNormSq q v
  Real.sqrt (WF * WS / W) • ((1 / WF) • restrictVec Sᶜ v - (1 / WS) • restrictVec S v)

/-- Non-coloop orthogonal subspace `L_F = contractSubspace V S ⊓ wOrthogonal q v_F`. -/
def nonColoopOrthSubspace (q : Fin n → ℝ) (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ)
    (S : Finset (Fin n)) : Submodule ℝ (Fin n → ℝ) :=
  contractSubspace V S ⊓ wOrthogonal q (restrictVec Sᶜ v)

/-- Coloop orthogonal subspace `L_S = coloopCoordSubspace S ⊓ wOrthogonal q v_S`. -/
def coloopOrthSubspace (q : Fin n → ℝ) (v : Fin n → ℝ) (S : Finset (Fin n)) :
    Submodule ℝ (Fin n → ℝ) :=
  coloopCoordSubspace S ⊓ wOrthogonal q (restrictVec S v)

/-- **Three-Piece Orthogonal Decomposition (`coloopSplit_orthogonal_decomp`):**
Given `v ∈ V`, coloop set `S` (`∀ i ∈ S, e_i ∈ V`), `0 < W_F`, and `0 < W_S`, the subspace
`L_j = V ⊓ wOrthogonal q v` decomposes as the pairwise `wInner q`-orthogonal direct sum
`L_j = L_F ⊕_⊥ L_S ⊕_⊥ span(u_*)` with `‖u_*‖_q² = 1`. -/
theorem coloopSplit_orthogonal_decomp (q : Fin n → ℝ) (V : Submodule ℝ (Fin n → ℝ))
    {v : Fin n → ℝ} (hvV : v ∈ V) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (hWF : 0 < subsetWeight q v Sᶜ) (hWS : 0 < subsetWeight q v S) :
    let L := V ⊓ wOrthogonal q v
    let LF := nonColoopOrthSubspace q V v S
    let LS := coloopOrthSubspace q v S
    let uStar := crossCouplingVec q v S
    LF ≤ L ∧ LS ≤ L ∧ uStar ∈ L ∧
    wNormSq q uStar = 1 ∧
    (∀ x ∈ LF, ∀ y ∈ LS, wInner q x y = 0) ∧
    (∀ x ∈ LF, wInner q x uStar = 0) ∧
    (∀ y ∈ LS, wInner q y uStar = 0) ∧
    (∀ y ∈ L, ∃ yF ∈ LF, ∃ yS ∈ LS, ∃ α : ℝ, y = yF + yS + α • uStar) := by
  intro L LF LS uStar
  set WF := subsetWeight q v Sᶜ
  set WS := subsetWeight q v S
  set W := wNormSq q v
  have hW_eq : W = WF + WS := by
    have h := wNormSq_eq_subsetWeight_add_compl q v S
    linarith
  have hW_pos : 0 < W := by linarith
  have hWF_ne : WF ≠ 0 := hWF.ne'
  have hWS_ne : WS ≠ 0 := hWS.ne'
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have hvF_V : restrictVec Sᶜ v ∈ V :=
    (restrictVec_compl_mem_contractSubspace hS hvV).1
  have hvS_V : restrictVec S v ∈ V :=
    coloopCoordSubspace_le_of_coloops hS (restrictVec_mem_coloopCoordSubspace S v)
  have hv_split : restrictVec Sᶜ v + restrictVec S v = v := by
    rw [add_comm]; exact restrictVec_add_compl S v
  have hdisj_FS : Disjoint Sᶜ S := disjoint_compl_left
  have hvFS_orth : wInner q (restrictVec Sᶜ v) (restrictVec S v) = 0 :=
    wInner_restrictVec_disjoint q v v hdisj_FS
  -- 1. `LF ≤ L`
  have hLF_le : LF ≤ L := by
    intro x hx
    refine ⟨hx.1.1, ?_⟩
    show wInner q v x = 0
    rw [← hv_split, wInner_add_left]
    have h1 : wInner q (restrictVec Sᶜ v) x = 0 := hx.2
    have h2 : wInner q (restrictVec S v) x = 0 := by
      rw [wInner_comm]
      exact wInner_eq_zero_of_disjoint_support q x (restrictVec S v) S
        hx.1.2 (fun k hk => by simp [restrictVec, hk])
    linarith
  -- 2. `LS ≤ L`
  have hLS_le : LS ≤ L := by
    intro y hy
    refine ⟨coloopCoordSubspace_le_of_coloops hS hy.1, ?_⟩
    show wInner q v y = 0
    rw [← hv_split, wInner_add_left]
    have h1 : wInner q (restrictVec Sᶜ v) y = 0 :=
      wInner_eq_zero_of_disjoint_support q (restrictVec Sᶜ v) y S
        (fun k hk => by simp [restrictVec, hk]) hy.1
    have h2 : wInner q (restrictVec S v) y = 0 := hy.2
    linarith
  -- 3. `uStar ∈ L`
  have huStar_mem : uStar ∈ L := by
    refine ⟨V.smul_mem _ (V.sub_mem (V.smul_mem _ hvF_V) (V.smul_mem _ hvS_V)), ?_⟩
    show wInner q v uStar = 0
    unfold uStar crossCouplingVec
    rw [wInner_smul_right, wInner_comm, wInner_sub_left, wInner_smul_left, wInner_smul_left,
      wInner_comm q (restrictVec Sᶜ v) v, wInner_comm q (restrictVec S v) v,
      wInner_restrictVec_self, wInner_restrictVec_self]
    change Real.sqrt (WF * WS / W) * (1 / WF * WF - 1 / WS * WS) = 0
    field_simp [hWF_ne, hWS_ne]
    ring
  -- 4. `wNormSq q uStar = 1`
  have huStar_norm : wNormSq q uStar = 1 := by
    have hsq_r : Real.sqrt (WF * WS / W) ^ 2 = WF * WS / W :=
      Real.sq_sqrt (by positivity : 0 ≤ WF * WS / W)
    change wInner q
      (Real.sqrt (WF * WS / W) • ((1 / WF) • restrictVec Sᶜ v - (1 / WS) • restrictVec S v))
      (Real.sqrt (WF * WS / W) • ((1 / WF) • restrictVec Sᶜ v - (1 / WS) • restrictVec S v)) = 1
    rw [wInner_smul_left, wInner_smul_right, ← mul_assoc, ← sq, hsq_r]
    have hsub_inner :
        wInner q ((1 / WF) • restrictVec Sᶜ v - (1 / WS) • restrictVec S v)
          ((1 / WF) • restrictVec Sᶜ v - (1 / WS) • restrictVec S v) =
        (1 / WF) ^ 2 * WF + (1 / WS) ^ 2 * WS := by
      have hwsub_r : ∀ a b c : Fin n → ℝ, wInner q a (b - c) = wInner q a b - wInner q a c := by
        intro a b c; rw [wInner_comm, wInner_sub_left, wInner_comm q b a, wInner_comm q c a]
      rw [wInner_sub_left, hwsub_r, hwsub_r]
      simp only [wInner_smul_left, wInner_smul_right]
      have hF : wInner q (restrictVec Sᶜ v) (restrictVec Sᶜ v) = WF := wNormSq_restrictVec q v Sᶜ
      have hS' : wInner q (restrictVec S v) (restrictVec S v) = WS := wNormSq_restrictVec q v S
      rw [hF, hS', hvFS_orth, wInner_comm q (restrictVec S v), hvFS_orth]
      ring
    rw [hsub_inner]
    field_simp [hWF_ne, hWS_ne, hW_ne]
    linarith
  -- 5. Pairwise orthogonality
  have hFS_orth : ∀ x ∈ LF, ∀ y ∈ LS, wInner q x y = 0 := fun x hx y hy =>
    wInner_eq_zero_of_disjoint_support q x y S hx.1.2 hy.1
  have hFu_orth : ∀ x ∈ LF, wInner q x uStar = 0 := by
    intro x hx
    unfold uStar crossCouplingVec
    rw [wInner_smul_right, wInner_comm, wInner_sub_left, wInner_smul_left, wInner_smul_left]
    have h1 : wInner q (restrictVec Sᶜ v) x = 0 := hx.2
    have h2 : wInner q (restrictVec S v) x = 0 := by
      rw [wInner_comm]
      exact wInner_eq_zero_of_disjoint_support q x (restrictVec S v) S
        hx.1.2 (fun k hk => by simp [restrictVec, hk])
    rw [h1, h2]; ring
  have hSu_orth : ∀ y ∈ LS, wInner q y uStar = 0 := by
    intro y hy
    unfold uStar crossCouplingVec
    rw [wInner_smul_right, wInner_comm, wInner_sub_left, wInner_smul_left, wInner_smul_left]
    have h1 : wInner q (restrictVec Sᶜ v) y = 0 :=
      wInner_eq_zero_of_disjoint_support q (restrictVec Sᶜ v) y S
        (fun k hk => by simp [restrictVec, hk]) hy.1
    have h2 : wInner q (restrictVec S v) y = 0 := hy.2
    rw [h1, h2]; ring
  -- 6. Spanning decomposition of every `y ∈ L`
  refine ⟨hLF_le, hLS_le, huStar_mem, huStar_norm, hFS_orth, hFu_orth, hSu_orth, ?_⟩
  intro y hy
  set y1 := restrictVec Sᶜ y
  set y2 := restrictVec S y
  have hy_split : y = y1 + y2 := by
    rw [add_comm]; exact (restrictVec_add_compl S y).symm
  have hy1_VF : y1 ∈ contractSubspace V S := restrictVec_compl_mem_contractSubspace hS hy.1
  have hy2_RS : y2 ∈ coloopCoordSubspace S := restrictVec_mem_coloopCoordSubspace S y
  set c := wInner q y (restrictVec Sᶜ v)
  have hc1 : wInner q (restrictVec Sᶜ v) y1 = c := by
    dsimp [c, y1]
    rw [wInner_comm, wInner_restrictVec_right, wInner_restrictVec_right]
    exact Finset.sum_congr rfl fun k hk => by simp [restrictVec, hk]
  have hc2 : wInner q (restrictVec S v) y2 = -c := by
    have h0 : wInner q v y = 0 := hy.2
    rw [← hv_split, wInner_add_left] at h0
    have h1 : wInner q (restrictVec Sᶜ v) y = c := by rw [wInner_comm]
    have h2 : wInner q (restrictVec S v) y = wInner q (restrictVec S v) y2 := by
      rw [wInner_restrictVec_left, wInner_restrictVec_left]
      exact Finset.sum_congr rfl fun k hk => by simp [y2, restrictVec, hk]
    linarith
  set yF := y1 - (c / WF) • restrictVec Sᶜ v
  set yS := y2 + (c / WS) • restrictVec S v
  set α := c * Real.sqrt (W / (WF * WS))
  have hyF_mem : yF ∈ LF := by
    refine ⟨(contractSubspace V S).sub_mem hy1_VF
      ((contractSubspace V S).smul_mem _ (restrictVec_compl_mem_contractSubspace hS hvV)), ?_⟩
    show wInner q (restrictVec Sᶜ v) yF = 0
    dsimp [yF]
    rw [wInner_comm, wInner_sub_left, wInner_smul_left, wInner_comm q y1, hc1]
    have hF : wInner q (restrictVec Sᶜ v) (restrictVec Sᶜ v) = WF := wNormSq_restrictVec q v Sᶜ
    rw [hF]
    field_simp [hWF_ne]
    ring
  have hyS_mem : yS ∈ LS := by
    refine ⟨(coloopCoordSubspace S).add_mem hy2_RS
      ((coloopCoordSubspace S).smul_mem _ (restrictVec_mem_coloopCoordSubspace S v)), ?_⟩
    show wInner q (restrictVec S v) yS = 0
    dsimp [yS]
    rw [wInner_add_right, wInner_smul_right, hc2]
    have hS' : wInner q (restrictVec S v) (restrictVec S v) = WS := wNormSq_restrictVec q v S
    rw [hS']
    field_simp [hWS_ne]
    ring
  refine ⟨yF, hyF_mem, yS, hyS_mem, α, ?_⟩
  have hαu : α • uStar = (c / WF) • restrictVec Sᶜ v - (c / WS) • restrictVec S v := by
    dsimp [α, uStar, crossCouplingVec]
    rw [smul_smul, mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ W / (WF * WS))]
    have hprod : W / (WF * WS) * (WF * WS / W) = 1 := by field_simp [hWF_ne, hWS_ne, hW_ne]
    rw [hprod, Real.sqrt_one, mul_one, smul_sub, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [hαu]
  dsimp [yF, yS]
  rw [hy_split]
  module

/-- Orthogonal projection Pythagorean identity on a 3-piece pairwise orthogonal decomposition
`K = K_F ⊕_⊥ K_S ⊕_⊥ span(uE)` (`‖uE‖ = 1`). -/
private theorem starProjection_three_piece_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K KF KS : Submodule ℝ E) [KF.HasOrthogonalProjection] [KS.HasOrthogonalProjection]
    [K.HasOrthogonalProjection]
    (uE : E)
    (hKF : KF ≤ K) (hKS : KS ≤ K) (huK : uE ∈ K) (hu_norm : ‖uE‖ = 1)
    (hFS : ∀ x ∈ KF, ∀ y ∈ KS, inner ℝ x y = 0)
    (hFu : ∀ x ∈ KF, inner ℝ x uE = 0)
    (hSu : ∀ y ∈ KS, inner ℝ y uE = 0)
    (hspan : ∀ y ∈ K, ∃ yF ∈ KF, ∃ yS ∈ KS, ∃ α : ℝ, y = yF + yS + α • uE)
    (x : E) :
    ‖K.starProjection x‖ ^ 2 =
      ‖KF.starProjection x‖ ^ 2 + ‖KS.starProjection x‖ ^ 2 + (inner ℝ x uE) ^ 2 := by
  set pF := KF.starProjection x
  set pS := KS.starProjection x
  set α := inner ℝ x uE
  set p := pF + pS + α • uE
  have hpF_mem : pF ∈ KF := Submodule.starProjection_apply_mem KF x
  have hpS_mem : pS ∈ KS := Submodule.starProjection_apply_mem KS x
  have hp_mem : p ∈ K := K.add_mem (K.add_mem (hKF hpF_mem) (hKS hpS_mem)) (K.smul_mem α huK)
  have hu_self : inner ℝ uE uE = 1 := by
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hp_perp : ∀ z ∈ K, inner ℝ z (x - p) = 0 := by
    intro z hz
    rcases hspan z hz with ⟨zF, hzF, zS, hzS, β, rfl⟩
    have hzF_perp : inner ℝ zF (x - pF) = 0 :=
      (Submodule.mem_orthogonal KF _).mp (Submodule.sub_starProjection_mem_orthogonal x) zF hzF
    have hzS_perp : inner ℝ zS (x - pS) = 0 :=
      (Submodule.mem_orthogonal KS _).mp (Submodule.sub_starProjection_mem_orthogonal x) zS hzS
    have h1 : inner ℝ zF (x - p) = 0 := by
      have heq : x - p = (x - pF) - pS - α • uE := by dsimp [p]; abel
      rw [heq, inner_sub_right, inner_sub_right, hzF_perp, hFS zF hzF pS hpS_mem,
        real_inner_smul_right, hFu zF hzF]
      ring
    have h2 : inner ℝ zS (x - p) = 0 := by
      have heq : x - p = (x - pS) - pF - α • uE := by dsimp [p]; abel
      rw [heq, inner_sub_right, inner_sub_right, hzS_perp, real_inner_comm pF zS,
        hFS pF hpF_mem zS hzS, real_inner_smul_right, hSu zS hzS]
      ring
    have h3 : inner ℝ (β • uE) (x - p) = 0 := by
      rw [real_inner_smul_left, inner_sub_right]
      dsimp [p]
      rw [inner_add_right, inner_add_right, real_inner_comm pF uE, hFu pF hpF_mem,
        real_inner_comm pS uE, hSu pS hpS_mem, real_inner_smul_right, hu_self,
        real_inner_comm x uE]
      ring
    rw [inner_add_left, inner_add_left, h1, h2, h3]
    ring
  have hproj_eq : K.starProjection x = p := by
    have hdiff_mem : K.starProjection x - p ∈ K :=
      K.sub_mem (Submodule.starProjection_apply_mem K x) hp_mem
    have hK_perp := (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      (K.starProjection x - p) hdiff_mem
    have hP_perp := hp_perp (K.starProjection x - p) hdiff_mem
    have hsq : inner ℝ (K.starProjection x - p) (K.starProjection x - p) = 0 := by
      calc
        inner ℝ (K.starProjection x - p) (K.starProjection x - p)
            = inner ℝ (K.starProjection x - p) ((x - p) - (x - K.starProjection x)) := by
                congr 1; abel
        _ = inner ℝ (K.starProjection x - p) (x - p) -
              inner ℝ (K.starProjection x - p) (x - K.starProjection x) := inner_sub_right _ _ _
        _ = 0 := by rw [hP_perp, hK_perp, sub_self]
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq
    exact hsq
  rw [hproj_eq]
  dsimp [p]
  have h1 : inner ℝ (pF + pS) (α • uE) = 0 := by
    rw [inner_add_left, real_inner_smul_right, real_inner_smul_right,
      hFu pF hpF_mem, hSu pS hpS_mem]; ring
  rw [norm_add_sq_real, h1, mul_zero, add_zero, norm_add_sq_real, hFS pF hpF_mem pS hpS_mem,
    mul_zero, add_zero, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]

/-- Helper: orthogonal projection of any vector in `Kᗮ` onto `K` is `0`. -/
private theorem starProjection_eq_zero_of_mem_orth
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {e : EuclideanSpace ℝ (Fin n)}
    (he : e ∈ Kᗮ) : K.starProjection e = 0 := by
  have hp_mem : K.starProjection e ∈ K := Submodule.starProjection_apply_mem K e
  have h1 : inner ℝ (K.starProjection e) e = 0 := (Submodule.mem_orthogonal K e).mp he _ hp_mem
  have h2 : inner ℝ (K.starProjection e) (e - K.starProjection e) = 0 :=
    starProjection_perp_local K e _ hp_mem
  rw [inner_sub_right, h1, zero_sub, neg_eq_zero, real_inner_self_eq_norm_sq,
    sq_eq_zero_iff, norm_eq_zero] at h2
  exact h2

/-- Leverage score on `coloopCoordSubspace S` is `1` on `S` and `0` outside `S`. -/
theorem leverageScore_coloopCoordSubspace (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (S : Finset (Fin n)) (k : Fin n) :
    leverageScore q hq (coloopCoordSubspace S) k = if k ∈ S then 1 else 0 := by
  rw [leverageScore_eq_norm_sq]
  set K := weightedSubspace q hq (coloopCoordSubspace S)
  set e := EuclideanSpace.single k (1 : ℝ)
  by_cases hk : k ∈ S
  · simp only [hk, ↓reduceIte]
    have heK : e ∈ K := by
      refine ⟨Real.sqrt (q k) • Pi.single k (1 : ℝ), ?_, ?_⟩
      · intro j hj
        have hjk : j ≠ k := fun h => hj (h ▸ hk)
        simp [Pi.single_eq_of_ne hjk]
      · ext j
        change (Real.sqrt (q k) * (Pi.single k (1 : ℝ) : Fin n → ℝ) j) / Real.sqrt (q j) = e.ofLp j
        by_cases hjk : j = k
        · subst hjk
          have hsq : Real.sqrt (q j) ≠ 0 := (Real.sqrt_pos.mpr (hq j)).ne'
          simp [e, EuclideanSpace.single, div_self hsq]
        · simp [e, EuclideanSpace.single, hjk]
    rw [Submodule.starProjection_eq_self_iff.mpr heK]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]
    simp [e]
  · simp only [hk, ↓reduceIte]
    have he_orth : e ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨x, hx, rfl⟩
      rw [EuclideanSpace.inner_single_right]
      change (1 : ℝ) * (weightEquiv q hq x).ofLp k = 0
      simp [weightEquiv_apply, hx k hk]
    rw [starProjection_eq_zero_of_mem_orth K he_orth, norm_zero, zero_pow two_ne_zero]

/-- For `k ∈ Sᶜ`, `L_F` has zero projection on `S`, and `L_S` has zero projection on `Sᶜ`. -/
private theorem starProjection_nonColoop_shiftedDualVec (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (S : Finset (Fin n)) (lam : ℝ) (k : Fin n) :
    (weightedSubspace q hq (nonColoopOrthSubspace q V v S)).starProjection
      (shiftedDualVec q hq v Sᶜ lam k) =
    (weightedSubspace q hq (nonColoopOrthSubspace q V v S)).starProjection
      (EuclideanSpace.single k (1 : ℝ)) := by
  set KF := weightedSubspace q hq (nonColoopOrthSubspace q V v S)
  unfold shiftedDualVec
  rw [map_sub, map_smul]
  have hvF_orth : weightEquiv q hq (restrictVec Sᶜ v) ∈ KFᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨x, hx, rfl⟩
    change inner ℝ (weightEquiv q hq x) (weightEquiv q hq (restrictVec Sᶜ v)) = 0
    rw [← wInner_eq_inner q hq, wInner_comm]
    exact hx.2
  rw [starProjection_eq_zero_of_mem_orth KF hvF_orth, smul_zero, sub_zero]

private theorem starProjection_coloop_shiftedDualVec (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin n → ℝ) (S : Finset (Fin n)) (lam : ℝ) (k : Fin n) :
    (weightedSubspace q hq (coloopOrthSubspace q v S)).starProjection
      (shiftedDualVec q hq v Sᶜ lam k) =
    (weightedSubspace q hq (coloopOrthSubspace q v S)).starProjection
      (EuclideanSpace.single k (1 : ℝ)) := by
  set KS := weightedSubspace q hq (coloopOrthSubspace q v S)
  unfold shiftedDualVec
  rw [map_sub, map_smul]
  have hvF_orth : weightEquiv q hq (restrictVec Sᶜ v) ∈ KSᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, hy, rfl⟩
    change inner ℝ (weightEquiv q hq y) (weightEquiv q hq (restrictVec Sᶜ v)) = 0
    rw [← wInner_eq_inner q hq, wInner_comm]
    exact wInner_eq_zero_of_disjoint_support q (restrictVec Sᶜ v) y S
      (fun i hi => by simp [restrictVec, hi]) hy.1
  rw [starProjection_eq_zero_of_mem_orth KS hvF_orth, smul_zero, sub_zero]

private theorem starProjection_nonColoop_single_of_mem_coloop (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (S : Finset (Fin n)) {i : Fin n} (hi : i ∈ S) :
    (weightedSubspace q hq (nonColoopOrthSubspace q V v S)).starProjection
      (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  set KF := weightedSubspace q hq (nonColoopOrthSubspace q V v S)
  apply starProjection_eq_zero_of_mem_orth KF
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨x, hx, rfl⟩
  rw [EuclideanSpace.inner_single_right]
  change (1 : ℝ) * (weightEquiv q hq x).ofLp i = 0
  simp [weightEquiv_apply, hx.1.2 i hi]

private theorem starProjection_coloop_single_of_not_mem_coloop (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin n → ℝ) (S : Finset (Fin n)) {k : Fin n} (hk : k ∉ S) :
    (weightedSubspace q hq (coloopOrthSubspace q v S)).starProjection
      (EuclideanSpace.single k (1 : ℝ)) = 0 := by
  set KS := weightedSubspace q hq (coloopOrthSubspace q v S)
  apply starProjection_eq_zero_of_mem_orth KS
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨y, hy, rfl⟩
  rw [EuclideanSpace.inner_single_right]
  change (1 : ℝ) * (weightEquiv q hq y).ofLp k = 0
  simp [weightEquiv_apply, hy.1 k hk]

private theorem inner_shiftedDualVec_crossCoupling (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (v : Fin n → ℝ) (S : Finset (Fin n)) (lam : ℝ)
    (hWF : 0 < subsetWeight q v Sᶜ) (hWS : 0 < subsetWeight q v S) (k : Fin n) :
    let WF := subsetWeight q v Sᶜ
    let WS := subsetWeight q v S
    let W := wNormSq q v
    inner ℝ (shiftedDualVec q hq v Sᶜ lam k) (weightEquiv q hq (crossCouplingVec q v S)) =
      if k ∈ S then
        -(Real.sqrt (WF / (W * WS)) + lam * Real.sqrt (WS / (W * WF))) * (v k / Real.sqrt (q k))
      else
        (1 - lam) * Real.sqrt (WS / (W * WF)) * (v k / Real.sqrt (q k)) := by
  intro WF WS W
  have hWF' : 0 < WF := hWF
  have hWS' : 0 < WS := hWS
  have hW_eq : W = WF + WS := by
    have h := wNormSq_eq_subsetWeight_add_compl q v S; linarith
  have hW_pos : 0 < W := by linarith
  have hWF_ne : WF ≠ 0 := hWF'.ne'
  have hWS_ne : WS ≠ 0 := hWS'.ne'
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have hinner_vF_u :
      inner ℝ (weightEquiv q hq (restrictVec Sᶜ v)) (weightEquiv q hq (crossCouplingVec q v S)) =
        Real.sqrt (WF * WS / W) := by
    rw [← wInner_eq_inner q hq]
    unfold crossCouplingVec
    rw [wInner_smul_right, wInner_comm, wInner_sub_left, wInner_smul_left, wInner_smul_left]
    have hF : wInner q (restrictVec Sᶜ v) (restrictVec Sᶜ v) = WF := wNormSq_restrictVec q v Sᶜ
    have hFS : wInner q (restrictVec S v) (restrictVec Sᶜ v) = 0 :=
      wInner_restrictVec_disjoint q v v disjoint_compl_right
    rw [hF, hFS]
    change Real.sqrt (WF * WS / W) * (1 / WF * WF - 1 / WS * 0) = Real.sqrt (WF * WS / W)
    field_simp [hWF_ne]
    ring
  have hsq1 : Real.sqrt (WF * WS / W) / WF = Real.sqrt (WS / (W * WF)) := by
    calc
      Real.sqrt (WF * WS / W) / WF
          = Real.sqrt (WF * WS / W) / Real.sqrt (WF ^ 2) := by rw [Real.sqrt_sq hWF'.le]
      _ = Real.sqrt (WF * WS / W / WF ^ 2) := (Real.sqrt_div (by positivity) _).symm
      _ = Real.sqrt (WS / (W * WF)) := by congr 1; field_simp [hWF_ne, hW_ne]
  have hsq2 : Real.sqrt (WF * WS / W) / WS = Real.sqrt (WF / (W * WS)) := by
    calc
      Real.sqrt (WF * WS / W) / WS
          = Real.sqrt (WF * WS / W) / Real.sqrt (WS ^ 2) := by rw [Real.sqrt_sq hWS'.le]
      _ = Real.sqrt (WF * WS / W / WS ^ 2) := (Real.sqrt_div (by positivity) _).symm
      _ = Real.sqrt (WF / (W * WS)) := by congr 1; field_simp [hWS_ne, hW_ne]
  unfold shiftedDualVec
  rw [inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left, hinner_vF_u]
  simp only [weightEquiv_apply, crossCouplingVec, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, restrictVec, Finset.mem_compl, starRingEnd_apply, star_trivial]
  by_cases hk : k ∈ S
  · simp only [hk, not_true_eq_false, ↓reduceIte, mul_zero, zero_sub]
    have h1 : Real.sqrt (WF * WS / W) * -(1 / WS * v k) / Real.sqrt (q k) =
        -Real.sqrt (WF / (W * WS)) * (v k / Real.sqrt (q k)) := by
      rw [← hsq2]; ring
    have h2 : lam * (v k / Real.sqrt (q k)) / WF * Real.sqrt (WF * WS / W) =
        lam * Real.sqrt (WS / (W * WF)) * (v k / Real.sqrt (q k)) := by
      rw [← hsq1]; ring
    rw [h1, h2]; ring
  · simp only [hk, not_false_eq_true, ↓reduceIte, mul_zero, sub_zero]
    have h1 : Real.sqrt (WF * WS / W) * (1 / WF * v k) / Real.sqrt (q k) =
        Real.sqrt (WS / (W * WF)) * (v k / Real.sqrt (q k)) := by
      rw [← hsq1]; ring
    have h2 : lam * (v k / Real.sqrt (q k)) / WF * Real.sqrt (WF * WS / W) =
        lam * Real.sqrt (WS / (W * WF)) * (v k / Real.sqrt (q k)) := by
      rw [← hsq1]; ring
    rw [h1, h2]; ring

/-- **Theorem 3.2 (Exact Non-Coloop Formula on `F = Sᶜ`):**
For every `k ∈ Sᶜ`:
`h̃_k = h_k(L_F) + (1 - λ)² * (w_k / W_F) * (1 - W_F / W)`. -/
theorem shiftedLeverage_mem_compl (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (hWF : 0 < subsetWeight q v Sᶜ) (hWS : 0 < subsetWeight q v S)
    (lam : ℝ) {k : Fin n} (hk : k ∈ Sᶜ) :
    shiftedLeverage q hq V v Sᶜ lam k =
      leverageScore q hq (nonColoopOrthSubspace q V v S) k +
        (1 - lam) ^ 2 * (coordWeight q v k / subsetWeight q v Sᶜ) *
          (1 - subsetWeight q v Sᶜ / wNormSq q v) := by
  set WF := subsetWeight q v Sᶜ
  set WS := subsetWeight q v S
  set W := wNormSq q v
  have hW_eq : W = WF + WS := by
    have h := wNormSq_eq_subsetWeight_add_compl q v S; linarith
  have hW_pos : 0 < W := by linarith
  have hdecomp := coloopSplit_orthogonal_decomp q V hvV S hS hWF hWS
  set Φ := weightEquiv q hq
  set K := weightedSubspace q hq (V ⊓ wOrthogonal q v)
  set KF := weightedSubspace q hq (nonColoopOrthSubspace q V v S)
  set KS := weightedSubspace q hq (coloopOrthSubspace q v S)
  set uE := Φ (crossCouplingVec q v S)
  have huE_norm : ‖uE‖ = 1 := by
    have hsq : ‖uE‖ ^ 2 = 1 := by
      rw [← wNormSq_eq_norm_sq q hq]; exact hdecomp.2.2.2.1
    nlinarith [norm_nonneg uE]
  have hpyth := starProjection_three_piece_norm_sq K KF KS uE
    (Submodule.map_mono hdecomp.1) (Submodule.map_mono hdecomp.2.1)
    (Submodule.mem_map_of_mem hdecomp.2.2.1) huE_norm
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change inner ℝ (weightEquiv q hq x) (weightEquiv q hq y) = 0
      rw [← wInner_eq_inner q hq]; exact hdecomp.2.2.2.2.1 x hx y hy)
    (by
      rintro _ ⟨x, hx, rfl⟩
      change inner ℝ (weightEquiv q hq x) (weightEquiv q hq (crossCouplingVec q v S)) = 0
      rw [← wInner_eq_inner q hq]; exact hdecomp.2.2.2.2.2.1 x hx)
    (by
      rintro _ ⟨y, hy, rfl⟩
      change inner ℝ (weightEquiv q hq y) (weightEquiv q hq (crossCouplingVec q v S)) = 0
      rw [← wInner_eq_inner q hq]; exact hdecomp.2.2.2.2.2.2.1 y hy)
    (by
      rintro _ ⟨y, hy, rfl⟩
      rcases hdecomp.2.2.2.2.2.2.2 y hy with ⟨yF, hyF, yS, hyS, α, rfl⟩
      exact ⟨Φ yF, Submodule.mem_map_of_mem hyF, Φ yS, Submodule.mem_map_of_mem hyS, α,
        by change Φ (yF + yS + α • crossCouplingVec q v S) = Φ yF + Φ yS + α • uE
           simp [uE, map_add, map_smul]⟩)
    (shiftedDualVec q hq v Sᶜ lam k)
  have hkS : k ∉ S := Finset.mem_compl.mp hk
  unfold shiftedLeverage
  rw [hpyth, starProjection_nonColoop_shiftedDualVec, starProjection_coloop_shiftedDualVec,
    starProjection_coloop_single_of_not_mem_coloop q hq v S hkS, norm_zero, zero_pow two_ne_zero,
    add_zero, ← leverageScore_eq_norm_sq,
    inner_shiftedDualVec_crossCoupling q hq v S lam hWF hWS k]
  simp only [hkS, ↓reduceIte]
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ WS / (W * WF)),
    Real.sq_sqrt (hq k).le]
  unfold coordWeight
  have hWS_eq : WS = W - WF := by linarith
  rw [hWS_eq]
  field_simp [hWF.ne', hW_pos.ne', (hq k).ne']

/-- **Theorem 3.2(2) Expanded Form on `F = Sᶜ`:**
`h̃_k = h_k(V_F) - w_k / W - (1 - (1 - λ)²) * (1 / W_F - 1 / W) * w_k`. -/
theorem shiftedLeverage_mem_compl_eq_sub (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (hWF : 0 < subsetWeight q v Sᶜ) (hWS : 0 < subsetWeight q v S)
    (lam : ℝ) {k : Fin n} (hk : k ∈ Sᶜ) :
    shiftedLeverage q hq V v Sᶜ lam k =
      leverageScore q hq (contractSubspace V S) k -
        coordWeight q v k / wNormSq q v -
        (1 - (1 - lam) ^ 2) * (1 / subsetWeight q v Sᶜ - 1 / wNormSq q v) * coordWeight q v k := by
  rw [shiftedLeverage_mem_compl q hq V hvV S hS hWF hWS lam hk]
  have hvF_ne : restrictVec Sᶜ v ≠ 0 := by
    intro h0
    have hW0 : subsetWeight q v Sᶜ = 0 := by
      rw [← wNormSq_restrictVec q v Sᶜ, h0]; unfold wNormSq wInner; simp
    linarith
  have hLF_eq := leverageScore_projOff_eq q hq (contractSubspace V S)
    (restrictVec_compl_mem_contractSubspace hS hvV) hvF_ne k
  have hsum_vF : ∑ i : Fin n, (restrictVec Sᶜ v i) ^ 2 / q i = subsetWeight q v Sᶜ := by
    rw [← wNormSq_restrictVec q v Sᶜ]
    unfold wNormSq wInner
    exact Finset.sum_congr rfl fun i _ => by ring
  have hk_val : (restrictVec Sᶜ v k) ^ 2 / q k = coordWeight q v k := by
    simp [restrictVec, hk, coordWeight]
  rw [hsum_vF, hk_val] at hLF_eq
  change leverageScore q hq (contractSubspace V S ⊓ wOrthogonal q (restrictVec Sᶜ v)) k + _ = _
  rw [hLF_eq]
  have hW_pos : 0 < wNormSq q v := by
    have h := wNormSq_eq_subsetWeight_add_compl q v S; linarith
  field_simp [hWF.ne', hW_pos.ne']
  ring

/-- **Theorem 3.2(2) (`L3+` Contraction on `F = Sᶜ`):**
For EVERY `λ ∈ [0, 1]` and EVERY `k ∈ Sᶜ`, `h̃_k ≤ 1 - w_k / W` and `h̃_k ≤ 1`. -/
theorem shiftedLeverage_le_one_sub_weight_div (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (hWF : 0 < subsetWeight q v Sᶜ) (hWS : 0 < subsetWeight q v S)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {k : Fin n} (hk : k ∈ Sᶜ) :
    shiftedLeverage q hq V v Sᶜ lam k ≤ 1 - coordWeight q v k / wNormSq q v := by
  rw [shiftedLeverage_mem_compl_eq_sub q hq V hvV S hS hWF hWS lam hk]
  have hlev_le1 : leverageScore q hq (contractSubspace V S) k ≤ 1 :=
    leverageScore_le_one q hq (contractSubspace V S) k
  have hW_eq : wNormSq q v = subsetWeight q v Sᶜ + subsetWeight q v S := by
    have h := wNormSq_eq_subsetWeight_add_compl q v S; linarith
  have hW_pos : 0 < wNormSq q v := by linarith
  have hdiff_nn : 0 ≤ 1 / subsetWeight q v Sᶜ - 1 / wNormSq q v := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hWF (by linarith)
  have h1_sub_nn : 0 ≤ 1 - (1 - lam) ^ 2 := by nlinarith
  have hcorr_nn : 0 ≤ (1 - (1 - lam) ^ 2) * (1 / subsetWeight q v Sᶜ - 1 / wNormSq q v) *
      coordWeight q v k :=
    mul_nonneg (mul_nonneg h1_sub_nn hdiff_nn) (coordWeight_nonneg hq v k)
  linarith

/-- Corollary of Theorem 3.2(2): `h̃_k ≤ 1` for EVERY `k ∈ Sᶜ` and EVERY `λ ∈ [0, 1]`
(including `S = ∅` when `λ = 0`). -/
theorem shiftedLeverage_le_one_on_compl (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (hWF : 0 < subsetWeight q v Sᶜ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hS0 : S = ∅ → lam = 0) {k : Fin n} (hk : k ∈ Sᶜ) :
    shiftedLeverage q hq V v Sᶜ lam k ≤ 1 := by
  by_cases hWS : 0 < subsetWeight q v S
  · have h1 := shiftedLeverage_le_one_sub_weight_div q hq V hvV S hS hWF hWS hlam0 hlam1 hk
    have hW_pos : 0 < wNormSq q v := by
      have h := wNormSq_eq_subsetWeight_add_compl q v S; linarith
    have hw_nn : 0 ≤ coordWeight q v k / wNormSq q v :=
      div_nonneg (coordWeight_nonneg hq v k) hW_pos.le
    linarith
  · push Not at hWS
    have hWS0 : subsetWeight q v S = 0 := le_antisymm hWS (subsetWeight_nonneg hq v S)
    by_cases hSemp : S = ∅
    · rw [hS0 hSemp, shiftedLeverage_zero]
      exact leverageScore_le_one q hq _ k
    · -- Even if `S` is nonempty with `v|_S = 0`, `restrictVec Sᶜ v = v`, so `⟨y, v_F⟩_q = 0` on `L_j`.
      have hvS0 : ∀ i ∈ S, v i = 0 := by
        intro i hi
        have hle : coordWeight q v i ≤ subsetWeight q v S :=
          Finset.single_le_sum (fun j _ => coordWeight_nonneg hq v j) hi
        have h0 : coordWeight q v i = 0 := le_antisymm (hWS0 ▸ hle) (coordWeight_nonneg hq v i)
        unfold coordWeight at h0
        exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h0).resolve_right (hq i).ne')
      have hvF_eq : restrictVec Sᶜ v = v := by
        ext i; simp only [restrictVec, Finset.mem_compl]
        by_cases hi : i ∈ S
        · simp [hi, hvS0 i hi]
        · simp [hi]
      have hproj_eq :
          (weightedSubspace q hq (V ⊓ wOrthogonal q v)).starProjection
            (shiftedDualVec q hq v Sᶜ lam k) =
          (weightedSubspace q hq (V ⊓ wOrthogonal q v)).starProjection
            (EuclideanSpace.single k (1 : ℝ)) := by
        set K := weightedSubspace q hq (V ⊓ wOrthogonal q v)
        unfold shiftedDualVec
        rw [hvF_eq, map_sub, map_smul]
        have hv_orth : weightEquiv q hq v ∈ Kᗮ := by
          rw [Submodule.mem_orthogonal]
          rintro _ ⟨x, hx, rfl⟩
          change inner ℝ (weightEquiv q hq x) (weightEquiv q hq v) = 0
          rw [← wInner_eq_inner q hq, wInner_comm]
          exact hx.2
        rw [starProjection_eq_zero_of_mem_orth K hv_orth, smul_zero, sub_zero]
      unfold shiftedLeverage
      rw [hproj_eq, ← leverageScore_eq_norm_sq]
      exact leverageScore_le_one q hq _ k

/-- **Theorem 3.2(3) (Exact Coloop Leverage on `S`):**
For EVERY coloop `i ∈ S` and EVERY `λ : ℝ`:
`h̃_i = 1 + w_i * (λ² / W_F - (1 - λ)² / W)`. -/
theorem shiftedLeverage_mem_coloop (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (hWF : 0 < subsetWeight q v Sᶜ) (hWS : 0 < subsetWeight q v S)
    (lam : ℝ) {i : Fin n} (hi : i ∈ S) :
    shiftedLeverage q hq V v Sᶜ lam i =
      1 + coordWeight q v i * (lam ^ 2 / subsetWeight q v Sᶜ - (1 - lam) ^ 2 / wNormSq q v) := by
  set WF := subsetWeight q v Sᶜ
  set WS := subsetWeight q v S
  set W := wNormSq q v
  have hW_eq : W = WF + WS := by
    have h := wNormSq_eq_subsetWeight_add_compl q v S; linarith
  have hW_pos : 0 < W := by linarith
  have hdecomp := coloopSplit_orthogonal_decomp q V hvV S hS hWF hWS
  set Φ := weightEquiv q hq
  set K := weightedSubspace q hq (V ⊓ wOrthogonal q v)
  set KF := weightedSubspace q hq (nonColoopOrthSubspace q V v S)
  set KS := weightedSubspace q hq (coloopOrthSubspace q v S)
  set uE := Φ (crossCouplingVec q v S)
  have huE_norm : ‖uE‖ = 1 := by
    have hsq : ‖uE‖ ^ 2 = 1 := by
      rw [← wNormSq_eq_norm_sq q hq]; exact hdecomp.2.2.2.1
    nlinarith [norm_nonneg uE]
  have hpyth := starProjection_three_piece_norm_sq K KF KS uE
    (Submodule.map_mono hdecomp.1) (Submodule.map_mono hdecomp.2.1)
    (Submodule.mem_map_of_mem hdecomp.2.2.1) huE_norm
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change inner ℝ (weightEquiv q hq x) (weightEquiv q hq y) = 0
      rw [← wInner_eq_inner q hq]; exact hdecomp.2.2.2.2.1 x hx y hy)
    (by
      rintro _ ⟨x, hx, rfl⟩
      change inner ℝ (weightEquiv q hq x) (weightEquiv q hq (crossCouplingVec q v S)) = 0
      rw [← wInner_eq_inner q hq]; exact hdecomp.2.2.2.2.2.1 x hx)
    (by
      rintro _ ⟨y, hy, rfl⟩
      change inner ℝ (weightEquiv q hq y) (weightEquiv q hq (crossCouplingVec q v S)) = 0
      rw [← wInner_eq_inner q hq]; exact hdecomp.2.2.2.2.2.2.1 y hy)
    (by
      rintro _ ⟨y, hy, rfl⟩
      rcases hdecomp.2.2.2.2.2.2.2 y hy with ⟨yF, hyF, yS, hyS, α, rfl⟩
      exact ⟨Φ yF, Submodule.mem_map_of_mem hyF, Φ yS, Submodule.mem_map_of_mem hyS, α,
        by change Φ (yF + yS + α • crossCouplingVec q v S) = Φ yF + Φ yS + α • uE
           simp [uE, map_add, map_smul]⟩)
    (shiftedDualVec q hq v Sᶜ lam i)
  have hvS_ne : restrictVec S v ≠ 0 := by
    intro h0
    have hW0 : WS = 0 := by dsimp [WS]; rw [← wNormSq_restrictVec q v S, h0]; unfold wNormSq wInner; simp
    linarith
  have hLS_lev : leverageScore q hq (coloopOrthSubspace q v S) i = 1 - coordWeight q v i / WS := by
    unfold coloopOrthSubspace
    rw [leverageScore_projOff_eq q hq (coloopCoordSubspace S)
      (restrictVec_mem_coloopCoordSubspace S v) hvS_ne i,
      leverageScore_coloopCoordSubspace q hq S i]
    simp only [hi, ↓reduceIte]
    have hsum_vS : ∑ j : Fin n, (restrictVec S v j) ^ 2 / q j = WS := by
      dsimp [WS]
      rw [← wNormSq_restrictVec q v S]
      unfold wNormSq wInner
      exact Finset.sum_congr rfl fun j _ => by ring
    have hi_val : (restrictVec S v i) ^ 2 / q i = coordWeight q v i := by
      simp [restrictVec, hi, coordWeight]
    rw [hsum_vS, hi_val]
  unfold shiftedLeverage
  rw [hpyth, starProjection_nonColoop_shiftedDualVec, starProjection_coloop_shiftedDualVec,
    starProjection_nonColoop_single_of_mem_coloop q hq V v S hi, norm_zero, zero_pow two_ne_zero,
    zero_add, ← leverageScore_eq_norm_sq, hLS_lev,
    inner_shiftedDualVec_crossCoupling q hq v S lam hWF hWS i]
  simp only [hi, ↓reduceIte]
  have hsq_cross :
      (-(Real.sqrt (WF / (W * WS)) + lam * Real.sqrt (WS / (W * WF))) *
        (v i / Real.sqrt (q i))) ^ 2 =
      coordWeight q v i * (WF + lam * WS) ^ 2 / (W * WF * WS) := by
    have hmul_sq :
        Real.sqrt (WF / (W * WS)) * Real.sqrt (WS / (W * WF)) = 1 / W := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ WF / (W * WS))]
      have h1 : WF / (W * WS) * (WS / (W * WF)) = (1 / W) ^ 2 := by
        field_simp [hWF.ne', hWS.ne', hW_pos.ne']
      rw [h1, Real.sqrt_sq (by positivity : 0 ≤ 1 / W)]
    rw [mul_pow, neg_sq, add_sq, mul_pow, div_pow, Real.sq_sqrt (hq i).le,
      Real.sq_sqrt (by positivity : 0 ≤ WF / (W * WS)),
      Real.sq_sqrt (by positivity : 0 ≤ WS / (W * WF))]
    have hmid : 2 * Real.sqrt (WF / (W * WS)) * (lam * Real.sqrt (WS / (W * WF))) =
        2 * lam * (1 / W) := by
      rw [← hmul_sq]; ring
    rw [hmid]
    unfold coordWeight
    field_simp [hWF.ne', hWS.ne', hW_pos.ne', (hq i).ne']
    ring
  rw [hsq_cross]
  field_simp [hWF.ne', hWS.ne', hW_pos.ne']
  rw [hW_eq]
  ring

/-- Helper: `matroidRank (contractSubspace V S) H = matroidRank V H` for any `H ⊆ Sᶜ` when
`S ⊆ coloopSet V`. -/
theorem matroidRank_contractSubspace_eq_of_subset_compl {V : Submodule ℝ (Fin n → ℝ)}
    {S : Finset (Fin n)} (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    {H : Finset (Fin n)} (hHS : H ⊆ Sᶜ) :
    matroidRank (contractSubspace V S) H = matroidRank V H := by
  unfold matroidRank
  have hmap : (contractSubspace V S).map (restrictToF H) = V.map (restrictToF H) := by
    apply le_antisymm
    · exact Submodule.map_mono (contractSubspace_le V S)
    · rintro _ ⟨x, hxV, rfl⟩
      refine ⟨restrictVec Sᶜ x, restrictVec_compl_mem_contractSubspace hS hxV, ?_⟩
      ext ⟨k, hk⟩
      simp [restrictToF, restrictVec, hHS hk]
  rw [hmap]

/-- Helper: `finrank ℝ (contractSubspace V S) + S.card = finrank ℝ V` when `∀ i ∈ S, e_i ∈ V`. -/
theorem finrank_contractSubspace_add_card {V : Submodule ℝ (Fin n → ℝ)} {S : Finset (Fin n)}
    (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V) :
    Module.finrank ℝ (contractSubspace V S) + S.card = Module.finrank ℝ V := by
  let f : V →ₗ[ℝ] (S → ℝ) := {
    toFun := fun x i => (x : Fin n → ℝ) i.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hsurj : LinearMap.range f = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    refine ⟨⟨∑ i : S, c i • Pi.single i.1 (1 : ℝ),
      Submodule.sum_mem V fun i _ => V.smul_mem _ (hS i.1 i.2)⟩, ?_⟩
    ext ⟨j, hj⟩
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hk
      have hjk : j ≠ k.1 := fun h => hk (Subtype.ext h.symm)
      simp [hjk]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  let e : LinearMap.ker f ≃ₗ[ℝ] contractSubspace V S := {
    toFun := fun x => ⟨x.1.1, x.1.2, fun i hi => congrFun (LinearMap.mem_ker.mp x.2) ⟨i, hi⟩⟩
    invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
      rw [LinearMap.mem_ker]; ext ⟨i, hi⟩; exact y.2.2 i hi⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, finrank_top, Module.finrank_pi, Fintype.card_coe, e.finrank_eq] at h
  omega

/-- Helper: `finrank ℝ (nonColoopOrthSubspace q V v S) = j - S.card` when `finrank V = j + 1`,
`v ∈ V`, `∀ i ∈ S, e_i ∈ V`, `S.card ≤ j`, and `0 < W_F`. -/
theorem finrank_nonColoopOrthSubspace (q : Fin n → ℝ) (V : Submodule ℝ (Fin n → ℝ))
    {v : Fin n → ℝ} (hvV : v ∈ V) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (hWF : 0 < subsetWeight q v Sᶜ) {j : ℕ} (hV_dim : Module.finrank ℝ V = j + 1)
    (hsj : S.card ≤ j) :
    Module.finrank ℝ (nonColoopOrthSubspace q V v S) = j - S.card := by
  have hVF_dim : Module.finrank ℝ (contractSubspace V S) = j + 1 - S.card := by
    have h := finrank_contractSubspace_add_card hS
    omega
  let φ : contractSubspace V S →ₗ[ℝ] ℝ := {
    toFun := fun x => wInner q x.1 (restrictVec Sᶜ v)
    map_add' := fun x y => wInner_add_left q x.1 y.1 (restrictVec Sᶜ v)
    map_smul' := fun c x => wInner_smul_left q c x.1 (restrictVec Sᶜ v)
  }
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro t
    refine ⟨(t / subsetWeight q v Sᶜ) • ⟨restrictVec Sᶜ v,
      restrictVec_compl_mem_contractSubspace hS hvV⟩, ?_⟩
    rw [map_smul, smul_eq_mul]
    change (t / subsetWeight q v Sᶜ) * wNormSq q (restrictVec Sᶜ v) = t
    rw [wNormSq_restrictVec, div_mul_cancel₀ t hWF.ne']
  let e : LinearMap.ker φ ≃ₗ[ℝ] nonColoopOrthSubspace q V v S := {
    toFun := fun x => ⟨x.1.1, x.1.2, by
      show wInner q (restrictVec Sᶜ v) x.1.1 = 0
      rw [wInner_comm]; exact LinearMap.mem_ker.mp x.2⟩
    invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
      rw [LinearMap.mem_ker]; dsimp [φ]; rw [wInner_comm]; exact y.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_self, e.finrank_eq, hVF_dim] at h
  omega

/-- **Theorem 3.2(1) (Exact Subset Sum & Upper Bound for `H ⊆ F = Sᶜ`):**
For every `H ⊆ Sᶜ` with `V`-rank `ρ_H = matroidRank V H`:
1. `∑_{k ∈ H} h̃_k = ∑_{k ∈ H} h_k(L_F) + (1 - λ)² * (W_H / W_F) * (1 - W_F / W)`
2. `∑_{k ∈ H} h̃_k ≤ min(ρ_H - W_H / W_F, j - s) + (1 - λ)² * (W_H / W_F) * (1 - W_F / W)`. -/
theorem sum_shiftedLeverage_subset_le (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (hWF : 0 < subsetWeight q v Sᶜ) (hWS : 0 < subsetWeight q v S)
    {j : ℕ} (hV_dim : Module.finrank ℝ V = j + 1) (hsj : S.card ≤ j)
    (lam : ℝ) {H : Finset (Fin n)} (hHF : H ⊆ Sᶜ) :
    (∑ k ∈ H, shiftedLeverage q hq V v Sᶜ lam k =
      (∑ k ∈ H, leverageScore q hq (nonColoopOrthSubspace q V v S) k) +
        (1 - lam) ^ 2 * (subsetWeight q v H / subsetWeight q v Sᶜ) *
          (1 - subsetWeight q v Sᶜ / wNormSq q v)) ∧
    (∑ k ∈ H, shiftedLeverage q hq V v Sᶜ lam k ≤
      min ((matroidRank V H : ℝ) - subsetWeight q v H / subsetWeight q v Sᶜ)
          ((j - S.card : ℕ) : ℝ) +
        (1 - lam) ^ 2 * (subsetWeight q v H / subsetWeight q v Sᶜ) *
          (1 - subsetWeight q v Sᶜ / wNormSq q v)) := by
  have hsum_eq :
      ∑ k ∈ H, shiftedLeverage q hq V v Sᶜ lam k =
        (∑ k ∈ H, leverageScore q hq (nonColoopOrthSubspace q V v S) k) +
          (1 - lam) ^ 2 * (subsetWeight q v H / subsetWeight q v Sᶜ) *
            (1 - subsetWeight q v Sᶜ / wNormSq q v) := by
    have hpt : ∀ k ∈ H,
        shiftedLeverage q hq V v Sᶜ lam k =
          leverageScore q hq (nonColoopOrthSubspace q V v S) k +
            (1 - lam) ^ 2 * (coordWeight q v k / subsetWeight q v Sᶜ) *
              (1 - subsetWeight q v Sᶜ / wNormSq q v) :=
      fun k hk => shiftedLeverage_mem_compl q hq V hvV S hS hWF hWS lam (hHF hk)
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    have hterm : ∀ k ∈ H,
        (1 - lam) ^ 2 * (coordWeight q v k / subsetWeight q v Sᶜ) *
            (1 - subsetWeight q v Sᶜ / wNormSq q v) =
          ((1 - lam) ^ 2 * (1 - subsetWeight q v Sᶜ / wNormSq q v) / subsetWeight q v Sᶜ) *
            coordWeight q v k := fun k _ => by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    change _ * subsetWeight q v H = _
    ring
  refine ⟨hsum_eq, ?_⟩
  rw [hsum_eq]
  have hvF_ne : restrictVec Sᶜ v ≠ 0 := by
    intro h0
    have hW0 : subsetWeight q v Sᶜ = 0 := by
      rw [← wNormSq_restrictVec q v Sᶜ, h0]; unfold wNormSq wInner; simp
    linarith
  have hbound1 :
      ∑ k ∈ H, leverageScore q hq (nonColoopOrthSubspace q V v S) k ≤
        (matroidRank V H : ℝ) - subsetWeight q v H / subsetWeight q v Sᶜ := by
    have hsub := sum_leverageScore_projOff_subset_le q hq (contractSubspace V S)
      (restrictVec_compl_mem_contractSubspace hS hvV) hvF_ne H
    have hsum_H : ∑ k ∈ H, (restrictVec Sᶜ v k) ^ 2 / q k = subsetWeight q v H := by
      unfold subsetWeight coordWeight
      exact Finset.sum_congr rfl fun k hk => by simp [restrictVec, hHF hk]
    have hsum_all : ∑ i : Fin n, (restrictVec Sᶜ v i) ^ 2 / q i = subsetWeight q v Sᶜ := by
      rw [← wNormSq_restrictVec q v Sᶜ]
      unfold wNormSq wInner
      exact Finset.sum_congr rfl fun i _ => by ring
    have hrk : Module.finrank ℝ ((contractSubspace V S).map (restrictToF H)) = matroidRank V H :=
      matroidRank_contractSubspace_eq_of_subset_compl hS hHF
    rw [hsum_H, hsum_all, hrk] at hsub
    exact hsub
  have hbound2 :
      ∑ k ∈ H, leverageScore q hq (nonColoopOrthSubspace q V v S) k ≤ ((j - S.card : ℕ) : ℝ) := by
    calc
      ∑ k ∈ H, leverageScore q hq (nonColoopOrthSubspace q V v S) k
          ≤ ∑ k : Fin n, leverageScore q hq (nonColoopOrthSubspace q V v S) k :=
            Finset.sum_le_univ_sum_of_nonneg fun k => leverageScore_nonneg q hq _ k
      _ = (Module.finrank ℝ (nonColoopOrthSubspace q V v S) : ℝ) := sum_leverageScore q hq _
      _ = ((j - S.card : ℕ) : ℝ) := by
            exact_mod_cast finrank_nonColoopOrthSubspace q V hvV S hS hWF hV_dim hsj
  linarith [le_min hbound1 hbound2]

/-- **Theorem 3.2(1') (Exact Binding-Edge Identity on `H = F = Sᶜ`):**
`∑_{k ∈ Sᶜ} h̃_k = (j - s) + (1 - λ)² * (1 - W_F / W)`. -/
theorem sum_shiftedLeverage_compl_eq (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (hWF : 0 < subsetWeight q v Sᶜ) (hWS : 0 < subsetWeight q v S)
    {j : ℕ} (hV_dim : Module.finrank ℝ V = j + 1) (hsj : S.card ≤ j) (lam : ℝ) :
    ∑ k ∈ Sᶜ, shiftedLeverage q hq V v Sᶜ lam k =
      ((j - S.card : ℕ) : ℝ) + (1 - lam) ^ 2 * (1 - subsetWeight q v Sᶜ / wNormSq q v) := by
  have h1 := (sum_shiftedLeverage_subset_le q hq V hvV S hS hWF hWS hV_dim hsj lam
    (Finset.Subset.refl Sᶜ)).1
  rw [div_self hWF.ne', mul_one] at h1
  have hLF_sum : ∑ k ∈ Sᶜ, leverageScore q hq (nonColoopOrthSubspace q V v S) k =
      ((j - S.card : ℕ) : ℝ) := by
    have htot := sum_leverageScore q hq (nonColoopOrthSubspace q V v S)
    rw [← Finset.sum_compl_add_sum S] at htot
    have hS0 : ∑ i ∈ S, leverageScore q hq (nonColoopOrthSubspace q V v S) i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [leverageScore_eq_norm_sq, starProjection_nonColoop_single_of_mem_coloop q hq V v S hi,
        norm_zero, zero_pow two_ne_zero]
    rw [hS0, add_zero] at htot
    rw [htot]
    exact_mod_cast finrank_nonColoopOrthSubspace q V hvV S hS hWF hV_dim hsj
  rw [h1, hLF_sum]

/-- **Theorem 3.2(4) (Monotonicity in `w_i ∈ [0, w_cap]` and `W ∈ [W_lo, W_hi]`):**
Let `α_hi = if λ = 0 then -(1 / W_hi) else λ² / wfLo - (1 - λ)² / W_hi`.
Whenever `r² * q_cap ≤ rhs` AND `r² * q_cap * (1 + w_cap * α_hi) ≤ rhs`, we have
`r² * q_i * (1 + w_i * (λ² / W_F - (1 - λ)² / W)) ≤ rhs` for ALL `0 ≤ w_i ≤ w_cap`,
`0 < q_i ≤ q_cap`, `0 < W ≤ W_hi`, and `wfLo ≤ W_F` (with `0 < wfLo` when `λ ≠ 0`). -/
theorem coloop_leverage_mono_bound {r q_i q_cap w_i w_cap W W_hi W_F wfLo lam rhs : ℝ}
    (hqi_pos : 0 < q_i) (hqi_le : q_i ≤ q_cap)
    (hwi_nn : 0 ≤ w_i) (hwi_le : w_i ≤ w_cap)
    (hW_pos : 0 < W) (hW_le : W ≤ W_hi)
    (_hWF_pos : 0 < W_F) (hwfLo_le : wfLo ≤ W_F)
    (hlam_wf : lam = 0 ∨ 0 < wfLo)
    (hbase : r ^ 2 * q_cap ≤ rhs)
    (hcap : r ^ 2 * q_cap *
      (1 + w_cap * (if lam = 0 then -(1 / W_hi) else lam ^ 2 / wfLo - (1 - lam) ^ 2 / W_hi)) ≤ rhs) :
    r ^ 2 * q_i * (1 + w_i * (lam ^ 2 / W_F - (1 - lam) ^ 2 / W)) ≤ rhs := by
  set α := lam ^ 2 / W_F - (1 - lam) ^ 2 / W
  set α_hi := if lam = 0 then -(1 / W_hi) else lam ^ 2 / wfLo - (1 - lam) ^ 2 / W_hi
  have hα_le : α ≤ α_hi := by
    have hinvW : 1 / W_hi ≤ 1 / W := one_div_le_one_div_of_le hW_pos hW_le
    dsimp [α, α_hi]
    by_cases hlam0 : lam = 0
    · simp only [hlam0, ↓reduceIte, zero_pow two_ne_zero, zero_div, sub_zero, one_pow, zero_sub]
      linarith
    · simp only [hlam0, ↓reduceIte]
      have hwfLo_pos : 0 < wfLo := hlam_wf.resolve_left hlam0
      have h1 : lam ^ 2 / W_F ≤ lam ^ 2 / wfLo :=
        div_le_div_of_nonneg_left (sq_nonneg lam) hwfLo_pos hwfLo_le
      have h2 : (1 - lam) ^ 2 / W_hi ≤ (1 - lam) ^ 2 / W :=
        div_le_div_of_nonneg_left (sq_nonneg (1 - lam)) hW_pos hW_le
      linarith
  have hfac_le : 1 + w_i * α ≤ 1 + w_i * α_hi := by
    have h := mul_le_mul_of_nonneg_left hα_le hwi_nn
    linarith
  have hrq_nn : 0 ≤ r ^ 2 * q_i := mul_nonneg (sq_nonneg r) hqi_pos.le
  have hrq_le : r ^ 2 * q_i ≤ r ^ 2 * q_cap := mul_le_mul_of_nonneg_left hqi_le (sq_nonneg r)
  by_cases hα_nn : 0 ≤ α_hi
  · have h1 : 1 + w_i * α_hi ≤ 1 + w_cap * α_hi := by
      have h := mul_le_mul_of_nonneg_right hwi_le hα_nn
      linarith
    have h1_pos : 0 ≤ 1 + w_cap * α_hi := by nlinarith
    calc
      r ^ 2 * q_i * (1 + w_i * α)
          ≤ r ^ 2 * q_i * (1 + w_i * α_hi) := mul_le_mul_of_nonneg_left hfac_le hrq_nn
      _ ≤ r ^ 2 * q_i * (1 + w_cap * α_hi) := mul_le_mul_of_nonneg_left h1 hrq_nn
      _ ≤ r ^ 2 * q_cap * (1 + w_cap * α_hi) := mul_le_mul_of_nonneg_right hrq_le h1_pos
      _ ≤ rhs := hcap
  · push Not at hα_nn
    have h1 : 1 + w_i * α_hi ≤ 1 := by nlinarith
    calc
      r ^ 2 * q_i * (1 + w_i * α)
          ≤ r ^ 2 * q_i * (1 + w_i * α_hi) := mul_le_mul_of_nonneg_left hfac_le hrq_nn
      _ ≤ r ^ 2 * q_i * 1 := mul_le_mul_of_nonneg_left h1 hrq_nn
      _ = r ^ 2 * q_i := mul_one _
      _ ≤ r ^ 2 * q_cap := hrq_le
      _ ≤ rhs := hbase

end ColoopDecompAndTheorem32

/-! ## §3  `theorem_G_T3w_coloopLambda` & `rpp_closure_of_coloopLambda` -/

section TheoremGAndRppClosure

variable {n : ℕ}

/-- Shifted Theorem G margin vector: `1` on the coloop set `S`, and
`2g + 2 R_δ √(q_k * h̃_k)` outside `S`. -/
noncomputable def shiftedFlagMargin (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (S : Finset (Fin n))
    (lam g R_δ : ℝ) (k : Fin n) : ℝ :=
  if k ∈ S then 1 else 2 * g + 2 * R_δ * Real.sqrt (q k * shiftedLeverage q hq V v Sᶜ lam k)

theorem shiftedFlagMargin_nonneg (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (S : Finset (Fin n))
    (lam : ℝ) {g R_δ : ℝ} (hg : 0 ≤ g) (hR : 0 ≤ R_δ) (k : Fin n) :
    0 ≤ shiftedFlagMargin q hq V v S lam g R_δ k := by
  unfold shiftedFlagMargin
  split_ifs
  · norm_num
  · positivity

/-- **Pointwise Shifted Theorem G (T1) (`theorem_G_T1_coloopLambda_at_point`):**
Generic for ANY positive speed-weight metric `q : Fin n → ℝ` and ANY shift `λ : ℝ`:
if `θ ∈ V` satisfies the shifted torus margins off `S` and `1/2` on `S`, every coloop `i ∈ S`
satisfies `R_δ * √(q_i * h̃_i) ≤ 1/2 - 1/(n+1)`, and rounding holds at `R ≤ R_δ`, then the
shifted witness time `τ' = τ + λ ⟨y_perp, v_F⟩_q / W_F` refutes `IsCounterexample v`. -/
theorem theorem_G_T1_coloopLambda_at_point {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S : Finset (Fin n)) (lam : ℝ)
    {R R_δ : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (θ : Fin n → ℝ)
    (hθ_off : ∀ k ∉ S,
      1 / ((n : ℝ) + 1) +
        R_δ * Real.sqrt (q k * shiftedLeverage q hq V (fun i => (v i : ℝ)) Sᶜ lam k) ≤
          dist1 (θ k))
    (hθ_on : ∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k))
    (hS : ∀ i ∈ S,
      R_δ * Real.sqrt (q i * shiftedLeverage q hq V (fun k => (v k : ℝ)) Sᶜ lam i) ≤
        1 / 2 - 1 / ((n : ℝ) + 1))
    (z : Fin n → ℤ)
    (hyV : (θ - fun k => (z k : ℝ)) ∈ V)
    (hnorm : wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2) :
    False := by
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  set y : Fin n → ℝ := θ - fun k => (z k : ℝ)
  set y_perp : Fin n → ℝ := wProjOff q vR y
  set τ' : ℝ := wInner q y vR / wNormSq q vR + coloopShiftTime q vR Sᶜ lam y_perp
  have hsqrt_norm : Real.sqrt (wNormSq q y_perp) ≤ R_δ := by
    calc
      Real.sqrt (wNormSq q y_perp) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hnorm
      _ = R := Real.sqrt_sq hR0
      _ ≤ R_δ := hRR
  have hround_shift := (shiftedRounding_projOff q hq V hvV hyV Sᶜ lam).2
  apply hv.2
  apply hasLR_of_exists_real_time
  refine ⟨τ', fun k => ?_⟩
  rw [← dist1_eq_distToInt]
  have herr : |y k - τ' * vR k| ≤
      R_δ * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k) :=
    (hround_shift k).trans (mul_le_mul_of_nonneg_right hsqrt_norm (Real.sqrt_nonneg _))
  have hdist_y : dist1 (y k) = dist1 (θ k) := dist1_sub_int (θ k) (z k)
  have htri : dist1 (θ k) - |y k - τ' * vR k| ≤ dist1 (τ' * vR k) := by
    rw [← hdist_y]
    exact dist1_sub_le (y k) (τ' * vR k)
  by_cases hk : k ∈ S
  · have hcol := hS k hk
    have hon := hθ_on k hk
    linarith
  · have hoff := hθ_off k hk
    linarith

/-- **Shifted Theorem G (T3w) (`theorem_G_T3w_coloopLambda`):**
Generalizes `WeightedRounding.theorem_G_T3w` to arbitrary positive `q` (`∀ k, 0 < q k ≤ Q_max`)
and any `λ ∈ [0, 1]` on a coloop split `S` (`∀ i ∈ S, e_i ∈ V`), preserving **verbatim** `L3+`
parallel-partner contraction `√Q_max * R_δ ≤ ML - g` on any parallel class `C` disjoint from `S`
(via Theorem 3.2(2): `h̃_k ≤ 1` for all `k ∈ C ⊆ Sᶜ`). -/
theorem theorem_G_T3w_coloopLambda {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) {Q_max : ℝ} (hq_le : ∀ k, q k ≤ Q_max)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S C : Finset (Fin n)) (hS_col : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (_hdisj : Disjoint S C) (hF_ne : Sᶜ.Nonempty)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hS0 : S = ∅ → lam = 0)
    {R R_δ ML : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (hmargin : ∃ θ ∈ V,
      (∀ k, k ∉ S → k ∉ C →
        1 / ((n : ℝ) + 1) +
          R_δ * Real.sqrt (q k * shiftedLeverage q hq V (fun i => (v i : ℝ)) Sᶜ lam k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ C, ML ≤ dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hC : C.Nonempty → Real.sqrt Q_max * R_δ ≤ ML - 1 / ((n : ℝ) + 1))
    (hS : ∀ i ∈ S,
      R_δ * Real.sqrt (q i * shiftedLeverage q hq V (fun k => (v k : ℝ)) Sᶜ lam i) ≤
        1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2) :
    False := by
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have hWF : 0 < subsetWeight q vR Sᶜ := subsetWeight_pos hq hvR_pos hF_ne
  rcases hmargin with ⟨θ, hθV, hθ_out, hθ_C, hθ_S⟩
  rcases hround θ hθV with ⟨z, hyV, hnorm⟩
  refine theorem_G_T1_coloopLambda_at_point hv q hq V hvV S lam hR0 hRR θ ?_ hθ_S hS z hyV hnorm
  intro k hkS
  by_cases hkC : k ∈ C
  · have hRδ0 : 0 ≤ R_δ := le_trans hR0 hRR
    have hkF : k ∈ Sᶜ := Finset.mem_compl.mpr hkS
    have hlev_le1 : shiftedLeverage q hq V vR Sᶜ lam k ≤ 1 :=
      shiftedLeverage_le_one_on_compl q hq V hvV S hS_col hWF hlam0 hlam1 hS0 hkF
    have hqh_le : q k * shiftedLeverage q hq V vR Sᶜ lam k ≤ Q_max := by
      calc
        q k * shiftedLeverage q hq V vR Sᶜ lam k ≤ q k * 1 :=
          mul_le_mul_of_nonneg_left hlev_le1 (hq k).le
        _ = q k := mul_one _
        _ ≤ Q_max := hq_le k
    have hsqrt_le : Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k) ≤ Real.sqrt Q_max :=
      Real.sqrt_le_sqrt hqh_le
    have h1 : R_δ * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k) ≤
        ML - 1 / ((n : ℝ) + 1) := by
      calc
        R_δ * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k)
            ≤ R_δ * Real.sqrt Q_max := mul_le_mul_of_nonneg_left hsqrt_le hRδ0
        _ = Real.sqrt Q_max * R_δ := mul_comm _ _
        _ ≤ ML - 1 / ((n : ℝ) + 1) := hC ⟨k, hkC⟩
    have h2 := hθ_C k hkC
    linarith
  · exact hθ_out k hkS hkC

/-- Direct bridge from `TorusRpp.lemma_L3_plus_in_subspace` to `theorem_G_T3w_coloopLambda`. -/
theorem theorem_G_T3w_coloopLambda_of_L3_plus {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ i, 0 < q i) {Q_max : ℝ} (hq_le : ∀ i, q i ≤ Q_max)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun i => (v i : ℝ)) ∈ V)
    (S C : Finset (Fin n)) (hS_col : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (hdisj : Disjoint S C) (hF_ne : Sᶜ.Nonempty)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hS0 : S = ∅ → lam = 0)
    {k : ℕ} (hk : C.card = k) (hLRC : LRC k)
    (m : Fin n → ℕ) (hm_pos : ∀ i ∈ C, 0 < m i) (hm_inj : Set.InjOn m (C : Set (Fin n)))
    {d : ℝ} (hd : d ≠ 0) (hv_C : ∀ i ∈ C, (v i : ℝ) = d * (m i : ℝ))
    {R R_δ : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (htorus : HasTorusMargins (contractSubspace V C)
      (fun i => if i ∈ C then 0 else
        shiftedFlagMargin q hq V (fun j => (v j : ℝ)) S lam (1 / ((n : ℝ) + 1)) R_δ i))
    (hC_bud : C.Nonempty → Real.sqrt Q_max * R_δ ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1))
    (hS_bud : ∀ i ∈ S,
      R_δ * Real.sqrt (q i * shiftedLeverage q hq V (fun j => (v j : ℝ)) Sᶜ lam i) ≤
        1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun i => (z i : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun i => (v i : ℝ)) (θ - fun i => (z i : ℝ))) ≤ R ^ 2) :
    False := by
  set vR : Fin n → ℝ := fun j => (v j : ℝ)
  set g : ℝ := 1 / ((n : ℝ) + 1)
  rcases lemma_L3_plus_in_subspace V C hk hLRC m hm_pos hm_inj hvV hd hv_C
    (shiftedFlagMargin q hq V vR S lam g R_δ) htorus with ⟨θ, hθV, hθ_C, hθ_out⟩
  refine theorem_G_T3w_coloopLambda hv q hq hq_le V hvV S C hS_col hdisj hF_ne hlam0 hlam1 hS0
    hR0 hRR ⟨θ, hθV, ?_, hθ_C, ?_⟩ hC_bud hS_bud hround
  · intro i hiS hiC
    have h := hθ_out i hiC
    unfold shiftedFlagMargin at h
    simp only [hiS, ↓reduceIte] at h
    linarith
  · intro i hiS
    have hiC : i ∉ C := Finset.disjoint_left.mp hdisj hiS
    have h := hθ_out i hiC
    unfold shiftedFlagMargin at h
    simp only [hiS, ↓reduceIte] at h
    linarith

/-- Helper: closure of a rank-1 subset `F ⊆ E` in `V` still has `matroidRank V C = 1`. -/
private theorem matroidRank_flat_eq_one_local (V : Submodule ℝ (Fin n → ℝ))
    (F E : Finset (Fin n)) (hF_rk : matroidRank V F = 1) (hFE : F ⊆ E) :
    let C := E.filter fun i => matroidRank V (insert i F) = 1
    F ⊆ C ∧ matroidRank V C = 1 := by
  intro C
  have hFC : F ⊆ C := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨hFE hi, ?_⟩
    rw [Finset.insert_eq_of_mem hi]; exact hF_rk
  refine ⟨hFC, ?_⟩
  have hind : ∀ s : Finset (Fin n), s ⊆ C → matroidRank V (F ∪ s) = 1 := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; rw [Finset.union_empty]; exact hF_rk
    | @insert a s ha ih =>
      intro hsC
      have haC : a ∈ C := hsC (Finset.mem_insert_self a s)
      have ha_rk : matroidRank V (insert a F) = 1 := (Finset.mem_filter.mp haC).2
      have hs_rk : matroidRank V (F ∪ s) = 1 := ih (fun x hx => hsC (Finset.mem_insert_of_mem hx))
      have hsm := submodular_subspace_rank V (insert a F) (F ∪ s)
      have hunion : insert a F ∪ (F ∪ s) = F ∪ insert a s := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hinter_ge1 : 1 ≤ matroidRank V (insert a F ∩ (F ∪ s)) := by
        have hF_sub : F ⊆ insert a F ∩ (F ∪ s) := fun x hx =>
          Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx, Finset.mem_union_left s hx⟩
        exact hF_rk ▸ matroidRank_mono V hF_sub
      have hge1 : 1 ≤ matroidRank V (F ∪ insert a s) :=
        hF_rk ▸ matroidRank_mono V Finset.subset_union_left
      rw [hunion, ha_rk, hs_rk] at hsm
      omega
  rw [← Finset.union_eq_right.mpr hFC]
  exact hind C (Finset.Subset.refl C)

/-- Helper: a minimal counterexample (assuming `LonelyRunnerPosInt m (1 / (m + 1))` for all `m < n`)
has pairwise distinct speeds (`Function.Injective v`). -/
private theorem injective_of_counterexample_of_prev_local
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) : Function.Injective v := by
  classical
  intro i j hij
  by_contra hne
  let s : Finset ℕ := Finset.univ.image v
  have hcard_lt : s.card < n := by
    have hsub : s ⊆ (Finset.univ.erase j).image v := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      by_cases haj : a = j
      · subst haj
        exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩, hij⟩
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨haj, Finset.mem_univ a⟩, rfl⟩
    calc
      s.card ≤ ((Finset.univ.erase j).image v).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.erase j).card := Finset.card_image_le
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      _ < n := Nat.sub_lt (Fin.pos j) one_pos
  have hLRC : LRC s.card := lrc_of_lonelyRunnerPosInt (hprev s.card hcard_lt)
  have hpos : ∀ a ∈ s, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
    exact hv.1 k
  rcases hLRC s rfl hpos with ⟨t, ht⟩
  apply hv.2
  apply hasLR_of_exists_dist1
  refine ⟨t, fun k => ?_⟩
  have h1 := ht (v k) (Finset.mem_image_of_mem v (Finset.mem_univ k))
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((s.card : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hcard_lt.le)
  exact hle.trans h1

/-- **Universal Coloop `λ`-Shift `R++` + `L3+` Closure (`rpp_closure_of_coloopLambda`):**
For ANY positive speed-weight metric `q` (`0 < q k ≤ Q_max`), integer-spanned `(j + 1)`-dim
subspace `V` (`1 ≤ j ≤ n - 2`) containing `v`, coloop set `S = coloopSet V`, `F = Sᶜ`, and
rounding radius `R ≤ R_δ`:
given `Real.sqrt Q_max * R_δ ≤ 1/2 - 1/(n+1)` and (when `S.card < j`) an existential
`∃ λ ∈ [0, 1]` (allowed to depend on `W_F`!) satisfying:
- coloop bound `∀ i ∈ S, R_δ * √(q_i * h̃_i(λ)) ≤ 1/2 - 1/(n+1)`, and
- rank-`≥ 2` `R++` bound on `F`: `∀ G ⊆ F, 2 ≤ matroidRank V G → ∑_{k ∈ G} ℓ_λ(k) ≤ matroidRank V G`,
EITHER `False` (contradicting `IsCounterexample v`) OR there exists a rank-1 parallel class
`C ⊆ Sᶜ` with `2 ≤ C.card ≤ n - j`, `matroidRank V C = 1`, and
`¬ (Real.sqrt Q_max * R_δ ≤ 1 / (C.card + 1) - 1 / (n + 1))` (feeding directly into Stage-2). -/
theorem rpp_closure_of_coloopLambda {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) {Q_max : ℝ} (hq_le : ∀ k, q k ≤ Q_max)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ
      (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    {R R_δ : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (hQ_col : Real.sqrt Q_max * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2)
    (hshift : (coloopSet V).card < j →
      ∃ lam ∈ Set.Icc (0 : ℝ) 1,
        ((coloopSet V) = ∅ → lam = 0) ∧
        (∀ i ∈ coloopSet V,
          R_δ * Real.sqrt (q i * shiftedLeverage q hq V (fun k => (v k : ℝ)) (coloopSet V)ᶜ lam i) ≤
            1 / 2 - 1 / ((n : ℝ) + 1)) ∧
        (∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → 2 ≤ matroidRank V G →
          ∑ k ∈ G, (2 * (1 / ((n : ℝ) + 1)) +
            2 * R_δ * Real.sqrt (q k * shiftedLeverage q hq V (fun i => (v i : ℝ)) (coloopSet V)ᶜ lam k)) ≤
              (matroidRank V G : ℝ))) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧
      2 ≤ C.card ∧ C.card ≤ n - j ∧
      matroidRank V C = 1 ∧
      ¬ (Real.sqrt Q_max * R_δ ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  classical
  set S : Finset (Fin n) := coloopSet V
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  set g : ℝ := 1 / ((n : ℝ) + 1)
  have hRδ0 : 0 ≤ R_δ := le_trans hR0 hRR
  have hg_nn : 0 ≤ g := by positivity
  have hS_col : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V := fun i hi => mem_coloopSet.mp hi
  have hrk_univ : matroidRank V Finset.univ = j + 1 := by
    unfold matroidRank
    let e : (Fin n → ℝ) ≃ₗ[ℝ] (↥(Finset.univ : Finset (Fin n)) → ℝ) := {
      toFun := restrictToF Finset.univ
      invFun := fun y i => y ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    change Module.finrank ℝ (V.map e.toLinearMap) = j + 1
    rw [LinearEquiv.finrank_map_eq e V, hV_dim]
  -- `S.card ≤ j`
  have hS_le_j : S.card ≤ j := by
    have hcol_rk := matroidRank_union_coloops V Finset.univ
    rw [hrk_univ, Finset.univ_inter] at hcol_rk
    change j + 1 = S.card + matroidRank V (Finset.univ \ S) at hcol_rk
    by_contra hgt
    push Not at hgt
    have hSc_rk0 : matroidRank V (Finset.univ \ S) = 0 := by omega
    have hSc_ne : (Finset.univ \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have h1 := one_le_matroidRank_of_pos_mem V hv.1 hvV hSc_ne
    omega
  have hF_ne : Sᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have hWF : 0 < subsetWeight q vR Sᶜ := subsetWeight_pos hq hvR_pos hF_ne
  -- Split into `S.card = j` (rank-1 complement) vs `S.card < j` (`λ`-shift branch)
  rcases eq_or_lt_of_le hS_le_j with hSj | hS_lt_j
  · -- Case A: `S.card = j`, so `C = Sᶜ` is a rank-1 parallel class of size `n - j ≥ 2`.
    let C : Finset (Fin n) := Sᶜ
    have hC_card : C.card = n - j := by rw [Finset.card_compl, Fintype.card_fin, hSj]
    have hC_rk : matroidRank V C = 1 := by
      have hcol_rk := matroidRank_union_coloops V Finset.univ
      have hcompl : Finset.univ \ S = C := by ext i; simp [C]
      rw [hrk_univ, Finset.univ_inter, hcompl, hSj] at hcol_rk
      omega
    by_cases hC_ok : Real.sqrt Q_max * R_δ ≤ 1 / ((C.card : ℝ) + 1) - g
    · exfalso
      -- Use `λ = 0` on `V`!
      have htorus_C : HasTorusMargins (contractSubspace V C)
          (fun i => if i ∈ C then 0 else shiftedFlagMargin q hq V vR S 0 g R_δ i) := by
        let ℓ' : Fin n → ℝ := fun i => if i ∈ C then 0 else shiftedFlagMargin q hq V vR S 0 g R_δ i
        have hℓ'_eq : ∀ i, ℓ' i = if i ∈ S then 1 else 0 := fun i => by
          dsimp only [ℓ', C, shiftedFlagMargin]
          by_cases hi : i ∈ S <;> simp [hi]
        have hℓ'_nn : ∀ i, 0 ≤ ℓ' i := fun i => by rw [hℓ'_eq i]; split_ifs <;> norm_num
        have hℓ'_rk : ∀ E : Finset (Fin n),
            ∑ i ∈ E, ℓ' i ≤ (matroidRank (contractSubspace V C) E : ℝ) := by
          intro E
          have hsum : ∑ i ∈ E, ℓ' i = ((E ∩ S).card : ℝ) := by
            have h1 : ∀ i ∈ E, ℓ' i = if i ∈ S then (1 : ℝ) else 0 := fun i _ => hℓ'_eq i
            rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2
          rw [hsum]
          have hES_col : E ∩ S ⊆ coloopSet (contractSubspace V C) := by
            intro i hi
            rcases Finset.mem_inter.mp hi with ⟨_, hiS⟩
            refine mem_coloopSet.mpr ⟨hS_col i hiS, fun k hkC => ?_⟩
            have hki : k ≠ i := fun h => (Finset.mem_compl.mp hkC) (h ▸ hiS)
            simp [Pi.single_eq_of_ne hki]
          have hrk_E := matroidRank_union_coloops (contractSubspace V C) E
          have hle_card : (E ∩ S).card ≤ (E ∩ coloopSet (contractSubspace V C)).card :=
            Finset.card_le_card fun i hi => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1, hES_col hi⟩
          exact_mod_cast (by omega : (E ∩ S).card ≤ matroidRank (contractSubspace V C) E)
        obtain ⟨ℓ'', hℓ''_mem, hℓ''_ge⟩ :=
          indep_polytope_le_convex_bases (contractSubspace V C) ℓ' hℓ'_nn hℓ'_rk
        have hmar'' : HasTorusMargins (contractSubspace V C) ℓ'' := by
          rw [hV_intSpan] at hℓ''_mem ⊢
          exact hasTorusMargins_of_contract_intSpan_mem_convexHull_bases B_int C hℓ''_mem
        exact hmar''.mono hℓ''_ge
      have hS_bud0 : ∀ i ∈ S,
          R_δ * Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ 0 i) ≤ 1 / 2 - g := by
        intro i _
        rw [shiftedLeverage_zero]
        have h1 : q i * leverageScore q hq (V ⊓ wOrthogonal q vR) i ≤ Q_max :=
          (mul_le_mul_of_nonneg_left (leverageScore_le_one q hq _ i) (hq i).le).trans
            (by rw [mul_one]; exact hq_le i)
        have h2 : R_δ * Real.sqrt (q i * leverageScore q hq (V ⊓ wOrthogonal q vR) i) ≤
            Real.sqrt Q_max * R_δ := by
          rw [mul_comm (Real.sqrt Q_max) R_δ]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hRδ0
        exact h2.trans hQ_col
      have hLRC : LRC C.card := lrc_of_lonelyRunnerPosInt (hprev C.card (by omega))
      have hv_inj := injective_of_counterexample_of_prev_local hprev hv
      exact theorem_G_T3w_coloopLambda_of_L3_plus hv q hq hq_le V hvV S C hS_col
        disjoint_compl_right hF_ne le_rfl zero_le_one (fun _ => rfl) rfl hLRC
        v (fun i _ => hv.1 i) (fun a _ b _ h => hv_inj h) (d := 1) one_ne_zero
        (fun i _ => by simp) hR0 hRR htorus_C (fun _ => hC_ok) hS_bud0 hround
    · exact ⟨C, disjoint_compl_right, by omega, by omega, hC_rk, hC_ok⟩
  · -- Case B: `S.card < j`. Obtain witness `lam ∈ [0, 1]` from `hshift`.
    rcases hshift hS_lt_j with ⟨lam, ⟨hlam0, hlam1⟩, hS0, hS_bud, hRpp_ge2⟩
    let ℓ : Fin n → ℝ := shiftedFlagMargin q hq V vR S lam g R_δ
    have hℓ_nn : ∀ i, 0 ≤ ℓ i := fun i =>
      shiftedFlagMargin_nonneg q hq V vR S lam hg_nn hRδ0 i
    have hℓ_le1_off : ∀ i ∉ S, ℓ i ≤ 1 := by
      intro i hiS
      unfold ℓ shiftedFlagMargin
      simp only [hiS, ↓reduceIte]
      have hiF : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
      have hlev_le1 := shiftedLeverage_le_one_on_compl q hq V hvV S hS_col hWF hlam0 hlam1 hS0 hiF
      have hqh_le : q i * shiftedLeverage q hq V vR Sᶜ lam i ≤ Q_max :=
        (mul_le_mul_of_nonneg_left hlev_le1 (hq i).le).trans (by rw [mul_one]; exact hq_le i)
      have hsqrt_le : Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ lam i) ≤ Real.sqrt Q_max :=
        Real.sqrt_le_sqrt hqh_le
      nlinarith
    by_cases hindep : ∀ E : Finset (Fin n), ∑ i ∈ E, ℓ i ≤ (matroidRank V E : ℝ)
    · -- Subcase B1: `ℓ` lies in the independence polytope of `V` → Lemma W+ → `False`!
      exfalso
      obtain ⟨ℓ', hℓ'_mem, hℓ'_ge⟩ := indep_polytope_le_convex_bases V ℓ hℓ_nn hindep
      have hmar' : HasTorusMargins V ℓ' := by
        rw [hV_intSpan] at hℓ'_mem ⊢
        exact hasTorusMargins_of_intSpan_mem_convexHull_bases B_int hℓ'_mem
      have hmar : HasTorusMargins V ℓ := hmar'.mono hℓ'_ge
      rcases hmar 0 with ⟨θ, hθV, z_shift, hθ_dist⟩
      have hθ_off : ∀ i ∉ S,
          g + R_δ * Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ lam i) ≤ dist1 (θ i) := by
        intro i hi
        have h1 := hθ_dist i
        have hdist_eq : dist1 ((0 : Fin n → ℝ) i + θ i + (z_shift i : ℝ)) = dist1 (θ i) := by
          simp only [Pi.zero_apply, zero_add]; exact dist1_add_int (θ i) (z_shift i)
        rw [hdist_eq] at h1
        unfold ℓ shiftedFlagMargin at h1
        simp only [hi, ↓reduceIte] at h1
        linarith
      have hθ_on : ∀ i ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ i) := by
        intro i hi
        have h1 := hθ_dist i
        have hdist_eq : dist1 ((0 : Fin n → ℝ) i + θ i + (z_shift i : ℝ)) = dist1 (θ i) := by
          simp only [Pi.zero_apply, zero_add]; exact dist1_add_int (θ i) (z_shift i)
        rw [hdist_eq] at h1
        unfold ℓ shiftedFlagMargin at h1
        simp only [hi, ↓reduceIte] at h1
        linarith
      rcases hround θ hθV with ⟨z_sum, hyV, hnorm⟩
      exact theorem_G_T1_coloopLambda_at_point hv q hq V hvV S lam hR0 hRR θ
        hθ_off hθ_on hS_bud z_sum hyV hnorm
    · -- Subcase B2: violating subset `E` → maximal rank-1 flat `C ⊆ Sᶜ` → `L3+` contraction!
      push Not at hindep
      rcases hindep with ⟨E, hE_viol⟩
      let F0 : Finset (Fin n) := E \ S
      have hF0_sub : F0 ⊆ Sᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
      have hsplit_E : ∑ i ∈ E, ℓ i = ((E ∩ S).card : ℝ) + ∑ i ∈ F0, ℓ i := by
        have hunion : (E ∩ S) ∪ F0 = E := by
          ext i; simp only [F0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdisj : Disjoint (E ∩ S) F0 := Finset.disjoint_left.mpr fun i h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        conv_lhs => rw [← hunion]
        rw [Finset.sum_union hdisj]
        congr 1
        have h1 : ∀ i ∈ E ∩ S, ℓ i = 1 := fun i hi => by
          simp only [ℓ, shiftedFlagMargin, (Finset.mem_inter.mp hi).2, ↓reduceIte]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hrk_E := matroidRank_union_coloops V E
      have hF0_viol : (matroidRank V F0 : ℝ) < ∑ i ∈ F0, ℓ i := by
        rw [hsplit_E, hrk_E, Nat.cast_add] at hE_viol; linarith
      have hF0_ne : F0.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : matroidRank V ∅ = 0 := matroidRank_empty V
        rw [hemp, h0, Finset.sum_empty, Nat.cast_zero] at hF0_viol
        linarith
      have hF0_rk_pos : 1 ≤ matroidRank V F0 := one_le_matroidRank_of_pos_mem V hv.1 hvV hF0_ne
      have hF0_rk1 : matroidRank V F0 = 1 := by
        by_contra hne
        have hge2 : 2 ≤ matroidRank V F0 := by omega
        have hsum_eq : ∑ i ∈ F0, ℓ i = ∑ k ∈ F0, (2 * g +
            2 * R_δ * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k)) :=
          Finset.sum_congr rfl fun i hi => by
            simp only [ℓ, shiftedFlagMargin, Finset.mem_compl.mp (hF0_sub hi), ↓reduceIte]
        rw [hsum_eq] at hF0_viol
        linarith [hRpp_ge2 F0 hF0_sub hge2]
      have hF0_card2 : 2 ≤ F0.card := by
        by_contra hlt2
        have h1 : F0.card = 1 := by have := hF0_ne.card_pos; omega
        rcases Finset.card_eq_one.mp h1 with ⟨i₀, hF0_eq⟩
        have hi₀_notS : i₀ ∉ S :=
          Finset.mem_compl.mp (hF0_sub (hF0_eq ▸ Finset.mem_singleton_self i₀))
        rw [hF0_rk1, Nat.cast_one, hF0_eq, Finset.sum_singleton] at hF0_viol
        linarith [hℓ_le1_off i₀ hi₀_notS]
      let C : Finset (Fin n) := Sᶜ.filter fun i => matroidRank V (insert i F0) = 1
      have hFC_and_rk := matroidRank_flat_eq_one_local V F0 Sᶜ hF0_rk1 hF0_sub
      have hFC : F0 ⊆ C := hFC_and_rk.1
      have hC_rk : matroidRank V C = 1 := hFC_and_rk.2
      have hC_sub_Sc : C ⊆ Sᶜ := Finset.filter_subset _ _
      have hC_disj_S : Disjoint S C :=
        Finset.disjoint_left.mpr fun i hiS hiC => (Finset.mem_compl.mp (hC_sub_Sc hiC)) hiS
      have hC_card2 : 2 ≤ C.card := hF0_card2.trans (Finset.card_le_card hFC)
      have hC_card_le : C.card ≤ n - j := by
        have hsm := submodular_subspace_rank V C Cᶜ
        have hunion : C ∪ Cᶜ = Finset.univ := Finset.union_compl C
        have hle_Cc : matroidRank V Cᶜ ≤ Cᶜ.card := matroidRank_le_card V Cᶜ
        have hCc_card : Cᶜ.card = n - C.card := by rw [Finset.card_compl, Fintype.card_fin]
        rw [hunion, hrk_univ, hC_rk] at hsm
        omega
      have hC_sum_gt1 : 1 < ∑ i ∈ C, ℓ i := by
        have h1 : ∑ i ∈ F0, ℓ i ≤ ∑ i ∈ C, ℓ i :=
          Finset.sum_le_sum_of_subset_of_nonneg hFC fun i _ _ => hℓ_nn i
        rw [hF0_rk1, Nat.cast_one] at hF0_viol; linarith
      by_cases hC_ok : Real.sqrt Q_max * R_δ ≤ 1 / ((C.card : ℝ) + 1) - g
      · exfalso
        have htorus_C : HasTorusMargins (contractSubspace V C)
            (fun i => if i ∈ C then 0 else ℓ i) := by
          let ℓ' : Fin n → ℝ := fun i => if i ∈ C then 0 else ℓ i
          have hℓ'_nn : ∀ i, 0 ≤ ℓ' i := fun i => by dsimp [ℓ']; split_ifs; exact le_rfl; exact hℓ_nn i
          have hℓ'_rk : ∀ E' : Finset (Fin n),
              ∑ i ∈ E', ℓ' i ≤ (matroidRank (contractSubspace V C) E' : ℝ) := by
            intro E'
            let G : Finset (Fin n) := (E' \ S) \ C
            have hsum_E' : ∑ i ∈ E', ℓ' i = ((E' ∩ S).card : ℝ) + ∑ i ∈ G, ℓ i := by
              have hdisj1 : Disjoint (E' ∩ S) (E' \ S) := Finset.disjoint_left.mpr fun i h1 h2 =>
                (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
              have hunion1 : (E' ∩ S) ∪ (E' \ S) = E' := by
                ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
              conv_lhs => rw [← hunion1]
              rw [Finset.sum_union hdisj1]
              congr 1
              · have h1 : ∀ i ∈ E' ∩ S, ℓ' i = 1 := fun i hi => by
                  have hiS : i ∈ S := (Finset.mem_inter.mp hi).2
                  have hiC : i ∉ C := Finset.disjoint_left.mp hC_disj_S hiS
                  simp only [ℓ', ℓ, shiftedFlagMargin, hiS, hiC, ↓reduceIte]
                rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
              · have hdisj2 : Disjoint ((E' \ S) ∩ C) G := Finset.disjoint_left.mpr fun i h1 h2 =>
                  (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
                have hunion2 : ((E' \ S) ∩ C) ∪ G = E' \ S := by
                  ext i; simp only [G, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
                rw [← hunion2, Finset.sum_union hdisj2]
                have h0 : ∑ i ∈ (E' \ S) ∩ C, ℓ' i = 0 :=
                  Finset.sum_eq_zero fun i hi => by simp [ℓ', (Finset.mem_inter.mp hi).2]
                rw [h0, zero_add]
                exact Finset.sum_congr rfl fun i hi => by simp [ℓ', (Finset.mem_sdiff.mp hi).2]
            have hrk_E' : (E' ∩ S).card + matroidRank (contractSubspace V C) G ≤
                matroidRank (contractSubspace V C) E' := by
              have hsub_E' : (E' ∩ S) ∪ G ⊆ E' := by
                intro i hi
                rcases Finset.mem_union.mp hi with h1 | h2
                · exact (Finset.mem_inter.mp h1).1
                · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1
              have hmono := matroidRank_mono (contractSubspace V C) hsub_E'
              have hcon1 := matroidRank_contractSubspace V C ((E' ∩ S) ∪ G)
              have hcon2 := matroidRank_contractSubspace V C G
              have hcol_V := matroidRank_union_coloops V (((E' ∩ S) ∪ G) ∪ C)
              have hinter_S : (((E' ∩ S) ∪ G) ∪ C) ∩ S = E' ∩ S := by
                ext i; simp only [Finset.mem_inter, Finset.mem_union, G, Finset.mem_sdiff]
                constructor
                · rintro ⟨(⟨hiE, hiS⟩ | ⟨⟨_, hnotS⟩, _⟩) | hiC, hiS'⟩
                  · exact ⟨hiE, hiS⟩
                  · exact (hnotS hiS').elim
                  · exact (Finset.disjoint_left.mp hC_disj_S hiS' hiC).elim
                · rintro ⟨hiE, hiS⟩; exact ⟨Or.inl (Or.inl ⟨hiE, hiS⟩), hiS⟩
              have hsdiff_S : (((E' ∩ S) ∪ G) ∪ C) \ S = G ∪ C := by
                ext i; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, G]
                constructor
                · rintro ⟨(⟨_, hiS⟩ | ⟨⟨hiE, hnotS⟩, hnotC⟩) | hiC, hnotS'⟩
                  · exact (hnotS' hiS).elim
                  · exact Or.inl ⟨⟨hiE, hnotS⟩, hnotC⟩
                  · exact Or.inr hiC
                · rintro (⟨⟨hiE, hnotS⟩, hnotC⟩ | hiC)
                  · exact ⟨Or.inl (Or.inr ⟨⟨hiE, hnotS⟩, hnotC⟩), hnotS⟩
                  · exact ⟨Or.inr hiC, fun hiS => Finset.disjoint_left.mp hC_disj_S hiS hiC⟩
              rw [hinter_S, hsdiff_S] at hcol_V
              omega
            have hG_bound : ∑ i ∈ G, ℓ i ≤ (matroidRank (contractSubspace V C) G : ℝ) := by
              by_cases hG_emp : G = ∅
              · simp [hG_emp]
              · rcases Finset.ne_empty_iff_nonempty.mp hG_emp with ⟨g₀, hg₀⟩
                have hg₀_notC : g₀ ∉ C := (Finset.mem_sdiff.mp hg₀).2
                have hg₀_Sc : g₀ ∈ Sᶜ :=
                  Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hg₀).1).2
                have hrk_ins : 2 ≤ matroidRank V (insert g₀ F0) := by
                  have hne1 : matroidRank V (insert g₀ F0) ≠ 1 := fun h1 =>
                    hg₀_notC (Finset.mem_filter.mpr ⟨hg₀_Sc, h1⟩)
                  have hge1 : 1 ≤ matroidRank V (insert g₀ F0) :=
                    hF0_rk1 ▸ matroidRank_mono V (Finset.subset_insert g₀ F0)
                  omega
                have hGC_sub_Sc : G ∪ C ⊆ Sᶜ := by
                  intro i hi
                  rcases Finset.mem_union.mp hi with hiG | hiC
                  · exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hiG).1).2
                  · exact hC_sub_Sc hiC
                have hGC_rk2 : 2 ≤ matroidRank V (G ∪ C) := by
                  have hsub_GC : insert g₀ F0 ⊆ G ∪ C := by
                    intro i hi
                    rcases Finset.mem_insert.mp hi with rfl | hiF
                    · exact Finset.mem_union_left C hg₀
                    · exact Finset.mem_union_right G (hFC hiF)
                  exact hrk_ins.trans (matroidRank_mono V hsub_GC)
                have hGC_sum' := hRpp_ge2 (G ∪ C) hGC_sub_Sc hGC_rk2
                have hGC_eq : ∑ i ∈ G ∪ C, ℓ i = ∑ k ∈ G ∪ C, (2 * g +
                    2 * R_δ * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k)) :=
                  Finset.sum_congr rfl fun i hi => by
                    simp only [ℓ, shiftedFlagMargin, Finset.mem_compl.mp (hGC_sub_Sc hi), ↓reduceIte]
                have hGC_sum : ∑ i ∈ G ∪ C, ℓ i ≤ (matroidRank V (G ∪ C) : ℝ) := hGC_eq ▸ hGC_sum'
                have hdisj_GC : Disjoint G C := Finset.disjoint_left.mpr fun i hiG hiC =>
                  (Finset.mem_sdiff.mp hiG).2 hiC
                rw [Finset.sum_union hdisj_GC] at hGC_sum
                have hcon := matroidRank_contractSubspace V C G
                rw [hC_rk] at hcon
                have hconR : (matroidRank (contractSubspace V C) G : ℝ) + 1 =
                    (matroidRank V (G ∪ C) : ℝ) := by exact_mod_cast hcon
                linarith
            rw [hsum_E']
            have hrk_E'R : ((E' ∩ S).card : ℝ) + (matroidRank (contractSubspace V C) G : ℝ) ≤
                (matroidRank (contractSubspace V C) E' : ℝ) := by exact_mod_cast hrk_E'
            linarith
          obtain ⟨ℓ'', hℓ''_mem, hℓ''_ge⟩ :=
            indep_polytope_le_convex_bases (contractSubspace V C) ℓ' hℓ'_nn hℓ'_rk
          have hmar'' : HasTorusMargins (contractSubspace V C) ℓ'' := by
            rw [hV_intSpan] at hℓ''_mem ⊢
            exact hasTorusMargins_of_contract_intSpan_mem_convexHull_bases B_int C hℓ''_mem
          exact hmar''.mono hℓ''_ge
        have hLRC : LRC C.card := lrc_of_lonelyRunnerPosInt (hprev C.card (by omega))
        have hv_inj := injective_of_counterexample_of_prev_local hprev hv
        exact theorem_G_T3w_coloopLambda_of_L3_plus hv q hq hq_le V hvV S C hS_col hC_disj_S
          hF_ne hlam0 hlam1 hS0 rfl hLRC v (fun i _ => hv.1 i)
          (fun a _ b _ h => hv_inj h) (d := 1) one_ne_zero (fun i _ => by simp)
          hR0 hRR htorus_C (fun _ => hC_ok) hS_bud hround
      · exact ⟨C, hC_disj_S, hC_card2, hC_card_le, hC_rk, hC_ok⟩

end TheoremGAndRppClosure

/-! ## §4  Zero-`Real.sqrt` Rational Per-Cell `λ_m` Checker (`checkColoopLambdaCellQ`) & Soundness -/

section RationalCellChecker

/-- Metric-agnostic rational upper-bound interface for concave speed-weight metrics `q(w)`.
Wave D3 instantiates this cleanly for BOTH `Mix(.60, 1/3)` (`Q_max = 5/3`, `w_max = 3/5`,
`CubeSharpCore.qCubeOfWUpQ`) AND `Mix(.50, 1/4)` (`Q_max = 2`, `w_max = 1/2`,
`QuarticSharpCore`). -/
structure MetricUpperQ where
  /-- Rational upper bound `Q_max = q(1)` on `q(u)` for `u ∈ (0, 1]`. -/
  Q_max : ℚ
  /-- Rational maximum single-coordinate weight `w_max = 1 / Q_max`. -/
  w_max : ℚ
  /-- Monotonic rational upper bound `qUp w ≥ q(w⁻¹(min(w_max, max(0, w))))`. -/
  qUp : ℚ → ℚ

/-- Soundness contract connecting a rational `MetricUpperQ` to a real speed-weight metric
`q_fn : ℝ → ℝ` with `w(u) = u² / q_fn u`. -/
structure MetricUpperSound (M : MetricUpperQ) (q_fn : ℝ → ℝ) : Prop where
  Q_max_pos : (0 : ℚ) < M.Q_max
  w_max_pos : (0 : ℚ) < M.w_max
  qUp_nonneg : ∀ w : ℚ, 0 ≤ M.qUp w
  q_bounds : ∀ u : ℝ, 0 < u → u ≤ 1 →
    0 < q_fn u ∧ q_fn u ≤ (M.Q_max : ℝ) ∧ u ^ 2 / q_fn u ≤ (M.w_max : ℝ)
  q_one : q_fn 1 = (M.Q_max : ℝ)
  w_one : (1 : ℝ) ^ 2 / q_fn 1 = (M.w_max : ℝ)
  q_le_qUp : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ wCap : ℚ,
    u ^ 2 / q_fn u ≤ (wCap : ℝ) → q_fn u ≤ (M.qUp wCap : ℝ)
  sum_q_le_jensen : ∀ {n : ℕ} (u : Fin n → ℝ), (∀ i, 0 < u i ∧ u i ≤ 1) →
    ∀ (A : Finset (Fin n)), A.Nonempty → ∀ wHi : ℚ,
      (∑ i ∈ A, (u i) ^ 2 / q_fn (u i)) ≤ (wHi : ℝ) →
      ∑ i ∈ A, q_fn (u i) ≤
        (A.card : ℝ) * (M.qUp (min M.w_max (wHi / (A.card : ℚ))) : ℝ)

/-- Per-cell `W_F` partition entry with rational time-shift witness `λ_m ∈ [0, 1]`. -/
structure ColoopWfCell where
  wfLo : ℚ
  wfHi : ℚ
  lam : ℚ
  deriving DecidableEq, Repr

/-- Exact rational upper bound `α_hi(λ, w_{F,m}, W_hi)` on `λ² / W_F - (1 - λ)² / W`, avoiding
division by zero when `λ = 0` and `wfLo = 0`. -/
def coloopAlphaQ (lam wfLo W_hi : ℚ) : ℚ :=
  if lam = 0 then -(1 / W_hi) else lam ^ 2 / wfLo - (1 - lam) ^ 2 / W_hi

/-- Rational upper bound on `∑_{i ∈ A} q_i` for `|A| = k`, `∑_{i ∈ A} w_i ≤ wHi`, parameterized by
whether the max-speed coordinate `k₀` (`u k₀ = 1`, `w_{k₀} = w_max`, `q_{k₀} = Q_max`) lies in `A`. -/
def qSumUpperQ (M : MetricUpperQ) (hasK0 : Bool) (k : ℕ) (wHi : ℚ) : ℚ :=
  if k == 0 then 0
  else if hasK0 then
    if k ≤ 1 then M.Q_max
    else M.Q_max + ((k - 1 : ℕ) : ℚ) * M.qUp (max 0 (min M.w_max ((wHi - M.w_max) / ((k - 1 : ℕ) : ℚ))))
  else
    (k : ℚ) * M.qUp (min M.w_max (wHi / (k : ℚ)))

/-- Rational upper bound on `∑_{i ∈ H} q_i` over a `W_H`-subcell `[whLo, whHi]` inside a `W_F`-cell
`[wfLo, wfHi]`, accounting for both `k₀ ∈ H` and `k₀ ∉ H` when `caseA = true` (`k₀ ∈ F`). -/
def qHSubcellUpperQ (M : MetricUpperQ) (caseA : Bool) (k : ℕ) (wfHi whLo whHi : ℚ) : ℚ :=
  if !caseA then qSumUpperQ M false k whHi
  else if whHi < M.w_max then qSumUpperQ M false k whHi
  else if wfHi - M.w_max < whLo then qSumUpperQ M true k whHi
  else max (qSumUpperQ M true k whHi) (qSumUpperQ M false k whHi)

/-- Tight zero-singularity rational upper bound on `∑_{i ∈ H} h̃_i` over `W_F ∈ [wfLo, wfHi]`,
`W_H ∈ [whLo, whHi]`, `W ≤ W_hi`, strictly tightening §3.5's interior leverage bound while handling
`wfLo = 0` cleanly. -/
def interLevUpperQ (j s ρ : ℕ) (lam wfLo wfHi W_hi whLo whHi : ℚ) : ℚ :=
  let oml2 := (1 - lam) ^ 2
  let omw := max 0 (1 - wfLo / W_hi)
  let fracHi := if 0 < wfLo then min 1 (whHi / wfLo) else 1
  let b1 := (ρ : ℚ) - (1 - oml2) * (whLo / wfHi) - oml2 * (whLo / W_hi)
  let b2 := ((j - s : ℕ) : ℚ) + oml2 * fracHi * omw
  max 0 (min b1 b2)

/-- Rational check for a single `W_H`-subcell `[whLo, whHi]` of an interior `(k, ρ)` pair. -/
def checkColoopLambdaInterSubcellQ (M : MetricUpperQ) (j s k ρ : ℕ) (g r : ℚ)
    (caseA : Bool) (wfLo wfHi lam W_hi whLo whHi : ℚ) : Bool :=
  let qH := qHSubcellUpperQ M caseA k wfHi whLo whHi
  let hH := interLevUpperQ j s ρ lam wfLo wfHi W_hi whLo whHi
  decide (2 * (k : ℚ) * g ≤ (ρ : ℚ)) &&
    decide (4 * r ^ 2 * qH * hH ≤ ((ρ : ℚ) - 2 * (k : ℚ) * g) ^ 2)

/-- Uniform `M_H`-subcell interior check for a single `(k, ρ)` pair on `[wfLo, wfHi]`. -/
def checkColoopLambdaInterPairQ (M : MetricUpperQ) (n j s k ρ M_H : ℕ) (g r : ℚ)
    (caseA : Bool) (wfLo wfHi lam W_hi : ℚ) : Bool :=
  let kF := n - s
  let whMin := max 0 (wfLo - ((kF - k : ℕ) : ℚ) * M.w_max)
  let whMax := min ((k : ℚ) * M.w_max) wfHi
  if whMax < whMin then true
  else if M_H == 0 then false
  else
    let step := (whMax - whMin) / (M_H : ℚ)
    (List.range M_H).all fun p =>
      let whLo := whMin + (p : ℚ) * step
      let whHi := if p + 1 == M_H then whMax else whMin + ((p + 1 : ℕ) : ℚ) * step
      checkColoopLambdaInterSubcellQ M j s k ρ g r caseA wfLo wfHi lam W_hi whLo whHi

/-- **Zero-`Real.sqrt` Per-Cell `λ_m` Checker (`checkColoopLambdaCellQ`):**
Verifies on a single `W_F`-cell `cell = ⟨wfLo, wfHi, lam⟩` (for Case A `k₀ ∈ F` or Case B
`k₀ ∈ S`) all three exact rational inequalities of §3.5:
1. Coloop check (Theorem 3.2(3)–(4) monotonicity at `w_cap`),
2. Binding-edge check (`H = F`, size `n - s`, rank `j - s + 1`),
3. Interior checks (`ρ ∈ [ρmin, j - s]`, `1 ≤ k ≤ min(n - s - 1, n + ρ - j - 2)`). -/
def checkColoopLambdaCellQ (M : MetricUpperQ) (n j s ρmin M_H : ℕ) (g r W_hi : ℚ)
    (caseA : Bool) (cell : ColoopWfCell) : Bool :=
  let kF := n - s
  let rhoF := j - s + 1
  let wfLo := cell.wfLo
  let wfHi := cell.wfHi
  let lam := cell.lam
  let wCap := if caseA then max 0 (min M.w_max (W_hi - wfLo)) else M.w_max
  let qCap := if caseA then M.qUp wCap else M.Q_max
  let rhsCol := (1 / 2 - g) ^ 2
  let alphaHi := coloopAlphaQ lam wfLo W_hi
  let okBasic :=
    decide (0 ≤ wfLo) && decide (wfLo ≤ wfHi) && decide (0 < wfHi) &&
      decide (0 ≤ lam) && decide (lam ≤ 1) && decide (lam = 0 ∨ 0 < wfLo)
  let okColoop :=
    decide (r ^ 2 * qCap ≤ rhsCol) &&
      decide (r ^ 2 * qCap * (1 + wCap * alphaHi) ≤ rhsCol)
  let qF := qSumUpperQ M caseA kF wfHi
  let hF := ((j - s : ℕ) : ℚ) + (1 - lam) ^ 2 * max 0 (1 - wfLo / W_hi)
  let okEdge :=
    decide (2 * (kF : ℚ) * g ≤ (rhoF : ℚ)) &&
      decide (4 * r ^ 2 * qF * hF ≤ ((rhoF : ℚ) - 2 * (kF : ℚ) * g) ^ 2)
  let okInter :=
    (List.range (j - s + 1 - ρmin)).all fun dr =>
      let ρ := ρmin + dr
      let kMax := min (kF - 1) (n + ρ - (j + 2))
      (List.range kMax).all fun dk =>
        let k := dk + 1
        if k + j + 2 ≤ n + ρ then
          checkColoopLambdaInterPairQ M n j s k ρ M_H g r caseA wfLo wfHi lam W_hi
        else true
  okBasic && okColoop && okEdge && okInter

/-- Checks that `cells` covers the rational interval `[cur, hi]` (requiring at least one cell). -/
def checkCellsCoverAuxQ (hi : ℚ) : ℚ → List ColoopWfCell → Bool
  | _, [] => false
  | cur, c :: rest =>
      decide (c.wfLo ≤ cur) &&
        (decide (hi ≤ c.wfHi) || checkCellsCoverAuxQ hi (max cur c.wfHi) rest)

/-- Checks that `cells` covers `[lo, hi]` (vacuously `true` if `hi < lo`). -/
def checkCellsCoverQ (lo hi : ℚ) (cells : List ColoopWfCell) : Bool :=
  if hi < lo then true else checkCellsCoverAuxQ hi lo cells

/-- Full single-case (`caseA = true` for `k₀ ∈ F`, `caseA = false` for `k₀ ∈ S`) rational checker
for `Coloop λ-Shift R++`. -/
def checkColoopLambdaCaseQ (M : MetricUpperQ) (n j s ρmin M_H : ℕ) (g r W_lo W_hi : ℚ)
    (caseA : Bool) (cells : List ColoopWfCell) : Bool :=
  let kF := n - s
  let wfMin := if caseA then max M.w_max (W_lo - (s : ℚ) * M.w_max)
               else max 0 (W_lo - (s : ℚ) * M.w_max)
  let wfMax := if caseA then min ((kF : ℚ) * M.w_max) W_hi
               else min ((kF : ℚ) * M.w_max) (W_hi - M.w_max)
  checkCellsCoverQ wfMin wfMax cells &&
    cells.all (checkColoopLambdaCellQ M n j s ρmin M_H g r W_hi caseA)

/-- Full row rational checker for `Coloop λ-Shift R++` (`1 ≤ s < j`), covering both Case A
(`k₀ ∈ F`) and Case B (`k₀ ∈ S`), plus the global `Q_max` `L3+` / singleton bound. -/
def checkColoopLambdaRowQ (M : MetricUpperQ) (n j s ρmin M_H : ℕ) (g r W_lo W_hi : ℚ)
    (cellsA cellsB : List ColoopWfCell) : Bool :=
  decide (1 ≤ s) && decide (s < j) && decide (j ≤ n - 2) &&
    decide (0 ≤ g) && decide (2 * g ≤ 1) && decide (0 ≤ r) && decide (0 < W_hi) &&
    decide (r ^ 2 * M.Q_max ≤ (1 / 2 - g) ^ 2) &&
    checkColoopLambdaCaseQ M n j s ρmin M_H g r W_lo W_hi true cellsA &&
    checkColoopLambdaCaseQ M n j s ρmin M_H g r W_lo W_hi false cellsB

/-! ### Soundness of the Rational Cell Checkers -/

/-- Any `x ∈ [cur, hi]` lies in some cell of a passing `checkCellsCoverAuxQ` list. -/
theorem exists_cell_of_checkCellsCoverAuxQ {hi : ℚ} :
    ∀ {cur : ℚ} {cells : List ColoopWfCell},
      checkCellsCoverAuxQ hi cur cells = true →
      ∀ {x : ℝ}, (cur : ℝ) ≤ x → x ≤ (hi : ℝ) →
        ∃ c ∈ cells, (c.wfLo : ℝ) ≤ x ∧ x ≤ (c.wfHi : ℝ) := by
  intro cur cells
  induction cells generalizing cur with
  | nil =>
    intro hchk
    simp [checkCellsCoverAuxQ] at hchk
  | cons c rest ih =>
    intro hchk x hcur hxhi
    simp only [checkCellsCoverAuxQ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hlo, hhi_or⟩
    have hloR : (c.wfLo : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hlo
    by_cases hxc : x ≤ (c.wfHi : ℝ)
    · exact ⟨c, List.mem_cons_self, hloR.trans hcur, hxc⟩
    · push Not at hxc
      have hnot_hi : ¬ hi ≤ c.wfHi := by
        intro hle
        have hleR : (hi : ℝ) ≤ (c.wfHi : ℝ) := by exact_mod_cast hle
        linarith
      have hrest : checkCellsCoverAuxQ hi (max cur c.wfHi) rest = true :=
        hhi_or.resolve_left hnot_hi
      have hmax_le : ((max cur c.wfHi : ℚ) : ℝ) ≤ x := by
        rw [Rat.cast_max]; exact max_le hcur hxc.le
      rcases ih hrest hmax_le hxhi with ⟨c', hc'_mem, hc'_lo, hc'_hi⟩
      exact ⟨c', List.mem_cons_of_mem c hc'_mem, hc'_lo, hc'_hi⟩

/-- Any `x ∈ [lo, hi]` lies in some cell of a passing `checkCellsCoverQ` list. -/
theorem exists_cell_of_checkCellsCoverQ {lo hi : ℚ} {cells : List ColoopWfCell}
    (hchk : checkCellsCoverQ lo hi cells = true) {x : ℝ} (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    ∃ c ∈ cells, (c.wfLo : ℝ) ≤ x ∧ x ≤ (c.wfHi : ℝ) := by
  unfold checkCellsCoverQ at hchk
  have hle : lo ≤ hi := by exact_mod_cast (hlo.trans hhi)
  have hnot : ¬ hi < lo := not_lt.mpr hle
  simp only [hnot, ↓reduceIte] at hchk
  exact exists_cell_of_checkCellsCoverAuxQ hchk hlo hhi

/-- Elementary grid interval locator: if `pts 0 ≤ x ≤ pts m` (`0 < m`), then `∃ p < m` with
`pts p ≤ x ≤ pts (p + 1)`. -/
private theorem exists_grid_interval (pts : ℕ → ℝ) {x : ℝ} :
    ∀ {m : ℕ}, 0 < m → pts 0 ≤ x → x ≤ pts m →
      ∃ p < m, pts p ≤ x ∧ x ≤ pts (p + 1) := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ h0 hhi
    cases m' with
    | zero => exact ⟨0, Nat.zero_lt_one, h0, hhi⟩
    | succ k =>
      by_cases hle : x ≤ pts (k + 1)
      · rcases ih (Nat.succ_pos k) h0 hle with ⟨p, hp, h1, h2⟩
        exact ⟨p, Nat.lt_succ_of_lt hp, h1, h2⟩
      · push Not at hle
        exact ⟨k + 1, Nat.lt_succ_self (k + 1), hle.le, hhi⟩

/-- Nonnegativity of `qSumUpperQ`. -/
theorem qSumUpperQ_nonneg {M : MetricUpperQ} {q_fn : ℝ → ℝ} (hM : MetricUpperSound M q_fn)
    (hasK0 : Bool) (k : ℕ) (wHi : ℚ) : 0 ≤ qSumUpperQ M hasK0 k wHi := by
  unfold qSumUpperQ
  split_ifs
  · exact le_rfl
  · exact hM.Q_max_pos.le
  · have hq := hM.qUp_nonneg (max 0 (min M.w_max ((wHi - M.w_max) / ((k - 1 : ℕ) : ℚ))))
    have hQ := hM.Q_max_pos.le
    positivity
  · have hq := hM.qUp_nonneg (min M.w_max (wHi / (k : ℚ)))
    positivity

/-- Soundness of `qSumUpperQ`: for any nonempty `A` with `∑_{i ∈ A} w_i ≤ wHi` (and `k₀ ∈ A`
when `hasK0 = true`), `∑_{i ∈ A} q_i ≤ qSumUpperQ M hasK0 A.card wHi`. -/
theorem sum_q_le_qSumUpperQ {n : ℕ} {M : MetricUpperQ} {q_fn : ℝ → ℝ}
    (hM : MetricUpperSound M q_fn)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    {A : Finset (Fin n)} (hA : A.Nonempty)
    {hasK0 : Bool} (hK0 : hasK0 = true → k₀ ∈ A)
    {wHi : ℚ} (hW : (∑ i ∈ A, (u i) ^ 2 / q_fn (u i)) ≤ (wHi : ℝ)) :
    ∑ i ∈ A, q_fn (u i) ≤ (qSumUpperQ M hasK0 A.card wHi : ℝ) := by
  have hk_ne : (A.card == 0) = false := by
    simp [hA.card_pos.ne']
  unfold qSumUpperQ
  simp only [hk_ne, Bool.false_eq_true, ↓reduceIte]
  cases hasK0 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_mul, Rat.cast_natCast]
    exact hM.sum_q_le_jensen u hu A hA wHi hW
  | true =>
    simp only [↓reduceIte]
    have hk₀A : k₀ ∈ A := hK0 rfl
    by_cases hcard1 : A.card ≤ 1
    · simp only [hcard1, ↓reduceIte]
      have hcard_eq : A.card = 1 := le_antisymm hcard1 hA.card_pos
      rcases Finset.card_eq_one.mp hcard_eq with ⟨a, rfl⟩
      have ha : k₀ = a := Finset.mem_singleton.mp hk₀A
      rw [← ha, Finset.sum_singleton, hk₀, hM.q_one]
    · simp only [hcard1, ↓reduceIte]
      set A' := A.erase k₀
      have hA'_card : A'.card = A.card - 1 := Finset.card_erase_of_mem hk₀A
      have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
      have hsum_w : ∑ i ∈ A', (u i) ^ 2 / q_fn (u i) ≤ ((wHi - M.w_max : ℚ) : ℝ) := by
        have hsplit := Finset.add_sum_erase A (fun i => (u i) ^ 2 / q_fn (u i)) hk₀A
        rw [hk₀, hM.w_one] at hsplit
        push_cast
        linarith
      have hwHi_ge : (0 : ℚ) ≤ wHi - M.w_max := by
        have hnn : 0 ≤ ∑ i ∈ A', (u i) ^ 2 / q_fn (u i) :=
          Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hM.q_bounds (u i) (hu i).1 (hu i).2).1.le
        exact_mod_cast (by linarith : (0 : ℝ) ≤ ((wHi - M.w_max : ℚ) : ℝ))
      have hmin_nn : (0 : ℚ) ≤ min M.w_max ((wHi - M.w_max) / ((A.card - 1 : ℕ) : ℚ)) := by
        refine le_min hM.w_max_pos.le (div_nonneg hwHi_ge (Nat.cast_nonneg _))
      have hmax_eq : max 0 (min M.w_max ((wHi - M.w_max) / ((A.card - 1 : ℕ) : ℚ))) =
          min M.w_max ((wHi - M.w_max) / ((A.card - 1 : ℕ) : ℚ)) :=
        max_eq_right hmin_nn
      have hjensen := hM.sum_q_le_jensen u hu A' hA'_ne (wHi - M.w_max) hsum_w
      rw [hA'_card] at hjensen
      rw [← Finset.add_sum_erase A (fun i => q_fn (u i)) hk₀A, hk₀, hM.q_one, hmax_eq]
      push_cast
      linarith

/-- Soundness of `qHSubcellUpperQ`: bounds `∑_{i ∈ H} q_i` on any `W_H`-subcell `[whLo, whHi]`
inside a `W_F`-cell with upper endpoint `wfHi`. -/
theorem sum_q_le_qHSubcellUpperQ {n : ℕ} {M : MetricUpperQ} {q_fn : ℝ → ℝ}
    (hM : MetricUpperSound M q_fn)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    {F H : Finset (Fin n)} (hHF : H ⊆ F) (hH : H.Nonempty)
    {caseA : Bool} (hcaseA : (k₀ ∈ F) ↔ caseA = true)
    {wfHi whLo whHi : ℚ}
    (hWF_hi : (∑ i ∈ F, (u i) ^ 2 / q_fn (u i)) ≤ (wfHi : ℝ))
    (hWH_lo : (whLo : ℝ) ≤ ∑ i ∈ H, (u i) ^ 2 / q_fn (u i))
    (hWH_hi : (∑ i ∈ H, (u i) ^ 2 / q_fn (u i)) ≤ (whHi : ℝ)) :
    ∑ i ∈ H, q_fn (u i) ≤ (qHSubcellUpperQ M caseA H.card wfHi whLo whHi : ℝ) := by
  have hw_nn : ∀ i : Fin n, 0 ≤ (u i) ^ 2 / q_fn (u i) :=
    fun i => div_nonneg (sq_nonneg _) (hM.q_bounds (u i) (hu i).1 (hu i).2).1.le
  unfold qHSubcellUpperQ
  cases caseA with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact sum_q_le_qSumUpperQ hM hu hk₀ hH (fun h => by cases h) hWH_hi
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hk₀F : k₀ ∈ F := hcaseA.mpr rfl
    split_ifs with h1 h2
    · -- `whHi < w_max`: impossible for `k₀ ∈ H`
      exact sum_q_le_qSumUpperQ hM hu hk₀ hH (fun h => by cases h) hWH_hi
    · -- `wfHi - w_max < whLo`: must have `k₀ ∈ H`
      have hk₀H : k₀ ∈ H := by
        by_contra hnot
        have hsub : insert k₀ H ⊆ F := Finset.insert_subset hk₀F hHF
        have hsum_ins : ∑ i ∈ insert k₀ H, (u i) ^ 2 / q_fn (u i) ≤ (wfHi : ℝ) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hw_nn i).trans hWF_hi
        rw [Finset.sum_insert hnot, hk₀, hM.w_one] at hsum_ins
        have h2R : (wfHi : ℝ) - (M.w_max : ℝ) < (whLo : ℝ) := by exact_mod_cast h2
        linarith
      exact sum_q_le_qSumUpperQ hM hu hk₀ hH (fun _ => hk₀H) hWH_hi
    · -- General: split on `k₀ ∈ H` vs `k₀ ∉ H`
      rw [Rat.cast_max]
      by_cases hk₀H : k₀ ∈ H
      · exact le_max_of_le_left (sum_q_le_qSumUpperQ hM hu hk₀ hH (fun _ => hk₀H) hWH_hi)
      · exact le_max_of_le_right (sum_q_le_qSumUpperQ hM hu hk₀ hH (fun h => by cases h) hWH_hi)

/-- Nonnegativity of `qHSubcellUpperQ`. -/
theorem qHSubcellUpperQ_nonneg {M : MetricUpperQ} {q_fn : ℝ → ℝ} (hM : MetricUpperSound M q_fn)
    (caseA : Bool) (k : ℕ) (wfHi whLo whHi : ℚ) :
    0 ≤ qHSubcellUpperQ M caseA k wfHi whLo whHi := by
  unfold qHSubcellUpperQ
  split_ifs
  · exact qSumUpperQ_nonneg hM false k whHi
  · exact qSumUpperQ_nonneg hM false k whHi
  · exact qSumUpperQ_nonneg hM true k whHi
  · exact le_max_of_le_left (qSumUpperQ_nonneg hM true k whHi)

/-- Soundness of `interLevUpperQ`: bounds `∑_{k ∈ H} h̃_k` on a `(W_F, W_H)` cell. -/
theorem sum_shiftedLeverage_le_interLevUpperQ {n j : ℕ}
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (hWF : 0 < subsetWeight q v Sᶜ) (hWS : 0 < subsetWeight q v S)
    (hV_dim : Module.finrank ℝ V = j + 1) (hsj : S.card ≤ j)
    {H : Finset (Fin n)} (hHF : H ⊆ Sᶜ)
    {lam wfLo wfHi W_hi whLo whHi : ℚ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hwfLo0 : 0 ≤ wfLo) (hwfHi_pos : 0 < wfHi) (hWhi_pos : 0 < W_hi)
    (hWF_lo : (wfLo : ℝ) ≤ subsetWeight q v Sᶜ)
    (hWF_hi : subsetWeight q v Sᶜ ≤ (wfHi : ℝ))
    (hW_hi : wNormSq q v ≤ (W_hi : ℝ))
    (hwhLo0 : 0 ≤ whLo)
    (hWH_lo : (whLo : ℝ) ≤ subsetWeight q v H)
    (hWH_hi : subsetWeight q v H ≤ (whHi : ℝ)) :
    ∑ k ∈ H, shiftedLeverage q hq V v Sᶜ (lam : ℝ) k ≤
      (interLevUpperQ j S.card (matroidRank V H) lam wfLo wfHi W_hi whLo whHi : ℝ) := by
  set WF := subsetWeight q v Sᶜ
  set WH := subsetWeight q v H
  set W := wNormSq q v
  have hW_eq : W = WF + subsetWeight q v S := by
    have h := wNormSq_eq_subsetWeight_add_compl q v S; linarith
  have hW_pos : 0 < W := by linarith
  have hWF_le_W : WF ≤ W := by linarith
  have hWH_le_WF : WH ≤ WF := subsetWeight_mono hq v hHF
  have hWH_nn : 0 ≤ WH := subsetWeight_nonneg hq v H
  have hlam0R : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (lam : ℝ) ≤ 1 := by exact_mod_cast hlam1
  have homl2_nn : (0 : ℝ) ≤ (1 - (lam : ℝ)) ^ 2 := sq_nonneg _
  have homl2_le1 : (1 - (lam : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have h1_sub_oml2_nn : (0 : ℝ) ≤ 1 - (1 - (lam : ℝ)) ^ 2 := by linarith
  have h32 := (sum_shiftedLeverage_subset_le q hq V hvV S hS hWF hWS hV_dim hsj (lam : ℝ) hHF).2
  -- Branch 1: `(ρ - WH/WF) + (1 - lam)^2 * (WH/WF) * (1 - WF/W) = ρ - (1 - oml2) * (WH/WF) - oml2 * (WH/W)`
  have hb1 :
      ((matroidRank V H : ℝ) - WH / WF) + (1 - (lam : ℝ)) ^ 2 * (WH / WF) * (1 - WF / W) ≤
        (matroidRank V H : ℝ) -
          (1 - (1 - (lam : ℝ)) ^ 2) * ((whLo : ℝ) / (wfHi : ℝ)) -
          (1 - (lam : ℝ)) ^ 2 * ((whLo : ℝ) / (W_hi : ℝ)) := by
    have hrew :
        ((matroidRank V H : ℝ) - WH / WF) + (1 - (lam : ℝ)) ^ 2 * (WH / WF) * (1 - WF / W) =
          (matroidRank V H : ℝ) - (1 - (1 - (lam : ℝ)) ^ 2) * (WH / WF) -
            (1 - (lam : ℝ)) ^ 2 * (WH / W) := by
      field_simp [hWF.ne', hW_pos.ne']
      ring
    rw [hrew]
    have hwhLoR : (0 : ℝ) ≤ (whLo : ℝ) := by exact_mod_cast hwhLo0
    have hwfHiR : (0 : ℝ) < (wfHi : ℝ) := by exact_mod_cast hwfHi_pos
    have hWhiR : (0 : ℝ) < (W_hi : ℝ) := by exact_mod_cast hWhi_pos
    have hdiv1 : (whLo : ℝ) / (wfHi : ℝ) ≤ WH / WF := by
      calc (whLo : ℝ) / (wfHi : ℝ) ≤ (whLo : ℝ) / WF :=
            div_le_div_of_nonneg_left hwhLoR hWF hWF_hi
        _ ≤ WH / WF := div_le_div_of_nonneg_right hWH_lo hWF.le
    have hdiv2 : (whLo : ℝ) / (W_hi : ℝ) ≤ WH / W := by
      calc (whLo : ℝ) / (W_hi : ℝ) ≤ (whLo : ℝ) / W :=
            div_le_div_of_nonneg_left hwhLoR hW_pos hW_hi
        _ ≤ WH / W := div_le_div_of_nonneg_right hWH_lo hW_pos.le
    have hm1 : (1 - (1 - (lam : ℝ)) ^ 2) * ((whLo : ℝ) / (wfHi : ℝ)) ≤
        (1 - (1 - (lam : ℝ)) ^ 2) * (WH / WF) := mul_le_mul_of_nonneg_left hdiv1 h1_sub_oml2_nn
    have hm2 : (1 - (lam : ℝ)) ^ 2 * ((whLo : ℝ) / (W_hi : ℝ)) ≤
        (1 - (lam : ℝ)) ^ 2 * (WH / W) := mul_le_mul_of_nonneg_left hdiv2 homl2_nn
    linarith
  -- Branch 2: `(j - s) + (1 - lam)^2 * (WH/WF) * (1 - WF/W)`
  have hb2 :
      ((j - S.card : ℕ) : ℝ) + (1 - (lam : ℝ)) ^ 2 * (WH / WF) * (1 - WF / W) ≤
        ((j - S.card : ℕ) : ℝ) +
          (1 - (lam : ℝ)) ^ 2 *
            ((if 0 < wfLo then min 1 (whHi / wfLo) else 1 : ℚ) : ℝ) *
            ((max 0 (1 - wfLo / W_hi) : ℚ) : ℝ) := by
    have hwfLoR : (0 : ℝ) ≤ (wfLo : ℝ) := by exact_mod_cast hwfLo0
    have hWhiR : (0 : ℝ) < (W_hi : ℝ) := by exact_mod_cast hWhi_pos
    have homw_nn : 0 ≤ 1 - WF / W := by
      rw [sub_nonneg, div_le_one hW_pos]; exact hWF_le_W
    have homw_le : 1 - WF / W ≤ ((max 0 (1 - wfLo / W_hi) : ℚ) : ℝ) := by
      rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one, Rat.cast_div]
      refine le_max_of_le_right ?_
      have hdiv : (wfLo : ℝ) / (W_hi : ℝ) ≤ WF / W := by
        calc (wfLo : ℝ) / (W_hi : ℝ) ≤ (wfLo : ℝ) / W :=
              div_le_div_of_nonneg_left hwfLoR hW_pos hW_hi
          _ ≤ WF / W := div_le_div_of_nonneg_right hWF_lo hW_pos.le
      linarith
    have hfrac_nn : 0 ≤ WH / WF := div_nonneg hWH_nn hWF.le
    have hfrac_le1 : WH / WF ≤ 1 := (div_le_one hWF).mpr hWH_le_WF
    have hfrac_le : WH / WF ≤ ((if 0 < wfLo then min 1 (whHi / wfLo) else 1 : ℚ) : ℝ) := by
      split_ifs with hpos
      · have hposR : (0 : ℝ) < (wfLo : ℝ) := by exact_mod_cast hpos
        rw [Rat.cast_min, Rat.cast_one, Rat.cast_div]
        refine le_min hfrac_le1 ?_
        calc WH / WF ≤ (whHi : ℝ) / WF := div_le_div_of_nonneg_right hWH_hi hWF.le
          _ ≤ (whHi : ℝ) / (wfLo : ℝ) :=
            div_le_div_of_nonneg_left (hWH_nn.trans hWH_hi) hposR hWF_lo
      · simpa using hfrac_le1
    have hprod_le : (WH / WF) * (1 - WF / W) ≤
        ((if 0 < wfLo then min 1 (whHi / wfLo) else 1 : ℚ) : ℝ) *
          ((max 0 (1 - wfLo / W_hi) : ℚ) : ℝ) :=
      mul_le_mul hfrac_le homw_le homw_nn (hfrac_nn.trans hfrac_le)
    have hmul := mul_le_mul_of_nonneg_left hprod_le homl2_nn
    linarith
  unfold interLevUpperQ
  simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_min]
  refine le_max_of_le_right ?_
  have hmin_le :
      min ((matroidRank V H : ℝ) - WH / WF) ((j - S.card : ℕ) : ℝ) +
        (1 - (lam : ℝ)) ^ 2 * (WH / WF) * (1 - WF / W) ≤
      min
        (((matroidRank V H : ℝ) - WH / WF) + (1 - (lam : ℝ)) ^ 2 * (WH / WF) * (1 - WF / W))
        (((j - S.card : ℕ) : ℝ) + (1 - (lam : ℝ)) ^ 2 * (WH / WF) * (1 - WF / W)) :=
    le_min (by linarith [min_le_left ((matroidRank V H : ℝ) - WH / WF) ((j - S.card : ℕ) : ℝ)])
      (by linarith [min_le_right ((matroidRank V H : ℝ) - WH / WF) ((j - S.card : ℕ) : ℝ)])
  refine h32.trans (hmin_le.trans (le_min ?_ ?_))
  · refine (min_le_left _ _).trans ?_
    simpa [Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      using hb1
  · refine (min_le_right _ _).trans ?_
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_one,
      Rat.cast_natCast] using hb2

/-- Elementary Cauchy–Schwarz bridge: converts a rational product check
`4 * r² * qUp * hUp ≤ (ρ - 2 * k * g)²` into `∑_{i ∈ A} (2g + 2r √(q_i h_i)) ≤ ρ`. -/
private theorem margin_sum_le_of_sq_mul_bound {n : ℕ} {A : Finset (Fin n)}
    {q h : Fin n → ℝ} (hq : ∀ i ∈ A, 0 ≤ q i) (hh : ∀ i ∈ A, 0 ≤ h i)
    {g r ρ qUp hUp : ℝ} (hr : 0 ≤ r) (hdiff : 0 ≤ ρ - 2 * (A.card : ℝ) * g)
    (hq_sum : ∑ i ∈ A, q i ≤ qUp) (hh_sum : ∑ i ∈ A, h i ≤ hUp)
    (hsq : 4 * r ^ 2 * qUp * hUp ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2) :
    ∑ i ∈ A, (2 * g + 2 * r * Real.sqrt (q i * h i)) ≤ ρ := by
  have hCS : (∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 ≤ (∑ i ∈ A, q i) * (∑ i ∈ A, h i) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq A (fun i => Real.sqrt (q i)) (fun i => Real.sqrt (h i))
    have hL : ∑ i ∈ A, Real.sqrt (q i) * Real.sqrt (h i) = ∑ i ∈ A, Real.sqrt (q i * h i) :=
      Finset.sum_congr rfl fun i hi => (Real.sqrt_mul (hq i hi) (h i)).symm
    have hR1 : ∑ i ∈ A, Real.sqrt (q i) ^ 2 = ∑ i ∈ A, q i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hq i hi)
    have hR2 : ∑ i ∈ A, Real.sqrt (h i) ^ 2 = ∑ i ∈ A, h i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hh i hi)
    rw [hL, hR1, hR2] at h1
    exact h1
  have hq_nn : 0 ≤ ∑ i ∈ A, q i := Finset.sum_nonneg hq
  have hh_nn : 0 ≤ ∑ i ∈ A, h i := Finset.sum_nonneg hh
  have hprod_le : (∑ i ∈ A, q i) * (∑ i ∈ A, h i) ≤ qUp * hUp :=
    mul_le_mul hq_sum hh_sum hh_nn (hq_nn.trans hq_sum)
  have h2r_sq : (2 * r * ∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2 := by
    calc
      (2 * r * ∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2
          = 4 * r ^ 2 * (∑ i ∈ A, Real.sqrt (q i * h i)) ^ 2 := by ring
      _ ≤ 4 * r ^ 2 * (qUp * hUp) :=
            mul_le_mul_of_nonneg_left (hCS.trans hprod_le) (by positivity)
      _ = 4 * r ^ 2 * qUp * hUp := by ring
      _ ≤ (ρ - 2 * (A.card : ℝ) * g) ^ 2 := hsq
  have h2r_nn : 0 ≤ 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)
  have h2r_le : 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) ≤ ρ - 2 * (A.card : ℝ) * g := by
    nlinarith
  have hsum_eq :
      ∑ i ∈ A, (2 * g + 2 * r * Real.sqrt (q i * h i)) =
        2 * (A.card : ℝ) * g + 2 * r * ∑ i ∈ A, Real.sqrt (q i * h i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  linarith

/-- Soundness of `checkColoopLambdaInterPairQ` on a single interior `(k, ρ)` pair. -/
theorem checkColoopLambdaInterPairQ_sound {n j M_H : ℕ}
    {M : MetricUpperQ} {q_fn : ℝ → ℝ} (hM : MetricUpperSound M q_fn)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1) (hsj : S.card ≤ j)
    (hF_ne : Sᶜ.Nonempty) (hS_ne : S.Nonempty)
    {caseA : Bool} (hcaseA : (k₀ ∈ Sᶜ) ↔ caseA = true)
    {g r wfLo wfHi lam W_hi : ℚ}
    (hr0 : 0 ≤ r) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hwfLo0 : 0 ≤ wfLo) (hwfHi_pos : 0 < wfHi) (hWhi_pos : 0 < W_hi)
    (hWF_lo : (wfLo : ℝ) ≤ subsetWeight (fun i => q_fn (u i)) u Sᶜ)
    (hWF_hi : subsetWeight (fun i => q_fn (u i)) u Sᶜ ≤ (wfHi : ℝ))
    (hW_hi : wNormSq (fun i => q_fn (u i)) u ≤ (W_hi : ℝ))
    {H : Finset (Fin n)} (hHF : H ⊆ Sᶜ) (hH : H.Nonempty)
    (hchk : checkColoopLambdaInterPairQ M n j S.card H.card (matroidRank V H) M_H g r
      caseA wfLo wfHi lam W_hi = true) :
    let q : Fin n → ℝ := fun i => q_fn (u i)
    let hq : ∀ i, 0 < q i := fun i => (hM.q_bounds (u i) (hu i).1 (hu i).2).1
    ∑ k ∈ H, (2 * (g : ℝ) +
      2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (lam : ℝ) k)) ≤
        (matroidRank V H : ℝ) := by
  intro q hq
  have hu_pos : ∀ i, 0 < u i := fun i => (hu i).1
  have hWF_pos : 0 < subsetWeight q u Sᶜ := subsetWeight_pos hq hu_pos hF_ne
  have hWS_pos : 0 < subsetWeight q u S := subsetWeight_pos hq hu_pos hS_ne
  set kF := n - S.card
  set whMin : ℚ := max 0 (wfLo - ((kF - H.card : ℕ) : ℚ) * M.w_max)
  set whMax : ℚ := min ((H.card : ℚ) * M.w_max) wfHi
  set WH := subsetWeight q u H
  have hF_card : Sᶜ.card = kF := by rw [Finset.card_compl, Fintype.card_fin]
  have hWH_ge_min : (whMin : ℝ) ≤ WH := by
    dsimp [whMin]
    rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
    refine max_le (subsetWeight_nonneg hq u H) ?_
    have hcompl_card : (Sᶜ \ H).card = kF - H.card := by
      rw [Finset.card_sdiff_of_subset hHF, hF_card]
    have hdiff_le : subsetWeight q u (Sᶜ \ H) ≤ ((kF - H.card : ℕ) : ℝ) * (M.w_max : ℝ) := by
      calc
        subsetWeight q u (Sᶜ \ H) ≤ ∑ _i ∈ Sᶜ \ H, (M.w_max : ℝ) :=
          Finset.sum_le_sum fun i _ => (hM.q_bounds (u i) (hu i).1 (hu i).2).2.2
        _ = ((Sᶜ \ H).card : ℝ) * (M.w_max : ℝ) := by simp
        _ = ((kF - H.card : ℕ) : ℝ) * (M.w_max : ℝ) := by rw [hcompl_card]
    have hsplit : subsetWeight q u H + subsetWeight q u (Sᶜ \ H) = subsetWeight q u Sᶜ := by
      unfold subsetWeight
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hHF]
    linarith
  have hWH_le_max : WH ≤ (whMax : ℝ) := by
    dsimp [whMax]
    rw [Rat.cast_min, Rat.cast_mul, Rat.cast_natCast]
    refine le_min ?_ ((subsetWeight_mono hq u hHF).trans hWF_hi)
    calc
      WH ≤ ∑ _i ∈ H, (M.w_max : ℝ) :=
        Finset.sum_le_sum fun i _ => (hM.q_bounds (u i) (hu i).1 (hu i).2).2.2
      _ = (H.card : ℝ) * (M.w_max : ℝ) := by simp
  have hmin_le_max : whMin ≤ whMax := by exact_mod_cast (hWH_ge_min.trans hWH_le_max)
  have hnot_lt : ¬ min ((H.card : ℚ) * M.w_max) wfHi <
      max 0 (wfLo - ((n - S.card - H.card : ℕ) : ℚ) * M.w_max) := not_lt.mpr hmin_le_max
  unfold checkColoopLambdaInterPairQ at hchk
  simp only [hnot_lt, ↓reduceIte] at hchk
  have hMH_ne : (M_H == 0) = false := by
    by_contra h0
    simp only [Bool.not_eq_false] at h0
    simp [h0] at hchk
  have hMH_pos : 0 < M_H := by
    have : M_H ≠ 0 := by simpa using hMH_ne
    omega
  simp only [hMH_ne, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hchk
  set step : ℚ := (whMax - whMin) / (M_H : ℚ)
  let pts : ℕ → ℝ := fun p =>
    if p = M_H then (whMax : ℝ) else ((whMin + (p : ℚ) * step : ℚ) : ℝ)
  have hpts0 : pts 0 = (whMin : ℝ) := by simp [pts, Nat.ne_of_lt hMH_pos]
  have hptsM : pts M_H = (whMax : ℝ) := by simp [pts]
  rcases exists_grid_interval pts hMH_pos (hpts0.symm ▸ hWH_ge_min) (hptsM.symm ▸ hWH_le_max) with
    ⟨p, hp_lt, hp_lo, hp_hi⟩
  set whLo : ℚ := whMin + (p : ℚ) * step
  set whHi : ℚ := if p + 1 == M_H then whMax else whMin + ((p + 1 : ℕ) : ℚ) * step
  have hwhLo_le : (whLo : ℝ) ≤ WH := by
    have hp_ne : p ≠ M_H := hp_lt.ne
    simpa [pts, hp_ne, whLo] using hp_lo
  have hwhHi_ge : WH ≤ (whHi : ℝ) := by
    by_cases hp1 : p + 1 = M_H
    · have hbeq : (p + 1 == M_H) = true := by simp [hp1]
      simpa [pts, hp1, whHi, hbeq] using hp_hi
    · have hbeq : (p + 1 == M_H) = false := by simp [hp1]
      simpa [pts, hp1, whHi, hbeq] using hp_hi
  have hwhLo_nn : (0 : ℚ) ≤ whLo := by
    have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hmin_le_max) (Nat.cast_nonneg M_H)
    have hwhMin_nn : (0 : ℚ) ≤ whMin := le_max_left _ _
    dsimp [whLo]
    positivity
  have hsub_chk := hchk p hp_lt
  unfold checkColoopLambdaInterSubcellQ at hsub_chk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub_chk
  rcases hsub_chk with ⟨hdiff_q, hsq_q⟩
  have hq_sum : ∑ i ∈ H, q i ≤ (qHSubcellUpperQ M caseA H.card wfHi whLo whHi : ℝ) :=
    sum_q_le_qHSubcellUpperQ hM hu hk₀ hHF hH hcaseA hWF_hi hwhLo_le hwhHi_ge
  have hh_sum : ∑ i ∈ H, shiftedLeverage q hq V u Sᶜ (lam : ℝ) i ≤
      (interLevUpperQ j S.card (matroidRank V H) lam wfLo wfHi W_hi whLo whHi : ℝ) :=
    sum_shiftedLeverage_le_interLevUpperQ q hq V huV S hS hWF_pos hWS_pos hV_dim hsj hHF
      hlam0 hlam1 hwfLo0 hwfHi_pos hWhi_pos hWF_lo hWF_hi hW_hi hwhLo_nn hwhLo_le hwhHi_ge
  have hdiffR : 0 ≤ (matroidRank V H : ℝ) - 2 * (H.card : ℝ) * (g : ℝ) := by
    have h1 : 2 * (H.card : ℝ) * (g : ℝ) ≤ (matroidRank V H : ℝ) := by exact_mod_cast hdiff_q
    linarith
  have hsqR : 4 * (r : ℝ) ^ 2 * (qHSubcellUpperQ M caseA H.card wfHi whLo whHi : ℝ) *
      (interLevUpperQ j S.card (matroidRank V H) lam wfLo wfHi W_hi whLo whHi : ℝ) ≤
      ((matroidRank V H : ℝ) - 2 * (H.card : ℝ) * (g : ℝ)) ^ 2 := by
    exact_mod_cast hsq_q
  exact margin_sum_le_of_sq_mul_bound (fun i _ => (hq i).le)
    (fun i _ => shiftedLeverage_nonneg q hq V u Sᶜ (lam : ℝ) i)
    (by exact_mod_cast hr0) hdiffR hq_sum hh_sum hsqR

/-- **Soundness of `checkColoopLambdaCellQ`:**
If `checkColoopLambdaCellQ M n j S.card ρmin M_H g r W_hi caseA cell = true` on a cell containing
`W_F` (`cell.wfLo ≤ W_F ≤ cell.wfHi`, with `k₀ ∈ Sᶜ ↔ caseA`, `W ≤ W_hi`, `1 ≤ S.card < j ≤ n - 2`,
`S = coloopSet V`, `dim V = j + 1`), then `lam := (cell.lam : ℝ) ∈ [0, 1]` satisfies:
1. Every coloop `i ∈ S` satisfies `r * √(q_i * h̃_i) ≤ 1/2 - g`;
2. Every `H ⊆ Sᶜ` with `ρmin ≤ matroidRank V H` satisfies
   `∑_{k ∈ H} (2g + 2r √(q_k * h̃_k)) ≤ matroidRank V H`. -/
theorem checkColoopLambdaCellQ_sound {n j ρmin M_H : ℕ}
    {M : MetricUpperQ} {q_fn : ℝ → ℝ} (hM : MetricUpperSound M q_fn)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hS1 : 1 ≤ (coloopSet V).card) (hSj : (coloopSet V).card < j) (hjn : j ≤ n - 2)
    {caseA : Bool} (hcaseA : (k₀ ∈ (coloopSet V)ᶜ) ↔ caseA = true)
    {g r W_hi : ℚ} (hg0 : 0 ≤ g) (hg2 : 2 * g ≤ 1) (hr0 : 0 ≤ r) (hWhi_pos : 0 < W_hi)
    {cell : ColoopWfCell}
    (hWF_lo : (cell.wfLo : ℝ) ≤ subsetWeight (fun i => q_fn (u i)) u (coloopSet V)ᶜ)
    (hWF_hi : subsetWeight (fun i => q_fn (u i)) u (coloopSet V)ᶜ ≤ (cell.wfHi : ℝ))
    (hW_hi : wNormSq (fun i => q_fn (u i)) u ≤ (W_hi : ℝ))
    (hchk : checkColoopLambdaCellQ M n j (coloopSet V).card ρmin M_H g r W_hi caseA cell = true) :
    let S := coloopSet V
    let q : Fin n → ℝ := fun i => q_fn (u i)
    let hq : ∀ i, 0 < q i := fun i => (hM.q_bounds (u i) (hu i).1 (hu i).2).1
    ((0 : ℝ) ≤ (cell.lam : ℝ) ∧ (cell.lam : ℝ) ≤ 1) ∧
    (∀ i ∈ S,
      (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) ≤
        1 / 2 - (g : ℝ)) ∧
    (∀ H : Finset (Fin n), H ⊆ Sᶜ → ρmin ≤ matroidRank V H →
      ∑ k ∈ H, (2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
          (matroidRank V H : ℝ)) := by
  intro S q hq
  change 1 ≤ S.card at hS1
  change S.card < j at hSj
  have hS_col : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V := fun i hi => mem_coloopSet.mp hi
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hF_ne : Sᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  have hu_pos : ∀ i, 0 < u i := fun i => (hu i).1
  have hWF_pos : 0 < subsetWeight q u Sᶜ := subsetWeight_pos hq hu_pos hF_ne
  have hWS_pos : 0 < subsetWeight q u S := subsetWeight_pos hq hu_pos hS_ne
  have hW_eq : wNormSq q u = subsetWeight q u Sᶜ + subsetWeight q u S := by
    have h := wNormSq_eq_subsetWeight_add_compl q u S; linarith
  have hW_pos : 0 < wNormSq q u := by linarith
  unfold checkColoopLambdaCellQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hwfLo0, hwf_le⟩, hwfHi_pos⟩, hlam0⟩, hlam1⟩, hlam_wf⟩,
    ⟨hcol_base, hcol_cap⟩⟩, ⟨hedge_diff, hedge_sq⟩⟩, hinter⟩
  have hlam0R : (0 : ℝ) ≤ (cell.lam : ℝ) := by exact_mod_cast hlam0
  have hlam1R : (cell.lam : ℝ) ≤ 1 := by exact_mod_cast hlam1
  -- 1. Coloop bound on `S` via Theorem 3.2(3) + Theorem 3.2(4)
  have hcoloop : ∀ i ∈ S,
      (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) ≤
        1 / 2 - (g : ℝ) := by
    intro i hi
    have hlev_i := shiftedLeverage_mem_coloop q hq V huV S hS_col hWF_pos hWS_pos (cell.lam : ℝ) hi
    set wCap : ℚ := if caseA then max 0 (min M.w_max (W_hi - cell.wfLo)) else M.w_max
    set qCap : ℚ := if caseA then M.qUp wCap else M.Q_max
    have hwi_le_wCap : coordWeight q u i ≤ (wCap : ℝ) := by
      have hwi_max : coordWeight q u i ≤ (M.w_max : ℝ) := (hM.q_bounds (u i) (hu i).1 (hu i).2).2.2
      cases caseA with
      | false => simpa [wCap] using hwi_max
      | true =>
        simp only [wCap, ↓reduceIte, Rat.cast_max, Rat.cast_zero, Rat.cast_min, Rat.cast_sub]
        refine le_max_of_le_right (le_min hwi_max ?_)
        have hwi_le_WS : coordWeight q u i ≤ subsetWeight q u S :=
          Finset.single_le_sum (fun j _ => coordWeight_nonneg hq u j) hi
        linarith
    have hqi_le_qCap : q i ≤ (qCap : ℝ) := by
      cases caseA with
      | false => simpa [qCap] using (hM.q_bounds (u i) (hu i).1 (hu i).2).2.1
      | true =>
        simp only [qCap, ↓reduceIte]
        exact hM.q_le_qUp (u i) (hu i).1 (hu i).2 wCap hwi_le_wCap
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
    have hbaseR : (r : ℝ) ^ 2 * (qCap : ℝ) ≤ (1 / 2 - (g : ℝ)) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hcol_base; push_cast at h; exact h
    have hcapR : (r : ℝ) ^ 2 * (qCap : ℝ) *
        (1 + (wCap : ℝ) * (if (cell.lam : ℝ) = 0 then -(1 / (W_hi : ℝ))
          else (cell.lam : ℝ) ^ 2 / (cell.wfLo : ℝ) - (1 - (cell.lam : ℝ)) ^ 2 / (W_hi : ℝ))) ≤
        (1 / 2 - (g : ℝ)) ^ 2 := by
      rw [← halpha_cast]
      have h := Rat.cast_le (K := ℝ).mpr hcol_cap; push_cast at h; exact h
    have hmono := coloop_leverage_mono_bound (hq i) hqi_le_qCap (coordWeight_nonneg hq u i)
      hwi_le_wCap hW_pos hW_hi hWF_pos hWF_lo hlam_wfR hbaseR hcapR
    rw [← hlev_i] at hmono
    have hsq_le : ((r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i)) ^ 2 ≤
        (1 / 2 - (g : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V u Sᶜ _ i))]
      linarith
    have hrhs_nn : 0 ≤ 1 / 2 - (g : ℝ) := by
      have hg2R : 2 * (g : ℝ) ≤ 1 := by exact_mod_cast hg2
      linarith
    have hlhs_nn : 0 ≤ (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) i) :=
      mul_nonneg (by exact_mod_cast hr0) (Real.sqrt_nonneg _)
    nlinarith
  -- 2. Edge bound on `F = Sᶜ` via Theorem 3.2(1')
  have hedge : ∑ k ∈ Sᶜ, (2 * (g : ℝ) +
      2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k)) ≤
        ((j - S.card + 1 : ℕ) : ℝ) := by
    have hF_card : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hqF_sum : ∑ i ∈ Sᶜ, q i ≤ (qSumUpperQ M caseA (n - S.card) cell.wfHi : ℝ) := by
      rw [← hF_card]
      exact sum_q_le_qSumUpperQ hM hu hk₀ hF_ne (fun h => hcaseA.mpr h) hWF_hi
    have hhF_eq := sum_shiftedLeverage_compl_eq q hq V huV S hS_col hWF_pos hWS_pos hV_dim
      hSj.le (cell.lam : ℝ)
    have hhF_le : ∑ k ∈ Sᶜ, shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k ≤
        (((j - S.card : ℕ) : ℝ) +
          (1 - (cell.lam : ℝ)) ^ 2 * ((max 0 (1 - cell.wfLo / W_hi) : ℚ) : ℝ)) := by
      rw [hhF_eq]
      have hwfLoR : (0 : ℝ) ≤ (cell.wfLo : ℝ) := by exact_mod_cast hwfLo0
      have hWhiR : (0 : ℝ) < (W_hi : ℝ) := by exact_mod_cast hWhi_pos
      have homw_le : 1 - subsetWeight q u Sᶜ / wNormSq q u ≤
          ((max 0 (1 - cell.wfLo / W_hi) : ℚ) : ℝ) := by
        rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one, Rat.cast_div]
        refine le_max_of_le_right ?_
        have hdiv : (cell.wfLo : ℝ) / (W_hi : ℝ) ≤ subsetWeight q u Sᶜ / wNormSq q u := by
          calc (cell.wfLo : ℝ) / (W_hi : ℝ) ≤ (cell.wfLo : ℝ) / wNormSq q u :=
                div_le_div_of_nonneg_left hwfLoR hW_pos hW_hi
            _ ≤ subsetWeight q u Sᶜ / wNormSq q u := div_le_div_of_nonneg_right hWF_lo hW_pos.le
        linarith
      have hmul := mul_le_mul_of_nonneg_left homw_le (sq_nonneg (1 - (cell.lam : ℝ)))
      linarith
    have hdiffR : 0 ≤ ((j - S.card + 1 : ℕ) : ℝ) - 2 * (Sᶜ.card : ℝ) * (g : ℝ) := by
      rw [hF_card]
      have h1 : 2 * ((n - S.card : ℕ) : ℝ) * (g : ℝ) ≤ ((j - S.card + 1 : ℕ) : ℝ) := by
        exact_mod_cast hedge_diff
      linarith
    have hsqR : 4 * (r : ℝ) ^ 2 * (qSumUpperQ M caseA (n - S.card) cell.wfHi : ℝ) *
        (((j - S.card : ℕ) : ℝ) +
          (1 - (cell.lam : ℝ)) ^ 2 * ((max 0 (1 - cell.wfLo / W_hi) : ℚ) : ℝ)) ≤
        (((j - S.card + 1 : ℕ) : ℝ) - 2 * (Sᶜ.card : ℝ) * (g : ℝ)) ^ 2 := by
      rw [hF_card]
      exact_mod_cast hedge_sq
    exact margin_sum_le_of_sq_mul_bound (fun i _ => (hq i).le)
      (fun i _ => shiftedLeverage_nonneg q hq V u Sᶜ (cell.lam : ℝ) i)
      (by exact_mod_cast hr0) hdiffR hqF_sum hhF_le hsqR
  -- 3. Combine edge (`ρ = j - s + 1`) and interior (`ρmin ≤ ρ ≤ j - s`) for ALL `H ⊆ Sᶜ`!
  refine ⟨⟨hlam0R, hlam1R⟩, hcoloop, ?_⟩
  intro H hHF hH_rk_ge
  have hcr := matroidRank_compl_coloops V
  have hcompl_rk : matroidRank V Sᶜ = j - S.card + 1 := by
    dsimp only [S] at *
    rw [hV_dim] at hcr
    omega
  have hH_rk_le : matroidRank V H ≤ j - S.card + 1 := hcompl_rk ▸ matroidRank_mono V hHF
  rcases eq_or_lt_of_le hH_rk_le with hH_eq | hH_lt
  · -- `matroidRank V H = j - s + 1`: immediate by monotonicity from the edge `H ⊆ Sᶜ`!
    rw [hH_eq]
    have hterm_nn : ∀ k ∈ Sᶜ, 0 ≤ 2 * (g : ℝ) +
        2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ (cell.lam : ℝ) k) := by
      intro k _
      have hgR : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg0
      have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      positivity
    exact (Finset.sum_le_sum_of_subset_of_nonneg hHF fun k hk _ => hterm_nn k hk).trans hedge
  · -- `ρmin ≤ matroidRank V H ≤ j - s`: apply T7 proper-flat bound + `checkColoopLambdaInterPairQ_sound`!
    by_cases hH_emp : H = ∅
    · simp [hH_emp]
    · have hH_ne : H.Nonempty := Finset.ne_empty_iff_nonempty.mp hH_emp
      have ht7 := subspace_proper_flat_card_le V hV_dim rfl hSj.le hHF rfl hH_lt
      have hF_card : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      set ρ := matroidRank V H
      have hρ_eq : ρmin + (ρ - ρmin) = ρ := by omega
      have hH_card_lt_kF : H.card ≤ n - S.card - 1 := by omega
      have hH_card_le_t7 : H.card ≤ n + ρ - (j + 2) := by omega
      have hdr_lt : ρ - ρmin < j - S.card + 1 - ρmin := by omega
      have hdk_lt : H.card - 1 < min (n - S.card - 1) (n + (ρmin + (ρ - ρmin)) - (j + 2)) := by
        have hpos := hH_ne.card_pos
        omega
      have hpair := hinter (ρ - ρmin) hdr_lt (H.card - 1) hdk_lt
      have hk_eq : H.card - 1 + 1 = H.card := Nat.sub_add_cancel hH_ne.card_pos
      have hcond : H.card + j + 2 ≤ n + ρ := by omega
      rw [hρ_eq, hk_eq] at hpair
      simp only [hcond, ↓reduceIte] at hpair
      exact checkColoopLambdaInterPairQ_sound hM hu hk₀ V huV S hS_col hV_dim hSj.le hF_ne hS_ne
        hcaseA hr0 hlam0 hlam1 hwfLo0 hwfHi_pos hWhi_pos hWF_lo hWF_hi hW_hi hHF hH_ne hpair

/-- **Soundness of `checkColoopLambdaRowQ`:**
A single `decide +kernel` check `checkColoopLambdaRowQ M n j s 2 M_H g r W_lo W_hi cellsA cellsB = true`
(for `s = (coloopSet V).card` with `1 ≤ s < j ≤ n - 2`) unconditionally produces the existential
`∃ λ ∈ [0, 1]` satisfying ALL hypotheses of `rpp_closure_of_coloopLambda`! -/
theorem checkColoopLambdaRowQ_sound {n j ρmin M_H : ℕ}
    {M : MetricUpperQ} {q_fn : ℝ → ℝ} (hM : MetricUpperSound M q_fn)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1)
    {g r W_lo W_hi : ℚ}
    (hW_lo : (W_lo : ℝ) ≤ wNormSq (fun i => q_fn (u i)) u)
    (hW_hi : wNormSq (fun i => q_fn (u i)) u ≤ (W_hi : ℝ))
    {cellsA cellsB : List ColoopWfCell}
    (hchk : checkColoopLambdaRowQ M n j (coloopSet V).card ρmin M_H g r W_lo W_hi cellsA cellsB = true) :
    let S := coloopSet V
    let q : Fin n → ℝ := fun i => q_fn (u i)
    let hq : ∀ i, 0 < q i := fun i => (hM.q_bounds (u i) (hu i).1 (hu i).2).1
    Real.sqrt (M.Q_max : ℝ) * (r : ℝ) ≤ 1 / 2 - (g : ℝ) ∧
    ∃ lam ∈ Set.Icc (0 : ℝ) 1,
      (S = ∅ → lam = 0) ∧
      (∀ i ∈ S,
        (r : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u Sᶜ lam i) ≤ 1 / 2 - (g : ℝ)) ∧
      (∀ H : Finset (Fin n), H ⊆ Sᶜ → ρmin ≤ matroidRank V H →
        ∑ k ∈ H, (2 * (g : ℝ) +
          2 * (r : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u Sᶜ lam k)) ≤
            (matroidRank V H : ℝ)) := by
  intro S q hq
  unfold checkColoopLambdaRowQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hS1, hSj⟩, hjn⟩, hg0⟩, hg2⟩, hr0⟩, hWhi_pos⟩, hQ_col_q⟩, hcaseA_chk⟩, hcaseB_chk⟩
  have hQ_col : Real.sqrt (M.Q_max : ℝ) * (r : ℝ) ≤ 1 / 2 - (g : ℝ) := by
    have hsq : (Real.sqrt (M.Q_max : ℝ) * (r : ℝ)) ^ 2 ≤ (1 / 2 - (g : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hM.Q_max_pos.le)]
      have hqR : (r : ℝ) ^ 2 * (M.Q_max : ℝ) ≤ (1 / 2 - (g : ℝ)) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hQ_col_q; push_cast at h; exact h
      linarith
    have hrhs_nn : 0 ≤ 1 / 2 - (g : ℝ) := by
      have hg2R : 2 * (g : ℝ) ≤ 1 := by exact_mod_cast hg2
      linarith
    have hlhs_nn : 0 ≤ Real.sqrt (M.Q_max : ℝ) * (r : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr0)
    nlinarith
  refine ⟨hQ_col, ?_⟩
  change 1 ≤ S.card at hS1
  have hS_ne_emp : S ≠ ∅ := by
    intro hemp; rw [hemp, Finset.card_empty] at hS1; omega
  have hW_eq : wNormSq q u = subsetWeight q u Sᶜ + subsetWeight q u S := by
    have h := wNormSq_eq_subsetWeight_add_compl q u S; linarith
  have hF_card : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hWS_le : subsetWeight q u S ≤ (S.card : ℝ) * (M.w_max : ℝ) := by
    calc subsetWeight q u S ≤ ∑ _i ∈ S, (M.w_max : ℝ) :=
          Finset.sum_le_sum fun i _ => (hM.q_bounds (u i) (hu i).1 (hu i).2).2.2
      _ = (S.card : ℝ) * (M.w_max : ℝ) := by simp
  have hWF_le_card : subsetWeight q u Sᶜ ≤ ((n - S.card : ℕ) : ℝ) * (M.w_max : ℝ) := by
    calc subsetWeight q u Sᶜ ≤ ∑ _i ∈ Sᶜ, (M.w_max : ℝ) :=
          Finset.sum_le_sum fun i _ => (hM.q_bounds (u i) (hu i).1 (hu i).2).2.2
      _ = (Sᶜ.card : ℝ) * (M.w_max : ℝ) := by simp
      _ = ((n - S.card : ℕ) : ℝ) * (M.w_max : ℝ) := by rw [hF_card]
  have hWF_ge_Wlo : (W_lo : ℝ) - (S.card : ℝ) * (M.w_max : ℝ) ≤ subsetWeight q u Sᶜ := by linarith
  by_cases hk₀F : k₀ ∈ Sᶜ
  · -- Case A: `k₀ ∈ Sᶜ`
    unfold checkColoopLambdaCaseQ at hcaseA_chk
    simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hcaseA_chk
    rcases hcaseA_chk with ⟨hcov, hall⟩
    have hWF_ge_wmax : (M.w_max : ℝ) ≤ subsetWeight q u Sᶜ := by
      have h1 : coordWeight q u k₀ ≤ subsetWeight q u Sᶜ :=
        Finset.single_le_sum (fun i _ => coordWeight_nonneg hq u i) hk₀F
      have h2 : coordWeight q u k₀ = (M.w_max : ℝ) := by
        unfold coordWeight; dsimp [q]; rw [hk₀]; exact hM.w_one
      linarith
    have hWF_lo_min : ((max M.w_max (W_lo - (S.card : ℚ) * M.w_max) : ℚ) : ℝ) ≤
        subsetWeight q u Sᶜ := by
      rw [Rat.cast_max, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
      exact max_le hWF_ge_wmax hWF_ge_Wlo
    have hWF_hi_max : subsetWeight q u Sᶜ ≤ ((min ((n - S.card : ℕ) * M.w_max) W_hi : ℚ) : ℝ) := by
      rw [Rat.cast_min, Rat.cast_mul, Rat.cast_natCast]
      refine le_min hWF_le_card ?_
      have hWS_nn : 0 ≤ subsetWeight q u S := subsetWeight_nonneg hq u S
      linarith
    rcases exists_cell_of_checkCellsCoverQ hcov hWF_lo_min hWF_hi_max with ⟨c, hc_mem, hc_lo, hc_hi⟩
    have hcs := checkColoopLambdaCellQ_sound hM hu hk₀ V huV hV_dim hS1 hSj hjn
      (iff_of_true hk₀F rfl) hg0 hg2 hr0 hWhi_pos hc_lo hc_hi hW_hi (hall c hc_mem)
    exact ⟨(c.lam : ℝ), hcs.1, fun h => (hS_ne_emp h).elim, hcs.2.1, hcs.2.2⟩
  · -- Case B: `k₀ ∈ S`
    unfold checkColoopLambdaCaseQ at hcaseB_chk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hcaseB_chk
    rcases hcaseB_chk with ⟨hcov, hall⟩
    have hk₀S : k₀ ∈ S := Finset.notMem_compl.mp hk₀F
    have hWS_ge_wmax : (M.w_max : ℝ) ≤ subsetWeight q u S := by
      have h1 : coordWeight q u k₀ ≤ subsetWeight q u S :=
        Finset.single_le_sum (fun i _ => coordWeight_nonneg hq u i) hk₀S
      have h2 : coordWeight q u k₀ = (M.w_max : ℝ) := by
        unfold coordWeight; dsimp [q]; rw [hk₀]; exact hM.w_one
      linarith
    have hWF_lo_min : ((max 0 (W_lo - (S.card : ℚ) * M.w_max) : ℚ) : ℝ) ≤
        subsetWeight q u Sᶜ := by
      rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
      exact max_le (subsetWeight_nonneg hq u Sᶜ) hWF_ge_Wlo
    have hWF_hi_max : subsetWeight q u Sᶜ ≤
        ((min ((n - S.card : ℕ) * M.w_max) (W_hi - M.w_max) : ℚ) : ℝ) := by
      rw [Rat.cast_min, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub]
      exact le_min hWF_le_card (by linarith)
    rcases exists_cell_of_checkCellsCoverQ hcov hWF_lo_min hWF_hi_max with ⟨c, hc_mem, hc_lo, hc_hi⟩
    have hcs := checkColoopLambdaCellQ_sound hM hu hk₀ V huV hV_dim hS1 hSj hjn
      (iff_of_false hk₀F Bool.false_ne_true) hg0 hg2 hr0 hWhi_pos hc_lo hc_hi hW_hi (hall c hc_mem)
    exact ⟨(c.lam : ℝ), hcs.1, fun h => (hS_ne_emp h).elim, hcs.2.1, hcs.2.2⟩

/-- **End-to-End Pure-Kernel Closure (`rpp_closure_of_checkColoopLambdaRowQ`):**
Connects `checkColoopLambdaRowQ` (verified by `decide +kernel` for every `1 ≤ s < j`) plus an
`s = 0` unshifted bound directly into `rpp_closure_of_coloopLambda`, handling normalized speeds
`u_k = v_k / v_{k₀}` via scale-invariance `shiftedLeverage_smul`! -/
theorem rpp_closure_of_checkColoopLambdaRowQ {n j M_H : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {M : MetricUpperQ} {q_fn : ℝ → ℝ} (hM : MetricUpperSound M q_fn)
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ
      (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    {r W_lo W_hi : ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ (r : ℝ))
    (hQ_col : Real.sqrt (M.Q_max : ℝ) * (r : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hW_lo : (W_lo : ℝ) ≤
      wNormSq (fun k => q_fn ((v k : ℝ) / (v k₀ : ℝ))) (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi :
      wNormSq (fun k => q_fn ((v k : ℝ) / (v k₀ : ℝ))) (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤
        (W_hi : ℝ))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq (fun k => q_fn ((v k : ℝ) / (v k₀ : ℝ)))
        (wProjOff (fun k => q_fn ((v k : ℝ) / (v k₀ : ℝ)))
          (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2)
    (hs0 : coloopSet V = ∅ →
      ∀ G : Finset (Fin n), 2 ≤ matroidRank V G →
        ∑ k ∈ G, (2 * (1 / ((n : ℝ) + 1)) +
          2 * (r : ℝ) * Real.sqrt (q_fn ((v k : ℝ) / (v k₀ : ℝ)) *
            leverageScore (fun i => q_fn ((v i : ℝ) / (v k₀ : ℝ)))
              (fun i => (hM.q_bounds ((v i : ℝ) / (v k₀ : ℝ))
                (div_pos (Nat.cast_pos.mpr (hv.1 i)) (Nat.cast_pos.mpr (hv.1 k₀)))
                ((div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i))).1)
              (V ⊓ wOrthogonal (fun i => q_fn ((v i : ℝ) / (v k₀ : ℝ)))
                (fun i => (v i : ℝ))) k)) ≤ (matroidRank V G : ℝ))
    (hrows : ∀ s : ℕ, 1 ≤ s → s < j →
      ∃ cellsA cellsB : List ColoopWfCell,
        checkColoopLambdaRowQ M n j s 2 M_H (1 / ((n : ℚ) + 1)) r W_lo W_hi cellsA cellsB = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧
      2 ≤ C.card ∧ C.card ≤ n - j ∧
      matroidRank V C = 1 ∧
      ¬ (Real.sqrt (M.Q_max : ℝ) * (r : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => q_fn (u k)
  have hq : ∀ k, 0 < q k := fun k => (hM.q_bounds (u k) (hu k).1 (hu k).2).1
  have hq_le : ∀ k, q k ≤ (M.Q_max : ℝ) := fun k => (hM.q_bounds (u k) (hu k).1 (hu k).2).2.1
  have hu_eq : u = (M_v⁻¹) • (fun k => (v k : ℝ)) := by
    ext k; simp [u, div_eq_inv_mul]
  have huV : u ∈ V := by rw [hu_eq]; exact V.smul_mem _ hvV
  have hv_eq : (fun k => (v k : ℝ)) = M_v • u := by
    ext k; simp [u, mul_div_cancel₀ _ hMv_pos.ne']
  have hlev_scale : ∀ (F : Finset (Fin n)) (lam : ℝ) (k : Fin n),
      shiftedLeverage q hq V (fun i => (v i : ℝ)) F lam k =
        shiftedLeverage q hq V u F lam k := by
    intro F lam k
    rw [hv_eq]
    exact shiftedLeverage_smul q hq V u F lam hMv_pos.ne' k
  refine rpp_closure_of_coloopLambda hj1 hjn hprev hv q hq hq_le B_int V hV_intSpan hV_dim hvV
    hR0 hRR hQ_col hround ?_
  intro hS_lt
  by_cases hS_emp : coloopSet V = ∅
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl, ?_, ?_⟩
    · intro i hi; rw [hS_emp] at hi; exact (Finset.notMem_empty i hi).elim
    · intro G _ hG2
      simp_rw [shiftedLeverage_zero]
      exact hs0 hS_emp G hG2
  · have hS1 : 1 ≤ (coloopSet V).card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS_emp)
    rcases hrows (coloopSet V).card hS1 hS_lt with ⟨cellsA, cellsB, hchk⟩
    have hrow := checkColoopLambdaRowQ_sound hM hu hk₀ V huV hV_dim hW_lo hW_hi hchk
    rcases hrow.2 with ⟨lam, hlam_mem, hS0, hS_bud, hRpp⟩
    have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
    refine ⟨lam, hlam_mem, hS0, ?_, ?_⟩
    · intro i hi
      rw [hlev_scale]
      simpa [hg_cast] using hS_bud i hi
    · intro G hG_sub hG2
      simpa [hg_cast, hlev_scale] using hRpp G hG_sub hG2

/-! ### Pure-Kernel `decide +kernel` Smoke Tests (`Mix(.60, 1/3)` & `Mix(.50, 1/4)`) -/

/-- Simple rational constant-envelope `MetricUpperQ` (for fast kernel smoke tests; Wave D3
plugs in `CubeSharpCore.qCubeOfWUpQ` for `Mix(.60, 1/3)` and `QuarticSharpCore` for
`Mix(.50, 1/4)`). -/
def smokeCubeMetricQ : MetricUpperQ where
  Q_max := 5 / 3
  w_max := 3 / 5
  qUp _ := 5 / 3

def smokeQuarticMetricQ : MetricUpperQ where
  Q_max := 2
  w_max := 1 / 2
  qUp _ := 2

/-- Kernel `decide +kernel` smoke test: nontrivial `λ_m = 3/4` coloop cell on `Mix(.60, 1/3)`
(`n = 17, j = 6, s = 5`, binding edge `j - s = 1`, `W_hi = 3/2`, `r = 1/15`, which FAILS at
unshifted `λ = 0` because `4 * (1/15)² * 20 * (1 + 3/5) = 128/225 > 4/9`, yet PASSES at
`λ = 3/4`!). -/
theorem smoke_checkColoopLambdaCellQ_cube :
    checkColoopLambdaCellQ smokeCubeMetricQ 17 6 5 2 4 (1 / 18) (1 / 15) (3 / 2) true
      ⟨3 / 5, 1, 3 / 4⟩ = true := by
  decide +kernel

/-- Kernel `decide +kernel` witness that the EXACT same `Mix(.60, 1/3)` cell FAILS at
unshifted `λ = 0`, demonstrating strict improvement from `Coloop λ-Shift` in the Lean kernel. -/
theorem smoke_checkColoopLambdaCellQ_cube_unshifted_fails :
    checkColoopLambdaCellQ smokeCubeMetricQ 17 6 5 2 4 (1 / 18) (1 / 15) (3 / 2) true
      ⟨3 / 5, 1, 0⟩ = false := by
  decide +kernel

/-- Kernel `decide +kernel` smoke test: nontrivial `λ_m = 3/4` coloop cell on `Mix(.50, 1/4)`
(`n = 17, j = 6, s = 5`, binding edge `j - s = 1`, `W_hi = 3/2`, `r = 1/16`, strictly beating
unshifted `λ = 0`!). -/
theorem smoke_checkColoopLambdaCellQ_quartic :
    checkColoopLambdaCellQ smokeQuarticMetricQ 17 6 5 2 4 (1 / 18) (1 / 16) (3 / 2) true
      ⟨1 / 2, 1, 3 / 4⟩ = true := by
  decide +kernel

/-- Kernel `decide +kernel` smoke test for a complete two-case `checkColoopLambdaRowQ` row
on `Mix(.50, 1/4)` (`n = 17, j = 6, s = 5`, `W ∈ [1, 3/2]`, `r = 1/22`, with `λ = 0` at `wfLo = 0`
and `λ = 1/2` / `λ = 3/4` on positive `W_F` cells!). -/
theorem smoke_checkColoopLambdaRowQ_quartic :
    checkColoopLambdaRowQ smokeQuarticMetricQ 17 6 5 2 4 (1 / 18) (1 / 22) 1 (3 / 2)
      [⟨1 / 2, 1, 1 / 2⟩, ⟨1, 3 / 2, 3 / 4⟩]
      [⟨0, 1 / 4, 0⟩, ⟨1 / 4, 1, 1 / 2⟩] = true := by
  decide +kernel

end RationalCellChecker

end LonelyRunner.ColoopLambdaShift
