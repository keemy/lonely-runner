module

public import Mathlib
public import LonelyRunner.Sieve.WeightedRounding
public import LonelyRunner.Sieve.StagedClosure

@[expose] public section

/-!
# Weighted Torus Points (`W+`, `L3+`), `Lemma R++`, `PB → PD` Closure, and T7 Flat Bounds

Adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`
(Zenodo `10.5281/zenodo.24662550`), specifically porting and integrating:

* `lean/LRC17/LonelyRunner/TorusPoints.lean` (**Lemma W+** & **Lemma L3+**):
  weighted shortest affine-lattice projection `wProj`, rational existence & torus compactness
  (`exists_minimal_proj_of_rational`, `hasTorusMargins_of_positive_weights`,
  `hasTorusMargins_of_tendsto`, `hasTorusMargins_of_closure`), submodular linear matroid rank
  `matroidRank` and Edmonds' base-polytope domination (`exists_base_polytope_superset`,
  `base_polytope_mem_convexHull_bases`, `indep_polytope_le_convex_bases`,
  `hasTorusMargins_of_matroid_base`), and parallel-class contraction `contractSubspace` /
  `lemma_L3_plus` / `theorem_G_T3w_of_L3_plus`.
* `lean/LRC17/LonelyRunner/RppBound.lean` (**Lemma R++**, **Two-Stage `PB → PD`**, & **T7**):
  orthogonal projection trace subtraction (`rankOneProj`, `projDiff`, `leverageScore_projOff_eq`,
  `sum_leverageScore_projOff_subset_le`), strict concavity of `q(w) = 1 + 2u - u²` in `w = u²/q(u)`
  (`rppQOfW_strictConcaveOn`, Jensen & Cauchy–Schwarz bounds, rational certificates `phiUpQ` /
  `rppRadQ` / `withinRppQ`), non-circular two-stage `PB → PD` bootstrap closure
  (`staged_pb_pd_closure`, `staged_pb_pd_contradiction`, `lrc_of_staged_pb_pd`,
  `staged_cells_pb_pd_closure`), and coloop-free matroid proper-flat bounds (`FinMatroidRank`,
  `FinMatroidRank.contract`, `FinMatroidRank.ColoopFree`, `proper_flat_card_le`,
  `proper_flat_card_le_t7`, `subspaceMatroid`, `subspace_proper_flat_card_le`).
* Wave-3-ready bridges connecting `LonelyRunner.WeightedRounding` (`Budget.AllOK`,
  `theorem_G_T1_tSum_gt_of_gs`, `margin_with_coloops_sum_le`), `LonelyRunner.Staged`
  (`SectionBoundHolds`, `flagFdelta`, `staged_cells_log_prod_lt`), and
  `LonelyRunner.LonelyRunnerPosInt`.

All proofs use standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`
and zero `native_decide`.
-/

namespace LonelyRunner.TorusRpp

open scoped RealInnerProductSpace BigOperators

/-! ## §1  Counterexample Primitivity & `LRC` / `LonelyRunnerPosInt` Bridges -/

section CounterexampleBridges

open WeightedRounding

/-- Any counterexample divided by the GCD of its coordinates is a primitive counterexample. -/
theorem exists_primitive_counterexample {K : ℕ} (v : Fin K → ℕ) (hv : IsCounterexample v) :
    ∃ v' : Fin K → ℕ, IsCounterexample v' ∧ IsPrimitive v' := by
  let g : ℕ := speedGcd v
  have hgdvd : ∀ i, g ∣ v i := fun i => speedGcd_dvd v i
  have hg0 : g ≠ 0 := by
    intro h0
    apply hv.2
    refine ⟨1, one_pos, fun i => ?_⟩
    have h := hgdvd i
    rw [h0] at h
    exact absurd (Nat.eq_zero_of_zero_dvd h) (hv.1 i).ne'
  have hgpos : 0 < g := Nat.pos_of_ne_zero hg0
  let v' : Fin K → ℕ := fun i => v i / g
  have hmul : v = fun i => g * v' i := funext fun i => (Nat.mul_div_cancel' (hgdvd i)).symm
  refine ⟨v', ⟨fun i => Nat.div_pos (Nat.le_of_dvd (hv.1 i) (hgdvd i)) hgpos, ?_⟩, ?_⟩
  · intro hLR
    apply hv.2
    rw [hmul]
    exact (hasLR_mul_iff hgpos).mpr hLR
  · intro d hd
    have hdiv : d * g ∣ speedGcd v := by
      apply Finset.dvd_gcd
      intro i _
      have h1 : d * g ∣ (v i / g) * g := Nat.mul_dvd_mul (hd i) (dvd_refl g)
      rwa [Nat.div_mul_cancel (hgdvd i)] at h1
    change d * g ∣ g at hdiv
    have h1 : d * g ≤ 1 * g := by
      rw [one_mul]
      exact Nat.le_of_dvd hgpos hdiv
    have h2 : d ≤ 1 := Nat.le_of_mul_le_mul_right h1 hgpos
    have h3 : d ≠ 0 := by
      intro hd0
      rw [hd0, zero_mul] at hdiv
      exact hg0 (Nat.eq_zero_of_zero_dvd hdiv)
    omega

/-- If there is no primitive counterexample of length `K`, then `WeightedRounding.LRC K` holds. -/
theorem lrc_of_no_primitive_counterexample (K : ℕ)
    (h : ∀ v : Fin K → ℕ, IsCounterexample v → ¬ IsPrimitive v) : LRC K := by
  intro s hs hpos
  by_contra hcon
  have hmem : ∀ i, s.orderEmbOfFin hs i ∈ s := fun i => Finset.orderEmbOfFin_mem s hs i
  let w : Fin K → ℕ := fun i => s.orderEmbOfFin hs i
  have hw_cex : IsCounterexample w := by
    refine ⟨fun i => hpos _ (hmem i), fun hLR => hcon ?_⟩
    obtain ⟨t, ht⟩ := (hasLR_iff_exists_dist1 w).mp hLR
    refine ⟨t, fun a ha => ?_⟩
    have hrange : a ∈ Set.range (s.orderEmbOfFin hs) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ha
    obtain ⟨i, rfl⟩ := hrange
    exact ht i
  obtain ⟨v', hv', hprim⟩ := exists_primitive_counterexample w hw_cex
  exact h v' hv' hprim

/-- Direct equivalence between `WeightedRounding.LRC m` and `LonelyRunner.LonelyRunnerPosInt m (1/(m+1))`. -/
theorem lrc_iff_lonelyRunnerPosInt (m : ℕ) :
    LRC m ↔ LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) := by
  constructor
  · intro hLRC v hinj hpos
    classical
    let s : Finset ℕ := Finset.univ.image v
    have hs : s.card = m := by
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
    have hs_pos : ∀ a ∈ s, 0 < a := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact hpos i
    rcases hLRC s hs hs_pos with ⟨t, ht⟩
    exact hasLR_of_exists_dist1 ⟨t, fun i => ht (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩
  · intro H s hs hpos
    let w : Fin m → ℕ := fun i => s.orderEmbOfFin hs i
    have hw_inj : Function.Injective w := (s.orderEmbOfFin hs).injective
    have hw_pos : ∀ i, 0 < w i := fun i => hpos _ (Finset.orderEmbOfFin_mem s hs i)
    rcases H w hw_inj hw_pos with ⟨t, _, ht⟩
    refine ⟨t, fun a ha => ?_⟩
    have hrange : a ∈ Set.range (s.orderEmbOfFin hs) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ha
    obtain ⟨i, rfl⟩ := hrange
    rw [dist1_eq_distToInt, mul_comm]
    exact ht i

theorem lonelyRunnerPosInt_of_lrc {m : ℕ} (h : LRC m) :
    LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)) :=
  (lrc_iff_lonelyRunnerPosInt m).mp h

theorem lrc_of_lonelyRunnerPosInt {m : ℕ}
    (h : LonelyRunnerPosInt m ((1 : ℝ) / (m + 1))) : LRC m :=
  (lrc_iff_lonelyRunnerPosInt m).mpr h

end CounterexampleBridges

/-! ## §2  Weighted Torus Points (`TorusPoints.lean` — Lemma W+ & Edmonds Base Polytope) -/

section TorusPoints

open WeightedRounding

section ShortestProjection

variable {n : ℕ}

/-- Diagonal scaling linear map `(x_i) ↦ (a_i * x_i)`. -/
def diagLinearMap (a : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := a i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

@[simp]
theorem diagLinearMap_apply (a x : Fin n → ℝ) (i : Fin n) :
    diagLinearMap a x i = a i * x i := rfl

/-- The `wInner a`-orthogonal complement of a subspace `W`: `{x | ∀ w ∈ W, wInner a x w = 0}`. -/
def wOrthogonalSubmodule (a : Fin n → ℝ) (W : Submodule ℝ (Fin n → ℝ)) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ w ∈ W, wInner a x w = 0}
  zero_mem' w _ := by
    show wInner a 0 w = 0
    unfold wInner
    simp
  add_mem' {x y} hx hy w hw := by
    show wInner a (x + y) w = 0
    rw [wInner_comm, wInner_add_right, wInner_comm a w x, wInner_comm a w y, hx w hw, hy w hw,
      add_zero]
  smul_mem' c {x} hx w hw := by
    show wInner a (c • x) w = 0
    rw [wInner_smul_left, hx w hw, mul_zero]

@[simp]
theorem mem_wOrthogonalSubmodule {a : Fin n → ℝ} {W : Submodule ℝ (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ wOrthogonalSubmodule a W ↔ ∀ w ∈ W, wInner a x w = 0 := Iff.rfl

/-- If `W = U.map (diagLinearMap a)`, then `x ∈ wOrthogonalSubmodule a W` iff `x` is
Euclidean-orthogonal to `U` (`∀ u ∈ U, ∑ i, x i * u i = 0`). -/
theorem mem_wOrthogonalSubmodule_map_diag {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (U : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    x ∈ wOrthogonalSubmodule a (U.map (diagLinearMap a)) ↔
      ∀ u ∈ U, ∑ i : Fin n, x i * u i = 0 := by
  simp only [mem_wOrthogonalSubmodule, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  have hsum : wInner a x (diagLinearMap a u) = ∑ i : Fin n, x i * u i := by
    unfold wInner
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [diagLinearMap_apply]
    have hne : a i ≠ 0 := (ha i).ne'
    field_simp [hne]
  rw [hsum]

/-- The `wInner a`-orthogonal projection onto a subspace `W : Submodule ℝ (Fin n → ℝ)`, defined by
conjugating `Submodule.starProjection` on `weightedSubspace a ha W` via `weightEquiv a ha`. -/
noncomputable def wProj (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := (weightEquiv a ha).symm ((weightedSubspace a ha W).starProjection (weightEquiv a ha x))
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

theorem weightEquiv_wProj (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    weightEquiv a ha (wProj a ha W x) =
      (weightedSubspace a ha W).starProjection (weightEquiv a ha x) :=
  (weightEquiv a ha).apply_symm_apply _

theorem wProj_mem (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    wProj a ha W x ∈ W := by
  have hmem := Submodule.starProjection_apply_mem (weightedSubspace a ha W) (weightEquiv a ha x)
  rcases (Submodule.mem_map.mp hmem) with ⟨w, hw, hw_eq⟩
  have hw_eq' : weightEquiv a ha w =
      (weightedSubspace a ha W).starProjection (weightEquiv a ha x) := hw_eq
  show (weightEquiv a ha).symm ((weightedSubspace a ha W).starProjection (weightEquiv a ha x)) ∈ W
  rw [← hw_eq', (weightEquiv a ha).symm_apply_apply]
  exact hw

theorem sub_wProj_mem_wOrthogonalSubmodule (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    x - wProj a ha W x ∈ wOrthogonalSubmodule a W := by
  intro w hw
  rw [wInner_comm, wInner_eq_inner a ha, map_sub, weightEquiv_wProj]
  have hwK : weightEquiv a ha w ∈ weightedSubspace a ha W := Submodule.mem_map_of_mem hw
  have horth := Submodule.sub_starProjection_mem_orthogonal
    (K := weightedSubspace a ha W) (weightEquiv a ha x)
  exact (Submodule.mem_orthogonal (weightedSubspace a ha W) _).mp horth _ hwK

theorem wInner_wProj_right_of_mem (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) {δ : Fin n → ℝ} (hδ : δ ∈ W) (x : Fin n → ℝ) :
    wInner a δ (wProj a ha W x) = wInner a δ x := by
  have h := sub_wProj_mem_wOrthogonalSubmodule a ha W x δ hδ
  rw [wInner_sub_left] at h
  linarith [wInner_comm a x δ, wInner_comm a (wProj a ha W x) δ]

/-- Weighted inner product with standard basis vector `Pi.single i 1`. -/
theorem wInner_single_one_right (a δ : Fin n → ℝ) (i : Fin n) :
    wInner a δ (Pi.single i 1) = δ i / a i := by
  unfold wInner
  rw [Fintype.sum_eq_single i]
  · simp
  · intro k hk
    simp [Pi.single_eq_of_ne hk]

/-- Image of `Pi.single i 1` under `weightEquiv a ha`. -/
private theorem weightEquiv_single_one (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (i : Fin n) :
    weightEquiv a ha (Pi.single i 1) =
      (Real.sqrt (a i))⁻¹ • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp [EuclideanSpace.single, div_eq_inv_mul]
  · simp [EuclideanSpace.single, hk]

/-- Weighted squared norm of the projected standard basis vector `wProj a ha W (Pi.single i 1)`
equals `leverageScore a ha W i / a i`. -/
theorem wNormSq_wProj_single_one (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) (i : Fin n) :
    wNormSq a (wProj a ha W (Pi.single i 1)) = leverageScore a ha W i / a i := by
  rw [wNormSq_eq_norm_sq a ha, weightEquiv_wProj, weightEquiv_single_one, map_smul, norm_smul,
    mul_pow, leverageScore_eq_norm_sq]
  have hsq_pos : 0 < Real.sqrt (a i) := Real.sqrt_pos.mpr (ha i)
  have hnorm_inv : ‖(Real.sqrt (a i))⁻¹‖ ^ 2 = (a i)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq_pos), inv_pow,
      Real.sq_sqrt (ha i).le]
  rw [hnorm_inv, inv_mul_eq_div]

theorem wNormSq_add (a x y : Fin n → ℝ) :
    wNormSq a (x + y) = wNormSq a x + 2 * wInner a x y + wNormSq a y := by
  unfold wNormSq
  rw [wInner_add_right, wInner_comm a (x + y) x, wInner_add_right,
    wInner_comm a (x + y) y, wInner_add_right, wInner_comm a y x]
  ring

theorem wNormSq_sub (a x y : Fin n → ℝ) :
    wNormSq a (x - y) = wNormSq a x - 2 * wInner a x y + wNormSq a y := by
  unfold wNormSq
  rw [wInner_sub_left, wInner_comm a x (x - y), wInner_sub_left,
    wInner_comm a y (x - y), wInner_sub_left, wInner_comm a y x]
  ring

/-- **Key shortest-vector coordinate bound (`abs_coord_le_half_leverage_of_minimal`,
Z15 Lemma A.2 Step 1):**
If `δ` lies in the projected affine lattice `Set.range (fun z : Fin n → ℤ => wProj a ha W (b + z))`
and minimizes `wNormSq a` over that set, then `|δ i| ≤ leverageScore a ha W i / 2` for all `i`. -/
theorem abs_coord_le_half_leverage_of_minimal (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) (b : Fin n → ℝ) {δ : Fin n → ℝ}
    (hδ_mem : δ ∈ Set.range (fun z : Fin n → ℤ => wProj a ha W (b + fun k => (z k : ℝ))))
    (hδ_min : ∀ z : Fin n → ℤ,
      wNormSq a δ ≤ wNormSq a (wProj a ha W (b + fun k => (z k : ℝ))))
    (i : Fin n) :
    |δ i| ≤ leverageScore a ha W i / 2 := by
  rcases hδ_mem with ⟨z₀, hz₀⟩
  dsimp only at hz₀
  have hδW : δ ∈ W := hz₀ ▸ wProj_mem a ha W _
  set lam : Fin n → ℝ := wProj a ha W (Pi.single i 1)
  let eZ : Fin n → ℤ := Pi.single i 1
  have hcast_add :
      (b + fun k => (((z₀ + eZ) k : ℤ) : ℝ)) =
        (b + fun k => (z₀ k : ℝ)) + Pi.single i (1 : ℝ) := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [eZ, add_assoc]
    · simp [eZ, Pi.single_eq_of_ne hk]
  have hcast_sub :
      (b + fun k => (((z₀ - eZ) k : ℤ) : ℝ)) =
        (b + fun k => (z₀ k : ℝ)) - Pi.single i (1 : ℝ) := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [eZ, sub_eq_add_neg, add_assoc]
    · simp [eZ, Pi.single_eq_of_ne hk]
  have hplus : wNormSq a δ ≤ wNormSq a (δ + lam) := by
    have h := hδ_min (z₀ + eZ)
    rw [hcast_add, map_add, hz₀] at h
    exact h
  have hminus : wNormSq a δ ≤ wNormSq a (δ - lam) := by
    have h := hδ_min (z₀ - eZ)
    rw [hcast_sub, map_sub, hz₀] at h
    exact h
  rw [wNormSq_add] at hplus
  rw [wNormSq_sub] at hminus
  have habs_half : |wInner a δ lam| ≤ wNormSq a lam / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_inner : 2 * |wInner a δ lam| ≤ wNormSq a lam := by linarith
  have hinner_eq : wInner a δ lam = δ i / a i := by
    change wInner a δ (wProj a ha W (Pi.single i 1)) = δ i / a i
    rw [wInner_wProj_right_of_mem a ha W hδW, wInner_single_one_right]
  have hnorm_eq : wNormSq a lam = leverageScore a ha W i / a i :=
    wNormSq_wProj_single_one a ha W i
  rw [hinner_eq, hnorm_eq, abs_div, abs_of_pos (ha i)] at habs_inner
  have hmul : 2 * |δ i| ≤ leverageScore a ha W i := by
    have hpos : 0 < a i := ha i
    have h1 : (2 * |δ i|) / a i ≤ leverageScore a ha W i / a i := by
      simpa [mul_div_assoc] using habs_inner
    exact (div_le_div_iff_of_pos_right hpos).mp h1
  linarith

/-- Elementary torus distance bound on `[m, 1 - m]`: if `0 ≤ m`, `m ≤ x`, and `x ≤ 1 - m`,
then `m ≤ dist1 x`. -/
theorem le_dist1_of_Icc {m x : ℝ} (hm : 0 ≤ m) (hlo : m ≤ x) (hhi : x ≤ 1 - m) :
    m ≤ dist1 x := by
  unfold dist1
  set z : ℤ := round x
  by_cases hz : z ≤ 0
  · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hz1 : 1 ≤ z := by omega
    have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- **Z15 Lemma A.2, Step 1 (`torus_margin_of_shortest_proj`):**
Given a shortest vector `δ = wProj a ha W (b + z₀)` for `b = 1/2 - x₀`, the point `s = 1/2 - δ`
lies in `x₀ + wOrthogonalSubmodule a W + ℤⁿ` and satisfies
`(1 - leverageScore a ha W i) / 2 ≤ dist1 (s i)` for every `i`. -/
theorem torus_margin_of_shortest_proj (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) (x₀ : Fin n → ℝ) {δ : Fin n → ℝ}
    (hδ_mem : δ ∈ Set.range (fun z : Fin n → ℤ =>
      wProj a ha W (((fun _ => (1 / 2 : ℝ)) - x₀) + fun k => (z k : ℝ))))
    (hδ_min : ∀ z : Fin n → ℤ,
      wNormSq a δ ≤
        wNormSq a (wProj a ha W (((fun _ => (1 / 2 : ℝ)) - x₀) + fun k => (z k : ℝ)))) :
    let s : Fin n → ℝ := (fun _ => (1 / 2 : ℝ)) - δ
    (∃ v ∈ wOrthogonalSubmodule a W, ∃ z : Fin n → ℤ,
      s = x₀ + v + fun i => (z i : ℝ)) ∧
    (∀ i : Fin n, (1 - leverageScore a ha W i) / 2 ≤ dist1 (s i)) := by
  intro s
  set b : Fin n → ℝ := (fun _ => (1 / 2 : ℝ)) - x₀
  have hcoord := abs_coord_le_half_leverage_of_minimal a ha W b hδ_mem hδ_min
  rcases hδ_mem with ⟨z₀, hz₀⟩
  refine ⟨?_, ?_⟩
  · refine ⟨(b + fun k => (z₀ k : ℝ)) - δ, ?_, -z₀, ?_⟩
    · rw [← hz₀]
      exact sub_wProj_mem_wOrthogonalSubmodule a ha W _
    · ext i
      simp only [s, b, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Int.cast_neg]
      ring
  · intro i
    have habs := abs_le.mp (hcoord i)
    have hp_le_one : leverageScore a ha W i ≤ 1 := leverageScore_le_one a ha W i
    have hm : 0 ≤ (1 - leverageScore a ha W i) / 2 := by linarith
    have hsi : s i = 1 / 2 - δ i := rfl
    apply le_dist1_of_Icc hm
    · linarith [habs.2, hsi]
    · linarith [habs.1, hsi]

/-- **Z15 Lemma A.2, Step 1 specialized to `W = U.map (diagLinearMap a)` and `U^⊥ ≤ V`
(`torus_point_of_shortest_proj`):**
Produces `s ∈ x₀ + V + ℤⁿ` with `(1 - leverageScore a ha W i) / 2 ≤ dist1 (s i)` for all `i`. -/
theorem torus_point_of_shortest_proj (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (U V : Submodule ℝ (Fin n → ℝ))
    (hUV : ∀ x : Fin n → ℝ, (∀ u ∈ U, ∑ i : Fin n, x i * u i = 0) → x ∈ V)
    (x₀ : Fin n → ℝ) {δ : Fin n → ℝ}
    (hδ_mem : δ ∈ Set.range (fun z : Fin n → ℤ =>
      wProj a ha (U.map (diagLinearMap a))
        (((fun _ => (1 / 2 : ℝ)) - x₀) + fun k => (z k : ℝ))))
    (hδ_min : ∀ z : Fin n → ℤ,
      wNormSq a δ ≤
        wNormSq a (wProj a ha (U.map (diagLinearMap a))
          (((fun _ => (1 / 2 : ℝ)) - x₀) + fun k => (z k : ℝ)))) :
    let s : Fin n → ℝ := (fun _ => (1 / 2 : ℝ)) - δ
    (∃ v ∈ V, ∃ z : Fin n → ℤ, s = x₀ + v + fun i => (z i : ℝ)) ∧
    (∀ i : Fin n,
      (1 - leverageScore a ha (U.map (diagLinearMap a)) i) / 2 ≤ dist1 (s i)) := by
  intro s
  have hmain := torus_margin_of_shortest_proj a ha (U.map (diagLinearMap a)) x₀ hδ_mem hδ_min
  rcases hmain with ⟨⟨v, hv_orth, z, hs_eq⟩, hdist⟩
  have hvV : v ∈ V :=
    hUV v ((mem_wOrthogonalSubmodule_map_diag ha U v).mp hv_orth)
  exact ⟨⟨v, hvV, z, hs_eq⟩, hdist⟩

end ShortestProjection

section RationalExistence

variable {n r : ℕ}

/-- Linear evaluation map `(x_i) ↦ (∑_i x_i H_{j,i})_{j : Fin r}` for an integer matrix `H`. -/
def intMatrixEval (H : Fin r → Fin n → ℤ) : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun x j := ∑ i : Fin n, x i * (H j i : ℝ)
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

@[simp]
theorem intMatrixEval_apply (H : Fin r → Fin n → ℤ) (x : Fin n → ℝ) (j : Fin r) :
    intMatrixEval H x j = ∑ i : Fin n, x i * (H j i : ℝ) := rfl

/-- The `ℝ`-row-span of an integer matrix `H : Fin r → Fin n → ℤ`. -/
noncomputable def intRowSpan (H : Fin r → Fin n → ℤ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range (fun j : Fin r => fun i : Fin n => (H j i : ℝ)))

/-- Kernel equivalence: for `U = intRowSpan H` and `W = U.map (diagLinearMap a)`,
`wProj a ha W x = 0 ↔ intMatrixEval H x = 0`. -/
theorem ker_wProj_eq_ker_intMatrixEval (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (H : Fin r → Fin n → ℤ) :
    LinearMap.ker (wProj a ha ((intRowSpan H).map (diagLinearMap a))) =
      LinearMap.ker (intMatrixEval H) := by
  set U := intRowSpan H
  set W := U.map (diagLinearMap a)
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx0
    ext j
    have hjU : (fun i : Fin n => (H j i : ℝ)) ∈ U :=
      Submodule.subset_span ⟨j, rfl⟩
    have hjW : diagLinearMap a (fun i : Fin n => (H j i : ℝ)) ∈ W :=
      Submodule.mem_map_of_mem hjU
    have horth := sub_wProj_mem_wOrthogonalSubmodule a ha W x _ hjW
    rw [hx0, sub_zero] at horth
    have hcalc :
        wInner a x (diagLinearMap a (fun i : Fin n => (H j i : ℝ))) = intMatrixEval H x j := by
      unfold wInner intMatrixEval
      simp only [LinearMap.coe_mk, AddHom.coe_mk, diagLinearMap_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : a i ≠ 0 := (ha i).ne'
      field_simp [hne]
    rw [hcalc] at horth
    exact horth
  · intro hx0
    have hW_orth : W ≤ wOrthogonal a x := by
      unfold W U intRowSpan
      rw [Submodule.map_span, Submodule.span_le]
      rintro w ⟨y, ⟨j, rfl⟩, rfl⟩
      show wInner a x (diagLinearMap a (fun i : Fin n => (H j i : ℝ))) = 0
      have hj0 : intMatrixEval H x j = 0 := congrFun hx0 j
      rw [← hj0]
      unfold wInner intMatrixEval
      simp only [LinearMap.coe_mk, AddHom.coe_mk, diagLinearMap_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : a i ≠ 0 := (ha i).ne'
      field_simp [hne]
    set p := wProj a ha W x
    have hpW : p ∈ W := wProj_mem a ha W x
    have hxp : wInner a x p = 0 := hW_orth hpW
    have hperp : wInner a (x - p) p = 0 :=
      sub_wProj_mem_wOrthogonalSubmodule a ha W x p hpW
    have hnorm0 : wNormSq a p = 0 := by
      unfold wNormSq
      rw [wInner_sub_left] at hperp
      linarith
    exact (wNormSq_eq_zero_iff ha).mp hnorm0

/-- **Existence of Shortest Vector for Rational Subspaces (`exists_minimal_proj_of_rational`):**
If `U = intRowSpan H` for integer vectors `H : Fin r → (Fin n → ℤ)` and
`W = U.map (diagLinearMap a)` (`a > 0`), then for every `b : Fin n → ℝ`, the affine lattice image
`Set.range (fun z : Fin n → ℤ => wProj a ha W (b + z))` attains its minimum under `wNormSq a`. -/
theorem exists_minimal_proj_of_rational (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (H : Fin r → Fin n → ℤ) (b : Fin n → ℝ) :
    let U := Submodule.span ℝ (Set.range (fun j : Fin r => fun i : Fin n => (H j i : ℝ)))
    let W := U.map (diagLinearMap a)
    let S := Set.range (fun z : Fin n → ℤ => wProj a ha W (b + fun i => (z i : ℝ)))
    ∃ δ ∈ S, ∀ y ∈ S, wNormSq a δ ≤ wNormSq a y := by
  intro U W S
  let f : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (weightEquiv a ha).toLinearMap.comp (wProj a ha W)
  have hker_eq : LinearMap.ker f = LinearMap.ker (intMatrixEval H) := by
    have h1 : LinearMap.ker f = LinearMap.ker (wProj a ha W) := by
      ext x
      simp [f]
    rw [h1]
    exact ker_wProj_eq_ker_intMatrixEval a ha H
  have hker_le : LinearMap.ker f ≤ LinearMap.ker (intMatrixEval H) := hker_eq.le
  let g : LinearMap.range f →ₗ[ℝ] (Fin r → ℝ) :=
    (Submodule.liftQ (LinearMap.ker f) (intMatrixEval H) hker_le).comp
      (LinearMap.quotKerEquivRange f).symm.toLinearMap
  have hg_apply : ∀ y : Fin n → ℝ, g (f.rangeRestrict y) = intMatrixEval H y := by
    intro y
    have hsymm :
        (LinearMap.quotKerEquivRange f).symm (f.rangeRestrict y) = Submodule.Quotient.mk y :=
      (LinearMap.quotKerEquivRange f).symm_apply_apply (Submodule.Quotient.mk y)
    simp [g, hsymm]
  let gCLM : LinearMap.range f →L[ℝ] (Fin r → ℝ) := g.toContinuousLinearMap
  set C : ℝ := ‖gCLM‖
  have hC0 : 0 ≤ C := norm_nonneg gCLM
  have hbound : ∀ y : Fin n → ℝ, ‖intMatrixEval H y‖ ≤ C * ‖f y‖ := by
    intro y
    have h := gCLM.le_opNorm (f.rangeRestrict y)
    have hg_eq : gCLM (f.rangeRestrict y) = intMatrixEval H y := hg_apply y
    have hnorm_sub : ‖f.rangeRestrict y‖ = ‖f y‖ := rfl
    rw [hg_eq, hnorm_sub] at h
    exact h
  have hf_norm_sq : ∀ y : Fin n → ℝ, wNormSq a (wProj a ha W y) = ‖f y‖ ^ 2 :=
    fun y => wNormSq_eq_norm_sq a ha (wProj a ha W y)
  let mInt : (Fin n → ℤ) → (Fin r → ℤ) := fun z j => ∑ i : Fin n, z i * H j i
  have hm_eval : ∀ (z : Fin n → ℤ) (j : Fin r),
      intMatrixEval H (b + fun i => (z i : ℝ)) j = intMatrixEval H b j + (mInt z j : ℝ) := by
    intro z j
    rw [map_add, Pi.add_apply]
    congr 1
    simp [mInt, intMatrixEval]
  have hm_eq_wProj : ∀ z₁ z₂ : Fin n → ℤ, mInt z₁ = mInt z₂ →
      wProj a ha W (b + fun i => (z₁ i : ℝ)) = wProj a ha W (b + fun i => (z₂ i : ℝ)) := by
    intro z₁ z₂ hm
    have hdiff_ker :
        ((b + fun i => (z₁ i : ℝ)) - (b + fun i => (z₂ i : ℝ))) ∈
          LinearMap.ker (intMatrixEval H) := by
      rw [LinearMap.mem_ker]
      ext j
      rw [map_sub, Pi.sub_apply, hm_eval z₁ j, hm_eval z₂ j, hm, Pi.zero_apply]
      ring
    rw [← ker_wProj_eq_ker_intMatrixEval a ha H, LinearMap.mem_ker, map_sub, sub_eq_zero]
      at hdiff_ker
    exact hdiff_ker
  set R₀ : ℝ := ‖f b‖
  set B : ℝ := ‖intMatrixEval H b‖ + C * R₀
  set M : ℕ := Nat.ceil B
  let box : Finset (Fin r → ℤ) :=
    Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(M : ℤ)) (M : ℤ))
  classical
  let valid : Finset (Fin r → ℤ) := box.filter (fun u => ∃ z : Fin n → ℤ, mInt z = u)
  have h0_mem_valid : (0 : Fin r → ℤ) ∈ valid := by
    rw [Finset.mem_filter]
    refine ⟨?_, ⟨0, by ext j; simp [mInt]⟩⟩
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    simp only [Pi.zero_apply]
    exact ⟨by omega, by omega⟩
  let zRep : (Fin r → ℤ) → (Fin n → ℤ) := fun u =>
    if h : ∃ z : Fin n → ℤ, mInt z = u then Classical.choose h else 0
  have hzRep : ∀ u : Fin r → ℤ, (∃ z : Fin n → ℤ, mInt z = u) → mInt (zRep u) = u := by
    intro u h
    simp only [zRep, h, ↓reduceDIte]
    exact Classical.choose_spec h
  let obj : (Fin r → ℤ) → ℝ :=
    fun u => wNormSq a (wProj a ha W (b + fun i => ((zRep u i : ℤ) : ℝ)))
  rcases Finset.exists_min_image valid obj ⟨0, h0_mem_valid⟩ with ⟨u_min, hu_min, hmin⟩
  refine ⟨wProj a ha W (b + fun i => ((zRep u_min i : ℤ) : ℝ)), ⟨zRep u_min, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  by_cases hle :
      wNormSq a (wProj a ha W (b + fun i => (z i : ℝ))) ≤
        wNormSq a (wProj a ha W b)
  · have hm_in_box : mInt z ∈ box := by
      rw [Fintype.mem_piFinset]
      intro j
      have hnorm_le : ‖f (b + fun i => (z i : ℝ))‖ ≤ R₀ := by
        rw [hf_norm_sq, hf_norm_sq] at hle
        nlinarith [norm_nonneg (f (b + fun i => (z i : ℝ))), norm_nonneg (f b)]
      have heval_le : ‖intMatrixEval H (b + fun i => (z i : ℝ))‖ ≤ C * R₀ :=
        (hbound _).trans (mul_le_mul_of_nonneg_left hnorm_le hC0)
      have hj_le : |intMatrixEval H (b + fun i => (z i : ℝ)) j| ≤ C * R₀ := by
        have h1 := norm_le_pi_norm (intMatrixEval H (b + fun i => (z i : ℝ))) j
        rw [Real.norm_eq_abs] at h1
        exact h1.trans heval_le
      have hbj_le : |intMatrixEval H b j| ≤ ‖intMatrixEval H b‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (intMatrixEval H b) j
      rw [hm_eval z j] at hj_le
      have habs_m : |(mInt z j : ℝ)| ≤ B := by
        have htri : |(mInt z j : ℝ)| ≤
            |intMatrixEval H b j + (mInt z j : ℝ)| + |intMatrixEval H b j| := by
          calc |(mInt z j : ℝ)|
              = |(intMatrixEval H b j + (mInt z j : ℝ)) + (-intMatrixEval H b j)| := by ring_nf
            _ ≤ |intMatrixEval H b j + (mInt z j : ℝ)| + |-intMatrixEval H b j| := abs_add_le _ _
            _ = |intMatrixEval H b j + (mInt z j : ℝ)| + |intMatrixEval H b j| := by rw [abs_neg]
        linarith
      have hBM : B ≤ ((M : ℤ) : ℝ) := by
        exact_mod_cast Nat.le_ceil B
      have habs_M := abs_le.mp (habs_m.trans hBM)
      rw [Finset.mem_Icc]
      exact ⟨by exact_mod_cast habs_M.1, by exact_mod_cast habs_M.2⟩
    have hm_valid : mInt z ∈ valid := Finset.mem_filter.mpr ⟨hm_in_box, ⟨z, rfl⟩⟩
    have heq : wProj a ha W (b + fun i => ((zRep (mInt z) i : ℤ) : ℝ)) =
        wProj a ha W (b + fun i => (z i : ℝ)) :=
      hm_eq_wProj (zRep (mInt z)) z (hzRep (mInt z) ⟨z, rfl⟩)
    have h := hmin (mInt z) hm_valid
    dsimp only [obj] at h ⊢
    rwa [heq] at h
  · push Not at hle
    have h0_eq : wProj a ha W (b + fun i => ((zRep 0 i : ℤ) : ℝ)) = wProj a ha W b := by
      have h := hm_eq_wProj (zRep 0) 0 (by
        rw [hzRep 0 ⟨0, by ext j; simp [mInt]⟩]
        ext j; simp [mInt])
      have hb0 : (b + fun _ : Fin n => ((0 : ℤ) : ℝ)) = b := by ext i; simp
      simpa only [Pi.zero_apply, hb0] using h
    have h0_le : obj u_min ≤ wNormSq a (wProj a ha W b) := by
      have h := hmin 0 h0_mem_valid
      dsimp only [obj] at h
      rwa [h0_eq] at h
    exact h0_le.trans hle.le

/-- The Lemma W+ torus-margin property for a subspace `V` and margin vector `ℓ`:
for every translate `x₀ : Fin n → ℝ`, the affine torus `x₀ + V + ℤⁿ` contains a point whose
`i`-th coordinate has distance at least `ℓ i / 2` to `ℤ`. -/
def HasTorusMargins {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (ℓ : Fin n → ℝ) : Prop :=
  ∀ x₀ : Fin n → ℝ, ∃ v ∈ V, ∃ z : Fin n → ℤ,
    ∀ i : Fin n, ℓ i / 2 ≤ dist1 (x₀ i + v i + (z i : ℝ))

theorem HasTorusMargins.mono {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {ℓ ℓ' : Fin n → ℝ}
    (h : HasTorusMargins V ℓ') (hle : ∀ i, ℓ i ≤ ℓ' i) :
    HasTorusMargins V ℓ := by
  intro x₀
  rcases h x₀ with ⟨v, hv, z, hdist⟩
  exact ⟨v, hv, z, fun i => (by linarith [hle i] : ℓ i / 2 ≤ ℓ' i / 2).trans (hdist i)⟩

/-- **Combined Steps 1 & 2 of Z15 Lemma A.2 (`torus_point_of_positive_weights`):**
For any integer matrix `H : Fin r → Fin n → ℤ`, `U = intRowSpan H`, `V` containing `U^⊥`,
positive weights `a : Fin n → ℝ`, and `x₀ : Fin n → ℝ`, `x₀ + V + ℤⁿ` contains a point `s` with
`(1 - leverageScore a ha (U.map (diagLinearMap a)) i) / 2 ≤ dist1 (s i)` for all `i`. -/
theorem torus_point_of_positive_weights (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (H : Fin r → Fin n → ℤ) (V : Submodule ℝ (Fin n → ℝ))
    (hUV : ∀ x : Fin n → ℝ, (∀ u ∈ intRowSpan H, ∑ i : Fin n, x i * u i = 0) → x ∈ V)
    (x₀ : Fin n → ℝ) :
    ∃ s : Fin n → ℝ,
      (∃ v ∈ V, ∃ z : Fin n → ℤ, s = x₀ + v + fun i => (z i : ℝ)) ∧
      (∀ i : Fin n,
        (1 - leverageScore a ha ((intRowSpan H).map (diagLinearMap a)) i) / 2 ≤ dist1 (s i)) := by
  rcases exists_minimal_proj_of_rational a ha H ((fun _ => (1 / 2 : ℝ)) - x₀) with
    ⟨δ, hδ_mem, hδ_min⟩
  refine ⟨(fun _ => (1 / 2 : ℝ)) - δ, ?_⟩
  exact torus_point_of_shortest_proj a ha (intRowSpan H) V hUV x₀ hδ_mem (fun z => hδ_min _ ⟨z, rfl⟩)

/-- `HasTorusMargins` reformulation of `torus_point_of_positive_weights`. -/
theorem hasTorusMargins_of_positive_weights (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (H : Fin r → Fin n → ℤ) (V : Submodule ℝ (Fin n → ℝ))
    (hUV : ∀ x : Fin n → ℝ, (∀ u ∈ intRowSpan H, ∑ i : Fin n, x i * u i = 0) → x ∈ V) :
    HasTorusMargins V (fun i => 1 - leverageScore a ha ((intRowSpan H).map (diagLinearMap a)) i) := by
  intro x₀
  rcases torus_point_of_positive_weights a ha H V hUV x₀ with ⟨s, ⟨v, hv, z, rfl⟩, hdist⟩
  exact ⟨v, hv, z, hdist⟩

/-- Specialization of `hasTorusMargins_of_positive_weights` to `V = LinearMap.ker (intMatrixEval H)`. -/
theorem hasTorusMargins_ker_of_positive_weights (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (H : Fin r → Fin n → ℤ) :
    HasTorusMargins (LinearMap.ker (intMatrixEval H))
      (fun i => 1 - leverageScore a ha ((intRowSpan H).map (diagLinearMap a)) i) := by
  refine hasTorusMargins_of_positive_weights a ha H (LinearMap.ker (intMatrixEval H)) ?_
  intro x hx
  rw [LinearMap.mem_ker]
  ext j
  exact hx (fun i => (H j i : ℝ)) (Submodule.subset_span ⟨j, rfl⟩)

/-- On `[0, 1]`, `dist1 x = min x (1 - x)`. -/
theorem dist1_eq_min_of_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    dist1 x = min x (1 - x) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · have h := dist1_le_abs_sub_int x 0
      simpa [abs_of_nonneg hx0] using h
    · have h := dist1_le_abs_sub_int x 1
      have hsub : |x - 1| = 1 - x := by
        rw [abs_of_nonpos (by linarith)]
        ring
      simpa [hsub] using h
  · exact le_dist1_of_Icc (le_min hx0 (by linarith)) (min_le_left _ _)
      (by linarith [min_le_right x (1 - x)])

/-- **Z15 Lemma A.2, Step 3 — Sequential Compactness of Rational Torus:**
When `V = LinearMap.ker (intMatrixEval H)` is cut out by integer linear equations, the set of
margin vectors `ℓ` satisfying `HasTorusMargins V ℓ` is sequentially closed. -/
theorem hasTorusMargins_of_tendsto (H : Fin r → Fin n → ℤ)
    (p : ℕ → Fin n → ℝ) (ℓ : Fin n → ℝ)
    (hp : ∀ m : ℕ, HasTorusMargins (LinearMap.ker (intMatrixEval H)) (p m))
    (htend : Filter.Tendsto p Filter.atTop (nhds ℓ)) :
    HasTorusMargins (LinearMap.ker (intMatrixEval H)) ℓ := by
  set V := LinearMap.ker (intMatrixEval H)
  intro x₀
  choose v hv z hdist using fun m => hp m x₀
  let z' : ℕ → Fin n → ℤ := fun m i => z m i - Int.floor (x₀ i + v m i + (z m i : ℝ))
  let y : ℕ → Fin n → ℝ := fun m i => x₀ i + v m i + (z' m i : ℝ)
  have hy_mem : ∀ m : ℕ, y m ∈ {u : Fin n → ℝ | ∀ i : Fin n, u i ∈ Set.Icc (0 : ℝ) 1} := by
    intro m i
    change 0 ≤ y m i ∧ y m i ≤ 1
    have hfl_le := Int.floor_le (x₀ i + v m i + (z m i : ℝ))
    have hfl_lt := Int.lt_floor_add_one (x₀ i + v m i + (z m i : ℝ))
    have heq : y m i = (x₀ i + v m i + (z m i : ℝ)) -
        (Int.floor (x₀ i + v m i + (z m i : ℝ)) : ℝ) := by
      simp only [y, z', Int.cast_sub]
      ring
    exact ⟨by linarith, by linarith⟩
  have hy_dist : ∀ (m : ℕ) (i : Fin n), p m i / 2 ≤ dist1 (y m i) := by
    intro m i
    have heq : y m i = (x₀ i + v m i + (z m i : ℝ)) -
        (Int.floor (x₀ i + v m i + (z m i : ℝ)) : ℝ) := by
      simp only [y, z', Int.cast_sub]
      ring
    rw [heq, dist1_sub_int]
    exact hdist m i
  have hK : IsCompact {u : Fin n → ℝ | ∀ i : Fin n, u i ∈ Set.Icc (0 : ℝ) 1} := by
    simpa [Set.pi] using
      isCompact_pi_infinite (fun _ : Fin n => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
  rcases hK.tendsto_subseq hy_mem with ⟨y_lim, hy_lim, φ, hφ_mono, hy_tend⟩
  let wInt : ℕ → Fin r → ℤ := fun k j => ∑ i : Fin n, z' (φ k) i * H j i
  have hw_eq : ∀ (k : ℕ) (j : Fin r),
      intMatrixEval H (y (φ k) - x₀) j = (wInt k j : ℝ) := by
    intro k j
    have hv0 : intMatrixEval H (v (φ k)) = 0 := LinearMap.mem_ker.mp (hv (φ k))
    have hsub : y (φ k) - x₀ = v (φ k) + fun i => (z' (φ k) i : ℝ) := by
      ext i; simp [y]; ring
    rw [hsub, map_add, hv0, Pi.add_apply, Pi.zero_apply, zero_add]
    simp [wInt, intMatrixEval]
  have hw_tend : Filter.Tendsto (fun k => intMatrixEval H (y (φ k) - x₀)) Filter.atTop
      (nhds (intMatrixEval H (y_lim - x₀))) := by
    have hcont : Continuous (fun u : Fin n → ℝ => intMatrixEval H (u - x₀)) :=
      (intMatrixEval H).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
    exact hcont.continuousAt.tendsto.comp hy_tend
  have hball : Metric.ball (intMatrixEval H (y_lim - x₀)) (1 / 2 : ℝ) ∈
      nhds (intMatrixEval H (y_lim - x₀)) :=
    Metric.ball_mem_nhds _ (by norm_num)
  rcases Filter.mem_atTop_sets.mp (hw_tend hball) with ⟨k₀, hk₀⟩
  have hdiff_in_V : ∀ k ≥ k₀, y (φ k) - y (φ k₀) ∈ V := by
    intro k hk
    have hd_k : dist (intMatrixEval H (y (φ k) - x₀))
        (intMatrixEval H (y_lim - x₀)) < 1 / 2 := Metric.mem_ball.mp (hk₀ k hk)
    have hd_0 : dist (intMatrixEval H (y (φ k₀) - x₀))
        (intMatrixEval H (y_lim - x₀)) < 1 / 2 := Metric.mem_ball.mp (hk₀ k₀ le_rfl)
    have hd_lt1 : dist (intMatrixEval H (y (φ k) - x₀))
        (intMatrixEval H (y (φ k₀) - x₀)) < 1 :=
      (dist_triangle_right _ _ _).trans_lt (by linarith)
    rw [LinearMap.mem_ker]
    ext j
    have hj_lt1 : |(wInt k j : ℝ) - (wInt k₀ j : ℝ)| < 1 := by
      rw [← hw_eq k j, ← hw_eq k₀ j, ← Real.dist_eq]
      exact (dist_le_pi_dist _ _ j).trans_lt hd_lt1
    have hj_eq : wInt k j = wInt k₀ j := by
      have habs := abs_lt.mp hj_lt1
      have h1 : (-1 : ℤ) < wInt k j - wInt k₀ j := by exact_mod_cast habs.1
      have h2 : wInt k j - wInt k₀ j < (1 : ℤ) := by exact_mod_cast habs.2
      omega
    have hsub_eq : y (φ k) - y (φ k₀) = (y (φ k) - x₀) - (y (φ k₀) - x₀) := by ring
    rw [hsub_eq, map_sub, Pi.sub_apply, hw_eq k j, hw_eq k₀ j, hj_eq, sub_self, Pi.zero_apply]
  have hV_closed : IsClosed (V : Set (Fin n → ℝ)) := V.isClosed_of_finiteDimensional
  have hdiff_lim_in_V : y_lim - y (φ k₀) ∈ V := by
    have htend_sub : Filter.Tendsto (fun k => y (φ k) - y (φ k₀)) Filter.atTop
        (nhds (y_lim - y (φ k₀))) := hy_tend.sub tendsto_const_nhds
    exact hV_closed.mem_of_tendsto htend_sub
      (Filter.eventually_atTop.mpr ⟨k₀, hdiff_in_V⟩)
  refine ⟨v (φ k₀) + (y_lim - y (φ k₀)), V.add_mem (hv (φ k₀)) hdiff_lim_in_V, z' (φ k₀), ?_⟩
  intro i
  have hsum_eq : x₀ i + (v (φ k₀) + (y_lim - y (φ k₀))) i + (z' (φ k₀) i : ℝ) = y_lim i := by
    simp only [y, Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsum_eq, dist1_eq_min_of_Icc (hy_lim i).1 (hy_lim i).2]
  have hp_i : Filter.Tendsto (fun k => p (φ k) i / 2) Filter.atTop (nhds (ℓ i / 2)) :=
    (((tendsto_pi_nhds.mp htend i).comp hφ_mono.tendsto_atTop).div_const 2)
  have hy_i : Filter.Tendsto (fun k => y (φ k) i) Filter.atTop (nhds (y_lim i)) :=
    tendsto_pi_nhds.mp hy_tend i
  have hmin_tend : Filter.Tendsto (fun k => min (y (φ k) i) (1 - y (φ k) i)) Filter.atTop
      (nhds (min (y_lim i) (1 - y_lim i))) :=
    hy_i.min (tendsto_const_nhds.sub hy_i)
  refine le_of_tendsto_of_tendsto hp_i hmin_tend (Filter.eventually_atTop.mpr ⟨0, fun k _ => ?_⟩)
  dsimp only
  rw [← dist1_eq_min_of_Icc (hy_mem (φ k) i).1 (hy_mem (φ k) i).2]
  exact hy_dist (φ k) i

/-- **Z15 Lemma A.2, Step 3 — Topological Closure (`hasTorusMargins_of_closure`):**
For `V = LinearMap.ker (intMatrixEval H)`, every point in the closure of attainable torus margin
vectors is itself an attainable torus margin vector. -/
theorem hasTorusMargins_of_closure (H : Fin r → Fin n → ℤ) (ℓ : Fin n → ℝ)
    (hmem : ℓ ∈ closure {p : Fin n → ℝ | HasTorusMargins (LinearMap.ker (intMatrixEval H)) p}) :
    HasTorusMargins (LinearMap.ker (intMatrixEval H)) ℓ := by
  rcases mem_closure_iff_seq_limit.mp hmem with ⟨p, hp, htend⟩
  exact hasTorusMargins_of_tendsto H p ℓ hp htend

/-- The set of attainable torus margin vectors on `LinearMap.ker (intMatrixEval H)` is closed. -/
theorem isClosed_hasTorusMargins (H : Fin r → Fin n → ℤ) :
    IsClosed {p : Fin n → ℝ | HasTorusMargins (LinearMap.ker (intMatrixEval H)) p} :=
  closure_subset_iff_isClosed.mp (hasTorusMargins_of_closure H)

end RationalExistence

section EdmondsMatroid

variable {n : ℕ}

/-- Linear matroid rank `matroidRank V F := dim(V|_F)` of a coordinate subset `F : Finset (Fin n)`. -/
noncomputable def matroidRank (V : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) : ℕ :=
  Module.finrank ℝ (V.map (restrictToF F))

theorem matroidRank_empty (V : Submodule ℝ (Fin n → ℝ)) :
    matroidRank V ∅ = 0 := by
  unfold matroidRank
  have hle : Module.finrank ℝ (V.map (restrictToF (∅ : Finset (Fin n)))) ≤
      Module.finrank ℝ ((∅ : Finset (Fin n)) → ℝ) := Submodule.finrank_le _
  have h0 : Module.finrank ℝ ((∅ : Finset (Fin n)) → ℝ) = 0 := by
    rw [Module.finrank_pi, Fintype.card_coe, Finset.card_empty]
  omega

theorem matroidRank_le_card (V : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) :
    matroidRank V F ≤ F.card := by
  unfold matroidRank
  calc
    Module.finrank ℝ (V.map (restrictToF F))
        ≤ Module.finrank ℝ (F → ℝ) := Submodule.finrank_le _
    _ = F.card := by rw [Module.finrank_pi, Fintype.card_coe]

theorem matroidRank_mono (V : Submodule ℝ (Fin n → ℝ)) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    matroidRank V A ≤ matroidRank V B := by
  unfold matroidRank
  let res : (B → ℝ) →ₗ[ℝ] (A → ℝ) := {
    toFun := fun y i => y ⟨i.1, hAB i.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hcomp : res.comp (restrictToF B) = restrictToF A := rfl
  have hmap : V.map (restrictToF A) = (V.map (restrictToF B)).map res := by
    rw [← hcomp, Submodule.map_comp]
  rw [hmap]
  set M := V.map (restrictToF B)
  have hrn := LinearMap.finrank_range_add_finrank_ker (res.domRestrict M)
  rw [LinearMap.range_domRestrict] at hrn
  omega

/-- **Submodularity of Linear Matroid Rank (`submodular_subspace_rank`):**
`matroidRank V (A ∪ B) + matroidRank V (A ∩ B) ≤ matroidRank V A + matroidRank V B`. -/
theorem submodular_subspace_rank (V : Submodule ℝ (Fin n → ℝ)) (A B : Finset (Fin n)) :
    matroidRank V (A ∪ B) + matroidRank V (A ∩ B) ≤ matroidRank V A + matroidRank V B := by
  let kerF : Finset (Fin n) → Submodule ℝ V :=
    fun F => LinearMap.ker ((restrictToF F).domRestrict V)
  have hmem_kerF : ∀ (F : Finset (Fin n)) (v : V),
      v ∈ kerF F ↔ ∀ i ∈ F, (v : Fin n → ℝ) i = 0 := by
    intro F v
    simp only [kerF, LinearMap.mem_ker, LinearMap.domRestrict_apply]
    constructor
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
    · intro h
      ext ⟨i, hi⟩
      exact h i hi
  have hrn : ∀ F : Finset (Fin n),
      matroidRank V F + Module.finrank ℝ (kerF F) = Module.finrank ℝ V := by
    intro F
    have h := LinearMap.finrank_range_add_finrank_ker ((restrictToF F).domRestrict V)
    rw [LinearMap.range_domRestrict] at h
    exact h
  have h_union : kerF (A ∪ B) = kerF A ⊓ kerF B := by
    ext v
    simp only [Submodule.mem_inf, hmem_kerF, Finset.mem_union]
    exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
      fun ⟨hA, hB⟩ i hAB => hAB.elim (hA i) (hB i)⟩
  have h_inter : kerF A ⊔ kerF B ≤ kerF (A ∩ B) := by
    refine sup_le ?_ ?_
    · intro v hv
      rw [hmem_kerF] at hv ⊢
      exact fun i hi => hv i (Finset.mem_inter.mp hi).1
    · intro v hv
      rw [hmem_kerF] at hv ⊢
      exact fun i hi => hv i (Finset.mem_inter.mp hi).2
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (kerF A) (kerF B)
  have hmono_inter : Module.finrank ℝ ↥(kerF A ⊔ kerF B) ≤ Module.finrank ℝ ↥(kerF (A ∩ B)) :=
    Submodule.finrank_mono h_inter
  rw [← h_union] at hgrass
  have hA := hrn A
  have hB := hrn B
  have hABu := hrn (A ∪ B)
  have hABi := hrn (A ∩ B)
  omega

private theorem isTight_union {r : Finset (Fin n) → ℕ}
    (hsub : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    {ℓ : Fin n → ℝ} (hle : ∀ F, ∑ i ∈ F, ℓ i ≤ (r F : ℝ))
    {A B : Finset (Fin n)}
    (hA : ∑ i ∈ A, ℓ i = (r A : ℝ)) (hB : ∑ i ∈ B, ℓ i = (r B : ℝ)) :
    (∑ i ∈ A ∪ B, ℓ i = (r (A ∪ B) : ℝ)) ∧ (∑ i ∈ A ∩ B, ℓ i = (r (A ∩ B) : ℝ)) := by
  have hie := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := ℓ)
  have hsubR : (r (A ∪ B) : ℝ) + (r (A ∩ B) : ℝ) ≤ (r A : ℝ) + (r B : ℝ) := by
    exact_mod_cast hsub A B
  have hu := hle (A ∪ B)
  have hi := hle (A ∩ B)
  exact ⟨by linarith, by linarith⟩

private theorem isTight_biUnion {ι : Type*} [DecidableEq ι] {r : Finset (Fin n) → ℕ}
    (h0 : r ∅ = 0)
    (hsub : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    {ℓ : Fin n → ℝ} (hle : ∀ F, ∑ i ∈ F, ℓ i ≤ (r F : ℝ))
    (S : Finset ι) (f : ι → Finset (Fin n))
    (hS : ∀ a ∈ S, ∑ i ∈ f a, ℓ i = (r (f a) : ℝ)) :
    ∑ i ∈ S.biUnion f, ℓ i = (r (S.biUnion f) : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | @insert a s has ih =>
    rw [Finset.biUnion_insert]
    have ha := hS a (Finset.mem_insert_self a s)
    have hs := ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
    exact (isTight_union hsub hle ha hs).1

private theorem greedy_raise_coord {r : Finset (Fin n) → ℕ}
    {ℓ : Fin n → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) (hle : ∀ F, ∑ k ∈ F, ℓ k ≤ (r F : ℝ))
    (i₀ : Fin n) :
    ∃ ℓ' : Fin n → ℝ,
      (∀ k, ℓ k ≤ ℓ' k) ∧
      (∀ k, 0 ≤ ℓ' k) ∧
      (∀ F, ∑ k ∈ F, ℓ' k ≤ (r F : ℝ)) ∧
      (∃ F : Finset (Fin n), i₀ ∈ F ∧ ∑ k ∈ F, ℓ' k = (r F : ℝ)) := by
  let fam : Finset (Finset (Fin n)) := Finset.univ.filter (fun F => i₀ ∈ F)
  have hfam_ne : fam.Nonempty := ⟨{i₀}, by simp [fam]⟩
  rcases Finset.exists_min_image fam (fun F => (r F : ℝ) - ∑ k ∈ F, ℓ k) hfam_ne with
    ⟨F₀, hF₀_mem, hF₀_min⟩
  have hi₀F₀ : i₀ ∈ F₀ := (Finset.mem_filter.mp hF₀_mem).2
  set δ : ℝ := (r F₀ : ℝ) - ∑ k ∈ F₀, ℓ k
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr (hle F₀)
  let ℓ' : Fin n → ℝ := Function.update ℓ i₀ (ℓ i₀ + δ)
  have hle_pt : ∀ k, ℓ k ≤ ℓ' k := by
    intro k
    by_cases hk : k = i₀
    · subst hk; simp [ℓ', hδ0]
    · simp [ℓ', hk]
  have hsum_update : ∀ F : Finset (Fin n),
      ∑ k ∈ F, ℓ' k = (∑ k ∈ F, ℓ k) + (if i₀ ∈ F then δ else 0) := by
    intro F
    by_cases hi : i₀ ∈ F
    · simp only [hi, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
      have herase : ∑ k ∈ F.erase i₀, ℓ' k = ∑ k ∈ F.erase i₀, ℓ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [ℓ', (Finset.mem_erase.mp hk).1]
      simp only [ℓ', Function.update_self, herase]
      ring
    · simp only [hi, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ i₀ := fun h => hi (h ▸ hk)
      simp [ℓ', hne]
  refine ⟨ℓ', hle_pt, fun k => (h0 k).trans (hle_pt k), ?_, ⟨F₀, hi₀F₀, ?_⟩⟩
  · intro F
    rw [hsum_update F]
    split_ifs with hi
    · have hmin := hF₀_min F (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hi⟩)
      linarith
    · linarith [hle F]
  · rw [hsum_update F₀]
    simp only [hi₀F₀, ↓reduceIte]
    dsimp [δ]
    ring

/-- **Edmonds' Base-Polytope Augmentation (`exists_base_polytope_superset`):**
Every vector `ℓ ≥ 0` in the independence polytope of `matroidRank V` is coordinatewise dominated
by a vector `ℓ'` in the base polytope of `matroidRank V` (`∑ i, ℓ' i = matroidRank V univ`). -/
theorem exists_base_polytope_superset (V : Submodule ℝ (Fin n → ℝ))
    (ℓ : Fin n → ℝ) (hℓ0 : ∀ i, 0 ≤ ℓ i)
    (hℓ_rk : ∀ F : Finset (Fin n), ∑ i ∈ F, ℓ i ≤ (matroidRank V F : ℝ)) :
    ∃ ℓ' : Fin n → ℝ,
      (∀ i, ℓ i ≤ ℓ' i) ∧
      (∀ i, 0 ≤ ℓ' i) ∧
      (∀ F : Finset (Fin n), ∑ i ∈ F, ℓ' i ≤ (matroidRank V F : ℝ)) ∧
      ∑ i : Fin n, ℓ' i = (matroidRank V Finset.univ : ℝ) := by
  have step_S : ∀ S : Finset (Fin n),
      ∃ ℓ' : Fin n → ℝ,
        (∀ i, ℓ i ≤ ℓ' i) ∧
        (∀ i, 0 ≤ ℓ' i) ∧
        (∀ F : Finset (Fin n), ∑ i ∈ F, ℓ' i ≤ (matroidRank V F : ℝ)) ∧
        (∀ i ∈ S, ∃ F : Finset (Fin n), i ∈ F ∧ ∑ k ∈ F, ℓ' k = (matroidRank V F : ℝ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨ℓ, fun _ => le_rfl, hℓ0, hℓ_rk, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | @insert a s has ih =>
      rcases ih with ⟨ℓ₁, hle₁, h0₁, hrk₁, htight₁⟩
      rcases greedy_raise_coord h0₁ hrk₁ a with ⟨ℓ₂, hle₂, h0₂, hrk₂, ⟨Fa, haFa, hFa_tight⟩⟩
      refine ⟨ℓ₂, fun i => (hle₁ i).trans (hle₂ i), h0₂, hrk₂, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact ⟨Fa, haFa, hFa_tight⟩
      · rcases htight₁ i his with ⟨Fi, hiFi, hFi_tight⟩
        refine ⟨Fi, hiFi, le_antisymm (hrk₂ Fi) ?_⟩
        rw [← hFi_tight]
        exact Finset.sum_le_sum fun k _ => hle₂ k
  rcases step_S Finset.univ with ⟨ℓ', hle', h0', hrk', hcov⟩
  choose F_of hi_F hF_tight using fun i : Fin n => hcov i (Finset.mem_univ i)
  have huniv_eq : Finset.univ.biUnion F_of = (Finset.univ : Finset (Fin n)) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, hi_F i⟩
  have hbi := isTight_biUnion (matroidRank_empty V) (submodular_subspace_rank V) hrk'
    Finset.univ F_of (fun i _ => hF_tight i)
  rw [huniv_eq] at hbi
  exact ⟨ℓ', hle', h0', hrk', hbi⟩

/-- Indicator-vector set of `{0, 1}` bases of the linear matroid `matroidRank V`. -/
def matroidBases (V : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  { b : Fin n → ℝ |
    (∀ i, b i = 0 ∨ b i = 1) ∧
    (∀ F : Finset (Fin n), ∑ i ∈ F, b i ≤ (matroidRank V F : ℝ)) ∧
    ∑ i : Fin n, b i = (matroidRank V Finset.univ : ℝ) }

private theorem isTight_inf_univ (V : Submodule ℝ (Fin n → ℝ))
    {ℓ : Fin n → ℝ} (hle : ∀ F, ∑ i ∈ F, ℓ i ≤ (matroidRank V F : ℝ))
    (huniv : ∑ i : Fin n, ℓ i = (matroidRank V Finset.univ : ℝ))
    (S : Finset (Finset (Fin n)))
    (hS : ∀ F ∈ S, ∑ i ∈ F, ℓ i = (matroidRank V F : ℝ)) :
    ∑ i ∈ S.inf id, ℓ i = (matroidRank V (S.inf id) : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using huniv
  | @insert A s has ih =>
    rw [Finset.inf_insert]
    have hA := hS A (Finset.mem_insert_self A s)
    have hs := ih (fun B hB => hS B (Finset.mem_insert_of_mem hB))
    exact (isTight_union (submodular_subspace_rank V) hle hA hs).2

private theorem exists_unseparated_frac_pair (V : Submodule ℝ (Fin n → ℝ))
    {ℓ : Fin n → ℝ}
    (hle : ∀ F, ∑ i ∈ F, ℓ i ≤ (matroidRank V F : ℝ))
    (huniv : ∑ i : Fin n, ℓ i = (matroidRank V Finset.univ : ℝ))
    (h01 : ∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ 1)
    {u : Fin n} (hu : 0 < ℓ u ∧ ℓ u < 1) :
    ∃ v : Fin n, v ≠ u ∧ (0 < ℓ v ∧ ℓ v < 1) ∧
      ∀ F : Finset (Fin n), ∑ i ∈ F, ℓ i = (matroidRank V F : ℝ) → (u ∈ F ↔ v ∈ F) := by
  classical
  let tightFam : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun F => ∑ i ∈ F, ℓ i = (matroidRank V F : ℝ))
  have hmem_tight : ∀ F, F ∈ tightFam ↔ ∑ i ∈ F, ℓ i = (matroidRank V F : ℝ) := by
    intro F; simp [tightFam]
  let Tu_fam : Finset (Finset (Fin n)) := tightFam.filter (fun F => u ∈ F)
  let Tu : Finset (Fin n) := Tu_fam.inf id
  have hTu_tight : Tu ∈ tightFam := by
    rw [hmem_tight]
    exact isTight_inf_univ V hle huniv Tu_fam
      (fun F hF => (hmem_tight F).mp (Finset.mem_filter.mp hF).1)
  have hTu_min : ∀ F ∈ tightFam, u ∈ F → Tu ⊆ F := by
    intro F hF huF
    exact Finset.inf_le (Finset.mem_filter.mpr ⟨hF, huF⟩)
  have hu_in_Tu : u ∈ Tu := by
    rw [Finset.mem_inf]
    intro F hF
    exact (Finset.mem_filter.mp hF).2
  let Tminus_fam : Finset (Finset (Fin n)) := tightFam.filter (fun F => F ⊂ Tu)
  let Tminus : Finset (Fin n) := Tminus_fam.biUnion id
  have hTminus_tight : Tminus ∈ tightFam := by
    rw [hmem_tight]
    exact isTight_biUnion (matroidRank_empty V) (submodular_subspace_rank V) hle
      Tminus_fam id (fun F hF => (hmem_tight F).mp (Finset.mem_filter.mp hF).1)
  have hTminus_sub : Tminus ⊆ Tu := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨F, hF, hxF⟩
    exact (Finset.mem_filter.mp hF).2.1 hxF
  have hu_not_Tminus : u ∉ Tminus := by
    intro hu_in
    rcases Finset.mem_biUnion.mp hu_in with ⟨F, hF, huF⟩
    have hssub : F ⊂ Tu := (Finset.mem_filter.mp hF).2
    have hsub := hTu_min F (Finset.mem_filter.mp hF).1 huF
    exact hssub.2 hsub
  let D : Finset (Fin n) := Tu \ Tminus
  have huD : u ∈ D := Finset.mem_sdiff.mpr ⟨hu_in_Tu, hu_not_Tminus⟩
  have hsum_D : ∑ i ∈ D, ℓ i = (matroidRank V Tu : ℝ) - (matroidRank V Tminus : ℝ) := by
    have hsplit : ∑ i ∈ D, ℓ i + ∑ i ∈ Tminus, ℓ i = ∑ i ∈ Tu, ℓ i :=
      Finset.sum_sdiff hTminus_sub
    rw [(hmem_tight Tu).mp hTu_tight, (hmem_tight Tminus).mp hTminus_tight] at hsplit
    linarith
  have hex_v : ∃ v ∈ D.erase u, 0 < ℓ v ∧ ℓ v < 1 := by
    by_contra hnone
    push Not at hnone
    have hint_rest : ∀ y : ↥(D.erase u), ∃ z : ℤ, ℓ y.1 = (z : ℝ) := by
      intro y
      have hb := h01 y.1
      by_cases hy0 : ℓ y.1 = 0
      · exact ⟨0, by simp [hy0]⟩
      · have hypos : 0 < ℓ y.1 := lt_of_le_of_ne hb.1 (Ne.symm hy0)
        have hy1 : ℓ y.1 = 1 := le_antisymm hb.2 (hnone y.1 y.2 hypos)
        exact ⟨1, by simp [hy1]⟩
    have hsum_rest_int : ∃ m : ℤ, ∑ y ∈ D.erase u, ℓ y = (m : ℝ) := by
      choose zf hzf using hint_rest
      refine ⟨∑ y : ↥(D.erase u), zf y, ?_⟩
      rw [Int.cast_sum, ← Finset.sum_attach (D.erase u)]
      exact Finset.sum_congr rfl fun y _ => hzf y
    rcases hsum_rest_int with ⟨m, hm⟩
    have hsplit_u := Finset.add_sum_erase D ℓ huD
    rw [hsum_D, hm] at hsplit_u
    set kInt : ℤ := (matroidRank V Tu : ℤ) - (matroidRank V Tminus : ℤ) - m
    have hkInt_cast : (kInt : ℝ) =
        (matroidRank V Tu : ℝ) - (matroidRank V Tminus : ℝ) - (m : ℝ) := by
      simp only [kInt, Int.cast_sub, Int.cast_natCast]
    have hu_int : ℓ u = (kInt : ℝ) := by
      linarith [hsplit_u, hkInt_cast]
    rw [hu_int] at hu
    have hk0 : (0 : ℤ) < kInt := by exact_mod_cast hu.1
    have hk1 : kInt < (1 : ℤ) := by exact_mod_cast hu.2
    omega
  rcases hex_v with ⟨v, hv_erase, hv_frac⟩
  rcases Finset.mem_erase.mp hv_erase with ⟨hvu, hvD⟩
  rcases Finset.mem_sdiff.mp hvD with ⟨hv_Tu, hv_not_Tminus⟩
  refine ⟨v, hvu, hv_frac, ?_⟩
  intro F hF_eq
  have hF : F ∈ tightFam := (hmem_tight F).mpr hF_eq
  constructor
  · intro huF
    exact hTu_min F hF huF hv_Tu
  · intro hvF
    have hinter_tight : F ∩ Tu ∈ tightFam := by
      rw [hmem_tight]
      exact (isTight_union (submodular_subspace_rank V) hle hF_eq
        ((hmem_tight Tu).mp hTu_tight)).2
    have hinter_sub : F ∩ Tu ⊆ Tu := Finset.inter_subset_right
    by_cases heq : F ∩ Tu = Tu
    · have hu_inter : u ∈ F ∩ Tu := by
        rw [heq]
        exact hu_in_Tu
      exact (Finset.mem_inter.mp hu_inter).1
    · have hssub : F ∩ Tu ⊂ Tu := Finset.ssubset_iff_subset_ne.mpr ⟨hinter_sub, heq⟩
      have hv_in_Tminus : v ∈ Tminus :=
        Finset.mem_biUnion.mpr ⟨F ∩ Tu, Finset.mem_filter.mpr ⟨hinter_tight, hssub⟩,
          Finset.mem_inter.mpr ⟨hvF, hv_Tu⟩⟩
      exact False.elim (hv_not_Tminus hv_in_Tminus)

private noncomputable def basePolyMeas (V : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) : ℕ := by
  classical
  exact (Fintype.card (Finset (Fin n)) -
    (Finset.univ.filter (fun F => ∑ i ∈ F, x i = (matroidRank V F : ℝ))).card) +
    (Finset.univ.filter (fun i => 0 < x i ∧ x i < 1)).card

private theorem perturb_ray_step (V : Submodule ℝ (Fin n → ℝ))
    {ℓ : Fin n → ℝ}
    (h0 : ∀ i, 0 ≤ ℓ i)
    (hle : ∀ F, ∑ i ∈ F, ℓ i ≤ (matroidRank V F : ℝ))
    (huniv : ∑ i : Fin n, ℓ i = (matroidRank V Finset.univ : ℝ))
    {u v : Fin n} (huv : u ≠ v)
    (hu : 0 < ℓ u ∧ ℓ u < 1) (hv : 0 < ℓ v ∧ ℓ v < 1)
    (hunsep : ∀ F : Finset (Fin n), ∑ i ∈ F, ℓ i = (matroidRank V F : ℝ) → (u ∈ F ↔ v ∈ F)) :
    let dir : Fin n → ℝ := fun i => if i = u then 1 else if i = v then -1 else 0
    ∃ t : ℝ, 0 < t ∧
      (∀ i, 0 ≤ ℓ i + t * dir i) ∧
      (∀ F, ∑ i ∈ F, (ℓ i + t * dir i) ≤ (matroidRank V F : ℝ)) ∧
      (∑ i : Fin n, (ℓ i + t * dir i) = (matroidRank V Finset.univ : ℝ)) ∧
      basePolyMeas V (fun i => ℓ i + t * dir i) < basePolyMeas V ℓ := by
  intro dir
  classical
  have hsum_dir : ∀ F : Finset (Fin n),
      ∑ i ∈ F, dir i =
        (if u ∈ F then (1 : ℝ) else 0) + (if v ∈ F then (-1 : ℝ) else 0) := by
    intro F
    have hsplit : ∀ i : Fin n, dir i = (if i = u then (1 : ℝ) else 0) +
        (if i = v then (-1 : ℝ) else 0) := by
      intro i
      by_cases hiu : i = u
      · subst i; simp [dir, huv]
      · by_cases hiv : i = v
        · subst i; simp [dir, huv.symm]
        · simp [dir, hiu, hiv]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  let Uplus : Finset (Finset (Fin n)) := Finset.univ.filter (fun F => u ∈ F ∧ v ∉ F)
  have hUplus_ne : Uplus.Nonempty := ⟨{u}, by simp [Uplus, huv.symm]⟩
  set mplus : ℝ := Uplus.inf' hUplus_ne (fun F => (matroidRank V F : ℝ) - ∑ i ∈ F, ℓ i)
  have hmplus_pos : 0 < mplus := by
    rw [Finset.lt_inf'_iff]
    intro F hF
    rcases (Finset.mem_filter.mp hF).2 with ⟨huF, hvF⟩
    have hnot_tight : ∑ i ∈ F, ℓ i ≠ (matroidRank V F : ℝ) := by
      intro htight
      exact hvF ((hunsep F htight).mp huF)
    exact lt_of_le_of_ne (sub_nonneg.mpr (hle F))
      (fun h0_eq => hnot_tight (by linarith))
  set t : ℝ := min (ℓ v) mplus
  have ht_pos : 0 < t := lt_min hv.1 hmplus_pos
  let ℓ' : Fin n → ℝ := fun i => ℓ i + t * dir i
  have hsum_pert : ∀ F : Finset (Fin n),
      ∑ i ∈ F, ℓ' i = (∑ i ∈ F, ℓ i) + t * ∑ i ∈ F, dir i := by
    intro F
    simp only [ℓ', Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0' : ∀ i, 0 ≤ ℓ' i := by
    intro i
    by_cases hiu : i = u
    · subst i; simp [ℓ', dir]; linarith [hu.1, ht_pos]
    · by_cases hiv : i = v
      · subst i; simp [ℓ', dir, huv.symm]; linarith [min_le_left (ℓ v) mplus]
      · simp [ℓ', dir, hiu, hiv, h0 i]
  have hle' : ∀ F, ∑ i ∈ F, ℓ' i ≤ (matroidRank V F : ℝ) := by
    intro F
    rw [hsum_pert F, hsum_dir F]
    by_cases huF : u ∈ F <;> by_cases hvF : v ∈ F
    · simp [huF, hvF, hle F]
    · simp only [huF, hvF, ↓reduceIte, add_zero, mul_one]
      have ht_le_m : t ≤ mplus := min_le_right _ _
      have hm_le : mplus ≤ (matroidRank V F : ℝ) - ∑ i ∈ F, ℓ i :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, huF, hvF⟩)
      linarith
    · simp only [huF, hvF, ↓reduceIte, zero_add, mul_neg, mul_one]
      linarith [hle F, ht_pos]
    · simp [huF, hvF, hle F]
  have huniv' : ∑ i : Fin n, ℓ' i = (matroidRank V Finset.univ : ℝ) := by
    rw [hsum_pert Finset.univ, hsum_dir Finset.univ]
    simp [huniv]
  let tightOf : (Fin n → ℝ) → Finset (Finset (Fin n)) :=
    fun x => Finset.univ.filter (fun F => ∑ i ∈ F, x i = (matroidRank V F : ℝ))
  let fracOf : (Fin n → ℝ) → Finset (Fin n) :=
    fun x => Finset.univ.filter (fun i => 0 < x i ∧ x i < 1)
  have htight_sub : tightOf ℓ ⊆ tightOf ℓ' := by
    intro F hF
    have hF_eq : ∑ i ∈ F, ℓ i = (matroidRank V F : ℝ) := (Finset.mem_filter.mp hF).2
    have huvF := hunsep F hF_eq
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ F, ?_⟩
    rw [hsum_pert F, hsum_dir F]
    by_cases huF : u ∈ F
    · have hvF : v ∈ F := huvF.mp huF
      simp [huF, hvF, hF_eq]
    · have hvF : v ∉ F := fun hvF => huF (huvF.mpr hvF)
      simp [huF, hvF, hF_eq]
  have hfrac_sub : fracOf ℓ' ⊆ fracOf ℓ := by
    intro i hi
    by_cases hiu : i = u
    · subst i; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    · by_cases hiv : i = v
      · subst i; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      · have heq : ℓ' i = ℓ i := by simp [ℓ', dir, hiu, hiv]
        have hi' := (Finset.mem_filter.mp hi).2
        rw [heq] at hi'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'⟩
  have hcard_tight_le : (tightOf ℓ).card ≤ (tightOf ℓ').card := Finset.card_le_card htight_sub
  have hcard_tight_top : (tightOf ℓ').card ≤ Fintype.card (Finset (Fin n)) :=
    Finset.card_le_univ _
  have hcard_frac_le : (fracOf ℓ').card ≤ (fracOf ℓ).card := Finset.card_le_card hfrac_sub
  have hmeas_lt :
      (Fintype.card (Finset (Fin n)) - (tightOf ℓ').card) + (fracOf ℓ').card <
        (Fintype.card (Finset (Fin n)) - (tightOf ℓ).card) + (fracOf ℓ).card := by
    rcases min_choice (ℓ v) mplus with htv | htm
    · have hv_zero : ℓ' v = 0 := by
        dsimp only [ℓ', dir]
        simp only [huv.symm, ↓reduceIte]
        linarith [htv]
      have hv_not_frac' : v ∉ fracOf ℓ' := by
        simp [fracOf, hv_zero]
      have hv_in_frac : v ∈ fracOf ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      have hfrac_lt : (fracOf ℓ').card < (fracOf ℓ).card :=
        Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr
            ⟨hfrac_sub, fun heq => hv_not_frac' (heq ▸ hv_in_frac)⟩)
      omega
    · rcases Finset.exists_mem_eq_inf' hUplus_ne
        (fun F => (matroidRank V F : ℝ) - ∑ i ∈ F, ℓ i) with ⟨F_min, hF_min_mem, hm_eq⟩
      rcases (Finset.mem_filter.mp hF_min_mem).2 with ⟨huF_min, hvF_min⟩
      have hF_min_not_tight : F_min ∉ tightOf ℓ := by
        intro hmem
        exact hvF_min ((hunsep F_min (Finset.mem_filter.mp hmem).2).mp huF_min)
      have hF_min_in_tight' : F_min ∈ tightOf ℓ' := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ F_min, ?_⟩
        rw [hsum_pert F_min, hsum_dir F_min]
        simp only [huF_min, hvF_min, ↓reduceIte, add_zero, mul_one]
        have ht_eq : t = mplus := htm
        rw [ht_eq]
        linarith [hm_eq]
      have htight_lt : (tightOf ℓ).card < (tightOf ℓ').card :=
        Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr
            ⟨htight_sub, fun heq => hF_min_not_tight (heq ▸ hF_min_in_tight')⟩)
      omega
  refine ⟨t, ht_pos, h0', hle', huniv', ?_⟩
  unfold basePolyMeas
  convert hmeas_lt

/-- **Edmonds' Base-Polytope Extreme-Point / Convex-Hull Theorem
(`base_polytope_mem_convexHull_bases`):**
Every vector `ℓ'` in the base polytope of `matroidRank V` lies in the convex hull of the `{0, 1}`
indicator vectors of bases of `matroidRank V`. -/
theorem base_polytope_mem_convexHull_bases (V : Submodule ℝ (Fin n → ℝ))
    (ℓ' : Fin n → ℝ) (h0 : ∀ i, 0 ≤ ℓ' i)
    (hle : ∀ F : Finset (Fin n), ∑ i ∈ F, ℓ' i ≤ (matroidRank V F : ℝ))
    (huniv : ∑ i : Fin n, ℓ' i = (matroidRank V Finset.univ : ℝ)) :
    ℓ' ∈ convexHull ℝ (matroidBases V) := by
  classical
  suffices hmain : ∀ (M : ℕ) (x : Fin n → ℝ),
      basePolyMeas V x ≤ M →
      (∀ i, 0 ≤ x i) →
      (∀ F : Finset (Fin n), ∑ i ∈ F, x i ≤ (matroidRank V F : ℝ)) →
      (∑ i : Fin n, x i = (matroidRank V Finset.univ : ℝ)) →
      x ∈ convexHull ℝ (matroidBases V) by
    exact hmain (basePolyMeas V ℓ') ℓ' le_rfl h0 hle huniv
  intro M
  induction M with
  | zero =>
    intro x hM hx0 hxle hxuniv
    have hfrac_empty : (Finset.univ.filter (fun i => 0 < x i ∧ x i < 1)).card = 0 := by
      unfold basePolyMeas at hM
      convert Nat.eq_zero_of_le_zero (le_trans (Nat.le_add_left _ _) hM)
    have hx01 : ∀ i, x i = 0 ∨ x i = 1 := by
      intro i
      have hx_le1 : x i ≤ 1 := by
        have h1 := hxle {i}
        have hrk1 : (matroidRank V {i} : ℝ) ≤ 1 := by
          exact_mod_cast matroidRank_le_card V {i}
        simpa using h1.trans hrk1
      by_cases hxi0 : x i = 0
      · exact Or.inl hxi0
      · right
        have hpos : 0 < x i := lt_of_le_of_ne (hx0 i) (Ne.symm hxi0)
        by_contra hne1
        have hlt1 : x i < 1 := lt_of_le_of_ne hx_le1 hne1
        have hmem : i ∈ Finset.univ.filter (fun k => 0 < x k ∧ x k < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hlt1⟩
        have hpos_card : 0 < (Finset.univ.filter (fun k => 0 < x k ∧ x k < 1)).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
    exact subset_convexHull ℝ (matroidBases V) ⟨hx01, hxle, hxuniv⟩
  | succ M ih =>
    intro x hM hx0 hxle hxuniv
    have hx01_bd : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
      intro i
      refine ⟨hx0 i, ?_⟩
      have h1 := hxle {i}
      have hrk1 : (matroidRank V {i} : ℝ) ≤ 1 := by
        exact_mod_cast matroidRank_le_card V {i}
      simpa using h1.trans hrk1
    by_cases hfrac_ne : (Finset.univ.filter (fun i => 0 < x i ∧ x i < 1)).Nonempty
    · rcases hfrac_ne with ⟨u, hu_mem⟩
      have hu : 0 < x u ∧ x u < 1 := (Finset.mem_filter.mp hu_mem).2
      rcases exists_unseparated_frac_pair V hxle hxuniv hx01_bd hu with
        ⟨v, hvu, hv, hunsep⟩
      have huv : u ≠ v := hvu.symm
      rcases perturb_ray_step V hx0 hxle hxuniv huv hu hv hunsep with
        ⟨t_plus, ht_plus_pos, hx_plus_0, hx_plus_le, hx_plus_univ, hmeas_plus⟩
      have hunsep_symm :
          ∀ F : Finset (Fin n), ∑ i ∈ F, x i = (matroidRank V F : ℝ) → (v ∈ F ↔ u ∈ F) :=
        fun F hF => (hunsep F hF).symm
      rcases perturb_ray_step V hx0 hxle hxuniv hvu hv hu hunsep_symm with
        ⟨t_minus, ht_minus_pos, hx_minus_0, hx_minus_le, hx_minus_univ, hmeas_minus⟩
      let x_plus : Fin n → ℝ :=
        fun i => x i + t_plus * (if i = u then 1 else if i = v then -1 else 0)
      let x_minus : Fin n → ℝ :=
        fun i => x i + t_minus * (if i = v then 1 else if i = u then -1 else 0)
      have hplus_mem : x_plus ∈ convexHull ℝ (matroidBases V) :=
        ih x_plus (Nat.lt_succ_iff.mp (lt_of_lt_of_le hmeas_plus hM))
          hx_plus_0 hx_plus_le hx_plus_univ
      have hminus_mem : x_minus ∈ convexHull ℝ (matroidBases V) :=
        ih x_minus (Nat.lt_succ_iff.mp (lt_of_lt_of_le hmeas_minus hM))
          hx_minus_0 hx_minus_le hx_minus_univ
      have hsum_pos : 0 < t_plus + t_minus := add_pos ht_plus_pos ht_minus_pos
      set α : ℝ := t_minus / (t_plus + t_minus)
      set β : ℝ := t_plus / (t_plus + t_minus)
      have hα0 : 0 ≤ α := div_nonneg ht_minus_pos.le hsum_pos.le
      have hβ0 : 0 ≤ β := div_nonneg ht_plus_pos.le hsum_pos.le
      have hαβ : α + β = 1 := by
        dsimp [α, β]
        rw [← add_div, add_comm t_minus t_plus, div_self hsum_pos.ne']
      have hcomb : α • x_plus + β • x_minus = x := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x_plus, x_minus, α, β]
        by_cases hiu : i = u
        · subst hiu
          simp only [↓reduceIte, hvu.symm]
          field_simp [hsum_pos.ne']
          ring
        · by_cases hiv : i = v
          · subst hiv
            simp only [↓reduceIte, hiu]
            field_simp [hsum_pos.ne']
            ring
          · simp only [hiu, hiv, ↓reduceIte, mul_zero, add_zero]
            field_simp [hsum_pos.ne']
            ring
      rw [← hcomb]
      exact (convex_convexHull ℝ (matroidBases V)) hplus_mem hminus_mem hα0 hβ0 hαβ
    · rw [Finset.not_nonempty_iff_eq_empty] at hfrac_ne
      have hx01 : ∀ i, x i = 0 ∨ x i = 1 := by
        intro i
        by_cases hxi0 : x i = 0
        · exact Or.inl hxi0
        · right
          have hpos : 0 < x i := lt_of_le_of_ne (hx01_bd i).1 (Ne.symm hxi0)
          by_contra hne1
          have hlt1 : x i < 1 := lt_of_le_of_ne (hx01_bd i).2 hne1
          have hmem : i ∈ Finset.univ.filter (fun k => 0 < x k ∧ x k < 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hlt1⟩
          rw [hfrac_ne] at hmem
          exact Finset.notMem_empty i hmem
      exact subset_convexHull ℝ (matroidBases V) ⟨hx01, hxle, hxuniv⟩

/-- **Edmonds' Independence-Polytope Domination by Convex Hull of Bases
(`indep_polytope_le_convex_bases`):**
Every vector `ℓ ≥ 0` satisfying `∀ F, ∑ i ∈ F, ℓ i ≤ matroidRank V F` is coordinatewise dominated
by some `ℓ' ∈ convexHull ℝ (matroidBases V)`. -/
theorem indep_polytope_le_convex_bases (V : Submodule ℝ (Fin n → ℝ))
    (ℓ : Fin n → ℝ) (hℓ0 : ∀ i, 0 ≤ ℓ i)
    (hℓ_rk : ∀ F : Finset (Fin n), ∑ i ∈ F, ℓ i ≤ (matroidRank V F : ℝ)) :
    ∃ ℓ' ∈ convexHull ℝ (matroidBases V), ∀ i : Fin n, ℓ i ≤ ℓ' i := by
  rcases exists_base_polytope_superset V ℓ hℓ0 hℓ_rk with ⟨ℓ', hle, h0', hrk', huniv'⟩
  exact ⟨ℓ', base_polytope_mem_convexHull_bases V ℓ' h0' hrk' huniv', hle⟩

/-- Alias `indep_le_convex_bases` for `indep_polytope_le_convex_bases`. -/
theorem indep_le_convex_bases (V : Submodule ℝ (Fin n → ℝ))
    (ℓ : Fin n → ℝ) (hℓ0 : ∀ i, 0 ≤ ℓ i)
    (hℓ_rk : ∀ F : Finset (Fin n), ∑ i ∈ F, ℓ i ≤ (matroidRank V F : ℝ)) :
    ∃ ℓ' ∈ convexHull ℝ (matroidBases V), ∀ i : Fin n, ℓ i ≤ ℓ' i :=
  indep_polytope_le_convex_bases V ℓ hℓ0 hℓ_rk

/-- Every `{0, 1}` base `b ∈ matroidBases V` satisfies `HasTorusMargins V b` directly (with `z = 0`),
since `V|_B : V → (B → ℝ)` is surjective on `B = {i | b i = 1}`. -/
theorem hasTorusMargins_of_matroid_base (V : Submodule ℝ (Fin n → ℝ))
    {b : Fin n → ℝ} (hb : b ∈ matroidBases V) :
    HasTorusMargins V b := by
  classical
  rcases hb with ⟨hb01, hb_rk, _⟩
  let B : Finset (Fin n) := Finset.univ.filter (fun i => b i = 1)
  have hsum_B : ∑ i ∈ B, b i = (B.card : ℝ) := by
    have hcongr : ∀ i ∈ B, b i = 1 := fun i hi => (Finset.mem_filter.mp hi).2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrk_B : matroidRank V B = B.card := by
    have hge : (B.card : ℝ) ≤ (matroidRank V B : ℝ) := hsum_B ▸ hb_rk B
    have hge_nat : B.card ≤ matroidRank V B := by exact_mod_cast hge
    exact le_antisymm (matroidRank_le_card V B) hge_nat
  have htop : V.map (restrictToF B) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_coe]
    exact hrk_B
  intro x₀
  have hmem : (fun j : B => (1 / 2 : ℝ) - x₀ j.1) ∈ V.map (restrictToF B) := by
    rw [htop]; trivial
  rcases Submodule.mem_map.mp hmem with ⟨v, hvV, hv_eq⟩
  refine ⟨v, hvV, 0, ?_⟩
  intro i
  simp only [Pi.zero_apply, Int.cast_zero, add_zero]
  rcases hb01 i with hi0 | hi1
  · rw [hi0, zero_div]
    exact dist1_nonneg _
  · have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩
    have hvi : v i = 1 / 2 - x₀ i := congrFun hv_eq ⟨i, hiB⟩
    have hsum : x₀ i + v i = 1 / 2 := by linarith
    rw [hi1, hsum]
    exact le_dist1_of_Icc (by norm_num) (by norm_num) (by norm_num)

end EdmondsMatroid

/-! ## §3  Lemma L3+ (`TorusPoints.lean` — Parallel-Class Contraction) -/

section LemmaL3Plus

variable {n : ℕ}

/-- The contracted subspace `V' = {x ∈ V | ∀ i ∈ C, x i = 0}` corresponding to the matroid
contraction `M(V) / C`. -/
def contractSubspace (V : Submodule ℝ (Fin n → ℝ)) (C : Finset (Fin n)) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {x | x ∈ V ∧ ∀ i ∈ C, x i = 0}
  zero_mem' := ⟨V.zero_mem, fun _ _ => rfl⟩
  add_mem' hx hy := ⟨V.add_mem hx.1 hy.1, fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩
  smul_mem' c _ hx := ⟨V.smul_mem c hx.1, fun i hi => by simp [hx.2 i hi]⟩

@[simp]
theorem mem_contractSubspace {V : Submodule ℝ (Fin n → ℝ)} {C : Finset (Fin n)} {x : Fin n → ℝ} :
    x ∈ contractSubspace V C ↔ x ∈ V ∧ ∀ i ∈ C, x i = 0 := Iff.rfl

theorem contractSubspace_le (V : Submodule ℝ (Fin n → ℝ)) (C : Finset (Fin n)) :
    contractSubspace V C ≤ V :=
  fun _ hx => hx.1

/-- **Exact Matroid Contraction Rank Identity (`matroidRank_contractSubspace`):**
For every subspace `V` and subsets `C, G : Finset (Fin n)`,
`matroidRank (contractSubspace V C) G + matroidRank V C = matroidRank V (G ∪ C)`. -/
theorem matroidRank_contractSubspace (V : Submodule ℝ (Fin n → ℝ)) (C G : Finset (Fin n)) :
    matroidRank (contractSubspace V C) G + matroidRank V C = matroidRank V (G ∪ C) := by
  have hrn_contract : ∀ F : Finset (Fin n),
      matroidRank V F + Module.finrank ℝ (contractSubspace V F) = Module.finrank ℝ V := by
    intro F
    have h := LinearMap.finrank_range_add_finrank_ker ((restrictToF F).domRestrict V)
    rw [LinearMap.range_domRestrict] at h
    let e : LinearMap.ker ((restrictToF F).domRestrict V) ≃ₗ[ℝ] contractSubspace V F := {
      toFun := fun x => ⟨x.1.1, x.1.2, fun i hi => by
        have hx0 := LinearMap.mem_ker.mp x.2
        exact congrFun hx0 ⟨i, hi⟩⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
        rw [LinearMap.mem_ker]
        ext ⟨i, hi⟩
        exact y.2.2 i hi⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    rw [e.finrank_eq] at h
    exact h
  have hker_G :
      Module.finrank ℝ (LinearMap.ker ((restrictToF G).domRestrict (contractSubspace V C))) =
        Module.finrank ℝ (contractSubspace V (G ∪ C)) := by
    let e : LinearMap.ker ((restrictToF G).domRestrict (contractSubspace V C)) ≃ₗ[ℝ]
        contractSubspace V (G ∪ C) := {
      toFun := fun x => ⟨x.1.1, x.1.2.1, fun i hi => by
        rcases Finset.mem_union.mp hi with hiG | hiC
        · exact congrFun (LinearMap.mem_ker.mp x.2) ⟨i, hiG⟩
        · exact x.1.2.2 i hiC⟩
      invFun := fun y => ⟨⟨y.1, y.2.1, fun i hiC => y.2.2 i (Finset.mem_union_right G hiC)⟩, by
        rw [LinearMap.mem_ker]
        ext ⟨i, hiG⟩
        exact y.2.2 i (Finset.mem_union_left C hiG)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    exact e.finrank_eq
  have hrn_sub := LinearMap.finrank_range_add_finrank_ker
    ((restrictToF G).domRestrict (contractSubspace V C))
  rw [LinearMap.range_domRestrict, hker_G] at hrn_sub
  have hC := hrn_contract C
  have hGC := hrn_contract (G ∪ C)
  unfold matroidRank at *
  omega

/-- Subspace-element form of **Lemma L3+ (`lemma_L3_plus_in_subspace`)**:
Given a subset `C : Finset (Fin n)` of size `k`, `LRC k`, a vector `v_m ∈ V` and nonzero scalar `d`
such that `v_m i = d * m i` on `C` for pairwise distinct positive integers `m : Fin n → ℕ` on `C`,
and `HasTorusMargins` on `contractSubspace V C` for `ℓ` outside `C`, there exists `θ ∈ V` with
`1 / (k + 1) ≤ dist1 (θ i)` for `i ∈ C` and `ℓ i / 2 ≤ dist1 (θ i)` for `i ∉ C`. -/
theorem lemma_L3_plus_in_subspace (V : Submodule ℝ (Fin n → ℝ))
    (C : Finset (Fin n)) {k : ℕ} (hk : C.card = k) (hLRC : LRC k)
    (m : Fin n → ℕ) (hm_pos : ∀ i ∈ C, 0 < m i) (hm_inj : Set.InjOn m (C : Set (Fin n)))
    {v_m : Fin n → ℝ} (hvm_V : v_m ∈ V) {d : ℝ} (hd : d ≠ 0)
    (hvm_C : ∀ i ∈ C, v_m i = d * (m i : ℝ))
    (ℓ : Fin n → ℝ)
    (htorus : HasTorusMargins (contractSubspace V C) (fun i => if i ∈ C then 0 else ℓ i)) :
    ∃ θ ∈ V,
      (∀ i ∈ C, 1 / ((k : ℝ) + 1) ≤ dist1 (θ i)) ∧
      (∀ i ∉ C, ℓ i / 2 ≤ dist1 (θ i)) := by
  have hcard_img : (C.image m).card = k := by
    rw [Finset.card_image_of_injOn hm_inj, hk]
  have hpos_img : ∀ a ∈ C.image m, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    exact hm_pos i hi
  rcases hLRC (C.image m) hcard_img hpos_img with ⟨t_star, ht_star⟩
  let y₀ : Fin n → ℝ := (t_star / d) • v_m
  have hy₀_V : y₀ ∈ V := V.smul_mem (t_star / d) hvm_V
  have hy₀_C : ∀ i ∈ C, 1 / ((k : ℝ) + 1) ≤ dist1 (y₀ i) := by
    intro i hi
    have hval : y₀ i = t_star * (m i : ℝ) := by
      simp only [y₀, Pi.smul_apply, smul_eq_mul, hvm_C i hi]
      field_simp [hd]
    rw [hval]
    exact ht_star (m i) (Finset.mem_image_of_mem m hi)
  rcases htorus y₀ with ⟨x', hx'_mem, z, hx'_dist⟩
  rcases mem_contractSubspace.mp hx'_mem with ⟨hx'_V, hx'_C0⟩
  refine ⟨y₀ + x', V.add_mem hy₀_V hx'_V, ?_, ?_⟩
  · intro i hi
    simp only [Pi.add_apply, hx'_C0 i hi, add_zero]
    exact hy₀_C i hi
  · intro i hi
    have h := hx'_dist i
    simp only [hi, ↓reduceIte] at h
    have hdist_eq : dist1 (y₀ i + x' i + (z i : ℝ)) = dist1 ((y₀ + x') i) :=
      dist1_add_int (y₀ i + x' i) (z i)
    rwa [hdist_eq] at h

/-- **Lemma L3+ (`lemma_L3_plus`):**
Under the hypotheses of `lemma_L3_plus_in_subspace`, produces `θ ∈ V + ℤⁿ` (specifically with
representative in `V` as well) satisfying `1 / (k + 1) ≤ dist1 (θ i)` on `C` and
`ℓ i / 2 ≤ dist1 (θ i)` outside `C`. -/
theorem lemma_L3_plus (V : Submodule ℝ (Fin n → ℝ))
    (C : Finset (Fin n)) {k : ℕ} (hk : C.card = k) (hLRC : LRC k)
    (m : Fin n → ℕ) (hm_pos : ∀ i ∈ C, 0 < m i) (hm_inj : Set.InjOn m (C : Set (Fin n)))
    {v_m : Fin n → ℝ} (hvm_V : v_m ∈ V) {d : ℝ} (hd : d ≠ 0)
    (hvm_C : ∀ i ∈ C, v_m i = d * (m i : ℝ))
    (ℓ : Fin n → ℝ)
    (htorus : HasTorusMargins (contractSubspace V C) (fun i => if i ∈ C then 0 else ℓ i)) :
    ∃ θ : Fin n → ℝ,
      (∃ v ∈ V, ∃ z : Fin n → ℤ, θ = v + fun i => (z i : ℝ)) ∧
      (∀ i ∈ C, 1 / ((k : ℝ) + 1) ≤ dist1 (θ i)) ∧
      (∀ i ∉ C, ℓ i / 2 ≤ dist1 (θ i)) := by
  rcases lemma_L3_plus_in_subspace V C hk hLRC m hm_pos hm_inj hvm_V hd hvm_C ℓ htorus with
    ⟨θ, hθV, hC, hout⟩
  exact ⟨θ, ⟨θ, hθV, 0, by ext i; simp⟩, hC, hout⟩

/-- Direct bridge from **Lemma L3+** (`lemma_L3_plus_in_subspace`) to
`WeightedRounding.theorem_G_T3w`: combining `LRC k` on parallel class `C` (`v i = d * m i` on `C`),
`HasTorusMargins` on `contractSubspace V C` for `flagMargin`, and rounding at `R ≤ R_δ` refutes
`IsCounterexample v`. -/
theorem theorem_G_T3w_of_L3_plus {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (hq2 : ∀ i, q i ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun i => (v i : ℝ)) ∈ V)
    (S C : Finset (Fin n)) (hdisj : Disjoint S C)
    {k : ℕ} (hk : C.card = k) (hLRC : LRC k)
    (m : Fin n → ℕ) (hm_pos : ∀ i ∈ C, 0 < m i) (hm_inj : Set.InjOn m (C : Set (Fin n)))
    {d : ℝ} (hd : d ≠ 0) (hv_C : ∀ i ∈ C, (v i : ℝ) = d * (m i : ℝ))
    {R R_δ : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (htorus : HasTorusMargins (contractSubspace V C)
      (fun i => if i ∈ C then 0 else
        flagMargin q hq (V ⊓ wOrthogonal q (fun j => (v j : ℝ))) S
          (1 / ((n : ℝ) + 1)) R_δ i))
    (hC_bud : C.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1))
    (hS_bud : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun i => (z i : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun i => (v i : ℝ)) (θ - fun i => (z i : ℝ))) ≤ R ^ 2) :
    False := by
  set L := V ⊓ wOrthogonal q (fun j => (v j : ℝ))
  set g : ℝ := 1 / ((n : ℝ) + 1)
  rcases lemma_L3_plus_in_subspace V C hk hLRC m hm_pos hm_inj hvV hd hv_C
    (flagMargin q hq L S g R_δ) htorus with ⟨θ, hθV, hθ_C, hθ_out⟩
  refine theorem_G_T3w hv q hq hq2 V hvV S C hR0 hRR ⟨θ, hθV, ?_, hθ_C, ?_⟩ hC_bud hS_bud hround
  · intro i hiS hiC
    have h := hθ_out i hiC
    unfold flagMargin at h
    simp only [hiS, ↓reduceIte] at h
    linarith
  · intro i hiS
    have hiC : i ∉ C := Finset.disjoint_left.mp hdisj hiS
    have h := hθ_out i hiC
    unfold flagMargin at h
    simp only [hiS, ↓reduceIte] at h
    linarith

/-- Positive `LonelyRunner.HasLR` conclusion from **Lemma L3+** and `LonelyRunnerPosInt k`. -/
theorem hasLR_of_L3_plus {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    (q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (hq2 : ∀ i, q i ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun i => (v i : ℝ)) ∈ V)
    (S C : Finset (Fin n)) (hdisj : Disjoint S C)
    {k : ℕ} (hk : C.card = k) (hposInt : LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)))
    (m : Fin n → ℕ) (hm_pos : ∀ i ∈ C, 0 < m i) (hm_inj : Set.InjOn m (C : Set (Fin n)))
    {d : ℝ} (hd : d ≠ 0) (hv_C : ∀ i ∈ C, (v i : ℝ) = d * (m i : ℝ))
    {R R_δ : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (htorus : HasTorusMargins (contractSubspace V C)
      (fun i => if i ∈ C then 0 else
        flagMargin q hq (V ⊓ wOrthogonal q (fun j => (v j : ℝ))) S
          (1 / ((n : ℝ) + 1)) R_δ i))
    (hC_bud : C.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1))
    (hS_bud : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun i => (z i : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun i => (v i : ℝ)) (θ - fun i => (z i : ℝ))) ≤ R ^ 2) :
    HasLR v := by
  by_contra hnot
  exact theorem_G_T3w_of_L3_plus ⟨hv_pos, hnot⟩ q hq hq2 V hvV S C hdisj hk
    (lrc_of_lonelyRunnerPosInt hposInt) m hm_pos hm_inj hd hv_C hR0 hRR htorus hC_bud hS_bud hround

end LemmaL3Plus

end TorusPoints

/-! ## §4  `Lemma R++` (`RppBound.lean` §1–§2): Projection Subtraction, Concavity, & Certificates -/

section RppCore

open WeightedRounding

section MatrixProjection

variable {n : ℕ}

/-- Rank-one orthogonal projection matrix `(1 / W) • u uᵀ`. -/
noncomputable def rankOneProj (W : ℝ) (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / W) • Matrix.of (fun i j => u i * u j)

/-- Residual matrix `Pm - u uᵀ / W` where `W = ∑ k, (u k)^2`. -/
noncomputable def projDiff (Pm : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Pm - rankOneProj (∑ k : Fin n, (u k) ^ 2) u

theorem rankOneProj_transpose (W : ℝ) (u : Fin n → ℝ) :
    (rankOneProj W u).transpose = rankOneProj W u := by
  ext i j
  simp [rankOneProj, Matrix.transpose_apply, mul_comm]

theorem projDiff_transpose (Pm : Matrix (Fin n) (Fin n) ℝ) (hSymm : Pm.transpose = Pm)
    (u : Fin n → ℝ) :
    (projDiff Pm u).transpose = projDiff Pm u := by
  unfold projDiff
  rw [Matrix.transpose_sub, hSymm, rankOneProj_transpose]

theorem rankOneProj_mulVec (W : ℝ) (u x : Fin n → ℝ) :
    (rankOneProj W u).mulVec x = ((dotProduct u x) / W) • u := by
  ext i
  simp only [rankOneProj, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, Matrix.of_apply]
  calc
    ∑ j : Fin n, ((1 / W) * (u i * u j)) * x j
        = (1 / W) * (u i * ∑ j : Fin n, u j * x j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = ((∑ j : Fin n, u j * x j) / W) * u i := by ring

theorem rankOneProj_mul_self (u : Fin n → ℝ) (hW : ∑ k : Fin n, (u k) ^ 2 ≠ 0) :
    rankOneProj (∑ k : Fin n, (u k) ^ 2) u * rankOneProj (∑ k : Fin n, (u k) ^ 2) u =
      rankOneProj (∑ k : Fin n, (u k) ^ 2) u := by
  set W : ℝ := ∑ k : Fin n, (u k) ^ 2
  ext i j
  simp only [rankOneProj, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have hsum :
      ∑ k : Fin n, ((1 / W) * (u i * u k)) * ((1 / W) * (u k * u j)) =
        (1 / W) ^ 2 * (u i * u j) * W := by
    calc
      ∑ k : Fin n, ((1 / W) * (u i * u k)) * ((1 / W) * (u k * u j))
          = ∑ k : Fin n, ((1 / W) ^ 2 * (u i * u j)) * (u k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = (1 / W) ^ 2 * (u i * u j) * ∑ k : Fin n, (u k) ^ 2 := by
            rw [← Finset.mul_sum]
  rw [hsum]
  field_simp [hW]

theorem mul_rankOneProj_of_mulVec {Pm : Matrix (Fin n) (Fin n) ℝ} (u : Fin n → ℝ)
    (hRange : Pm.mulVec u = u) (W : ℝ) :
    Pm * rankOneProj W u = rankOneProj W u := by
  ext i j
  simp only [rankOneProj, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
  have hi := congrFun hRange i
  simp only [Matrix.mulVec, dotProduct] at hi
  calc
    ∑ k : Fin n, Pm i k * ((1 / W) * (u k * u j))
        = (1 / W) * ((∑ k : Fin n, Pm i k * u k) * u j) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ = (1 / W) * (u i * u j) := by rw [hi]

theorem rankOneProj_mul_of_symm_mulVec {Pm : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : Pm.transpose = Pm) (u : Fin n → ℝ) (hRange : Pm.mulVec u = u) (W : ℝ) :
    rankOneProj W u * Pm = rankOneProj W u := by
  have ht := congrArg Matrix.transpose (mul_rankOneProj_of_mulVec u hRange W)
  rwa [Matrix.transpose_mul, rankOneProj_transpose, hSymm] at ht

/-- `Pm - u uᵀ / W` is idempotent when `Pm` is an orthogonal projection and `u ∈ range Pm`. -/
theorem projDiff_idem {Pm : Matrix (Fin n) (Fin n) ℝ} (hIdem : Pm * Pm = Pm)
    (hSymm : Pm.transpose = Pm) (u : Fin n → ℝ) (hRange : Pm.mulVec u = u)
    (hW : ∑ k : Fin n, (u k) ^ 2 ≠ 0) :
    projDiff Pm u * projDiff Pm u = projDiff Pm u := by
  unfold projDiff
  set W : ℝ := ∑ k : Fin n, (u k) ^ 2
  set P : Matrix (Fin n) (Fin n) ℝ := rankOneProj W u
  calc
    (Pm - P) * (Pm - P) = Pm * Pm - Pm * P - P * Pm + P * P := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      abel
    _ = Pm - P - P + P := by
      rw [hIdem, mul_rankOneProj_of_mulVec u hRange W,
        rankOneProj_mul_of_symm_mulVec hSymm u hRange W, rankOneProj_mul_self u hW]
    _ = Pm - P := by abel

/-- Range characterization: `(Pm - u uᵀ / W) x = x` iff `Pm x = x` and `u ⬝ᵥ x = 0`. -/
theorem projDiff_mulVec_eq_self_iff {Pm : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : Pm * Pm = Pm) (hSymm : Pm.transpose = Pm) (u : Fin n → ℝ)
    (hRange : Pm.mulVec u = u) (hW : ∑ k : Fin n, (u k) ^ 2 ≠ 0) (x : Fin n → ℝ) :
    (projDiff Pm u).mulVec x = x ↔ Pm.mulVec x = x ∧ dotProduct u x = 0 := by
  set W : ℝ := ∑ k : Fin n, (u k) ^ 2
  have hPi_self : ∀ y : Fin n → ℝ, Pm.mulVec (Pm.mulVec y) = Pm.mulVec y := by
    intro y
    rw [Matrix.mulVec_mulVec, hIdem]
  constructor
  · intro hx
    have hx_eq : Pm.mulVec x - ((dotProduct u x) / W) • u = x := by
      simpa [projDiff, Matrix.sub_mulVec, rankOneProj_mulVec] using hx
    have h1 : Pm.mulVec x = x := by
      have hPi_x := congrArg (Pm.mulVec) hx_eq
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hPi_self x, hRange] at hPi_x
      rw [hPi_x] at hx_eq
      exact hx_eq
    have h2 : dotProduct u x = 0 := by
      have hdot := congrArg (dotProduct u) hx_eq
      have huPm : dotProduct u (Pm.mulVec x) = dotProduct u x := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm, hRange]
      have huu : dotProduct u u = W := by
        simp [dotProduct, W, sq]
      rw [dotProduct_sub, dotProduct_smul, huPm, huu, smul_eq_mul, div_mul_cancel₀ _ hW] at hdot
      linarith
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    simp [projDiff, Matrix.sub_mulVec, rankOneProj_mulVec, h1, h2]

/-- Exact diagonal formula: `(Pm - u uᵀ / W)_{ii} = Pm_{ii} - w_i / W` with `w_i = u_i²`. -/
theorem projDiff_diag_eq (Pm : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (i : Fin n) :
    projDiff Pm u i i = Pm i i - (u i) ^ 2 / ∑ k : Fin n, (u k) ^ 2 := by
  simp only [projDiff, rankOneProj, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply]
  ring

/-- Nonnegativity of diagonal entries for any idempotent symmetric matrix `M`. -/
theorem diag_nonneg_of_idem_symm {M : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : M * M = M) (hSymm : M.transpose = M) (i : Fin n) : 0 ≤ M i i := by
  have hii := congrFun (congrFun hIdem i) i
  rw [Matrix.mul_apply] at hii
  have hsq : ∑ k : Fin n, M i k * M k i = ∑ k : Fin n, (M i k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hki : M k i = M i k := by
      have := congrFun (congrFun hSymm i) k
      simpa [Matrix.transpose_apply] using this
    rw [hki, sq]
  rw [← hii, hsq]
  exact Finset.sum_nonneg fun k _ => sq_nonneg (M i k)

/-- Upper bound `M_{ii} ≤ 1` for any idempotent symmetric matrix `M`. -/
theorem diag_le_one_of_idem_symm {M : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : M * M = M) (hSymm : M.transpose = M) (i : Fin n) : M i i ≤ 1 := by
  have hii := congrFun (congrFun hIdem i) i
  rw [Matrix.mul_apply] at hii
  have hsq : ∑ k : Fin n, M i k * M k i = ∑ k : Fin n, (M i k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hki : M k i = M i k := by
      have := congrFun (congrFun hSymm i) k
      simpa [Matrix.transpose_apply] using this
    rw [hki, sq]
  have hterm : (M i i) ^ 2 ≤ M i i := by
    calc
      (M i i) ^ 2 ≤ ∑ k : Fin n, (M i k) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (M i k)) (Finset.mem_univ i)
      _ = M i i := by rw [← hsq, hii]
  nlinarith

/-- Nonnegativity `h_i = Pm_{ii} - w_i / W ≥ 0` from idempotence and symmetry of `Pm - u uᵀ / W`. -/
theorem projDiff_diag_nonneg {Pm : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : Pm * Pm = Pm) (hSymm : Pm.transpose = Pm) (u : Fin n → ℝ)
    (hRange : Pm.mulVec u = u) (hW : 0 < ∑ k : Fin n, (u k) ^ 2) (i : Fin n) :
    0 ≤ Pm i i - (u i) ^ 2 / ∑ k : Fin n, (u k) ^ 2 := by
  rw [← projDiff_diag_eq Pm u i]
  exact diag_nonneg_of_idem_symm (projDiff_idem hIdem hSymm u hRange hW.ne')
    (projDiff_transpose Pm hSymm u) i

/-- Trace identity `∑_i h_i = trace(Pm) - 1`. -/
theorem projDiff_trace_eq (Pm : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (hW : ∑ k : Fin n, (u k) ^ 2 ≠ 0) :
    ∑ i : Fin n, (Pm i i - (u i) ^ 2 / ∑ k : Fin n, (u k) ^ 2) = Matrix.trace Pm - 1 := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self hW]
  rfl

/-- Helper linear map on `EuclideanSpace ℝ (Fin n)` induced by a matrix `P`. -/
noncomputable def matrixEucLin (P : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (P.mulVec x.ofLp)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec_smul]

/-- Uniqueness of orthogonal projection in a real inner product space. -/
theorem eq_starProjection_of_mem_of_perp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {x p : E}
    (hp : p ∈ K) (hperp : ∀ z ∈ K, inner ℝ z (x - p) = 0) :
    p = K.starProjection x := by
  set q : E := K.starProjection x
  have hq : q ∈ K := Submodule.starProjection_apply_mem K x
  have hq_perp : ∀ z ∈ K, inner ℝ z (x - q) = 0 := fun z hz =>
    (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x) z hz
  have hdiff_mem : p - q ∈ K := K.sub_mem hp hq
  have hdiff_inner : inner ℝ (p - q) (p - q) = 0 := by
    have h1 := hperp (p - q) hdiff_mem
    have h2 := hq_perp (p - q) hdiff_mem
    rw [inner_sub_right] at h1 h2
    rw [inner_sub_right]
    linarith
  have hnorm : ‖p - q‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hdiff_inner
  have hpq : p - q = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  exact sub_eq_zero.mp hpq

/-- An idempotent symmetric matrix acts on `EuclideanSpace ℝ (Fin n)` as the orthogonal projection
onto its range, and its matrix trace equals the rank of that range. -/
theorem trace_orthProj_eq_finrank {P : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : P * P = P) (hSymm : P.transpose = P) :
    Matrix.trace P = (Module.finrank ℝ (LinearMap.range (matrixEucLin P)) : ℝ) := by
  set T := matrixEucLin P
  set K := LinearMap.range T
  have hT_idem : ∀ x : EuclideanSpace ℝ (Fin n), T (T x) = T x := by
    intro x
    ext i
    change (P.mulVec (P.mulVec x.ofLp)) i = (P.mulVec x.ofLp) i
    rw [Matrix.mulVec_mulVec, hIdem]
  have hT_symm : ∀ x y : EuclideanSpace ℝ (Fin n), inner ℝ (T x) y = inner ℝ x (T y) := by
    intro x y
    calc
      inner ℝ (T x) y
          = ∑ i : Fin n, y.ofLp i * ∑ j : Fin n, P i j * x.ofLp j := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [T, matrixEucLin, Matrix.mulVec, dotProduct]
      _ = ∑ i : Fin n, ∑ j : Fin n, P i j * x.ofLp j * y.ofLp i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, ∑ i : Fin n, P i j * x.ofLp j * y.ofLp i := Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin n, P j i * y.ofLp i) * x.ofLp j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hij : P i j = P j i := by
              have := congrFun (congrFun hSymm j) i
              simpa [Matrix.transpose_apply] using this
            rw [hij]
            ring
      _ = inner ℝ x (T y) := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [T, matrixEucLin, Matrix.mulVec, dotProduct]
  have hT_proj : ∀ x : EuclideanSpace ℝ (Fin n), T x = K.starProjection x := by
    intro x
    refine eq_starProjection_of_mem_of_perp K ⟨x, rfl⟩ ?_
    rintro z ⟨y, rfl⟩
    rw [hT_symm, map_sub, inner_sub_right, hT_idem]
    simp
  have hdiag : ∀ i : Fin n,
      inner ℝ (K.starProjection (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ)) = P i i := by
    intro i
    rw [← hT_proj, EuclideanSpace.inner_single_right]
    simp only [conj_trivial, one_mul]
    change (P.mulVec (EuclideanSpace.single i (1 : ℝ)).ofLp) i = P i i
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
  calc
    Matrix.trace P = ∑ i : Fin n, P i i := rfl
    _ = ∑ i : Fin n, inner ℝ (K.starProjection (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => (hdiag i).symm
    _ = (Module.finrank ℝ K : ℝ) := sum_inner_starProjection_single K

/-- Combined trace-rank identity for `projDiff Pm u`:
`∑_i (Pm_{ii} - w_i / W) = rank(Pm) - 1`. -/
theorem projDiff_trace_eq_finrank_sub_one {Pm : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : Pm * Pm = Pm) (hSymm : Pm.transpose = Pm) (u : Fin n → ℝ)
    (hW : ∑ k : Fin n, (u k) ^ 2 ≠ 0) :
    ∑ i : Fin n, (Pm i i - (u i) ^ 2 / ∑ k : Fin n, (u k) ^ 2) =
      (Module.finrank ℝ (LinearMap.range (matrixEucLin Pm)) : ℝ) - 1 := by
  rw [projDiff_trace_eq Pm u hW, trace_orthProj_eq_finrank hIdem hSymm]

end MatrixProjection

section SubmoduleProjection

variable {n : ℕ}

/-- **Euclidean projection decomposition onto `K ∩ u^⊥`:**
If `u ∈ K` (`u ≠ 0`) in a real inner product space `E`, then
`(K ⊓ (Submodule.span ℝ {u})ᗮ).starProjection x = K.starProjection x - (inner ℝ u x / ‖u‖ ^ 2) • u`. -/
theorem starProjection_inf_orthogonal_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    {u : E} (huK : u ∈ K) (hu0 : u ≠ 0)
    [(K ⊓ (Submodule.span ℝ {u})ᗮ).HasOrthogonalProjection]
    (x : E) :
    (K ⊓ (Submodule.span ℝ {u})ᗮ).starProjection x =
      K.starProjection x - (inner ℝ u x / ‖u‖ ^ 2) • u := by
  set L : Submodule ℝ E := K ⊓ (Submodule.span ℝ {u})ᗮ
  set pK : E := K.starProjection x
  set c : ℝ := inner ℝ u x / ‖u‖ ^ 2
  set pL : E := pK - c • u
  have hu_norm_sq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
  have hu_inner_pK : inner ℝ u pK = inner ℝ u x := by
    have h := (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x) u huK
    rw [inner_sub_right] at h
    linarith
  have hpL_mem : pL ∈ L := by
    refine ⟨K.sub_mem (Submodule.starProjection_apply_mem K x) (K.smul_mem c huK), ?_⟩
    change pL ∈ (Submodule.span ℝ {u})ᗮ
    rw [Submodule.mem_orthogonal]
    intro z hz
    rcases Submodule.mem_span_singleton.mp hz with ⟨a, rfl⟩
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu_inner_pK]
    simp only [c]
    rw [div_mul_cancel₀ _ hu_norm_sq_ne, sub_self, mul_zero]
  have hpL_perp : ∀ z ∈ L, inner ℝ z (x - pL) = 0 := by
    intro z hz
    have hzK : z ∈ K := hz.1
    have hzu : inner ℝ z u = 0 := by
      have h := (Submodule.mem_orthogonal _ _).mp hz.2 u (Submodule.mem_span_singleton_self u)
      rwa [real_inner_comm]
    have hz_x_pK : inner ℝ z (x - pK) = 0 :=
      (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x) z hzK
    have heq : x - pL = (x - pK) + c • u := by
      dsimp only [pL]
      abel
    rw [heq, inner_add_right, hz_x_pK, zero_add, real_inner_smul_right, hzu, mul_zero]
  exact (eq_starProjection_of_mem_of_perp L hpL_mem hpL_perp).symm

private theorem starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K₁ K₂ : Submodule ℝ E} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (hK : K₁ = K₂) (x : E) : K₁.starProjection x = K₂.starProjection x := by
  refine eq_starProjection_of_mem_of_perp K₂ ?_ ?_
  · rw [← hK]; exact Submodule.starProjection_apply_mem K₁ x
  · intro z hz
    rw [← hK] at hz
    exact (Submodule.mem_orthogonal K₁ _).mp (Submodule.sub_starProjection_mem_orthogonal x) z hz

/-- Exact diagonal decomposition of `L = K ⊓ (ℝ ∙ u)ᗮ` in `EuclideanSpace ℝ (Fin n)`. -/
theorem diag_starProjection_inf_orthogonal_singleton
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n)} (huK : u ∈ K) (hu0 : u ≠ 0) (i : Fin n) :
    inner ℝ ((K ⊓ (Submodule.span ℝ {u})ᗮ).starProjection (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ)) =
      inner ℝ (K.starProjection (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ)) -
        (u.ofLp i) ^ 2 / ‖u‖ ^ 2 := by
  have hproj := starProjection_inf_orthogonal_singleton K huK hu0 (EuclideanSpace.single i (1 : ℝ))
  rw [hproj, inner_sub_left, real_inner_smul_left]
  simp_rw [EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul]
  ring

/-- Trace identity for `L = K ⊓ (ℝ ∙ u)ᗮ`: `∑ i, h_i = dim K - 1`. -/
theorem sum_diag_starProjection_inf_orthogonal_singleton
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n)} (huK : u ∈ K) (hu0 : u ≠ 0) :
    ∑ i : Fin n,
        inner ℝ ((K ⊓ (Submodule.span ℝ {u})ᗮ).starProjection (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ)) =
      (Module.finrank ℝ K : ℝ) - 1 := by
  simp_rw [diag_starProjection_inf_orthogonal_singleton K huK hu0]
  rw [Finset.sum_sub_distrib, sum_inner_starProjection_single K, ← Finset.sum_div]
  have hnorm_sq : ∑ i : Fin n, (u.ofLp i) ^ 2 = ‖u‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq u
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hnorm_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
  rw [hnorm_sq, div_self hnorm_ne]

/-- Exact subspace equality under the weighted isometry `weightEquiv`:
`Φ(V ⊓ wOrthogonal q v) = Φ(V) ⊓ (ℝ ∙ Φ(v))ᗮ`. -/
theorem weightedSubspace_inf_wOrthogonal (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    weightedSubspace q hq (V ⊓ wOrthogonal q v) =
      weightedSubspace q hq V ⊓ (Submodule.span ℝ {weightEquiv q hq v})ᗮ := by
  ext z
  simp only [weightedSubspace, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨x, ⟨hxV, hxv⟩, rfl⟩
    refine ⟨⟨x, hxV, rfl⟩, fun y hy => ?_⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [real_inner_smul_left]
    change c * inner ℝ (weightEquiv q hq v) (weightEquiv q hq x) = 0
    rw [← wInner_eq_inner q hq v x]
    have hx_orth : wInner q v x = 0 := hxv
    rw [hx_orth, mul_zero]
  · rintro ⟨⟨x, hxV, rfl⟩, hz⟩
    refine ⟨x, ⟨hxV, ?_⟩, rfl⟩
    show wInner q v x = 0
    rw [wInner_eq_inner q hq]
    exact hz (weightEquiv q hq v) (Submodule.mem_span_singleton_self _)

/-- **Lemma R++ Leverage Decomposition (`leverageScore_projOff_eq`):**
For `v ∈ V` (`v ≠ 0`) and positive weights `q`, with `w_k = v_k² / q_k` and `W = ∑ i, w_i`,
the leverage scores of `L = V ⊓ wOrthogonal q v` satisfy
`h_k(L) = h_k(V) - w_k / W`. -/
theorem leverageScore_projOff_eq (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V) (hv0 : v ≠ 0) (k : Fin n) :
    leverageScore q hq (V ⊓ wOrthogonal q v) k =
      leverageScore q hq V k - ((v k) ^ 2 / q k) / ∑ i : Fin n, (v i) ^ 2 / q i := by
  unfold leverageScore
  rw [starProjection_congr (weightedSubspace_inf_wOrthogonal q hq V v)]
  set K := weightedSubspace q hq V
  set u := weightEquiv q hq v
  have huK : u ∈ K := Submodule.mem_map_of_mem hvV
  have hu0 : u ≠ 0 := by
    intro h
    exact hv0 ((weightEquiv q hq).map_eq_zero_iff.mp h)
  rw [diag_starProjection_inf_orthogonal_singleton K huK hu0 k]
  have huk_sq : (u.ofLp k) ^ 2 = (v k) ^ 2 / q k := by
    rw [weightEquiv_apply, div_pow, Real.sq_sqrt (hq k).le]
  have hu_norm_sq : ‖u‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 / q i := by
    rw [← wNormSq_eq_norm_sq q hq v]
    unfold wNormSq wInner
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [huk_sq, hu_norm_sq]

/-- Trace identity for `L = V ⊓ wOrthogonal q v`: `∑ k, h_k(L) = dim V - 1`. -/
theorem sum_leverageScore_projOff_eq (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V) (hv0 : v ≠ 0) :
    ∑ k : Fin n, leverageScore q hq (V ⊓ wOrthogonal q v) k = (Module.finrank ℝ V : ℝ) - 1 := by
  unfold leverageScore
  have hcongr : ∀ k : Fin n,
      (weightedSubspace q hq (V ⊓ wOrthogonal q v)).starProjection (EuclideanSpace.single k (1 : ℝ)) =
        (weightedSubspace q hq V ⊓ (Submodule.span ℝ {weightEquiv q hq v})ᗮ).starProjection
          (EuclideanSpace.single k (1 : ℝ)) :=
    fun k => starProjection_congr (weightedSubspace_inf_wOrthogonal q hq V v) _
  simp_rw [hcongr]
  set K := weightedSubspace q hq V
  set u := weightEquiv q hq v
  have huK : u ∈ K := Submodule.mem_map_of_mem hvV
  have hu0 : u ≠ 0 := fun h => hv0 ((weightEquiv q hq).map_eq_zero_iff.mp h)
  rw [sum_diag_starProjection_inf_orthogonal_singleton K huK hu0]
  have hfin : Module.finrank ℝ K = Module.finrank ℝ V := LinearEquiv.finrank_map_eq (weightEquiv q hq) V
  rw [hfin]

/-- **Lemma R++ Subset Trace-Subtraction Bound:**
For any `F : Finset (Fin n)`, `v ∈ V` (`v ≠ 0`), and `w_k = v_k² / q_k`, `W = ∑ i, w_i`:
`∑_{k ∈ F} h_k(L) ≤ rank(V|_F) - (∑_{k ∈ F} w_k) / W`. -/
theorem sum_leverageScore_projOff_subset_le (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V) (hv0 : v ≠ 0)
    (F : Finset (Fin n)) :
    ∑ k ∈ F, leverageScore q hq (V ⊓ wOrthogonal q v) k ≤
      (Module.finrank ℝ (V.map (restrictToF F)) : ℝ) -
        (∑ k ∈ F, (v k) ^ 2 / q k) / ∑ i : Fin n, (v i) ^ 2 / q i := by
  have hterm : ∀ k ∈ F,
      leverageScore q hq (V ⊓ wOrthogonal q v) k =
        leverageScore q hq V k - ((v k) ^ 2 / q k) / ∑ i : Fin n, (v i) ^ 2 / q i :=
    fun k _ => leverageScore_projOff_eq q hq V hvV hv0 k
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hsub := sum_leverageScore_subset_le q hq V F
  linarith

/-- Positive scalar invariance of `wOrthogonal` and normalized weight shares `W_F / W`. -/
theorem wOrthogonal_smul_eq (q : Fin n → ℝ) {M : ℝ} (hM : M ≠ 0) (u : Fin n → ℝ) :
    wOrthogonal q (M • u) = wOrthogonal q u := by
  ext x
  show wInner q (M • u) x = 0 ↔ wInner q u x = 0
  rw [wInner_smul_left, mul_eq_zero]
  simp [hM]

theorem weightShare_smul (q : Fin n → ℝ) {M : ℝ} (hM : M ≠ 0) (u : Fin n → ℝ)
    (F : Finset (Fin n)) :
    (∑ k ∈ F, ((M • u) k) ^ 2 / q k) / (∑ i : Fin n, ((M • u) i) ^ 2 / q i) =
      (∑ k ∈ F, (u k) ^ 2 / q k) / (∑ i : Fin n, (u i) ^ 2 / q i) := by
  have hnum : ∑ k ∈ F, ((M • u) k) ^ 2 / q k = M ^ 2 * ∑ k ∈ F, (u k) ^ 2 / q k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hden : ∑ i : Fin n, ((M • u) i) ^ 2 / q i = M ^ 2 * ∑ i : Fin n, (u i) ^ 2 / q i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hnum, hden]
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  rw [mul_div_mul_left _ _ hM2]

end SubmoduleProjection

section ConcavityAndVariance

/-- Normalized coordinate weight `w(t) = t² / (1 + 2t - t²)` on `[0, 1]`. -/
noncomputable def rppW (t : ℝ) : ℝ := t ^ 2 / speedWeight t

/-- Inverse map `t(w) = (w + √(2w² + w)) / (1 + w)` for `w ∈ [0, 1/2]`. -/
noncomputable def rppT (w : ℝ) : ℝ := (w + Real.sqrt (2 * w ^ 2 + w)) / (1 + w)

/-- The R++ metric weight `q` expressed as a function of `w = u² / q(u)`. -/
noncomputable def rppQOfW (w : ℝ) : ℝ := speedWeight (rppT w)

theorem rppW_zero : rppW 0 = 0 := by
  simp [rppW, speedWeight]

theorem rppW_one : rppW 1 = 1 / 2 := by
  norm_num [rppW, speedWeight]

theorem rppT_zero : rppT 0 = 0 := by
  simp [rppT]

theorem rppQOfW_zero : rppQOfW 0 = 1 := by
  simp [rppQOfW, rppT_zero, speedWeight]

theorem rppW_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ rppW t ∧ rppW t ≤ 1 / 2 :=
  ⟨div_nonneg (sq_nonneg t) (speedWeight_pos_of_nonneg ht0 ht1).le,
    sq_div_speedWeight_le_half ht0 ht1⟩

theorem rppW_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : 0 < rppW t :=
  div_pos (sq_pos_of_pos ht0) (speedWeight_pos ht0 ht1)

theorem speedWeight_sub_eq (a b : ℝ) :
    speedWeight b - speedWeight a = (b - a) * (2 - a - b) := by
  unfold speedWeight
  ring

theorem speedWeight_mono_on_Icc {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    speedWeight a ≤ speedWeight b := by
  have h : 0 ≤ (b - a) * (2 - a - b) := mul_nonneg (sub_nonneg.mpr hab) (by linarith)
  linarith [speedWeight_sub_eq a b]

theorem rppW_sub_eq {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    rppW b - rppW a =
      (b - a) * (b + a + 2 * a * b) / (speedWeight a * speedWeight b) := by
  have hqa : speedWeight a ≠ 0 := (speedWeight_pos_of_nonneg ha0 ha1).ne'
  have hqb : speedWeight b ≠ 0 := (speedWeight_pos_of_nonneg hb0 hb1).ne'
  have h1 : rppW b * speedWeight b = b ^ 2 := div_mul_cancel₀ _ hqb
  have h2 : rppW a * speedWeight a = a ^ 2 := div_mul_cancel₀ _ hqa
  rw [eq_div_iff (mul_ne_zero hqa hqb)]
  have hqa_def : speedWeight a = 1 + 2 * a - a ^ 2 := rfl
  have hqb_def : speedWeight b = 1 + 2 * b - b ^ 2 := rfl
  calc
    (rppW b - rppW a) * (speedWeight a * speedWeight b)
        = (rppW b * speedWeight b) * speedWeight a - (rppW a * speedWeight a) * speedWeight b := by
          ring
    _ = b ^ 2 * (1 + 2 * a - a ^ 2) - a ^ 2 * (1 + 2 * b - b ^ 2) := by
          rw [h1, h2, hqa_def, hqb_def]
    _ = (b - a) * (b + a + 2 * a * b) := by ring

theorem rppW_mono_on_Icc {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : a ≤ b) : rppW a ≤ rppW b := by
  rw [← sub_nonneg, rppW_sub_eq ha0 ha1 hb0 hb1]
  have hnum : 0 ≤ (b - a) * (b + a + 2 * a * b) :=
    mul_nonneg (sub_nonneg.mpr hab) (by nlinarith)
  have hden : 0 < speedWeight a * speedWeight b :=
    mul_pos (speedWeight_pos_of_nonneg ha0 ha1) (speedWeight_pos_of_nonneg hb0 hb1)
  exact div_nonneg hnum hden.le

theorem rppW_strictMono_on_Icc {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : a < b) : rppW a < rppW b := by
  rw [← sub_pos, rppW_sub_eq ha0 ha1 hb0 hb1]
  have hnum : 0 < (b - a) * (b + a + 2 * a * b) :=
    mul_pos (sub_pos.mpr hab) (by nlinarith)
  have hden : 0 < speedWeight a * speedWeight b :=
    mul_pos (speedWeight_pos_of_nonneg ha0 ha1) (speedWeight_pos_of_nonneg hb0 hb1)
  exact div_pos hnum hden

theorem rppT_bounds {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    0 ≤ rppT w ∧ rppT w ≤ 1 := by
  have h1w : 0 < 1 + w := by linarith
  have hrad_le_one : Real.sqrt (2 * w ^ 2 + w) ≤ 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    nlinarith
  refine ⟨div_nonneg (add_nonneg hw0 (Real.sqrt_nonneg _)) h1w.le, ?_⟩
  unfold rppT
  rw [div_le_one h1w]
  linarith

theorem rppT_pos {w : ℝ} (hw0 : 0 < w) : 0 < rppT w := by
  have h1w : 0 < 1 + w := by linarith
  have hrad_pos : 0 < Real.sqrt (2 * w ^ 2 + w) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (add_pos hw0 hrad_pos) h1w

theorem rppT_quadratic {w : ℝ} (hw0 : 0 ≤ w) :
    (1 + w) * (rppT w) ^ 2 - 2 * w * rppT w - w = 0 := by
  have h1w : 1 + w ≠ 0 := by linarith
  set r : ℝ := Real.sqrt (2 * w ^ 2 + w)
  have hr_sq : r ^ 2 = 2 * w ^ 2 + w := Real.sq_sqrt (by positivity)
  have ht : rppT w = (w + r) / (1 + w) := rfl
  rw [ht]
  field_simp [h1w]
  linear_combination hr_sq

theorem rppW_rppT {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    rppW (rppT w) = w := by
  have htb := rppT_bounds hw0 hw1
  have hq_pos : 0 < speedWeight (rppT w) := speedWeight_pos_of_nonneg htb.1 htb.2
  have hquad := rppT_quadratic hw0
  change (rppT w) ^ 2 / speedWeight (rppT w) = w
  rw [div_eq_iff hq_pos.ne']
  unfold speedWeight
  linear_combination hquad

theorem rppT_rppW {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rppT (rppW t) = t := by
  set w : ℝ := rppW t
  have hwb := rppW_bounds ht0 ht1
  have hq_pos : 0 < speedWeight t := speedWeight_pos_of_nonneg ht0 ht1
  have hw_eq : w * speedWeight t = t ^ 2 := by
    simp only [w, rppW]
    exact div_mul_cancel₀ _ hq_pos.ne'
  have hquad_t : (1 + w) * t ^ 2 - 2 * w * t - w = 0 := by
    have hq_def : speedWeight t = 1 + 2 * t - t ^ 2 := rfl
    nlinarith [hw_eq, hq_def]
  have hdiff_nonneg : 0 ≤ (1 + w) * t - w := by
    have h1 : (1 + w) * t - w = (t * (1 + t)) / speedWeight t := by
      rw [eq_div_iff hq_pos.ne']
      have hq_def : speedWeight t = 1 + 2 * t - t ^ 2 := rfl
      calc
        ((1 + w) * t - w) * speedWeight t
            = t * speedWeight t + (t - 1) * (w * speedWeight t) := by ring
        _ = t * (1 + 2 * t - t ^ 2) + (t - 1) * t ^ 2 := by rw [hw_eq, hq_def]
        _ = t * (1 + t) := by ring
    rw [h1]
    exact div_nonneg (mul_nonneg ht0 (by linarith)) hq_pos.le
  have hsq : ((1 + w) * t - w) ^ 2 = 2 * w ^ 2 + w := by
    linear_combination (1 + w) * hquad_t
  have hsqrt : Real.sqrt (2 * w ^ 2 + w) = (1 + w) * t - w := by
    rw [← hsq]
    exact Real.sqrt_sq hdiff_nonneg
  have h1w : 1 + w ≠ 0 := by linarith [hwb.1]
  unfold rppT
  rw [hsqrt]
  field_simp [h1w]
  ring

theorem rppQOfW_rppW {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rppQOfW (rppW t) = speedWeight t := by
  unfold rppQOfW
  rw [rppT_rppW ht0 ht1]

theorem rppQOfW_closed_form {w : ℝ} (hw0 : 0 ≤ w) :
    rppQOfW w = (1 + 3 * w + 2 * Real.sqrt (w * (1 + 2 * w))) / (1 + w) ^ 2 := by
  have h1w : 1 + w ≠ 0 := by linarith
  have hrad_eq : w * (1 + 2 * w) = 2 * w ^ 2 + w := by ring
  set r : ℝ := Real.sqrt (2 * w ^ 2 + w)
  have hr_sq : r ^ 2 = 2 * w ^ 2 + w := Real.sq_sqrt (by positivity)
  rw [hrad_eq]
  have hq : rppQOfW w = 1 + 2 * ((w + r) / (1 + w)) - ((w + r) / (1 + w)) ^ 2 := rfl
  rw [hq]
  change 1 + 2 * ((w + r) / (1 + w)) - ((w + r) / (1 + w)) ^ 2 =
    (1 + 3 * w + 2 * r) / (1 + w) ^ 2
  field_simp [h1w]
  linear_combination -hr_sq

/-- Slope of the supporting tangent line to `w ↦ q(w)` at `w(t₀)` (`0 < t₀ ≤ 1`). -/
noncomputable def rppSlope (t₀ : ℝ) : ℝ := (1 - t₀) * (speedWeight t₀) ^ 2 / (t₀ * (1 + t₀))

/-- Exact rational tangent-line residual identity proving concavity of `q(w)`. -/
theorem rppQOfW_tangent_identity {t t₀ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht0_pos : 0 < t₀) (ht0_le : t₀ ≤ 1) :
    speedWeight t₀ + rppSlope t₀ * (rppW t - rppW t₀) - speedWeight t =
      (t - t₀) ^ 2 *
        (t₀ * (1 + t₀) * t * (4 - 2 * t₀ - t) + 1 + t₀ ^ 2 * (2 - t₀)) /
        (t₀ * (1 + t₀) * speedWeight t) := by
  have hqt : speedWeight t ≠ 0 := (speedWeight_pos_of_nonneg ht0 ht1).ne'
  have hqt0 : speedWeight t₀ ≠ 0 := (speedWeight_pos ht0_pos ht0_le).ne'
  have hden0 : t₀ * (1 + t₀) ≠ 0 := mul_ne_zero ht0_pos.ne' (by linarith)
  unfold rppSlope rppW speedWeight at *
  field_simp [hqt, hqt0, hden0]
  ring

/-- Nonnegative supporting tangent bound on `[0, 1]`. -/
theorem rppQOfW_tangent_le {t t₀ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht0_pos : 0 < t₀) (ht0_le : t₀ ≤ 1) :
    speedWeight t ≤ speedWeight t₀ + rppSlope t₀ * (rppW t - rppW t₀) := by
  have hdiff :
      0 ≤ speedWeight t₀ + rppSlope t₀ * (rppW t - rppW t₀) - speedWeight t := by
    rw [rppQOfW_tangent_identity ht0 ht1 ht0_pos ht0_le]
    have hP : 0 ≤ t₀ * (1 + t₀) * t * (4 - 2 * t₀ - t) + 1 + t₀ ^ 2 * (2 - t₀) := by
      have h1 : 0 ≤ t₀ * (1 + t₀) * t * (4 - 2 * t₀ - t) :=
        mul_nonneg (mul_nonneg (mul_nonneg ht0_pos.le (by linarith)) ht0) (by linarith)
      have h2 : 0 ≤ t₀ ^ 2 * (2 - t₀) := mul_nonneg (sq_nonneg t₀) (by linarith)
      linarith
    have hden : 0 < t₀ * (1 + t₀) * speedWeight t :=
      mul_pos (mul_pos ht0_pos (by linarith)) (speedWeight_pos_of_nonneg ht0 ht1)
    exact div_nonneg (mul_nonneg (sq_nonneg _) hP) hden.le
  linarith

/-- Strict supporting tangent bound when `t ≠ t₀`. -/
theorem rppQOfW_tangent_lt {t t₀ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht0_pos : 0 < t₀) (ht0_le : t₀ ≤ 1) (hne : t ≠ t₀) :
    speedWeight t < speedWeight t₀ + rppSlope t₀ * (rppW t - rppW t₀) := by
  have hdiff :
      0 < speedWeight t₀ + rppSlope t₀ * (rppW t - rppW t₀) - speedWeight t := by
    rw [rppQOfW_tangent_identity ht0 ht1 ht0_pos ht0_le]
    have hP : 1 ≤ t₀ * (1 + t₀) * t * (4 - 2 * t₀ - t) + 1 + t₀ ^ 2 * (2 - t₀) := by
      have h1 : 0 ≤ t₀ * (1 + t₀) * t * (4 - 2 * t₀ - t) :=
        mul_nonneg (mul_nonneg (mul_nonneg ht0_pos.le (by linarith)) ht0) (by linarith)
      have h2 : 0 ≤ t₀ ^ 2 * (2 - t₀) := mul_nonneg (sq_nonneg t₀) (by linarith)
      linarith
    have hsq : 0 < (t - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hden : 0 < t₀ * (1 + t₀) * speedWeight t :=
      mul_pos (mul_pos ht0_pos (by linarith)) (speedWeight_pos_of_nonneg ht0 ht1)
    exact div_pos (mul_pos hsq (by linarith)) hden
  linarith

/-- **Strict concavity of `q(w)` on `[0, 1/2]` (`rppQOfW_strictConcaveOn`).** -/
theorem rppQOfW_strictConcaveOn :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) rppQOfW := by
  refine ⟨convex_Icc 0 (1 / 2), ?_⟩
  rintro w₁ ⟨hw₁0, hw₁1⟩ w₂ ⟨hw₂0, hw₂1⟩ hne a b ha hb hab
  set wbar : ℝ := a * w₁ + b * w₂
  have hwbar0 : 0 < wbar := by
    by_cases h1 : w₁ = 0
    · have hw₂_pos : 0 < w₂ := lt_of_le_of_ne hw₂0 (fun h => hne (h1.trans h))
      nlinarith
    · have hw₁_pos : 0 < w₁ := lt_of_le_of_ne hw₁0 (Ne.symm h1)
      nlinarith
  have hwbar1 : wbar ≤ 1 / 2 := by nlinarith
  set t₀ : ℝ := rppT wbar
  set t₁ : ℝ := rppT w₁
  set t₂ : ℝ := rppT w₂
  have ht₀_pos : 0 < t₀ := rppT_pos hwbar0
  have ht₀_le : t₀ ≤ 1 := (rppT_bounds hwbar0.le hwbar1).2
  have ht₁_b := rppT_bounds hw₁0 hw₁1
  have ht₂_b := rppT_bounds hw₂0 hw₂1
  have hw₁_eq : rppW t₁ = w₁ := rppW_rppT hw₁0 hw₁1
  have hw₂_eq : rppW t₂ = w₂ := rppW_rppT hw₂0 hw₂1
  have hw₀_eq : rppW t₀ = wbar := rppW_rppT hwbar0.le hwbar1
  have ht₁_ne : t₁ ≠ t₀ := by
    intro h
    have h1 : w₁ = wbar := by rw [← hw₁_eq, ← hw₀_eq, h]
    have hmul : b * (w₁ - w₂) = 0 := by
      dsimp only [wbar] at h1
      linear_combination w₁ * hab + h1
    have hsub : w₁ - w₂ = 0 := (mul_eq_zero.mp hmul).resolve_left hb.ne'
    exact hne (sub_eq_zero.mp hsub)
  have ht₂_ne : t₂ ≠ t₀ := by
    intro h
    have h2 : w₂ = wbar := by rw [← hw₂_eq, ← hw₀_eq, h]
    have hmul : a * (w₂ - w₁) = 0 := by
      dsimp only [wbar] at h2
      linear_combination w₂ * hab + h2
    have hsub : w₂ - w₁ = 0 := (mul_eq_zero.mp hmul).resolve_left ha.ne'
    exact hne (sub_eq_zero.mp hsub).symm
  have hlt1 := rppQOfW_tangent_lt ht₁_b.1 ht₁_b.2 ht₀_pos ht₀_le ht₁_ne
  have hlt2 := rppQOfW_tangent_lt ht₂_b.1 ht₂_b.2 ht₀_pos ht₀_le ht₂_ne
  change a * speedWeight t₁ + b * speedWeight t₂ < speedWeight t₀
  rw [hw₁_eq, hw₀_eq] at hlt1
  rw [hw₂_eq, hw₀_eq] at hlt2
  have ha_mul : a * speedWeight t₁ < a * (speedWeight t₀ + rppSlope t₀ * (w₁ - wbar)) :=
    mul_lt_mul_of_pos_left hlt1 ha
  have hb_mul : b * speedWeight t₂ < b * (speedWeight t₀ + rppSlope t₀ * (w₂ - wbar)) :=
    mul_lt_mul_of_pos_left hlt2 hb
  have hcomb :
      a * (speedWeight t₀ + rppSlope t₀ * (w₁ - wbar)) +
          b * (speedWeight t₀ + rppSlope t₀ * (w₂ - wbar)) =
        speedWeight t₀ := by
    dsimp only [wbar]
    linear_combination speedWeight t₀ * hab - rppSlope t₀ * (a * w₁ + b * w₂) * hab
  linarith

/-- **Concavity of `q(w)` on `[0, 1/2]` (`rppQOfW_concaveOn`).** -/
theorem rppQOfW_concaveOn :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) rppQOfW :=
  rppQOfW_strictConcaveOn.concaveOn

/-- Decreasing difference quotients of `q(w)` for `0 ≤ w₀ < w₁ < w₂ ≤ 1/2`. -/
theorem rppQOfW_slope_strictAnti {w₀ w₁ w₂ : ℝ}
    (hw₀ : 0 ≤ w₀) (h01 : w₀ < w₁) (h12 : w₁ < w₂) (hw₂ : w₂ ≤ 1 / 2) :
    (rppQOfW w₂ - rppQOfW w₁) / (w₂ - w₁) < (rppQOfW w₁ - rppQOfW w₀) / (w₁ - w₀) := by
  have h20 : 0 < w₂ - w₀ := by linarith
  have h10 : 0 < w₁ - w₀ := by linarith
  have h21 : 0 < w₂ - w₁ := by linarith
  set a : ℝ := (w₂ - w₁) / (w₂ - w₀)
  set b : ℝ := (w₁ - w₀) / (w₂ - w₀)
  have ha : 0 < a := div_pos h21 h20
  have hb : 0 < b := div_pos h10 h20
  have hab : a + b = 1 := by
    simp only [a, b]
    field_simp [h20.ne']
    ring
  have hcomb : a • w₀ + b • w₂ = w₁ := by
    simp only [smul_eq_mul, a, b]
    field_simp [h20.ne']
    ring
  have hstrict := rppQOfW_strictConcaveOn.2
    ⟨hw₀, (h01.trans h12).le.trans hw₂⟩ ⟨hw₀.trans (h01.trans h12).le, hw₂⟩
    (by linarith) ha hb hab
  rw [hcomb] at hstrict
  simp only [smul_eq_mul, a, b] at hstrict
  have hmul :
      (w₂ - w₁) * rppQOfW w₀ + (w₁ - w₀) * rppQOfW w₂ < (w₂ - w₀) * rppQOfW w₁ := by
    have h1 := mul_lt_mul_of_pos_right hstrict h20
    have hlhs :
        ((w₂ - w₁) / (w₂ - w₀) * rppQOfW w₀ + (w₁ - w₀) / (w₂ - w₀) * rppQOfW w₂) *
            (w₂ - w₀) =
          (w₂ - w₁) * rppQOfW w₀ + (w₁ - w₀) * rppQOfW w₂ := by
      field_simp [h20.ne']
    rw [hlhs, mul_comm (rppQOfW w₁) (w₂ - w₀)] at h1
    exact h1
  have hdiff : (w₁ - w₀) * (rppQOfW w₂ - rppQOfW w₁) < (w₂ - w₁) * (rppQOfW w₁ - rppQOfW w₀) := by
    linarith
  rw [div_lt_div_iff₀ h21 h10]
  linarith

/-- **Jensen inequality for `speedWeight` via `q(w)` concavity:**
For any nonempty `F` and `u : Fin n → ℝ` with `0 ≤ u_i ≤ 1`, letting
`w̄ = (∑ i ∈ F, rppW (u i)) / F.card` and `t₀ = rppT w̄ ∈ [0, 1]`, we have
`∑ i ∈ F, speedWeight (u i) ≤ F.card * speedWeight t₀`. -/
theorem sum_speedWeight_le_card_mul {n : ℕ} {u : Fin n → ℝ} (F : Finset (Fin n)) (hF : F.Nonempty)
    (hu : ∀ i ∈ F, 0 ≤ u i ∧ u i ≤ 1) :
    let wbar : ℝ := (∑ i ∈ F, rppW (u i)) / (F.card : ℝ)
    let t₀ : ℝ := rppT wbar
    (0 ≤ t₀ ∧ t₀ ≤ 1) ∧ rppW t₀ = wbar ∧
      ∑ i ∈ F, speedWeight (u i) ≤ (F.card : ℝ) * speedWeight t₀ := by
  intro wbar t₀
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hwb_i : ∀ i ∈ F, 0 ≤ rppW (u i) ∧ rppW (u i) ≤ 1 / 2 :=
    fun i hi => rppW_bounds (hu i hi).1 (hu i hi).2
  have hwbar0 : 0 ≤ wbar :=
    div_nonneg (Finset.sum_nonneg fun i hi => (hwb_i i hi).1) hcard_pos.le
  have hwbar1 : wbar ≤ 1 / 2 := by
    have hsum_le : ∑ i ∈ F, rppW (u i) ≤ ∑ _i ∈ F, (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun i hi => (hwb_i i hi).2
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    rw [div_le_iff₀ hcard_pos]
    linarith
  have ht₀_b := rppT_bounds hwbar0 hwbar1
  have hw₀_eq : rppW t₀ = wbar := rppW_rppT hwbar0 hwbar1
  refine ⟨ht₀_b, hw₀_eq, ?_⟩
  by_cases hw0 : wbar = 0
  · have hwi0 : ∀ i ∈ F, rppW (u i) = 0 := by
      have hsum0 : ∑ i ∈ F, rppW (u i) = 0 := by
        have h := congrArg (· * (F.card : ℝ)) hw0
        dsimp only [wbar] at h
        rwa [div_mul_cancel₀ _ hcard_pos.ne', zero_mul] at h
      exact fun i hi => (Finset.sum_eq_zero_iff_of_nonneg fun j hj => (hwb_i j hj).1).mp hsum0 i hi
    have hui0 : ∀ i ∈ F, u i = 0 := by
      intro i hi
      by_contra hne
      have hpos : 0 < u i := lt_of_le_of_ne (hu i hi).1 (Ne.symm hne)
      have hwpos := rppW_pos hpos (hu i hi).2
      linarith [hwi0 i hi]
    have ht₀0 : t₀ = 0 := by simp [t₀, hw0, rppT_zero]
    have hsum1 : ∑ i ∈ F, speedWeight (u i) = (F.card : ℝ) := by
      have hcon : ∀ i ∈ F, speedWeight (u i) = 1 := fun i hi => by
        simp [hui0 i hi, speedWeight]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum1, ht₀0]
    simp [speedWeight]
  · have hwbar_pos : 0 < wbar := lt_of_le_of_ne hwbar0 (Ne.symm hw0)
    have ht₀_pos : 0 < t₀ := rppT_pos hwbar_pos
    have hpt : ∀ i ∈ F,
        speedWeight (u i) ≤ speedWeight t₀ + rppSlope t₀ * (rppW (u i) - wbar) := by
      intro i hi
      rw [← hw₀_eq]
      exact rppQOfW_tangent_le (hu i hi).1 (hu i hi).2 ht₀_pos ht₀_b.2
    have hsum := Finset.sum_le_sum hpt
    have hrhs :
        ∑ i ∈ F, (speedWeight t₀ + rppSlope t₀ * (rppW (u i) - wbar)) =
          (F.card : ℝ) * speedWeight t₀ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hwsum : ∑ i ∈ F, rppW (u i) = (F.card : ℝ) * wbar := by
        simp only [wbar]
        field_simp [hcard_pos.ne']
      rw [hwsum, sub_self, mul_zero, add_zero]
    linarith

/-- Lagrange / quadratic variance identity on any `Finset`. -/
theorem lagrange_variance_identity {ι : Type*} (F : Finset ι) (a b : ι → ℝ) :
    2 * ((∑ i ∈ F, a i ^ 2) * (∑ j ∈ F, b j ^ 2) - (∑ i ∈ F, a i * b i) ^ 2) =
      ∑ i ∈ F, ∑ j ∈ F, (a i * b j - a j * b i) ^ 2 := by
  have hterm : ∀ i : ι,
      ∑ j ∈ F, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * (∑ j ∈ F, b j ^ 2) - 2 * (a i * b i) * (∑ j ∈ F, a j * b j) +
          b i ^ 2 * (∑ j ∈ F, a j ^ 2) := by
    intro i
    have h1 : ∀ j : ι,
        (a i * b j - a j * b i) ^ 2 =
          a i ^ 2 * b j ^ 2 - 2 * (a i * b i) * (a j * b j) + b i ^ 2 * a j ^ 2 :=
      fun j => by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : ∑ i ∈ F, a i ^ 2 * ∑ j ∈ F, b j ^ 2 = (∑ i ∈ F, a i ^ 2) * ∑ j ∈ F, b j ^ 2 :=
    (Finset.sum_mul F (fun i => a i ^ 2) (∑ j ∈ F, b j ^ 2)).symm
  have hs2 :
      ∑ i ∈ F, 2 * (a i * b i) * ∑ j ∈ F, a j * b j = 2 * (∑ i ∈ F, a i * b i) ^ 2 := by
    rw [← Finset.sum_mul]
    have h2 : ∑ i ∈ F, 2 * (a i * b i) = 2 * ∑ i ∈ F, a i * b i :=
      (Finset.mul_sum F (fun i => a i * b i) 2).symm
    rw [h2]
    ring
  have hs3 : ∑ i ∈ F, b i ^ 2 * ∑ j ∈ F, a j ^ 2 = (∑ i ∈ F, b i ^ 2) * ∑ j ∈ F, a j ^ 2 :=
    (Finset.sum_mul F (fun i => b i ^ 2) (∑ j ∈ F, a j ^ 2)).symm
  rw [hs1, hs2, hs3]
  ring

/-- Cauchy–Schwarz inequality on any `Finset` via `lagrange_variance_identity`. -/
theorem cauchy_schwarz_finset {ι : Type*} (F : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ F, a i * b i) ^ 2 ≤ (∑ i ∈ F, a i ^ 2) * (∑ i ∈ F, b i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ F, ∑ j ∈ F, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [← lagrange_variance_identity] at hnonneg
  linarith

/-- Weighted square-root Cauchy–Schwarz bound:
`(∑_{i ∈ F} √(q_i * h_i))² ≤ (∑_{i ∈ F} q_i) * (∑_{i ∈ F} h_i)` for `q_i, h_i ≥ 0`. -/
theorem sum_sqrt_cost_sq_le_mul {ι : Type*} (F : Finset ι) (q h : ι → ℝ)
    (hq : ∀ i ∈ F, 0 ≤ q i) (hh : ∀ i ∈ F, 0 ≤ h i) :
    (∑ i ∈ F, Real.sqrt (q i * h i)) ^ 2 ≤ (∑ i ∈ F, q i) * (∑ i ∈ F, h i) := by
  have hprod : ∑ i ∈ F, Real.sqrt (q i * h i) = ∑ i ∈ F, Real.sqrt (q i) * Real.sqrt (h i) :=
    Finset.sum_congr rfl fun i hi => Real.sqrt_mul (hq i hi) (h i)
  rw [hprod]
  have hcs := cauchy_schwarz_finset F (fun i => Real.sqrt (q i)) (fun i => Real.sqrt (h i))
  have hsq_q : ∑ i ∈ F, Real.sqrt (q i) ^ 2 = ∑ i ∈ F, q i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hq i hi)
  have hsq_h : ∑ i ∈ F, Real.sqrt (h i) ^ 2 = ∑ i ∈ F, h i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hh i hi)
  rwa [hsq_q, hsq_h] at hcs

/-- The trace-subtraction denominator fraction `g(t) = 2 k t² / (2 k t² + (n - k) q(t))`. -/
noncomputable def rppG (n k : ℕ) (t : ℝ) : ℝ :=
  2 * (k : ℝ) * t ^ 2 / (2 * (k : ℝ) * t ^ 2 + ((n : ℝ) - (k : ℝ)) * speedWeight t)

theorem rppG_den_pos {n k : ℕ} (hkn : k < n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 2 * (k : ℝ) * t ^ 2 + ((n : ℝ) - (k : ℝ)) * speedWeight t := by
  have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have hq : 0 < speedWeight t := speedWeight_pos_of_nonneg ht0 ht1
  have h1 : 0 ≤ 2 * (k : ℝ) * t ^ 2 := by positivity
  linarith [mul_pos hnk hq]

theorem rppG_nonneg {n k : ℕ} (hkn : k < n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ rppG n k t := by
  unfold rppG
  exact div_nonneg (by positivity) (rppG_den_pos hkn ht0 ht1).le

theorem rppG_eq_of_rppW {n k : ℕ} (hkn : k < n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rppG n k t = 2 * (k : ℝ) * rppW t / (2 * (k : ℝ) * rppW t + ((n : ℝ) - (k : ℝ))) := by
  have hq : 0 < speedWeight t := speedWeight_pos_of_nonneg ht0 ht1
  have hden1 : 2 * (k : ℝ) * t ^ 2 + ((n : ℝ) - (k : ℝ)) * speedWeight t ≠ 0 :=
    (rppG_den_pos hkn ht0 ht1).ne'
  have hden2 : 2 * (k : ℝ) * rppW t + ((n : ℝ) - (k : ℝ)) ≠ 0 := by
    have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
      linarith
    have hw0 := (rppW_bounds ht0 ht1).1
    positivity
  unfold rppG rppW
  field_simp [hq.ne', hden1, hden2]

theorem rppG_mono_on_Icc {n k : ℕ} (hkn : k < n) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hab : a ≤ b) :
    rppG n k a ≤ rppG n k b := by
  rw [rppG_eq_of_rppW hkn ha0 ha1, rppG_eq_of_rppW hkn hb0 hb1]
  have hwa : 0 ≤ rppW a := (rppW_bounds ha0 ha1).1
  have hwb : 0 ≤ rppW b := (rppW_bounds hb0 hb1).1
  have hwle : rppW a ≤ rppW b := rppW_mono_on_Icc ha0 ha1 hb0 hb1 hab
  have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have hden_a : 0 < 2 * (k : ℝ) * rppW a + ((n : ℝ) - (k : ℝ)) := by positivity
  have hden_b : 0 < 2 * (k : ℝ) * rppW b + ((n : ℝ) - (k : ℝ)) := by positivity
  rw [div_le_div_iff₀ hden_a hden_b]
  have hdiff : 0 ≤ 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (rppW b - rppW a) :=
    mul_nonneg (mul_nonneg (by positivity) hnk.le) (sub_nonneg.mpr hwle)
  linarith

/-- Lower bound on the subset weight share `W_F / W ≥ rppG n k t₀` when `k = F.card < n`
and `u_i ∈ [0, 1]` on `Fin n`. -/
theorem weightShare_ge_rppG {n : ℕ} (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (F : Finset (Fin n)) (hF : F.Nonempty) (hFn : F.card < n)
    (hW_pos : 0 < ∑ i : Fin n, rppW (u i)) :
    let t₀ : ℝ := rppT ((∑ i ∈ F, rppW (u i)) / (F.card : ℝ))
    rppG n F.card t₀ ≤ (∑ i ∈ F, rppW (u i)) / ∑ i : Fin n, rppW (u i) := by
  intro t₀
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hjensen := sum_speedWeight_le_card_mul F hF (fun i _ => hu i)
  set wbar : ℝ := (∑ i ∈ F, rppW (u i)) / (F.card : ℝ)
  have ht₀_b : 0 ≤ t₀ ∧ t₀ ≤ 1 := hjensen.1
  have hw₀_eq : rppW t₀ = wbar := hjensen.2.1
  rw [rppG_eq_of_rppW hFn ht₀_b.1 ht₀_b.2, hw₀_eq]
  set WF : ℝ := ∑ i ∈ F, rppW (u i)
  set WFc : ℝ := ∑ i ∈ Fᶜ, rppW (u i)
  have hWF0 : 0 ≤ WF := Finset.sum_nonneg fun i _ => (rppW_bounds (hu i).1 (hu i).2).1
  have hWFc_le : WFc ≤ ((n : ℝ) - (F.card : ℝ)) / 2 := by
    have hsum : WFc ≤ ∑ _i ∈ Fᶜ, (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun i _ => sq_div_speedWeight_le_half (hu i).1 (hu i).2
    have hcard_c : Fᶜ.card = n - F.card := by rw [Finset.card_compl, Fintype.card_fin]
    rw [Finset.sum_const, nsmul_eq_mul, hcard_c, Nat.cast_sub hFn.le] at hsum
    linarith
  have hW_split : ∑ i : Fin n, rppW (u i) = WF + WFc := by
    rw [add_comm, Finset.sum_compl_add_sum F]
  have h2WF : 2 * (F.card : ℝ) * wbar = 2 * WF := by
    dsimp only [wbar, WF]
    field_simp [hcard_pos.ne']
  have hnk : (0 : ℝ) < (n : ℝ) - (F.card : ℝ) := by
    have : (F.card : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hFn
    linarith
  have hden1 : 0 < 2 * (F.card : ℝ) * wbar + ((n : ℝ) - (F.card : ℝ)) := by
    rw [h2WF]
    linarith
  rw [hW_split, div_le_div_iff₀ hden1 (by linarith [hW_split, hW_pos]), h2WF]
  nlinarith

/-- **Continuous Lemma R++ `Φ` Bound (`rpp_sum_sqrt_cost_sq_le_continuous`):**
For `u : Fin n → ℝ` with `0 < u_i ≤ 1`, `q_i = speedWeight (u_i)`, `V` containing `v = M • u` (`0 < M`),
`L = V ⊓ wOrthogonal q v` of finrank `≤ j`, and `F` of size `k < n` (`0 < k`) with
`rank(V|_F) ≤ ρ`, letting `t₀ = rppT ((∑_{i ∈ F} rppW (u i)) / k) ∈ [0, 1]`:
`(∑_{i ∈ F} √(q_i * h_i))² ≤ k * speedWeight t₀ * min (ρ - rppG n k t₀) j`. -/
theorem rpp_sum_sqrt_cost_sq_le_continuous {n j ρ : ℕ}
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M : ℝ} (hM : 0 < M)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M • u)) ≤ j)
    (F : Finset (Fin n)) (hF : F.Nonempty) (hFn : F.card < n)
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M • u)
    let t₀ : ℝ := rppT ((∑ i ∈ F, rppW (u i)) / (F.card : ℝ))
    0 ≤ min ((ρ : ℝ) - rppG n F.card t₀) (j : ℝ) ∧
      (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
        (F.card : ℝ) * speedWeight t₀ * min ((ρ : ℝ) - rppG n F.card t₀) (j : ℝ) := by
  intro q hq L t₀
  have hu01 : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := fun i => ⟨(hu i).1.le, (hu i).2⟩
  have hv0 : M • u ≠ 0 := by
    intro h0
    rcases hF with ⟨i0, _⟩
    have hi0 := congrFun h0 i0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi0
    rcases hi0 with hM0 | hu0'
    · exact hM.ne' hM0
    · exact (hu i0).1.ne' hu0'
  have hW_pos : 0 < ∑ i : Fin n, rppW (u i) := by
    rcases hF with ⟨i0, _⟩
    exact Finset.sum_pos (fun i _ => rppW_pos (hu i).1 (hu i).2) ⟨i0, Finset.mem_univ i0⟩
  have hW_share_eq :
      (∑ i ∈ F, ((M • u) i) ^ 2 / q i) / ∑ i : Fin n, ((M • u) i) ^ 2 / q i =
        (∑ i ∈ F, rppW (u i)) / ∑ i : Fin n, rppW (u i) := by
    simpa [rppW, q] using weightShare_smul q hM.ne' u F
  have htrace_sub :
      ∑ i ∈ F, leverageScore q hq L i ≤
        (ρ : ℝ) - (∑ i ∈ F, rppW (u i)) / ∑ i : Fin n, rppW (u i) := by
    have h1 := sum_leverageScore_projOff_subset_le q hq V hvV hv0 F
    have h2 : (Module.finrank ℝ (V.map (restrictToF F)) : ℝ) ≤ (ρ : ℝ) := by
      exact_mod_cast hF_rank
    rw [hW_share_eq] at h1
    linarith
  have hj_le : ∑ i ∈ F, leverageScore q hq L i ≤ (j : ℝ) := by
    calc
      ∑ i ∈ F, leverageScore q hq L i
          ≤ ∑ i : Fin n, leverageScore q hq L i :=
            Finset.sum_le_univ_sum_of_nonneg fun i => leverageScore_nonneg q hq L i
      _ = (Module.finrank ℝ L : ℝ) := sum_leverageScore q hq L
      _ ≤ (j : ℝ) := by exact_mod_cast hL_rank
  have hshare_ge := weightShare_ge_rppG u hu01 F hF hFn hW_pos
  change rppG n F.card t₀ ≤ (∑ i ∈ F, rppW (u i)) / ∑ i : Fin n, rppW (u i) at hshare_ge
  have hsum_h_nonneg : 0 ≤ ∑ i ∈ F, leverageScore q hq L i :=
    Finset.sum_nonneg fun i _ => leverageScore_nonneg q hq L i
  have hsum_h_le :
      ∑ i ∈ F, leverageScore q hq L i ≤ min ((ρ : ℝ) - rppG n F.card t₀) (j : ℝ) :=
    le_min (by linarith) hj_le
  have hmin_nonneg : 0 ≤ min ((ρ : ℝ) - rppG n F.card t₀) (j : ℝ) :=
    hsum_h_nonneg.trans hsum_h_le
  refine ⟨hmin_nonneg, ?_⟩
  have hcs := sum_sqrt_cost_sq_le_mul F q (leverageScore q hq L)
    (fun i _ => (hq i).le) (fun i _ => leverageScore_nonneg q hq L i)
  have hjensen := sum_speedWeight_le_card_mul F hF (fun i _ => hu01 i)
  have hsum_q_le : ∑ i ∈ F, q i ≤ (F.card : ℝ) * speedWeight t₀ := hjensen.2.2
  have ht0_pos : 0 ≤ (F.card : ℝ) * speedWeight t₀ :=
    mul_nonneg (Nat.cast_nonneg _) (speedWeight_pos_of_nonneg hjensen.1.1 hjensen.1.2).le
  calc
    (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2
        ≤ (∑ i ∈ F, q i) * (∑ i ∈ F, leverageScore q hq L i) := hcs
    _ ≤ ((F.card : ℝ) * speedWeight t₀) * min ((ρ : ℝ) - rppG n F.card t₀) (j : ℝ) :=
        mul_le_mul hsum_q_le hsum_h_le hsum_h_nonneg ht0_pos
    _ = (F.card : ℝ) * speedWeight t₀ * min ((ρ : ℝ) - rppG n F.card t₀) (j : ℝ) := by ring

/-- Exact rational metric weight `1 + 2t - t²`. -/
def speedWeightQ (t : ℚ) : ℚ := 1 + 2 * t - t ^ 2

/-- Exact rational trace-subtraction fraction `2 k t² / (2 k t² + (n - k) q(t))`. -/
def rppGQ (n k : ℕ) (t : ℚ) : ℚ :=
  2 * (k : ℚ) * t ^ 2 / (2 * (k : ℚ) * t ^ 2 + ((n : ℚ) - (k : ℚ)) * speedWeightQ t)

/-- One grid cell `[m/M, (m+1)/M]` upper bound for Lemma R++ `Φ`. -/
def phiCellQ (n j k ρ M m : ℕ) : ℚ :=
  let a : ℚ := (m : ℚ) / (M : ℚ)
  let b : ℚ := ((m : ℚ) + 1) / (M : ℚ)
  (k : ℚ) * speedWeightQ b * min ((ρ : ℚ) - rppGQ n k a) (j : ℚ)

/-- Computable exact rational upper bound `Φ_up(n, j, k, ρ; M)` of Lemma R++. -/
def phiUpQ (n j k ρ M : ℕ) : ℚ :=
  if n ≤ k then 2 * (k : ℚ) * (min ρ j : ℚ)
  else (List.range M).foldl (fun acc m => max acc (phiCellQ n j k ρ M m)) 0

/-- Sharpened R++ radical bound `min (2 * k * min ρ j) (phiUpQ n j k ρ M)` in `ℚ`. -/
def rppRadQ (n j k ρ M : ℕ) : ℚ :=
  min (2 * (k : ℚ) * (min ρ j : ℚ)) (phiUpQ n j k ρ M)

/-- Sharpened R++ exact rational budget check for one flat of size `k` and rank `ρ`. -/
def withinRppQ (n j : ℕ) (g R : ℚ) (k ρ M : ℕ) : Bool :=
  decide (2 * g * (k : ℚ) ≤ (ρ : ℚ) ∧
    4 * R ^ 2 * rppRadQ n j k ρ M ≤ ((ρ : ℚ) - 2 * g * (k : ℚ)) ^ 2)

private theorem init_le_foldl_max {α : Type*} (f : α → ℚ) (l : List α) (init : ℚ) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init (f a)).trans (ih (max init (f a)))

private theorem mem_le_foldl_max {α : Type*} (f : α → ℚ) (l : List α) (init : ℚ)
    {x : α} (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (le_max_right init (f x)).trans (init_le_foldl_max f l _)
    · exact ih (max init (f a)) hx'

private theorem foldl_max_le_of_all {α : Type*} (f : α → ℚ) (l : List α) (init B : ℚ)
    (hinit : init ≤ B) (hall : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc y => max acc (f y)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih =>
    simp only [List.foldl_cons]
    refine ih (max init (f a)) (max_le hinit (hall a (by simp))) (fun y hy => hall y (by simp [hy]))

theorem phiUpQ_nonneg (n j k ρ M : ℕ) : 0 ≤ phiUpQ n j k ρ M := by
  unfold phiUpQ
  split_ifs with hnk
  · positivity
  · exact init_le_foldl_max _ _ 0

theorem rppRadQ_nonneg (n j k ρ M : ℕ) : 0 ≤ rppRadQ n j k ρ M :=
  le_min (by positivity) (phiUpQ_nonneg n j k ρ M)

private theorem speedWeightQ_cast (t : ℚ) :
    ((speedWeightQ t : ℚ) : ℝ) = speedWeight (t : ℝ) := by
  unfold speedWeightQ speedWeight
  push_cast
  ring

private theorem rppGQ_cast (n k : ℕ) (t : ℚ) :
    ((rppGQ n k t : ℚ) : ℝ) = rppG n k (t : ℝ) := by
  unfold rppGQ rppG
  rw [Rat.cast_div, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_add,
    Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_mul, Rat.cast_sub,
    speedWeightQ_cast]
  push_cast
  ring

private theorem phiCellQ_cast (n j k ρ M m : ℕ) :
    ((phiCellQ n j k ρ M m : ℚ) : ℝ) =
      (k : ℝ) * speedWeight (((m : ℝ) + 1) / (M : ℝ)) *
        min ((ρ : ℝ) - rppG n k ((m : ℝ) / (M : ℝ))) (j : ℝ) := by
  unfold phiCellQ
  simp only [Rat.cast_mul, Rat.cast_natCast, speedWeightQ_cast, Rat.cast_min,
    Rat.cast_sub, rppGQ_cast, Rat.cast_div, Rat.cast_add, Rat.cast_one]

/-- Every grid cell bound is at most `2 * k * min ρ j`, so `phiUpQ ≤ 2 * k * min ρ j`. -/
theorem phiUpQ_le_old (n j k ρ M : ℕ) (hM : 0 < M) :
    phiUpQ n j k ρ M ≤ 2 * (k : ℚ) * (min ρ j : ℚ) := by
  unfold phiUpQ
  split_ifs with hnk
  · exact le_rfl
  · refine foldl_max_le_of_all _ _ 0 _ (by positivity) fun m hm => ?_
    have hm_lt : m < M := List.mem_range.mp hm
    have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
    set a : ℚ := (m : ℚ) / (M : ℚ)
    set b : ℚ := ((m : ℚ) + 1) / (M : ℚ)
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg m) hM_pos.le
    have ha1 : a ≤ 1 := by
      rw [div_le_one hM_pos]
      exact_mod_cast hm_lt.le
    have hb0 : 0 ≤ b := div_nonneg (by positivity) hM_pos.le
    have hb1 : b ≤ 1 := by
      rw [div_le_one hM_pos]
      have : m + 1 ≤ M := hm_lt
      exact_mod_cast this
    have hqa_pos : 0 < speedWeightQ a := by
      unfold speedWeightQ
      nlinarith
    have hnk_q : (0 : ℚ) < (n : ℚ) - (k : ℚ) := by
      have hkn : k < n := not_le.mp hnk
      have : (k : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hkn
      linarith
    have hga0 : 0 ≤ rppGQ n k a := by
      unfold rppGQ
      exact div_nonneg (by positivity) (by positivity)
    have hqb_le : speedWeightQ b ≤ 2 := by
      unfold speedWeightQ
      nlinarith [sq_nonneg (1 - b)]
    have hmin_le : min ((ρ : ℚ) - rppGQ n k a) (j : ℚ) ≤ (min ρ j : ℚ) :=
      min_le_min (by linarith) le_rfl
    have hk_nonneg : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    by_cases hmin0 : 0 ≤ min ((ρ : ℚ) - rppGQ n k a) (j : ℚ)
    · have hqb0 : 0 ≤ speedWeightQ b := by
        unfold speedWeightQ
        nlinarith
      calc
        phiCellQ n j k ρ M m
            = (k : ℚ) * speedWeightQ b * min ((ρ : ℚ) - rppGQ n k a) (j : ℚ) := rfl
        _ ≤ (k : ℚ) * 2 * min ((ρ : ℚ) - rppGQ n k a) (j : ℚ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqb_le hk_nonneg) hmin0
        _ ≤ (k : ℚ) * 2 * (min ρ j : ℚ) :=
            mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ = 2 * (k : ℚ) * (min ρ j : ℚ) := by ring
    · push Not at hmin0
      have hqb0 : 0 ≤ speedWeightQ b := by
        unfold speedWeightQ
        nlinarith
      have hcell_le0 : phiCellQ n j k ρ M m ≤ 0 := by
        unfold phiCellQ
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk_nonneg hqb0) hmin0.le
      exact hcell_le0.trans (by positivity)

/-- Discretization soundness: for any `t ∈ [0, 1]` and `k < n`, `0 < M`:
`k * q(t) * min(ρ - g(t), j) ≤ phiUpQ n j k ρ M` whenever `0 ≤ min(ρ - g(t), j)`. -/
theorem rpp_continuous_le_phiUpQ {n j k ρ M : ℕ} (hkn : k < n) (hM : 0 < M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmin0 : 0 ≤ min ((ρ : ℝ) - rppG n k t) (j : ℝ)) :
    (k : ℝ) * speedWeight t * min ((ρ : ℝ) - rppG n k t) (j : ℝ) ≤
      ((phiUpQ n j k ρ M : ℚ) : ℝ) := by
  set m : ℕ := min (Nat.floor (t * (M : ℝ))) (M - 1)
  have hm_lt : m < M := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM Nat.one_pos)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set a : ℝ := (m : ℝ) / (M : ℝ)
  set b : ℝ := ((m : ℝ) + 1) / (M : ℝ)
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg m) hM_pos.le
  have hb1 : b ≤ 1 := by
    rw [div_le_one hM_pos]
    have : m + 1 ≤ M := hm_lt
    exact_mod_cast this
  have hat : a ≤ t := by
    rw [div_le_iff₀ hM_pos]
    have hm_le : (m : ℝ) ≤ (Nat.floor (t * (M : ℝ)) : ℝ) := by exact_mod_cast min_le_left _ _
    exact hm_le.trans (Nat.floor_le (mul_nonneg ht0 hM_pos.le))
  have htb : t ≤ b := by
    rw [le_div_iff₀ hM_pos]
    by_cases hfl : Nat.floor (t * (M : ℝ)) ≤ M - 1
    · have hm_eq : m = Nat.floor (t * (M : ℝ)) := min_eq_left hfl
      rw [hm_eq]
      exact (Nat.lt_floor_add_one (t * (M : ℝ))).le
    · push Not at hfl
      have hm_eq : m = M - 1 := min_eq_right hfl.le
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
        have : 1 ≤ M := hM
        rw [Nat.cast_sub this, Nat.cast_one]
        ring
      rw [hm_eq, hcast]
      exact mul_le_of_le_one_left hM_pos.le ht1
  have ha1 : a ≤ 1 := hat.trans ht1
  have hb0 : 0 ≤ b := ht0.trans htb
  have hq_mono : speedWeight t ≤ speedWeight b := speedWeight_mono_on_Icc htb hb1
  have hg_mono : rppG n k a ≤ rppG n k t := rppG_mono_on_Icc hkn ha0 ha1 ht0 ht1 hat
  have hmin_mono : min ((ρ : ℝ) - rppG n k t) (j : ℝ) ≤ min ((ρ : ℝ) - rppG n k a) (j : ℝ) :=
    min_le_min (by linarith) le_rfl
  have hq_nonneg : 0 ≤ speedWeight t := (speedWeight_pos_of_nonneg ht0 ht1).le
  have hcell_le :
      (k : ℝ) * speedWeight t * min ((ρ : ℝ) - rppG n k t) (j : ℝ) ≤
        ((phiCellQ n j k ρ M m : ℚ) : ℝ) := by
    rw [phiCellQ_cast]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc
      (k : ℝ) * speedWeight t * min ((ρ : ℝ) - rppG n k t) (j : ℝ)
          ≤ (k : ℝ) * speedWeight b * min ((ρ : ℝ) - rppG n k t) (j : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_mono hk0) hmin0
      _ ≤ (k : ℝ) * speedWeight b * min ((ρ : ℝ) - rppG n k a) (j : ℝ) :=
            mul_le_mul_of_nonneg_left hmin_mono (mul_nonneg hk0 (hq_nonneg.trans hq_mono))
  have hphi_ge : phiCellQ n j k ρ M m ≤ phiUpQ n j k ρ M := by
    unfold phiUpQ
    split_ifs with hnk
    · exact absurd hnk (not_le.mpr hkn)
    · exact mem_le_foldl_max _ _ 0 (List.mem_range.mpr hm_lt)
  exact hcell_le.trans (Rat.cast_le.mpr hphi_ge)

/-- **Lemma R++ Rational `Φ` Upper Bound (`rpp_sum_sqrt_cost_sq_le_phiUpQ`):**
For `u : Fin n → ℝ` with `0 < u_i ≤ 1`, `q_i = speedWeight (u_i)`, `V` containing `M_scale • u`
(`0 < M_scale`), `L = V ⊓ wOrthogonal q (M_scale • u)` with `finrank L ≤ j`, and `F : Finset (Fin n)`
with `rank(V|_F) ≤ ρ` (`0 < M`):
`(∑_{i ∈ F} √(q_i * h_i))² ≤ phiUpQ n j F.card ρ M`. -/
theorem rpp_sum_sqrt_cost_sq_le_phiUpQ {n j ρ M : ℕ} (hM_grid : 0 < M)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M_scale • u)) ≤ j)
    (F : Finset (Fin n))
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
      ((phiUpQ n j F.card ρ M : ℚ) : ℝ) := by
  intro q hq L
  by_cases hFn : F.card < n
  · by_cases hFne : F.Nonempty
    · have hcont := rpp_sum_sqrt_cost_sq_le_continuous u hu hM_scale V hvV hL_rank F hFne hFn hF_rank
      exact hcont.2.trans (rpp_continuous_le_phiUpQ hFn hM_grid
        (rppT_bounds (div_nonneg (Finset.sum_nonneg fun i _ =>
          (rppW_bounds (hu i).1.le (hu i).2).1) (Nat.cast_nonneg _)) (by
            have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
            have hsum_le : ∑ i ∈ F, rppW (u i) ≤ ∑ _i ∈ F, (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun i _ => (rppW_bounds (hu i).1.le (hu i).2).2
            rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
            rw [div_le_iff₀ hcard_pos]
            linarith)).1
        (rppT_bounds (div_nonneg (Finset.sum_nonneg fun i _ =>
          (rppW_bounds (hu i).1.le (hu i).2).1) (Nat.cast_nonneg _)) (by
            have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
            have hsum_le : ∑ i ∈ F, rppW (u i) ≤ ∑ _i ∈ F, (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun i _ => (rppW_bounds (hu i).1.le (hu i).2).2
            rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
            rw [div_le_iff₀ hcard_pos]
            linarith)).2
        hcont.1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]
      simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact_mod_cast phiUpQ_nonneg n j 0 ρ M
  · have _hnk : n ≤ F.card := not_lt.mp hFn
    have hphi_eq : ((phiUpQ n j F.card ρ M : ℚ) : ℝ) = 2 * (F.card : ℝ) * (min ρ j : ℝ) := by
      unfold phiUpQ
      split_ifs
      push_cast
      ring
    rw [hphi_eq]
    have hV_mono : L ≤ V := inf_le_left
    have hq2 : ∀ i, q i ≤ 2 := fun i => speedWeight_le_two (hu i).1 (hu i).2
    have hsqrt := sum_sqrt_cost_le q hq hq2 hV_mono hL_rank F hF_rank
    have hsum_nonneg : 0 ≤ ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) :=
      Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
    have hrad_nonneg : 0 ≤ 2 * (F.card : ℝ) * (min ρ j : ℝ) := by positivity
    calc
      (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2
          ≤ (Real.sqrt (2 * (F.card : ℝ) * (min ρ j : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hsum_nonneg hsqrt 2
      _ = 2 * (F.card : ℝ) * (min ρ j : ℝ) := Real.sq_sqrt hrad_nonneg

theorem rpp_sum_sqrt_cost_sq_le_rppRadQ {n j ρ M : ℕ} (hM_grid : 0 < M)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M_scale • u)) ≤ j)
    (F : Finset (Fin n))
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
      ((rppRadQ n j F.card ρ M : ℚ) : ℝ) := by
  intro q hq L
  have h1 := rpp_sum_sqrt_cost_sq_le_phiUpQ hM_grid u hu hM_scale V hvV hL_rank F hF_rank
  have h2 : phiUpQ n j F.card ρ M ≤ 2 * (F.card : ℚ) * (min ρ j : ℚ) :=
    phiUpQ_le_old n j F.card ρ M hM_grid
  have hrad : rppRadQ n j F.card ρ M = phiUpQ n j F.card ρ M := min_eq_right h2
  rw [hrad]
  exact h1

/-- Sharpened R++ margin sum bound from `withinRppQ`:
if `withinRppQ n j g R F.card ρ M = true` (`0 ≤ R`, `0 < M`), then
`∑_{i ∈ F} (2g + 2R √(q_i h_i)) ≤ ρ`. -/
theorem margin_sum_le_of_withinRppQ {n j ρ M : ℕ} (hM_grid : 0 < M)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M_scale • u)) ≤ j)
    (F : Finset (Fin n))
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ)
    {g R : ℚ} (hR : 0 ≤ R) (hw : withinRppQ n j g R F.card ρ M = true) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    ∑ i ∈ F, (2 * (g : ℝ) + 2 * (R : ℝ) * Real.sqrt (q i * leverageScore q hq L i)) ≤ (ρ : ℝ) := by
  intro q hq L
  unfold withinRppQ at hw
  rcases decide_eq_true_eq.mp hw with ⟨hgk, hrad⟩
  have hgk_R : 2 * (g : ℝ) * (F.card : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hgk
  have hrad_R : 4 * (R : ℝ) ^ 2 * ((rppRadQ n j F.card ρ M : ℚ) : ℝ) ≤
      ((ρ : ℝ) - 2 * (g : ℝ) * (F.card : ℝ)) ^ 2 := by exact_mod_cast hrad
  have hR_R : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hrad_nonneg : (0 : ℝ) ≤ ((rppRadQ n j F.card ρ M : ℚ) : ℝ) := by
    exact_mod_cast rppRadQ_nonneg n j F.card ρ M
  have hbud : 2 * (g : ℝ) * (F.card : ℝ) +
      2 * (R : ℝ) * Real.sqrt ((rppRadQ n j F.card ρ M : ℚ) : ℝ) ≤ (ρ : ℝ) :=
    (Budget.sqrt_budget_iff (2 * (g : ℝ) * (F.card : ℝ)) (R : ℝ)
      ((rppRadQ n j F.card ρ M : ℚ) : ℝ) (ρ : ℝ) hR_R hrad_nonneg).mpr ⟨hgk_R, hrad_R⟩
  have hsq_le := rpp_sum_sqrt_cost_sq_le_rppRadQ hM_grid u hu hM_scale V hvV hL_rank F hF_rank
  have hsqrt_le :
      ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) ≤
        Real.sqrt ((rppRadQ n j F.card ρ M : ℚ) : ℝ) :=
    Real.le_sqrt_of_sq_le hsq_le
  have hsum_eq :
      ∑ i ∈ F, (2 * (g : ℝ) + 2 * (R : ℝ) * Real.sqrt (q i * leverageScore q hq L i)) =
        2 * (g : ℝ) * (F.card : ℝ) +
          2 * (R : ℝ) * ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsum_eq]
  have hmul :
      2 * (R : ℝ) * ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) ≤
        2 * (R : ℝ) * Real.sqrt ((rppRadQ n j F.card ρ M : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
  linarith

/-- Kernel sanity verification: on `(n, j, k, ρ) = (17, 12, 6, 2)`, `phiUpQ` strictly improves
on `2 * k * min ρ j = 24` already at grid resolution `M = 16`. -/
theorem phiUpQ_17_12_6_2_lt : phiUpQ 17 12 6 2 16 < 24 := by
  decide +kernel

end ConcavityAndVariance

end RppCore

/-! ## §5  Two-Stage `PB → PD` Bootstrap Closure (`RppBound.lean` §3 & `Staged` Bridge) -/

section StagedPBPD

/-- If `D ∣ N`, `∀ q ∈ P, q ∣ N`, and every `q ∈ P` is prime not dividing `D`, then
`(D * ∏ q ∈ P, q) ∣ N`. -/
theorem mul_prod_dvd_of_dvd_coprime {D N : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ ¬ q ∣ D) (hD : D ∣ N) (hq : ∀ q ∈ P, q ∣ N) :
    (D * ∏ q ∈ P, q) ∣ N := by
  have hPdvd : (∏ q ∈ P, q) ∣ N :=
    Finset.prod_primes_dvd _ (fun q hq' => (hP q hq').1.prime) hq
  have hcop : Nat.Coprime D (∏ q ∈ P, q) := by
    refine Finset.prod_induction (fun q => q) (Nat.Coprime D) ?_ ?_ ?_
    · intro a b ha hb
      exact Nat.Coprime.mul_right ha hb
    · exact Nat.coprime_one_right D
    · intro q hq'
      exact ((Nat.Prime.coprime_iff_not_dvd (hP q hq').1).mpr (hP q hq').2).symm
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hD hPdvd

/-- Converse divisibility extraction from `(D * ∏ q ∈ P, q) ∣ N`. -/
theorem dvd_and_mem_dvd_of_mul_prod_dvd {D N : ℕ} {P : Finset ℕ}
    (h : (D * ∏ q ∈ P, q) ∣ N) :
    D ∣ N ∧ ∀ q ∈ P, q ∣ N :=
  ⟨dvd_trans (dvd_mul_right D _) h,
    fun _ hq => dvd_trans (dvd_trans (Finset.dvd_prod_of_mem _ hq) (dvd_mul_left _ D)) h⟩

/-- Logarithmic lower bound from `(D * ∏ q ∈ P, q) ∣ ∏ v` for positive natural `v`. -/
theorem log_mul_prod_le_log_prod {K : ℕ} (v : Fin K → ℕ) (hv : ∀ i, 0 < v i)
    (D : ℕ) (P : Finset ℕ) (hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i, v i) :
    0 < D * ∏ q ∈ P, q ∧
      Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ) ≤ Real.log (∏ i : Fin K, (v i : ℝ)) := by
  have hNpos : 0 < ∏ i, v i := Finset.prod_pos fun i _ => hv i
  have hpos_DN : 0 < D * ∏ q ∈ P, q := Nat.pos_of_dvd_of_pos hdvd hNpos
  have hle_DN : D * ∏ q ∈ P, q ≤ ∏ i, v i := Nat.le_of_dvd hNpos hdvd
  have hpos_R : (0 : ℝ) < ((D * ∏ q ∈ P, q : ℕ) : ℝ) := by exact_mod_cast hpos_DN
  have hle_R : ((D * ∏ q ∈ P, q : ℕ) : ℝ) ≤ ((∏ i, v i : ℕ) : ℝ) := by exact_mod_cast hle_DN
  have hlog := Real.log_le_log hpos_R hle_R
  rw [Nat.cast_prod] at hlog
  exact ⟨hpos_DN, hlog⟩

/-- **Stage 1 (Prime-Free Pre-Bound PB):**
From a prime-free prior `L < B_prior` and Stage-1 staged closure at target `B_PB` (with PD off)
reaching `Bound₁ (F₁ T₁) ≤ B_PB`, deduce `L < B_PB` without using any prime list `P`. -/
theorem stage1_pb_bound {Λ₁ : Type*} (L B_prior B_PB : ℝ)
    (Sat₁ : (Λ₁ → ℝ) → Prop) (F₁ : ℕ → Λ₁ → ℝ) (Bound₁ : (Λ₁ → ℝ) → ℝ)
    (hprior : L < B_prior)
    (h1_0 : L < B_prior → B_PB ≤ L → Sat₁ (F₁ 0))
    (h1_step : ∀ t, L < B_prior → B_PB ≤ L → Sat₁ (F₁ t) → Sat₁ (F₁ (t + 1)))
    (h1_bound : ∀ G, Sat₁ G → L < Bound₁ G)
    (T₁ : ℕ) (h1_scen : Bound₁ (F₁ T₁) ≤ B_PB) :
    L < B_PB := by
  have hcl := Staged.staged_closure L B_PB Sat₁ F₁ Bound₁ (h1_0 hprior) (h1_step · hprior)
    h1_bound T₁
  rwa [max_eq_left h1_scen] at hcl

/-- **Two-Stage `PB → PD` Bootstrap Closure (`staged_pb_pd_closure`):**
Non-circular two-stage closure:
* **Stage 1 (prime-free PB):** from `log (∏ v) < B_prior`, Stage 1 (PD off) proves
  `log (∏ v) < B_PB` (independent of `P` and `B_target`).
* **Stage 2 (PD-enabled closure):** given `(D * ∏ q ∈ P, q) ∣ ∏ v` and
  `B_target ≤ log (D * ∏ q ∈ P, q)`, closes under prior `B_PB` (and divisibility by `P`) to
  `log (∏ v) < max B_scen B_target`. -/
theorem staged_pb_pd_closure {K : ℕ} {Λ₁ Λ₂ : Type*}
    (v : Fin K → ℕ) (_hv : ∀ i, 0 < v i)
    (D : ℕ) (P : Finset ℕ)
    (B_prior B_PB B_target B_scen : ℝ)
    (Sat₁ : (Λ₁ → ℝ) → Prop) (F₁ : ℕ → Λ₁ → ℝ) (Bound₁ : (Λ₁ → ℝ) → ℝ) (T₁ : ℕ)
    (hprior : Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior)
    (h1_0 : Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior →
      B_PB ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₁ (F₁ 0))
    (h1_step : ∀ t, Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior →
      B_PB ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₁ (F₁ t) → Sat₁ (F₁ (t + 1)))
    (h1_bound : ∀ G, Sat₁ G → Real.log (∏ i : Fin K, (v i : ℝ)) < Bound₁ G)
    (h1_scen : Bound₁ (F₁ T₁) ≤ B_PB)
    (hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin K, v i)
    (_hB_target : B_target ≤ Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ))
    (Sat₂ : (Λ₂ → ℝ) → Prop) (F₂ : ℕ → Λ₂ → ℝ) (Bound₂ : (Λ₂ → ℝ) → ℝ) (T₂ : ℕ)
    (h2_0 : Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB → (∀ q ∈ P, q ∣ ∏ i : Fin K, v i) →
      B_target ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₂ (F₂ 0))
    (h2_step : ∀ t, Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB → (∀ q ∈ P, q ∣ ∏ i : Fin K, v i) →
      B_target ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₂ (F₂ t) → Sat₂ (F₂ (t + 1)))
    (h2_bound : ∀ G, Sat₂ G → Real.log (∏ i : Fin K, (v i : ℝ)) < Bound₂ G)
    (h2_scen : Bound₂ (F₂ T₂) ≤ B_scen) :
    Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB ∧
      Real.log (∏ i : Fin K, (v i : ℝ)) < max B_scen B_target := by
  set L : ℝ := Real.log (∏ i : Fin K, (v i : ℝ))
  have hPB : L < B_PB :=
    stage1_pb_bound L B_prior B_PB Sat₁ F₁ Bound₁ hprior h1_0 h1_step h1_bound T₁ h1_scen
  have hP_dvd : ∀ q ∈ P, q ∣ ∏ i : Fin K, v i := (dvd_and_mem_dvd_of_mul_prod_dvd hdvd).2
  have hPD := Staged.staged_closure L B_target Sat₂ F₂ Bound₂
    (h2_0 hPB hP_dvd) (fun t => h2_step t hPB hP_dvd) h2_bound T₂
  have hmax : max B_target (Bound₂ (F₂ T₂)) ≤ max B_scen B_target := by
    rw [max_comm B_scen B_target]
    exact max_le_max le_rfl h2_scen
  exact ⟨hPB, lt_of_lt_of_le hPD hmax⟩

/-- **Two-Stage `PB → PD` Contradiction:**
Combining `staged_pb_pd_closure` with `max B_scen B_target < log (D * ∏_{q ∈ P} q)` yields `False`. -/
theorem staged_pb_pd_contradiction {K : ℕ} {Λ₁ Λ₂ : Type*}
    (v : Fin K → ℕ) (hv : ∀ i, 0 < v i)
    (D : ℕ) (P : Finset ℕ)
    (B_prior B_PB B_target B_scen : ℝ)
    (Sat₁ : (Λ₁ → ℝ) → Prop) (F₁ : ℕ → Λ₁ → ℝ) (Bound₁ : (Λ₁ → ℝ) → ℝ) (T₁ : ℕ)
    (hprior : Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior)
    (h1_0 : Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior →
      B_PB ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₁ (F₁ 0))
    (h1_step : ∀ t, Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior →
      B_PB ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₁ (F₁ t) → Sat₁ (F₁ (t + 1)))
    (h1_bound : ∀ G, Sat₁ G → Real.log (∏ i : Fin K, (v i : ℝ)) < Bound₁ G)
    (h1_scen : Bound₁ (F₁ T₁) ≤ B_PB)
    (hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin K, v i)
    (Sat₂ : (Λ₂ → ℝ) → Prop) (F₂ : ℕ → Λ₂ → ℝ) (Bound₂ : (Λ₂ → ℝ) → ℝ) (T₂ : ℕ)
    (h2_0 : Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB → (∀ q ∈ P, q ∣ ∏ i : Fin K, v i) →
      B_target ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₂ (F₂ 0))
    (h2_step : ∀ t, Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB → (∀ q ∈ P, q ∣ ∏ i : Fin K, v i) →
      B_target ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₂ (F₂ t) → Sat₂ (F₂ (t + 1)))
    (h2_bound : ∀ G, Sat₂ G → Real.log (∏ i : Fin K, (v i : ℝ)) < Bound₂ G)
    (h2_scen : Bound₂ (F₂ T₂) ≤ B_scen)
    (hnum : max B_scen B_target < Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ)) :
    False := by
  have hB_target : B_target ≤ Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ) :=
    (le_max_right B_scen B_target).trans hnum.le
  have hcl := staged_pb_pd_closure v hv D P B_prior B_PB B_target B_scen
    Sat₁ F₁ Bound₁ T₁ hprior h1_0 h1_step h1_bound h1_scen
    hdvd hB_target Sat₂ F₂ Bound₂ T₂ h2_0 h2_step h2_bound h2_scen
  have hlog_le := (log_mul_prod_le_log_prod v hv D P hdvd).2
  linarith [hcl.2]

/-- End-to-end `WeightedRounding.LRC K` deduction from two-stage `PB → PD` closure over primitive
counterexamples. -/
theorem lrc_of_staged_pb_pd {K : ℕ} {Λ₁ Λ₂ : Type*}
    (D : ℕ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ ¬ q ∣ D)
    (B_prior B_PB B_target B_scen : ℝ)
    (hD : ∀ v : Fin K → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → D ∣ ∏ i, v i)
    (hq : ∀ v : Fin K → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ P, q ∣ ∏ i, v i)
    (hnum : max B_scen B_target < Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ))
    (hclose : ∀ v : Fin K → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (D * ∏ q ∈ P, q) ∣ ∏ i, v i →
      ∃ (Sat₁ : (Λ₁ → ℝ) → Prop) (F₁ : ℕ → Λ₁ → ℝ) (Bound₁ : (Λ₁ → ℝ) → ℝ) (T₁ : ℕ)
        (Sat₂ : (Λ₂ → ℝ) → Prop) (F₂ : ℕ → Λ₂ → ℝ) (Bound₂ : (Λ₂ → ℝ) → ℝ) (T₂ : ℕ),
        Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior ∧
        (Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior →
          B_PB ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₁ (F₁ 0)) ∧
        (∀ t, Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior →
          B_PB ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₁ (F₁ t) → Sat₁ (F₁ (t + 1))) ∧
        (∀ G, Sat₁ G → Real.log (∏ i : Fin K, (v i : ℝ)) < Bound₁ G) ∧
        Bound₁ (F₁ T₁) ≤ B_PB ∧
        (Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB → (∀ q ∈ P, q ∣ ∏ i : Fin K, v i) →
          B_target ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₂ (F₂ 0)) ∧
        (∀ t, Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB → (∀ q ∈ P, q ∣ ∏ i : Fin K, v i) →
          B_target ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₂ (F₂ t) → Sat₂ (F₂ (t + 1))) ∧
        (∀ G, Sat₂ G → Real.log (∏ i : Fin K, (v i : ℝ)) < Bound₂ G) ∧
        Bound₂ (F₂ T₂) ≤ B_scen) :
    WeightedRounding.LRC K := by
  refine lrc_of_no_primitive_counterexample K fun v hv hprim => ?_
  have hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin K, v i :=
    mul_prod_dvd_of_dvd_coprime hP (hD v hv hprim) (hq v hv hprim)
  rcases hclose v hv hprim hdvd with
    ⟨Sat₁, F₁, Bound₁, T₁, Sat₂, F₂, Bound₂, T₂,
      hprior, h1_0, h1_step, h1_bound, h1_scen, h2_0, h2_step, h2_bound, h2_scen⟩
  exact staged_pb_pd_contradiction v hv.1 D P B_prior B_PB B_target B_scen
    Sat₁ F₁ Bound₁ T₁ hprior h1_0 h1_step h1_bound h1_scen hdvd
    Sat₂ F₂ Bound₂ T₂ h2_0 h2_step h2_bound h2_scen hnum

/-- Direct `LonelyRunner.LonelyRunnerPosInt` deduction from two-stage `PB → PD` closure. -/
theorem lonelyRunnerPosInt_of_staged_pb_pd {K : ℕ} {Λ₁ Λ₂ : Type*}
    (D : ℕ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ ¬ q ∣ D)
    (B_prior B_PB B_target B_scen : ℝ)
    (hD : ∀ v : Fin K → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → D ∣ speedProd v)
    (hq : ∀ v : Fin K → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ P, q ∣ speedProd v)
    (hnum : max B_scen B_target < Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ))
    (hclose : ∀ v : Fin K → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (D * ∏ q ∈ P, q) ∣ speedProd v →
      ∃ (Sat₁ : (Λ₁ → ℝ) → Prop) (F₁ : ℕ → Λ₁ → ℝ) (Bound₁ : (Λ₁ → ℝ) → ℝ) (T₁ : ℕ)
        (Sat₂ : (Λ₂ → ℝ) → Prop) (F₂ : ℕ → Λ₂ → ℝ) (Bound₂ : (Λ₂ → ℝ) → ℝ) (T₂ : ℕ),
        Real.log (speedProd v : ℝ) < B_prior ∧
        (Real.log (speedProd v : ℝ) < B_prior →
          B_PB ≤ Real.log (speedProd v : ℝ) → Sat₁ (F₁ 0)) ∧
        (∀ t, Real.log (speedProd v : ℝ) < B_prior →
          B_PB ≤ Real.log (speedProd v : ℝ) → Sat₁ (F₁ t) → Sat₁ (F₁ (t + 1))) ∧
        (∀ G, Sat₁ G → Real.log (speedProd v : ℝ) < Bound₁ G) ∧
        Bound₁ (F₁ T₁) ≤ B_PB ∧
        (Real.log (speedProd v : ℝ) < B_PB → (∀ q ∈ P, q ∣ speedProd v) →
          B_target ≤ Real.log (speedProd v : ℝ) → Sat₂ (F₂ 0)) ∧
        (∀ t, Real.log (speedProd v : ℝ) < B_PB → (∀ q ∈ P, q ∣ speedProd v) →
          B_target ≤ Real.log (speedProd v : ℝ) → Sat₂ (F₂ t) → Sat₂ (F₂ (t + 1))) ∧
        (∀ G, Sat₂ G → Real.log (speedProd v : ℝ) < Bound₂ G) ∧
        Bound₂ (F₂ T₂) ≤ B_scen) :
    LonelyRunnerPosInt K ((1 : ℝ) / (K + 1)) := by
  refine lonelyRunnerPosInt_of_lrc ?_
  refine lrc_of_staged_pb_pd (Λ₁ := Λ₁) (Λ₂ := Λ₂) D P hP B_prior B_PB B_target B_scen
    ?_ ?_ hnum ?_
  · intro v hv hprim
    simpa [Staged.speedProd_eq_prod] using hD v hv hprim
  · intro v hv hprim q hqP
    simpa [Staged.speedProd_eq_prod] using hq v hv hprim q hqP
  · intro v hv hprim hdvd
    simpa [Staged.speedProd_eq_prod, Staged.cast_speedProd_eq_prod] using hclose v hv hprim hdvd

/-- **Cell-Table Two-Stage `PB → PD` Closure (`staged_cells_pb_pd_closure`):**
Connects Stage-1 prime-free cell tables (`Staged.staged_cells_log_prod_lt` at `B_PB`) to Stage-2
PD-enabled cell tables (closing at `B_scen` under prior `B_PB` and target `B_target`). -/
theorem staged_cells_pb_pd_closure {Cell₁ Cell₂ : Type*} {n S₁ S₂ : ℕ}
    (v : Fin n → ℕ) (_hv : ∀ i, 0 < v i)
    (D : ℕ) (P : Finset ℕ) (hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin n, v i)
    (rank₁ m₁ : Cell₁ → ℕ) (X₁ : Cell₁ → ℚ)
    (F₁_stage : ℕ → ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (ds₁ : ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (B'₁ : Cell₁ → ℚ) (B_PB : ℚ) (cert₁ : Cell₁ → Staged.RatLogCert)
    (B_prior : ℝ) (hprior : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior)
    (hcell₁ : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior →
      ∃ (c : Cell₁) (tSum : Fin (m₁ c) → ℝ),
        Staged.SectionBoundHolds v (rank₁ c) (m₁ c) (X₁ c) tSum ∧
        (∀ j : Fin (m₁ c), (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₁ c), (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₁ c), (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₁ : ∀ c : Cell₁,
      Staged.checkCellFinal n (rank₁ c) (m₁ c) (X₁ c) (F₁_stage S₁ c)
        (ds₁ c) (B'₁ c) B_PB (cert₁ c) = true)
    (rank₂ m₂ : Cell₂ → ℕ) (X₂ : Cell₂ → ℚ)
    (F₂_stage : ℕ → ∀ c : Cell₂, Fin (m₂ c) → ℚ)
    (ds₂ : ∀ c : Cell₂, Fin (m₂ c) → ℚ)
    (B'₂ : Cell₂ → ℚ) (B_target B_scen : ℚ) (cert₂ : Cell₂ → Staged.RatLogCert)
    (_hB_target : (B_target : ℝ) ≤ Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ))
    (hcell₂ : Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) →
      (∀ q ∈ P, q ∣ ∏ i : Fin n, v i) →
      ∃ (c : Cell₂) (tSum : Fin (m₂ c) → ℝ),
        Staged.SectionBoundHolds v (rank₂ c) (m₂ c) (X₂ c) tSum ∧
        (∀ j : Fin (m₂ c), (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂, (B_target : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₂ c), (F₂_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₂ c), (F₂_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₂ : ∀ c : Cell₂,
      Staged.checkCellFinal n (rank₂ c) (m₂ c) (X₂ c) (F₂_stage S₂ c)
        (ds₂ c) (B'₂ c) B_scen (cert₂ c) = true) :
    Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) ∧
      Real.log (∏ i : Fin n, (v i : ℝ)) < max (B_scen : ℝ) (B_target : ℝ) := by
  classical
  have hPB : Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) :=
    Staged.staged_cells_log_prod_lt v rank₁ m₁ X₁ F₁_stage ds₁ B'₁ B_PB cert₁
      (hcell₁ hprior) hfinal₁
  have hP_dvd : ∀ q ∈ P, q ∣ ∏ i : Fin n, v i := (dvd_and_mem_dvd_of_mul_prod_dvd hdvd).2
  rcases hcell₂ hPB hP_dvd with ⟨c, tSum, hsec, h0_uncond, hstep_S⟩
  set L : ℝ := Real.log (∏ i : Fin n, (v i : ℝ))
  let Sat : (Fin (m₂ c) → ℝ) → Prop := fun G => ∀ j : Fin (m₂ c), G j ≤ tSum j
  let F : ℕ → Fin (m₂ c) → ℝ := fun s j => (F₂_stage (min s S₂) c j : ℝ)
  let Bound : (Fin (m₂ c) → ℝ) → ℝ :=
    fun G => if ∀ j : Fin (m₂ c), (F₂_stage S₂ c j : ℝ) ≤ G j then (B'₂ c : ℝ) else L + 1
  have h0 : (B_target : ℝ) ≤ L → Sat (F 0) := by
    intro _ j
    change (F₂_stage (min 0 S₂) c j : ℝ) ≤ tSum j
    rw [Nat.zero_min]
    exact h0_uncond j
  have hstep : ∀ s : ℕ, (B_target : ℝ) ≤ L → Sat (F s) → Sat (F (s + 1)) := by
    intro s hBL hsat
    by_cases hs : s < S₂
    · have hmin1 : min s S₂ = s := Nat.min_eq_left hs.le
      have hmin2 : min (s + 1) S₂ = s + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hs)
      intro j
      change (F₂_stage (min (s + 1) S₂) c j : ℝ) ≤ tSum j
      rw [hmin2]
      refine hstep_S s hs hBL (fun i => ?_) j
      have hi := hsat i
      change (F₂_stage (min s S₂) c i : ℝ) ≤ tSum i at hi
      rwa [hmin1] at hi
    · have hmin_eq : min (s + 1) S₂ = min s S₂ := by
        have hle : S₂ ≤ s := Nat.le_of_not_lt hs
        rw [Nat.min_eq_right hle, Nat.min_eq_right (hle.trans (Nat.le_succ s))]
      intro j
      change (F₂_stage (min (s + 1) S₂) c j : ℝ) ≤ tSum j
      rw [hmin_eq]
      exact hsat j
  have hbound : ∀ G : Fin (m₂ c) → ℝ, Sat G → L < Bound G := by
    intro G hG
    dsimp only [Bound]
    split_ifs with hFG
    · have hsatS : ∀ j : Fin (m₂ c), (F₂_stage S₂ c j : ℝ) ≤ tSum j :=
        fun j => (hFG j).trans (hG j)
      exact (Staged.log_prod_lt_of_checkCellFinal v hsec hsatS (hfinal₂ c)).1
    · linarith
  have hclosure := Staged.staged_closure L (B_target : ℝ) Sat F Bound h0 hstep hbound S₂
  have hFS : Bound (F S₂) = (B'₂ c : ℝ) := by
    dsimp only [Bound, F]
    have htriv : ∀ j : Fin (m₂ c), (F₂_stage S₂ c j : ℝ) ≤ (F₂_stage (min S₂ S₂) c j : ℝ) := by
      intro j; rw [Nat.min_self]
    split_ifs
    rfl
  rw [hFS] at hclosure
  have hBB : (B'₂ c : ℝ) ≤ (B_scen : ℝ) := by
    have hchk := hfinal₂ c
    unfold Staged.checkCellFinal at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact_mod_cast hchk.1.2
  have hmax : max (B_target : ℝ) (B'₂ c : ℝ) ≤ max (B_scen : ℝ) (B_target : ℝ) := by
    rw [max_comm (B_scen : ℝ) (B_target : ℝ)]
    exact max_le_max le_rfl hBB
  exact ⟨hPB, lt_of_lt_of_le hclosure hmax⟩

/-- Direct contradiction form of `staged_cells_pb_pd_closure` when
`max B_scen B_target < log (D * ∏ q ∈ P, q)`. -/
theorem staged_cells_pb_pd_contradiction {Cell₁ Cell₂ : Type*} {n S₁ S₂ : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (D : ℕ) (P : Finset ℕ) (hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin n, v i)
    (rank₁ m₁ : Cell₁ → ℕ) (X₁ : Cell₁ → ℚ)
    (F₁_stage : ℕ → ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (ds₁ : ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (B'₁ : Cell₁ → ℚ) (B_PB : ℚ) (cert₁ : Cell₁ → Staged.RatLogCert)
    (B_prior : ℝ) (hprior : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior)
    (hcell₁ : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior →
      ∃ (c : Cell₁) (tSum : Fin (m₁ c) → ℝ),
        Staged.SectionBoundHolds v (rank₁ c) (m₁ c) (X₁ c) tSum ∧
        (∀ j : Fin (m₁ c), (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₁ c), (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₁ c), (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₁ : ∀ c : Cell₁,
      Staged.checkCellFinal n (rank₁ c) (m₁ c) (X₁ c) (F₁_stage S₁ c)
        (ds₁ c) (B'₁ c) B_PB (cert₁ c) = true)
    (rank₂ m₂ : Cell₂ → ℕ) (X₂ : Cell₂ → ℚ)
    (F₂_stage : ℕ → ∀ c : Cell₂, Fin (m₂ c) → ℚ)
    (ds₂ : ∀ c : Cell₂, Fin (m₂ c) → ℚ)
    (B'₂ : Cell₂ → ℚ) (B_target B_scen : ℚ) (cert₂ : Cell₂ → Staged.RatLogCert)
    (hcell₂ : Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) →
      (∀ q ∈ P, q ∣ ∏ i : Fin n, v i) →
      ∃ (c : Cell₂) (tSum : Fin (m₂ c) → ℝ),
        Staged.SectionBoundHolds v (rank₂ c) (m₂ c) (X₂ c) tSum ∧
        (∀ j : Fin (m₂ c), (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂, (B_target : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₂ c), (F₂_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₂ c), (F₂_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₂ : ∀ c : Cell₂,
      Staged.checkCellFinal n (rank₂ c) (m₂ c) (X₂ c) (F₂_stage S₂ c)
        (ds₂ c) (B'₂ c) B_scen (cert₂ c) = true)
    (hnum : max (B_scen : ℝ) (B_target : ℝ) < Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ)) :
    False := by
  have hB_target : (B_target : ℝ) ≤ Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ) :=
    (le_max_right (B_scen : ℝ) (B_target : ℝ)).trans hnum.le
  have hcl := staged_cells_pb_pd_closure v hv D P hdvd
    rank₁ m₁ X₁ F₁_stage ds₁ B'₁ B_PB cert₁ B_prior hprior hcell₁ hfinal₁
    rank₂ m₂ X₂ F₂_stage ds₂ B'₂ B_target B_scen cert₂ hB_target hcell₂ hfinal₂
  have hlog_le := (log_mul_prod_le_log_prod v hv D P hdvd).2
  linarith [hcl.2]

/-- End-to-end `LonelyRunner.LonelyRunnerPosInt n (1 / (n + 1))` deduction from two-stage
cell-table `PB → PD` closure (`staged_cells_pb_pd_closure` + `Staged.staged_cells_log_prod_lt`). -/
theorem lonelyRunnerPosInt_of_staged_cells_pb_pd {Cell₁ Cell₂ : Type*} {n S₁ S₂ : ℕ}
    (D : ℕ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ ¬ q ∣ D)
    (hD : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ P, q ∣ speedProd v)
    (rank₁ m₁ : Cell₁ → ℕ) (X₁ : Cell₁ → ℚ)
    (F₁_stage : ℕ → ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (ds₁ : ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (B'₁ : Cell₁ → ℚ) (B_PB : ℚ) (cert₁ : Cell₁ → Staged.RatLogCert)
    (B_prior : ℝ)
    (hprior : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        Real.log (speedProd v : ℝ) < B_prior)
    (hcell₁ : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < B_prior →
      ∃ (c : Cell₁) (tSum : Fin (m₁ c) → ℝ),
        Staged.SectionBoundHolds v (rank₁ c) (m₁ c) (X₁ c) tSum ∧
        (∀ j : Fin (m₁ c), (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin (m₁ c), (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₁ c), (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₁ : ∀ c : Cell₁,
      Staged.checkCellFinal n (rank₁ c) (m₁ c) (X₁ c) (F₁_stage S₁ c)
        (ds₁ c) (B'₁ c) B_PB (cert₁ c) = true)
    (rank₂ m₂ : Cell₂ → ℕ) (X₂ : Cell₂ → ℚ)
    (F₂_stage : ℕ → ∀ c : Cell₂, Fin (m₂ c) → ℚ)
    (ds₂ : ∀ c : Cell₂, Fin (m₂ c) → ℚ)
    (B'₂ : Cell₂ → ℚ) (B_target B_scen : ℚ) (cert₂ : Cell₂ → Staged.RatLogCert)
    (hcell₂ : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      Real.log (speedProd v : ℝ) < (B_PB : ℝ) →
      (∀ q ∈ P, q ∣ speedProd v) →
      ∃ (c : Cell₂) (tSum : Fin (m₂ c) → ℝ),
        Staged.SectionBoundHolds v (rank₂ c) (m₂ c) (X₂ c) tSum ∧
        (∀ j : Fin (m₂ c), (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin (m₂ c), (F₂_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₂ c), (F₂_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₂ : ∀ c : Cell₂,
      Staged.checkCellFinal n (rank₂ c) (m₂ c) (X₂ c) (F₂_stage S₂ c)
        (ds₂ c) (B'₂ c) B_scen (cert₂ c) = true)
    (hnum : max (B_scen : ℝ) (B_target : ℝ) < Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ)) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine lonelyRunnerPosInt_of_lrc (lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  have hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin n, v i :=
    mul_prod_dvd_of_dvd_coprime hP
      (by simpa [Staged.speedProd_eq_prod] using hD v hv hprim)
      (fun q hqP => by simpa [Staged.speedProd_eq_prod] using hq v hv hprim q hqP)
  have hpr : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior := by
    simpa [Staged.cast_speedProd_eq_prod] using hprior v hv hprim
  have hc₁ : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior →
      ∃ (c : Cell₁) (tSum : Fin (m₁ c) → ℝ),
        Staged.SectionBoundHolds v (rank₁ c) (m₁ c) (X₁ c) tSum ∧
        (∀ j : Fin (m₁ c), (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₁ c), (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₁ c), (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)) := by
    intro h
    simpa [Staged.cast_speedProd_eq_prod] using hcell₁ v hv hprim (by simpa [Staged.cast_speedProd_eq_prod] using h)
  have hc₂ : Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) →
      (∀ q ∈ P, q ∣ ∏ i : Fin n, v i) →
      ∃ (c : Cell₂) (tSum : Fin (m₂ c) → ℝ),
        Staged.SectionBoundHolds v (rank₂ c) (m₂ c) (X₂ c) tSum ∧
        (∀ j : Fin (m₂ c), (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂, (B_target : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₂ c), (F₂_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₂ c), (F₂_stage (s + 1) c j : ℝ) ≤ tSum j)) := by
    intro h1 h2
    simpa [Staged.cast_speedProd_eq_prod] using hcell₂ v hv hprim
      (by simpa [Staged.cast_speedProd_eq_prod] using h1)
      (fun q hqP => by simpa [Staged.speedProd_eq_prod] using h2 q hqP)
  exact staged_cells_pb_pd_contradiction v hv.1 D P hdvd
    rank₁ m₁ X₁ F₁_stage ds₁ B'₁ B_PB cert₁ B_prior hpr hc₁ hfinal₁
    rank₂ m₂ X₂ F₂_stage ds₂ B'₂ B_target B_scen cert₂ hc₂ hfinal₂ hnum

end StagedPBPD

/-! ## §6  T7 Coloop-Free Matroid Proper-Flat Bound (`RppBound.lean` §4) -/

section MatroidProperFlat

/-- Finite matroid rank function `rk : Finset α → ℕ` satisfying the four standard axioms:
`rk ∅ = 0`, `rk A ≤ A.card`, monotonicity, and submodularity. -/
structure FinMatroidRank (α : Type*) [DecidableEq α] where
  rk : Finset α → ℕ
  rk_empty : rk ∅ = 0
  rk_le_card : ∀ A : Finset α, rk A ≤ A.card
  rk_mono : ∀ {A B : Finset α}, A ⊆ B → rk A ≤ rk B
  rk_submod : ∀ A B : Finset α, rk (A ∪ B) + rk (A ∩ B) ≤ rk A + rk B

namespace FinMatroidRank

variable {α : Type*} [DecidableEq α]

/-- A subset `E` is coloop-free in `M` when deleting any `e ∈ E` does not drop its rank. -/
def ColoopFree (M : FinMatroidRank α) (E : Finset α) : Prop :=
  ∀ e ∈ E, M.rk (E.erase e) = M.rk E

/-- `F ⊆ E` is a flat of `M` on ground set `E` if adding any element of `E \ F` strictly
increases the rank. -/
def IsFlat (M : FinMatroidRank α) (E F : Finset α) : Prop :=
  F ⊆ E ∧ ∀ e ∈ E \ F, M.rk F < M.rk (insert e F)

/-- Matroid contraction `M / F` with rank function `A ↦ M.rk (A ∪ F) - M.rk F`. -/
def contract (M : FinMatroidRank α) (F : Finset α) : FinMatroidRank α where
  rk A := M.rk (A ∪ F) - M.rk F
  rk_empty := by simp
  rk_le_card A := by
    have hsub := M.rk_submod A F
    have hcard := M.rk_le_card A
    omega
  rk_mono {A B} hAB := by
    have hsub : A ∪ F ⊆ B ∪ F := by
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      exact hx.elim (fun h => Or.inl (hAB h)) Or.inr
    have hmono := M.rk_mono hsub
    omega
  rk_submod A B := by
    have hunion : (A ∪ B) ∪ F = (A ∪ F) ∪ (B ∪ F) := by
      ext x; simp only [Finset.mem_union]; tauto
    have hinter : (A ∩ B) ∪ F = (A ∪ F) ∩ (B ∪ F) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]; tauto
    have hsub := M.rk_submod (A ∪ F) (B ∪ F)
    have hF1 : M.rk F ≤ M.rk (A ∪ F) := M.rk_mono Finset.subset_union_right
    have hF2 : M.rk F ≤ M.rk (B ∪ F) := M.rk_mono Finset.subset_union_right
    have hF3 : M.rk F ≤ M.rk ((A ∪ B) ∪ F) := M.rk_mono Finset.subset_union_right
    have hF4 : M.rk F ≤ M.rk ((A ∩ B) ∪ F) := M.rk_mono Finset.subset_union_right
    rw [← hunion, ← hinter] at hsub
    omega

@[simp]
theorem contract_rk (M : FinMatroidRank α) (F A : Finset α) :
    (M.contract F).rk A = M.rk (A ∪ F) - M.rk F := rfl

/-- Coloops of `M / F` are coloops of `M`: if `E` is coloop-free in `M` and `F ⊆ E`, then
`E \ F` is coloop-free in `M.contract F`. -/
theorem coloopFree_contract (M : FinMatroidRank α) {E F : Finset α}
    (hcf : M.ColoopFree E) (hFE : F ⊆ E) :
    (M.contract F).ColoopFree (E \ F) := by
  intro e he
  have heE : e ∈ E := (Finset.mem_sdiff.mp he).1
  have heF : e ∉ F := (Finset.mem_sdiff.mp he).2
  have hunion_erase : ((E \ F).erase e) ∪ F = E.erase e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro (⟨hne, hxE, _⟩ | hxF)
      · exact ⟨hne, hxE⟩
      · exact ⟨fun h => heF (h ▸ hxF), hFE hxF⟩
    · rintro ⟨hne, hxE⟩
      by_cases hxF : x ∈ F
      · exact Or.inr hxF
      · exact Or.inl ⟨hne, hxE, hxF⟩
  have hunion_sdiff : (E \ F) ∪ F = E := Finset.sdiff_union_of_subset hFE
  simp only [contract_rk, hunion_erase, hunion_sdiff, hcf e heE]

/-- Every coloop-free set `G` of positive rank has strictly more elements than its rank. -/
theorem coloopFree_rk_lt_card (M : FinMatroidRank α) {G : Finset α}
    (hcf : M.ColoopFree G) (hpos : 0 < M.rk G) :
    M.rk G < G.card := by
  have hle := M.rk_le_card G
  by_contra hnot
  have heq : M.rk G = G.card := by omega
  have hGne : G.Nonempty := Finset.card_pos.mp (by omega)
  rcases hGne with ⟨e, he⟩
  have hdel := hcf e he
  have hdel_le := M.rk_le_card (G.erase e)
  have hcard_erase : (G.erase e).card = G.card - 1 := Finset.card_erase_of_mem he
  omega

/-- **T7 Coloop-Free Matroid Proper-Flat Bound (additive form):**
If `M` is coloop-free on `E`, `F ⊆ E`, and `M.rk F < M.rk E`, then
`F.card + (M.rk E - M.rk F) + 1 ≤ E.card`. -/
theorem proper_flat_card_add_le (M : FinMatroidRank α) {E F : Finset α}
    (hcf : M.ColoopFree E) (hFE : F ⊆ E) (hrk : M.rk F < M.rk E) :
    F.card + (M.rk E - M.rk F) + 1 ≤ E.card := by
  have hcf_c := M.coloopFree_contract hcf hFE
  have hunion : (E \ F) ∪ F = E := Finset.sdiff_union_of_subset hFE
  have hrk_c : (M.contract F).rk (E \ F) = M.rk E - M.rk F := by
    rw [contract_rk, hunion]
  have hpos_c : 0 < (M.contract F).rk (E \ F) := by
    rw [hrk_c]
    omega
  have hlt := (M.contract F).coloopFree_rk_lt_card hcf_c hpos_c
  rw [hrk_c, Finset.card_sdiff_of_subset hFE] at hlt
  have hFE_card : F.card ≤ E.card := Finset.card_le_card hFE
  omega

/-- **T7 Coloop-Free Matroid Proper-Flat Bound (`proper_flat_card_le`):**
If `M` is coloop-free on `E`, `F ⊆ E`, and `M.rk F < M.rk E`, then
`F.card ≤ E.card - (M.rk E - M.rk F) - 1`. -/
theorem proper_flat_card_le (M : FinMatroidRank α) {E F : Finset α}
    (hcf : M.ColoopFree E) (hFE : F ⊆ E) (hrk : M.rk F < M.rk E) :
    F.card ≤ E.card - (M.rk E - M.rk F) - 1 := by
  have h := M.proper_flat_card_add_le hcf hFE hrk
  omega

/-- Proper flat (`IsFlat M E F` and `F ⊂ E`) automatically implies `M.rk F < M.rk E`,
yielding `F.card ≤ E.card - (M.rk E - M.rk F) - 1`. -/
theorem proper_flat_card_le_of_isFlat (M : FinMatroidRank α) {E F : Finset α}
    (hcf : M.ColoopFree E) (hflat : M.IsFlat E F) (hssub : F ⊂ E) :
    F.card ≤ E.card - (M.rk E - M.rk F) - 1 := by
  obtain ⟨e, heE, heF⟩ := Finset.exists_of_ssubset hssub
  have hrk_lt : M.rk F < M.rk (insert e F) := hflat.2 e (Finset.mem_sdiff.mpr ⟨heE, heF⟩)
  have hsub : insert e F ⊆ E := Finset.insert_subset_iff.mpr ⟨heE, hflat.1⟩
  have hrk : M.rk F < M.rk E := lt_of_lt_of_le hrk_lt (M.rk_mono hsub)
  exact M.proper_flat_card_le hcf hflat.1 hrk

/-- **T7 Index Specialization (`proper_flat_card_le_t7`):**
When `|E| = n - s`, `M.rk E = j - s + 1`, `M.rk F = ρ` (`s ≤ j`, `ρ < j - s + 1`),
any subset `F ⊆ E` of rank `ρ` satisfies `|F| ≤ n - j - 2 + ρ` (and `j + 2 ≤ n`). -/
theorem proper_flat_card_le_t7 (M : FinMatroidRank α) {E F : Finset α}
    {n j s ρ : ℕ} (hsj : s ≤ j) (hE_card : E.card = n - s)
    (hE_rk : M.rk E = j - s + 1) (hF_rk : M.rk F = ρ)
    (hcf : M.ColoopFree E) (hFE : F ⊆ E) (hρ : ρ < j - s + 1) :
    j + 2 ≤ n ∧ F.card ≤ n - j - 2 + ρ := by
  have hE_pos : 0 < M.rk E := by rw [hE_rk]; omega
  have hE_lt := M.coloopFree_rk_lt_card hcf hE_pos
  rw [hE_card, hE_rk] at hE_lt
  have hsn : s ≤ n := by
    by_contra h
    have h0 : n - s = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0] at hE_lt
    omega
  have hjn : j + 2 ≤ n := by
    calc
      j + 2 = (j - s + s) + 2 := by rw [Nat.sub_add_cancel hsj]
      _ = (j - s + 2) + s := by ring
      _ ≤ (n - s) + s := by gcongr; exact hE_lt
      _ = n := Nat.sub_add_cancel hsn
  have hadd := M.proper_flat_card_add_le hcf hFE (by omega)
  rw [hE_card, hE_rk, hF_rk] at hadd
  have h1 : j - s + 1 - ρ + ρ = j - s + 1 := Nat.sub_add_cancel (by omega)
  have h2 : F.card + (j + 1) + 1 ≤ n + ρ := by
    calc
      F.card + (j + 1) + 1
          = F.card + ((j - s + s) + 1) + 1 := by rw [Nat.sub_add_cancel hsj]
      _ = F.card + ((j - s + 1 - ρ + ρ) + s) + 1 := by rw [h1]; ring
      _ = (F.card + (j - s + 1 - ρ) + 1) + ρ + s := by ring
      _ ≤ (n - s) + ρ + s := by gcongr
      _ = n + ρ := by rw [Nat.add_right_comm, Nat.sub_add_cancel hsn]
  exact ⟨hjn, by omega⟩

/-- **T7 Contraction Specialization (`contracted_proper_flat_card_le_t7`):**
For a parallel class `C ⊆ E` with `C.card = k` and `M.rk C = 1`, any proper flat `G ⊆ E \ C`
of contraction rank `(M.contract C).rk G = ρ' < j - s` satisfies `G.card ≤ n - j - k - 1 + ρ'`. -/
theorem contracted_proper_flat_card_le_t7 (M : FinMatroidRank α) {E C G : Finset α}
    {n j s k ρ' : ℕ} (hsj : s ≤ j) (hE_card : E.card = n - s)
    (hE_rk : M.rk E = j - s + 1) (hC_card : C.card = k) (hC_rk : M.rk C = 1)
    (hcf : M.ColoopFree E) (hCE : C ⊆ E) (hG : G ⊆ E \ C)
    (hG_rk : (M.contract C).rk G = ρ') (hρ' : ρ' < j - s) :
    G.card ≤ n - j - k - 1 + ρ' := by
  have hcf_c := M.coloopFree_contract hcf hCE
  have hunion : (E \ C) ∪ C = E := Finset.sdiff_union_of_subset hCE
  have hEC_rk : (M.contract C).rk (E \ C) = j - s := by
    rw [contract_rk, hunion, hE_rk, hC_rk]
    omega
  have hadd := (M.contract C).proper_flat_card_add_le hcf_c hG (by omega)
  rw [Finset.card_sdiff_of_subset hCE, hE_card, hC_card, hEC_rk, hG_rk] at hadd
  have hsn : s ≤ n := by
    by_contra h
    have h0 : n - s = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0] at hadd
    omega
  have h1 : j - s - ρ' + ρ' = j - s := Nat.sub_add_cancel (by omega)
  have hkn : k ≤ n - s := by
    have := Finset.card_le_card hCE
    rw [hE_card, hC_card] at this
    exact this
  have h2 : G.card + j + k + 1 ≤ n + ρ' := by
    calc
      G.card + j + k + 1
          = G.card + (j - s - ρ' + ρ' + s) + k + 1 := by rw [h1, Nat.sub_add_cancel hsj]
      _ = (G.card + (j - s - ρ') + 1) + k + ρ' + s := by ring
      _ ≤ (n - s - k) + k + ρ' + s := by gcongr
      _ = (n - s) + ρ' + s := by rw [Nat.sub_add_cancel hkn]
      _ = n + ρ' := by rw [Nat.add_right_comm, Nat.sub_add_cancel hsn]
  omega

end FinMatroidRank

section LinearSubspaceMatroid

open WeightedRounding

variable {n : ℕ}

/-- Linear subspace matroid `M(V)` on `Fin n` using `matroidRank V`. -/
noncomputable def subspaceMatroid (V : Submodule ℝ (Fin n → ℝ)) : FinMatroidRank (Fin n) where
  rk := matroidRank V
  rk_empty := matroidRank_empty V
  rk_le_card := matroidRank_le_card V
  rk_mono := fun h => matroidRank_mono V h
  rk_submod := submodular_subspace_rank V

/-- Compatibility of `subspaceMatroid` contraction with `contractSubspace`. -/
theorem subspaceMatroid_contract_rk (V : Submodule ℝ (Fin n → ℝ)) (C G : Finset (Fin n)) :
    ((subspaceMatroid V).contract C).rk G = (subspaceMatroid (contractSubspace V C)).rk G := by
  change matroidRank V (G ∪ C) - matroidRank V C = matroidRank (contractSubspace V C) G
  have h := matroidRank_contractSubspace V C G
  omega

/-- The set of coordinate coloops `{k : Fin n | e_k ∈ V}` of a subspace `V`. -/
noncomputable def coloopSet (V : Submodule ℝ (Fin n → ℝ)) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun k => Pi.single k (1 : ℝ) ∈ V) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_coloopSet {V : Submodule ℝ (Fin n → ℝ)} {k : Fin n} :
    k ∈ coloopSet V ↔ Pi.single k (1 : ℝ) ∈ V := by
  unfold coloopSet
  simp

private def coordKer (V : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) : Submodule ℝ V :=
  LinearMap.ker ((restrictToF F).domRestrict V)

private theorem mem_coordKer (V : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) (v : V) :
    v ∈ coordKer V F ↔ ∀ i ∈ F, (v : Fin n → ℝ) i = 0 := by
  simp only [coordKer, LinearMap.mem_ker, LinearMap.domRestrict_apply]
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    ext ⟨i, hi⟩
    exact h i hi

private theorem matroidRank_add_finrank_coordKer (V : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) :
    matroidRank V F + Module.finrank ℝ (coordKer V F) = Module.finrank ℝ V := by
  have h := LinearMap.finrank_range_add_finrank_ker ((restrictToF F).domRestrict V)
  rw [LinearMap.range_domRestrict] at h
  exact h

/-- The coloop complement `E = (coloopSet V)ᶜ` is coloop-free in `M(V)`. -/
theorem subspace_coloopFree (V : Submodule ℝ (Fin n → ℝ)) :
    (subspaceMatroid V).ColoopFree (coloopSet V)ᶜ := by
  set S : Finset (Fin n) := coloopSet V
  intro k hkE
  have hkS : k ∉ S := Finset.mem_compl.mp hkE
  have hsingle_nmem : Pi.single k (1 : ℝ) ∉ V := by
    intro hmem
    exact hkS (mem_coloopSet.mpr hmem)
  have hker_eq : coordKer V (Sᶜ.erase k) = coordKer V Sᶜ := by
    apply le_antisymm
    · intro x hx
      rw [mem_coordKer] at hx ⊢
      have hzero_on : ∀ i ∈ Sᶜ.erase k, (x : Fin n → ℝ) i = 0 := hx
      set y : Fin n → ℝ := (x : Fin n → ℝ) - ∑ i ∈ S, (x : Fin n → ℝ) i • Pi.single i (1 : ℝ)
      have hyV : y ∈ V := by
        refine V.sub_mem x.2 (Submodule.sum_mem V fun i hi => ?_)
        have hiV : Pi.single i (1 : ℝ) ∈ V := mem_coloopSet.mp hi
        exact V.smul_mem _ hiV
      have hy_eq : y = (x : Fin n → ℝ) k • Pi.single k (1 : ℝ) := by
        ext j
        simp only [y, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hjk : j = k
        · have hsum0 : ∑ i ∈ S, (x : Fin n → ℝ) i * (if j = i then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne : j ≠ i := fun h => hkS (hjk ▸ h ▸ hi)
            simp [hne]
          rw [hsum0, sub_zero]
          simp [hjk]
        · have hne_k : (if j = k then (1 : ℝ) else 0) = 0 := by simp [hjk]
          rw [hne_k, mul_zero]
          by_cases hjS : j ∈ S
          · rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij
              simp [hij.symm]
            · intro hnot
              exact False.elim (hnot hjS)
          · have hjEc : j ∈ Sᶜ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_compl.mpr hjS⟩
            have hxj0 := hzero_on j hjEc
            have hsum0 : ∑ i ∈ S, (x : Fin n → ℝ) i * (if j = i then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hne : j ≠ i := fun h => hjS (h ▸ hi)
              simp [hne]
            rw [hxj0, hsum0, sub_zero]
      have hxk0 : (x : Fin n → ℝ) k = 0 := by
        by_contra hne
        have hmem_single : Pi.single k (1 : ℝ) ∈ V := by
          have hsmul : (((x : Fin n → ℝ) k)⁻¹) • y ∈ V := V.smul_mem _ hyV
          rw [hy_eq, smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul
          exact hsmul
        exact hsingle_nmem hmem_single
      intro i hi
      by_cases hik : i = k
      · subst hik; exact hxk0
      · exact hzero_on i (Finset.mem_erase.mpr ⟨hik, hi⟩)
    · intro x hx
      rw [mem_coordKer] at hx ⊢
      exact fun i hi => hx i (Finset.erase_subset k Sᶜ hi)
  have hr1 := matroidRank_add_finrank_coordKer V (Sᶜ.erase k)
  have hr2 := matroidRank_add_finrank_coordKer V Sᶜ
  rw [hker_eq] at hr1
  change matroidRank V (Sᶜ.erase k) = matroidRank V Sᶜ
  omega

/-- Rank of `(coloopSet V)ᶜ` in `M(V)` equals `dim V - |(coloopSet V)|`. -/
theorem matroidRank_compl_coloops (V : Submodule ℝ (Fin n → ℝ)) :
    (coloopSet V).card ≤ Module.finrank ℝ V ∧
      matroidRank V (coloopSet V)ᶜ = Module.finrank ℝ V - (coloopSet V).card := by
  set S : Finset (Fin n) := coloopSet V
  let f : (S → ℝ) →ₗ[ℝ] coordKer V Sᶜ := {
    toFun := fun c => ⟨⟨∑ i : S, c i • Pi.single i.1 (1 : ℝ),
      Submodule.sum_mem V fun i _ => V.smul_mem _ (mem_coloopSet.mp i.2)⟩, by
        rw [mem_coordKer]
        intro j hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hji : j ≠ i.1 := fun h => (Finset.mem_compl.mp hj) (h ▸ i.2)
        simp [hji]⟩
    map_add' := fun c d => by
      ext j
      simp [add_mul, Finset.sum_add_distrib]
    map_smul' := fun r c => by
      ext j
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  }
  have hbij : Function.Bijective f := by
    constructor
    · intro c d hcd
      ext ⟨i, hi⟩
      have hj := congrFun (congrArg (fun x : coordKer V Sᶜ => (x : Fin n → ℝ)) hcd) i
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply] at hj
      have hsum_c : ∑ k : S, c k * (if i = k.1 then (1 : ℝ) else 0) = c ⟨i, hi⟩ := by
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro k _ hk
          have hik : i ≠ k.1 := fun h => hk (Subtype.ext h.symm)
          simp [hik]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      have hsum_d : ∑ k : S, d k * (if i = k.1 then (1 : ℝ) else 0) = d ⟨i, hi⟩ := by
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro k _ hk
          have hik : i ≠ k.1 := fun h => hk (Subtype.ext h.symm)
          simp [hik]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      linarith
    · rintro ⟨⟨x, hxV⟩, hxker⟩
      refine ⟨fun i => x i.1, ?_⟩
      ext j
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply]
      rw [mem_coordKer] at hxker
      by_cases hjS : j ∈ S
      · rw [Finset.sum_eq_single ⟨j, hjS⟩]
        · simp
        · intro k _ hk
          have hjk : j ≠ k.1 := fun h => hk (Subtype.ext h.symm)
          simp [hjk]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      · have hjEc : j ∈ Sᶜ := Finset.mem_compl.mpr hjS
        have hxj0 : x j = 0 := hxker j hjEc
        rw [hxj0]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hjk : j ≠ k.1 := fun h => hjS (h ▸ k.2)
        simp [hjk]
  have hequiv : (S → ℝ) ≃ₗ[ℝ] coordKer V Sᶜ := LinearEquiv.ofBijective f hbij
  have hker_dim : Module.finrank ℝ (coordKer V Sᶜ) = S.card := by
    rw [← hequiv.finrank_eq, Module.finrank_pi, Fintype.card_coe]
  have hr := matroidRank_add_finrank_coordKer V Sᶜ
  rw [hker_dim] at hr
  exact ⟨by omega, by omega⟩

/-- **T7 Linear-Subspace Proper-Flat Bound (`subspace_proper_flat_card_le`):**
For a subspace `V` of dimension `j + 1`, coloop set `S = coloopSet V` (`s = |S| ≤ j`),
complement `E = Sᶜ` (`|E| = n - s`, `rk E = j - s + 1`), and any `F ⊆ E` with
`matroidRank V F = ρ < j - s + 1`: `j + 2 ≤ n ∧ F.card ≤ n - j - 2 + ρ`. -/
theorem subspace_proper_flat_card_le (V : Submodule ℝ (Fin n → ℝ))
    {j s ρ : ℕ} (hV_dim : Module.finrank ℝ V = j + 1)
    (hs : s = (coloopSet V).card) (hsj : s ≤ j)
    {F : Finset (Fin n)} (hFE : F ⊆ (coloopSet V)ᶜ)
    (hF_rk : matroidRank V F = ρ) (hρ : ρ < j - s + 1) :
    j + 2 ≤ n ∧ F.card ≤ n - j - 2 + ρ := by
  have hE_card : (coloopSet V)ᶜ.card = n - s := by
    rw [Finset.card_compl, Fintype.card_fin, ← hs]
  have hE_rk : (subspaceMatroid V).rk (coloopSet V)ᶜ = j - s + 1 := by
    change matroidRank V (coloopSet V)ᶜ = j - s + 1
    have hcr := (matroidRank_compl_coloops V).2
    rw [hV_dim, ← hs] at hcr
    omega
  exact (subspaceMatroid V).proper_flat_card_le_t7 hsj hE_card hE_rk hF_rk
    (subspace_coloopFree V) hFE hρ

end LinearSubspaceMatroid

end MatroidProperFlat

/-! ## §7  Wave-3-Ready Assembly Bridges (`Budget.AllOK`, `theorem_G_T1_tSum_gt_of_gs`, & `Staged`) -/

section Wave3Bridges

/-- Definitional bridge between `WeightedRounding.Budget.gq` and `Staged.gq`. -/
theorem budget_gq_eq_staged (n : ℕ) :
    WeightedRounding.Budget.gq n = Staged.gq n := rfl

/-- Definitional bridge between `WeightedRounding.Budget.den` and `Staged.den`. -/
theorem budget_den_eq_staged (n j a : ℕ) :
    WeightedRounding.Budget.den n j a = Staged.den n j a := rfl

/-- Definitional bridge between `WeightedRounding.Budget.deltaq` and `Staged.deltaq`. -/
theorem budget_deltaq_eq_staged (n j a : ℕ) :
    WeightedRounding.Budget.deltaq n j a = Staged.deltaq n j a := rfl

/-- Definitional bridge between `WeightedRounding.Budget.Rq` and `Staged.Rq`. -/
theorem budget_Rq_eq_staged (n j a : ℕ) :
    WeightedRounding.Budget.Rq n j a = Staged.Rq n j a := rfl

/-- Equivalence between `Staged.flagFdelta` and `4 * (WeightedRounding.Budget.Rq)^2`. -/
theorem flagFdelta_eq_four_Rq_sq (n j a : ℕ) :
    Staged.flagFdelta n j a = 4 * (WeightedRounding.Budget.Rq n j a) ^ 2 := rfl

/-- Real cast of `Staged.flagFdelta n j a` matches `4 * (Budget.deltaq n j a - 1 / (n + 1))^2`. -/
theorem flagFdelta_cast_eq_budget (n j a : ℕ) :
    ((Staged.flagFdelta n j a : ℚ) : ℝ) =
      4 * (((WeightedRounding.Budget.deltaq n j a : ℚ) : ℝ) - 1 / ((n : ℝ) + 1)) ^ 2 := by
  rw [flagFdelta_eq_four_Rq_sq]
  unfold WeightedRounding.Budget.Rq WeightedRounding.Budget.gq
  push_cast
  ring

/-- Bridge from `WeightedRounding.Budget.AllOK` + `WeightedRounding.theorem_G_T1_tSum_gt` to
`Staged.flagFdelta`: given a torus margin point at `Budget.Rq n j a` and lattice approximation at
`tSum / 4`, necessarily `(Staged.flagFdelta n j a : ℝ) < tSum`. -/
theorem theorem_G_T1_flagFdelta_lt {n : ℕ} (hn : 1 ≤ n) {v : Fin n → ℕ}
    (hv : WeightedRounding.IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S : Finset (Fin n))
    {ρmin j a : ℕ} (hok : WeightedRounding.Budget.AllOK ρmin n j S.card a)
    {tSum : ℝ} (htSum0 : 0 ≤ tSum)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          ((WeightedRounding.Budget.Rq n j a : ℚ) : ℝ) *
            Real.sqrt (q k * WeightedRounding.leverageScore q hq
              (V ⊓ WeightedRounding.wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            WeightedRounding.dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ WeightedRounding.dist1 (θ k)))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      WeightedRounding.wNormSq q
        (WeightedRounding.wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤
          tSum / 4) :
    ((Staged.flagFdelta n j a : ℚ) : ℝ) < tSum := by
  have hok_real := (WeightedRounding.Budget.AllOK_iff ρmin n j S.card a hn).mp hok
  have hRq_nonneg : (0 : ℝ) ≤ ((WeightedRounding.Budget.Rq n j a : ℚ) : ℝ) := by
    exact_mod_cast WeightedRounding.Budget.Rq_nonneg hok_real.1
  have hRq_eq :
      ((WeightedRounding.Budget.Rq n j a : ℚ) : ℝ) =
        ((WeightedRounding.Budget.deltaq n j a : ℚ) : ℝ) - 1 / ((n : ℝ) + 1) := by
    unfold WeightedRounding.Budget.Rq WeightedRounding.Budget.gq
    push_cast
    ring
  have hgq_eq : ((WeightedRounding.Budget.gq n : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by
    unfold WeightedRounding.Budget.gq
    push_cast
    ring
  have hgδ : 1 / ((n : ℝ) + 1) ≤ ((WeightedRounding.Budget.deltaq n j a : ℚ) : ℝ) := by
    linarith
  rw [flagFdelta_cast_eq_budget]
  refine WeightedRounding.theorem_G_T1_tSum_gt hv q hq hq2 V hvV S htSum0 hgδ ?_ ?_ hround
  · rwa [← hRq_eq]
  · intro hSne
    have hcard : 1 ≤ S.card := Finset.one_le_card.mpr hSne
    have hcoloop := hok_real.2.2.2 hcard
    rwa [hRq_eq, hgq_eq] at hcoloop

/-- Nearest-plane discharged `Budget.AllOK` + `theorem_G_T1_tSum_gt_of_gs` → `Staged.flagFdelta`:
for `V = span(insert v (range z))` and `wInner q`-orthogonal Gram–Schmidt vectors `bStar` of
`wProjOff q v (z i)`, `Budget.AllOK` and a torus margin point at `Budget.Rq n j a` yield
`(Staged.flagFdelta n j a : ℝ) < ∑ i : Fin j, wNormSq q (bStar i)` with no external rounding
hypothesis. -/
theorem theorem_G_T1_flagFdelta_lt_of_gs {n j : ℕ} (hn : 1 ≤ n) {v : Fin n → ℕ}
    (hv : WeightedRounding.IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → WeightedRounding.wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      WeightedRounding.wProjOff q (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => WeightedRounding.wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) ''
            {i : Fin j | i < k}))
    (S : Finset (Fin n))
    {ρmin a : ℕ} (hok : WeightedRounding.Budget.AllOK ρmin n j S.card a)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          ((WeightedRounding.Budget.Rq n j a : ℚ) : ℝ) *
            Real.sqrt (q k * WeightedRounding.leverageScore q hq
              (V ⊓ WeightedRounding.wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            WeightedRounding.dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ WeightedRounding.dist1 (θ k))) :
    ((Staged.flagFdelta n j a : ℚ) : ℝ) <
      ∑ i : Fin j, WeightedRounding.wNormSq q (bStar i) := by
  have hok_real := (WeightedRounding.Budget.AllOK_iff ρmin n j S.card a hn).mp hok
  have hRq_nonneg : (0 : ℝ) ≤ ((WeightedRounding.Budget.Rq n j a : ℚ) : ℝ) := by
    exact_mod_cast WeightedRounding.Budget.Rq_nonneg hok_real.1
  have hRq_eq :
      ((WeightedRounding.Budget.Rq n j a : ℚ) : ℝ) =
        ((WeightedRounding.Budget.deltaq n j a : ℚ) : ℝ) - 1 / ((n : ℝ) + 1) := by
    unfold WeightedRounding.Budget.Rq WeightedRounding.Budget.gq
    push_cast
    ring
  have hgq_eq : ((WeightedRounding.Budget.gq n : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by
    unfold WeightedRounding.Budget.gq
    push_cast
    ring
  have hgδ : 1 / ((n : ℝ) + 1) ≤ ((WeightedRounding.Budget.deltaq n j a : ℚ) : ℝ) := by
    linarith
  rw [flagFdelta_cast_eq_budget]
  refine WeightedRounding.theorem_G_T1_tSum_gt_of_gs hv q hq hq2 z V hV bStar horth hgs S hgδ
    ?_ ?_
  · rwa [← hRq_eq]
  · intro hSne
    have hcard : 1 ≤ S.card := Finset.one_le_card.mpr hSne
    have hcoloop := hok_real.2.2.2 hcard
    rwa [hRq_eq, hgq_eq] at hcoloop

/-- Weak inequality form of `theorem_G_T1_flagFdelta_lt_of_gs` for `Staged.SectionBoundHolds` and
`Staged.staged_cells_log_prod_lt` step hypotheses. -/
theorem flagFdelta_le_sum_wNormSq_of_gs {n j : ℕ} (hn : 1 ≤ n) {v : Fin n → ℕ}
    (hv : WeightedRounding.IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin j⦄, i < k → WeightedRounding.wInner q (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      WeightedRounding.wProjOff q (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => WeightedRounding.wProjOff q (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) ''
            {i : Fin j | i < k}))
    (S : Finset (Fin n))
    {ρmin a : ℕ} (hok : WeightedRounding.Budget.AllOK ρmin n j S.card a)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          ((WeightedRounding.Budget.Rq n j a : ℚ) : ℝ) *
            Real.sqrt (q k * WeightedRounding.leverageScore q hq
              (V ⊓ WeightedRounding.wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            WeightedRounding.dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ WeightedRounding.dist1 (θ k))) :
    ((Staged.flagFdelta n j a : ℚ) : ℝ) ≤
      ∑ i : Fin j, WeightedRounding.wNormSq q (bStar i) :=
  (theorem_G_T1_flagFdelta_lt_of_gs hn hv q hq hq2 z V hV bStar horth hgs S hok hmargin).le

/-- Wave-3 cell-closing bridge: combines `Staged.SectionBoundHolds`, `Staged.checkCellFinal`,
`WeightedRounding.Budget.AllOK`, and `WeightedRounding.theorem_G_T1_tSum_gt_of_gs` across all
levels `idx : Fin m` of a cell threshold vector `Fs : Fin m → ℚ` to conclude
`Real.log (∏ i, (v i : ℝ)) < (B' : ℝ)` and `< (B : ℝ)`. -/
theorem log_prod_lt_of_sectionBound_of_flagFdelta_gs {n r m : ℕ} (hn : 1 ≤ n)
    {v : Fin n → ℕ} (hv : WeightedRounding.IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    {X : ℚ} {tSum : Fin m → ℝ}
    (hsec : Staged.SectionBoundHolds v r m X tSum)
    {Fs ds : Fin m → ℚ} {B' B : ℚ} {cert : Staged.RatLogCert}
    (hchk : Staged.checkCellFinal n r m X Fs ds B' B cert = true)
    (hlevels : ∀ idx : Fin m, ∃ (j ρmin a : ℕ) (z : Fin j → (Fin n → ℤ))
      (V : Submodule ℝ (Fin n → ℝ)) (bStar : Fin j → (Fin n → ℝ)) (S : Finset (Fin n)),
      Fs idx = Staged.flagFdelta n j a ∧
      (∑ i : Fin j, WeightedRounding.wNormSq q (bStar i) ≤ tSum idx) ∧
      V = Submodule.span ℝ
        (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))) ∧
      (∀ ⦃i k : Fin j⦄, i < k → WeightedRounding.wInner q (bStar i) (bStar k) = 0) ∧
      (∀ k : Fin j,
        WeightedRounding.wProjOff q (fun l => (v l : ℝ)) (fun l => (z k l : ℝ)) - bStar k ∈
          Submodule.span ℝ
            ((fun i => WeightedRounding.wProjOff q (fun l => (v l : ℝ))
              (fun l => (z i l : ℝ))) '' {i : Fin j | i < k})) ∧
      WeightedRounding.Budget.AllOK ρmin n j S.card a ∧
      (∃ θ ∈ V,
        (∀ k ∉ S,
          1 / ((n : ℝ) + 1) +
            ((WeightedRounding.Budget.Rq n j a : ℚ) : ℝ) *
              Real.sqrt (q k * WeightedRounding.leverageScore q hq
                (V ⊓ WeightedRounding.wOrthogonal q (fun i => (v i : ℝ))) k) ≤
              WeightedRounding.dist1 (θ k)) ∧
        (∀ k ∈ S, (1 / 2 : ℝ) ≤ WeightedRounding.dist1 (θ k)))) :
    Real.log (∏ i : Fin n, (v i : ℝ)) < (B' : ℝ) ∧
      Real.log (∏ i : Fin n, (v i : ℝ)) < (B : ℝ) := by
  refine Staged.log_prod_lt_of_checkCellFinal v hsec ?_ hchk
  intro idx
  rcases hlevels idx with
    ⟨j, ρmin, a, z, V, bStar, S, hFs_eq, hsum_le, hV, horth, hgs, hok, hmargin⟩
  rw [hFs_eq]
  exact (flagFdelta_le_sum_wNormSq_of_gs hn hv q hq hq2 z V hV bStar horth hgs S hok
    hmargin).trans hsum_le

/-- Monotonicity of `WeightedRounding.Budget.WithinBudget` in the subset cardinality `k`. -/
theorem withinBudget_mono_card {g R : ℝ} (hg : 0 ≤ g) (hR : 0 ≤ R) {k₁ k₂ ρ m : ℕ}
    (hk : k₁ ≤ k₂) (h : WeightedRounding.Budget.WithinBudget g R k₂ ρ m) :
    WeightedRounding.Budget.WithinBudget g R k₁ ρ m := by
  unfold WeightedRounding.Budget.WithinBudget at h ⊢
  have hkR : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  have h1 : 2 * g * (k₁ : ℝ) ≤ 2 * g * (k₂ : ℝ) := by
    exact mul_le_mul_of_nonneg_left hkR (by positivity)
  have h2 : Real.sqrt (2 * (k₁ : ℝ) * (m : ℝ)) ≤ Real.sqrt (2 * (k₂ : ℝ) * (m : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkR (by norm_num))
      (Nat.cast_nonneg m)
  have h3 : 2 * R * Real.sqrt (2 * (k₁ : ℝ) * (m : ℝ)) ≤
      2 * R * Real.sqrt (2 * (k₂ : ℝ) * (m : ℝ)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- Splitting `matroidRank V E` across `E ∩ coloopSet V` and `E \ coloopSet V`. -/
theorem matroidRank_union_coloops {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (E : Finset (Fin n)) :
    matroidRank V E = (E ∩ coloopSet V).card + matroidRank V (E \ coloopSet V) := by
  set S : Finset (Fin n) := coloopSet V
  let φ : (E → ℝ) ≃ₗ[ℝ] (↥(E ∩ S) → ℝ) × (↥(E \ S) → ℝ) := {
    toFun := fun y =>
      (fun i => y ⟨i.1, (Finset.mem_inter.mp i.2).1⟩,
       fun i => y ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩)
    invFun := fun p i =>
      if h : i.1 ∈ S then p.1 ⟨i.1, Finset.mem_inter.mpr ⟨i.2, h⟩⟩
      else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩
    left_inv := fun y => by
      ext ⟨i, hi⟩
      by_cases hS : i ∈ S <;> simp [hS]
    right_inv := fun p => by
      ext ⟨i, hi⟩
      · have hiS : i ∈ S := (Finset.mem_inter.mp hi).2
        simp [hiS]
      · have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp [hiS]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hmap_eq : (V.map (WeightedRounding.restrictToF E)).map φ.toLinearMap =
      (⊤ : Submodule ℝ (↥(E ∩ S) → ℝ)).prod
        (V.map (WeightedRounding.restrictToF (E \ S))) := by
    ext ⟨y₁, y₂⟩
    simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_top, true_and]
    constructor
    · rintro ⟨_, ⟨v, hvV, rfl⟩, hv_eq⟩
      exact ⟨v, hvV, (Prod.ext_iff.mp hv_eq).2⟩
    · rintro ⟨v, hvV, hv_eq⟩
      let w : Fin n → ℝ :=
        v + ∑ i : ↥(E ∩ S), (y₁ i - v i.1) • Pi.single i.1 (1 : ℝ)
      have hwV : w ∈ V := by
        refine V.add_mem hvV (Submodule.sum_mem V fun i _ => ?_)
        exact V.smul_mem _ (mem_coloopSet.mp (Finset.mem_inter.mp i.2).2)
      refine ⟨WeightedRounding.restrictToF E w, ⟨w, hwV, rfl⟩, ?_⟩
      ext ⟨i, hi⟩
      · have hiES : i ∈ E ∩ S := hi
        change v i + (∑ k : ↥(E ∩ S), (y₁ k - v k.1) • Pi.single k.1 (1 : ℝ)) i = y₁ ⟨i, hi⟩
        rw [Finset.sum_apply, Finset.sum_eq_single ⟨i, hiES⟩]
        · simp
        · intro k _ hki
          have hik : i ≠ k.1 := fun h => hki (Subtype.ext h.symm)
          simp [Pi.single_eq_of_ne hik]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      · have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hsum0 : (∑ k : ↥(E ∩ S),
            (y₁ k - v k.1) • Pi.single k.1 (1 : ℝ)) i = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hki : i ≠ k.1 := fun h => hiS (h ▸ (Finset.mem_inter.mp k.2).2)
          simp [Pi.single_eq_of_ne hki]
        have hwi : w i = v i := by
          simp only [w, Pi.add_apply, hsum0, add_zero]
        have hvi : v i = y₂ ⟨i, hi⟩ := congrFun hv_eq ⟨i, hi⟩
        change w i = y₂ ⟨i, hi⟩
        rw [hwi]
        exact hvi
  have hfin1 : matroidRank V E =
      Module.finrank ℝ ((V.map (WeightedRounding.restrictToF E)).map φ.toLinearMap) := by
    unfold matroidRank
    exact (LinearEquiv.finrank_map_eq φ _).symm
  have hequiv : ↥((⊤ : Submodule ℝ (↥(E ∩ S) → ℝ)).prod
      (V.map (WeightedRounding.restrictToF (E \ S)))) ≃ₗ[ℝ]
      (↥(E ∩ S) → ℝ) × ↥(V.map (WeightedRounding.restrictToF (E \ S))) := {
    toFun := fun x => (x.1.1, ⟨x.1.2, x.2.2⟩)
    invFun := fun p => ⟨(p.1, p.2.1), Submodule.mem_top, p.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  rw [hfin1, hmap_eq, hequiv.finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_coe]
  rfl

/-- Every nonempty subset has positive rank in `V` whenever a strictly positive vector belongs to `V`. -/
theorem one_le_matroidRank_of_pos_mem {n : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hvV : (fun i => (v i : ℝ)) ∈ V)
    {F : Finset (Fin n)} (hF : F.Nonempty) :
    1 ≤ matroidRank V F := by
  rcases hF with ⟨i, hi⟩
  have hne : WeightedRounding.restrictToF F (fun k => (v k : ℝ)) ≠ 0 := by
    intro h0
    have hi0 := congrFun h0 ⟨i, hi⟩
    simp only [WeightedRounding.restrictToF, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi0
    have hpos : (0 : ℝ) < (v i : ℝ) := Nat.cast_pos.mpr (hv_pos i)
    linarith
  have hnt : Nontrivial (V.map (WeightedRounding.restrictToF F)) :=
    ⟨⟨⟨WeightedRounding.restrictToF F (fun k => (v k : ℝ)),
      Submodule.mem_map_of_mem hvV⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

/-- **T7 + Budget.AllOK + Edmonds Independence-Polytope Bridge (`flagMargin_indep_polytope_of_allOK`):**
When `dim V = j + 1`, `L ≤ V` has `dim L ≤ j`, `S = coloopSet V` has `s = S.card ≤ j`,
every nonempty `F ⊆ Sᶜ` has `ρmin ≤ matroidRank V F`, and `Budget.AllOK ρmin n j s a` holds,
the `WeightedRounding.flagMargin` vector belongs to the independence polytope of `matroidRank V` and
hence is dominated by a convex combination of matroid bases in `convexHull ℝ (matroidBases V)`. -/
theorem flagMargin_indep_polytope_of_allOK {n j ρmin a : ℕ} (hn : 1 ≤ n)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V L : Submodule ℝ (Fin n → ℝ)) (hLV : L ≤ V)
    (hV_dim : Module.finrank ℝ V = j + 1) (hL_dim : Module.finrank ℝ L ≤ j)
    (hsj : (coloopSet V).card ≤ j)
    (hmin_rk : ∀ F ⊆ (coloopSet V)ᶜ, F.Nonempty → ρmin ≤ matroidRank V F)
    (hok : WeightedRounding.Budget.AllOK ρmin n j (coloopSet V).card a) :
    let S := coloopSet V
    let g := ((WeightedRounding.Budget.gq n : ℚ) : ℝ)
    let R_δ := ((WeightedRounding.Budget.Rq n j a : ℚ) : ℝ)
    ∃ ℓ' ∈ convexHull ℝ (matroidBases V),
      ∀ i : Fin n, WeightedRounding.flagMargin q hq L S g R_δ i ≤ ℓ' i := by
  intro S g R_δ
  have hok_real := (WeightedRounding.Budget.AllOK_iff ρmin n j S.card a hn).mp hok
  have hRq_nonneg : 0 ≤ R_δ := by
    dsimp only [R_δ]
    exact_mod_cast WeightedRounding.Budget.Rq_nonneg hok_real.1
  have hg_nonneg : 0 ≤ g := by
    dsimp only [g, WeightedRounding.Budget.gq]
    positivity
  refine indep_polytope_le_convex_bases V (WeightedRounding.flagMargin q hq L S g R_δ)
    (fun k => WeightedRounding.flagMargin_nonneg q hq L S hg_nonneg hRq_nonneg k) ?_
  intro E
  set F : Finset (Fin n) := E \ S
  set ρ : ℕ := matroidRank V F
  have hFE : F ⊆ Sᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
  have hrank_E : matroidRank V E = (E ∩ S).card + ρ := matroidRank_union_coloops V E
  have hcr := matroidRank_compl_coloops V
  have hcompl_rk : matroidRank V Sᶜ = j - S.card + 1 := by
    dsimp only [S] at *
    rw [hV_dim] at hcr
    omega
  have hρ_le : ρ ≤ j - S.card + 1 := by
    rw [← hcompl_rk]
    exact matroidRank_mono V hFE
  have hbud_F : WeightedRounding.Budget.WithinBudget g R_δ F.card ρ (min ρ j) := by
    by_cases hFne : F.Nonempty
    · have hF_pos : 1 ≤ F.card := hFne.card_pos
      rcases lt_or_eq_of_le hρ_le with hlt | heq
      · have ht7 := subspace_proper_flat_card_le V hV_dim rfl hsj hFE rfl hlt
        exact hok_real.2.1 ρ F.card (hmin_rk F hFE hFne) hlt.le hF_pos ht7.2
      · have hcard_le : F.card ≤ n - S.card := by
          calc
            F.card ≤ Sᶜ.card := Finset.card_le_card hFE
            _ = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
        rw [heq]
        exact withinBudget_mono_card hg_nonneg hRq_nonneg hcard_le hok_real.2.2.1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]
      unfold WeightedRounding.Budget.WithinBudget
      simp
  have hsum_le := WeightedRounding.margin_with_coloops_sum_le q hq hq2 hLV hL_dim S E
    (le_of_eq rfl) hRq_nonneg hbud_F
  have hsum_le' :
      ∑ k ∈ E, WeightedRounding.flagMargin q hq L S g R_δ k ≤ (((E ∩ S).card + ρ : ℕ) : ℝ) :=
    hsum_le
  rwa [← hrank_E] at hsum_le'

/-- Specialization of `flagMargin_indep_polytope_of_allOK` for `ρmin = 1` when `V` contains a
strictly positive vector `v`. -/
theorem flagMargin_indep_polytope_of_allOK_one {n j a : ℕ} (hn : 1 ≤ n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V L : Submodule ℝ (Fin n → ℝ)) (hLV : L ≤ V) (hvV : (fun i => (v i : ℝ)) ∈ V)
    (hV_dim : Module.finrank ℝ V = j + 1) (hL_dim : Module.finrank ℝ L ≤ j)
    (hsj : (coloopSet V).card ≤ j)
    (hok : WeightedRounding.Budget.AllOK 1 n j (coloopSet V).card a) :
    let S := coloopSet V
    let g := ((WeightedRounding.Budget.gq n : ℚ) : ℝ)
    let R_δ := ((WeightedRounding.Budget.Rq n j a : ℚ) : ℝ)
    ∃ ℓ' ∈ convexHull ℝ (matroidBases V),
      ∀ i : Fin n, WeightedRounding.flagMargin q hq L S g R_δ i ≤ ℓ' i :=
  flagMargin_indep_polytope_of_allOK hn q hq hq2 V L hLV hV_dim hL_dim hsj
    (fun _ _ hF => one_le_matroidRank_of_pos_mem V hv_pos hvV hF) hok

end Wave3Bridges

end LonelyRunner.TorusRpp
