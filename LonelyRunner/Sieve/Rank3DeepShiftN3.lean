module

public import LonelyRunner.Sieve.Rank3FlatShiftN3

@[expose] public section

/-!
# Wave N3-W2: Deep Rank-3 Shift, Sharp Rank-1 Intersection Drop, & High-`W` `r = 6` Closure (`Rank3DeepShiftN3`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `admit`,
`0` `native_decide`) module layered cleanly on top of `Rank3FlatShiftN3.lean` (and `QuarticN2Kernel.lean`).
Breaks the `reg[17..18]` (`W ∈ [1.28, 1.58]`), `r = 6`, `s_max = 3..6` binding wall across `k = 19, 20, 21`
by `-3.89` to `-4.94` nats:

1. **§1 `SubSubsetShiftedLeverage`:**
   - `sum_shiftedLeverage_sub_subset_le`: for EVERY subset `H ⊆ G` (`H.Nonempty`), `v ∈ V` (`v > 0`),
     and `lam ∈ ℝ`:
     `∑ k ∈ H, shiftedLeverage q hq V v G lam k ≤ matroidRank V H - lam * (2 - lam) * (W_H / W_G)`.
   - `sum_shiftedLeverage_sub_subset_le_rank`: for `0 ≤ lam ≤ 1`,
     `∑ k ∈ H, shiftedLeverage q hq V v G lam k ≤ matroidRank V H`.
2. **§2 `SharpRank1InterDrop`:**
   - `checkSharpRk1DropQ` + `sharp_rk1_inter_drop_sound`: pure-rational T3w-aware upper bound `m1Drop < 1`
     on the margin sum `∑_{k ∈ C} (2g + 2 r₁ √(q_k h_k))` of ANY nonempty rank-1 subset `C ⊆ G_*`
     (either `|C| ≥ 2` violates T3w at `R_t3w`, or the margin sum is `≤ m1Drop`).
     Eliminates the `ns_r2_sd1` (`drop = 1.0`) non-superset bottleneck (`-2.4` to `-2.9` nats alone,
     and unlocks `rho = 3` for an additional `-1.3` to `-2.5` nats!).
3. **§3 `(W2-a)` `rpp_sjm3_aniso3_skip_sound`:**
   - Full soundness proof of `Rank3FlatShiftN3.checkRppN3Sjm3Aniso3SkipQ` (`s = j - 3`, `lam = 1`,
     `dim E₁(F, 1) ≤ 3`, skipping rank-2 flats `≥ s2Skip` and rank-3 flats `≥ s3Skip`).
4. **§4 `(W2-b)` `rpp_rank3_cell_sound` & `rpp_rank3_cell_sharp_sound`:**
   - `exists_max_card_rank3_flat`: extracts a closed maximum-cardinality rank-3 flat `H_* ⊆ F`.
   - `rpp_rank3_cell_sound`: full soundness proof of `Rank3FlatShiftN3.checkRppN3Rank3CellQ`
     (`lam = 1` → `d₁ = 2` via `liftAniso2Hkz3ExactQ`; `lam ∈ [0, 1)` → `d₁ = 3` via `liftAniso3Hkz3ExactQ`).
   - `checkRppN3Rank3CellSharpQ` + `rpp_rank3_cell_sharp_sound`: sharpened rank-3 flat checker
     combining `checkSharpRk1DropQ` (`m1Drop < 1`) and the max-card `rho = 3` cap `kH`.
5. **§5 `(W2-c)` `checkRppN2CellSharpQ` & `rpp_n2_rank2_cell_sharp_sound`:**
   - `exists_max_card_rank2_flat`: extracts a closed maximum-cardinality rank-2 flat `G_* ⊆ F`.
   - `checkRppN2CellSharpQ` + `rpp_n2_rank2_cell_sharp_sound`: sharpened rank-2 flat checker
     combining `checkSharpRk1DropQ` (`m1Drop < 1`), `s3Skip` handoff to heavy rank-3 flats,
     and the max-card `rho = 2` cap `kG`.
-/

namespace LonelyRunner.Rank3DeepShiftN3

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

set_option maxHeartbeats 800000

/-! ## §1  Sub-Subset Shifted Leverage Contraction (`H ⊆ G`) -/

section SubSubsetShiftedLeverage

variable {n : ℕ}

private noncomputable def shiftAdjOpLocal (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (v : Fin n → ℝ)
    (G : Finset (Fin n)) (lam : ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun f := f - (lam * inner ℝ f (weightEquiv q hq v) / subsetWeight q v G) •
    weightEquiv q hq (restrictVec G v)
  map_add' x y := by
    simp only [inner_add_left, mul_add, add_div, add_smul]; abel
  map_smul' c x := by
    simp only [real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]
    congr 2; ring

private theorem shiftAdjOpLocal_single (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (v : Fin n → ℝ)
    (G : Finset (Fin n)) (lam : ℝ) (k : Fin n) :
    shiftAdjOpLocal q hq v G lam (EuclideanSpace.single k (1 : ℝ)) =
      shiftedDualVec q hq v G lam k := by
  unfold shiftAdjOpLocal shiftedDualVec
  simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_single_left,
    weightEquiv_apply, one_mul, starRingEnd_apply, star_trivial]

private theorem inner_shiftAdjOpLocal_eq (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (v : Fin n → ℝ)
    (G : Finset (Fin n)) (lam : ℝ) (y : Fin n → ℝ) (f : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (weightEquiv q hq y) (shiftAdjOpLocal q hq v G lam f) =
      inner ℝ (weightEquiv q hq (coloopShiftMap q v G lam y)) f := by
  unfold shiftAdjOpLocal
  simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right,
    coloopShiftMap_apply, map_sub, map_smul, inner_sub_left, real_inner_smul_left,
    coloopShiftTime, ← wInner_eq_inner q hq]
  rw [real_inner_comm f (weightEquiv q hq v)]
  ring

private noncomputable def coordProjEuclLocal (H : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun k => if k ∈ H then x k else 0)
  map_add' x y := by
    ext k
    change (if k ∈ H then x k + y k else 0) =
      (if k ∈ H then x k else 0) + (if k ∈ H then y k else 0)
    split_ifs <;> ring
  map_smul' c x := by
    ext k
    change (if k ∈ H then c * x k else 0) = c * (if k ∈ H then x k else 0)
    split_ifs <;> ring

@[simp]
private theorem coordProjEuclLocal_apply (H : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    coordProjEuclLocal H x k = if k ∈ H then x k else 0 := rfl

private theorem finrank_map_coordProjEuclLocal (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (H : Finset (Fin n)) :
    Module.finrank ℝ ((weightedSubspace q hq V).map (coordProjEuclLocal H)) = matroidRank V H := by
  let M_H := (weightedSubspace q hq V).map (coordProjEuclLocal H)
  let e : M_H →ₗ[ℝ] V.map (restrictToF H) :=
    { toFun := fun x =>
        ⟨fun i => Real.sqrt (q i.1) * (x : EuclideanSpace ℝ (Fin n)) i.1, by
          rcases x.2 with ⟨w, ⟨y, hyV, rfl⟩, hwx⟩
          refine ⟨y, hyV, ?_⟩
          ext ⟨i, hi⟩
          have hxi : (x : EuclideanSpace ℝ (Fin n)) i = y i / Real.sqrt (q i) := by
            rw [← hwx]; simp [hi, weightEquiv_apply]
          rw [hxi, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hq i)).ne']; rfl⟩
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp; ring }
  have he_inj : Function.Injective e := by
    intro x₁ x₂ h
    apply Subtype.ext; ext i
    by_cases hi : i ∈ H
    · have hi_eq := congrFun (congrArg Subtype.val h) ⟨i, hi⟩
      dsimp only [e, LinearMap.coe_mk, AddHom.coe_mk] at hi_eq
      exact mul_left_cancel₀ (Real.sqrt_pos.mpr (hq i)).ne' hi_eq
    · rcases x₁.2 with ⟨w₁, _, hw₁⟩; rcases x₂.2 with ⟨w₂, _, hw₂⟩
      rw [← hw₁, ← hw₂]; simp [hi]
  have he_surj : Function.Surjective e := by
    rintro ⟨g, y, hyV, rfl⟩
    refine ⟨⟨coordProjEuclLocal H (weightEquiv q hq y), ⟨_, ⟨y, hyV, rfl⟩, rfl⟩⟩, ?_⟩
    apply Subtype.ext; ext ⟨i, hi⟩
    change Real.sqrt (q i) * (if i ∈ H then y i / Real.sqrt (q i) else 0) = y i
    simp [hi, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hq i)).ne']
  exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective e ⟨he_inj, he_surj⟩)

private theorem sum_shiftedLeverage_eq_sum_onb_local {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) (hvV : v ∈ V)
    (G H : Finset (Fin n)) (lam : ℝ) :
    let K := weightedSubspace q hq (V ⊓ wOrthogonal q v)
    let M_H := (weightedSubspace q hq V).map (coordProjEuclLocal H)
    let bM := stdOrthonormalBasis ℝ M_H
    ∑ k ∈ H, shiftedLeverage q hq V v G lam k =
      ∑ a : Fin (Module.finrank ℝ M_H),
        ‖K.starProjection (shiftAdjOpLocal q hq v G lam (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2 := by
  intro K M_H bM
  let bK := stdOrthonormalBasis ℝ K
  let A := shiftAdjOpLocal q hq v G lam
  have hlhs : ∀ k ∈ H, shiftedLeverage q hq V v G lam k =
      ∑ j : Fin (Module.finrank ℝ K),
        (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (EuclideanSpace.single k 1))) ^ 2 := by
    intro k _
    unfold shiftedLeverage
    rw [← shiftAdjOpLocal_single]
    let w : K := K.orthogonalProjectionOnto (A (EuclideanSpace.single k 1))
    change ‖w‖ ^ 2 = _
    rw [← bK.sum_sq_inner_right w]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : inner ℝ (bK j) w =
        inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (EuclideanSpace.single k 1)) := by
      change inner ℝ (bK j : EuclideanSpace ℝ (Fin n))
          (K.starProjection (A (EuclideanSpace.single k 1))) = _
      have h0 : inner ℝ (bK j : EuclideanSpace ℝ (Fin n))
          (A (EuclideanSpace.single k 1) - K.starProjection (A (EuclideanSpace.single k 1))) = 0 :=
        (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bK j).2
      rw [inner_sub_right] at h0; linarith
    rw [h1]
  have hrhs : ∀ a : Fin (Module.finrank ℝ M_H),
      ‖K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2 =
        ∑ j : Fin (Module.finrank ℝ K),
          (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (bM a : EuclideanSpace ℝ (Fin n)))) ^ 2 := by
    intro a
    let w : K := K.orthogonalProjectionOnto (A (bM a : EuclideanSpace ℝ (Fin n)))
    change ‖w‖ ^ 2 = _
    rw [← bK.sum_sq_inner_right w]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : inner ℝ (bK j) w =
        inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (bM a : EuclideanSpace ℝ (Fin n))) := by
      change inner ℝ (bK j : EuclideanSpace ℝ (Fin n))
          (K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))) = _
      have h0 : inner ℝ (bK j : EuclideanSpace ℝ (Fin n))
          (A (bM a : EuclideanSpace ℝ (Fin n)) -
            K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))) = 0 :=
        (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ (bK j).2
      rw [inner_sub_right] at h0; linarith
    rw [h1]
  rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
  change _ = ∑ a : Fin (Module.finrank ℝ M_H),
    ‖K.starProjection (A (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2
  simp_rw [hrhs]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases (bK j).2 with ⟨y, ⟨hyV, _⟩, hy_eq⟩
  let z_full := weightEquiv q hq (coloopShiftMap q v G lam y)
  have hz_memV : coloopShiftMap q v G lam y ∈ V :=
    V.sub_mem hyV (V.smul_mem _ hvV)
  let zH : M_H := ⟨coordProjEuclLocal H z_full, ⟨z_full, ⟨_, hz_memV, rfl⟩, rfl⟩⟩
  have h1 : ∑ k ∈ H, (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (EuclideanSpace.single k 1))) ^ 2 =
      ‖zH‖ ^ 2 := by
    have hterm : ∀ k ∈ H,
        (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (EuclideanSpace.single k 1))) ^ 2 =
          (z_full k) ^ 2 := by
      intro k _
      have heq := inner_shiftAdjOpLocal_eq q hq v G lam y (EuclideanSpace.single k 1)
      rw [← hy_eq]
      change (inner ℝ (weightEquiv q hq y) (shiftAdjOpLocal q hq v G lam (EuclideanSpace.single k 1))) ^ 2 = _
      rw [heq, EuclideanSpace.inner_single_right]
      simp [z_full]
    rw [Finset.sum_congr rfl hterm]
    change _ = ‖(zH : EuclideanSpace ℝ (Fin n))‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq]
    have hsplit : ∑ i : Fin n, ‖(zH : EuclideanSpace ℝ (Fin n)) i‖ ^ 2 =
        ∑ i ∈ H, (z_full i) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ H)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        change ‖if i ∈ H then z_full i else 0‖ ^ 2 = (z_full i) ^ 2
        simp [hi]
      · intro i _ hi
        change ‖if i ∈ H then z_full i else 0‖ ^ 2 = 0
        simp [hi]
    exact hsplit.symm
  have h2 : ∑ a : Fin (Module.finrank ℝ M_H),
      (inner ℝ (bK j : EuclideanSpace ℝ (Fin n)) (A (bM a : EuclideanSpace ℝ (Fin n)))) ^ 2 =
      ‖zH‖ ^ 2 := by
    rw [← bM.sum_sq_inner_right zH]
    refine Finset.sum_congr rfl fun a _ => ?_
    have heq := inner_shiftAdjOpLocal_eq q hq v G lam y (bM a : EuclideanSpace ℝ (Fin n))
    rw [← hy_eq]
    change (inner ℝ (weightEquiv q hq y) (shiftAdjOpLocal q hq v G lam (bM a : EuclideanSpace ℝ (Fin n)))) ^ 2 = _
    rw [heq]
    have hsupp : inner ℝ z_full (bM a : EuclideanSpace ℝ (Fin n)) =
        inner ℝ (zH : EuclideanSpace ℝ (Fin n)) (bM a : EuclideanSpace ℝ (Fin n)) := by
      rcases (bM a).2 with ⟨w, _, hw⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ H
      · change star ((bM a : EuclideanSpace ℝ (Fin n)) k) * z_full k =
          star ((bM a : EuclideanSpace ℝ (Fin n)) k) * (if k ∈ H then z_full k else 0)
        simp [hk]
      · have h0 : (bM a : EuclideanSpace ℝ (Fin n)) k = 0 := by rw [← hw]; simp [hk]
        simp [h0]
    rw [hsupp, real_inner_comm]
    rfl
  rw [h1, h2]

/-- **Sub-Subset Shifted Leverage Contraction (`sum_shiftedLeverage_sub_subset_le`):**
For EVERY subspace `V` (`v ∈ V, v > 0`), nonempty `H ⊆ G`, and `lam ∈ ℝ`:
`∑ k ∈ H, shiftedLeverage q hq V v G lam k ≤ matroidRank V H - lam * (2 - lam) * (W_H / W_G)`. -/
theorem sum_shiftedLeverage_sub_subset_le {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    {G H : Finset (Fin n)} (hH : H.Nonempty) (hHG : H ⊆ G) (lam : ℝ) :
    ∑ k ∈ H, shiftedLeverage q hq V v G lam k ≤
      (matroidRank V H : ℝ) - lam * (2 - lam) * (subsetWeight q v H / subsetWeight q v G) := by
  let K := weightedSubspace q hq (V ⊓ wOrthogonal q v)
  let M_H := (weightedSubspace q hq V).map (coordProjEuclLocal H)
  have hG : G.Nonempty := hH.mono hHG
  have hWH_pos : 0 < subsetWeight q v H := subsetWeight_pos hq hv hH
  have hWG_pos : 0 < subsetWeight q v G := subsetWeight_pos hq hv hG
  have hWH_norm : ‖weightEquiv q hq (restrictVec H v)‖ = Real.sqrt (subsetWeight q v H) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← wNormSq_eq_norm_sq q hq, wNormSq_restrictVec]
  have hWG_norm : ‖weightEquiv q hq (restrictVec G v)‖ = Real.sqrt (subsetWeight q v G) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← wNormSq_eq_norm_sq q hq, wNormSq_restrictVec]
  have hWH_norm_pos : 0 < ‖weightEquiv q hq (restrictVec H v)‖ := by
    rw [hWH_norm]; exact Real.sqrt_pos.mpr hWH_pos
  have hWG_norm_pos : 0 < ‖weightEquiv q hq (restrictVec G v)‖ := by
    rw [hWG_norm]; exact Real.sqrt_pos.mpr hWG_pos
  have hvH_mem : weightEquiv q hq (restrictVec H v) ∈ M_H := by
    refine ⟨weightEquiv q hq v, ⟨v, hvV, rfl⟩, ?_⟩
    ext k
    change (if k ∈ H then v k / Real.sqrt (q k) else 0) =
      (if k ∈ H then v k else 0) / Real.sqrt (q k)
    split_ifs <;> simp [zero_div]
  let uH : M_H := ⟨(‖weightEquiv q hq (restrictVec H v)‖)⁻¹ • weightEquiv q hq (restrictVec H v),
    M_H.smul_mem _ hvH_mem⟩
  have huH_norm : ‖(uH : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    simp only [uH, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hWH_norm_pos]
    exact inv_mul_cancel₀ hWH_norm_pos.ne'
  let bM := stdOrthonormalBasis ℝ M_H
  rw [sum_shiftedLeverage_eq_sum_onb_local hq V v hvV G H lam]
  have hterm : ∀ a : Fin (Module.finrank ℝ M_H),
      ‖K.starProjection (shiftAdjOpLocal q hq v G lam (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2 ≤
        1 - lam * (2 - lam) * (subsetWeight q v H / subsetWeight q v G) *
          (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) (uH : EuclideanSpace ℝ (Fin n))) ^ 2 := by
    intro a
    set x : EuclideanSpace ℝ (Fin n) := (bM a : EuclideanSpace ℝ (Fin n))
    have hx_norm : ‖x‖ = 1 := bM.orthonormal.1 a
    have hcontr : ‖K.starProjection (shiftAdjOpLocal q hq v G lam x)‖ ^ 2 ≤
        ‖shiftAdjOpLocal q hq v G lam x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le _) 2
    rcases (bM a).2 with ⟨w, _, hw⟩
    have hinner_vH : inner ℝ x (weightEquiv q hq v) =
        inner ℝ x (weightEquiv q hq (restrictVec H v)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ H
      · simp [weightEquiv_apply, restrictVec, hk]
      · have hx0 : x k = 0 := by dsimp only [x]; rw [← hw]; simp [hk]
        simp [hx0]
    have hinner_vG : inner ℝ x (weightEquiv q hq (restrictVec G v)) =
        inner ℝ x (weightEquiv q hq (restrictVec H v)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ H
      · simp [weightEquiv_apply, restrictVec, hk, hHG hk]
      · have hx0 : x k = 0 := by dsimp only [x]; rw [← hw]; simp [hk]
        simp [hx0]
    have hinner_uH : inner ℝ x (weightEquiv q hq (restrictVec H v)) =
        Real.sqrt (subsetWeight q v H) * inner ℝ x (uH : EuclideanSpace ℝ (Fin n)) := by
      simp only [uH, real_inner_smul_right, hWH_norm]
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hWH_pos).ne', one_mul]
    have hnorm_Ax : ‖shiftAdjOpLocal q hq v G lam x‖ ^ 2 =
        1 - lam * (2 - lam) * (subsetWeight q v H / subsetWeight q v G) *
          (inner ℝ x (uH : EuclideanSpace ℝ (Fin n))) ^ 2 := by
      unfold shiftAdjOpLocal
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_sub_sq_real, hx_norm, one_pow, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, hinner_vH, hinner_vG, hinner_uH, hWG_norm,
        Real.sq_sqrt hWG_pos.le]
      have hsqH : (Real.sqrt (subsetWeight q v H)) ^ 2 = subsetWeight q v H :=
        Real.sq_sqrt hWH_pos.le
      field_simp [hWG_pos.ne']
      rw [hsqH]; ring
    linarith
  have hsum_le : ∑ a : Fin (Module.finrank ℝ M_H),
      ‖K.starProjection (shiftAdjOpLocal q hq v G lam (bM a : EuclideanSpace ℝ (Fin n)))‖ ^ 2 ≤
      ∑ a : Fin (Module.finrank ℝ M_H),
        (1 - lam * (2 - lam) * (subsetWeight q v H / subsetWeight q v G) *
          (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) (uH : EuclideanSpace ℝ (Fin n))) ^ 2) :=
    Finset.sum_le_sum fun a _ => hterm a
  have hsum_uH : ∑ a : Fin (Module.finrank ℝ M_H),
      (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) (uH : EuclideanSpace ℝ (Fin n))) ^ 2 = 1 := by
    have h1 := bM.sum_sq_inner_right uH
    have h2 : ‖uH‖ ^ 2 = 1 := by change ‖(uH : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1; rw [huH_norm, one_pow]
    rw [h2] at h1
    simpa [Submodule.coe_inner] using h1
  have hsum_rhs : ∑ a : Fin (Module.finrank ℝ M_H),
      (1 - lam * (2 - lam) * (subsetWeight q v H / subsetWeight q v G) *
        (inner ℝ (bM a : EuclideanSpace ℝ (Fin n)) (uH : EuclideanSpace ℝ (Fin n))) ^ 2) =
      (Module.finrank ℝ M_H : ℝ) - lam * (2 - lam) * (subsetWeight q v H / subsetWeight q v G) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, hsum_uH, mul_one]
  have hdim : Module.finrank ℝ M_H = matroidRank V H := finrank_map_coordProjEuclLocal q hq V H
  rw [← hdim]
  exact hsum_rhs ▸ hsum_le

/-- Corollary: for ANY `H ⊆ G` and `0 ≤ lam ≤ 1`,
`∑ k ∈ H, shiftedLeverage q hq V v G lam k ≤ (matroidRank V H : ℝ)`. -/
theorem sum_shiftedLeverage_sub_subset_le_rank {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hvV : v ∈ V)
    {G H : Finset (Fin n)} (hHG : H ⊆ G) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∑ k ∈ H, shiftedLeverage q hq V v G lam k ≤ (matroidRank V H : ℝ) := by
  by_cases hH : H.Nonempty
  · have h1 := sum_shiftedLeverage_sub_subset_le hq V hv hvV hH hHG lam
    have hnn : 0 ≤ lam * (2 - lam) * (subsetWeight q v H / subsetWeight q v G) := by
      have hWH := subsetWeight_nonneg hq v H
      have hWG := (subsetWeight_pos hq hv (hH.mono hHG)).le
      have h2 : 0 ≤ lam * (2 - lam) := mul_nonneg hlam0 (by linarith)
      exact mul_nonneg h2 (div_nonneg hWH hWG)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hH, Finset.sum_empty]
    exact Nat.cast_nonneg _

end SubSubsetShiftedLeverage

/-! ## §2  Sharp T3w-Aware Rank-1 Intersection Drop (`checkSharpRk1DropQ`) -/

section SharpRank1InterDrop

variable {n : ℕ}

/-- **Pure-rational Sharp Rank-1 Intersection Drop Checker (`checkSharpRk1DropQ`):**
Verifies that `m1Drop ∈ [0, 1]` is a valid upper bound on the margin sum
`∑_{k ∈ C} (2g + 2 r₁ √(q_k h_k))` of ANY nonempty rank-1 subset `C ⊆ G_*` (`|C| ≤ maxC`),
given that no rank-1 class `C` (`2 ≤ |C| ≤ maxC`) violates `qC`-aware `T3w` at radius
`R_t3w` (`rT3wSq ≤ R_t3w²`). -/
def checkSharpRk1DropQ (n maxC : ℕ) (r1 rT3wSq m1Drop : ℚ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  decide (0 ≤ r1 ∧ 0 < rT3wSq ∧ 0 ≤ m1Drop ∧ m1Drop ≤ 1 ∧
    2 * g ≤ m1Drop ∧ 8 * r1 ^ 2 ≤ (m1Drop - 2 * g) ^ 2) &&
  (List.range (maxC - 1)).all (fun off =>
    let c : ℕ := off + 2
    let rhs : ℚ := 1 / ((c : ℚ) + 1) - g
    decide (rhs ≤ 0 ∨ rhs ^ 2 < rT3wSq) ||
    decide (2 * (c : ℚ) * g ≤ m1Drop ∧
      4 * r1 ^ 2 * (c : ℚ) * rhs ^ 2 ≤ (m1Drop - 2 * (c : ℚ) * g) ^ 2 * rT3wSq))

/-- **Soundness of `checkSharpRk1DropQ` (`sharp_rk1_inter_drop_sound`):**
For ANY nonempty rank-1 subset `C ⊆ Gstar ⊆ (coloopSet V)ᶜ` with `C.card ≤ maxC`,
EITHER `2 ≤ C.card` and `C` violates `qC`-aware `T3w` at `R_t3w`,
OR `∑ k ∈ C, (2 / (n + 1) + 2 r₁ √(q_k h_k)) ≤ (m1Drop : ℝ)`! -/
theorem sharp_rk1_inter_drop_sound {maxC : ℕ}
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (V : Submodule ℝ (Fin n → ℝ)) (huV : u ∈ V)
    {Gstar C : Finset (Fin n)} (hCG : C ⊆ Gstar)
    (hC_ne : C.Nonempty) (hC_rk : matroidRank V C = 1) (hC_le : C.card ≤ maxC)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {r1 rT3wSq m1Drop : ℚ} {R_t3w : ℝ} (hR_pos : 0 < R_t3w) (hR_sq : (rT3wSq : ℝ) ≤ R_t3w ^ 2)
    (hchk : checkSharpRk1DropQ n maxC r1 rT3wSq m1Drop = true) :
    (2 ≤ C.card ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic (u k) ≤ qC) →
        ¬ (Real.sqrt qC * R_t3w ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∨
    ∑ k ∈ C, (2 * (1 / ((n : ℝ) + 1)) +
      2 * (r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) *
        shiftedLeverage (fun i => speedWeightQuartic (u i))
          (fun i => speedWeightQuartic_pos (u i)) V u Gstar lam k)) ≤ (m1Drop : ℝ) := by
  unfold checkSharpRk1DropQ at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk
  rcases hchk with ⟨⟨hr1_nn, hrT3w_pos, hm1_nn, hm1_le1, h2g_le, h8r1⟩, hall⟩
  set q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
  have hq : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos (u i)
  set gR : ℝ := 1 / ((n : ℝ) + 1)
  have hr1R : (0 : ℝ) ≤ (r1 : ℝ) := by exact_mod_cast hr1_nn
  by_cases hC1 : C.card = 1
  · right
    rcases Finset.card_eq_one.mp hC1 with ⟨x, rfl⟩
    rw [Finset.sum_singleton]
    have hxG : x ∈ Gstar := hCG (Finset.mem_singleton_self x)
    have hlev1 : shiftedLeverage q hq V u Gstar lam x ≤ 1 := by
      have h1 := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV hlam0 hlam1 hxG
      have hnn : 0 ≤ coordWeight q u x / wNormSq q u :=
        div_nonneg (div_nonneg (sq_nonneg _) (hq x).le) (wNormSq_nonneg hq u)
      linarith
    have hqh : q x * shiftedLeverage q hq V u Gstar lam x ≤ 2 :=
      (mul_le_mul_of_nonneg_left hlev1 (hq x).le).trans
        (by linarith [speedWeightQuartic_le_qMax (hu x).2])
    have h2gR : 2 * gR ≤ (m1Drop : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr h2g_le; push_cast at h; exact h
    have h8r1R : 8 * (r1 : ℝ) ^ 2 ≤ ((m1Drop : ℝ) - 2 * gR) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr h8r1; push_cast at h; exact h
    have hsq : (2 * (r1 : ℝ) * Real.sqrt (q x * shiftedLeverage q hq V u Gstar lam x)) ^ 2 ≤
        ((m1Drop : ℝ) - 2 * gR) ^ 2 := by
      rw [mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (hq x).le (shiftedLeverage_nonneg q hq V u Gstar lam x))]
      nlinarith [sq_nonneg (r1 : ℝ)]
    have hnn : 0 ≤ 2 * (r1 : ℝ) * Real.sqrt (q x * shiftedLeverage q hq V u Gstar lam x) :=
      mul_nonneg (mul_nonneg (by norm_num) hr1R) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (2 * (r1 : ℝ) * Real.sqrt (q x * shiftedLeverage q hq V u Gstar lam x) -
      ((m1Drop : ℝ) - 2 * gR))]
  · have hC2 : 2 ≤ C.card := by have := hC_ne.card_pos; omega
    obtain ⟨kmax, hkmax_mem, hkmax⟩ := Finset.exists_max_image C q hC_ne
    set qC : ℝ := q kmax
    have hqC_ge1 : 1 ≤ qC := by
      dsimp only [qC, q, speedWeightQuartic, qdrtPos]
      have h0 : (0 : ℝ) ≤ (max 0 (u kmax)) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (le_max_left 0 _) _
      linarith
    have hqC_pos : 0 < qC := by linarith
    by_cases ht3w : Real.sqrt qC * R_t3w ≤ 1 / ((C.card : ℝ) + 1) - gR
    · -- T3w holds for `qC = max_{k ∈ C} q_k`, so either `rhs` is impossible or Cauchy–Schwarz gives `≤ m1Drop`!
      right
      have hbr := hall (C.card - 2) (by omega)
      have hadd2 : C.card - 2 + 2 = C.card := by omega
      rw [hadd2] at hbr
      set rhsQ : ℚ := 1 / ((C.card : ℚ) + 1) - 1 / ((n : ℚ) + 1)
      have hrhsR : (rhsQ : ℝ) = 1 / ((C.card : ℝ) + 1) - gR := by
        dsimp only [rhsQ, gR]; push_cast; rfl
      have hsqrt_ge1 : 1 ≤ Real.sqrt qC := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hqC_ge1
      have hR_le_rhs : R_t3w ≤ (rhsQ : ℝ) := by
        rw [hrhsR]; nlinarith
      have hrhs_pos : 0 < (rhsQ : ℝ) := lt_of_lt_of_le hR_pos hR_le_rhs
      rcases hbr with (hrhs_le0 | hrhs_lt) | ⟨h2cg, h4r1⟩
      · exfalso
        have : (rhsQ : ℝ) ≤ 0 := by exact_mod_cast hrhs_le0
        linarith
      · exfalso
        have hltR : (rhsQ : ℝ) ^ 2 < (rT3wSq : ℝ) := by
          have h := Rat.cast_lt (K := ℝ).mpr hrhs_lt; push_cast at h; exact h
        have hsq_le : R_t3w ^ 2 ≤ (rhsQ : ℝ) ^ 2 := by nlinarith
        linarith
      · -- Cauchy–Schwarz on `C` using `sum_shiftedLeverage_sub_subset_le_rank` (`∑_C h ≤ rk(C) = 1`)!
        have hsum_h : ∑ k ∈ C, shiftedLeverage q hq V u Gstar lam k ≤ 1 := by
          have h := sum_shiftedLeverage_sub_subset_le_rank hq V (fun i => (hu i).1) huV hCG hlam0 hlam1
          rw [hC_rk] at h; simpa using h
        have hsum_q : ∑ k ∈ C, q k ≤ (C.card : ℝ) * qC := by
          calc ∑ k ∈ C, q k ≤ ∑ _k ∈ C, qC := Finset.sum_le_sum fun k hk => hkmax k hk
            _ = (C.card : ℝ) * qC := by simp [nsmul_eq_mul]
        have hcs : (∑ k ∈ C, Real.sqrt (q k * shiftedLeverage q hq V u Gstar lam k)) ^ 2 ≤
            (C.card : ℝ) * qC := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq C
            (fun k => Real.sqrt (q k))
            (fun k => Real.sqrt (shiftedLeverage q hq V u Gstar lam k))
          have hL : ∑ k ∈ C, Real.sqrt (q k) * Real.sqrt (shiftedLeverage q hq V u Gstar lam k) =
              ∑ k ∈ C, Real.sqrt (q k * shiftedLeverage q hq V u Gstar lam k) :=
            Finset.sum_congr rfl fun k _ => (Real.sqrt_mul (hq k).le _).symm
          have hR1 : ∑ k ∈ C, (Real.sqrt (q k)) ^ 2 = ∑ k ∈ C, q k :=
            Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hq k).le
          have hR2 : ∑ k ∈ C, (Real.sqrt (shiftedLeverage q hq V u Gstar lam k)) ^ 2 =
              ∑ k ∈ C, shiftedLeverage q hq V u Gstar lam k :=
            Finset.sum_congr rfl fun k _ => Real.sq_sqrt (shiftedLeverage_nonneg q hq V u Gstar lam k)
          rw [hL, hR1, hR2] at h1
          have hprod : (∑ k ∈ C, q k) * (∑ k ∈ C, shiftedLeverage q hq V u Gstar lam k) ≤
              ((C.card : ℝ) * qC) * 1 :=
            mul_le_mul hsum_q hsum_h
              (Finset.sum_nonneg fun k _ => shiftedLeverage_nonneg q hq V u Gstar lam k)
              (by positivity)
          linarith
        have hsum_split : ∑ k ∈ C, (2 * gR + 2 * (r1 : ℝ) *
            Real.sqrt (q k * shiftedLeverage q hq V u Gstar lam k)) =
            2 * (C.card : ℝ) * gR + 2 * (r1 : ℝ) *
              ∑ k ∈ C, Real.sqrt (q k * shiftedLeverage q hq V u Gstar lam k) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
        rw [hsum_split]
        set S_sq : ℝ := ∑ k ∈ C, Real.sqrt (q k * shiftedLeverage q hq V u Gstar lam k)
        have hS_nn : 0 ≤ S_sq := Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
        have h2cgR : 2 * (C.card : ℝ) * gR ≤ (m1Drop : ℝ) := by
          have h := Rat.cast_le (K := ℝ).mpr h2cg; push_cast at h; exact h
        have h4r1R : 4 * (r1 : ℝ) ^ 2 * (C.card : ℝ) * (rhsQ : ℝ) ^ 2 ≤
            ((m1Drop : ℝ) - 2 * (C.card : ℝ) * gR) ^ 2 * (rT3wSq : ℝ) := by
          have h := Rat.cast_le (K := ℝ).mpr h4r1; push_cast at h; exact h
        have hqC_R2 : qC * R_t3w ^ 2 ≤ (rhsQ : ℝ) ^ 2 := by
          have h1 : (Real.sqrt qC * R_t3w) ^ 2 ≤ (rhsQ : ℝ) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hR_pos.le) (by rwa [hrhsR]) 2
          rw [mul_pow, Real.sq_sqrt hqC_pos.le] at h1; exact h1
        have hsq_bound : (2 * (r1 : ℝ) * S_sq) ^ 2 * R_t3w ^ 2 ≤
            ((m1Drop : ℝ) - 2 * (C.card : ℝ) * gR) ^ 2 * R_t3w ^ 2 := by
          have h1 : (2 * (r1 : ℝ) * S_sq) ^ 2 * R_t3w ^ 2 ≤
              4 * (r1 : ℝ) ^ 2 * ((C.card : ℝ) * qC) * R_t3w ^ 2 := by
            have : (2 * (r1 : ℝ) * S_sq) ^ 2 = 4 * (r1 : ℝ) ^ 2 * S_sq ^ 2 := by ring
            rw [this]
            have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 4 * (r1 : ℝ) ^ 2)
            exact mul_le_mul_of_nonneg_right hmul (sq_nonneg R_t3w)
          have h2 : 4 * (r1 : ℝ) ^ 2 * ((C.card : ℝ) * qC) * R_t3w ^ 2 ≤
              4 * (r1 : ℝ) ^ 2 * (C.card : ℝ) * (rhsQ : ℝ) ^ 2 := by
            have hrw : 4 * (r1 : ℝ) ^ 2 * ((C.card : ℝ) * qC) * R_t3w ^ 2 =
                4 * (r1 : ℝ) ^ 2 * (C.card : ℝ) * (qC * R_t3w ^ 2) := by ring
            rw [hrw]
            exact mul_le_mul_of_nonneg_left hqC_R2 (by positivity)
          have h3 : ((m1Drop : ℝ) - 2 * (C.card : ℝ) * gR) ^ 2 * (rT3wSq : ℝ) ≤
              ((m1Drop : ℝ) - 2 * (C.card : ℝ) * gR) ^ 2 * R_t3w ^ 2 :=
            mul_le_mul_of_nonneg_left hR_sq (sq_nonneg _)
          linarith
        have hsq_cancel : (2 * (r1 : ℝ) * S_sq) ^ 2 ≤ ((m1Drop : ℝ) - 2 * (C.card : ℝ) * gR) ^ 2 :=
          le_of_mul_le_mul_right hsq_bound (sq_pos_of_pos hR_pos)
        nlinarith [sq_nonneg (2 * (r1 : ℝ) * S_sq - ((m1Drop : ℝ) - 2 * (C.card : ℝ) * gR)),
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr1R) hS_nn]
    · -- T3w fails for `qC = max_{k ∈ C} q_k`, hence fails for EVERY upper bound `qC' ≥ qC`!
      left
      refine ⟨hC2, fun qC' hqC' hle => ht3w ?_⟩
      have hq_le : qC ≤ qC' := hqC' kmax hkmax_mem
      have hsqrt_le : Real.sqrt qC ≤ Real.sqrt qC' := Real.sqrt_le_sqrt hq_le
      exact (mul_le_mul_of_nonneg_right hsqrt_le hR_pos.le).trans hle

end SharpRank1InterDrop

/-! ## §3  (W2-a) Soundness of `s = j - 3` (`λ = 1`, `d₁ = 3`) Checker (`rpp_sjm3_aniso3_skip_sound`) -/

section Sjm3Aniso3SkipSound

variable {n : ℕ}

/-- **Soundness of `Rank3FlatShiftN3.checkRppN3Sjm3Aniso3SkipQ` (`rpp_sjm3_aniso3_skip_sound`):**
When `s = j - 3` (`rk(F) = 4`), `W_F ∈ [c.wLo, c.wHi]`, `caseA ↔ k₀ ∈ F`, every rank-2 subset
`H ⊆ F` has `|H| < s2Skip`, and every rank-3 subset `H ⊆ F` has `|H| < s3Skip`, a passing
`checkRppN3Sjm3Aniso3SkipQ` cell (`lam = 1`, `dim E₁(F, 1) ≤ 3`) proves that EITHER
`S_j ≥ liftAniso3Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs` OR there exists a rank-1 class
`C ⊆ F` (`2 ≤ |C| ≤ n - j`) violating `qC`-aware `T3w` at radius `c.r1`! -/
theorem rpp_sjm3_aniso3_skip_sound {j s2Skip s3Skip : ℕ}
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    {M_v : ℝ} (hMv_pos : 0 < M_v)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    (hu_def : ∀ i, u i = (v i : ℝ) / M_v)
    {k₀ : Fin n} (hk₀ : u k₀ = 1)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ
      (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hs_eq : (coloopSet V).card = j - 3)
    (hno_big2 : ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 2 → H.card < s2Skip)
    (hno_big3 : ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < s3Skip)
    (z : Fin j → Fin n → ℤ)
    (hzV : ∀ i, (fun s => (z i s : ℝ)) ∈ V)
    (hV_span : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i, 0 < wNormSq (fun k => speedWeightQuartic (u k)) (bStar i))
    (horth : ∀ ⦃i k : Fin j⦄, i < k →
      wInner (fun s => speedWeightQuartic (u s)) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic (u s)) (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff (fun s => speedWeightQuartic (u s))
          (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (hkz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic (u s)) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1 + 1, h⟩))
    (h3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic (u s)) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1 + 2, h⟩))
    {prevFs : List ℚ}
    (hprevFs : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤
        ∑ i : Fin (k + 1), wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1, by omega⟩))
    {W_hi : ℚ} (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    {caseA : Bool} (hcaseA : caseA = true ↔ k₀ ∈ (coloopSet V)ᶜ)
    {c : RppN2CellQ}
    (hWF_lo : (c.wLo : ℝ) ≤ ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i))
    (hWF_hi : ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) ≤ (c.wHi : ℝ))
    (hchk : checkRppN3Sjm3Aniso3SkipQ n j s2Skip s3Skip W_hi caseA c = true) :
    (liftAniso3Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℝ) ≤
      ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic (u s)) (bStar i) ∨
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      (∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic (u k) ≤ qC) →
        ¬ (Real.sqrt qC * (c.r1 : ℝ) ≤
          1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) := by
  unfold checkRppN3Sjm3Aniso3SkipQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨hj4, hjn, hwLo_pos, hwLoHi, hW_hi_pos, hr1_0, hr2_0, hα0, hα1, hlam1,
    hr12_α, hbud2, hbud1, hkLim2_g, hkLim3_g, hkF_g⟩, hEdgeF⟩, hEdge2⟩, hEdge3⟩
  set q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hv_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [hu_def k, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  set S := coloopSet V
  set F := Sᶜ
  set t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hF_rk : matroidRank V F = 4 := by
    have h := coloop_card_add_core_rank V
    change S.card + matroidRank V F = Module.finrank ℝ V at h
    omega
  have hF_card : F.card = n - (j - 3) := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  set E₁ := flatShiftActiveSubspace q hq V vR F 1
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) :=
    flatShiftActiveSubspace_le q hq V vR F 1
  have hE₁_dim : Module.finrank ℝ E₁ ≤ 3 := by
    have h := (flatShiftActiveSubspace_finrank_le hq V hv_pos hvV F 1).2 hF_ne rfl
    rw [hF_rk] at h; omega
  set p : Fin j → ℝ := fun i => ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i
  by_cases hbig : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤
      (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (∑ i : Fin j, p i * t i)
  · left
    have hα0R : (0 : ℝ) < (c.alphaSq : ℝ) := Rat.cast_pos.mpr hα0
    have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
    have hab := anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span bStar hb_pos horth
      hgs E₁ hE₁_le (Real.sqrt_pos.mpr hα0R) (by rw [Real.sqrt_le_one]; exact hα1R) hvV
    have hp0 : ∀ i, 0 ≤ p i := fun i => (hab.1 i).1
    have hp1 : ∀ i, p i ≤ 1 := fun i => (hab.1 i).2
    have hpsum : ∑ i : Fin j, p i ≤ 3 := by
      have hsum_eq : ∑ i : Fin j, p i = (Module.finrank ℝ E₁ : ℝ) := hab.2.1
      rw [hsum_eq]; exact_mod_cast hE₁_dim
    obtain ⟨a, b, c_idx, hab_lt, hbc_lt, htop3⟩ :=
      sum_mul_le_exists_top3_dim3 (by omega : 3 ≤ j) hp0 hp1 hpsum (fun i => (hb_pos i).le)
    have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) +
        (1 - (c.alphaSq : ℝ)) * (t a + t b + t c_idx) := by
      have hmul := mul_le_mul_of_nonneg_left htop3 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
      linarith
    exact lift_aniso3_hkz3_exact_sound (by omega : 3 ≤ j) hb_pos hkz h3 hα0 hα1 hprevFs
      hab_lt hbc_lt hbind
  · right
    push Not at hbig
    set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
    have hα0R : (0 : ℝ) < (c.alphaSq : ℝ) := by exact_mod_cast hα0
    have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
    have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
    have hα_le1 : α ≤ 1 := by rw [Real.sqrt_le_one]; exact hα1R
    have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
    have hr1_0R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_0
    have hr2_0R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_0
    have hr12_R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hr12_α; push_cast at h; exact h
    have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
        (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
        let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
        ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
        Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
      intro θ hθ
      obtain ⟨_, _, z_sum, hzV', h1, h2⟩ :=
        anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span bStar hb_pos horth
          hgs E₁ hE₁_le hα_pos hα_le1 hθ
      refine ⟨z_sum, hzV', ?_, ?_⟩
      · rw [hα_sq] at h1
        have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤
            (c.r1 : ℝ) ^ 2 := by
          have : ((4 * c.r1 ^ 2 : ℚ) : ℝ) = 4 * (c.r1 : ℝ) ^ 2 := by push_cast; ring
          linarith
        nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
          norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
      · rw [hα_sq] at h2
        have hbound_y : 4 * wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤
            (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) := by
          have hmul := mul_le_mul_of_nonneg_left hbig.le (by positivity : (0 : ℝ) ≤ 1 / (c.alphaSq : ℝ))
          have hr1_eq : ((4 * c.r1 ^ 2 : ℚ) : ℝ) = 4 * (c.r1 : ℝ) ^ 2 := by push_cast; ring
          rw [hr1_eq] at hmul
          exact h2.trans hmul
        have hwy_le : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by
          have hdiv : (1 / (c.alphaSq : ℝ)) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
            rw [one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
          linarith
        rw [← Real.sqrt_sq hr2_0R]; exact Real.sqrt_le_sqrt hwy_le
    have hlev_scale : ∀ k : Fin n, shiftedLeverage q hq V vR F 1 k = shiftedLeverage q hq V u F 1 k := fun k => by
      have hv_eq : vR = M_v • u := by ext i; simp [vR, hu_def i, mul_div_cancel₀ _ hMv_pos.ne']
      rw [hv_eq]; exact shiftedLeverage_smul q hq V u F 1 hMv_pos.ne' k
    have hWF_eq : subsetWeight q u F = ∑ i ∈ F, rppWQuartic (u i) := by
      unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
    have h1m2g_nn : 0 ≤ 1 - 2 * (1 / ((n : ℝ) + 1)) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    refine rpp_closure_of_aniso_shift_qC (by omega) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
      (Gstar := F) (lam := 1) le_rfl zero_le_one le_rfl (Or.inr hF_ne)
      (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := (c.r1 : ℝ)) hr1_0R hr2_0R
      (fun k hkF => by
        have hkF' : k ∈ F := hkF
        simp only [hkF', ↓reduceIte]
        have hlev1 : shiftedLeverage q hq V vR F 1 k ≤ 1 := by
          rw [hlev_scale]
          have h := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV zero_le_one le_rfl hkF'
          have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
            div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
          linarith
        exact mul_le_of_le_one_right hr1_0R ((Real.sqrt_le_sqrt hlev1).trans_eq Real.sqrt_one))
      hround
      (fun i hi => by
        rw [hlev_scale]
        have hiF : i ∉ F := Finset.notMem_compl.mpr hi
        have hlev_le : shiftedLeverage q hq V u F 1 i ≤ 1 + (1 / 2 : ℝ) / (c.wLo : ℝ) := by
          have h1 := shiftedLeverage_le_off_subset hq V (fun s => (hu s).1) huV (G := F) (lam := 1) (Or.inr hF_ne) hiF
          have hwi : coordWeight q u i ≤ 1 / 2 := by
            simpa [coordWeight, rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwLo_pos
          have hdiv : coordWeight q u i / subsetWeight q u F ≤ (1 / 2 : ℝ) / (c.wLo : ℝ) := by
            rw [hWF_eq]
            exact (div_le_div_of_nonneg_right hwi (hwLo_posR.le.trans hWF_lo)).trans
              (div_le_div_of_nonneg_left (by norm_num) hwLo_posR hWF_lo)
          have heq : coordWeight q u i * ((1 : ℝ) ^ 2 / subsetWeight q u F - (1 - 1) ^ 2 / wNormSq q u) =
              coordWeight q u i / subsetWeight q u F := by ring
          linarith
        have hqh : q i * shiftedLeverage q hq V u F 1 i ≤ 2 * (1 + (1 / 2 : ℝ) / (c.wLo : ℝ)) :=
          mul_le_mul (speedWeightQuartic_le_qMax (hu i).2) hlev_le
            (shiftedLeverage_nonneg q hq V u F 1 i) (by norm_num)
        have hbudR : 8 * (c.r2 : ℝ) ^ 2 * (1 + (1 / 2 : ℝ) / (c.wLo : ℝ)) ≤
            (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
          have h := Rat.cast_le (K := ℝ).mpr hbud2; push_cast at h; exact h
        have hsq : ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i)) ^ 2 ≤
            (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V u F 1 i))]
          nlinarith [sq_nonneg (c.r2 : ℝ)]
        have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i) :=
          mul_nonneg hr2_0R (Real.sqrt_nonneg _)
        nlinarith [sq_nonneg ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V u F 1 i) -
          (1 / 2 - 1 / ((n : ℝ) + 1)))])
      (fun k hk => by
        rw [hlev_scale]
        have hlev1 : shiftedLeverage q hq V u F 1 k ≤ 1 := by
          have h := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV zero_le_one le_rfl hk
          have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
            div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
          linarith
        have hqh : q k * shiftedLeverage q hq V u F 1 k ≤ 2 :=
          (mul_le_mul_of_nonneg_left hlev1 (hq k).le).trans
            (by linarith [speedWeightQuartic_le_qMax (hu k).2])
        have hbudR : 8 * (c.r1 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
          have h := Rat.cast_le (K := ℝ).mpr hbud1; push_cast at h; exact h
        have hsq : ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k)) ^ 2 ≤
            (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (shiftedLeverage_nonneg q hq V u F 1 k))]
          nlinarith [sq_nonneg (c.r1 : ℝ)]
        have hnn : 0 ≤ (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k) :=
          mul_nonneg hr1_0R (Real.sqrt_nonneg _)
        nlinarith [sq_nonneg ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V u F 1 k) -
          (1 / 2 - 1 / ((n : ℝ) + 1)))])
      (fun k hk => False.elim ((Finset.mem_sdiff.mp hk).2 (Finset.mem_sdiff.mp hk).1))
      ?_
    -- Verify `hRpp_ge2` for any `H ⊆ F` with `2 ≤ matroidRank V H` (`rk(H) ∈ {2, 3, 4}`!)
    intro H hHF hH_rk2
    have hH_rk_le : matroidRank V H ≤ 4 := hF_rk ▸ matroidRank_mono V hHF
    have hsum_eq : ∑ k ∈ H, (2 * (1 / ((n : ℝ) + 1)) +
        2 * (if k ∈ F then (c.r1 : ℝ) else (c.r2 : ℝ)) *
          Real.sqrt (q k * shiftedLeverage q hq V vR F 1 k)) =
        ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
          2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkF' : k ∈ F := hHF hk
      simp only [hkF', ite_true, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hWF_le_cell : ∑ i ∈ F, rppWQuartic (u i) ≤
        ((if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2) : ℚ) : ℝ) := by
      cases hcA : caseA with
      | true =>
        simp only [↓reduceIte, Rat.cast_min]
        exact le_min hWF_hi ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
          fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_min]
        refine le_min hWF_hi ?_
        have hk0_notF : k₀ ∉ F := by intro h; exact Bool.false_ne_true (hcA ▸ hcaseA.mpr h)
        have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
        rw [hk₀, rppWQuartic_one] at h1
        have hsub : F ⊆ Finset.univ.erase k₀ := fun i hi =>
          Finset.mem_erase.mpr ⟨fun h => hk0_notF (h ▸ hi), Finset.mem_univ i⟩
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
        unfold totalWQuartic at hW_hi; push_cast; linarith
    have hWH_le_cell : ∑ i ∈ H, rppWQuartic (u i) ≤
        ((min ((H.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
      rw [Rat.cast_min]
      refine le_min ?_ ((Finset.sum_le_sum_of_subset_of_nonneg hHF fun i _ _ => rppWQuartic_nonneg (u i)).trans hWF_le_cell)
      have h1 : ∑ i ∈ H, rppWQuartic (u i) ≤ (H.card : ℝ) / 2 := by
        calc ∑ i ∈ H, rppWQuartic (u i)
            ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
      push_cast; exact h1
    by_cases hH_rk4 : matroidRank V H = 4
    · -- Rank-4 subset `H ⊆ F`: bound via `F` (`∑_H ≤ ∑_F ≤ 4`, `∑_F h_1 ≤ 3`)!
      rw [hH_rk4]
      have hmono : ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
          2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) ≤
          ∑ k ∈ F, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
            2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u F 1 k)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hHF fun k _ _ => by positivity
      refine hmono.trans ?_
      have hsum_lev := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hF_ne 1
      rw [hF_rk] at hsum_lev
      have hlev_F : ∑ k ∈ F, shiftedLeverage q hq V u F 1 k ≤ ((3 : ℚ) : ℝ) := by push_cast; linarith
      have hwHi_F : ∑ i ∈ F, rppWQuartic (u i) ≤
          ((min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)) : ℚ) : ℝ) := by
        rw [Rat.cast_min]
        refine le_min ?_ hWF_le_cell
        have h1 : ∑ i ∈ F, rppWQuartic (u i) ≤ (F.card : ℝ) / 2 := by
          calc ∑ i ∈ F, rppWQuartic (u i)
              ≤ ∑ _i ∈ F, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
            _ = (F.card : ℝ) / 2 := by simp [div_eq_mul_inv]
        push_cast; exact h1
      have hEdgeF' : checkTangEdgeQ caseA F.card c.r1
          (min ((F.card : ℚ) / 2) (if caseA then min c.wHi W_hi else min c.wHi (W_hi - 1 / 2)))
          3 ((4 - 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by simpa [hF_card] using hEdgeF
      have h2g_F : 2 * (F.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 4 := by simpa [hF_card] using hkF_g
      simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => hcaseA.mp h) hr1_0 (by norm_num) h2g_F
        hwHi_F (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hlev_F hEdgeF'
    · by_cases hH_rk3 : matroidRank V H = 3
      · -- Rank-3 subset `H ⊆ F`: `|H| ≤ min (s3Skip - 1) (min (n - j + 1) (kF - 1))`!
        rw [hH_rk3]
        have hH_ge3 : 3 ≤ H.card := by have := matroidRank_le_card V H; omega
        have hH_lt_s3 : H.card < s3Skip := hno_big3 H hHF hH_rk3
        have hH_le_nj1 : H.card ≤ n - j + 1 := by
          have hlt := card_le_of_subset_core_rank_lt V hV_dim hHF (by rw [hH_rk3, hF_rk]; omega)
          omega
        have hH_lt_kF : H.card < F.card := by
          by_contra hge; push Not at hge
          have heq : H = F := Finset.eq_of_subset_of_card_le hHF hge
          rw [heq, hF_rk] at hH_rk3; omega
        have hH_le_lim : H.card ≤ min (s3Skip - 1) (min (n - j + 1) (n - (j - 3) - 1)) := by omega
        have hpair := hEdge3 (H.card - 3) (by omega)
        have hadd3 : H.card - 3 + 3 = H.card := by omega
        rw [hadd3] at hpair
        have hlev_3 : ∑ k ∈ H, shiftedLeverage q hq V u F 1 k ≤ ((3 : ℚ) : ℝ) := by
          have h := sum_shiftedLeverage_sub_subset_le_rank hq V (fun k => (hu k).1) huV hHF zero_le_one le_rfl
          rw [hH_rk3] at h; simpa using h
        have h2g_H : 2 * (H.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 3 := by
          have hk_le : (H.card : ℚ) ≤ ((min (s3Skip - 1) (min (n - j + 1) (n - (j - 3) - 1)) : ℕ) : ℚ) := by
            exact_mod_cast hH_le_lim
          have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
          nlinarith
        by_cases hk0H : k₀ ∈ H
        · have hcA_true : caseA = true := hcaseA.mpr (hHF hk0H)
          have hchk_use := hpair.1; rw [hcA_true] at hchk_use hWH_le_cell
          simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr1_0 (by norm_num) h2g_H
            hWH_le_cell (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hlev_3 hchk_use
        · simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => False.elim (Bool.false_ne_true h))
            hr1_0 (by norm_num) h2g_H hWH_le_cell (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i)
            hlev_3 hpair.2
      · -- Rank-2 subset `H ⊆ F`: `|H| ≤ min (s2Skip - 1) (n - j)`!
        have hH_rk_eq : matroidRank V H = 2 := by omega
        rw [hH_rk_eq]
        have hH_ge2 : 2 ≤ H.card := by have := matroidRank_le_card V H; omega
        have hH_lt_s2 : H.card < s2Skip := hno_big2 H hHF hH_rk_eq
        have hH_le_nj : H.card ≤ n - j := by
          have hlt := card_le_of_subset_core_rank_lt V hV_dim hHF (by rw [hH_rk_eq, hF_rk]; omega)
          omega
        have hH_le_lim : H.card ≤ min (s2Skip - 1) (n - j) := by omega
        have hpair := hEdge2 (H.card - 2) (by omega)
        have hadd2 : H.card - 2 + 2 = H.card := by omega
        rw [hadd2] at hpair
        have hlev_2 : ∑ k ∈ H, shiftedLeverage q hq V u F 1 k ≤ ((2 : ℚ) : ℝ) := by
          have h := sum_shiftedLeverage_sub_subset_le_rank hq V (fun k => (hu k).1) huV hHF zero_le_one le_rfl
          rw [hH_rk_eq] at h; simpa using h
        have h2g_H : 2 * (H.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by
          have hk_le : (H.card : ℚ) ≤ ((min (s2Skip - 1) (n - j) : ℕ) : ℚ) := by exact_mod_cast hH_le_lim
          have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
          nlinarith
        by_cases hk0H : k₀ ∈ H
        · have hcA_true : caseA = true := hcaseA.mpr (hHF hk0H)
          have hchk_use := hpair.1; rw [hcA_true] at hchk_use hWH_le_cell
          simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr1_0 (by norm_num) h2g_H
            hWH_le_cell (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i) hlev_2 hchk_use
        · simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => False.elim (Bool.false_ne_true h))
            hr1_0 (by norm_num) h2g_H hWH_le_cell (fun i _ => shiftedLeverage_nonneg q hq V u F 1 i)
            hlev_2 hpair.2

end Sjm3Aniso3SkipSound

/-! ## §4  (W2-b) Heavy Rank-3 Flat Soundness (`rpp_rank3_cell_sound` & `checkRppN3Rank3CellSharpQ`) -/

section Rank3FlatCellSound

variable {n : ℕ}

/-- Helper: rank-`r` flat closure of any rank-`r` subset `H ⊆ F` inside `F`. -/
theorem exists_rank_flat_superset {r : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {F H : Finset (Fin n)}
    (hHF : H ⊆ F) (hHrk : matroidRank V H = r) :
    ∃ Hstar : Finset (Fin n), H ⊆ Hstar ∧ Hstar ⊆ F ∧ matroidRank V Hstar = r ∧
      ∀ x ∈ F, matroidRank V (insert x Hstar) = r → x ∈ Hstar := by
  let Hstar := F.filter (fun x => matroidRank V (insert x H) = r)
  have hH_sub : H ⊆ Hstar := fun x hx =>
    Finset.mem_filter.mpr ⟨hHF hx, by rw [Finset.insert_eq_of_mem hx]; exact hHrk⟩
  have hHstar_sub : Hstar ⊆ F := Finset.filter_subset _ _
  have hrk_le : ∀ S : Finset (Fin n), S ⊆ Hstar → matroidRank V (H ∪ S) = r := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using hHrk
    | insert a S ha ih =>
      intro hsub
      have ha_rk : matroidRank V (insert a H) = r :=
        (Finset.mem_filter.mp (hsub (Finset.mem_insert_self a S))).2
      have hS_rk : matroidRank V (H ∪ S) = r :=
        ih (Finset.Subset.trans (Finset.subset_insert a S) hsub)
      have hsm := submodular_subspace_rank V (insert a H) (H ∪ S)
      have hunion : insert a H ∪ (H ∪ S) = H ∪ insert a S := by ext x; simp
      have hinter : H ⊆ insert a H ∩ (H ∪ S) :=
        Finset.subset_inter (Finset.subset_insert a H) Finset.subset_union_left
      have hge1 : r ≤ matroidRank V (insert a H ∩ (H ∪ S)) := hHrk ▸ matroidRank_mono V hinter
      have hge2 : r ≤ matroidRank V (H ∪ insert a S) :=
        hHrk ▸ matroidRank_mono V Finset.subset_union_left
      rw [hunion, ha_rk, hS_rk] at hsm; omega
  have hHstar_rk : matroidRank V Hstar = r := by
    have h := hrk_le Hstar Finset.Subset.rfl
    rwa [Finset.union_eq_right.mpr hH_sub] at h
  refine ⟨Hstar, hH_sub, hHstar_sub, hHstar_rk, fun x hxF hx_rk => Finset.mem_filter.mpr ⟨hxF, ?_⟩⟩
  have h1 : r ≤ matroidRank V (insert x H) := hHrk ▸ matroidRank_mono V (Finset.subset_insert x H)
  have h2 : matroidRank V (insert x H) ≤ r :=
    hx_rk ▸ matroidRank_mono V (Finset.insert_subset_insert x hH_sub)
  omega

/-- Extract a closed **maximum-cardinality** rank-`r` flat `Hstar ⊆ F` whenever ANY rank-`r`
subset `H₀ ⊆ F` exists (`H₀.card ≤ Hstar.card`, and EVERY rank-`r` subset `H ⊆ F` has
`H.card ≤ Hstar.card`)! -/
theorem exists_max_card_rank_flat {r : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {F H₀ : Finset (Fin n)}
    (hH₀F : H₀ ⊆ F) (hH₀_rk : matroidRank V H₀ = r) :
    ∃ Hstar : Finset (Fin n),
      Hstar ⊆ F ∧ matroidRank V Hstar = r ∧ H₀.card ≤ Hstar.card ∧
      (∀ x ∈ F, matroidRank V (insert x Hstar) = r → x ∈ Hstar) ∧
      (∀ H : Finset (Fin n), H ⊆ F → matroidRank V H = r → H.card ≤ Hstar.card) := by
  let S := F.powerset.filter (fun H => matroidRank V H = r)
  have hH₀_mem : H₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH₀F, hH₀_rk⟩
  obtain ⟨Hmax, hHmax_mem, hHmax_ge⟩ := Finset.exists_max_image S Finset.card ⟨H₀, hH₀_mem⟩
  rcases Finset.mem_filter.mp hHmax_mem with ⟨hHmax_pow, hHmax_rk⟩
  have hHmaxF : Hmax ⊆ F := Finset.mem_powerset.mp hHmax_pow
  obtain ⟨Hstar, hsub, hHstarF, hHstar_rk, hHstar_flat⟩ := exists_rank_flat_superset hHmaxF hHmax_rk
  refine ⟨Hstar, hHstarF, hHstar_rk,
    (hHmax_ge H₀ hH₀_mem).trans (Finset.card_le_card hsub), hHstar_flat, ?_⟩
  intro H hHF hHrk
  have hH_mem : H ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hHF, hHrk⟩
  exact (hHmax_ge H hH_mem).trans (Finset.card_le_card hsub)

/-- **Sharpened Wave N3 Heavy Rank-3 Flat Cell Checker (`checkRppN3Rank3CellSharpQ`):**
Extends `Rank3FlatShiftN3.checkRppN3Rank3CellQ` with:
1. Rational `m1Drop : ℚ` certified by `checkSharpRk1DropQ` (replaces the coarse `drop = 1` on
   `rk(H ∩ H_*) = 1` non-supersets with `m1Drop < 1`), and
2. `useMaxCard : Bool`: when `true` (`H_*` is chosen as a maximum-cardinality rank-3 flat in `F`),
   caps `rho = 3` non-superset sizes at `kH` (`maxDisj ≤ kH`, `maxSd1 ≤ kH - 1`, `maxSd2 ≤ kH - 2`).
Setting `m1Drop = 1` and `useMaxCard = false` recovers `Rank3FlatShiftN3.checkRppN3Rank3CellQ`! -/
def checkRppN3Rank3CellSharpQ (n j s kH skip2 : ℕ) (W_hi m1Drop : ℚ)
    (caseA useMaxCard : Bool) (c : RppN2CellQ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let wHHi : ℚ := if caseA then min c.wHi (min ((kH : ℚ) / 2) W_hi)
                  else min c.wHi (min ((kH : ℚ) / 2) (W_hi - 1 / 2))
  let wOffHi : ℚ := if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo)
  let hOffSingle : ℚ := if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo
  let hHUp : ℚ := 2 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi)
  let k2SubMax : ℕ := min (kH - 1) (min (skip2 - 1) (n - j))
  let rT3wSq : ℚ := c.r2 ^ 2 * hOffSingle
  decide (3 ≤ j - s ∧ j ≤ n - 2 ∧ 3 ≤ kH ∧ kH ≤ n - j + 1 ∧ 0 < W_hi ∧
    0 ≤ c.wLo ∧ c.wLo ≤ c.wHi ∧ 0 ≤ c.lam ∧ c.lam ≤ 1 ∧ (c.lam = 0 ∨ 0 < c.wLo) ∧
    0 ≤ c.r1 ∧ 0 ≤ c.r2 ∧ 0 < c.alphaSq ∧ c.alphaSq ≤ 1 ∧
    c.r1 ^ 2 ≤ c.alphaSq * c.r2 ^ 2 ∧
    8 * c.r2 ^ 2 * hOffSingle ≤ (1 - 2 * g) ^ 2 ∧
    8 * c.r1 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    0 ≤ hHUp ∧ 2 * (kH : ℚ) * g ≤ 3 ∧ 2 * (k2SubMax : ℚ) * g ≤ 2 ∧
    0 ≤ m1Drop ∧ m1Drop ≤ 1) &&
  checkSharpRk1DropQ n kH c.r1 rT3wSq m1Drop &&
  -- 1. `H = H_*` (`rk = 3`) and rank-2 subsets `G ⊆ H_*` at small radius `r1`
  checkTangEdgeQ caseA kH c.r1 wHHi hHUp ((3 - 2 * (kH : ℚ) * g) ^ 2) &&
  (List.range (k2SubMax - 1)).all (fun off =>
    let k2 := off + 2
    checkTangEdgeQ caseA k2 c.r1 (min ((k2 : ℚ) / 2) wHHi) 2 ((2 - 2 * (k2 : ℚ) * g) ^ 2) &&
    checkTangEdgeQ false k2 c.r1 (min ((k2 : ℚ) / 2) wHHi) 2 ((2 - 2 * (k2 : ℚ) * g) ^ 2)) &&
  -- 2. Supersets `H ⊇ H_*` (`rk = ρ ∈ [4, j - s + 1]`)
  (List.range (j - s - 2)).all (fun off =>
    let rho := off + 4
    let maxA := if rho ≤ j - s then n + rho - j - 2 - kH else n - s - kH
    (List.range maxA).all fun aOff =>
      let kA := aOff + 1
      let kTot := kH + kA
      let wA := min ((kA : ℚ) / 2) wOffHi
      let tl := if c.lam = 0 then (0 : ℚ) else c.lam ^ 2 * wA / c.wLo
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      let wHTrue := min ((kTot : ℚ) / 2) (min (c.wHi + (kA : ℚ) / 2) W_hi)
      let wHFalse := min ((kTot : ℚ) / 2) (min (c.wHi + (kA : ℚ) / 2) (W_hi - 1 / 2))
      let hHTrue := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) + tl
      let hHFalse := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) + tl
      let directOk :=
        decide (2 * (kTot : ℚ) * g ≤ (rho : ℚ)) &&
        checkTangEdgeQ true kTot c.r2 wHTrue hHTrue (((rho : ℚ) - 2 * (kTot : ℚ) * g) ^ 2) &&
        (caseA || checkTangEdgeQ false kTot c.r2 wHFalse hHFalse (((rho : ℚ) - 2 * (kTot : ℚ) * g) ^ 2))
      let splitOk :=
        decide (2 * (kA : ℚ) * g ≤ (rho : ℚ) - 3) &&
        checkTangEdgeQ (!caseA) kA c.r2 wA hA (((rho : ℚ) - 3 - 2 * (kA : ℚ) * g) ^ 2) &&
        checkTangEdgeQ false kA c.r2 wA hA (((rho : ℚ) - 3 - 2 * (kA : ℚ) * g) ^ 2)
      directOk || splitOk) &&
  -- 3. Non-supersets `H` (`¬ (H_* ⊆ H)`, `rk = ρ ∈ [2, j - s]`): 3 cases (`rk(H ∩ H_*) ∈ {0, 1, 2}`)
  (List.range (j - s - 1)).all (fun off =>
    let rho := off + 2
    let maxDisj0 := maxNonSupCardRank3 n j s kH rho
    let maxSd10 := maxNonSupSdiff1Rank3 n j s kH rho
    let maxSd20 := if rho ≤ 2 then 0 else maxNonSupSdiff2Rank3 n j s kH rho
    let maxDisj := if rho = 2 then min (skip2 - 1) maxDisj0
                   else if rho = 3 && useMaxCard then min kH maxDisj0 else maxDisj0
    let maxSd1 := if rho = 2 then min (skip2 - 2) maxSd10
                  else if rho = 3 && useMaxCard then min (kH - 1) maxSd10 else maxSd10
    let maxSd2 := if rho = 3 && useMaxCard then min (kH - 2) maxSd20 else maxSd20
    ((List.range maxDisj).all fun dOff =>
      let kD := dOff + 1
      let wD := min ((kD : ℚ) / 2) wOffHi
      let hD := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wD / c.wLo
      decide (2 * (kD : ℚ) * g ≤ (rho : ℚ)) &&
      checkTangEdgeQ (!caseA) kD c.r2 wD hD (((rho : ℚ) - 2 * (kD : ℚ) * g) ^ 2) &&
      checkTangEdgeQ false kD c.r2 wD hD (((rho : ℚ) - 2 * (kD : ℚ) * g) ^ 2)) &&
    ((List.range maxSd1).all fun sOff =>
      let kA := sOff + 1
      let wA := min ((kA : ℚ) / 2) wOffHi
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      decide (2 * (kA : ℚ) * g ≤ (rho : ℚ) - m1Drop) &&
      checkTangEdgeQ (!caseA) kA c.r2 wA hA (((rho : ℚ) - m1Drop - 2 * (kA : ℚ) * g) ^ 2) &&
      checkTangEdgeQ false kA c.r2 wA hA (((rho : ℚ) - m1Drop - 2 * (kA : ℚ) * g) ^ 2)) &&
    ((List.range maxSd2).all fun sOff =>
      let kA := sOff + 1
      let wA := min ((kA : ℚ) / 2) wOffHi
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      decide (2 * (kA : ℚ) * g ≤ (rho : ℚ) - 2) &&
      checkTangEdgeQ (!caseA) kA c.r2 wA hA (((rho : ℚ) - 2 - 2 * (kA : ℚ) * g) ^ 2) &&
      checkTangEdgeQ false kA c.r2 wA hA (((rho : ℚ) - 2 - 2 * (kA : ℚ) * g) ^ 2)))

/-- **Soundness of `checkRppN3Rank3CellSharpQ` (`rpp_rank3_cell_sharp_sound`):**
When `Hstar ⊆ F = (coloopSet V)ᶜ` is a closed rank-3 flat (`|Hstar| = kH`, `W_{Hstar} ∈ [c.wLo, c.wHi]`,
every rank-2 subset `G ⊆ F` has `|G| < skip2`, and if `useMaxCard = true` then every rank-3 subset
`H ⊆ F` has `|H| ≤ kH`), a passing `checkRppN3Rank3CellSharpQ` cell proves that whenever
`S_j < (if c.lam = 1 then liftAniso2Hkz3ExactQ ... else liftAniso3Hkz3ExactQ ...)`, there exists a
rank-1 class `C ⊆ F` (`2 ≤ |C| ≤ n - j`) violating `qC`-aware `T3w` at radius
`c.r2 * √(if c.lam = 0 then 1 else 1 + c.lam² * (1/2) / c.wLo)`! -/
theorem rpp_rank3_cell_sharp_sound {j s kH skip2 : ℕ} (hjs3 : 3 ≤ j - s) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = s)
    (hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < skip2)
    (Hstar : Finset (Fin n)) (hHF : Hstar ⊆ (coloopSet V)ᶜ)
    (hH_rk : matroidRank V Hstar = 3)
    (hH_flat : ∀ x ∈ (coloopSet V)ᶜ, matroidRank V (insert x Hstar) = 3 → x ∈ Hstar)
    (hH_card : Hstar.card = kH)
    {W_hi m1Drop : ℚ} {prevFs : List ℚ} {caseA useMaxCard : Bool} {c : RppN2CellQ}
    (hmax3 : useMaxCard = true → ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card ≤ kH)
    (hcaseA : caseA = true → k₀ ∈ Hstar)
    (hcaseB : caseA = false → k₀ ∉ Hstar)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWH_lo : (c.wLo : ℝ) ≤ ∑ i ∈ Hstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWH_hi : ∑ i ∈ Hstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
      ((if c.lam = 1 then liftAniso2Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs
        else liftAniso3Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℚ) : ℝ))
    (hchk : checkRppN3Rank3CellSharpQ n j s kH skip2 W_hi m1Drop caseA useMaxCard c = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * ((c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ))) ≤
          1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppN3Rank3CellSharpQ at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨_, _, hkH3, hkH_le, hWhi_pos, hwLo_nn, _, hlam0Q, hlam1Q, hlam_cases,
    hr1_nn, hr2_nn, hα0, hα1, hr12_sq, hr2_bud, hr1_bud, hhHUp_nn, h2kHg, h2k2g, hm1_nn, hm1_le1⟩,
    hm1_chk⟩, hchkH⟩, hall_k2sub⟩, hall_sup⟩, hall_nonsup⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [u, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ k : Fin n, shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k =
      shiftedLeverage q hq V u Hstar (c.lam : ℝ) k := fun k => by
    have hv_eq : vR = M_v • u := by ext i; simp [vR, u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u Hstar (c.lam : ℝ) hMv_pos.ne' k
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : matroidRank V F = j - s + 1 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V F = Module.finrank ℝ V at h
    rw [hV_dim, hS_eq] at h; omega
  have hF_card : F.card = n - s := by rw [Finset.card_compl, Fintype.card_fin, hS_eq]
  have hH_ne : Hstar.Nonempty := Finset.card_pos.mp (by omega)
  have hlam01 : (0 : ℝ) ≤ (c.lam : ℝ) ∧ (c.lam : ℝ) ≤ 1 :=
    ⟨by exact_mod_cast hlam0Q, by exact_mod_cast hlam1Q⟩
  set E₁ := flatShiftActiveSubspace q hq V vR Hstar (c.lam : ℝ)
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) :=
    flatShiftActiveSubspace_le q hq V vR Hstar (c.lam : ℝ)
  set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
  have hα0R : 0 < (c.alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
  have hα_le1 : α ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hα1R
  have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
  let t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
      ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
      Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
    intro θ hθ
    obtain ⟨hp_b, hp_sum, z_sum, hyV, hnorm1, hnorm2⟩ :=
      anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span_z bStar hb_pos horth hgs E₁ hE₁_le hα_pos hα_le1 hθ
    have hquad_le : α ^ 2 * (∑ i : Fin j, t i) +
        (1 - α ^ 2) * (∑ i : Fin j, (‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i) * t i) ≤
        4 * (c.r1 : ℝ) ^ 2 := by
      by_cases hlam1 : c.lam = 1
      · have hE₁_dim : Module.finrank ℝ E₁ ≤ 2 := by
          have h := (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV Hstar (c.lam : ℝ)).2 hH_ne (by exact_mod_cast hlam1)
          rw [hH_rk] at h; omega
        have hp_sum2 : ∑ i : Fin j, ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i ≤ 2 := by
          rw [hp_sum]; exact_mod_cast hE₁_dim
        obtain ⟨a, b, hab, htop2⟩ := sum_mul_le_exists_top2_dim2 (by omega : 2 ≤ j)
          (fun i => (hp_b i).1) (fun i => (hp_b i).2) hp_sum2 (fun i => (hb_pos i).le)
        have hpair : (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) ≤ 4 * (c.r1 : ℝ) ^ 2 := by
          by_contra hgt; push Not at hgt
          have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) := by
            push_cast; exact hgt.le
          have hlb := lift_aniso2_hkz3_exact_sound (by omega : 2 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbind
          simp only [hlam1, ite_true] at hS_lt; linarith
        rw [hα_sq]
        have h1 := mul_le_mul_of_nonneg_left htop2 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
        linarith
      · have hE₁_dim : Module.finrank ℝ E₁ ≤ 3 :=
          hH_rk ▸ (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV Hstar (c.lam : ℝ)).1
        have hp_sum3 : ∑ i : Fin j, ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i ≤ 3 := by
          rw [hp_sum]; exact_mod_cast hE₁_dim
        obtain ⟨a, b, c_idx, hab, hbc, htop3⟩ := sum_mul_le_exists_top3_dim3 (by omega : 3 ≤ j)
          (fun i => (hp_b i).1) (fun i => (hp_b i).2) hp_sum3 (fun i => (hb_pos i).le)
        have htri : (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b + t c_idx) ≤ 4 * (c.r1 : ℝ) ^ 2 := by
          by_contra hgt; push Not at hgt
          have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b + t c_idx) := by
            push_cast; exact hgt.le
          have hlb := lift_aniso3_hkz3_exact_sound (by omega : 3 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbc hbind
          simp only [hlam1, ite_false] at hS_lt; linarith
        rw [hα_sq]
        have h1 := mul_le_mul_of_nonneg_left htop3 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
        linarith
    refine ⟨z_sum, hyV, ?_, ?_⟩
    · have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤ (c.r1 : ℝ) ^ 2 := by linarith
      have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
      nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
        norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
    · have hr2R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
      have hr12R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
      have hdiv_le : (1 / α ^ 2) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
        rw [hα_sq, one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
      have hwn_le : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by
        have h1 := hnorm2.trans (mul_le_mul_of_nonneg_left hquad_le (by positivity)); linarith
      rw [← Real.sqrt_sq hr2R]; exact Real.sqrt_le_sqrt hwn_le
  have hWH_eq : subsetWeight q u Hstar = ∑ i ∈ Hstar, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_tot : wNormSq q u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_pos : 0 < totalWQuartic u :=
    Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
  have hlev_H_le1 : ∀ k ∈ Hstar, shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k ≤ 1 := fun k hkH => by
    rw [hlev_scale]
    have h1 := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV hlam01.1 hlam01.2 hkH
    have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
      div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
    linarith
  set hOffSingleQ : ℚ := if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo
  set hOffSingleR : ℝ := if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ)
  have hhOff_cast : (hOffSingleQ : ℝ) = hOffSingleR := by
    dsimp only [hOffSingleQ, hOffSingleR]; split_ifs <;> push_cast <;> rfl
  have hhOff_ge1 : 1 ≤ hOffSingleR := by
    dsimp only [hOffSingleR]; by_cases hlam0 : c.lam = 0
    · simp [hlam0]
    · simp only [hlam0, ite_false]
      have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
      have hw : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
      have hterm_nn : 0 ≤ (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ) := by positivity
      linarith
  have hlev_off_le : ∀ i ∉ Hstar, shiftedLeverage q hq V vR Hstar (c.lam : ℝ) i ≤ hOffSingleR := fun i hiH => by
    rw [hlev_scale]; dsimp only [hOffSingleR]
    by_cases hlam0 : c.lam = 0
    · simp only [hlam0, ite_true, Rat.cast_zero, shiftedLeverage_zero]
      exact leverageScore_le_one q hq _ i
    · simp only [hlam0, ite_false]
      have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
      have h1' := shiftedLeverage_le_off_subset hq V (fun k => (hu k).1) huV (G := Hstar) (lam := (c.lam : ℝ)) (Or.inr hH_ne) hiH
      have hwi : coordWeight q u i ≤ 1 / 2 := by
        simpa [coordWeight, rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
      have hdiv : coordWeight q u i / subsetWeight q u Hstar ≤ (1 / 2 : ℝ) / (c.wLo : ℝ) := by
        rw [hWH_eq]
        exact (div_le_div_of_nonneg_right hwi (hwLo_posR.le.trans hWH_lo)).trans
          (div_le_div_of_nonneg_left (by norm_num) hwLo_posR hWH_lo)
      have hsub_nn : 0 ≤ coordWeight q u i * ((1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) := by
        have hWn : 0 ≤ wNormSq q u := by rw [hW_tot]; exact hW_pos.le
        have hwi_nn : 0 ≤ coordWeight q u i := div_nonneg (sq_nonneg _) (hq i).le
        positivity
      have hmul : (c.lam : ℝ) ^ 2 * (coordWeight q u i / subsetWeight q u Hstar) ≤
          (c.lam : ℝ) ^ 2 * ((1 / 2 : ℝ) / (c.wLo : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
      have heq : coordWeight q u i * ((c.lam : ℝ) ^ 2 / subsetWeight q u Hstar - (1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) =
          (c.lam : ℝ) ^ 2 * (coordWeight q u i / subsetWeight q u Hstar) -
            coordWeight q u i * ((1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) := by ring
      rw [heq] at h1'
      linarith [show (c.lam : ℝ) ^ 2 * ((1 / 2 : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ) by ring]
  have hr1_le_r2 : (c.r1 : ℝ) ≤ (c.r2 : ℝ) := by
    have hsq : (c.r1 : ℝ) ^ 2 ≤ (c.r2 : ℝ) ^ 2 := by
      have h1 : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
      have h2 : (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 ≤ 1 * (c.r2 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hα1R (sq_nonneg _)
      linarith
    have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
    have hr2R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
    nlinarith [sq_nonneg ((c.r1 : ℝ) - (c.r2 : ℝ))]
  have h1m2g_nn : 0 ≤ 1 - 2 * (1 / ((n : ℝ) + 1)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hbud_H : ∀ k ∈ Hstar, (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun k hkH => by
    have hqh : q k * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k ≤ 2 :=
      (mul_le_mul_of_nonneg_left (hlev_H_le1 k hkH) (hq k).le).trans (by linarith [speedWeightQuartic_le_qMax (hu k).2])
    have hsq : ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k)) ^ 2 ≤
        (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (shiftedLeverage_nonneg q hq V vR Hstar (c.lam : ℝ) k))]
      have h8R : 8 * (c.r1 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr1_bud; push_cast at h; exact h
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r1 : ℝ))]
    have hnn : 0 ≤ (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k) :=
      mul_nonneg (by exact_mod_cast hr1_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  have hbud_off : ∀ i ∉ Hstar, (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) i) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun i hiH => by
    have hqh : q i * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) i ≤ 2 * hOffSingleR :=
      (mul_le_mul_of_nonneg_left (hlev_off_le i hiH) (hq i).le).trans
        (mul_le_mul_of_nonneg_right (speedWeightQuartic_le_qMax (hu i).2) (by linarith))
    have hsq : ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) i)) ^ 2 ≤
        (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V vR Hstar (c.lam : ℝ) i))]
      have h8R : 8 * (c.r2 : ℝ) ^ 2 * hOffSingleR ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr2_bud
        rw [← hhOff_cast]; push_cast at h; exact h
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r2 : ℝ))]
    have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) i) :=
      mul_nonneg (by exact_mod_cast hr2_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) i) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  -- Early exit if any rank-1 class `C ⊆ Hstar` (`|C| ≥ 2`) already violates T3w at `R_t3w`!
  set R_t3w : ℝ := (c.r2 : ℝ) * Real.sqrt hOffSingleR
  by_cases hbad_rk1 : ∃ C : Finset (Fin n),
      Disjoint S C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic (u k) ≤ qC) →
        ¬ (Real.sqrt qC * R_t3w ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))
  · exact hbad_rk1
  push Not at hbad_rk1
  -- Define `mTerm`
  let mTerm : Fin n → ℝ := fun k => 2 * (1 / ((n : ℝ) + 1)) +
    2 * (if k ∈ Hstar then (c.r1 : ℝ) else (c.r2 : ℝ)) *
      Real.sqrt (q k * shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k)
  have hmTerm_nn : ∀ k, 0 ≤ mTerm k := fun k => by
    dsimp [mTerm]; have : 0 ≤ (if k ∈ Hstar then (c.r1 : ℝ) else (c.r2 : ℝ)) := by
      split_ifs <;> exact_mod_cast ‹_›
    positivity
  have hwHstar_le : ∑ i ∈ Hstar, rppWQuartic (u i) ≤
      ((if caseA then min c.wHi (min ((kH : ℚ) / 2) W_hi) else min c.wHi (min ((kH : ℚ) / 2) (W_hi - 1 / 2)) : ℚ) : ℝ) := by
    have hhalf : ∑ i ∈ Hstar, rppWQuartic (u i) ≤ ((kH : ℚ) : ℝ) / 2 := by
      calc ∑ i ∈ Hstar, rppWQuartic (u i)
          ≤ ∑ _i ∈ Hstar, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = ((kH : ℚ) : ℝ) / 2 := by simp [hH_card, div_eq_mul_inv]
    cases hca : caseA with
    | true =>
      simp only [ite_true, Rat.cast_min]
      exact le_min hWH_hi (le_min (by push_cast; exact hhalf)
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Hstar) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi))
    | false =>
      simp only [Bool.false_eq_true, ite_false, Rat.cast_min]
      refine le_min hWH_hi (le_min (by push_cast; exact hhalf) ?_)
      have hk0_notH : k₀ ∉ Hstar := hcaseB hca
      have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
      rw [hk₀, rppWQuartic_one] at h1
      have hsub : Hstar ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => hk0_notH (h ▸ hi), Finset.mem_univ i⟩
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
      unfold totalWQuartic at hW_hi; push_cast; linarith
  -- (A) `∑_{Hstar} mTerm ≤ 3`
  have hHstar_le3 : ∑ k ∈ Hstar, mTerm k ≤ 3 := by
    have hsum_eq : ∑ k ∈ Hstar, mTerm k = ∑ k ∈ Hstar, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Hstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by dsimp [mTerm]; simp only [hk, ite_true, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hlev_H : ∑ k ∈ Hstar, shiftedLeverage q hq V u Hstar (c.lam : ℝ) k ≤
        ((2 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi) : ℚ) : ℝ) := by
      have h1 := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hH_ne (c.lam : ℝ)
      rw [hH_rk, hWH_eq, hW_tot] at h1
      have hdiv : (c.wLo : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ Hstar, rppWQuartic (u i)) / totalWQuartic u :=
        (div_le_div_of_nonneg_left (by exact_mod_cast hwLo_nn) hW_pos hW_hi).trans
          (div_le_div_of_nonneg_right hWH_lo hW_pos.le)
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (∑ i ∈ Hstar, rppWQuartic (u i)) / totalWQuartic u ≤ 1 - (c.wLo : ℝ) / (W_hi : ℝ)) (sq_nonneg (1 - (c.lam : ℝ)))
      push_cast; linarith
    have h2g' : 2 * (Hstar.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 3 := by rw [hH_card]; exact h2kHg
    have hchkH' : checkTangEdgeQ caseA Hstar.card c.r1
        (if caseA then min c.wHi (min ((kH : ℚ) / 2) W_hi) else min c.wHi (min ((kH : ℚ) / 2) (W_hi - 1 / 2)))
        (2 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi))
        ((3 - 2 * (Hstar.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by rw [hH_card]; exact hchkH
    simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ hcaseA hr1_nn hhHUp_nn h2g' hwHstar_le
      (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_H hchkH'
  -- (B) Rank-2 subsets `G ⊆ Hstar`: `∑_G mTerm ≤ 2`
  have hsub2_le2 : ∀ G : Finset (Fin n), G ⊆ Hstar → matroidRank V G = 2 → ∑ k ∈ G, mTerm k ≤ 2 := by
    intro G hGH hG_rk
    have hG_ge2 : 2 ≤ G.card := by have := matroidRank_le_card V G; omega
    have hG_lt_kH : G.card < kH := by
      by_contra hge; push Not at hge
      have heq : G = Hstar := Finset.eq_of_subset_of_card_le hGH (by omega)
      rw [heq, hH_rk] at hG_rk; omega
    have hG_lt_s2 : G.card < skip2 := hno_big2 G (hGH.trans hHF) hG_rk
    have hG_le_nj : G.card ≤ n - j := by
      have hlt := card_le_of_subset_core_rank_lt V hV_dim (hGH.trans hHF) (by rw [hG_rk, hrk_F]; omega)
      omega
    have hG_le_lim : G.card ≤ min (kH - 1) (min (skip2 - 1) (n - j)) := by omega
    have hpair := hall_k2sub (G.card - 2) (by omega)
    have hadd2 : G.card - 2 + 2 = G.card := by omega
    rw [hadd2] at hpair
    have hsum_eq : ∑ k ∈ G, mTerm k = ∑ k ∈ G, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Hstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by dsimp [mTerm]; simp only [hGH hk, ite_true, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hlev_G : ∑ k ∈ G, shiftedLeverage q hq V u Hstar (c.lam : ℝ) k ≤ ((2 : ℚ) : ℝ) := by
      have h := sum_shiftedLeverage_sub_subset_le_rank hq V (fun k => (hu k).1) huV hGH hlam01.1 hlam01.2
      rw [hG_rk] at h; simpa using h
    have hwG_le : ∑ i ∈ G, rppWQuartic (u i) ≤
        ((min ((G.card : ℚ) / 2) (if caseA then min c.wHi (min ((kH : ℚ) / 2) W_hi) else min c.wHi (min ((kH : ℚ) / 2) (W_hi - 1 / 2))) : ℚ) : ℝ) := by
      rw [Rat.cast_min]
      refine le_min ?_ ((Finset.sum_le_sum_of_subset_of_nonneg hGH fun i _ _ => rppWQuartic_nonneg (u i)).trans hwHstar_le)
      have h1 : ∑ i ∈ G, rppWQuartic (u i) ≤ (G.card : ℝ) / 2 := by
        calc ∑ i ∈ G, rppWQuartic (u i)
            ≤ ∑ _i ∈ G, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = (G.card : ℝ) / 2 := by simp [div_eq_mul_inv]
      push_cast; exact h1
    have h2g_G : 2 * (G.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by
      have hk_le : (G.card : ℚ) ≤ ((min (kH - 1) (min (skip2 - 1) (n - j)) : ℕ) : ℚ) := by exact_mod_cast hG_le_lim
      have hg0 : (0 : ℚ) ≤ 1 / ((n : ℚ) + 1) := by positivity
      nlinarith
    by_cases hk0G : k₀ ∈ G
    · have hca_true : caseA = true := by
        cases hca : caseA with
        | true => rfl
        | false => exact False.elim (hcaseB hca (hGH hk0G))
      have hchk1 := hpair.1; rw [hca_true] at hchk1 hwG_le
      simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0G) hr1_nn (by norm_num) h2g_G
        hwG_le (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_G hchk1
    · simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr1_nn (by norm_num) h2g_G
        hwG_le (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_G hpair.2
  -- (C) Rank-1 subsets `C ⊆ Hstar`: `∑_C mTerm ≤ m1Drop` via `sharp_rk1_inter_drop_sound`!
  have hsub1_le_m1 : ∀ C : Finset (Fin n), C ⊆ Hstar → C.Nonempty → matroidRank V C = 1 →
      ∑ k ∈ C, mTerm k ≤ (m1Drop : ℝ) := by
    intro C hCH hC_ne hC_rk
    have hsum_eq : ∑ k ∈ C, mTerm k = ∑ k ∈ C, (2 * (1 / ((n : ℝ) + 1)) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Hstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by dsimp [mTerm]; simp only [hCH hk, ite_true, hlev_scale k]; rfl
    rw [hsum_eq]
    have hrT3w_pos : 0 < c.r2 ^ 2 * hOffSingleQ := by
      unfold checkSharpRk1DropQ at hm1_chk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm1_chk
      exact hm1_chk.1.2.1
    have hR_pos : 0 < R_t3w := by
      have hposR : (0 : ℝ) < ((c.r2 ^ 2 * hOffSingleQ : ℚ) : ℝ) := by exact_mod_cast hrT3w_pos
      rw [Rat.cast_mul, Rat.cast_pow, hhOff_cast] at hposR
      have hr2_pos : 0 < (c.r2 : ℝ) := by
        have : (c.r2 : ℝ) ^ 2 > 0 := by nlinarith [hhOff_ge1]
        have hr2nn : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
        nlinarith
      exact mul_pos hr2_pos (Real.sqrt_pos.mpr (by linarith))
    have hR_sq : ((c.r2 ^ 2 * hOffSingleQ : ℚ) : ℝ) ≤ R_t3w ^ 2 := by
      dsimp only [R_t3w]
      rw [mul_pow, Real.sq_sqrt (by linarith), Rat.cast_mul, Rat.cast_pow, hhOff_cast]
    have hC_le_kH : C.card ≤ kH := hH_card ▸ Finset.card_le_card hCH
    rcases sharp_rk1_inter_drop_sound hu V huV hCH hC_ne hC_rk hC_le_kH hlam01.1 hlam01.2
        hR_pos hR_sq hm1_chk with ⟨hC2, hviol⟩ | hle
    · exfalso
      have hC_le_nj : C.card ≤ n - j := by
        have hlt := card_le_of_subset_core_rank_lt V hV_dim (hCH.trans hHF) (by rw [hC_rk, hrk_F]; omega)
        omega
      have hdisjC : Disjoint S C := (disjoint_compl_right : Disjoint S Sᶜ).mono_right (hCH.trans hHF)
      obtain ⟨qC, hqC, hle_t3w⟩ := hbad_rk1 C hdisjC hC2 hC_le_nj hC_rk
      exact hviol qC hqC hle_t3w
    · exact hle
  -- (D) Helper for disjoint `A ⊆ F \ Hstar`
  have hwOff_le : ∀ A : Finset (Fin n), Disjoint A Hstar →
      ∑ i ∈ A, rppWQuartic (u i) ≤
        ((min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo)) : ℚ) : ℝ) := by
    intro A hdisj
    rw [Rat.cast_min]; refine le_min ?_ ?_
    · have hcast : (((A.card : ℚ) / 2 : ℚ) : ℝ) = (A.card : ℝ) / 2 := by push_cast; rfl
      rw [hcast]
      calc ∑ i ∈ A, rppWQuartic (u i)
          ≤ ∑ _i ∈ A, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (A.card : ℝ) / 2 := by simp [div_eq_mul_inv]
    · have hsum_union : ∑ i ∈ A, rppWQuartic (u i) + ∑ i ∈ Hstar, rppWQuartic (u i) ≤ (W_hi : ℝ) := by
        rw [← Finset.sum_union hdisj]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
      cases hca : caseA with
      | true =>
        simp only [ite_true, Rat.cast_max]
        refine le_max_of_le_right ?_
        have hwk0 : (1 / 2 : ℝ) ≤ ∑ i ∈ Hstar, rppWQuartic (u i) := by
          have := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) (hcaseA hca)
          simpa [hk₀, rppWQuartic_one] using this
        have hmaxH : max (1 / 2 : ℝ) (c.wLo : ℝ) ≤ ∑ i ∈ Hstar, rppWQuartic (u i) := max_le hwk0 hWH_lo
        push_cast; linarith
      | false =>
        simp only [Bool.false_eq_true, ite_false, Rat.cast_max]
        refine le_max_of_le_right ?_; push_cast; linarith
  have hdisj_sum_le : ∀ (A : Finset (Fin n)) (rho : ℕ) (rhs : ℚ),
      Disjoint A Hstar → matroidRank V A ≤ rho →
      (2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ rhs) →
      let wA := min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo))
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      (checkTangEdgeQ (!caseA) A.card c.r2 wA hA ((rhs - 2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true ∧
       checkTangEdgeQ false A.card c.r2 wA hA ((rhs - 2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true) →
      ∑ k ∈ A, mTerm k ≤ (rhs : ℝ) := by
    intro A rho rhs hdisj hrkA h2g wA hA hpair
    have hsum_eq : ∑ k ∈ A, mTerm k = ∑ k ∈ A, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r2 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Hstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by
        have hkH : k ∉ Hstar := Finset.disjoint_left.mp hdisj hk
        dsimp [mTerm]; simp only [hkH, ite_false, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hWA_eq : subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := by
      unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
    have hwA_le : ∑ i ∈ A, rppWQuartic (u i) ≤ (wA : ℝ) := hwOff_le A hdisj
    have hhA_nn : (0 : ℚ) ≤ hA := by
      dsimp only [hA]; by_cases hlam0 : c.lam = 0
      · simp [hlam0]
      · simp only [hlam0, ite_false]
        have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
        have hwA_nn : (0 : ℚ) ≤ wA := by
          dsimp only [wA]
          refine le_min (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
          cases caseA <;> exact le_max_left 0 _
        exact add_nonneg (Nat.cast_nonneg rho) (div_nonneg (mul_nonneg (sq_nonneg _) hwA_nn) hwpos.le)
    have hlev_A : ∑ k ∈ A, shiftedLeverage q hq V u Hstar (c.lam : ℝ) k ≤ (hA : ℝ) := by
      have h1 := sum_shiftedLeverage_disjoint_le hq V (fun k => (hu k).1) huV
        (G := Hstar) (H := A) (lam := (c.lam : ℝ)) (Or.inr hH_ne) hdisj
      rw [hWA_eq, hWH_eq] at h1
      dsimp only [hA]
      have hsub0 : 0 ≤ ((1 - (c.lam : ℝ)) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / wNormSq q u := by
        have : 0 ≤ ∑ i ∈ A, rppWQuartic (u i) := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
        have : 0 ≤ wNormSq q u := by rw [hW_tot]; exact hW_pos.le
        positivity
      have hrk_cast : (matroidRank V A : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrkA
      by_cases hlam0 : c.lam = 0
      · simp only [hlam0, ite_true, Rat.cast_zero] at h1 ⊢
        have hzero : ((0 : ℝ) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / ∑ i ∈ Hstar, rppWQuartic (u i) = 0 := by ring
        have hsub0' : 0 ≤ ((1 - (0 : ℝ)) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / wNormSq q u := by
          simpa [hlam0] using hsub0
        push_cast; linarith
      · simp only [hlam0, ite_false]
        have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
        have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
        have hdiv : (∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Hstar, rppWQuartic (u i)) ≤ (wA : ℝ) / (c.wLo : ℝ) :=
          (div_le_div_of_nonneg_right hwA_le (hwLo_posR.le.trans hWH_lo)).trans
            (div_le_div_of_nonneg_left ((Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)).trans hwA_le) hwLo_posR hWH_lo)
        have hmul : (c.lam : ℝ) ^ 2 * ((∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Hstar, rppWQuartic (u i))) ≤
            (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
        have hrew : ((c.lam : ℝ) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / ∑ i ∈ Hstar, rppWQuartic (u i) =
            (c.lam : ℝ) ^ 2 * ((∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Hstar, rppWQuartic (u i))) := by ring
        have hrew2 : (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (wA : ℝ) / (c.wLo : ℝ) := by ring
        push_cast; linarith
    by_cases hk0A : k₀ ∈ A
    · have hca_false : caseA = false := by
        cases hca : caseA with
        | false => rfl
        | true => exact False.elim (Finset.disjoint_left.mp hdisj hk0A (hcaseA hca))
      have hchk1 := hpair.1; rw [hca_false] at hchk1
      exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0A) hr2_nn hhA_nn h2g hwA_le
        (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_A hchk1
    · exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr2_nn hhA_nn h2g hwA_le
        (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_A hpair.2
  -- (E) Supersets `H ⊇ Hstar`
  have hflat_sup_le : ∀ H : Finset (Fin n), H ⊆ F → Hstar ⊆ H → ∑ k ∈ H, mTerm k ≤ (matroidRank V H : ℝ) := by
    intro H hH2F hHH
    have hrk_ge3 : 3 ≤ matroidRank V H := hH_rk ▸ matroidRank_mono V hHH
    have hrk_le : matroidRank V H ≤ j - s + 1 := hrk_F ▸ matroidRank_mono V hH2F
    by_cases hHEq : H = Hstar
    · rw [hHEq, hH_rk]; push_cast; exact hHstar_le3
    · by_cases hrk3 : matroidRank V H = 3
      · exfalso
        have hsub_ne : ¬ H ⊆ Hstar := fun h => hHEq (Finset.Subset.antisymm h hHH)
        rcases Finset.not_subset.mp hsub_ne with ⟨x, hxH, hxnotH⟩
        have h1 : 3 ≤ matroidRank V (insert x Hstar) := hH_rk ▸ matroidRank_mono V (Finset.subset_insert x Hstar)
        have h2 : matroidRank V (insert x Hstar) ≤ matroidRank V H := matroidRank_mono V (Finset.insert_subset hxH hHH)
        exact hxnotH (hH_flat x (hH2F hxH) (by omega))
      · set rho := matroidRank V H
        have hrho4 : 4 ≤ rho := by omega
        set A := H \ Hstar
        have hdisjA : Disjoint A Hstar := Finset.sdiff_disjoint
        have hA_ne : A.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact hHEq (Finset.Subset.antisymm hemp hHH)
        have hA_card_pos : 1 ≤ A.card := hA_ne.card_pos
        have hA_card_le : A.card ≤ if rho ≤ j - s then n + rho - j - 2 - kH else n - s - kH := by
          have hcard_eq : A.card + kH = H.card := by
            have hcs := Finset.card_sdiff_add_card_eq_card hHH
            change A.card + Hstar.card = H.card at hcs; omega
          split_ifs with hlt
          · have hH_le := card_le_of_subset_core_rank_lt V hV_dim hH2F (by change rho < matroidRank V F; omega)
            omega
          · have hH_le : H.card ≤ n - s := hF_card ▸ Finset.card_le_card hH2F
            omega
        have hadd4 : rho - 4 + 4 = rho := by omega
        have hsup0 := hall_sup (rho - 4) (by omega)
        rw [hadd4] at hsup0
        have hsup := hsup0 (A.card - 1) (by omega)
        have hadd1 : A.card - 1 + 1 = A.card := by omega
        rw [hadd1] at hsup
        rcases hsup with ⟨⟨h2kHg_s, hchk_t⟩, hchk_f⟩ | ⟨⟨h2kAg, hchk_a1⟩, hchk_a2⟩
        · have hcard_H : kH + A.card = H.card := by
            have hcs := Finset.card_sdiff_add_card_eq_card hHH
            change A.card + Hstar.card = H.card at hcs; omega
          have hsum_le_r2 : ∑ k ∈ H, mTerm k ≤ ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
              2 * (c.r2 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Hstar (c.lam : ℝ) k)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            dsimp [mTerm]; rw [hlev_scale k]; push_cast
            by_cases hkH : k ∈ Hstar
            · simp only [hkH, ite_true]
              have hsq_nn : 0 ≤ Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Hstar (c.lam : ℝ) k) :=
                Real.sqrt_nonneg _
              nlinarith
            · simp only [hkH, ite_false]; exact le_rfl
          set wA : ℚ := min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo))
          set tl : ℚ := if c.lam = 0 then 0 else c.lam ^ 2 * wA / c.wLo
          set hHTrue : ℚ := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) + tl
          set hHFalse : ℚ := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) + tl
          have hwA_le : ∑ i ∈ A, rppWQuartic (u i) ≤ (wA : ℝ) := hwOff_le A hdisjA
          have htl_nn : (0 : ℚ) ≤ tl := by
            dsimp only [tl]; by_cases hlam0 : c.lam = 0
            · simp [hlam0]
            · simp only [hlam0, ite_false]
              have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
              have hwA_nn : (0 : ℚ) ≤ wA := by
                dsimp only [wA]
                refine le_min (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
                cases caseA <;> exact le_max_left 0 _
              exact div_nonneg (mul_nonneg (sq_nonneg _) hwA_nn) hwpos.le
          have hrho1Q : (1 : ℚ) ≤ (rho : ℚ) := by exact_mod_cast (by omega : 1 ≤ rho)
          have hhHTrue_nn : (0 : ℚ) ≤ hHTrue := by
            dsimp only [hHTrue]
            have h1 : (0 : ℚ) ≤ (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) :=
              mul_nonneg (sq_nonneg _) (le_max_left 0 _)
            linarith
          have hhHFalse_nn : (0 : ℚ) ≤ hHFalse := by
            dsimp only [hHFalse]
            have h1 : (0 : ℚ) ≤ (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) :=
              mul_nonneg (sq_nonneg _) (le_max_left 0 _)
            linarith
          have hWH2_eq : subsetWeight q u H = ∑ i ∈ H, rppWQuartic (u i) := by
            unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
          have hWA_eq : subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := by
            unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
          have htl_le : (c.lam : ℝ) ^ 2 * (subsetWeight q u A / subsetWeight q u Hstar) ≤ (tl : ℝ) := by
            dsimp only [tl]
            by_cases hlam0 : c.lam = 0
            · simp [hlam0]
            · simp only [hlam0, ite_false]
              have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
              have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
              rw [hWA_eq, hWH_eq]
              have hdiv : (∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Hstar, rppWQuartic (u i)) ≤ (wA : ℝ) / (c.wLo : ℝ) :=
                (div_le_div_of_nonneg_right hwA_le (hwLo_posR.le.trans hWH_lo)).trans
                  (div_le_div_of_nonneg_left ((Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)).trans hwA_le) hwLo_posR hWH_lo)
              have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg (c.lam : ℝ))
              push_cast; linarith [show (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (wA : ℝ) / (c.wLo : ℝ) by ring]
          have hWH_ge_wLo : (c.wLo : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) :=
            hWH_lo.trans (Finset.sum_le_sum_of_subset_of_nonneg hHH fun i _ _ => rppWQuartic_nonneg (u i))
          have hWH_le_add : ∑ i ∈ H, rppWQuartic (u i) ≤ (c.wHi : ℝ) + (A.card : ℝ) / 2 := by
            have hunion : A ∪ Hstar = H := Finset.sdiff_union_of_subset hHH
            rw [← hunion, Finset.sum_union hdisjA]
            have hA_half : ∑ i ∈ A, rppWQuartic (u i) ≤ (A.card : ℝ) / 2 := by
              calc ∑ i ∈ A, rppWQuartic (u i)
                  ≤ ∑ _i ∈ A, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
                _ = (A.card : ℝ) / 2 := by simp [div_eq_mul_inv]
            linarith
          have hWH_half : ∑ i ∈ H, rppWQuartic (u i) ≤ (H.card : ℝ) / 2 := by
            calc ∑ i ∈ H, rppWQuartic (u i)
                ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
              _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          have hsup_base := sum_shiftedLeverage_superset_le hq V (fun k => (hu k).1) huV hH_ne hHH (c.lam : ℝ)
          change ∑ k ∈ H, shiftedLeverage q hq V u Hstar (c.lam : ℝ) k ≤
            ((rho : ℝ) - 1) + (1 - (c.lam : ℝ)) ^ 2 * (1 - subsetWeight q u H / wNormSq q u) +
              (c.lam : ℝ) ^ 2 * (subsetWeight q u A / subsetWeight q u Hstar) at hsup_base
          rw [hWH2_eq, hW_tot] at hsup_base
          rw [hcard_H] at h2kHg_s hchk_t hchk_f
          by_cases hk0H : k₀ ∈ H
          · have hWH_ge_max : ((max (1 / 2) c.wLo : ℚ) : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) := by
              rw [Rat.cast_max]; refine max_le ?_ hWH_ge_wLo
              have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0H
              rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
            have hdiv : ((max (1 / 2) c.wLo : ℚ) : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u := by
              have hmax_nn : (0 : ℝ) ≤ ((max (1 / 2) c.wLo : ℚ) : ℝ) := by
                rw [Rat.cast_max]; exact le_max_of_le_left (by norm_num)
              exact (div_le_div_of_nonneg_left hmax_nn hW_pos hW_hi).trans
                (div_le_div_of_nonneg_right hWH_ge_max hW_pos.le)
            have hlev_H : ∑ k ∈ H, shiftedLeverage q hq V u Hstar (c.lam : ℝ) k ≤ (hHTrue : ℝ) := by
              dsimp only [hHTrue]
              have h1m : 1 - (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u ≤
                  ((max 0 (1 - max (1 / 2) c.wLo / W_hi) : ℚ) : ℝ) := by
                rw [Rat.cast_max]; refine le_max_of_le_right ?_
                rw [Rat.cast_sub, Rat.cast_one, Rat.cast_div]; linarith
              have hmul := mul_le_mul_of_nonneg_left h1m (sq_nonneg (1 - (c.lam : ℝ)))
              push_cast at hmul ⊢; linarith
            have hwH_le : ∑ i ∈ H, rppWQuartic (u i) ≤
                ((min ((H.card : ℚ) / 2) (min (c.wHi + (A.card : ℚ) / 2) W_hi) : ℚ) : ℝ) := by
              rw [Rat.cast_min, Rat.cast_min]
              exact le_min (by push_cast; exact hWH_half)
                (le_min (by push_cast; exact hWH_le_add)
                  ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi))
            have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr2_nn hhHTrue_nn h2kHg_s hwH_le
              (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_H hchk_t
            exact hsum_le_r2.trans (by simpa using hres)
          · have hca_f : caseA = false := by
              cases hca : caseA with
              | false => rfl
              | true => exact False.elim (hk0H (hHH (hcaseA hca)))
            simp only [hca_f, Bool.false_eq_true, false_or] at hchk_f
            have hdiv : (c.wLo : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u :=
              (div_le_div_of_nonneg_left (by exact_mod_cast hwLo_nn) hW_pos hW_hi).trans
                (div_le_div_of_nonneg_right hWH_ge_wLo hW_pos.le)
            have hlev_H : ∑ k ∈ H, shiftedLeverage q hq V u Hstar (c.lam : ℝ) k ≤ (hHFalse : ℝ) := by
              dsimp only [hHFalse]
              have h1m : 1 - (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u ≤
                  ((max 0 (1 - c.wLo / W_hi) : ℚ) : ℝ) := by
                rw [Rat.cast_max]; refine le_max_of_le_right ?_
                rw [Rat.cast_sub, Rat.cast_one, Rat.cast_div]; linarith
              have hmul := mul_le_mul_of_nonneg_left h1m (sq_nonneg (1 - (c.lam : ℝ)))
              push_cast at hmul ⊢; linarith
            have hwH_le : ∑ i ∈ H, rppWQuartic (u i) ≤
                ((min ((H.card : ℚ) / 2) (min (c.wHi + (A.card : ℚ) / 2) (W_hi - 1 / 2)) : ℚ) : ℝ) := by
              rw [Rat.cast_min, Rat.cast_min]
              refine le_min (by push_cast; exact hWH_half) (le_min (by push_cast; exact hWH_le_add) ?_)
              have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
              rw [hk₀, rppWQuartic_one] at h1
              have hsub : H ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => hk0H (h ▸ hi), Finset.mem_univ i⟩
              have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
              unfold totalWQuartic at hW_hi; push_cast; linarith
            have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr2_nn hhHFalse_nn h2kHg_s hwH_le
              (fun i _ => shiftedLeverage_nonneg q hq V u Hstar (c.lam : ℝ) i) hlev_H hchk_f
            exact hsum_le_r2.trans (by simpa using hres)
        · have hA_le := hdisj_sum_le A rho ((rho : ℚ) - 3) hdisjA (matroidRank_mono V Finset.sdiff_subset)
            h2kAg ⟨hchk_a1, hchk_a2⟩
          have hunion : A ∪ Hstar = H := Finset.sdiff_union_of_subset hHH
          rw [← hunion, Finset.sum_union hdisjA]
          push_cast at hA_le; linarith
  -- (F) Invoke public `rpp_closure_of_aniso_shift_qC`!
  refine rpp_closure_of_aniso_shift_qC (by omega : 1 ≤ j) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
    hHF hlam01.1 hlam01.2 (Or.inr hH_ne)
    (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := R_t3w)
    (by exact_mod_cast hr1_nn) (by exact_mod_cast hr2_nn)
    (fun k _ => by
      by_cases hkH : k ∈ Hstar
      · simp only [hkH, ite_true]
        have h1 : Real.sqrt (shiftedLeverage q hq V vR Hstar (c.lam : ℝ) k) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hlev_H_le1 k hkH)
        have h2 : (1 : ℝ) ≤ Real.sqrt hOffSingleR := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hhOff_ge1
        exact (mul_le_of_le_one_right (by exact_mod_cast hr1_nn) h1).trans
          (hr1_le_r2.trans (le_mul_of_one_le_right (by exact_mod_cast hr2_nn) h2))
      · simp only [hkH, ite_false]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlev_off_le k hkH)) (by exact_mod_cast hr2_nn))
    hround
    (fun i hiS => hbud_off i (fun h => (Finset.mem_compl.mp (hHF h)) hiS))
    hbud_H
    (fun k hk => hbud_off k (Finset.mem_sdiff.mp hk).2)
    ?_
  -- Verify `∑_{k ∈ H} mTerm k ≤ rk(H)` for every `H ⊆ F` with `2 ≤ matroidRank V H`!
  intro H hH2F hH2
  let Hcl := flatClosureIn V F H
  have hH_sub_cl : H ⊆ Hcl := subset_flatClosureIn V hH2F
  have hHcl_sub_F : Hcl ⊆ F := Finset.filter_subset _ _
  have hHcl_rk : matroidRank V Hcl = matroidRank V H := matroidRank_flatClosureIn V hH2F
  have hHcl_flat : ∀ x ∈ F, matroidRank V (insert x Hcl) = matroidRank V Hcl → x ∈ Hcl := fun x hxF hxeq => by
    refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
    have h1 : matroidRank V H ≤ matroidRank V (insert x H) := matroidRank_mono V (Finset.subset_insert x H)
    have h2 : matroidRank V (insert x H) ≤ matroidRank V (insert x Hcl) := matroidRank_mono V (Finset.insert_subset_insert x hH_sub_cl)
    omega
  have hsum_le : ∑ k ∈ H, mTerm k ≤ ∑ k ∈ Hcl, mTerm k :=
    Finset.sum_le_sum_of_subset_of_nonneg hH_sub_cl fun k _ _ => hmTerm_nn k
  refine hsum_le.trans (hHcl_rk ▸ ?_)
  by_cases hHH : Hstar ⊆ Hcl
  · exact hflat_sup_le Hcl hHcl_sub_F hHH
  · -- Non-superset flat `Hcl`: `rk(Hcl) ≤ j - s`!
    have hrk_le : matroidRank V Hcl ≤ j - s := by
      by_contra hgt; push Not at hgt
      have hrk_eq : matroidRank V Hcl = j - s + 1 := by have := hrk_F ▸ matroidRank_mono V hHcl_sub_F; omega
      apply hHH; intro x hxH
      have h1 : matroidRank V (insert x Hcl) ≤ j - s + 1 := hrk_F ▸ matroidRank_mono V (Finset.insert_subset (hHF hxH) hHcl_sub_F)
      have h2 : j - s + 1 ≤ matroidRank V (insert x Hcl) := hrk_eq ▸ matroidRank_mono V (Finset.subset_insert x Hcl)
      exact hHcl_flat x (hHF hxH) (by omega)
    set rho := matroidRank V Hcl
    have hrho2 : 2 ≤ rho := hHcl_rk ▸ hH2
    have hns_row := hall_nonsup (rho - 2) (by omega)
    have hadd2 : rho - 2 + 2 = rho := by omega
    rw [hadd2] at hns_row
    have hsubmod := non_superset_rank3_flat_card_submodular V hV_dim hvR_pos hvV hHF hHcl_sub_F hH_rk (by omega : kH ≤ Hstar.card) rfl
    by_cases hdisj : Disjoint Hcl Hstar
    · -- Case 1: `Hcl ∩ Hstar = ∅`
      have hHcl_ne : Hcl.Nonempty := Finset.card_pos.mp (by have := matroidRank_le_card V Hcl; omega)
      have hcard_base : Hcl.card ≤ maxNonSupCardRank3 n j s kH rho := by
        unfold maxNonSupCardRank3
        split_ifs with hle
        · have h1 := hsubmod.1 (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp) (by change rho + S.card + 3 ≤ j; omega)
          omega
        · have h1 : Hcl.card + Hstar.card = (Hcl ∪ Hstar).card := (Finset.card_union_of_disjoint hdisj).symm
          have h2 : (Hcl ∪ Hstar).card ≤ n - s := hF_card ▸ Finset.card_le_card (Finset.union_subset hHcl_sub_F hHF)
          omega
      have hcard_cap : Hcl.card ≤
          (if rho = 2 then min (skip2 - 1) (maxNonSupCardRank3 n j s kH rho)
           else if rho = 3 ∧ useMaxCard = true then min kH (maxNonSupCardRank3 n j s kH rho)
           else maxNonSupCardRank3 n j s kH rho) := by
        by_cases hr2 : rho = 2
        · simp only [hr2, ↓reduceIte]
          have hlt := hno_big2 Hcl hHcl_sub_F hr2
          rw [hr2] at hcard_base; omega
        · simp only [hr2, ↓reduceIte]
          by_cases h3m : rho = 3 ∧ useMaxCard = true
          · rw [ite_eq_left h3m]
            have hle := hmax3 h3m.2 Hcl hHcl_sub_F h3m.1
            omega
          · rw [ite_eq_right h3m]
            exact hcard_base
      have hns := hns_row.1.1 (Hcl.card - 1) (by have := hHcl_ne.card_pos; omega)
      have hadd1 : Hcl.card - 1 + 1 = Hcl.card := by have := hHcl_ne.card_pos; omega
      rw [hadd1] at hns
      exact hdisj_sum_le Hcl rho (rho : ℚ) hdisj le_rfl hns.1.1 ⟨hns.1.2, hns.2⟩
    · -- `(Hcl ∩ Hstar).Nonempty`: `rk(Hcl ∩ Hstar) ∈ {1, 2}` (cannot be 3 since `¬ Hstar ⊆ Hcl`!)
      have hmeet : (Hcl ∩ Hstar).Nonempty :=
        Finset.not_disjoint_iff.mp hdisj |> fun ⟨x, h1, h2⟩ => ⟨x, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
      have hmeet_rk_ge1 : 1 ≤ matroidRank V (Hcl ∩ Hstar) := one_le_matroidRank_of_pos_real hvR_pos hvV hmeet
      have hmeet_rk_le2 : matroidRank V (Hcl ∩ Hstar) ≤ 2 := by
        have hle3 : matroidRank V (Hcl ∩ Hstar) ≤ 3 := hH_rk ▸ matroidRank_mono V Finset.inter_subset_right
        by_contra hgt2
        have heq3 : matroidRank V (Hcl ∩ Hstar) = 3 := by omega
        apply hHH; intro x hxH
        have hsm := submodular_subspace_rank V (insert x (Hcl ∩ Hstar)) Hcl
        have h1 : matroidRank V (insert x (Hcl ∩ Hstar)) = 3 := by
          have ha : 3 ≤ matroidRank V (insert x (Hcl ∩ Hstar)) :=
            heq3 ▸ matroidRank_mono V (Finset.subset_insert x (Hcl ∩ Hstar))
          have hb : matroidRank V (insert x (Hcl ∩ Hstar)) ≤ 3 :=
            hH_rk ▸ matroidRank_mono V (Finset.insert_subset hxH Finset.inter_subset_right)
          omega
        have hunion : insert x (Hcl ∩ Hstar) ∪ Hcl = insert x Hcl := by ext y; simp
        have hinter : Hcl ∩ Hstar ⊆ insert x (Hcl ∩ Hstar) ∩ Hcl :=
          Finset.subset_inter (Finset.subset_insert x _) Finset.inter_subset_left
        have hge_int := heq3 ▸ matroidRank_mono V hinter
        have hge_ins := matroidRank_mono V (Finset.subset_insert x Hcl)
        rw [hunion, h1] at hsm
        exact hHcl_flat x (hHF hxH) (by omega)
      set A := Hcl \ Hstar
      have hsplit : ∑ k ∈ Hcl, mTerm k = ∑ k ∈ A, mTerm k + ∑ k ∈ Hcl ∩ Hstar, mTerm k := by
        have hunion : A ∪ (Hcl ∩ Hstar) = Hcl := Finset.sdiff_union_inter Hcl Hstar
        have hdisj_ai : Disjoint A (Hcl ∩ Hstar) := Finset.disjoint_sdiff_inter Hcl Hstar
        conv_lhs => rw [← hunion, Finset.sum_union hdisj_ai]
      by_cases hmeet1 : matroidRank V (Hcl ∩ Hstar) = 1
      · -- Case 2: `rk(Hcl ∩ Hstar) = 1`
        have hI_le : ∑ k ∈ Hcl ∩ Hstar, mTerm k ≤ (m1Drop : ℝ) :=
          hsub1_le_m1 (Hcl ∩ Hstar) Finset.inter_subset_right hmeet hmeet1
        by_cases hA_emp : A = ∅
        · rw [hsplit, hA_emp, Finset.sum_empty, zero_add]
          have hm1R : (m1Drop : ℝ) ≤ 1 := by exact_mod_cast hm1_le1
          have hrhoR : (2 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrho2
          linarith
        · have hA_ne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA_emp
          have hA_base : A.card ≤ maxNonSupSdiff1Rank3 n j s kH rho := by
            unfold maxNonSupSdiff1Rank3
            split_ifs with hle
            · have h1 := hsubmod.2.1 hmeet (by change rho + S.card + 2 ≤ j; omega)
              omega
            · have h1 := hsubmod.2.2.2; change A.card + kH ≤ n - S.card at h1; omega
          have hA_cap : A.card ≤
              (if rho = 2 then min (skip2 - 2) (maxNonSupSdiff1Rank3 n j s kH rho)
               else if rho = 3 ∧ useMaxCard = true then min (kH - 1) (maxNonSupSdiff1Rank3 n j s kH rho)
               else maxNonSupSdiff1Rank3 n j s kH rho) := by
            have hA_lt_Hcl : A.card + 1 ≤ Hcl.card := by
              have hc : A.card + (Hcl ∩ Hstar).card = Hcl.card := Finset.card_sdiff_add_card_inter Hcl Hstar
              have h1 := hmeet.card_pos; omega
            by_cases hr2 : rho = 2
            · simp only [hr2, ↓reduceIte]
              have hlt := hno_big2 Hcl hHcl_sub_F hr2
              rw [hr2] at hA_base; omega
            · simp only [hr2, ↓reduceIte]
              by_cases h3m : rho = 3 ∧ useMaxCard = true
              · rw [ite_eq_left h3m]
                have hle := hmax3 h3m.2 Hcl hHcl_sub_F h3m.1
                omega
              · rw [ite_eq_right h3m]
                exact hA_base
          have hns := hns_row.1.2 (A.card - 1) (by have := hA_ne.card_pos; omega)
          have hadd1 : A.card - 1 + 1 = A.card := by have := hA_ne.card_pos; omega
          rw [hadd1] at hns
          have hA_le := hdisj_sum_le A rho ((rho : ℚ) - m1Drop) Finset.sdiff_disjoint
            (matroidRank_mono V Finset.sdiff_subset) hns.1.1 ⟨hns.1.2, hns.2⟩
          rw [hsplit]; push_cast at hA_le; linarith
      · -- Case 3: `rk(Hcl ∩ Hstar) = 2` (so `rho ≥ 3` if `A.Nonempty`, else `Hcl ⊆ Hstar`!)
        have hmeet2 : matroidRank V (Hcl ∩ Hstar) = 2 := by omega
        have hI_le : ∑ k ∈ Hcl ∩ Hstar, mTerm k ≤ 2 :=
          hsub2_le2 (Hcl ∩ Hstar) Finset.inter_subset_right hmeet2
        by_cases hA_emp : A = ∅
        · rw [hsplit, hA_emp, Finset.sum_empty, zero_add]
          have hrhoR : (2 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrho2
          linarith
        · have hA_ne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA_emp
          have hrho3 : 3 ≤ rho := by
            by_contra hlt3
            have hr2 : rho = 2 := by omega
            rcases hA_ne with ⟨x, hxA⟩
            have hxHcl : x ∈ Hcl := (Finset.mem_sdiff.mp hxA).1
            have hxNotHs : x ∉ Hstar := (Finset.mem_sdiff.mp hxA).2
            -- Since `rk(Hcl) = 2 = rk(Hcl ∩ Hstar)` and `Hcl ∩ Hstar ⊆ Hstar` has rank 2, `Hcl ⊆ flatClosure(Hcl ∩ Hstar)`...
            -- Actually `Hcl` is a rank-2 flat, `Hcl ∩ Hstar` has rank 2, so `Hcl ∩ Hstar` spans `Hcl`!
            -- Wait: `x ∈ Hcl` has `rk(insert x (Hcl ∩ Hstar)) = 2`, so by submodularity with `Hstar`,
            -- `rk(insert x Hstar) = 3` -> `x ∈ Hstar`, contradiction!
            have hsm := submodular_subspace_rank V (insert x (Hcl ∩ Hstar)) Hstar
            have h1 : matroidRank V (insert x (Hcl ∩ Hstar)) = 2 := by
              have ha : 2 ≤ matroidRank V (insert x (Hcl ∩ Hstar)) :=
                hmeet2 ▸ matroidRank_mono V (Finset.subset_insert x _)
              have hb : matroidRank V (insert x (Hcl ∩ Hstar)) ≤ 2 :=
                hr2 ▸ matroidRank_mono V (Finset.insert_subset hxHcl Finset.inter_subset_left)
              omega
            have hunion : insert x (Hcl ∩ Hstar) ∪ Hstar = insert x Hstar := by ext y; simp
            have hinter : Hcl ∩ Hstar ⊆ insert x (Hcl ∩ Hstar) ∩ Hstar :=
              Finset.subset_inter (Finset.subset_insert x _) Finset.inter_subset_right
            have hge_int := hmeet2 ▸ matroidRank_mono V hinter
            have hge_ins := hH_rk ▸ matroidRank_mono V (Finset.subset_insert x Hstar)
            rw [hunion, h1, hH_rk] at hsm
            exact hxNotHs (hH_flat x (hHcl_sub_F hxHcl) (by omega))
          have hA_base : A.card ≤ maxNonSupSdiff2Rank3 n j s kH rho := by
            unfold maxNonSupSdiff2Rank3
            split_ifs with hle
            · have h1 := hsubmod.2.2.1 (by omega) (by change rho + S.card + 1 ≤ j; omega)
              omega
            · have h1 := hsubmod.2.2.2; change A.card + kH ≤ n - S.card at h1; omega
          have hA_cap : A.card ≤
              (if rho = 3 ∧ useMaxCard = true then min (kH - 2) (if rho ≤ 2 then 0 else maxNonSupSdiff2Rank3 n j s kH rho)
               else if rho ≤ 2 then 0 else maxNonSupSdiff2Rank3 n j s kH rho) := by
            have hnot2 : ¬ rho ≤ 2 := by omega
            simp only [hnot2, ↓reduceIte]
            have hA_lt2 : A.card + 2 ≤ Hcl.card := by
              have hc : A.card + (Hcl ∩ Hstar).card = Hcl.card := Finset.card_sdiff_add_card_inter Hcl Hstar
              have h2 : 2 ≤ (Hcl ∩ Hstar).card := by have := matroidRank_le_card V (Hcl ∩ Hstar); omega
              omega
            by_cases h3m : rho = 3 ∧ useMaxCard = true
            · rw [ite_eq_left h3m]
              have hle := hmax3 h3m.2 Hcl hHcl_sub_F h3m.1
              omega
            · rw [ite_eq_right h3m]
              exact hA_base
          have hns := hns_row.2 (A.card - 1) (by have := hA_ne.card_pos; omega)
          have hadd1 : A.card - 1 + 1 = A.card := by have := hA_ne.card_pos; omega
          rw [hadd1] at hns
          have hA_le := hdisj_sum_le A rho ((rho : ℚ) - 2) Finset.sdiff_disjoint
            (matroidRank_mono V Finset.sdiff_subset) hns.1.1 ⟨hns.1.2, hns.2⟩
          rw [hsplit]; push_cast at hA_le; linarith

/-- **Direct Soundness of `Rank3FlatShiftN3.checkRppN3Rank3CellQ` (`rpp_rank3_cell_sound`):**
Clean corollary of `rpp_rank3_cell_sharp_sound` at `m1Drop = 1`, `useMaxCard = false`. -/
theorem rpp_rank3_cell_sound {j s kH skip2 : ℕ} (hjs3 : 3 ≤ j - s) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = s)
    (hno_big2 : ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card < skip2)
    (Hstar : Finset (Fin n)) (hHF : Hstar ⊆ (coloopSet V)ᶜ)
    (hH_rk : matroidRank V Hstar = 3)
    (hH_flat : ∀ x ∈ (coloopSet V)ᶜ, matroidRank V (insert x Hstar) = 3 → x ∈ Hstar)
    (hH_card : Hstar.card = kH)
    {W_hi : ℚ} {prevFs : List ℚ} {caseA : Bool} {c : RppN2CellQ}
    (hcaseA : caseA = true → k₀ ∈ Hstar)
    (hcaseB : caseA = false → k₀ ∉ Hstar)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWH_lo : (c.wLo : ℝ) ≤ ∑ i ∈ Hstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWH_hi : ∑ i ∈ Hstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
      ((if c.lam = 1 then liftAniso2Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs
        else liftAniso3Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℚ) : ℝ))
    (hchk : checkRppN3Rank3CellQ n j s kH skip2 W_hi caseA c = true)
    (hm1 : checkSharpRk1DropQ n kH c.r1
      (c.r2 ^ 2 * (if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo)) 1 = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * ((c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ))) ≤
          1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  refine rpp_rank3_cell_sharp_sound hjs3 hjn hprev hv k₀ hmax z B_int V hV_intSpan hV_span_z
    hV_dim hvV hzV bStar hb_pos horth hgs ht_kz ht_hkz3 hS_eq hno_big2 Hstar hHF hH_rk hH_flat
    hH_card (m1Drop := 1) (useMaxCard := false) (fun h => by cases h) hcaseA hcaseB hW_hi
    hWH_lo hWH_hi hprevF hS_lt ?_
  unfold checkRppN3Rank3CellQ at hchk
  unfold checkRppN3Rank3CellSharpQ
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
  rcases hchk with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨⟨⟨⟨⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    by norm_num, le_rfl⟩, hm1⟩, h2⟩, h3⟩, h4⟩, h5⟩

end Rank3FlatCellSound

/-! ## §5  (W2-c) Sharpened Heavy Rank-2 Flat Checker (`checkRppN2CellSharpQ`) -/

section Rank2FlatCellSharpSound

variable {n : ℕ}

/-- **Sharpened Wave N3 Heavy Rank-2 Flat Cell Checker (`checkRppN2CellSharpQ`):**
Upgrades `QuarticN2Kernel.checkRppN2CellQ` with:
1. Rational `m1Drop : ℚ` certified by `checkSharpRk1DropQ` (breaks the `ns_r2_sd1` bottleneck by
   `-2.4` to `-2.9` nats alone!),
2. `s3Skip : ℕ` handoff to heavy rank-3 flats `H_*` (`|H| < s3Skip` for all rank-3 flats in `F`,
   combining with `W2-a`/`W2-b` to reach `-3.89` to `-4.94` nats on `reg[17..18]`!), and
3. `useMaxCard : Bool`: when `true` (`G_*` is chosen as a maximum-cardinality rank-2 flat in `F`),
   caps `rho = 2` non-superset sizes at `kG` (`maxDisj ≤ kG`, `maxSd1 ≤ kG - 1`). -/
def checkRppN2CellSharpQ (n j s kG s3Skip : ℕ) (W_hi m1Drop : ℚ)
    (caseA useMaxCard : Bool) (c : RppN2CellQ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let wGHi : ℚ := if caseA then min c.wHi (min ((kG : ℚ) / 2) W_hi)
                  else min c.wHi (min ((kG : ℚ) / 2) (W_hi - 1 / 2))
  let wOffHi : ℚ := if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo)
  let hOffSingle : ℚ := if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo
  let hGUp : ℚ := 1 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi)
  let rT3wSq : ℚ := c.r2 ^ 2 * hOffSingle
  decide (2 ≤ j - s ∧ j ≤ n - 2 ∧ 2 ≤ kG ∧ kG ≤ n - j ∧ 0 < W_hi ∧
    0 ≤ c.wLo ∧ c.wLo ≤ c.wHi ∧ 0 ≤ c.lam ∧ c.lam ≤ 1 ∧ (c.lam = 0 ∨ 0 < c.wLo) ∧
    0 ≤ c.r1 ∧ 0 ≤ c.r2 ∧ 0 < c.alphaSq ∧ c.alphaSq ≤ 1 ∧
    c.r1 ^ 2 ≤ c.alphaSq * c.r2 ^ 2 ∧
    8 * c.r2 ^ 2 * hOffSingle ≤ (1 - 2 * g) ^ 2 ∧
    8 * c.r1 ^ 2 ≤ (1 - 2 * g) ^ 2 ∧
    0 ≤ hGUp ∧ 2 * (kG : ℚ) * g ≤ 2 ∧
    0 ≤ m1Drop ∧ m1Drop ≤ 1) &&
  checkSharpRk1DropQ n kG c.r1 rT3wSq m1Drop &&
  -- 1. `H = G_*` (`rk = 2`) at small radius `r1`
  checkTangEdgeQ caseA kG c.r1 wGHi hGUp ((2 - 2 * (kG : ℚ) * g) ^ 2) &&
  -- 2. Supersets `H ⊇ G_*` (`rk = ρ ∈ [3, j - s + 1]`)
  (List.range (j - s - 1)).all (fun off =>
    let rho := off + 3
    let maxA0 := if rho ≤ j - s then n + rho - j - 2 - kG else n - s - kG
    let maxA := if rho = 3 && rho ≤ j - s then min (s3Skip - 1 - kG) maxA0 else maxA0
    (List.range maxA).all fun aOff =>
      let kA := aOff + 1
      let kTot := kG + kA
      let wA := min ((kA : ℚ) / 2) wOffHi
      let tl := if c.lam = 0 then (0 : ℚ) else c.lam ^ 2 * wA / c.wLo
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      let wHTrue := min ((kTot : ℚ) / 2) (min (c.wHi + (kA : ℚ) / 2) W_hi)
      let wHFalse := min ((kTot : ℚ) / 2) (min (c.wHi + (kA : ℚ) / 2) (W_hi - 1 / 2))
      let hHTrue := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) + tl
      let hHFalse := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) + tl
      let directOk :=
        decide (2 * (kTot : ℚ) * g ≤ (rho : ℚ)) &&
        checkTangEdgeQ true kTot c.r2 wHTrue hHTrue (((rho : ℚ) - 2 * (kTot : ℚ) * g) ^ 2) &&
        (caseA || checkTangEdgeQ false kTot c.r2 wHFalse hHFalse (((rho : ℚ) - 2 * (kTot : ℚ) * g) ^ 2))
      let splitOk :=
        decide (2 * (kA : ℚ) * g ≤ (rho : ℚ) - 2) &&
        checkTangEdgeQ (!caseA) kA c.r2 wA hA (((rho : ℚ) - 2 - 2 * (kA : ℚ) * g) ^ 2) &&
        checkTangEdgeQ false kA c.r2 wA hA (((rho : ℚ) - 2 - 2 * (kA : ℚ) * g) ^ 2)
      directOk || splitOk) &&
  -- 3. Non-supersets `H` (`¬ (G_* ⊆ H)`, `rk = ρ ∈ [2, j - s]`)
  (List.range (j - s - 1)).all (fun off =>
    let rho := off + 2
    let maxDisj0 := maxNonSupCardSubmod n j s kG rho
    let maxSd10 := maxNonSupSdiffCardSubmod n j s kG rho
    let maxDisj := if rho = 2 && useMaxCard then min kG maxDisj0
                   else if rho = 3 then min (s3Skip - 1) maxDisj0 else maxDisj0
    let maxSd1 := if rho = 2 && useMaxCard then min (kG - 1) maxSd10
                  else if rho = 3 then min (s3Skip - 2) maxSd10 else maxSd10
    ((List.range maxDisj).all fun dOff =>
      let kD := dOff + 1
      let wD := min ((kD : ℚ) / 2) wOffHi
      let hD := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wD / c.wLo
      decide (2 * (kD : ℚ) * g ≤ (rho : ℚ)) &&
      checkTangEdgeQ (!caseA) kD c.r2 wD hD (((rho : ℚ) - 2 * (kD : ℚ) * g) ^ 2) &&
      checkTangEdgeQ false kD c.r2 wD hD (((rho : ℚ) - 2 * (kD : ℚ) * g) ^ 2)) &&
    ((List.range maxSd1).all fun sOff =>
      let kA := sOff + 1
      let wA := min ((kA : ℚ) / 2) wOffHi
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      decide (2 * (kA : ℚ) * g ≤ (rho : ℚ) - m1Drop) &&
      checkTangEdgeQ (!caseA) kA c.r2 wA hA (((rho : ℚ) - m1Drop - 2 * (kA : ℚ) * g) ^ 2) &&
      checkTangEdgeQ false kA c.r2 wA hA (((rho : ℚ) - m1Drop - 2 * (kA : ℚ) * g) ^ 2)))

/-- **Soundness of `checkRppN2CellSharpQ` (`rpp_n2_rank2_cell_sharp_sound`):**
When `Gstar ⊆ F = (coloopSet V)ᶜ` is a closed rank-2 flat (`|Gstar| = kG`, `W_{Gstar} ∈ [c.wLo, c.wHi]`,
every rank-3 subset `H ⊆ F` with `3 < rk(F)` has `|H| < s3Skip`, and if `useMaxCard = true` then
every rank-2 subset `G ⊆ F` has `|G| ≤ kG`), a passing `checkRppN2CellSharpQ` cell proves that
whenever `S_j < (if c.lam = 1 then liftAniso1Hkz3Q ... else liftAniso2Hkz3ExactQ ...)`, there exists
a rank-1 class `C ⊆ F` (`2 ≤ |C| ≤ n - j`) violating `qC`-aware `T3w` at radius
`c.r2 * √(if c.lam = 0 then 1 else 1 + c.lam² * (1/2) / c.wLo)`! -/
theorem rpp_n2_rank2_cell_sharp_sound {j s kG s3Skip : ℕ} (hjs2 : 2 ≤ j - s) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin j → Fin n → ℤ)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_span_z : V ≤ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z i s : ℝ))))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hzV : ∀ i : Fin j, (fun s => (z i s : ℝ)) ∈ V)
    (bStar : Fin j → Fin n → ℝ)
    (hb_pos : ∀ i : Fin j, 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i₁ i₂ : Fin j⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin j | i < k}))
    (ht_kz : ∀ (i : Fin j) (h : i.1 + 1 < j),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, h⟩))
    (ht_hkz3 : ∀ (i : Fin j) (h : i.1 + 2 < j),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, h⟩))
    (hS_eq : (coloopSet V).card = s)
    (hno_big3 : 3 ≤ j - s → ∀ H : Finset (Fin n), H ⊆ (coloopSet V)ᶜ → matroidRank V H = 3 → H.card < s3Skip)
    (Gstar : Finset (Fin n)) (hGF : Gstar ⊆ (coloopSet V)ᶜ)
    (hG_rk : matroidRank V Gstar = 2)
    (hG_flat : ∀ x ∈ (coloopSet V)ᶜ, matroidRank V (insert x Gstar) = 2 → x ∈ Gstar)
    (hG_card : Gstar.card = kG)
    {W_hi m1Drop : ℚ} {prevFs : List ℚ} {caseA useMaxCard : Bool} {c : RppN2CellQ}
    (hmax2 : useMaxCard = true → ∀ G : Finset (Fin n), G ⊆ (coloopSet V)ᶜ → matroidRank V G = 2 → G.card ≤ kG)
    (hcaseA : caseA = true → k₀ ∈ Gstar)
    (hcaseB : caseA = false → k₀ ∉ Gstar)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWG_lo : (c.wLo : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWG_hi : ∑ i ∈ Gstar, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (c.wHi : ℝ))
    (hprevF : ∀ (k : ℕ) (hk : k + 1 < j),
      (prevFs.getD k 0 : ℝ) ≤ ∑ i : Fin (k + 1),
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (hS_lt : ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) <
      ((if c.lam = 1 then liftAniso1Hkz3Q j (4 * c.r1 ^ 2) c.alphaSq prevFs
        else liftAniso2Hkz3ExactQ j (4 * c.r1 ^ 2) c.alphaSq prevFs : ℚ) : ℝ))
    (hchk : checkRppN2CellSharpQ n j s kG s3Skip W_hi m1Drop caseA useMaxCard c = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * ((c.r2 : ℝ) * Real.sqrt (if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ))) ≤
          1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppN2CellSharpQ at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, _, hkG2, hkG_le, hWhi_pos, hwLo_nn, _, hlam0Q, hlam1Q, hlam_cases,
    hr1_nn, hr2_nn, hα0, hα1, hr12_sq, hr2_bud, hr1_bud, hhGUp_nn, h2kGg, hm1_nn, hm1_le1⟩,
    hm1_chk⟩, hchkG⟩, hall_sup⟩, hall_nonsup⟩
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  let vR : Fin n → ℝ := fun k => (v k : ℝ)
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  have huV : u ∈ V := by
    have h : u = M_v⁻¹ • vR := by ext k; simp [u, vR, div_eq_inv_mul]
    rw [h]; exact V.smul_mem _ hvV
  have hlev_scale : ∀ k : Fin n, shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k =
      shiftedLeverage q hq V u Gstar (c.lam : ℝ) k := fun k => by
    have hv_eq : vR = M_v • u := by ext i; simp [vR, u, mul_div_cancel₀ _ hMv_pos.ne']
    rw [hv_eq]; exact shiftedLeverage_smul q hq V u Gstar (c.lam : ℝ) hMv_pos.ne' k
  set S := coloopSet V
  set F := Sᶜ
  have hrk_F : matroidRank V F = j - s + 1 := by
    have h := coloop_card_add_core_rank V
    change (coloopSet V).card + matroidRank V F = Module.finrank ℝ V at h
    rw [hV_dim, hS_eq] at h; omega
  have hF_card : F.card = n - s := by rw [Finset.card_compl, Fintype.card_fin, hS_eq]
  have hG_ne : Gstar.Nonempty := Finset.card_pos.mp (by omega)
  have hlam01 : (0 : ℝ) ≤ (c.lam : ℝ) ∧ (c.lam : ℝ) ≤ 1 :=
    ⟨by exact_mod_cast hlam0Q, by exact_mod_cast hlam1Q⟩
  set E₁ := flatShiftActiveSubspace q hq V vR Gstar (c.lam : ℝ)
  have hE₁_le : E₁ ≤ weightedSubspace q hq (V ⊓ wOrthogonal q vR) :=
    flatShiftActiveSubspace_le q hq V vR Gstar (c.lam : ℝ)
  set α : ℝ := Real.sqrt (c.alphaSq : ℝ)
  have hα0R : 0 < (c.alphaSq : ℝ) := by exact_mod_cast hα0
  have hα1R : (c.alphaSq : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα0R
  have hα_le1 : α ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hα1R
  have hα_sq : α ^ 2 = (c.alphaSq : ℝ) := Real.sq_sqrt hα0R.le
  let t : Fin j → ℝ := fun i => wNormSq q (bStar i)
  have hround : ∀ θ ∈ V, ∃ z_sum : Fin n → ℤ,
      (θ - fun s => (z_sum s : ℝ)) ∈ V ∧
      let y := wProjOff q vR (θ - fun s => (z_sum s : ℝ))
      ‖E₁.starProjection (weightEquiv q hq y)‖ ≤ (c.r1 : ℝ) ∧
      Real.sqrt (wNormSq q y) ≤ (c.r2 : ℝ) := by
    intro θ hθ
    obtain ⟨hp_b, hp_sum, z_sum, hyV, hnorm1, hnorm2⟩ :=
      anisotropic_babai_subspace_bound q hq vR z V hvV hzV hV_span_z bStar hb_pos horth hgs E₁ hE₁_le hα_pos hα_le1 hθ
    have hquad_le : α ^ 2 * (∑ i : Fin j, t i) +
        (1 - α ^ 2) * (∑ i : Fin j, (‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i) * t i) ≤
        4 * (c.r1 : ℝ) ^ 2 := by
      by_cases hlam1 : c.lam = 1
      · have hE₁_dim : Module.finrank ℝ E₁ ≤ 1 := by
          have h := (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV Gstar (c.lam : ℝ)).2 hG_ne (by exact_mod_cast hlam1)
          rw [hG_rk] at h; omega
        have hp_sum1 : ∑ i : Fin j, ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i ≤ 1 := by
          rw [hp_sum]; exact_mod_cast hE₁_dim
        obtain ⟨a, htop1⟩ := sum_mul_le_exists_max_dim1 (by omega : 1 ≤ j)
          (fun i => (hp_b i).1) hp_sum1 (fun i => (hb_pos i).le)
        have hsingle : (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * t a ≤ 4 * (c.r1 : ℝ) ^ 2 := by
          by_contra hgt; push Not at hgt
          have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * t a := by
            push_cast; exact hgt.le
          have hlb := lift_aniso1_hkz3_sound (by omega : 1 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF (a := a) hbind
          simp only [hlam1, ite_true] at hS_lt; linarith
        rw [hα_sq]
        have h1 := mul_le_mul_of_nonneg_left htop1 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
        linarith
      · have hE₁_dim : Module.finrank ℝ E₁ ≤ 2 :=
          hG_rk ▸ (flatShiftActiveSubspace_finrank_le hq V hvR_pos hvV Gstar (c.lam : ℝ)).1
        have hp_sum2 : ∑ i : Fin j, ‖E₁.starProjection (weightEquiv q hq (bStar i))‖ ^ 2 / t i ≤ 2 := by
          rw [hp_sum]; exact_mod_cast hE₁_dim
        obtain ⟨a, b, hab, htop2⟩ := sum_mul_le_exists_top2_dim2 (by omega : 2 ≤ j)
          (fun i => (hp_b i).1) (fun i => (hp_b i).2) hp_sum2 (fun i => (hb_pos i).le)
        have hpair : (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) ≤ 4 * (c.r1 : ℝ) ^ 2 := by
          by_contra hgt; push Not at hgt
          have hbind : ((4 * c.r1 ^ 2 : ℚ) : ℝ) ≤ (c.alphaSq : ℝ) * (∑ i : Fin j, t i) + (1 - (c.alphaSq : ℝ)) * (t a + t b) := by
            push_cast; exact hgt.le
          have hlb := lift_aniso2_hkz3_exact_sound (by omega : 2 ≤ j) hb_pos ht_kz ht_hkz3 hα0 hα1 hprevF hab hbind
          simp only [hlam1, ite_false] at hS_lt; linarith
        rw [hα_sq]
        have h1 := mul_le_mul_of_nonneg_left htop2 (by linarith : 0 ≤ 1 - (c.alphaSq : ℝ))
        linarith
    refine ⟨z_sum, hyV, ?_, ?_⟩
    · have hsq : ‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ ^ 2 ≤ (c.r1 : ℝ) ^ 2 := by linarith
      have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
      nlinarith [sq_nonneg (‖E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ))))‖ - (c.r1 : ℝ)),
        norm_nonneg (E₁.starProjection (weightEquiv q hq (wProjOff q vR (θ - fun s => (z_sum s : ℝ)))))]
    · have hr2R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
      have hr12R : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
      have hdiv_le : (1 / α ^ 2) * (4 * (c.r1 : ℝ) ^ 2) ≤ 4 * (c.r2 : ℝ) ^ 2 := by
        rw [hα_sq, one_div_mul_eq_div, div_le_iff₀ hα0R]; linarith
      have hwn_le : wNormSq q (wProjOff q vR (θ - fun s => (z_sum s : ℝ))) ≤ (c.r2 : ℝ) ^ 2 := by
        have h1 := hnorm2.trans (mul_le_mul_of_nonneg_left hquad_le (by positivity)); linarith
      rw [← Real.sqrt_sq hr2R]; exact Real.sqrt_le_sqrt hwn_le
  have hWG_eq : subsetWeight q u Gstar = ∑ i ∈ Gstar, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_tot : wNormSq q u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
  have hW_pos : 0 < totalWQuartic u :=
    Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
  have hlev_G_le1 : ∀ k ∈ Gstar, shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k ≤ 1 := fun k hkG => by
    rw [hlev_scale]
    have h1 := shiftedLeverage_le_one_on_flat hq V (fun i => (hu i).1) huV hlam01.1 hlam01.2 hkG
    have hnn : 0 ≤ coordWeight q u k / wNormSq q u :=
      div_nonneg (div_nonneg (sq_nonneg _) (hq k).le) (wNormSq_nonneg hq u)
    linarith
  set hOffSingleQ : ℚ := if c.lam = 0 then 1 else 1 + c.lam ^ 2 * (1 / 2) / c.wLo
  set hOffSingleR : ℝ := if c.lam = 0 then 1 else 1 + (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ)
  have hhOff_cast : (hOffSingleQ : ℝ) = hOffSingleR := by
    dsimp only [hOffSingleQ, hOffSingleR]; split_ifs <;> push_cast <;> rfl
  have hhOff_ge1 : 1 ≤ hOffSingleR := by
    dsimp only [hOffSingleR]; by_cases hlam0 : c.lam = 0
    · simp [hlam0]
    · simp only [hlam0, ite_false]
      have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
      have hw : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
      have hterm_nn : 0 ≤ (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ) := by positivity
      linarith
  have hlev_off_le : ∀ i ∉ Gstar, shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i ≤ hOffSingleR := fun i hiG => by
    rw [hlev_scale]; dsimp only [hOffSingleR]
    by_cases hlam0 : c.lam = 0
    · simp only [hlam0, ite_true, Rat.cast_zero, shiftedLeverage_zero]
      exact leverageScore_le_one q hq _ i
    · simp only [hlam0, ite_false]
      have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
      have h1' := shiftedLeverage_le_off_subset hq V (fun k => (hu k).1) huV (G := Gstar) (lam := (c.lam : ℝ)) (Or.inr hG_ne) hiG
      have hwi : coordWeight q u i ≤ 1 / 2 := by
        simpa [coordWeight, rppWQuartic, q] using (rppWQuartic_bounds (hu i).1.le (hu i).2).2
      have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
      have hdiv : coordWeight q u i / subsetWeight q u Gstar ≤ (1 / 2 : ℝ) / (c.wLo : ℝ) := by
        rw [hWG_eq]
        exact (div_le_div_of_nonneg_right hwi (hwLo_posR.le.trans hWG_lo)).trans
          (div_le_div_of_nonneg_left (by norm_num) hwLo_posR hWG_lo)
      have hsub_nn : 0 ≤ coordWeight q u i * ((1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) := by
        have hWn : 0 ≤ wNormSq q u := by rw [hW_tot]; exact hW_pos.le
        have hwi_nn : 0 ≤ coordWeight q u i := div_nonneg (sq_nonneg _) (hq i).le
        positivity
      have hmul : (c.lam : ℝ) ^ 2 * (coordWeight q u i / subsetWeight q u Gstar) ≤
          (c.lam : ℝ) ^ 2 * ((1 / 2 : ℝ) / (c.wLo : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
      have heq : coordWeight q u i * ((c.lam : ℝ) ^ 2 / subsetWeight q u Gstar - (1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) =
          (c.lam : ℝ) ^ 2 * (coordWeight q u i / subsetWeight q u Gstar) -
            coordWeight q u i * ((1 - (c.lam : ℝ)) ^ 2 / wNormSq q u) := by ring
      rw [heq] at h1'
      linarith [show (c.lam : ℝ) ^ 2 * ((1 / 2 : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (1 / 2) / (c.wLo : ℝ) by ring]
  have hr1_le_r2 : (c.r1 : ℝ) ≤ (c.r2 : ℝ) := by
    have hsq : (c.r1 : ℝ) ^ 2 ≤ (c.r2 : ℝ) ^ 2 := by
      have h1 : (c.r1 : ℝ) ^ 2 ≤ (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr12_sq; push_cast at h; exact h
      have h2 : (c.alphaSq : ℝ) * (c.r2 : ℝ) ^ 2 ≤ 1 * (c.r2 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hα1R (sq_nonneg _)
      linarith
    have hr1R : (0 : ℝ) ≤ (c.r1 : ℝ) := by exact_mod_cast hr1_nn
    have hr2R : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
    nlinarith [sq_nonneg ((c.r1 : ℝ) - (c.r2 : ℝ))]
  have h1m2g_nn : 0 ≤ 1 - 2 * (1 / ((n : ℝ) + 1)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hbud_G : ∀ k ∈ Gstar, (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun k hkG => by
    have hqh : q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k ≤ 2 :=
      (mul_le_mul_of_nonneg_left (hlev_G_le1 k hkG) (hq k).le).trans (by linarith [speedWeightQuartic_le_qMax (hu k).2])
    have hsq : ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k)) ^ 2 ≤
        (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq k).le (shiftedLeverage_nonneg q hq V vR Gstar (c.lam : ℝ) k))]
      have h8R : 8 * (c.r1 : ℝ) ^ 2 ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr1_bud; push_cast at h; exact h
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r1 : ℝ))]
    have hnn : 0 ≤ (c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k) :=
      mul_nonneg (by exact_mod_cast hr1_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r1 : ℝ) * Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  have hbud_off : ∀ i ∉ Gstar, (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i) ≤
      1 / 2 - 1 / ((n : ℝ) + 1) := fun i hiG => by
    have hqh : q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i ≤ 2 * hOffSingleR :=
      (mul_le_mul_of_nonneg_left (hlev_off_le i hiG) (hq i).le).trans
        (mul_le_mul_of_nonneg_right (speedWeightQuartic_le_qMax (hu i).2) (by linarith))
    have hsq : ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i)) ^ 2 ≤
        (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hq i).le (shiftedLeverage_nonneg q hq V vR Gstar (c.lam : ℝ) i))]
      have h8R : 8 * (c.r2 : ℝ) ^ 2 * hOffSingleR ≤ (1 - 2 * (1 / ((n : ℝ) + 1))) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hr2_bud
        rw [← hhOff_cast]; push_cast at h; exact h
      linarith [mul_le_mul_of_nonneg_left hqh (sq_nonneg (c.r2 : ℝ))]
    have hnn : 0 ≤ (c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i) :=
      mul_nonneg (by exact_mod_cast hr2_nn) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((c.r2 : ℝ) * Real.sqrt (q i * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) i) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  set R_t3w : ℝ := (c.r2 : ℝ) * Real.sqrt hOffSingleR
  by_cases hbad_rk1 : ∃ C : Finset (Fin n),
      Disjoint S C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧ matroidRank V C = 1 ∧
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic (u k) ≤ qC) →
        ¬ (Real.sqrt qC * R_t3w ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))
  · exact hbad_rk1
  push Not at hbad_rk1
  let mTerm : Fin n → ℝ := fun k => 2 * (1 / ((n : ℝ) + 1)) +
    2 * (if k ∈ Gstar then (c.r1 : ℝ) else (c.r2 : ℝ)) *
      Real.sqrt (q k * shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k)
  have hmTerm_nn : ∀ k, 0 ≤ mTerm k := fun k => by
    dsimp [mTerm]; have : 0 ≤ (if k ∈ Gstar then (c.r1 : ℝ) else (c.r2 : ℝ)) := by
      split_ifs <;> exact_mod_cast ‹_›
    positivity
  have hGstar_le2 : ∑ k ∈ Gstar, mTerm k ≤ 2 := by
    have hsum_eq : ∑ k ∈ Gstar, mTerm k = ∑ k ∈ Gstar, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by dsimp [mTerm]; simp only [hk, ite_true, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hlev_G : ∑ k ∈ Gstar, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤
        ((1 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi) : ℚ) : ℝ) := by
      have h1 := sum_shiftedLeverage_eq_subset_le hq V (fun k => (hu k).1) huV hG_ne (c.lam : ℝ)
      rw [hG_rk, hWG_eq, hW_tot] at h1
      have hdiv : (c.wLo : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ Gstar, rppWQuartic (u i)) / totalWQuartic u :=
        (div_le_div_of_nonneg_left (by exact_mod_cast hwLo_nn) hW_pos hW_hi).trans
          (div_le_div_of_nonneg_right hWG_lo hW_pos.le)
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (∑ i ∈ Gstar, rppWQuartic (u i)) / totalWQuartic u ≤ 1 - (c.wLo : ℝ) / (W_hi : ℝ)) (sq_nonneg (1 - (c.lam : ℝ)))
      push_cast; linarith
    have hwG_le : ∑ i ∈ Gstar, rppWQuartic (u i) ≤
        ((if caseA then min c.wHi (min ((kG : ℚ) / 2) W_hi) else min c.wHi (min ((kG : ℚ) / 2) (W_hi - 1 / 2)) : ℚ) : ℝ) := by
      have hhalf : ∑ i ∈ Gstar, rppWQuartic (u i) ≤ ((kG : ℚ) : ℝ) / 2 := by
        calc ∑ i ∈ Gstar, rppWQuartic (u i)
            ≤ ∑ _i ∈ Gstar, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = ((kG : ℚ) : ℝ) / 2 := by simp [hG_card, div_eq_mul_inv]
      cases hca : caseA with
      | true =>
        simp only [ite_true, Rat.cast_min]
        exact le_min hWG_hi (le_min (by push_cast; exact hhalf)
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Gstar) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi))
      | false =>
        simp only [Bool.false_eq_true, ite_false, Rat.cast_min]
        refine le_min hWG_hi (le_min (by push_cast; exact hhalf) ?_)
        have hk0_notG : k₀ ∉ Gstar := hcaseB hca
        have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
        rw [hk₀, rppWQuartic_one] at h1
        have hsub : Gstar ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => hk0_notG (h ▸ hi), Finset.mem_univ i⟩
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
        unfold totalWQuartic at hW_hi; push_cast; linarith
    have h2g' : 2 * (Gstar.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ 2 := by rw [hG_card]; exact h2kGg
    have hchkG' : checkTangEdgeQ caseA Gstar.card c.r1
        (if caseA then min c.wHi (min ((kG : ℚ) / 2) W_hi) else min c.wHi (min ((kG : ℚ) / 2) (W_hi - 1 / 2)))
        (1 + (1 - c.lam) ^ 2 * (1 - c.wLo / W_hi))
        ((2 - 2 * (Gstar.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true := by rw [hG_card]; exact hchkG
    simpa using sum_margin_le_of_checkTangEdgeQ hu hk₀ hcaseA hr1_nn hhGUp_nn h2g' hwG_le
      (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_G hchkG'
  have hsub1_le_m1 : ∀ C : Finset (Fin n), C ⊆ Gstar → C.Nonempty → matroidRank V C = 1 →
      ∑ k ∈ C, mTerm k ≤ (m1Drop : ℝ) := by
    intro C hCG hC_ne hC_rk
    have hsum_eq : ∑ k ∈ C, mTerm k = ∑ k ∈ C, (2 * (1 / ((n : ℝ) + 1)) +
        2 * (c.r1 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by dsimp [mTerm]; simp only [hCG hk, ite_true, hlev_scale k]; rfl
    rw [hsum_eq]
    have hrT3w_pos : 0 < c.r2 ^ 2 * hOffSingleQ := by
      unfold checkSharpRk1DropQ at hm1_chk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm1_chk
      exact hm1_chk.1.2.1
    have hR_pos : 0 < R_t3w := by
      have hposR : (0 : ℝ) < ((c.r2 ^ 2 * hOffSingleQ : ℚ) : ℝ) := by exact_mod_cast hrT3w_pos
      rw [Rat.cast_mul, Rat.cast_pow, hhOff_cast] at hposR
      have hr2_pos : 0 < (c.r2 : ℝ) := by
        have : (c.r2 : ℝ) ^ 2 > 0 := by nlinarith [hhOff_ge1]
        have hr2nn : (0 : ℝ) ≤ (c.r2 : ℝ) := by exact_mod_cast hr2_nn
        nlinarith
      exact mul_pos hr2_pos (Real.sqrt_pos.mpr (by linarith))
    have hR_sq : ((c.r2 ^ 2 * hOffSingleQ : ℚ) : ℝ) ≤ R_t3w ^ 2 := by
      dsimp only [R_t3w]
      rw [mul_pow, Real.sq_sqrt (by linarith), Rat.cast_mul, Rat.cast_pow, hhOff_cast]
    have hC_le_kG : C.card ≤ kG := hG_card ▸ Finset.card_le_card hCG
    rcases sharp_rk1_inter_drop_sound hu V huV hCG hC_ne hC_rk hC_le_kG hlam01.1 hlam01.2
        hR_pos hR_sq hm1_chk with ⟨hC2, hviol⟩ | hle
    · exfalso
      have hC_le_nj : C.card ≤ n - j := by
        have hlt := card_le_of_subset_core_rank_lt V hV_dim (hCG.trans hGF) (by rw [hC_rk, hrk_F]; omega)
        omega
      have hdisjC : Disjoint S C := (disjoint_compl_right : Disjoint S Sᶜ).mono_right (hCG.trans hGF)
      obtain ⟨qC, hqC, hle_t3w⟩ := hbad_rk1 C hdisjC hC2 hC_le_nj hC_rk
      exact hviol qC hqC hle_t3w
    · exact hle
  have hwOff_le : ∀ A : Finset (Fin n), Disjoint A Gstar →
      ∑ i ∈ A, rppWQuartic (u i) ≤
        ((min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo)) : ℚ) : ℝ) := by
    intro A hdisj
    rw [Rat.cast_min]; refine le_min ?_ ?_
    · have hcast : (((A.card : ℚ) / 2 : ℚ) : ℝ) = (A.card : ℝ) / 2 := by push_cast; rfl
      rw [hcast]
      calc ∑ i ∈ A, rppWQuartic (u i)
          ≤ ∑ _i ∈ A, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
        _ = (A.card : ℝ) / 2 := by simp [div_eq_mul_inv]
    · have hsum_union : ∑ i ∈ A, rppWQuartic (u i) + ∑ i ∈ Gstar, rppWQuartic (u i) ≤ (W_hi : ℝ) := by
        rw [← Finset.sum_union hdisj]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi
      cases hca : caseA with
      | true =>
        simp only [ite_true, Rat.cast_max]
        refine le_max_of_le_right ?_
        have hwk0 : (1 / 2 : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := by
          have := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) (hcaseA hca)
          simpa [hk₀, rppWQuartic_one] using this
        have hmaxG : max (1 / 2 : ℝ) (c.wLo : ℝ) ≤ ∑ i ∈ Gstar, rppWQuartic (u i) := max_le hwk0 hWG_lo
        push_cast; linarith
      | false =>
        simp only [Bool.false_eq_true, ite_false, Rat.cast_max]
        refine le_max_of_le_right ?_; push_cast; linarith
  have hdisj_sum_le : ∀ (A : Finset (Fin n)) (rho : ℕ) (rhs : ℚ),
      Disjoint A Gstar → matroidRank V A ≤ rho →
      (2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1)) ≤ rhs) →
      let wA := min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo))
      let hA := if c.lam = 0 then (rho : ℚ) else (rho : ℚ) + c.lam ^ 2 * wA / c.wLo
      (checkTangEdgeQ (!caseA) A.card c.r2 wA hA ((rhs - 2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true ∧
       checkTangEdgeQ false A.card c.r2 wA hA ((rhs - 2 * (A.card : ℚ) * (1 / ((n : ℚ) + 1))) ^ 2) = true) →
      ∑ k ∈ A, mTerm k ≤ (rhs : ℝ) := by
    intro A rho rhs hdisj hrkA h2g wA hA hpair
    have hsum_eq : ∑ k ∈ A, mTerm k = ∑ k ∈ A, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
        2 * (c.r2 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k)) :=
      Finset.sum_congr rfl fun k hk => by
        have hkG : k ∉ Gstar := Finset.disjoint_left.mp hdisj hk
        dsimp [mTerm]; simp only [hkG, ite_false, hlev_scale k]; push_cast; rfl
    rw [hsum_eq]
    have hWA_eq : subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := by
      unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
    have hwA_le : ∑ i ∈ A, rppWQuartic (u i) ≤ (wA : ℝ) := hwOff_le A hdisj
    have hhA_nn : (0 : ℚ) ≤ hA := by
      dsimp only [hA]; by_cases hlam0 : c.lam = 0
      · simp [hlam0]
      · simp only [hlam0, ite_false]
        have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
        have hwA_nn : (0 : ℚ) ≤ wA := by
          dsimp only [wA]
          refine le_min (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
          cases caseA <;> exact le_max_left 0 _
        exact add_nonneg (Nat.cast_nonneg rho) (div_nonneg (mul_nonneg (sq_nonneg _) hwA_nn) hwpos.le)
    have hlev_A : ∑ k ∈ A, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤ (hA : ℝ) := by
      have h1 := sum_shiftedLeverage_disjoint_le hq V (fun k => (hu k).1) huV
        (G := Gstar) (H := A) (lam := (c.lam : ℝ)) (Or.inr hG_ne) hdisj
      rw [hWA_eq, hWG_eq] at h1
      dsimp only [hA]
      have hsub0 : 0 ≤ ((1 - (c.lam : ℝ)) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / wNormSq q u := by
        have : 0 ≤ ∑ i ∈ A, rppWQuartic (u i) := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
        have : 0 ≤ wNormSq q u := by rw [hW_tot]; exact hW_pos.le
        positivity
      have hrk_cast : (matroidRank V A : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrkA
      by_cases hlam0 : c.lam = 0
      · simp only [hlam0, ite_true, Rat.cast_zero] at h1 ⊢
        have hzero : ((0 : ℝ) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / ∑ i ∈ Gstar, rppWQuartic (u i) = 0 := by ring
        have hsub0' : 0 ≤ ((1 - (0 : ℝ)) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / wNormSq q u := by
          simpa [hlam0] using hsub0
        push_cast; linarith
      · simp only [hlam0, ite_false]
        have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
        have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
        have hdiv : (∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Gstar, rppWQuartic (u i)) ≤ (wA : ℝ) / (c.wLo : ℝ) :=
          (div_le_div_of_nonneg_right hwA_le (hwLo_posR.le.trans hWG_lo)).trans
            (div_le_div_of_nonneg_left ((Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)).trans hwA_le) hwLo_posR hWG_lo)
        have hmul : (c.lam : ℝ) ^ 2 * ((∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Gstar, rppWQuartic (u i))) ≤
            (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
        have hrew : ((c.lam : ℝ) ^ 2 * ∑ i ∈ A, rppWQuartic (u i)) / ∑ i ∈ Gstar, rppWQuartic (u i) =
            (c.lam : ℝ) ^ 2 * ((∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Gstar, rppWQuartic (u i))) := by ring
        have hrew2 : (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (wA : ℝ) / (c.wLo : ℝ) := by ring
        push_cast; linarith
    by_cases hk0A : k₀ ∈ A
    · have hca_false : caseA = false := by
        cases hca : caseA with
        | false => rfl
        | true => exact False.elim (Finset.disjoint_left.mp hdisj hk0A (hcaseA hca))
      have hchk1 := hpair.1; rw [hca_false] at hchk1
      exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0A) hr2_nn hhA_nn h2g hwA_le
        (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_A hchk1
    · exact sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr2_nn hhA_nn h2g hwA_le
        (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_A hpair.2
  have hflat_sup_le : ∀ H : Finset (Fin n), H ⊆ F → Gstar ⊆ H → ∑ k ∈ H, mTerm k ≤ (matroidRank V H : ℝ) := by
    intro H hHF hGH
    have hrk_ge2 : 2 ≤ matroidRank V H := hG_rk ▸ matroidRank_mono V hGH
    have hrk_le : matroidRank V H ≤ j - s + 1 := hrk_F ▸ matroidRank_mono V hHF
    by_cases hHEq : H = Gstar
    · rw [hHEq, hG_rk]; push_cast; exact hGstar_le2
    · by_cases hrk2 : matroidRank V H = 2
      · exfalso
        have hsub_ne : ¬ H ⊆ Gstar := fun h => hHEq (Finset.Subset.antisymm h hGH)
        rcases Finset.not_subset.mp hsub_ne with ⟨x, hxH, hxnotG⟩
        have h1 : 2 ≤ matroidRank V (insert x Gstar) := hG_rk ▸ matroidRank_mono V (Finset.subset_insert x Gstar)
        have h2 : matroidRank V (insert x Gstar) ≤ matroidRank V H := matroidRank_mono V (Finset.insert_subset hxH hGH)
        exact hxnotG (hG_flat x (hHF hxH) (by omega))
      · set rho := matroidRank V H
        have hrho3 : 3 ≤ rho := by omega
        set A := H \ Gstar
        have hdisjA : Disjoint A Gstar := Finset.sdiff_disjoint
        have hA_ne : A.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact hHEq (Finset.Subset.antisymm hemp hGH)
        have hA_card_pos : 1 ≤ A.card := hA_ne.card_pos
        have hcard_eq : A.card + kG = H.card := by
          have hcs := Finset.card_sdiff_add_card_eq_card hGH
          change A.card + Gstar.card = H.card at hcs; omega
        have hA_card_le : A.card ≤
            (if rho = 3 ∧ rho ≤ j - s then min (s3Skip - 1 - kG) (if rho ≤ j - s then n + rho - j - 2 - kG else n - s - kG)
             else if rho ≤ j - s then n + rho - j - 2 - kG else n - s - kG) := by
          have hbase : A.card ≤ if rho ≤ j - s then n + rho - j - 2 - kG else n - s - kG := by
            split_ifs with hlt
            · have hH_le := card_le_of_subset_core_rank_lt V hV_dim hHF (by change rho < matroidRank V F; omega)
              omega
            · have hH_le : H.card ≤ n - s := hF_card ▸ Finset.card_le_card hHF
              omega
          by_cases h3lt : rho = 3 ∧ rho ≤ j - s
          · rw [ite_eq_left h3lt]
            have hlt_s3 := hno_big3 (by omega) H hHF h3lt.1
            omega
          · rw [ite_eq_right h3lt]
            exact hbase
        have hadd3 : rho - 3 + 3 = rho := by omega
        have hsup0 := hall_sup (rho - 3) (by omega)
        rw [hadd3] at hsup0
        have hsup := hsup0 (A.card - 1) (by omega)
        have hadd1 : A.card - 1 + 1 = A.card := by omega
        rw [hadd1] at hsup
        rcases hsup with ⟨⟨h2kHg, hchk_t⟩, hchk_f⟩ | ⟨⟨h2kAg, hchk_a1⟩, hchk_a2⟩
        · have hcard_H : kG + A.card = H.card := by omega
          have hsum_le_r2 : ∑ k ∈ H, mTerm k ≤ ∑ k ∈ H, (2 * ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) +
              2 * (c.r2 : ℝ) * Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            dsimp [mTerm]; rw [hlev_scale k]; push_cast
            by_cases hkG : k ∈ Gstar
            · simp only [hkG, ite_true]
              have hsq_nn : 0 ≤ Real.sqrt (speedWeightQuartic (u k) * shiftedLeverage q hq V u Gstar (c.lam : ℝ) k) :=
                Real.sqrt_nonneg _
              nlinarith
            · simp only [hkG, ite_false]; exact le_rfl
          set wA : ℚ := min ((A.card : ℚ) / 2) (if caseA then max 0 (W_hi - max (1 / 2) c.wLo) else max 0 (W_hi - c.wLo))
          set tl : ℚ := if c.lam = 0 then 0 else c.lam ^ 2 * wA / c.wLo
          set hHTrue : ℚ := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) + tl
          set hHFalse : ℚ := ((rho : ℚ) - 1) + (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) + tl
          have hwA_le : ∑ i ∈ A, rppWQuartic (u i) ≤ (wA : ℝ) := hwOff_le A hdisjA
          have htl_nn : (0 : ℚ) ≤ tl := by
            dsimp only [tl]; by_cases hlam0 : c.lam = 0
            · simp [hlam0]
            · simp only [hlam0, ite_false]
              have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
              have hwA_nn : (0 : ℚ) ≤ wA := by
                dsimp only [wA]
                refine le_min (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
                cases caseA <;> exact le_max_left 0 _
              exact div_nonneg (mul_nonneg (sq_nonneg _) hwA_nn) hwpos.le
          have hrho1Q : (1 : ℚ) ≤ (rho : ℚ) := by exact_mod_cast (by omega : 1 ≤ rho)
          have hhHTrue_nn : (0 : ℚ) ≤ hHTrue := by
            dsimp only [hHTrue]
            have h1 : (0 : ℚ) ≤ (1 - c.lam) ^ 2 * max 0 (1 - max (1 / 2) c.wLo / W_hi) :=
              mul_nonneg (sq_nonneg _) (le_max_left 0 _)
            linarith
          have hhHFalse_nn : (0 : ℚ) ≤ hHFalse := by
            dsimp only [hHFalse]
            have h1 : (0 : ℚ) ≤ (1 - c.lam) ^ 2 * max 0 (1 - c.wLo / W_hi) :=
              mul_nonneg (sq_nonneg _) (le_max_left 0 _)
            linarith
          have hWH_eq : subsetWeight q u H = ∑ i ∈ H, rppWQuartic (u i) := by
            unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
          have hWA_eq : subsetWeight q u A = ∑ i ∈ A, rppWQuartic (u i) := by
            unfold subsetWeight coordWeight rppWQuartic; exact Finset.sum_congr rfl fun i _ => by ring
          have htl_le : (c.lam : ℝ) ^ 2 * (subsetWeight q u A / subsetWeight q u Gstar) ≤ (tl : ℝ) := by
            dsimp only [tl]
            by_cases hlam0 : c.lam = 0
            · simp [hlam0]
            · simp only [hlam0, ite_false]
              have hwpos : 0 < c.wLo := hlam_cases.resolve_left hlam0
              have hwLo_posR : (0 : ℝ) < (c.wLo : ℝ) := by exact_mod_cast hwpos
              rw [hWA_eq, hWG_eq]
              have hdiv : (∑ i ∈ A, rppWQuartic (u i)) / (∑ i ∈ Gstar, rppWQuartic (u i)) ≤ (wA : ℝ) / (c.wLo : ℝ) :=
                (div_le_div_of_nonneg_right hwA_le (hwLo_posR.le.trans hWG_lo)).trans
                  (div_le_div_of_nonneg_left ((Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)).trans hwA_le) hwLo_posR hWG_lo)
              have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg (c.lam : ℝ))
              push_cast; linarith [show (c.lam : ℝ) ^ 2 * ((wA : ℝ) / (c.wLo : ℝ)) = (c.lam : ℝ) ^ 2 * (wA : ℝ) / (c.wLo : ℝ) by ring]
          have hWH_ge_wLo : (c.wLo : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) :=
            hWG_lo.trans (Finset.sum_le_sum_of_subset_of_nonneg hGH fun i _ _ => rppWQuartic_nonneg (u i))
          have hWH_le_add : ∑ i ∈ H, rppWQuartic (u i) ≤ (c.wHi : ℝ) + (A.card : ℝ) / 2 := by
            have hunion : A ∪ Gstar = H := Finset.sdiff_union_of_subset hGH
            rw [← hunion, Finset.sum_union hdisjA]
            have hA_half : ∑ i ∈ A, rppWQuartic (u i) ≤ (A.card : ℝ) / 2 := by
              calc ∑ i ∈ A, rppWQuartic (u i)
                  ≤ ∑ _i ∈ A, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
                _ = (A.card : ℝ) / 2 := by simp [div_eq_mul_inv]
            linarith
          have hWH_half : ∑ i ∈ H, rppWQuartic (u i) ≤ (H.card : ℝ) / 2 := by
            calc ∑ i ∈ H, rppWQuartic (u i)
                ≤ ∑ _i ∈ H, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
              _ = (H.card : ℝ) / 2 := by simp [div_eq_mul_inv]
          have hsup_base := sum_shiftedLeverage_superset_le hq V (fun k => (hu k).1) huV hG_ne hGH (c.lam : ℝ)
          change ∑ k ∈ H, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤
            ((rho : ℝ) - 1) + (1 - (c.lam : ℝ)) ^ 2 * (1 - subsetWeight q u H / wNormSq q u) +
              (c.lam : ℝ) ^ 2 * (subsetWeight q u A / subsetWeight q u Gstar) at hsup_base
          rw [hWH_eq, hW_tot] at hsup_base
          rw [hcard_H] at h2kHg hchk_t hchk_f
          by_cases hk0H : k₀ ∈ H
          · have hWH_ge_max : ((max (1 / 2) c.wLo : ℚ) : ℝ) ≤ ∑ i ∈ H, rppWQuartic (u i) := by
              rw [Rat.cast_max]; refine max_le ?_ hWH_ge_wLo
              have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0H
              rw [hk₀, rppWQuartic_one] at h1; push_cast; exact h1
            have hdiv : ((max (1 / 2) c.wLo : ℚ) : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u := by
              have hmax_nn : (0 : ℝ) ≤ ((max (1 / 2) c.wLo : ℚ) : ℝ) := by
                rw [Rat.cast_max]; exact le_max_of_le_left (by norm_num)
              exact (div_le_div_of_nonneg_left hmax_nn hW_pos hW_hi).trans
                (div_le_div_of_nonneg_right hWH_ge_max hW_pos.le)
            have hlev_H : ∑ k ∈ H, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤ (hHTrue : ℝ) := by
              dsimp only [hHTrue]
              have h1m : 1 - (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u ≤
                  ((max 0 (1 - max (1 / 2) c.wLo / W_hi) : ℚ) : ℝ) := by
                rw [Rat.cast_max]; refine le_max_of_le_right ?_
                rw [Rat.cast_sub, Rat.cast_one, Rat.cast_div]; linarith
              have hmul := mul_le_mul_of_nonneg_left h1m (sq_nonneg (1 - (c.lam : ℝ)))
              push_cast at hmul ⊢; linarith
            have hwH_le : ∑ i ∈ H, rppWQuartic (u i) ≤
                ((min ((H.card : ℚ) / 2) (min (c.wHi + (A.card : ℚ) / 2) W_hi) : ℚ) : ℝ) := by
              rw [Rat.cast_min, Rat.cast_min]
              exact le_min (by push_cast; exact hWH_half)
                (le_min (by push_cast; exact hWH_le_add)
                  ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun i _ _ => rppWQuartic_nonneg (u i)).trans hW_hi))
            have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun _ => hk0H) hr2_nn hhHTrue_nn h2kHg hwH_le
              (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_H hchk_t
            exact hsum_le_r2.trans (by simpa using hres)
          · have hca_f : caseA = false := by
              cases hca : caseA with
              | false => rfl
              | true => exact False.elim (hk0H (hGH (hcaseA hca)))
            simp only [hca_f, Bool.false_eq_true, false_or] at hchk_f
            have hdiv : (c.wLo : ℝ) / (W_hi : ℝ) ≤ (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u :=
              (div_le_div_of_nonneg_left (by exact_mod_cast hwLo_nn) hW_pos hW_hi).trans
                (div_le_div_of_nonneg_right hWH_ge_wLo hW_pos.le)
            have hlev_H : ∑ k ∈ H, shiftedLeverage q hq V u Gstar (c.lam : ℝ) k ≤ (hHFalse : ℝ) := by
              dsimp only [hHFalse]
              have h1m : 1 - (∑ i ∈ H, rppWQuartic (u i)) / totalWQuartic u ≤
                  ((max 0 (1 - c.wLo / W_hi) : ℚ) : ℝ) := by
                rw [Rat.cast_max]; refine le_max_of_le_right ?_
                rw [Rat.cast_sub, Rat.cast_one, Rat.cast_div]; linarith
              have hmul := mul_le_mul_of_nonneg_left h1m (sq_nonneg (1 - (c.lam : ℝ)))
              push_cast at hmul ⊢; linarith
            have hwH_le : ∑ i ∈ H, rppWQuartic (u i) ≤
                ((min ((H.card : ℚ) / 2) (min (c.wHi + (A.card : ℚ) / 2) (W_hi - 1 / 2)) : ℚ) : ℝ) := by
              rw [Rat.cast_min, Rat.cast_min]
              refine le_min (by push_cast; exact hWH_half) (le_min (by push_cast; exact hWH_le_add) ?_)
              have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
              rw [hk₀, rppWQuartic_one] at h1
              have hsub : H ⊆ Finset.univ.erase k₀ := fun i hi => Finset.mem_erase.mpr ⟨fun h => hk0H (h ▸ hi), Finset.mem_univ i⟩
              have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
              unfold totalWQuartic at hW_hi; push_cast; linarith
            have hres := sum_margin_le_of_checkTangEdgeQ hu hk₀ (fun h => by cases h) hr2_nn hhHFalse_nn h2kHg hwH_le
              (fun i _ => shiftedLeverage_nonneg q hq V u Gstar (c.lam : ℝ) i) hlev_H hchk_f
            exact hsum_le_r2.trans (by simpa using hres)
        · have hA_le := hdisj_sum_le A rho ((rho : ℚ) - 2) hdisjA (matroidRank_mono V Finset.sdiff_subset)
            h2kAg ⟨hchk_a1, hchk_a2⟩
          have hunion : A ∪ Gstar = H := Finset.sdiff_union_of_subset hGH
          rw [← hunion, Finset.sum_union hdisjA]
          push_cast at hA_le; linarith
  -- Invoke public `rpp_closure_of_aniso_shift_qC`!
  refine rpp_closure_of_aniso_shift_qC (by omega : 1 ≤ j) hjn hprev hv q hq B_int V hV_intSpan hV_dim hvV
    hGF hlam01.1 hlam01.2 (Or.inr hG_ne)
    (R₁ := (c.r1 : ℝ)) (R₂ := (c.r2 : ℝ)) (R_t3w := R_t3w)
    (by exact_mod_cast hr1_nn) (by exact_mod_cast hr2_nn)
    (fun k _ => by
      by_cases hkG : k ∈ Gstar
      · simp only [hkG, ite_true]
        have h1 : Real.sqrt (shiftedLeverage q hq V vR Gstar (c.lam : ℝ) k) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hlev_G_le1 k hkG)
        have h2 : (1 : ℝ) ≤ Real.sqrt hOffSingleR := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hhOff_ge1
        exact (mul_le_of_le_one_right (by exact_mod_cast hr1_nn) h1).trans
          (hr1_le_r2.trans (le_mul_of_one_le_right (by exact_mod_cast hr2_nn) h2))
      · simp only [hkG, ite_false]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlev_off_le k hkG)) (by exact_mod_cast hr2_nn))
    hround
    (fun i hiS => hbud_off i (fun h => (Finset.mem_compl.mp (hGF h)) hiS))
    hbud_G
    (fun k hk => hbud_off k (Finset.mem_sdiff.mp hk).2)
    ?_
  intro H hHF hH2
  let Hcl := flatClosureIn V F H
  have hH_sub_cl : H ⊆ Hcl := subset_flatClosureIn V hHF
  have hHcl_sub_F : Hcl ⊆ F := Finset.filter_subset _ _
  have hHcl_rk : matroidRank V Hcl = matroidRank V H := matroidRank_flatClosureIn V hHF
  have hHcl_flat : ∀ x ∈ F, matroidRank V (insert x Hcl) = matroidRank V Hcl → x ∈ Hcl := fun x hxF hxeq => by
    refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
    have h1 : matroidRank V H ≤ matroidRank V (insert x H) := matroidRank_mono V (Finset.subset_insert x H)
    have h2 : matroidRank V (insert x H) ≤ matroidRank V (insert x Hcl) := matroidRank_mono V (Finset.insert_subset_insert x hH_sub_cl)
    omega
  have hsum_le : ∑ k ∈ H, mTerm k ≤ ∑ k ∈ Hcl, mTerm k :=
    Finset.sum_le_sum_of_subset_of_nonneg hH_sub_cl fun k _ _ => hmTerm_nn k
  refine hsum_le.trans (hHcl_rk ▸ ?_)
  by_cases hGH : Gstar ⊆ Hcl
  · exact hflat_sup_le Hcl hHcl_sub_F hGH
  · have hrk_le : matroidRank V Hcl ≤ j - s := by
      by_contra hgt; push Not at hgt
      have hrk_eq : matroidRank V Hcl = j - s + 1 := by have := hrk_F ▸ matroidRank_mono V hHcl_sub_F; omega
      apply hGH; intro x hxG
      have h1 : matroidRank V (insert x Hcl) ≤ j - s + 1 := hrk_F ▸ matroidRank_mono V (Finset.insert_subset (hGF hxG) hHcl_sub_F)
      have h2 : j - s + 1 ≤ matroidRank V (insert x Hcl) := hrk_eq ▸ matroidRank_mono V (Finset.subset_insert x Hcl)
      exact hHcl_flat x (hGF hxG) (by omega)
    set rho := matroidRank V Hcl
    have hrho2 : 2 ≤ rho := hHcl_rk ▸ hH2
    have hns_row := hall_nonsup (rho - 2) (by omega)
    have hadd2 : rho - 2 + 2 = rho := by omega
    rw [hadd2] at hns_row
    by_cases hdisj : Disjoint Hcl Gstar
    · have hHcl_ne : Hcl.Nonempty := Finset.card_pos.mp (by have := matroidRank_le_card V Hcl; omega)
      have hcard_base : Hcl.card ≤ maxNonSupCardSubmod n j s kG rho := by
        unfold maxNonSupCardSubmod
        split_ifs with hle
        · have hpart1 := (non_superset_flat_card_submodular V hV_dim hvR_pos hvV hGF hHcl_sub_F
            hG_rk (by omega : kG ≤ Gstar.card) rfl).1
            (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]; simp)
            (by change rho + S.card + 2 ≤ j; omega)
          omega
        · have h1 : Hcl.card + Gstar.card = (Hcl ∪ Gstar).card := (Finset.card_union_of_disjoint hdisj).symm
          have h2 : (Hcl ∪ Gstar).card ≤ n - s := hF_card ▸ Finset.card_le_card (Finset.union_subset hHcl_sub_F hGF)
          omega
      have hcard_cap : Hcl.card ≤
          (if rho = 2 ∧ useMaxCard = true then min kG (maxNonSupCardSubmod n j s kG rho)
           else if rho = 3 then min (s3Skip - 1) (maxNonSupCardSubmod n j s kG rho)
           else maxNonSupCardSubmod n j s kG rho) := by
        by_cases h2m : rho = 2 ∧ useMaxCard = true
        · rw [ite_eq_left h2m]
          have hle := hmax2 h2m.2 Hcl hHcl_sub_F h2m.1
          omega
        · rw [ite_eq_right h2m]
          by_cases hr3 : rho = 3
          · simp only [hr3, ↓reduceIte]
            have hlt := hno_big3 (by omega) Hcl hHcl_sub_F hr3
            rw [hr3] at hcard_base; omega
          · simp only [hr3, ↓reduceIte]; exact hcard_base
      have hns := hns_row.1 (Hcl.card - 1) (by have := hHcl_ne.card_pos; omega)
      have hadd1 : Hcl.card - 1 + 1 = Hcl.card := by have := hHcl_ne.card_pos; omega
      rw [hadd1] at hns
      exact hdisj_sum_le Hcl rho (rho : ℚ) hdisj le_rfl hns.1.1 ⟨hns.1.2, hns.2⟩
    · have hmeet : (Hcl ∩ Gstar).Nonempty :=
        Finset.not_disjoint_iff.mp hdisj |> fun ⟨x, h1, h2⟩ => ⟨x, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
      have hmeet_rk : matroidRank V (Hcl ∩ Gstar) = 1 := by
        have hge1 := one_le_matroidRank_of_pos_real hvR_pos hvV hmeet
        have hle2 : matroidRank V (Hcl ∩ Gstar) ≤ 2 := hG_rk ▸ matroidRank_mono V Finset.inter_subset_right
        by_contra hne1
        have heq2 : matroidRank V (Hcl ∩ Gstar) = 2 := by omega
        apply hGH; intro x hxG
        have hsm := submodular_subspace_rank V (insert x (Hcl ∩ Gstar)) Hcl
        have h1 : matroidRank V (insert x (Hcl ∩ Gstar)) = 2 := by
          have ha : 2 ≤ matroidRank V (insert x (Hcl ∩ Gstar)) :=
            heq2 ▸ matroidRank_mono V (Finset.subset_insert x (Hcl ∩ Gstar))
          have hb : matroidRank V (insert x (Hcl ∩ Gstar)) ≤ 2 :=
            hG_rk ▸ matroidRank_mono V (Finset.insert_subset hxG Finset.inter_subset_right)
          omega
        have hunion : insert x (Hcl ∩ Gstar) ∪ Hcl = insert x Hcl := by ext y; simp
        have hinter : Hcl ∩ Gstar ⊆ insert x (Hcl ∩ Gstar) ∩ Hcl :=
          Finset.subset_inter (Finset.subset_insert x _) Finset.inter_subset_left
        have hge_int := heq2 ▸ matroidRank_mono V hinter
        have hge_ins := matroidRank_mono V (Finset.subset_insert x Hcl)
        rw [hunion, h1] at hsm
        exact hHcl_flat x (hGF hxG) (by omega)
      have hI_le : ∑ k ∈ Hcl ∩ Gstar, mTerm k ≤ (m1Drop : ℝ) :=
        hsub1_le_m1 (Hcl ∩ Gstar) Finset.inter_subset_right hmeet hmeet_rk
      set A := Hcl \ Gstar
      have hsplit : ∑ k ∈ Hcl, mTerm k = ∑ k ∈ A, mTerm k + ∑ k ∈ Hcl ∩ Gstar, mTerm k := by
        have hunion : A ∪ (Hcl ∩ Gstar) = Hcl := Finset.sdiff_union_inter Hcl Gstar
        have hdisj_ai : Disjoint A (Hcl ∩ Gstar) := Finset.disjoint_sdiff_inter Hcl Gstar
        conv_lhs => rw [← hunion, Finset.sum_union hdisj_ai]
      by_cases hA_emp : A = ∅
      · rw [hsplit, hA_emp, Finset.sum_empty, zero_add]
        have hm1R : (m1Drop : ℝ) ≤ 1 := by exact_mod_cast hm1_le1
        have hrhoR : (2 : ℝ) ≤ (rho : ℝ) := by exact_mod_cast hrho2
        linarith
      · have hA_ne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA_emp
        have hA_base : A.card ≤ maxNonSupSdiffCardSubmod n j s kG rho := by
          unfold maxNonSupSdiffCardSubmod
          split_ifs with hle
          · have hpart2 := (non_superset_flat_card_submodular V hV_dim hvR_pos hvV hGF hHcl_sub_F
              hG_rk (by omega : kG ≤ Gstar.card) rfl).2.1 hmeet
              (by change rho + S.card + 1 ≤ j; omega)
            change A.card + kG + 1 ≤ n + rho - j at hpart2; omega
          · have hdisjA : Disjoint A Gstar := Finset.sdiff_disjoint
            have h1 : A.card + Gstar.card = (A ∪ Gstar).card := (Finset.card_union_of_disjoint hdisjA).symm
            have h2 : (A ∪ Gstar).card ≤ n - s :=
              hF_card ▸ Finset.card_le_card (Finset.union_subset (Finset.sdiff_subset.trans hHcl_sub_F) hGF)
            omega
        have hA_cap : A.card ≤
            (if rho = 2 ∧ useMaxCard = true then min (kG - 1) (maxNonSupSdiffCardSubmod n j s kG rho)
             else if rho = 3 then min (s3Skip - 2) (maxNonSupSdiffCardSubmod n j s kG rho)
             else maxNonSupSdiffCardSubmod n j s kG rho) := by
          have hA_lt_Hcl : A.card + 1 ≤ Hcl.card := by
            have hc : A.card + (Hcl ∩ Gstar).card = Hcl.card := Finset.card_sdiff_add_card_inter Hcl Gstar
            have h1 := hmeet.card_pos; omega
          by_cases h2m : rho = 2 ∧ useMaxCard = true
          · rw [ite_eq_left h2m]
            have hle := hmax2 h2m.2 Hcl hHcl_sub_F h2m.1
            omega
          · rw [ite_eq_right h2m]
            by_cases hr3 : rho = 3
            · simp only [hr3, ↓reduceIte]
              have hlt := hno_big3 (by omega) Hcl hHcl_sub_F hr3
              rw [hr3] at hA_base; omega
            · simp only [hr3, ↓reduceIte]; exact hA_base
        have hns := hns_row.2 (A.card - 1) (by have := hA_ne.card_pos; omega)
        have hadd1 : A.card - 1 + 1 = A.card := by have := hA_ne.card_pos; omega
        rw [hadd1] at hns
        have hA_le := hdisj_sum_le A rho ((rho : ℚ) - m1Drop) Finset.sdiff_disjoint
          (matroidRank_mono V Finset.sdiff_subset) hns.1.1 ⟨hns.1.2, hns.2⟩
        rw [hsplit]; push_cast at hA_le; linarith

end Rank2FlatCellSharpSound

end LonelyRunner.Rank3DeepShiftN3
