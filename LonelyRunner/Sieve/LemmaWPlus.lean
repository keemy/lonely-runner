module

public import Mathlib
public import LonelyRunner.Sieve.TorusRppClosure
public import LonelyRunner.Sieve.FlagGeometry

@[expose] public section

/-!
# Unconditional Lemma W+ (`hasTorusMargins_of_mem_convexHull_bases`)

Proves Z15 Lemma A.2 / Silver Lemma W+ completely unconditionally in Lean 4 using strictly
standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`, and zero `native_decide`:

For every integer-defined subspace `V = LinearMap.ker (TorusRpp.intMatrixEval H)` of `ℝⁿ`
(and hence every integer-spanned subspace and every `contractSubspace V C`), every vector
`ℓ ∈ convexHull ℝ (TorusRpp.matroidBases V)` satisfies `TorusRpp.HasTorusMargins V ℓ`.

## Proof Outline
1. **Orthogonal Complement & Gram-Matrix Leverage Score:**
   Under `weightEquiv a ha`, `U.map (diagLinearMap a)` and `V = ker (intMatrixEval H)` are
   Euclidean orthogonal complements, so
   `1 - leverageScore a ha (U.map (diagLinearMap a)) i = leverageScore a ha V i`.
   Choosing a row-basis matrix `B : Matrix (Fin d) (Fin n) ℝ` of `V` and setting `w i = (a i)⁻¹`,
   `M = B * diagonal w * Bᵀ`, we have `leverageScore a ha V i = w i * (uᵢ ⬝ᵥ M⁻¹.mulVec uᵢ)`.
2. **Cauchy–Binet + Rank-1 Determinant Update:**
   Setting the `i`-th weight to `0` (`M - w i • uᵢ uᵢᵀ`) yields
   `det(M - w i • uᵢ uᵢᵀ) = det M * (1 - w i * (uᵢ ⬝ᵥ M⁻¹.mulVec uᵢ))` on one hand and the
   Cauchy–Binet sum over `d`-subsets `I` with `i ∉ I` on the other. Subtracting gives
   `leverageScore a ha V i = (∑_{I ∋ i} c_I ∏_{k ∈ I} w k) / (∑_I c_I ∏_{k ∈ I} w k)`,
   where `c_I = (det B_I)^2 > 0` iff `I` is a basis of `M(V)`.
3. **Log-Partition Convex Minimization:**
   For any strict convex combination `ℓ = ∑_I λ_I • 1_I` (`λ_I > 0`, `∑ λ_I = 1`) of all bases
   of `M(V)`, the smooth function `Φ(x) = log (∑_I c_I exp(∑_{k ∈ I} x k)) - ∑_k ℓ k * x k`
   is invariant along `Y = {y | ∀ I, ∑_{k ∈ I} y k = ∑_k ℓ k * y k}` and coercive on `Yᗮ`,
   hence attains a global minimum `x*` on `ℝⁿ`. Stationarity `∂Φ/∂xᵢ (x*) = 0` yields
   `leverageScore (fun k => exp (-x* k)) _ V i = ℓ i`, so `HasTorusMargins V ℓ` follows from
   `TorusRpp.hasTorusMargins_ker_of_positive_weights`.
4. **Closure:**
   Every `ℓ ∈ convexHull ℝ (matroidBases V)` is a sequential limit of strict convex combinations
   of all bases, so `TorusRpp.hasTorusMargins_of_tendsto` closes the proof.
-/

namespace LonelyRunner.LemmaWPlus

open scoped RealInnerProductSpace BigOperators Matrix
open LonelyRunner.WeightedRounding
open LonelyRunner.TorusRpp
open LonelyRunner.FlagGeometry

/-! ## §1  Orthogonal Complement & Gram-Matrix Leverage Score -/

section LeverageIdentity

variable {n : ℕ}

private theorem finrank_intRowSpan_add_ker {r : ℕ} (H : Fin r → Fin n → ℤ) :
    Module.finrank ℝ (intRowSpan H) + Module.finrank ℝ (LinearMap.ker (intMatrixEval H)) = n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (intMatrixEval H)
  rw [Module.finrank_pi] at h1
  -- Show `finrank (range (intMatrixEval H)) = finrank (intRowSpan H)` via dual / transpose
  let M : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun j i => (H j i : ℝ)
  have heval : ∀ x : Fin n → ℝ, intMatrixEval H x = M.mulVec x := by
    intro x; ext j; simp [intMatrixEval, M, Matrix.mulVec, dotProduct, mul_comm]
  have hrange : LinearMap.range (intMatrixEval H) = LinearMap.range M.mulVecLin := by
    ext y; simp [LinearMap.mem_range, heval]
  have hrow : intRowSpan H = LinearMap.range Mᵀ.mulVecLin := by
    unfold intRowSpan
    ext x
    simp only [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, M, mul_comm]
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, M, mul_comm]
  have hrank : Module.finrank ℝ (LinearMap.range M.mulVecLin) =
      Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  rw [hrow, ← hrank, ← hrange]
  simpa [Fintype.card_fin] using h1

/-- Under `weightEquiv a ha`, `U.map (diagLinearMap a)` and `V = ker (intMatrixEval H)` are
Euclidean orthogonal complements in `EuclideanSpace ℝ (Fin n)`. -/
theorem weightedSubspace_ker_eq_orthogonal {r : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (H : Fin r → Fin n → ℤ) :
    weightedSubspace a ha (LinearMap.ker (intMatrixEval H)) =
      (weightedSubspace a ha ((intRowSpan H).map (diagLinearMap a)))ᗮ := by
  set V := LinearMap.ker (intMatrixEval H)
  set U := intRowSpan H
  set W := U.map (diagLinearMap a)
  have hle : weightedSubspace a ha V ≤ (weightedSubspace a ha W)ᗮ := by
    intro y hy
    rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro z hz
    rcases Submodule.mem_map.mp hz with ⟨w, hw, rfl⟩
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    change inner ℝ ((weightEquiv a ha) (diagLinearMap a u)) ((weightEquiv a ha) v) = 0
    rw [← wInner_eq_inner a ha]
    have hmem : v ∈ wOrthogonalSubmodule a W := by
      rw [mem_wOrthogonalSubmodule_map_diag ha U v]
      intro u' hu'
      -- `v ∈ ker (intMatrixEval H)` means `∑ i, v i * H j i = 0` for all `j`
      refine Submodule.span_induction (p := fun u' _ => ∑ i : Fin n, v i * u' i = 0) ?_ ?_ ?_ ?_ hu'
      · rintro _ ⟨j, rfl⟩
        have h0 := congrFun (LinearMap.mem_ker.mp hv) j
        simpa [intMatrixEval] using h0
      · simp
      · intro x y _ _ hx hy
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
      · intro c x _ hx
        simp only [Pi.smul_apply, smul_eq_mul]
        have h1 : ∑ i : Fin n, v i * (c * x i) = c * ∑ i : Fin n, v i * x i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [h1, hx, mul_zero]
    rw [wInner_comm]
    exact hmem _ (Submodule.mem_map_of_mem hu)
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hdiag_inj : Function.Injective (diagLinearMap a) := by
    intro x y hxy
    ext i
    have hi := congrFun hxy i
    simp only [diagLinearMap_apply] at hi
    exact mul_left_cancel₀ (ha i).ne' hi
  have hW_dim : Module.finrank ℝ W = Module.finrank ℝ U :=
    (Submodule.equivMapOfInjective (diagLinearMap a) hdiag_inj U).symm.finrank_eq
  have h1 : Module.finrank ℝ (weightedSubspace a ha V) = Module.finrank ℝ V :=
    LinearEquiv.finrank_map_eq (weightEquiv a ha) V
  have h2 : Module.finrank ℝ (weightedSubspace a ha W) = Module.finrank ℝ U := by
    change Module.finrank ℝ (W.map (weightEquiv a ha).toLinearMap) = Module.finrank ℝ U
    rw [LinearEquiv.finrank_map_eq (weightEquiv a ha) W, hW_dim]
  have h3 := Submodule.finrank_add_finrank_orthogonal (weightedSubspace a ha W)
  rw [finrank_euclideanSpace_fin, h2] at h3
  have h4 : Module.finrank ℝ U + Module.finrank ℝ V = n := finrank_intRowSpan_add_ker H
  omega

/-- Complement identity for leverage scores:
`1 - leverageScore a ha ((intRowSpan H).map (diagLinearMap a)) i = leverageScore a ha (ker (intMatrixEval H)) i`. -/
theorem one_sub_leverageScore_eq_ker {r : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (H : Fin r → Fin n → ℤ) (i : Fin n) :
    1 - leverageScore a ha ((intRowSpan H).map (diagLinearMap a)) i =
      leverageScore a ha (LinearMap.ker (intMatrixEval H)) i := by
  set K := weightedSubspace a ha ((intRowSpan H).map (diagLinearMap a))
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  have hV_eq : weightedSubspace a ha (LinearMap.ker (intMatrixEval H)) = Kᗮ :=
    weightedSubspace_ker_eq_orthogonal a ha H
  have hnorm_e : ‖e‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]
    simp [e, EuclideanSpace.single]
  have hsum : K.starProjection e + Kᗮ.starProjection e = e :=
    Submodule.starProjection_add_starProjection_orthogonal e
  have horth : inner ℝ (K.starProjection e) (Kᗮ.starProjection e) = 0 :=
    (Submodule.mem_orthogonal K _).mp (Submodule.starProjection_apply_mem Kᗮ e) _
      (Submodule.starProjection_apply_mem K e)
  have hpyth : ‖K.starProjection e‖ ^ 2 + ‖Kᗮ.starProjection e‖ ^ 2 = ‖e‖ ^ 2 := by
    conv_rhs => rw [← hsum]
    rw [norm_add_sq_real, horth]
    ring
  rw [leverageScore_eq_norm_sq, leverageScore_eq_norm_sq, hV_eq]
  change 1 - ‖K.starProjection e‖ ^ 2 = ‖Kᗮ.starProjection e‖ ^ 2
  linarith

/-- Symmetric positive-definite Gram matrix `M = B * diagonal w * Bᵀ` for a row-basis `B` of `V`
and positive weights `w` has strictly positive determinant. -/
theorem det_weighted_gram_pos {d : ℕ} (B : Matrix (Fin d) (Fin n) ℝ)
    (hB_li : LinearIndependent ℝ (fun r : Fin d => fun i : Fin n => B r i))
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    0 < (B * Matrix.diagonal w * Bᵀ).det := by
  have hpos_qf : ∀ c : Fin d → ℝ, c ≠ 0 → 0 < c ⬝ᵥ (B * Matrix.diagonal w * Bᵀ).mulVec c := by
    intro c hc
    have hcomb_ne : ∑ r : Fin d, c r • (fun i : Fin n => B r i) ≠ 0 := by
      intro h0
      exact hc (funext fun r => Fintype.linearIndependent_iff.mp hB_li c h0 r)
    have hqf : c ⬝ᵥ (B * Matrix.diagonal w * Bᵀ).mulVec c =
        ∑ i : Fin n, w i * (∑ r : Fin d, c r * B r i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply]
      calc ∑ r₁ : Fin d, c r₁ * ∑ r₂ : Fin d,
              (∑ i : Fin n, (∑ k : Fin n, B r₁ k * (if k = i then w k else 0)) * B r₂ i) * c r₂
          = ∑ r₁ : Fin d, ∑ r₂ : Fin d, ∑ i : Fin n,
              w i * (c r₁ * B r₁ i) * (c r₂ * B r₂ i) := by
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₂ _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
        _ = ∑ i : Fin n, ∑ r₁ : Fin d, ∑ r₂ : Fin d,
              w i * (c r₁ * B r₁ i) * (c r₂ * B r₂ i) := by
            trans ∑ r₁ : Fin d, ∑ i : Fin n, ∑ r₂ : Fin d,
                w i * (c r₁ * B r₁ i) * (c r₂ * B r₂ i)
            · exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ i : Fin n, w i * (∑ r : Fin d, c r * B r i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₂ _ => by ring
    -- Wait: let's prove `hqf` directly in one clean step below
    rw [hqf]
    have hex : ∃ i : Fin n, ∑ r : Fin d, c r * B r i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hcomb_ne
      ext i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall i
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hw i₀) (sq_pos_of_ne_zero hi₀)⟩
  -- Use Cauchy–Binet: every term `(∏ w_k) * (det B_I)^2 ≥ 0`, and since `B` has full row rank,
  -- at least one `d × d` minor is nonzero!
  rw [FlagGeometry.det_mul_cauchy_binet (B * Matrix.diagonal w) Bᵀ]
  have hterm : ∀ I : {x // x ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n))},
      ((B * Matrix.diagonal w).submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det *
      (Bᵀ.submatrix (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2) id).det =
      (∏ k ∈ I.1, w k) *
        (B.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det ^ 2 := by
    intro I
    set emb := I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2
    have hsub : (B * Matrix.diagonal w).submatrix id emb =
        B.submatrix id emb * Matrix.diagonal (fun a => w (emb a)) := by
      ext r c
      simp [Matrix.mul_diagonal]
    have htr : (Bᵀ.submatrix emb id) = (B.submatrix id emb)ᵀ := by
      ext r c; rfl
    rw [hsub, htr, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    have hprod : (∏ a : Fin d, w (emb a)) = ∏ k ∈ I.1, w k := by
      have hcard : I.1.card = d := (Finset.mem_powersetCard.mp I.2).2
      rw [← Finset.prod_attach I.1]
      refine Finset.prod_bij (fun a _ => ⟨emb a, Finset.orderEmbOfFin_mem I.1 hcard a⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => emb.injective (congrArg Subtype.val h))
        (fun x _ => ⟨(I.1.orderIsoOfFin hcard).symm x, Finset.mem_univ _,
          Subtype.ext (congrArg Subtype.val ((I.1.orderIsoOfFin hcard).apply_symm_apply x))⟩)
        (fun _ _ => rfl)
    rw [hprod]; ring
  simp_rw [hterm]
  -- Wait: if all terms were 0, then `det (B * diagonal w * Bᵀ) = 0`, contradicting `hpos_qf`!
  have hnn : ∀ I ∈ (Finset.powersetCard d (Finset.univ : Finset (Fin n))).attach,
      0 ≤ (∏ k ∈ I.1, w k) *
        (B.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det ^ 2 := by
    intro I _
    exact mul_nonneg (Finset.prod_nonneg fun k _ => (hw k).le) (sq_nonneg _)
  have hge : 0 ≤ ∑ I ∈ (Finset.powersetCard d (Finset.univ : Finset (Fin n))).attach,
      (∏ k ∈ I.1, w k) *
        (B.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det ^ 2 :=
    Finset.sum_nonneg hnn
  rcases eq_or_lt_of_le hge with heq | hlt
  · exfalso
    have hdet0 : (B * Matrix.diagonal w * Bᵀ).det = 0 := by
      rw [FlagGeometry.det_mul_cauchy_binet (B * Matrix.diagonal w) Bᵀ]
      simp_rw [hterm]
      exact heq.symm
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hpos := hpos_qf c hc_ne
    rw [hc0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  · exact hlt

/-- Gram-matrix formula for `leverageScore a ha V i`:
if `B : Matrix (Fin d) (Fin n) ℝ` has rows forming an `ℝ`-basis of `V`, `w i = (a i)⁻¹`,
and `M = B * diagonal w * Bᵀ`, then
`leverageScore a ha V i = w i * ((fun r => B r i) ⬝ᵥ M⁻¹.mulVec (fun r => B r i))`. -/
theorem leverageScore_eq_quadForm {d : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (V : Submodule ℝ (Fin n → ℝ)) (B : Matrix (Fin d) (Fin n) ℝ)
    (hB_li : LinearIndependent ℝ (fun r : Fin d => fun i : Fin n => B r i))
    (hB_span : Submodule.span ℝ (Set.range fun r : Fin d => fun i : Fin n => B r i) = V)
    (i : Fin n) :
    let w : Fin n → ℝ := fun k => (a k)⁻¹
    let M : Matrix (Fin d) (Fin d) ℝ := B * Matrix.diagonal w * Bᵀ
    let u : Fin d → ℝ := fun r => B r i
    leverageScore a ha V i = w i * (u ⬝ᵥ M⁻¹.mulVec u) := by
  intro w M u
  have hw : ∀ k, 0 < w k := fun k => inv_pos.mpr (ha k)
  have hM_det_pos : 0 < M.det := det_weighted_gram_pos B hB_li w hw
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det_pos.ne'
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_unit
  -- Construct `p ∈ weightedSubspace a ha V` as `weightEquiv a ha (∑ r, c r • B r)` with
  -- `c = (a i)⁻¹/² • M⁻¹ u`, and verify `e_i - p ⊥ weightedSubspace a ha V`!
  set c : Fin d → ℝ := ((Real.sqrt (a i))⁻¹) • M⁻¹.mulVec u
  set v_proj : Fin n → ℝ := fun k => ∑ r : Fin d, c r * B r k
  have hv_mem : v_proj ∈ V := by
    rw [← hB_span]
    have heq : v_proj = ∑ r : Fin d, c r • (fun k : Fin n => B r k) := by
      ext k; simp [v_proj]
    rw [heq]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  set p : EuclideanSpace ℝ (Fin n) := weightEquiv a ha v_proj
  have hp_mem : p ∈ weightedSubspace a ha V := Submodule.mem_map_of_mem hv_mem
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  have hperp : ∀ z ∈ weightedSubspace a ha V, inner ℝ z (e - p) = 0 := by
    intro z hz
    rcases Submodule.mem_map.mp hz with ⟨x, hxV, rfl⟩
    rw [← hB_span] at hxV
    refine Submodule.span_induction
      (p := fun x _ => inner ℝ (weightEquiv a ha x) (e - p) = 0) ?_ ?_ ?_ ?_ hxV
    · rintro _ ⟨r₀, rfl⟩
      rw [inner_sub_right]
      have h1 : inner ℝ (weightEquiv a ha (fun k => B r₀ k)) e = B r₀ i / Real.sqrt (a i) := by
        rw [EuclideanSpace.inner_single_right]
        simp [weightEquiv_apply]
      have h2 : inner ℝ (weightEquiv a ha (fun k => B r₀ k)) p =
          (M.mulVec c) r₀ := by
        dsimp only [p]
        rw [← wInner_eq_inner a ha]
        unfold wInner
        simp only [v_proj, Matrix.mulVec, dotProduct, M, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.transpose_apply]
        calc ∑ k : Fin n, B r₀ k * (∑ r : Fin d, c r * B r k) / a k
            = ∑ r : Fin d, (∑ k : Fin n, B r₀ k * w k * B r k) * c r := by
              have hswap : ∀ k : Fin n,
                  B r₀ k * (∑ r : Fin d, c r * B r k) / a k =
                  ∑ r : Fin d, (B r₀ k * w k * B r k) * c r := fun k => by
                rw [Finset.mul_sum, Finset.sum_div]
                refine Finset.sum_congr rfl fun r _ => ?_
                simp only [w, div_eq_mul_inv]; ring
              simp_rw [hswap]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
          _ = ∑ r : Fin d, (∑ k : Fin n, (∑ j : Fin n, B r₀ j * (if j = k then w j else 0)) * B r k) * c r := by
              refine Finset.sum_congr rfl fun r _ => ?_
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hMc : M.mulVec c = ((Real.sqrt (a i))⁻¹) • u := by
        dsimp only [c]
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
      rw [h1, h2, hMc, Pi.smul_apply, smul_eq_mul]
      dsimp only [u]
      rw [div_eq_inv_mul, sub_self]
    · simp
    · intro x y _ _ hx hy
      rw [map_add, inner_add_left, hx, hy, add_zero]
    · intro t x _ hx
      rw [map_smul, inner_smul_left, hx, mul_zero]
  have hp_eq : (weightedSubspace a ha V).starProjection e = p := by
    have hdiff : (weightedSubspace a ha V).starProjection e - p = 0 := by
      have hmem1 : (weightedSubspace a ha V).starProjection e - p ∈ weightedSubspace a ha V :=
        Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ e) hp_mem
      have hmem2 : (weightedSubspace a ha V).starProjection e - p ∈ (weightedSubspace a ha V)ᗮ := by
        have heq : (weightedSubspace a ha V).starProjection e - p =
            (e - p) - (e - (weightedSubspace a ha V).starProjection e) := by abel
        rw [heq]
        refine Submodule.sub_mem _ ?_ (Submodule.sub_starProjection_mem_orthogonal e)
        rw [Submodule.mem_orthogonal]
        exact hperp
      have h0 : inner ℝ ((weightedSubspace a ha V).starProjection e - p)
          ((weightedSubspace a ha V).starProjection e - p) = 0 :=
        (Submodule.mem_orthogonal _ _).mp hmem2 _ hmem1
      exact inner_self_eq_zero.mp h0
    exact sub_eq_zero.mp hdiff
  unfold leverageScore
  change inner ℝ ((weightedSubspace a ha V).starProjection e) e = _
  rw [hp_eq, EuclideanSpace.inner_single_right]
  simp only [one_mul, conj_trivial, p, weightEquiv_apply, v_proj, c, Pi.smul_apply, smul_eq_mul]
  have hsq : Real.sqrt (a i) * Real.sqrt (a i) = a i := Real.mul_self_sqrt (ha i).le
  calc (∑ r : Fin d, ((Real.sqrt (a i))⁻¹ * (M⁻¹.mulVec u) r) * B r i) / Real.sqrt (a i)
      = ((Real.sqrt (a i))⁻¹ * ∑ r : Fin d, B r i * (M⁻¹.mulVec u) r) / Real.sqrt (a i) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ = w i * (u ⬝ᵥ M⁻¹.mulVec u) := by
        dsimp only [w, u, dotProduct]
        have hpos : 0 < Real.sqrt (a i) := Real.sqrt_pos.mpr (ha i)
        field_simp [hpos.ne', (ha i).ne']
        rw [sq, hsq]; ring

end LeverageIdentity

/-! ## §2  Rank-1 Determinant Update & Cauchy–Binet Leverage Ratio -/

section CauchyBinetLeverage

variable {n : ℕ}

/-- General matrix determinant lemma for an invertible matrix `M`:
`det (M + t • vecMulVec u u) = M.det * (1 + t * (u ⬝ᵥ M⁻¹.mulVec u))`. -/
theorem det_add_smul_vecMulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det)
    (u : Fin d → ℝ) (t : ℝ) :
    (M + t • Matrix.vecMulVec u u).det = M.det * (1 + t * (u ⬝ᵥ M⁻¹.mulVec u)) := by
  let col : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun r _ => t * (M⁻¹.mulVec u) r
  let row : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ c => u c
  have hprod : M * (1 + col * row) = M + t • Matrix.vecMulVec u u := by
    rw [mul_add, mul_one]
    congr 1
    ext r c
    have hmul : (M * (col * row)) r c = ((M * col) * row) r c := by rw [Matrix.mul_assoc]
    rw [hmul, Matrix.mul_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, row, Matrix.of_apply]
    have hMc : (M * col) r 0 = t * u r := by
      rw [Matrix.mul_apply]
      have h1 : ∑ k : Fin d, M r k * col k 0 = t * (M.mulVec (M⁻¹.mulVec u)) r := by
        simp only [col, Matrix.of_apply, Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
    rw [hMc]
    simp [Matrix.vecMulVec_apply]
    ring
  rw [← hprod, Matrix.det_mul, Matrix.det_one_add_mul_comm col row]
  congr 1
  rw [Matrix.det_fin_one]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, col, row, Matrix.of_apply]
  congr 1
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- Exact Cauchy–Binet formula for `det (B * diagonal w * Bᵀ)` for any weights `w : Fin n → ℝ`. -/
theorem det_weighted_gram_eq_cauchy_binet {d : ℕ} (B : Matrix (Fin d) (Fin n) ℝ) (w : Fin n → ℝ) :
    (B * Matrix.diagonal w * Bᵀ).det =
      ∑ I ∈ (Finset.powersetCard d (Finset.univ : Finset (Fin n))).attach,
        (B.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det ^ 2 *
          ∏ k ∈ I.1, w k := by
  rw [FlagGeometry.det_mul_cauchy_binet (B * Matrix.diagonal w) Bᵀ]
  refine Finset.sum_congr rfl fun I _ => ?_
  set emb := I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2
  have hsub : (B * Matrix.diagonal w).submatrix id emb =
      B.submatrix id emb * Matrix.diagonal (fun a => w (emb a)) := by
    ext r c; simp [Matrix.mul_diagonal]
  have htr : Bᵀ.submatrix emb id = (B.submatrix id emb)ᵀ := by ext r c; rfl
  rw [hsub, htr, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  have hprod : (∏ a : Fin d, w (emb a)) = ∏ k ∈ I.1, w k := by
    have hcard : I.1.card = d := (Finset.mem_powersetCard.mp I.2).2
    rw [← Finset.prod_attach I.1]
    refine Finset.prod_bij (fun a _ => ⟨emb a, Finset.orderEmbOfFin_mem I.1 hcard a⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => emb.injective (congrArg Subtype.val h))
      (fun x _ => ⟨(I.1.orderIsoOfFin hcard).symm x, Finset.mem_univ _,
        Subtype.ext (congrArg Subtype.val ((I.1.orderIsoOfFin hcard).apply_symm_apply x))⟩)
      (fun _ _ => rfl)
  rw [hprod]; ring

/-- **Cauchy–Binet Ratio Formula for Leverage Scores:**
For positive weights `a : Fin n → ℝ` (`w k = (a k)⁻¹`), row-basis `B` of `V`, and coordinate `i`:
`leverageScore a ha V i = (∑_{I ∋ i} c_I ∏_{k ∈ I} w k) / (∑_I c_I ∏_{k ∈ I} w k)`. -/
theorem leverageScore_eq_cauchy_binet_ratio {d : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (V : Submodule ℝ (Fin n → ℝ)) (B : Matrix (Fin d) (Fin n) ℝ)
    (hB_li : LinearIndependent ℝ (fun r : Fin d => fun i : Fin n => B r i))
    (hB_span : Submodule.span ℝ (Set.range fun r : Fin d => fun i : Fin n => B r i) = V)
    (i : Fin n) :
    let w : Fin n → ℝ := fun k => (a k)⁻¹
    let P := (Finset.powersetCard d (Finset.univ : Finset (Fin n))).attach
    let c : {x // x ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n))} → ℝ :=
      fun I => (B.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det ^ 2
    leverageScore a ha V i =
      (∑ I ∈ P, if i ∈ I.1 then c I * ∏ k ∈ I.1, w k else 0) /
        (∑ I ∈ P, c I * ∏ k ∈ I.1, w k) := by
  intro w P c
  have hw : ∀ k, 0 < w k := fun k => inv_pos.mpr (ha k)
  set M : Matrix (Fin d) (Fin d) ℝ := B * Matrix.diagonal w * Bᵀ
  set u : Fin d → ℝ := fun r => B r i
  have hM_pos : 0 < M.det := det_weighted_gram_pos B hB_li w hw
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_pos.ne'
  have hM_cb : M.det = ∑ I ∈ P, c I * ∏ k ∈ I.1, w k := det_weighted_gram_eq_cauchy_binet B w
  let w0 : Fin n → ℝ := Function.update w i 0
  have hM0_eq : B * Matrix.diagonal w0 * Bᵀ = M + (-w i) • Matrix.vecMulVec u u := by
    ext r₁ r₂
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, u,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    have hclean : ∀ f : Fin n → ℝ,
        ∑ k : Fin n, (∑ j : Fin n, B r₁ j * (if j = k then f j else 0)) * B r₂ k =
        ∑ k : Fin n, B r₁ k * f k * B r₂ k := fun f =>
      Finset.sum_congr rfl fun k _ => by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hclean w0, hclean w]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun k => B r₁ k * w k * B r₂ k) (Finset.mem_univ i)]
    have hrest : ∑ k ∈ Finset.univ.erase i, B r₁ k * w0 k * B r₂ k =
        ∑ k ∈ Finset.univ.erase i, B r₁ k * w k * B r₂ k :=
      Finset.sum_congr rfl fun k hk => by
        simp [w0, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hrest]
    simp only [w0, Function.update_self]
    ring
  have hdet_sub : M.det - (B * Matrix.diagonal w0 * Bᵀ).det =
      M.det * (w i * (u ⬝ᵥ M⁻¹.mulVec u)) := by
    rw [hM0_eq, det_add_smul_vecMulVec M hM_unit u (-w i)]
    ring
  have hM0_cb : (B * Matrix.diagonal w0 * Bᵀ).det =
      ∑ I ∈ P, if i ∈ I.1 then 0 else c I * ∏ k ∈ I.1, w k := by
    rw [det_weighted_gram_eq_cauchy_binet B w0]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hiI : i ∈ I.1
    · simp only [hiI, ↓reduceIte]
      have h0 : ∏ k ∈ I.1, w0 k = 0 :=
        Finset.prod_eq_zero hiI (by simp [w0])
      rw [h0, mul_zero]
    · simp only [hiI, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ i := fun h => hiI (h ▸ hk)
      simp [w0, Function.update_of_ne hne]
  have hdiff_cb : M.det - (B * Matrix.diagonal w0 * Bᵀ).det =
      ∑ I ∈ P, if i ∈ I.1 then c I * ∏ k ∈ I.1, w k else 0 := by
    rw [hM_cb, hM0_cb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hiI : i ∈ I.1 <;> simp [hiI]
  rw [leverageScore_eq_quadForm a ha V B hB_li hB_span i, ← hM_cb, ← hdiff_cb, hdet_sub]
  change w i * (u ⬝ᵥ M⁻¹.mulVec u) = (M.det * (w i * (u ⬝ᵥ M⁻¹.mulVec u))) / M.det
  rw [mul_div_cancel_left₀ _ hM_pos.ne']

end CauchyBinetLeverage

/-! ## §3  Log-Partition Convex Minimization -/

section LogPartitionMin

variable {n : ℕ}

/-- Smooth log-partition objective `Φ(x) = log (∑_{I ∈ S} c I * exp(∑_{k ∈ I} x k)) - ∑_k ℓ k * x k`. -/
private noncomputable def logPartObj {ι : Type*} (S : Finset ι) (ind : ι → Finset (Fin n))
    (c : ι → ℝ) (ℓ : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.log (∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, x k)) - ∑ k : Fin n, ℓ k * x k

/-- Partial derivative of `logPartObj` along coordinate `i`:
`t ↦ logPartObj (x + t • single i 1)` has derivative
`(∑_{I ∈ S, i ∈ ind I} c I * exp(∑_{k ∈ ind I} x k)) / (∑_{I ∈ S} c I * exp(...)) - ℓ i` at `t = 0`. -/
private theorem hasDerivAt_logPartObj {ι : Type*} (S : Finset ι) (hSne : S.Nonempty)
    (ind : ι → Finset (Fin n)) (c : ι → ℝ) (hc : ∀ I ∈ S, 0 < c I)
    (ℓ x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => logPartObj S ind c ℓ (x + t • (Pi.single i (1 : ℝ) : Fin n → ℝ)))
      ((∑ I ∈ S, if i ∈ ind I then c I * Real.exp (∑ k ∈ ind I, x k) else 0) /
          (∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, x k)) - ℓ i) 0 := by
  let ei : Fin n → ℝ := Pi.single i (1 : ℝ)
  have hZ_pos : 0 < ∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, x k) :=
    Finset.sum_pos (fun I hI => mul_pos (hc I hI) (Real.exp_pos _)) hSne
  have hsum_term : ∀ I ∈ S,
      HasDerivAt (fun t : ℝ => c I * Real.exp (∑ k ∈ ind I, (x + t • ei) k))
        (if i ∈ ind I then c I * Real.exp (∑ k ∈ ind I, x k) else 0) 0 := by
    intro I _
    have hexp_eq : ∀ t : ℝ, ∑ k ∈ ind I, (x + t • ei) k =
        (∑ k ∈ ind I, x k) + if i ∈ ind I then t else 0 := by
      intro t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ei, Pi.single_apply, Finset.sum_add_distrib]
      congr 1
      by_cases hi : i ∈ ind I
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hki : k ≠ i := fun h => hi (h ▸ hk)
        simp [hki]
    have hfun : (fun t : ℝ => c I * Real.exp (∑ k ∈ ind I, (x + t • ei) k)) =
        (fun t : ℝ => c I * Real.exp ((∑ k ∈ ind I, x k) + if i ∈ ind I then t else 0)) := by
      ext t; rw [hexp_eq t]
    rw [hfun]
    by_cases hi : i ∈ ind I
    · simp only [hi, ↓reduceIte]
      have h1 : HasDerivAt (fun t : ℝ => (∑ k ∈ ind I, x k) + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (∑ k ∈ ind I, x k)
      have h2 := (Real.hasDerivAt_exp _).comp 0 h1
      simpa using h2.const_mul (c I)
    · simp only [hi, ↓reduceIte, add_zero]
      exact hasDerivAt_const 0 _
  have hZ_deriv : HasDerivAt
      (fun t : ℝ => ∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, (x + t • ei) k))
      (∑ I ∈ S, if i ∈ ind I then c I * Real.exp (∑ k ∈ ind I, x k) else 0) 0 := by
    simpa using HasDerivAt.fun_sum hsum_term
  have hlog_deriv : HasDerivAt
      (fun t : ℝ => Real.log (∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, (x + t • ei) k)))
      ((∑ I ∈ S, if i ∈ ind I then c I * Real.exp (∑ k ∈ ind I, x k) else 0) /
        (∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, x k))) 0 := by
    have h0 : (∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, (x + (0 : ℝ) • ei) k)) =
        ∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, x k) := by simp
    have hne : (∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, (x + (0 : ℝ) • ei) k)) ≠ 0 := by
      rw [h0]; exact hZ_pos.ne'
    simpa [h0] using hZ_deriv.log hne
  have hlin_eq : (fun t : ℝ => ∑ k : Fin n, ℓ k * (x + t • ei) k) =
      (fun t : ℝ => (∑ k : Fin n, ℓ k * x k) + ℓ i * t) := by
    ext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ei, Pi.single_apply, mul_add,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hlin_deriv : HasDerivAt (fun t : ℝ => ∑ k : Fin n, ℓ k * (x + t • ei) k)
      (ℓ i) 0 := by
    rw [hlin_eq]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (ℓ i)).const_add (∑ k : Fin n, ℓ k * x k)
  unfold logPartObj
  exact hlog_deriv.sub hlin_deriv

private theorem continuous_finset_sum_euclid {α : Type*} {n : ℕ}
    (T : Finset α) (F : α → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ a ∈ T, Continuous (F a)) : Continuous (fun z => ∑ a ∈ T, F a z) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun z => ∑ b ∈ insert a s, F b z) = fun z => F a z + ∑ b ∈ s, F b z := by
      ext z; exact Finset.sum_insert ha
    rw [h1]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private theorem continuous_finset_sup'_euclid {α : Type*} {n : ℕ}
    (T : Finset α) (hT : T.Nonempty) (F : α → EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : ∀ a ∈ T, Continuous (F a)) : Continuous (fun z => T.sup' hT fun a => F a z) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hT).elim
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have h1 : (fun z => (insert a s).sup' (Finset.insert_nonempty a s) fun b => F b z) =
          fun z => max (F a z) (s.sup' hs fun b => F b z) := by
        ext z; exact Finset.sup'_insert hs (fun b => F b z)
      rw [h1]
      exact (hF a (Finset.mem_insert_self a s)).max (ih hs fun b hb => hF b (Finset.mem_insert_of_mem hb))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using hF a (Finset.mem_singleton_self a)

private theorem tendsto_finset_sum_real {α : Type*} {ι : Type*} {l : Filter ι}
    (T : Finset α) (F : α → ι → ℝ) (L : α → ℝ)
    (hF : ∀ a ∈ T, Filter.Tendsto (F a) l (nhds (L a))) :
    Filter.Tendsto (fun m => ∑ a ∈ T, F a m) l (nhds (∑ a ∈ T, L a)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have h1 : (fun m => ∑ b ∈ insert a s, F b m) = fun m => F a m + ∑ b ∈ s, F b m := by
      ext m; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

/-- **Existence of Log-Partition Critical Point for Strict Convex Combinations:**
Given nonempty finite index set `S`, positive weights `c I > 0`, and strict convex combination
`ℓ k = ∑_{I ∈ S, k ∈ ind I} lam I` (`∀ I ∈ S, 0 < lam I`, `∑ I ∈ S, lam I = 1`),
there exists `x : Fin n → ℝ` such that
`(∑_{I ∈ S, i ∈ ind I} c I * exp(∑_{k ∈ ind I} x k)) / (∑_{I ∈ S} c I * exp(∑_{k ∈ ind I} x k)) = ℓ i`
for every `i : Fin n`. -/
private theorem exists_logPart_crit {ι : Type*} (S : Finset ι) (hSne : S.Nonempty)
    (ind : ι → Finset (Fin n)) (c lam : ι → ℝ)
    (hc : ∀ I ∈ S, 0 < c I) (hlam_pos : ∀ I ∈ S, 0 < lam I) (hlam_sum : ∑ I ∈ S, lam I = 1) :
    let ℓ : Fin n → ℝ := fun k => ∑ I ∈ S, if k ∈ ind I then lam I else 0
    ∃ x : Fin n → ℝ, ∀ i : Fin n,
      (∑ I ∈ S, if i ∈ ind I then c I * Real.exp (∑ k ∈ ind I, x k) else 0) /
        (∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, x k)) = ℓ i := by
  intro ℓ
  -- Linear functional `Δ I y = (∑ k ∈ ind I, y k) - (∑ k, ℓ k * y k)`
  let Δ : ι → (Fin n → ℝ) → ℝ := fun I y => (∑ k ∈ ind I, y k) - ∑ k : Fin n, ℓ k * y k
  have hΔ_add : ∀ I x y, Δ I (x + y) = Δ I x + Δ I y := fun I x y => by
    simp only [Δ, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  have hΔ_smul : ∀ I (t : ℝ) x, Δ I (t • x) = t * Δ I x := fun I t x => by
    simp only [Δ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have h1 : ∑ k : Fin n, ℓ k * (t * x k) = t * ∑ k : Fin n, ℓ k * x k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1]; ring
  have hΔ_sum_zero : ∀ y : Fin n → ℝ, ∑ I ∈ S, lam I * Δ I y = 0 := by
    intro y
    have h1 : ∑ I ∈ S, lam I * (∑ k ∈ ind I, y k) = ∑ k : Fin n, ℓ k * y k := by
      simp_rw [Finset.mul_sum]
      have hite : ∀ I ∈ S, ∑ k ∈ ind I, lam I * y k =
          ∑ k : Fin n, (if k ∈ ind I then lam I else 0) * y k := fun I _ => by
        simp only [ite_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext k; simp) fun k _ => rfl
      rw [Finset.sum_congr rfl hite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul]
    simp only [Δ, mul_sub, Finset.sum_sub_distrib, h1, ← Finset.sum_mul, hlam_sum, one_mul, sub_self]
  have hΦ_eq : ∀ x : Fin n → ℝ,
      logPartObj S ind c ℓ x = Real.log (∑ I ∈ S, c I * Real.exp (Δ I x)) := by
    intro x
    have hZ_pos : 0 < ∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, x k) :=
      Finset.sum_pos (fun I hI => mul_pos (hc I hI) (Real.exp_pos _)) hSne
    have hexp_pos : 0 < Real.exp (-(∑ k : Fin n, ℓ k * x k)) := Real.exp_pos _
    have hrew : ∑ I ∈ S, c I * Real.exp (Δ I x) =
        (∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, x k)) * Real.exp (-(∑ k : Fin n, ℓ k * x k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      dsimp only [Δ]
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    rw [hrew, Real.log_mul hZ_pos.ne' hexp_pos.ne', Real.log_exp]
    unfold logPartObj
    ring
  -- Work in EuclideanSpace `E = EuclideanSpace ℝ (Fin n)` via `WithLp.equiv 2 (Fin n → ℝ)`.
  let toE : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  let Y : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := {
    carrier := { y | ∀ I ∈ S, Δ I y.ofLp = 0 }
    zero_mem' := fun I _ => by simp [Δ]
    add_mem' := fun hx hy I hI => by
      rw [WithLp.ofLp_add, hΔ_add, hx I hI, hy I hI, add_zero]
    smul_mem' := fun t _ hx I hI => by
      rw [WithLp.ofLp_smul, hΔ_smul, hx I hI, mul_zero]
  }
  have hΦ_inv_Y : ∀ (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)), y ∈ Y →
      logPartObj S ind c ℓ (x + y.ofLp) = logPartObj S ind c ℓ x := by
    intro x y hy
    rw [hΦ_eq, hΦ_eq]
    congr 1
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [hΔ_add, hy I hI, add_zero]
  -- Define `f : Yᗮ → ℝ` by `f z = logPartObj ... z.1.ofLp`
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z => logPartObj S ind c ℓ z.ofLp
  have hf_cont : Continuous f := by
    dsimp only [f]
    have hZ_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) =>
        ∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, z.ofLp k)) :=
      continuous_finset_sum_euclid S _ fun I _ =>
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_finset_sum_euclid (ind I) _ fun k _ => (PiLp.continuous_apply 2 _ k)))
    have hZ_ne : ∀ z : EuclideanSpace ℝ (Fin n),
        (∑ I ∈ S, c I * Real.exp (∑ k ∈ ind I, z.ofLp k)) ≠ 0 := fun z =>
      (Finset.sum_pos (fun I hI => mul_pos (hc I hI) (Real.exp_pos _)) hSne).ne'
    have hlin_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) =>
        ∑ k : Fin n, ℓ k * z.ofLp k) :=
      continuous_finset_sum_euclid Finset.univ _ fun k _ =>
        continuous_const.mul (PiLp.continuous_apply 2 _ k)
    exact (hZ_cont.log hZ_ne).sub hlin_cont
  -- Coercivity on `Yᗮ`: `max_{I ∈ S} Δ I z > 0` for all `z ∈ Yᗮ` with `‖z‖ = 1`
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z => S.sup' hSne (fun I => Δ I z.ofLp)
  have hg_pos_sphere : ∀ z : EuclideanSpace ℝ (Fin n), z ∈ Yᗮ → ‖z‖ = 1 → 0 < g z := by
    intro z hzY hzn
    by_contra hle
    push Not at hle
    have hall_le : ∀ I ∈ S, Δ I z.ofLp ≤ 0 := fun I hI =>
      (Finset.le_sup' (fun I => Δ I z.ofLp) hI).trans hle
    have hall_zero : ∀ I ∈ S, Δ I z.ofLp = 0 := by
      intro I hI
      by_contra hne
      have hlt : Δ I z.ofLp < 0 := lt_of_le_of_ne (hall_le I hI) hne
      have hneg : ∑ J ∈ S, lam J * Δ J z.ofLp < 0 :=
        Finset.sum_neg' (fun J hJ => mul_nonpos_of_nonneg_of_nonpos (hlam_pos J hJ).le (hall_le J hJ))
          ⟨I, hI, mul_neg_of_pos_of_neg (hlam_pos I hI) hlt⟩
      linarith [hΔ_sum_zero z.ofLp]
    have hz_in_Y : z ∈ Y := hall_zero
    have hz0 : z = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal Y z).mp hzY z hz_in_Y)
    rw [hz0, norm_zero] at hzn
    norm_num at hzn
  -- Global minimizer on `Yᗮ`
  have hex_min_orth : ∃ z₀ ∈ Yᗮ, ∀ z ∈ Yᗮ, f z₀ ≤ f z := by
    by_cases htriv : ∀ z ∈ Yᗮ, z = 0
    · refine ⟨0, Submodule.zero_mem _, fun z hz => ?_⟩
      rw [htriv z hz]
    · push Not at htriv
      rcases htriv with ⟨z₁, hz₁_mem, hz₁_ne⟩
      let S_unit : Set (EuclideanSpace ℝ (Fin n)) := (Yᗮ : Set _) ∩ Metric.sphere 0 1
      have hS_compact : IsCompact S_unit :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_left
          (Yᗮ.isClosed_of_finiteDimensional)
      have hS_ne : S_unit.Nonempty := by
        refine ⟨(‖z₁‖⁻¹) • z₁, Yᗮ.smul_mem _ hz₁_mem, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₁_ne)]
      have hg_cont : Continuous g := by
        dsimp only [g]
        refine continuous_finset_sup'_euclid S hSne (fun I z => Δ I z.ofLp) fun I _ => ?_
        have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin n) => ∑ k ∈ ind I, z.ofLp k) :=
          continuous_finset_sum_euclid (ind I) _ fun k _ => PiLp.continuous_apply 2 _ k
        have h2 : Continuous (fun z : EuclideanSpace ℝ (Fin n) => ∑ k : Fin n, ℓ k * z.ofLp k) :=
          continuous_finset_sum_euclid Finset.univ _ fun k _ =>
            continuous_const.mul (PiLp.continuous_apply 2 _ k)
        exact h1.sub h2
      obtain ⟨u_min, hu_mem, hu_min⟩ := hS_compact.exists_isMinOn hS_ne hg_cont.continuousOn
      set δ : ℝ := g u_min
      have hδ_pos : 0 < δ := hg_pos_sphere u_min hu_mem.1 (by simpa [Metric.mem_sphere] using hu_mem.2)
      -- Lower bound on `f z` for `z ∈ Yᗮ`
      set c_min : ℝ := S.inf' hSne c
      have hc_min_pos : 0 < c_min := by
        rcases Finset.exists_mem_eq_inf' hSne c with ⟨I, hI, hEq⟩
        rw [show c_min = c I from hEq]; exact hc I hI
      have hf_lower : ∀ z ∈ Yᗮ, Real.log c_min + δ * ‖z‖ ≤ f z := by
        intro z hz
        by_cases hz0 : z = 0
        · subst hz0
          rw [norm_zero, mul_zero, add_zero]
          dsimp only [f]
          rw [hΦ_eq]
          rcases hSne with ⟨I₀, hI₀⟩
          refine Real.log_le_log hc_min_pos ?_
          have h1 : c_min ≤ c I₀ * Real.exp (Δ I₀ (0 : EuclideanSpace ℝ (Fin n)).ofLp) := by
            have h0 : Δ I₀ (0 : EuclideanSpace ℝ (Fin n)).ofLp = 0 := by simp [Δ]
            rw [h0, Real.exp_zero, mul_one]
            exact Finset.inf'_le c hI₀
          exact h1.trans (Finset.single_le_sum
            (f := fun I => c I * Real.exp (Δ I (0 : EuclideanSpace ℝ (Fin n)).ofLp))
            (fun I hI => (mul_pos (hc I hI) (Real.exp_pos _)).le) hI₀)
        · have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          let u : EuclideanSpace ℝ (Fin n) := (‖z‖⁻¹) • z
          have hu_in : u ∈ S_unit := ⟨Yᗮ.smul_mem _ hz, by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ hzn_pos.ne']⟩
          have hδ_le : δ ≤ g u := hu_min hu_in
          rcases Finset.exists_mem_eq_sup' hSne (fun I => Δ I u.ofLp) with ⟨Istar, hIstar, hIstar_eq⟩
          have hΔ_ge : δ * ‖z‖ ≤ Δ Istar z.ofLp := by
            have hscale : Δ Istar z.ofLp = ‖z‖ * Δ Istar u.ofLp := by
              have hz_eq : z = ‖z‖ • u := by
                simp only [u, smul_smul, mul_inv_cancel₀ hzn_pos.ne', one_smul]
              conv_lhs => rw [hz_eq]
              exact hΔ_smul Istar ‖z‖ u.ofLp
            rw [hscale, ← hIstar_eq]
            nlinarith
          have hterm_ge : c_min * Real.exp (δ * ‖z‖) ≤
              ∑ I ∈ S, c I * Real.exp (Δ I z.ofLp) := by
            have h1 : c_min * Real.exp (δ * ‖z‖) ≤ c Istar * Real.exp (Δ Istar z.ofLp) :=
              mul_le_mul (Finset.inf'_le c hIstar) (Real.exp_le_exp.mpr hΔ_ge)
                (Real.exp_pos _).le (hc Istar hIstar).le
            exact h1.trans (Finset.single_le_sum
              (f := fun I => c I * Real.exp (Δ I z.ofLp))
              (fun I hI => (mul_pos (hc I hI) (Real.exp_pos _)).le) hIstar)
          dsimp only [f]
          rw [hΦ_eq]
          have hlog := Real.log_le_log (mul_pos hc_min_pos (Real.exp_pos _)) hterm_ge
          rwa [Real.log_mul hc_min_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      set R : ℝ := max 1 ((f 0 - Real.log c_min) / δ + 1)
      let B_R : Set (EuclideanSpace ℝ (Fin n)) := (Yᗮ : Set _) ∩ Metric.closedBall 0 R
      have hB_compact : IsCompact B_R :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).inter_left
          (Yᗮ.isClosed_of_finiteDimensional)
      have h0_in_B : (0 : EuclideanSpace ℝ (Fin n)) ∈ B_R :=
        ⟨Submodule.zero_mem _, Metric.mem_closedBall_self (le_trans zero_le_one (le_max_left _ _))⟩
      obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hB_compact.exists_isMinOn ⟨0, h0_in_B⟩ hf_cont.continuousOn
      refine ⟨z₀, hz₀_mem.1, fun z hz => ?_⟩
      by_cases hzn : ‖z‖ ≤ R
      · exact hz₀_min ⟨hz, by simpa [Metric.mem_closedBall, dist_zero_right] using hzn⟩
      · push Not at hzn
        have hfz0 : f z₀ ≤ f 0 := hz₀_min h0_in_B
        have hR_ge : (f 0 - Real.log c_min) / δ + 1 ≤ R := le_max_right _ _
        have hlow := hf_lower z hz
        have hmul : f 0 - Real.log c_min < δ * ‖z‖ := by
          have h1 : (f 0 - Real.log c_min) / δ < ‖z‖ := by linarith
          rw [mul_comm]
          exact (div_lt_iff₀ hδ_pos).mp h1
        linarith
  -- Upgrade to a global minimizer on all of `Fin n → ℝ` via orthogonal decomposition `E = Y ⊕ Yᗮ`!
  rcases hex_min_orth with ⟨z₀, _, hz₀_min⟩
  have hglobal : ∀ x : Fin n → ℝ, logPartObj S ind c ℓ z₀.ofLp ≤ logPartObj S ind c ℓ x := by
    intro x
    let e := toE x
    have hdecomp : Y.starProjection e + Yᗮ.starProjection e = e :=
      Submodule.starProjection_add_starProjection_orthogonal e
    have hxe : x = (Yᗮ.starProjection e).ofLp + (Y.starProjection e).ofLp := by
      ext k
      have hk := congrFun (congrArg WithLp.ofLp hdecomp) k
      have hek : e.ofLp k = x k := rfl
      simp only [WithLp.ofLp_add, Pi.add_apply] at hk ⊢
      linarith
    rw [hxe, hΦ_inv_Y _ (Y.starProjection e) (Submodule.starProjection_apply_mem Y e)]
    exact hz₀_min (Yᗮ.starProjection e) (Submodule.starProjection_apply_mem Yᗮ e)
  refine ⟨z₀.ofLp, fun i => ?_⟩
  let ei : Fin n → ℝ := Pi.single i (1 : ℝ)
  have hmin_t : IsLocalMin (fun t : ℝ => logPartObj S ind c ℓ (z₀.ofLp + t • ei)) 0 :=
    Filter.Eventually.of_forall fun t => by
      dsimp only
      have h0 : z₀.ofLp + (0 : ℝ) • ei = z₀.ofLp := by rw [zero_smul, add_zero]
      rw [h0]
      exact hglobal (z₀.ofLp + t • ei)
  have hderiv0 := hmin_t.hasDerivAt_eq_zero (hasDerivAt_logPartObj S hSne ind c hc ℓ z₀.ofLp i)
  linarith

end LogPartitionMin

/-! ## §4  Main Lemma W+ & Integer-Span / Contraction Wrappers -/

section MainLemmaWPlus

variable {n : ℕ}

/-- Characterization of `{0, 1}` matroid bases `b ∈ matroidBases V` in terms of `d × d` minors
of a row-basis matrix `B : Matrix (Fin d) (Fin n) ℝ` of `V`. -/
private theorem mem_matroidBases_iff_det_ne_zero {d : ℕ}
    (V : Submodule ℝ (Fin n → ℝ)) (B : Matrix (Fin d) (Fin n) ℝ)
    (hB_li : LinearIndependent ℝ (fun r : Fin d => fun i : Fin n => B r i))
    (hB_span : Submodule.span ℝ (Set.range fun r : Fin d => fun i : Fin n => B r i) = V)
    (b : Fin n → ℝ) :
    b ∈ matroidBases V ↔
      ∃ I : {x // x ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n))},
        (B.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det ≠ 0 ∧
        b = fun i => if i ∈ I.1 then (1 : ℝ) else 0 := by
  classical
  have hV_dim : Module.finrank ℝ V = d := by
    rw [← hB_span, finrank_span_eq_card hB_li, Fintype.card_fin]
  have hrk_univ : matroidRank V Finset.univ = d := by
    unfold matroidRank
    let e : (Fin n → ℝ) ≃ₗ[ℝ] (↥(Finset.univ : Finset (Fin n)) → ℝ) := {
      toFun := restrictToF Finset.univ
      invFun := fun y i => y ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    change Module.finrank ℝ (V.map e.toLinearMap) = d
    rw [LinearEquiv.finrank_map_eq e V, hV_dim]
  -- Helper: `matroidRank V I = d ↔ (B.submatrix id emb).det ≠ 0` for `I.card = d`
  have hrk_iff_det : ∀ (I : Finset (Fin n)) (hI : I.card = d),
      matroidRank V I = d ↔ (B.submatrix id (I.orderEmbOfFin hI)).det ≠ 0 := by
    intro I hI
    set emb := I.orderEmbOfFin hI
    let f : (I → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := {
      toFun := fun y a => y ⟨emb a, Finset.orderEmbOfFin_mem I hI a⟩
      invFun := fun z x => z ((I.orderIsoOfFin hI).symm x)
      left_inv := fun y => by
        ext x
        change y ⟨(I.orderIsoOfFin hI ((I.orderIsoOfFin hI).symm x)).1, _⟩ = y x
        simp
      right_inv := fun z => by
        ext a
        change z ((I.orderIsoOfFin hI).symm (I.orderIsoOfFin hI a)) = z a
        simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    have hmap_eq : (V.map (restrictToF I)).map f.toLinearMap =
        Submodule.span ℝ (Set.range fun r : Fin d => fun a : Fin d => B r (emb a)) := by
      rw [← hB_span, Submodule.map_span, Submodule.map_span]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨r, by ext a; rfl⟩
      · rintro ⟨r, rfl⟩
        exact ⟨r, by ext a; rfl⟩
    have hrk_eq : matroidRank V I =
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun r : Fin d => fun a : Fin d => B r (emb a))) := by
      unfold matroidRank
      rw [← LinearEquiv.finrank_map_eq f, hmap_eq]
    rw [hrk_eq]
    constructor
    · intro hdim
      have htop : Submodule.span ℝ (Set.range fun r : Fin d => fun a : Fin d => B r (emb a)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hdim, Module.finrank_pi, Fintype.card_fin])
      have hli : LinearIndependent ℝ (fun r : Fin d => fun a : Fin d => B r (emb a)) :=
        linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq htop.symm)
          (by rw [Module.finrank_pi, Fintype.card_fin])
      intro hdet0
      rcases Matrix.exists_vecMul_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hv_eq⟩
      apply hv_ne
      ext r
      refine Fintype.linearIndependent_iff.mp hli v ?_ r
      ext a
      have ha := congrFun hv_eq a
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha
    · intro hdet
      have hli : LinearIndependent ℝ (fun r : Fin d => fun a : Fin d => B r (emb a)) := by
        rw [Fintype.linearIndependent_iff]
        intro v hv
        by_contra hne
        push Not at hne
        have hv_ne : v ≠ 0 := by
          intro h0; rcases hne with ⟨r, hr⟩; exact hr (congrFun h0 r)
        have hvm : v ᵥ* B.submatrix id emb = 0 := by
          ext a
          have ha := congrFun hv a
          simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha
        exact hdet (Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hv_ne, hvm⟩)
      rw [finrank_span_eq_card hli, Fintype.card_fin]
  constructor
  · rintro ⟨hb01, hb_rk, hb_sum⟩
    let I : Finset (Fin n) := Finset.univ.filter fun i => b i = 1
    have hb_eq : b = fun i => if i ∈ I then (1 : ℝ) else 0 := by
      ext i
      rcases hb01 i with h0 | h1
      · have hi : i ∉ I := by simp [I, h0]
        simp [h0, hi]
      · have hi : i ∈ I := by simp [I, h1]
        simp [h1, hi]
    have hI_card_R : (I.card : ℝ) = (d : ℝ) := by
      rw [← hrk_univ, ← hb_sum, hb_eq]
      simp
    have hI_card : I.card = d := Nat.cast_injective hI_card_R
    have hI_mem : I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩
    have hI_rk : matroidRank V I = d := by
      have hge : (d : ℝ) ≤ (matroidRank V I : ℝ) := by
        have hsumI : ∑ i ∈ I, b i = (d : ℝ) := by
          rw [hb_eq]; simp [hI_card]
        linarith [hb_rk I]
      have hge_nat : d ≤ matroidRank V I := by exact_mod_cast hge
      have hle_nat : matroidRank V I ≤ d := hI_card ▸ matroidRank_le_card V I
      omega
    exact ⟨⟨I, hI_mem⟩, (hrk_iff_det I hI_card).mp hI_rk, hb_eq⟩
  · rintro ⟨I, hdet, rfl⟩
    have hI_card : I.1.card = d := (Finset.mem_powersetCard.mp I.2).2
    have hI_rk : matroidRank V I.1 = d := (hrk_iff_det I.1 hI_card).mpr hdet
    refine ⟨fun i => by by_cases h : i ∈ I.1 <;> simp [h], fun F => ?_, ?_⟩
    · have hsum_F : (∑ i ∈ F, if i ∈ I.1 then (1 : ℝ) else 0) = ((F ∩ I.1).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
      rw [hsum_F]
      -- `matroidRank V (F ∩ I.1) = (F ∩ I.1).card` because `I.1` is independent!
      have hind : matroidRank V (F ∩ I.1) = (F ∩ I.1).card := by
        have hsub := submodular_subspace_rank V (F ∩ I.1) (I.1 \ (F ∩ I.1))
        have hunion : (F ∩ I.1) ∪ (I.1 \ (F ∩ I.1)) = I.1 :=
          Finset.union_sdiff_of_subset Finset.inter_subset_right
        have hinter : (F ∩ I.1) ∩ (I.1 \ (F ∩ I.1)) = ∅ := Finset.inter_sdiff_self _ _
        rw [hunion, hinter, matroidRank_empty, hI_rk, add_zero] at hsub
        have hle1 := matroidRank_le_card V (F ∩ I.1)
        have hle2 := matroidRank_le_card V (I.1 \ (F ∩ I.1))
        have hcard : (F ∩ I.1).card + (I.1 \ (F ∩ I.1)).card = d := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, hunion, hI_card]
        omega
      have hmono : matroidRank V (F ∩ I.1) ≤ matroidRank V F :=
        matroidRank_mono V Finset.inter_subset_left
      exact_mod_cast (hind ▸ hmono)
    · rw [hrk_univ]
      simp [hI_card]

/-- **Unconditional Lemma W+ (`hasTorusMargins_of_mem_convexHull_bases`):**
For any integer constraint matrix `H : Fin r → Fin n → ℤ` and `V = ker (intMatrixEval H)`,
every `ℓ ∈ convexHull ℝ (matroidBases V)` satisfies `HasTorusMargins V ℓ`. -/
theorem hasTorusMargins_of_mem_convexHull_bases {r : ℕ}
    (H : Fin r → Fin n → ℤ)
    {ℓ : Fin n → ℝ}
    (hℓ : ℓ ∈ convexHull ℝ (matroidBases (LinearMap.ker (intMatrixEval H)))) :
    HasTorusMargins (LinearMap.ker (intMatrixEval H)) ℓ := by
  classical
  set V := LinearMap.ker (intMatrixEval H)
  set d := Module.finrank ℝ V
  let bV : Module.Basis (Fin d) ℝ V := Module.finBasisOfFinrankEq ℝ V rfl
  let B : Matrix (Fin d) (Fin n) ℝ := Matrix.of fun j i => (bV j).1 i
  have hB_li : LinearIndependent ℝ (fun j : Fin d => fun i : Fin n => B j i) := by
    have hli := bV.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    apply hli c
    apply Subtype.ext
    simpa [Submodule.coe_sum, SetLike.val_smul, B] using hc
  have hB_span : Submodule.span ℝ (Set.range fun j : Fin d => fun i : Fin n => B j i) = V := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (bV j).2
    · intro x hx
      have hrepr := bV.sum_repr ⟨x, hx⟩
      have hval := congrArg Subtype.val hrepr
      simp only [Submodule.coe_sum, SetLike.val_smul] at hval
      rw [← hval]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let P := (Finset.powersetCard d (Finset.univ : Finset (Fin n))).attach
  let c : {x // x ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n))} → ℝ :=
    fun I => (B.submatrix id (I.1.orderEmbOfFin (Finset.mem_powersetCard.mp I.2).2)).det ^ 2
  let S : Finset {x // x ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n))} :=
    P.filter fun I => c I ≠ 0
  have hc_pos : ∀ I ∈ S, 0 < c I := fun I hI =>
    lt_of_le_of_ne (sq_nonneg _) (Finset.mem_filter.mp hI).2.symm
  have hSne : S.Nonempty := by
    have hpos := det_weighted_gram_pos B hB_li (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
    rw [det_weighted_gram_eq_cauchy_binet] at hpos
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ I ∈ P, c I * ∏ _k ∈ I.1, (1 : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun I hI => ?_
      have hnot : I ∉ S := hemp ▸ Finset.notMem_empty I
      have hc0 : c I = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hI, hne⟩)
      simp [hc0]
    simp only [Finset.prod_const_one, mul_one] at hpos h0
    dsimp only [c, P] at h0
    linarith
  -- Every strict convex combination of `S` satisfies `HasTorusMargins V`!
  have hstrict : ∀ lam : {x // x ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n))} → ℝ,
      (∀ I ∈ S, 0 < lam I) → (∑ I ∈ S, lam I = 1) →
      HasTorusMargins V (fun k => ∑ I ∈ S, if k ∈ I.1 then lam I else 0) := by
    intro lam hlam_pos hlam_sum
    obtain ⟨x, hx⟩ := exists_logPart_crit S hSne (fun I => I.1) c lam hc_pos hlam_pos hlam_sum
    let a : Fin n → ℝ := fun k => Real.exp (-x k)
    have ha : ∀ k, 0 < a k := fun k => Real.exp_pos _
    have hmar := hasTorusMargins_ker_of_positive_weights a ha H
    have heq : (fun k => 1 - leverageScore a ha ((intRowSpan H).map (diagLinearMap a)) k) =
        (fun k => ∑ I ∈ S, if k ∈ I.1 then lam I else 0) := by
      ext i
      rw [one_sub_leverageScore_eq_ker a ha H i,
        leverageScore_eq_cauchy_binet_ratio a ha V B hB_li hB_span i]
      have hw_eq : ∀ k : Fin n, (a k)⁻¹ = Real.exp (x k) := fun k => by
        simp [a, Real.exp_neg]
      have hprod_eq : ∀ I : {x // x ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n))},
          (∏ k ∈ I.1, (a k)⁻¹) = Real.exp (∑ k ∈ I.1, x k) := fun I => by
        simp_rw [hw_eq, Real.exp_sum]
      have hnum : (∑ I ∈ P, if i ∈ I.1 then c I * ∏ k ∈ I.1, (a k)⁻¹ else 0) =
          ∑ I ∈ S, if i ∈ I.1 then c I * Real.exp (∑ k ∈ I.1, x k) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hc0 : c I = 0
        · simp [hc0]
        · simp [hc0, hprod_eq I]
      have hden : (∑ I ∈ P, c I * ∏ k ∈ I.1, (a k)⁻¹) =
          ∑ I ∈ S, c I * Real.exp (∑ k ∈ I.1, x k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hc0 : c I = 0
        · simp [hc0]
        · simp [hc0, hprod_eq I]
      change (∑ I ∈ P, if i ∈ I.1 then c I * ∏ k ∈ I.1, (a k)⁻¹ else 0) /
          (∑ I ∈ P, c I * ∏ k ∈ I.1, (a k)⁻¹) = _
      rw [hnum, hden]
      exact hx i
    rwa [heq] at hmar
  -- Write `ℓ` as a nonneg convex combination of `S`
  have hmb_eq : matroidBases V = (fun I : {x // x ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n))} =>
      fun k => if k ∈ I.1 then (1 : ℝ) else 0) '' (S : Set _) := by
    ext b
    rw [mem_matroidBases_iff_det_ne_zero V B hB_li hB_span b]
    simp only [Set.mem_image, Finset.mem_coe, S, Finset.mem_filter, P, Finset.mem_attach, true_and,
      c, ne_eq, sq_eq_zero_iff]
    constructor
    · rintro ⟨I, hdet, rfl⟩; exact ⟨I, hdet, rfl⟩
    · rintro ⟨I, hdet, rfl⟩; exact ⟨I, hdet, rfl⟩
  rw [hmb_eq, convexHull_eq] at hℓ
  rcases hℓ with ⟨ι, t, w_c, z_c, hw_nn, hw_sum, hz_mem, hℓ_eq⟩
  -- Pull `z_c` back to indices in `S`
  choose idx hidx_mem hidx_eq using fun j (hj : j ∈ t) => hz_mem j hj
  let μ : {x // x ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n))} → ℝ :=
    fun I => ∑ j ∈ t.attach, if idx j.1 j.2 = I then w_c j.1 else 0
  have hμ_nn : ∀ I ∈ S, 0 ≤ μ I := fun I _ =>
    Finset.sum_nonneg fun j _ => by split_ifs; exact hw_nn j.1 j.2; exact le_rfl
  have hμ_sum : ∑ I ∈ S, μ I = 1 := by
    dsimp only [μ]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ t.attach, (∑ I ∈ S, if idx j.1 j.2 = I then w_c j.1 else 0) = w_c j.1 := by
      intro j _
      rw [Finset.sum_ite_eq S (idx j.1 j.2)]
      exact ite_eq_left_iff.mpr fun h => (h (Finset.mem_coe.mp (hidx_mem j.1 j.2))).elim
    rw [Finset.sum_congr rfl hinner, Finset.sum_attach t w_c, hw_sum]
  have hℓ_rep : ∀ k : Fin n, ℓ k = ∑ I ∈ S, if k ∈ I.1 then μ I else 0 := by
    intro k
    rw [← hℓ_eq, Finset.centerMass_eq_of_sum_1 t z_c hw_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, μ]
    rw [← Finset.sum_attach t (fun j => w_c j * z_c j k)]
    calc ∑ j ∈ t.attach, w_c j.1 * z_c j.1 k
        = ∑ j ∈ t.attach, ∑ I ∈ S,
            if k ∈ I.1 then (if idx j.1 j.2 = I then w_c j.1 else 0) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hidx_eq j.1 j.2]
          by_cases hk : k ∈ (idx j.1 j.2).1
          · simp only [hk, ↓reduceIte, mul_one]
            rw [Finset.sum_eq_single (idx j.1 j.2)]
            · simp [hk]
            · intro I _ hne; simp [hne.symm]
            · intro hnot; exact (hnot (hidx_mem j.1 j.2)).elim
          · simp only [hk, ↓reduceIte, mul_zero]
            symm
            refine Finset.sum_eq_zero fun I _ => ?_
            split_ifs with h1 h2
            · subst h2; exact (hk h1).elim
            · rfl
            · rfl
      _ = ∑ I ∈ S, if k ∈ I.1 then ∑ j ∈ t.attach, if idx j.1 j.2 = I then w_c j.1 else 0 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases hk : k ∈ I.1 <;> simp [hk]
  -- Approximate `μ` by strict positive weights `lam_m I = (1 - ε_m) * μ I + ε_m / |S|`
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  have hε_bounds : ∀ m : ℕ, 0 < ε m ∧ ε m < 1 := fun m => by
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    refine ⟨div_pos one_pos hpos, ?_⟩
    rw [div_lt_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let p : ℕ → Fin n → ℝ := fun m k =>
    ∑ I ∈ S, if k ∈ I.1 then (1 - ε m) * μ I + ε m / (S.card : ℝ) else 0
  have hp_mar : ∀ m : ℕ, HasTorusMargins V (p m) := fun m => by
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    refine hstrict (fun I => (1 - ε m) * μ I + ε m / (S.card : ℝ)) ?_ ?_
    · intro I hI
      have h1 : 0 ≤ (1 - ε m) * μ I :=
        mul_nonneg (sub_nonneg.mpr (hε_bounds m).2.le) (hμ_nn I hI)
      have h2 : 0 < ε m / (S.card : ℝ) := div_pos (hε_bounds m).1 hcard_pos
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ_sum, mul_one,
        Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
      ring
  have hp_tend : Filter.Tendsto p Filter.atTop (nhds ℓ) := by
    rw [tendsto_pi_nhds]
    intro k
    rw [hℓ_rep k]
    have hε_zero : Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) := by
      have h1 : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 2)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp h1
      simpa [ε, one_div] using h2
    refine tendsto_finset_sum_real S
      (fun I m => if k ∈ I.1 then (1 - ε m) * μ I + ε m / (S.card : ℝ) else 0)
      (fun I => if k ∈ I.1 then μ I else 0) fun I _ => ?_
    by_cases hk : k ∈ I.1
    · simp only [hk, ↓reduceIte]
      have h1 : Filter.Tendsto (fun m => (1 - ε m) * μ I + ε m / (S.card : ℝ)) Filter.atTop
          (nhds ((1 - 0) * μ I + 0 / (S.card : ℝ))) :=
        ((tendsto_const_nhds.sub hε_zero).mul_const (μ I)).add
          (hε_zero.div_const (S.card : ℝ))
      simpa using h1
    · simp only [hk, ↓reduceIte]
      exact tendsto_const_nhds
  exact hasTorusMargins_of_tendsto H p ℓ hp_mar hp_tend

/-- Every integer-spanned subspace `span_ℝ { (B j · : ℝ) }` of `ℝⁿ` equals `ker (intMatrixEval H)`
for some integer matrix `H : Fin r → Fin n → ℤ`. -/
theorem exists_intMatrixEval_ker_eq_span {d : ℕ} (B : Fin d → Fin n → ℤ) :
    ∃ (r : ℕ) (H : Fin r → Fin n → ℤ),
      Submodule.span ℝ (Set.range fun j : Fin d => fun i : Fin n => (B j i : ℝ)) =
        LinearMap.ker (intMatrixEval H) := by
  classical
  -- Rational linear map `B_Q : (Fin n → ℚ) →ₗ[ℚ] (Fin d → ℚ)`, `x ↦ (j ↦ ∑ i, B j i * x i)`
  let BQ : (Fin n → ℚ) →ₗ[ℚ] (Fin d → ℚ) := {
    toFun := fun x j => ∑ i : Fin n, (B j i : ℚ) * x i
    map_add' := fun x y => by ext j; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  }
  let KQ := LinearMap.ker BQ
  let r := Module.finrank ℚ KQ
  let bK : Module.Basis (Fin r) ℚ KQ := Module.finBasisOfFinrankEq ℚ KQ rfl
  -- Clear denominators of each basis vector `bK l` to obtain integer rows `H l`
  let D : Fin r → ℕ := fun l => ∏ i : Fin n, ((bK l).1 i).den
  have hD_pos : ∀ l, 0 < D l := fun l => Finset.prod_pos fun i _ => ((bK l).1 i).pos
  let H : Fin r → Fin n → ℤ := fun l i =>
    ((bK l).1 i).num * ((D l / ((bK l).1 i).den : ℕ) : ℤ)
  have hH_eq : ∀ (l : Fin r) (i : Fin n), (H l i : ℚ) = (D l : ℚ) * (bK l).1 i := by
    intro l i
    set q : ℚ := (bK l).1 i
    have hdvd : q.den ∣ D l := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hmul : ((D l / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D l : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq_num : (q.num : ℚ) = q * (q.den : ℚ) :=
      (div_eq_iff hden_ne).mp (Rat.num_div_den q)
    calc (H l i : ℚ)
        = (q.num : ℚ) * ((D l / q.den : ℕ) : ℚ) := by dsimp only [H, q]; push_cast; rfl
      _ = q * ((q.den : ℚ) * ((D l / q.den : ℕ) : ℚ)) := by rw [hq_num, mul_assoc]
      _ = (D l : ℚ) * q := by rw [mul_comm (q.den : ℚ), hmul, mul_comm]
  have hH_orth_B : ∀ (l : Fin r) (j : Fin d), ∑ i : Fin n, (B j i : ℝ) * (H l i : ℝ) = 0 := by
    intro l j
    have h0Q : ∑ i : Fin n, (B j i : ℚ) * (bK l).1 i = 0 :=
      congrFun (LinearMap.mem_ker.mp (bK l).2) j
    have h1Q : ∑ i : Fin n, (B j i : ℚ) * (H l i : ℚ) = 0 := by
      simp_rw [hH_eq]
      have hpull : ∑ i : Fin n, (B j i : ℚ) * ((D l : ℚ) * (bK l).1 i) =
          (D l : ℚ) * ∑ i : Fin n, (B j i : ℚ) * (bK l).1 i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, h0Q, mul_zero]
    have h1R : ((∑ i : Fin n, (B j i : ℚ) * (H l i : ℚ) : ℚ) : ℝ) = 0 := by
      rw [h1Q, Rat.cast_zero]
    simpa [Rat.cast_sum, Rat.cast_mul] using h1R
  refine ⟨r, H, ?_⟩
  set V := Submodule.span ℝ (Set.range fun j : Fin d => fun i : Fin n => (B j i : ℝ))
  have hle : V ≤ LinearMap.ker (intMatrixEval H) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change (fun i : Fin n => (B j i : ℝ)) ∈ LinearMap.ker (intMatrixEval H)
    rw [LinearMap.mem_ker]
    ext l
    exact hH_orth_B l j
  apply Submodule.eq_of_le_of_finrank_eq hle
  -- Helper: any `ℚ`-linearly independent family in `Fin n → ℚ` stays `ℝ`-linearly independent!
  have hli_Q_to_R : ∀ {k : ℕ} (v : Fin k → Fin n → ℚ),
      LinearIndependent ℚ v → LinearIndependent ℝ (fun j i => (v j i : ℝ)) := by
    intro k v hv
    let W := Submodule.span ℚ (Set.range v)
    let bW : Module.Basis (Fin k) ℚ W := Module.Basis.span hv
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
    let pW : (Fin n → ℚ) →ₗ[ℚ] W := W.projectionOnto U hU
    let L : (Fin n → ℚ) →ₗ[ℚ] (Fin k → ℚ) := (bW.equivFun.toLinearMap).comp pW
    have hLv : ∀ j : Fin k, L (v j) = Pi.single j 1 := by
      intro j
      have hvW : v j ∈ W := Submodule.subset_span ⟨j, rfl⟩
      have hp : pW (v j) = ⟨v j, hvW⟩ := Submodule.projectionOnto_apply_left hU ⟨v j, hvW⟩
      have hbj : (⟨v j, hvW⟩ : W) = bW j := (Module.Basis.span_apply hv j).symm
      change bW.equivFun (pW (v j)) = Pi.single j 1
      rw [hp, hbj]
      ext j'
      simp [Pi.single_apply, eq_comm]
    let A : Fin k → Fin n → ℚ := fun j' i => L (Pi.single i (1 : ℚ)) j'
    have hdotQ : ∀ j j' : Fin k, ∑ i : Fin n, v j i * A j' i = if j = j' then 1 else 0 := by
      intro j j'
      have hdecomp : v j = ∑ i : Fin n, v j i • (Pi.single i (1 : ℚ) : Fin n → ℚ) := by
        ext i'; simp [Finset.sum_apply, Pi.single_apply]
      have h1 : L (v j) j' = ∑ i : Fin n, v j i * A j' i := by
        conv_lhs => rw [hdecomp, map_sum]
        simp [Finset.sum_apply, map_smul, A]
      rw [← h1, hLv j, Pi.single_apply]
      by_cases h : j = j' <;> simp [h, eq_comm]
    rw [Fintype.linearIndependent_iff]
    intro c hc j'
    have hsum0 : ∑ i : Fin n, (∑ j : Fin k, c j * (v j i : ℝ)) * (A j' i : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      rw [hi, zero_mul]
    have hswap : ∑ i : Fin n, (∑ j : Fin k, c j * (v j i : ℝ)) * (A j' i : ℝ) =
        ∑ j : Fin k, c j * (∑ i : Fin n, (v j i : ℝ) * (A j' i : ℝ)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hswap] at hsum0
    have hdotR : ∀ j : Fin k, ∑ i : Fin n, (v j i : ℝ) * (A j' i : ℝ) = if j = j' then 1 else 0 := by
      intro j
      have hcast : ((∑ i : Fin n, v j i * A j' i : ℚ) : ℝ) = ((if j = j' then (1 : ℚ) else 0 : ℚ) : ℝ) :=
        congrArg Rat.cast (hdotQ j j')
      simpa [Rat.cast_sum, Rat.cast_mul, apply_ite] using hcast
    simp_rw [hdotR] at hsum0
    simpa [mul_ite, mul_one, mul_zero] using hsum0
  -- 1) `H` rows are `ℚ`-LI, hence `ℝ`-LI, so `finrank_ℝ (intRowSpan H) = r`
  have hHQ_li : LinearIndependent ℚ (fun l : Fin r => fun i : Fin n => (H l i : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ l : Fin r, (c l * (D l : ℚ)) • (bK l).1 = 0 := by
      ext i
      have hi := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hH_eq] at hi ⊢
      simpa [mul_assoc] using hi
    have h0 : ∀ l, c l * (D l : ℚ) = 0 := by
      have hli := bK.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      apply hli (fun l => c l * (D l : ℚ))
      apply Subtype.ext
      simpa [Submodule.coe_sum, SetLike.val_smul] using hc'
    intro l
    have hDl : (D l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hD_pos l).ne'
    exact (mul_eq_zero.mp (h0 l)).resolve_right hDl
  have hHR_li : LinearIndependent ℝ (fun l : Fin r => fun i : Fin n => (H l i : ℝ)) := by
    have := hli_Q_to_R (fun l i => (H l i : ℚ)) hHQ_li
    simpa using this
  have hHR_dim : Module.finrank ℝ (intRowSpan H) = r := by
    unfold intRowSpan
    rw [finrank_span_eq_card hHR_li, Fintype.card_fin]
  -- 2) `finrank_ℝ V ≥ finrank_ℚ (span_ℚ rows(B)) = finrank_ℚ (range BQ) = n - r`
  let VQ : Submodule ℚ (Fin n → ℚ) :=
    Submodule.span ℚ (Set.range fun j : Fin d => fun i : Fin n => (B j i : ℚ))
  set m := Module.finrank ℚ VQ
  let bVQ : Module.Basis (Fin m) ℚ VQ := Module.finBasisOfFinrankEq ℚ VQ rfl
  have hVQ_li : LinearIndependent ℝ (fun k : Fin m => fun i : Fin n => ((bVQ k).1 i : ℝ)) :=
    hli_Q_to_R (fun k => (bVQ k).1) (by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hli := bVQ.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      apply hli c
      apply Subtype.ext
      simpa [Submodule.coe_sum, SetLike.val_smul] using hc)
  have hVQ_le_V : Submodule.span ℝ (Set.range fun k : Fin m => fun i : Fin n => ((bVQ k).1 i : ℝ)) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hmem : (bVQ k).1 ∈ VQ := (bVQ k).2
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩
    have hrepr : (fun i : Fin n => ((bVQ k).1 i : ℝ)) =
        ∑ j : Fin d, (c j : ℝ) • (fun i : Fin n => (B j i : ℝ)) := by
      ext i
      have hi := congrFun hc i
      have hcast := congrArg (Rat.cast : ℚ → ℝ) hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_intCast] at hcast ⊢
      exact hcast.symm
    change (fun i : Fin n => ((bVQ k).1 i : ℝ)) ∈ V
    rw [hrepr]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hV_ge_m : m ≤ Module.finrank ℝ V := by
    have h1 := Submodule.finrank_mono hVQ_le_V
    rwa [finrank_span_eq_card hVQ_li, Fintype.card_fin] at h1
  -- And `m = finrank_ℚ (range BQ) = n - r` via `Matrix.rank_transpose` over `ℚ`!
  let MQ : Matrix (Fin d) (Fin n) ℚ := Matrix.of fun j i => (B j i : ℚ)
  have hBQ_eq : BQ = MQ.mulVecLin := by
    ext x j; simp [BQ, MQ, Matrix.mulVec, dotProduct]
  have hVQ_eq : VQ = LinearMap.range MQᵀ.mulVecLin := by
    ext x
    simp only [VQ, Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, by ext i; simp [MQ, Matrix.mulVec, dotProduct, mul_comm]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, by ext i; simp [MQ, Matrix.mulVec, dotProduct, mul_comm]⟩
  have hm_eq : m = Module.finrank ℚ (LinearMap.range MQ.mulVecLin) := by
    change Module.finrank ℚ VQ = Module.finrank ℚ (LinearMap.range MQ.mulVecLin)
    rw [hVQ_eq, Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  have hdim_Q := LinearMap.finrank_range_add_finrank_ker BQ
  rw [Module.finrank_pi, Fintype.card_fin, hBQ_eq] at hdim_Q
  have hker_dim := finrank_intRowSpan_add_ker H
  rw [hHR_dim] at hker_dim
  have hle_dim : Module.finrank ℝ V ≤ Module.finrank ℝ (LinearMap.ker (intMatrixEval H)) :=
    Submodule.finrank_mono hle
  change Module.finrank ℚ (LinearMap.range MQ.mulVecLin) + r = n at hdim_Q
  omega

/-- Contracting any coordinate set `C` preserves being `ker (intMatrixEval H')` for an integer
matrix `H'`. -/
theorem exists_intMatrixEval_ker_eq_contractSubspace {r : ℕ} (H : Fin r → Fin n → ℤ)
    (C : Finset (Fin n)) :
    ∃ (r' : ℕ) (H' : Fin r' → Fin n → ℤ),
      contractSubspace (LinearMap.ker (intMatrixEval H)) C = LinearMap.ker (intMatrixEval H') := by
  classical
  let emb := C.orderEmbOfFin rfl
  let H' : Fin (r + C.card) → Fin n → ℤ := fun j =>
    if h : j.1 < r then H ⟨j.1, h⟩
    else Pi.single (emb ⟨j.1 - r, by omega⟩) 1
  refine ⟨r + C.card, H', ?_⟩
  ext x
  simp only [mem_contractSubspace, LinearMap.mem_ker]
  constructor
  · rintro ⟨hxH, hxC⟩
    ext j
    simp only [intMatrixEval, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, H']
    split_ifs with hj
    · exact congrFun hxH ⟨j.1, hj⟩
    · set idx : Fin n := emb ⟨j.1 - r, by omega⟩
      have hidx_C : idx ∈ C := Finset.orderEmbOfFin_mem C rfl _
      rw [Finset.sum_eq_single idx]
      · simp [hxC idx hidx_C]
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact (hnot (Finset.mem_univ idx)).elim
  · intro hx
    refine ⟨?_, ?_⟩
    · ext j
      have hj := congrFun hx ⟨j.1, by omega⟩
      simp only [intMatrixEval, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, H', j.isLt,
        ↓reduceDIte] at hj ⊢
      exact hj
    · intro i hiC
      let a : Fin C.card := (C.orderIsoOfFin rfl).symm ⟨i, hiC⟩
      have ha_eq : emb a = i := by
        change (C.orderIsoOfFin rfl ((C.orderIsoOfFin rfl).symm ⟨i, hiC⟩)).1 = i
        simp
      have hj := congrFun hx ⟨r + a.1, by omega⟩
      simp only [intMatrixEval, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, H',
        show ¬ (r + a.1 < r) by omega, ↓reduceDIte, show r + a.1 - r = a.1 by omega] at hj
      have hidx : emb ⟨a.1, a.2⟩ = i := ha_eq
      rw [hidx] at hj
      rw [Finset.sum_eq_single i] at hj
      · simpa using hj
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim

/-- **Unconditional Lemma W+ for Integer-Spanned Subspaces:**
If `V = span_ℝ { (B j · : ℝ) }` is spanned by integer vectors, then every
`ℓ ∈ convexHull ℝ (matroidBases V)` satisfies `HasTorusMargins V ℓ`. -/
theorem hasTorusMargins_of_intSpan_mem_convexHull_bases {d : ℕ} (B : Fin d → Fin n → ℤ)
    {ℓ : Fin n → ℝ}
    (hℓ : ℓ ∈ convexHull ℝ (matroidBases
      (Submodule.span ℝ (Set.range fun j : Fin d => fun i : Fin n => (B j i : ℝ))))) :
    HasTorusMargins
      (Submodule.span ℝ (Set.range fun j : Fin d => fun i : Fin n => (B j i : ℝ))) ℓ := by
  obtain ⟨r, H, hEq⟩ := exists_intMatrixEval_ker_eq_span B
  rw [hEq] at hℓ ⊢
  exact hasTorusMargins_of_mem_convexHull_bases H hℓ

/-- **Unconditional Lemma W+ for Contracted Integer-Spanned Subspaces (`contractSubspace V C`):** -/
theorem hasTorusMargins_of_contract_intSpan_mem_convexHull_bases {d : ℕ} (B : Fin d → Fin n → ℤ)
    (C : Finset (Fin n)) {ℓ : Fin n → ℝ}
    (hℓ : ℓ ∈ convexHull ℝ (matroidBases
      (contractSubspace
        (Submodule.span ℝ (Set.range fun j : Fin d => fun i : Fin n => (B j i : ℝ))) C))) :
    HasTorusMargins
      (contractSubspace
        (Submodule.span ℝ (Set.range fun j : Fin d => fun i : Fin n => (B j i : ℝ))) C) ℓ := by
  obtain ⟨r, H, hEq⟩ := exists_intMatrixEval_ker_eq_span B
  obtain ⟨r', H', hEq'⟩ := exists_intMatrixEval_ker_eq_contractSubspace H C
  rw [hEq, hEq'] at hℓ ⊢
  exact hasTorusMargins_of_mem_convexHull_bases H' hℓ

end MainLemmaWPlus

end LonelyRunner.LemmaWPlus
