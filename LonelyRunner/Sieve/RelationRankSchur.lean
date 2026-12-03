module

public import LonelyRunner.Sieve.RelationRank
public import LonelyRunner.Sieve.RelationRankLow
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Relation-Rank Tier A+ Speed-Product Bounds (`k = 15..19`, `n = 14..18`)

Incorporates the sharpest reusable geometric and arithmetic methods from Allikvere
(`doi:10.5281/zenodo.23304361`) and Toner (`doi:10.5281/zenodo.23552885`) into
pure-kernel Lean 4 proofs using strictly `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`:

1. **Section 1 — Schur-Complement Shape Factor (`det_gram_schur_bound` + weighted AM-GM):**
   Appending the normalized speed vector `u` to the relation matrix `H` replaces the
   weighted energy `E₂ = ∑ uᵢ²/qᵢ` and `r` dropped weights `q₁..qᵣ` with `S₂ = ∑ uᵢ²`
   and `r + 1` dropped weights, gaining `+2.0..+3.4` nats at every rank via a 10-line
   weighted AM-GM + 1D calculus certificate (no Bernstein polynomials needed).
2. **Section 2 — Parity & Full-Support Lemmas (`exists_full_row_index_basis`,
   `greedy_at_most_one_full_odd`):**
   Bounds the saturated Gram determinant on union support `a` by `(a - 1)^r` (even `a`)
   or `a (a - 2)^{r - 1}` (odd `a`), and proves any greedy odd basis on odd union
   support `a` contains at most one row of full weight `a`.
3. **Section 3 — Support-Prefix Gain `γ(r, a)` (`affine_density_bound`, `support_clearance`,
   `weighted_flag_bound_of_dual_sublattice_support`, `weighted_flag_bound_of_dual_sublattice_center`):**
   Barthe log-det variational proof + Edmonds matroid greedy + `ProductBound.prod_ge_of_prefix_and_ratio_le`
   to lift prefix bounds `B_j → B_{j+1}` for `j ≥ n + 2 - a`, plus equal-margin center points.
4. **Section 4 — Small-Support Exact Bounds (`(4,5)`, `(4,6)`, and `mod-4` Two-Triple Lemma).**
5. **Section 5 — Upgraded Unconditional Bounds, Tightened Prime Lists (`k = 15..19`),
   Thresholds, and Drop-In Assemblers (`posInt_{fourteen..eighteen}_rr2_of_primeDivs`).**
-/

namespace LonelyRunner

open scoped BigOperators Matrix

/-! ### Section 1: Schur-Complement Shape Factor (`det_gram_schur_bound` + Weighted AM-GM) -/

section SchurShape

/-- **Schur-Complement Gram–Energy Inequality (Allikvere Lemma `schur-shape`):**
If `H : Matrix (Fin r) (Fin n) ℝ` has linearly independent rows orthogonal to a positive
vector `u : Fin n → ℝ`, and `q : Fin n → ℝ` is positive with every `(r + 1)`-subset
product `∏_{j ∈ I} q j ≤ Qmax`, then
$$\det(H \operatorname{diag}(q) H^T) \cdot \left(\sum_i u_i^2\right)
  \le \left(\sum_i \frac{u_i^2}{q_i}\right) \cdot Q_{\max} \cdot \det(H H^T).$$ -/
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
  -- Step 1: `G` is positive definite, hence invertible and `0 ≤ G.det`.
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
  -- Step 2: Build the augmented `(r + 1) × n` block matrix `A = [H; uᵀ]`.
  let A : Matrix (Fin r ⊕ Fin 1) (Fin n) ℝ := Matrix.of fun s i =>
    match s with
    | Sum.inl a => H a i
    | Sum.inr _ => u i
  -- Compute `(A * Aᵀ).det = (H * Hᵀ).det * S2`.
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
  -- Step 3: Block-triangular Schur factorization of `(A * diag q) * Aᵀ`.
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
  -- Step 4: Weighted Cauchy–Schwarz `S2^2 ≤ E2 * ∑ q_i w_i^2`.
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
  -- Step 5: Reindex `A` to `Fin (r + 1)` and apply `det_gram_weighted_le` (Cauchy–Binet).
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
      simp only [A', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hCB : ((A * Matrix.diagonal q) * Aᵀ).det ≤ Qmax * (A * Aᵀ).det := by
    rw [← hdet_eq1, ← hdet_eq2]
    exact det_gram_weighted_le A' q (fun i => le_of_lt (hq_pos i)) Qmax hQmax
  -- Step 6: Combine `G.det * S2^2 ≤ E2 * det(AQAᵀ) ≤ E2 * Qmax * det(HHᵀ) * S2`, cancel `S2 > 0`.
  have hmain : G.det * S2 * S2 ≤ E2 * Qmax * (H * Hᵀ).det * S2 := by
    calc G.det * S2 * S2 = G.det * S2 ^ 2 := by ring
      _ ≤ G.det * (E2 * (∑ i : Fin n, q i * w i ^ 2)) :=
            mul_le_mul_of_nonneg_left hCS hG_det_nn
      _ = E2 * (G.det * (∑ i : Fin n, q i * w i ^ 2)) := by ring
      _ = E2 * ((A * Matrix.diagonal q) * Aᵀ).det := by rw [hdet_AQA]
      _ ≤ E2 * (Qmax * (A * Aᵀ).det) := mul_le_mul_of_nonneg_left hCB (le_of_lt hE2_pos)
      _ = E2 * Qmax * (H * Hᵀ).det * S2 := by rw [hdet_AAt]; ring
  exact le_of_mul_le_mul_right hmain hS2_pos

/-- Monotonicity helper: if `f` is continuous on `[a, b]` and has derivative `≤ 0` on `(a, b)`,
then `f b ≤ f a`. -/
private theorem antitone_of_deriv_nonpos_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnonpos : ∀ x ∈ Set.Ioo a b, f' x ≤ 0) : f b ≤ f a := by
  have hmono : MonotoneOn (fun x => -f x) (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont.neg
      (fun x hx => ((hderiv x (by simpa [interior_Icc] using hx)).neg).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' : x ∈ Set.Ioo a b := by simpa [interior_Icc] using hx
        have hd : HasDerivAt (fun t => -f t) (-f' x) x := (hderiv x hx').neg
        rw [hd.deriv]; linarith [hnonpos x hx'])
  have := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  linarith

/-- Monotonicity helper: if `f` is continuous on `[a, b]` and has derivative `≥ 0` on `(a, b)`,
then `f a ≤ f b`. -/
private theorem monotone_of_deriv_nonneg_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  have hmono : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
      (fun x hx => (hderiv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' : x ∈ Set.Ioo a b := by simpa [interior_Icc] using hx
        rw [(hderiv x hx').deriv]; exact hnonneg x hx')
  exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-- **1D Calculus Bound for Schur AM-GM:**
For `0 < p < 1`, `0 < L < U < 1` bracketing the interior local maximum of
`h(z) = z^p / shapeQ z` (`poly(L) > 0`, `poly(U) < 0`, `(2 - p) U ≤ 1 - p`), and
any upper bound `B ≥ max(1/2, U^p / shapeQ L)`, we have `z^p / shapeQ z ≤ B`
for EVERY `z ∈ (0, 1]`. -/
theorem rpow_div_shapeQ_le {p L U B : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hL0 : 0 < L) (hLU : L < U) (hU1 : U < 1)
    (hpolyL : 0 < (2 - p) * L ^ 2 - 2 * (1 - p) * L + p)
    (hpolyU : (2 - p) * U ^ 2 - 2 * (1 - p) * U + p < 0)
    (hU_vert : (2 - p) * U ≤ 1 - p)
    (hB_half : (1 : ℝ) / 2 ≤ B)
    (hB_LU : U ^ p / shapeQ L ≤ B) :
    ∀ z : ℝ, 0 < z → z ≤ 1 → z ^ p / shapeQ z ≤ B := by
  let poly : ℝ → ℝ := fun z => (2 - p) * z ^ 2 - 2 * (1 - p) * z + p
  let h : ℝ → ℝ := fun z => z ^ p / shapeQ z
  have hq_pos : ∀ z : ℝ, 0 < z → z ≤ 1 → 0 < shapeQ z := fun z hz0 hz1 => by
    unfold shapeQ; nlinarith
  have hq_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → shapeQ a ≤ shapeQ b := fun ha hab hb => by
    unfold shapeQ; nlinarith
  have hh_deriv : ∀ z : ℝ, 0 < z → z ≤ 1 →
      HasDerivAt h (z ^ (p - 1) * poly z / shapeQ z ^ 2) z := by
    intro z hz0 hz1
    have hq_ne : shapeQ z ≠ 0 := ne_of_gt (hq_pos z hz0 hz1)
    have h1 : HasDerivAt (fun t : ℝ => t ^ p) (p * z ^ (p - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hz0))
    have h2 : HasDerivAt shapeQ (2 - 2 * z) z := by
      unfold shapeQ
      have hd : HasDerivAt (fun t : ℝ => 1 + 2 * t - t ^ 2) (0 + 2 * 1 - 2 * z ^ (2 - 1)) z :=
        ((hasDerivAt_const z (1 : ℝ)).add ((hasDerivAt_id z).const_mul 2)).sub (hasDerivAt_pow 2 z)
      simpa using hd
    have hdiv := h1.div h2 hq_ne
    convert hdiv using 1
    have hzp : z ^ p = z ^ (p - 1) * z := by
      rw [← Real.rpow_add_one (ne_of_gt hz0)]; ring_nf
    rw [hzp]
    unfold shapeQ poly
    field_simp [hq_ne]
    ring
  have hh_cont_pos : ∀ {a b : ℝ}, 0 < a → b ≤ 1 → ContinuousOn h (Set.Icc a b) := fun ha hb => by
    intro x hx
    exact (hh_deriv x (lt_of_lt_of_le ha hx.1) (le_trans hx.2 hb)).continuousAt.continuousWithinAt
  have h_on_LU : ∀ z : ℝ, L ≤ z → z ≤ U → h z ≤ B := by
    intro z hLz hzU
    have hz0 : 0 < z := lt_of_lt_of_le hL0 hLz
    have hz1 : z ≤ 1 := le_trans hzU (le_of_lt hU1)
    have hnum : z ^ p ≤ U ^ p := Real.rpow_le_rpow (le_of_lt hz0) hzU (le_of_lt hp0)
    have hden : shapeQ L ≤ shapeQ z := hq_mono (le_of_lt hL0) hLz hz1
    have hqL_pos : 0 < shapeQ L := hq_pos L hL0 (le_of_lt (lt_trans hLU hU1))
    calc h z = z ^ p / shapeQ z := rfl
      _ ≤ U ^ p / shapeQ L :=
          div_le_div₀ (Real.rpow_nonneg (le_of_lt (lt_trans hL0 hLU)) p) hnum hqL_pos hden
      _ ≤ B := hB_LU
  intro z hz0 hz1
  by_cases hzL : z ≤ L
  · -- Case 1: `0 < z ≤ L`. On `[z, L]`, `poly` is decreasing (since `(2-p)t ≤ (2-p)L < 1-p`),
    -- so `poly t ≥ poly L > 0` ⇒ `h` is increasing ⇒ `h z ≤ h L ≤ B`.
    have hle : h z ≤ h L := monotone_of_deriv_nonneg_Icc hzL
      (hh_cont_pos hz0 (le_of_lt (lt_trans hLU hU1)))
      (fun t ht => hh_deriv t (lt_trans hz0 ht.1) (le_trans (le_of_lt ht.2) (le_of_lt (lt_trans hLU hU1))))
      (fun t ht => by
        have ht0 : 0 < t := lt_trans hz0 ht.1
        have hpt : 0 < poly t := by
          have hdiff : poly t - poly L = (L - t) * (2 * (1 - p) - (2 - p) * (L + t)) := by
            dsimp [poly]; ring
          have h1 : 0 < L - t := sub_pos.mpr ht.2
          have h2 : 0 < 2 * (1 - p) - (2 - p) * (L + t) := by nlinarith [ht.2, hLU, hU_vert]
          linarith [mul_pos h1 h2]
        exact div_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt ht0) _) (le_of_lt hpt)) (sq_nonneg _))
    exact le_trans hle (h_on_LU L le_rfl (le_of_lt hLU))
  · push Not at hzL
    by_cases hzU : z ≤ U
    · -- Case 2: `L < z ≤ U`.
      exact h_on_LU z (le_of_lt hzL) hzU
    · -- Case 3: `U < z ≤ 1`.
      -- `h` attains its maximum on compact `[U, 1]` at some `z*`. Any interior max `z* ∈ (U, 1)`
      -- has `poly(z*) = 0`, which by strict convexity of `poly` and `poly(U) < 0` forces `poly < 0`
      -- on `(U, z*)`, so `h(z*) ≤ h(U)` (in fact `<`), contradicting strict or giving `h(z*) ≤ h(U)`!
      push Not at hzU
      have hU0 : 0 < U := lt_trans hL0 hLU
      obtain ⟨zstar, hzstar_mem, hzstar_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨U, Set.left_mem_Icc.mpr (le_of_lt hU1)⟩
          (hh_cont_pos hU0 le_rfl)
      have hz_le : h z ≤ h zstar := hzstar_max ⟨le_of_lt hzU, hz1⟩
      suffices hstar_le : h zstar ≤ B from le_trans hz_le hstar_le
      by_cases hzu : zstar = U
      · rw [hzu]; exact h_on_LU U (le_of_lt hLU) le_rfl
      · by_cases hz1' : zstar = 1
        · rw [hz1']
          have h1 : h 1 = 1 / 2 := by
            dsimp [h]; unfold shapeQ; rw [Real.one_rpow]; norm_num
          rw [h1]; exact hB_half
        · -- Interior point `zstar ∈ (U, 1)`: Fermat's theorem gives `poly zstar = 0`!
          have hz_oo : zstar ∈ Set.Ioo U 1 :=
            ⟨lt_of_le_of_ne hzstar_mem.1 (Ne.symm hzu), lt_of_le_of_ne hzstar_mem.2 hz1'⟩
          have hloc : IsLocalMax h zstar :=
            hzstar_max.isLocalMax (Icc_mem_nhds hz_oo.1 hz_oo.2)
          have hderiv0 : zstar ^ (p - 1) * poly zstar / shapeQ zstar ^ 2 = 0 := by
            have hd := hh_deriv zstar (lt_trans hU0 hz_oo.1) (le_of_lt hz_oo.2)
            rw [← hd.deriv]
            exact hloc.deriv_eq_zero
          have hpoly_star : poly zstar = 0 := by
            have hqne : shapeQ zstar ^ 2 ≠ 0 :=
              pow_ne_zero 2 (ne_of_gt (hq_pos zstar (lt_trans hU0 hz_oo.1) (le_of_lt hz_oo.2)))
            have hrne : zstar ^ (p - 1) ≠ 0 :=
              ne_of_gt (Real.rpow_pos_of_pos (lt_trans hU0 hz_oo.1) _)
            rcases mul_eq_zero.mp (div_eq_zero_iff.mp hderiv0 |>.resolve_right hqne) with h0 | h0
            · exact absurd h0 hrne
            · exact h0
          -- Convexity of `poly` (`2 - p > 0`), `poly U < 0`, `poly zstar = 0` ⇒ `poly t ≤ 0` on `(U, zstar)`!
          have hpoly_neg : ∀ t ∈ Set.Ioo U zstar, poly t ≤ 0 := by
            intro t ht
            have hlen : 0 < zstar - U := sub_pos.mpr hz_oo.1
            have hconv : poly t = ((zstar - t) / (zstar - U)) * poly U +
                ((t - U) / (zstar - U)) * poly zstar - (2 - p) * (zstar - t) * (t - U) := by
              dsimp [poly]; field_simp [ne_of_gt hlen]; ring
            rw [hconv, hpoly_star, mul_zero, add_zero]
            have h1 : ((zstar - t) / (zstar - U)) * poly U ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos
                (div_nonneg (sub_nonneg.mpr (le_of_lt ht.2)) (le_of_lt hlen)) (le_of_lt hpolyU)
            have h2 : 0 ≤ (2 - p) * (zstar - t) * (t - U) :=
              mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr (le_of_lt ht.2)))
                (sub_nonneg.mpr (le_of_lt ht.1))
            linarith
          have hle_U : h zstar ≤ h U := antitone_of_deriv_nonpos_Icc (le_of_lt hz_oo.1)
            (hh_cont_pos hU0 (le_of_lt hz_oo.2))
            (fun t ht => hh_deriv t (lt_trans hU0 ht.1) (le_of_lt (lt_trans ht.2 hz_oo.2)))
            (fun t ht => div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos
                (Real.rpow_nonneg (le_of_lt (lt_trans hU0 ht.1)) _) (hpoly_neg t ht))
              (sq_nonneg _))
          exact le_trans hle_U (h_on_LU U (le_of_lt hLU) le_rfl)

/-- **Certified Rational Schur AM-GM Bound (`schur_amgm_cert`):**
Pure-kernel 3-step `QPair` verifier proving
$$H \cdot \left(\prod_{i=0}^{n-1} u_i\right)^{2/n}
  \le \left(\sum_{i=0}^{n-1} u_i^2\right) \prod_{j=0}^{n-2-r} \operatorname{shapeQ}(u_{r+1+j})$$
for ALL `u : Fin n → ℝ` with `u 0 = 1` and `0 < u i ≤ 1`. -/
theorem schur_amgm_cert {n r K Hnum Hden Lnum Lden Unum Uden qLnum qLden Bnum Bden Bmnum Bmden : ℕ}
    (hn : 3 ≤ n) (hr : 1 ≤ r) (hr_lt : r < n - 1) (hK : 2 ≤ K)
    (hHnum : 0 < Hnum) (hHden : 0 < Hden)
    (hLnum : 0 < Lnum) (hLden : 0 < Lden) (hUnum : 0 < Unum) (hUden : 0 < Uden)
    (hqLnum : 0 < qLnum) (hqLden : 0 < qLden)
    (hBnum : 0 < Bnum) (hBden : 0 < Bden) (_hBmnum : 0 < Bmnum) (hBmden : 0 < Bmden)
    (hMw0_pos : 0 < K * n - K * r - (n - 1 - r))
    -- Rational bracket conditions on `[L, U]` and `qL_lo ≤ shapeQ L`, `1/2 ≤ B`:
    (hLU : (Lnum : ℚ) / Lden < (Unum : ℚ) / Uden)
    (hU1 : (Unum : ℚ) / Uden < 1)
    (hpolyL : 0 < (2 - ((2 * K - 2 : ℚ) / (K * n))) * ((Lnum : ℚ) / Lden) ^ 2 -
        2 * (1 - ((2 * K - 2 : ℚ) / (K * n))) * ((Lnum : ℚ) / Lden) +
        ((2 * K - 2 : ℚ) / (K * n)))
    (hpolyU : (2 - ((2 * K - 2 : ℚ) / (K * n))) * ((Unum : ℚ) / Uden) ^ 2 -
        2 * (1 - ((2 * K - 2 : ℚ) / (K * n))) * ((Unum : ℚ) / Uden) +
        ((2 * K - 2 : ℚ) / (K * n)) < 0)
    (hU_vert : (2 - ((2 * K - 2 : ℚ) / (K * n))) * ((Unum : ℚ) / Uden) ≤
        1 - ((2 * K - 2 : ℚ) / (K * n)))
    (hqL_le : (qLnum : ℚ) / qLden ≤ 1 + 2 * ((Lnum : ℚ) / Lden) - ((Lnum : ℚ) / Lden) ^ 2)
    (hB_half : (1 : ℚ) / 2 ≤ (Bnum : ℚ) / Bden)
    -- Three pure-kernel `QPair` power checks:
    (hchk_B : QPair.leB (QPair.powNat ⟨Unum, Uden⟩ (2 * K - 2))
        (QPair.powNat (QPair.reduce (QPair.mul ⟨Bnum, Bden⟩ ⟨qLnum, qLden⟩)) (K * n)) = true)
    (hchk_Bm : QPair.leB (QPair.powNat ⟨Bnum, Bden⟩ (n - 1 - r)) ⟨Bmnum, Bmden⟩ = true)
    (hchk_H : QPair.leB
        (QPair.powNat (QPair.reduce (QPair.mul ⟨Hnum, Hden⟩ ⟨Bmnum, Bmden⟩)) (K * n))
        (QPair.mul
          (QPair.powNat ⟨K * n, K * n - K * r - (n - 1 - r)⟩ (K * n - K * r - (n - 1 - r)))
          (QPair.mul (QPair.powNat (QPair.ofNat n) (K * r))
                     (QPair.powNat (QPair.ofNat (K * n)) (n - 1 - r)))) = true)
    (u : Fin n → ℝ) (hu0 : u ⟨0, by omega⟩ = 1) (hu : ∀ i, 0 < u i ∧ u i ≤ 1) :
    (((Hnum : ℚ) / Hden : ℚ) : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
      (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), shapeQ (u ⟨r + 1 + j.1, by omega⟩) := by
  let m : ℕ := n - 1 - r
  let M : ℕ := K * n
  let Mw0 : ℕ := M - K * r - m
  have hM_pos : 0 < M := Nat.mul_pos (by omega) (by omega)
  have hM_eq : Mw0 + K * r + m = M := by
    dsimp [Mw0, M, m]; omega
  -- Step 1: Extract real inequalities from the 3 `QPair` checks.
  have hB_pow : (((Unum : ℚ) / Uden : ℚ) : ℝ) ^ (2 * K - 2) ≤
      ((((Bnum : ℚ) / Bden : ℚ) : ℝ) * (((qLnum : ℚ) / qLden : ℚ) : ℝ)) ^ M := by
    have hq := le_of_qpair_le
      (QPair.powNat_valid hUden _)
      (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid hBden hqLden)) M)
      (by rw [QPair.toRat_powNat])
      (by rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid hBden hqLden), QPair.toRat_mul])
      hchk_B
    exact_mod_cast hq
  have hBm_ge : (((Bnum : ℚ) / Bden : ℚ) : ℝ) ^ m ≤ (((Bmnum : ℚ) / Bmden : ℚ) : ℝ) := by
    have hq := le_of_qpair_le
      (QPair.powNat_valid hBden m) hBmden
      (by rw [QPair.toRat_powNat]) rfl hchk_Bm
    exact_mod_cast hq
  have hH_pow : ((((Hnum : ℚ) / Hden : ℚ) : ℝ) * (((Bmnum : ℚ) / Bmden : ℚ) : ℝ)) ^ M ≤
      (((M : ℝ) / (Mw0 : ℝ)) ^ Mw0) * ((n : ℝ) ^ (K * r)) * ((M : ℝ) ^ m) := by
    have hq := le_of_qpair_le
      (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid hHden hBmden)) M)
      (QPair.mul_valid (QPair.powNat_valid hMw0_pos Mw0)
        (QPair.mul_valid (QPair.powNat_valid (QPair.ofNat_valid n) (K * r))
                         (QPair.powNat_valid (QPair.ofNat_valid (K * n)) m)))
      (by rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid hHden hBmden), QPair.toRat_mul])
      (by rw [QPair.toRat_mul, QPair.toRat_powNat, QPair.toRat_mul, QPair.toRat_powNat,
              QPair.toRat_powNat, QPair.toRat_ofNat, QPair.toRat_ofNat])
      hchk_H
    have hr' : ((((Hnum : ℚ) / Hden : ℚ) : ℝ) * (((Bmnum : ℚ) / Bmden : ℚ) : ℝ)) ^ M ≤
        ((M : ℝ) / (Mw0 : ℝ)) ^ Mw0 * (((n : ℝ) ^ (K * r)) * ((M : ℝ) ^ m)) := by
      simpa [QPair.toRat, M, Mw0, m] using (Rat.cast_le (K := ℝ)).mpr hq
    linarith [mul_assoc (((M : ℝ) / (Mw0 : ℝ)) ^ Mw0) ((n : ℝ) ^ (K * r)) ((M : ℝ) ^ m)]
  -- Step 2: Apply 1D calculus bound `rpow_div_shapeQ_le` with `p = (2K - 2) / M`.
  let p : ℝ := ((2 * K - 2 : ℕ) : ℝ) / (M : ℝ)
  have hp_eq : p = ((2 * K - 2 : ℚ) / (K * n) : ℚ) := by
    dsimp [p, M]; push_cast [show 2 ≤ 2 * K by omega]; rfl
  have hp0 : 0 < p := by
    dsimp [p]
    have h2K : 0 < 2 * K - 2 := by omega
    positivity
  have hp1 : p < 1 := by
    dsimp [p, M]
    rw [div_lt_one (by positivity)]
    have hle : 2 * K - 2 < K * n := by
      have : 2 * K - 2 < 2 * K := by omega
      nlinarith
    exact_mod_cast hle
  let L : ℝ := ((Lnum : ℚ) / Lden : ℚ)
  let U : ℝ := ((Unum : ℚ) / Uden : ℚ)
  let B : ℝ := ((Bnum : ℚ) / Bden : ℚ)
  let qL_lo : ℝ := ((qLnum : ℚ) / qLden : ℚ)
  have hL0 : 0 < L := by dsimp [L]; positivity
  have hU0 : 0 < U := by dsimp [U]; positivity
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hqL_lo_pos : 0 < qL_lo := by dsimp [qL_lo]; positivity
  have hqL_le_R : qL_lo ≤ shapeQ L := by
    dsimp [qL_lo, L]; unfold shapeQ; exact_mod_cast hqL_le
  have hB_LU : U ^ p / shapeQ L ≤ B := by
    have h1 : U ^ p ≤ B * qL_lo := by
      have hpow_le : (U ^ p) ^ M ≤ (B * qL_lo) ^ M := by
        rw [← Real.rpow_natCast (U ^ p) M, ← Real.rpow_mul (le_of_lt hU0)]
        have hpm : p * (M : ℝ) = ((2 * K - 2 : ℕ) : ℝ) := by
          dsimp [p]; field_simp [ne_of_gt (by positivity : (0 : ℝ) < M)]
        rw [hpm, Real.rpow_natCast]
        exact hB_pow
      exact le_of_pow_le_pow_left₀ (ne_of_gt hM_pos) (mul_nonneg (le_of_lt hB0) (le_of_lt hqL_lo_pos)) hpow_le
    rw [div_le_iff₀ (lt_of_lt_of_le hqL_lo_pos hqL_le_R)]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hqL_le_R (le_of_lt hB0))
  have h1D : ∀ z : ℝ, 0 < z → z ≤ 1 → z ^ p / shapeQ z ≤ B :=
    rpow_div_shapeQ_le hp0 hp1 hL0
      (by dsimp only [L, U]; exact_mod_cast hLU)
      (by dsimp only [U]; exact_mod_cast hU1)
      (by rw [hp_eq]; dsimp only [L]; exact_mod_cast hpolyL)
      (by rw [hp_eq]; dsimp only [U]; exact_mod_cast hpolyU)
      (by rw [hp_eq]; dsimp only [U]; exact_mod_cast hU_vert)
      (by dsimp only [B]; simpa using (Rat.cast_le (K := ℝ)).mpr hB_half) hB_LU
  -- Step 3: Weighted AM-GM on `∑ u_i^2` with weights `w 0 = Mw0/M`, `w (1..r) = K/M`, `w (r+1..n-1) = 1/M`.
  let wNat : Fin n → ℕ := fun i =>
    if i.1 = 0 then Mw0 else if i.1 ≤ r then K else 1
  let w : Fin n → ℝ := fun i => (wNat i : ℝ) / (M : ℝ)
  have hw_pos : ∀ i : Fin n, 0 < w i := fun i => by
    dsimp [w, wNat]
    split_ifs <;> positivity
  have hw_sum_nat : ∑ i : Fin n, wNat i = M := by
    have hsplit : ∑ i : Fin n, wNat i =
        wNat ⟨0, by omega⟩ +
        (∑ j : Fin r, wNat ⟨1 + j.1, by omega⟩) +
        (∑ j : Fin m, wNat ⟨r + 1 + j.1, by omega⟩) := by
      -- Partition `Fin n` into `{0}`, `{1..r}`, `{r+1..n-1}` via `Fin.sum_univ_castSucc`!
      have h1 : ∀ k (hk : k ≤ n),
          ∑ i : Fin k, wNat ⟨i.1, by omega⟩ =
          if k = 0 then 0 else
          Mw0 + (min (k - 1) r) * K + (k - 1 - min (k - 1) r) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k' ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih (by omega)]
          by_cases hk0 : k' = 0
          · subst hk0; simp [wNat]
          · simp only [hk0, ↓reduceIte, Nat.succ_ne_zero]
            by_cases hkr : k' ≤ r
            · have hw' : wNat ⟨k', by omega⟩ = K := by dsimp [wNat]; simp [hk0, hkr]
              have hm1 : min (k' + 1 - 1) r = k' := by simpa using Nat.min_eq_left hkr
              have hm0 : min (k' - 1) r = k' - 1 := Nat.min_eq_left (by omega)
              have hmul : k' * K = (k' - 1) * K + K := by
                cases k' with
                | zero => omega
                | succ t => simp [Nat.add_mul]
              rw [hw', hm1, hm0]; omega
            · have hw' : wNat ⟨k', by omega⟩ = 1 := by dsimp [wNat]; simp [hk0, hkr]
              have hm1 : min (k' + 1 - 1) r = r := by simpa using Nat.min_eq_right (by omega : r ≤ k')
              have hm0 : min (k' - 1) r = r := Nat.min_eq_right (by omega)
              rw [hw', hm1, hm0]; omega
      have hall := h1 n le_rfl
      simp only [show n ≠ 0 by omega, ↓reduceIte,
        show min (n - 1) r = r from Nat.min_eq_right (by omega)] at hall
      have h0' : wNat ⟨0, by omega⟩ = Mw0 := by simp [wNat]
      have hr' : ∑ j : Fin r, wNat ⟨1 + j.1, by omega⟩ = r * K := by
        have : ∀ j : Fin r, wNat ⟨1 + j.1, by omega⟩ = K := fun j => by
          dsimp [wNat]; split_ifs <;> omega
        simp [this]
      have hm' : ∑ j : Fin m, wNat ⟨r + 1 + j.1, by omega⟩ = m := by
        have : ∀ j : Fin m, wNat ⟨r + 1 + j.1, by omega⟩ = 1 := fun j => by
          dsimp [wNat]; split_ifs <;> omega
        simp [this]
      rw [h0', hr', hm']
      simpa [m] using hall
    have h0' : wNat ⟨0, by omega⟩ = Mw0 := by simp [wNat]
    have hr' : ∑ j : Fin r, wNat ⟨1 + j.1, by omega⟩ = K * r := by
      have : ∀ j : Fin r, wNat ⟨1 + j.1, by omega⟩ = K := fun j => by
        dsimp [wNat]; split_ifs <;> omega
      simp [this, mul_comm]
    have hm' : ∑ j : Fin m, wNat ⟨r + 1 + j.1, by omega⟩ = m := by
      have : ∀ j : Fin m, wNat ⟨r + 1 + j.1, by omega⟩ = 1 := fun j => by
        dsimp [wNat]; split_ifs <;> omega
      simp [this]
    rw [hsplit, h0', hr', hm', hM_eq]
  have hw_sum : ∑ i : Fin n, w i = 1 := by
    dsimp [w]
    rw [show (∑ i : Fin n, (wNat i : ℝ) / (M : ℝ)) = (∑ i : Fin n, (wNat i : ℝ)) / (M : ℝ) by
      simp only [div_eq_mul_inv, Finset.sum_mul]]
    have : (∑ i : Fin n, (wNat i : ℝ)) = (M : ℝ) := by exact_mod_cast hw_sum_nat
    rw [this, div_self (by positivity)]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun i => u i ^ 2 / w i)
    (fun i _ => le_of_lt (hw_pos i)) hw_sum (fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hw_pos i)))
  have hrhs_amgm : (∑ i : Fin n, w i * (u i ^ 2 / w i)) = ∑ i : Fin n, u i ^ 2 :=
    Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (ne_of_gt (hw_pos i))
  rw [hrhs_amgm] at hamgm
  -- Step 4: Raise AM-GM to power `M` (`∏ (u_i^2 / w_i)^{wNat i} ≤ (∑ u_i^2)^M`) and combine with 1D bound!
  have hS2_nn : 0 ≤ ∑ i : Fin n, u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hamgm_M : (∏ i : Fin n, (u i ^ 2 / w i) ^ wNat i) ≤ (∑ i : Fin n, u i ^ 2) ^ M := by
    have h1 := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg
      (div_nonneg (sq_nonneg _) (le_of_lt (hw_pos i))) _) hamgm M
    rw [← Finset.prod_pow] at h1
    refine le_trans (le_of_eq ?_) h1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast (_ ^ w i) M, ← Real.rpow_mul (div_nonneg (sq_nonneg _) (le_of_lt (hw_pos i)))]
    have hwm : w i * (M : ℝ) = (wNat i : ℝ) := by
      dsimp [w]; field_simp [ne_of_gt (by positivity : (0 : ℝ) < M)]
    rw [hwm, Real.rpow_natCast]
  -- Helper: partition any product over `Fin n` into `{0}`, `{1..r}`, `{r+1..n-1}`!
  have hpart : ∀ (f : Fin n → ℝ),
      (∏ i : Fin n, f i) = f ⟨0, by omega⟩ *
        (∏ j : Fin r, f ⟨1 + j.1, by omega⟩) *
        (∏ j : Fin m, f ⟨r + 1 + j.1, by omega⟩) := by
    intro f
    have haux : ∀ (k : ℕ) (hk : k ≤ n),
        (∏ i : Fin k, f ⟨i.1, by omega⟩) =
        if h0 : k = 0 then 1
        else f ⟨0, by omega⟩ *
          (∏ j : Fin (min (k - 1) r), f ⟨1 + j.1, by omega⟩) *
          (∏ j : Fin (k - 1 - min (k - 1) r), f ⟨r + 1 + j.1, by omega⟩) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k' ih =>
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        by_cases hk0 : k' = 0
        · subst hk0; simp
        · simp only [hk0, ↓reduceDIte, Nat.succ_ne_zero]
          have hcast : ∀ (a b : ℕ) (hab : a = b) (g : Fin a → ℝ) (g' : Fin b → ℝ),
              (∀ x : Fin a, g x = g' ⟨x.1, by omega⟩) → (∏ x, g x) = ∏ y, g' y := by
            intro a b hab; subst hab; intro g g' hg; exact Finset.prod_congr rfl fun x _ => hg x
          by_cases hkr : k' ≤ r
          · have hstep : min (k' + 1 - 1) r = min (k' - 1) r + 1 := by omega
            have heq1 : (∏ j : Fin (min (k' + 1 - 1) r), f ⟨1 + j.1, by omega⟩) =
                (∏ j : Fin (min (k' - 1) r), f ⟨1 + j.1, by omega⟩) * f ⟨k', by omega⟩ := by
              rw [hcast _ (min (k' - 1) r + 1) hstep _ (fun j => f ⟨1 + j.1, by omega⟩) (fun _ => rfl)]
              rw [Fin.prod_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last]
              congr 1; congr 1; ext; dsimp; omega
            have hz1 : (∏ j : Fin (k' + 1 - 1 - min (k' + 1 - 1) r), f ⟨r + 1 + j.1, by omega⟩) = 1 := by
              rw [Finset.prod_eq_one]; intro j _; have := j.2; omega
            have hz0 : (∏ j : Fin (k' - 1 - min (k' - 1) r), f ⟨r + 1 + j.1, by omega⟩) = 1 := by
              rw [Finset.prod_eq_one]; intro j _; have := j.2; omega
            rw [heq1, hz1, hz0]; ring
          · have hstep : k' + 1 - 1 - min (k' + 1 - 1) r = (k' - 1 - min (k' - 1) r) + 1 := by omega
            have heq_r : (∏ j : Fin (min (k' + 1 - 1) r), f ⟨1 + j.1, by omega⟩) =
                (∏ j : Fin (min (k' - 1) r), f ⟨1 + j.1, by omega⟩) :=
              hcast _ _ (by omega) _ _ (fun _ => rfl)
            have heq2 : (∏ j : Fin (k' + 1 - 1 - min (k' + 1 - 1) r), f ⟨r + 1 + j.1, by omega⟩) =
                (∏ j : Fin (k' - 1 - min (k' - 1) r), f ⟨r + 1 + j.1, by omega⟩) * f ⟨k', by omega⟩ := by
              rw [hcast _ ((k' - 1 - min (k' - 1) r) + 1) hstep _
                (fun j => f ⟨r + 1 + j.1, by omega⟩) (fun _ => rfl)]
              rw [Fin.prod_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last]
              congr 1; congr 1; ext; dsimp; omega
            rw [heq_r, heq2]; ring
    have hall := haux n le_rfl
    simp only [show n ≠ 0 by omega, ↓reduceDIte] at hall
    have hcast : ∀ (a b : ℕ) (hab : a = b) (g : Fin a → ℝ) (g' : Fin b → ℝ),
        (∀ x : Fin a, g x = g' ⟨x.1, by omega⟩) → (∏ x, g x) = ∏ y, g' y := by
      intro a b hab; subst hab; intro g g' hg; exact Finset.prod_congr rfl fun x _ => hg x
    rw [hall]
    congr 1
    · congr 1; exact hcast _ _ (Nat.min_eq_right (by omega)) _ _ (fun _ => rfl)
    · exact hcast _ _ (by dsimp [m]; rw [Nat.min_eq_right (by omega)]) _ _ (fun _ => rfl)
  -- Simplify `∏ (1 / w_i)^{wNat i} = (M/Mw0)^Mw0 * n^(K*r) * M^m`!
  have hw_inv_prod : (∏ i : Fin n, (w i)⁻¹ ^ wNat i) =
      ((M : ℝ) / (Mw0 : ℝ)) ^ Mw0 * ((n : ℝ) ^ (K * r)) * ((M : ℝ) ^ m) := by
    rw [hpart]
    have h0 : (w ⟨0, by omega⟩)⁻¹ ^ wNat ⟨0, by omega⟩ = ((M : ℝ) / (Mw0 : ℝ)) ^ Mw0 := by
      simp [w, wNat]
    have hr' : (∏ j : Fin r, (w ⟨1 + j.1, by omega⟩)⁻¹ ^ wNat ⟨1 + j.1, by omega⟩) = (n : ℝ) ^ (K * r) := by
      have hterm : ∀ j : Fin r, (w ⟨1 + j.1, by omega⟩)⁻¹ ^ wNat ⟨1 + j.1, by omega⟩ = (n : ℝ) ^ K := by
        intro j
        have hw1 : wNat ⟨1 + j.1, by omega⟩ = K := by dsimp [wNat]; split_ifs <;> omega
        dsimp [w]; rw [hw1, inv_div]
        have hMn : (M : ℝ) / (K : ℝ) = (n : ℝ) := by
          dsimp [M]; push_cast; field_simp [ne_of_gt (by positivity : (0 : ℝ) < K)]
        rw [hMn]
      simp [hterm, ← pow_mul]
    have hm' : (∏ j : Fin m, (w ⟨r + 1 + j.1, by omega⟩)⁻¹ ^ wNat ⟨r + 1 + j.1, by omega⟩) = (M : ℝ) ^ m := by
      have hterm : ∀ j : Fin m, (w ⟨r + 1 + j.1, by omega⟩)⁻¹ ^ wNat ⟨r + 1 + j.1, by omega⟩ = (M : ℝ) := by
        intro j
        have hw1 : wNat ⟨r + 1 + j.1, by omega⟩ = 1 := by dsimp [wNat]; split_ifs <;> omega
        dsimp [w]; rw [hw1]; simp
      simp [hterm]
    rw [h0, hr', hm']
  -- Combine `1D` bound on each tail index `j : Fin m`: `u_{r+1+j}^{2K-2} ≤ B^M * shapeQ(u_{r+1+j})^M`!
  have htail_M : (∏ j : Fin m, u ⟨r + 1 + j.1, by omega⟩ ^ (2 * K - 2)) ≤
      (B ^ m) ^ M * (∏ j : Fin m, shapeQ (u ⟨r + 1 + j.1, by omega⟩)) ^ M := by
    rw [← Finset.prod_pow]
    have hbm : (B ^ m) ^ M = ∏ _j : Fin m, B ^ M := by simp [← pow_mul, mul_comm]
    rw [hbm, ← Finset.prod_mul_distrib]
    refine prod_le_prod_nonneg Finset.univ (fun j _ => pow_nonneg (le_of_lt (hu _).1) _) fun j _ => ?_
    have hj := hu ⟨r + 1 + j.1, by omega⟩
    have hq_j_pos : 0 < shapeQ (u ⟨r + 1 + j.1, by omega⟩) := by
      unfold shapeQ; nlinarith [hj.1, hj.2]
    have h1 := h1D (u ⟨r + 1 + j.1, by omega⟩) hj.1 hj.2
    rw [div_le_iff₀ hq_j_pos] at h1
    have h1M := pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hj.1) _) h1 M
    rw [← Real.rpow_natCast _ M, ← Real.rpow_mul (le_of_lt hj.1)] at h1M
    have hpm : p * (M : ℝ) = ((2 * K - 2 : ℕ) : ℝ) := by
      dsimp [p]; field_simp [ne_of_gt (by positivity : (0 : ℝ) < M)]
    rw [hpm, Real.rpow_natCast, mul_pow] at h1M
    exact h1M
  -- Now compare `M`-th powers of LHS and RHS directly!
  have hprod_pos : 0 < ∏ i : Fin n, u i := Finset.prod_pos fun i _ => (hu i).1
  have hqprod_pos : 0 < ∏ j : Fin m, shapeQ (u ⟨r + 1 + j.1, by omega⟩) :=
    Finset.prod_pos fun j _ => by
      have hj := hu ⟨r + 1 + j.1, by omega⟩; unfold shapeQ; nlinarith [hj.1, hj.2]
  have hRHS_nn : 0 ≤ (∑ i : Fin n, u i ^ 2) * ∏ j : Fin m, shapeQ (u ⟨r + 1 + j.1, by omega⟩) :=
    mul_nonneg hS2_nn (le_of_lt hqprod_pos)
  -- Express `((∏ u_i)^(2/n))^M = (∏ u_i)^(2*K) = (∏_{i} u_i^(2*wNat i)) * (∏_{j:Fin m} u_{r+1+j}^(2K-2))`!
  have hu_pow_split : (∏ i : Fin n, u i) ^ (2 * K) =
      (∏ i : Fin n, (u i ^ 2) ^ wNat i) * (∏ j : Fin m, u ⟨r + 1 + j.1, by omega⟩ ^ (2 * K - 2)) := by
    rw [← Finset.prod_pow, hpart (fun i => u i ^ (2 * K)), hpart (fun i => (u i ^ 2) ^ wNat i)]
    have hu0' : u ⟨0, by omega⟩ = 1 := hu0
    have h0L : u ⟨0, by omega⟩ ^ (2 * K) = 1 := by rw [hu0', one_pow]
    have h0R : (u ⟨0, by omega⟩ ^ 2) ^ wNat ⟨0, by omega⟩ = 1 := by rw [hu0', one_pow, one_pow]
    have hr_eq : (∏ j : Fin r, u ⟨1 + j.1, by omega⟩ ^ (2 * K)) =
        ∏ j : Fin r, (u ⟨1 + j.1, by omega⟩ ^ 2) ^ wNat ⟨1 + j.1, by omega⟩ := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hw1 : wNat ⟨1 + j.1, by omega⟩ = K := by dsimp [wNat]; split_ifs <;> omega
      rw [hw1, ← pow_mul]
    have hm_eq : (∏ j : Fin m, u ⟨r + 1 + j.1, by omega⟩ ^ (2 * K)) =
        (∏ j : Fin m, (u ⟨r + 1 + j.1, by omega⟩ ^ 2) ^ wNat ⟨r + 1 + j.1, by omega⟩) *
        (∏ j : Fin m, u ⟨r + 1 + j.1, by omega⟩ ^ (2 * K - 2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hw1 : wNat ⟨r + 1 + j.1, by omega⟩ = 1 := by dsimp [wNat]; split_ifs <;> omega
      rw [hw1, pow_one, ← pow_add]
      congr 1; omega
    rw [h0L, h0R, one_mul, one_mul, hr_eq, hm_eq]; ring
  -- Final `M`-th power comparison!
  have hLHS_pow_M : ((((Hnum : ℚ) / Hden : ℚ) : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n)) ^ M ≤
      ((∑ i : Fin n, u i ^ 2) * ∏ j : Fin m, shapeQ (u ⟨r + 1 + j.1, by omega⟩)) ^ M := by
    have hprod_rpow : ((∏ i : Fin n, u i) ^ ((2 : ℝ) / n)) ^ M = (∏ i : Fin n, u i) ^ (2 * K) := by
      rw [← Real.rpow_natCast _ M, ← Real.rpow_mul (le_of_lt hprod_pos)]
      have hexp : ((2 : ℝ) / (n : ℝ)) * (M : ℝ) = ((2 * K : ℕ) : ℝ) := by
        dsimp [M]; push_cast; field_simp [ne_of_gt (by positivity : (0 : ℝ) < n)]
      rw [hexp, Real.rpow_natCast]
    have hH_nn : 0 ≤ (((Hnum : ℚ) / Hden : ℚ) : ℝ) := by positivity
    have hH_pow_B : ((((Hnum : ℚ) / Hden : ℚ) : ℝ) * B ^ m) ^ M ≤
        ((M : ℝ) / (Mw0 : ℝ)) ^ Mw0 * ((n : ℝ) ^ (K * r)) * ((M : ℝ) ^ m) :=
      le_trans (pow_le_pow_left₀ (mul_nonneg hH_nn (pow_nonneg (le_of_lt hB0) m))
        (mul_le_mul_of_nonneg_left hBm_ge hH_nn) M) hH_pow
    have hBM_pos : 0 < (B ^ m) ^ M := pow_pos (pow_pos hB0 m) M
    have hH_only : (((Hnum : ℚ) / Hden : ℚ) : ℝ) ^ M * (B ^ m) ^ M ≤
        ∏ i : Fin n, (w i)⁻¹ ^ wNat i := by
      rw [hw_inv_prod, ← mul_pow]; exact hH_pow_B
    have hprod_div : (∏ i : Fin n, (u i ^ 2) ^ wNat i) * (∏ i : Fin n, (w i)⁻¹ ^ wNat i) =
        ∏ i : Fin n, (u i ^ 2 / w i) ^ wNat i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← mul_pow, div_eq_mul_inv]
    rw [mul_pow, hprod_rpow, hu_pow_split, mul_pow]
    calc (((Hnum : ℚ) / Hden : ℚ) : ℝ) ^ M *
          ((∏ i : Fin n, (u i ^ 2) ^ wNat i) * (∏ j : Fin m, u ⟨r + 1 + j.1, by omega⟩ ^ (2 * K - 2)))
        ≤ (((Hnum : ℚ) / Hden : ℚ) : ℝ) ^ M *
          ((∏ i : Fin n, (u i ^ 2) ^ wNat i) * ((B ^ m) ^ M * (∏ j : Fin m, shapeQ (u ⟨r + 1 + j.1, by omega⟩)) ^ M)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail_M
              (Finset.prod_nonneg fun i _ => pow_nonneg (sq_nonneg _) _)) (pow_nonneg hH_nn M)
      _ = ((((Hnum : ℚ) / Hden : ℚ) : ℝ) ^ M * (B ^ m) ^ M) *
          (∏ i : Fin n, (u i ^ 2) ^ wNat i) * (∏ j : Fin m, shapeQ (u ⟨r + 1 + j.1, by omega⟩)) ^ M := by ring
      _ ≤ (∏ i : Fin n, (w i)⁻¹ ^ wNat i) *
          (∏ i : Fin n, (u i ^ 2) ^ wNat i) * (∏ j : Fin m, shapeQ (u ⟨r + 1 + j.1, by omega⟩)) ^ M := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hH_only (Finset.prod_nonneg fun i _ => pow_nonneg (sq_nonneg _) _))
              (pow_nonneg (le_of_lt hqprod_pos) M)
      _ = (∏ i : Fin n, (u i ^ 2 / w i) ^ wNat i) * (∏ j : Fin m, shapeQ (u ⟨r + 1 + j.1, by omega⟩)) ^ M := by
            rw [mul_comm (∏ i, (w i)⁻¹ ^ wNat i), hprod_div]
      _ ≤ (∑ i : Fin n, u i ^ 2) ^ M * (∏ j : Fin m, shapeQ (u ⟨r + 1 + j.1, by omega⟩)) ^ M :=
            mul_le_mul_of_nonneg_right hamgm_M (pow_nonneg (le_of_lt hqprod_pos) M)
  exact le_of_pow_le_pow_left₀ (ne_of_gt hM_pos) hRHS_nn hLHS_pow_M

/-- **General Schur-Complement Ellipsoid Speed-Product Bound (arbitrary flag gain `γ`):**
Given `r` linearly independent integer relations `h : Fin r → Fin n → ℤ` orthogonal to `v`
with Gram determinant `det(H Hᵀ) ≤ D`, any certified Schur shape factor `H_schur`, and any
flag-bound inequality `(∏ q_i) * (∑ v_i^2 / q_i) * (Ksub : ℝ) < det(H diag(q) Hᵀ)`:
$$(\text{speedProd } v)^2 \cdot \left(\frac{H_{\text{schur}} \cdot K_{\text{sub}}}{D}\right)^n < 1.$$ -/
theorem speed_product_bound_of_schur_and_flag {n r : ℕ} (hn : 3 ≤ n) (_hr : 1 ≤ r) (hr_lt : r < n - 1)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    {h : Fin r → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    {H_schur Ksub D : ℝ} (hH_pos : 0 < H_schur) (hK_pos : 0 < Ksub) (hD_pos : 0 < D)
    (hH_cert : ∀ (u : Fin n → ℝ), u ⟨0, by omega⟩ = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      H_schur * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
        (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), shapeQ (u ⟨r + 1 + j.1, by omega⟩))
    (hdet_le : ((Matrix.of fun a i => (h a i : ℝ)) *
      (Matrix.of fun a i => (h a i : ℝ))ᵀ).det ≤ D)
    (hflag : ∀ {q : Fin n → ℝ}, (∀ i, 0 < q i) →
      (∀ i j, i ≠ j → q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2) →
      (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * Ksub <
        (((Matrix.of fun a i => (h a i : ℝ)) * Matrix.diagonal q) *
          (Matrix.of fun a i => (h a i : ℝ))ᵀ).det) :
    ((speedProd v : ℝ) ^ 2) * (H_schur * Ksub / D) ^ n < 1 := by
  classical
  -- Sort `v` in descending order via a permutation `σ : Equiv.Perm (Fin n)` so `v (σ 0) = max v`!
  let σ : Equiv.Perm (Fin n) := (Tuple.sort (fun i : Fin n => -(v i : ℤ)))
  have hσ_anti : ∀ i j : Fin n, i ≤ j → v (σ j) ≤ v (σ i) := by
    intro i j hij
    have hm := Tuple.monotone_sort (fun k : Fin n => -(v k : ℤ)) hij
    dsimp [σ] at hm ⊢
    omega
  let i0 : Fin n := ⟨0, by omega⟩
  let vmax : ℝ := (v (σ i0) : ℝ)
  have hvmax_pos : 0 < vmax := Nat.cast_pos.mpr (hv_pos (σ i0))
  let u : Fin n → ℝ := fun i => (v (σ i) : ℝ) / vmax
  have hu0 : u i0 = 1 := div_self (ne_of_gt hvmax_pos)
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv_pos (σ i))) hvmax_pos,
     (div_le_one hvmax_pos).mpr (Nat.cast_le.mpr (hσ_anti i0 i (Fin.mk_le_mk.mpr (Nat.zero_le _))))⟩
  have hu_anti : ∀ i j : Fin n, i ≤ j → u j ≤ u i := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) (le_of_lt hvmax_pos)
  -- Define `q_orig i = shapeQ (v i / vmax)` on original coordinates and `q i = shapeQ (u i) = q_orig (σ i)`.
  let q : Fin n → ℝ := fun i => shapeQ (u i)
  let q_orig : Fin n → ℝ := fun i => shapeQ ((v i : ℝ) / vmax)
  have hq_eq : ∀ i, q_orig (σ i) = q i := fun _ => rfl
  have hq_pos : ∀ i, 0 < q i := fun i => by
    dsimp [q]; unfold shapeQ; nlinarith [(hu_bounds i).1, (hu_bounds i).2]
  have hq_orig_pos : ∀ i, 0 < q_orig i := fun i => by
    have h1 := hq_pos (σ.symm i)
    rw [← hq_eq (σ.symm i), Equiv.apply_symm_apply] at h1
    exact h1
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij => by
    dsimp [q]; unfold shapeQ
    nlinarith [hu_anti i j hij, (hu_bounds i).1, (hu_bounds i).2, (hu_bounds j).1, (hu_bounds j).2]
  -- Pairwise ellipsoid inclusion `hpw` for `q_orig`:
  have hpw_orig : ∀ i j, i ≠ j →
      q_orig i * (v j : ℝ) ^ 2 + q_orig j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2 := by
    intro i j _
    let xi : ℝ := (v i : ℝ) / vmax
    let xj : ℝ := (v j : ℝ) / vmax
    have hxi0 : 0 < xi := div_pos (Nat.cast_pos.mpr (hv_pos i)) hvmax_pos
    have hxj0 : 0 < xj := div_pos (Nat.cast_pos.mpr (hv_pos j)) hvmax_pos
    have hxi1 : xi ≤ 1 := by
      have : v i ≤ v (σ i0) := by
        simpa using hσ_anti i0 (σ.symm i) (Fin.mk_le_mk.mpr (Nat.zero_le _))
      exact (div_le_one hvmax_pos).mpr (Nat.cast_le.mpr this)
    have hxj1 : xj ≤ 1 := by
      have : v j ≤ v (σ i0) := by
        simpa using hσ_anti i0 (σ.symm j) (Fin.mk_le_mk.mpr (Nat.zero_le _))
      exact (div_le_one hvmax_pos).mpr (Nat.cast_le.mpr this)
    have hsub : shapeQ xi * xj ^ 2 + shapeQ xj * xi ^ 2 ≤ (xi + xj) ^ 2 := by
      unfold shapeQ
      have hdiff : (xi + xj) ^ 2 - ((1 + 2 * xi - xi ^ 2) * xj ^ 2 + (1 + 2 * xj - xj ^ 2) * xi ^ 2) =
          2 * xi * xj * (1 - xi) * (1 - xj) := by ring
      have hnn : 0 ≤ 2 * xi * xj * (1 - xi) * (1 - xj) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hxi0)) (le_of_lt hxj0))
          (sub_nonneg.mpr hxi1)) (sub_nonneg.mpr hxj1)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsub (sq_nonneg vmax)
    have hvi : (v i : ℝ) = xi * vmax := (div_mul_cancel₀ _ (ne_of_gt hvmax_pos)).symm
    have hvj : (v j : ℝ) = xj * vmax := (div_mul_cancel₀ _ (ne_of_gt hvmax_pos)).symm
    have hq1 : q_orig i = shapeQ xi := rfl
    have hq2 : q_orig j = shapeQ xj := rfl
    rw [hq1, hq2, hvi, hvj]
    linarith
  -- Permuted relation matrix `Hperm a i = h a (σ i)`!
  let Horig : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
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
    have ho : ∑ i : Fin n, (h a i : ℝ) * (v i : ℝ) = 0 := by exact_mod_cast hh_orth a
    have hsum : ∑ i : Fin n, Hperm a i * u i = (∑ i : Fin n, (h a i : ℝ) * (v i : ℝ)) / vmax := by
      rw [div_eq_mul_inv, Finset.sum_mul, ← Equiv.sum_comp σ (fun i => (h a i : ℝ) * (v i : ℝ) * vmax⁻¹)]
      refine Finset.sum_congr rfl fun i _ => by dsimp [Hperm, u]; ring
    rw [hsum, ho, zero_div]
  -- `det(Hperm * Hpermᵀ) = det(Horig * Horigᵀ)` and `det(Hperm * diag q * Hpermᵀ) = det(Horig * diag q_orig * Horigᵀ)`!
  have hHperm_det : (Hperm * Hpermᵀ).det = (Horig * Horigᵀ).det := by
    congr 1; ext a b
    simp only [Hperm, Horig, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact Equiv.sum_comp σ (fun i => (h a i : ℝ) * (h b i : ℝ))
  have hHperm_Qdet : ((Hperm * Matrix.diagonal q) * Hpermᵀ).det =
      ((Horig * Matrix.diagonal q_orig) * Horigᵀ).det := by
    congr 1; ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∀ i : Fin n, (Hperm * Matrix.diagonal q) a i * Hpermᵀ i b =
        (h a (σ i) : ℝ) * q_orig (σ i) * (h b (σ i) : ℝ) := fun i => by
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    have hR : ∀ i : Fin n, (Horig * Matrix.diagonal q_orig) a i * Horigᵀ i b =
        (h a i : ℝ) * q_orig i * (h b i : ℝ) := fun i => by
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    simp_rw [hL, hR]
    exact Equiv.sum_comp σ (fun i => (h a i : ℝ) * q_orig i * (h b i : ℝ))
  -- Top `r + 1` product `Qmax = ∏_{i : Fin (r+1)} q ⟨i.1, _⟩` bounds every `(r+1)`-subset product!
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
    refine prod_le_prod_nonneg Finset.univ (fun a _ => le_of_lt (hq_pos _)) fun a _ => ?_
    have ha_le : (⟨a.1, by omega⟩ : Fin n) ≤ emb a := by
      -- Since `emb : Fin (r+1) ↪o Fin n` is strictly monotone, `a.1 ≤ (emb a).1` by induction!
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
  -- Apply `det_gram_schur_bound` on `Hperm, u, q, Qmax`!
  have hSchur := det_gram_schur_bound (by omega) Hperm hHperm_li u (fun i => (hu_bounds i).1)
    hHperm_u q hq_pos Qmax hQmax
  -- Rewrite `hflag` on `q_orig` into permuted `q, u, vmax`:
  have hflag_u : (∏ i : Fin n, q i) * (∑ i : Fin n, u i ^ 2 / q i) * Ksub * vmax ^ 2 <
      ((Hperm * Matrix.diagonal q) * Hpermᵀ).det := by
    have hf := hflag hq_orig_pos hpw_orig
    rw [← hHperm_Qdet] at hf
    have hpq : (∏ i : Fin n, q i) = ∏ i : Fin n, q_orig i := Equiv.prod_comp σ q_orig
    have hsu : (∑ i : Fin n, (v i : ℝ) ^ 2 / q_orig i) = (∑ i : Fin n, u i ^ 2 / q i) * vmax ^ 2 := by
      rw [Finset.sum_mul]
      rw [← Equiv.sum_comp σ (fun i => (v i : ℝ) ^ 2 / q_orig i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hq_eq]; dsimp [u]; field_simp [ne_of_gt hvmax_pos]
    have hmul : (∏ i : Fin n, q i) * (∑ i : Fin n, u i ^ 2 / q i) * Ksub * vmax ^ 2 =
        (∏ i : Fin n, q_orig i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q_orig i) * Ksub := by
      rw [hpq, hsu]; ring
    rw [hmul]; exact hf
  -- Factor `∏ i, q i = Qmax * ∏ j : Fin (n - 1 - r), q ⟨r + 1 + j.1, _⟩`!
  have hq_prod_split : (∏ i : Fin n, q i) =
      Qmax * ∏ j : Fin (n - 1 - r), q ⟨r + 1 + j.1, by omega⟩ := by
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
  -- Combine `hflag_u`, `hSchur`, `hH_cert`, `hdet_le`!
  let S2 : ℝ := ∑ i : Fin n, u i ^ 2
  let E2 : ℝ := ∑ i : Fin n, u i ^ 2 / q i
  have hS2_pos : 0 < S2 := Finset.sum_pos (fun i _ => sq_pos_of_pos (hu_bounds i).1) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hE2_pos : 0 < E2 := Finset.sum_pos (fun i _ => div_pos (sq_pos_of_pos (hu_bounds i).1) (hq_pos i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hQmax_pos : 0 < Qmax := Finset.prod_pos fun i _ => hq_pos _
  have hstep1 : Qmax * (∏ j : Fin (n - 1 - r), q ⟨r + 1 + j.1, by omega⟩) * E2 * Ksub * vmax ^ 2 * S2 <
      E2 * Qmax * D * 1 := by
    have hlt := mul_lt_mul_of_pos_right hflag_u hS2_pos
    rw [hq_prod_split] at hlt
    have hle1 : ((Hperm * Matrix.diagonal q) * Hpermᵀ).det * S2 ≤ E2 * Qmax * D := by
      calc ((Hperm * Matrix.diagonal q) * Hpermᵀ).det * S2
          ≤ E2 * Qmax * (Hperm * Hpermᵀ).det := hSchur
        _ = E2 * Qmax * (Horig * Horigᵀ).det := by rw [hHperm_det]
        _ ≤ E2 * Qmax * D := mul_le_mul_of_nonneg_left hdet_le (mul_nonneg (le_of_lt hE2_pos) (le_of_lt hQmax_pos))
    linarith
  have hstep2 : (S2 * ∏ j : Fin (n - 1 - r), q ⟨r + 1 + j.1, by omega⟩) * Ksub * vmax ^ 2 < D := by
    have hEQ_pos : 0 < E2 * Qmax := mul_pos hE2_pos hQmax_pos
    have : (E2 * Qmax) * ((S2 * ∏ j : Fin (n - 1 - r), q ⟨r + 1 + j.1, by omega⟩) * Ksub * vmax ^ 2) <
        (E2 * Qmax) * D := by linarith
    exact lt_of_mul_lt_mul_left this (le_of_lt hEQ_pos)
  -- Plug in `hH_cert u hu0 hu_bounds`:
  have hH_u := hH_cert u hu0 hu_bounds
  have hstep3 : H_schur * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) * Ksub * vmax ^ 2 < D := by
    have hKv_pos : 0 < Ksub * vmax ^ 2 := mul_pos hK_pos (sq_pos_of_pos hvmax_pos)
    have h1 := mul_le_mul_of_nonneg_right hH_u (le_of_lt hKv_pos)
    linarith
  -- Rewrite `(∏ u_i)^(2/n) * vmax^2 = (speedProd v)^(2/n)` and raise to the `n`-th power!
  have hsp_eq : (∏ i : Fin n, u i) * vmax ^ n = (speedProd v : ℝ) := by
    unfold speedProd
    push_cast
    rw [← Equiv.prod_comp σ (fun i => (v i : ℝ))]
    have hvpow : vmax ^ n = ∏ _i : Fin n, vmax := by simp
    rw [hvpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => div_mul_cancel₀ _ (ne_of_gt hvmax_pos)
  have hprod_u_pos : 0 < ∏ i : Fin n, u i := Finset.prod_pos fun i _ => (hu_bounds i).1
  have hsp_rpow : ((speedProd v : ℝ) ^ ((2 : ℝ) / n)) = (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) * vmax ^ 2 := by
    rw [← hsp_eq, Real.mul_rpow (le_of_lt hprod_u_pos) (pow_nonneg (le_of_lt hvmax_pos) n)]
    congr 1
    rw [← Real.rpow_natCast vmax n, ← Real.rpow_mul (le_of_lt hvmax_pos)]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [show (n : ℝ) * ((2 : ℝ) / (n : ℝ)) = 2 by field_simp [hn_ne]]
    norm_cast
  have hlt_one : ((speedProd v : ℝ) ^ ((2 : ℝ) / n)) * (H_schur * Ksub / D) < 1 := by
    rw [hsp_rpow]
    rw [mul_div_assoc', div_lt_one hD_pos]
    linarith
  have hsp_pos : 0 < (speedProd v : ℝ) := by
    unfold speedProd; push_cast
    exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hv_pos i)
  have hlt_pow := pow_lt_pow_left₀ hlt_one
    (mul_nonneg (Real.rpow_nonneg (le_of_lt hsp_pos) _) (div_nonneg (mul_nonneg (le_of_lt hH_pos) (le_of_lt hK_pos)) (le_of_lt hD_pos)))
    (by omega : n ≠ 0)
  rw [one_pow, mul_pow, ← Real.rpow_natCast _ n, ← Real.rpow_mul (le_of_lt hsp_pos)] at hlt_pow
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [show ((2 : ℝ) / (n : ℝ)) * (n : ℝ) = 2 by field_simp [hn_ne]] at hlt_pow
  simpa using hlt_pow

/-! #### 30 Certified Schur AM-GM Shape Factors (`n = 14..18`, `r = 3..8`) -/

set_option exponentiation.threshold 512

theorem schur_H_fourteen_r3 : ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((3427 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
      (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 14) (r := 3) (K := 16) (Hnum := 3427) (Hden := 10)
    (Lnum := 851) (Lden := 10000) (Unum := 213) (Uden := 2500)
    (qLnum := 23259) (qLden := 20000)
    (Bnum := 6183) (Bden := 10000) (Bmnum := 4083) (Bmden := 500000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_fourteen_r4 : ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((2609 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
      (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 14) (r := 4) (K := 16) (Hnum := 2609) (Hden := 10)
    (Lnum := 851) (Lden := 10000) (Unum := 213) (Uden := 2500)
    (qLnum := 23259) (qLden := 20000)
    (Bnum := 6183) (Bden := 10000) (Bmnum := 13207) (Bmden := 1000000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_fourteen_r5 : ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((1973 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
      (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 14) (r := 5) (K := 16) (Hnum := 1973) (Hden := 10)
    (Lnum := 851) (Lden := 10000) (Unum := 213) (Uden := 2500)
    (qLnum := 23259) (qLden := 20000)
    (Bnum := 6183) (Bden := 10000) (Bmnum := 267) (Bmden := 12500)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_fourteen_r6 : ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((1481 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
      (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 14) (r := 6) (K := 16) (Hnum := 1481) (Hden := 10)
    (Lnum := 851) (Lden := 10000) (Unum := 213) (Uden := 2500)
    (qLnum := 23259) (qLden := 20000)
    (Bnum := 6183) (Bden := 10000) (Bmnum := 17273) (Bmden := 500000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_fourteen_r7 : ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((1103 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
      (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 14) (r := 7) (K := 16) (Hnum := 1103) (Hden := 10)
    (Lnum := 851) (Lden := 10000) (Unum := 213) (Uden := 2500)
    (qLnum := 23259) (qLden := 20000)
    (Bnum := 6183) (Bden := 10000) (Bmnum := 55873) (Bmden := 1000000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_fourteen_r8 : ∀ (u : Fin 14 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((814 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / 14) ≤
      (∑ i : Fin 14, u i ^ 2) * ∏ j : Fin 5, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 14) (r := 8) (K := 20) (Hnum := 814) (Hden := 10)
    (Lnum := 433) (Lden := 5000) (Unum := 867) (Uden := 10000)
    (qLnum := 11657) (qLden := 10000)
    (Bnum := 61559) (Bden := 100000) (Bmnum := 44201) (Bmden := 500000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_fifteen_r3 : ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((4232 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
      (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 15) (r := 3) (K := 16) (Hnum := 4232) (Hden := 10)
    (Lnum := 779) (Lden := 10000) (Unum := 39) (Uden := 500)
    (qLnum := 114973) (qLden := 100000)
    (Bnum := 63229) (Bden := 100000) (Bmnum := 3229) (Bmden := 500000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_fifteen_r4 : ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((3268 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
      (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 15) (r := 4) (K := 16) (Hnum := 3268) (Hden := 10)
    (Lnum := 779) (Lden := 10000) (Unum := 39) (Uden := 500)
    (qLnum := 114973) (qLden := 100000)
    (Bnum := 63229) (Bden := 100000) (Bmnum := 5107) (Bmden := 500000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_fifteen_r5 : ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((2509 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
      (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 15) (r := 5) (K := 16) (Hnum := 2509) (Hden := 10)
    (Lnum := 779) (Lden := 10000) (Unum := 39) (Uden := 500)
    (qLnum := 114973) (qLden := 100000)
    (Bnum := 63229) (Bden := 100000) (Bmnum := 16153) (Bmden := 1000000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_fifteen_r6 : ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((1915 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
      (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 15) (r := 6) (K := 16) (Hnum := 1915) (Hden := 10)
    (Lnum := 779) (Lden := 10000) (Unum := 39) (Uden := 500)
    (qLnum := 114973) (qLden := 100000)
    (Bnum := 63229) (Bden := 100000) (Bmnum := 25547) (Bmden := 1000000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_fifteen_r7 : ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((1452 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
      (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 15) (r := 7) (K := 20) (Hnum := 1452) (Hden := 10)
    (Lnum := 99) (Lden := 1250) (Unum := 793) (Uden := 10000)
    (qLnum := 28803) (qLden := 25000)
    (Bnum := 31481) (Bden := 50000) (Bmnum := 4903) (Bmden := 125000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_fifteen_r8 : ∀ (u : Fin 15 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((1093 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
      (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 15) (r := 8) (K := 20) (Hnum := 1093) (Hden := 10)
    (Lnum := 99) (Lden := 1250) (Unum := 793) (Uden := 10000)
    (qLnum := 28803) (qLden := 25000)
    (Bnum := 31481) (Bden := 50000) (Bmnum := 31149) (Bmden := 500000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_sixteen_r3 : ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((5138 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
      (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 16) (r := 3) (K := 16) (Hnum := 5138) (Hden := 10)
    (Lnum := 359) (Lden := 5000) (Unum := 719) (Uden := 10000)
    (qLnum := 28461) (qLden := 25000)
    (Bnum := 64523) (Bden := 100000) (Bmnum := 5207) (Bmden := 1000000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_sixteen_r4 : ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((4018 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
      (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 16) (r := 4) (K := 16) (Hnum := 4018) (Hden := 10)
    (Lnum := 359) (Lden := 5000) (Unum := 719) (Uden := 10000)
    (qLnum := 28461) (qLden := 25000)
    (Bnum := 64523) (Bden := 100000) (Bmnum := 807) (Bmden := 100000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_sixteen_r5 : ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((3127 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
      (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 16) (r := 5) (K := 16) (Hnum := 3127) (Hden := 10)
    (Lnum := 359) (Lden := 5000) (Unum := 719) (Uden := 10000)
    (qLnum := 28461) (qLden := 25000)
    (Bnum := 64523) (Bden := 100000) (Bmnum := 12507) (Bmden := 1000000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_sixteen_r6 : ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((2422 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
      (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 16) (r := 6) (K := 20) (Hnum := 2422) (Hden := 10)
    (Lnum := 73) (Lden := 1000) (Unum := 731) (Uden := 10000)
    (qLnum := 114067) (qLden := 100000)
    (Bnum := 64259) (Bden := 100000) (Bmnum := 9341) (Bmden := 500000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_sixteen_r7 : ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((1865 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
      (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 16) (r := 7) (K := 20) (Hnum := 1865) (Hden := 10)
    (Lnum := 73) (Lden := 1000) (Unum := 731) (Uden := 10000)
    (qLnum := 114067) (qLden := 100000)
    (Bnum := 64259) (Bden := 100000) (Bmnum := 1817) (Bmden := 62500)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_sixteen_r8 : ∀ (u : Fin 16 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((1427 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / 16) ≤
      (∑ i : Fin 16, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 16) (r := 8) (K := 20) (Hnum := 1427) (Hden := 10)
    (Lnum := 73) (Lden := 1000) (Unum := 731) (Uden := 10000)
    (qLnum := 114067) (qLden := 100000)
    (Bnum := 64259) (Bden := 100000) (Bmnum := 22621) (Bmden := 500000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_seventeen_r3 : ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((6147 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
      (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 17) (r := 3) (K := 16) (Hnum := 6147) (Hden := 10)
    (Lnum := 667) (Lden := 10000) (Unum := 167) (Uden := 2500)
    (qLnum := 22579) (qLden := 20000)
    (Bnum := 32861) (Bden := 50000) (Bmnum := 4269) (Bmden := 1000000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_seventeen_r4 : ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((4863 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
      (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 17) (r := 4) (K := 20) (Hnum := 4863) (Hden := 10)
    (Lnum := 677) (Lden := 10000) (Unum := 339) (Uden := 5000)
    (qLnum := 113081) (qLden := 100000)
    (Bnum := 32731) (Bden := 50000) (Bmnum := 6193) (Bmden := 1000000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_seventeen_r5 : ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((3832 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
      (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 17) (r := 5) (K := 20) (Hnum := 3832) (Hden := 10)
    (Lnum := 677) (Lden := 10000) (Unum := 339) (Uden := 5000)
    (qLnum := 113081) (qLden := 100000)
    (Bnum := 32731) (Bden := 50000) (Bmnum := 473) (Bmden := 50000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_seventeen_r6 : ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((3006 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
      (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 17) (r := 6) (K := 20) (Hnum := 3006) (Hden := 10)
    (Lnum := 677) (Lden := 10000) (Unum := 339) (Uden := 5000)
    (qLnum := 113081) (qLden := 100000)
    (Bnum := 32731) (Bden := 50000) (Bmnum := 14451) (Bmden := 1000000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_seventeen_r7 : ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((2347 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
      (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 17) (r := 7) (K := 24) (Hnum := 2347) (Hden := 10)
    (Lnum := 137) (Lden := 2000) (Unum := 343) (Uden := 5000)
    (qLnum := 11323) (qLden := 10000)
    (Bnum := 65289) (Bden := 100000) (Bmnum := 5389) (Bmden := 250000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_seventeen_r8 : ∀ (u : Fin 17 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((1822 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 17, u i) ^ ((2 : ℝ) / 17) ≤
      (∑ i : Fin 17, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 17) (r := 8) (K := 24) (Hnum := 1822) (Hden := 10)
    (Lnum := 137) (Lden := 2000) (Unum := 343) (Uden := 5000)
    (qLnum := 11323) (qLden := 10000)
    (Bnum := 65289) (Bden := 100000) (Bmnum := 4127) (Bmden := 125000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_eighteen_r3 : ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((7265 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
      (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 14, shapeQ (u ⟨4 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 18) (r := 3) (K := 16) (Hnum := 7265) (Hden := 10)
    (Lnum := 311) (Lden := 5000) (Unum := 623) (Uden := 10000)
    (qLnum := 112053) (qLden := 100000)
    (Bnum := 13367) (Bden := 20000) (Bmnum := 3549) (Bmden := 1000000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_eighteen_r4 : ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((5808 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
      (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 13, shapeQ (u ⟨5 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 18) (r := 4) (K := 20) (Hnum := 5808) (Hden := 10)
    (Lnum := 79) (Lden := 1250) (Unum := 633) (Uden := 10000)
    (qLnum := 1403) (qLden := 1250)
    (Bnum := 66579) (Bden := 100000) (Bmnum := 1263) (Bmden := 250000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_eighteen_r5 : ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((4627 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
      (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 12, shapeQ (u ⟨6 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 18) (r := 5) (K := 20) (Hnum := 4627) (Hden := 10)
    (Lnum := 79) (Lden := 1250) (Unum := 633) (Uden := 10000)
    (qLnum := 1403) (qLden := 1250)
    (Bnum := 66579) (Bden := 100000) (Bmnum := 7587) (Bmden := 1000000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_eighteen_r6 : ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((3671 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
      (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 11, shapeQ (u ⟨7 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 18) (r := 6) (K := 20) (Hnum := 3671) (Hden := 10)
    (Lnum := 79) (Lden := 1250) (Unum := 633) (Uden := 10000)
    (qLnum := 1403) (qLden := 1250)
    (Bnum := 66579) (Bden := 100000) (Bmnum := 2279) (Bmden := 200000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_eighteen_r7 : ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((2900 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
      (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨8 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 18) (r := 7) (K := 24) (Hnum := 2900) (Hden := 10)
    (Lnum := 639) (Lden := 10000) (Unum := 8) (Uden := 125)
    (qLnum := 112371) (qLden := 100000)
    (Bnum := 66409) (Bden := 100000) (Bmnum := 16683) (Bmden := 1000000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu

theorem schur_H_eighteen_r8 : ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
    ((((2281 : ℚ) / 10 : ℚ) : ℝ)) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
      (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨9 + j.1, by omega⟩) := by
  intro u hu0 hu
  exact schur_amgm_cert (n := 18) (r := 8) (K := 24) (Hnum := 2281) (Hden := 10)
    (Lnum := 639) (Lden := 10000) (Unum := 8) (Uden := 125)
    (qLnum := 112371) (qLden := 100000)
    (Bnum := 66409) (Bden := 100000) (Bmnum := 12561) (Bmden := 500000)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) u hu0 hu


end SchurShape

/-! ### Section 2: Parity & Full-Support Lemmas (`lem:full-row-index`, `greedy_at_most_one_full_odd`) -/

section ParityAndFullSupport

/-- **Parity & Saturation Index Lemma (Allikvere Lemma `full-row-index`):**
Given `r` linearly independent odd ternary rows `h : Fin r → Fin n → ℤ` orthogonal to `v`
with union support `S : Finset (Fin n)` of size `a = S.card` (`3 ≤ a`), there exist `r`
linearly independent integer vectors `h' : Fin r → Fin n → ℤ` in the same `ℚ`-span
(hence still orthogonal to `v` and supported on `S`) whose Gram determinant satisfies:
- if `a` is even: `det(H' H'ᵀ) ≤ (a - 1)^r`;
- if `a` is odd: `det(H' H'ᵀ) ≤ a * (a - 2)^(r - 1)`. -/
theorem exists_full_row_index_basis {n r : ℕ} (hr : 1 ≤ r) {v : Fin n → ℕ}
    {h : Fin r → Fin n → ℤ}
    (hh_rels : ∀ k : Fin r, h k ∈ ternaryRels v)
    (hh_odd : ∀ k : Fin r, Odd (l1Weight (h k)))
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    {S : Finset (Fin n)} (ha3 : 3 ≤ S.card)
    (hsupp : ∀ k : Fin r, ∀ i : Fin n, h k i ≠ 0 → i ∈ S) :
    ∃ h' : Fin r → Fin n → ℤ,
      LinearIndependent ℝ (fun k i => (h' k i : ℝ)) ∧
      (∀ k : Fin r, ∑ i : Fin n, h' k i * (v i : ℤ) = 0) ∧
      (∀ k : Fin r, ∀ i : Fin n, h' k i ≠ 0 → i ∈ S) ∧
      Submodule.span ℝ (Set.range fun k i => (h' k i : ℝ)) =
        Submodule.span ℝ (Set.range fun k i => (h k i : ℝ)) ∧
      ((Matrix.of fun k i => (h' k i : ℝ)) * (Matrix.of fun k i => (h' k i : ℝ))ᵀ).det ≤
        (if Even S.card then ((S.card - 1 : ℕ) ^ r : ℝ)
         else ((S.card : ℝ) * ((S.card - 2 : ℕ) ^ (r - 1) : ℝ))) := by
  classical
  let a := S.card
  have hwt_le : ∀ k : Fin r, l1Weight (h k) ≤ a := fun k => by
    have hb := (mem_ternaryRels.mp (hh_rels k)).1
    rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr hb)]
    exact Finset.card_le_card fun i hi => hsupp k i (by simpa [supp] using hi)
  have hsq_eq_wt : ∀ k : Fin r, (∑ i : Fin n, (h k i : ℝ) ^ 2) = (l1Weight (h k) : ℝ) := fun k => by
    have hb := (mem_ternaryRels.mp (hh_rels k)).1
    unfold l1Weight
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hb i with hv | hv | hv <;> simp [hv]
  have hHad : ((Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ).det ≤
      ∏ k : Fin r, (l1Weight (h k) : ℝ) := by
    have hG_eq : (Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ =
        gramMat (fun k i => (h k i : ℝ)) := by
      ext k1 k2
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, gramMat, dotVec]
    rw [hG_eq]
    have h1 := gramMat_det_le_prod_normSq (fun k i => (h k i : ℝ))
    refine le_trans h1 (le_of_eq ?_)
    refine Finset.prod_congr rfl fun k _ => ?_
    have hns : normSq (fun i : Fin n => (h k i : ℝ)) = ∑ i : Fin n, (h k i : ℝ) ^ 2 := by
      simp [normSq, dotVec, sq]
    rw [hns, hsq_eq_wt k]
  by_cases ha_even : Even a
  · -- Case 1: `a` is even ⇒ every odd `l1Weight (h k) ≤ a - 1`, so `h` itself works!
    refine ⟨h, hh_li, fun k => (mem_ternaryRels.mp (hh_rels k)).2, hsupp, rfl, ?_⟩
    dsimp only [a] at ha_even
    simp only [ha_even, ↓reduceIte]
    refine le_trans hHad ?_
    have hpow : ((S.card - 1 : ℕ) ^ r : ℝ) = ∏ _k : Fin r, ((S.card - 1 : ℕ) : ℝ) := by simp
    rw [hpow]
    refine prod_le_prod_nonneg Finset.univ (fun k _ => Nat.cast_nonneg _) fun k _ => ?_
    have hle : l1Weight (h k) ≤ S.card - 1 := by
      have hk_le := hwt_le k
      rcases ha_even with ⟨m, hm⟩
      rcases hh_odd k with ⟨t, ht⟩
      omega
    exact_mod_cast hle
  · -- Case 2: `a` is odd. Let `F = {k | l1Weight (h k) = a}`.
    have ha_odd : Odd a := Nat.not_even_iff_odd.mp ha_even
    let F : Finset (Fin r) := Finset.univ.filter fun k : Fin r => l1Weight (h k) = a
    have hwt_notF : ∀ k : Fin r, k ∉ F → l1Weight (h k) ≤ a - 2 := fun k hk => by
      have hne : l1Weight (h k) ≠ a := by simpa [F] using hk
      have hle := hwt_le k
      rcases ha_odd with ⟨m, hm⟩
      rcases hh_odd k with ⟨t, ht⟩
      omega
    by_cases hF1 : F.card ≤ 1
    · -- At most 1 row has full weight `a`: `h` itself satisfies `∏ l1Weight ≤ a * (a - 2)^(r - 1)`!
      refine ⟨h, hh_li, fun k => (mem_ternaryRels.mp (hh_rels k)).2, hsupp, rfl, ?_⟩
      have hne_ev : ¬ Even S.card := ha_even
      simp only [hne_ev, ↓reduceIte]
      refine le_trans hHad ?_
      by_cases hF0 : F.card = 0
      · have hle_all : ∀ k : Fin r, l1Weight (h k) ≤ a - 2 := fun k =>
          hwt_notF k (by rw [Finset.card_eq_zero.mp hF0]; simp)
        have h1 : (∏ k : Fin r, (l1Weight (h k) : ℝ)) ≤ ((a - 2 : ℕ) : ℝ) ^ r := by
          have : ((a - 2 : ℕ) : ℝ) ^ r = ∏ _k : Fin r, ((a - 2 : ℕ) : ℝ) := by simp
          rw [this]
          exact prod_le_prod_nonneg Finset.univ (fun _ _ => Nat.cast_nonneg _) (fun k _ => by exact_mod_cast hle_all k)
        have h2 : ((a - 2 : ℕ) : ℝ) ^ r ≤ (a : ℝ) * ((a - 2 : ℕ) : ℝ) ^ (r - 1) := by
          have hr_eq : r = (r - 1) + 1 := by omega
          conv_lhs => rw [hr_eq, pow_succ]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : a - 2 ≤ a)) (pow_nonneg (Nat.cast_nonneg _) _)
        exact le_trans h1 h2
      · obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
        have hF_eq : F = {k0} := Finset.card_le_one.mp hF1 |> fun h1 =>
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hk0, fun k hk => h1 k hk k0 hk0⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
        have hk0_w : (l1Weight (h k0) : ℝ) = (a : ℝ) := by
          have := (Finset.mem_filter.mp hk0).2; exact_mod_cast this
        rw [hk0_w]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg a)
        have hcard_er : (Finset.univ.erase k0).card = r - 1 := by simp
        have hpow : ((a - 2 : ℕ) : ℝ) ^ (r - 1) = ∏ _k ∈ Finset.univ.erase k0, ((a - 2 : ℕ) : ℝ) := by
          rw [Finset.prod_const, hcard_er]
        rw [hpow]
        refine prod_le_prod_nonneg (Finset.univ.erase k0) (fun _ _ => Nat.cast_nonneg _) fun k hk => ?_
        have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
        have hnotF : k ∉ F := by rw [hF_eq, Finset.mem_singleton]; exact hne
        exact_mod_cast hwt_notF k hnotF
    · -- `F.card ≥ 2`: pick `k0 ∈ F`, halve `(h k - h k0) / 2` for `k ∈ F \ {k0}`!
      obtain ⟨k0, hk0⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
      have hsupp_F : ∀ k ∈ F, supp (h k) = S := fun k hk => by
        have hb := (mem_ternaryRels.mp (hh_rels k)).1
        have hsub : supp (h k) ⊆ S := fun i hi => hsupp k i (by simpa [supp] using hi)
        have hcard : (supp (h k)).card = S.card := by
          rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hb)]
          exact (Finset.mem_filter.mp hk).2
        exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      have heven_diff : ∀ k ∈ F, ∀ i : Fin n, 2 ∣ (h k i - h k0 i) := fun k hk i => by
        have hbk := (mem_ternaryRels.mp (hh_rels k)).1 i
        have hb0 := (mem_ternaryRels.mp (hh_rels k0)).1 i
        by_cases hiS : i ∈ S
        · have hk_ne : h k i ≠ 0 := by
            have : i ∈ supp (h k) := by rw [hsupp_F k hk]; exact hiS
            simpa [supp] using this
          have h0_ne : h k0 i ≠ 0 := by
            have : i ∈ supp (h k0) := by rw [hsupp_F k0 hk0]; exact hiS
            simpa [supp] using this
          rcases hbk with a1 | a1 | a1 <;> rcases hb0 with a2 | a2 | a2 <;>
            simp_all
        · have hk_z : h k i = 0 := by by_contra hne; exact hiS (hsupp k i hne)
          have h0_z : h k0 i = 0 := by by_contra hne; exact hiS (hsupp k0 i hne)
          simp [hk_z, h0_z]
      let h' : Fin r → Fin n → ℤ := fun k i =>
        if k ∈ F ∧ k ≠ k0 then (h k i - h k0 i) / 2 else h k i
      have hh'_eq_R : ∀ k : Fin r, ∀ i : Fin n,
          (h' k i : ℝ) = if k ∈ F ∧ k ≠ k0 then (1 / 2 : ℝ) * (h k i : ℝ) - (1 / 2 : ℝ) * (h k0 i : ℝ)
                         else (h k i : ℝ) := by
        intro k i
        dsimp [h']
        split_ifs with hcond
        · obtain ⟨q, hq⟩ := heven_diff k hcond.1 i
          have hdiv : (h k i - h k0 i) / 2 = q := by rw [hq]; omega
          rw [hdiv]
          have hqR : (h k i : ℝ) - (h k0 i : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
          linarith
        · rfl
      -- Matrix relation `H' = M * H` where `M` has diagonal `1` or `1/2` and column `k0` entries `-1/2`!
      let M : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun k j =>
        if k ∈ F ∧ k ≠ k0 then
          if j = k then (1 / 2 : ℝ) else if j = k0 then -(1 / 2 : ℝ) else 0
        else
          if j = k then 1 else 0
      let Hmat : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun k i => (h k i : ℝ)
      let H'mat : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun k i => (h' k i : ℝ)
      have hH'_mul : H'mat = M * Hmat := by
        ext k i
        simp only [H'mat, Hmat, M, Matrix.mul_apply, Matrix.of_apply, hh'_eq_R]
        split_ifs with hcond
        · have hne : k ≠ k0 := hcond.2
          rw [Finset.sum_eq_add k k0 hne (fun j _ hj => by simp [hj.1, hj.2]) (fun h => absurd (Finset.mem_univ k) h) (fun h => absurd (Finset.mem_univ k0) h)]
          simp [hne.symm]; ring
        · simp
      -- Compute `M.det = (1 / 2) ^ (F.card - 1)` by noting `M` is triangular after swapping `k0` to `0`?
      -- Even simpler: `M = D * U` where `D = diag(if k ∈ F ∧ k ≠ k0 then 1/2 else 1)` and `U = 1 - E_{F\{k0}, k0}` (`U.det = 1` by `det_updateColumn` or induction on `F.erase k0`)!
      let diagM : Fin r → ℝ := fun k => if k ∈ F ∧ k ≠ k0 then (1 / 2 : ℝ) else 1
      let U : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun k j =>
        if j = k then 1 else if k ∈ F ∧ k ≠ k0 ∧ j = k0 then -1 else 0
      have hM_fac : M = Matrix.diagonal diagM * U := by
        ext k j
        simp only [M, diagM, U, Matrix.diagonal_mul, Matrix.of_apply]
        split_ifs with h1 h2 h3 <;> simp_all
      -- Prove `U.det = 1` via `U = 1 + N` where `N` only has entries in column `k0` with `N k0 k0 = 0`,
      -- so `U` is a product of elementary row operations!
      have hU_det : U.det = 1 := by
        have hstep : ∀ (T : Finset (Fin r)), k0 ∉ T →
            (Matrix.of fun k j : Fin r =>
              if j = k then (1 : ℝ) else if k ∈ T ∧ j = k0 then -1 else 0).det = 1 := by
          intro T
          induction T using Finset.induction with
          | empty =>
            intro _
            have : (Matrix.of fun k j : Fin r =>
                if j = k then (1 : ℝ) else if k ∈ (∅ : Finset (Fin r)) ∧ j = k0 then -1 else 0) = 1 := by
              ext k j; simp [Matrix.one_apply, eq_comm]
            rw [this, Matrix.det_one]
          | @insert x T hx ih =>
            intro hk0_not
            have hx_ne : x ≠ k0 := fun h => hk0_not (h ▸ Finset.mem_insert_self _ _)
            have hk0_T : k0 ∉ T := fun h => hk0_not (Finset.mem_insert_of_mem h)
            let MT : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun k j =>
              if j = k then 1 else if k ∈ T ∧ j = k0 then -1 else 0
            let MT' : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun k j =>
              if j = k then 1 else if k ∈ insert x T ∧ j = k0 then -1 else 0
            have hupd : MT' = MT.updateRow x (MT x + (-1 : ℝ) • MT k0) := by
              ext k j
              by_cases hkx : k = x
              · subst hkx
                simp only [MT', MT, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, Matrix.of_apply, Finset.mem_insert_self, true_and]
                by_cases hjk : j = k
                · subst hjk; simp [hx_ne]
                · by_cases hjk0 : j = k0
                  · subst hjk0; simp [hx_ne.symm, hx]
                  · simp [hjk, hjk0]
              · simp [MT', MT, hkx]
            rw [show (Matrix.of fun k j : Fin r =>
                if j = k then (1 : ℝ) else if k ∈ insert x T ∧ j = k0 then -1 else 0) = MT' from rfl]
            rw [hupd, Matrix.det_updateRow_add_smul_self MT hx_ne]
            exact ih hk0_T
        have hU_eq : U = Matrix.of fun k j : Fin r =>
            if j = k then (1 : ℝ) else if k ∈ F.erase k0 ∧ j = k0 then -1 else 0 := by
          ext k j
          by_cases h1 : j = k <;> by_cases h2 : k ∈ F <;> by_cases h3 : k = k0 <;> by_cases h4 : j = k0 <;>
            simp [U, h1, h2, h3, h4]
        rw [hU_eq]
        exact hstep (F.erase k0) (Finset.notMem_erase k0 F)
      have hM_det : M.det = (1 / 2 : ℝ) ^ (F.card - 1) := by
        rw [hM_fac, Matrix.det_mul, hU_det, mul_one, Matrix.det_diagonal]
        have hprod : (∏ k : Fin r, diagM k) = ∏ k ∈ F.erase k0, (1 / 2 : ℝ) := by
          rw [← Finset.prod_subset (Finset.subset_univ (F.erase k0))]
          · refine Finset.prod_congr rfl fun k hk => ?_
            have h1 := Finset.mem_erase.mp hk
            simp [diagM, h1.1, h1.2]
          · intro k _ hk
            have : ¬ (k ∈ F ∧ k ≠ k0) := fun h => hk (Finset.mem_erase.mpr ⟨h.2, h.1⟩)
            simp [diagM, this]
        rw [hprod, Finset.prod_const, Finset.card_erase_of_mem hk0]
      have hM_unit : IsUnit M.det := by
        rw [hM_det]; exact isUnit_iff_ne_zero.mpr (by positivity)
      -- Linear independence & same ℝ-span of `h'`!
      have hh'_li : LinearIndependent ℝ (fun k i => (h' k i : ℝ)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hMc : ∑ j : Fin r, (Mᵀ.mulVec c) j • (fun i : Fin n => (h j i : ℝ)) = 0 := by
          funext i
          have hi := congrFun hc i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          have hmul : ∑ j : Fin r, (Mᵀ.mulVec c) j * Hmat j i = ∑ k : Fin r, c k * H'mat k i := by
            rw [hH'_mul]
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
              Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
          change ∑ j : Fin r, (Mᵀ.mulVec c) j * Hmat j i = 0
          rw [hmul]; exact hi
        have hMtc0 : Mᵀ.mulVec c = 0 := by
          ext j; exact Fintype.linearIndependent_iff.mp hh_li _ hMc j
        have hMT_unit : IsUnit Mᵀ.det := by rw [Matrix.det_transpose]; exact hM_unit
        have hc0 : c = 0 := by
          have := congrArg (Mᵀ⁻¹.mulVec) hMtc0
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mᵀ hMT_unit, Matrix.one_mulVec,
              Matrix.mulVec_zero] at this
          exact this
        intro k; rw [hc0]; rfl
      have hspan_eq : Submodule.span ℝ (Set.range fun k i => (h' k i : ℝ)) =
          Submodule.span ℝ (Set.range fun k i => (h k i : ℝ)) := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          have hrow : (fun i : Fin n => (h' k i : ℝ)) =
              ∑ j : Fin r, M k j • (fun i : Fin n => (h j i : ℝ)) := by
            funext i
            have := congrFun (congrFun hH'_mul k) i
            simpa [H'mat, Hmat, Matrix.mul_apply, Finset.sum_apply] using this
          change (fun i : Fin n => (h' k i : ℝ)) ∈ _
          rw [hrow]
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          have hH_mul : Hmat = M⁻¹ * H'mat := by
            rw [hH'_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mul]
          have hrow : (fun i : Fin n => (h k i : ℝ)) =
              ∑ j : Fin r, M⁻¹ k j • (fun i : Fin n => (h' j i : ℝ)) := by
            funext i
            have := congrFun (congrFun hH_mul k) i
            simpa [H'mat, Hmat, Matrix.mul_apply, Finset.sum_apply] using this
          change (fun i : Fin n => (h k i : ℝ)) ∈ _
          rw [hrow]
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      -- Orthogonality & support of `h'`!
      have hh'_orth : ∀ k : Fin r, ∑ i : Fin n, h' k i * (v i : ℤ) = 0 := fun k => by
        have h1 : (∑ i : Fin n, (h' k i : ℝ) * (v i : ℝ)) = 0 := by
          have ho : ∀ j : Fin r, ∑ i : Fin n, (h j i : ℝ) * (v i : ℝ) = 0 := fun j => by
            exact_mod_cast (mem_ternaryRels.mp (hh_rels j)).2
          calc ∑ i : Fin n, (h' k i : ℝ) * (v i : ℝ)
              = ∑ i : Fin n, (∑ j : Fin r, M k j * (h j i : ℝ)) * (v i : ℝ) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have := congrFun (congrFun hH'_mul k) i
                  simpa [H'mat, Hmat, Matrix.mul_apply] using congrArg (· * (v i : ℝ)) this
            _ = ∑ j : Fin r, M k j * (∑ i : Fin n, (h j i : ℝ) * (v i : ℝ)) := by
                  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
            _ = 0 := by simp [ho]
        exact_mod_cast h1
      have hh'_supp : ∀ k : Fin r, ∀ i : Fin n, h' k i ≠ 0 → i ∈ S := fun k i hne => by
        dsimp [h'] at hne
        split_ifs at hne with hcond
        · by_contra hiS
          have h1 : h k i = 0 := by by_contra h0; exact hiS (hsupp k i h0)
          have h2 : h k0 i = 0 := by by_contra h0; exact hiS (hsupp k0 i h0)
          simp [h1, h2] at hne
        · exact hsupp k i hne
      -- Determinant bound: `det(H' H'ᵀ) = (1/4)^(t-1) * det(H Hᵀ) ≤ a^t (a-2)^(r-t) / 4^(t-1) ≤ a (a-2)^(r-1)`!
      have hdet_bound : (H'mat * H'matᵀ).det ≤ (a : ℝ) * ((a - 2 : ℕ) ^ (r - 1) : ℝ) := by
        have hdet_eq : (H'mat * H'matᵀ).det = M.det ^ 2 * (Hmat * Hmatᵀ).det := by
          rw [hH'_mul, Matrix.transpose_mul]
          calc (M * Hmat * (Hmatᵀ * Mᵀ)).det
              = (M * (Hmat * Hmatᵀ) * Mᵀ).det := by simp only [Matrix.mul_assoc]
            _ = M.det * (Hmat * Hmatᵀ).det * Mᵀ.det := by rw [Matrix.det_mul, Matrix.det_mul]
            _ = M.det ^ 2 * (Hmat * Hmatᵀ).det := by rw [Matrix.det_transpose]; ring
        have hprod_le : (∏ k : Fin r, (l1Weight (h k) : ℝ)) ≤
            (a : ℝ) ^ F.card * ((a - 2 : ℕ) : ℝ) ^ (r - F.card) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin r => l1Weight (h k) = a)]
          have hL : (∏ k ∈ F, (l1Weight (h k) : ℝ)) = (a : ℝ) ^ F.card := by
            rw [Finset.prod_congr rfl fun k hk =>
                show (l1Weight (h k) : ℝ) = (a : ℝ) by exact_mod_cast (Finset.mem_filter.mp hk).2,
                Finset.prod_const]
          have hR : (∏ k ∈ Finset.univ.filter (fun k : Fin r => ¬ l1Weight (h k) = a), (l1Weight (h k) : ℝ)) ≤
              ((a - 2 : ℕ) : ℝ) ^ (r - F.card) := by
            have hcard : (Finset.univ.filter (fun k : Fin r => ¬ l1Weight (h k) = a)).card = r - F.card := by
              have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
                (p := fun k => l1Weight (h k) = a)
              simp only [Finset.card_univ, Fintype.card_fin] at hadd
              change F.card + _ = r at hadd
              omega
            rw [← hcard, ← Finset.prod_const]
            refine prod_le_prod_nonneg _ (fun _ _ => Nat.cast_nonneg _) fun k hk => ?_
            have hnotF : k ∉ F := fun h => (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp h).2
            exact_mod_cast hwt_notF k hnotF
          exact mul_le_mul (le_of_eq hL) hR (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
        rw [hdet_eq, hM_det]
        have h4 : ((1 / 2 : ℝ) ^ (F.card - 1)) ^ 2 = (1 / 4 : ℝ) ^ (F.card - 1) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h4]
        refine le_trans (mul_le_mul_of_nonneg_left (le_trans hHad hprod_le) (by positivity)) ?_
        -- Now prove `(1/4)^(t-1) * a^t * (a-2)^(r-t) ≤ a * (a-2)^(r-1)` since `a ≤ 4 * (a - 2)` for `a ≥ 3`!
        let t := F.card
        have ht1 : 1 ≤ t := Finset.card_pos.mpr ⟨k0, hk0⟩
        have htr : t ≤ r := by
          calc t ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = r := by simp
        have hstep : (a : ℝ) ^ (t - 1) ≤ (4 * ((a - 2 : ℕ) : ℝ)) ^ (t - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg a) (by
            have : a ≤ 4 * (a - 2) := by omega
            exact_mod_cast this) (t - 1)
        have hat : (a : ℝ) ^ t = (a : ℝ) * (a : ℝ) ^ (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm]
        have hpow_add : ((a - 2 : ℕ) : ℝ) ^ (t - 1) * ((a - 2 : ℕ) : ℝ) ^ (r - t) =
            ((a - 2 : ℕ) : ℝ) ^ (r - 1) := by
          rw [← pow_add]; congr 1; omega
        have h4cancel : (1 / 4 : ℝ) ^ (t - 1) * (4 : ℝ) ^ (t - 1) = 1 := by
          rw [← mul_pow]; norm_num
        calc (1 / 4 : ℝ) ^ (t - 1) * ((a : ℝ) ^ t * ((a - 2 : ℕ) : ℝ) ^ (r - t))
            = (a : ℝ) * ((1 / 4 : ℝ) ^ (t - 1) * (a : ℝ) ^ (t - 1) * ((a - 2 : ℕ) : ℝ) ^ (r - t)) := by
                rw [hat]; ring
          _ ≤ (a : ℝ) * ((1 / 4 : ℝ) ^ (t - 1) * (4 * ((a - 2 : ℕ) : ℝ)) ^ (t - 1) * ((a - 2 : ℕ) : ℝ) ^ (r - t)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hstep (by positivity)) (pow_nonneg (Nat.cast_nonneg _) _))
                  (Nat.cast_nonneg a)
          _ = (a : ℝ) * (((1 / 4 : ℝ) ^ (t - 1) * (4 : ℝ) ^ (t - 1)) * (((a - 2 : ℕ) : ℝ) ^ (t - 1) * ((a - 2 : ℕ) : ℝ) ^ (r - t))) := by
                rw [mul_pow]; ring
          _ = (a : ℝ) * ((a - 2 : ℕ) : ℝ) ^ (r - 1) := by rw [h4cancel, hpow_add, one_mul]
      refine ⟨h', hh'_li, hh'_orth, hh'_supp, hspan_eq, ?_⟩
      have hne_ev : ¬ Even S.card := ha_even
      simp only [hne_ev, ↓reduceIte]
      exact hdet_bound

/-- **At Most One Full-Support Row in a Greedy Odd Basis (`greedy_at_most_one_full_odd`):**
If `h : Fin r → Fin n → ℤ` is a greedy odd basis (`2 ≤ r`) with union support `S` of
**odd** cardinality `a = S.card`, then at most one basis vector has full weight `a`,
so `l1Weight (h ⟨r - 2, _⟩) ≤ a - 2`. -/
theorem greedy_at_most_one_full_odd {n r : ℕ} (hr2 : 2 ≤ r) {v : Fin n → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin r → Fin n → ℤ}
    (hh_rels : ∀ k : Fin r, h k ∈ ternaryRels v)
    (hh_odd : ∀ k : Fin r, Odd (l1Weight (h k)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin r, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_greedy : ∀ (k : Fin r), ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∉ Submodule.span ℚ (Set.range fun j : Fin k.1 => vecQ (h ⟨j.1, by omega⟩)) →
      l1Weight (h k) ≤ l1Weight x)
    {S : Finset (Fin n)} (ha_odd : Odd S.card)
    (hsupp : ∀ k : Fin r, ∀ i : Fin n, h k i ≠ 0 → i ∈ S) :
    l1Weight (h ⟨r - 2, by omega⟩) ≤ S.card - 2 := by
  classical
  have hwt_le : ∀ k : Fin r, l1Weight (h k) ≤ S.card := fun k => by
    have hb := (mem_ternaryRels.mp (hh_rels k)).1
    rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr hb)]
    exact Finset.card_le_card fun i hi => hsupp k i (by simpa [supp] using hi)
  let k1 : Fin r := ⟨r - 2, by omega⟩
  let k2 : Fin r := ⟨r - 1, by omega⟩
  have hle1 : l1Weight (h k1) ≤ S.card := hwt_le k1
  have hne : l1Weight (h k1) ≠ S.card := by
    intro hfull1
    have hfull2 : l1Weight (h k2) = S.card :=
      le_antisymm (hwt_le k2) (hfull1 ▸ hh_mono k1 k2 (by exact Fin.mk_le_mk.mpr (by omega)))
    have hb1 := (mem_ternaryRels.mp (hh_rels k1)).1
    have hb2 := (mem_ternaryRels.mp (hh_rels k2)).1
    have hs1 : supp (h k1) = S := Finset.eq_of_subset_of_card_le
      (fun i hi => hsupp k1 i (by simpa [supp] using hi))
      (by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hb1), hfull1])
    have hs2 : supp (h k2) = S := Finset.eq_of_subset_of_card_le
      (fun i hi => hsupp k2 i (by simpa [supp] using hi))
      (by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hb2), hfull2])
    have hsv : suppVec (h k2) = suppVec (h k1) := by
      funext i
      have hsub : ∀ {y : Fin n → ℤ}, (∀ j, y j = -1 ∨ y j = 0 ∨ y j = 1) →
          suppVec y i = if i ∈ supp y then 1 else 0 := fun hy => by
        rcases hy i with h | h | h <;> simp [supp, suppVec, h]
      rw [hsub hb2, hsub hb1, hs2, hs1]
    have hprops := halfSum_halfDiff_props (hh_rels k1) (hh_rels k2) hsv
    have hs_ne : halfSum (h k1) (h k2) ≠ 0 := by
      intro h0
      have hneg := hprops.2.2.2.1.mp h0
      have hdep := Fintype.linearIndependent_iff.mp hh_li
        (fun j => if j = k1 then (1 : ℚ) else if j = k2 then 1 else 0)
        (by
          funext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hk12 : k1 ≠ k2 := by intro heq; have := congrArg Fin.val heq; dsimp [k1, k2] at this; omega
          rw [Finset.sum_eq_add k1 k2 hk12 (fun j _ hj => by simp [hj.1, hj.2])
              (fun h => absurd (Finset.mem_univ k1) h) (fun h => absurd (Finset.mem_univ k2) h)]
          simp [hk12.symm, vecQ, hneg]) k1
      simp at hdep
    have hd_ne : halfDiff (h k1) (h k2) ≠ 0 := by
      intro h0
      have hpos := hprops.2.2.2.2.1.mp h0
      have hdep := Fintype.linearIndependent_iff.mp hh_li
        (fun j => if j = k1 then (1 : ℚ) else if j = k2 then -1 else 0)
        (by
          funext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hk12 : k1 ≠ k2 := by intro heq; have := congrArg Fin.val heq; dsimp [k1, k2] at this; omega
          rw [Finset.sum_eq_add k1 k2 hk12 (fun j _ hj => by simp [hj.1, hj.2])
              (fun h => absurd (Finset.mem_univ k1) h) (fun h => absurd (Finset.mem_univ k2) h)]
          simp [hk12.symm, vecQ, hpos]) k1
      simp at hdep
    have hw_s := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.1 hs_ne
    have hw_d := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hprops.2.1 hd_ne
    have hsum_w : l1Weight (halfSum (h k1) (h k2)) + l1Weight (halfDiff (h k1) (h k2)) = S.card := by
      rw [hprops.2.2.1, hfull1]
    -- One of `halfSum`, `halfDiff` is odd with weight `≤ S.card - 3 < S.card`!
    have hcontra_odd : ∀ (w : Fin n → ℤ) (s1 s2 : ℚ), s1 ≠ 0 → s2 ≠ 0 →
        w ∈ ternaryRels v → Odd (l1Weight w) → l1Weight w < S.card →
        vecQ w = s1 • vecQ (h k1) + s2 • vecQ (h k2) → False := by
      intro w s1 s2 hs1_ne hs2_ne hw_r hw_odd hw_lt hw_eq
      have hw_mem : vecQ w ∈ Submodule.span ℚ (Set.range fun j : Fin k1.1 => vecQ (h ⟨j.1, by omega⟩)) := by
        by_contra hnot
        have := hh_greedy k1 w (Finset.mem_filter.mpr ⟨hw_r, hw_odd⟩) hnot
        omega
      rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
      obtain ⟨c, hc⟩ := hw_mem
      -- `∑_{j < r-2} c j • vecQ (h j) - s1 • vecQ (h k1) - s2 • vecQ (h k2) = 0` contradicts `hh_li`!
      let coeff : Fin r → ℚ := fun j =>
        if hj : j.1 < r - 2 then c ⟨j.1, hj⟩
        else if j = k1 then -s1
        else -s2
      have hzero : ∑ j : Fin r, coeff j • vecQ (h j) = 0 := by
        have hsplit : ∑ j : Fin r, coeff j • vecQ (h j) =
            (∑ j : Fin k1.1, c j • vecQ (h ⟨j.1, by omega⟩)) +
            (-s1) • vecQ (h k1) + (-s2) • vecQ (h k2) := by
          have hfin : ∀ (m : ℕ) (hm : m ≤ r) (f : Fin r → Fin n → ℚ),
              (∑ j : Fin m, f ⟨j.1, by omega⟩) =
              Finset.sum (Finset.univ.filter fun j : Fin r => j.1 < m) f := by
            intro m hm f
            refine Finset.sum_bij (fun (j : Fin m) _ => ⟨j.1, by omega⟩)
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r => j.1 < r - 2)]
          have hL : Finset.sum (Finset.univ.filter fun j : Fin r => j.1 < r - 2)
              (fun j => coeff j • vecQ (h j)) =
              ∑ j : Fin k1.1, c j • vecQ (h ⟨j.1, by omega⟩) := by
            rw [← hfin k1.1 (by dsimp [k1]; omega) (fun j => coeff j • vecQ (h j))]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hlt : j.1 < r - 2 := j.2
            simp [coeff, hlt]
          have hR_set : Finset.univ.filter (fun j : Fin r => ¬ j.1 < r - 2) = {k1, k2} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff, k1, k2]; omega
          have hk12 : k1 ≠ k2 := by intro heq; have := congrArg Fin.val heq; dsimp [k1, k2] at this; omega
          rw [hL, hR_set, Finset.sum_pair hk12]
          have hc1 : coeff k1 = -s1 := by simp [coeff, k1]
          have hc2 : coeff k2 = -s2 := by
            simp [coeff, k2, show ¬(r - 1 < r - 2) by omega, hk12.symm]
          rw [hc1, hc2, add_assoc]
        rw [hsplit, hc, hw_eq]
        funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
      have h0 := Fintype.linearIndependent_iff.mp hh_li coeff hzero k1
      have hc1 : coeff k1 = -s1 := by simp [coeff, k1]
      rw [hc1] at h0
      exact hs1_ne (neg_eq_zero.mp h0)
    by_cases hodd_s : Odd (l1Weight (halfSum (h k1) (h k2)))
    · exact hcontra_odd (halfSum (h k1) (h k2)) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
        hprops.1 hodd_s (by omega) (by
          funext i
          have h1 := congrFun hprops.2.2.2.2.2.2.2.1 i
          simp only [vecQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1Q : (h k2 i : ℚ) = 2 * (halfSum (h k1) (h k2) i : ℚ) - (h k1 i : ℚ) := by
            exact_mod_cast h1
          linarith)
    · have hodd_d : Odd (l1Weight (halfDiff (h k1) (h k2))) := by
        have hev := Nat.not_odd_iff_even.mp hodd_s
        rcases hev with ⟨a1, ha1⟩
        rcases ha_odd with ⟨a2, ha2⟩
        exact ⟨a2 - a1, by omega⟩
      exact hcontra_odd (halfDiff (h k1) (h k2)) (1 / 2) (-(1 / 2)) (by norm_num) (by norm_num)
        hprops.2.1 hodd_d (by omega) (by
          funext i
          have h1 := congrFun hprops.2.2.2.2.2.2.2.2 i
          simp only [vecQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1Q : (h k2 i : ℚ) = (h k1 i : ℚ) - 2 * (halfDiff (h k1) (h k2) i : ℚ) := by
            exact_mod_cast h1
          linarith)
  rcases hh_odd k1 with ⟨t, ht⟩
  rcases ha_odd with ⟨m, hm⟩
  change l1Weight (h k1) ≤ S.card - 2
  omega

end ParityAndFullSupport

/-! ### Section 3: Support-Prefix Gain `γ(r, a)` (`affine_density_bound`, `support_clearance`,
    and Unified Support + Center Flag Bound) -/

section SupportGain

/-- Coordinate subspace `ℚ^S ⊆ ℚ^N` of vectors vanishing outside `S`. -/
def coordSubspace {N : ℕ} (S : Finset (Fin N)) : Submodule ℚ (Fin N → ℚ) where
  carrier := { u | ∀ i : Fin N, i ∉ S → u i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' c _ ha i hi := by simp [ha i hi]

/-- Dimension `d_U(S) = dim(U ∩ ℚ^S)` of a rational subspace restricted to `S`. -/
noncomputable def dimOn {N : ℕ} (U : Submodule ℚ (Fin N → ℚ)) (S : Finset (Fin N)) : ℕ :=
  Module.finrank ℚ ↥(U ⊓ coordSubspace S)

/-- Union support of a rational subspace `U ⊆ ℚ^N`. -/
noncomputable def suppSub {N : ℕ} (U : Submodule ℚ (Fin N → ℚ)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun i : Fin N => ∃ u ∈ U, u i ≠ 0

private theorem mem_suppSub_of_ne_zero {N : ℕ} {U : Submodule ℚ (Fin N → ℚ)}
    {u : Fin N → ℚ} (hu : u ∈ U) {i : Fin N} (hi : u i ≠ 0) : i ∈ suppSub U := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, u, hu, hi⟩

private theorem suppSub_subset_of_le_coordSubspace {N : ℕ} {U : Submodule ℚ (Fin N → ℚ)}
    {S : Finset (Fin N)} (hU : U ≤ coordSubspace S) : suppSub U ⊆ S := by
  classical
  intro i hi
  obtain ⟨u, hu, hui⟩ := (Finset.mem_filter.mp hi).2
  by_contra hiS
  exact hui (hU hu i hiS)

/-- Squared `r × r` minor of `H : Matrix (Fin r) (Fin N) ℝ` on column subset `B`. -/
private noncomputable def minorSq {r N : ℕ} (H : Matrix (Fin r) (Fin N) ℝ)
    (B : Finset (Fin N)) : ℝ :=
  if hB : B.card = r then (H.submatrix id (B.orderEmbOfFin hB)).det ^ 2 else 0

private theorem minorSq_nonneg {r N : ℕ} (H : Matrix (Fin r) (Fin N) ℝ) (B : Finset (Fin N)) :
    0 ≤ minorSq H B := by
  unfold minorSq; split_ifs; exact sq_nonneg _; exact le_rfl

/-- Cauchy–Binet formula for `det(H * diag(a) * Hᵀ)` using `minorSq`. -/
private theorem det_gram_diag_eq_sum_minorSq {r N : ℕ}
    (H : Matrix (Fin r) (Fin N) ℝ) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ((H * Matrix.diagonal a) * Hᵀ).det =
      ∑ B ∈ Finset.powersetCard r Finset.univ, minorSq H B * ∏ j ∈ B, a j := by
  let s : Fin N → ℝ := fun i => Real.sqrt (a i)
  let Hs : Matrix (Fin r) (Fin N) ℝ := H * Matrix.diagonal s
  have hG : (H * Matrix.diagonal a) * Hᵀ = Hs * Hsᵀ := by
    ext k l
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    dsimp only [Hs]
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.mul_diagonal]
    have hsq : s i * s i = a i := Real.mul_self_sqrt (ha i)
    calc H k i * a i * H l i = H k i * (s i * s i) * H l i := by rw [hsq]
      _ = H k i * s i * (H l i * s i) := by ring
  rw [hG, det_mul_cauchy_binet]
  rw [← Finset.sum_attach (Finset.powersetCard r Finset.univ)]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hIcard : I.1.card = r := (Finset.mem_powersetCard.mp I.2).2
  let emb := I.1.orderEmbOfFin hIcard
  have hT : (Hsᵀ.submatrix emb id).det = (Hs.submatrix id emb).det := by
    have : Hsᵀ.submatrix emb id = (Hs.submatrix id emb)ᵀ := rfl
    rw [this, Matrix.det_transpose]
  rw [hT]
  have hsub : Hs.submatrix id emb = H.submatrix id emb * Matrix.diagonal (fun k => s (emb k)) := by
    ext k l
    simp only [Hs, Matrix.submatrix_apply, Matrix.mul_diagonal, id_eq]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
  have hprod_sq : (∏ k : Fin r, s (emb k)) * (∏ k : Fin r, s (emb k)) = ∏ j ∈ I.1, a j := by
    rw [← Finset.prod_mul_distrib]
    have h1 : (∏ k : Fin r, s (emb k) * s (emb k)) = ∏ k : Fin r, a (emb k) :=
      Finset.prod_congr rfl fun k _ => Real.mul_self_sqrt (ha (emb k))
    rw [h1]
    rw [← Finset.prod_attach I.1]
    refine Finset.prod_bij (fun k _ => I.1.orderIsoOfFin hIcard k)
      (fun _ _ => Finset.mem_univ _)
      (fun k1 _ k2 _ h => (I.1.orderIsoOfFin hIcard).injective h)
      (fun x _ => ⟨(I.1.orderIsoOfFin hIcard).symm x, Finset.mem_univ _, by simp⟩)
      (fun _ _ => rfl)
  unfold minorSq
  simp only [hIcard, ↓reduceDIte]
  calc (H.submatrix id emb).det * (∏ k : Fin r, s (emb k)) *
        ((H.submatrix id emb).det * (∏ k : Fin r, s (emb k)))
      = (H.submatrix id emb).det ^ 2 * ((∏ k : Fin r, s (emb k)) * (∏ k : Fin r, s (emb k))) := by ring
    _ = (H.submatrix id emb).det ^ 2 * ∏ j ∈ I.1, a j := by rw [hprod_sq]

/-- Positive definiteness, symmetry, and invertibility of `G = H * diag(a) * Hᵀ` for positive `a`
and linearly independent rows of `H`. -/
private theorem gram_diag_posDef {r N : ℕ}
    (H : Matrix (Fin r) (Fin N) ℝ)
    (hh_li : LinearIndependent ℝ (fun k i => H k i))
    (a : Fin N → ℝ) (ha : ∀ i, 0 < a i) :
    let G := (H * Matrix.diagonal a) * Hᵀ
    Gᵀ = G ∧
    (∀ y : Fin r → ℝ, y ≠ 0 → 0 < dotProduct y (G.mulVec y)) ∧
    0 < G.det ∧ IsUnit G.det ∧
    G⁻¹ᵀ = G⁻¹ ∧
    (∀ y : Fin r → ℝ, y ≠ 0 → 0 < dotProduct y (G⁻¹.mulVec y)) := by
  intro G
  have hG_entry : ∀ k l : Fin r, G k l = ∑ i : Fin N, H k i * a i * H l i := fun k l => by
    dsimp [G]; rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hG_sym : Gᵀ = G := by
    ext k l; rw [Matrix.transpose_apply, hG_entry l k, hG_entry k l]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hG_quad : ∀ y : Fin r → ℝ,
      dotProduct y (G.mulVec y) = ∑ i : Fin N, a i * (∑ k : Fin r, y k * H k i) ^ 2 := by
    intro y
    simp only [dotProduct, Matrix.mulVec, hG_entry]
    have h1 : ∑ k : Fin r, y k * ∑ l : Fin r, (∑ i : Fin N, H k i * a i * H l i) * y l =
        ∑ i : Fin N, a i * ((∑ k : Fin r, y k * H k i) * (∑ l : Fin r, y l * H l i)) := by
      calc ∑ k : Fin r, y k * ∑ l : Fin r, (∑ i : Fin N, H k i * a i * H l i) * y l
          = ∑ k : Fin r, ∑ l : Fin r, ∑ i : Fin N, y k * (H k i * a i * H l i * y l) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ l : Fin r, ∑ k : Fin r, ∑ i : Fin N, y k * (H k i * a i * H l i * y l) :=
              Finset.sum_comm
        _ = ∑ l : Fin r, ∑ i : Fin N, ∑ k : Fin r, y k * (H k i * a i * H l i * y l) :=
              Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ i : Fin N, ∑ l : Fin r, ∑ k : Fin r, y k * (H k i * a i * H l i * y l) :=
              Finset.sum_comm
        _ = ∑ i : Fin N, a i * ((∑ k : Fin r, y k * H k i) * (∑ l : Fin r, y l * H l i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    simpa only [sq] using h1
  have hG_pos : ∀ y : Fin r → ℝ, y ≠ 0 → 0 < dotProduct y (G.mulVec y) := by
    intro y hy
    rw [hG_quad y]
    have hne : ∃ i : Fin N, ∑ k : Fin r, y k * H k i ≠ 0 := by
      by_contra hall; push Not at hall
      have hcomb : ∑ k : Fin r, y k • (fun i => H k i) = 0 := by
        funext i; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall i
      exact hy (funext fun k => Fintype.linearIndependent_iff.mp hh_li y hcomb k)
    obtain ⟨i0, hi0⟩ := hne
    exact Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (ha i)) (sq_nonneg _))
      ⟨i0, Finset.mem_univ i0, mul_pos (ha i0) (sq_pos_of_ne_zero hi0)⟩
  have hG_inj : Function.Injective G.mulVec := by
    intro y1 y2 h12
    by_contra hne
    have h0 : G.mulVec (y1 - y2) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
    have hpos := hG_pos (y1 - y2) (sub_ne_zero.mpr hne)
    rw [h0, dotProduct_zero] at hpos
    linarith
  have hG_unit : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (Matrix.mulVec_injective_iff_isUnit.mp hG_inj)
  have hG_det_nn : 0 ≤ G.det := by
    rw [det_gram_diag_eq_sum_minorSq H a (fun i => le_of_lt (ha i))]
    exact Finset.sum_nonneg fun B _ =>
      mul_nonneg (minorSq_nonneg H B) (Finset.prod_nonneg fun j _ => le_of_lt (ha j))
  have hG_det_pos : 0 < G.det := lt_of_le_of_ne hG_det_nn (Ne.symm (isUnit_iff_ne_zero.mp hG_unit))
  have hGinv_sym : G⁻¹ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hG_sym]
  have hGinv_pos : ∀ y : Fin r → ℝ, y ≠ 0 → 0 < dotProduct y (G⁻¹.mulVec y) := by
    intro y hy
    let z : Fin r → ℝ := G⁻¹.mulVec y
    have hz_ne : z ≠ 0 := by
      intro hz0
      have h1 : G.mulVec z = y := by
        dsimp [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_unit, Matrix.one_mulVec]
      rw [hz0, Matrix.mulVec_zero] at h1
      exact hy h1.symm
    have hGz : G.mulVec z = y := by
      dsimp [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_unit, Matrix.one_mulVec]
    have heq : dotProduct y (G⁻¹.mulVec y) = dotProduct z (G.mulVec z) := by
      change dotProduct y z = dotProduct z (G.mulVec z)
      rw [dotProduct_comm, hGz]
    rw [heq]
    exact hG_pos z hz_ne
  exact ⟨hG_sym, hG_pos, hG_det_pos, hG_unit, hGinv_sym, hGinv_pos⟩

/-- **Projection–Gradient Identity via Cauchy–Binet + Sylvester (`det_one_add_mul_comm`):**
For `H : Matrix (Fin r) (Fin N) ℝ` with linearly independent rows and any `x : Fin N → ℝ`, let
`a i = exp (x i)`, `G = H * diag(a) * Hᵀ`, `ℬ = { B | |B| = r ∧ minorSq H B > 0 }`, and
`p i = a i * (Hᵀ * G⁻¹ * H) i i`. Then `ℬ` is nonempty, `G.det = ∑_{B ∈ ℬ} minorSq H B * exp(∑_{j ∈ B} x j)`,
and for every coordinate `i`:
$$p_i = \frac{\sum_{B \in \mathcal{B},\, i \in B} \text{minorSq}(H, B) \exp(\sum_{j \in B} x_j)}
             {\sum_{B \in \mathcal{B}} \text{minorSq}(H, B) \exp(\sum_{j \in B} x_j)}.$$
In particular, `0 ≤ p i ≤ 1`. -/
private theorem proj_diag_eq_cauchy_binet_ratio {r N : ℕ}
    (H : Matrix (Fin r) (Fin N) ℝ)
    (hh_li : LinearIndependent ℝ (fun k i => H k i))
    (x : Fin N → ℝ) :
    let a : Fin N → ℝ := fun i => Real.exp (x i)
    let G := (H * Matrix.diagonal a) * Hᵀ
    let ℬ : Finset (Finset (Fin N)) := (Finset.powersetCard r Finset.univ).filter fun B => 0 < minorSq H B
    let p : Fin N → ℝ := fun i => a i * dotProduct (fun k => H k i) (G⁻¹.mulVec (fun k => H k i))
    ℬ.Nonempty ∧
    G.det = ∑ B ∈ ℬ, minorSq H B * Real.exp (∑ j ∈ B, x j) ∧
    (∀ i : Fin N,
      p i = (∑ B ∈ ℬ, if i ∈ B then minorSq H B * Real.exp (∑ j ∈ B, x j) else 0) / G.det) ∧
    (∀ i : Fin N, 0 ≤ p i ∧ p i ≤ 1) := by
  intro a G ℬ p
  have ha_pos : ∀ i, 0 < a i := fun i => Real.exp_pos (x i)
  have hPD := gram_diag_posDef H hh_li a ha_pos
  have hG_det_pos : 0 < G.det := hPD.2.2.1
  have hG_unit : IsUnit G.det := hPD.2.2.2.1
  have hdet_sum : ∀ y : Fin N → ℝ,
      ((H * Matrix.diagonal (fun j => Real.exp (y j))) * Hᵀ).det =
      ∑ B ∈ ℬ, minorSq H B * Real.exp (∑ j ∈ B, y j) := by
    intro y
    rw [det_gram_diag_eq_sum_minorSq H (fun j => Real.exp (y j)) (fun j => le_of_lt (Real.exp_pos _))]
    have hprod : ∀ B : Finset (Fin N), (∏ j ∈ B, Real.exp (y j)) = Real.exp (∑ j ∈ B, y j) :=
      fun B => (Real.exp_sum B y).symm
    simp_rw [hprod]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.powersetCard r Finset.univ) (fun B => 0 < minorSq H B)]
    have hzero : (∑ B ∈ (Finset.powersetCard r Finset.univ).filter (fun B => ¬ 0 < minorSq H B),
        minorSq H B * Real.exp (∑ j ∈ B, y j)) = 0 := by
      refine Finset.sum_eq_zero fun B hB => ?_
      have hle : minorSq H B ≤ 0 := not_lt.mp (Finset.mem_filter.mp hB).2
      have h0 : minorSq H B = 0 := le_antisymm hle (minorSq_nonneg H B)
      rw [h0, zero_mul]
    rw [hzero, add_zero]
  have hG_sum : G.det = ∑ B ∈ ℬ, minorSq H B * Real.exp (∑ j ∈ B, x j) := hdet_sum x
  have hℬ_ne : ℬ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hG_sum
    linarith
  have hp_eq : ∀ i : Fin N,
      p i = (∑ B ∈ ℬ, if i ∈ B then minorSq H B * Real.exp (∑ j ∈ B, x j) else 0) / G.det := by
    intro i
    let f : ℝ → ℝ := fun t =>
      ((H * Matrix.diagonal (fun j => Real.exp (x j + if j = i then t else 0))) * Hᵀ).det
    -- Derivative 1 via Cauchy–Binet!
    have hf_cb : ∀ t : ℝ, f t =
        ∑ B ∈ ℬ, minorSq H B * Real.exp ((∑ j ∈ B, x j) + if i ∈ B then t else 0) := by
      intro t
      dsimp only [f]
      rw [hdet_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      congr 2
      rw [Finset.sum_add_distrib]
      congr 1
      by_cases hiB : i ∈ B
      · simp [hiB]
      · simp [hiB]
    have hderiv1 : HasDerivAt f
        (∑ B ∈ ℬ, if i ∈ B then minorSq H B * Real.exp (∑ j ∈ B, x j) else 0) 0 := by
      have hfun : f = fun t => ∑ B ∈ ℬ, minorSq H B * Real.exp ((∑ j ∈ B, x j) + if i ∈ B then t else 0) :=
        funext hf_cb
      rw [hfun]
      have hterm : ∀ B ∈ ℬ, HasDerivAt
          (fun t => minorSq H B * Real.exp ((∑ j ∈ B, x j) + if i ∈ B then t else 0))
          (if i ∈ B then minorSq H B * Real.exp (∑ j ∈ B, x j) else 0) 0 := by
        intro B _
        by_cases hiB : i ∈ B
        · simp only [hiB, ↓reduceIte]
          have h1 : HasDerivAt (fun t : ℝ => (∑ j ∈ B, x j) + t) 1 0 :=
            (hasDerivAt_id (0 : ℝ)).const_add (∑ j ∈ B, x j)
          have h2 : HasDerivAt (fun t : ℝ => Real.exp ((∑ j ∈ B, x j) + t))
              (Real.exp ((∑ j ∈ B, x j) + 0) * 1) 0 := h1.exp
          have h3 := h2.const_mul (minorSq H B)
          simpa using h3
        · simp only [hiB, ↓reduceIte, add_zero]
          exact hasDerivAt_const (0 : ℝ) _
      simpa using HasDerivAt.fun_sum hterm
    -- Derivative 2 via Sylvester's determinant identity `Matrix.det_one_add_mul_comm`!
    have hf_sylv : ∀ t : ℝ, f t = G.det * (1 + (Real.exp t - 1) * p i) := by
      intro t
      let hi_vec : Fin r → ℝ := fun k => H k i
      let gv : Fin r → ℝ := G⁻¹.mulVec hi_vec
      let U : Matrix (Fin r) (Fin 1) ℝ := Matrix.of fun k _ => (Real.exp t - 1) * a i * gv k
      let V : Matrix (Fin 1) (Fin r) ℝ := Matrix.of fun _ l => hi_vec l
      have hmat : (H * Matrix.diagonal (fun j => Real.exp (x j + if j = i then t else 0))) * Hᵀ =
          G * (1 + U * V) := by
        have hGU : G * U = Matrix.of fun k _ => (Real.exp t - 1) * a i * hi_vec k := by
          ext k j
          rw [Fin.eq_zero j, Matrix.mul_apply]
          have h1 : ∑ l : Fin r, G k l * U l 0 =
              (Real.exp t - 1) * a i * (G.mulVec gv) k := by
            simp only [U, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
          have h2 : (G.mulVec gv) k = hi_vec k := by
            dsimp only [gv]
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_unit, Matrix.one_mulVec]
          rw [h1, h2]; rfl
        rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hGU]
        ext k l
        rw [Matrix.add_apply]
        have hUV : ((Matrix.of fun k (_ : Fin 1) => (Real.exp t - 1) * a i * hi_vec k) * V) k l =
            (Real.exp t - 1) * a i * H k i * H l i := by
          rw [Matrix.mul_apply, Fin.sum_univ_one]
          simp only [Matrix.of_apply, V, hi_vec]
        rw [hUV, Matrix.mul_apply]
        dsimp only [G]
        rw [Matrix.mul_apply]
        have hL : ∀ j : Fin N,
            (H * Matrix.diagonal (fun j => Real.exp (x j + if j = i then t else 0))) k j * Hᵀ j l =
            (H * Matrix.diagonal a) k j * Hᵀ j l +
            if j = i then (Real.exp t - 1) * a i * H k i * H l i else 0 := fun j => by
          rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.transpose_apply]
          by_cases hji : j = i
          · subst hji; simp only [↓reduceIte, Real.exp_add]; dsimp only [a]; ring
          · simp [hji, a]
        simp_rw [hL]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [f]
      rw [hmat, Matrix.det_mul, Matrix.det_one_add_mul_comm U V, Matrix.det_fin_one]
      congr 1
      simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply, U, V, Matrix.of_apply]
      have hdot : ∑ k : Fin r, hi_vec k * ((Real.exp t - 1) * a i * (G⁻¹.mulVec hi_vec) k) =
          (Real.exp t - 1) * p i := by
        dsimp only [p, dotProduct, hi_vec]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hdot]
    have hderiv2 : HasDerivAt f (G.det * p i) 0 := by
      have hfun : f = fun t => G.det * (1 + (Real.exp t - 1) * p i) := funext hf_sylv
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp 0 - 0) 0 :=
        (Real.hasDerivAt_exp 0).sub (hasDerivAt_const 0 1)
      have h2 : HasDerivAt (fun t : ℝ => 1 + (Real.exp t - 1) * p i) (0 + (Real.exp 0 - 0) * p i) 0 :=
        (hasDerivAt_const 0 1).add (h1.mul_const (p i))
      have h3 := h2.const_mul G.det
      simpa using h3
    have heq := hderiv1.unique hderiv2
    exact (eq_div_iff (ne_of_gt hG_det_pos)).mpr (by linarith)
  have hp_bounds : ∀ i : Fin N, 0 ≤ p i ∧ p i ≤ 1 := fun i => by
    rw [hp_eq i]
    constructor
    · refine div_nonneg (Finset.sum_nonneg fun B _ => ?_) (le_of_lt hG_det_pos)
      split_ifs
      · exact mul_nonneg (minorSq_nonneg H B) (le_of_lt (Real.exp_pos _))
      · exact le_rfl
    · rw [div_le_one hG_det_pos, hG_sum]
      refine Finset.sum_le_sum fun B _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (minorSq_nonneg H B) (le_of_lt (Real.exp_pos _))
  exact ⟨hℬ_ne, hG_sum, hp_eq, hp_bounds⟩

/-- **Shortest-Vector Step for Affine Subtori (`affine_torus_of_proj_diag`):**
For any full-row-rank integer matrix `H : Matrix (Fin r) (Fin N) ℤ`, positive weights `a : Fin N → ℝ`,
and any shift `x₀ : Fin N → ℝ`, there exists `w : Fin N → ℝ` with `H_ℝ *ᵥ w = 0` such that
$$\forall i,\quad \frac{1 - p_i}{2} \le \operatorname{distToInt}(x_{0,i} + w_i),$$
where `p_i = a_i (H^T (H \operatorname{diag}(a) H^T)^{-1} H)_{ii}`. -/
private theorem affine_torus_of_proj_diag {r N : ℕ}
    (H : Matrix (Fin r) (Fin N) ℤ)
    (hh_li : LinearIndependent ℝ (fun k i => (H k i : ℝ)))
    (a : Fin N → ℝ) (ha : ∀ i, 0 < a i)
    (x₀ : Fin N → ℝ) :
    let HR : Matrix (Fin r) (Fin N) ℝ := H.map Int.cast
    let G := (HR * Matrix.diagonal a) * HRᵀ
    let p : Fin N → ℝ := fun i => a i * dotProduct (fun k => HR k i) (G⁻¹.mulVec (fun k => HR k i))
    ∃ w : Fin N → ℝ,
      (∀ k : Fin r, ∑ i : Fin N, (H k i : ℝ) * w i = 0) ∧
      (∀ i : Fin N, (1 - p i) / 2 ≤ distToInt (x₀ i + w i)) := by
  classical
  intro HR G p
  have hPD := gram_diag_posDef HR hh_li a ha
  have hG_unit : IsUnit G.det := hPD.2.2.2.1
  have hGinv_sym : G⁻¹ᵀ = G⁻¹ := hPD.2.2.2.2.1
  have hGinv_pos : ∀ y : Fin r → ℝ, y ≠ 0 → 0 < dotProduct y (G⁻¹.mulVec y) := hPD.2.2.2.2.2
  have hp_bounds : ∀ i : Fin N, 0 ≤ p i ∧ p i ≤ 1 := by
    have hlog := proj_diag_eq_cauchy_binet_ratio HR hh_li (fun i => Real.log (a i))
    have hexp : (fun i => Real.exp (Real.log (a i))) = a := funext fun i => Real.exp_log (ha i)
    intro i
    have h := hlog.2.2.2 i
    dsimp only at h
    rw [hexp, Real.exp_log (ha i)] at h
    exact h
  -- Handle `r = 0` trivially (`w = 1/2 - x₀`)!
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨fun i => 1 / 2 - x₀ i, fun k => Fin.elim0 k, fun i => ?_⟩
    have hp0 : p i = 0 := by simp [p, dotProduct]
    rw [hp0, sub_zero, show x₀ i + (1 / 2 - x₀ i) = 1 / 2 by ring, distToInt_half]
  -- Coercivity of `Q(y) = yᵀ G⁻¹ y` on `ℝ^r` (`∃ c₀ > 0, c₀ * ‖y‖^2 ≤ Q(y)`):
  let Q : (Fin r → ℝ) → ℝ := fun y => dotProduct y (G⁻¹.mulVec y)
  have hQ_cont : Continuous Q := by
    unfold Q dotProduct Matrix.mulVec
    refine continuous_finset_sum' Finset.univ _ fun k _ =>
      (continuous_apply k).mul (continuous_finset_sum' Finset.univ _ fun l _ =>
        continuous_const.mul (continuous_apply l))
  have hQ_smul : ∀ (c : ℝ) (y : Fin r → ℝ), Q (c • y) = c ^ 2 * Q y := by
    intro c y
    simp only [Q, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  have hcoerc : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ y : Fin r → ℝ, c₀ * ‖y‖ ^ 2 ≤ Q y := by
    have hs_ne : (Metric.sphere (0 : Fin r → ℝ) 1).Nonempty := by
      refine ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hr0⟩ (1 : ℝ), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
    obtain ⟨y_min, hy_mem, hy_min⟩ :=
      (isCompact_sphere (0 : Fin r → ℝ) 1).exists_isMinOn hs_ne hQ_cont.continuousOn
    have hy_ne : y_min ≠ 0 := by
      intro h0; rw [h0, Metric.mem_sphere, dist_self] at hy_mem; norm_num at hy_mem
    refine ⟨Q y_min, hGinv_pos y_min hy_ne, fun y => ?_⟩
    by_cases hy0 : y = 0
    · subst hy0; simp [Q]
    · have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let u : Fin r → ℝ := (‖y‖)⁻¹ • y
      have hu_mem : u ∈ Metric.sphere (0 : Fin r → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
      have hle : Q y_min ≤ Q u := hy_min hu_mem
      have hQu : Q u = (‖y‖)⁻¹ ^ 2 * Q y := hQ_smul (‖y‖)⁻¹ y
      rw [hQu, inv_pow] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖y‖)
      have hcancel : (‖y‖ ^ 2)⁻¹ * Q y * ‖y‖ ^ 2 = Q y := by
        field_simp [ne_of_gt hnorm_pos]
      rwa [hcancel] at hmul
  obtain ⟨c₀, hc₀_pos, hQ_coerc⟩ := hcoerc
  -- Minimize `Q(HR *ᵥ (b + z))` over `z : Fin N → ℤ` via finite box in `ℤ^r`!
  let b : Fin N → ℝ := fun i => 1 / 2 - x₀ i
  let yb : Fin r → ℝ := HR.mulVec b
  have hQ_yb_nn : 0 ≤ Q yb := by
    by_cases h0 : yb = 0
    · rw [h0]; simp [Q]
    · exact le_of_lt (hGinv_pos yb h0)
  let R₀ : ℝ := Real.sqrt (Q yb / c₀) + ‖yb‖ + 1
  let Mint : ℕ := Nat.ceil R₀
  let Box : Finset (Fin r → ℤ) := Fintype.piFinset fun (_ : Fin r) => Finset.Icc (-(Mint : ℤ)) (Mint : ℤ)
  let Slat : Finset (Fin r → ℤ) := Box.filter fun m => ∃ z : Fin N → ℤ, H.mulVec z = m
  have h0_mem : (0 : Fin r → ℤ) ∈ Slat := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_,
      0, by simp⟩
    simp
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ :=
    Slat.exists_min_image (fun m : Fin r → ℤ => Q (yb + fun k => (m k : ℝ))) ⟨0, h0_mem⟩
  obtain ⟨z₀, hz₀_eq⟩ := (Finset.mem_filter.mp hm₀_mem).2
  have hglobal_min : ∀ z : Fin N → ℤ,
      Q (yb + fun k => ((H.mulVec z₀) k : ℝ)) ≤ Q (yb + fun k => ((H.mulVec z) k : ℝ)) := by
    intro z
    let m : Fin r → ℤ := H.mulVec z
    by_cases hmBox : m ∈ Box
    · have hmS : m ∈ Slat := Finset.mem_filter.mpr ⟨hmBox, z, rfl⟩
      rw [hz₀_eq]; exact hm₀_min m hmS
    · -- Outside `Box`, some coordinate `|m k| > Mint ≥ R₀`, so `Q(yb + m) > Q(yb) ≥ Q(yb + m₀)`!
      have h0_le : Q (yb + fun k => (m₀ k : ℝ)) ≤ Q yb := by
        have h := hm₀_min 0 h0_mem
        have h0r : yb + (fun k : Fin r => (((0 : Fin r → ℤ) k : ℤ) : ℝ)) = yb := by
          funext k; simp
        rwa [h0r] at h
      have hnot : ¬ ∀ k : Fin r, -(Mint : ℤ) ≤ m k ∧ m k ≤ (Mint : ℤ) := by
        simpa [Box, Fintype.mem_piFinset, Finset.mem_Icc] using hmBox
      push Not at hnot
      obtain ⟨k0, hk0⟩ := hnot
      have hmk0 : R₀ < |(m k0 : ℝ)| := by
        have hce : R₀ ≤ (Mint : ℝ) := Nat.le_ceil R₀
        have habs : (Mint : ℤ) < |m k0| := by
          by_cases hneg : -(Mint : ℤ) ≤ m k0
          · have hgt := hk0 hneg; exact lt_of_lt_of_le hgt (le_abs_self _)
          · push Not at hneg; rw [abs_of_neg (by omega)]; omega
        have habsR : (Mint : ℝ) < |(m k0 : ℝ)| := by exact_mod_cast habs
        linarith
      have hm_norm : R₀ < ‖(fun k => (m k : ℝ))‖ :=
        lt_of_lt_of_le hmk0 (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun k => (m k : ℝ)) k0)
      have hnorm_sum : Real.sqrt (Q yb / c₀) < ‖yb + fun k => (m k : ℝ)‖ := by
        have htri : ‖(fun k => (m k : ℝ))‖ - ‖yb‖ ≤ ‖yb + fun k => (m k : ℝ)‖ := by
          have h1 := norm_add_le (yb + fun k => (m k : ℝ)) (-yb)
          have h2 : (yb + fun k => (m k : ℝ)) + (-yb) = fun k => (m k : ℝ) := by funext k; simp
          rw [h2, norm_neg] at h1; linarith
        dsimp [R₀] at hm_norm; linarith
      have hsq_lt : Q yb / c₀ < ‖yb + fun k => (m k : ℝ)‖ ^ 2 := by
        have hnn : 0 ≤ Real.sqrt (Q yb / c₀) := Real.sqrt_nonneg _
        have h1 := sq_lt_sq' (by linarith) hnorm_sum
        rwa [Real.sq_sqrt (div_nonneg hQ_yb_nn (le_of_lt hc₀_pos))] at h1
      have hQ_gt : Q yb < Q (yb + fun k => (m k : ℝ)) := by
        have h1 : Q yb < c₀ * ‖yb + fun k => (m k : ℝ)‖ ^ 2 := by
          have := mul_lt_mul_of_pos_left hsq_lt hc₀_pos
          rwa [mul_div_cancel₀ _ (ne_of_gt hc₀_pos)] at this
        exact lt_of_lt_of_le h1 (hQ_coerc _)
      rw [hz₀_eq]; linarith
  -- Construct `δ = P_A (b + z₀)` and prove `|δ i| ≤ p i / 2`!
  let y₀ : Fin r → ℝ := yb + fun k => ((H.mulVec z₀) k : ℝ)
  have hy₀_eq : y₀ = HR.mulVec (fun i => b i + (z₀ i : ℝ)) := by
    ext k
    simp only [y₀, yb, HR, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.cast_sum, Int.cast_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  let δ : Fin N → ℝ := fun i => a i * dotProduct (fun k => HR k i) (G⁻¹.mulVec y₀)
  have hQ_sym : ∀ u v : Fin r → ℝ, dotProduct u (G⁻¹.mulVec v) = dotProduct v (G⁻¹.mulVec u) := by
    intro u v
    calc dotProduct u (G⁻¹.mulVec v)
        = dotProduct (G⁻¹ᵀ.mulVec u) v := by
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = dotProduct (G⁻¹.mulVec u) v := by rw [hGinv_sym]
      _ = dotProduct v (G⁻¹.mulVec u) := dotProduct_comm _ _
  have hδ_bound : ∀ i : Fin N, |δ i| ≤ p i / 2 := by
    intro i
    let hi : Fin r → ℝ := fun k => HR k i
    have hplus : Q y₀ ≤ Q (y₀ + hi) := by
      have h := hglobal_min (z₀ + Pi.single i 1)
      have heq : yb + (fun k => ((H.mulVec (z₀ + Pi.single i 1)) k : ℝ)) = y₀ + hi := by
        ext k
        simp only [y₀, hi, HR, Pi.add_apply, Matrix.mulVec_add, Matrix.map_apply, Int.cast_add]
        have hsing : (H.mulVec (Pi.single i (1 : ℤ))) k = H k i := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hsing]; ring
      rwa [heq] at h
    have hminus : Q y₀ ≤ Q (y₀ - hi) := by
      have h := hglobal_min (z₀ - Pi.single i 1)
      have heq : yb + (fun k => ((H.mulVec (z₀ - Pi.single i 1)) k : ℝ)) = y₀ - hi := by
        ext k
        simp only [y₀, hi, HR, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_sub, Matrix.map_apply, Int.cast_sub]
        have hsing : (H.mulVec (Pi.single i (1 : ℤ))) k = H k i := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hsing]; ring
      rwa [heq] at h
    have hquad_add : ∀ u v : Fin r → ℝ,
        Q (u + v) = Q u + 2 * dotProduct v (G⁻¹.mulVec u) + Q v := by
      intro u v; dsimp only [Q]
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hQ_sym u v]
      ring
    have hexp_p : Q (y₀ + hi) = Q y₀ + 2 * dotProduct hi (G⁻¹.mulVec y₀) + Q hi :=
      hquad_add y₀ hi
    have hexp_m : Q (y₀ - hi) = Q y₀ - 2 * dotProduct hi (G⁻¹.mulVec y₀) + Q hi := by
      have h := hquad_add y₀ (-hi)
      have hQm : Q (-hi) = Q hi := by simpa using hQ_smul (-1 : ℝ) hi
      rw [sub_eq_add_neg, h, neg_dotProduct, hQm]
      ring
    have habs_dot : |dotProduct hi (G⁻¹.mulVec y₀)| ≤ Q hi / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hmul := mul_le_mul_of_nonneg_left habs_dot (le_of_lt (ha i))
    have hL : a i * |dotProduct hi (G⁻¹.mulVec y₀)| = |δ i| := by
      dsimp only [δ, hi]; rw [abs_mul, abs_of_pos (ha i)]
    have hR : a i * (Q hi / 2) = p i / 2 := by dsimp only [p, Q, hi]; ring
    linarith
  -- Set `w = b + z₀ - δ`: check `H w = 0` and `distToInt (x₀ i + w i) ≥ (1 - p i) / 2`!
  let w : Fin N → ℝ := fun i => b i + (z₀ i : ℝ) - δ i
  have hHw : ∀ k : Fin r, ∑ i : Fin N, (H k i : ℝ) * w i = 0 := by
    intro k
    have h1 : (∑ i : Fin N, (H k i : ℝ) * δ i) = y₀ k := by
      have hG_def : (G.mulVec (G⁻¹.mulVec y₀)) k = y₀ k := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_unit, Matrix.one_mulVec]
      have hG_kl : ∀ l : Fin r, G k l = ∑ i : Fin N, (H k i : ℝ) * a i * (H l i : ℝ) := fun l => by
        dsimp only [G]; rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
      rw [← hG_def]
      change (∑ i : Fin N, (H k i : ℝ) * (a i * ∑ l : Fin r, (H l i : ℝ) * (G⁻¹.mulVec y₀) l)) =
          ∑ l : Fin r, G k l * (G⁻¹.mulVec y₀) l
      simp_rw [hG_kl]
      calc ∑ i : Fin N, (H k i : ℝ) * (a i * ∑ l : Fin r, (H l i : ℝ) * (G⁻¹.mulVec y₀) l)
          = ∑ i : Fin N, ∑ l : Fin r, (H k i : ℝ) * a i * (H l i : ℝ) * (G⁻¹.mulVec y₀) l := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l : Fin r, ∑ i : Fin N, (H k i : ℝ) * a i * (H l i : ℝ) * (G⁻¹.mulVec y₀) l :=
              Finset.sum_comm
        _ = ∑ l : Fin r, (∑ i : Fin N, (H k i : ℝ) * a i * (H l i : ℝ)) * (G⁻¹.mulVec y₀) l := by
              refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
    have h2 : (∑ i : Fin N, (H k i : ℝ) * (b i + (z₀ i : ℝ))) = y₀ k := by
      rw [hy₀_eq]; rfl
    dsimp only [w]
    calc ∑ i : Fin N, (H k i : ℝ) * (b i + (z₀ i : ℝ) - δ i)
        = (∑ i : Fin N, (H k i : ℝ) * (b i + (z₀ i : ℝ))) - ∑ i : Fin N, (H k i : ℝ) * δ i := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = y₀ k - y₀ k := by rw [h2, h1]
      _ = 0 := sub_self _
  refine ⟨w, hHw, fun i => ?_⟩
  have hx : x₀ i + w i = (1 / 2 - δ i) + (z₀ i : ℝ) := by dsimp [w, b]; ring
  rw [hx, distToInt_add_intCast]
  have hδi := hδ_bound i
  have hpi := hp_bounds i
  have habs := abs_le.mp hδi
  exact distToInt_ge_of_mem_Icc (by linarith) (by linarith)

/-- **Barthe Log-Determinant Variational Lemma (`exists_diag_of_relint`):**
Given `H : Matrix (Fin r) (Fin N) ℝ` with linearly independent rows (`1 ≤ r`) and strictly positive
convex weights `μ` on the nonempty set `ℬ` of column bases of `H`, there exist positive weights
`a : Fin N → ℝ` whose diagonal projection entries `(P_A)_{ii}` equal `p_i = ∑_{B ∈ ℬ, i ∈ B} μ_B`. -/
private theorem exists_diag_of_relint {r N : ℕ}
    (H : Matrix (Fin r) (Fin N) ℝ)
    (hh_li : LinearIndependent ℝ (fun k i => H k i))
    (μ : Finset (Fin N) → ℝ)
    (hμ_pos : ∀ B ∈ (Finset.powersetCard r Finset.univ).filter (fun B => 0 < minorSq H B), 0 < μ B)
    (hμ_sum : ∑ B ∈ (Finset.powersetCard r Finset.univ).filter (fun B => 0 < minorSq H B), μ B = 1) :
    let ℬ : Finset (Finset (Fin N)) := (Finset.powersetCard r Finset.univ).filter fun B => 0 < minorSq H B
    let p : Fin N → ℝ := fun i => ∑ B ∈ ℬ, if i ∈ B then μ B else 0
    ∃ a : Fin N → ℝ, (∀ i, 0 < a i) ∧
      ∀ i : Fin N,
        a i * dotProduct (fun k => H k i) (((H * Matrix.diagonal a) * Hᵀ)⁻¹.mulVec (fun k => H k i)) = p i := by
  intro ℬ p
  have h0_cb := proj_diag_eq_cauchy_binet_ratio H hh_li 0
  have hℬ_ne : ℬ.Nonempty := h0_cb.1
  let ind : Finset (Fin N) → Fin N → ℝ := fun B i => if i ∈ B then 1 else 0
  have hp_ind : p = ∑ B ∈ ℬ, μ B • ind B := by
    funext i
    simp only [p, ind, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
  let W : Submodule ℝ (Fin N → ℝ) :=
    Submodule.span ℝ { v : Fin N → ℝ | ∃ B1 ∈ ℬ, ∃ B2 ∈ ℬ, v = ind B1 - ind B2 }
  -- Helper: any difference `∑ (λ_B - μ_B) • ind B` with `∑ λ_B = 1` lies in `W`!
  have hmem_W : ∀ lam : Finset (Fin N) → ℝ, (∑ B ∈ ℬ, lam B = 1) →
      (∑ B ∈ ℬ, lam B • ind B) - p ∈ W := by
    intro lam hlam_sum
    obtain ⟨B0, hB0⟩ := hℬ_ne
    have heq : (∑ B ∈ ℬ, lam B • ind B) - p =
        ∑ B ∈ ℬ, (lam B - μ B) • (ind B - ind B0) := by
      rw [hp_ind, ← Finset.sum_sub_distrib]
      have h0 : ∑ B ∈ ℬ, (lam B - μ B) • ind B0 = 0 := by
        rw [← Finset.sum_smul, Finset.sum_sub_distrib, hlam_sum, hμ_sum, sub_self, zero_smul]
      calc ∑ B ∈ ℬ, (lam B • ind B - μ B • ind B)
          = (∑ B ∈ ℬ, (lam B - μ B) • ind B) - ∑ B ∈ ℬ, (lam B - μ B) • ind B0 := by
              rw [h0, sub_zero]
              refine Finset.sum_congr rfl fun B _ => by rw [sub_smul]
        _ = ∑ B ∈ ℬ, (lam B - μ B) • (ind B - ind B0) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun B _ => by rw [smul_sub]
    rw [heq]
    exact Submodule.sum_mem W fun B hB =>
      Submodule.smul_mem W _ (Submodule.subset_span ⟨B, hB, B0, hB0, rfl⟩)
  -- Helper: `p_A` at `x` equals `∑ λ_B(x) • ind B` with `∑ λ_B(x) = 1`!
  let pA : (Fin N → ℝ) → Fin N → ℝ := fun x i =>
    let a := fun j => Real.exp (x j)
    a i * dotProduct (fun k => H k i) (((H * Matrix.diagonal a) * Hᵀ)⁻¹.mulVec (fun k => H k i))
  have hpA_sub_W : ∀ x : Fin N → ℝ, pA x - p ∈ W := by
    intro x
    have hcb := proj_diag_eq_cauchy_binet_ratio H hh_li x
    let D : ℝ := ((H * Matrix.diagonal (fun j => Real.exp (x j))) * Hᵀ).det
    have hD_pos : 0 < D := (gram_diag_posDef H hh_li _ (fun j => Real.exp_pos _)).2.2.1
    let lam : Finset (Fin N) → ℝ := fun B => minorSq H B * Real.exp (∑ j ∈ B, x j) / D
    have hlam_sum : ∑ B ∈ ℬ, lam B = 1 := by
      dsimp only [lam]
      rw [show (∑ B ∈ ℬ, minorSq H B * Real.exp (∑ j ∈ B, x j) / D) =
          (∑ B ∈ ℬ, minorSq H B * Real.exp (∑ j ∈ B, x j)) / D by
        simp only [div_eq_mul_inv, Finset.sum_mul]]
      rw [← hcb.2.1, div_self (ne_of_gt hD_pos)]
    have hpA_eq : pA x = ∑ B ∈ ℬ, lam B • ind B := by
      funext i
      have hci := hcb.2.2.1 i
      dsimp only at hci
      change Real.exp (x i) * dotProduct (fun k => H k i)
          (((H * Matrix.diagonal fun j => Real.exp (x j)) * Hᵀ)⁻¹.mulVec (fun k => H k i)) = _
      rw [hci]
      simp only [lam, ind, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ B ∈ ℬ, if i ∈ B then minorSq H B * Real.exp (∑ j ∈ B, x j) else 0) / D =
          ∑ B ∈ ℬ, (if i ∈ B then minorSq H B * Real.exp (∑ j ∈ B, x j) else 0) / D by
        simp only [div_eq_mul_inv, Finset.sum_mul]]
      refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
    rw [hpA_eq]; exact hmem_W lam hlam_sum
  -- Case 1: `W = ⊥`, so `pA 0 - p = 0`, i.e., `a = 1` works immediately!
  by_cases hWbot : W = ⊥
  · refine ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
    have h0 : pA 0 - p = 0 := (Submodule.mem_bot ℝ).mp (hWbot ▸ hpA_sub_W 0)
    have h1 := congrFun h0 i
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, pA, Pi.zero_apply, Real.exp_zero] at h1
    exact h1
  -- Case 2: `W ≠ ⊥`. Minimize `G_obj(x) = log(∑_B minorSq H B * exp(1_B · x)) - p · x` on `W`!
  let Z : (Fin N → ℝ) → ℝ := fun x => ∑ B ∈ ℬ, minorSq H B * Real.exp (∑ j ∈ B, x j)
  have hZ_pos : ∀ x : Fin N → ℝ, 0 < Z x := fun x => by
    have hcb := proj_diag_eq_cauchy_binet_ratio H hh_li x
    have hPD := gram_diag_posDef H hh_li (fun j => Real.exp (x j)) (fun j => Real.exp_pos _)
    dsimp only [Z]; rw [← hcb.2.1]; exact hPD.2.2.1
  let Gobj : (Fin N → ℝ) → ℝ := fun x => Real.log (Z x) - dotProduct p x
  have hZ_cont : Continuous Z := by
    unfold Z
    refine continuous_finset_sum' ℬ _ fun B _ =>
      continuous_const.mul (Real.continuous_exp.comp (continuous_finset_sum' B _ fun j _ => continuous_apply j))
  have hGobj_cont : Continuous Gobj := by
    refine (Continuous.log hZ_cont fun x => ne_of_gt (hZ_pos x)).sub ?_
    unfold dotProduct
    exact continuous_finset_sum' Finset.univ _ fun i _ => continuous_const.mul (continuous_apply i)
  -- Directional derivative of `Gobj` at `x` along `v`:
  have hGobj_deriv : ∀ (x v : Fin N → ℝ),
      HasDerivAt (fun t : ℝ => Gobj (x + t • v)) (dotProduct (pA x - p) v) 0 := by
    intro x v
    have hZ_deriv : HasDerivAt (fun t : ℝ => Z (x + t • v))
        (∑ B ∈ ℬ, minorSq H B * Real.exp (∑ j ∈ B, x j) * (∑ j ∈ B, v j)) 0 := by
      have hterm : ∀ B ∈ ℬ, HasDerivAt
          (fun t : ℝ => minorSq H B * Real.exp (∑ j ∈ B, (x j + t * v j)))
          (minorSq H B * Real.exp (∑ j ∈ B, x j) * (∑ j ∈ B, v j)) 0 := by
        intro B _
        have hlin : HasDerivAt (fun t : ℝ => ∑ j ∈ B, (x j + t * v j)) (∑ j ∈ B, v j) 0 := by
          have ht : ∀ j ∈ B, HasDerivAt (fun t : ℝ => x j + t * v j) (v j) 0 := fun j _ => by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (x j)
          simpa using HasDerivAt.fun_sum ht
        have hexp := (hlin.exp).const_mul (minorSq H B)
        have h0 : ∑ j ∈ B, (x j + 0 * v j) = ∑ j ∈ B, x j := by simp
        rw [h0] at hexp
        convert hexp using 1; ring
      simpa [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using HasDerivAt.fun_sum hterm
    have hlog_deriv : HasDerivAt (fun t : ℝ => Real.log (Z (x + t • v)))
        ((∑ B ∈ ℬ, minorSq H B * Real.exp (∑ j ∈ B, x j) * (∑ j ∈ B, v j)) / Z x) 0 := by
      have h1 := hZ_deriv.log (by simpa using ne_of_gt (hZ_pos x))
      simpa using h1
    have hlin_p : HasDerivAt (fun t : ℝ => dotProduct p (x + t • v)) (dotProduct p v) 0 := by
      have heq : (fun t : ℝ => dotProduct p (x + t • v)) = fun t => dotProduct p x + t * dotProduct p v := by
        funext t; simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dotProduct p v)).const_add (dotProduct p x)
    have hsub := hlog_deriv.sub hlin_p
    convert hsub using 1
    have hcb := proj_diag_eq_cauchy_binet_ratio H hh_li x
    have hD_eq : Z x = ((H * Matrix.diagonal (fun j => Real.exp (x j))) * Hᵀ).det := hcb.2.1.symm
    have hnum : (∑ B ∈ ℬ, minorSq H B * Real.exp (∑ j ∈ B, x j) * ∑ j ∈ B, v j) / Z x =
        dotProduct (pA x) v := by
      dsimp only [dotProduct]
      have h1 : ∀ i : Fin N, pA x i * v i =
          (∑ B ∈ ℬ, if i ∈ B then minorSq H B * Real.exp (∑ j ∈ B, x j) * v i else 0) / Z x := by
        intro i
        have hci := hcb.2.2.1 i
        dsimp only at hci
        change (Real.exp (x i) * dotProduct (fun k => H k i)
            (((H * Matrix.diagonal fun j => Real.exp (x j)) * Hᵀ)⁻¹.mulVec (fun k => H k i))) * v i = _
        rw [hci, ← hD_eq, div_mul_eq_mul_div, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
      simp_rw [h1]
      rw [show (∑ i : Fin N, (∑ B ∈ ℬ, if i ∈ B then minorSq H B * Real.exp (∑ j ∈ B, x j) * v i else 0) / Z x) =
          (∑ i : Fin N, ∑ B ∈ ℬ, if i ∈ B then minorSq H B * Real.exp (∑ j ∈ B, x j) * v i else 0) / Z x by
        simp only [div_eq_mul_inv, Finset.sum_mul]]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin N => i ∈ B) = B := by ext i; simp
      rw [hfilt]
    rw [hnum]
    simp [sub_dotProduct]
  -- Coercivity of `Gobj` on `W`: `φ(x) = max_{B ∈ ℬ} (ind B - p) · x > 0` on unit sphere `S_W`!
  let φ : (Fin N → ℝ) → ℝ := fun x => ℬ.sup' hℬ_ne fun B => dotProduct (ind B - p) x
  have hφ_cont : Continuous φ := by
    have hsup_cont : ∀ (T : Finset (Finset (Fin N))) (hT : T.Nonempty),
        Continuous (fun x : Fin N → ℝ => T.sup' hT fun B => dotProduct (ind B - p) x) := by
      intro T
      induction T using Finset.induction with
      | empty => intro hT; exact absurd hT Finset.not_nonempty_empty
      | @insert B T hBT ih =>
        intro _
        by_cases hTe : T.Nonempty
        · have heq : (fun x : Fin N → ℝ => (insert B T).sup' (Finset.insert_nonempty B T)
              (fun B' => dotProduct (ind B' - p) x)) =
              fun x => max (dotProduct (ind B - p) x) (T.sup' hTe fun B' => dotProduct (ind B' - p) x) := by
            funext x; exact Finset.sup'_insert hTe _
          rw [heq]
          exact (continuous_finset_sum' Finset.univ _ fun i _ => continuous_const.mul (continuous_apply i)).max (ih hTe)
        · rw [Finset.not_nonempty_iff_eq_empty] at hTe; subst hTe
          have heq : (fun x : Fin N → ℝ => (insert B (∅ : Finset (Finset (Fin N)))).sup'
              (Finset.insert_nonempty B ∅) (fun B' => dotProduct (ind B' - p) x)) =
              fun x => dotProduct (ind B - p) x := by
            funext x; exact Finset.sup'_singleton _
          rw [heq]
          exact continuous_finset_sum' Finset.univ _ fun i _ => continuous_const.mul (continuous_apply i)
    exact hsup_cont ℬ hℬ_ne
  have hφ_pos : ∀ x ∈ W, x ≠ 0 → 0 < φ x := by
    intro x hxW hx_ne
    have hsum0 : ∑ B ∈ ℬ, μ B * dotProduct (ind B - p) x = 0 := by
      calc ∑ B ∈ ℬ, μ B * dotProduct (ind B - p) x
          = dotProduct (∑ B ∈ ℬ, μ B • (ind B - p)) x := by
              simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun i _ => by ring
        _ = dotProduct ((∑ B ∈ ℬ, μ B • ind B) - (∑ B ∈ ℬ, μ B) • p) x := by
              congr 1; simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
        _ = 0 := by rw [← hp_ind, hμ_sum, one_smul, sub_self, zero_dotProduct]
    have hnot_all0 : ∃ B ∈ ℬ, dotProduct (ind B - p) x ≠ 0 := by
      by_contra hall; push Not at hall
      have horth : ∀ v ∈ W, dotProduct v x = 0 := by
        intro v hv
        refine Submodule.span_induction (p := fun v _ => dotProduct v x = 0) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨B1, hB1, B2, hB2, rfl⟩
          have h1 := hall B1 hB1
          have h2 := hall B2 hB2
          have hsub : ind B1 - ind B2 = (ind B1 - p) - (ind B2 - p) := by abel
          rw [hsub, sub_dotProduct, h1, h2, sub_self]
        · exact zero_dotProduct x
        · intro u v _ _ hu hv; rw [add_dotProduct, hu, hv, add_zero]
        · intro c u _ hu; rw [smul_dotProduct, hu, smul_zero]
      have hxx : dotProduct x x = 0 := horth x hxW
      have h0 : ∀ i, x i = 0 := fun i => by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).mp hxx i (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hi
      exact hx_ne (funext h0)
    by_contra hle; push Not at hle
    have hall_le0 : ∀ B ∈ ℬ, dotProduct (ind B - p) x ≤ 0 := fun B hB =>
      le_trans (Finset.le_sup' (fun B' => dotProduct (ind B' - p) x) hB) hle
    obtain ⟨B1, hB1, hB1_ne⟩ := hnot_all0
    have hB1_neg : dotProduct (ind B1 - p) x < 0 := lt_of_le_of_ne (hall_le0 B1 hB1) hB1_ne
    have hsum_neg : ∑ B ∈ ℬ, μ B * dotProduct (ind B - p) x < 0 := by
      refine Finset.sum_neg' (fun B hB => mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hμ_pos B hB)) (hall_le0 B hB))
        ⟨B1, hB1, mul_neg_of_pos_of_neg (hμ_pos B1 hB1) hB1_neg⟩
    linarith
  have hSW_ne : ((W : Set (Fin N → ℝ)) ∩ Metric.sphere (0 : Fin N → ℝ) 1).Nonempty := by
    have hne : ∃ v ∈ W, v ≠ 0 := by
      by_contra hall; push Not at hall
      apply hWbot; ext v; simp only [Submodule.mem_bot]
      exact ⟨fun hv => hall v hv, fun h0 => h0 ▸ W.zero_mem⟩
    obtain ⟨v, hvW, hv_ne⟩ := hne
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    refine ⟨(‖v‖)⁻¹ • v, W.smul_mem _ hvW, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hpos)]
  have hW_closed : IsClosed (W : Set (Fin N → ℝ)) := Submodule.isClosed_of_finiteDimensional W
  have hSW_compact : IsCompact ((W : Set (Fin N → ℝ)) ∩ Metric.sphere (0 : Fin N → ℝ) 1) :=
    (isCompact_sphere (0 : Fin N → ℝ) 1).inter_left hW_closed
  obtain ⟨x_s, hx_s_mem, hx_s_min⟩ := hSW_compact.exists_isMinOn hSW_ne hφ_cont.continuousOn
  have hxs_ne : x_s ≠ 0 := by
    intro h0; have := hx_s_mem.2; rw [h0, Metric.mem_sphere, dist_self] at this; norm_num at this
  let δ₀ : ℝ := φ x_s
  have hδ₀_pos : 0 < δ₀ := hφ_pos x_s hx_s_mem.1 hxs_ne
  have hφ_lb : ∀ x ∈ W, δ₀ * ‖x‖ ≤ φ x := by
    intro x hxW
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : φ 0 = 0 := by
        dsimp [φ]
        have : ∀ B ∈ ℬ, dotProduct (ind B - p) 0 = 0 := fun _ _ => dotProduct_zero _
        exact le_antisymm (Finset.sup'_le hℬ_ne _ fun B hB => le_of_eq (this B hB))
          (le_trans (le_of_eq (this hℬ_ne.choose hℬ_ne.choose_spec).symm)
            (Finset.le_sup' (fun B => dotProduct (ind B - p) 0) hℬ_ne.choose_spec))
      rw [h0, norm_zero, mul_zero]
    · have hnp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : Fin N → ℝ := (‖x‖)⁻¹ • x
      have hu_mem : u ∈ (W : Set (Fin N → ℝ)) ∩ Metric.sphere (0 : Fin N → ℝ) 1 := by
        refine ⟨W.smul_mem _ hxW, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hnp)]
      have hle : δ₀ ≤ φ u := hx_s_min hu_mem
      have hφu : φ u = (‖x‖)⁻¹ * φ x := by
        obtain ⟨B1, hB1, hB1_eq⟩ := Finset.exists_mem_eq_sup' hℬ_ne (fun B => dotProduct (ind B - p) u)
        obtain ⟨B2, hB2, hB2_eq⟩ := Finset.exists_mem_eq_sup' hℬ_ne (fun B => dotProduct (ind B - p) x)
        have hdot_u : ∀ B, dotProduct (ind B - p) u = (‖x‖)⁻¹ * dotProduct (ind B - p) x := fun B => by
          dsimp [u]; rw [dotProduct_smul, smul_eq_mul]
        apply le_antisymm
        · dsimp only [φ]; rw [hB1_eq, hdot_u B1]
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun B => dotProduct (ind B - p) x) hB1) (by positivity)
        · dsimp only [φ]; rw [hB2_eq, ← hdot_u B2]
          exact Finset.le_sup' (fun B => dotProduct (ind B - p) u) hB2
      rw [hφu] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hnp)
      rwa [show (‖x‖)⁻¹ * φ x * ‖x‖ = φ x by field_simp [ne_of_gt hnp]] at hmul
  -- Lower bound `Gobj x ≥ log w_min + δ₀ * ‖x‖` for all `x ∈ W`!
  obtain ⟨Bmin, hBmin, hBmin_le⟩ := ℬ.exists_min_image (fun B => minorSq H B) hℬ_ne
  let w_min : ℝ := minorSq H Bmin
  have hw_min_pos : 0 < w_min := (Finset.mem_filter.mp hBmin).2
  have hGobj_coerc : ∀ x ∈ W, Real.log w_min + δ₀ * ‖x‖ ≤ Gobj x := by
    intro x hxW
    obtain ⟨Bstar, hBstar, hBstar_eq⟩ := Finset.exists_mem_eq_sup' hℬ_ne (fun B => dotProduct (ind B - p) x)
    have hZ_ge : w_min * Real.exp (∑ j ∈ Bstar, x j) ≤ Z x := by
      have hterm_le : minorSq H Bstar * Real.exp (∑ j ∈ Bstar, x j) ≤ Z x :=
        Finset.single_le_sum (f := fun B => minorSq H B * Real.exp (∑ j ∈ B, x j))
          (fun B _ => mul_nonneg (minorSq_nonneg H B) (le_of_lt (Real.exp_pos _))) hBstar
      exact le_trans (mul_le_mul_of_nonneg_right (hBmin_le Bstar hBstar) (le_of_lt (Real.exp_pos _))) hterm_le
    have hlog_ge : Real.log w_min + (∑ j ∈ Bstar, x j) ≤ Real.log (Z x) := by
      have h1 := Real.log_le_log (mul_pos hw_min_pos (Real.exp_pos _)) hZ_ge
      rwa [Real.log_mul (ne_of_gt hw_min_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
    have hind_dot : (∑ j ∈ Bstar, x j) - dotProduct p x = dotProduct (ind Bstar - p) x := by
      rw [sub_dotProduct]; congr 1
      dsimp only [ind, dotProduct]
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin N => i ∈ Bstar) = Bstar := by ext i; simp
      rw [hfilt]
    have hφ_le := hφ_lb x hxW
    dsimp only [Gobj]
    linarith [hBstar_eq]
  -- Minimize `Gobj` on compact ball `W ∩ closedBall 0 R`, yielding a global minimum `x* ∈ W`!
  let R : ℝ := max 1 ((Gobj 0 - Real.log w_min + 1) / δ₀)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBW_compact : IsCompact ((W : Set (Fin N → ℝ)) ∩ Metric.closedBall (0 : Fin N → ℝ) R) :=
    (isCompact_closedBall (0 : Fin N → ℝ) R).inter_left hW_closed
  have h0_BW : (0 : Fin N → ℝ) ∈ (W : Set (Fin N → ℝ)) ∩ Metric.closedBall (0 : Fin N → ℝ) R :=
    ⟨W.zero_mem, Metric.mem_closedBall_self (le_of_lt hR_pos)⟩
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ := hBW_compact.exists_isMinOn ⟨0, h0_BW⟩ hGobj_cont.continuousOn
  have hxstar_global : ∀ x ∈ W, Gobj xstar ≤ Gobj x := by
    intro x hxW
    by_cases hxR : ‖x‖ ≤ R
    · exact hxstar_min ⟨hxW, by simpa [Metric.mem_closedBall] using hxR⟩
    · push Not at hxR
      have h1 : (Gobj 0 - Real.log w_min + 1) / δ₀ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hxR
      have h2 : Gobj 0 - Real.log w_min + 1 < δ₀ * ‖x‖ := by
        have := mul_lt_mul_of_pos_left h1 hδ₀_pos
        rwa [mul_div_cancel₀ _ (ne_of_gt hδ₀_pos)] at this
      have h3 := hGobj_coerc x hxW
      have h4 : Gobj xstar ≤ Gobj 0 := hxstar_min h0_BW
      linarith
  -- First-order optimality along `v = pA xstar - p ∈ W` forces `pA xstar = p`!
  let v : Fin N → ℝ := pA xstar - p
  have hvW : v ∈ W := hpA_sub_W xstar
  have hloc : IsLocalMin (fun t : ℝ => Gobj (xstar + t • v)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    simpa using hxstar_global (xstar + t • v) (W.add_mem hxstar_mem.1 (W.smul_mem t hvW))
  have hderiv0 : dotProduct v v = 0 := by
    have hd := hGobj_deriv xstar v
    rw [← hd.deriv]
    exact hloc.deriv_eq_zero
  refine ⟨fun i => Real.exp (xstar i), fun i => Real.exp_pos _, fun i => ?_⟩
  have hvi0 : v i = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp hderiv0 i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  exact sub_eq_zero.mp hvi0

/-- **Edmonds Greedy + Hahn–Banach Convex Basis Lemma (`exists_basis_convex_le`):**
Given `H : Matrix (Fin r) (Fin N) ℚ` with linearly independent rows (`1 ≤ r`), row space `U`,
and `0 ≤ c` such that `d_U(S) ≤ c |S|` for every `S : Finset (Fin N)`, there exist nonnegative
convex weights `μ` on the set `ℬ` of column bases of `H_ℝ` such that
`∑_{B ∈ ℬ, i ∈ B} μ B ≤ c` for every `i : Fin N`. -/
private theorem exists_basis_convex_le {r N : ℕ} (_hr : 1 ≤ r)
    (H : Matrix (Fin r) (Fin N) ℚ)
    (hh_li : LinearIndependent ℚ (fun k i => H k i))
    {c : ℝ} (_hc0 : 0 ≤ c)
    (hdens : ∀ S : Finset (Fin N),
      (dimOn (Submodule.span ℚ (Set.range fun k i => H k i)) S : ℝ) ≤ c * (S.card : ℝ)) :
    let HR : Matrix (Fin r) (Fin N) ℝ := H.map Rat.cast
    let ℬ : Finset (Finset (Fin N)) := (Finset.powersetCard r Finset.univ).filter fun B => 0 < minorSq HR B
    ∃ μ : Finset (Fin N) → ℝ,
      (∀ B ∈ ℬ, 0 ≤ μ B) ∧ (∑ B ∈ ℬ, μ B = 1) ∧
      (∀ i : Fin N, (∑ B ∈ ℬ, if i ∈ B then μ B else 0) ≤ c) := by
  classical
  intro HR ℬ
  let U : Submodule ℚ (Fin N → ℚ) := Submodule.span ℚ (Set.range fun k i => H k i)
  let col : Fin N → Fin r → ℚ := fun j k => H k j
  -- Step 1: Rank–nullity `dimOn U S + finrank (span {col j | j ∉ S}) = r`!
  have hrank_null : ∀ S : Finset (Fin N),
      dimOn U S + Module.finrank ℚ (Submodule.span ℚ (Set.range fun j : {j : Fin N // j ∉ S} => col j.1)) = r := by
    intro S
    let M : Matrix (Fin r) {j : Fin N // j ∉ S} ℚ := fun k j => H k j.1
    have hcol_range : LinearMap.range M.mulVecLin =
        Submodule.span ℚ (Set.range fun j : {j : Fin N // j ∉ S} => col j.1) := by
      rw [Matrix.range_mulVecLin]; rfl
    have hM_rank : Module.finrank ℚ (Submodule.span ℚ (Set.range fun j : {j : Fin N // j ∉ S} => col j.1)) =
        M.rank := by
      rw [← hcol_range, Matrix.finrank_range_mulVecLin]
    have hMT_rank : Mᵀ.rank = M.rank := Matrix.rank_transpose M
    -- Linear equivalence `φ : (Fin r → ℚ) ≃ₗ[ℚ] U` mapping `ker Mᵀ.mulVecLin` onto `U ⊓ coordSubspace S`!
    let toU : (Fin r → ℚ) →ₗ[ℚ] (Fin N → ℚ) :=
      { toFun := fun y => ∑ k : Fin r, y k • (fun i => H k i)
        map_add' := fun y1 y2 => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun a y => by simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]; rfl }
    have htoU_inj : Function.Injective toU := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      exact funext fun k => Fintype.linearIndependent_iff.mp hh_li y hy k
    have htoU_range : LinearMap.range toU = U := by
      ext x
      simp only [LinearMap.mem_range, toU, LinearMap.coe_mk, AddHom.coe_mk, U,
        Submodule.mem_span_range_iff_exists_fun]
    have hker_image : Submodule.map toU (LinearMap.ker Mᵀ.mulVecLin) = U ⊓ coordSubspace S := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf, coordSubspace,
        Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨htoU_range ▸ LinearMap.mem_range_self toU y, fun j hj => ?_⟩
        have h1 := congrFun hy ⟨j, hj⟩
        change (∑ k : Fin r, H k j * y k) = 0 at h1
        simpa [toU, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h1
      · rintro ⟨hxU, hxS⟩
        obtain ⟨y, hy⟩ := htoU_range.symm ▸ hxU
        refine ⟨y, ?_, hy⟩
        funext j
        have h0 := hxS j.1 j.2
        rw [← hy] at h0
        change (∑ k : Fin r, H k j.1 * y k) = 0
        simpa [toU, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h0
    have hker_dim : Module.finrank ℚ (LinearMap.ker Mᵀ.mulVecLin) = dimOn U S := by
      unfold dimOn
      have hsub_eq : LinearMap.range (toU.comp (LinearMap.ker Mᵀ.mulVecLin).subtype) =
          U ⊓ coordSubspace S := by
        rw [← hker_image]; ext x; simp [Submodule.mem_map]
      rw [← hsub_eq, LinearMap.finrank_range_of_inj (fun x y h => Subtype.ext (htoU_inj h))]
    have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin, hMT_rank, ← hM_rank, hker_dim] at hrn
    omega
  -- Step 2: Edmonds greedy minimum-weight column basis for ANY nonnegative `y : Fin N → ℝ`!
  have hgreedy : ∀ y : Fin N → ℝ, (∀ i, 0 ≤ y i) →
      ∃ B ∈ ℬ, (∑ i ∈ B, y i) ≤ c * (∑ i : Fin N, y i) := by
    intro y hy_nn
    let σ : Equiv.Perm (Fin N) := Tuple.sort y
    have hσ_mono : ∀ a b : Fin N, a ≤ b → y (σ a) ≤ y (σ b) := fun a b hab =>
      Tuple.monotone_sort y hab
    let V : ℕ → Submodule ℚ (Fin r → ℚ) := fun m =>
      Submodule.span ℚ (Set.range fun j : {j : Fin N // j.1 < m} => col (σ j.1))
    let Kidx : Finset (Fin N) := Finset.univ.filter fun k => col (σ k) ∉ V k.1
    -- Track cardinality and span of `Kidx ∩ {0..m-1}` by induction on `m ≤ N`!
    have hV_step : ∀ (k : Fin N),
        V (k.1 + 1) = V k.1 ⊔ Submodule.span ℚ {col (σ k)} := by
      intro k
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨⟨j, hj⟩, rfl⟩
        by_cases hjk : j.1 < k.1
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j, hjk⟩, rfl⟩)
        · have heq : j = k := Fin.ext (by omega)
          subst heq
          exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      · refine sup_le ?_ ?_
        · rw [Submodule.span_le]; rintro _ ⟨⟨j, hj⟩, rfl⟩
          exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
        · rw [Submodule.span_le, Set.singleton_subset_iff]
          exact Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩
    have hrank_step : ∀ (k : Fin N),
        Module.finrank ℚ (V (k.1 + 1)) =
          Module.finrank ℚ (V k.1) + if k ∈ Kidx then 1 else 0 := by
      intro k
      rw [hV_step k]
      by_cases hk : col (σ k) ∈ V k.1
      · have hnot : k ∉ Kidx := by simp [Kidx, hk]
        simp only [hnot, ↓reduceIte, add_zero]
        have hle : Submodule.span ℚ {col (σ k)} ≤ V k.1 := by
          rw [Submodule.span_le, Set.singleton_subset_iff]; exact hk
        rw [sup_eq_left.mpr hle]
      · have hmem : k ∈ Kidx := by simp [Kidx, hk]
        simp only [hmem, ↓reduceIte]
        have hdisj : Disjoint (V k.1) (Submodule.span ℚ {col (σ k)}) := by
          rw [Submodule.disjoint_def]
          intro x hxV hxS
          rw [Submodule.mem_span_singleton] at hxS
          obtain ⟨t, rfl⟩ := hxS
          by_cases ht0 : t = 0
          · simp [ht0]
          · exfalso; apply hk
            have : t⁻¹ • (t • col (σ k)) ∈ V k.1 := Submodule.smul_mem _ _ hxV
            simpa [smul_smul, inv_mul_cancel₀ ht0] using this
        have hdim_add := Submodule.finrank_sup_add_finrank_inf_eq (V k.1) (Submodule.span ℚ {col (σ k)})
        rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim_add
        have hne0 : col (σ k) ≠ 0 := fun h0 => hk (h0 ▸ (V k.1).zero_mem)
        have h1 : Module.finrank ℚ (Submodule.span ℚ {col (σ k)}) = 1 :=
          finrank_span_singleton hne0
        linarith
    have hV_span_K : ∀ m : ℕ, m ≤ N →
        V m = Submodule.span ℚ (Set.image (fun k => col (σ k)) (Kidx.filter (fun k => k.1 < m) : Set (Fin N))) ∧
        (Kidx.filter (fun k => k.1 < m)).card = Module.finrank ℚ (V m) := by
      intro m hm
      induction m with
      | zero =>
        have hV0 : V 0 = ⊥ := by
          apply le_antisymm
          · rw [Submodule.span_le]; rintro _ ⟨⟨j, hj⟩, _⟩; omega
          · exact bot_le
        constructor
        · rw [hV0]
          apply le_antisymm bot_le
          rw [Submodule.span_le]; rintro _ ⟨k, hk, _⟩; simp at hk
        · rw [hV0, finrank_bot]; simp
      | succ m' ih =>
        obtain ⟨hsp, hcard⟩ := ih (by omega)
        let km : Fin N := ⟨m', by omega⟩
        have hfilt_eq : Kidx.filter (fun k => k.1 < m' + 1) =
            if km ∈ Kidx then insert km (Kidx.filter (fun k => k.1 < m'))
            else Kidx.filter (fun k => k.1 < m') := by
          ext k
          by_cases hkm : km ∈ Kidx
          · simp only [hkm, ↓reduceIte, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hkK, hlt⟩
              by_cases hke : k = km
              · exact Or.inl hke
              · right; exact ⟨hkK, by have : k.1 ≠ m' := fun h => hke (Fin.ext h); omega⟩
            · rintro (rfl | ⟨hkK, hlt⟩)
              · exact ⟨hkm, by dsimp [km]; omega⟩
              · exact ⟨hkK, by omega⟩
          · simp only [hkm, ↓reduceIte, Finset.mem_filter]
            constructor
            · rintro ⟨hkK, hlt⟩
              have hne : k ≠ km := fun h => hkm (h ▸ hkK)
              have : k.1 ≠ m' := fun h => hne (Fin.ext h)
              exact ⟨hkK, by omega⟩
            · rintro ⟨hkK, hlt⟩; exact ⟨hkK, by omega⟩
        have hnot_in : km ∉ Kidx.filter (fun k => k.1 < m') := by simp [km]
        constructor
        · rw [show V (m' + 1) = V km.1 ⊔ Submodule.span ℚ {col (σ km)} from hV_step km]
          change V m' ⊔ Submodule.span ℚ {col (σ km)} = _
          rw [hfilt_eq]
          by_cases hkm : km ∈ Kidx
          · simp only [hkm, ↓reduceIte, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, hsp]
            exact sup_comm _ _
          · simp only [hkm, ↓reduceIte, ← hsp]
            have hmem : col (σ km) ∈ V m' := by
              by_contra hnot; exact hkm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
            exact sup_eq_left.mpr (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hmem)
        · rw [hfilt_eq, show Module.finrank ℚ (V (m' + 1)) =
              Module.finrank ℚ (V km.1) + if km ∈ Kidx then 1 else 0 from hrank_step km]
          change _ = Module.finrank ℚ (V m') + if km ∈ Kidx then 1 else 0
          split_ifs with hkm
          · rw [Finset.card_insert_of_notMem hnot_in, hcard]
          · exact hcard
    -- At `m = N`, `V N = ⊤`, so `B = Kidx.image σ` has size `r` and `B ∈ ℬ`!
    have hVN_dim : Module.finrank ℚ (V N) = r := by
      have h0 := hrank_null ∅
      have hdim0 : dimOn U ∅ = 0 := by
        unfold dimOn
        have hbot : U ⊓ coordSubspace (∅ : Finset (Fin N)) = ⊥ := by
          ext u; simp only [Submodule.mem_inf, coordSubspace, Submodule.mem_mk,
            AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.notMem_empty,
            not_false_eq_true, forall_const, Submodule.mem_bot]
          exact ⟨fun h => funext h.2, fun h => ⟨h ▸ U.zero_mem, fun i => by simp [h]⟩⟩
        rw [hbot, finrank_bot]
      rw [hdim0, zero_add] at h0
      have hV_eq : V N = Submodule.span ℚ (Set.range fun j : {j : Fin N // j ∉ (∅ : Finset (Fin N))} => col j.1) := by
        refine congrArg (Submodule.span ℚ) ?_; ext v; constructor
        · rintro ⟨⟨j, _⟩, rfl⟩; exact ⟨⟨σ j, Finset.notMem_empty _⟩, rfl⟩
        · rintro ⟨⟨j, _⟩, rfl⟩; exact ⟨⟨σ.symm j, (σ.symm j).2⟩, by simp⟩
      rw [hV_eq]; exact h0
    let B : Finset (Fin N) := Kidx.image σ
    have hB_card : B.card = r := by
      rw [Finset.card_image_of_injective _ σ.injective]
      have h := (hV_span_K N le_rfl).2
      have hf : Kidx.filter (fun k : Fin N => k.1 < N) = Kidx := by
        ext k; simp
      rw [hf, hVN_dim] at h; exact h
    have hB_mem : B ∈ ℬ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hB_card⟩, ?_⟩
      unfold minorSq
      simp only [hB_card, ↓reduceDIte]
      refine sq_pos_of_ne_zero ?_
      -- Show `(H.submatrix id (B.orderEmbOfFin hB_card)).det ≠ 0` over `ℚ`, then cast to `ℝ`!
      let emb := B.orderEmbOfFin hB_card
      let MQ : Matrix (Fin r) (Fin r) ℚ := H.submatrix id emb
      have hMQ_span : Submodule.span ℚ (Set.range fun l : Fin r => fun k : Fin r => MQ k l) = ⊤ := by
        have hV_top : V N = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hVN_dim, Module.finrank_fin_fun])
        rw [← hV_top, (hV_span_K N le_rfl).1]
        congr 1; ext v; constructor
        · rintro ⟨l, rfl⟩
          have hlB : emb l ∈ B := Finset.orderEmbOfFin_mem B hB_card l
          obtain ⟨k, hkK, hkeq⟩ := Finset.mem_image.mp hlB
          exact ⟨k, Finset.mem_filter.mpr ⟨hkK, k.2⟩, by funext a; simp [MQ, col, hkeq]⟩
        · rintro ⟨k, hk, rfl⟩
          have hkB : σ k ∈ B := Finset.mem_image_of_mem σ (Finset.mem_filter.mp hk).1
          let l : Fin r := (B.orderIsoOfFin hB_card).symm ⟨σ k, hkB⟩
          refine ⟨l, ?_⟩
          have hle : emb l = σ k := by
            change ((B.orderIsoOfFin hB_card) ((B.orderIsoOfFin hB_card).symm ⟨σ k, hkB⟩)).1 = σ k
            simp
          funext a; simp [MQ, col, hle]
      have hMQ_li : LinearIndependent ℚ (fun l : Fin r => fun k : Fin r => MQ k l) :=
        linearIndependent_of_top_le_span_of_card_eq_finrank hMQ_span.ge (by simp)
      have hMQ_det_ne : MQ.det ≠ 0 := by
        intro h0
        have hnot : ¬ Function.Injective MQ.mulVec := by
          intro hinj
          have hu := (Matrix.isUnit_iff_isUnit_det MQ).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
          rw [h0] at hu; exact not_isUnit_zero hu
        unfold Function.Injective at hnot; push Not at hnot
        obtain ⟨x1, x2, h12, hne⟩ := hnot
        have hsub : MQ.mulVec (x1 - x2) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
        have hcomb : ∑ l : Fin r, (x1 - x2) l • (fun k : Fin r => MQ k l) = 0 := by
          funext k
          have hk := congrFun hsub k
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hk
        exact hne (sub_eq_zero.mp (funext fun l => Fintype.linearIndependent_iff.mp hMQ_li _ hcomb l))
      have hcast_det : (HR.submatrix id emb).det = (MQ.det : ℝ) := by
        have hsub : HR.submatrix id emb = MQ.map Rat.cast := by ext k l; rfl
        rw [hsub]
        exact ((Rat.castHom ℝ).map_det MQ).symm
      rw [hcast_det]
      exact Rat.cast_ne_zero.mpr hMQ_det_ne
    -- Step 3: Finite Abel summation `∑_{k ∈ Kidx} y(σ k) ≤ c * ∑_i y i`!
    let S_tail : ℕ → Finset (Fin N) := fun m => Finset.univ.filter fun i => m ≤ (σ.symm i).1
    have hS_card : ∀ m ≤ N, (S_tail m).card = N - m := by
      intro m hm
      have hbij : (S_tail m).card = (Finset.univ.filter (fun k : Fin N => m ≤ k.1)).card := by
        refine Finset.card_bij (fun i _ => σ.symm i)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun a _ b _ h => σ.symm.injective h)
          (fun k hk => ⟨σ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩,
            by simp⟩)
      rw [hbij]
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (p := fun k : Fin N => k.1 < m)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      have hlt_card : (Finset.univ.filter fun k : Fin N => k.1 < m).card = m := by
        have := Finset.card_bij (s := (Finset.univ : Finset (Fin m)))
          (t := Finset.univ.filter fun k : Fin N => k.1 < m)
          (fun k _ => ⟨k.1, by omega⟩)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k hk => ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
        simpa using this.symm
      have hnot_eq : (Finset.univ.filter fun k : Fin N => ¬ k.1 < m) =
          (Finset.univ.filter fun k : Fin N => m ≤ k.1) := by ext k; simp [not_lt]
      rw [hlt_card, hnot_eq] at hadd; omega
    have hdim_tail : ∀ m ≤ N, dimOn U (S_tail m) = r - Module.finrank ℚ (V m) := by
      intro m _
      have h0 := hrank_null (S_tail m)
      have hV_eq : V m = Submodule.span ℚ (Set.range fun j : {j : Fin N // j ∉ S_tail m} => col j.1) := by
        refine congrArg (Submodule.span ℚ) ?_; ext v; constructor
        · rintro ⟨⟨k, hk⟩, rfl⟩
          refine ⟨⟨σ k, ?_⟩, rfl⟩
          simp [S_tail, not_le, hk]
        · rintro ⟨⟨j, hj⟩, rfl⟩
          have hlt : (σ.symm j).1 < m := by simpa [S_tail, not_le] using hj
          exact ⟨⟨σ.symm j, hlt⟩, by simp⟩
      rw [← hV_eq] at h0; omega
    let d : ℕ → ℝ := fun m => (r - Module.finrank ℚ (V m) : ℝ)
    have hd_bound : ∀ m ≤ N, d m ≤ c * ((N - m : ℕ) : ℝ) := by
      intro m hm
      have hle_r : Module.finrank ℚ (V m) ≤ r := by
        have h0 := hrank_null (S_tail m)
        have hV_eq : V m = Submodule.span ℚ (Set.range fun j : {j : Fin N // j ∉ S_tail m} => col j.1) := by
          refine congrArg (Submodule.span ℚ) ?_; ext v; constructor
          · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨⟨σ k, by simp [S_tail, not_le, hk]⟩, rfl⟩
          · rintro ⟨⟨j, hj⟩, rfl⟩; exact ⟨⟨σ.symm j, by simpa [S_tail, not_le] using hj⟩, by simp⟩
        rw [← hV_eq] at h0; omega
      have hd_eq : d m = (dimOn U (S_tail m) : ℝ) := by
        rw [hdim_tail m hm]; dsimp [d]; rw [Nat.cast_sub hle_r]
      rw [hd_eq, ← hS_card m hm]
      exact hdens (S_tail m)
    -- Finite summation by parts: for ANY `f : ℕ → ℝ` with `f N = 0`,
    -- `∑_{k : Fin N} y(σ k) * (f k - f (k + 1)) = y(σ 0) * f 0 + ∑_{k=1}^{N-1} (y(σ k) - y(σ (k-1))) * f k`!
    have habel : ∀ (f : ℕ → ℝ), f N = 0 → (∀ m ≤ N, f m ≤ c * ((N - m : ℕ) : ℝ)) →
        (∑ k : Fin N, y (σ k) * (f k.1 - f (k.1 + 1))) ≤ c * ∑ k : Fin N, y (σ k) := by
      intro f hfN hf_le
      -- Prove inductively on `M ≤ N`:
      -- `∑_{k : Fin M} y(σ k) * (f k - f (k+1)) + (if M = 0 then 0 else y(σ (M-1)) * f M) ≤ c * (∑_{k : Fin M} y(σ k) + if M = 0 then 0 else y(σ (M-1)) * (N - M))`!
      have hind : ∀ (M : ℕ) (hM : M ≤ N),
          (∑ k : Fin M, y (σ ⟨k.1, by omega⟩) * (f k.1 - f (k.1 + 1))) +
            (if h0 : M = 0 then 0 else y (σ ⟨M - 1, by omega⟩) * f M) ≤
          c * ((∑ k : Fin M, y (σ ⟨k.1, by omega⟩)) +
            (if h0 : M = 0 then 0 else y (σ ⟨M - 1, by omega⟩) * ((N - M : ℕ) : ℝ))) := by
        intro M hM
        induction M with
        | zero => simp
        | succ M' ih =>
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          by_cases hM0 : M' = 0
          · subst hM0
            simp only [Fin.sum_univ_zero, zero_add]
            have hf0 := hf_le 0 (Nat.zero_le N)
            have hy0 := hy_nn (σ ⟨0, by omega⟩)
            have hNsub : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have h1 : y (σ ⟨0, by omega⟩) * f 0 ≤ y (σ ⟨0, by omega⟩) * (c * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (by simpa using hf0) hy0
            calc y (σ ⟨0, by omega⟩) * (f 0 - f 1) + y (σ ⟨0, by omega⟩) * f 1
                = y (σ ⟨0, by omega⟩) * f 0 := by ring
              _ ≤ y (σ ⟨0, by omega⟩) * (c * (N : ℝ)) := h1
              _ = c * (y (σ ⟨0, by omega⟩) + y (σ ⟨0, by omega⟩) * ((N - 1 : ℕ) : ℝ)) := by
                    rw [← hNsub]; ring
          · have hprev := ih (by omega)
            simp only [hM0, ↓reduceDIte] at hprev
            have hmono : 0 ≤ y (σ ⟨M', by omega⟩) - y (σ ⟨M' - 1, by omega⟩) :=
              sub_nonneg.mpr (hσ_mono ⟨M' - 1, by omega⟩ ⟨M', by omega⟩ (Fin.mk_le_mk.mpr (by omega)))
            have hstep : (y (σ ⟨M', by omega⟩) - y (σ ⟨M' - 1, by omega⟩)) * f M' ≤
                (y (σ ⟨M', by omega⟩) - y (σ ⟨M' - 1, by omega⟩)) * (c * ((N - M' : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (hf_le M' (by omega)) hmono
            have hNsub : ((N - M' : ℕ) : ℝ) = ((N - (M' + 1) : ℕ) : ℝ) + 1 := by
              have : N - M' = (N - (M' + 1)) + 1 := by omega
              rw [this]; push_cast; ring
            have hL : (∑ k : Fin M', y (σ ⟨k.1, by omega⟩) * (f k.1 - f (k.1 + 1))) +
                  y (σ ⟨M', by omega⟩) * (f M' - f (M' + 1)) + y (σ ⟨M', by omega⟩) * f (M' + 1) =
                ((∑ k : Fin M', y (σ ⟨k.1, by omega⟩) * (f k.1 - f (k.1 + 1))) +
                  y (σ ⟨M' - 1, by omega⟩) * f M') +
                (y (σ ⟨M', by omega⟩) - y (σ ⟨M' - 1, by omega⟩)) * f M' := by ring
            have hR : c * ((∑ k : Fin M', y (σ ⟨k.1, by omega⟩)) + y (σ ⟨M', by omega⟩) +
                  y (σ ⟨M', by omega⟩) * ((N - (M' + 1) : ℕ) : ℝ)) =
                c * ((∑ k : Fin M', y (σ ⟨k.1, by omega⟩)) +
                  y (σ ⟨M' - 1, by omega⟩) * ((N - M' : ℕ) : ℝ)) +
                (y (σ ⟨M', by omega⟩) - y (σ ⟨M' - 1, by omega⟩)) * (c * ((N - M' : ℕ) : ℝ)) := by
              rw [hNsub]; ring
            linarith
      have hN := hind N le_rfl
      by_cases hN0 : N = 0
      · subst hN0; simp
      · simp only [hN0, ↓reduceDIte, hfN, mul_zero, add_zero, Nat.sub_self, Nat.cast_zero] at hN
        exact hN
    have hB_sum : (∑ i ∈ B, y i) = ∑ k : Fin N, y (σ k) * (d k.1 - d (k.1 + 1)) := by
      dsimp only [B]
      rw [Finset.sum_image (fun a _ b _ h => σ.injective h), Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hstep := hrank_step k
      have hdiff : d k.1 - d (k.1 + 1) = if k ∈ Kidx then 1 else 0 := by
        dsimp only [d]; rw [hstep]
        split_ifs <;> push_cast <;> ring
      rw [hdiff]
      by_cases hk : col (σ k) ∉ V k.1
      · have hmem : k ∈ Kidx := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        simp [hk, hmem]
      · have hnot : k ∉ Kidx := fun h => hk (Finset.mem_filter.mp h).2
        simp [hk, hnot]
    refine ⟨B, hB_mem, ?_⟩
    rw [hB_sum, ← Equiv.sum_comp σ y]
    exact habel d (by dsimp [d]; rw [hVN_dim, sub_self]) hd_bound
  -- Step 3: Hahn–Banach separation between compact convex `K = conv(1_B)` and closed convex `C = (-∞, c]^N`!
  let ind : Finset (Fin N) → Fin N → ℝ := fun B i => if i ∈ B then 1 else 0
  have hℬ_ne : ℬ.Nonempty := by
    obtain ⟨B, hB, _⟩ := hgreedy 0 (fun _ => le_rfl)
    exact ⟨B, hB⟩
  let Simplex : Set (ℬ → ℝ) := { μ | (∀ B : ℬ, 0 ≤ μ B) ∧ ∑ B : ℬ, μ B = 1 }
  let Lmap : (ℬ → ℝ) → (Fin N → ℝ) := fun μ => ∑ B : ℬ, μ B • ind B.1
  let K : Set (Fin N → ℝ) := Lmap '' Simplex
  let C : Set (Fin N → ℝ) := { p : Fin N → ℝ | ∀ i : Fin N, p i ≤ c }
  have hSimplex_conv : Convex ℝ Simplex := by
    intro μ1 h1 μ2 h2 a b ha hb hab
    refine ⟨fun B => add_nonneg (mul_nonneg ha (h1.1 B)) (mul_nonneg hb (h2.1 B)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      h1.2, h2.2, mul_one, hab]
  have hSimplex_comp : IsCompact Simplex := by
    have hsub : Simplex ⊆ Set.univ.pi (fun _ : ℬ => Set.Icc (0 : ℝ) 1) := by
      intro μ hμ B _
      refine ⟨hμ.1 B, ?_⟩
      have := Finset.single_le_sum (fun B' _ => hμ.1 B') (Finset.mem_univ B)
      linarith [hμ.2]
    have hclosed : IsClosed Simplex := by
      have h1 : IsClosed { μ : ℬ → ℝ | ∀ B : ℬ, 0 ≤ μ B } := by
        have heq : { μ : ℬ → ℝ | ∀ B : ℬ, 0 ≤ μ B } = ⋂ B : ℬ, (fun μ : ℬ → ℝ => μ B) ⁻¹' Set.Ici 0 := by
          ext μ; simp
        rw [heq]; exact isClosed_iInter fun B => isClosed_Ici.preimage (continuous_apply B)
      have h2 : IsClosed { μ : ℬ → ℝ | ∑ B : ℬ, μ B = 1 } :=
        isClosed_eq (continuous_finset_sum' Finset.univ _ fun B _ => continuous_apply B) continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hL_cont : Continuous Lmap :=
    continuous_pi fun i => by
      have heq : (fun μ : ℬ → ℝ => Lmap μ i) = fun μ => ∑ B : ℬ, μ B * ind B.1 i := by
        funext μ; simp [Lmap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      exact continuous_finset_sum' Finset.univ _ fun B _ => (continuous_apply B).mul continuous_const
  have hL_lin : ∀ (a b : ℝ) (μ1 μ2 : ℬ → ℝ), Lmap (a • μ1 + b • μ2) = a • Lmap μ1 + b • Lmap μ2 := by
    intro a b μ1 μ2
    simp only [Lmap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      mul_smul, Finset.smul_sum]
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨μ1, h1, rfl⟩ _ ⟨μ2, h2, rfl⟩ a b ha hb hab
    exact ⟨a • μ1 + b • μ2, hSimplex_conv h1 h2 ha hb hab, hL_lin a b μ1 μ2⟩
  have hK_comp : IsCompact K := hSimplex_comp.image hL_cont
  have hC_conv : Convex ℝ C := by
    intro p1 h1 p2 h2 a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * p1 i + b * p2 i ≤ a * c + b * c :=
          add_le_add (mul_le_mul_of_nonneg_left (h1 i) ha) (mul_le_mul_of_nonneg_left (h2 i) hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ i : Fin N, (fun p : Fin N → ℝ => p i) ⁻¹' Set.Iic c := by ext p; simp [C]
    rw [heq]; exact isClosed_iInter fun i => isClosed_Iic.preimage (continuous_apply i)
  have hnot_disj : ¬ Disjoint K C := by
    intro hdisj
    obtain ⟨f, u, v, hfK, huv, hfC⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hC_conv hC_closed hdisj
    -- Note `f p < u < v < f q` for `p ∈ K`, `q ∈ C`, so set `y i := -f (Pi.single i 1)`!
    let y : Fin N → ℝ := fun i => -f (Pi.single i 1)
    have hf_eq : ∀ x : Fin N → ℝ, f x = -∑ i : Fin N, y i * x i := by
      intro x
      have hx : x = ∑ i : Fin N, x i • Pi.single i (1 : ℝ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      simp_rw [map_smul, smul_eq_mul, y]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hy_nn : ∀ i : Fin N, 0 ≤ y i := by
      intro i
      by_contra hneg; push Not at hneg
      -- For `t > 0`, `x_t = (fun _ => c) - t • Pi.single i 1 ∈ C` gives `f(x_t) → -∞`, contradicting `v < f(x_t)`!
      let cvec : Fin N → ℝ := fun _ => c
      let t : ℝ := (f cvec - v + 1) / (-y i) + 1
      have ht_pos : 0 < t := by
        have hcC : cvec ∈ C := fun _ => le_rfl
        have hfv : v < f cvec := hfC cvec hcC
        have hny : 0 < -y i := neg_pos.mpr hneg
        positivity
      let xt : Fin N → ℝ := cvec - t • Pi.single i 1
      have hxt_C : xt ∈ C := fun j => by
        dsimp [xt, cvec]; by_cases hji : j = i
        · subst hji; simp [Pi.single_eq_same]; linarith
        · simp [Pi.single_eq_of_ne hji]
      have hft : f xt = f cvec + t * y i := by
        dsimp [xt]; rw [map_sub, map_smul, smul_eq_mul]; dsimp [y]; ring
      have hgt : v < f xt := hfC xt hxt_C
      have hlt : f xt < v := by
        rw [hft]
        have hny : 0 < -y i := neg_pos.mpr hneg
        have h1 : t * (-y i) = (f cvec - v + 1) + (-y i) := by
          dsimp [t]; field_simp [ne_of_gt hny, ne_of_lt hneg]; ring
        linarith
      linarith
    obtain ⟨B, hB, hBy_le⟩ := hgreedy y hy_nn
    have hind_K : ind B ∈ K := by
      let B' : ℬ := ⟨B, hB⟩
      refine ⟨Pi.single B' 1, ⟨fun X => by by_cases h : X = B' <;> simp [h], by simp⟩, ?_⟩
      simp [Lmap, B', Pi.single_apply]
    have hK_lt : f (ind B) < u := hfK (ind B) hind_K
    have hC_gt : v < f (fun _ => c) := hfC (fun _ => c) (fun _ => le_rfl)
    rw [hf_eq (ind B)] at hK_lt
    rw [hf_eq (fun _ => c)] at hC_gt
    have hsumB : (∑ i : Fin N, y i * ind B i) = ∑ i ∈ B, y i := by
      dsimp only [ind]; simp_rw [mul_ite, mul_one, mul_zero]; rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin N => i ∈ B) = B := by ext i; simp
      rw [hfilt]
    have hsumC : (∑ i : Fin N, y i * c) = c * ∑ i : Fin N, y i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsumB] at hK_lt
    rw [hsumC] at hC_gt
    linarith
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨p, ⟨μ0, hμ0, rfl⟩, hpC⟩ := hnot_disj
  refine ⟨fun B => if hB : B ∈ ℬ then μ0 ⟨B, hB⟩ else 0, ?_, ?_, ?_⟩
  · intro B hB; simp only [hB, ↓reduceDIte]; exact hμ0.1 ⟨B, hB⟩
  · rw [← Finset.sum_attach ℬ]
    have heq : (∑ x ∈ ℬ.attach, if hB : x.1 ∈ ℬ then μ0 ⟨x.1, hB⟩ else 0) = ∑ B : ℬ, μ0 B := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [x.2]
    rw [heq]; exact hμ0.2
  · intro i
    have hi := hpC i
    simp only [Lmap, ind, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [← Finset.sum_attach ℬ]
    refine le_trans (le_of_eq ?_) hi
    refine Finset.sum_congr rfl fun B _ => by simp [B.2]

/-- **Affine Density Bound (Allikvere Lemma `affine-density`):**
For any rational subspace `U ⊆ ℚ^N` and `0 ≤ c < 1` with `d_U(S) ≤ c |S|` for every `S : Finset (Fin N)`,
and any affine shift `x₀ : Fin N → ℝ`, there exists `w : Fin N → ℝ` orthogonal to `U` such that
`∀ i, (1 - c) / 2 ≤ distToInt (x₀ i + w i)`. -/
theorem affine_density_bound {N : ℕ} (U : Submodule ℚ (Fin N → ℚ))
    {c : ℝ} (hc0 : 0 ≤ c) (_hc1 : c < 1)
    (hdens : ∀ S : Finset (Fin N), (dimOn U S : ℝ) ≤ c * (S.card : ℝ))
    (x₀ : Fin N → ℝ) :
    ∃ w : Fin N → ℝ,
      (∀ u ∈ U, ∑ i : Fin N, (u i : ℝ) * w i = 0) ∧
      (∀ i : Fin N, (1 - c) / 2 ≤ distToInt (x₀ i + w i)) := by
  classical
  let r : ℕ := Module.finrank ℚ U
  by_cases hr0 : r = 0
  · have hUbot : U = ⊥ := Submodule.finrank_eq_zero.mp hr0
    refine ⟨fun i => 1 / 2 - x₀ i, fun u hu => ?_, fun i => ?_⟩
    · rw [hUbot, Submodule.mem_bot] at hu; simp [hu]
    · have : x₀ i + (1 / 2 - x₀ i) = 1 / 2 := by ring
      rw [this, distToInt_half]; linarith
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  -- Build a full-row-rank integer matrix `H : Matrix (Fin r) (Fin N) ℤ` whose rows are a `ℚ`-basis of `U`!
  let b := Module.finBasis ℚ U
  let denom : Fin r → ℕ := fun k => ∏ i : Fin N, ((b k).1 i).den
  have hdenom_pos : ∀ k : Fin r, 0 < denom k := fun k => Finset.prod_pos fun i _ => ((b k).1 i).pos
  have hmul_int : ∀ (k : Fin r) (i : Fin N), ∃ z : ℤ, (z : ℚ) = (denom k : ℚ) * (b k).1 i := by
    intro k i
    let x : ℚ := (b k).1 i
    have hdvd : x.den ∣ denom k := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨x.num * (q : ℤ), ?_⟩
    have hrat : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt x.pos)
    calc ((x.num * (q : ℤ) : ℤ) : ℚ)
        = ((x.den * q : ℕ) : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := by
            push_cast; field_simp [hden_ne]
      _ = (denom k : ℚ) * x := by rw [← hq, ← hrat]
  let H : Matrix (Fin r) (Fin N) ℤ := fun k i => Classical.choose (hmul_int k i)
  have hH_eq : ∀ (k : Fin r) (i : Fin N), (H k i : ℚ) = (denom k : ℚ) * (b k).1 i :=
    fun k i => Classical.choose_spec (hmul_int k i)
  let HQ : Matrix (Fin r) (Fin N) ℚ := H.map Int.cast
  let HR : Matrix (Fin r) (Fin N) ℝ := H.map Int.cast
  have hHR_eq : HR = HQ.map Rat.cast := by ext k i; simp [HR, HQ]
  have hHQ_li : LinearIndependent ℚ (fun k i => HQ k i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hcomb : ∑ l : Fin r, (g l * (denom l : ℚ)) • b l = 0 := by
      apply Subtype.ext
      funext i
      have hi := congrFun hg i
      simp only [HQ, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Submodule.coe_sum, ZeroMemClass.coe_zero] at hi ⊢
      refine Eq.trans ?_ hi
      refine Finset.sum_congr rfl fun l _ => ?_
      change (g l * (denom l : ℚ)) * (b l).1 i = g l * (H l i : ℚ)
      rw [hH_eq l i]; ring
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hcomb k
    exact (mul_eq_zero.mp h0).resolve_right (Nat.cast_ne_zero.mpr (ne_of_gt (hdenom_pos k)))
  have hHQ_span : Submodule.span ℚ (Set.range fun k i => HQ k i) = U := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have heq : (fun i => HQ k i) = (denom k : ℚ) • (b k).1 := funext fun i => by
        simp [HQ, hH_eq k i]
      change (fun i => HQ k i) ∈ U
      rw [heq]; exact U.smul_mem _ (b k).2
    · intro u hu
      have hmem : (⟨u, hu⟩ : U) = ∑ k : Fin r, b.repr ⟨u, hu⟩ k • b k := (b.sum_repr ⟨u, hu⟩).symm
      have hu_eq : u = ∑ k : Fin r, (b.repr ⟨u, hu⟩ k / (denom k : ℚ)) • (fun i => HQ k i) := by
        funext i
        have hi := congrFun (congrArg Subtype.val hmem) i
        simp only [Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, HQ,
          Matrix.map_apply] at hi ⊢
        rw [hi]
        refine Finset.sum_congr rfl fun k _ => ?_
        change b.repr ⟨u, hu⟩ k * (b k).1 i = b.repr ⟨u, hu⟩ k / (denom k : ℚ) * (H k i : ℚ)
        rw [hH_eq k i]
        have hne : (denom k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hdenom_pos k))
        field_simp [hne]
      rw [hu_eq]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  -- Apply `exists_basis_convex_le` to `HQ`, obtaining `ℬ.Nonempty`, `hHR_li`, and convex weights `μ`!
  obtain ⟨μ, hμ_nn, hμ_sum, hμ_le⟩ := exists_basis_convex_le hr1 HQ hHQ_li hc0 (by rwa [hHQ_span])
  let ℬ : Finset (Finset (Fin N)) := (Finset.powersetCard r Finset.univ).filter fun B => 0 < minorSq HR B
  have hμ_nn' : ∀ B ∈ ℬ, 0 ≤ μ B := by simpa only [← hHR_eq] using hμ_nn
  have hμ_sum' : ∑ B ∈ ℬ, μ B = 1 := by simpa only [← hHR_eq] using hμ_sum
  have hμ_le' : ∀ i : Fin N, (∑ B ∈ ℬ, if i ∈ B then μ B else 0) ≤ c := by simpa only [← hHR_eq] using hμ_le
  have hℬ_ne : ℬ.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hμ_sum'; norm_num at hμ_sum'
  have hHR_li : LinearIndependent ℝ (fun k i => (H k i : ℝ)) := by
    obtain ⟨B0, hB0⟩ := hℬ_ne
    have hB0_card : B0.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB0).1).2
    have hdet_ne : (HR.submatrix id (B0.orderEmbOfFin hB0_card)).det ≠ 0 := by
      have hpos : 0 < minorSq HR B0 := (Finset.mem_filter.mp hB0).2
      unfold minorSq at hpos; simp only [hB0_card, ↓reduceDIte] at hpos
      exact fun h0 => by rw [h0, zero_pow (by norm_num)] at hpos; linarith
    let emb := B0.orderEmbOfFin hB0_card
    let subM := HR.submatrix id emb
    have hinj : Function.Injective subMᵀ.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det subMᵀ).mpr
        (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hdet_ne)))
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h0 : subMᵀ.mulVec g = 0 := by
      funext l
      have hl := congrFun hg (emb l)
      simp only [subM, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, HR, Matrix.map_apply, Pi.zero_apply]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hl
    have hg0 : g = 0 := hinj (by rw [h0, Matrix.mulVec_zero])
    rw [hg0]; rfl
  -- Approximate `μ` by strictly positive `μ_m = (1 - ε_m) μ + ε_m / |ℬ|` (`ε_m = 1 / (m + 2)`),
  -- get `s_m ∈ [0, 1]^N` with `HR *ᵥ (s_m - x₀) ∈ ℤ^r` and `distToInt (s_m i) ≥ (1 - c - ε_m) / 2`!
  have happrox : ∀ m : ℕ, ∃ (s : Fin N → ℝ) (z : Fin N → ℤ),
      (∀ i : Fin N, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k : Fin r, ∑ i : Fin N, (H k i : ℝ) * (s i - x₀ i + (z i : ℝ)) = 0) ∧
      (∀ i : Fin N, (1 - c - 1 / ((m : ℝ) + 2)) / 2 ≤ distToInt (s i)) := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 2)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      dsimp [ε]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcard_pos : (0 : ℝ) < (ℬ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hℬ_ne)
    let μm : Finset (Fin N) → ℝ := fun B => (1 - ε) * μ B + ε / (ℬ.card : ℝ)
    have hμm_pos : ∀ B ∈ ℬ, 0 < μm B := fun B hB => by
      dsimp [μm]; have := hμ_nn' B hB; positivity
    have hμm_sum : ∑ B ∈ ℬ, μm B = 1 := by
      dsimp [μm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ_sum', Finset.sum_const, nsmul_eq_mul,
          mul_div_cancel₀ _ (ne_of_gt hcard_pos)]
      ring
    obtain ⟨a, ha_pos, ha_eq⟩ := exists_diag_of_relint HR hHR_li μm hμm_pos hμm_sum
    obtain ⟨w, hHw, hw_dist⟩ := affine_torus_of_proj_diag H hHR_li a ha_pos x₀
    let z : Fin N → ℤ := fun i => ⌊x₀ i + w i⌋
    let s : Fin N → ℝ := fun i => Int.fract (x₀ i + w i)
    refine ⟨s, z, fun i => ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩, ?_, ?_⟩
    · intro k
      have hs_eq : ∀ i, s i - x₀ i + (z i : ℝ) = w i := fun i => by
        dsimp only [s, z]; rw [Int.fract]; ring
      simp_rw [hs_eq]; exact hHw k
    · intro i
      have hd1 : distToInt (s i) = distToInt (x₀ i + w i) := distToInt_fract _
      rw [hd1]
      have hpi : a i * dotProduct (fun k => HR k i) (((HR * Matrix.diagonal a) * HRᵀ)⁻¹.mulVec (fun k => HR k i)) =
          ∑ B ∈ ℬ, if i ∈ B then μm B else 0 := ha_eq i
      have hpm_le : (∑ B ∈ ℬ, if i ∈ B then μm B else 0) ≤ c + ε := by
        calc ∑ B ∈ ℬ, (if i ∈ B then μm B else 0)
            = (1 - ε) * (∑ B ∈ ℬ, if i ∈ B then μ B else 0) +
              (∑ B ∈ ℬ, if i ∈ B then ε / (ℬ.card : ℝ) else 0) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun B _ => by dsimp [μm]; split_ifs <;> ring
          _ ≤ (1 - ε) * c + ∑ B ∈ ℬ, (ε / (ℬ.card : ℝ)) := by
                refine add_le_add (mul_le_mul_of_nonneg_left (hμ_le' i) (by linarith)) ?_
                refine Finset.sum_le_sum fun B _ => by split_ifs; exact le_rfl; positivity
          _ = (1 - ε) * c + ε := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hcard_pos)]
          _ ≤ c + ε := by nlinarith
      have hw_i := hw_dist i
      change (1 - a i * dotProduct (fun k => HR k i)
        (((HR * Matrix.diagonal a) * HRᵀ)⁻¹.mulVec (fun k => HR k i))) / 2 ≤ distToInt (x₀ i + w i) at hw_i
      rw [hpi] at hw_i
      linarith
  let s_seq : ℕ → Fin N → ℝ := fun m => Classical.choose (happrox m)
  let z_seq : ℕ → Fin N → ℤ := fun m => Classical.choose (Classical.choose_spec (happrox m))
  have hs_spec : ∀ m : ℕ,
      (∀ i : Fin N, s_seq m i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k : Fin r, ∑ i : Fin N, (H k i : ℝ) * (s_seq m i - x₀ i + (z_seq m i : ℝ)) = 0) ∧
      (∀ i : Fin N, (1 - c - 1 / ((m : ℝ) + 2)) / 2 ≤ distToInt (s_seq m i)) :=
    fun m => Classical.choose_spec (Classical.choose_spec (happrox m))
  -- Compactness of `[0, 1]^N` gives a convergent subsequence `s_seq (φ m) → s*`!
  have hcomp : IsCompact (Set.univ.pi fun (_ : Fin N) => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨sstar, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq (fun m i _ => (hs_spec m).1 i)
  -- For each `k : Fin r`, `HR (s_seq (φ m) - x₀) = -(H *ᵥ z_seq (φ m)) ∈ ℤ^r` converges, hence is eventually constant!
  have hHz_eq : ∀ m : ℕ, ∀ k : Fin r,
      (∑ i : Fin N, (H k i : ℝ) * (s_seq m i - x₀ i)) = -((H.mulVec (z_seq m)) k : ℝ) := fun m k => by
    have h0 := (hs_spec m).2.1 k
    have hsplit : (∑ i : Fin N, (H k i : ℝ) * (s_seq m i - x₀ i + (z_seq m i : ℝ))) =
        (∑ i : Fin N, (H k i : ℝ) * (s_seq m i - x₀ i)) + ((H.mulVec (z_seq m)) k : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hlim_H : Filter.Tendsto (fun m => HR.mulVec (s_seq (φ m) - x₀)) Filter.atTop
      (nhds (HR.mulVec (sstar - x₀))) := by
    have hcont : Continuous (fun s : Fin N → ℝ => HR.mulVec (s - x₀)) := by
      refine continuous_pi fun k => continuous_finset_sum' Finset.univ _ fun i _ =>
        continuous_const.mul ((continuous_apply i).sub continuous_const)
    exact (hcont.tendsto sstar).comp hφ_lim
  rw [Metric.tendsto_atTop] at hlim_H
  obtain ⟨M0, hM0⟩ := hlim_H (1 / 2) (by norm_num)
  -- For all `m ≥ M0`, `H *ᵥ (z_seq (φ m)) = H *ᵥ (z_seq (φ M0))`, hence `HR *ᵥ (sstar - x₀) = -(H *ᵥ z_seq (φ M0))`!
  have hconst : ∀ m ≥ M0, H.mulVec (z_seq (φ m)) = H.mulVec (z_seq (φ M0)) := by
    intro m hm
    ext k
    have hd1 : dist (HR.mulVec (s_seq (φ m) - x₀)) (HR.mulVec (sstar - x₀)) < 1 / 2 := hM0 m hm
    have hd2 : dist (HR.mulVec (s_seq (φ M0) - x₀)) (HR.mulVec (sstar - x₀)) < 1 / 2 := hM0 M0 le_rfl
    have hdtri : dist (HR.mulVec (s_seq (φ m) - x₀)) (HR.mulVec (s_seq (φ M0) - x₀)) < 1 := by
      have := dist_triangle_right (HR.mulVec (s_seq (φ m) - x₀)) (HR.mulVec (s_seq (φ M0) - x₀))
        (HR.mulVec (sstar - x₀))
      linarith
    have hk_lt : |HR.mulVec (s_seq (φ m) - x₀) k - HR.mulVec (s_seq (φ M0) - x₀) k| < 1 := by
      have h1 := dist_le_pi_dist (HR.mulVec (s_seq (φ m) - x₀)) (HR.mulVec (s_seq (φ M0) - x₀)) k
      rw [Real.dist_eq] at h1; linarith
    have hk_eq1 : HR.mulVec (s_seq (φ m) - x₀) k = -((H.mulVec (z_seq (φ m))) k : ℝ) := hHz_eq (φ m) k
    have hk_eq2 : HR.mulVec (s_seq (φ M0) - x₀) k = -((H.mulVec (z_seq (φ M0))) k : ℝ) := hHz_eq (φ M0) k
    rw [hk_eq1, hk_eq2] at hk_lt
    have habsZ : |((H.mulVec (z_seq (φ M0))) k - (H.mulVec (z_seq (φ m))) k : ℤ)| < 1 := by
      have hR : |(((H.mulVec (z_seq (φ M0))) k - (H.mulVec (z_seq (φ m))) k : ℤ) : ℝ)| < 1 := by
        push_cast; convert hk_lt using 2; ring
      exact_mod_cast hR
    rw [abs_lt] at habsZ
    omega
  have hsstar_H : ∀ k : Fin r,
      (∑ i : Fin N, (H k i : ℝ) * (sstar i - x₀ i + (z_seq (φ M0) i : ℝ))) = 0 := by
    intro k
    have hlim_k : Filter.Tendsto (fun m => HR.mulVec (s_seq (φ m) - x₀) k) Filter.atTop
        (nhds (HR.mulVec (sstar - x₀) k)) :=
      ((continuous_apply k).tendsto _).comp (Metric.tendsto_atTop.mpr hlim_H)
    have hev : ∀ m ≥ M0, HR.mulVec (s_seq (φ m) - x₀) k = -((H.mulVec (z_seq (φ M0))) k : ℝ) := by
      intro m hm
      change (∑ i : Fin N, (H k i : ℝ) * (s_seq (φ m) i - x₀ i)) = _
      rw [hHz_eq (φ m) k, hconst m hm]
    have hlim_const : Filter.Tendsto (fun m => HR.mulVec (s_seq (φ m) - x₀) k) Filter.atTop
        (nhds (-((H.mulVec (z_seq (φ M0))) k : ℝ))) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨M0, fun m hm => (hev m hm).symm⟩)
    have hval : HR.mulVec (sstar - x₀) k = -((H.mulVec (z_seq (φ M0))) k : ℝ) :=
      tendsto_nhds_unique hlim_k hlim_const
    have hsplit : (∑ i : Fin N, (H k i : ℝ) * (sstar i - x₀ i + (z_seq (φ M0) i : ℝ))) =
        HR.mulVec (sstar - x₀) k + ((H.mulVec (z_seq (φ M0))) k : ℝ) := by
      simp only [HR, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.sub_apply,
        Int.cast_sum, Int.cast_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  -- Set `w := sstar - x₀ + z_seq (φ M0)`: orthogonal to `U`, and `distToInt (x₀ i + w i) ≥ (1 - c) / 2`!
  let w : Fin N → ℝ := fun i => sstar i - x₀ i + (z_seq (φ M0) i : ℝ)
  refine ⟨w, ?_, ?_⟩
  · intro u hu
    rw [← hHQ_span, Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨g, rfl⟩ := hu
    calc ∑ i : Fin N, (((∑ k : Fin r, g k • fun j => HQ k j) i : ℚ) : ℝ) * w i
        = ∑ k : Fin r, (g k : ℝ) * (∑ i : Fin N, (H k i : ℝ) * w i) := by
            simp only [HQ, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [w, hsstar_H]
  · intro i
    have hxw : x₀ i + w i = sstar i + (z_seq (φ M0) i : ℝ) := by dsimp [w]; ring
    rw [hxw, distToInt_add_intCast]
    have hlim_d : Filter.Tendsto (fun m => distToInt (s_seq (φ m) i)) Filter.atTop
        (nhds (distToInt (sstar i))) :=
      (continuous_distToInt.tendsto (sstar i)).comp (((continuous_apply i).tendsto sstar).comp hφ_lim)
    have hlim_lb : Filter.Tendsto (fun m : ℕ => (1 - c - 1 / ((φ m : ℝ) + 2)) / 2) Filter.atTop
        (nhds ((1 - c) / 2)) := by
      have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((φ m : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun m : ℕ => φ m + 2) Filter.atTop Filter.atTop := by
          have hmono_ge : ∀ m : ℕ, m + 2 ≤ φ m + 2 := fun m => Nat.add_le_add_right (hφ_mono.id_le m) 2
          exact Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by have := hmono_ge m; omega⟩
        have hcomp1 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hnat
        simpa [Function.comp_def, Nat.cast_add] using hcomp1
      have h2 : Filter.Tendsto (fun m : ℕ => (1 - c - 1 / ((φ m : ℝ) + 2)) / 2) Filter.atTop
          (nhds ((1 - c - 0) / 2)) :=
        ((tendsto_const_nhds.sub h1).div_const 2)
      simpa using h2
    exact le_of_tendsto_of_tendsto hlim_lb hlim_d (Filter.Eventually.of_forall fun m => (hs_spec (φ m)).2.2 i)

/-- **Support Clearance Lemma (Allikvere Lemma `support-clearance`):**
Let `U ⊆ ℚ^N` be a rational subspace of dimension `r ≥ 3`, orthogonal to a positive integer vector
`v : Fin N → ℕ`. Assume `LRC(m)` holds for all `m ≤ r`. If `|(suppSub U)| ≥ r + 3`, then there
exists `w : Fin N → ℝ` orthogonal to `U` such that `∀ i, 1 / (r + 1) ≤ distToInt (w i)`. -/
theorem support_clearance {N r : ℕ} (hr : 3 ≤ r)
    (v : Fin N → ℕ) (hv_pos : ∀ i, 0 < v i)
    (U : Submodule ℚ (Fin N → ℚ)) (hU_dim : Module.finrank ℚ U = r)
    (hU_orth : ∀ u ∈ U, ∑ i : Fin N, (u i : ℚ) * (v i : ℚ) = 0)
    (hprev : ∀ m ≤ r, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hsupp_ge : r + 3 ≤ (suppSub U).card) :
    ∃ w : Fin N → ℝ,
      (∀ u ∈ U, ∑ i : Fin N, (u i : ℝ) * w i = 0) ∧
      (∀ i : Fin N, (1 : ℝ) / ((r : ℝ) + 1) ≤ distToInt (w i)) := by
  classical
  let c : ℝ := ((r - 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := by
    dsimp [c]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : r - 1 < r + 1)
  have h1c : (1 - c) / 2 = (1 : ℝ) / ((r : ℝ) + 1) := by
    dsimp [c]; rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  -- Helper: for ANY nonempty `S`, `dimOn U S ≤ S.card - 1` (since `v` is positive and `⊥ U`)!
  have hdim_lt_card : ∀ S : Finset (Fin N), S.Nonempty → dimOn U S + 1 ≤ S.card := by
    intro S hS_ne
    -- Consider `φ : (U ⊓ coordSubspace S) →ₗ[ℚ] (S → ℚ)` (restriction to `S`), injective, orthogonal to `v_S ≠ 0`!
    let res : (Fin N → ℚ) →ₗ[ℚ] ({i : Fin N // i ∈ S} → ℚ) :=
      { toFun := fun u i => u i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let f : ↥(U ⊓ coordSubspace S) →ₗ[ℚ] ({i : Fin N // i ∈ S} → ℚ) := res.comp (U ⊓ coordSubspace S).subtype
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro ⟨u, huU, huS⟩ h0
      apply Subtype.ext; funext i
      by_cases hiS : i ∈ S
      · exact congrFun h0 ⟨i, hiS⟩
      · exact huS i hiS
    let dotV : ({i : Fin N // i ∈ S} → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun x => ∑ i : {i : Fin N // i ∈ S}, x i * (v i.1 : ℚ)
        map_add' := fun x y => by simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a x => by
          simp only [RingHom.id_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring }
    have hle_ker : LinearMap.range f ≤ LinearMap.ker dotV := by
      rintro _ ⟨⟨u, huU, huS⟩, rfl⟩
      rw [LinearMap.mem_ker]
      have h0 := hU_orth u huU
      dsimp only [dotV, f, res, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [← h0, ← Finset.sum_subset (Finset.subset_univ S)]
      · rw [← Finset.sum_attach S]; rfl
      · intro i _ hiS; rw [huS i hiS, zero_mul]
    have hdotV_surj : LinearMap.range dotV = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro q
      obtain ⟨i0, hi0⟩ := hS_ne
      refine ⟨Pi.single ⟨i0, hi0⟩ (q / (v i0 : ℚ)), ?_⟩
      dsimp only [dotV, LinearMap.coe_mk, AddHom.coe_mk]
      have hne : (v i0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hv_pos i0))
      rw [Finset.sum_eq_single ⟨i0, hi0⟩]
      · simp [Pi.single_eq_same, div_mul_cancel₀ q hne]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrn := LinearMap.finrank_range_add_finrank_ker dotV
    rw [hdotV_surj, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_coe] at hrn
    have hdim_f : Module.finrank ℚ (LinearMap.range f) = dimOn U S :=
      LinearMap.finrank_range_of_inj hf_inj
    have hle_dim : dimOn U S ≤ Module.finrank ℚ (LinearMap.ker dotV) := by
      rw [← hdim_f]; exact Submodule.finrank_mono hle_ker
    omega
  -- Helper: `dimOn U S ≤ r` for all `S`!
  have hdim_le_r : ∀ S : Finset (Fin N), dimOn U S ≤ r := fun S => by
    unfold dimOn; rw [← hU_dim]; exact Submodule.finrank_mono inf_le_left
  -- Case 1: If `∀ S, dimOn U S ≤ c * S.card`, `affine_density_bound` finishes immediately!
  by_cases hdens : ∀ S : Finset (Fin N), (dimOn U S : ℝ) ≤ c * (S.card : ℝ)
  · obtain ⟨w, hwu, hwd⟩ := affine_density_bound U hc0 hc1 hdens 0
    refine ⟨w, hwu, fun i => ?_⟩
    simpa [h1c] using hwd i
  -- Case 2: Otherwise some `S₀` violates `c * S₀.card < dimOn U S₀`, forcing `S₀.card = dimOn U S₀ + 1` and `r ≤ 2 * dimOn U S₀`!
  push Not at hdens
  obtain ⟨S₀, hS₀_viol⟩ := hdens
  have hS₀_ne : S₀.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    have h0 : dimOn U ∅ = 0 := by
      unfold dimOn
      have hbot : U ⊓ coordSubspace (∅ : Finset (Fin N)) = ⊥ := by
        ext u; simp only [Submodule.mem_inf, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.notMem_empty, not_false_eq_true,
          forall_const, Submodule.mem_bot]
        exact ⟨fun h => funext h.2, fun h => ⟨h ▸ U.zero_mem, fun i => by simp [h]⟩⟩
      rw [hbot, finrank_bot]
    simp [h0] at hS₀_viol
  have hS₀_props : S₀.card = dimOn U S₀ + 1 ∧ r ≤ 2 * dimOn U S₀ := by
    let q := dimOn U S₀
    have hq_le_r : q ≤ r := hdim_le_r S₀
    have hq_lt : q + 1 ≤ S₀.card := hdim_lt_card S₀ hS₀_ne
    let e := S₀.card - q
    have he1 : 1 ≤ e := by omega
    have hviol_nat : (r - 1) * S₀.card < (r + 1) * q := by
      have h1 : (((r - 1 : ℕ) : ℝ) * (S₀.card : ℝ)) < ((r + 1 : ℕ) : ℝ) * (q : ℝ) := by
        dsimp [c] at hS₀_viol
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hS₀_viol
        linarith
      exact_mod_cast h1
    have hviol_Z : ((r : ℤ) - 1) * ((q : ℤ) + (e : ℤ)) < ((r : ℤ) + 1) * (q : ℤ) := by
      have hS_eq : S₀.card = q + e := by omega
      rw [hS_eq] at hviol_nat
      zify [show 1 ≤ r by omega] at hviol_nat
      exact hviol_nat
    have he_lt3 : e < 3 := by
      by_contra hge3; push Not at hge3
      zify at hge3 hq_le_r hr
      nlinarith
    have he_ne2 : e ≠ 2 := by
      intro he2
      have hqr : q = r := by
        have he2Z : (e : ℤ) = 2 := by exact_mod_cast he2
        zify at hq_le_r hr
        have : (q : ℤ) = (r : ℤ) := by nlinarith
        exact_mod_cast this
      have hU_le : U ≤ coordSubspace S₀ := by
        have hinf : U ⊓ coordSubspace S₀ = U :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hU_dim]; exact hqr)
        exact hinf ▸ inf_le_right
      have hsub := Finset.card_le_card (suppSub_subset_of_le_coordSubspace hU_le)
      omega
    have he1' : e = 1 := by omega
    have h2q : r ≤ 2 * q := by
      have he1Z : (e : ℤ) = 1 := by exact_mod_cast he1'
      have : (r : ℤ) ≤ 2 * (q : ℤ) := by nlinarith
      exact_mod_cast this
    exact ⟨by omega, h2q⟩
  -- Pick `S : Finset (Fin N)` of MAXIMAL cardinality with `S.card = dimOn U S + 1 ∧ r ≤ 2 * dimOn U S`!
  let Good : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun S => S.card = dimOn U S + 1 ∧ r ≤ 2 * dimOn U S
  have hGood_ne : Good.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀_props⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Good.exists_max_image Finset.card hGood_ne
  obtain ⟨hS_card, hS_half⟩ := (Finset.mem_filter.mp hS_mem).2
  let q : ℕ := dimOn U S
  have hq_lt_r : q < r := by
    by_contra hge; push Not at hge
    have hqr : q = r := le_antisymm (hdim_le_r S) hge
    have hinf : U ⊓ coordSubspace S = U :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hU_dim]; exact hqr)
    have hsub := Finset.card_le_card (suppSub_subset_of_le_coordSubspace (hinf ▸ inf_le_right))
    omega
  -- Core coordinates `i ∈ S`: deduplicate `v|_S` (`≤ q + 1 ≤ r`) and apply `hprev`!
  let vals : Finset ℕ := S.image v
  have hvals_ne : vals.Nonempty := Finset.Nonempty.image (Finset.card_pos.mp (by omega)) v
  let m_core : ℕ := vals.card
  have hm_pos : 1 ≤ m_core := Finset.card_pos.mpr hvals_ne
  have hm_le_r : m_core ≤ r := by
    calc m_core ≤ S.card := Finset.card_image_le
      _ = q + 1 := hS_card
      _ ≤ r := hq_lt_r
  let embV := vals.orderEmbOfFin (rfl : vals.card = m_core)
  have hembV_pos : ∀ j : Fin m_core, 0 < embV j := fun j => by
    have hj : embV j ∈ vals := Finset.orderEmbOfFin_mem vals rfl j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
    rw [← hi]; exact hv_pos i
  obtain ⟨τ₀, _, hτ₀⟩ := hprev m_core hm_le_r (fun j => embV j) embV.injective hembV_pos
  have hcore_dist : ∀ i ∈ S, (1 : ℝ) / ((r : ℝ) + 1) ≤ distToInt (τ₀ * (v i : ℝ)) := by
    intro i hiS
    have hvi : v i ∈ vals := Finset.mem_image_of_mem v hiS
    let j : Fin m_core := (vals.orderIsoOfFin (rfl : vals.card = m_core)).symm ⟨v i, hvi⟩
    have hj_eq : embV j = v i := by
      change ((vals.orderIsoOfFin rfl) ((vals.orderIsoOfFin rfl).symm ⟨v i, hvi⟩)).1 = v i; simp
    have h1 := hτ₀ j
    rw [hj_eq, mul_comm] at h1
    have hle : (1 : ℝ) / ((r : ℝ) + 1) ≤ (1 : ℝ) / ((m_core : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m_core + 1 ≤ r + 1))
    exact le_trans hle h1
  -- Outside coordinates `Sᶜ`: project `U` onto `Fin Nc` via equivalence `eOut : Fin Nc ≃ {j : Fin N // j ∉ S}`!
  let Nc : ℕ := Fintype.card {j : Fin N // j ∉ S}
  let eOut : Fin Nc ≃ {j : Fin N // j ∉ S} := (Fintype.equivFin _).symm
  let π : (Fin N → ℚ) →ₗ[ℚ] (Fin Nc → ℚ) :=
    { toFun := fun u j => u (eOut j).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let U' : Submodule ℚ (Fin Nc → ℚ) := Submodule.map π U
  let k : ℕ := r - q
  have hk1 : 1 ≤ k := by omega
  have hU'_dim : Module.finrank ℚ U' = k := by
    have hker : LinearMap.ker (π.comp U.subtype) = Submodule.comap U.subtype (U ⊓ coordSubspace S) := by
      ext ⟨u, hu⟩
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        Submodule.mem_comap, Submodule.mem_inf, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, hu, true_and]
      constructor
      · intro h0 i hiS
        have h1 := congrFun h0 (eOut.symm ⟨i, hiS⟩)
        simpa [π] using h1
      · intro huS; funext j; exact huS (eOut j).1 (eOut j).2
    have hker_dim : Module.finrank ℚ (LinearMap.ker (π.comp U.subtype)) = q := by
      rw [hker]
      have hmap : Submodule.map U.subtype (Submodule.comap U.subtype (U ⊓ coordSubspace S)) = U ⊓ coordSubspace S :=
        Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact inf_le_left)
      have hsub_eq : LinearMap.range (U.subtype.comp (Submodule.comap U.subtype (U ⊓ coordSubspace S)).subtype) =
          U ⊓ coordSubspace S := by
        rw [← hmap]; ext x; simp; exact and_comm
      conv_rhs => unfold q dimOn; rw [← hsub_eq, LinearMap.finrank_range_of_inj (fun x y h => Subtype.ext (Subtype.ext h))]
    have hrange : LinearMap.range (π.comp U.subtype) = U' := by
      ext x; simp [U', Submodule.mem_map]
    have hrn := LinearMap.finrank_range_add_finrank_ker (π.comp U.subtype)
    rw [hrange, hker_dim, hU_dim] at hrn
    omega
  -- Maximality of `S` ⇒ NO coordinate vector `Pi.single j 1` belongs to `U'`, so `∀ T ≠ ∅, dimOn U' T ≤ T.card - 1`!
  have hno_unit : ∀ j : Fin Nc, Pi.single j (1 : ℚ) ∉ U' := by
    intro j hj
    obtain ⟨u, huU, hπu⟩ := hj
    let j0 : Fin N := (eOut j).1
    have hj0_notS : j0 ∉ S := (eOut j).2
    have hu_supp : u ∈ U ⊓ coordSubspace (insert j0 S) := by
      refine ⟨huU, fun i hi => ?_⟩
      have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
      have hij : i ≠ j0 := fun h => hi (h ▸ Finset.mem_insert_self j0 S)
      have h1 := congrFun hπu (eOut.symm ⟨i, hiS⟩)
      have hne : eOut.symm ⟨i, hiS⟩ ≠ j := fun h => hij (by
        have := congrArg (fun x => (eOut x).1) h; simpa [j0] using this)
      simpa [π, Pi.single_eq_of_ne hne] using h1
    have hu_not_S : u ∉ U ⊓ coordSubspace S := by
      intro hmem
      have h0 : u j0 = 0 := hmem.2 j0 hj0_notS
      have h1 := congrFun hπu j
      simp [π, j0, h0] at h1
    have hlt : U ⊓ coordSubspace S < U ⊓ coordSubspace (insert j0 S) :=
      lt_of_le_of_ne (inf_le_inf_left U fun x hx i hi => hx i fun h => hi (Finset.mem_insert_of_mem h))
        fun heq => hu_not_S (heq ▸ hu_supp)
    have hdim_gt : q < dimOn U (insert j0 S) := Submodule.finrank_lt_finrank_of_lt hlt
    have hcard_ins : (insert j0 S).card = q + 2 := by rw [Finset.card_insert_of_notMem hj0_notS, hS_card]
    have hdim_le := hdim_lt_card (insert j0 S) (Finset.insert_nonempty j0 S)
    have hdim_eq : dimOn U (insert j0 S) = q + 1 := by omega
    have hins_good : insert j0 S ∈ Good :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by omega, by omega⟩⟩
    have hle_max := hS_max (insert j0 S) hins_good
    omega
  have hU'_dim_lt : ∀ T : Finset (Fin Nc), T.Nonempty → dimOn U' T + 1 ≤ T.card := by
    intro T hT_ne
    have hle : dimOn U' T ≤ T.card := by
      have h1 : dimOn U' T ≤ Module.finrank ℚ (coordSubspace T) := Submodule.finrank_mono inf_le_right
      have h2 : Module.finrank ℚ (coordSubspace T) = T.card := by
        let e : coordSubspace T ≃ₗ[ℚ] ({j : Fin Nc // j ∈ T} → ℚ) :=
          { toFun := fun x j => x.1 j.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun y => ⟨fun j => if hj : j ∈ T then y ⟨j, hj⟩ else 0,
              fun j hj => by simp [hj]⟩
            left_inv := fun ⟨x, hx⟩ => by
              apply Subtype.ext; funext j; by_cases hj : j ∈ T
              · simp [hj]
              · simp [hj, hx j hj]
            right_inv := fun y => by funext ⟨j, hj⟩; simp [hj] }
        rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe]
      omega
    by_contra hnot; push Not at hnot
    have heq : dimOn U' T = T.card := by omega
    have hsub : coordSubspace T ≤ U' := by
      have hcard_c : Module.finrank ℚ (coordSubspace T) = T.card := by
        let e : coordSubspace T ≃ₗ[ℚ] ({j : Fin Nc // j ∈ T} → ℚ) :=
          { toFun := fun x j => x.1 j.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun y => ⟨fun j => if hj : j ∈ T then y ⟨j, hj⟩ else 0,
              fun j hj => by simp [hj]⟩
            left_inv := fun ⟨x, hx⟩ => by
              apply Subtype.ext; funext j; by_cases hj : j ∈ T
              · simp [hj]
              · simp [hj, hx j hj]
            right_inv := fun y => by funext ⟨j, hj⟩; simp [hj] }
        rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe]
      have hinf : U' ⊓ coordSubspace T = coordSubspace T :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hcard_c]; exact heq)
      exact hinf ▸ inf_le_left
    obtain ⟨j0, hj0⟩ := hT_ne
    have hsingle : Pi.single j0 (1 : ℚ) ∈ coordSubspace T := fun j hj => by
      have hne : j ≠ j0 := fun h => hj (h ▸ hj0)
      exact Pi.single_eq_of_ne hne 1
    exact hno_unit j0 (hsub hsingle)
  have hU'_dim_le_k : ∀ T : Finset (Fin Nc), dimOn U' T ≤ k := fun T => by
    unfold dimOn; rw [← hU'_dim]; exact Submodule.finrank_mono inf_le_left
  -- Obtain `c' ∈ [0, 1)` with `(1 - c') / 2 ≥ 1 / (r + 1)` and `∀ T, dimOn U' T ≤ c' * T.card`!
  have hU'_dens : ∃ c' : ℝ, 0 ≤ c' ∧ c' < 1 ∧ (1 : ℝ) / ((r : ℝ) + 1) ≤ (1 - c') / 2 ∧
      ∀ T : Finset (Fin Nc), (dimOn U' T : ℝ) ≤ c' * (T.card : ℝ) := by
    by_cases hbig : r + 1 ≤ 2 * q
    · -- `2(k + 1) ≤ r + 1`: use `c' = k / (k + 1)`!
      refine ⟨(k : ℝ) / ((k : ℝ) + 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, ?_, ?_⟩
      · have h1 : (1 - (k : ℝ) / ((k : ℝ) + 1)) / 2 = 1 / (2 * ((k : ℝ) + 1)) := by field_simp; ring
        rw [h1]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 * (k + 1) ≤ r + 1))
      · intro T
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        by_cases hTe : T = ∅
        · subst hTe
          have h0 : dimOn U' ∅ = 0 := by
            unfold dimOn
            have hbot : U' ⊓ coordSubspace (∅ : Finset (Fin Nc)) = ⊥ := by
              ext u; simp only [Submodule.mem_inf, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
                AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.notMem_empty, not_false_eq_true,
                forall_const, Submodule.mem_bot]
              exact ⟨fun h => funext h.2, fun h => ⟨h ▸ U'.zero_mem, fun j => by simp [h]⟩⟩
            rw [hbot, finrank_bot]
          simp [h0]
        · have hd1 := hU'_dim_lt T (Finset.ne_empty_iff_nonempty.mp hTe)
          have hdk := hU'_dim_le_k T
          have hnat : dimOn U' T * (k + 1) ≤ k * T.card := by
            by_cases hTk : T.card ≤ k
            · nlinarith
            · nlinarith
          exact_mod_cast hnat
    · -- Only `r = 2k, q = k` (`k ≥ 2`) remains: use `c' = (2k - 1) / (2k + 1) = c`!
      have hr2k : r = 2 * k := by omega
      have hqk : q = k := by omega
      have hk2 : 2 ≤ k := by omega
      refine ⟨c, hc0, hc1, by rw [h1c], fun T => ?_⟩
      by_cases hTe : T = ∅
      · subst hTe
        have h0 : dimOn U' ∅ = 0 := by
          unfold dimOn
          have hbot : U' ⊓ coordSubspace (∅ : Finset (Fin Nc)) = ⊥ := by
            ext u; simp only [Submodule.mem_inf, coordSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
              AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.notMem_empty, not_false_eq_true,
              forall_const, Submodule.mem_bot]
            exact ⟨fun h => funext h.2, fun h => ⟨h ▸ U'.zero_mem, fun j => by simp [h]⟩⟩
          rw [hbot, finrank_bot]
        simp [h0]
      · have hd1 := hU'_dim_lt T (Finset.ne_empty_iff_nonempty.mp hTe)
        have hdk := hU'_dim_le_k T
        dsimp [c]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        suffices hnat : dimOn U' T * (r + 1) ≤ (r - 1) * T.card by exact_mod_cast hnat
        by_contra hnot; push Not at hnot
        -- Must have `dimOn U' T = k` and `T.card = k + 1`, supporting all of `U` on `S ∪ T` of size `2k + 2 = r + 2`!
        have hnotZ : ((r : ℤ) - 1) * (T.card : ℤ) < (dimOn U' T : ℤ) * ((r : ℤ) + 1) := by
          zify [show 1 ≤ r by omega] at hnot; exact hnot
        have hdeq : dimOn U' T = k := by
          zify at hd1 hdk hr2k hk2
          have : (dimOn U' T : ℤ) = (k : ℤ) := by nlinarith
          exact_mod_cast this
        have hTeq : T.card = k + 1 := by
          zify at hd1 hdeq hr2k hk2
          have : (T.card : ℤ) = (k : ℤ) + 1 := by nlinarith
          exact_mod_cast this
        have hU'_le : U' ≤ coordSubspace T := by
          have hinf : U' ⊓ coordSubspace T = U' :=
            Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hU'_dim]; exact hdeq)
          exact hinf ▸ inf_le_right
        let ST : Finset (Fin N) := S ∪ T.image (fun j => (eOut j).1)
        have hU_le_ST : U ≤ coordSubspace ST := by
          intro u huU i hiST
          have hiS : i ∉ S := fun h => hiST (Finset.mem_union_left _ h)
          have hπu : π u ∈ coordSubspace T := hU'_le ⟨u, huU, rfl⟩
          have hj_notT : eOut.symm ⟨i, hiS⟩ ∉ T := fun hT =>
            hiST (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hT, by simp⟩))
          have h0 := hπu (eOut.symm ⟨i, hiS⟩) hj_notT
          simpa [π] using h0
        have hsupp_le : (suppSub U).card ≤ ST.card := Finset.card_le_card (suppSub_subset_of_le_coordSubspace hU_le_ST)
        have hST_card : ST.card ≤ S.card + T.card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _)
        omega
  -- Apply `affine_density_bound` on `U'` with shift `x₀' j = τ₀ * v (eOut j)`, and extend by `0` on `S`!
  obtain ⟨c', hc'0, hc'1, hc'_lb, hU'_d⟩ := hU'_dens
  let x₀' : Fin Nc → ℝ := fun j => τ₀ * (v (eOut j).1 : ℝ)
  obtain ⟨w', hw'_orth, hw'_dist⟩ := affine_density_bound U' hc'0 hc'1 hU'_d x₀'
  let w : Fin N → ℝ := fun i => τ₀ * (v i : ℝ) + if hi : i ∉ S then w' (eOut.symm ⟨i, hi⟩) else 0
  refine ⟨w, ?_, ?_⟩
  · intro u huU
    have hv0 : ∑ i : Fin N, (u i : ℝ) * (v i : ℝ) = 0 := by exact_mod_cast hU_orth u huU
    have hw0 : ∑ i : Fin N, (u i : ℝ) * (if hi : i ∉ S then w' (eOut.symm ⟨i, hi⟩) else 0) = 0 := by
      have h1 := hw'_orth (π u) ⟨u, huU, rfl⟩
      have h2 : (∑ i : Fin N, (u i : ℝ) * (if hi : i ∉ S then w' (eOut.symm ⟨i, hi⟩) else 0)) =
          ∑ j : Fin Nc, ((π u) j : ℝ) * w' j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i ∉ S)]
        have hS0 : (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i ∉ S),
            (u i : ℝ) * (if hi : i ∉ S then w' (eOut.symm ⟨i, hi⟩) else 0)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hni : ¬ i ∉ S := (Finset.mem_filter.mp hi).2
            simp [hni]
        rw [hS0, add_zero]
        refine Finset.sum_bij (fun i hi => eOut.symm ⟨i, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have := congrArg (fun x => (eOut x).1) h
            simpa using this)
          (fun j _ => ⟨(eOut j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eOut j).2⟩, by simp⟩)
          (fun i hi => by
            have hiS : i ∉ S := (Finset.mem_filter.mp hi).2
            simp [hiS, π])
      rw [h2]; exact h1
    calc ∑ i : Fin N, (u i : ℝ) * w i
        = τ₀ * (∑ i : Fin N, (u i : ℝ) * (v i : ℝ)) +
          ∑ i : Fin N, (u i : ℝ) * (if hi : i ∉ S then w' (eOut.symm ⟨i, hi⟩) else 0) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by dsimp [w]; ring
      _ = 0 := by rw [hv0, hw0, mul_zero, add_zero]
  · intro i
    by_cases hiS : i ∈ S
    · have hni : ¬ i ∉ S := not_not.mpr hiS
      simp only [w, hni, ↓reduceDIte, add_zero]
      exact hcore_dist i hiS
    · simp only [w, hiS]
      have h1 := hw'_dist (eOut.symm ⟨i, hiS⟩)
      have hx0 : x₀' (eOut.symm ⟨i, hiS⟩) = τ₀ * (v i : ℝ) := by simp [x₀']
      rw [hx0] at h1
      exact le_trans hc'_lb h1

/-- Helper: rational linear independence implies real linear independence after casting `ℚ → ℝ`. -/
private theorem linearIndependent_real_of_rat_fun {k N : ℕ}
    {f : Fin k → Fin N → ℚ} (hf : LinearIndependent ℚ f) :
    LinearIndependent ℝ (fun a i => (f a i : ℝ)) := by
  let GQ : Matrix (Fin k) (Fin k) ℚ := fun a b => ∑ i : Fin N, f a i * f b i
  have hGQ_inj : Function.Injective GQ.mulVec := by
    intro c₁ c₂ heq
    have hdiff : GQ.mulVec (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    let d : Fin k → ℚ := c₁ - c₂
    have hquad : ∑ i : Fin N, (∑ a : Fin k, d a * f a i) ^ 2 = 0 := by
      have h1 : ∑ a : Fin k, d a * (GQ.mulVec d) a = 0 := by simp [d, hdiff]
      have h2 : ∑ a : Fin k, d a * (GQ.mulVec d) a =
          ∑ i : Fin N, (∑ a : Fin k, d a * f a i) ^ 2 := by
        simp only [Matrix.mulVec, dotProduct, GQ]
        calc ∑ a : Fin k, d a * ∑ b : Fin k, (∑ i : Fin N, f a i * f b i) * d b
            = ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin N, (d a * f a i) * (d b * f b i) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ a : Fin k, ∑ i : Fin N, ∑ b : Fin k, (d a * f a i) * (d b * f b i) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : Fin N, ∑ a : Fin k, ∑ b : Fin k, (d a * f a i) * (d b * f b i) :=
                Finset.sum_comm
          _ = ∑ i : Fin N, (∑ a : Fin k, d a * f a i) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
      linarith
    have hzero : ∀ i : Fin N, ∑ a : Fin k, d a * f a i = 0 := fun i => by
      have hsq : (∑ a : Fin k, d a * f a i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hquad i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq
    have hd_zero : d = 0 := by
      funext a
      exact Fintype.linearIndependent_iff.mp hf d (by
        funext i; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hzero i) a
    exact sub_eq_zero.mp hd_zero
  have hGQ_det : GQ.det ≠ 0 := by
    have hu := (Matrix.isUnit_iff_isUnit_det GQ).mp (Matrix.mulVec_injective_iff_isUnit.mp hGQ_inj)
    exact hu.ne_zero
  let GR : Matrix (Fin k) (Fin k) ℝ := GQ.map (Rat.cast : ℚ → ℝ)
  have hGR_det : GR.det ≠ 0 := by
    have hdet : GR.det = (GQ.det : ℝ) := ((Rat.castHom ℝ).map_det GQ).symm
    rw [hdet]; exact Rat.cast_ne_zero.mpr hGQ_det
  have hGR_inj : Function.Injective GR.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det GR).mpr (isUnit_iff_ne_zero.mpr hGR_det))
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have hGRc : GR.mulVec c = 0 := by
    funext b
    change ∑ a' : Fin k, ((∑ i : Fin N, f b i * f a' i : ℚ) : ℝ) * c a' = 0
    simp only [Rat.cast_sum, Rat.cast_mul]
    calc ∑ a' : Fin k, (∑ i : Fin N, (f b i : ℝ) * (f a' i : ℝ)) * c a'
        = ∑ i : Fin N, (f b i : ℝ) * (∑ a' : Fin k, c a' * (f a' i : ℝ)) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a' _ => by ring
      _ = 0 := Finset.sum_eq_zero fun i _ => by
            have hi := congrFun hc i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
            rw [hi, mul_zero]
  have hc0 : c = 0 := hGR_inj (by rw [hGRc, Matrix.mulVec_zero])
  rw [hc0]; rfl

set_option maxHeartbeats 600000 in

/-- **Unified Support-Prefix & Equal-Margin Center Flag Bound (`weighted_flag_bound_of_dual_sublattice_custom`):**
Extends `weighted_flag_bound_of_dual_sublattice` to accept any rational/real increment sequence
`d_cert : Fin (n - 1 - r) → ℝ` (`0 < d_cert j`, `(4/3) d_cert j ≤ d_cert (j+1)`) whose prefix sums
are dominated at each step `r0` by either:
1. the standard prefix bound `flagB n (r0 + 1)`, OR
2. the support-boosted prefix bound `flagB n (r0 + 2)` when `3 ≤ r` and `n + 1 ≤ r0 + a_supp`, OR
3. the equal-margin center bound `4 * h_extra ^ 2` at the final step `r0 + 1 = n - 1 - r` when
   an equal-margin center point `θ ∈ ker H_ℝ` exists with margin `h_extra > 0`. -/
theorem weighted_flag_bound_of_dual_sublattice_custom {n r : ℕ} (hn : 3 ≤ n)
    (hr1 : 1 ≤ r) (hr_lt : r < n - 1)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2)
    {h : Fin r → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun a i => (h a i : ℝ)))
    (hh_orth : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (a_supp : ℕ)
    (ha_supp : a_supp ≤ (suppSub (Submodule.span ℚ (Set.range fun a i => (h a i : ℚ)))).card)
    (h_extra : ℝ)
    (hcenter : 0 < h_extra → ∃ θ : Fin n → ℝ,
      (∀ a : Fin r, ∑ i : Fin n, (h a i : ℝ) * θ i = 0) ∧
      (∀ i : Fin n, (1 : ℝ) / ((n : ℝ) + 1) + h_extra ≤ distToInt (θ i)))
    (d_cert : Fin (n - 1 - r) → ℝ)
    (hd_pos : ∀ j : Fin (n - 1 - r), 0 < d_cert j)
    (hd_ratio : ∀ j : Fin (n - 1 - r), ∀ hj : j.1 + 1 < n - 1 - r,
      (4 : ℝ) / 3 * d_cert j ≤ d_cert ⟨j.1 + 1, hj⟩)
    (hpref_dom : ∀ r0 : Fin (n - 1 - r),
      prefSum d_cert r0.1 ≤ (flagB n (r0.1 + 1) : ℝ) ∨
      (3 ≤ r ∧ n + 1 ≤ r0.1 + a_supp ∧ prefSum d_cert r0.1 ≤ (flagB n (r0.1 + 2) : ℝ)) ∨
      (r0.1 + 1 = n - 1 - r ∧ 0 < h_extra ∧ prefSum d_cert r0.1 ≤ 4 * h_extra ^ 2)) :
    (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (∏ j : Fin (n - 1 - r), d_cert j) <
      (((Matrix.of fun a i => (h a i : ℝ)) * Matrix.diagonal q) *
        (Matrix.of fun a i => (h a i : ℝ))ᵀ).det := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd_ge2 : 2 ≤ d := by omega
  let m : ℕ := d - r
  have hm1 : 1 ≤ m := by omega
  have hmr : m + r = d := by omega
  have hm_eq : d + 1 - 1 - r = m := by omega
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
  -- Step 2: Unimodular `U` annihilating `A = H * W_{·, 1..d}` on `0..m-1`, KZ-reduced on `0..m-1`!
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
  -- Step 3: Lift `T` to unimodular `Zmat = W * diag(1, T)` and prove `hdet_id`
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
  have hZcol_li : LinearIndependent ℝ Zcol := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    apply Fintype.linearIndependent_iff.mp hZcolS_li c _ j
    funext i
    have hi := congrFun hc i
    simp only [ZcolS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    calc ∑ l : Fin (d + 1), c l * (s i * Zcol l i)
        = s i * ∑ l : Fin (d + 1), c l * Zcol l i := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hi, mul_zero]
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
  -- Orthogonality of `h a` to `Zmat · (j + 1)` for `j < m`!
  have hAT_left : ∀ (a : Fin r) (j : Fin m), (A * T) a ⟨j.1, by omega⟩ = 0 := by
    intro a j
    dsimp only [T]
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hKblock_left k j]
    split_ifs with hk
    · rw [hU_zero a ⟨k.1, hk⟩, zero_mul]
    · rw [mul_zero]
  have hh_orth_Z : ∀ (a : Fin r) (l : Fin (m + 1)), ∑ i : Fin (d + 1), h a i * Zmat i ⟨l.1, by omega⟩ = 0 := by
    intro a l
    by_cases hl0 : l.1 = 0
    · have hle : (⟨l.1, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext hl0
      rw [hle]
      have hZ0 : ∀ i : Fin (d + 1), Zmat i 0 = (v i : ℤ) := fun i => by
        have h1 := congrFun hZcol0 i
        dsimp only [Zcol, vR] at h1
        exact_mod_cast h1
      simp_rw [hZ0]; exact hh_orth a
    · let j : Fin m := ⟨l.1 - 1, by omega⟩
      have hle : (⟨l.1, by omega⟩ : Fin (d + 1)) = Fin.succ ⟨j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hle]
      have hZ : ∑ i : Fin (d + 1), h a i * Zmat i (Fin.succ ⟨j.1, by omega⟩) = (A * T) a ⟨j.1, by omega⟩ := by
        simp_rw [hZmat_succ ⟨j.1, by omega⟩, Finset.mul_sum]
        rw [Finset.sum_comm, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [A]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hZ, hAT_left a j]
  -- Step 4: Unified prefix lower-bound helper `hpref_of_pt`!
  let tsub : Fin m → ℝ := fun j => t ⟨j.1, by omega⟩
  have htsub_pos : ∀ j : Fin m, 0 < tsub j := fun j => ht_pos ⟨j.1, by omega⟩
  have htsub_ratio : ∀ j : Fin m, ∀ hj : j.1 + 1 < m, (3 : ℝ) / 4 * tsub j ≤ tsub ⟨j.1 + 1, hj⟩ := by
    intro j hj
    dsimp only [tsub, t]
    rw [hgs_eq_sub j, hgs_eq_sub ⟨j.1 + 1, hj⟩]
    exact hK_kz j hj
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
  have hpref_of_pt : ∀ (r0 : Fin m) (γ : ℝ),
      (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) < γ →
      (∃ w_pt : Fin (d + 1) → ℝ,
        w_pt ∈ Submodule.span ℝ (Set.range fun l : Fin (r0.1 + 2) => Zcol ⟨l.1, by omega⟩) ∧
        ∀ i : Fin (d + 1), γ ≤ distToInt (w_pt i)) →
      4 * (γ - (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1)) ^ 2 < prefSum tsub r0.1 := by
    intro r0 γ hγ_gt ⟨w_pt, hw_mem, hw_dist⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
    obtain ⟨a, ha_eq⟩ := hw_mem
    have hw_coord : ∀ i : Fin (d + 1),
        w_pt i = a 0 * vR i + ∑ l : Fin (r0.1 + 1), a l.succ * Zcol ⟨l.1 + 1, by omega⟩ i := by
      intro i
      rw [← ha_eq]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_succ]
      have h0 : Zcol ⟨(0 : Fin (r0.1 + 2)).1, by omega⟩ i = vR i := congrFun hZcol0 i
      rw [h0]; rfl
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
    let τ₀ : ℝ := a 0 + ∑ l : Fin (r0.1 + 1), (a l.succ - (kZ l : ℝ)) * α ⟨l.1, by omega⟩
    let τ : ℝ := τ₀ - cshift
    let mZ : Fin (d + 1) → ℤ := fun i => ∑ l : Fin (r0.1 + 1), kZ l * Zmat i ⟨l.1 + 1, by omega⟩
    have hsplit_w : ∀ i : Fin (d + 1),
        w_pt i = (mZ i : ℝ) + ((v i : ℝ) * τ + (evec i + cshift * vR i)) := fun i => by
      rw [hw_coord i]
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
    have hdist_w : γ ≤ distToInt (w_pt i₀) := hw_dist i₀
    rw [hsplit_w i₀, distToInt_intCast_add] at hdist_w
    have htri : distToInt ((v i₀ : ℝ) * τ + (evec i₀ + cshift * vR i₀)) ≤
        distToInt ((v i₀ : ℝ) * τ) + |evec i₀ + cshift * vR i₀| :=
      le_trans (distToInt_add_le _ _) (add_le_add le_rfl (distToInt_le_abs _))
    have hgap_sub : γ - (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) < |evec i₀ + cshift * vR i₀| := by linarith
    have hsq_lt : (γ - (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1)) ^ 2 < (evec i₀ + cshift * vR i₀) ^ 2 := by
      have h1 := sq_lt_sq' (by linarith [abs_nonneg (evec i₀ + cshift * vR i₀)]) hgap_sub
      rwa [sq_abs] at h1
    have hle_shift : (evec i₀ + cshift * vR i₀) ^ 2 ≤ normSq evecS := by
      have h1 := hcshift i₀
      rw [hevec_wsq] at h1
      have h2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (normSq evecS), abs_nonneg (evec i₀ + cshift * vR i₀)]) h1
      rw [sq_abs, Real.sq_sqrt (normSq_nonneg evecS)] at h2
      exact h2
    linarith
  -- Verify strict prefix dominance `prefSum d_cert' r0 < prefSum tsub r0` across all 3 branches!
  let d_cert' : Fin m → ℝ := fun j => d_cert ⟨j.1, by omega⟩
  have hd'_pref_eq : ∀ r0 : Fin m, prefSum d_cert' r0.1 = prefSum d_cert r0.1 := fun r0 => by
    unfold prefSum
    refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  have hpref_sub : ∀ r0 : Fin m, prefSum d_cert' r0.1 < prefSum tsub r0.1 := by
    intro r0
    rw [hd'_pref_eq r0]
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
    have hZcol_sub_li : LinearIndependent ℝ (fun l : Fin qdim => Zcol ⟨l.1, by omega⟩) := by
      let emb : Fin qdim ↪ Fin (d + 1) := ⟨fun l => ⟨l.1, by omega⟩, fun a b h =>
        Fin.ext (by simpa using congrArg Fin.val h)⟩
      exact hZcol_li.comp emb emb.injective
    rcases hpref_dom ⟨r0.1, by omega⟩ with hdom1 | ⟨hr3, ha_big, hdom2⟩ | ⟨hr0_last, hhex_pos, hdom3⟩
    · -- Branch 1: standard Giri–Kravitz prefix bound `flagB (d + 1) (r0.1 + 1)`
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
      let w_pt : Fin (d + 1) → ℝ := fun i => ∑ j : Fin k, c j * (yQ j i : ℝ)
      have hw_span : w_pt ∈ Submodule.span ℝ (Set.range fun l : Fin qdim => Zcol ⟨l.1, by omega⟩) := by
        have hrep : ∀ j : Fin k, ∃ coeff : Fin qdim → ℚ, yQ j = ∑ l : Fin qdim, coeff l • colQ l := fun j => by
          have hj := hyQ_mem j
          rw [Submodule.mem_span_range_iff_exists_fun] at hj
          obtain ⟨coeff, hcoeff⟩ := hj
          exact ⟨coeff, hcoeff.symm⟩
        let coeffQ : Fin k → Fin qdim → ℚ := fun j => Classical.choose (hrep j)
        have hcoeffQ : ∀ j : Fin k, yQ j = ∑ l : Fin qdim, coeffQ j l • colQ l :=
          fun j => Classical.choose_spec (hrep j)
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨fun l => ∑ j : Fin k, c j * (coeffQ j l : ℝ), ?_⟩
        funext i
        simp only [w_pt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hterm : ∀ j : Fin k, c j * (yQ j i : ℝ) =
            ∑ l : Fin qdim, (c j * (coeffQ j l : ℝ)) * Zcol ⟨l.1, by omega⟩ i := fun j => by
          rw [hcoeffQ j]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
            colQ, Rat.cast_intCast, Zcol, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        simp_rw [hterm]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
      have hγ_gt : (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) < (1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) := by
        refine one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (by dsimp [qdim]; omega)) ?_
        have : (d + 1) + 2 - qdim < d + 2 := by dsimp [qdim]; omega
        have hR : (((d + 1) + 2 - qdim : ℕ) : ℝ) < ((d + 2 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hR ⊢; linarith
      have hlt := hpref_of_pt r0 ((1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ)) hγ_gt ⟨w_pt, hw_span, hyQ_dist⟩
      have hflagB_eq : (flagB (d + 1) (r0.1 + 1) : ℝ) =
          4 * ((1 : ℝ) / (((d + 1) + 2 - qdim : ℕ) : ℝ) - (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
        have hsub : (((d + 1) + 2 - qdim : ℕ) : ℝ) = ((d : ℝ) + 1 + 1) - ((r0.1 : ℝ) + 1) := by
          have hnat : (d + 1) + 2 - qdim = (d + 2) - (r0.1 + 1) := by dsimp [qdim]; omega
          rw [hnat, Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsub]; unfold flagB; push_cast
        have h1 : ((d : ℝ) + 1 + 1) ≠ 0 := by positivity
        have h2 : ((d : ℝ) + 1 + 1) - ((r0.1 : ℝ) + 1) ≠ 0 := by
          have : (r0.1 : ℝ) + 1 < (d : ℝ) + 2 := by exact_mod_cast (show r0.1 + 1 < d + 2 by omega)
          linarith
        field_simp [h1, h2]; ring
      linarith
    · -- Branch 2: Support-boosted prefix bound `flagB (d + 1) (r0.1 + 2)` via `support_clearance`!
      let r' : ℕ := d + 1 - qdim
      have hr'_ge3 : 3 ≤ r' := by dsimp [r', qdim]; omega
      let Mcol : Matrix (Fin qdim) (Fin (d + 1)) ℚ := fun l i => colQ l i
      let U_r0 : Submodule ℚ (Fin (d + 1) → ℚ) := LinearMap.ker Mcol.mulVecLin
      have hU_r0_mem : ∀ u : Fin (d + 1) → ℚ, u ∈ U_r0 ↔ ∀ l : Fin qdim, ∑ i : Fin (d + 1), colQ l i * u i = 0 := by
        intro u; simp only [U_r0, LinearMap.mem_ker, funext_iff]; rfl
      have hU_r0_dim : Module.finrank ℚ U_r0 = r' := by
        have hrank_M : Mcol.rank = qdim := by
          rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col]
          have hcol : Mcolᵀ.col = colQ := rfl
          rw [hcol, finrank_span_eq_card hcolQ_li, Fintype.card_fin]
        have hrn := LinearMap.finrank_range_add_finrank_ker Mcol.mulVecLin
        rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin, hrank_M] at hrn
        dsimp [U_r0, r']; omega
      have hU_r0_orth : ∀ u ∈ U_r0, ∑ i : Fin (d + 1), (u i : ℚ) * (v i : ℚ) = 0 := by
        intro u hu
        have h0 := (hU_r0_mem u).mp hu 0
        have hcol0 : ∀ i : Fin (d + 1), colQ 0 i = (v i : ℚ) := fun i => by
          have hZ0 := congrFun hZcol0 i
          dsimp only [Zcol, vR] at hZ0
          have hZ0Z : Zmat i 0 = (v i : ℤ) := by exact_mod_cast hZ0
          dsimp only [colQ]; change (Zmat i 0 : ℚ) = (v i : ℚ); rw [hZ0Z]; simp
        simp_rw [hcol0, mul_comm (v _ : ℚ)] at h0; exact h0
      have hh_sub_U : Submodule.span ℚ (Set.range fun a i => (h a i : ℚ)) ≤ U_r0 := by
        rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        change (fun i => (h a i : ℚ)) ∈ U_r0
        rw [hU_r0_mem]
        intro l
        have hz := hh_orth_Z a ⟨l.1, by dsimp [qdim] at l; omega⟩
        have hzQ : ∑ i : Fin (d + 1), (h a i : ℚ) * (Zmat i ⟨l.1, by omega⟩ : ℚ) = 0 := by exact_mod_cast hz
        simpa only [colQ, mul_comm] using hzQ
      have hsupp_U : r' + 3 ≤ (suppSub U_r0).card := by
        have hsub : suppSub (Submodule.span ℚ (Set.range fun a i => (h a i : ℚ))) ⊆ suppSub U_r0 := by
          intro i hi
          obtain ⟨u, hu, hui⟩ := (Finset.mem_filter.mp hi).2
          exact mem_suppSub_of_ne_zero (hh_sub_U hu) hui
        have hle := Finset.card_le_card hsub
        dsimp [r', qdim] at *; omega
      have hprev_r' : ∀ k ≤ r', LonelyRunnerPosInt k ((1 : ℝ) / (k + 1)) := fun k hk =>
        hprev k (by dsimp [r', qdim] at hk; omega)
      obtain ⟨w_pt, hw_orth, hw_dist⟩ :=
        support_clearance hr'_ge3 v hv_pos U_r0 hU_r0_dim hU_r0_orth hprev_r' hsupp_U
      -- Double-perp: `w_pt ∈ span_ℝ (Zcol 0..qdim-1)`!
      have hw_span : w_pt ∈ Submodule.span ℝ (Set.range fun l : Fin qdim => Zcol ⟨l.1, by omega⟩) := by
        let bU := Module.finBasis ℚ U_r0
        let bU_R : Fin (Module.finrank ℚ U_r0) → Fin (d + 1) → ℝ := fun k i => ((bU k).1 i : ℝ)
        have hbU_li : LinearIndependent ℝ bU_R :=
          linearIndependent_real_of_rat_fun (bU.linearIndependent.map' U_r0.subtype (Submodule.ker_subtype U_r0))
        let MU : Matrix (Fin (Module.finrank ℚ U_r0)) (Fin (d + 1)) ℝ := fun k i => bU_R k i
        have hMU_rank : MU.rank = r' := by
          rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col]
          have hcol : MUᵀ.col = bU_R := rfl
          rw [hcol, finrank_span_eq_card hbU_li, Fintype.card_fin, hU_r0_dim]
        have hVR_le_ker : Submodule.span ℝ (Set.range fun l : Fin qdim => Zcol ⟨l.1, by omega⟩) ≤
            LinearMap.ker MU.mulVecLin := by
          rw [Submodule.span_le]
          rintro _ ⟨l, rfl⟩
          change Zcol ⟨l.1, by omega⟩ ∈ LinearMap.ker MU.mulVecLin
          rw [LinearMap.mem_ker]; funext k
          have h0 := (hU_r0_mem (bU k).1).mp (bU k).2 l
          have h0R : ∑ i : Fin (d + 1), ((bU k).1 i : ℝ) * (Zmat i ⟨l.1, by omega⟩ : ℝ) = 0 := by
            have h1 : ∑ i : Fin (d + 1), (bU k).1 i * colQ l i = 0 := by simpa only [mul_comm] using h0
            have h2 : ((∑ i : Fin (d + 1), (bU k).1 i * colQ l i : ℚ) : ℝ) = 0 := by exact_mod_cast h1
            simpa [colQ, Rat.cast_sum, Rat.cast_mul] using h2
          exact h0R
        have hker_dim : Module.finrank ℝ (LinearMap.ker MU.mulVecLin) = qdim := by
          have hrn := LinearMap.finrank_range_add_finrank_ker MU.mulVecLin
          rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin, hMU_rank] at hrn
          dsimp [r'] at hrn; omega
        have hVR_eq : Submodule.span ℝ (Set.range fun l : Fin qdim => Zcol ⟨l.1, by omega⟩) =
            LinearMap.ker MU.mulVecLin :=
          Submodule.eq_of_le_of_finrank_eq hVR_le_ker
            (by rw [finrank_span_eq_card hZcol_sub_li, Fintype.card_fin, hker_dim])
        rw [hVR_eq, LinearMap.mem_ker]; funext k
        exact hw_orth (bU k).1 (bU k).2
      have hγ_gt : (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) < (1 : ℝ) / ((r' : ℝ) + 1) := by
        refine one_div_lt_one_div_of_lt (by positivity) ?_
        have : r' + 1 < d + 2 := by dsimp [r', qdim]; omega
        have hR : ((r' + 1 : ℕ) : ℝ) < ((d + 2 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hR ⊢; linarith
      have hlt := hpref_of_pt r0 ((1 : ℝ) / ((r' : ℝ) + 1)) hγ_gt ⟨w_pt, hw_span, hw_dist⟩
      have hflagB_eq : (flagB (d + 1) (r0.1 + 2) : ℝ) =
          4 * ((1 : ℝ) / ((r' : ℝ) + 1) - (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
        have hr'1 : (r' : ℝ) + 1 = ((d : ℝ) + 1 + 1) - ((r0.1 : ℝ) + 2) := by
          dsimp [r', qdim]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hr'1]; unfold flagB; push_cast
        have h1 : ((d : ℝ) + 1 + 1) ≠ 0 := by positivity
        have h2 : ((d : ℝ) + 1 + 1) - ((r0.1 : ℝ) + 2) ≠ 0 := by
          have : (r0.1 : ℝ) + 2 < (d : ℝ) + 2 := by exact_mod_cast (show r0.1 + 2 < d + 2 by omega)
          linarith
        field_simp [h1, h2]; ring
      linarith
    · -- Branch 3: Equal-margin center point `θ ∈ ker H_ℝ` on `r0.1 + 1 = m`!
      obtain ⟨θ, hθ_orth, hθ_dist⟩ := hcenter hhex_pos
      have hqdim_eq : qdim = d + 1 - r := by dsimp [qdim] at hr0_last ⊢; omega
      let Hmat : Matrix (Fin r) (Fin (d + 1)) ℝ := fun a i => (h a i : ℝ)
      have hH_rank : Hmat.rank = r := by
        rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col]
        have hcol : Hmatᵀ.col = fun a i => (h a i : ℝ) := rfl
        rw [hcol, finrank_span_eq_card hh_li, Fintype.card_fin]
      have hVR_le_ker : Submodule.span ℝ (Set.range fun l : Fin qdim => Zcol ⟨l.1, by omega⟩) ≤
          LinearMap.ker Hmat.mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        change Zcol ⟨l.1, by omega⟩ ∈ LinearMap.ker Hmat.mulVecLin
        rw [LinearMap.mem_ker]; funext a
        have hz := hh_orth_Z a ⟨l.1, by dsimp [qdim] at l; omega⟩
        have hzR : ∑ i : Fin (d + 1), (h a i : ℝ) * (Zmat i ⟨l.1, by omega⟩ : ℝ) = 0 := by exact_mod_cast hz
        exact hzR
      have hker_dim : Module.finrank ℝ (LinearMap.ker Hmat.mulVecLin) = qdim := by
        have hrn := LinearMap.finrank_range_add_finrank_ker Hmat.mulVecLin
        rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin, hH_rank] at hrn
        omega
      have hVR_eq : Submodule.span ℝ (Set.range fun l : Fin qdim => Zcol ⟨l.1, by omega⟩) =
          LinearMap.ker Hmat.mulVecLin :=
        Submodule.eq_of_le_of_finrank_eq hVR_le_ker
          (by rw [finrank_span_eq_card hZcol_sub_li, Fintype.card_fin, hker_dim])
      have hθ_span : θ ∈ Submodule.span ℝ (Set.range fun l : Fin qdim => Zcol ⟨l.1, by omega⟩) := by
        rw [hVR_eq, LinearMap.mem_ker]; funext a; exact hθ_orth a
      have hlt := hpref_of_pt r0 ((1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) + h_extra) (by linarith) ⟨θ, hθ_span, hθ_dist⟩
      have hsub : ((1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1) + h_extra - (1 : ℝ) / (((d + 1 : ℕ) : ℝ) + 1)) = h_extra := by ring
      rw [hsub] at hlt
      linarith
  -- Apply `prod_gt_of_strict_prefix_and_ratio` to `d_cert'` and `tsub`!
  have hprod_sub_gt : (∏ j : Fin (d + 1 - 1 - r), d_cert j) < ∏ j : Fin m, tsub j := by
    have hprod_eq : (∏ j : Fin (d + 1 - 1 - r), d_cert j) = ∏ j : Fin m, d_cert' j :=
      Finset.prod_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hprod_eq]
    exact prod_gt_of_strict_prefix_and_ratio hm1
      (fun j => hd_pos ⟨j.1, by omega⟩)
      (fun j hj => hd_ratio ⟨j.1, by omega⟩ (by dsimp; omega))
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
    have hR : ((∑ i : Fin (d + 1), h a i * (v i : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_orth a
    simpa [Int.cast_sum, Int.cast_mul] using hR
  have hu_dot_b : ∀ (a : Fin r) (j : Fin d), dotVec (u a) (b j) = ((A * T) a j : ℝ) := by
    intro a j
    obtain ⟨αj, hαj⟩ := hZ_decomp j
    have hb_eq : b j = ZcolS j.succ - αj • vS := by rw [← hZcolS0]; exact eq_sub_of_add_eq hαj.symm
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
      simp_rw [hZmat_succ j, Finset.mul_sum]; rw [Finset.sum_comm, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [A]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ((∑ i : Fin (d + 1), h a i * Zmat i j.succ : ℤ) : ℝ) = ((A * T) a j : ℝ) := congrArg Int.cast hZ
    simpa [Int.cast_sum, Int.cast_mul] using hR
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
        rw [dotVec_smul_right, ih l.1 hlt' (lt_trans hlt' hk), mul_zero]
      · exact dotVec_zero_right _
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
      | succ j => simp only [g, Fin.cons_zero, Fin.cons_succ]; rw [dotVec_comm]; exact hgs_vS j
    | succ i =>
      cases q' using Fin.cases with
      | zero => simp only [g, Fin.cons_zero, Fin.cons_succ]; exact hgs_vS i
      | succ j => simp only [g, Fin.cons_succ]; exact gramSchmidt_orthog hb_li (fun h => hpq (congrArg Fin.succ h))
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
  have hg_span : Submodule.span ℝ (Set.range g) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hg_li, Module.finrank_fin_fun, Fintype.card_fin])
  have hu_expand : ∀ a : Fin r,
      u a = ∑ l : Fin r, (dotVec (u a) (gramSchmidt b ⟨m + l.1, by omega⟩) / t ⟨m + l.1, by omega⟩) •
        gramSchmidt b ⟨m + l.1, by omega⟩ := by
    intro a
    have hu_mem : u a ∈ Submodule.span ℝ (Set.range g) := hg_span ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hu_mem
    obtain ⟨f, hf⟩ := hu_mem
    have hu_eq : u a = ∑ p : Fin (d + 1), f p • g p := hf.symm
    have hf_val : ∀ p : Fin (d + 1), f p = dotVec (u a) (g p) / normSq (g p) := fun p => by
      have hdot : dotVec (u a) (g p) = f p * normSq (g p) := by
        rw [hu_eq, dotVec_sum_left, Finset.sum_eq_single p]
        · rw [dotVec_smul_left]; rfl
        · intro q' _ hqp; rw [dotVec_smul_left, hg_orth q' p hqp, mul_zero]
        · intro hp; exact (hp (Finset.mem_univ p)).elim
      exact (eq_div_iff (ne_of_gt (hg_pos p))).mpr hdot.symm
    have hf0 : f 0 = 0 := by rw [hf_val 0]; simp only [g, Fin.cons_zero]; rw [hu_orth_vS a, zero_div]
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
          have h1 := (Finset.mem_filter.mp ha1).2; have h2 := (Finset.mem_filter.mp ha2).2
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
  let C : Matrix (Fin r) (Fin r) ℝ := fun a l => dotVec (u a) (gramSchmidt b ⟨m + l.1, by omega⟩)
  let B : Matrix (Fin r) (Fin r) ℤ := fun a l => (A * T) a ⟨m + l.1, by omega⟩
  let L : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun l1 l2 =>
      if l1 < l2 then gsCoeff b ⟨m + l2.1, by omega⟩ ⟨m + l1.1, by omega⟩
      else if l1 = l2 then 1 else 0
  have hL_ut : L.BlockTriangular id := by
    intro l1 l2 hgt; simp only [id_eq] at hgt; simp [L, not_lt_of_gt hgt, ne_of_gt hgt]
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
          have h1 := (Finset.mem_filter.mp ha1).2.1; have h2 := (Finset.mem_filter.mp ha2).2.1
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
  have hBmap_det : (B.map (Int.cast : ℤ → ℝ)).det = (B.det : ℝ) := ((Int.castRingHom ℝ).map_det B).symm
  have hB_det_ne : B.det ≠ 0 := by
    intro hB0
    have hBR0 : (B.map (Int.cast : ℤ → ℝ)).det = 0 := by rw [hBmap_det, hB0, Int.cast_zero]
    have hC0 : C.det = 0 := by rw [hB_eq_CL, Matrix.det_mul, hL_det, mul_one] at hBR0; exact hBR0
    have hCT0 : Cᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hC0
    have hnotinj : ¬ Function.Injective Cᵀ.mulVec := by
      intro hinj
      have hu := Matrix.isUnit_iff_isUnit_det Cᵀ |>.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
      rw [hCT0] at hu; exact not_isUnit_zero hu
    unfold Function.Injective at hnotinj; push Not at hnotinj
    obtain ⟨x, y, hxy, hne_xy⟩ := hnotinj
    let c : Fin r → ℝ := x - y
    have hc_ne : c ≠ 0 := sub_ne_zero.mpr hne_xy
    have hcC : Cᵀ.mulVec c = 0 := by dsimp only [c]; rw [Matrix.mulVec_sub, hxy, sub_self]
    have ha0_ex : ∃ a0 : Fin r, c a0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hc_ne (funext hall)
    obtain ⟨a0, ha0⟩ := ha0_ex
    have hcu : ∑ a : Fin r, c a • u a = 0 := by
      have h1 : ∑ a : Fin r, c a • u a =
          ∑ l : Fin r, ((∑ a : Fin r, c a * C a l) / t ⟨m + l.1, by omega⟩) •
            gramSchmidt b ⟨m + l.1, by omega⟩ := by
        calc ∑ a : Fin r, c a • u a
            = ∑ a : Fin r, c a • ∑ l : Fin r, (C a l / t ⟨m + l.1, by omega⟩) •
                gramSchmidt b ⟨m + l.1, by omega⟩ := Finset.sum_congr rfl fun a _ => by rw [hu_expand a]
          _ = ∑ a : Fin r, ∑ l : Fin r, (c a * (C a l / t ⟨m + l.1, by omega⟩)) •
                gramSchmidt b ⟨m + l.1, by omega⟩ := by
              refine Finset.sum_congr rfl fun a _ => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [smul_smul]
          _ = ∑ l : Fin r, ∑ a : Fin r, (c a * (C a l / t ⟨m + l.1, by omega⟩)) •
                gramSchmidt b ⟨m + l.1, by omega⟩ := Finset.sum_comm
          _ = ∑ l : Fin r, ((∑ a : Fin r, c a * C a l) / t ⟨m + l.1, by omega⟩) •
                gramSchmidt b ⟨m + l.1, by omega⟩ := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.sum_smul]; congr 1
              rw [div_eq_mul_inv, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => by rw [div_eq_mul_inv]; ring
      rw [h1]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hcl : ∑ a : Fin r, c a * C a l = 0 := by
        have hl := congrFun hcC l
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hl
        exact (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans hl
      rw [hcl, zero_div, zero_smul]
    have hch : ∑ a : Fin r, c a • (fun i => (h a i : ℝ)) = 0 := by
      funext i
      have hi := congrFun hcu i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u] at hi ⊢
      have hfac : rQ i * (∑ a : Fin r, c a * (h a i : ℝ)) = 0 := by
        rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun a _ => by ring).trans hi
      exact (mul_eq_zero.mp hfac).resolve_left (ne_of_gt (hrQ_pos i))
    exact ha0 (Fintype.linearIndependent_iff.mp hh_li c hch a0)
  let HQHt : Matrix (Fin r) (Fin r) ℝ :=
    ((Matrix.of fun a i => (h a i : ℝ)) * Matrix.diagonal q) * (Matrix.of fun a i => (h a i : ℝ))ᵀ
  let Dinv : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun l : Fin r => (t ⟨m + l.1, by omega⟩)⁻¹)
  have hHQHt_eq : HQHt = C * Dinv * Cᵀ := by
    ext a b'
    have hLhs : HQHt a b' = dotVec (u a) (u b') := by
      dsimp only [HQHt, u, dotVec]; rw [Matrix.mul_apply]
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
    refine Finset.sum_congr rfl fun l1 _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hHQHt_det : HQHt.det * (∏ l : Fin r, t ⟨m + l.1, by omega⟩) = ((B.det : ℝ) ^ 2) := by
    have hCdet : C.det = (B.det : ℝ) := by
      have h1 := congrArg Matrix.det hB_eq_CL
      rw [Matrix.det_mul, hL_det, mul_one, hBmap_det] at h1; exact h1.symm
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
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin d => j.1 < m) t]
    congr 1
    · refine Finset.prod_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.prod_bij (fun j hj => ⟨j.1 - m, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun l _ => ⟨⟨m + l.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2; congr 1; exact Fin.ext (by dsimp; omega))
  have htail_pos : 0 < ∏ l : Fin r, t ⟨m + l.1, by omega⟩ :=
    Finset.prod_pos fun l _ => ht_pos ⟨m + l.1, by omega⟩
  have hQ_pos : 0 < (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) :=
    mul_pos (Finset.prod_pos fun i _ => hq_pos i) (by rw [← hvS_norm_eq]; exact hvS_norm_pos)
  have hstep1 : (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
      (∏ j : Fin (d + 1 - 1 - r), d_cert j) * (∏ l : Fin r, t ⟨m + l.1, by omega⟩) < 1 := by
    calc (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
          (∏ j : Fin (d + 1 - 1 - r), d_cert j) * (∏ l : Fin r, t ⟨m + l.1, by omega⟩)
        < (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
          (∏ j : Fin m, tsub j) * (∏ l : Fin r, t ⟨m + l.1, by omega⟩) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hprod_sub_gt hQ_pos) htail_pos
      _ = (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
          (∏ j : Fin d, t j) := by rw [hprod_split]; ring
      _ = 1 := hdet_id
  have hstep2 : (∏ i : Fin (d + 1), q i) * (∑ i : Fin (d + 1), (v i : ℝ) ^ 2 / q i) *
      (∏ j : Fin (d + 1 - 1 - r), d_cert j) * (∏ l : Fin r, t ⟨m + l.1, by omega⟩) <
      HQHt.det * (∏ l : Fin r, t ⟨m + l.1, by omega⟩) := by linarith [hHQHt_det, hB_sq_ge1]
  exact lt_of_mul_lt_mul_right hstep2 (le_of_lt htail_pos)

/-! #### Computable Rational PAV Certificate Checker (`pavSeq`, `checkPavSeq`, `pavKSub`) -/

/-- One pass merging adjacent blocks violating monotonicity in weighted PAV. -/
def pavMergeStep : List (ℚ × ℚ × List ℕ) → List (ℚ × ℚ × List ℕ) × Bool
  | [] => ([], false)
  | [x] => ([x], false)
  | (e1, w1, is1) :: (e2, w2, is2) :: rest =>
    if e1 * w2 > e2 * w1 then
      ((e1 + e2, w1 + w2, is1 ++ is2) :: rest, true)
    else
      let (rest', changed) := pavMergeStep ((e2, w2, is2) :: rest)
      ((e1, w1, is1) :: rest', changed)

/-- Iterated weighted PAV pooling with fuel. -/
def pavMergeLoop : ℕ → List (ℚ × ℚ × List ℕ) → List (ℚ × ℚ × List ℕ)
  | 0, bs => bs
  | fuel + 1, bs =>
    let (bs', changed) := pavMergeStep bs
    if changed then pavMergeLoop fuel bs' else bs'

/-- Computable PAV increment sequence `d_0, ..., d_{m-1}` (`m = n - 1 - r`) for support size `a`. -/
def pavSeq (n r a : ℕ) : List ℚ :=
  let m := n - 1 - r
  if a ≤ r + 2 ∨ m == 0 ∨ r < 3 then
    (List.range m).map (fun j => flagC n j)
  else
    let F : ℕ → ℚ := fun j =>
      if j == 0 then 0 else if j < n + 2 - a then flagB n j else flagB n (j + 1)
    let w : ℕ → ℚ := fun i => ((4 : ℚ) / 3) ^ i
    let init : List (ℚ × ℚ × List ℕ) :=
      (List.range m).map (fun i => (F (i + 1) - F i, w i, [i]))
    let merged := pavMergeLoop (m * m) init
    merged.flatMap (fun (se, sw, idxs) => idxs.map (fun idx => (se / sw) * w idx))

/-- Rational support-boosted flag product `∏ d_i = γ(n, r, a) * flagKSub n r`. -/
def pavKSub (n r a : ℕ) : ℚ := (pavSeq n r a).prod

/-- Pure-kernel Boolean verifier for a rational PAV increment list `d`. -/
def checkPavSeq (n r a : ℕ) (d : List ℚ) : Bool :=
  let m := n - 1 - r
  (d.length == m) &&
  d.all (fun x => decide (0 < x)) &&
  (List.range (m - 1)).all (fun i => decide ((4 : ℚ) / 3 * d.getD i 0 ≤ d.getD (i + 1) 0)) &&
  (List.range m).all (fun r0 =>
    let s := (d.take (r0 + 1)).sum
    decide (s ≤ flagB n (r0 + 1)) ||
    (decide (3 ≤ r) && decide (n + 1 ≤ r0 + a) && decide (s ≤ flagB n (r0 + 2))))

/-- Soundness of `checkPavSeq`: translates a `by decide` certificate into
`weighted_flag_bound_of_dual_sublattice_custom` with `∏ d = pavKSub n r a`. -/
theorem weighted_flag_bound_of_dual_sublattice_pav {n r a : ℕ} (hn : 3 ≤ n)
    (hr1 : 1 ≤ r) (hr_lt : r < n - 1)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {q : Fin n → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hpw : ∀ i j, i ≠ j →
      q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2)
    {h : Fin r → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_orth : ∀ k : Fin r, ∑ i : Fin n, h k i * (v i : ℤ) = 0)
    (ha_supp : a ≤ (suppSub (Submodule.span ℚ (Set.range fun k i => (h k i : ℚ)))).card)
    (hchk : checkPavSeq n r a (pavSeq n r a) = true) :
    (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * (pavKSub n r a : ℝ) <
      (((Matrix.of fun k i => (h k i : ℝ)) * Matrix.diagonal q) *
        (Matrix.of fun k i => (h k i : ℝ))ᵀ).det := by
  let d := pavSeq n r a
  let m := n - 1 - r
  unfold checkPavSeq at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨hlen, hpos⟩, hrat⟩, hpref⟩ := hchk
  let d_cert : Fin m → ℝ := fun j => (d.getD j.1 0 : ℝ)
  have hprod_eq : (∏ j : Fin m, d_cert j) = (pavKSub n r a : ℝ) := by
    dsimp only [pavKSub, d_cert]
    have hq : (∏ j : Fin m, d.getD j.1 0) = d.prod := by
      have haux : ∀ (l : List ℚ), (∏ j : Fin l.length, l.getD j.1 0) = l.prod := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.length_cons, Fin.prod_univ_succ, List.prod_cons]
          simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, ih]
      have h1 := haux d
      have hcast : ∀ (a1 a2 : ℕ) (heq : a1 = a2) (f1 : Fin a1 → ℚ) (f2 : Fin a2 → ℚ),
          (∀ j : Fin a1, f1 j = f2 ⟨j.1, by omega⟩) → (∏ j, f1 j) = ∏ j, f2 j := by
        intro a1 a2 heq; subst heq; intro f1 f2 hf; exact Finset.prod_congr rfl fun j _ => hf j
      rw [← h1]
      exact hcast m d.length hlen.symm _ _ (fun _ => rfl)
    rw [← hq, Rat.cast_prod]
  have hpref_eq : ∀ r0 : Fin m, prefSum d_cert r0.1 = ((d.take (r0.1 + 1)).sum : ℝ) := by
    intro r0
    have hq : (∑ j : Fin m, if j.1 ≤ r0.1 then d.getD j.1 0 else 0) = (d.take (r0.1 + 1)).sum := by
      have haux : ∀ (l : List ℚ) (k : ℕ),
          (∑ j : Fin l.length, if j.1 ≤ k then l.getD j.1 0 else 0) = (l.take (k + 1)).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro k
          rw [List.length_cons, Fin.sum_univ_succ, List.take_succ_cons, List.sum_cons]
          simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, List.getD_cons_zero, Fin.val_succ,
            List.getD_cons_succ]
          congr 1
          cases k with
          | zero => simp
          | succ k' =>
            have hstep : ∀ j : Fin xs.length, (j.1 + 1 ≤ k' + 1 ↔ j.1 ≤ k') := fun _ => by omega
            simp_rw [hstep]
            exact ih k'
      have h1 := haux d r0.1
      have hcast : ∀ (a1 a2 : ℕ) (heq : a1 = a2) (f1 : Fin a1 → ℚ) (f2 : Fin a2 → ℚ),
          (∀ j : Fin a1, f1 j = f2 ⟨j.1, by omega⟩) → (∑ j, f1 j) = ∑ j, f2 j := by
        intro a1 a2 heq; subst heq; intro f1 f2 hf; exact Finset.sum_congr rfl fun j _ => hf j
      rw [← h1]
      exact hcast m d.length hlen.symm _ _ (fun _ => rfl)
    unfold prefSum d_cert
    rw [← hq, Rat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [← hprod_eq]
  exact weighted_flag_bound_of_dual_sublattice_custom hn hr1 hr_lt hprev hv_pos hprim hce
    hq_pos hpw hh_li hh_orth a ha_supp 0 (fun h0 => absurd h0 (lt_irrefl 0)) d_cert
    (fun j => by
      have hmem : d.getD j.1 0 ∈ d := by
        have hlt : j.1 < d.length := by rw [hlen]; exact j.2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      exact Rat.cast_pos.mpr (hpos _ hmem))
    (fun j hj => by
      have h1 := hrat j.1 (by omega)
      have hR := Rat.cast_le (K := ℝ).mpr h1
      simpa [d_cert, Rat.cast_mul, Rat.cast_div] using hR)
    (fun r0 => by
      rw [hpref_eq r0]
      rcases hpref r0.1 r0.2 with h1 | ⟨⟨h2a, h2b⟩, h2c⟩
      · exact Or.inl (Rat.cast_le.mpr h1)
      · exact Or.inr (Or.inl ⟨h2a, h2b, Rat.cast_le.mpr h2c⟩))

/-- **Equal-Margin Center Point Flag Bound (`weighted_flag_bound_of_dual_sublattice_center`):**
If `θ ∈ ker H_ℝ` achieves uniform coordinate clearance `distToInt (θ i) ≥ 1 / (n + 1) + h_extra`
with `flagB n (n - 1 - r) ≤ 4 * h_extra ^ 2`, then replacing the last increment `flagC n (m - 1)`
by `4 * h_extra ^ 2 - flagB n (m - 1)` multiplies `flagKSub n r` by
`γ = (4 * h_extra ^ 2 - flagB n (m - 1)) / flagC n (m - 1)`. -/
theorem weighted_flag_bound_of_dual_sublattice_center {n r : ℕ} (hn : 3 ≤ n)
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
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_orth : ∀ k : Fin r, ∑ i : Fin n, h k i * (v i : ℤ) = 0)
    (h_extra : ℚ) (hhex_pos : 0 < h_extra)
    (hhex_ge : flagB n (n - 1 - r) ≤ 4 * h_extra ^ 2)
    (θ : Fin n → ℝ)
    (hθ_orth : ∀ k : Fin r, ∑ i : Fin n, (h k i : ℝ) * θ i = 0)
    (hθ_dist : ∀ i : Fin n, (1 : ℝ) / ((n : ℝ) + 1) + (h_extra : ℝ) ≤ distToInt (θ i)) :
    let m := n - 1 - r
    let γ : ℚ := (4 * h_extra ^ 2 - flagB n (m - 1)) / flagC n (m - 1)
    (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * ((flagKSub n r * γ : ℚ) : ℝ) <
      (((Matrix.of fun k i => (h k i : ℝ)) * Matrix.diagonal q) *
        (Matrix.of fun k i => (h k i : ℝ))ᵀ).det := by
  intro m γ
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  let d_last : ℚ := 4 * h_extra ^ 2 - flagB n (m - 1)
  have hd_last_ge : flagC n (m - 1) ≤ d_last := by
    have h1 : flagC n (m - 1) = flagB n m - flagB n (m - 1) := by
      unfold flagC; congr 2; omega
    dsimp [d_last]; linarith
  have hcm_pos : 0 < flagC n (m - 1) := hc_pos ⟨m - 1, by dsimp [m]; omega⟩
  have hd_last_pos : 0 < d_last := lt_of_lt_of_le hcm_pos hd_last_ge
  let d_cert : Fin m → ℝ := fun j => if j.1 + 1 < m then (flagC n j.1 : ℝ) else (d_last : ℝ)
  have hprod_eq : (∏ j : Fin m, d_cert j) = ((flagKSub n r * γ : ℚ) : ℝ) := by
    have hq : (∏ j : Fin m, if j.1 + 1 < m then flagC n j.1 else d_last) = flagKSub n r * γ := by
      let jlast : Fin m := ⟨m - 1, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jlast)]
      have hlast_val : (if jlast.1 + 1 < m then flagC n jlast.1 else d_last) = d_last := by
        dsimp [jlast]; split_ifs <;> first | rfl | omega
      rw [hlast_val]
      have herase : (∏ j ∈ Finset.univ.erase jlast, if j.1 + 1 < m then flagC n j.1 else d_last) =
          ∏ j ∈ Finset.univ.erase jlast, flagC n j.1 :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ jlast := (Finset.mem_erase.mp hj).1
          have hlt : j.1 + 1 < m := by
            have : j.1 ≠ m - 1 := fun h => hne (Fin.ext h)
            omega
          simp [hlt]
      rw [herase]
      have hK_eq : flagKSub n r = flagC n (m - 1) * ∏ j ∈ Finset.univ.erase jlast, flagC n j.1 := by
        unfold flagKSub
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jlast)]
      rw [hK_eq]
      dsimp only [γ, d_last]
      have hne : flagC n (m - 1) ≠ 0 := ne_of_gt hcm_pos
      field_simp [hne]
    rw [← hq, Rat.cast_prod]
    refine Finset.prod_congr rfl fun j _ => by dsimp only [d_cert]; split_ifs <;> rfl
  have hpref_flagC : ∀ k : ℕ, k < m →
      (∑ j : Fin m, if j.1 ≤ k then (flagC n j.1 : ℝ) else 0) = (flagB n (k + 1) : ℝ) := by
    intro k hk
    have h := prefSum_flagC n ⟨k, by dsimp [m] at hk; omega⟩
    have heq : (∑ j : Fin m, if j.1 ≤ k then (flagC n j.1 : ℝ) else 0) =
        prefSum (fun j : Fin (n - 1) => (flagC n j.1 : ℝ)) k := by
      unfold prefSum; rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [heq]; simpa using h
  rw [← hprod_eq]
  exact weighted_flag_bound_of_dual_sublattice_custom hn hr1 hr_lt hprev hv_pos hprim hce
    hq_pos hpw hh_li hh_orth 0 (Nat.zero_le _) (h_extra : ℝ) (fun _ => ⟨θ, hθ_orth, hθ_dist⟩) d_cert
    (fun j => by
      dsimp only [d_cert]; split_ifs
      · exact Rat.cast_pos.mpr (hc_pos ⟨j.1, by dsimp [m] at *; omega⟩)
      · exact Rat.cast_pos.mpr hd_last_pos)
    (fun j hj => by
      dsimp only [d_cert]
      have h1 : j.1 + 1 < m := hj
      simp only [h1, ↓reduceIte]
      have hbase : (4 : ℝ) / 3 * (flagC n j.1 : ℝ) ≤ (flagC n (j.1 + 1) : ℝ) := by
        have hr := Rat.cast_le (K := ℝ).mpr (hc_ratio ⟨j.1, by dsimp [m] at *; omega⟩ (by dsimp [m] at *; omega))
        simpa [Rat.cast_mul, Rat.cast_div] using hr
      split_ifs with h2
      · exact hbase
      · have hjeq : j.1 + 1 = m - 1 := by omega
        rw [hjeq] at hbase
        exact le_trans hbase (Rat.cast_le.mpr hd_last_ge))
    (fun r0 => by
      by_cases hlt : r0.1 + 1 < m
      · left
        have heq : prefSum d_cert r0.1 = ∑ j : Fin m, if j.1 ≤ r0.1 then (flagC n j.1 : ℝ) else 0 := by
          unfold prefSum d_cert
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hle hlt2
          · rfl
          · omega
          · rfl
        rw [heq, hpref_flagC r0.1 r0.2]
      · right; right
        have hr0_eq : r0.1 + 1 = m := by omega
        refine ⟨hr0_eq, Rat.cast_pos.mpr hhex_pos, ?_⟩
        -- `prefSum d_cert (m - 1) = flagB n (m - 1) + d_last = 4 * h_extra ^ 2`!
        let jlast : Fin m := ⟨m - 1, by omega⟩
        have hsum_all : prefSum d_cert r0.1 = (flagB n (m - 1) : ℝ) + (d_last : ℝ) := by
          unfold prefSum
          have hall : ∀ j : Fin m, j.1 ≤ r0.1 := fun j => by omega
          simp only [hall, ↓reduceIte]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jlast)]
          have hjval : d_cert jlast = (d_last : ℝ) := by
            dsimp [d_cert, jlast]; split_ifs <;> first | rfl | omega
          rw [hjval, add_comm]
          congr 1
          by_cases hm_eq1 : m = 1
          · have hfb0 : flagB n 0 = 0 := by unfold flagB; simp
            have her : Finset.univ.erase jlast = ∅ := by
              ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_ne_iff]
              exact Fin.ext (by dsimp [jlast]; omega)
            rw [show m - 1 = 0 by omega, hfb0, Rat.cast_zero, her, Finset.sum_empty]
          · have h2 := hpref_flagC (m - 2) (by omega)
            rw [show m - 2 + 1 = m - 1 by omega] at h2
            rw [← h2, ← Finset.sum_filter]
            have hset : Finset.univ.filter (fun j : Fin m => j.1 ≤ m - 2) = Finset.univ.erase jlast := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                and_true, ne_eq, Fin.ext_iff, jlast]; omega
            rw [hset]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j ≠ jlast := (Finset.mem_erase.mp hj).1
            have hjlt : j.1 + 1 < m := by have : j.1 ≠ m - 1 := fun h => hne (Fin.ext h); omega
            simp [d_cert, hjlt]
        rw [hsum_all]; dsimp [d_last]; push_cast; linarith)

end SupportGain

/-! ## Section 4: Small-Support Exact Bounds (`(4, 5)`, `(4, 6)`, and Mod-4 `(4, 7)`)

This section formalizes the sharp small-support relation-rank bounds:
1. **Support Restriction (`restrict_to_odd_supp`):** Restricts any counterexample `v : Fin n → ℕ`
   and its greedy odd basis `h : Fin R → Fin n → ℤ` to the union support `S` (`a = |S|`),
   preserving greedy basis structure and strictly strengthening the Riesz inequality
   (`rieszDelta n < O(v_S)-sum - E(v_S)-sum`).
2. **Mod-2 / Mod-4 Weight Parity (`f2_odd_weight_sum_mod4`, `rank4_supp6_has_two_wt3`,
   `rank4_supp7_has_two_wt3_eighteen`):**
   - For `(r = 4, a = 6)` and any `δ ≥ 4` (`k = 15..19`), at most 4 weight-5 vectors fit in a
     4-dim `𝔽₂`-subspace of `𝔽₂⁶`, forcing `n₃ ≥ 2` (`l1Weight (h 0) = 3 ∧ l1Weight (h 1) = 3`).
   - For `(r = 4, a = 7)` and `δ ≥ 8.956` (`k = 19`), `4 ∣ ∑_{u ∈ odd(U₂)} wt(u)` excludes
     `(N₁, N₃, N₅, N₇) = (0, 1, 7, 0)`, forcing `n₃ ≥ 2` (`s₀ = s₁ = 3`).
3. **Exact `(4, 5)` Classification (`rank4_supp5_bound_fifteen_sixteen`,
   `rank4_supp5_impossible_seventeen_eighteen`):**
   Jacobi complementary-minor duality gives `det(H Hᵀ) = ∑ u_i² ≤ 135` for primitive `u : Fin 5 → ℕ`;
   pure-kernel `by decide` over all 252 strictly increasing 5-tuples in `[1, 10]` proves:
   - `k = 18, 19` (`δ ≥ 7.581`): impossible (`False`);
   - `k = 16, 17` (`δ ≥ 5.137`): `u ∈ {(1,2,3,5,7), (1,3,4,5,7)}`, where equal-margin center points
     `t = 1/4` (`dist ≥ 1/4`) and `t = 5/11` (`dist ≥ 2/11`) yield `D_eff ≤ 60`.
4. **Algebraic `(3, 3, 3, 5)` Bound (`gramDet_3335_le_126`) & Direct `(4, 6)` Classification:**
   - Any 4 ternary relations of weights `(3, 3, 3, 5)` on `Fin 6` orthogonal to `v > 0` satisfy
     `det(H Hᵀ) ≤ 126 < 132`.
   - Direct symmetry-reduced pure-kernel `by decide` classification of `(3, 3, 5, 5)` and
     `(3, 3, 3, 5)` quads establishes `D_eff ≤ 132` (`k = 16`), `det ≤ 133` (`k = 17, 18`), and
     `det ≤ 81` (`k = 19`). -/

section SmallSupportBounds

/-! ### Subsection 4.0: Restriction to Union Support `S` of Odd Relations -/

/-- Extend `z : Fin a → ℤ` by zero along an order embedding `e : Fin a ↪o Fin n` onto `S`. -/
def extendZeroEmb {n a : ℕ} (S : Finset (Fin n)) (hS : S.card = a) (z : Fin a → ℤ) : Fin n → ℤ :=
  let iso : Fin a ≃o S := S.orderIsoOfFin hS
  fun i => if hi : i ∈ S then z (iso.symm ⟨i, hi⟩) else 0

theorem extendZeroEmb_apply_mem {n a : ℕ} {S : Finset (Fin n)} (hS : S.card = a)
    (z : Fin a → ℤ) (j : Fin a) :
    extendZeroEmb S hS z (S.orderEmbOfFin hS j) = z j := by
  let iso : Fin a ≃o S := S.orderIsoOfFin hS
  have hmem : (S.orderEmbOfFin hS j) ∈ S := (iso j).2
  dsimp only [extendZeroEmb]
  simp only [hmem, ↓reduceDIte]
  congr 1
  exact (S.orderIsoOfFin hS).symm_apply_apply j

theorem extendZeroEmb_apply_notMem {n a : ℕ} {S : Finset (Fin n)} (hS : S.card = a)
    (z : Fin a → ℤ) {i : Fin n} (hi : i ∉ S) :
    extendZeroEmb S hS z i = 0 := by
  dsimp only [extendZeroEmb]; simp only [hi, ↓reduceDIte]

theorem l1Weight_extendZeroEmb {n a : ℕ} {S : Finset (Fin n)} (hS : S.card = a)
    (z : Fin a → ℤ) :
    l1Weight (extendZeroEmb S hS z) = l1Weight z := by
  unfold l1Weight
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · let iso : Fin a ≃o S := S.orderIsoOfFin hS
    refine Finset.sum_bij (fun i hi => iso.symm ⟨i, hi⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i1 hi1 i2 hi2 heq => by
        have := congrArg (fun x => (iso x).1) heq
        simpa using this)
      (fun j _ => ⟨(iso j).1, (iso j).2, by simp⟩)
      (fun i hi => by dsimp only [extendZeroEmb]; simp only [hi, ↓reduceDIte]; rfl)
  · intro i _ hi; rw [extendZeroEmb_apply_notMem hS z hi]; simp

theorem sum_mul_extendZeroEmb {n a : ℕ} {S : Finset (Fin n)} (hS : S.card = a)
    (z : Fin a → ℤ) (f : Fin n → ℤ) :
    ∑ i : Fin n, extendZeroEmb S hS z i * f i = ∑ j : Fin a, z j * f (S.orderEmbOfFin hS j) := by
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · let iso : Fin a ≃o S := S.orderIsoOfFin hS
    refine Finset.sum_bij (fun i hi => iso.symm ⟨i, hi⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i1 hi1 i2 hi2 heq => by
        have := congrArg (fun x => (iso x).1) heq; simpa using this)
      (fun j _ => ⟨(iso j).1, (iso j).2, by simp⟩)
      (fun i hi => by
        dsimp only [extendZeroEmb]; simp only [hi, ↓reduceDIte]
        congr 1; change f i = f (iso (iso.symm ⟨i, hi⟩)).1; simp)
  · intro i _ hi; rw [extendZeroEmb_apply_notMem hS z hi, zero_mul]

theorem extendZeroEmb_restrict {n a : ℕ} {S : Finset (Fin n)} (hS : S.card = a)
    {x : Fin n → ℤ} (hx : ∀ i ∉ S, x i = 0) :
    extendZeroEmb S hS (fun j => x (S.orderEmbOfFin hS j)) = x := by
  funext i
  by_cases hi : i ∈ S
  · let iso : Fin a ≃o S := S.orderIsoOfFin hS
    dsimp only [extendZeroEmb]; simp only [hi, ↓reduceDIte]
    change x (iso (iso.symm ⟨i, hi⟩)).1 = x i; simp
  · rw [extendZeroEmb_apply_notMem hS _ hi, hx i hi]

theorem gramMat_extendZeroEmb {n a r : ℕ} {S : Finset (Fin n)} (hS : S.card = a)
    (H : Fin r → Fin a → ℤ) :
    gramMat (fun k i => (extendZeroEmb S hS (H k) i : ℝ)) =
      gramMat (fun k j => (H k j : ℝ)) := by
  ext k1 k2
  simp only [gramMat, Matrix.of_apply, dotVec]
  have hZ : ∑ i : Fin n, extendZeroEmb S hS (H k1) i * extendZeroEmb S hS (H k2) i =
      ∑ j : Fin a, H k1 j * H k2 j := by
    rw [sum_mul_extendZeroEmb]
    exact Finset.sum_congr rfl fun j _ => by rw [extendZeroEmb_apply_mem]
  have hR : ((∑ i : Fin n, extendZeroEmb S hS (H k1) i * extendZeroEmb S hS (H k2) i : ℤ) : ℝ) =
      ((∑ j : Fin a, H k1 j * H k2 j : ℤ) : ℝ) := congrArg Int.cast hZ
  simpa [Int.cast_sum, Int.cast_mul] using hR

theorem linearIndependent_extendZeroEmb {n a r : ℕ} {S : Finset (Fin n)} (hS : S.card = a)
    {H : Fin r → Fin a → ℤ} (hli : LinearIndependent ℝ (fun k j => (H k j : ℝ))) :
    LinearIndependent ℝ (fun k i => (extendZeroEmb S hS (H k) i : ℝ)) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc k
  refine hli c ?_ k
  funext j
  have hj := congrFun hc (S.orderEmbOfFin hS j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
  simpa [extendZeroEmb_apply_mem] using hj

/-- Helper: lower bound `distToInt x` from an explicit fractional part `r = x - m ∈ [0, 1)`. -/
theorem distToInt_ge_of_fract {x r c : ℝ} (m : ℤ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x - r = (m : ℝ)) (h1 : c ≤ r) (h2 : c ≤ 1 - r) : c ≤ distToInt x := by
  unfold distToInt
  have hfr : Int.fract x = r := Int.fract_eq_iff.mpr ⟨hr0, hr1, ⟨m, hx⟩⟩
  rw [hfr]; exact le_min h1 h2

/-- Extend a real vector `θS : Fin a → ℝ` by `1/2` outside `S`, preserving orthogonality to
`extendZeroEmb S hS (H k)` and lower bounds `c ≤ 1/2` on `distToInt`. -/
noncomputable def extendHalfEmb {n a : ℕ} (S : Finset (Fin n)) (hS : S.card = a) (θS : Fin a → ℝ) : Fin n → ℝ :=
  let iso : Fin a ≃o S := S.orderIsoOfFin hS
  fun i => if hi : i ∈ S then θS (iso.symm ⟨i, hi⟩) else (1 : ℝ) / 2

theorem extendHalfEmb_orth {n a r : ℕ} {S : Finset (Fin n)} (hS : S.card = a)
    {H : Fin r → Fin a → ℤ} {θS : Fin a → ℝ}
    (hθ : ∀ k : Fin r, ∑ j : Fin a, (H k j : ℝ) * θS j = 0) :
    ∀ k : Fin r, ∑ i : Fin n, (extendZeroEmb S hS (H k) i : ℝ) * extendHalfEmb S hS θS i = 0 := by
  intro k
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · let iso : Fin a ≃o S := S.orderIsoOfFin hS
    have heq : ∑ i ∈ S, (extendZeroEmb S hS (H k) i : ℝ) * extendHalfEmb S hS θS i =
        ∑ j : Fin a, (H k j : ℝ) * θS j :=
      Finset.sum_bij (fun i hi => iso.symm ⟨i, hi⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i1 hi1 i2 hi2 heq => by have := congrArg (fun x => (iso x).1) heq; simpa using this)
        (fun j _ => ⟨(iso j).1, (iso j).2, by simp⟩)
        (fun i hi => by dsimp only [extendZeroEmb, extendHalfEmb]; simp only [hi, ↓reduceDIte]; rfl)
    rw [heq]; exact hθ k
  · intro i _ hi; rw [extendZeroEmb_apply_notMem hS _ hi, Int.cast_zero, zero_mul]

theorem extendHalfEmb_dist {n a : ℕ} {S : Finset (Fin n)} (hS : S.card = a)
    {θS : Fin a → ℝ} {c : ℝ} (hc : c ≤ (1 : ℝ) / 2)
    (hdist : ∀ j : Fin a, c ≤ distToInt (θS j)) :
    ∀ i : Fin n, c ≤ distToInt (extendHalfEmb S hS θS i) := by
  intro i
  dsimp only [extendHalfEmb]
  split_ifs with hi
  · exact hdist _
  · exact distToInt_ge_of_fract (r := 1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) hc (by linarith)

/-- **Support Restriction Lemma (`restrict_to_odd_supp`):**
Restricting `v : Fin n → ℕ` and its greedy odd basis `h : Fin R → Fin n → ℤ` to the union support
`S = suppSub (span_ℚ h)` (`a = |S|`) yields `vS : Fin a → ℕ` and `hS : Fin R → Fin a → ℤ`
that form a greedy odd basis of `O(vS)` with identical weights AND satisfy
`rieszDelta n < O(vS)-sum - E(vS)-sum`. -/
theorem restrict_to_odd_supp {n R a : ℕ} (hn : 2 ≤ n) (hδ_nn : 0 ≤ rieszDelta n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin R → Fin n → ℤ}
    (hh_O : ∀ k : Fin R, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin R, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin R) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hS_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h k)))).card = a) :
    let S := suppSub (Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h k)))
    let eS := S.orderEmbOfFin hS_card
    let vS : Fin a → ℕ := fun j => v (eS j)
    let hS : Fin R → Fin a → ℤ := fun k j => h k (eS j)
    (∀ j, 0 < vS j) ∧ Function.Injective vS ∧
    (∀ k : Fin R, ∀ i ∉ S, h k i = 0) ∧
    (∀ k : Fin R, l1Weight (hS k) = l1Weight (h k)) ∧
    (∀ k : Fin R, hS k ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z))) ∧
    LinearIndependent ℚ (fun k => vecQ (hS k)) ∧
    (∀ k1 k2 : Fin R, k1 ≤ k2 → l1Weight (hS k1) ≤ l1Weight (hS k2)) ∧
    (∀ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin R => vecQ (hS k))) ∧
    (∀ (j : Fin R) (x : Fin a → ℤ),
      x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (hS ⟨k.1, by omega⟩)) →
      l1Weight (hS j) ≤ l1Weight x) ∧
    (rieszDelta n <
      (∑ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) := by
  classical
  intro S eS vS hS
  let U := Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h k))
  have hvan_U : ∀ z : Fin n → ℤ, vecQ z ∈ U → ∀ i ∉ S, z i = 0 := by
    intro z hz i hi
    by_contra hne
    have hq : vecQ z i ≠ 0 := Int.cast_ne_zero.mpr hne
    exact hi (mem_suppSub_of_ne_zero hz hq)
  have hh_van : ∀ k : Fin R, ∀ i ∉ S, h k i = 0 := fun k =>
    hvan_U (h k) (Submodule.subset_span ⟨k, rfl⟩)
  have hvS_pos : ∀ j, 0 < vS j := fun j => hv_pos (eS j)
  have hvS_inj : Function.Injective vS := hv_inj.comp eS.injective
  have hext_mem : ∀ z : Fin a → ℤ, z ∈ ternaryRels vS → extendZeroEmb S hS_card z ∈ ternaryRels v := by
    intro z hz
    rw [mem_ternaryRels] at hz ⊢
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i ∈ S
      · let iso : Fin a ≃o S := S.orderIsoOfFin hS_card
        dsimp only [extendZeroEmb]; simp only [hi, ↓reduceDIte]; exact hz.1 (iso.symm ⟨i, hi⟩)
      · rw [extendZeroEmb_apply_notMem hS_card z hi]; exact Or.inr (Or.inl rfl)
    · rw [sum_mul_extendZeroEmb]; exact hz.2
  have hres_mem : ∀ z : Fin n → ℤ, z ∈ ternaryRels v → (∀ i ∉ S, z i = 0) →
      (fun j => z (eS j)) ∈ ternaryRels vS := by
    intro z hz hzv
    rw [mem_ternaryRels] at hz ⊢
    refine ⟨fun j => hz.1 (eS j), ?_⟩
    have h1 := sum_mul_extendZeroEmb hS_card (fun j => z (eS j)) (fun i => (v i : ℤ))
    rw [extendZeroEmb_restrict hS_card hzv] at h1
    rw [← h1]; exact hz.2
  have hres_wt : ∀ z : Fin n → ℤ, (∀ i ∉ S, z i = 0) → l1Weight (fun j => z (eS j)) = l1Weight z := by
    intro z hzv
    rw [← l1Weight_extendZeroEmb hS_card, extendZeroEmb_restrict hS_card hzv]
  have hhS_wt : ∀ k : Fin R, l1Weight (hS k) = l1Weight (h k) := fun k => hres_wt (h k) (hh_van k)
  have hhS_O : ∀ k : Fin R, hS k ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)) := fun k => by
    rw [Finset.mem_filter]
    have hk := Finset.mem_filter.mp (hh_O k)
    exact ⟨hres_mem (h k) hk.1 (hh_van k), by rw [hhS_wt k]; exact hk.2⟩
  have hhS_li : LinearIndependent ℚ (fun k => vecQ (hS k)) := by
    rw [Fintype.linearIndependent_iff] at hh_li ⊢
    intro c hc k
    refine hh_li c ?_ k
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ]
    by_cases hi : i ∈ S
    · let iso : Fin a ≃o S := S.orderIsoOfFin hS_card
      have hj := congrFun hc (iso.symm ⟨i, hi⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecQ, hS] at hj
      have hidx : eS (iso.symm ⟨i, hi⟩) = i := by change (iso (iso.symm ⟨i, hi⟩)).1 = i; simp
      simpa [hidx] using hj
    · exact Finset.sum_eq_zero fun k' _ => by rw [hh_van k' i hi, Int.cast_zero, mul_zero]
  have hhS_mono : ∀ k1 k2 : Fin R, k1 ≤ k2 → l1Weight (hS k1) ≤ l1Weight (hS k2) := fun k1 k2 hle => by
    rw [hhS_wt k1, hhS_wt k2]; exact hh_mono k1 k2 hle
  have hhS_span : ∀ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin R => vecQ (hS k)) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    let xe := extendZeroEmb S hS_card x
    have hxe_O : xe ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) :=
      Finset.mem_filter.mpr ⟨hext_mem x hx'.1, by rw [l1Weight_extendZeroEmb]; exact hx'.2⟩
    have hsp := hh_span xe hxe_O
    rw [Submodule.mem_span_range_iff_exists_fun] at hsp ⊢
    obtain ⟨c, hc⟩ := hsp
    refine ⟨c, ?_⟩
    funext j
    have hj := congrFun hc (eS j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, xe, hS] at hj ⊢
    rw [extendZeroEmb_apply_mem] at hj; exact hj
  have hhS_greedy : ∀ (j : Fin R) (x : Fin a → ℤ),
      x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (hS ⟨k.1, by omega⟩)) →
      l1Weight (hS j) ≤ l1Weight x := by
    intro j x hx hnot
    have hx' := Finset.mem_filter.mp hx
    let xe := extendZeroEmb S hS_card x
    have hxe_O : xe ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) :=
      Finset.mem_filter.mpr ⟨hext_mem x hx'.1, by rw [l1Weight_extendZeroEmb]; exact hx'.2⟩
    have hnot_e : vecQ xe ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) := by
      intro hmem
      apply hnot
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
      obtain ⟨c, hc⟩ := hmem
      refine ⟨c, ?_⟩
      funext l
      have hl := congrFun hc (eS l)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, xe, hS] at hl ⊢
      rw [extendZeroEmb_apply_mem] at hl; exact hl
    have hle := hh_greedy j xe hxe_O hnot_e
    rw [hhS_wt j]; rw [l1Weight_extendZeroEmb] at hle; exact hle
  -- Riesz inequality transfers strictly: `O(v)` bijects to `O(vS)`, `E(vS)` injects into `E(v)`!
  have hriesz := riesz_odd_sub_even_gt_delta hn hv_pos hce
  have hO_eq :
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) =
      ∑ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
    refine Finset.sum_bij (fun x _ => fun j => x (eS j))
      (fun x hx => by
        have hxv := hvan_U x (hh_span x hx)
        have hx' := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hres_mem x hx'.1 hxv, by rw [hres_wt x hxv]; exact hx'.2⟩)
      (fun x1 hx1 x2 hx2 heq => by
        have h1 := hvan_U x1 (hh_span x1 hx1)
        have h2 := hvan_U x2 (hh_span x2 hx2)
        rw [← extendZeroEmb_restrict hS_card h1, ← extendZeroEmb_restrict hS_card h2, heq])
      (fun y hy => by
        have hy' := Finset.mem_filter.mp hy
        refine ⟨extendZeroEmb S hS_card y,
          Finset.mem_filter.mpr ⟨hext_mem y hy'.1, by rw [l1Weight_extendZeroEmb]; exact hy'.2⟩, ?_⟩
        funext j; exact extendZeroEmb_apply_mem hS_card y j)
      (fun x hx => by
        have hxv := hvan_U x (hh_span x hx)
        rw [hres_wt x hxv])
  have hE_le :
      (∑ x ∈ (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) ≤
      ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
    let ES := (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
    let Ev := (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))
    have hinj : Set.InjOn (extendZeroEmb S hS_card) (ES : Set (Fin a → ℤ)) := by
      intro x _ y _ hxy
      funext j
      have hj := congrFun hxy (eS j)
      rwa [extendZeroEmb_apply_mem, extendZeroEmb_apply_mem] at hj
    have hsub : ES.image (extendZeroEmb S hS_card) ⊆ Ev := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hx' := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hext_mem x hx'.1, ?_, ?_⟩
      · intro h0
        apply hx'.2.1; funext j
        have := congrFun h0 (eS j)
        rwa [extendZeroEmb_apply_mem] at this
      · rw [l1Weight_extendZeroEmb]; exact hx'.2.2
    calc ∑ x ∈ ES, (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x
        = ∑ x ∈ ES, (rieszDelta n + (l1Weight (extendZeroEmb S hS_card x) : ℝ)) /
            (2 : ℝ) ^ l1Weight (extendZeroEmb S hS_card x) :=
            Finset.sum_congr rfl fun x _ => by rw [l1Weight_extendZeroEmb]
      _ = ∑ y ∈ ES.image (extendZeroEmb S hS_card),
            (rieszDelta n + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y :=
            (Finset.sum_image (f := fun y : Fin n → ℤ => (rieszDelta n + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y)
              (fun x hx y hy hxy => hinj hx hy hxy)).symm
      _ ≤ ∑ y ∈ Ev, (rieszDelta n + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  exact ⟨hvS_pos, hvS_inj, hh_van, hhS_wt, hhS_O, hhS_li, hhS_mono, hhS_span, hhS_greedy, by linarith⟩

/-! ### Subsection 4.1: Mod-2 / Mod-4 Weight Parity (`a = 6` and `a = 7`) -/

/-- **Mod-4 Odd-Weight Sum Lemma (`f2_odd_weight_sum_mod4`):**
For any additive map `Φ : (Fin 4 → ZMod 2) → (Fin a → ZMod 2)` hitting at least one odd-weight
vector, the odd fiber `O_c = {c | mod2Parity (Φ c) = 1}` has cardinality `8` AND
`4 ∣ ∑ c ∈ O_c, |{i : Fin a | Φ c i = 1}|`. -/
theorem f2_odd_weight_sum_mod4 {a : ℕ} (Φ : (Fin 4 → ZMod 2) → (Fin a → ZMod 2))
    (hadd : ∀ c d, Φ (c + d) = Φ c + Φ d)
    {c₁ : Fin 4 → ZMod 2} (hc₁ : mod2Parity (Φ c₁) = 1) :
    let Oc := Finset.univ.filter fun c : Fin 4 → ZMod 2 => mod2Parity (Φ c) = 1
    Oc.card = 8 ∧ 4 ∣ ∑ c ∈ Oc, (Finset.univ.filter fun i : Fin a => Φ c i = 1).card := by
  intro Oc
  have hpar_add : ∀ c d, mod2Parity (Φ (c + d)) = mod2Parity (Φ c) + mod2Parity (Φ d) := by
    intro c d; rw [hadd]; unfold mod2Parity; simp only [Pi.add_apply, Finset.sum_add_distrib]
  have hcard : Oc.card = 8 := by
    have h2 := card_filter_zmod2_addHom (fun c => mod2Parity (Φ c)) hpar_add hc₁
    change 2 * Oc.card = 2 ^ 4 at h2; omega
  refine ⟨hcard, ?_⟩
  have hswap : (∑ c ∈ Oc, (Finset.univ.filter fun i : Fin a => Φ c i = 1).card) =
      ∑ i : Fin a, (Oc.filter fun c => Φ c i = 1).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.dvd_sum fun i _ => ?_
  let A1 := Oc.filter fun c => Φ c i = 1
  let A0 := Oc.filter fun c => Φ c i = 0
  have hpart : A1.card + A0.card = Oc.card := by
    have hdisj : Disjoint A1 A0 := Finset.disjoint_filter.mpr fun c _ h1 h0 => by
      rw [h1] at h0; exact absurd h0 (by decide)
    have hunion : A1 ∪ A0 = Oc := by
      ext c; simp only [A1, A0, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases zmod2_cases (Φ c i) with h0 | h1
        · exact Or.inr ⟨h, h0⟩
        · exact Or.inl ⟨h, h1⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  by_cases hA1 : A1.Nonempty
  · by_cases hA0 : A0.Nonempty
    · obtain ⟨u1, hu1⟩ := hA1
      obtain ⟨u0, hu0⟩ := hA0
      have hu1' := Finset.mem_filter.mp hu1
      have hu0' := Finset.mem_filter.mp hu0
      let d := u0 + u1
      have hd_par : mod2Parity (Φ d) = 0 := by
        rw [hpar_add, (Finset.mem_filter.mp hu0'.1).2, (Finset.mem_filter.mp hu1'.1).2]; decide
      have hd_i : Φ d i = 1 := by
        rw [hadd, Pi.add_apply, hu0'.2, hu1'.2]; decide
      have hself : ∀ x : Fin 4 → ZMod 2, x + x = 0 := fun x => by
        funext j; exact CharTwo.add_self_eq_zero (x j)
      have heq_card : A1.card = A0.card := by
        refine Finset.card_bij (fun c _ => c + d) ?_ ?_ ?_
        · intro c hc
          have hc' := Finset.mem_filter.mp hc
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hpar_add, (Finset.mem_filter.mp hc'.1).2, hd_par, add_zero]
          · rw [hadd, Pi.add_apply, hc'.2, hd_i]; decide
        · intro a _ b _ hab
          have := congrArg (· + d) hab; simpa [add_assoc, hself] using this
        · intro c hc
          have hc' := Finset.mem_filter.mp hc
          refine ⟨c + d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
          · rw [hpar_add, (Finset.mem_filter.mp hc'.1).2, hd_par, add_zero]
          · rw [hadd, Pi.add_apply, hc'.2, hd_i]; decide
          · simp [add_assoc, hself]
      have hA1_eq4 : A1.card = 4 := by omega
      rw [hA1_eq4]
    · rw [Finset.not_nonempty_iff_eq_empty] at hA0
      have hA1_eq8 : A1.card = 8 := by rw [hA0, Finset.card_empty, add_zero] at hpart; omega
      rw [hA1_eq8]; exact ⟨2, rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hA1
    change 4 ∣ A1.card; rw [hA1, Finset.card_empty]; exact dvd_zero 4

/-- Two ternary relations of weight `≤ 5` with identical mod-2 support are equal or negatives. -/
theorem ternary_odd_same_supp_eq_or_neg {a : ℕ} {v : Fin a → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h1 h2 : Fin a → ℤ} (h1_mem : h1 ∈ ternaryRels v) (h2_mem : h2 ∈ ternaryRels v)
    (hwt : l1Weight h1 ≤ 5) (hsupp : suppVec h1 = suppVec h2) :
    h1 = h2 ∨ h1 = -h2 := by
  have hb1 := mem_ternaryBox.mpr (mem_ternaryRels.mp h1_mem).1
  have hb2 := mem_ternaryBox.mpr (mem_ternaryRels.mp h2_mem).1
  have hS_eq : supp h1 = supp h2 := (suppVec_eq_iff_supp_eq hb1 hb2).mp hsupp
  let S := supp h1
  let Seq := S.filter fun i => h1 i = h2 i
  let Sne := S.filter fun i => h1 i ≠ h2 i
  have hpart : Seq.card + Sne.card = S.card := Finset.card_filter_add_card_filter_not _
  have hScard : S.card ≤ 5 := by rw [supp_card_eq_l1Weight hb1]; exact hwt
  have hsign : ∀ i ∈ S, h1 i = h2 i ∨ h1 i = -h2 i := fun i hi => by
    have hi1 : h1 i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hi2_mem : i ∈ supp h2 := by rw [← hS_eq]; exact hi
    have hi2 : h2 i ≠ 0 := (Finset.mem_filter.mp hi2_mem).2
    rcases (mem_ternaryRels.mp h1_mem).1 i with h | h | h <;>
      rcases (mem_ternaryRels.mp h2_mem).1 i with g | g | g <;> simp_all
  have hzero_out : ∀ i ∉ S, h1 i = 0 ∧ h2 i = 0 := fun i hi => by
    have h1z : h1 i = 0 := by by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have h2z : h2 i = 0 := by
      by_contra hne
      have hm2 : i ∈ supp h2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact hi (by rw [← hS_eq] at hm2; exact hm2)
    exact ⟨h1z, h2z⟩
  by_cases hle : Seq.card ≤ 2
  · right
    let z : Fin a → ℤ := fun i => if i ∈ Seq then h1 i else 0
    have hz_eq : ∀ i, 2 * z i = h1 i + h2 i := fun i => by
      by_cases hi : i ∈ S
      · by_cases heq : h1 i = h2 i
        · have hmem : i ∈ Seq := Finset.mem_filter.mpr ⟨hi, heq⟩
          simp only [z, hmem, ↓reduceIte]; omega
        · have hnot : i ∉ Seq := fun h => heq (Finset.mem_filter.mp h).2
          have hneg : h1 i = -h2 i := (hsign i hi).resolve_left heq
          simp only [z, hnot, ↓reduceIte]; omega
      · have hnot : i ∉ Seq := fun h => hi (Finset.mem_filter.mp h).1
        obtain ⟨h1z, h2z⟩ := hzero_out i hi
        simp only [z, hnot, ↓reduceIte, h1z, h2z]; ring
    have hz_mem : z ∈ ternaryRels v := by
      rw [mem_ternaryRels]
      refine ⟨fun i => by dsimp only [z]; split_ifs; exact (mem_ternaryRels.mp h1_mem).1 i; exact Or.inr (Or.inl rfl), ?_⟩
      have h2sum : 2 * ∑ i : Fin a, z i * (v i : ℤ) = 0 := by
        rw [Finset.mul_sum]
        have heq : ∑ i : Fin a, 2 * (z i * (v i : ℤ)) =
            (∑ i : Fin a, h1 i * (v i : ℤ)) + ∑ i : Fin a, h2 i * (v i : ℤ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by
            calc 2 * (z i * (v i : ℤ)) = (2 * z i) * (v i : ℤ) := by ring
              _ = (h1 i + h2 i) * (v i : ℤ) := by rw [hz_eq i]
              _ = h1 i * (v i : ℤ) + h2 i * (v i : ℤ) := by ring
        rw [heq, (mem_ternaryRels.mp h1_mem).2, (mem_ternaryRels.mp h2_mem).2, add_zero]
      omega
    have hz_wt : l1Weight z ≤ 2 := by
      rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hz_mem).1)]
      exact le_trans (Finset.card_le_card fun i hi => by
        have hne := (Finset.mem_filter.mp hi).2
        dsimp only [z] at hne; split_ifs at hne with hm; exact hm; exact absurd rfl hne) hle
    have hz0 : z = 0 := by
      by_contra hne
      have h3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hz_mem hne
      omega
    funext i
    have hi := hz_eq i; rw [hz0, Pi.zero_apply, mul_zero] at hi
    simp only [Pi.neg_apply]; omega
  · left
    have hne_le : Sne.card ≤ 2 := by omega
    let z : Fin a → ℤ := fun i => if i ∈ Sne then h1 i else 0
    have hz_eq : ∀ i, 2 * z i = h1 i - h2 i := fun i => by
      by_cases hi : i ∈ S
      · by_cases heq : h1 i = h2 i
        · have hnot : i ∉ Sne := fun h => (Finset.mem_filter.mp h).2 heq
          simp only [z, hnot, ↓reduceIte]; omega
        · have hmem : i ∈ Sne := Finset.mem_filter.mpr ⟨hi, heq⟩
          have hneg : h1 i = -h2 i := (hsign i hi).resolve_left heq
          simp only [z, hmem, ↓reduceIte]; omega
      · have hnot : i ∉ Sne := fun h => hi (Finset.mem_filter.mp h).1
        obtain ⟨h1z, h2z⟩ := hzero_out i hi
        simp only [z, hnot, ↓reduceIte, h1z, h2z]; ring
    have hz_mem : z ∈ ternaryRels v := by
      rw [mem_ternaryRels]
      refine ⟨fun i => by dsimp only [z]; split_ifs; exact (mem_ternaryRels.mp h1_mem).1 i; exact Or.inr (Or.inl rfl), ?_⟩
      have h2sum : 2 * ∑ i : Fin a, z i * (v i : ℤ) = 0 := by
        rw [Finset.mul_sum]
        have heq : ∑ i : Fin a, 2 * (z i * (v i : ℤ)) =
            (∑ i : Fin a, h1 i * (v i : ℤ)) - ∑ i : Fin a, h2 i * (v i : ℤ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by
            calc 2 * (z i * (v i : ℤ)) = (2 * z i) * (v i : ℤ) := by ring
              _ = (h1 i - h2 i) * (v i : ℤ) := by rw [hz_eq i]
              _ = h1 i * (v i : ℤ) - h2 i * (v i : ℤ) := by ring
        rw [heq, (mem_ternaryRels.mp h1_mem).2, (mem_ternaryRels.mp h2_mem).2, sub_self]
      omega
    have hz_wt : l1Weight z ≤ 2 := by
      rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hz_mem).1)]
      exact le_trans (Finset.card_le_card fun i hi => by
        have hne := (Finset.mem_filter.mp hi).2
        dsimp only [z] at hne; split_ifs at hne with hm; exact hm; exact absurd rfl hne) hne_le
    have hz0 : z = 0 := by
      by_contra hne
      have h3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hz_mem hne
      omega
    funext i
    have hi := hz_eq i; rw [hz0, Pi.zero_apply, mul_zero] at hi
    omega

/-- Generic 2-to-1 fiber counting helper avoiding WHNF unfolding of large `Finset`s. -/
private theorem card_le_two_mul_of_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (B : Finset β) (f : α → β)
    (hmap : ∀ x ∈ S, f x ∈ B)
    (hfib : ∀ b ∈ B, (S.filter fun x => f x = b).card ≤ 2) :
    S.card ≤ 2 * B.card := by
  have hbi : S = B.biUnion (fun b => S.filter fun x => f x = b) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hx => ⟨f x, hmap x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hdisj : Set.PairwiseDisjoint (B : Set β) (fun b => S.filter fun x => f x = b) := by
    intro b1 _ b2 _ hne
    exact Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc S.card = (B.biUnion (fun b => S.filter fun x => f x = b)).card := by rw [← hbi]
    _ = ∑ b ∈ B, (S.filter fun x => f x = b).card := Finset.card_biUnion hdisj
    _ ≤ ∑ _b ∈ B, 2 := Finset.sum_le_sum fun b hb => hfib b hb
    _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Weight-7 multiplicity bound on `Fin 7`: if `O(v)` has `≤ 2` weight-3 vectors (i.e. `≤ 1` line),
then `O(v)` has at most `4` weight-7 vectors (at most `2` lines); if `0` weight-3 vectors, at most `2`. -/
theorem ternary_wt7_card_le {v : Fin 7 → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (h3_le : ((ternaryRels v).filter (fun z => l1Weight z = 3)).card ≤ 2) :
    ((ternaryRels v).filter (fun z => l1Weight z = 7)).card ≤ 4 := by
  classical
  -- Abstract `ternaryRels v` as `T` so `Finset.mem_filter` never unfolds `ternaryBox 7`!
  set T : Finset (Fin 7 → ℤ) := ternaryRels v with hT_def
  let W7 : Finset (Fin 7 → ℤ) := T.filter (fun z => l1Weight z = 7)
  let W3 : Finset (Fin 7 → ℤ) := T.filter (fun z => l1Weight z = 3)
  change W7.card ≤ 4
  have hW3_le : W3.card ≤ 2 := h3_le
  by_cases hne : W7.Nonempty
  · obtain ⟨h0, hh0⟩ := hne
    have hh0' := Finset.mem_filter.mp hh0
    have hh0_mem : h0 ∈ ternaryRels v := hT_def ▸ hh0'.1
    have hh0_wt : l1Weight h0 = 7 := hh0'.2
    have hh0_nz : ∀ i : Fin 7, h0 i = 1 ∨ h0 i = -1 := by
      have hsc : (supp h0).card = 7 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hh0_mem).1), hh0_wt]
      have hall : supp h0 = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsc)
      intro i
      have hi_mem : i ∈ supp h0 := by rw [hall]; exact Finset.mem_univ i
      have hne0 : h0 i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
      rcases (mem_ternaryRels.mp hh0_mem).1 i with h | h | h
      · exact Or.inr h
      · exact absurd h hne0
      · exact Or.inl h
    have hdiff : ∀ h ∈ W7, h = h0 ∨ h = -h0 ∨
        ∃ w ∈ W3, h = h0 - (2 : ℤ) • w ∨ h = (2 : ℤ) • w - h0 := by
      intro h hh
      have hh' := Finset.mem_filter.mp hh
      have hh_mem : h ∈ ternaryRels v := hT_def ▸ hh'.1
      have hh_wt : l1Weight h = 7 := hh'.2
      have hh_nz : ∀ i : Fin 7, h i = 1 ∨ h i = -1 := by
        have hsc : (supp h).card = 7 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hh_mem).1), hh_wt]
        have hall : supp h = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsc)
        intro i
        have hi_mem : i ∈ supp h := by rw [hall]; exact Finset.mem_univ i
        have hne0 : h i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
        rcases (mem_ternaryRels.mp hh_mem).1 i with h' | h' | h'
        · exact Or.inr h'
        · exact absurd h' hne0
        · exact Or.inl h'
      let Seq := Finset.univ.filter fun i : Fin 7 => h0 i = h i
      let Sne := Finset.univ.filter fun i : Fin 7 => h0 i ≠ h i
      have hpart : Seq.card + Sne.card = 7 := by
        simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin 7 => h0 i = h i)
      by_cases hlt : Sne.card ≤ 3
      · let w : Fin 7 → ℤ := fun i => if i ∈ Sne then h0 i else 0
        have hw_eq : ∀ i, 2 * w i = h0 i - h i := fun i => by
          rcases hh0_nz i with h0i | h0i <;> rcases hh_nz i with hi | hi <;> simp [w, Sne, h0i, hi]
        have hw_mem : w ∈ ternaryRels v := by
          rw [mem_ternaryRels]
          refine ⟨fun i => by dsimp only [w]; split_ifs; exact (mem_ternaryRels.mp hh0_mem).1 i; exact Or.inr (Or.inl rfl), ?_⟩
          have h2s : 2 * ∑ i : Fin 7, w i * (v i : ℤ) = 0 := by
            rw [Finset.mul_sum]
            have heq : ∑ i : Fin 7, 2 * (w i * (v i : ℤ)) =
                (∑ i : Fin 7, h0 i * (v i : ℤ)) - ∑ i : Fin 7, h i * (v i : ℤ) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by
                calc 2 * (w i * (v i : ℤ)) = (2 * w i) * (v i : ℤ) := by ring
                  _ = (h0 i - h i) * (v i : ℤ) := by rw [hw_eq i]
                  _ = h0 i * (v i : ℤ) - h i * (v i : ℤ) := by ring
            rw [heq, (mem_ternaryRels.mp hh0_mem).2, (mem_ternaryRels.mp hh_mem).2, sub_self]
          omega
        have hw_wt : l1Weight w = Sne.card := by
          rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hw_mem).1)]
          congr 1; ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, w]
          rcases hh0_nz i with h0i | h0i <;> by_cases hm : i ∈ Sne <;> simp [hm, h0i]
        by_cases hw0 : w = 0
        · left; funext i; have := hw_eq i; rw [hw0, Pi.zero_apply, mul_zero] at this; omega
        · have hge3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hw_mem hw0
          have hw3 : l1Weight w = 3 := by omega
          right; right; refine ⟨w, Finset.mem_filter.mpr ⟨hT_def.symm ▸ hw_mem, hw3⟩, Or.inl ?_⟩
          funext i; have := hw_eq i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; omega
      · have hseq_le : Seq.card ≤ 3 := by omega
        let w : Fin 7 → ℤ := fun i => if i ∈ Seq then h0 i else 0
        have hw_eq : ∀ i, 2 * w i = h0 i + h i := fun i => by
          rcases hh0_nz i with h0i | h0i <;> rcases hh_nz i with hi | hi <;> simp [w, Seq, h0i, hi]
        have hw_mem : w ∈ ternaryRels v := by
          rw [mem_ternaryRels]
          refine ⟨fun i => by dsimp only [w]; split_ifs; exact (mem_ternaryRels.mp hh0_mem).1 i; exact Or.inr (Or.inl rfl), ?_⟩
          have h2s : 2 * ∑ i : Fin 7, w i * (v i : ℤ) = 0 := by
            rw [Finset.mul_sum]
            have heq : ∑ i : Fin 7, 2 * (w i * (v i : ℤ)) =
                (∑ i : Fin 7, h0 i * (v i : ℤ)) + ∑ i : Fin 7, h i * (v i : ℤ) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by
                calc 2 * (w i * (v i : ℤ)) = (2 * w i) * (v i : ℤ) := by ring
                  _ = (h0 i + h i) * (v i : ℤ) := by rw [hw_eq i]
                  _ = h0 i * (v i : ℤ) + h i * (v i : ℤ) := by ring
            rw [heq, (mem_ternaryRels.mp hh0_mem).2, (mem_ternaryRels.mp hh_mem).2, add_zero]
          omega
        have hw_wt : l1Weight w = Seq.card := by
          rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hw_mem).1)]
          congr 1; ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, w]
          rcases hh0_nz i with h0i | h0i <;> by_cases hm : i ∈ Seq <;> simp [hm, h0i]
        by_cases hw0 : w = 0
        · right; left; funext i; have := hw_eq i; rw [hw0, Pi.zero_apply, mul_zero] at this
          simp only [Pi.neg_apply]; omega
        · have hge3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hw_mem hw0
          have hw3 : l1Weight w = 3 := by omega
          right; right; refine ⟨w, Finset.mem_filter.mpr ⟨hT_def.symm ▸ hw_mem, hw3⟩, Or.inr ?_⟩
          funext i; have := hw_eq i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; omega
    by_cases h3ne : W3.Nonempty
    · obtain ⟨w0, hw0⟩ := h3ne
      have hw0' := Finset.mem_filter.mp hw0
      have hw0_mem : w0 ∈ ternaryRels v := hT_def ▸ hw0'.1
      have hw0_wt : l1Weight w0 = 3 := hw0'.2
      have hnw0 : -w0 ∈ W3 := by
        refine Finset.mem_filter.mpr ⟨hT_def.symm ▸ neg_mem_ternaryRels hw0_mem, ?_⟩
        unfold l1Weight; simp only [Pi.neg_apply, Int.natAbs_neg]; exact hw0_wt
      have hne_neg : w0 ≠ -w0 := by
        intro heq
        have hw00 : w0 = 0 := by
          funext i; have hi := congrFun heq i; simp only [Pi.neg_apply] at hi
          exact show w0 i = 0 by omega
        rw [hw00, l1Weight_zero] at hw0_wt; omega
      have hW3_eq : W3 = {w0, -w0} := by
        have hsub : ({w0, -w0} : Finset (Fin 7 → ℤ)) ⊆ W3 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hw0; exact hnw0
        have hcard2 : ({w0, -w0} : Finset (Fin 7 → ℤ)).card = 2 := Finset.card_pair hne_neg
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hi0_ex : ∃ i0 : Fin 7, w0 i0 ≠ 0 := by
        by_contra hall; push Not at hall
        have hw00 : w0 = 0 := funext hall
        rw [hw00, l1Weight_zero] at hw0_wt; omega
      obtain ⟨i0, hi0⟩ := hi0_ex
      have hw0_i0 : w0 i0 = 1 ∨ w0 i0 = -1 := by
        rcases (mem_ternaryRels.mp hw0_mem).1 i0 with h | h | h
        · exact Or.inr h
        · exact absurd h hi0
        · exact Or.inl h
      let s0 : ℤ := h0 i0 * w0 i0
      let w_match : Fin 7 → ℤ := s0 • w0
      have hsub4 : W7 ⊆ {h0, -h0, h0 - (2 : ℤ) • w_match, (2 : ℤ) • w_match - h0} := by
        intro h hh
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hdiff h hh with rfl | rfl | ⟨w, hw, hw_eq⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rw [hW3_eq, Finset.mem_insert, Finset.mem_singleton] at hw
          have hh_i0 := (mem_ternaryRels.mp (hT_def ▸ (Finset.mem_filter.mp hh).1)).1 i0
          rcases hw with rfl | rfl
          · rcases hw_eq with rfl | rfl
            · have hs1 : s0 = 1 := by
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh_i0
                rcases hh0_nz i0 with h0i | h0i <;> rcases hw0_i0 with w0i | w0i <;> simp [s0, h0i, w0i] at hh_i0 ⊢
              right; right; left; simp [w_match, hs1]
            · have hs1 : s0 = 1 := by
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh_i0
                rcases hh0_nz i0 with h0i | h0i <;> rcases hw0_i0 with w0i | w0i <;> simp [s0, h0i, w0i] at hh_i0 ⊢
              right; right; right; simp [w_match, hs1]
          · rcases hw_eq with rfl | rfl
            · have hsm1 : s0 = -1 := by
                simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hh_i0
                rcases hh0_nz i0 with h0i | h0i <;> rcases hw0_i0 with w0i | w0i <;> simp [s0, h0i, w0i] at hh_i0 ⊢
              right; right; left; ext i; simp [w_match, hsm1]
            · have hsm1 : s0 = -1 := by
                simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hh_i0
                rcases hh0_nz i0 with h0i | h0i <;> rcases hw0_i0 with w0i | w0i <;> simp [s0, h0i, w0i] at hh_i0 ⊢
              right; right; right; ext i; simp [w_match, hsm1]
      exact le_trans (Finset.card_le_card hsub4) (by
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
        refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
        simp)
    · rw [Finset.not_nonempty_iff_eq_empty] at h3ne
      have hsub2 : W7 ⊆ {h0, -h0} := by
        intro h hh
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hdiff h hh with rfl | rfl | ⟨w, hw, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [h3ne] at hw; exact absurd hw (Finset.notMem_empty _)
      exact le_trans (Finset.card_le_card hsub2) (le_trans (Finset.card_insert_le _ _) (by simp))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty]; omega

/-- Helper: any 5 distinct weight-5 vectors in `Fin 6 → ZMod 2` are linearly independent, so any
injective additive map `Φ : (Fin 4 → ZMod 2) → (Fin 6 → ZMod 2)` hits at most `4` weight-5 vectors. -/
theorem mod2_rank4_wt5_card_le_four (Φ : (Fin 4 → ZMod 2) → (Fin 6 → ZMod 2))
    (hΦ_inj : Function.Injective Φ) (hΦ_add : ∀ c d, Φ (c + d) = Φ c + Φ d) :
    (Finset.univ.filter fun c : Fin 4 → ZMod 2 =>
      (Finset.univ.filter fun i : Fin 6 => Φ c i = 1).card = 5).card ≤ 4 := by
  classical
  let W5 := Finset.univ.filter fun c : Fin 4 → ZMod 2 =>
    (Finset.univ.filter fun i : Fin 6 => Φ c i = 1).card = 5
  by_contra hgt; push Not at hgt
  -- Each `c ∈ W5` has a unique zero coordinate `z c : Fin 6`!
  have hz_ex : ∀ c ∈ W5, ∃! j : Fin 6, Φ c j = 0 := by
    intro c hc
    have hc5 := (Finset.mem_filter.mp hc).2
    let S0 := Finset.univ.filter fun i : Fin 6 => Φ c i = 0
    have hpart : (Finset.univ.filter fun i : Fin 6 => Φ c i = 1).card + S0.card = 6 := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin 6 => Φ c i = 1) S0 :=
        Finset.disjoint_filter.mpr fun i _ h1 h0 => by rw [h1] at h0; exact absurd h0 (by decide)
      have hunion : (Finset.univ.filter fun i : Fin 6 => Φ c i = 1) ∪ S0 = Finset.univ := by
        ext i; simp only [S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases zmod2_cases (Φ c i) with h0 | h1; exact Or.inr h0; exact Or.inl h1
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hS0_1 : S0.card = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hS0_1
    have hj_S0 : j ∈ S0 := by rw [hj]; exact Finset.mem_singleton_self j
    refine ⟨j, (Finset.mem_filter.mp hj_S0).2, fun k hk => ?_⟩
    have hk_mem : k ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    rw [hj, Finset.mem_singleton] at hk_mem; exact hk_mem
  -- Pick 5 distinct elements of `W5`!
  have hW5_ge5 : 5 ≤ W5.card := by change 4 < W5.card at hgt; omega
  obtain ⟨T, hTW5, hTcard⟩ := Finset.exists_subset_card_eq hW5_ge5
  let eT : Fin 5 ↪ Fin 4 → ZMod 2 := (T.equivFinOfCardEq hTcard).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let f : Fin 5 → Fin 4 → ZMod 2 := fun k => eT k
  have hf_mem : ∀ k : Fin 5, f k ∈ W5 := fun k => hTW5 (T.equivFinOfCardEq hTcard |>.symm k).2
  have hf_inj : Function.Injective f := eT.injective
  let z : Fin 5 → Fin 6 := fun k => Classical.choose (hz_ex (f k) (hf_mem k))
  have hz_zero : ∀ k : Fin 5, Φ (f k) (z k) = 0 := fun k => (Classical.choose_spec (hz_ex (f k) (hf_mem k))).1
  have hz_one : ∀ (k : Fin 5) (i : Fin 6), i ≠ z k → Φ (f k) i = 1 := fun k i hne => by
    rcases zmod2_cases (Φ (f k) i) with h0 | h1
    · exact absurd ((Classical.choose_spec (hz_ex (f k) (hf_mem k))).2 i h0) hne
    · exact h1
  have hz_inj : Function.Injective z := by
    intro k1 k2 hzk
    apply hf_inj; apply hΦ_inj; funext i
    by_cases hi : i = z k1
    · rw [hi, hz_zero k1, hzk, hz_zero k2]
    · rw [hz_one k1 i hi, hz_one k2 i (by rwa [← hzk])]
  -- There is a 6th index `j* : Fin 6` NOT in `range z`!
  have hj_ex : ∃ j : Fin 6, ∀ k : Fin 5, z k ≠ j := by
    by_contra hall; push Not at hall
    have hsurj : Function.Surjective z := fun j => hall j
    have hle := Fintype.card_le_of_surjective z hsurj
    simp at hle
  obtain ⟨jstar, hjstar⟩ := hj_ex
  -- Therefore `f 0 .. f 4` are `ZMod 2`-linearly independent in `Fin 4 → ZMod 2` (impossible: dim = 4 < 5)!
  have hli : LinearIndependent (ZMod 2) f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hΦ_sum : ∀ s : Finset (Fin 5), Φ (∑ k ∈ s, g k • f k) = ∑ k ∈ s, g k • Φ (f k) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 : Φ 0 + Φ 0 = Φ 0 := by rw [← hΦ_add, add_zero]
        have hself : Φ 0 + Φ 0 = 0 := by funext i; exact CharTwo.add_self_eq_zero _
        rw [hself] at h0; exact h0.symm
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, hΦ_add, ih]; congr 1
        rcases zmod2_cases (g a) with h0 | h1
        · rw [h0, zero_smul, zero_smul]
          have h0' : Φ 0 + Φ 0 = Φ 0 := by rw [← hΦ_add, add_zero]
          have hself : Φ 0 + Φ 0 = 0 := by funext i; exact CharTwo.add_self_eq_zero _
          rw [hself] at h0'; exact h0'.symm
        · rw [h1, one_smul, one_smul]
    have hΦ0 : ∑ k : Fin 5, g k • Φ (f k) = 0 := by
      rw [← hΦ_sum, hg]
      have h0 : Φ 0 + Φ 0 = Φ 0 := by rw [← hΦ_add, add_zero]
      have hself : Φ 0 + Φ 0 = 0 := by funext i; exact CharTwo.add_self_eq_zero _
      rw [hself] at h0; exact h0.symm
    have hsum_g : ∑ k : Fin 5, g k = 0 := by
      have h := congrFun hΦ0 jstar
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      simpa [hz_one _ jstar (hjstar _).symm] using h
    intro k
    have hk := congrFun hΦ0 (z k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : (∑ l : Fin 5, g l * Φ (f l) (z k)) = (∑ l : Fin 5, g l) - g k := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hz_zero k, mul_zero, zero_add]
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ k), add_sub_cancel_left]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hne : z k ≠ z l := fun heq => (Finset.mem_erase.mp hl).1 (hz_inj heq).symm
      rw [hz_one l (z k) hne, mul_one]
    rw [h1, hsum_g, zero_sub] at hk
    exact neg_eq_zero.mp hk
  have hle4 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hle4
  omega

/-- **Corollary 4A.1 (`rank4_supp6_has_two_wt3`):**
For `v : Fin 6 → ℕ` with greedy odd basis `h : Fin 4 → Fin 6 → ℤ` and `δ ≥ 4` satisfying
`δ < O(v)-sum - E(v)-sum`, the first two greedy weights MUST both be `3` (`s₀ = s₁ = 3`). -/
theorem rank4_supp6_has_two_wt3 {v : Fin 6 → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin 4 → Fin 6 → ℤ}
    (hh_O : ∀ k : Fin 4, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin 4) (x : Fin 6 → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    {δ : ℝ} (hδ4 : 4 ≤ δ)
    (hriesz : δ <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) :
    l1Weight (h 0) = 3 ∧ l1Weight (h 1) = 3 := by
  generalize hO_def : (ternaryRels v).filter (fun z => Odd (l1Weight z)) = O at hh_O hh_span hh_greedy hriesz
  generalize hE_def : (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) = E at hriesz
  classical
  have hmemO : ∀ x, x ∈ O ↔ x ∈ ternaryRels v ∧ Odd (l1Weight x) := fun x => by rw [← hO_def, Finset.mem_filter]
  let O3 := O.filter (fun z => l1Weight z = 3)
  let O5 := O.filter (fun z => l1Weight z = 5)
  have hO_wt : ∀ x ∈ O, l1Weight x = 3 ∨ l1Weight x = 5 := fun x hx => by
    have hr := (hmemO x).mp hx |>.1
    have ho := (hmemO x).mp hx |>.2
    have hne : x ≠ 0 := by intro h0; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    have hge3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hr hne
    have hle6 : l1Weight x ≤ 6 := l1Weight_le_n (mem_ternaryBox.mpr (mem_ternaryRels.mp hr).1)
    rcases ho with ⟨m, hm⟩; omega
  -- Bound `O5.card ≤ 8` via `exists_mod2_param_of_rat_li` + `mod2_rank4_wt5_card_le_four`!
  obtain ⟨Φ, hΦ_inj, hΦ_add, _, hΦ_mem, _⟩ := exists_mod2_param_of_rat_li (by omega : 4 ≤ 6) hh_li
  let W5c := Finset.univ.filter fun c : Fin 4 → ZMod 2 =>
    (Finset.univ.filter fun i : Fin 6 => Φ c i = 1).card = 5
  have hW5_le : W5c.card ≤ 4 := mod2_rank4_wt5_card_le_four Φ hΦ_inj hΦ_add
  have hO5_le : O5.card ≤ 8 := by
    have hmap : ∀ x ∈ O5, suppVec x ∈ W5c.image Φ := fun x hx => by
      have hxO : x ∈ O := (Finset.mem_filter.mp hx).1
      have hx5 : l1Weight x = 5 := (Finset.mem_filter.mp hx).2
      obtain ⟨c, hc⟩ := hΦ_mem x (hh_span x hxO)
      refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hc⟩
      have hb := mem_ternaryBox.mpr (mem_ternaryRels.mp ((hmemO x).mp hxO).1).1
      have hset : (Finset.univ.filter fun i : Fin 6 => Φ c i = 1) = supp x := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc]
        rw [← suppVec_ne_zero_iff_mem_supp hb i]
        rcases zmod2_cases (suppVec x i) with h | h <;> simp [h]
      rw [hset, supp_card_eq_l1Weight hb, hx5]
    have hle := card_le_two_mul_of_fibers O5 (W5c.image Φ) suppVec hmap fun b _ => by
      by_cases hne : (O5.filter fun x => suppVec x = b).Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hsub : (O5.filter fun x => suppVec x = b) ⊆ {x0, -x0} := by
          intro x hx
          have hx' := Finset.mem_filter.mp hx
          have hx0' := Finset.mem_filter.mp hx0
          have hx_O : x ∈ O := (Finset.mem_filter.mp hx'.1).1
          have hx0_O : x0 ∈ O := (Finset.mem_filter.mp hx0'.1).1
          have hmemx : x ∈ ternaryRels v := ((hmemO x).mp hx_O).1
          have hmem0 : x0 ∈ ternaryRels v := ((hmemO x0).mp hx0_O).1
          have hx_wt5 : l1Weight x = 5 := (Finset.mem_filter.mp hx'.1).2
          have heq := ternary_odd_same_supp_eq_or_neg hv_pos hv_inj hmemx hmem0
            (by rw [hx_wt5]) (hx'.2.trans hx0'.2.symm)
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact heq
        exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty]; omega
    have himg : (W5c.image Φ).card ≤ W5c.card := Finset.card_image_le
    omega
  -- If `¬(l1Weight (h 0) = 3 ∧ l1Weight (h 1) = 3)`, then `l1Weight (h 1) ≠ 3`, so `O3.card ≤ 2`!
  by_contra hnot
  have hh1_gt : 3 < l1Weight (h 1) := by
    have h0_3 : l1Weight (h 0) = 3 ∨ l1Weight (h 0) = 5 := hO_wt (h 0) (hh_O 0)
    have h1_3 : l1Weight (h 1) = 3 ∨ l1Weight (h 1) = 5 := hO_wt (h 1) (hh_O 1)
    have hle := hh_mono 0 1 (by decide)
    omega
  have hO3_le : O3.card ≤ 2 := by
    have hsub : O3 ⊆ {h 0, -h 0} := by
      intro x hx
      have hxO := (Finset.mem_filter.mp hx).1
      have hx3 := (Finset.mem_filter.mp hx).2
      have hx_span : vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 1 => vecQ (h ⟨k.1, by omega⟩)) := by
        by_contra hnotsp
        have hle := hh_greedy 1 x hxO hnotsp
        omega
      rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
      obtain ⟨c, hc⟩ := hx_span
      have hxeq : ∀ i : Fin 6, (x i : ℚ) = c 0 * (h 0 i : ℚ) := fun i => by
        have hi := congrFun hc i
        simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, vecQ] at hi
        exact hi.symm
      -- Since `x, h 0 ∈ {-1, 0, 1}^6` and `x ≠ 0`, `c 0 = 1 ∨ c 0 = -1`!
      have hi0_ex : ∃ i0 : Fin 6, x i0 ≠ 0 := by
        by_contra hall; push Not at hall
        have hx0 : x = 0 := funext hall
        rw [hx0, l1Weight_zero] at hx3; omega
      obtain ⟨i0, hi0⟩ := hi0_ex
      have hx_i0 : x i0 = 1 ∨ x i0 = -1 := by
        rcases (mem_ternaryRels.mp ((hmemO x).mp hxO).1).1 i0 with h' | h' | h'
        · exact Or.inr h'
        · exact absurd h' hi0
        · exact Or.inl h'
      have hh_i0 : h 0 i0 = 1 ∨ h 0 i0 = -1 := by
        have heq0 := hxeq i0
        rcases (mem_ternaryRels.mp ((hmemO (h 0)).mp (hh_O 0)).1).1 i0 with h' | h' | h'
        · exact Or.inr h'
        · rw [h', Int.cast_zero, mul_zero] at heq0
          exact absurd (Int.cast_eq_zero.mp heq0) hi0
        · exact Or.inl h'
      have hc0 : c 0 = 1 ∨ c 0 = -1 := by
        have heq0 := hxeq i0
        rcases hx_i0 with hx1 | hx1 <;> rcases hh_i0 with hh1 | hh1 <;>
          simp [hx1, hh1] at heq0 <;> [left; right; right; left] <;> linarith
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hc0 with hc1 | hc1
      · left; funext i; have := hxeq i; rw [hc1, one_mul] at this; exact_mod_cast this
      · right; funext i; have := hxeq i; rw [hc1, neg_one_mul] at this
        simp only [Pi.neg_apply]; exact_mod_cast this
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
  have hO_split :
      (∑ x ∈ O, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) =
      (O3.card : ℝ) * ((δ + 3) / 8) + (O5.card : ℝ) * ((δ + 5) / 32) := by
    have hdisj : Disjoint O3 O5 := Finset.disjoint_filter.mpr fun x _ h3 h5 => by omega
    have hunion : O3 ∪ O5 = O := by
      ext x; simp only [O3, O5, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx; rcases hO_wt x hx with h3 | h5; exact Or.inl ⟨hx, h3⟩; exact Or.inr ⟨hx, h5⟩
    rw [← hunion, Finset.sum_union hdisj]
    have h3 : (∑ x ∈ O3, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) = (O3.card : ℝ) * ((δ + 3) / 8) := by
      have hcongr : ∑ x ∈ O3, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x = ∑ _x ∈ O3, (δ + 3) / 8 :=
        Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]; norm_num
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have h5 : (∑ x ∈ O5, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) = (O5.card : ℝ) * ((δ + 5) / 32) := by
      have hcongr : ∑ x ∈ O5, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x = ∑ _x ∈ O5, (δ + 5) / 32 :=
        Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]; norm_num
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [h3, h5]
  have hE_nn : 0 ≤ ∑ x ∈ E, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x :=
    Finset.sum_nonneg fun x _ => by positivity
  have hO3R : (O3.card : ℝ) ≤ 2 := by exact_mod_cast hO3_le
  have hO5R : (O5.card : ℝ) ≤ 8 := by exact_mod_cast hO5_le
  nlinarith

/-- **Corollary 4A.2 (`rank4_supp7_has_two_wt3_eighteen`):**
For `v : Fin 7 → ℕ` with greedy odd basis `h : Fin 4 → Fin 7 → ℤ` and `δ ≥ 8956 / 1000` (`k = 19`)
satisfying `δ < O(v)-sum - E(v)-sum`, `f2_odd_weight_sum_mod4` excludes `(N₁, N₃, N₅, N₇) = (0, 1, 7, 0)`
and forces `l1Weight (h 0) = 3 ∧ l1Weight (h 1) = 3`. -/
theorem rank4_supp7_has_two_wt3_eighteen {v : Fin 7 → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h : Fin 4 → Fin 7 → ℤ}
    (hh_O : ∀ k : Fin 4, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (_hh_mono : ∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin 4) (x : Fin 7 → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    {δ : ℝ} (hδ : (8956 : ℝ) / 1000 ≤ δ)
    (hriesz : δ <
      (∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) :
    l1Weight (h 0) = 3 ∧ l1Weight (h 1) = 3 := by
  generalize hO_def : (ternaryRels v).filter (fun z => Odd (l1Weight z)) = O at hh_O hh_span hh_greedy hriesz
  generalize hE_def : (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) = E at hriesz
  classical
  have hmemO : ∀ x, x ∈ O ↔ x ∈ ternaryRels v ∧ Odd (l1Weight x) := fun x => by rw [← hO_def, Finset.mem_filter]
  let O3 := O.filter (fun z => l1Weight z = 3)
  let O5 := O.filter (fun z => l1Weight z = 5)
  let O7 := O.filter (fun z => l1Weight z = 7)
  have hO_wt : ∀ x ∈ O, l1Weight x = 3 ∨ l1Weight x = 5 ∨ l1Weight x = 7 := fun x hx => by
    have hr := ((hmemO x).mp hx).1
    have ho := ((hmemO x).mp hx).2
    have hne : x ≠ 0 := by intro h0; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    have hge3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hr hne
    have hle7 : l1Weight x ≤ 7 := l1Weight_le_n (mem_ternaryBox.mpr (mem_ternaryRels.mp hr).1)
    rcases ho with ⟨m, hm⟩; omega
  obtain ⟨Φ, hΦ_inj, hΦ_add, _, hΦ_mem, _⟩ := exists_mod2_param_of_rat_li (by omega : 4 ≤ 7) hh_li
  obtain ⟨c0, hc0_eq⟩ := hΦ_mem (h 0) (hh_span (h 0) (hh_O 0))
  have hc0_odd : mod2Parity (Φ c0) = 1 := by
    rw [hc0_eq, mod2Parity_eq_one_iff_odd (mem_ternaryBox.mpr (mem_ternaryRels.mp ((hmemO (h 0)).mp (hh_O 0)).1).1)]
    exact ((hmemO (h 0)).mp (hh_O 0)).2
  obtain ⟨hOc8, hmod4⟩ := f2_odd_weight_sum_mod4 Φ hΦ_add hc0_odd
  let Oc := Finset.univ.filter fun c : Fin 4 → ZMod 2 => mod2Parity (Φ c) = 1
  let wtF : (Fin 4 → ZMod 2) → ℕ := fun c => (Finset.univ.filter fun i : Fin 7 => Φ c i = 1).card
  let C1 := Oc.filter fun c => wtF c = 1
  let C3 := Oc.filter fun c => wtF c = 3
  let C5 := Oc.filter fun c => wtF c = 5
  let C7 := Oc.filter fun c => wtF c = 7
  have hwtF_odd : ∀ c ∈ Oc, wtF c = 1 ∨ wtF c = 3 ∨ wtF c = 5 ∨ wtF c = 7 := fun c hc => by
    have hpar : mod2Parity (Φ c) = 1 := (Finset.mem_filter.mp hc).2
    have hcast : (wtF c : ZMod 2) = mod2Parity (Φ c) := by
      unfold wtF mod2Parity
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases zmod2_cases (Φ c i) with h | h <;> simp [h]
    have hodd : Odd (wtF c) := by
      by_contra hnot; rw [Nat.not_odd_iff_even] at hnot
      rcases hnot with ⟨m, hm⟩
      have h20 : (2 : ZMod 2) = 0 := by decide
      have h0 : ((m + m : ℕ) : ZMod 2) = 0 := by
        rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat, h20, zero_mul]
      rw [hm, h0] at hcast; rw [hpar] at hcast; exact absurd hcast (by decide)
    have hle7 : wtF c ≤ 7 := le_trans (Finset.card_filter_le _ _) (by simp)
    rcases hodd with ⟨m, hm⟩; omega
  have hC_sum_card : C1.card + C3.card + C5.card + C7.card = 8 := by
    have hd13 : Disjoint C1 C3 := Finset.disjoint_filter.mpr fun _ _ a b => by omega
    have hd13_5 : Disjoint (C1 ∪ C3) C5 := Finset.disjoint_left.mpr fun c hc h5 => by
      simp only [Finset.mem_union, C1, C3, C5, Finset.mem_filter] at hc h5; omega
    have hd135_7 : Disjoint (C1 ∪ C3 ∪ C5) C7 := Finset.disjoint_left.mpr fun c hc h7 => by
      simp only [Finset.mem_union, C1, C3, C5, C7, Finset.mem_filter] at hc h7; omega
    have hu : C1 ∪ C3 ∪ C5 ∪ C7 = Oc := by
      ext c; simp only [C1, C3, C5, C7, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hc; rcases hwtF_odd c hc with h1 | h3 | h5 | h7
        · exact Or.inl (Or.inl (Or.inl ⟨hc, h1⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hc, h3⟩))
        · exact Or.inl (Or.inr ⟨hc, h5⟩)
        · exact Or.inr ⟨hc, h7⟩
    rw [← Finset.card_union_of_disjoint hd13, ← Finset.card_union_of_disjoint hd13_5,
      ← Finset.card_union_of_disjoint hd135_7, hu, hOc8]
  have hC_wt_sum : ∑ c ∈ Oc, wtF c = 1 * C1.card + 3 * C3.card + 5 * C5.card + 7 * C7.card := by
    have hd13 : Disjoint C1 C3 := Finset.disjoint_filter.mpr fun _ _ a b => by omega
    have hd13_5 : Disjoint (C1 ∪ C3) C5 := Finset.disjoint_left.mpr fun c hc h5 => by
      simp only [Finset.mem_union, C1, C3, C5, Finset.mem_filter] at hc h5; omega
    have hd135_7 : Disjoint (C1 ∪ C3 ∪ C5) C7 := Finset.disjoint_left.mpr fun c hc h7 => by
      simp only [Finset.mem_union, C1, C3, C5, C7, Finset.mem_filter] at hc h7; omega
    have hu : C1 ∪ C3 ∪ C5 ∪ C7 = Oc := by
      ext c; simp only [C1, C3, C5, C7, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hc; rcases hwtF_odd c hc with h1 | h3 | h5 | h7
        · exact Or.inl (Or.inl (Or.inl ⟨hc, h1⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hc, h3⟩))
        · exact Or.inl (Or.inr ⟨hc, h5⟩)
        · exact Or.inr ⟨hc, h7⟩
    rw [← hu, Finset.sum_union hd135_7, Finset.sum_union hd13_5, Finset.sum_union hd13]
    have h1 : ∑ c ∈ C1, wtF c = 1 * C1.card := by
      rw [Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2, Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : ∑ c ∈ C3, wtF c = 3 * C3.card := by
      rw [Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2, Finset.sum_const, smul_eq_mul, mul_comm]
    have h5 : ∑ c ∈ C5, wtF c = 5 * C5.card := by
      rw [Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2, Finset.sum_const, smul_eq_mul, mul_comm]
    have h7 : ∑ c ∈ C7, wtF c = 7 * C7.card := by
      rw [Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1, h3, h5, h7]
  -- `O5.card ≤ 2 * C5.card` via `ternary_odd_same_supp_eq_or_neg`!
  have hO5_le : O5.card ≤ 2 * C5.card := by
    have hmap : ∀ x ∈ O5, suppVec x ∈ C5.image Φ := fun x hx => by
      have hxO : x ∈ O := (Finset.mem_filter.mp hx).1
      have hx5 : l1Weight x = 5 := (Finset.mem_filter.mp hx).2
      obtain ⟨c, hc⟩ := hΦ_mem x (hh_span x hxO)
      have hb := mem_ternaryBox.mpr (mem_ternaryRels.mp ((hmemO x).mp hxO).1).1
      have hpar : mod2Parity (Φ c) = 1 := by
        rw [hc, mod2Parity_eq_one_iff_odd hb]; exact ((hmemO x).mp hxO).2
      have hset : (Finset.univ.filter fun i : Fin 7 => Φ c i = 1) = supp x := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc]
        rw [← suppVec_ne_zero_iff_mem_supp hb i]
        rcases zmod2_cases (suppVec x i) with h | h <;> simp [h]
      refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar⟩, ?_⟩, hc⟩
      change (Finset.univ.filter fun i : Fin 7 => Φ c i = 1).card = 5
      rw [hset, supp_card_eq_l1Weight hb, hx5]
    have hle := card_le_two_mul_of_fibers O5 (C5.image Φ) suppVec hmap fun b _ => by
      by_cases hne : (O5.filter fun x => suppVec x = b).Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hsub : (O5.filter fun x => suppVec x = b) ⊆ {x0, -x0} := by
          intro x hx
          have hx' := Finset.mem_filter.mp hx
          have hx0' := Finset.mem_filter.mp hx0
          have hx_O : x ∈ O := (Finset.mem_filter.mp hx'.1).1
          have hx0_O : x0 ∈ O := (Finset.mem_filter.mp hx0'.1).1
          have hmemx : x ∈ ternaryRels v := ((hmemO x).mp hx_O).1
          have hmem0 : x0 ∈ ternaryRels v := ((hmemO x0).mp hx0_O).1
          have hx_wt5 : l1Weight x = 5 := (Finset.mem_filter.mp hx'.1).2
          have heq := ternary_odd_same_supp_eq_or_neg hv_pos hv_inj hmemx hmem0
            (by rw [hx_wt5]) (hx'.2.trans hx0'.2.symm)
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact heq
        exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty]; omega
    have himg : (C5.image Φ).card ≤ C5.card := Finset.card_image_le
    omega
  have hO_split :
      (∑ x ∈ O, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) =
      (O3.card : ℝ) * ((δ + 3) / 8) + (O5.card : ℝ) * ((δ + 5) / 32) + (O7.card : ℝ) * ((δ + 7) / 128) := by
    have hd35 : Disjoint O3 O5 := Finset.disjoint_filter.mpr fun _ _ a b => by omega
    have hd35_7 : Disjoint (O3 ∪ O5) O7 := Finset.disjoint_left.mpr fun x hx h7 => by
      simp only [Finset.mem_union, O3, O5, O7, Finset.mem_filter] at hx h7; omega
    have hu : O3 ∪ O5 ∪ O7 = O := by
      ext x; simp only [O3, O5, O7, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hx; rcases hO_wt x hx with h3 | h5 | h7
        · exact Or.inl (Or.inl ⟨hx, h3⟩)
        · exact Or.inl (Or.inr ⟨hx, h5⟩)
        · exact Or.inr ⟨hx, h7⟩
    rw [← hu, Finset.sum_union hd35_7, Finset.sum_union hd35]
    have h3 : ∑ x ∈ O3, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x = (O3.card : ℝ) * ((δ + 3) / 8) := by
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]; norm_num
    have h5 : ∑ x ∈ O5, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x = (O5.card : ℝ) * ((δ + 5) / 32) := by
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]; norm_num
    have h7 : ∑ x ∈ O7, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x = (O7.card : ℝ) * ((δ + 7) / 128) := by
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const, nsmul_eq_mul]; norm_num
    rw [h3, h5, h7]
  have hE_nn : 0 ≤ ∑ x ∈ E, (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x :=
    Finset.sum_nonneg fun x _ => by positivity
  by_contra hnot
  by_cases hh0_3 : l1Weight (h 0) = 3
  · have hh1_gt : 3 < l1Weight (h 1) := by
      have h1_w := hO_wt (h 1) (hh_O 1); omega
    have hO3_le : O3.card ≤ 2 := by
      have hsub : O3 ⊆ {h 0, -h 0} := by
        intro x hx
        have hxO := (Finset.mem_filter.mp hx).1
        have hx3 := (Finset.mem_filter.mp hx).2
        have hx_span : vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 1 => vecQ (h ⟨k.1, by omega⟩)) := by
          by_contra hnotsp; have := hh_greedy 1 x hxO hnotsp; omega
        rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
        obtain ⟨c, hc⟩ := hx_span
        have hxeq : ∀ i : Fin 7, (x i : ℚ) = c 0 * (h 0 i : ℚ) := fun i => by
          have hi := congrFun hc i; simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, vecQ] at hi; exact hi.symm
        obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 7, x i0 ≠ 0 := by
          by_contra hall; push Not at hall; have hx0 : x = 0 := funext hall; rw [hx0, l1Weight_zero] at hx3; omega
        have hx_i0 : x i0 = 1 ∨ x i0 = -1 := by
          rcases (mem_ternaryRels.mp ((hmemO x).mp hxO).1).1 i0 with h' | h' | h'
          · exact Or.inr h'
          · exact absurd h' hi0
          · exact Or.inl h'
        have hh_i0 : h 0 i0 = 1 ∨ h 0 i0 = -1 := by
          have heq0 := hxeq i0
          rcases (mem_ternaryRels.mp ((hmemO (h 0)).mp (hh_O 0)).1).1 i0 with h' | h' | h'
          · exact Or.inr h'
          · rw [h', Int.cast_zero, mul_zero] at heq0; exact absurd (Int.cast_eq_zero.mp heq0) hi0
          · exact Or.inl h'
        have hc0 : c 0 = 1 ∨ c 0 = -1 := by
          have heq0 := hxeq i0
          rcases hx_i0 with hx1 | hx1 <;> rcases hh_i0 with hh1 | hh1 <;>
            simp [hx1, hh1] at heq0 <;> [left; right; right; left] <;> linarith
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hc0 with hc1 | hc1
        · left; funext i; have := hxeq i; rw [hc1, one_mul] at this; exact_mod_cast this
        · right; funext i; have := hxeq i; rw [hc1, neg_one_mul] at this
          simp only [Pi.neg_apply]; exact_mod_cast this
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
    have hO7_le : O7.card ≤ 4 := by
      have hW3 : ((ternaryRels v).filter (fun z => l1Weight z = 3)) = O3 := by
        ext x; simp only [O3, Finset.mem_filter, hmemO]
        exact ⟨fun ⟨h1, h3⟩ => ⟨⟨h1, by rw [h3]; exact ⟨1, rfl⟩⟩, h3⟩, fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩⟩
      have hW7 : ((ternaryRels v).filter (fun z => l1Weight z = 7)) = O7 := by
        ext x; simp only [O7, Finset.mem_filter, hmemO]
        exact ⟨fun ⟨h1, h7⟩ => ⟨⟨h1, by rw [h7]; exact ⟨3, rfl⟩⟩, h7⟩, fun ⟨⟨h1, _⟩, h7⟩ => ⟨h1, h7⟩⟩
      rw [← hW7]; exact ternary_wt7_card_le hv_pos hv_inj (by rw [hW3]; exact hO3_le)
    -- Also `c0 ∈ C3`, so `1 ≤ C3.card`!
    have hC3_pos : 1 ≤ C3.card := by
      refine Finset.card_pos.mpr ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0_odd⟩, ?_⟩⟩
      have hb := mem_ternaryBox.mpr (mem_ternaryRels.mp ((hmemO (h 0)).mp (hh_O 0)).1).1
      have hset : (Finset.univ.filter fun i : Fin 7 => Φ c0 i = 1) = supp (h 0) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc0_eq]
        rw [← suppVec_ne_zero_iff_mem_supp hb i]
        rcases zmod2_cases (suppVec (h 0) i) with h' | h' <;> simp [h']
      change (Finset.univ.filter fun i : Fin 7 => Φ c0 i = 1).card = 3
      rw [hset, supp_card_eq_l1Weight hb, hh0_3]
    -- By `hmod4`, `C5.card ≤ 6` (since `C5.card = 7` forces `C1=0, C3=1, C7=0`, giving sum `38` not div by 4)!
    have hC5_le6 : C5.card ≤ 6 := by
      by_contra hgt6; push Not at hgt6
      have hC1_0 : C1.card = 0 := by omega
      have hC3_1 : C3.card = 1 := by omega
      have hC5_7 : C5.card = 7 := by omega
      have hC7_0 : C7.card = 0 := by omega
      rw [hC_wt_sum, hC1_0, hC3_1, hC5_7, hC7_0] at hmod4
      norm_num at hmod4
    have hO3R : (O3.card : ℝ) ≤ 2 := by exact_mod_cast hO3_le
    have hO5R : (O5.card : ℝ) ≤ 12 := by exact_mod_cast (show O5.card ≤ 12 by omega)
    have hO7R : (O7.card : ℝ) ≤ 4 := by exact_mod_cast hO7_le
    nlinarith only [hriesz, hO_split, hE_nn, hO3R, hO5R, hO7R, hδ]
  · -- `l1Weight (h 0) ≠ 3`: then `O3 = ∅` (`O3.card = 0`), `O5.card ≤ 16`, `O7.card ≤ 4` ⇒ contradiction!
    have hO3_0 : O3.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hxO := (Finset.mem_filter.mp hx).1
      have hx3 := (Finset.mem_filter.mp hx).2
      have hnotsp : vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin 0 => vecQ (h ⟨k.1, by omega⟩)) := by
        have hbot : Submodule.span ℚ (Set.range fun k : Fin 0 => vecQ (h ⟨k.1, by omega⟩)) = ⊥ := by
          rw [Set.range_eq_empty_iff.mpr ⟨fun k => Fin.elim0 k⟩, Submodule.span_empty]
        rw [hbot, Submodule.mem_bot]
        intro hx0
        have hxZ : x = 0 := by funext i; have := congrFun hx0 i; dsimp [vecQ] at this; exact_mod_cast this
        rw [hxZ, l1Weight_zero] at hx3; omega
      have hle := hh_greedy 0 x hxO hnotsp
      have hw0 := hO_wt (h 0) (hh_O 0); omega
    have hO7_le : O7.card ≤ 4 := by
      have hW3 : ((ternaryRels v).filter (fun z => l1Weight z = 3)) = O3 := by
        ext x; simp only [O3, Finset.mem_filter, hmemO]
        exact ⟨fun ⟨h1, h3⟩ => ⟨⟨h1, by rw [h3]; exact ⟨1, rfl⟩⟩, h3⟩, fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩⟩
      have hW7 : ((ternaryRels v).filter (fun z => l1Weight z = 7)) = O7 := by
        ext x; simp only [O7, Finset.mem_filter, hmemO]
        exact ⟨fun ⟨h1, h7⟩ => ⟨⟨h1, by rw [h7]; exact ⟨3, rfl⟩⟩, h7⟩, fun ⟨⟨h1, _⟩, h7⟩ => ⟨h1, h7⟩⟩
      rw [← hW7]; exact ternary_wt7_card_le hv_pos hv_inj (by rw [hW3, hO3_0]; omega)
    have hO3R : (O3.card : ℝ) = 0 := by exact_mod_cast hO3_0
    have hO5R : (O5.card : ℝ) ≤ 16 := by exact_mod_cast (show O5.card ≤ 16 by omega)
    have hO7R : (O7.card : ℝ) ≤ 4 := by exact_mod_cast hO7_le
    nlinarith only [hriesz, hO_split, hE_nn, hO3R, hO5R, hO7R, hδ]

/-! ### Subsection 4.2: Exact `(r = 4, a = 5)` Classification (`252` Tuples + 2 Equal-Margin Centers) -/

/-- **Jacobi Complementary-Minor Duality in Codimension 1 (`det_saturated_codim1_eq`):**
For `h₀ : Fin 4 → Fin 5 → ℤ` linearly independent over `ℚ` and orthogonal to `vS : Fin 5 → ℕ`
(`hvS_pos`, `hvS_inj`), there exist a primitive positive injective integer vector `u : Fin 5 → ℕ`
proportional to `vS` AND a saturated integer basis `H : Fin 4 → Fin 5 → ℤ` of `u^⊥ ∩ ℤ^5` with:
1. `det(H Hᵀ) = ∑ j, (u j)^2`,
2. for ANY 4 linearly independent integer vectors `g : Fin 4 → Fin 5 → ℤ` in `span_ℝ h₀`,
   `∑ j, (u j)^2 ≤ det(g gᵀ)`,
3. `ternaryRels vS = ternaryRels u` and `speedGcd u = 1`. -/
theorem det_saturated_codim1_eq {vS : Fin 5 → ℕ}
    (hvS_pos : ∀ j, 0 < vS j) (hvS_inj : Function.Injective vS)
    {h0 : Fin 4 → Fin 5 → ℤ}
    (hh0_li : LinearIndependent ℚ (fun k => vecQ (h0 k)))
    (hh0_orth : ∀ k : Fin 4, ∑ j : Fin 5, h0 k j * (vS j : ℤ) = 0) :
    ∃ (u : Fin 5 → ℕ) (H : Fin 4 → Fin 5 → ℤ),
      (∀ j, 0 < u j) ∧ Function.Injective u ∧ speedGcd u = 1 ∧
      ternaryRels vS = ternaryRels u ∧
      LinearIndependent ℝ (fun k j => (H k j : ℝ)) ∧
      (∀ k : Fin 4, ∑ j : Fin 5, H k j * (u j : ℤ) = 0) ∧
      (∀ k : Fin 4, ∑ j : Fin 5, H k j * (vS j : ℤ) = 0) ∧
      ((Matrix.of fun k j => (H k j : ℝ)) * (Matrix.of fun k j => (H k j : ℝ))ᵀ).det =
        ∑ j : Fin 5, (u j : ℝ) ^ 2 ∧
      (∀ g : Fin 4 → Fin 5 → ℤ,
        LinearIndependent ℝ (fun k j => (g k j : ℝ)) →
        (∀ k : Fin 4, ∑ j : Fin 5, g k j * (vS j : ℤ) = 0) →
        ∑ j : Fin 5, (u j : ℝ) ^ 2 ≤
          ((Matrix.of fun k j => (g k j : ℝ)) * (Matrix.of fun k j => (g k j : ℝ))ᵀ).det) := by
  classical
  let H0 : Matrix (Fin 4) (Fin 5) ℤ := Matrix.of h0
  obtain ⟨W, hW_det, hW_zero⟩ := exists_unimodular_annihilating (by omega : 4 ≤ 5) H0
  have hW_sq : W.det * W.det = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hW_det with h1 | h1 <;> simp [h1]
  let Winv : Matrix (Fin 5) (Fin 5) ℤ := W.det • W.adjugate
  have hWWinv : W * Winv = 1 := by
    dsimp only [Winv]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hW_sq, one_smul]
  have hWinvW : Winv * W = 1 := by
    dsimp only [Winv]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hW_sq, one_smul]
  let uRaw : Fin 5 → ℤ := fun j => W j 0
  let H : Fin 4 → Fin 5 → ℤ := fun k j => Winv ⟨1 + k.1, by omega⟩ j
  have hH_orth_uRaw : ∀ k : Fin 4, ∑ j : Fin 5, H k j * uRaw j = 0 := fun k => by
    have h1 := congrFun (congrFun hWinvW ⟨1 + k.1, by omega⟩) 0
    simp only [Matrix.mul_apply, Matrix.one_apply] at h1
    have hne : (⟨1 + k.1, by omega⟩ : Fin 5) ≠ 0 := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    simpa [hne] using h1
  have huRaw_gcd1 : Finset.univ.gcd (fun j : Fin 5 => (uRaw j).natAbs) = 1 := by
    have h1 := congrFun (congrFun hWinvW 0) 0
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    set g := Finset.univ.gcd (fun j : Fin 5 => (uRaw j).natAbs)
    have hdvd : (g : ℤ) ∣ 1 := by
      rw [← h1]
      refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
      have hj : g ∣ (uRaw j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
      exact Int.natCast_dvd.mpr hj
    have hg1 : g ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
    exact Nat.eq_one_of_dvd_one hg1
  -- `uRaw ≠ 0` and `vS` is a nonzero rational multiple of `uRaw`!
  have huRaw_orth_H0 : ∀ k : Fin 4, ∑ j : Fin 5, h0 k j * uRaw j = 0 := fun k => by
    have h1 := hW_zero k ⟨0, by omega⟩
    simpa [H0, Matrix.mul_apply, uRaw] using h1
  have huRaw_ne : uRaw ≠ 0 := by
    intro h0
    have h1 := huRaw_gcd1
    have hzero : (fun j : Fin 5 => (uRaw j).natAbs) = fun _ => 0 := by funext j; rw [h0]; rfl
    rw [hzero] at h1
    have hz : (Finset.univ : Finset (Fin 5)).gcd (fun _ => 0) = 0 := by decide
    rw [hz] at h1; omega
  -- Both `uRaw` and `vS` lie in the 1-dim kernel of `H0 : Fin 4 → Fin 5 → ℚ`, so `vS = q • uRaw`!
  let H0Q : Matrix (Fin 4) (Fin 5) ℚ := H0.map Int.cast
  have hH0Q_rank : H0Q.rank = 4 := by
    rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col]
    have hcol : H0Qᵀ.col = fun k => vecQ (h0 k) := rfl
    rw [hcol, finrank_span_eq_card hh0_li, Fintype.card_fin]
  have hker_dim : Module.finrank ℚ (LinearMap.ker H0Q.mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker H0Q.mulVecLin
    rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin, hH0Q_rank] at hrn; omega
  have huRaw_ker : vecQ uRaw ∈ LinearMap.ker H0Q.mulVecLin := by
    rw [LinearMap.mem_ker]; funext k
    have h1 := huRaw_orth_H0 k
    have h2 : ((∑ j : Fin 5, h0 k j * uRaw j : ℤ) : ℚ) = 0 := by exact_mod_cast h1
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, H0Q, H0, vecQ] using h2
  have hvS_ker : (fun j => (vS j : ℚ)) ∈ LinearMap.ker H0Q.mulVecLin := by
    rw [LinearMap.mem_ker]; funext k
    have h1 := hh0_orth k
    have h2 : ((∑ j : Fin 5, h0 k j * (vS j : ℤ) : ℤ) : ℚ) = 0 := by exact_mod_cast h1
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, H0Q, H0] using h2
  have hspan_uRaw : Submodule.span ℚ {vecQ uRaw} = LinearMap.ker H0Q.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huRaw_ker)) ?_
    rw [hker_dim, finrank_span_singleton]
    intro h0; apply huRaw_ne; funext j; have := congrFun h0 j; dsimp [vecQ] at this; exact_mod_cast this
  have hvS_mem : (fun j => (vS j : ℚ)) ∈ Submodule.span ℚ {vecQ uRaw} := hspan_uRaw ▸ hvS_ker
  obtain ⟨q, hq_eq⟩ := Submodule.mem_span_singleton.mp hvS_mem
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hq_eq
    have h1 := congrFun hq_eq 0
    have h2 : (vS 0 : ℚ) = 0 := by simpa using h1.symm
    have h3 : vS 0 = 0 := Nat.cast_eq_zero.mp h2
    have := hvS_pos 0; omega
  -- Sign-align `uZ = sgn(q) • uRaw` so `uZ j > 0` for all `j`!
  let sgn : ℤ := if 0 < q then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let uZ : Fin 5 → ℤ := fun j => sgn * uRaw j
  let qPos : ℚ := (sgn : ℚ) * q
  have hqPos_pos : 0 < qPos := by
    dsimp [qPos, sgn]; split_ifs with h
    · simpa using h
    · have hlt : q < 0 := lt_of_le_of_ne (not_lt.mp h) hq_ne
      simp; linarith
  have hvS_eq_qPos : ∀ j : Fin 5, (vS j : ℚ) = qPos * (uZ j : ℚ) := fun j => by
    have hj := congrFun hq_eq j
    simp only [Pi.smul_apply, smul_eq_mul, vecQ] at hj
    dsimp only [qPos, uZ]; push_cast
    have hsgnQ : (sgn : ℚ) * (sgn : ℚ) = 1 := by exact_mod_cast hsgn_sq
    calc (vS j : ℚ) = q * (uRaw j : ℚ) := hj.symm
      _ = ((sgn : ℚ) * (sgn : ℚ)) * (q * (uRaw j : ℚ)) := by rw [hsgnQ, one_mul]
      _ = (sgn : ℚ) * q * ((sgn : ℚ) * (uRaw j : ℚ)) := by ring
  have huZ_pos : ∀ j : Fin 5, 0 < uZ j := fun j => by
    have h1 := hvS_eq_qPos j
    have hvpos : (0 : ℚ) < (vS j : ℚ) := Nat.cast_pos.mpr (hvS_pos j)
    have hupos : (0 : ℚ) < (uZ j : ℚ) := by nlinarith
    exact_mod_cast hupos
  let u : Fin 5 → ℕ := fun j => (uZ j).toNat
  have hu_cast : ∀ j : Fin 5, (u j : ℤ) = uZ j := fun j => Int.toNat_of_nonneg (le_of_lt (huZ_pos j))
  have hu_pos : ∀ j, 0 < u j := fun j => by have := huZ_pos j; have := hu_cast j; omega
  have hu_inj : Function.Injective u := fun j1 j2 heq => by
    apply hvS_inj
    have h1 := hvS_eq_qPos j1; have h2 := hvS_eq_qPos j2
    have heqZ : uZ j1 = uZ j2 := by rw [← hu_cast j1, ← hu_cast j2, heq]
    rw [heqZ, ← h2] at h1; exact_mod_cast h1
  have hu_gcd1 : speedGcd u = 1 := by
    unfold speedGcd
    have heq : (fun j : Fin 5 => u j) = fun j => (uRaw j).natAbs := by
      funext j
      have h1 : (u j : ℤ) = sgn * uRaw j := hu_cast j
      have h2 : (u j : ℤ).natAbs = (sgn * uRaw j).natAbs := congrArg Int.natAbs h1
      rw [Int.natAbs_natCast, Int.natAbs_mul] at h2
      have hs1 : sgn.natAbs = 1 := by dsimp [sgn]; split_ifs <;> decide
      rw [hs1, one_mul] at h2; exact h2
    change Finset.univ.gcd (fun j : Fin 5 => u j) = 1
    rw [heq]; exact huRaw_gcd1
  have hu_castQ : ∀ j : Fin 5, (uZ j : ℚ) = (u j : ℚ) := fun j => by exact_mod_cast (hu_cast j).symm
  have htern_eq : ternaryRels vS = ternaryRels u := by
    ext z; simp only [mem_ternaryRels]
    refine and_congr_right fun _ => ?_
    constructor <;> intro h0
    · have hQ : ∑ j : Fin 5, (z j : ℚ) * (vS j : ℚ) = 0 := by exact_mod_cast h0
      have hQ' : qPos * ∑ j : Fin 5, (z j : ℚ) * (uZ j : ℚ) = 0 := by
        rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun j _ => ?_).trans hQ
        rw [hvS_eq_qPos j]; ring
      have hQ0 : ∑ j : Fin 5, (z j : ℚ) * (u j : ℚ) = 0 := by
        have h1 := (mul_eq_zero.mp hQ').resolve_left (ne_of_gt hqPos_pos)
        simp_rw [hu_castQ] at h1; exact h1
      exact_mod_cast hQ0
    · have hQ : ∑ j : Fin 5, (z j : ℚ) * (uZ j : ℚ) = 0 := by
        have h' : ∑ j : Fin 5, (z j : ℚ) * (u j : ℚ) = 0 := by exact_mod_cast h0
        simp_rw [hu_castQ]; exact h'
      have hQ' : ∑ j : Fin 5, (z j : ℚ) * (vS j : ℚ) = 0 := by
        calc ∑ j : Fin 5, (z j : ℚ) * (vS j : ℚ)
            = qPos * ∑ j : Fin 5, (z j : ℚ) * (uZ j : ℚ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [hvS_eq_qPos j]; ring
          _ = 0 := by rw [hQ, mul_zero]
      exact_mod_cast hQ'
  have hH_orth_u : ∀ k : Fin 4, ∑ j : Fin 5, H k j * (u j : ℤ) = 0 := fun k => by
    simp_rw [hu_cast, uZ]
    calc ∑ j : Fin 5, H k j * (sgn * uRaw j) = sgn * ∑ j : Fin 5, H k j * uRaw j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hH_orth_uRaw k, mul_zero]
  have hH_orth_vS : ∀ k : Fin 4, ∑ j : Fin 5, H k j * (vS j : ℤ) = 0 := fun k => by
    have hQ : ∑ j : Fin 5, (H k j : ℚ) * (uZ j : ℚ) = 0 := by
      have h' : ((∑ j : Fin 5, H k j * (u j : ℤ) : ℤ) : ℚ) = 0 := by exact_mod_cast hH_orth_u k
      simpa [hu_cast] using h'
    have hQ' : ∑ j : Fin 5, (H k j : ℚ) * (vS j : ℚ) = 0 := by
      calc ∑ j : Fin 5, (H k j : ℚ) * (vS j : ℚ)
          = qPos * ∑ j : Fin 5, (H k j : ℚ) * (uZ j : ℚ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [hvS_eq_qPos j]; ring
        _ = 0 := by rw [hQ, mul_zero]
    exact_mod_cast hQ'
  -- **Jacobi's 2-line block-matrix determinant identity:** `det(H Hᵀ) = ∑ (u j)^2`!
  let e14 : Fin 1 ⊕ Fin 4 ≃ Fin 5 := finOneSumEquiv 4
  let Umat : Matrix (Fin 1) (Fin 5) ℝ := fun _ j => (u j : ℝ)
  let Hmat : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun k j => (H k j : ℝ)
  let Mblock : Matrix (Fin 1 ⊕ Fin 4) (Fin 5) ℝ := Matrix.of fun x j =>
    match x with | Sum.inl _ => (u j : ℝ) | Sum.inr k => (H k j : ℝ)
  let Msq : Matrix (Fin 5) (Fin 5) ℝ := Mblock.submatrix e14.symm id
  let WR : Matrix (Fin 5) (Fin 5) ℝ := W.map Int.cast
  -- Step A: `Msq * (Msq)ᵀ` is block diagonal `diag(∑ u_j^2, H Hᵀ)`!
  have hM_gram : (Msq * Msqᵀ).det = (∑ j : Fin 5, (u j : ℝ) ^ 2) * (Hmat * Hmatᵀ).det := by
    have hre : Msq * Msqᵀ = Matrix.reindex e14 e14
        (Matrix.fromBlocks (Umat * Umatᵀ) (0 : Matrix (Fin 1) (Fin 4) ℝ)
          (0 : Matrix (Fin 4) (Fin 1) ℝ) (Hmat * Hmatᵀ)) := by
      ext i1 i2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Msq, Matrix.submatrix_apply, id_eq,
        Matrix.reindex_apply]
      cases h1 : e14.symm i1 with
      | inl a =>
        cases h2 : e14.symm i2 with
        | inl b =>
          change ∑ j : Fin 5, (u j : ℝ) * (u j : ℝ) = ∑ j : Fin 5, (u j : ℝ) * (u j : ℝ)
          rfl
        | inr b =>
          simp only [Mblock, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          have h0 : ((∑ j : Fin 5, H b j * (u j : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hH_orth_u b
          simpa [Int.cast_sum, Int.cast_mul, mul_comm] using h0
      | inr a =>
        cases h2 : e14.symm i2 with
        | inl b =>
          simp only [Mblock, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          have h0 : ((∑ j : Fin 5, H a j * (u j : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hH_orth_u a
          simpa [Int.cast_sum, Int.cast_mul] using h0
        | inr b =>
          simp only [Mblock, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
            Matrix.transpose_apply, Hmat]
    rw [hre, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
    congr 1
    rw [Matrix.det_fin_one]
    change ∑ j : Fin 5, (u j : ℝ) * (u j : ℝ) = ∑ j : Fin 5, (u j : ℝ) ^ 2
    exact Finset.sum_congr rfl fun j _ => (sq _).symm
  -- Step B: `Msq * WR` is block upper-triangular with top-left `sgn * ∑ u_j^2` and bottom-right `I_4`!
  have hMW_det : |(Msq * WR).det| = ∑ j : Fin 5, (u j : ℝ) ^ 2 := by
    let topR : Matrix (Fin 1) (Fin 4) ℝ := fun _ k => ∑ j : Fin 5, (u j : ℝ) * (W j ⟨1 + k.1, by omega⟩ : ℝ)
    let topL : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => (sgn : ℝ) * ∑ j : Fin 5, (u j : ℝ) ^ 2
    have hre : Msq * WR = Matrix.reindex e14 e14
        (Matrix.fromBlocks topL topR (0 : Matrix (Fin 4) (Fin 1) ℝ) (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
      ext i1 i2
      simp only [Matrix.mul_apply, Msq, WR, Matrix.submatrix_apply, id_eq, Matrix.map_apply,
        Matrix.reindex_apply]
      cases h1 : e14.symm i1 with
      | inl a =>
        cases h2 : e14.symm i2 with
        | inl b =>
          have hi2 : i2 = 0 := by
            have := congrArg e14 h2; rw [Equiv.apply_symm_apply] at this
            rw [this]; fin_cases b; rfl
          subst hi2
          simp only [Mblock, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
          change ∑ j : Fin 5, (u j : ℝ) * (W j 0 : ℝ) = (sgn : ℝ) * ∑ j : Fin 5, (u j : ℝ) ^ 2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (W j 0 : ℝ) = (sgn : ℝ) * (u j : ℝ) := by
            have h1Z : sgn * (u j : ℤ) = uRaw j := by
              rw [hu_cast j]; dsimp [uZ]; rw [← mul_assoc, hsgn_sq, one_mul]
            have h1R : (sgn : ℝ) * (u j : ℝ) = (uRaw j : ℝ) := by exact_mod_cast h1Z
            exact h1R.symm
          rw [hj]; ring
        | inr b =>
          have hi2 : i2 = ⟨1 + b.1, by omega⟩ := by
            have := congrArg e14 h2; rw [Equiv.apply_symm_apply] at this
            rw [this]; apply Fin.ext; simp [e14, finOneSumEquiv]; omega
          rw [hi2]
          change ∑ j : Fin 5, (u j : ℝ) * (W j ⟨1 + b.1, by omega⟩ : ℝ) =
            ∑ j : Fin 5, (u j : ℝ) * (W j ⟨1 + b.1, by omega⟩ : ℝ)
          rfl
      | inr a =>
        cases h2 : e14.symm i2 with
        | inl b =>
          have hi2 : i2 = 0 := by
            have := congrArg e14 h2; rw [Equiv.apply_symm_apply] at this
            rw [this]; fin_cases b; rfl
          subst hi2
          simp only [Mblock, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          have h0 : ((∑ j : Fin 5, H a j * uRaw j : ℤ) : ℝ) = 0 := by exact_mod_cast hH_orth_uRaw a
          simpa [uRaw, Int.cast_sum, Int.cast_mul] using h0
        | inr b =>
          have hi2 : i2 = ⟨1 + b.1, by omega⟩ := by
            have := congrArg e14 h2; rw [Equiv.apply_symm_apply] at this
            rw [this]; apply Fin.ext; simp [e14, finOneSumEquiv]; omega
          rw [hi2]
          simp only [Mblock, Matrix.of_apply, Matrix.fromBlocks_apply₂₂]
          have h1Z := congrFun (congrFun hWinvW ⟨1 + a.1, by omega⟩) ⟨1 + b.1, by omega⟩
          simp only [Matrix.mul_apply, Matrix.one_apply, H] at h1Z ⊢
          have hR := congrArg (Int.cast : ℤ → ℝ) h1Z
          simp only [Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero] at hR
          rw [hR]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : (⟨1 + a.1, by omega⟩ : Fin 5) ≠ ⟨1 + b.1, by omega⟩ := fun h =>
              hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            simp [hab, hne]
    rw [hre, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
      Matrix.det_fin_one]
    dsimp only [topL]
    rw [abs_mul]
    have hsgn_abs : |(sgn : ℝ)| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsum_nn : 0 ≤ ∑ j : Fin 5, (u j : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hsgn_abs, one_mul, abs_of_nonneg hsum_nn]
  have hWR_abs : |WR.det| = 1 := by
    have hmap : WR.det = (W.det : ℝ) := ((Int.castRingHom ℝ).map_det W).symm
    rw [hmap]; exact_mod_cast hW_det
  have hMsq_abs : |Msq.det| = ∑ j : Fin 5, (u j : ℝ) ^ 2 := by
    rw [Matrix.det_mul, abs_mul, hWR_abs, mul_one] at hMW_det; exact hMW_det
  have hsum_pos : 0 < ∑ j : Fin 5, (u j : ℝ) ^ 2 := by
    refine Finset.sum_pos (fun j _ => sq_pos_of_pos (Nat.cast_pos.mpr (hu_pos j))) Finset.univ_nonempty
  have hH_det_eq : (Hmat * Hmatᵀ).det = ∑ j : Fin 5, (u j : ℝ) ^ 2 := by
    have hsq : (Msq.det) ^ 2 = (∑ j : Fin 5, (u j : ℝ) ^ 2) ^ 2 := by
      rw [← sq_abs Msq.det, hMsq_abs]
    have h2 : (Msq * Msqᵀ).det = (Msq.det) ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
    rw [h2, hsq] at hM_gram
    nlinarith
  have hH_li : LinearIndependent ℝ (fun k j => (H k j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    -- `Hmat * Hmatᵀ` has det `∑ u_j^2 > 0`, so `(Hmat * Hmatᵀ).mulVec` is injective!
    have hdet_ne : (Hmat * Hmatᵀ).det ≠ 0 := by rw [hH_det_eq]; exact ne_of_gt hsum_pos
    have hinj : Function.Injective (Hmat * Hmatᵀ).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne))
    have h0 : (Hmat * Hmatᵀ).mulVec c = 0 := by
      funext a
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Hmat,
        Matrix.of_apply, Pi.zero_apply]
      calc ∑ b : Fin 4, (∑ j : Fin 5, (H a j : ℝ) * (H b j : ℝ)) * c b
          = ∑ j : Fin 5, (H a j : ℝ) * ∑ b : Fin 4, c b * (H b j : ℝ) := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := Finset.sum_eq_zero fun j _ => by
              have hj := congrFun hc j
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
              rw [hj, mul_zero]
    have hc0 : c = 0 := hinj (by rw [h0, Matrix.mulVec_zero])
    rw [hc0]; rfl
  -- Saturated minimality: any `g : Fin 4 → Fin 5 → ℤ` orthogonal to `vS` satisfies `g = C * H`!
  have hmin : ∀ g : Fin 4 → Fin 5 → ℤ,
      LinearIndependent ℝ (fun k j => (g k j : ℝ)) →
      (∀ k : Fin 4, ∑ j : Fin 5, g k j * (vS j : ℤ) = 0) →
      ∑ j : Fin 5, (u j : ℝ) ^ 2 ≤
        ((Matrix.of fun k j => (g k j : ℝ)) * (Matrix.of fun k j => (g k j : ℝ))ᵀ).det := by
    intro g hg_li hg_orth
    have hg_orth_uRaw : ∀ k : Fin 4, ∑ j : Fin 5, g k j * uRaw j = 0 := fun k => by
      have hQ : ∑ j : Fin 5, (g k j : ℚ) * (vS j : ℚ) = 0 := by exact_mod_cast hg_orth k
      have hQ' : qPos * ∑ j : Fin 5, (g k j : ℚ) * (uZ j : ℚ) = 0 := by
        rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun j _ => ?_).trans hQ
        rw [hvS_eq_qPos j]; ring
      have hQ0 : ∑ j : Fin 5, (g k j : ℚ) * (uZ j : ℚ) = 0 :=
        (mul_eq_zero.mp hQ').resolve_left (ne_of_gt hqPos_pos)
      have hZ0 : ∑ j : Fin 5, g k j * (sgn * uRaw j) = 0 := by exact_mod_cast hQ0
      have hZ1 : sgn * ∑ j : Fin 5, g k j * uRaw j = 0 := by
        rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun j _ => by ring).trans hZ0
      exact (mul_eq_zero.mp hZ1).resolve_left (by dsimp [sgn]; split_ifs <;> norm_num)
    let GmatZ : Matrix (Fin 4) (Fin 5) ℤ := Matrix.of g
    let CZ : Matrix (Fin 4) (Fin 4) ℤ := fun a b => (GmatZ * W) a ⟨1 + b.1, by omega⟩
    have hG_eq_CH : GmatZ = CZ * Matrix.of H := by
      ext a j
      have h1 : (GmatZ * W * Winv) a j = GmatZ a j := by rw [Matrix.mul_assoc, hWWinv, Matrix.mul_one]
      rw [← h1, Matrix.mul_apply, Fin.sum_univ_succ]
      have h0 : (GmatZ * W) a 0 = 0 := by
        simp only [Matrix.mul_apply, GmatZ, Matrix.of_apply]; exact hg_orth_uRaw a
      rw [h0, zero_mul, zero_add]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hidx : b.succ = ⟨1 + b.1, by omega⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [hidx]; rfl
    let CR : Matrix (Fin 4) (Fin 4) ℝ := CZ.map Int.cast
    let GmatR : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun k j => (g k j : ℝ)
    have hGR_eq : GmatR = CR * Hmat := by
      ext a j
      have h1 := congrFun (congrFun hG_eq_CH a) j
      have hR : (GmatZ a j : ℝ) = ((CZ * Matrix.of H) a j : ℝ) := congrArg Int.cast h1
      simpa [GmatR, GmatZ, CR, Hmat, Matrix.mul_apply, Int.cast_sum, Int.cast_mul] using hR
    have hGdet : (GmatR * GmatRᵀ).det = (CR.det) ^ 2 * (Hmat * Hmatᵀ).det := by
      rw [hGR_eq, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc CR Hmat Hmatᵀ,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    have hCdet_ne : CZ.det ≠ 0 := by
      intro h0
      have hCR0 : CR.det = 0 := by
        have hmap : CR.det = (CZ.det : ℝ) := ((Int.castRingHom ℝ).map_det CZ).symm
        rw [hmap, h0, Int.cast_zero]
      have hGG0 : (GmatR * GmatRᵀ).det = 0 := by rw [hGdet, hCR0, zero_pow (by norm_num), zero_mul]
      have hnotinj : ¬ Function.Injective (GmatR * GmatRᵀ).mulVec := fun hinj =>
        not_isUnit_zero (hGG0 ▸ (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))
      unfold Function.Injective at hnotinj; push Not at hnotinj
      obtain ⟨c1, c2, heq, hne⟩ := hnotinj
      let c := c1 - c2
      have hc0 : (GmatR * GmatRᵀ).mulVec c = 0 := by dsimp [c]; rw [Matrix.mulVec_sub, heq, sub_self]
      have hquad : ∑ j : Fin 5, (∑ k : Fin 4, c k * (g k j : ℝ)) ^ 2 = 0 := by
        have h1 : ∑ a : Fin 4, c a * ((GmatR * GmatRᵀ).mulVec c) a = 0 := by simp [hc0]
        have h2 : ∑ a : Fin 4, c a * ((GmatR * GmatRᵀ).mulVec c) a =
            ∑ j : Fin 5, (∑ k : Fin 4, c k * (g k j : ℝ)) ^ 2 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, GmatR, Matrix.of_apply]
          calc ∑ a : Fin 4, c a * ∑ b : Fin 4, (∑ j : Fin 5, (g a j : ℝ) * (g b j : ℝ)) * c b
              = ∑ a : Fin 4, ∑ b : Fin 4, ∑ j : Fin 5, (c a * (g a j : ℝ)) * (c b * (g b j : ℝ)) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ a : Fin 4, ∑ j : Fin 5, ∑ b : Fin 4, (c a * (g a j : ℝ)) * (c b * (g b j : ℝ)) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ j : Fin 5, ∑ a : Fin 4, ∑ b : Fin 4, (c a * (g a j : ℝ)) * (c b * (g b j : ℝ)) :=
                  Finset.sum_comm
            _ = ∑ j : Fin 5, (∑ k : Fin 4, c k * (g k j : ℝ)) ^ 2 := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
        linarith
      have hlin : ∑ k : Fin 4, c k • (fun j => (g k j : ℝ)) = 0 := by
        funext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hquad j (Finset.mem_univ j))
      have hc_zero : c = 0 := funext (Fintype.linearIndependent_iff.mp hg_li c hlin)
      exact hne (sub_eq_zero.mp hc_zero)
    have hCR_sq : (1 : ℝ) ≤ (CR.det) ^ 2 := by
      have hmap : CR.det = (CZ.det : ℝ) := ((Int.castRingHom ℝ).map_det CZ).symm
      rw [hmap]
      have h1 : (1 : ℤ) ≤ CZ.det * CZ.det := by
        have habs : (1 : ℤ) ≤ |CZ.det| := Int.one_le_abs hCdet_ne
        nlinarith [sq_abs CZ.det]
      have h2 : (1 : ℝ) ≤ ((CZ.det * CZ.det : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [sq] using h2
    rw [hGdet, hH_det_eq]
    nlinarith
  exact ⟨u, H, hu_pos, hu_inj, hu_gcd1, htern_eq, hH_li, hH_orth_u, hH_orth_vS, hH_det_eq, hmin⟩

/-! #### Pure-Kernel `by decide` Enumeration of the `252` Primitive `(4, 5)` Tuples -/

/-- Structural integer range quantifier `∀ x ∈ [lo, hi], f x = true`. -/
def allIntRange (lo hi : ℤ) (f : ℤ → Bool) : Bool :=
  let rec go : ℕ → ℤ → Bool
    | 0, _ => true
    | k + 1, cur => if f cur then go k (cur + 1) else false
  if hi < lo then true else go (hi - lo + 1).toNat lo

theorem allIntRange_spec {lo hi : ℤ} {f : ℤ → Bool} (h : allIntRange lo hi f = true) :
    ∀ x : ℤ, lo ≤ x → x ≤ hi → f x = true := by
  intro x hlo hhi
  unfold allIntRange at h
  have hnot : ¬ hi < lo := by omega
  simp only [hnot, ↓reduceIte] at h
  have hgo : ∀ (n : ℕ) (cur : ℤ), allIntRange.go f n cur = true →
      ∀ y : ℤ, cur ≤ y → y < cur + n → f y = true := by
    intro n
    induction n with
    | zero => intro cur _ y h1 h2; omega
    | succ k ih =>
      intro cur hg y h1 h2
      unfold allIntRange.go at hg
      cases hf : f cur
      · simp [hf] at hg
      · simp only [hf, ↓reduceIte] at hg
        by_cases heq : y = cur
        · rw [heq]; exact hf
        · exact ih (cur + 1) hg y (by omega) (by omega)
  exact hgo (hi - lo + 1).toNat lo h x hlo (by omega)

/-- Ternary coordinate list `[-1, 0, 1]`. -/
def vals3 : List ℤ := [-1, 0, 1]

/-- Exact scaled Riesz pair `(nA, nB)` (`× 16`) for a 5-tuple `u0..u4` over ternary lines with
first nonzero coordinate `+1`. -/
def riesz5 (u0 u1 u2 u3 u4 : ℤ) : ℤ × ℤ :=
  vals3.foldl (fun (acc : ℤ × ℤ) (a0 : ℤ) =>
   vals3.foldl (fun (acc : ℤ × ℤ) (a1 : ℤ) =>
    vals3.foldl (fun (acc : ℤ × ℤ) (a2 : ℤ) =>
     vals3.foldl (fun (acc : ℤ × ℤ) (a3 : ℤ) =>
      vals3.foldl (fun (acc : ℤ × ℤ) (a4 : ℤ) =>
        if u0*a0 + u1*a1 + u2*a2 + u3*a3 + u4*a4 != 0 then acc
        else
          let fnz : ℤ := if a0 != 0 then a0 else if a1 != 0 then a1 else if a2 != 0 then a2
                         else if a3 != 0 then a3 else a4
          if fnz != 1 then acc
          else
            let w : ℕ := (if a0 != 0 then 1 else 0) + (if a1 != 0 then 1 else 0) +
                         (if a2 != 0 then 1 else 0) + (if a3 != 0 then 1 else 0) +
                         (if a4 != 0 then 1 else 0)
            let pw : ℤ := (16 >>> (w - 1) : ℕ)
            if w % 2 == 1 then (acc.1 + pw, acc.2 + (w : ℤ) * pw)
            else (acc.1 - pw, acc.2 - (w : ℤ) * pw)
      ) acc) acc) acc) acc) (0, 0)

/-- Pure-kernel checker over all `252` strictly increasing 5-tuples `1 ≤ u0 < ... < u4 ≤ 10`
with `∑ u_i^2 ≤ 135` and `gcd(u) = 1`. -/
def check45 (dNum dDen : ℤ) (allowSurv : Bool) : Bool :=
  allIntRange 1 10 fun u0 =>
   allIntRange (u0 + 1) 10 fun u1 =>
    allIntRange (u1 + 1) 10 fun u2 =>
     allIntRange (u2 + 1) 10 fun u3 =>
      allIntRange (u3 + 1) 10 fun u4 =>
        let g := u0*u0 + u1*u1 + u2*u2 + u3*u3 + u4*u4
        if g > 135 then true
        else
          let gd := Nat.gcd u0.natAbs (Nat.gcd u1.natAbs (Nat.gcd u2.natAbs (Nat.gcd u3.natAbs u4.natAbs)))
          if gd != 1 then true
          else if allowSurv && ((u0==1 && u1==2 && u2==3 && u3==5 && u4==7) ||
                                (u0==1 && u1==3 && u2==4 && u3==5 && u4==7)) then true
          else
            let (nA, nB) := riesz5 u0 u1 u2 u3 u4
            nA ≤ 16 && nA * dNum + nB * dDen ≤ 16 * dNum

set_option maxRecDepth 200000 in
theorem check45_fifteen : check45 5137 1000 true = true := by decide

set_option maxRecDepth 200000 in
theorem check45_seventeen : check45 7581 1000 false = true := by decide

/-- Helper: `vals3.foldl` sums a pair-valued function over `{-1, 0, 1}`. -/
private theorem foldl_vals3_add {f : ℤ → ℤ × ℤ} (init : ℤ × ℤ) :
    vals3.foldl (fun (acc : ℤ × ℤ) (a : ℤ) => (acc.1 + (f a).1, acc.2 + (f a).2)) init =
      (init.1 + (f (-1)).1 + (f 0).1 + (f 1).1, init.2 + (f (-1)).2 + (f 0).2 + (f 1).2) := by
  simp [vals3, add_assoc]

/-- Exact soundness of `riesz5`: for `u : Fin 5 → ℕ`, `(16 : ℝ) * (O(u)-sum - E(u)-sum)` equals
`(nA : ℝ) * δ + (nB : ℝ)` where `(nA, nB) = riesz5 (u 0) (u 1) (u 2) (u 3) (u 4)`. -/
theorem riesz5_sound (u : Fin 5 → ℕ) (δ : ℝ) :
    let r := riesz5 (u 0) (u 1) (u 2) (u 3) (u 4)
    (16 : ℝ) *
      ((∑ x ∈ (ternaryRels u).filter (fun z => Odd (l1Weight z)),
          (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
       (∑ x ∈ (ternaryRels u).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) =
      (r.1 : ℝ) * δ + (r.2 : ℝ) := by
  classical
  intro r
  let posSign : (Fin 5 → ℤ) → Bool := fun a =>
    (if a 0 != 0 then a 0 else if a 1 != 0 then a 1 else if a 2 != 0 then a 2
     else if a 3 != 0 then a 3 else a 4) == 1
  let term : (Fin 5 → ℤ) → ℤ × ℤ := fun a =>
    if (u 0 : ℤ) * a 0 + (u 1 : ℤ) * a 1 + (u 2 : ℤ) * a 2 + (u 3 : ℤ) * a 3 + (u 4 : ℤ) * a 4 != 0
      || !posSign a then (0, 0)
    else
      let w : ℕ := (if a 0 != 0 then 1 else 0) + (if a 1 != 0 then 1 else 0) +
                   (if a 2 != 0 then 1 else 0) + (if a 3 != 0 then 1 else 0) +
                   (if a 4 != 0 then 1 else 0)
      let pw : ℤ := (16 >>> (w - 1) : ℕ)
      if w % 2 == 1 then (pw, (w : ℤ) * pw) else (-pw, -((w : ℤ) * pw))
  -- Step 1: `r` equals `(∑ a ∈ ternaryBox 5, (term a).1, ∑ a ∈ ternaryBox 5, (term a).2)`!
  have hfold_eq : r = (∑ a ∈ ternaryBox 5, (term a).1, ∑ a ∈ ternaryBox 5, (term a).2) := by
    -- Express `vals3.foldl` as nested sums over `({-1, 0, 1} : Finset ℤ)` via `Finset.sum_insert`!
    have hstep : ∀ (a0 a1 a2 a3 a4 : ℤ) (acc : ℤ × ℤ),
        (if (u 0 : ℤ)*a0 + (u 1 : ℤ)*a1 + (u 2 : ℤ)*a2 + (u 3 : ℤ)*a3 + (u 4 : ℤ)*a4 != 0 then acc
         else
           let fnz : ℤ := if a0 != 0 then a0 else if a1 != 0 then a1 else if a2 != 0 then a2
                          else if a3 != 0 then a3 else a4
           if fnz != 1 then acc
           else
             let w : ℕ := (if a0 != 0 then 1 else 0) + (if a1 != 0 then 1 else 0) +
                          (if a2 != 0 then 1 else 0) + (if a3 != 0 then 1 else 0) +
                          (if a4 != 0 then 1 else 0)
             let pw : ℤ := (16 >>> (w - 1) : ℕ)
             if w % 2 == 1 then (acc.1 + pw, acc.2 + (w : ℤ) * pw)
             else (acc.1 - pw, acc.2 - (w : ℤ) * pw)) =
        (acc.1 + (term ![a0, a1, a2, a3, a4]).1, acc.2 + (term ![a0, a1, a2, a3, a4]).2) := by
      intro a0 a1 a2 a3 a4 acc
      have hv0 : (![a0, a1, a2, a3, a4] : Fin 5 → ℤ) 0 = a0 := rfl
      have hv1 : (![a0, a1, a2, a3, a4] : Fin 5 → ℤ) 1 = a1 := rfl
      have hv2 : (![a0, a1, a2, a3, a4] : Fin 5 → ℤ) 2 = a2 := rfl
      have hv3 : (![a0, a1, a2, a3, a4] : Fin 5 → ℤ) 3 = a3 := rfl
      have hv4 : (![a0, a1, a2, a3, a4] : Fin 5 → ℤ) 4 = a4 := rfl
      dsimp only [term, posSign]
      simp only [hv0, hv1, hv2, hv3, hv4]
      cases hdot : ((u 0 : ℤ)*a0 + (u 1 : ℤ)*a1 + (u 2 : ℤ)*a2 + (u 3 : ℤ)*a3 + (u 4 : ℤ)*a4 != 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        set fnz : ℤ := if a0 != 0 then a0 else if a1 != 0 then a1 else if a2 != 0 then a2
                       else if a3 != 0 then a3 else a4
        by_cases h1 : fnz = 1
        · have hb1 : (fnz == 1) = true := beq_iff_eq.mpr h1
          have hb2 : (fnz != 1) = false := by simp [h1]
          simp only [hb1, hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> ext <;> dsimp <;> ring
        · have hb1 : (fnz == 1) = false := beq_false_of_ne h1
          have hb2 : (fnz != 1) = true := bne_iff_ne.mpr h1
          simp only [hb1, hb2, Bool.not_false, ↓reduceIte, add_zero]
      · simp only [↓reduceIte, Bool.true_or, add_zero]
    -- Map `Fin 5 → ℤ` in `ternaryBox 5` bijectively to `({-1, 0, 1})^5`!
    let S3 : Finset ℤ := {-1, 0, 1}
    have hsum_box : ∀ (g : (Fin 5 → ℤ) → ℤ),
        ∑ a ∈ ternaryBox 5, g a =
          ∑ a0 ∈ S3, ∑ a1 ∈ S3, ∑ a2 ∈ S3, ∑ a3 ∈ S3, ∑ a4 ∈ S3, g ![a0, a1, a2, a3, a4] := by
      intro g
      let F : (Fin 5 → ℤ) → ℤ × ℤ × ℤ × ℤ × ℤ := fun a => (a 0, a 1, a 2, a 3, a 4)
      have hbi : ∑ a ∈ ternaryBox 5, g a =
          ∑ t ∈ S3 ×ˢ S3 ×ˢ S3 ×ˢ S3 ×ˢ S3, g ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2] := by
        refine Finset.sum_bij (fun a _ => F a) ?_ ?_ ?_ ?_
        · intro a ha
          have ha' := mem_ternaryBox.mp ha
          simp only [F, S3, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨ha' 0, ha' 1, ha' 2, ha' 3, ha' 4⟩
        · intro a1 _ a2 _ heq
          simp only [F, Prod.mk.injEq] at heq
          funext i; fin_cases i <;> [exact heq.1; exact heq.2.1; exact heq.2.2.1; exact heq.2.2.2.1; exact heq.2.2.2.2]
        · intro t ht
          simp only [S3, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at ht
          refine ⟨![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2], mem_ternaryBox.mpr fun i => by fin_cases i <;> simp [ht], rfl⟩
        · intro a _; congr 1; funext i; fin_cases i <;> rfl
      rw [hbi]
      simp only [Finset.sum_product]
    have foldl_congr : ∀ {f g : ℤ × ℤ → ℤ → ℤ × ℤ},
        (∀ acc x, f acc x = g acc x) → ∀ init, vals3.foldl f init = vals3.foldl g init := fun h init => by
      simp only [vals3, List.foldl_cons, List.foldl_nil, h]
    have hfold_pair : ∀ (f : ℤ × ℤ × ℤ × ℤ × ℤ → ℤ × ℤ),
        vals3.foldl (fun (acc : ℤ × ℤ) a0 =>
         vals3.foldl (fun (acc : ℤ × ℤ) a1 =>
          vals3.foldl (fun (acc : ℤ × ℤ) a2 =>
           vals3.foldl (fun (acc : ℤ × ℤ) a3 =>
            vals3.foldl (fun (acc : ℤ × ℤ) a4 =>
              (acc.1 + (f (a0, a1, a2, a3, a4)).1, acc.2 + (f (a0, a1, a2, a3, a4)).2)
            ) acc) acc) acc) acc) (0, 0) =
        (∑ a0 ∈ S3, ∑ a1 ∈ S3, ∑ a2 ∈ S3, ∑ a3 ∈ S3, ∑ a4 ∈ S3, (f (a0, a1, a2, a3, a4)).1,
         ∑ a0 ∈ S3, ∑ a1 ∈ S3, ∑ a2 ∈ S3, ∑ a3 ∈ S3, ∑ a4 ∈ S3, (f (a0, a1, a2, a3, a4)).2) := by
      intro f
      have h1 : ∀ (init : ℤ × ℤ) (g : ℤ → ℤ × ℤ),
          vals3.foldl (fun (acc : ℤ × ℤ) x => (acc.1 + (g x).1, acc.2 + (g x).2)) init =
          (init.1 + ∑ x ∈ S3, (g x).1, init.2 + ∑ x ∈ S3, (g x).2) := fun init g => by
        simp only [vals3, S3, List.foldl_cons, List.foldl_nil,
          Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
          Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
        ext <;> dsimp <;> ring
      have h2 : ∀ (init : ℤ × ℤ) (g : ℤ → ℤ → ℤ × ℤ),
          vals3.foldl (fun (acc : ℤ × ℤ) x => vals3.foldl (fun (acc : ℤ × ℤ) y =>
            (acc.1 + (g x y).1, acc.2 + (g x y).2)) acc) init =
          (init.1 + ∑ x ∈ S3, ∑ y ∈ S3, (g x y).1, init.2 + ∑ x ∈ S3, ∑ y ∈ S3, (g x y).2) := fun init g => by
        simp_rw [h1]
        exact h1 init (fun x => (∑ y ∈ S3, (g x y).1, ∑ y ∈ S3, (g x y).2))
      have h3 : ∀ (init : ℤ × ℤ) (g : ℤ → ℤ → ℤ → ℤ × ℤ),
          vals3.foldl (fun (acc : ℤ × ℤ) x => vals3.foldl (fun (acc : ℤ × ℤ) y =>
            vals3.foldl (fun (acc : ℤ × ℤ) z => (acc.1 + (g x y z).1, acc.2 + (g x y z).2)) acc) acc) init =
          (init.1 + ∑ x ∈ S3, ∑ y ∈ S3, ∑ z ∈ S3, (g x y z).1,
           init.2 + ∑ x ∈ S3, ∑ y ∈ S3, ∑ z ∈ S3, (g x y z).2) := fun init g => by
        simp_rw [h2]
        exact h1 init (fun x => (∑ y ∈ S3, ∑ z ∈ S3, (g x y z).1, ∑ y ∈ S3, ∑ z ∈ S3, (g x y z).2))
      have h4 : ∀ (init : ℤ × ℤ) (g : ℤ → ℤ → ℤ → ℤ → ℤ × ℤ),
          vals3.foldl (fun (acc : ℤ × ℤ) x => vals3.foldl (fun (acc : ℤ × ℤ) y =>
            vals3.foldl (fun (acc : ℤ × ℤ) z => vals3.foldl (fun (acc : ℤ × ℤ) w =>
              (acc.1 + (g x y z w).1, acc.2 + (g x y z w).2)) acc) acc) acc) init =
          (init.1 + ∑ x ∈ S3, ∑ y ∈ S3, ∑ z ∈ S3, ∑ w ∈ S3, (g x y z w).1,
           init.2 + ∑ x ∈ S3, ∑ y ∈ S3, ∑ z ∈ S3, ∑ w ∈ S3, (g x y z w).2) := fun init g => by
        simp_rw [h3]
        exact h1 init (fun x => (∑ y ∈ S3, ∑ z ∈ S3, ∑ w ∈ S3, (g x y z w).1,
                                 ∑ y ∈ S3, ∑ z ∈ S3, ∑ w ∈ S3, (g x y z w).2))
      have h5 := h1 (0, 0) (fun a0 =>
        (∑ a1 ∈ S3, ∑ a2 ∈ S3, ∑ a3 ∈ S3, ∑ a4 ∈ S3, (f (a0, a1, a2, a3, a4)).1,
         ∑ a1 ∈ S3, ∑ a2 ∈ S3, ∑ a3 ∈ S3, ∑ a4 ∈ S3, (f (a0, a1, a2, a3, a4)).2))
      simp only [zero_add] at h5
      rw [← h5]
      exact foldl_congr (fun acc a0 => h4 acc (fun a1 a2 a3 a4 => f (a0, a1, a2, a3, a4))) (0, 0)
    have hr_rw : r = vals3.foldl (fun (acc : ℤ × ℤ) a0 =>
        vals3.foldl (fun (acc : ℤ × ℤ) a1 =>
         vals3.foldl (fun (acc : ℤ × ℤ) a2 =>
          vals3.foldl (fun (acc : ℤ × ℤ) a3 =>
           vals3.foldl (fun (acc : ℤ × ℤ) a4 =>
             (acc.1 + (term ![a0, a1, a2, a3, a4]).1, acc.2 + (term ![a0, a1, a2, a3, a4]).2)
           ) acc) acc) acc) acc) (0, 0) := by
      dsimp only [r, riesz5]
      exact foldl_congr (fun acc a0 => foldl_congr (fun acc a1 => foldl_congr (fun acc a2 =>
        foldl_congr (fun acc a3 => foldl_congr (fun acc a4 => hstep a0 a1 a2 a3 a4 acc) acc) acc) acc) acc) (0, 0)
    rw [hr_rw, hfold_pair (fun t => term ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]),
      ← hsum_box (fun a => (term a).1), ← hsum_box (fun a => (term a).2)]
  -- Step 2: Pair each `a ∈ (ternaryRels u).erase 0` with `-a`!
  let P := (ternaryRels u).filter fun a => posSign a = true
  have hpos_neg : ∀ a ∈ (ternaryRels u).erase 0, (posSign a = true ∧ posSign (-a) = false) ∨
      (posSign a = false ∧ posSign (-a) = true) := by
    intro a ha
    have hmem := (Finset.mem_erase.mp ha).2
    have hne := (Finset.mem_erase.mp ha).1
    have hbox := (mem_ternaryRels.mp hmem).1
    -- Fast 5-step case split (instead of 243 branches!)
    rcases hbox 0 with h0 | h0 | h0
    · right; simp [posSign, h0]
    · rcases hbox 1 with h1 | h1 | h1
      · right; simp [posSign, h0, h1]
      · rcases hbox 2 with h2 | h2 | h2
        · right; simp [posSign, h0, h1, h2]
        · rcases hbox 3 with h3 | h3 | h3
          · right; simp [posSign, h0, h1, h2, h3]
          · rcases hbox 4 with h4 | h4 | h4
            · right; simp [posSign, h0, h1, h2, h3, h4]
            · exfalso; apply hne; funext i; fin_cases i <;> assumption
            · left; simp [posSign, h0, h1, h2, h3, h4]
          · left; simp [posSign, h0, h1, h2, h3]
        · left; simp [posSign, h0, h1, h2]
      · left; simp [posSign, h0, h1]
    · left; simp [posSign, h0]
  have hP_sub : P ⊆ (ternaryRels u).erase 0 := by
    intro a ha
    refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp ha).1⟩
    intro h0; have hp := (Finset.mem_filter.mp ha).2; rw [h0] at hp; simp [posSign] at hp
  have hdisj_neg : Disjoint P (P.image (-·)) := by
    refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha2
    have h1 := (Finset.mem_filter.mp ha1).2
    have h2 := (Finset.mem_filter.mp hb).2
    rcases hpos_neg b (hP_sub hb) with ⟨_, hf⟩ | ⟨hf, _⟩
    · rw [h1] at hf; exact Bool.noConfusion hf
    · rw [h2] at hf; exact Bool.noConfusion hf
  have hunion_neg : P ∪ P.image (-·) = (ternaryRels u).erase 0 := by
    ext a; simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (ha | ⟨b, hb, rfl⟩)
      · exact hP_sub ha
      · refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp (hP_sub hb)).1 (neg_eq_zero.mp h0),
          neg_mem_ternaryRels (Finset.mem_filter.mp hb).1⟩
    · intro ha
      rcases hpos_neg a ha with ⟨ht, _⟩ | ⟨_, ht⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ha).2, ht⟩)
      · refine Or.inr ⟨-a, Finset.mem_filter.mpr ⟨neg_mem_ternaryRels (Finset.mem_erase.mp ha).2, ht⟩, neg_neg a⟩
  have hterm_zero : ∀ a ∈ ternaryBox 5, a ∉ P → term a = (0, 0) := by
    intro a ha hnotP
    dsimp only [term]
    by_cases hdot : ((u 0 : ℤ)*a 0 + (u 1 : ℤ)*a 1 + (u 2 : ℤ)*a 2 + (u 3 : ℤ)*a 3 + (u 4 : ℤ)*a 4 != 0) = true
    · simp [hdot]
    · have hdot0 : ∑ j : Fin 5, a j * (u j : ℤ) = 0 := by
        simp only [bne_iff_ne, ne_eq, not_not] at hdot
        rw [Fin.sum_univ_five]; linarith
      have hmem : a ∈ ternaryRels u := mem_ternaryRels.mpr ⟨mem_ternaryBox.mp ha, hdot0⟩
      have hpf : posSign a = false := by
        cases hp : posSign a
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨hmem, hp⟩) hnotP
      simp [hdot, hpf]
  have hr_sum_P : (r.1 : ℝ) * δ + (r.2 : ℝ) = ∑ a ∈ P, (((term a).1 : ℝ) * δ + ((term a).2 : ℝ)) := by
    rw [hfold_eq]; dsimp only
    rw [← Finset.sum_subset (Finset.Subset.trans (Finset.filter_subset _ _)
          (fun a ha => mem_ternaryBox.mpr (mem_ternaryRels.mp ha).1))
          (fun a ha hnot => congrArg Prod.fst (hterm_zero a ha hnot))]
    rw [← Finset.sum_subset (Finset.Subset.trans (Finset.filter_subset _ _)
          (fun a ha => mem_ternaryBox.mpr (mem_ternaryRels.mp ha).1))
          (fun a ha hnot => congrArg Prod.snd (hterm_zero a ha hnot))]
    push_cast; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  -- Evaluate `((term a).1 : ℝ) * δ + ((term a).2 : ℝ)` for `a ∈ P`!
  have hterm_val : ∀ a ∈ P,
      ((term a).1 : ℝ) * δ + ((term a).2 : ℝ) =
      (16 : ℝ) * (2 * ((if Odd (l1Weight a) then (1 : ℝ) else -1) *
        ((δ + (l1Weight a : ℝ)) / (2 : ℝ) ^ l1Weight a))) := by
    intro a ha
    have hmem := (Finset.mem_filter.mp ha).1
    have hps := (Finset.mem_filter.mp ha).2
    have hne : a ≠ 0 := (Finset.mem_erase.mp (hP_sub ha)).1
    have hdot0 : (u 0 : ℤ)*a 0 + (u 1 : ℤ)*a 1 + (u 2 : ℤ)*a 2 + (u 3 : ℤ)*a 3 + (u 4 : ℤ)*a 4 = 0 := by
      have := (mem_ternaryRels.mp hmem).2; rw [Fin.sum_univ_five] at this; linarith
    have hw_eq : ((if a 0 != 0 then 1 else 0) + (if a 1 != 0 then 1 else 0) +
                  (if a 2 != 0 then 1 else 0) + (if a 3 != 0 then 1 else 0) +
                  (if a 4 != 0 then 1 else 0) : ℕ) = l1Weight a := by
      unfold l1Weight; rw [Fin.sum_univ_five]
      have hb := (mem_ternaryRels.mp hmem).1
      have h1 : ∀ i : Fin 5, (if a i != 0 then 1 else 0) = (a i).natAbs := fun i => by
        rcases hb i with h | h | h <;> simp [h]
      simp_rw [h1]
    have hw_ge1 : 1 ≤ l1Weight a := by
      by_contra h0; push Not at h0
      have h0' : l1Weight a = 0 := by omega
      have hsc : (supp a).card = 0 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hmem).1), h0']
      apply hne; funext i; by_contra hi
      have hpos : 0 < (supp a).card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      omega
    have hw_le5 : l1Weight a ≤ 5 := l1Weight_le_n (mem_ternaryBox.mpr (mem_ternaryRels.mp hmem).1)
    have hpw : (((16 >>> (l1Weight a - 1) : ℕ) : ℤ) : ℝ) = (16 : ℝ) * (2 / (2 : ℝ) ^ l1Weight a) := by
      set w := l1Weight a; interval_cases w <;> norm_num
    dsimp only [term]
    simp only [hdot0, bne_self_eq_false, hps, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hw_eq]
    by_cases hodd : Odd (l1Weight a)
    · have hmod : (l1Weight a % 2 == 1) = true := beq_iff_eq.mpr (Nat.odd_iff.mp hodd)
      simp only [hmod, ↓reduceIte, hodd, one_mul, Int.cast_mul, Int.cast_natCast, hpw]; ring
    · have hmod : (l1Weight a % 2 == 1) = false := by
        rw [Nat.not_odd_iff_even] at hodd; rcases hodd with ⟨m, hm⟩; simp [hm]; omega
      simp only [hmod, Bool.false_eq_true, ↓reduceIte, hodd, Int.cast_neg, Int.cast_mul, Int.cast_natCast, hpw]; ring
  rw [hr_sum_P, Finset.sum_congr rfl hterm_val, ← Finset.mul_sum]
  congr 1
  -- Rewrite LHS as `∑ a ∈ (ternaryRels u).erase 0, (if Odd w then 1 else -1) * (δ + w) / 2^w`!
  let Fterm : (Fin 5 → ℤ) → ℝ := fun a =>
    (if Odd (l1Weight a) then (1 : ℝ) else -1) * ((δ + (l1Weight a : ℝ)) / (2 : ℝ) ^ l1Weight a)
  have hLHS : (∑ x ∈ (ternaryRels u).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels u).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) =
      ∑ a ∈ (ternaryRels u).erase 0, Fterm a := by
    let Tnz := (ternaryRels u).erase 0
    rw [← Finset.sum_filter_add_sum_filter_not Tnz (fun z => Odd (l1Weight z))]
    have hOeq : Tnz.filter (fun z => Odd (l1Weight z)) = (ternaryRels u).filter (fun z => Odd (l1Weight z)) := by
      ext z; simp only [Tnz, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, h⟩, ho⟩ => ⟨h, ho⟩, fun ⟨h, ho⟩ => ⟨⟨fun h0 => by rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho, h⟩, ho⟩⟩
    have hEeq : Tnz.filter (fun z => ¬ Odd (l1Weight z)) = (ternaryRels u).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
      ext z; simp only [Tnz, Finset.mem_filter, Finset.mem_erase, Nat.not_odd_iff_even]
      exact ⟨fun ⟨⟨hne, h⟩, he⟩ => ⟨h, hne, he⟩, fun ⟨h, hne, he⟩ => ⟨⟨hne, h⟩, he⟩⟩
    rw [hOeq, hEeq]
    have h1 : ∑ a ∈ (ternaryRels u).filter (fun z => Odd (l1Weight z)), Fterm a =
        ∑ x ∈ (ternaryRels u).filter (fun z => Odd (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x :=
      Finset.sum_congr rfl fun a ha => by simp [Fterm, (Finset.mem_filter.mp ha).2]
    have h2 : ∑ a ∈ (ternaryRels u).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), Fterm a =
        -(∑ x ∈ (ternaryRels u).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hnot : ¬ Odd (l1Weight a) := Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp ha).2.2
      simp [Fterm, hnot]
    rw [h1, h2]; ring
  rw [hLHS, ← hunion_neg, Finset.sum_union hdisj_neg, Finset.sum_image (fun _ _ _ _ h => neg_inj.mp h)]
  have hFneg : ∀ a : Fin 5 → ℤ, Fterm (-a) = Fterm a := fun a => by
    have hwt : l1Weight (-a) = l1Weight a := by unfold l1Weight; simp
    simp [Fterm, hwt]
  simp_rw [hFneg]; rw [← two_mul, Finset.mul_sum]

/-- **Helper: sorted `u` from `(4, 5)` satisfies `check45` constraints.** -/
private theorem rank4_supp5_classify_core {n : ℕ} (hn : 2 ≤ n) (hδ_nn : 0 ≤ rieszDelta n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin n → ℤ}
    (hh_O : ∀ k : Fin 4, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin 4) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hS_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))).card = 5)
    {dNum dDen : ℤ} (hdDen : 0 < dDen) (hδ_ge : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    {allowSurv : Bool} (hchk : check45 dNum dDen allowSurv = true) :
    let S := suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
    ∃ (u : Fin 5 → ℕ) (H : Fin 4 → Fin 5 → ℤ) (σ : Equiv.Perm (Fin 5)),
      allowSurv = true ∧
      ((fun j => u (σ j)) = ![1, 2, 3, 5, 7] ∨ (fun j => u (σ j)) = ![1, 3, 4, 5, 7]) ∧
      LinearIndependent ℝ (fun k i => (extendZeroEmb S hS_card (H k) i : ℝ)) ∧
      (∀ k : Fin 4, ∑ i : Fin n, extendZeroEmb S hS_card (H k) i * (v i : ℤ) = 0) ∧
      (∀ k : Fin 4, ∑ j : Fin 5, H k j * (u j : ℤ) = 0) ∧
      ((Matrix.of fun k i => (extendZeroEmb S hS_card (H k) i : ℝ)) *
        (Matrix.of fun k i => (extendZeroEmb S hS_card (H k) i : ℝ))ᵀ).det =
        ∑ j : Fin 5, (u j : ℝ) ^ 2 := by
  classical
  intro S
  obtain ⟨hvS_pos, hvS_inj, _, _, hhS_O, hhS_li, _, _, _, hrieszS⟩ :=
    restrict_to_odd_supp hn hδ_nn hv_pos hv_inj hce hh_O hh_li hh_mono hh_span hh_greedy hS_card
  let eS := S.orderEmbOfFin hS_card
  let vS : Fin 5 → ℕ := fun j => v (eS j)
  let hS : Fin 4 → Fin 5 → ℤ := fun k j => h k (eS j)
  have hhS_rels : ∀ k : Fin 4, hS k ∈ ternaryRels vS := fun k => (Finset.mem_filter.mp (hhS_O k)).1
  have hhS_odd : ∀ k : Fin 4, Odd (l1Weight (hS k)) := fun k => (Finset.mem_filter.mp (hhS_O k)).2
  have hhS_orth : ∀ k : Fin 4, ∑ j : Fin 5, hS k j * (vS j : ℤ) = 0 := fun k => (mem_ternaryRels.mp (hhS_rels k)).2
  -- Get saturated basis `H` and primitive `u` with `det(H Hᵀ) = ∑ u_j^2 ≤ 135`!
  obtain ⟨u, H, hu_pos, hu_inj, hu_gcd1, htern_eq, hH_li, hH_orth_u, hH_orth_vS, hH_det, hH_min⟩ :=
    det_saturated_codim1_eq hvS_pos hvS_inj hhS_li hhS_orth
  have hfull_le135 : ∑ j : Fin 5, (u j : ℝ) ^ 2 ≤ 135 := by
    obtain ⟨h', hh'_li, hh'_orth, _, _, hh'_det⟩ :=
      exists_full_row_index_basis (r := 4) (by omega) hhS_rels hhS_odd
        (linearIndependent_real_of_rat hhS_li) (S := Finset.univ) (by simp) (fun _ _ _ => Finset.mem_univ _)
    have h1 := hH_min h' hh'_li hh'_orth
    have h135 : (if Even (Finset.univ : Finset (Fin 5)).card then (((Finset.univ : Finset (Fin 5)).card - 1 : ℕ) ^ 4 : ℝ)
        else (((Finset.univ : Finset (Fin 5)).card : ℝ) * (((Finset.univ : Finset (Fin 5)).card - 2 : ℕ) ^ 3 : ℝ))) = 135 := by
      have hne5 : ¬ Even (5 : ℕ) := by decide
      simp [hne5]; norm_num
    rw [h135] at hh'_det; linarith
  have hsum_nat_le : ∑ j : Fin 5, u j ^ 2 ≤ 135 := by
    have hR : ((∑ j : Fin 5, u j ^ 2 : ℕ) : ℝ) ≤ 135 := by simpa [Nat.cast_sum, Nat.cast_pow] using hfull_le135
    exact_mod_cast hR
  -- Sort `u` strictly increasing via `σ = Tuple.sort u`!
  let σ : Equiv.Perm (Fin 5) := Tuple.sort u
  let us : Fin 5 → ℕ := fun j => u (σ j)
  have hus_mono : Monotone us := Tuple.monotone_sort u
  have hus_inj : Function.Injective us := hu_inj.comp σ.injective
  have hus_strict : StrictMono us := hus_mono.strictMono_of_injective hus_inj
  have hus_pos : ∀ j, 1 ≤ us j := fun j => hu_pos (σ j)
  have hus_sum : ∑ j : Fin 5, us j ^ 2 ≤ 135 := by
    have heq : ∑ j : Fin 5, us j ^ 2 = ∑ j : Fin 5, u j ^ 2 :=
      Equiv.sum_comp σ (fun j => u j ^ 2)
    rw [heq]; exact hsum_nat_le
  have hus_lt01 : us 0 < us 1 := hus_strict (by decide)
  have hus_lt12 : us 1 < us 2 := hus_strict (by decide)
  have hus_lt23 : us 2 < us 3 := hus_strict (by decide)
  have hus_lt34 : us 3 < us 4 := hus_strict (by decide)
  have hus_le10 : ∀ j : Fin 5, us j ≤ 10 := fun j => by
    rw [Fin.sum_univ_five] at hus_sum
    have h0 := hus_pos 0
    have h4 : us 4 ≤ 10 := by nlinarith
    have hle : us j ≤ us 4 := hus_mono (by fin_cases j <;> decide)
    omega
  have hus_gcd1 : Nat.gcd (us 0) (Nat.gcd (us 1) (Nat.gcd (us 2) (Nat.gcd (us 3) (us 4)))) = 1 := by
    have h1 : Finset.univ.gcd us = 1 := by
      have heq : Finset.univ.gcd us = Finset.univ.gcd u := by
        refine Nat.dvd_antisymm ?_ ?_
        · refine Finset.dvd_gcd fun j _ => ?_
          have := Finset.gcd_dvd (f := us) (Finset.mem_univ (σ.symm j))
          simpa [us] using this
        · refine Finset.dvd_gcd fun j _ => Finset.gcd_dvd (f := u) (Finset.mem_univ (σ j))
      rw [heq]; exact hu_gcd1
    have h2 : Finset.univ.gcd us = Nat.gcd (us 0) (Nat.gcd (us 1) (Nat.gcd (us 2) (Nat.gcd (us 3) (us 4)))) := by
      refine Nat.dvd_antisymm ?_ ?_
      · refine Nat.dvd_gcd (Finset.gcd_dvd (Finset.mem_univ 0))
          (Nat.dvd_gcd (Finset.gcd_dvd (Finset.mem_univ 1))
            (Nat.dvd_gcd (Finset.gcd_dvd (Finset.mem_univ 2))
              (Nat.dvd_gcd (Finset.gcd_dvd (Finset.mem_univ 3)) (Finset.gcd_dvd (Finset.mem_univ 4)))))
      · refine Finset.dvd_gcd fun j _ => by
          fin_cases j
          · exact Nat.gcd_dvd_left _ _
          · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
          · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
          · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
          · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
    rw [← h2]; exact h1
  -- Transfer Riesz inequality from `vS` to `u` to `us`!
  have hriesz_us : rieszDelta n <
      (∑ x ∈ (ternaryRels us).filter (fun z => Odd (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels us).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by
    rw [htern_eq] at hrieszS
    have hbij : ∀ (P : ℕ → Prop) [DecidablePred P],
        ∑ x ∈ (ternaryRels u).filter (fun z => P (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
        ∑ x ∈ (ternaryRels us).filter (fun z => P (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := fun P _ => by
      refine Finset.sum_bij (fun x _ => fun j => x (σ j))
        (fun x hx => by
          have hx' := Finset.mem_filter.mp hx
          have hwt : l1Weight (fun j => x (σ j)) = l1Weight x := Equiv.sum_comp σ (fun j => (x j).natAbs)
          refine Finset.mem_filter.mpr ⟨mem_ternaryRels.mpr ⟨fun j => (mem_ternaryRels.mp hx'.1).1 (σ j), ?_⟩, by rw [hwt]; exact hx'.2⟩
          have hsum : ∑ j : Fin 5, x (σ j) * (us j : ℤ) = ∑ j : Fin 5, x j * (u j : ℤ) :=
            Equiv.sum_comp σ (fun j => x j * (u j : ℤ))
          rw [hsum]; exact (mem_ternaryRels.mp hx'.1).2)
        (fun x1 _ x2 _ heq => by funext i; simpa using congrFun heq (σ.symm i))
        (fun y hy => by
          have hy' := Finset.mem_filter.mp hy
          have hwt : l1Weight (fun i => y (σ.symm i)) = l1Weight y := Equiv.sum_comp σ.symm (fun i => (y i).natAbs)
          refine ⟨fun i => y (σ.symm i), Finset.mem_filter.mpr ⟨mem_ternaryRels.mpr ⟨fun i => (mem_ternaryRels.mp hy'.1).1 (σ.symm i), ?_⟩, by rw [hwt]; exact hy'.2⟩, by funext j; simp⟩
          have hsum : ∑ i : Fin 5, y (σ.symm i) * (u i : ℤ) = ∑ j : Fin 5, y j * (us j : ℤ) := by
            have := Equiv.sum_comp σ (fun i => y (σ.symm i) * (u i : ℤ))
            simpa [us] using this.symm
          rw [hsum]; exact (mem_ternaryRels.mp hy'.1).2)
        (fun x _ => by
          have hwt : l1Weight (fun j => x (σ j)) = l1Weight x := Equiv.sum_comp σ (fun j => (x j).natAbs)
          rw [hwt])
    have hO := hbij Odd
    have hE : ∑ x ∈ (ternaryRels u).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
        ∑ x ∈ (ternaryRels us).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
          (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
      have hne_iff : ∀ (w : Fin 5 → ℕ) (z : Fin 5 → ℤ), z ∈ ternaryRels w → (z ≠ 0 ↔ 0 < l1Weight z) := fun w z hz => by
        constructor
        · intro hne; by_contra h0; push Not at h0
          have h0' : l1Weight z = 0 := by omega
          have hsc : (supp z).card = 0 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp hz).1), h0']
          apply hne; funext i; by_contra hi
          have hzi : z i ≠ 0 := hi
          have hpos : 0 < (supp z).card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi⟩⟩
          omega
        · intro hpos h0; rw [h0, l1Weight_zero] at hpos; omega
      have h1 : (ternaryRels u).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) =
          (ternaryRels u).filter (fun z => 0 < l1Weight z ∧ Even (l1Weight z)) :=
        Finset.filter_congr fun z hz => by rw [hne_iff u z hz]
      have h2 : (ternaryRels us).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) =
          (ternaryRels us).filter (fun z => 0 < l1Weight z ∧ Even (l1Weight z)) :=
        Finset.filter_congr fun z hz => by rw [hne_iff us z hz]
      rw [h1, h2]; exact hbij (fun k => 0 < k ∧ Even k)
    rw [← hO, ← hE]; exact hrieszS
  -- Instantiate `check45` at `(us 0, us 1, us 2, us 3, us 4)`!
  have h0 := allIntRange_spec hchk (us 0 : ℤ) (by have := hus_pos 0; omega) (by have := hus_le10 0; omega)
  have h1 := allIntRange_spec h0 (us 1 : ℤ) (by omega) (by have := hus_le10 1; omega)
  have h2 := allIntRange_spec h1 (us 2 : ℤ) (by omega) (by have := hus_le10 2; omega)
  have h3 := allIntRange_spec h2 (us 3 : ℤ) (by omega) (by have := hus_le10 3; omega)
  have h4 := allIntRange_spec h3 (us 4 : ℤ) (by omega) (by have := hus_le10 4; omega)
  dsimp only at h4
  have hg_le : ¬ ((us 0 : ℤ)*(us 0 : ℤ) + (us 1 : ℤ)*(us 1 : ℤ) + (us 2 : ℤ)*(us 2 : ℤ) +
      (us 3 : ℤ)*(us 3 : ℤ) + (us 4 : ℤ)*(us 4 : ℤ) > 135) := by
    rw [Fin.sum_univ_five] at hus_sum; zify at hus_sum; nlinarith
  have hgd_eq : (Nat.gcd (us 0 : ℤ).natAbs (Nat.gcd (us 1 : ℤ).natAbs (Nat.gcd (us 2 : ℤ).natAbs
      (Nat.gcd (us 3 : ℤ).natAbs (us 4 : ℤ).natAbs))) != 1) = false := by
    simp [hus_gcd1]
  simp only [hg_le, ↓reduceIte, hgd_eq, Bool.false_eq_true] at h4
  by_cases hsurv : (allowSurv && (((us 0 : ℤ)==1 && (us 1 : ℤ)==2 && (us 2 : ℤ)==3 && (us 3 : ℤ)==5 && (us 4 : ℤ)==7) ||
      ((us 0 : ℤ)==1 && (us 1 : ℤ)==3 && (us 2 : ℤ)==4 && (us 3 : ℤ)==5 && (us 4 : ℤ)==7))) = true
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsurv
    refine ⟨u, H, σ, hsurv.1, ?_, linearIndependent_extendZeroEmb hS_card hH_li,
      fun k => by rw [sum_mul_extendZeroEmb]; exact hH_orth_vS k, hH_orth_u, ?_⟩
    · rcases hsurv.2 with ⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩ | ⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩
      · left; funext j; fin_cases j
        · dsimp; exact_mod_cast e0
        · dsimp; exact_mod_cast e1
        · dsimp; exact_mod_cast e2
        · dsimp; exact_mod_cast e3
        · dsimp; exact_mod_cast e4
      · right; funext j; fin_cases j
        · dsimp; exact_mod_cast e0
        · dsimp; exact_mod_cast e1
        · dsimp; exact_mod_cast e2
        · dsimp; exact_mod_cast e3
        · dsimp; exact_mod_cast e4
    · have hgram := gramMat_extendZeroEmb hS_card H
      have hgm_eq : ∀ {m : ℕ} (f : Fin 4 → Fin m → ℤ),
          gramMat (fun k i => (f k i : ℝ)) = (Matrix.of fun k i => (f k i : ℝ)) * (Matrix.of fun k i => (f k i : ℝ))ᵀ := by
        intro m f; ext a b; simp [gramMat, dotVec, Matrix.mul_apply]
      rw [← hgm_eq, hgram, hgm_eq]; exact hH_det
  · simp only [hsurv, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h4
    set r := riesz5 (us 0) (us 1) (us 2) (us 3) (us 4)
    have hr_sound := riesz5_sound us (rieszDelta n)
    have hgt16 : (16 : ℝ) * rieszDelta n < (r.1 : ℝ) * rieszDelta n + (r.2 : ℝ) := by linarith
    have hr1_le : (r.1 : ℝ) ≤ 16 := by exact_mod_cast h4.1
    have hr2_le : (r.1 : ℝ) * (dNum : ℝ) + (r.2 : ℝ) * (dDen : ℝ) ≤ 16 * (dNum : ℝ) := by exact_mod_cast h4.2
    have hdDen_pos : (0 : ℝ) < (dDen : ℝ) := Int.cast_pos.mpr hdDen
    have hδ_mul : (dNum : ℝ) ≤ rieszDelta n * (dDen : ℝ) := (div_le_iff₀ hdDen_pos).mp hδ_ge
    nlinarith

/-- **`(r = 4, a = 5)` Impossibility for `k = 18, 19` (`n = 17, 18`, `δ ≥ 7.581`):** -/
theorem rank4_supp5_impossible_of_delta_ge {n : ℕ} (hn : 2 ≤ n)
    (hδ_ge : (7581 : ℝ) / 1000 ≤ rieszDelta n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin n → ℤ}
    (hh_O : ∀ k : Fin 4, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin 4) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hS_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))).card = 5) :
    False := by
  have hδ_nn : 0 ≤ rieszDelta n := by linarith
  obtain ⟨_, _, _, htrue, _⟩ := rank4_supp5_classify_core hn hδ_nn hv_pos hv_inj hce
    hh_O hh_li hh_mono hh_span hh_greedy hS_card (dNum := 7581) (dDen := 1000) (by norm_num)
    (by norm_num at hδ_ge ⊢; exact hδ_ge) check45_seventeen
  exact Bool.noConfusion htrue

/-- Helper: `distToInt (k * (1 / 4)) ≥ 1 / 4` for `k ∈ {1, 2, 3, 5, 7}` and
`distToInt (k * (5 / 11)) ≥ 2 / 11` for `k ∈ {1, 3, 4, 5, 7}`. -/
private theorem distToInt_center_45_a {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7) :
    (1 : ℝ) / 4 ≤ distToInt ((k : ℝ) * (1 / 4)) := by
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact distToInt_ge_of_fract (r := 1 / 4) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact distToInt_ge_of_fract (r := 1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact distToInt_ge_of_fract (r := 3 / 4) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact distToInt_ge_of_fract (r := 1 / 4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact distToInt_ge_of_fract (r := 3 / 4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem distToInt_center_45_b {k : ℕ} (hk : k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7) :
    (2 : ℝ) / 11 ≤ distToInt ((k : ℝ) * (5 / 11)) := by
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact distToInt_ge_of_fract (r := 5 / 11) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact distToInt_ge_of_fract (r := 4 / 11) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact distToInt_ge_of_fract (r := 9 / 11) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact distToInt_ge_of_fract (r := 3 / 11) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact distToInt_ge_of_fract (r := 2 / 11) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **`(r = 4, a = 5)` Effective Determinant Bound `D_eff ≤ 60` for `k = 16, 17` (`n = 15, 16`):**
Uses the two equal-margin center points `t = 1/4` (on `(1,2,3,5,7)`, `g = 88`, `D_eff < 14`) and
`t = 5/11` (on `(1,3,4,5,7)`, `g = 100`, `D_eff < 57`), combined with
`weighted_flag_bound_of_dual_sublattice_center` and `speed_product_bound_of_schur_and_flag`. -/
theorem rank4_supp5_bound_of_delta_ge {n : ℕ} (hn15 : 15 ≤ n) (hn16 : n ≤ 16)
    (hδ_ge : (5137 : ℝ) / 1000 ≤ rieszDelta n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hc_pos : ∀ j : Fin (n - 1), 0 < flagC n j.1)
    (hc_ratio : ∀ j : Fin (n - 1), ∀ _hj : j.1 + 1 < n - 1,
      (4 : ℚ) / 3 * flagC n j.1 ≤ flagC n (j.1 + 1))
    {H_schur : ℝ} (hH_pos : 0 < H_schur)
    (hH_cert : ∀ (u : Fin n → ℝ), u ⟨0, by omega⟩ = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      H_schur * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
        (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - 4), shapeQ (u ⟨4 + 1 + j.1, by omega⟩))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin n → ℤ}
    (hh_O : ∀ k : Fin 4, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin 4) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hS_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))).card = 5) :
    ((speedProd v : ℝ) ^ 2) * (H_schur * (flagKSub n 4 : ℝ) / 60) ^ n < 1 := by
  have hδ_nn : 0 ≤ rieszDelta n := by linarith
  let S := suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
  obtain ⟨u, H, σ, _, hu_cases, hHext_li, hHext_orth, hH_orth_u, hHext_det⟩ :=
    rank4_supp5_classify_core (by omega) hδ_nn hv_pos hv_inj hce
      hh_O hh_li hh_mono hh_span hh_greedy hS_card (dNum := 5137) (dDen := 1000) (by norm_num)
      (by norm_num at hδ_ge ⊢; exact hδ_ge) check45_fifteen
  let Hext : Fin 4 → Fin n → ℤ := fun k => extendZeroEmb S hS_card (H k)
  have hK4_pos : 0 < flagKSub n 4 := flagKSub_pos (by omega)
  rcases hu_cases with hu1 | hu2
  · -- Survivor 1: `u ∘ σ = (1, 2, 3, 5, 7)`, `g = 88`, center `t = 1/4`, `dist ≥ 1/4`!
    have hg88 : ∑ j : Fin 5, (u j : ℝ) ^ 2 = 88 := by
      have heq : ∑ j : Fin 5, (u j : ℝ) ^ 2 = ∑ j : Fin 5, ((u (σ j) : ℝ) ^ 2) :=
        (Equiv.sum_comp σ (fun j => (u j : ℝ) ^ 2)).symm
      rw [heq, Fin.sum_univ_five]
      have h0 : u (σ 0) = 1 := congrFun hu1 0
      have h1 : u (σ 1) = 2 := congrFun hu1 1
      have h2 : u (σ 2) = 3 := congrFun hu1 2
      have h3 : u (σ 3) = 5 := congrFun hu1 3
      have h4 : u (σ 4) = 7 := congrFun hu1 4
      rw [h0, h1, h2, h3, h4]; norm_num
    have hn_or : n = 15 ∨ n = 16 := by omega
    let h_extra : ℚ := (1 : ℚ) / 4 - (1 : ℚ) / ((n : ℚ) + 1)
    let γ : ℚ := (4 * h_extra ^ 2 - flagB n (n - 1 - 4 - 1)) / flagC n (n - 1 - 4 - 1)
    have hhex_pos : 0 < h_extra := by
      dsimp only [h_extra]; rcases hn_or with h | h <;> rw [h] <;> norm_num
    have hhex_ge : flagB n (n - 1 - 4) ≤ 4 * h_extra ^ 2 := by
      dsimp only [h_extra]; rcases hn_or with h | h <;> rw [h] <;> norm_num [flagB]
    have hγ_ge : (88 : ℚ) / 60 ≤ γ := by
      dsimp only [γ, h_extra]; rcases hn_or with h | h <;> rw [h] <;> norm_num [flagB, flagC]
    have hγ_pos : 0 < γ := lt_of_lt_of_le (by norm_num) hγ_ge
    let θS : Fin 5 → ℝ := fun j => (u j : ℝ) * (1 / 4)
    let θ : Fin n → ℝ := extendHalfEmb S hS_card θS
    have hθ_orth : ∀ k : Fin 4, ∑ i : Fin n, (Hext k i : ℝ) * θ i = 0 :=
      extendHalfEmb_orth hS_card fun k => by
        dsimp only [θS]
        have h1 : ∑ j : Fin 5, (H k j : ℝ) * ((u j : ℝ) * (1 / 4)) =
            (1 / 4) * ∑ j : Fin 5, (H k j : ℝ) * (u j : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1]
        have h0 : ((∑ j : Fin 5, H k j * (u j : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hH_orth_u k
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h0
        rw [h0, mul_zero]
    have hθ_dist : ∀ i : Fin n, (1 : ℝ) / ((n : ℝ) + 1) + (h_extra : ℝ) ≤ distToInt (θ i) := by
      have heq : (1 : ℝ) / ((n : ℝ) + 1) + (h_extra : ℝ) = (1 : ℝ) / 4 := by
        dsimp [h_extra]; push_cast; ring
      rw [heq]
      refine extendHalfEmb_dist hS_card (by norm_num) fun j => distToInt_center_45_a ?_
      have hj : u j = (![1, 2, 3, 5, 7] : Fin 5 → ℕ) (σ.symm j) := by
        simpa using congrFun hu1 (σ.symm j)
      rw [hj]; generalize σ.symm j = k; fin_cases k <;> simp
    have hbound := speed_product_bound_of_schur_and_flag (n := n) (r := 4) (by omega) (by omega) (by omega)
      hv_pos hHext_li hHext_orth hH_pos (Rat.cast_pos.mpr (mul_pos hK4_pos hγ_pos)) (by norm_num : (0 : ℝ) < 88)
      hH_cert (by rw [hHext_det, hg88])
      (fun hq_pos hpw => weighted_flag_bound_of_dual_sublattice_center (by omega) (by omega) (by omega)
        hprev hc_pos hc_ratio hv_pos hprim hce hq_pos hpw hHext_li hHext_orth h_extra hhex_pos hhex_ge θ hθ_orth hθ_dist)
    have hratio : H_schur * (flagKSub n 4 : ℝ) / 60 ≤ H_schur * ((flagKSub n 4 * γ : ℚ) : ℝ) / 88 := by
      have hγR : (88 : ℝ) / 60 ≤ (γ : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hγ_ge; push_cast at h'; exact h'
      have hKR : (0 : ℝ) < (flagKSub n 4 : ℝ) := Rat.cast_pos.mpr hK4_pos
      rw [Rat.cast_mul]
      have h1 : (88 : ℝ) / 60 * (H_schur * (flagKSub n 4 : ℝ)) ≤ (γ : ℝ) * (H_schur * (flagKSub n 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hγR (le_of_lt (mul_pos hH_pos hKR))
      linarith
    have hpow : (H_schur * (flagKSub n 4 : ℝ) / 60) ^ n ≤
        (H_schur * ((flagKSub n 4 * γ : ℚ) : ℝ) / 88) ^ n :=
      pow_le_pow_left₀ (by have := Rat.cast_pos (K := ℝ).mpr hK4_pos; positivity) hratio n
    have hsp_nn : 0 ≤ (speedProd v : ℝ) ^ 2 := sq_nonneg _
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow hsp_nn) hbound
  · -- Survivor 2: `u ∘ σ = (1, 3, 4, 5, 7)`, `g = 100`, center `t = 5/11`, `dist ≥ 2/11`!
    have hg100 : ∑ j : Fin 5, (u j : ℝ) ^ 2 = 100 := by
      have heq : ∑ j : Fin 5, (u j : ℝ) ^ 2 = ∑ j : Fin 5, ((u (σ j) : ℝ) ^ 2) :=
        (Equiv.sum_comp σ (fun j => (u j : ℝ) ^ 2)).symm
      rw [heq, Fin.sum_univ_five]
      have h0 : u (σ 0) = 1 := congrFun hu2 0
      have h1 : u (σ 1) = 3 := congrFun hu2 1
      have h2 : u (σ 2) = 4 := congrFun hu2 2
      have h3 : u (σ 3) = 5 := congrFun hu2 3
      have h4 : u (σ 4) = 7 := congrFun hu2 4
      rw [h0, h1, h2, h3, h4]; norm_num
    have hn_or : n = 15 ∨ n = 16 := by omega
    let h_extra : ℚ := (2 : ℚ) / 11 - (1 : ℚ) / ((n : ℚ) + 1)
    let γ : ℚ := (4 * h_extra ^ 2 - flagB n (n - 1 - 4 - 1)) / flagC n (n - 1 - 4 - 1)
    have hhex_pos : 0 < h_extra := by
      dsimp only [h_extra]; rcases hn_or with h | h <;> rw [h] <;> norm_num
    have hhex_ge : flagB n (n - 1 - 4) ≤ 4 * h_extra ^ 2 := by
      dsimp only [h_extra]; rcases hn_or with h | h <;> rw [h] <;> norm_num [flagB]
    have hγ_ge : (100 : ℚ) / 60 ≤ γ := by
      dsimp only [γ, h_extra]; rcases hn_or with h | h <;> rw [h] <;> norm_num [flagB, flagC]
    have hγ_pos : 0 < γ := lt_of_lt_of_le (by norm_num) hγ_ge
    let θS : Fin 5 → ℝ := fun j => (u j : ℝ) * (5 / 11)
    let θ : Fin n → ℝ := extendHalfEmb S hS_card θS
    have hθ_orth : ∀ k : Fin 4, ∑ i : Fin n, (Hext k i : ℝ) * θ i = 0 :=
      extendHalfEmb_orth hS_card fun k => by
        dsimp only [θS]
        have h1 : ∑ j : Fin 5, (H k j : ℝ) * ((u j : ℝ) * (5 / 11)) =
            (5 / 11) * ∑ j : Fin 5, (H k j : ℝ) * (u j : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1]
        have h0 : ((∑ j : Fin 5, H k j * (u j : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hH_orth_u k
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h0
        rw [h0, mul_zero]
    have hθ_dist : ∀ i : Fin n, (1 : ℝ) / ((n : ℝ) + 1) + (h_extra : ℝ) ≤ distToInt (θ i) := by
      have heq : (1 : ℝ) / ((n : ℝ) + 1) + (h_extra : ℝ) = (2 : ℝ) / 11 := by
        dsimp [h_extra]; push_cast; ring
      rw [heq]
      refine extendHalfEmb_dist hS_card (by norm_num) fun j => distToInt_center_45_b ?_
      have hj : u j = (![1, 3, 4, 5, 7] : Fin 5 → ℕ) (σ.symm j) := by
        simpa using congrFun hu2 (σ.symm j)
      rw [hj]; generalize σ.symm j = k; fin_cases k <;> simp
    have hbound := speed_product_bound_of_schur_and_flag (n := n) (r := 4) (by omega) (by omega) (by omega)
      hv_pos hHext_li hHext_orth hH_pos (Rat.cast_pos.mpr (mul_pos hK4_pos hγ_pos)) (by norm_num : (0 : ℝ) < 100)
      hH_cert (by rw [hHext_det, hg100])
      (fun hq_pos hpw => weighted_flag_bound_of_dual_sublattice_center (by omega) (by omega) (by omega)
        hprev hc_pos hc_ratio hv_pos hprim hce hq_pos hpw hHext_li hHext_orth h_extra hhex_pos hhex_ge θ hθ_orth hθ_dist)
    have hratio : H_schur * (flagKSub n 4 : ℝ) / 60 ≤ H_schur * ((flagKSub n 4 * γ : ℚ) : ℝ) / 100 := by
      have hγR : (100 : ℝ) / 60 ≤ (γ : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hγ_ge; push_cast at h'; exact h'
      have hKR : (0 : ℝ) < (flagKSub n 4 : ℝ) := Rat.cast_pos.mpr hK4_pos
      rw [Rat.cast_mul]
      have h1 : (100 : ℝ) / 60 * (H_schur * (flagKSub n 4 : ℝ)) ≤ (γ : ℝ) * (H_schur * (flagKSub n 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hγR (le_of_lt (mul_pos hH_pos hKR))
      linarith
    have hpow : (H_schur * (flagKSub n 4 : ℝ) / 60) ^ n ≤
        (H_schur * ((flagKSub n 4 * γ : ℚ) : ℝ) / 100) ^ n :=
      pow_le_pow_left₀ (by have := Rat.cast_pos (K := ℝ).mpr hK4_pos; positivity) hratio n
    have hsp_nn : 0 ≤ (speedProd v : ℝ) ^ 2 := sq_nonneg _
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow hsp_nn) hbound

/-! ### Subsection 4.3: Algebraic `(3, 3, 3, 5)` Determinant Bound `det(H Hᵀ) ≤ 126` on `Fin 6` -/

/-- Helper: block-Hadamard bound `det(gramMat f) ≤ (‖f a‖² ‖f b‖² - (f a · f b)²) * ∏_{c ≠ a, b} ‖f c‖²`
for `Fin 4` vectors! -/
private theorem gramMat_fin4_pair_bound {m : ℕ} (f : Fin 4 → Fin m → ℝ) (a b : Fin 4) (hab : a ≠ b) :
    (gramMat f).det ≤ (normSq (f a) * normSq (f b) - (dotVec (f a) (f b)) ^ 2) *
      ∏ c ∈ (Finset.univ.erase a).erase b, normSq (f c) := by
  classical
  -- Reindex `Fin 4` so `0 ↦ a, 1 ↦ b`, then use `gramMat_det_le_prod_normSq` after Gram–Schmidt!
  -- Actually simpler: build explicit `σ : Equiv.Perm (Fin 4)` with `σ 0 = a, σ 1 = b`,
  -- then `det(gramMat (f ∘ σ)) = det(gramMat f)`, and apply `gramMat_det_le_prod_normSq` to
  -- `g 0 = f (σ 0), g 1 = f (σ 1) - (dot/normSq) • f (σ 0), g 2 = f (σ 2), g 3 = f (σ 3)`!
  let rem := (Finset.univ.erase a).erase b
  have hrem_card : rem.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  let eRem : Fin 2 ≃ rem := (rem.equivFinOfCardEq hrem_card).symm
  let c0 : Fin 4 := (eRem 0).1
  let c1 : Fin 4 := (eRem 1).1
  have hc0_mem : c0 ∈ rem := (eRem 0).2
  have hc1_mem : c1 ∈ rem := (eRem 1).2
  have hc01 : c0 ≠ c1 := fun h => by
    have : eRem 0 = eRem 1 := Subtype.ext h
    exact absurd (eRem.injective this) (by decide)
  have hc0_a : c0 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc0_mem).2).1
  have hc0_b : c0 ≠ b := (Finset.mem_erase.mp hc0_mem).1
  have hc1_a : c1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc1_mem).2).1
  have hc1_b : c1 ≠ b := (Finset.mem_erase.mp hc1_mem).1
  let f' : Fin 4 → Fin m → ℝ := ![f a, f b, f c0, f c1]
  let σfun : Fin 4 → Fin 4 := ![a, b, c0, c1]
  have hσ_inj : Function.Injective σfun := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [σfun] at hij
    all_goals first
      | rfl
      | exact absurd hij hab
      | exact absurd hij.symm hab
      | exact absurd hij hc0_a
      | exact absurd hij.symm hc0_a
      | exact absurd hij hc0_b
      | exact absurd hij.symm hc0_b
      | exact absurd hij hc1_a
      | exact absurd hij.symm hc1_a
      | exact absurd hij hc1_b
      | exact absurd hij.symm hc1_b
      | exact absurd hij hc01
      | exact absurd hij.symm hc01
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
  have hf'_eq : f' = f ∘ σ := by funext i; fin_cases i <;> rfl
  have hdet_eq : (gramMat f).det = (gramMat f').det := by
    rw [hf'_eq]
    have hre : gramMat (f ∘ σ) = Matrix.reindex σ.symm σ.symm (gramMat f) := by
      ext i j; simp [gramMat, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hre, Matrix.det_reindex_self]
  rw [hdet_eq]
  have hprod_rem : ∏ c ∈ rem, normSq (f c) = normSq (f c0) * normSq (f c1) := by
    have hrem_eq : rem = {c0, c1} := by
      have hsub : ({c0, c1} : Finset (Fin 4)) ⊆ rem := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact hc0_mem; exact hc1_mem
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hc01, hrem_card])).symm
    rw [hrem_eq, Finset.prod_pair hc01]
  rw [hprod_rem]
  by_cases ha0 : normSq (f a) = 0
  · have hfa0 : f a = 0 := by
      by_contra hne; exact absurd ha0 (ne_of_gt (normSq_pos hne))
    have hrow0 : ∀ j : Fin 4, gramMat f' 0 j = 0 := fun j => by
      simp [gramMat, f', hfa0, dotVec_zero_left]
    have hdet0 : (gramMat f').det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 hrow0
    have hdot0 : dotVec (f a) (f b) = 0 := by rw [hfa0, dotVec_zero_left]
    rw [hdet0, ha0, hdot0]; norm_num
  · have ha_pos : 0 < normSq (f a) := lt_of_le_of_ne (normSq_nonneg _) (Ne.symm ha0)
    let μ : ℝ := dotVec (f b) (f a) / normSq (f a)
    let g : Fin 4 → Fin m → ℝ := ![f a, f b - μ • f a, f c0, f c1]
    -- Elementary row op `L * gramMat f' * Lᵀ = gramMat g` with `det L = 1`!
    let L : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
      if i = j then 1 else if i = 1 ∧ j = 0 then -μ else 0
    have hL_lt : L.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      simp [L, ne_of_lt hlt, show ¬ (i = 1 ∧ j = 0) by intro ⟨h1, h2⟩; subst h1; subst h2; exact absurd hlt (by decide)]
    have hL_det : L.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular L hL_lt]
      exact Finset.prod_eq_one fun i _ => by simp [L]
    have hg_mat : gramMat g = L * gramMat f' * Lᵀ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, gramMat, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;>
        simp [g, f', L, Fin.sum_univ_four, dotVec_sub_left, dotVec_sub_right, dotVec_smul_left,
          dotVec_smul_right] <;> ring
    have hdet_g : (gramMat f').det = (gramMat g).det := by
      rw [hg_mat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det]; ring
    rw [hdet_g]
    have hhad := gramMat_det_le_prod_normSq g
    rw [Fin.prod_univ_four] at hhad
    have hnorm_g1 : normSq (g 1) = (normSq (f a) * normSq (f b) - (dotVec (f a) (f b)) ^ 2) / normSq (f a) := by
      dsimp only [g, μ, Matrix.cons_val_one, Matrix.cons_val_zero]
      unfold normSq
      rw [dotVec_sub_left, dotVec_sub_right, dotVec_sub_right, dotVec_smul_left, dotVec_smul_right,
        dotVec_smul_left, dotVec_smul_right]
      have hcomm : dotVec (f b) (f a) = dotVec (f a) (f b) := dotVec_comm _ _
      rw [hcomm]
      have hne : dotVec (f a) (f a) ≠ 0 := ne_of_gt ha_pos
      field_simp [hne]; ring
    have hprod_eq : normSq (g 0) * normSq (g 1) * normSq (g 2) * normSq (g 3) =
        (normSq (f a) * normSq (f b) - (dotVec (f a) (f b)) ^ 2) * (normSq (f c0) * normSq (f c1)) := by
      rw [hnorm_g1]
      dsimp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hne : normSq (f a) ≠ 0 := ne_of_gt ha_pos
      field_simp [hne]
    linarith

/-- **Algebraic `(3, 3, 3, 5)` Determinant Bound on `Fin 6` (`gramDet_3335_le_126`):**
Any 4 ternary relations `h : Fin 4 → Fin 6 → ℤ` orthogonal to positive `v : Fin 6 → ℕ` with
weights `(3, 3, 3, 5)` satisfy `det(H Hᵀ) ≤ 126`. -/
theorem gramDet_3335_le_126 {v : Fin 6 → ℕ} (hv_pos : ∀ i, 0 < v i)
    {h : Fin 4 → Fin 6 → ℤ} (hh_rels : ∀ k : Fin 4, h k ∈ ternaryRels v)
    (hwt0 : l1Weight (h 0) = 3) (hwt1 : l1Weight (h 1) = 3)
    (hwt2 : l1Weight (h 2) = 3) (hwt3 : l1Weight (h 3) = 5) :
    ((Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ).det ≤ 126 := by
  classical
  have hgm : (Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ =
      gramMat (fun k => vecR (h k)) := by
    ext a b; simp [gramMat, dotVec, vecR, Matrix.mul_apply]
  rw [hgm]
  have hnorm : ∀ k : Fin 4, normSq (vecR (h k)) = (l1Weight (h k) : ℝ) := fun k =>
    normSq_vecR_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels k)).1)
  have hdotZ : ∀ a b : Fin 4, dotVec (vecR (h a)) (vecR (h b)) = ((∑ i : Fin 6, h a i * h b i : ℤ) : ℝ) := by
    intro a b; simp [dotVec, vecR]
  -- Case 1: some `a ∈ {0, 1, 2}` has `h a · h 3 ≠ 0` ⇒ `det ≤ 3 * 3 * (3 * 5 - 1) = 126`!
  by_cases h3nz : ∃ a : Fin 3, ∑ i : Fin 6, h ⟨a.1, by omega⟩ i * h 3 i ≠ 0
  · obtain ⟨a, ha_ne⟩ := h3nz
    let a4 : Fin 4 := ⟨a.1, by omega⟩
    have ha3 : a4 ≠ 3 := by intro heq; have := congrArg Fin.val heq; dsimp [a4] at this; omega
    have hbd := gramMat_fin4_pair_bound (fun k => vecR (h k)) a4 3 ha3
    have hsq1 : (1 : ℝ) ≤ (dotVec (vecR (h a4)) (vecR (h 3))) ^ 2 := by
      rw [hdotZ]; have habs : (1 : ℤ) ≤ |∑ i : Fin 6, h a4 i * h 3 i| := Int.one_le_abs ha_ne
      have h1 : (1 : ℤ) ≤ (∑ i : Fin 6, h a4 i * h 3 i) ^ 2 := by nlinarith [sq_abs (∑ i : Fin 6, h a4 i * h 3 i)]
      exact_mod_cast h1
    have hprod9 : ∏ c ∈ (Finset.univ.erase a4).erase 3, normSq (vecR (h c)) = 9 := by
      have ha4_val : a4 = 0 ∨ a4 = 1 ∨ a4 = 2 := by fin_cases a <;> simp [a4]
      rcases ha4_val with heq | heq | heq <;> rw [heq]
      · have hset : ((Finset.univ.erase (0 : Fin 4)).erase 3) = {1, 2} := by decide
        rw [hset, Finset.prod_pair (by decide), hnorm 1, hnorm 2, hwt1, hwt2]; norm_num
      · have hset : ((Finset.univ.erase (1 : Fin 4)).erase 3) = {0, 2} := by decide
        rw [hset, Finset.prod_pair (by decide), hnorm 0, hnorm 2, hwt0, hwt2]; norm_num
      · have hset : ((Finset.univ.erase (2 : Fin 4)).erase 3) = {0, 1} := by decide
        rw [hset, Finset.prod_pair (by decide), hnorm 0, hnorm 1, hwt0, hwt1]; norm_num
    have hna : normSq (vecR (h a4)) = 3 := by
      rw [hnorm]; fin_cases a <;> simp [a4, hwt0, hwt1, hwt2]
    have hn3 : normSq (vecR (h 3)) = 5 := by rw [hnorm, hwt3]; norm_num
    rw [hprod9, hna, hn3] at hbd; linarith
  -- Case 2: some `a ≠ b ∈ {0, 1, 2}` has `h a · h b ≠ 0` ⇒ `det ≤ (3 * 3 - 1) * 3 * 5 = 120 ≤ 126`!
  by_cases h12nz : ∃ a b : Fin 3, a ≠ b ∧ ∑ i : Fin 6, h ⟨a.1, by omega⟩ i * h ⟨b.1, by omega⟩ i ≠ 0
  · obtain ⟨a, b, hab, hne⟩ := h12nz
    let a4 : Fin 4 := ⟨a.1, by omega⟩
    let b4 : Fin 4 := ⟨b.1, by omega⟩
    have hab4 : a4 ≠ b4 := fun heq => hab (Fin.ext (by have := congrArg Fin.val heq; simpa [a4, b4] using this))
    have hbd := gramMat_fin4_pair_bound (fun k => vecR (h k)) a4 b4 hab4
    have hsq1 : (1 : ℝ) ≤ (dotVec (vecR (h a4)) (vecR (h b4))) ^ 2 := by
      rw [hdotZ]; have habs : (1 : ℤ) ≤ |∑ i : Fin 6, h a4 i * h b4 i| := Int.one_le_abs hne
      have h1 : (1 : ℤ) ≤ (∑ i : Fin 6, h a4 i * h b4 i) ^ 2 := by nlinarith [sq_abs (∑ i : Fin 6, h a4 i * h b4 i)]
      exact_mod_cast h1
    have hprod15 : ∏ c ∈ (Finset.univ.erase a4).erase b4, normSq (vecR (h c)) = 15 := by
      fin_cases a <;> fin_cases b <;> simp [a4, b4] at hab ⊢
      · have : ((Finset.univ.erase (0 : Fin 4)).erase 1) = {2, 3} := by decide
        rw [this, Finset.prod_pair (by decide), hnorm 2, hnorm 3, hwt2, hwt3]; norm_num
      · have : ((Finset.univ.erase (0 : Fin 4)).erase 2) = {1, 3} := by decide
        rw [this, Finset.prod_pair (by decide), hnorm 1, hnorm 3, hwt1, hwt3]; norm_num
      · have : ((Finset.univ.erase (1 : Fin 4)).erase 0) = {2, 3} := by decide
        rw [this, Finset.prod_pair (by decide), hnorm 2, hnorm 3, hwt2, hwt3]; norm_num
      · have : ((Finset.univ.erase (1 : Fin 4)).erase 2) = {0, 3} := by decide
        rw [this, Finset.prod_pair (by decide), hnorm 0, hnorm 3, hwt0, hwt3]; norm_num
      · have : ((Finset.univ.erase (2 : Fin 4)).erase 0) = {1, 3} := by decide
        rw [this, Finset.prod_pair (by decide), hnorm 1, hnorm 3, hwt1, hwt3]; norm_num
      · have : ((Finset.univ.erase (2 : Fin 4)).erase 1) = {0, 3} := by decide
        rw [this, Finset.prod_pair (by decide), hnorm 0, hnorm 3, hwt0, hwt3]; norm_num
    have hna : normSq (vecR (h a4)) = 3 := by rw [hnorm]; fin_cases a <;> simp [a4, hwt0, hwt1, hwt2]
    have hnb : normSq (vecR (h b4)) = 3 := by rw [hnorm]; fin_cases b <;> simp [b4, hwt0, hwt1, hwt2]
    rw [hprod15, hna, hnb] at hbd; linarith
  -- Case 3: ALL four vectors `h 0, h 1, h 2, h 3` are mutually orthogonal! Impossible with `v > 0`!
  exfalso
  push Not at h3nz h12nz
  -- `h 3` has weight 5 on `Fin 6`, so it has a unique zero coordinate `i*`!
  have hsc3 : (supp (h 3)).card = 5 := by
    rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels 3)).1), hwt3]
  have hzero3_ex : ∃ i0 : Fin 6, h 3 i0 = 0 := by
    by_contra hall; push Not at hall
    have hu : supp (h 3) = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i⟩
    rw [hu, Finset.card_univ, Fintype.card_fin] at hsc3; omega
  obtain ⟨i0, hi0⟩ := hzero3_ex
  have h3_nz_other : ∀ i : Fin 6, i ≠ i0 → h 3 i ≠ 0 := by
    intro i hne hi
    have hsub : supp (h 3) ⊆ (Finset.univ.erase i0).erase i := fun j hj => by
      have hjne := (Finset.mem_filter.mp hj).2
      refine Finset.mem_erase.mpr ⟨fun h => hjne (h ▸ hi), Finset.mem_erase.mpr ⟨fun h => hjne (h ▸ hi0), Finset.mem_univ _⟩⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin] at hcard
    omega
  -- Each `h k` (`k ∈ {0,1,2}`) is orthogonal to `h 3`, so `|supp (h k) ∩ supp (h 3)|` is even, hence `h k i0 ≠ 0`!
  have hk_i0_ne : ∀ a : Fin 3, h ⟨a.1, by omega⟩ i0 ≠ 0 := fun a => by
    intro h0
    have hdot := h3nz a
    -- Sum of 3 terms in `{1, -1}` cannot be 0 (it is odd mod 2)!
    have hmod2 : (∑ i : Fin 6, h ⟨a.1, by omega⟩ i * h 3 i) % 2 = 1 := by
      have hterm : ∀ i : Fin 6, (h ⟨a.1, by omega⟩ i * h 3 i : ZMod 2) = (if h ⟨a.1, by omega⟩ i ≠ 0 then 1 else 0) := fun i => by
        by_cases hii : i = i0
        · rw [hii, h0, hi0]; simp
        · have h3i : h 3 i = 1 ∨ h 3 i = -1 := by
            rcases (mem_ternaryRels.mp (hh_rels 3)).1 i with h' | h' | h'
            · exact Or.inr h'
            · exact absurd h' (h3_nz_other i hii)
            · exact Or.inl h'
          rcases (mem_ternaryRels.mp (hh_rels ⟨a.1, by omega⟩)).1 i with h' | h' | h' <;>
            rcases h3i with g | g <;> simp [h', g]
      have hsum2 : ((∑ i : Fin 6, h ⟨a.1, by omega⟩ i * h 3 i : ℤ) : ZMod 2) = 1 := by
        rw [Int.cast_sum]
        have heq : (∑ i : Fin 6, ((h ⟨a.1, by omega⟩ i * h 3 i : ℤ) : ZMod 2)) =
            ((supp (h ⟨a.1, by omega⟩)).card : ZMod 2) := by
          unfold supp
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul, hterm i]; split_ifs <;> simp
        rw [heq, supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels ⟨a.1, by omega⟩)).1)]
        have hw3 : l1Weight (h ⟨a.1, by omega⟩) = 3 := by fin_cases a <;> simp [hwt0, hwt1, hwt2]
        rw [hw3]; decide
      rw [hdot, Int.cast_zero] at hsum2; exact absurd hsum2 (by decide)
    omega
  -- Sign-normalize `g k = (h k i0) • h k` (`k ∈ {0, 1, 2}`): `g k i0 = 1`, `g k · v = 0`, `g k · g l = 0` (`k ≠ l`)!
  let g : Fin 3 → Fin 6 → ℤ := fun a i => h ⟨a.1, by omega⟩ i0 * h ⟨a.1, by omega⟩ i
  have hg_i0 : ∀ a : Fin 3, g a i0 = 1 := fun a => by
    dsimp [g]
    rcases (mem_ternaryRels.mp (hh_rels ⟨a.1, by omega⟩)).1 i0 with h' | h' | h'
    · simp [h']
    · exact absurd h' (hk_i0_ne a)
    · simp [h']
  have hg_box : ∀ a : Fin 3, ∀ i : Fin 6, g a i = -1 ∨ g a i = 0 ∨ g a i = 1 := fun a i => by
    dsimp [g]
    rcases (mem_ternaryRels.mp (hh_rels ⟨a.1, by omega⟩)).1 i0 with h1 | h1 | h1 <;>
      rcases (mem_ternaryRels.mp (hh_rels ⟨a.1, by omega⟩)).1 i with h2 | h2 | h2 <;> simp [h1, h2]
  have hg_orth_v : ∀ a : Fin 3, ∑ i : Fin 6, g a i * (v i : ℤ) = 0 := fun a => by
    dsimp [g]
    calc ∑ i : Fin 6, h ⟨a.1, by omega⟩ i0 * h ⟨a.1, by omega⟩ i * (v i : ℤ)
        = h ⟨a.1, by omega⟩ i0 * ∑ i : Fin 6, h ⟨a.1, by omega⟩ i * (v i : ℤ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [(mem_ternaryRels.mp (hh_rels ⟨a.1, by omega⟩)).2, mul_zero]
  have hg_orth : ∀ a b : Fin 3, a ≠ b → ∑ i : Fin 6, g a i * g b i = 0 := fun a b hab => by
    dsimp [g]
    calc ∑ i : Fin 6, (h ⟨a.1, by omega⟩ i0 * h ⟨a.1, by omega⟩ i) * (h ⟨b.1, by omega⟩ i0 * h ⟨b.1, by omega⟩ i)
        = (h ⟨a.1, by omega⟩ i0 * h ⟨b.1, by omega⟩ i0) * ∑ i : Fin 6, h ⟨a.1, by omega⟩ i * h ⟨b.1, by omega⟩ i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h12nz a b hab, mul_zero]
  have hg_wt : ∀ a : Fin 3, (Finset.univ.filter fun i : Fin 6 => g a i ≠ 0).card = 3 := fun a => by
    have heq : (Finset.univ.filter fun i : Fin 6 => g a i ≠ 0) = supp (h ⟨a.1, by omega⟩) := by
      ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, g, mul_ne_zero_iff]
      exact ⟨fun h' => h'.2, fun h' => ⟨hk_i0_ne a, h'⟩⟩
    rw [heq, supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels ⟨a.1, by omega⟩)).1)]
    fin_cases a <;> simp [hwt0, hwt1, hwt2]
  -- Look at `s_i = g 0 i + g 1 i + g 2 i`!
  -- `∑ i, (g 0 i + g 1 i + g 2 i)^2 = ∑ a, ‖g a‖² + 2 ∑_{a < b} g a · g b = 3 + 3 + 3 + 0 = 9`!
  -- AND at `i = i0`, `(g 0 i0 + g 1 i0 + g 2 i0)^2 = (1 + 1 + 1)^2 = 9`!
  -- THEREFORE for EVERY `i ≠ i0`, `(g 0 i + g 1 i + g 2 i)^2 = 0`, i.e. `g 0 i + g 1 i + g 2 i = 0`!!
  -- Hence `∑ i, (g 0 i + g 1 i + g 2 i) * v i = 3 * v i0 = 0`, contradicting `v i0 > 0`!!
  have hsum_sq9 : ∑ i : Fin 6, (g 0 i + g 1 i + g 2 i) ^ 2 = 9 := by
    have hnorm3 : ∀ a : Fin 3, ∑ i : Fin 6, (g a i) ^ 2 = 3 := fun a => by
      have h1 : ∑ i : Fin 6, (g a i) ^ 2 = ((Finset.univ.filter fun i : Fin 6 => g a i ≠ 0).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => by rcases hg_box a i with h' | h' | h' <;> simp [h']
      rw [h1, hg_wt a]; norm_num
    have hexp : ∑ i : Fin 6, (g 0 i + g 1 i + g 2 i) ^ 2 =
        (∑ i : Fin 6, (g 0 i) ^ 2) + (∑ i : Fin 6, (g 1 i) ^ 2) + (∑ i : Fin 6, (g 2 i) ^ 2) +
        2 * (∑ i : Fin 6, g 0 i * g 1 i) + 2 * (∑ i : Fin 6, g 0 i * g 2 i) + 2 * (∑ i : Fin 6, g 1 i * g 2 i) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hnorm3 0, hnorm3 1, hnorm3 2, hg_orth 0 1 (by decide), hg_orth 0 2 (by decide),
      hg_orth 1 2 (by decide)]; norm_num
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0), hg_i0 0, hg_i0 1, hg_i0 2] at hsum_sq9
  have hrest0 : ∑ i ∈ Finset.univ.erase i0, (g 0 i + g 1 i + g 2 i) ^ 2 = 0 := by linarith
  have hall0 : ∀ i ∈ Finset.univ.erase i0, g 0 i + g 1 i + g 2 i = 0 := fun i hi => by
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hrest0 i hi
    exact sq_eq_zero_iff.mp hsq0
  have hv0 : 3 * (v i0 : ℤ) = 0 := by
    have hsum0 : ∑ i : Fin 6, (g 0 i + g 1 i + g 2 i) * (v i : ℤ) = 0 := by
      have hexp : ∑ i : Fin 6, (g 0 i + g 1 i + g 2 i) * (v i : ℤ) =
          (∑ i : Fin 6, g 0 i * (v i : ℤ)) + (∑ i : Fin 6, g 1 i * (v i : ℤ)) + (∑ i : Fin 6, g 2 i * (v i : ℤ)) := by
        simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hg_orth_v 0, hg_orth_v 1, hg_orth_v 2]; norm_num
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0), hg_i0 0, hg_i0 1, hg_i0 2] at hsum0
    have hrest_v : ∑ i ∈ Finset.univ.erase i0, (g 0 i + g 1 i + g 2 i) * (v i : ℤ) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hall0 i hi, zero_mul]
    rw [hrest_v, add_zero] at hsum0; linarith
  have hpos := hv_pos i0; omega

/-! ### Subsection 4.4: Direct `(r = 4, a = 6)` Classification (`(3, 3, 5, 5)` & `(3, 3, 3, 5)`) -/

section Sec44Decide

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-- Compact 6-tuple representation for pure-kernel `(r = 4, a = 6)` verification. -/
abbrev V6 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
/-- Permutation of `Fin 6` represented as a 6-tuple of `ℕ`. -/
abbrev Perm6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
/-- Sign vector in `{-1, 1}^6`. -/
abbrev Sign6 := V6

def dot6 (a b : V6) : ℤ :=
  a.1*b.1 + a.2.1*b.2.1 + a.2.2.1*b.2.2.1 + a.2.2.2.1*b.2.2.2.1 +
  a.2.2.2.2.1*b.2.2.2.2.1 + a.2.2.2.2.2*b.2.2.2.2.2

def get6 (a : V6) : ℕ → ℤ
  | 0 => a.1 | 1 => a.2.1 | 2 => a.2.2.1 | 3 => a.2.2.2.1 | 4 => a.2.2.2.2.1 | _ => a.2.2.2.2.2

def negV6 (a : V6) : V6 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2.1, -a.2.2.2.2.2)

def normLine6 (h : V6) : V6 :=
  let fnz : ℤ :=
    if h.1 != 0 then h.1 else if h.2.1 != 0 then h.2.1 else if h.2.2.1 != 0 then h.2.2.1
    else if h.2.2.2.1 != 0 then h.2.2.2.1 else if h.2.2.2.2.1 != 0 then h.2.2.2.2.1 else h.2.2.2.2.2
  if fnz == -1 then negV6 h else h

def applySP6 (p : Perm6) (e : Sign6) (h : V6) : V6 :=
  (e.1 * get6 h p.1, e.2.1 * get6 h p.2.1, e.2.2.1 * get6 h p.2.2.1,
   e.2.2.2.1 * get6 h p.2.2.2.1, e.2.2.2.2.1 * get6 h p.2.2.2.2.1, e.2.2.2.2.2 * get6 h p.2.2.2.2.2)

def isValidSP6 (p : Perm6) (e : Sign6) : Bool :=
  let p0 := p.1; let p1 := p.2.1; let p2 := p.2.2.1
  let p3 := p.2.2.2.1; let p4 := p.2.2.2.2.1; let p5 := p.2.2.2.2.2
  p0 < 6 && p1 < 6 && p2 < 6 && p3 < 6 && p4 < 6 && p5 < 6 &&
  p0 != p1 && p0 != p2 && p0 != p3 && p0 != p4 && p0 != p5 &&
  p1 != p2 && p1 != p3 && p1 != p4 && p1 != p5 &&
  p2 != p3 && p2 != p4 && p2 != p5 && p3 != p4 && p3 != p5 && p4 != p5 &&
  (e.1 == 1 || e.1 == -1) && (e.2.1 == 1 || e.2.1 == -1) && (e.2.2.1 == 1 || e.2.2.1 == -1) &&
  (e.2.2.2.1 == 1 || e.2.2.2.1 == -1) && (e.2.2.2.2.1 == 1 || e.2.2.2.2.1 == -1) &&
  (e.2.2.2.2.2 == 1 || e.2.2.2.2.2 == -1)

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℤ) : ℤ :=
  a00*(a11*a22 - a12*a21) - a01*(a10*a22 - a12*a20) + a02*(a10*a21 - a11*a20)

def det4 (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ℤ) : ℤ :=
  a00 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 -
  a01 * det3 a10 a12 a13 a20 a22 a23 a30 a32 a33 +
  a02 * det3 a10 a11 a13 a20 a21 a23 a30 a31 a33 -
  a03 * det3 a10 a11 a12 a20 a21 a22 a30 a31 a32

def gramDet4 (h0 h1 h2 h3 : V6) : ℤ :=
  let g00 := dot6 h0 h0; let g01 := dot6 h0 h1; let g02 := dot6 h0 h2; let g03 := dot6 h0 h3
  let g11 := dot6 h1 h1; let g12 := dot6 h1 h2; let g13 := dot6 h1 h3
  let g22 := dot6 h2 h2; let g23 := dot6 h2 h3; let g33 := dot6 h3 h3
  det4 g00 g01 g02 g03 g01 g11 g12 g13 g02 g12 g22 g23 g03 g13 g23 g33

def colDet4 (h0 h1 h2 h3 : V6) (c0 c1 c2 c3 : ℕ) : ℤ :=
  det4 (get6 h0 c0) (get6 h0 c1) (get6 h0 c2) (get6 h0 c3)
       (get6 h1 c0) (get6 h1 c1) (get6 h1 c2) (get6 h1 c3)
       (get6 h2 c0) (get6 h2 c1) (get6 h2 c2) (get6 h2 c3)
       (get6 h3 c0) (get6 h3 c1) (get6 h3 c2) (get6 h3 c3)

def primV6 (v : V6) : V6 :=
  let g : ℤ := Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs (Nat.gcd v.2.2.1.natAbs
    (Nat.gcd v.2.2.2.1.natAbs (Nat.gcd v.2.2.2.2.1.natAbs v.2.2.2.2.2.natAbs))))
  if g ≤ 1 then v
  else (v.1.ediv g, v.2.1.ediv g, v.2.2.1.ediv g, v.2.2.2.1.ediv g, v.2.2.2.2.1.ediv g, v.2.2.2.2.2.ediv g)

def set6 (c0 c1 c2 c3 p : ℕ) (v0 v1 v2 v3 vp : ℤ) : V6 :=
  let f (idx : ℕ) : ℤ :=
    if idx == c0 then v0 else if idx == c1 then v1 else if idx == c2 then v2
    else if idx == c3 then v3 else if idx == p then vp else 0
  (f 0, f 1, f 2, f 3, f 4, f 5)

def col4List : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0,1,2,3,4,5), (0,1,2,4,3,5), (0,1,2,5,3,4), (0,1,3,4,2,5), (0,1,3,5,2,4),
   (0,1,4,5,2,3), (0,2,3,4,1,5), (0,2,3,5,1,4), (0,2,4,5,1,3), (0,3,4,5,1,2),
   (1,2,3,4,0,5), (1,2,3,5,0,4), (1,2,4,5,0,3), (1,3,4,5,0,2), (2,3,4,5,0,1)]

def findNull2 (h0 h1 h2 h3 : V6) : Option (V6 × V6 × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  col4List.findSome? fun (c0, c1, c2, c3, p, q) =>
    let d := colDet4 h0 h1 h2 h3 c0 c1 c2 c3
    if d == 0 then none
    else
      let x := set6 c0 c1 c2 c3 p
        (-colDet4 h0 h1 h2 h3 p c1 c2 c3) (-colDet4 h0 h1 h2 h3 c0 p c2 c3)
        (-colDet4 h0 h1 h2 h3 c0 c1 p c3) (-colDet4 h0 h1 h2 h3 c0 c1 c2 p) d
      let y := set6 c0 c1 c2 c3 q
        (-colDet4 h0 h1 h2 h3 q c1 c2 c3) (-colDet4 h0 h1 h2 h3 c0 q c2 c3)
        (-colDet4 h0 h1 h2 h3 c0 c1 q c3) (-colDet4 h0 h1 h2 h3 c0 c1 c2 q) d
      some (x, y, c0, c1, c2, c3, p, q)

def rowCanon (a b : ℤ) : ℤ × ℤ :=
  if a > 0 || (a == 0 && b > 0) then (a, b) else (-a, -b)

def distinctRows6 (x y : V6) : Bool :=
  let r0 := rowCanon x.1 y.1
  let r1 := rowCanon x.2.1 y.2.1
  let r2 := rowCanon x.2.2.1 y.2.2.1
  let r3 := rowCanon x.2.2.2.1 y.2.2.2.1
  let r4 := rowCanon x.2.2.2.2.1 y.2.2.2.2.1
  let r5 := rowCanon x.2.2.2.2.2 y.2.2.2.2.2
  r0 != (0, 0) && r1 != (0, 0) && r2 != (0, 0) && r3 != (0, 0) && r4 != (0, 0) && r5 != (0, 0) &&
  r0 != r1 && r0 != r2 && r0 != r3 && r0 != r4 && r0 != r5 &&
  r1 != r2 && r1 != r3 && r1 != r4 && r1 != r5 &&
  r2 != r3 && r2 != r4 && r2 != r5 &&
  r3 != r4 && r3 != r5 && r4 != r5

def riesz6Fast (x y : V6) (c0 c1 c2 c3 p q : ℕ) : ℤ × ℤ × ℕ :=
  let xc0 := get6 x c0; let xc1 := get6 x c1; let xc2 := get6 x c2; let xc3 := get6 x c3; let xp := get6 x p
  let yc0 := get6 y c0; let yc1 := get6 y c1; let yc2 := get6 y c2; let yc3 := get6 y c3; let yq := get6 y q
  vals3.foldl (fun (acc : ℤ × ℤ × ℕ) (u0 : ℤ) =>
   vals3.foldl (fun (acc : ℤ × ℤ × ℕ) (u1 : ℤ) =>
    vals3.foldl (fun (acc : ℤ × ℤ × ℕ) (u2 : ℤ) =>
     vals3.foldl (fun (acc : ℤ × ℤ × ℕ) (u3 : ℤ) =>
       let sx := xc0*u0 + xc1*u1 + xc2*u2 + xc3*u3
       let ap : ℤ := if sx == 0 then 0 else if sx == -xp then 1 else if sx == xp then -1 else 2
       if ap == 2 then acc
       else
         let sy := yc0*u0 + yc1*u1 + yc2*u2 + yc3*u3
         let aq : ℤ := if sy == 0 then 0 else if sy == -yq then 1 else if sy == yq then -1 else 2
         if aq == 2 then acc
         else
           let a (idx : ℕ) : ℤ :=
             if idx == c0 then u0 else if idx == c1 then u1 else if idx == c2 then u2
             else if idx == c3 then u3 else if idx == p then ap else aq
           let a0 := a 0; let a1 := a 1; let a2 := a 2; let a3 := a 3; let a4 := a 4; let a5 := a 5
           let fnz : ℤ :=
             if a0 != 0 then a0 else if a1 != 0 then a1 else if a2 != 0 then a2
             else if a3 != 0 then a3 else if a4 != 0 then a4 else a5
           if fnz != 1 then acc
           else
             let w : ℕ := (if u0 != 0 then 1 else 0) + (if u1 != 0 then 1 else 0) +
                          (if u2 != 0 then 1 else 0) + (if u3 != 0 then 1 else 0) +
                          (if ap != 0 then 1 else 0) + (if aq != 0 then 1 else 0)
             let pw : ℤ := (32 >>> (w - 1) : ℕ)
             let n3' := if w == 3 then acc.2.2 + 1 else acc.2.2
             if w % 2 == 1 then (acc.1 + pw, acc.2.1 + (w : ℤ) * pw, n3')
             else (acc.1 - pw, acc.2.1 - (w : ℤ) * pw, n3')
     ) acc) acc) acc) (0, 0, 0)

def distMod (z D : ℤ) : ℤ :=
  let r := z.emod D
  if 2 * r ≤ D then r else D - r

def centerTriples15 : List (ℤ × ℤ × ℤ) :=
  [(1, 1, 4), (1, 8, 10), (1, 3, 5), (1, 2, 10), (1, 2, 5), (1, 1, 8), (1, 3, 4), (1, 4, 10), (1, 1, 5)]

def checkCenter15 (x y : V6) (g : ℤ) : Bool :=
  let px := primV6 x
  let py := primV6 y
  centerTriples15.any fun (a, b, D) =>
    let m0 := distMod (a*px.1 + b*py.1) D
    let m1 := distMod (a*px.2.1 + b*py.2.1) D
    let m2 := distMod (a*px.2.2.1 + b*py.2.2.1) D
    let m3 := distMod (a*px.2.2.2.1 + b*py.2.2.2.1) D
    let m4 := distMod (a*px.2.2.2.2.1 + b*py.2.2.2.2.1) D
    let m5 := distMod (a*px.2.2.2.2.2 + b*py.2.2.2.2.2) D
    let m := min m0 (min m1 (min m2 (min m3 (min m4 m5))))
    let he16 := 16 * m - D
    he16 > 0 && 6 * m ≥ D &&
      33 * (1764 * he16 * he16 - 2916 * D * D) ≥ g * 496 * D * D

def checkQuad3355 (h0 h1 h2 h3 : V6) : Bool :=
  let g := gramDet4 h0 h1 h2 h3
  if g ≤ 81 then true
  else
    match findNull2 h0 h1 h2 h3 with
    | none => false
    | some (x, y, c0, c1, c2, c3, p, q) =>
      if dot6 h0 x != 0 || dot6 h1 x != 0 || dot6 h2 x != 0 || dot6 h3 x != 0 ||
         dot6 h0 y != 0 || dot6 h1 y != 0 || dot6 h2 y != 0 || dot6 h3 y != 0 ||
         get6 x q != 0 || get6 y p != 0 || get6 x p == 0 || get6 y q == 0 then false
      else if !distinctRows6 x y then true
      else
        let (nA, nB, n3) := riesz6Fast x y c0 c1 c2 c3 p q
        if n3 > 2 then true
        else
          let ok19 := nA ≤ 32 && nA * 8956 + nB * 1000 ≤ 32 * 8956
          let ok17 := if g ≤ 133 then true else (nA ≤ 32 && nA * 6308 + nB * 1000 ≤ 32 * 6308)
          let ok16 := if g ≤ 132 then true
                      else if nA ≤ 32 && nA * 5137 + nB * 1000 ≤ 32 * 5137 then true
                      else checkCenter15 x y g
          ok19 && ok17 && ok16

def checkQuad3335_19 (h0 h1 h2 h3 : V6) : Bool :=
  let g := gramDet4 h0 h1 h2 h3
  if g ≤ 81 then true
  else
    match findNull2 h0 h1 h2 h3 with
    | none => false
    | some (x, y, c0, c1, c2, c3, p, q) =>
      if dot6 h0 x != 0 || dot6 h1 x != 0 || dot6 h2 x != 0 || dot6 h3 x != 0 ||
         dot6 h0 y != 0 || dot6 h1 y != 0 || dot6 h2 y != 0 || dot6 h3 y != 0 ||
         get6 x q != 0 || get6 y p != 0 || get6 x p == 0 || get6 y q == 0 then false
      else if !distinctRows6 x y then true
      else
        let (nA, nB, _) := riesz6Fast x y c0 c1 c2 c3 p q
        nA ≤ 32 && nA * 8956 + nB * 1000 ≤ 32 * 8956

def signs4 : List (ℤ × ℤ × ℤ × ℤ) :=
  ([-1, 1] : List ℤ).flatMap fun s1 =>
  ([-1, 1] : List ℤ).flatMap fun s2 =>
  ([-1, 1] : List ℤ).flatMap fun s3 =>
  ([-1, 1] : List ℤ).map fun s4 => (s1, s2, s3, s4)

def allW5 : List V6 :=
  signs4.flatMap fun (s1, s2, s3, s4) =>
    [(0, 1, s1, s2, s3, s4), (1, 0, s1, s2, s3, s4), (1, s1, 0, s2, s3, s4),
     (1, s1, s2, 0, s3, s4), (1, s1, s2, s3, 0, s4), (1, s1, s2, s3, s4, 0)]

def allW3 : List V6 :=
  ([0,1,2,3,4,5] : List ℕ).flatMap fun i =>
  ([0,1,2,3,4,5] : List ℕ).flatMap fun j =>
  ([0,1,2,3,4,5] : List ℕ).flatMap fun k =>
    if i < j && j < k then
      ([-1, 1] : List ℤ).flatMap fun sj =>
      ([-1, 1] : List ℤ).map fun sk =>
        let f (m : ℕ) : ℤ := if m == i then 1 else if m == j then sj else if m == k then sk else 0
        (f 0, f 1, f 2, f 3, f 4, f 5)
    else []

def hA1 : V6 := (1, 1, 1, 0, 0, 0)
def hA2 : V6 := (0, 0, 0, 1, 1, 1)
def hB1 : V6 := (1, 1, 1, 0, 0, 0)
def hB2 : V6 := (0, 0, 1, 1, 1, 0)
def hC1 : V6 := (1, 1, 1, 0, 0, 0)
def hC2 : V6 := (1, -1, 0, 1, 0, 0)

def canonW5_A (h : V6) : Bool := h.1 == 0 && h.2.1 == 1 && h.2.2.2.1 == 1 && h.2.2.2.2.1 == 1
def canonW5_B (h : V6) : Bool :=
  (h.1 == 0 || h.2.2.1 == 0 || h.2.2.2.2.2 == 0) && h.2.2.2.2.2 ≥ 0 && h.2.2.2.1 ≥ h.2.2.2.2.1 &&
  (h.1 == 0 || h.1 ≥ h.2.1) &&
  ((if h.1 != 0 then h.1 else if h.2.1 != 0 then h.2.1 else h.2.2.1) == 1) &&
  (!(h.2.2.1 == 0 || h.2.2.2.2.2 == 0) || h.1 + h.2.1 ≥ h.2.2.2.1 + h.2.2.2.2.1)
def canonW5_C (h : V6) : Bool :=
  0 ≤ h.2.2.2.2.1 && h.2.2.2.2.1 ≤ h.2.2.2.2.2 && h.2.2.2.1 != 0 &&
  ((if h.1 != 0 then h.1 else h.2.1) == 1)

def canonW3_A (h : V6) : Bool :=
  let c1 := (if h.1 != 0 then 1 else 0) + (if h.2.1 != 0 then 1 else 0) + (if h.2.2.1 != 0 then 1 else 0)
  let c2 := (if h.2.2.2.1 != 0 then 1 else 0) + (if h.2.2.2.2.1 != 0 then 1 else 0) + (if h.2.2.2.2.2 != 0 then 1 else 0)
  c1 ≥ c2 && h.1.natAbs ≥ h.2.1.natAbs && h.2.1.natAbs ≥ h.2.2.1.natAbs &&
  h.2.2.2.1.natAbs ≥ h.2.2.2.2.1.natAbs && h.2.2.2.2.1.natAbs ≥ h.2.2.2.2.2.natAbs &&
  h.1 == 1 && (c2 == 0 || h.2.2.2.1 == 1)

def canonW3_B (h : V6) : Bool :=
  let a0 := h.1.natAbs; let a1 := h.2.1.natAbs; let a3 := h.2.2.2.1.natAbs; let a4 := h.2.2.2.2.1.natAbs
  h.2.2.2.2.2 ≥ 0 &&
  (a0 > a1 || (a0 == a1 && h.1 ≥ h.2.1)) &&
  (a3 > a4 || (a3 == a4 && h.2.2.2.1 ≥ h.2.2.2.2.1)) &&
  a0 + a1 ≥ a3 + a4 &&
  ((if h.1 != 0 then h.1 else if h.2.1 != 0 then h.2.1 else if h.2.2.1 != 0 then h.2.2.1
    else if h.2.2.2.1 != 0 then h.2.2.2.1 else h.2.2.2.2.1) == 1)

def canonW3_C (h : V6) : Bool :=
  0 ≤ h.2.2.2.2.1 && h.2.2.2.2.1 ≤ h.2.2.2.2.2 &&
  ((if h.1 != 0 then h.1 else if h.2.1 != 0 then h.2.1 else if h.2.2.1 != 0 then h.2.2.1 else h.2.2.2.1) == 1)

def symListA : List (Perm6 × Sign6) := [
  ((0,1,2,3,4,5), (-1,-1,-1,-1,-1,-1)), ((3,4,5,0,1,2), (-1,-1,-1,-1,-1,-1)),
  ((0,1,2,3,4,5), (-1,-1,-1,1,1,1)), ((1,0,2,4,3,5), (-1,-1,-1,-1,-1,-1)),
  ((1,0,2,4,3,5), (-1,-1,-1,1,1,1)), ((2,0,1,3,4,5), (-1,-1,-1,-1,-1,-1)),
  ((2,0,1,3,4,5), (-1,-1,-1,1,1,1)), ((3,4,5,0,1,2), (-1,-1,-1,1,1,1)),
  ((4,3,5,1,0,2), (-1,-1,-1,-1,-1,-1)), ((4,3,5,1,0,2), (-1,-1,-1,1,1,1)),
  ((5,3,4,0,1,2), (-1,-1,-1,-1,-1,-1)), ((5,3,4,0,1,2), (-1,-1,-1,1,1,1)),
  ((0,1,2,5,3,4), (-1,-1,-1,-1,-1,-1)), ((0,1,2,5,3,4), (-1,-1,-1,1,1,1)),
  ((0,2,1,4,5,3), (-1,-1,-1,-1,-1,-1)), ((0,2,1,4,5,3), (-1,-1,-1,1,1,1)),
  ((1,2,0,3,5,4), (-1,-1,-1,-1,-1,-1)), ((1,2,0,3,5,4), (-1,-1,-1,1,1,1)),
  ((1,2,0,4,5,3), (-1,-1,-1,-1,-1,-1)), ((1,2,0,4,5,3), (-1,-1,-1,1,1,1)),
  ((2,0,1,5,3,4), (-1,-1,-1,-1,-1,-1)), ((2,0,1,5,3,4), (-1,-1,-1,1,1,1)),
  ((2,1,0,5,4,3), (-1,-1,-1,-1,-1,-1)), ((2,1,0,5,4,3), (-1,-1,-1,1,1,1)),
  ((3,4,5,2,0,1), (-1,-1,-1,-1,-1,-1)), ((3,4,5,2,0,1), (-1,-1,-1,1,1,1)),
  ((3,5,4,1,2,0), (-1,-1,-1,-1,-1,-1)), ((3,5,4,1,2,0), (-1,-1,-1,1,1,1)),
  ((4,5,3,0,2,1), (-1,-1,-1,-1,-1,-1)), ((4,5,3,0,2,1), (-1,-1,-1,1,1,1)),
  ((4,5,3,1,2,0), (-1,-1,-1,-1,-1,-1)), ((4,5,3,1,2,0), (-1,-1,-1,1,1,1)),
  ((5,3,4,2,0,1), (-1,-1,-1,-1,-1,-1)), ((5,3,4,2,0,1), (-1,-1,-1,1,1,1)),
  ((5,4,3,2,1,0), (-1,-1,-1,-1,-1,-1)), ((5,4,3,2,1,0), (-1,-1,-1,1,1,1))]

def symListB : List (Perm6 × Sign6) := [
  ((0,1,2,3,4,5), (-1,-1,-1,-1,-1,-1)), ((3,4,2,1,0,5), (-1,-1,-1,-1,-1,-1)),
  ((1,0,2,4,3,5), (-1,-1,-1,-1,-1,-1)), ((4,3,2,0,1,5), (-1,-1,-1,-1,-1,-1)),
  ((0,1,2,3,4,5), (-1,-1,-1,-1,-1,1)), ((3,4,2,1,0,5), (-1,-1,-1,-1,-1,1)),
  ((1,0,2,4,3,5), (-1,-1,-1,-1,-1,1)), ((4,3,2,0,1,5), (-1,-1,-1,-1,-1,1)),
  ((0,1,2,4,3,5), (-1,-1,-1,-1,-1,-1)), ((0,1,2,4,3,5), (-1,-1,-1,-1,-1,1)),
  ((1,0,2,3,4,5), (-1,-1,-1,-1,-1,-1)), ((1,0,2,3,4,5), (-1,-1,-1,-1,-1,1)),
  ((3,4,2,0,1,5), (-1,-1,-1,-1,-1,-1)), ((3,4,2,0,1,5), (-1,-1,-1,-1,-1,1)),
  ((4,3,2,1,0,5), (-1,-1,-1,-1,-1,-1)), ((4,3,2,1,0,5), (-1,-1,-1,-1,-1,1))]

def symListC : List (Perm6 × Sign6) := [
  ((0,1,2,3,4,5), (-1,-1,-1,-1,-1,-1)), ((0,1,2,3,4,5), (-1,-1,-1,-1,-1,1)),
  ((0,1,2,3,5,4), (-1,-1,-1,-1,-1,1)), ((0,1,3,2,5,4), (-1,1,-1,-1,-1,-1)),
  ((0,1,3,2,5,4), (-1,1,-1,-1,1,1)), ((0,1,2,3,4,5), (-1,-1,-1,-1,1,1)),
  ((0,1,3,2,4,5), (-1,1,-1,-1,-1,1)), ((0,1,3,2,4,5), (-1,1,-1,-1,1,-1))]

def checkSymCover (h1 h2 : V6) (cw5 cw3 : V6 → Bool) (syms : List (Perm6 × Sign6)) : Bool :=
  syms.all (fun (p, e) =>
    isValidSP6 p e &&
    let a1 := normLine6 (applySP6 p e h1)
    let a2 := normLine6 (applySP6 p e h2)
    (a1 == h1 && a2 == h2) || (a1 == h2 && a2 == h1)) &&
  allW5.all (fun h => syms.any fun (p, e) => cw5 (normLine6 (applySP6 p e h))) &&
  (allW3.filter fun h => h != h1 && h != h2).all (fun h =>
    syms.any fun (p, e) =>
      let nh := normLine6 (applySP6 p e h)
      nh != h1 && nh != h2 && cw3 nh)

def checkAllW5W3 : Bool :=
  vals3.all fun a0 => vals3.all fun a1 => vals3.all fun a2 =>
  vals3.all fun a3 => vals3.all fun a4 => vals3.all fun a5 =>
    let w : ℕ := (if a0 != 0 then 1 else 0) + (if a1 != 0 then 1 else 0) +
                 (if a2 != 0 then 1 else 0) + (if a3 != 0 then 1 else 0) +
                 (if a4 != 0 then 1 else 0) + (if a5 != 0 then 1 else 0)
    let v : V6 := normLine6 (a0, a1, a2, a3, a4, a5)
    (w != 5 || allW5.any (· == v)) && (w != 3 || allW3.any (· == v))

def check3355_h3 (h0 h1 h2 : V6) : Bool := allW5.all fun h3 => checkQuad3355 h0 h1 h2 h3
def check3335_h3 (h0 h1 h2 : V6) : Bool := allW5.all fun h3 => checkQuad3335_19 h0 h1 h2 h3

private theorem checkAllW5W3_true : checkAllW5W3 = true := by decide

private theorem col4List_valid :
    col4List.all (fun (c0, c1, c2, c3, p, q) =>
      c0 < 6 && c1 < 6 && c2 < 6 && c3 < 6 && p < 6 && q < 6 &&
      c0 != c1 && c0 != c2 && c0 != c3 && c0 != p && c0 != q &&
      c1 != c2 && c1 != c3 && c1 != p && c1 != q &&
      c2 != c3 && c2 != p && c2 != q && c3 != p && c3 != q && p != q) = true := by decide

private theorem centerTriples15_pos : centerTriples15.all (fun (_, _, D) => D > 0) = true := by decide

private theorem symCover_A : checkSymCover hA1 hA2 canonW5_A canonW3_A symListA = true := by decide
private theorem symCover_B : checkSymCover hB1 hB2 canonW5_B canonW3_B symListB = true := by decide
private theorem symCover_C : checkSymCover hC1 hC2 canonW5_C canonW3_C symListC = true := by decide

private theorem cert_3355_A : (allW5.filter canonW5_A).all (check3355_h3 hA1 hA2) = true := by decide
private theorem cert_3355_B : (allW5.filter canonW5_B).all (check3355_h3 hB1 hB2) = true := by decide
private theorem cert_3355_C : (allW5.filter canonW5_C).all (check3355_h3 hC1 hC2) = true := by decide
private theorem cert_3335_A :
    (allW3.filter fun h => h != hA1 && h != hA2 && canonW3_A h).all (check3335_h3 hA1 hA2) = true := by decide
private theorem cert_3335_B :
    (allW3.filter fun h => h != hB1 && h != hB2 && canonW3_B h).all (check3335_h3 hB1 hB2) = true := by decide
private theorem cert_3335_C :
    (allW3.filter fun h => h != hC1 && h != hC2 && canonW3_C h).all (check3335_h3 hC1 hC2) = true := by decide

end Sec44Decide

/-- Bridge between `V6` and `Fin 6 → ℤ`. -/
def ofV6 (v : V6) : Fin 6 → ℤ := ![v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2]
def toV6 (f : Fin 6 → ℤ) : V6 := (f 0, f 1, f 2, f 3, f 4, f 5)

private theorem ofV6_toV6 (f : Fin 6 → ℤ) : ofV6 (toV6 f) = f := by
  funext i; fin_cases i <;> rfl

private theorem toV6_ofV6 (v : V6) : toV6 (ofV6 v) = v := rfl

private theorem get6_ofV6 (v : V6) (i : Fin 6) : get6 v i.1 = ofV6 v i := by
  fin_cases i <;> rfl

private theorem dot6_eq_sum (a b : V6) : dot6 a b = ∑ i : Fin 6, ofV6 a i * ofV6 b i := by
  rw [Fin.sum_univ_six]; rfl

private theorem dot6_comm (a b : V6) : dot6 a b = dot6 b a := by
  unfold dot6; ring

private theorem ofV6_negV6 (a : V6) : ofV6 (negV6 a) = -ofV6 a := by
  funext i; fin_cases i <;> rfl

private theorem normLine6_eq_or_neg (h : V6) : normLine6 h = h ∨ normLine6 h = negV6 h := by
  unfold normLine6
  set fnz : ℤ :=
    if h.1 != 0 then h.1 else if h.2.1 != 0 then h.2.1 else if h.2.2.1 != 0 then h.2.2.1
    else if h.2.2.2.1 != 0 then h.2.2.2.1 else if h.2.2.2.2.1 != 0 then h.2.2.2.2.1 else h.2.2.2.2.2
  by_cases h1 : (fnz == -1) = true <;> simp [h1]

private theorem normLine6_neg_all :
    vals3.all (fun a0 => vals3.all fun a1 => vals3.all fun a2 =>
    vals3.all fun a3 => vals3.all fun a4 => vals3.all fun a5 =>
      normLine6 (-a0, -a1, -a2, -a3, -a4, -a5) == normLine6 (a0, a1, a2, a3, a4, a5)) = true := by
  decide

private theorem normLine6_neg_of_box {w : Fin 6 → ℤ} (hw : ∀ i : Fin 6, w i = -1 ∨ w i = 0 ∨ w i = 1) :
    normLine6 (toV6 (-w)) = normLine6 (toV6 w) := by
  have hmem3 : ∀ i : Fin 6, w i ∈ vals3 := fun i => by
    rcases hw i with h1 | h1 | h1 <;> simp [vals3, h1]
  have h0 := List.all_eq_true.mp normLine6_neg_all (w 0) (hmem3 0)
  have h1 := List.all_eq_true.mp h0 (w 1) (hmem3 1)
  have h2 := List.all_eq_true.mp h1 (w 2) (hmem3 2)
  have h3 := List.all_eq_true.mp h2 (w 3) (hmem3 3)
  have h4 := List.all_eq_true.mp h3 (w 4) (hmem3 4)
  have h5 := List.all_eq_true.mp h4 (w 5) (hmem3 5)
  exact beq_iff_eq.mp h5

private theorem mem_allW5_of_wt5 {h : Fin 6 → ℤ} (hb : h ∈ ternaryBox 6) (hw : l1Weight h = 5) :
    normLine6 (toV6 h) ∈ allW5 := by
  have hb' := mem_ternaryBox.mp hb
  have hmem3 : ∀ i : Fin 6, h i ∈ vals3 := fun i => by
    rcases hb' i with h1 | h1 | h1 <;> simp [vals3, h1]
  have hc := checkAllW5W3_true
  unfold checkAllW5W3 at hc
  have h0 := List.all_eq_true.mp hc (h 0) (hmem3 0)
  have h1 := List.all_eq_true.mp h0 (h 1) (hmem3 1)
  have h2 := List.all_eq_true.mp h1 (h 2) (hmem3 2)
  have h3 := List.all_eq_true.mp h2 (h 3) (hmem3 3)
  have h4 := List.all_eq_true.mp h3 (h 4) (hmem3 4)
  have h5 := List.all_eq_true.mp h4 (h 5) (hmem3 5)
  have hw_eq : ((if h 0 != 0 then 1 else 0) + (if h 1 != 0 then 1 else 0) +
                (if h 2 != 0 then 1 else 0) + (if h 3 != 0 then 1 else 0) +
                (if h 4 != 0 then 1 else 0) + (if h 5 != 0 then 1 else 0) : ℕ) = 5 := by
    have hsum : ((if h 0 != 0 then 1 else 0) + (if h 1 != 0 then 1 else 0) +
                 (if h 2 != 0 then 1 else 0) + (if h 3 != 0 then 1 else 0) +
                 (if h 4 != 0 then 1 else 0) + (if h 5 != 0 then 1 else 0) : ℕ) = l1Weight h := by
      unfold l1Weight; rw [Fin.sum_univ_six]
      have hterm : ∀ i : Fin 6, (if h i != 0 then 1 else 0) = (h i).natAbs := fun i => by
        rcases hb' i with hi | hi | hi <;> simp [hi]
      simp_rw [hterm]
    rw [hsum, hw]
  simp only [hw_eq, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h5
  obtain ⟨v, hv_mem, hv_eq⟩ := h5.1
  dsimp only [toV6]; rw [← hv_eq]; exact hv_mem

private theorem mem_allW3_of_wt3 {h : Fin 6 → ℤ} (hb : h ∈ ternaryBox 6) (hw : l1Weight h = 3) :
    normLine6 (toV6 h) ∈ allW3 := by
  have hb' := mem_ternaryBox.mp hb
  have hmem3 : ∀ i : Fin 6, h i ∈ vals3 := fun i => by
    rcases hb' i with h1 | h1 | h1 <;> simp [vals3, h1]
  have hc := checkAllW5W3_true
  unfold checkAllW5W3 at hc
  have h0 := List.all_eq_true.mp hc (h 0) (hmem3 0)
  have h1 := List.all_eq_true.mp h0 (h 1) (hmem3 1)
  have h2 := List.all_eq_true.mp h1 (h 2) (hmem3 2)
  have h3 := List.all_eq_true.mp h2 (h 3) (hmem3 3)
  have h4 := List.all_eq_true.mp h3 (h 4) (hmem3 4)
  have h5 := List.all_eq_true.mp h4 (h 5) (hmem3 5)
  have hw_eq : ((if h 0 != 0 then 1 else 0) + (if h 1 != 0 then 1 else 0) +
                (if h 2 != 0 then 1 else 0) + (if h 3 != 0 then 1 else 0) +
                (if h 4 != 0 then 1 else 0) + (if h 5 != 0 then 1 else 0) : ℕ) = 3 := by
    have hsum : ((if h 0 != 0 then 1 else 0) + (if h 1 != 0 then 1 else 0) +
                 (if h 2 != 0 then 1 else 0) + (if h 3 != 0 then 1 else 0) +
                 (if h 4 != 0 then 1 else 0) + (if h 5 != 0 then 1 else 0) : ℕ) = l1Weight h := by
      unfold l1Weight; rw [Fin.sum_univ_six]
      have hterm : ∀ i : Fin 6, (if h i != 0 then 1 else 0) = (h i).natAbs := fun i => by
        rcases hb' i with hi | hi | hi <;> simp [hi]
      simp_rw [hterm]
    rw [hsum, hw]
  simp only [hw_eq, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h5
  obtain ⟨v, hv_mem, hv_eq⟩ := h5.2
  dsimp only [toV6]; rw [← hv_eq]; exact hv_mem

private theorem primV6_scale (v : V6) :
    ∃ k : ℤ, 1 ≤ k ∧ ∀ i : Fin 6, k * ofV6 (primV6 v) i = ofV6 v i := by
  unfold primV6
  set gN : ℕ := Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs (Nat.gcd v.2.2.1.natAbs
    (Nat.gcd v.2.2.2.1.natAbs (Nat.gcd v.2.2.2.2.1.natAbs v.2.2.2.2.2.natAbs))))
  by_cases hg : (gN : ℤ) ≤ 1
  · refine ⟨1, le_refl 1, fun i => by simp [hg]⟩
  · refine ⟨(gN : ℤ), by omega, fun i => ?_⟩
    simp only [hg, ↓reduceIte]
    have hdvd : ∀ x : ℤ, gN ∣ x.natAbs → (gN : ℤ) * x.ediv (gN : ℤ) = x := fun x hdx => by
      have hz : (gN : ℤ) ∣ x := Int.natCast_dvd.mpr hdx
      rw [mul_comm]; exact Int.ediv_mul_cancel hz
    fin_cases i
    · exact hdvd v.1 (Nat.gcd_dvd_left _ _)
    · exact hdvd v.2.1 (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    · exact hdvd v.2.2.1 (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
    · exact hdvd v.2.2.2.1 (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))))
    · exact hdvd v.2.2.2.2.1 (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))))
    · exact hdvd v.2.2.2.2.2 (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))))

private theorem dot6_primV6_eq_zero {h v : V6} (hd : dot6 h v = 0) : dot6 h (primV6 v) = 0 := by
  obtain ⟨k, hk1, hkv⟩ := primV6_scale v
  have hmul : k * dot6 h (primV6 v) = 0 := by
    rw [dot6_eq_sum, Finset.mul_sum]
    calc ∑ i : Fin 6, k * (ofV6 h i * ofV6 (primV6 v) i)
        = ∑ i : Fin 6, ofV6 h i * (k * ofV6 (primV6 v) i) := Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin 6, ofV6 h i * ofV6 v i := Finset.sum_congr rfl fun i _ => by rw [hkv i]
      _ = dot6 h v := (dot6_eq_sum h v).symm
      _ = 0 := hd
  rcases mul_eq_zero.mp hmul with hk0 | h0
  · omega
  · exact h0

private theorem distMod_le_half (z D : ℤ) (hD : 0 < D) : 2 * distMod z D ≤ D := by
  unfold distMod; dsimp only
  have hr0 : 0 ≤ z.emod D := Int.emod_nonneg z (ne_of_gt hD)
  split_ifs <;> omega

private theorem distMod_sound (z D : ℤ) (hD : 0 < D) :
    (distMod z D : ℝ) / (D : ℝ) ≤ distToInt ((z : ℝ) / (D : ℝ)) := by
  set r := z.emod D
  set q := z.ediv D
  have hDR : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hr0 : 0 ≤ r := Int.emod_nonneg z (ne_of_gt hD)
  have hrD : r < D := Int.emod_lt_of_pos z hD
  have hdiv : D * q + r = z := Int.mul_ediv_add_emod z D
  have hsplit : (z : ℝ) / (D : ℝ) - (r : ℝ) / (D : ℝ) = (q : ℝ) := by
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDR
    have hzR : (z : ℝ) = (D : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv.symm
    rw [hzR]; field_simp [hDne]; ring
  have hle1 : (distMod z D : ℝ) / (D : ℝ) ≤ (r : ℝ) / (D : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hDR)
    unfold distMod; dsimp only; split_ifs with h2
    · exact le_refl _
    · have : D - r ≤ r := by omega
      exact_mod_cast this
  have hle2 : (distMod z D : ℝ) / (D : ℝ) ≤ 1 - (r : ℝ) / (D : ℝ) := by
    have h1 : 1 - (r : ℝ) / (D : ℝ) = ((D - r : ℤ) : ℝ) / (D : ℝ) := by
      have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDR
      push_cast; field_simp [hDne]
    rw [h1]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hDR)
    unfold distMod; dsimp only; split_ifs with h2
    · have : r ≤ D - r := by omega
      exact_mod_cast this
    · exact le_refl _
  exact distToInt_ge_of_fract q (by positivity) (by rw [div_lt_one hDR]; exact_mod_cast hrD) hsplit hle1 hle2

private theorem isValidSP6_sound {p : Perm6} {e : Sign6} (hv : isValidSP6 p e = true) :
    ∃ (σ : Equiv.Perm (Fin 6)) (sgn : Fin 6 → ℤ),
      (∀ i : Fin 6, sgn i = 1 ∨ sgn i = -1) ∧
      ∀ (h : V6) (i : Fin 6), ofV6 (applySP6 p e h) i = sgn i * ofV6 h (σ i) := by
  unfold isValidSP6 at hv
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hp5⟩,
    h01⟩, h02⟩, h03⟩, h04⟩, h05⟩, h12⟩, h13⟩, h14⟩, h15⟩,
    h23⟩, h24⟩, h25⟩, h34⟩, h35⟩, h45⟩, he0⟩, he1⟩, he2⟩, he3⟩, he4⟩, he5⟩
  let σfun : Fin 6 → Fin 6 :=
    ![⟨p.1, hp0⟩, ⟨p.2.1, hp1⟩, ⟨p.2.2.1, hp2⟩, ⟨p.2.2.2.1, hp3⟩, ⟨p.2.2.2.2.1, hp4⟩, ⟨p.2.2.2.2.2, hp5⟩]
  have hσ_inj : Function.Injective σfun := by
    intro i j hij
    have hval := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp [σfun] at hval ⊢ <;> omega
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨σ, ofV6 e, fun i => by fin_cases i <;> assumption, fun h i => ?_⟩
  fin_cases i
  · change e.1 * get6 h p.1 = e.1 * ofV6 h ⟨p.1, hp0⟩; rw [← get6_ofV6 h ⟨p.1, hp0⟩]
  · change e.2.1 * get6 h p.2.1 = e.2.1 * ofV6 h ⟨p.2.1, hp1⟩; rw [← get6_ofV6 h ⟨p.2.1, hp1⟩]
  · change e.2.2.1 * get6 h p.2.2.1 = e.2.2.1 * ofV6 h ⟨p.2.2.1, hp2⟩; rw [← get6_ofV6 h ⟨p.2.2.1, hp2⟩]
  · change e.2.2.2.1 * get6 h p.2.2.2.1 = e.2.2.2.1 * ofV6 h ⟨p.2.2.2.1, hp3⟩; rw [← get6_ofV6 h ⟨p.2.2.2.1, hp3⟩]
  · change e.2.2.2.2.1 * get6 h p.2.2.2.2.1 = e.2.2.2.2.1 * ofV6 h ⟨p.2.2.2.2.1, hp4⟩; rw [← get6_ofV6 h ⟨p.2.2.2.2.1, hp4⟩]
  · change e.2.2.2.2.2 * get6 h p.2.2.2.2.2 = e.2.2.2.2.2 * ofV6 h ⟨p.2.2.2.2.2, hp5⟩; rw [← get6_ofV6 h ⟨p.2.2.2.2.2, hp5⟩]

private theorem det4_eq_matrix_det (M : Matrix (Fin 4) (Fin 4) ℤ) :
    det4 (M 0 0) (M 0 1) (M 0 2) (M 0 3)
         (M 1 0) (M 1 1) (M 1 2) (M 1 3)
         (M 2 0) (M 2 1) (M 2 2) (M 2 3)
         (M 3 0) (M 3 1) (M 3 2) (M 3 3) = M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.submatrix_apply, Matrix.det_fin_three,
    det4, det3]
  have s0 : (0 : Fin 4).succAbove = ![1, 2, 3] := by funext i; fin_cases i <;> decide
  have s1 : (1 : Fin 4).succAbove = ![0, 2, 3] := by funext i; fin_cases i <;> decide
  have s2 : (2 : Fin 4).succAbove = ![0, 1, 3] := by funext i; fin_cases i <;> decide
  have s3 : (3 : Fin 4).succAbove = ![0, 1, 2] := by funext i; fin_cases i <;> decide
  have hsc2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [s0, s1, s2, s3, hsc2, hv3]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem gramDet4_eq_det (h0 h1 h2 h3 : V6) :
    ((gramDet4 h0 h1 h2 h3 : ℤ) : ℝ) =
      (gramMat (fun k : Fin 4 => vecR (ofV6 (![h0, h1, h2, h3] k)))).det := by
  let H : Fin 4 → V6 := ![h0, h1, h2, h3]
  let MZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun a b => dot6 (H a) (H b)
  have h1 : gramDet4 h0 h1 h2 h3 = MZ.det := by
    rw [← det4_eq_matrix_det MZ]
    simp only [gramDet4, MZ, H, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [dot6_comm h1 h0, dot6_comm h2 h0, dot6_comm h2 h1, dot6_comm h3 h0, dot6_comm h3 h1, dot6_comm h3 h2]
  have hmap : MZ.map (Int.castRingHom ℝ) = gramMat (fun k : Fin 4 => vecR (ofV6 (H k))) := by
    ext a b
    simp only [Matrix.map_apply, MZ, Matrix.of_apply, Int.coe_castRingHom, gramMat, dotVec, vecR,
      dot6_eq_sum, Int.cast_sum, Int.cast_mul]
  rw [h1, ← hmap]
  exact RingHom.map_det (Int.castRingHom ℝ) MZ

/-- Canonicalize any two `ℚ`-linearly independent weight-3 ternary relations on `Fin 6`
into Case A `(1,1,1,0,0,0)/(0,0,0,1,1,1)`, Case B `(1,1,1,0,0,0)/(0,0,1,1,1,0)`,
or Case C `(1,1,1,0,0,0)/(1,-1,0,1,0,0)` via a signed permutation `(σ, sgn)` and sign `s1 ∈ {±1}`. -/
private theorem exists_canonical_wt3_pair6 {v : Fin 6 → ℕ}
    (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    {h0 h1 : Fin 6 → ℤ}
    (hh0 : h0 ∈ ternaryRels v) (hh1 : h1 ∈ ternaryRels v)
    (hw0 : l1Weight h0 = 3) (hw1 : l1Weight h1 = 3)
    (hli : ∀ c : ℚ, (∀ i : Fin 6, (h1 i : ℚ) = c * (h0 i : ℚ)) → False) :
    ∃ (σ : Equiv.Perm (Fin 6)) (sgn : Fin 6 → ℤ) (s1 : ℤ) (c1 c2 : V6),
      (∀ i : Fin 6, sgn i = 1 ∨ sgn i = -1) ∧
      (s1 = 1 ∨ s1 = -1) ∧
      ((c1 = hA1 ∧ c2 = hA2) ∨ (c1 = hB1 ∧ c2 = hB2) ∨ (c1 = hC1 ∧ c2 = hC2)) ∧
      (fun i => sgn i * h0 (σ i)) = ofV6 c1 ∧
      (fun i => sgn i * (s1 * h1 (σ i))) = ofV6 c2 := by
  classical
  have hb0 := (mem_ternaryRels.mp hh0).1
  have hb1 := (mem_ternaryRels.mp hh1).1
  set S0 := supp h0
  set S1 := supp h1
  have hc0 : S0.card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hb0), hw0]
  have hc1 : S1.card = 3 := by rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr hb1), hw1]
  have hmemS0 : ∀ i, i ∈ S0 ↔ h0 i ≠ 0 := fun i => by simp [S0, supp]
  have hmemS1 : ∀ i, i ∈ S1 ↔ h1 i ≠ 0 := fun i => by simp [S1, supp]
  have hnz0 : ∀ i ∈ S0, h0 i = 1 ∨ h0 i = -1 := fun i hi => by
    rcases hb0 i with h | h | h
    · exact Or.inr h
    · exact absurd h ((hmemS0 i).mp hi)
    · exact Or.inl h
  have hnz1 : ∀ i ∈ S1, h1 i = 1 ∨ h1 i = -1 := fun i hi => by
    rcases hb1 i with h | h | h
    · exact Or.inr h
    · exact absurd h ((hmemS1 i).mp hi)
    · exact Or.inl h
  have hinter_le : (S0 ∩ S1).card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
  by_cases hk3 : (S0 ∩ S1).card = 3
  · exfalso
    have heq0 : S0 ∩ S1 = S0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq1 : S0 ∩ S1 = S1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hS_eq : S0 = S1 := heq0.symm.trans heq1
    have hsv : suppVec h0 = suppVec h1 := by
      funext i
      have h0i := suppVec_ne_zero_iff_mem_supp (mem_ternaryBox.mpr hb0) i
      have h1i := suppVec_ne_zero_iff_mem_supp (mem_ternaryBox.mpr hb1) i
      change suppVec h0 i ≠ 0 ↔ i ∈ S0 at h0i
      change suppVec h1 i ≠ 0 ↔ i ∈ S1 at h1i
      rw [hS_eq] at h0i
      rcases zmod2_cases (suppVec h0 i) with a | a <;> rcases zmod2_cases (suppVec h1 i) with b | b <;>
        simp [a, b] at h0i h1i ⊢ <;> first | exact absurd h0i h1i | exact absurd h1i h0i
    rcases ternary_odd_same_supp_eq_or_neg hv_pos hv_inj hh0 hh1 (by omega) hsv with rfl | hneg
    · exact hli 1 fun i => by simp
    · exact hli (-1) fun i => by
        have := congrFun hneg i; simp only [Pi.neg_apply] at this
        have h1i : h1 i = -h0 i := by omega
        rw [h1i]; push_cast; ring
  by_cases hk0 : (S0 ∩ S1).card = 0
  · -- Case A: disjoint supports!
    have hdisj : Disjoint S0 S1 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hk0)
    let e0 : Fin 3 ≃ S0 := (S0.equivFinOfCardEq hc0).symm
    let e1 : Fin 3 ≃ S1 := (S1.equivFinOfCardEq hc1).symm
    let σfun : Fin 6 → Fin 6 := ![(e0 0).1, (e0 1).1, (e0 2).1, (e1 0).1, (e1 1).1, (e1 2).1]
    have hσ_inj : Function.Injective σfun := by
      intro i j hij
      have h0e : ∀ a b : Fin 3, (e0 a).1 = (e0 b).1 → a = b := fun a b h => e0.injective (Subtype.ext h)
      have h1e : ∀ a b : Fin 3, (e1 a).1 = (e1 b).1 → a = b := fun a b h => e1.injective (Subtype.ext h)
      have hdis : ∀ a b : Fin 3, (e0 a).1 ≠ (e1 b).1 := fun a b h =>
        Finset.disjoint_left.mp hdisj (e0 a).2 (h ▸ (e1 b).2)
      fin_cases i <;> fin_cases j <;> dsimp only [σfun] at hij
      all_goals first
        | rfl
        | exact absurd (h0e _ _ hij) (by decide)
        | exact absurd (h1e _ _ hij) (by decide)
        | exact absurd hij (hdis _ _)
        | exact absurd hij.symm (hdis _ _)
    let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
    have hσ0 : σ 0 = (e0 0).1 := rfl
    have hσ1 : σ 1 = (e0 1).1 := rfl
    have hσ2 : σ 2 = (e0 2).1 := rfl
    have hσ3 : σ 3 = (e1 0).1 := rfl
    have hσ4 : σ 4 = (e1 1).1 := rfl
    have hσ5 : σ 5 = (e1 2).1 := rfl
    let sgn : Fin 6 → ℤ := fun i => if i.1 < 3 then h0 (σ i) else h1 (σ i)
    refine ⟨σ, sgn, 1, hA1, hA2, ?_, Or.inl rfl, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro i; dsimp only [sgn]; fin_cases i
      · exact hnz0 _ (e0 0).2
      · exact hnz0 _ (e0 1).2
      · exact hnz0 _ (e0 2).2
      · exact hnz1 _ (e1 0).2
      · exact hnz1 _ (e1 1).2
      · exact hnz1 _ (e1 2).2
    · funext i; dsimp only [sgn, ofV6, hA1]; fin_cases i
      · rcases hnz0 _ (e0 0).2 with h | h <;> simp [hσ0, h]
      · rcases hnz0 _ (e0 1).2 with h | h <;> simp [hσ1, h]
      · rcases hnz0 _ (e0 2).2 with h | h <;> simp [hσ2, h]
      · have hnot : (e1 0).1 ∉ S0 := Finset.disjoint_right.mp hdisj (e1 0).2
        have h0z : h0 (e1 0).1 = 0 := by by_contra hne; exact hnot ((hmemS0 _).mpr hne)
        simp [hσ3, h0z]
      · have hnot : (e1 1).1 ∉ S0 := Finset.disjoint_right.mp hdisj (e1 1).2
        have h0z : h0 (e1 1).1 = 0 := by by_contra hne; exact hnot ((hmemS0 _).mpr hne)
        simp [hσ4, h0z]
      · have hnot : (e1 2).1 ∉ S0 := Finset.disjoint_right.mp hdisj (e1 2).2
        have h0z : h0 (e1 2).1 = 0 := by by_contra hne; exact hnot ((hmemS0 _).mpr hne)
        simp [hσ5, h0z]
    · funext i; dsimp only [sgn, ofV6, hA2]; fin_cases i
      · have hnot : (e0 0).1 ∉ S1 := Finset.disjoint_left.mp hdisj (e0 0).2
        have h1z : h1 (e0 0).1 = 0 := by by_contra hne; exact hnot ((hmemS1 _).mpr hne)
        simp [hσ0, h1z]
      · have hnot : (e0 1).1 ∉ S1 := Finset.disjoint_left.mp hdisj (e0 1).2
        have h1z : h1 (e0 1).1 = 0 := by by_contra hne; exact hnot ((hmemS1 _).mpr hne)
        simp [hσ1, h1z]
      · have hnot : (e0 2).1 ∉ S1 := Finset.disjoint_left.mp hdisj (e0 2).2
        have h1z : h1 (e0 2).1 = 0 := by by_contra hne; exact hnot ((hmemS1 _).mpr hne)
        simp [hσ2, h1z]
      · rcases hnz1 _ (e1 0).2 with h | h <;> simp [hσ3, h]
      · rcases hnz1 _ (e1 1).2 with h | h <;> simp [hσ4, h]
      · rcases hnz1 _ (e1 2).2 with h | h <;> simp [hσ5, h]
  by_cases hk1 : (S0 ∩ S1).card = 1
  · -- Case B: intersection of size 1 (`{p}`)!
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hk1
    have hp_mem : p ∈ S0 ∩ S1 := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp0 : p ∈ S0 := (Finset.mem_inter.mp hp_mem).1
    have hp1 : p ∈ S1 := (Finset.mem_inter.mp hp_mem).2
    let A := S0.erase p
    let B := S1.erase p
    let C := (S0 ∪ S1)ᶜ
    have hA_card : A.card = 2 := by rw [Finset.card_erase_of_mem hp0, hc0]
    have hB_card : B.card = 2 := by rw [Finset.card_erase_of_mem hp1, hc1]
    have hu_card : (S0 ∪ S1).card = 5 := by
      have := Finset.card_union_add_card_inter S0 S1; omega
    have hC_card : C.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hu_card]
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hC_card
    have hq_not0 : q ∉ S0 := fun h => by
      have hqC : q ∈ C := by rw [hq_eq]; exact Finset.mem_singleton_self q
      exact (Finset.mem_compl.mp hqC) (Finset.mem_union_left _ h)
    have hq_not1 : q ∉ S1 := fun h => by
      have hqC : q ∈ C := by rw [hq_eq]; exact Finset.mem_singleton_self q
      exact (Finset.mem_compl.mp hqC) (Finset.mem_union_right _ h)
    let eA : Fin 2 ≃ A := (A.equivFinOfCardEq hA_card).symm
    let eB : Fin 2 ≃ B := (B.equivFinOfCardEq hB_card).symm
    have hA_mem0 : ∀ k : Fin 2, (eA k).1 ∈ S0 := fun k => Finset.mem_of_mem_erase (eA k).2
    have hA_not1 : ∀ k : Fin 2, (eA k).1 ∉ S1 := fun k h1m => by
      have hin : (eA k).1 ∈ S0 ∩ S1 := Finset.mem_inter.mpr ⟨hA_mem0 k, h1m⟩
      rw [hp_eq, Finset.mem_singleton] at hin
      exact (Finset.mem_erase.mp (eA k).2).1 hin
    have hB_mem1 : ∀ k : Fin 2, (eB k).1 ∈ S1 := fun k => Finset.mem_of_mem_erase (eB k).2
    have hB_not0 : ∀ k : Fin 2, (eB k).1 ∉ S0 := fun k h0m => by
      have hin : (eB k).1 ∈ S0 ∩ S1 := Finset.mem_inter.mpr ⟨h0m, hB_mem1 k⟩
      rw [hp_eq, Finset.mem_singleton] at hin
      exact (Finset.mem_erase.mp (eB k).2).1 hin
    let σfun : Fin 6 → Fin 6 := ![(eA 0).1, (eA 1).1, p, (eB 0).1, (eB 1).1, q]
    have hσ_inj : Function.Injective σfun := by
      intro i j hij
      have hAe : ∀ a b : Fin 2, (eA a).1 = (eA b).1 → a = b := fun a b h => eA.injective (Subtype.ext h)
      have hBe : ∀ a b : Fin 2, (eB a).1 = (eB b).1 → a = b := fun a b h => eB.injective (Subtype.ext h)
      have hAp : ∀ k : Fin 2, (eA k).1 ≠ p := fun k => (Finset.mem_erase.mp (eA k).2).1
      have hBp : ∀ k : Fin 2, (eB k).1 ≠ p := fun k => (Finset.mem_erase.mp (eB k).2).1
      have hAB : ∀ a b : Fin 2, (eA a).1 ≠ (eB b).1 := fun a b h => hA_not1 a (h ▸ hB_mem1 b)
      have hAq : ∀ k : Fin 2, (eA k).1 ≠ q := fun k h => hq_not0 (h ▸ hA_mem0 k)
      have hBq : ∀ k : Fin 2, (eB k).1 ≠ q := fun k h => hq_not1 (h ▸ hB_mem1 k)
      have hpq : p ≠ q := fun h => hq_not0 (h ▸ hp0)
      fin_cases i <;> fin_cases j <;> dsimp only [σfun] at hij
      all_goals first
        | rfl
        | exact absurd (hAe _ _ hij) (by decide)
        | exact absurd (hBe _ _ hij) (by decide)
        | exact absurd hij (hAp _) | exact absurd hij.symm (hAp _)
        | exact absurd hij (hBp _) | exact absurd hij.symm (hBp _)
        | exact absurd hij (hAB _ _) | exact absurd hij.symm (hAB _ _)
        | exact absurd hij (hAq _) | exact absurd hij.symm (hAq _)
        | exact absurd hij (hBq _) | exact absurd hij.symm (hBq _)
        | exact absurd hij hpq | exact absurd hij.symm hpq
    let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
    have hσ0 : σ 0 = (eA 0).1 := rfl
    have hσ1 : σ 1 = (eA 1).1 := rfl
    have hσ2 : σ 2 = p := rfl
    have hσ3 : σ 3 = (eB 0).1 := rfl
    have hσ4 : σ 4 = (eB 1).1 := rfl
    have hσ5 : σ 5 = q := rfl
    let s1 : ℤ := h0 p * h1 p
    have hs1 : s1 = 1 ∨ s1 = -1 := by
      rcases hnz0 p hp0 with a | a <;> rcases hnz1 p hp1 with b | b <;> simp [s1, a, b]
    let sgn : Fin 6 → ℤ := fun i => if i.1 ≤ 2 then h0 (σ i) else if i.1 ≤ 4 then s1 * h1 (σ i) else 1
    refine ⟨σ, sgn, s1, hB1, hB2, ?_, hs1, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_, ?_⟩
    · intro i; dsimp only [sgn]; fin_cases i
      · exact hnz0 _ (hA_mem0 0)
      · exact hnz0 _ (hA_mem0 1)
      · exact hnz0 _ hp0
      · rcases hs1 with a | a <;> rcases hnz1 _ (hB_mem1 0) with b | b <;> simp [hσ3, a, b]
      · rcases hs1 with a | a <;> rcases hnz1 _ (hB_mem1 1) with b | b <;> simp [hσ4, a, b]
      · exact Or.inl rfl
    · funext i; dsimp only [sgn, ofV6, hB1]; fin_cases i
      · rcases hnz0 _ (hA_mem0 0) with h | h <;> simp [hσ0, h]
      · rcases hnz0 _ (hA_mem0 1) with h | h <;> simp [hσ1, h]
      · rcases hnz0 _ hp0 with h | h <;> simp [hσ2, h]
      · have hz : h0 (eB 0).1 = 0 := by by_contra hne; exact hB_not0 0 ((hmemS0 _).mpr hne)
        simp [hσ3, hz]
      · have hz : h0 (eB 1).1 = 0 := by by_contra hne; exact hB_not0 1 ((hmemS0 _).mpr hne)
        simp [hσ4, hz]
      · have hz : h0 q = 0 := by by_contra hne; exact hq_not0 ((hmemS0 _).mpr hne)
        simp [hσ5, hz]
    · funext i; dsimp only [sgn, ofV6, hB2]; fin_cases i
      · have hz : h1 (eA 0).1 = 0 := by by_contra hne; exact hA_not1 0 ((hmemS1 _).mpr hne)
        simp [hσ0, hz]
      · have hz : h1 (eA 1).1 = 0 := by by_contra hne; exact hA_not1 1 ((hmemS1 _).mpr hne)
        simp [hσ1, hz]
      · rcases hnz0 p hp0 with a | a <;> rcases hnz1 p hp1 with b | b <;> simp [hσ2, s1, a, b]
      · rcases hs1 with a | a <;> rcases hnz1 _ (hB_mem1 0) with b | b <;> simp [hσ3, a, b]
      · rcases hs1 with a | a <;> rcases hnz1 _ (hB_mem1 1) with b | b <;> simp [hσ4, a, b]
      · have hz : h1 q = 0 := by by_contra hne; exact hq_not1 ((hmemS1 _).mpr hne)
        simp [hσ5, hz]
  · -- Case C: intersection of size 2 (`I = {p0, p1}`)!
    have hk2 : (S0 ∩ S1).card = 2 := by omega
    let I := S0 ∩ S1
    let D0 := S0 \ S1
    let D1 := S1 \ S0
    let C := (S0 ∪ S1)ᶜ
    have hD0_card : D0.card = 1 := by
      have := Finset.card_sdiff_add_card_inter S0 S1; dsimp only [D0]; omega
    have hD1_card : D1.card = 1 := by
      have := Finset.card_sdiff_add_card_inter S1 S0
      rw [Finset.inter_comm] at this; dsimp only [D1]; omega
    have hu_card : (S0 ∪ S1).card = 4 := by
      have := Finset.card_union_add_card_inter S0 S1; omega
    have hC_card : C.card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hu_card]
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hD0_card
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hD1_card
    have ha_mem : a ∈ D0 := by rw [ha_eq]; exact Finset.mem_singleton_self a
    have hb_mem : b ∈ D1 := by rw [hb_eq]; exact Finset.mem_singleton_self b
    have ha0 : a ∈ S0 := (Finset.mem_sdiff.mp ha_mem).1
    have ha_not1 : a ∉ S1 := (Finset.mem_sdiff.mp ha_mem).2
    have hb_S1 : b ∈ S1 := (Finset.mem_sdiff.mp hb_mem).1
    have hb_not0 : b ∉ S0 := (Finset.mem_sdiff.mp hb_mem).2
    let eI : Fin 2 ≃ I := (I.equivFinOfCardEq hk2).symm
    let eC : Fin 2 ≃ C := (C.equivFinOfCardEq hC_card).symm
    let p0 : Fin 6 := (eI 0).1
    let p1 : Fin 6 := (eI 1).1
    have hp0_mem : p0 ∈ I := (eI 0).2
    have hp1_mem : p1 ∈ I := (eI 1).2
    have hp01 : p0 ≠ p1 := fun h => absurd (eI.injective (Subtype.ext h)) (by decide)
    have hp0_0 : p0 ∈ S0 := (Finset.mem_inter.mp hp0_mem).1
    have hp0_1 : p0 ∈ S1 := (Finset.mem_inter.mp hp0_mem).2
    have hp1_0 : p1 ∈ S0 := (Finset.mem_inter.mp hp1_mem).1
    have hp1_1 : p1 ∈ S1 := (Finset.mem_inter.mp hp1_mem).2
    have hC_not0 : ∀ k : Fin 2, (eC k).1 ∉ S0 := fun k h =>
      (Finset.mem_compl.mp (eC k).2) (Finset.mem_union_left _ h)
    have hC_not1 : ∀ k : Fin 2, (eC k).1 ∉ S1 := fun k h =>
      (Finset.mem_compl.mp (eC k).2) (Finset.mem_union_right _ h)
    let s1 : ℤ := h0 p0 * h1 p0
    have hs1 : s1 = 1 ∨ s1 = -1 := by
      rcases hnz0 p0 hp0_0 with x | x <;> rcases hnz1 p0 hp0_1 with y | y <;> simp [s1, x, y]
    -- Key: `h0 p1 * h1 p1 = -s1` (otherwise `h0 - s1 • h1` is a nonzero weight-2 ternary relation!)
    have hanti : s1 * h1 p1 = -h0 p1 := by
      by_contra hne
      have hsame : s1 * h1 p1 = h0 p1 := by
        rcases hs1 with x | x <;> rcases hnz0 p1 hp1_0 with y | y <;> rcases hnz1 p1 hp1_1 with z | z <;>
          simp [x, y, z] at hne ⊢
      have hsame0 : s1 * h1 p0 = h0 p0 := by
        rcases hnz0 p0 hp0_0 with x | x <;> rcases hnz1 p0 hp0_1 with y | y <;> simp [s1, x, y]
      let z : Fin 6 → ℤ := fun i => h0 i - s1 * h1 i
      have hz_I : ∀ i ∈ I, z i = 0 := fun i hi => by
        have hIeq : I = {p0, p1} := by
          have hsub : ({p0, p1} : Finset (Fin 6)) ⊆ I := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hp0_mem; exact hp1_mem
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hp01, hk2])).symm
        rw [hIeq, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> dsimp [z] <;> omega
      have hz_box : ∀ i : Fin 6, z i = -1 ∨ z i = 0 ∨ z i = 1 := fun i => by
        by_cases hi0 : i ∈ S0
        · by_cases hi1 : i ∈ S1
          · exact Or.inr (Or.inl (hz_I i (Finset.mem_inter.mpr ⟨hi0, hi1⟩)))
          · have h1z : h1 i = 0 := by by_contra hne'; exact hi1 ((hmemS1 i).mpr hne')
            dsimp [z]; rw [h1z, mul_zero, sub_zero]; exact hb0 i
        · have h0z : h0 i = 0 := by by_contra hne'; exact hi0 ((hmemS0 i).mpr hne')
          dsimp [z]; rw [h0z, zero_sub]
          rcases hs1 with s | s <;> rcases hb1 i with y | y | y <;> simp [s, y]
      have hz_orth : ∑ i : Fin 6, z i * (v i : ℤ) = 0 := by
        calc ∑ i : Fin 6, (h0 i - s1 * h1 i) * (v i : ℤ)
            = (∑ i : Fin 6, h0 i * (v i : ℤ)) - s1 * ∑ i : Fin 6, h1 i * (v i : ℤ) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [(mem_ternaryRels.mp hh0).2, (mem_ternaryRels.mp hh1).2]; ring
      have hz_mem : z ∈ ternaryRels v := mem_ternaryRels.mpr ⟨hz_box, hz_orth⟩
      have hz_ne : z ≠ 0 := fun hz0 => by
        have ha_z := congrFun hz0 a
        have h1a : h1 a = 0 := by by_contra hne'; exact ha_not1 ((hmemS1 a).mpr hne')
        dsimp [z] at ha_z; rw [h1a, mul_zero, sub_zero] at ha_z
        exact (hmemS0 a).mp ha0 ha_z
      have hz_ge3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos hz_mem hz_ne
      have hz_sub : supp z ⊆ {a, b} := fun i hi => by
        have hzi : z i ≠ 0 := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hi0 : i ∈ S0
        · by_cases hi1 : i ∈ S1
          · exact absurd (hz_I i (Finset.mem_inter.mpr ⟨hi0, hi1⟩)) hzi
          · left; have : i ∈ D0 := Finset.mem_sdiff.mpr ⟨hi0, hi1⟩
            rw [ha_eq, Finset.mem_singleton] at this; exact this
        · by_cases hi1 : i ∈ S1
          · right; have : i ∈ D1 := Finset.mem_sdiff.mpr ⟨hi1, hi0⟩
            rw [hb_eq, Finset.mem_singleton] at this; exact this
          · exfalso; apply hzi; dsimp [z]
            have h0z : h0 i = 0 := by by_contra hne'; exact hi0 ((hmemS0 i).mpr hne')
            have h1z : h1 i = 0 := by by_contra hne'; exact hi1 ((hmemS1 i).mpr hne')
            simp [h0z, h1z]
      have hz_le2 : l1Weight z ≤ 2 := by
        rw [← supp_card_eq_l1Weight (mem_ternaryBox.mpr hz_box)]
        exact le_trans (Finset.card_le_card hz_sub) (le_trans (Finset.card_insert_le _ _) (by simp))
      omega
    let σfun : Fin 6 → Fin 6 := ![p0, p1, a, b, (eC 0).1, (eC 1).1]
    have hσ_inj : Function.Injective σfun := by
      intro i j hij
      have hCe : ∀ x y : Fin 2, (eC x).1 = (eC y).1 → x = y := fun x y h => eC.injective (Subtype.ext h)
      have hp0a : p0 ≠ a := fun h => ha_not1 (h ▸ hp0_1)
      have hp1a : p1 ≠ a := fun h => ha_not1 (h ▸ hp1_1)
      have hp0b : p0 ≠ b := fun h => hb_not0 (h ▸ hp0_0)
      have hp1b : p1 ≠ b := fun h => hb_not0 (h ▸ hp1_0)
      have hab : a ≠ b := fun h => hb_not0 (h ▸ ha0)
      have hp0C : ∀ k : Fin 2, p0 ≠ (eC k).1 := fun k h => hC_not0 k (h ▸ hp0_0)
      have hp1C : ∀ k : Fin 2, p1 ≠ (eC k).1 := fun k h => hC_not0 k (h ▸ hp1_0)
      have haC : ∀ k : Fin 2, a ≠ (eC k).1 := fun k h => hC_not0 k (h ▸ ha0)
      have hbC : ∀ k : Fin 2, b ≠ (eC k).1 := fun k h => hC_not1 k (h ▸ hb_S1)
      fin_cases i
      · fin_cases j <;> dsimp only [σfun] at hij
        · rfl
        · exact absurd hij hp01
        · exact absurd hij hp0a
        · exact absurd hij hp0b
        · exact absurd hij (hp0C 0)
        · exact absurd hij (hp0C 1)
      · fin_cases j <;> dsimp only [σfun] at hij
        · exact absurd hij.symm hp01
        · rfl
        · exact absurd hij hp1a
        · exact absurd hij hp1b
        · exact absurd hij (hp1C 0)
        · exact absurd hij (hp1C 1)
      · fin_cases j <;> dsimp only [σfun] at hij
        · exact absurd hij.symm hp0a
        · exact absurd hij.symm hp1a
        · rfl
        · exact absurd hij hab
        · exact absurd hij (haC 0)
        · exact absurd hij (haC 1)
      · fin_cases j <;> dsimp only [σfun] at hij
        · exact absurd hij.symm hp0b
        · exact absurd hij.symm hp1b
        · exact absurd hij.symm hab
        · rfl
        · exact absurd hij (hbC 0)
        · exact absurd hij (hbC 1)
      · fin_cases j <;> dsimp only [σfun] at hij
        · exact absurd hij.symm (hp0C 0)
        · exact absurd hij.symm (hp1C 0)
        · exact absurd hij.symm (haC 0)
        · exact absurd hij.symm (hbC 0)
        · rfl
        · exact absurd (hCe 0 1 hij) (by decide)
      · fin_cases j <;> dsimp only [σfun] at hij
        · exact absurd hij.symm (hp0C 1)
        · exact absurd hij.symm (hp1C 1)
        · exact absurd hij.symm (haC 1)
        · exact absurd hij.symm (hbC 1)
        · exact absurd (hCe 1 0 hij) (by decide)
        · rfl
    let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
    have hσ0 : σ 0 = p0 := rfl
    have hσ1 : σ 1 = p1 := rfl
    have hσ2 : σ 2 = a := rfl
    have hσ3 : σ 3 = b := rfl
    have hσ4 : σ 4 = (eC 0).1 := rfl
    have hσ5 : σ 5 = (eC 1).1 := rfl
    let sgn : Fin 6 → ℤ := fun i => if i.1 ≤ 2 then h0 (σ i) else if i.1 = 3 then s1 * h1 (σ i) else 1
    refine ⟨σ, sgn, s1, hC1, hC2, ?_, hs1, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_, ?_⟩
    · intro i; dsimp only [sgn]; fin_cases i
      · exact hnz0 p0 hp0_0
      · exact hnz0 p1 hp1_0
      · exact hnz0 a ha0
      · rcases hs1 with x | x <;> rcases hnz1 b hb_S1 with y | y <;> simp [hσ3, x, y]
      · exact Or.inl rfl
      · exact Or.inl rfl
    · funext i; dsimp only [sgn, ofV6, hC1]; fin_cases i
      · rcases hnz0 p0 hp0_0 with h | h <;> simp [hσ0, h]
      · rcases hnz0 p1 hp1_0 with h | h <;> simp [hσ1, h]
      · rcases hnz0 a ha0 with h | h <;> simp [hσ2, h]
      · have hz : h0 b = 0 := by by_contra hne; exact hb_not0 ((hmemS0 b).mpr hne)
        simp [hσ3, hz]
      · have hz : h0 (eC 0).1 = 0 := by by_contra hne; exact hC_not0 0 ((hmemS0 _).mpr hne)
        simp [hσ4, hz]
      · have hz : h0 (eC 1).1 = 0 := by by_contra hne; exact hC_not0 1 ((hmemS0 _).mpr hne)
        simp [hσ5, hz]
    · funext i; dsimp only [sgn, ofV6, hC2]; fin_cases i
      · rcases hnz0 p0 hp0_0 with x | x <;> rcases hnz1 p0 hp0_1 with y | y <;> simp [hσ0, s1, x, y]
      · have hmul : h0 p1 * (s1 * h1 p1) = -1 := by
          rw [hanti]; rcases hnz0 p1 hp1_0 with x | x <;> simp [x]
        simpa [hσ1] using hmul
      · have hz : h1 a = 0 := by by_contra hne; exact ha_not1 ((hmemS1 a).mpr hne)
        simp [hσ2, hz]
      · rcases hs1 with x | x <;> rcases hnz1 b hb_S1 with y | y <;> simp [hσ3, x, y]
      · have hz : h1 (eC 0).1 = 0 := by by_contra hne; exact hC_not1 0 ((hmemS1 _).mpr hne)
        simp [hσ4, hz]
      · have hz : h1 (eC 1).1 = 0 := by by_contra hne; exact hC_not1 1 ((hmemS1 _).mpr hne)
        simp [hσ5, hz]

/-- Self-certified nullspace duality: if `gramDet4 h0 h1 h2 h3 > 0` and `(x, y)` satisfy the
12 self-checks at distinct coordinates `(p, q)`, then `span_ℚ {x, y} = ker H` and
`span_ℚ {h0, h1, h2, h3} = {x, y}^⊥`. -/
private theorem ker_H_eq_span_xy {h0 h1 h2 h3 x y : V6} {p q : ℕ}
    (hp : p < 6) (hq : q < 6) (hpq : p ≠ q)
    (hg_pos : 0 < gramDet4 h0 h1 h2 h3)
    (h0x : dot6 h0 x = 0) (h1x : dot6 h1 x = 0) (h2x : dot6 h2 x = 0) (h3x : dot6 h3 x = 0)
    (h0y : dot6 h0 y = 0) (h1y : dot6 h1 y = 0) (h2y : dot6 h2 y = 0) (h3y : dot6 h3 y = 0)
    (hxq : get6 x q = 0) (hyp : get6 y p = 0) (hxp : get6 x p ≠ 0) (hyq : get6 y q ≠ 0) :
    let H : Fin 4 → Fin 6 → ℤ := fun k => ofV6 (![h0, h1, h2, h3] k)
    (∀ w : Fin 6 → ℤ, (∀ k : Fin 4, ∑ i : Fin 6, H k i * w i = 0) →
      ∃ α β : ℚ, ∀ i : Fin 6, (w i : ℚ) = α * (ofV6 x i : ℚ) + β * (ofV6 y i : ℚ)) ∧
    (∀ a : Fin 6 → ℤ,
      ((∑ i : Fin 6, a i * ofV6 x i = 0) ∧ (∑ i : Fin 6, a i * ofV6 y i = 0)) ↔
      vecQ a ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (H k))) := by
  classical
  intro H
  let HQ : Matrix (Fin 4) (Fin 6) ℚ := Matrix.of fun k i => (H k i : ℚ)
  let G : Matrix (Fin 4) (Fin 4) ℚ := HQ * HQᵀ
  have hG_det : G.det = (gramDet4 h0 h1 h2 h3 : ℚ) := by
    let MZ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun a b => dot6 (![h0, h1, h2, h3] a) (![h0, h1, h2, h3] b)
    have h1 : gramDet4 h0 h1 h2 h3 = MZ.det := by
      rw [← det4_eq_matrix_det MZ]
      simp only [gramDet4, MZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [dot6_comm h1 h0, dot6_comm h2 h0, dot6_comm h2 h1, dot6_comm h3 h0, dot6_comm h3 h1, dot6_comm h3 h2]
    have hmap : MZ.map (Int.castRingHom ℚ) = G := by
      ext a b
      simp only [Matrix.map_apply, MZ, G, HQ, H, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Int.coe_castRingHom, dot6_eq_sum, Int.cast_sum, Int.cast_mul]
    rw [h1, ← hmap]; exact (RingHom.map_det (Int.castRingHom ℚ) MZ).symm
  have hG_ne : G.det ≠ 0 := by rw [hG_det]; exact_mod_cast (ne_of_gt hg_pos)
  have hG_inv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG_ne)
  have hinv_G : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG_ne)
  let T : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) := Matrix.mulVecLin HQ
  have hT_surj : Function.Surjective T := fun b => by
    refine ⟨HQᵀ.mulVec (G⁻¹.mulVec b), ?_⟩
    change HQ.mulVec (HQᵀ.mulVec (G⁻¹.mulVec b)) = b
    rw [Matrix.mulVec_mulVec, show HQ * HQᵀ = G from rfl, Matrix.mulVec_mulVec, hG_inv, Matrix.one_mulVec]
  have hT_range : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hT_surj
  have hkerT_dim : Module.finrank ℚ (LinearMap.ker T) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    rw [hT_range, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h; omega
  let xQ : Fin 6 → ℚ := vecQ (ofV6 x)
  let yQ : Fin 6 → ℚ := vecQ (ofV6 y)
  have hmem_kerT : ∀ u : Fin 6 → ℚ, u ∈ LinearMap.ker T ↔ ∀ k : Fin 4, ∑ i : Fin 6, (H k i : ℚ) * u i = 0 := fun u => by
    simp only [LinearMap.mem_ker, T, Matrix.mulVecLin_apply, funext_iff, Matrix.mulVec, dotProduct,
      HQ, Matrix.of_apply, Pi.zero_apply]
  have hx_ker : xQ ∈ LinearMap.ker T := (hmem_kerT xQ).mpr fun k => by
    have hz : dot6 (![h0, h1, h2, h3] k) x = 0 := by fin_cases k <;> assumption
    rw [dot6_eq_sum] at hz
    simpa [H, xQ, vecQ] using (show ((∑ i : Fin 6, H k i * ofV6 x i : ℤ) : ℚ) = 0 by exact_mod_cast hz)
  have hy_ker : yQ ∈ LinearMap.ker T := (hmem_kerT yQ).mpr fun k => by
    have hz : dot6 (![h0, h1, h2, h3] k) y = 0 := by fin_cases k <;> assumption
    rw [dot6_eq_sum] at hz
    simpa [H, yQ, vecQ] using (show ((∑ i : Fin 6, H k i * ofV6 y i : ℤ) : ℚ) = 0 by exact_mod_cast hz)
  let pf : Fin 6 := ⟨p, hp⟩
  let qf : Fin 6 := ⟨q, hq⟩
  have hxq' : ofV6 x qf = 0 := by rw [← get6_ofV6 x qf]; exact hxq
  have hyp' : ofV6 y pf = 0 := by rw [← get6_ofV6 y pf]; exact hyp
  have hxp' : ofV6 x pf ≠ 0 := by rw [← get6_ofV6 x pf]; exact hxp
  have hyq' : ofV6 y qf ≠ 0 := by rw [← get6_ofV6 y qf]; exact hyq
  have hxy_li : LinearIndependent ℚ ![xQ, yQ] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hp0 := congrFun hc pf
    have hq0 := congrFun hc qf
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, xQ, yQ, vecQ, hxq', hyp', Int.cast_zero,
      mul_zero, add_zero, zero_add] at hp0 hq0
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hp0).resolve_right (Int.cast_ne_zero.mpr hxp')
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hq0).resolve_right (Int.cast_ne_zero.mpr hyq')
    intro k; fin_cases k; exact hc0; exact hc1
  have hspan_xy_eq : Submodule.span ℚ (Set.range ![xQ, yQ]) = LinearMap.ker T := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k; exact hx_ker; exact hy_ker
    · rw [finrank_span_eq_card hxy_li, Fintype.card_fin, hkerT_dim]
  -- Part (b): `span_ℚ H = ker (XYQ)`!
  let XYQ : Matrix (Fin 2) (Fin 6) ℚ := Matrix.of ![xQ, yQ]
  let S : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := Matrix.mulVecLin XYQ
  have hS_surj : Function.Surjective S := fun b => by
    let u : Fin 6 → ℚ := fun i =>
      if i = pf then b 0 / (ofV6 x pf : ℚ) else if i = qf then b 1 / (ofV6 y qf : ℚ) else 0
    refine ⟨u, ?_⟩
    have hpq_f : pf ≠ qf := fun h => hpq (congrArg Fin.val h)
    funext r
    change ∑ i : Fin 6, XYQ r i * u i = b r
    have hxpQ : (ofV6 x pf : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hxp'
    have hyqQ : (ofV6 y qf : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hyq'
    fin_cases r
    · change ∑ i : Fin 6, XYQ 0 i * u i = b 0
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pf)]
      have hrest : ∑ i ∈ Finset.univ.erase pf, XYQ 0 i * u i = 0 := Finset.sum_eq_zero fun i hi => by
        have hne : i ≠ pf := (Finset.mem_erase.mp hi).1
        by_cases hqi : i = qf
        · subst hqi; simp [XYQ, xQ, vecQ, hxq']
        · simp [u, hne, hqi]
      rw [hrest, add_zero]; simp only [XYQ, Matrix.of_apply, Matrix.cons_val_zero, xQ, vecQ, u, ↓reduceIte]
      field_simp [hxpQ]
    · change ∑ i : Fin 6, XYQ 1 i * u i = b 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ qf)]
      have hrest : ∑ i ∈ Finset.univ.erase qf, XYQ 1 i * u i = 0 := Finset.sum_eq_zero fun i hi => by
        have hne : i ≠ qf := (Finset.mem_erase.mp hi).1
        by_cases hpi : i = pf
        · subst hpi; simp [XYQ, yQ, vecQ, hyp']
        · simp [u, hne, hpi]
      rw [hrest, add_zero]
      simp only [XYQ, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, yQ, vecQ, u,
        Ne.symm hpq_f, ↓reduceIte]
      field_simp [hyqQ]
  have hkerS_dim : Module.finrank ℚ (LinearMap.ker S) = 4 := by
    have h := LinearMap.finrank_range_add_finrank_ker S
    rw [LinearMap.range_eq_top.mpr hS_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h; omega
  have hH_li : LinearIndependent ℚ (fun k : Fin 4 => vecQ (H k)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul0 : HQᵀ.mulVec c = 0 := by
      funext i; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, HQ, Matrix.of_apply, Pi.zero_apply]
      have hi := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, Pi.zero_apply] at hi
      simpa [mul_comm] using hi
    have hGc : G.mulVec c = 0 := by
      change (HQ * HQᵀ).mulVec c = 0; rw [← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero]
    have hc0 : c = 0 := by
      calc c = (1 : Matrix (Fin 4) (Fin 4) ℚ).mulVec c := (Matrix.one_mulVec c).symm
        _ = (G⁻¹ * G).mulVec c := by rw [hinv_G]
        _ = G⁻¹.mulVec (G.mulVec c) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hGc, Matrix.mulVec_zero]
    intro k; exact congrFun hc0 k
  have hmem_kerS : ∀ u : Fin 6 → ℚ, u ∈ LinearMap.ker S ↔
      (∑ i : Fin 6, u i * xQ i = 0) ∧ (∑ i : Fin 6, u i * yQ i = 0) := fun u => by
    simp only [LinearMap.mem_ker, S, Matrix.mulVecLin_apply, funext_iff, Fin.forall_fin_two,
      Matrix.mulVec, dotProduct, XYQ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
      [simpa [mul_comm] using h1; simpa [mul_comm] using h2; simpa [mul_comm] using h1; simpa [mul_comm] using h2]
  have hspan_H_eq : Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (H k)) = LinearMap.ker S := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      change vecQ (H k) ∈ LinearMap.ker S
      rw [hmem_kerS]
      exact ⟨(hmem_kerT xQ).mp hx_ker k, (hmem_kerT yQ).mp hy_ker k⟩
    · rw [finrank_span_eq_card hH_li, Fintype.card_fin, hkerS_dim]
  refine ⟨?_, ?_⟩
  · intro w hw
    have hw_ker : vecQ w ∈ LinearMap.ker T := (hmem_kerT (vecQ w)).mpr fun k => by
      have hz := hw k
      simpa [vecQ] using (show ((∑ i : Fin 6, H k i * w i : ℤ) : ℚ) = 0 by exact_mod_cast hz)
    rw [← hspan_xy_eq, Submodule.mem_span_range_iff_exists_fun] at hw_ker
    obtain ⟨c, hc⟩ := hw_ker
    refine ⟨c 0, c 1, fun i => ?_⟩
    have hi := congrFun hc i
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      xQ, yQ, vecQ] at hi
    exact hi.symm
  · intro a
    rw [hspan_H_eq, hmem_kerS]
    constructor
    · rintro ⟨hx0, hy0⟩
      exact ⟨by simpa [vecQ, xQ] using (show ((∑ i : Fin 6, a i * ofV6 x i : ℤ) : ℚ) = 0 by exact_mod_cast hx0),
             by simpa [vecQ, yQ] using (show ((∑ i : Fin 6, a i * ofV6 y i : ℤ) : ℚ) = 0 by exact_mod_cast hy0)⟩
    · rintro ⟨hx0, hy0⟩
      exact ⟨by exact_mod_cast (show ((∑ i : Fin 6, a i * ofV6 x i : ℤ) : ℚ) = 0 by simpa [vecQ, xQ] using hx0),
             by exact_mod_cast (show ((∑ i : Fin 6, a i * ofV6 y i : ℤ) : ℚ) = 0 by simpa [vecQ, yQ] using hy0)⟩

/-- If `w : Fin 6 → ℤ` has nonzero entries with pairwise distinct absolute values and lies in
`span_ℚ {x, y}`, then `distinctRows6 x y = true`. -/
private theorem distinctRows6_of_valid_w {x y : V6} {w : Fin 6 → ℤ}
    (hw_nz : ∀ i : Fin 6, w i ≠ 0)
    (hw_abs : ∀ i j : Fin 6, i ≠ j → w i ≠ w j ∧ w i ≠ -w j)
    (α β : ℚ) (hw_eq : ∀ i : Fin 6, (w i : ℚ) = α * (ofV6 x i : ℚ) + β * (ofV6 y i : ℚ)) :
    distinctRows6 x y = true := by
  have hrc_nz : ∀ i : Fin 6, rowCanon (ofV6 x i) (ofV6 y i) ≠ (0, 0) := fun i h0 => by
    have hxy0 : ofV6 x i = 0 ∧ ofV6 y i = 0 := by
      unfold rowCanon at h0; split_ifs at h0 <;> simp only [Prod.mk.injEq] at h0 <;> omega
    have hwi := hw_eq i; rw [hxy0.1, hxy0.2] at hwi; simp at hwi; exact hw_nz i hwi
  have hrc_ne : ∀ i j : Fin 6, i ≠ j → rowCanon (ofV6 x i) (ofV6 y i) ≠ rowCanon (ofV6 x j) (ofV6 y j) :=
    fun i j hij heq => by
      have hor : (ofV6 x i = ofV6 x j ∧ ofV6 y i = ofV6 y j) ∨
                 (ofV6 x i = -ofV6 x j ∧ ofV6 y i = -ofV6 y j) := by
        unfold rowCanon at heq; split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> [left; right; right; left] <;> omega
      rcases hor with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have he : (w i : ℚ) = (w j : ℚ) := by rw [hw_eq i, hw_eq j, hx, hy]
        exact (hw_abs i j hij).1 (by exact_mod_cast he)
      · have he : (w i : ℚ) = -(w j : ℚ) := by rw [hw_eq i, hw_eq j, hx, hy]; push_cast; ring
        exact (hw_abs i j hij).2 (by exact_mod_cast he)
  unfold distinctRows6
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrc_nz 0, hrc_nz 1⟩, hrc_nz 2⟩, hrc_nz 3⟩, hrc_nz 4⟩, hrc_nz 5⟩,
    hrc_ne 0 1 (by decide)⟩, hrc_ne 0 2 (by decide)⟩, hrc_ne 0 3 (by decide)⟩, hrc_ne 0 4 (by decide)⟩,
    hrc_ne 0 5 (by decide)⟩, hrc_ne 1 2 (by decide)⟩, hrc_ne 1 3 (by decide)⟩, hrc_ne 1 4 (by decide)⟩,
    hrc_ne 1 5 (by decide)⟩, hrc_ne 2 3 (by decide)⟩, hrc_ne 2 4 (by decide)⟩, hrc_ne 2 5 (by decide)⟩,
    hrc_ne 3 4 (by decide)⟩, hrc_ne 3 5 (by decide)⟩, hrc_ne 4 5 (by decide)⟩

/-- Soundness of the 81-iteration `riesz6Fast` evaluator over `S_xy = ternaryBox 6 ∩ {x, y}^⊥`. -/
private theorem riesz6Fast_sound (x y : V6) {c0 c1 c2 c3 p q : ℕ}
    (hmem_col : (c0, c1, c2, c3, p, q) ∈ col4List)
    (hxq : get6 x q = 0) (hyp : get6 y p = 0) (hxp : get6 x p ≠ 0) (hyq : get6 y q ≠ 0) (δ : ℝ) :
    let Sxy := (ternaryBox 6).filter (fun a => (∑ i : Fin 6, a i * ofV6 x i = 0) ∧ (∑ i : Fin 6, a i * ofV6 y i = 0))
    let r := riesz6Fast x y c0 c1 c2 c3 p q
    (32 : ℝ) * ((∑ a ∈ Sxy.filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight a : ℝ)) / (2 : ℝ) ^ l1Weight a) -
      (∑ a ∈ Sxy.filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight a : ℝ)) / (2 : ℝ) ^ l1Weight a)) =
      (r.1 : ℝ) * δ + (r.2.1 : ℝ) ∧
    2 * r.2.2 = (Sxy.filter (fun z => l1Weight z = 3)).card := by
  intro Sxy r
  have hcol := List.all_eq_true.mp col4List_valid (c0, c1, c2, c3, p, q) hmem_col
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcol
  rcases hcol with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hp⟩, hq⟩,
    h01⟩, h02⟩, h03⟩, h0p⟩, h0q⟩, h12⟩, h13⟩, h1p⟩, h1q⟩, h23⟩, h2p⟩, h2q⟩, h3p⟩, h3q⟩, hpq⟩
  let τfun : Fin 6 → Fin 6 := ![⟨c0, hc0⟩, ⟨c1, hc1⟩, ⟨c2, hc2⟩, ⟨c3, hc3⟩, ⟨p, hp⟩, ⟨q, hq⟩]
  have hτ_inj : Function.Injective τfun := by
    intro i j hij; have hv := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp [τfun] at hv ⊢ <;> omega
  let τ : Equiv.Perm (Fin 6) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτ_inj)
  have hτ_vals : (τ 0).1 = c0 ∧ (τ 1).1 = c1 ∧ (τ 2).1 = c2 ∧ (τ 3).1 = c3 ∧ (τ 4).1 = p ∧ (τ 5).1 = q :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let posSign6 : (Fin 6 → ℤ) → Bool := fun a =>
    (if a 0 != 0 then a 0 else if a 1 != 0 then a 1 else if a 2 != 0 then a 2
     else if a 3 != 0 then a 3 else if a 4 != 0 then a 4 else a 5) == 1
  -- Build the decoded vector `mkA u0 u1 u2 u3 ap aq : Fin 6 → ℤ` matching `riesz6Fast`!
  let mkA : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → (Fin 6 → ℤ) := fun u0 u1 u2 u3 ap aq i =>
    if i.1 == c0 then u0 else if i.1 == c1 then u1 else if i.1 == c2 then u2
    else if i.1 == c3 then u3 else if i.1 == p then ap else aq
  have hmkA_at : ∀ u0 u1 u2 u3 ap aq : ℤ,
      mkA u0 u1 u2 u3 ap aq (τ 0) = u0 ∧ mkA u0 u1 u2 u3 ap aq (τ 1) = u1 ∧
      mkA u0 u1 u2 u3 ap aq (τ 2) = u2 ∧ mkA u0 u1 u2 u3 ap aq (τ 3) = u3 ∧
      mkA u0 u1 u2 u3 ap aq (τ 4) = ap ∧ mkA u0 u1 u2 u3 ap aq (τ 5) = aq := by
    intro u0 u1 u2 u3 ap aq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [mkA, τ, Equiv.ofBijective_apply, τfun]
    · simp
    · simp [Ne.symm h01]
    · simp [Ne.symm h02, Ne.symm h12]
    · simp [Ne.symm h03, Ne.symm h13, Ne.symm h23]
    · simp [Ne.symm h0p, Ne.symm h1p, Ne.symm h2p, Ne.symm h3p]
    · simp [Ne.symm h0q, Ne.symm h1q, Ne.symm h2q, Ne.symm h3q, Ne.symm hpq]
  have hmkA_eq : ∀ (a : Fin 6 → ℤ), mkA (a (τ 0)) (a (τ 1)) (a (τ 2)) (a (τ 3)) (a (τ 4)) (a (τ 5)) = a := by
    intro a; funext i
    have hi : i = τ (τ.symm i) := (τ.apply_symm_apply i).symm
    rw [hi]; generalize τ.symm i = j
    have hat := hmkA_at (a (τ 0)) (a (τ 1)) (a (τ 2)) (a (τ 3)) (a (τ 4)) (a (τ 5))
    fin_cases j <;> [exact hat.1; exact hat.2.1; exact hat.2.2.1; exact hat.2.2.2.1; exact hat.2.2.2.2.1; exact hat.2.2.2.2.2]
  -- Define the single-tuple contribution `term4 : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℕ`!
  let xc0 := get6 x c0; let xc1 := get6 x c1; let xc2 := get6 x c2; let xc3 := get6 x c3; let xp := get6 x p
  let yc0 := get6 y c0; let yc1 := get6 y c1; let yc2 := get6 y c2; let yc3 := get6 y c3; let yq := get6 y q
  let apOf (u0 u1 u2 u3 : ℤ) : ℤ :=
    let sx := xc0*u0 + xc1*u1 + xc2*u2 + xc3*u3
    if sx == 0 then 0 else if sx == -xp then 1 else if sx == xp then -1 else 2
  let aqOf (u0 u1 u2 u3 : ℤ) : ℤ :=
    let sy := yc0*u0 + yc1*u1 + yc2*u2 + yc3*u3
    if sy == 0 then 0 else if sy == -yq then 1 else if sy == yq then -1 else 2
  let term4 : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℕ := fun t =>
    let u0 := t.1; let u1 := t.2.1; let u2 := t.2.2.1; let u3 := t.2.2.2
    let ap := apOf u0 u1 u2 u3
    let aq := aqOf u0 u1 u2 u3
    if ap == 2 || aq == 2 || !posSign6 (mkA u0 u1 u2 u3 ap aq) then (0, 0, 0)
    else
      let w : ℕ := (if u0 != 0 then 1 else 0) + (if u1 != 0 then 1 else 0) +
                   (if u2 != 0 then 1 else 0) + (if u3 != 0 then 1 else 0) +
                   (if ap != 0 then 1 else 0) + (if aq != 0 then 1 else 0)
      let pw : ℤ := (32 >>> (w - 1) : ℕ)
      let c3 : ℕ := if w == 3 then 1 else 0
      if w % 2 == 1 then (pw, (w : ℤ) * pw, c3) else (-pw, -((w : ℤ) * pw), c3)
  let S3 : Finset ℤ := {-1, 0, 1}
  let Box4 : Finset (ℤ × ℤ × ℤ × ℤ) := S3 ×ˢ S3 ×ˢ S3 ×ˢ S3
  -- Express `r = (∑ t ∈ Box4, (term4 t).1, ∑ t ∈ Box4, (term4 t).2.1, ∑ t ∈ Box4, (term4 t).2.2)`!
  have hr_fold : r = (∑ t ∈ Box4, (term4 t).1, ∑ t ∈ Box4, (term4 t).2.1, ∑ t ∈ Box4, (term4 t).2.2) := by
    have foldl_congr : ∀ {f g : (ℤ × ℤ × ℕ) → ℤ → (ℤ × ℤ × ℕ)},
        (∀ acc z, f acc z = g acc z) → ∀ init, vals3.foldl f init = vals3.foldl g init := fun h init => by
      simp only [vals3, List.foldl_cons, List.foldl_nil, h]
    have hstep : ∀ (u0 u1 u2 u3 : ℤ) (acc : ℤ × ℤ × ℕ),
        (let sx := xc0*u0 + xc1*u1 + xc2*u2 + xc3*u3
         let ap : ℤ := if sx == 0 then 0 else if sx == -xp then 1 else if sx == xp then -1 else 2
         if ap == 2 then acc
         else
           let sy := yc0*u0 + yc1*u1 + yc2*u2 + yc3*u3
           let aq : ℤ := if sy == 0 then 0 else if sy == -yq then 1 else if sy == yq then -1 else 2
           if aq == 2 then acc
           else
             let a (idx : ℕ) : ℤ :=
               if idx == c0 then u0 else if idx == c1 then u1 else if idx == c2 then u2
               else if idx == c3 then u3 else if idx == p then ap else aq
             let a0 := a 0; let a1 := a 1; let a2 := a 2; let a3 := a 3; let a4 := a 4; let a5 := a 5
             let fnz : ℤ :=
               if a0 != 0 then a0 else if a1 != 0 then a1 else if a2 != 0 then a2
               else if a3 != 0 then a3 else if a4 != 0 then a4 else a5
             if fnz != 1 then acc
             else
               let w : ℕ := (if u0 != 0 then 1 else 0) + (if u1 != 0 then 1 else 0) +
                            (if u2 != 0 then 1 else 0) + (if u3 != 0 then 1 else 0) +
                            (if ap != 0 then 1 else 0) + (if aq != 0 then 1 else 0)
               let pw : ℤ := (32 >>> (w - 1) : ℕ)
               let n3' := if w == 3 then acc.2.2 + 1 else acc.2.2
               if w % 2 == 1 then (acc.1 + pw, acc.2.1 + (w : ℤ) * pw, n3')
               else (acc.1 - pw, acc.2.1 - (w : ℤ) * pw, n3')) =
        (acc.1 + (term4 (u0, u1, u2, u3)).1, acc.2.1 + (term4 (u0, u1, u2, u3)).2.1,
         acc.2.2 + (term4 (u0, u1, u2, u3)).2.2) := by
      intro u0 u1 u2 u3 acc
      dsimp only [term4, apOf, aqOf, posSign6, mkA]
      set ap : ℤ := if xc0*u0 + xc1*u1 + xc2*u2 + xc3*u3 == 0 then 0
        else if xc0*u0 + xc1*u1 + xc2*u2 + xc3*u3 == -xp then 1
        else if xc0*u0 + xc1*u1 + xc2*u2 + xc3*u3 == xp then -1 else 2
      set aq : ℤ := if yc0*u0 + yc1*u1 + yc2*u2 + yc3*u3 == 0 then 0
        else if yc0*u0 + yc1*u1 + yc2*u2 + yc3*u3 == -yq then 1
        else if yc0*u0 + yc1*u1 + yc2*u2 + yc3*u3 == yq then -1 else 2
      cases hap : (ap == 2)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        cases haq : (aq == 2)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          let a (idx : ℕ) : ℤ :=
            if idx == c0 then u0 else if idx == c1 then u1 else if idx == c2 then u2
            else if idx == c3 then u3 else if idx == p then ap else aq
          set fnz : ℤ :=
            if a 0 != 0 then a 0 else if a 1 != 0 then a 1 else if a 2 != 0 then a 2
            else if a 3 != 0 then a 3 else if a 4 != 0 then a 4 else a 5
          change (if fnz != 1 then acc else _) =
            (acc.1 + (if !(fnz == 1) then (0, 0, 0) else _).1,
             acc.2.1 + (if !(fnz == 1) then (0, 0, 0) else _).2.1,
             acc.2.2 + (if !(fnz == 1) then (0, 0, 0) else _).2.2)
          by_cases h1 : fnz = 1
          · have hb1 : (fnz == 1) = true := beq_iff_eq.mpr h1
            have hb2 : (fnz != 1) = false := by simp [h1]
            simp only [hb1, hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            set w : ℕ := (if u0 != 0 then 1 else 0) + (if u1 != 0 then 1 else 0) +
                         (if u2 != 0 then 1 else 0) + (if u3 != 0 then 1 else 0) +
                         (if ap != 0 then 1 else 0) + (if aq != 0 then 1 else 0)
            set pw : ℤ := ((32 >>> (w - 1) : ℕ) : ℤ)
            cases hw3 : (w == 3) <;> cases hodd : (w % 2 == 1) <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;> ext <;> dsimp <;> omega
          · have hb1 : (fnz == 1) = false := beq_false_of_ne h1
            have hb2 : (fnz != 1) = true := bne_iff_ne.mpr h1
            simp only [hb1, hb2, Bool.not_false, ↓reduceIte, add_zero]
        · simp only [↓reduceIte, Bool.true_or, add_zero]
      · simp only [↓reduceIte, Bool.true_or, add_zero]
    have h1 : ∀ (init : ℤ × ℤ × ℕ) (g : ℤ → ℤ × ℤ × ℕ),
        vals3.foldl (fun acc z => (acc.1 + (g z).1, acc.2.1 + (g z).2.1, acc.2.2 + (g z).2.2)) init =
        (init.1 + ∑ z ∈ S3, (g z).1, init.2.1 + ∑ z ∈ S3, (g z).2.1, init.2.2 + ∑ z ∈ S3, (g z).2.2) := fun init g => by
      simp only [vals3, S3, List.foldl_cons, List.foldl_nil,
        Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
        Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
      ext <;> dsimp <;> omega
    have h2 : ∀ (init : ℤ × ℤ × ℕ) (g : ℤ → ℤ → ℤ × ℤ × ℕ),
        vals3.foldl (fun acc z1 => vals3.foldl (fun acc z2 =>
          (acc.1 + (g z1 z2).1, acc.2.1 + (g z1 z2).2.1, acc.2.2 + (g z1 z2).2.2)) acc) init =
        (init.1 + ∑ z1 ∈ S3, ∑ z2 ∈ S3, (g z1 z2).1,
         init.2.1 + ∑ z1 ∈ S3, ∑ z2 ∈ S3, (g z1 z2).2.1,
         init.2.2 + ∑ z1 ∈ S3, ∑ z2 ∈ S3, (g z1 z2).2.2) := fun init g => by
      simp_rw [h1]
      exact h1 init (fun z1 => (∑ z2 ∈ S3, (g z1 z2).1, ∑ z2 ∈ S3, (g z1 z2).2.1, ∑ z2 ∈ S3, (g z1 z2).2.2))
    have h3 : ∀ (init : ℤ × ℤ × ℕ) (g : ℤ → ℤ → ℤ → ℤ × ℤ × ℕ),
        vals3.foldl (fun acc z1 => vals3.foldl (fun acc z2 => vals3.foldl (fun acc z3 =>
          (acc.1 + (g z1 z2 z3).1, acc.2.1 + (g z1 z2 z3).2.1, acc.2.2 + (g z1 z2 z3).2.2)) acc) acc) init =
        (init.1 + ∑ z1 ∈ S3, ∑ z2 ∈ S3, ∑ z3 ∈ S3, (g z1 z2 z3).1,
         init.2.1 + ∑ z1 ∈ S3, ∑ z2 ∈ S3, ∑ z3 ∈ S3, (g z1 z2 z3).2.1,
         init.2.2 + ∑ z1 ∈ S3, ∑ z2 ∈ S3, ∑ z3 ∈ S3, (g z1 z2 z3).2.2) := fun init g => by
      simp_rw [h2]
      exact h1 init (fun z1 => (∑ z2 ∈ S3, ∑ z3 ∈ S3, (g z1 z2 z3).1,
                                ∑ z2 ∈ S3, ∑ z3 ∈ S3, (g z1 z2 z3).2.1,
                                ∑ z2 ∈ S3, ∑ z3 ∈ S3, (g z1 z2 z3).2.2))
    have hr_rw : r = vals3.foldl (fun (acc : ℤ × ℤ × ℕ) u0 =>
        vals3.foldl (fun acc u1 => vals3.foldl (fun acc u2 => vals3.foldl (fun acc u3 =>
          (acc.1 + (term4 (u0, u1, u2, u3)).1, acc.2.1 + (term4 (u0, u1, u2, u3)).2.1,
           acc.2.2 + (term4 (u0, u1, u2, u3)).2.2)) acc) acc) acc) (0, 0, 0) := by
      dsimp only [r, riesz6Fast]
      exact foldl_congr (fun acc u0 => foldl_congr (fun acc u1 => foldl_congr (fun acc u2 =>
        foldl_congr (fun acc u3 => hstep u0 u1 u2 u3 acc) acc) acc) acc) (0, 0, 0)
    rw [hr_rw]
    have h4 := h1 (0, 0, 0) (fun u0 =>
      (∑ u1 ∈ S3, ∑ u2 ∈ S3, ∑ u3 ∈ S3, (term4 (u0, u1, u2, u3)).1,
       ∑ u1 ∈ S3, ∑ u2 ∈ S3, ∑ u3 ∈ S3, (term4 (u0, u1, u2, u3)).2.1,
       ∑ u1 ∈ S3, ∑ u2 ∈ S3, ∑ u3 ∈ S3, (term4 (u0, u1, u2, u3)).2.2))
    simp only [zero_add] at h4
    have h4' : vals3.foldl (fun (acc : ℤ × ℤ × ℕ) u0 =>
        vals3.foldl (fun acc u1 => vals3.foldl (fun acc u2 => vals3.foldl (fun acc u3 =>
          (acc.1 + (term4 (u0, u1, u2, u3)).1, acc.2.1 + (term4 (u0, u1, u2, u3)).2.1,
           acc.2.2 + (term4 (u0, u1, u2, u3)).2.2)) acc) acc) acc) (0, 0, 0) =
        (∑ u0 ∈ S3, ∑ u1 ∈ S3, ∑ u2 ∈ S3, ∑ u3 ∈ S3, (term4 (u0, u1, u2, u3)).1,
         ∑ u0 ∈ S3, ∑ u1 ∈ S3, ∑ u2 ∈ S3, ∑ u3 ∈ S3, (term4 (u0, u1, u2, u3)).2.1,
         ∑ u0 ∈ S3, ∑ u1 ∈ S3, ∑ u2 ∈ S3, ∑ u3 ∈ S3, (term4 (u0, u1, u2, u3)).2.2) := by
      rw [← h4]; exact foldl_congr (fun acc u0 => h3 acc (fun u1 u2 u3 => term4 (u0, u1, u2, u3))) (0, 0, 0)
    rw [h4']; simp only [Box4, Finset.sum_product]
  -- Bijection between active tuples `Q ⊆ Box4` and `P = Sxy.filter (fun a => posSign6 a = true)`!
  let P := Sxy.filter fun a => posSign6 a = true
  let Q := Box4.filter fun t =>
    apOf t.1 t.2.1 t.2.2.1 t.2.2.2 != 2 && aqOf t.1 t.2.1 t.2.2.1 t.2.2.2 != 2 &&
    posSign6 (mkA t.1 t.2.1 t.2.2.1 t.2.2.2 (apOf t.1 t.2.1 t.2.2.1 t.2.2.2) (aqOf t.1 t.2.1 t.2.2.1 t.2.2.2))
  have hsum_τ : ∀ (a : Fin 6 → ℤ) (v : V6),
      ∑ i : Fin 6, a i * ofV6 v i =
      get6 v c0 * a (τ 0) + get6 v c1 * a (τ 1) + get6 v c2 * a (τ 2) +
      get6 v c3 * a (τ 3) + get6 v p * a (τ 4) + get6 v q * a (τ 5) := fun a v => by
    rw [← Equiv.sum_comp τ (fun i => a i * ofV6 v i), Fin.sum_univ_six]
    simp only [← get6_ofV6, hτ_vals.1, hτ_vals.2.1, hτ_vals.2.2.1, hτ_vals.2.2.2.1, hτ_vals.2.2.2.2.1,
      hτ_vals.2.2.2.2.2]
    ring
  have hap_spec : ∀ u0 u1 u2 u3 : ℤ,
      apOf u0 u1 u2 u3 ≠ 2 →
      (apOf u0 u1 u2 u3 = -1 ∨ apOf u0 u1 u2 u3 = 0 ∨ apOf u0 u1 u2 u3 = 1) ∧
      xc0*u0 + xc1*u1 + xc2*u2 + xc3*u3 + xp * apOf u0 u1 u2 u3 = 0 := by
    intro u0 u1 u2 u3 hne
    dsimp only [apOf] at hne ⊢
    split_ifs at hne ⊢ with h1 h2 h3
    · exact ⟨Or.inr (Or.inl rfl), by simp [beq_iff_eq.mp h1]⟩
    · exact ⟨Or.inr (Or.inr rfl), by have := beq_iff_eq.mp h2; linarith⟩
    · exact ⟨Or.inl rfl, by have := beq_iff_eq.mp h3; linarith⟩
    · exact absurd rfl hne
  have haq_spec : ∀ u0 u1 u2 u3 : ℤ,
      aqOf u0 u1 u2 u3 ≠ 2 →
      (aqOf u0 u1 u2 u3 = -1 ∨ aqOf u0 u1 u2 u3 = 0 ∨ aqOf u0 u1 u2 u3 = 1) ∧
      yc0*u0 + yc1*u1 + yc2*u2 + yc3*u3 + yq * aqOf u0 u1 u2 u3 = 0 := by
    intro u0 u1 u2 u3 hne
    dsimp only [aqOf] at hne ⊢
    split_ifs at hne ⊢ with h1 h2 h3
    · exact ⟨Or.inr (Or.inl rfl), by simp [beq_iff_eq.mp h1]⟩
    · exact ⟨Or.inr (Or.inr rfl), by have := beq_iff_eq.mp h2; linarith⟩
    · exact ⟨Or.inl rfl, by have := beq_iff_eq.mp h3; linarith⟩
    · exact absurd rfl hne
  have hap_unique : ∀ (u0 u1 u2 u3 ap : ℤ),
      (ap = -1 ∨ ap = 0 ∨ ap = 1) →
      xc0*u0 + xc1*u1 + xc2*u2 + xc3*u3 + xp * ap = 0 →
      apOf u0 u1 u2 u3 = ap := by
    intro u0 u1 u2 u3 ap hbox hzero
    dsimp only [apOf]
    rcases hbox with rfl | rfl | rfl
    · have hsx : xc0*u0 + xc1*u1 + xc2*u2 + xc3*u3 = xp := by linarith
      have h1 : (xp == 0) = false := beq_false_of_ne hxp
      have h2 : (xp == -xp) = false := beq_false_of_ne (fun h => hxp (by linarith))
      simp [hsx, h1, h2]
    · have hsx : xc0*u0 + xc1*u1 + xc2*u2 + xc3*u3 = 0 := by linarith
      simp [hsx]
    · have hsx : xc0*u0 + xc1*u1 + xc2*u2 + xc3*u3 = -xp := by linarith
      have h1 : (-xp == 0) = false := beq_false_of_ne (fun h => hxp (by linarith))
      simp [hsx, h1]
  have haq_unique : ∀ (u0 u1 u2 u3 aq : ℤ),
      (aq = -1 ∨ aq = 0 ∨ aq = 1) →
      yc0*u0 + yc1*u1 + yc2*u2 + yc3*u3 + yq * aq = 0 →
      aqOf u0 u1 u2 u3 = aq := by
    intro u0 u1 u2 u3 aq hbox hzero
    dsimp only [aqOf]
    rcases hbox with rfl | rfl | rfl
    · have hsy : yc0*u0 + yc1*u1 + yc2*u2 + yc3*u3 = yq := by linarith
      have h1 : (yq == 0) = false := beq_false_of_ne hyq
      have h2 : (yq == -yq) = false := beq_false_of_ne (fun h => hyq (by linarith))
      simp [hsy, h1, h2]
    · have hsy : yc0*u0 + yc1*u1 + yc2*u2 + yc3*u3 = 0 := by linarith
      simp [hsy]
    · have hsy : yc0*u0 + yc1*u1 + yc2*u2 + yc3*u3 = -yq := by linarith
      have h1 : (-yq == 0) = false := beq_false_of_ne (fun h => hyq (by linarith))
      simp [hsy, h1]
  -- Bijection `φ : Q → P`!
  let φ : ℤ × ℤ × ℤ × ℤ → (Fin 6 → ℤ) := fun t =>
    mkA t.1 t.2.1 t.2.2.1 t.2.2.2 (apOf t.1 t.2.1 t.2.2.1 t.2.2.2) (aqOf t.1 t.2.1 t.2.2.1 t.2.2.2)
  have hφ_mem : ∀ t ∈ Q, φ t ∈ P := fun t ht => by
    have ht' := Finset.mem_filter.mp ht
    have hbox := ht'.1
    simp only [Box4, S3, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hbox
    have hcond := ht'.2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
    obtain ⟨hap_box, hap_z⟩ := hap_spec t.1 t.2.1 t.2.2.1 t.2.2.2 hcond.1.1
    obtain ⟨haq_box, haq_z⟩ := haq_spec t.1 t.2.1 t.2.2.1 t.2.2.2 hcond.1.2
    have hat := hmkA_at t.1 t.2.1 t.2.2.1 t.2.2.2 (apOf t.1 t.2.1 t.2.2.1 t.2.2.2) (aqOf t.1 t.2.1 t.2.2.1 t.2.2.2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_ternaryBox.mpr fun i => ?_, ?_, ?_⟩, hcond.2⟩
    · rw [← τ.apply_symm_apply i]; generalize τ.symm i = j
      dsimp only [φ]
      fin_cases j
      · change mkA _ _ _ _ _ _ (τ 0) = -1 ∨ mkA _ _ _ _ _ _ (τ 0) = 0 ∨ mkA _ _ _ _ _ _ (τ 0) = 1
        rw [hat.1]; exact hbox.1
      · change mkA _ _ _ _ _ _ (τ 1) = -1 ∨ mkA _ _ _ _ _ _ (τ 1) = 0 ∨ mkA _ _ _ _ _ _ (τ 1) = 1
        rw [hat.2.1]; exact hbox.2.1
      · change mkA _ _ _ _ _ _ (τ 2) = -1 ∨ mkA _ _ _ _ _ _ (τ 2) = 0 ∨ mkA _ _ _ _ _ _ (τ 2) = 1
        rw [hat.2.2.1]; exact hbox.2.2.1
      · change mkA _ _ _ _ _ _ (τ 3) = -1 ∨ mkA _ _ _ _ _ _ (τ 3) = 0 ∨ mkA _ _ _ _ _ _ (τ 3) = 1
        rw [hat.2.2.2.1]; exact hbox.2.2.2
      · change mkA _ _ _ _ _ _ (τ 4) = -1 ∨ mkA _ _ _ _ _ _ (τ 4) = 0 ∨ mkA _ _ _ _ _ _ (τ 4) = 1
        rw [hat.2.2.2.2.1]; exact hap_box
      · change mkA _ _ _ _ _ _ (τ 5) = -1 ∨ mkA _ _ _ _ _ _ (τ 5) = 0 ∨ mkA _ _ _ _ _ _ (τ 5) = 1
        rw [hat.2.2.2.2.2]; exact haq_box
    · dsimp only [φ]
      rw [hsum_τ, hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2, hxq, zero_mul, add_zero]
      exact hap_z
    · dsimp only [φ]
      rw [hsum_τ, hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2, hyp, zero_mul, add_zero]
      exact haq_z
  have hφ_inj : ∀ t1 ∈ Q, ∀ t2 ∈ Q, φ t1 = φ t2 → t1 = t2 := fun t1 _ t2 _ heq => by
    have hat1 := hmkA_at t1.1 t1.2.1 t1.2.2.1 t1.2.2.2 (apOf t1.1 t1.2.1 t1.2.2.1 t1.2.2.2) (aqOf t1.1 t1.2.1 t1.2.2.1 t1.2.2.2)
    have hat2 := hmkA_at t2.1 t2.2.1 t2.2.2.1 t2.2.2.2 (apOf t2.1 t2.2.1 t2.2.2.1 t2.2.2.2) (aqOf t2.1 t2.2.1 t2.2.2.1 t2.2.2.2)
    have e0 := congrFun heq (τ 0); dsimp [φ] at e0; rw [hat1.1, hat2.1] at e0
    have e1 := congrFun heq (τ 1); dsimp [φ] at e1; rw [hat1.2.1, hat2.2.1] at e1
    have e2 := congrFun heq (τ 2); dsimp [φ] at e2; rw [hat1.2.2.1, hat2.2.2.1] at e2
    have e3 := congrFun heq (τ 3); dsimp [φ] at e3; rw [hat1.2.2.2.1, hat2.2.2.2.1] at e3
    rcases t1 with ⟨a0, a1, a2, a3⟩; rcases t2 with ⟨b0, b1, b2, b3⟩
    dsimp at e0 e1 e2 e3; subst e0; subst e1; subst e2; subst e3; rfl
  have hφ_surj : ∀ a ∈ P, ∃ t ∈ Q, φ t = a := fun a ha => by
    have haS := (Finset.mem_filter.mp ha).1
    have hps := (Finset.mem_filter.mp ha).2
    have habox := mem_ternaryBox.mp (Finset.mem_filter.mp haS).1
    have hax := (Finset.mem_filter.mp haS).2.1
    have hay := (Finset.mem_filter.mp haS).2.2
    rw [hsum_τ, hxq, zero_mul, add_zero] at hax
    rw [hsum_τ, hyp, zero_mul, add_zero] at hay
    have hap_eq := hap_unique (a (τ 0)) (a (τ 1)) (a (τ 2)) (a (τ 3)) (a (τ 4)) (habox (τ 4)) hax
    have haq_eq := haq_unique (a (τ 0)) (a (τ 1)) (a (τ 2)) (a (τ 3)) (a (τ 5)) (habox (τ 5)) hay
    refine ⟨(a (τ 0), a (τ 1), a (τ 2), a (τ 3)), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [Box4, S3, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨habox (τ 0), habox (τ 1), habox (τ 2), habox (τ 3)⟩
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hap_eq, haq_eq, hmkA_eq a]
      refine ⟨⟨?_, ?_⟩, hps⟩
      · rcases habox (τ 4) with h | h | h <;> omega
      · rcases habox (τ 5) with h | h | h <;> omega
    · dsimp only [φ]; rw [hap_eq, haq_eq, hmkA_eq a]
  -- Zero contribution outside `Q`!
  have hterm_zero : ∀ t ∈ Box4, t ∉ Q → term4 t = (0, 0, 0) := fun t ht hnotQ => by
    dsimp only [term4]
    have hfalse : (apOf t.1 t.2.1 t.2.2.1 t.2.2.2 == 2 || aqOf t.1 t.2.1 t.2.2.1 t.2.2.2 == 2 ||
        !posSign6 (mkA t.1 t.2.1 t.2.2.1 t.2.2.2 (apOf t.1 t.2.1 t.2.2.1 t.2.2.2) (aqOf t.1 t.2.1 t.2.2.1 t.2.2.2))) = true := by
      by_contra h
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at h
      have hmem : t ∈ Q := Finset.mem_filter.mpr ⟨ht, by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨⟨h.1.1, h.1.2⟩, by cases hp : posSign6 (mkA _ _ _ _ _ _) <;> simp [hp] at h ⊢⟩⟩
      exact hnotQ hmem
    simp [hfalse]
  -- Weight identity on `Q`:
  have hw_eq : ∀ t ∈ Q,
      ((if t.1 != 0 then 1 else 0) + (if t.2.1 != 0 then 1 else 0) +
       (if t.2.2.1 != 0 then 1 else 0) + (if t.2.2.2 != 0 then 1 else 0) +
       (if apOf t.1 t.2.1 t.2.2.1 t.2.2.2 != 0 then 1 else 0) +
       (if aqOf t.1 t.2.1 t.2.2.1 t.2.2.2 != 0 then 1 else 0) : ℕ) = l1Weight (φ t) := fun t ht => by
    have hmem := hφ_mem t ht
    have hbox := mem_ternaryBox.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1
    unfold l1Weight
    rw [← Equiv.sum_comp τ (fun i => (φ t i).natAbs), Fin.sum_univ_six]
    have hat := hmkA_at t.1 t.2.1 t.2.2.1 t.2.2.2 (apOf t.1 t.2.1 t.2.2.1 t.2.2.2) (aqOf t.1 t.2.1 t.2.2.1 t.2.2.2)
    have h1 : ∀ j : Fin 6, (if φ t (τ j) != 0 then 1 else 0) = (φ t (τ j)).natAbs := fun j => by
      rcases hbox (τ j) with h | h | h <;> simp [h]
    dsimp only [φ] at hat ⊢
    rw [← h1 0, ← h1 1, ← h1 2, ← h1 3, ← h1 4, ← h1 5]
    dsimp only [φ]; simp only [hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, hat.2.2.2.2.1, hat.2.2.2.2.2]
  -- Pair `P` with `P.image (-·)` = `Sxy.erase 0`!
  have hpos_neg : ∀ a ∈ Sxy.erase 0, (posSign6 a = true ∧ posSign6 (-a) = false) ∨
      (posSign6 a = false ∧ posSign6 (-a) = true) := by
    intro a ha
    have hne := (Finset.mem_erase.mp ha).1
    have hbox := mem_ternaryBox.mp (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).1
    rcases hbox 0 with h0 | h0 | h0
    · right; simp [posSign6, h0]
    · rcases hbox 1 with h1 | h1 | h1
      · right; simp [posSign6, h0, h1]
      · rcases hbox 2 with h2 | h2 | h2
        · right; simp [posSign6, h0, h1, h2]
        · rcases hbox 3 with h3 | h3 | h3
          · right; simp [posSign6, h0, h1, h2, h3]
          · rcases hbox 4 with h4 | h4 | h4
            · right; simp [posSign6, h0, h1, h2, h3, h4]
            · rcases hbox 5 with h5 | h5 | h5
              · right; simp [posSign6, h0, h1, h2, h3, h4, h5]
              · exfalso; apply hne; funext i; fin_cases i <;> assumption
              · left; simp [posSign6, h0, h1, h2, h3, h4, h5]
            · left; simp [posSign6, h0, h1, h2, h3, h4]
          · left; simp [posSign6, h0, h1, h2, h3]
        · left; simp [posSign6, h0, h1, h2]
      · left; simp [posSign6, h0, h1]
    · left; simp [posSign6, h0]
  have hP_sub : P ⊆ Sxy.erase 0 := fun a ha =>
    Finset.mem_erase.mpr ⟨fun h0 => by have hp := (Finset.mem_filter.mp ha).2; rw [h0] at hp; simp [posSign6] at hp,
      (Finset.mem_filter.mp ha).1⟩
  have hneg_Sxy : ∀ a ∈ Sxy, -a ∈ Sxy := fun a ha => by
    have ha' := Finset.mem_filter.mp ha
    have hbox := mem_ternaryBox.mp ha'.1
    refine Finset.mem_filter.mpr ⟨mem_ternaryBox.mpr fun i => by rcases hbox i with h | h | h <;> simp [h], ?_, ?_⟩
    · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ha'.2.1, neg_zero]
    · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ha'.2.2, neg_zero]
  have hdisj_neg : Disjoint P (P.image (-·)) := Finset.disjoint_left.mpr fun a ha1 ha2 => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha2
    have h1 := (Finset.mem_filter.mp ha1).2
    have h2 := (Finset.mem_filter.mp hb).2
    rcases hpos_neg b (hP_sub hb) with ⟨_, hf⟩ | ⟨hf, _⟩
    · rw [h1] at hf; exact Bool.noConfusion hf
    · rw [h2] at hf; exact Bool.noConfusion hf
  have hunion_neg : P ∪ P.image (-·) = Sxy.erase 0 := by
    ext a; simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (ha | ⟨b, hb, rfl⟩)
      · exact hP_sub ha
      · exact Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp (hP_sub hb)).1 (neg_eq_zero.mp h0),
          hneg_Sxy b (Finset.mem_filter.mp hb).1⟩
    · intro ha
      rcases hpos_neg a ha with ⟨ht, _⟩ | ⟨_, ht⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ha).2, ht⟩)
      · exact Or.inr ⟨-a, Finset.mem_filter.mpr ⟨hneg_Sxy a (Finset.mem_erase.mp ha).2, ht⟩, neg_neg a⟩
  -- Now prove both parts from `hr_fold` and `φ : Q ≃ P`!
  constructor
  · -- Part 1: Riesz identity!
    have hr12 : (r.1 : ℝ) * δ + (r.2.1 : ℝ) = ∑ t ∈ Q, (((term4 t).1 : ℝ) * δ + ((term4 t).2.1 : ℝ)) := by
      rw [hr_fold]; dsimp only
      rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun t ht hnot => congrArg Prod.fst (hterm_zero t ht hnot))]
      rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun t ht hnot => congrArg (fun p => p.2.1) (hterm_zero t ht hnot))]
      push_cast; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    have hterm_val : ∀ t ∈ Q,
        (((term4 t).1 : ℝ) * δ + ((term4 t).2.1 : ℝ)) =
        (32 : ℝ) * (2 * ((if Odd (l1Weight (φ t)) then (1 : ℝ) else -1) *
          ((δ + (l1Weight (φ t) : ℝ)) / (2 : ℝ) ^ l1Weight (φ t)))) := fun t ht => by
      have hcond := (Finset.mem_filter.mp ht).2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hmemP := hφ_mem t ht
      have hne : φ t ≠ 0 := (Finset.mem_erase.mp (hP_sub hmemP)).1
      have hbox := (Finset.mem_filter.mp (Finset.mem_filter.mp hmemP).1).1
      have hw1 : 1 ≤ l1Weight (φ t) := by
        by_contra h0; push Not at h0
        have hsc : (supp (φ t)).card = 0 := by rw [supp_card_eq_l1Weight hbox]; omega
        apply hne; funext i; by_contra hi
        have hpos : 0 < (supp (φ t)).card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        omega
      have hw6 : l1Weight (φ t) ≤ 6 := l1Weight_le_n hbox
      have hpw : (((32 >>> (l1Weight (φ t) - 1) : ℕ) : ℤ) : ℝ) = (32 : ℝ) * (2 / (2 : ℝ) ^ l1Weight (φ t)) := by
        set w := l1Weight (φ t); interval_cases w <;> norm_num
      have hnot_or : (apOf t.1 t.2.1 t.2.2.1 t.2.2.2 == 2 || aqOf t.1 t.2.1 t.2.2.1 t.2.2.2 == 2 ||
          !posSign6 (mkA t.1 t.2.1 t.2.2.1 t.2.2.2 (apOf t.1 t.2.1 t.2.2.1 t.2.2.2) (aqOf t.1 t.2.1 t.2.2.1 t.2.2.2))) = false := by
        simp [beq_false_of_ne hcond.1.1, beq_false_of_ne hcond.1.2, hcond.2]
      dsimp only [term4]
      simp only [hnot_or, Bool.false_eq_true, ↓reduceIte, hw_eq t ht]
      by_cases hodd : Odd (l1Weight (φ t))
      · have hmod : (l1Weight (φ t) % 2 == 1) = true := beq_iff_eq.mpr (Nat.odd_iff.mp hodd)
        simp only [hmod, ↓reduceIte, hodd, one_mul, Int.cast_mul, Int.cast_natCast, hpw]; ring
      · have hmod : (l1Weight (φ t) % 2 == 1) = false := by
          rw [Nat.not_odd_iff_even] at hodd; rcases hodd with ⟨m, hm⟩; simp [hm]; omega
        simp only [hmod, Bool.false_eq_true, ↓reduceIte, hodd, Int.cast_neg, Int.cast_mul, Int.cast_natCast, hpw]; ring
    rw [hr12, Finset.sum_congr rfl hterm_val, ← Finset.mul_sum]
    congr 1
    let Fterm : (Fin 6 → ℤ) → ℝ := fun a =>
      (if Odd (l1Weight a) then (1 : ℝ) else -1) * ((δ + (l1Weight a : ℝ)) / (2 : ℝ) ^ l1Weight a)
    have hbij_sum : ∑ t ∈ Q, 2 * Fterm (φ t) = ∑ a ∈ P, 2 * Fterm a :=
      Finset.sum_bij (fun t _ => φ t) hφ_mem hφ_inj
        (fun a ha => by obtain ⟨t, ht, h⟩ := hφ_surj a ha; exact ⟨t, ht, h⟩) (fun _ _ => rfl)
    rw [hbij_sum, ← Finset.mul_sum]
    have hLHS : (∑ a ∈ Sxy.filter (fun z => Odd (l1Weight z)), (δ + (l1Weight a : ℝ)) / (2 : ℝ) ^ l1Weight a) -
        (∑ a ∈ Sxy.filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight a : ℝ)) / (2 : ℝ) ^ l1Weight a) =
        ∑ a ∈ Sxy.erase 0, Fterm a := by
      let Tnz := Sxy.erase 0
      rw [← Finset.sum_filter_add_sum_filter_not Tnz (fun z => Odd (l1Weight z))]
      have hOeq : Tnz.filter (fun z => Odd (l1Weight z)) = Sxy.filter (fun z => Odd (l1Weight z)) := by
        ext z; simp only [Tnz, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, h⟩, ho⟩ => ⟨h, ho⟩,
          fun ⟨h, ho⟩ => ⟨⟨fun h0 => by rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho, h⟩, ho⟩⟩
      have hEeq : Tnz.filter (fun z => ¬ Odd (l1Weight z)) = Sxy.filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
        ext z; simp only [Tnz, Finset.mem_filter, Finset.mem_erase, Nat.not_odd_iff_even]
        exact ⟨fun ⟨⟨hne, h⟩, he⟩ => ⟨h, hne, he⟩, fun ⟨h, hne, he⟩ => ⟨⟨hne, h⟩, he⟩⟩
      rw [hOeq, hEeq]
      have h1 : ∑ a ∈ Sxy.filter (fun z => Odd (l1Weight z)), Fterm a =
          ∑ a ∈ Sxy.filter (fun z => Odd (l1Weight z)), (δ + (l1Weight a : ℝ)) / (2 : ℝ) ^ l1Weight a :=
        Finset.sum_congr rfl fun a ha => by simp [Fterm, (Finset.mem_filter.mp ha).2]
      have h2 : ∑ a ∈ Sxy.filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), Fterm a =
          -(∑ a ∈ Sxy.filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight a : ℝ)) / (2 : ℝ) ^ l1Weight a) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hnot : ¬ Odd (l1Weight a) := Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp ha).2.2
        simp [Fterm, hnot]
      rw [h1, h2]; ring
    rw [hLHS, ← hunion_neg, Finset.sum_union hdisj_neg, Finset.sum_image (fun _ _ _ _ h => neg_inj.mp h)]
    have hFneg : ∀ a : Fin 6 → ℤ, Fterm (-a) = Fterm a := fun a => by
      have hwt : l1Weight (-a) = l1Weight a := by unfold l1Weight; simp
      simp [Fterm, hwt]
    simp_rw [hFneg]; ring
  · -- Part 2: `2 * n3 = (Sxy.filter (fun z => l1Weight z = 3)).card`!
    have hr3 : r.2.2 = ∑ t ∈ Q, (if l1Weight (φ t) = 3 then 1 else 0) := by
      rw [hr_fold]; dsimp only
      rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun t ht hnot => congrArg (fun p => p.2.2) (hterm_zero t ht hnot))]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hcond := (Finset.mem_filter.mp ht).2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hnot_or : (apOf t.1 t.2.1 t.2.2.1 t.2.2.2 == 2 || aqOf t.1 t.2.1 t.2.2.1 t.2.2.2 == 2 ||
          !posSign6 (mkA t.1 t.2.1 t.2.2.1 t.2.2.2 (apOf t.1 t.2.1 t.2.2.1 t.2.2.2) (aqOf t.1 t.2.1 t.2.2.1 t.2.2.2))) = false := by
        simp [beq_false_of_ne hcond.1.1, beq_false_of_ne hcond.1.2, hcond.2]
      dsimp only [term4]
      simp only [hnot_or, Bool.false_eq_true, ↓reduceIte, hw_eq t ht]
      by_cases hw3 : l1Weight (φ t) = 3
      · rw [hw3]; rfl
      · have h3 : (l1Weight (φ t) == 3) = false := beq_false_of_ne hw3
        cases hodd : (l1Weight (φ t) % 2 == 1) <;> simp only [hw3, h3, Bool.false_eq_true, ↓reduceIte]
    have hbij3 : ∑ t ∈ Q, (if l1Weight (φ t) = 3 then 1 else 0) = (P.filter fun z => l1Weight z = 3).card := by
      rw [Finset.card_filter]
      exact Finset.sum_bij (fun t _ => φ t) hφ_mem hφ_inj
        (fun a ha => by obtain ⟨t, ht, h⟩ := hφ_surj a ha; exact ⟨t, ht, h⟩) (fun _ _ => rfl)
    rw [hr3, hbij3]
    have hW3_eq : Sxy.filter (fun z => l1Weight z = 3) =
        (P.filter fun z => l1Weight z = 3) ∪ (P.filter fun z => l1Weight z = 3).image (-·) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨haS, ha3⟩
        have hne : a ≠ 0 := fun h0 => by rw [h0, l1Weight_zero] at ha3; omega
        have hmem : a ∈ P ∪ P.image (-·) := by rw [hunion_neg]; exact Finset.mem_erase.mpr ⟨hne, haS⟩
        simp only [Finset.mem_union, Finset.mem_image] at hmem
        rcases hmem with haP | ⟨b, hbP, rfl⟩
        · exact Or.inl ⟨haP, ha3⟩
        · refine Or.inr ⟨b, ⟨hbP, ?_⟩, rfl⟩
          have hwt : l1Weight (-b) = l1Weight b := by unfold l1Weight; simp
          omega
      · rintro (⟨haP, ha3⟩ | ⟨b, ⟨hbP, hb3⟩, rfl⟩)
        · exact ⟨(Finset.mem_filter.mp haP).1, ha3⟩
        · have hwt : l1Weight (-b) = l1Weight b := by unfold l1Weight; simp
          exact ⟨hneg_Sxy b (Finset.mem_filter.mp hbP).1, by rw [hwt]; exact hb3⟩
    have hdisj3 : Disjoint (P.filter fun z => l1Weight z = 3) ((P.filter fun z => l1Weight z = 3).image (-·)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.image_subset_image (Finset.filter_subset _ _)) hdisj_neg
    rw [hW3_eq, Finset.card_union_of_disjoint hdisj3,
      Finset.card_image_of_injective _ (fun _ _ h => neg_inj.mp h)]; omega

/-- In Cases A, B, and C, the ONLY weight-3 ternary vectors in `span_ℚ {c1, c2}` are `±c1, ±c2`! -/
private theorem span_wt3_cases_ABC {c1 c2 : V6}
    (hc : (c1 = hA1 ∧ c2 = hA2) ∨ (c1 = hB1 ∧ c2 = hB2) ∨ (c1 = hC1 ∧ c2 = hC2))
    {z : Fin 6 → ℤ} (hz_box : z ∈ ternaryBox 6) (hz3 : l1Weight z = 3)
    (hz_span : vecQ z ∈ Submodule.span ℚ (Set.range ![vecQ (ofV6 c1), vecQ (ofV6 c2)])) :
    z = ofV6 c1 ∨ z = -ofV6 c1 ∨ z = ofV6 c2 ∨ z = -ofV6 c2 := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hz_span
  obtain ⟨c, hceq⟩ := hz_span
  have hzi : ∀ i : Fin 6, (z i : ℚ) = c 0 * (ofV6 c1 i : ℚ) + c 1 * (ofV6 c2 i : ℚ) := fun i => by
    have hi := congrFun hceq i
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, vecQ] at hi
    exact hi.symm
  have hzb := mem_ternaryBox.mp hz_box
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hc0 : c 0 = (z 0 : ℚ) := by have := hzi 0; simp [ofV6, hA1, hA2] at this; linarith
    have hc1 : c 1 = (z 3 : ℚ) := by have := hzi 3; simp [ofV6, hA1, hA2] at this; linarith
    have hvals : z 1 = z 0 ∧ z 2 = z 0 ∧ z 4 = z 3 ∧ z 5 = z 3 := by
      have e1 := hzi 1; have e2 := hzi 2; have e4 := hzi 4; have e5 := hzi 5
      simp [ofV6, hA1, hA2, hc0, hc1] at e1 e2 e4 e5
      exact ⟨by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e4, by exact_mod_cast e5⟩
    unfold l1Weight at hz3; rw [Fin.sum_univ_six, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2] at hz3
    rcases hzb 0 with h0 | h0 | h0 <;> rcases hzb 3 with h3 | h3 | h3 <;>
      norm_num [h0, h3] at hz3
    · right; left; funext i; fin_cases i <;> simp [ofV6, hA1, hvals, h0, h3]
    · right; right; right; funext i; fin_cases i <;> simp [ofV6, hA2, hvals, h0, h3]
    · right; right; left; funext i; fin_cases i <;> simp [ofV6, hA2, hvals, h0, h3]
    · left; funext i; fin_cases i <;> simp [ofV6, hA1, hvals, h0, h3]
  · have hc0 : c 0 = (z 0 : ℚ) := by have := hzi 0; simp [ofV6, hB1, hB2] at this; linarith
    have hc1 : c 1 = (z 3 : ℚ) := by have := hzi 3; simp [ofV6, hB1, hB2] at this; linarith
    have hvals : z 1 = z 0 ∧ z 2 = z 0 + z 3 ∧ z 4 = z 3 ∧ z 5 = 0 := by
      have e1 := hzi 1; have e2 := hzi 2; have e4 := hzi 4; have e5 := hzi 5
      simp [ofV6, hB1, hB2, hc0, hc1] at e1 e2 e4 e5
      exact ⟨by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e4, by exact_mod_cast e5⟩
    unfold l1Weight at hz3; rw [Fin.sum_univ_six, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2] at hz3
    rcases hzb 0 with h0 | h0 | h0 <;> rcases hzb 3 with h3 | h3 | h3 <;>
      norm_num [h0, h3] at hz3
    · right; left; funext i; fin_cases i <;> simp [ofV6, hB1, hvals, h0, h3]
    · right; right; right; funext i; fin_cases i <;> simp [ofV6, hB2, hvals, h0, h3]
    · right; right; left; funext i; fin_cases i <;> simp [ofV6, hB2, hvals, h0, h3]
    · left; funext i; fin_cases i <;> simp [ofV6, hB1, hvals, h0, h3]
  · have hc0 : c 0 = (z 2 : ℚ) := by have := hzi 2; simp [ofV6, hC1, hC2] at this; linarith
    have hc1 : c 1 = (z 3 : ℚ) := by have := hzi 3; simp [ofV6, hC1, hC2] at this; linarith
    have hvals : z 0 = z 2 + z 3 ∧ z 1 = z 2 - z 3 ∧ z 4 = 0 ∧ z 5 = 0 := by
      have e0 := hzi 0; have e1 := hzi 1; have e4 := hzi 4; have e5 := hzi 5
      simp [ofV6, hC1, hC2, hc0, hc1] at e0 e1 e4 e5
      exact ⟨by exact_mod_cast e0, by exact_mod_cast e1, by exact_mod_cast e4, by exact_mod_cast e5⟩
    unfold l1Weight at hz3; rw [Fin.sum_univ_six, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2] at hz3
    rcases hzb 2 with h2 | h2 | h2 <;> rcases hzb 3 with h3 | h3 | h3 <;>
      norm_num [h2, h3] at hz3
    · right; left; funext i; fin_cases i <;> simp [ofV6, hC1, hvals, h2, h3]
    · right; right; right; funext i; fin_cases i <;> simp [ofV6, hC2, hvals, h2, h3]
    · right; right; left; funext i; fin_cases i <;> simp [ofV6, hC2, hvals, h2, h3]
    · left; funext i; fin_cases i <;> simp [ofV6, hC1, hvals, h2, h3]

/-- Soundness of `checkCenter15`: extracts a concrete center point `θ' ∈ ker H_ℝ` on `Fin 6`
and rational `h_extra > 0` satisfying `weighted_flag_bound_of_dual_sublattice_center` with `D_eff ≤ 132`. -/
private theorem checkCenter15_sound {x y : V6} {g : ℤ}
    (hchk : checkCenter15 x y g = true) :
    ∃ (θ' : Fin 6 → ℝ) (h_extra : ℚ),
      0 < h_extra ∧
      (1 : ℝ) / 16 + (h_extra : ℝ) ≤ 1 / 2 ∧
      flagB 15 10 ≤ 4 * h_extra ^ 2 ∧
      (g : ℚ) / 132 ≤ (4 * h_extra ^ 2 - flagB 15 9) / flagC 15 9 ∧
      (∀ h : V6, dot6 h x = 0 → dot6 h y = 0 → ∑ i : Fin 6, (ofV6 h i : ℝ) * θ' i = 0) ∧
      (∀ i : Fin 6, (1 : ℝ) / 16 + (h_extra : ℝ) ≤ distToInt (θ' i)) := by
  unfold checkCenter15 at hchk
  rw [List.any_eq_true] at hchk
  obtain ⟨⟨a, b, D⟩, hmem, hcond⟩ := hchk
  have hD_pos : 0 < D := by
    have h := List.all_eq_true.mp centerTriples15_pos (a, b, D) hmem
    simpa using h
  set px := primV6 x
  set py := primV6 y
  let m0 := distMod (a*px.1 + b*py.1) D
  let m1 := distMod (a*px.2.1 + b*py.2.1) D
  let m2 := distMod (a*px.2.2.1 + b*py.2.2.1) D
  let m3 := distMod (a*px.2.2.2.1 + b*py.2.2.2.1) D
  let m4 := distMod (a*px.2.2.2.2.1 + b*py.2.2.2.2.1) D
  let m5 := distMod (a*px.2.2.2.2.2 + b*py.2.2.2.2.2) D
  set m := min m0 (min m1 (min m2 (min m3 (min m4 m5))))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hhe16, h6m⟩, hgam⟩
  let θ' : Fin 6 → ℝ := fun i => (((a * ofV6 px i + b * ofV6 py i : ℤ) : ℝ)) / (D : ℝ)
  let h_extra : ℚ := (m : ℚ) / (D : ℚ) - (1 : ℚ) / 16
  have hDQ_pos : (0 : ℚ) < (D : ℚ) := Int.cast_pos.mpr hD_pos
  have hDQ_ne : (D : ℚ) ≠ 0 := ne_of_gt hDQ_pos
  have hDR_pos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD_pos
  have hm_le_half : 2 * m ≤ D := by
    have hm0 : m ≤ m0 := min_le_left _ _
    have hm0_h : 2 * m0 ≤ D := distMod_le_half (a * px.1 + b * py.1) D hD_pos
    omega
  refine ⟨θ', h_extra, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `0 < h_extra`
    dsimp only [h_extra]; rw [sub_pos, div_lt_div_iff₀ (by norm_num) hDQ_pos]
    have : (D : ℚ) < 16 * (m : ℚ) := by exact_mod_cast (show D < 16 * m by omega)
    linarith
  · -- `1/16 + h_extra ≤ 1/2`
    have heq : (1 : ℝ) / 16 + (h_extra : ℝ) = (m : ℝ) / (D : ℝ) := by dsimp [h_extra]; push_cast; ring
    rw [heq, div_le_div_iff₀ hDR_pos (by norm_num)]
    have : 2 * (m : ℝ) ≤ (D : ℝ) := by exact_mod_cast hm_le_half
    linarith
  · -- `flagB 15 10 ≤ 4 * h_extra ^ 2`
    have hfb : flagB 15 10 = 25 / 576 := by norm_num [flagB]
    rw [hfb]
    have hge : (5 : ℚ) / 48 ≤ h_extra := by
      dsimp only [h_extra]
      have h1 : (1 : ℚ) / 6 ≤ (m : ℚ) / (D : ℚ) := by
        rw [div_le_div_iff₀ (by norm_num) hDQ_pos]
        have : (D : ℚ) ≤ 6 * (m : ℚ) := by exact_mod_cast h6m
        linarith
      linarith
    nlinarith
  · -- `g / 132 ≤ (4 * h_extra ^ 2 - flagB 15 9) / flagC 15 9`
    have hfb9 : flagB 15 9 = 81 / 3136 := by norm_num [flagB]
    have hfc9 : flagC 15 9 = 31 / 1764 := by norm_num [flagC, flagB]
    rw [hfb9, hfc9]
    have he16_eq : h_extra = ((16 * m - D : ℤ) : ℚ) / (16 * (D : ℚ)) := by
      dsimp only [h_extra]; push_cast; field_simp [hDQ_ne]
    rw [he16_eq]
    have hgamQ : (g : ℚ) * 496 * (D : ℚ) ^ 2 ≤
        33 * (1764 * ((16 * m - D : ℤ) : ℚ) ^ 2 - 2916 * (D : ℚ) ^ 2) := by
      have h' : (g * 496 * D * D : ℤ) ≤ 33 * (1764 * (16 * m - D) * (16 * m - D) - 2916 * D * D) := by linarith
      have h'' : ((g * 496 * D * D : ℤ) : ℚ) ≤ ((33 * (1764 * (16 * m - D) * (16 * m - D) - 2916 * D * D) : ℤ) : ℚ) := by
        exact_mod_cast h'
      push_cast at h'' ⊢; nlinarith
    have hD2_pos : (0 : ℚ) < (D : ℚ) ^ 2 := sq_pos_of_pos hDQ_pos
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have hclean : (4 * (((16 * m - D : ℤ) : ℚ) / (16 * (D : ℚ))) ^ 2 - 81 / 3136) * 132 * (D : ℚ) ^ 2 =
        (33 * (1764 * ((16 * m - D : ℤ) : ℚ) ^ 2 - 2916 * (D : ℚ) ^ 2)) / 28224 := by
      field_simp [hDQ_ne]; ring
    have hclean2 : (g : ℚ) * (31 / 1764) * (D : ℚ) ^ 2 = ((g : ℚ) * 496 * (D : ℚ) ^ 2) / 28224 := by ring
    nlinarith
  · -- Orthogonality `∑ h_i θ'_i = 0`!
    intro h hdx hdy
    have hpx := dot6_primV6_eq_zero hdx
    have hpy := dot6_primV6_eq_zero hdy
    rw [dot6_eq_sum] at hpx hpy
    have hpxR : ∑ i : Fin 6, (ofV6 h i : ℝ) * (ofV6 px i : ℝ) = 0 := by
      have : ((∑ i : Fin 6, ofV6 h i * ofV6 px i : ℤ) : ℝ) = 0 := by exact_mod_cast hpx
      simpa using this
    have hpyR : ∑ i : Fin 6, (ofV6 h i : ℝ) * (ofV6 py i : ℝ) = 0 := by
      have : ((∑ i : Fin 6, ofV6 h i * ofV6 py i : ℤ) : ℝ) = 0 := by exact_mod_cast hpy
      simpa using this
    dsimp only [θ']
    calc ∑ i : Fin 6, (ofV6 h i : ℝ) * (((a * ofV6 px i + b * ofV6 py i : ℤ) : ℝ) / (D : ℝ))
        = ((a : ℝ) * ∑ i : Fin 6, (ofV6 h i : ℝ) * (ofV6 px i : ℝ) +
           (b : ℝ) * ∑ i : Fin 6, (ofV6 h i : ℝ) * (ofV6 py i : ℝ)) / (D : ℝ) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      _ = 0 := by rw [hpxR, hpyR]; ring
  · -- Coordinate clearance `distToInt (θ' i) ≥ m / D`!
    intro i
    have heq : (1 : ℝ) / 16 + (h_extra : ℝ) = (m : ℝ) / (D : ℝ) := by dsimp [h_extra]; push_cast; ring
    rw [heq]
    refine le_trans ?_ (distMod_sound (a * ofV6 px i + b * ofV6 py i) D hD_pos)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hDR_pos)
    have hle : m ≤ distMod (a * ofV6 px i + b * ofV6 py i) D := by
      fin_cases i
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    exact_mod_cast hle

/-- Helper: signed permutation + row-sign/swap invariance on `Fin 6` for a `(4, 6)` greedy odd basis! -/
private theorem rank4_supp6_quad_classify {vS : Fin 6 → ℕ}
    (hvS_pos : ∀ j, 0 < vS j) (hvS_inj : Function.Injective vS)
    {hS : Fin 4 → Fin 6 → ℤ}
    (hhS_O : ∀ k : Fin 4, hS k ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)))
    (hhS_li : LinearIndependent ℚ (fun k => vecQ (hS k)))
    (hhS_span : ∀ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (hS k)))
    (hhS_greedy : ∀ (j : Fin 4) (x : Fin 6 → ℤ),
      x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (hS ⟨k.1, by omega⟩)) →
      l1Weight (hS j) ≤ l1Weight x)
    (hw0 : l1Weight (hS 0) = 3) (hw1 : l1Weight (hS 1) = 3)
    (hw2 : l1Weight (hS 2) = 5 ∨ l1Weight (hS 2) = 3) (hw3 : l1Weight (hS 3) = 5)
    {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hriesz : δ <
      (∑ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
      (∑ x ∈ (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (δ + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x)) :
    let D := ((Matrix.of fun k j => (hS k j : ℝ)) * (Matrix.of fun k j => (hS k j : ℝ))ᵀ).det
    ((8956 : ℝ) / 1000 ≤ δ → D ≤ 81) ∧
    (l1Weight (hS 2) = 5 → (6308 : ℝ) / 1000 ≤ δ → D ≤ 133) ∧
    (l1Weight (hS 2) = 5 → (5137 : ℝ) / 1000 ≤ δ →
      D ≤ 132 ∨
      ∃ (θS : Fin 6 → ℝ) (h_extra : ℚ),
        0 < h_extra ∧
        (1 : ℝ) / 16 + (h_extra : ℝ) ≤ 1 / 2 ∧
        flagB 15 10 ≤ 4 * h_extra ^ 2 ∧
        D / 132 ≤ (((4 * h_extra ^ 2 - flagB 15 9) / flagC 15 9 : ℚ) : ℝ) ∧
        (∀ k : Fin 4, ∑ j : Fin 6, (hS k j : ℝ) * θS j = 0) ∧
        (∀ j : Fin 6, (1 : ℝ) / 16 + (h_extra : ℝ) ≤ distToInt (θS j))) := by
  generalize hO_def : (ternaryRels vS).filter (fun z => Odd (l1Weight z)) = OvS at hhS_O hhS_span hhS_greedy hriesz
  generalize hE_def : (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) = EvS at hriesz
  classical
  intro D
  have hmemO : ∀ z, z ∈ OvS ↔ z ∈ ternaryRels vS ∧ Odd (l1Weight z) := fun z => by rw [← hO_def, Finset.mem_filter]
  have hmemE : ∀ z, z ∈ EvS ↔ z ∈ ternaryRels vS ∧ z ≠ 0 ∧ Even (l1Weight z) := fun z => by rw [← hE_def, Finset.mem_filter]
  have hhS_rels : ∀ k : Fin 4, hS k ∈ ternaryRels vS := fun k => ((hmemO _).mp (hhS_O k)).1
  have hli01 : ∀ c : ℚ, (∀ i : Fin 6, (hS 1 i : ℚ) = c * (hS 0 i : ℚ)) → False := fun c hc => by
    have hdep := Fintype.linearIndependent_iff.mp hhS_li ![c, -1, 0, 0] (by
      funext i; simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, vecQ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, Pi.zero_apply]
      linarith [hc i]) 1
    norm_num at hdep
  -- Step 1: Canonicalize `(hS 0, hS 1)` into `(c1, c2) ∈ {A, B, C}`!
  obtain ⟨σ1, sgn1, s1, c1, c2, hsgn1, hs1, hcase, h1_eq, h2_eq⟩ :=
    exists_canonical_wt3_pair6 hvS_pos hvS_inj (hhS_rels 0) (hhS_rels 1) hw0 hw1 hli01
  -- Step 2: Apply `symCover_{A,B,C}` to canonicalize `hS 2`!
  let u2 : Fin 6 → ℤ := fun i => sgn1 i * hS 2 (σ1 i)
  let u3 : Fin 6 → ℤ := fun i => sgn1 i * hS 3 (σ1 i)
  have hu_box : ∀ (k : Fin 4), (fun i => sgn1 i * hS k (σ1 i)) ∈ ternaryBox 6 := fun k =>
    mem_ternaryBox.mpr fun i => by
      rcases hsgn1 i with s | s <;> rcases (mem_ternaryRels.mp (hhS_rels k)).1 (σ1 i) with a | a | a <;> simp [s, a]
  have hu_wt : ∀ (k : Fin 4), l1Weight (fun i => sgn1 i * hS k (σ1 i)) = l1Weight (hS k) := fun k => by
    unfold l1Weight
    calc ∑ i : Fin 6, (sgn1 i * hS k (σ1 i)).natAbs
        = ∑ i : Fin 6, (hS k (σ1 i)).natAbs := Finset.sum_congr rfl fun i _ => by
            rcases hsgn1 i with s | s <;> simp [s]
      _ = ∑ j : Fin 6, (hS k j).natAbs := Equiv.sum_comp σ1 (fun j => (hS k j).natAbs)
  have hu2_ne_c12 : normLine6 (toV6 u2) ≠ c1 ∧ normLine6 (toV6 u2) ≠ c2 := by
    have hnot : ∀ (c : V6) (hc : c = c1 ∨ c = c2), normLine6 (toV6 u2) ≠ c := fun c hc heq => by
      have hu2_or : ofV6 c = u2 ∨ ofV6 c = -u2 := by
        rcases normLine6_eq_or_neg (toV6 u2) with h | h
        · left; rw [← heq, h, ofV6_toV6]
        · right; rw [← heq, h, ofV6_negV6, ofV6_toV6]
      rcases hc with rfl | rfl
      · rcases hu2_or with h | h
        · have he : hS 2 = hS 0 := by
            funext j; have hi := congrFun (h1_eq.trans h) (σ1.symm j)
            dsimp [u2] at hi; simp only [Equiv.apply_symm_apply] at hi
            rcases hsgn1 (σ1.symm j) with s | s <;> simp [s] at hi <;> omega
          have hdep := Fintype.linearIndependent_iff.mp hhS_li ![1, 0, -1, 0] (by
            funext i; simp [Fin.sum_univ_four, vecQ, he]) 0
          norm_num at hdep
        · have he : hS 2 = -hS 0 := by
            funext j; have hi := congrFun (h1_eq.trans h) (σ1.symm j)
            dsimp [u2] at hi; simp only [Equiv.apply_symm_apply] at hi
            rcases hsgn1 (σ1.symm j) with s | s <;> simp [s] at hi ⊢ <;> omega
          have hdep := Fintype.linearIndependent_iff.mp hhS_li ![1, 0, 1, 0] (by
            funext i; simp [Fin.sum_univ_four, vecQ, he]) 0
          norm_num at hdep
      · rcases hu2_or with h | h
        · have he : hS 2 = s1 • hS 1 := by
            funext j; have hi := congrFun (h2_eq.trans h) (σ1.symm j)
            dsimp [u2] at hi; simp only [Equiv.apply_symm_apply] at hi
            change hS 2 j = s1 * hS 1 j
            rcases hsgn1 (σ1.symm j) with s | s <;> simp [s] at hi <;> omega
          have hdep := Fintype.linearIndependent_iff.mp hhS_li ![0, (s1 : ℚ), -1, 0] (by
            funext i; simp [Fin.sum_univ_four, vecQ, he]) 2
          norm_num at hdep
        · have he : hS 2 = (-s1) • hS 1 := by
            funext j; have hi := congrFun (h2_eq.trans h) (σ1.symm j)
            dsimp [u2] at hi; simp only [Equiv.apply_symm_apply] at hi
            change hS 2 j = (-s1) * hS 1 j
            rcases hs1 with hs | hs <;> rcases hsgn1 (σ1.symm j) with s | s <;> simp [hs, s] at hi ⊢ <;> omega
          have hdep := Fintype.linearIndependent_iff.mp hhS_li ![0, (-s1 : ℚ), -1, 0] (by
            funext i; simp [Fin.sum_univ_four, vecQ, he]) 2
          norm_num at hdep
    exact ⟨hnot c1 (Or.inl rfl), hnot c2 (Or.inr rfl)⟩
  -- Extract symmetry `(p, e)` and certificate `hcert` for `(c1, c2, h3_can, h4_can)`!
  have hsym_and_cert : ∃ (σ2 : Equiv.Perm (Fin 6)) (sgn2 : Fin 6 → ℤ) (h3c h4c : V6),
      (∀ i : Fin 6, sgn2 i = 1 ∨ sgn2 i = -1) ∧
      ((normLine6 (toV6 (fun i => sgn2 i * ofV6 c1 (σ2 i))) = c1 ∧
        normLine6 (toV6 (fun i => sgn2 i * ofV6 c2 (σ2 i))) = c2) ∨
       (normLine6 (toV6 (fun i => sgn2 i * ofV6 c1 (σ2 i))) = c2 ∧
        normLine6 (toV6 (fun i => sgn2 i * ofV6 c2 (σ2 i))) = c1)) ∧
      h3c = normLine6 (toV6 (fun i => sgn2 i * u2 (σ2 i))) ∧
      h4c = normLine6 (toV6 (fun i => sgn2 i * u3 (σ2 i))) ∧
      (l1Weight (hS 2) = 5 → checkQuad3355 c1 c2 h3c h4c = true) ∧
      (l1Weight (hS 2) = 3 → checkQuad3335_19 c1 c2 h3c h4c = true) := by
    -- Helper factoring the 3 cases `(A, B, C)` identically!
    have hcommon : ∀ (cw5 cw3 : V6 → Bool) (syms : List (Perm6 × Sign6)),
        checkSymCover c1 c2 cw5 cw3 syms = true →
        (allW5.filter cw5).all (check3355_h3 c1 c2) = true →
        (allW3.filter fun h => h != c1 && h != c2 && cw3 h).all (check3335_h3 c1 c2) = true →
        ∃ (σ2 : Equiv.Perm (Fin 6)) (sgn2 : Fin 6 → ℤ) (h3c h4c : V6),
          (∀ i : Fin 6, sgn2 i = 1 ∨ sgn2 i = -1) ∧
          ((normLine6 (toV6 (fun i => sgn2 i * ofV6 c1 (σ2 i))) = c1 ∧
            normLine6 (toV6 (fun i => sgn2 i * ofV6 c2 (σ2 i))) = c2) ∨
           (normLine6 (toV6 (fun i => sgn2 i * ofV6 c1 (σ2 i))) = c2 ∧
            normLine6 (toV6 (fun i => sgn2 i * ofV6 c2 (σ2 i))) = c1)) ∧
          h3c = normLine6 (toV6 (fun i => sgn2 i * u2 (σ2 i))) ∧
          h4c = normLine6 (toV6 (fun i => sgn2 i * u3 (σ2 i))) ∧
          (l1Weight (hS 2) = 5 → checkQuad3355 c1 c2 h3c h4c = true) ∧
          (l1Weight (hS 2) = 3 → checkQuad3335_19 c1 c2 h3c h4c = true) := by
      intro cw5 cw3 syms hcov h3355 h3335
      unfold checkSymCover at hcov
      simp only [Bool.and_eq_true] at hcov
      obtain ⟨⟨hvalid_all, hcov5⟩, hcov3⟩ := hcov
      let n2 := normLine6 (toV6 u2)
      have hn2_eq : ∀ (σ2 : Equiv.Perm (Fin 6)) (sgn2 : Fin 6 → ℤ),
          (∀ i, sgn2 i = 1 ∨ sgn2 i = -1) →
          normLine6 (toV6 (fun i => sgn2 i * ofV6 n2 (σ2 i))) =
          normLine6 (toV6 (fun i => sgn2 i * u2 (σ2 i))) := fun σ2 sgn2 hs2 => by
        rcases normLine6_eq_or_neg (toV6 u2) with h | h
        · dsimp [n2]; rw [h, ofV6_toV6]
        · dsimp [n2]; rw [h, ofV6_negV6, ofV6_toV6]
          let w : Fin 6 → ℤ := fun i => sgn2 i * u2 (σ2 i)
          have hw_eq : (fun i => sgn2 i * (-u2) (σ2 i)) = -w := by funext i; simp [w]
          rw [hw_eq]
          have hw_box : ∀ i : Fin 6, w i = -1 ∨ w i = 0 ∨ w i = 1 := fun i => by
            rcases hs2 i with s | s <;> rcases mem_ternaryBox.mp (hu_box 2) (σ2 i) with a | a | a <;>
              simp [w, u2, s, a]
          exact normLine6_neg_of_box hw_box
      rcases hw2 with hw2_5 | hw2_3
      · have hn2_mem : n2 ∈ allW5 := mem_allW5_of_wt5 (hu_box 2) (by rw [hu_wt 2, hw2_5])
        have hany := List.all_eq_true.mp hcov5 n2 hn2_mem
        obtain ⟨⟨p, e⟩, hpe_mem, hcw5⟩ := List.any_eq_true.mp hany
        have hpe_val := List.all_eq_true.mp hvalid_all (p, e) hpe_mem
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpe_val
        obtain ⟨σ2, sgn2, hsgn2, hap_eq⟩ := isValidSP6_sound hpe_val.1
        have hap_v : ∀ v : V6, applySP6 p e v = toV6 (fun i => sgn2 i * ofV6 v (σ2 i)) := fun v => by
          rw [← toV6_ofV6 (applySP6 p e v)]; congr 1; funext i; exact hap_eq v i
        let h3c := normLine6 (toV6 (fun i => sgn2 i * u2 (σ2 i)))
        let h4c := normLine6 (toV6 (fun i => sgn2 i * u3 (σ2 i)))
        have hh3c_eq : h3c = normLine6 (applySP6 p e n2) := by
          rw [hap_v n2]; exact (hn2_eq σ2 sgn2 hsgn2).symm
        have hh3c_mem : h3c ∈ allW5.filter cw5 := by
          refine List.mem_filter.mpr ⟨?_, by rw [hh3c_eq]; exact hcw5⟩
          refine mem_allW5_of_wt5 (mem_ternaryBox.mpr fun i => ?_) ?_
          · rcases hsgn2 i with s | s <;> rcases mem_ternaryBox.mp (hu_box 2) (σ2 i) with a | a | a <;>
              simp [u2, s, a]
          · unfold l1Weight
            calc ∑ i : Fin 6, (sgn2 i * u2 (σ2 i)).natAbs
                = ∑ i : Fin 6, (u2 (σ2 i)).natAbs := Finset.sum_congr rfl fun i _ => by rcases hsgn2 i with s | s <;> simp [s]
              _ = l1Weight u2 := Equiv.sum_comp σ2 (fun j => (u2 j).natAbs)
              _ = 5 := by rw [hu_wt 2, hw2_5]
        have hh4c_mem : h4c ∈ allW5 := by
          refine mem_allW5_of_wt5 (mem_ternaryBox.mpr fun i => ?_) ?_
          · rcases hsgn2 i with s | s <;> rcases mem_ternaryBox.mp (hu_box 3) (σ2 i) with a | a | a <;>
              simp [u3, s, a]
          · unfold l1Weight
            calc ∑ i : Fin 6, (sgn2 i * u3 (σ2 i)).natAbs
                = ∑ i : Fin 6, (u3 (σ2 i)).natAbs := Finset.sum_congr rfl fun i _ => by rcases hsgn2 i with s | s <;> simp [s]
              _ = l1Weight u3 := Equiv.sum_comp σ2 (fun j => (u3 j).natAbs)
              _ = 5 := by rw [hu_wt 3, hw3]
        refine ⟨σ2, sgn2, h3c, h4c, hsgn2, ?_, rfl, rfl, ?_, fun h3 => by omega⟩
        · simpa only [← hap_v] using hpe_val.2
        · intro _
          exact List.all_eq_true.mp (List.all_eq_true.mp h3355 h3c hh3c_mem) h4c hh4c_mem
      · have hn2_mem : n2 ∈ allW3.filter (fun h => h != c1 && h != c2) := by
          refine List.mem_filter.mpr ⟨mem_allW3_of_wt3 (hu_box 2) (by rw [hu_wt 2, hw2_3]), ?_⟩
          dsimp only [n2]; simp [hu2_ne_c12.1, hu2_ne_c12.2]
        have hany := List.all_eq_true.mp hcov3 n2 hn2_mem
        obtain ⟨⟨p, e⟩, hpe_mem, hcw3⟩ := List.any_eq_true.mp hany
        have hpe_val := List.all_eq_true.mp hvalid_all (p, e) hpe_mem
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpe_val
        obtain ⟨σ2, sgn2, hsgn2, hap_eq⟩ := isValidSP6_sound hpe_val.1
        have hap_v : ∀ v : V6, applySP6 p e v = toV6 (fun i => sgn2 i * ofV6 v (σ2 i)) := fun v => by
          rw [← toV6_ofV6 (applySP6 p e v)]; congr 1; funext i; exact hap_eq v i
        let h3c := normLine6 (toV6 (fun i => sgn2 i * u2 (σ2 i)))
        let h4c := normLine6 (toV6 (fun i => sgn2 i * u3 (σ2 i)))
        have hh3c_eq : h3c = normLine6 (applySP6 p e n2) := by
          rw [hap_v n2]; exact (hn2_eq σ2 sgn2 hsgn2).symm
        have hh3c_mem : h3c ∈ allW3.filter (fun h => h != c1 && h != c2 && cw3 h) := by
          refine List.mem_filter.mpr ⟨?_, by rw [hh3c_eq]; exact hcw3⟩
          refine mem_allW3_of_wt3 (mem_ternaryBox.mpr fun i => ?_) ?_
          · rcases hsgn2 i with s | s <;> rcases mem_ternaryBox.mp (hu_box 2) (σ2 i) with a | a | a <;>
              simp [u2, s, a]
          · unfold l1Weight
            calc ∑ i : Fin 6, (sgn2 i * u2 (σ2 i)).natAbs
                = ∑ i : Fin 6, (u2 (σ2 i)).natAbs := Finset.sum_congr rfl fun i _ => by rcases hsgn2 i with s | s <;> simp [s]
              _ = l1Weight u2 := Equiv.sum_comp σ2 (fun j => (u2 j).natAbs)
              _ = 3 := by rw [hu_wt 2, hw2_3]
        have hh4c_mem : h4c ∈ allW5 := by
          refine mem_allW5_of_wt5 (mem_ternaryBox.mpr fun i => ?_) ?_
          · rcases hsgn2 i with s | s <;> rcases mem_ternaryBox.mp (hu_box 3) (σ2 i) with a | a | a <;>
              simp [u3, s, a]
          · unfold l1Weight
            calc ∑ i : Fin 6, (sgn2 i * u3 (σ2 i)).natAbs
                = ∑ i : Fin 6, (u3 (σ2 i)).natAbs := Finset.sum_congr rfl fun i _ => by rcases hsgn2 i with s | s <;> simp [s]
              _ = l1Weight u3 := Equiv.sum_comp σ2 (fun j => (u3 j).natAbs)
              _ = 5 := by rw [hu_wt 3, hw3]
        refine ⟨σ2, sgn2, h3c, h4c, hsgn2, ?_, rfl, rfl, fun h5 => by omega, ?_⟩
        · simpa only [← hap_v] using hpe_val.2
        · intro _
          exact List.all_eq_true.mp (List.all_eq_true.mp h3335 h3c hh3c_mem) h4c hh4c_mem
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcommon canonW5_A canonW3_A symListA symCover_A cert_3355_A cert_3335_A
    · exact hcommon canonW5_B canonW3_B symListB symCover_B cert_3355_B cert_3335_B
    · exact hcommon canonW5_C canonW3_C symListC symCover_C cert_3355_C cert_3335_C
  obtain ⟨σ2, sgn2, h3c, h4c, hsgn2, h12_perm, hh3c_def, hh4c_def, hcert5, hcert3⟩ := hsym_and_cert
  -- Compose `(σ1, sgn1)` and `(σ2, sgn2)` into a single signed permutation `(σ, sgn)`!
  let σ : Equiv.Perm (Fin 6) := σ2.trans σ1
  let sgn : Fin 6 → ℤ := fun i => sgn2 i * sgn1 (σ2 i)
  have hsgn : ∀ i : Fin 6, sgn i = 1 ∨ sgn i = -1 := fun i => by
    rcases hsgn2 i with a | a <;> rcases hsgn1 (σ2 i) with b | b <;> simp [sgn, a, b]
  have hsgn_sq : ∀ i : Fin 6, sgn i * sgn i = 1 := fun i => by rcases hsgn i with s | s <;> simp [s]
  -- Define the transformed speed vector `w : Fin 6 → ℤ` and basis `H : Fin 4 → Fin 6 → ℤ`!
  let w : Fin 6 → ℤ := fun i => sgn i * (vS (σ i) : ℤ)
  let H : Fin 4 → Fin 6 → ℤ := fun k => ofV6 (![c1, c2, h3c, h4c] k)
  let Tsp : (Fin 6 → ℤ) → (Fin 6 → ℤ) := fun z i => sgn i * z (σ i)
  -- Express `H 0..3` in terms of `Tsp (hS 0..3)` (up to signs and optional swap of rows 0, 1)!
  have hTsp_h0 : (fun i => sgn2 i * ofV6 c1 (σ2 i)) = Tsp (hS 0) := by
    funext i; dsimp [Tsp, sgn, σ]; rw [← h1_eq]; ring
  have hTsp_h1 : (fun i => sgn2 i * ofV6 c2 (σ2 i)) = s1 • Tsp (hS 1) := by
    funext i; dsimp [Tsp, sgn, σ]; rw [← h2_eq]; ring
  have hTsp_h2 : (fun i => sgn2 i * u2 (σ2 i)) = Tsp (hS 2) := by
    funext i; dsimp [Tsp, sgn, σ, u2]; ring
  have hTsp_h3 : (fun i => sgn2 i * u3 (σ2 i)) = Tsp (hS 3) := by
    funext i; dsimp [Tsp, sgn, σ, u3]; ring
  -- Signs `ε0, ε1, ε2, ε3 ∈ {±1}` and swap `π : Equiv.Perm (Fin 4)` (fixing 2, 3) with `H k = ε k • Tsp (hS (π k))`!
  have hH_rel : ∃ (π : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤ),
      (π 2 = 2 ∧ π 3 = 3) ∧
      (∀ k : Fin 4, ε k = 1 ∨ ε k = -1) ∧
      (∀ k : Fin 4, H k = fun i => ε k * Tsp (hS (π k)) i) := by
    have hnorm_sign : ∀ f : Fin 6 → ℤ, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ofV6 (normLine6 (toV6 f)) = fun i => e * f i := by
      intro f
      rcases normLine6_eq_or_neg (toV6 f) with h | h
      · exact ⟨1, Or.inl rfl, by rw [h, ofV6_toV6]; funext i; ring⟩
      · exact ⟨-1, Or.inr rfl, by rw [h, ofV6_negV6, ofV6_toV6]; funext i; simp⟩
    obtain ⟨e0, he0, h0_s⟩ := hnorm_sign (Tsp (hS 0))
    obtain ⟨e1, he1, h1_s⟩ := hnorm_sign (s1 • Tsp (hS 1))
    obtain ⟨e2, he2, h2_s⟩ := hnorm_sign (Tsp (hS 2))
    obtain ⟨e3, he3, h3_s⟩ := hnorm_sign (Tsp (hS 3))
    rw [hTsp_h0, hTsp_h1] at h12_perm
    rw [hTsp_h2] at hh3c_def; rw [hTsp_h3] at hh4c_def
    have he1s1 : e1 * s1 = 1 ∨ e1 * s1 = -1 := by
      rcases he1 with a | a <;> rcases hs1 with b | b <;> simp [a, b]
    rcases h12_perm with ⟨hc1_eq, hc2_eq⟩ | ⟨hc1_eq, hc2_eq⟩
    · refine ⟨Equiv.refl (Fin 4), ![e0, e1 * s1, e2, e3], ⟨rfl, rfl⟩,
        fun k => by fin_cases k <;> assumption, fun k => ?_⟩
      fin_cases k
      · dsimp [H]; rw [← hc1_eq, h0_s]
      · dsimp [H]; rw [← hc2_eq, h1_s]; funext i; simp [mul_assoc]
      · dsimp [H]; rw [hh3c_def, h2_s]
      · dsimp [H]; rw [hh4c_def, h3_s]
    · refine ⟨Equiv.swap (0 : Fin 4) 1, ![e1 * s1, e0, e2, e3], ⟨by decide, by decide⟩,
        fun k => by fin_cases k <;> assumption, fun k => ?_⟩
      fin_cases k
      · dsimp [H]; rw [← hc2_eq, h1_s]; funext i; simp [mul_assoc]
      · dsimp [H]; rw [← hc1_eq, h0_s]; rfl
      · dsimp [H]; rw [hh3c_def, h2_s]; rfl
      · dsimp [H]; rw [hh4c_def, h3_s]; rfl
  obtain ⟨π, ε, ⟨hπ2, hπ3⟩, hε, hH_eq⟩ := hH_rel
  -- Step 3: Determinant equality `D = (gramDet4 c1 c2 h3c h4c : ℝ)`!
  have hD_eq : D = ((gramDet4 c1 c2 h3c h4c : ℤ) : ℝ) := by
    rw [gramDet4_eq_det]
    have hgm_H : gramMat (fun k : Fin 4 => vecR (H k)) =
        (Matrix.diagonal fun k : Fin 4 => (ε k : ℝ)) *
        (Matrix.reindex π.symm π.symm (gramMat (fun k : Fin 4 => vecR (hS k)))) *
        (Matrix.diagonal fun k : Fin 4 => (ε k : ℝ)) := by
      ext a b
      simp only [gramMat, dotVec, vecR, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm, hH_eq, Tsp]
      have hsum_d : ∑ x : Fin 4, (∑ y : Fin 4, (if a = y then (ε a : ℝ) else 0) *
            ∑ i : Fin 6, (hS (π y) i : ℝ) * (hS (π x) i : ℝ)) * (if x = b then (ε x : ℝ) else 0) =
          (ε a : ℝ) * (ε b : ℝ) * ∑ i : Fin 6, (hS (π a) i : ℝ) * (hS (π b) i : ℝ) := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          mul_ite, mul_zero, Finset.sum_ite_eq']
        ring
      rw [hsum_d]
      calc ∑ i : Fin 6, ((ε a * (sgn i * hS (π a) (σ i)) : ℤ) : ℝ) * ((ε b * (sgn i * hS (π b) (σ i)) : ℤ) : ℝ)
          = (ε a : ℝ) * (ε b : ℝ) * ∑ i : Fin 6, ((sgn i * sgn i : ℤ) : ℝ) * ((hS (π a) (σ i) : ℝ) * (hS (π b) (σ i) : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by push_cast; ring
        _ = (ε a : ℝ) * (ε b : ℝ) * ∑ i : Fin 6, (hS (π a) (σ i) : ℝ) * (hS (π b) (σ i) : ℝ) := by
              congr 1; refine Finset.sum_congr rfl fun i _ => by rw [hsgn_sq i]; simp
        _ = (ε a : ℝ) * (ε b : ℝ) * ∑ j : Fin 6, (hS (π a) j : ℝ) * (hS (π b) j : ℝ) := by
              congr 1; exact Equiv.sum_comp σ (fun j => (hS (π a) j : ℝ) * (hS (π b) j : ℝ))
    have hgm_D : D = (gramMat (fun k : Fin 4 => vecR (hS k))).det :=
      congrArg Matrix.det (by ext a b; simp [gramMat, dotVec, vecR, Matrix.mul_apply])
    have hdet_diag : (Matrix.diagonal fun k : Fin 4 => (ε k : ℝ)).det ^ 2 = 1 := by
      rw [Matrix.det_diagonal, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun k _ => by rcases hε k with e | e <;> simp [e]
    change D = (gramMat (fun k : Fin 4 => vecR (H k))).det
    rw [hgm_H, Matrix.det_mul, Matrix.det_mul, Matrix.det_reindex_self, hgm_D]
    have : (Matrix.diagonal fun k : Fin 4 => (ε k : ℝ)).det * (gramMat (fun k => vecR (hS k))).det *
        (Matrix.diagonal fun k : Fin 4 => (ε k : ℝ)).det =
        (Matrix.diagonal fun k : Fin 4 => (ε k : ℝ)).det ^ 2 * (gramMat (fun k => vecR (hS k))).det := by ring
    rw [this, hdet_diag, one_mul]
  -- Step 4: Properties of `w` and Riesz transfer via `Tsp`!
  have hH_orth_w : ∀ k : Fin 4, ∑ i : Fin 6, H k i * w i = 0 := fun k => by
    simp only [hH_eq, Tsp, w]
    calc ∑ i : Fin 6, ε k * (sgn i * hS (π k) (σ i)) * (sgn i * (vS (σ i) : ℤ))
        = ε k * ∑ i : Fin 6, (sgn i * sgn i) * (hS (π k) (σ i) * (vS (σ i) : ℤ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ε k * ∑ j : Fin 6, hS (π k) j * (vS j : ℤ) := by
            congr 1
            have : ∀ i : Fin 6, (sgn i * sgn i) * (hS (π k) (σ i) * (vS (σ i) : ℤ)) =
                hS (π k) (σ i) * (vS (σ i) : ℤ) := fun i => by rw [hsgn_sq i, one_mul]
            simp_rw [this]; exact Equiv.sum_comp σ (fun j => hS (π k) j * (vS j : ℤ))
      _ = 0 := by rw [(mem_ternaryRels.mp (hhS_rels (π k))).2, mul_zero]
  have hw_nz : ∀ i : Fin 6, w i ≠ 0 := fun i => by
    dsimp [w]; rcases hsgn i with s | s <;> have := hvS_pos (σ i) <;> simp [s] <;> omega
  have hw_abs : ∀ i j : Fin 6, i ≠ j → w i ≠ w j ∧ w i ≠ -w j := fun i j hij => by
    have hne : vS (σ i) ≠ vS (σ j) := fun h => hij (σ.injective (hvS_inj h))
    have hi := hvS_pos (σ i); have hj := hvS_pos (σ j)
    dsimp [w]; rcases hsgn i with si | si <;> rcases hsgn j with sj | sj <;> simp [si, sj] <;> omega
  -- Helper: given `g > 81` and the nullspace certificate `(x, y, c0..q)` from `findNull2`,
  -- extract `distinctRows6 = true`, `n3 ≤ 2` (when `hw2 = 5`), and Riesz inequality `(32 : ℝ) * δ < nA * δ + nB`!
  have hnull_facts : ∀ (x y : V6) (k0 k1 k2 k3 p q : ℕ),
      81 < gramDet4 c1 c2 h3c h4c →
      findNull2 c1 c2 h3c h4c = some (x, y, k0, k1, k2, k3, p, q) →
      dot6 c1 x = 0 → dot6 c2 x = 0 → dot6 h3c x = 0 → dot6 h4c x = 0 →
      dot6 c1 y = 0 → dot6 c2 y = 0 → dot6 h3c y = 0 → dot6 h4c y = 0 →
      get6 x q = 0 → get6 y p = 0 → get6 x p ≠ 0 → get6 y q ≠ 0 →
      distinctRows6 x y = true ∧
      ((32 : ℝ) * δ < ((riesz6Fast x y k0 k1 k2 k3 p q).1 : ℝ) * δ + ((riesz6Fast x y k0 k1 k2 k3 p q).2.1 : ℝ)) ∧
      (l1Weight (hS 2) = 5 → (riesz6Fast x y k0 k1 k2 k3 p q).2.2 ≤ 2) := by
    intro x y k0 k1 k2 k3 p q hg81 hfind h0x h1x h2x h3x h0y h1y h2y h3y hxq hyp hxp hyq
    have hmem_col : (k0, k1, k2, k3, p, q) ∈ col4List := by
      unfold findNull2 at hfind
      obtain ⟨l1, t, l2, hl_eq, ht_eq, _⟩ := List.findSome?_eq_some_iff.mp hfind
      have ht_mem : t ∈ col4List := by rw [hl_eq]; simp
      rcases t with ⟨a0, a1, a2, a3, ap, aq⟩
      dsimp only at ht_eq
      by_cases hd : (colDet4 c1 c2 h3c h4c a0 a1 a2 a3 == 0) = true
      · simp only [hd, ↓reduceIte] at ht_eq; cases ht_eq
      · simp only [hd] at ht_eq
        rcases ht_eq with ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩; exact ht_mem
    have hcol := List.all_eq_true.mp col4List_valid (k0, k1, k2, k3, p, q) hmem_col
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcol
    rcases hcol with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hp⟩, hq⟩,
      _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hpq⟩
    obtain ⟨hker, hspan_xy⟩ := ker_H_eq_span_xy hp hq hpq (by omega) h0x h1x h2x h3x h0y h1y h2y h3y hxq hyp hxp hyq
    obtain ⟨α, β, hw_ab⟩ := hker w hH_orth_w
    have hdist : distinctRows6 x y = true := distinctRows6_of_valid_w hw_nz hw_abs α β hw_ab
    obtain ⟨hr_eq, hn3_eq⟩ := riesz6Fast_sound x y hmem_col hxq hyp hxp hyq δ
    generalize hSxy_def : (ternaryBox 6).filter (fun a => (∑ i : Fin 6, a i * ofV6 x i = 0) ∧ (∑ i : Fin 6, a i * ofV6 y i = 0)) = Sxy at hr_eq hn3_eq
    have hmemSxy : ∀ a, a ∈ Sxy ↔ a ∈ ternaryBox 6 ∧ (∑ i : Fin 6, a i * ofV6 x i = 0) ∧ (∑ i : Fin 6, a i * ofV6 y i = 0) :=
      fun a => by rw [← hSxy_def, Finset.mem_filter]
    -- `Tsp` maps `ternaryRels vS ∩ span_ℚ hS` bijectively onto `Sxy` preserving `l1Weight`!
    let Tinv : (Fin 6 → ℤ) → (Fin 6 → ℤ) := fun a j => sgn (σ.symm j) * a (σ.symm j)
    have hTsp_inv : ∀ a, Tsp (Tinv a) = a := fun a => by
      funext i; dsimp [Tsp, Tinv]; simp only [Equiv.symm_apply_apply]
      rcases hsgn i with s | s <;> simp [s]
    have hTinv_sp : ∀ z, Tinv (Tsp z) = z := fun z => by
      funext j; dsimp [Tsp, Tinv]; simp only [Equiv.apply_symm_apply]
      rcases hsgn (σ.symm j) with s | s <;> simp [s]
    have hTsp_wt : ∀ z, l1Weight (Tsp z) = l1Weight z := fun z => by
      unfold l1Weight
      calc ∑ i : Fin 6, (sgn i * z (σ i)).natAbs
          = ∑ i : Fin 6, (z (σ i)).natAbs := Finset.sum_congr rfl fun i _ => by rcases hsgn i with s | s <;> simp [s]
        _ = ∑ j : Fin 6, (z j).natAbs := Equiv.sum_comp σ (fun j => (z j).natAbs)
    have hTsp_box : ∀ z, z ∈ ternaryBox 6 ↔ Tsp z ∈ ternaryBox 6 := fun z => by
      constructor <;> intro hb
      · exact mem_ternaryBox.mpr fun i => by rcases hsgn i with s | s <;> rcases mem_ternaryBox.mp hb (σ i) with a | a | a <;> simp [Tsp, s, a]
      · refine mem_ternaryBox.mpr fun j => ?_
        have h := mem_ternaryBox.mp hb (σ.symm j)
        dsimp [Tsp] at h; simp only [Equiv.apply_symm_apply] at h
        rcases hsgn (σ.symm j) with s | s <;> rcases h with a | a | a <;> simp [s] at a <;> omega
    have hTsp_span : ∀ z : Fin 6 → ℤ,
        vecQ z ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (hS k)) ↔
        vecQ (Tsp z) ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (H k)) := fun z => by
      rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨fun k => c (π k) * (ε k : ℚ), ?_⟩
        funext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, hH_eq, Tsp, Int.cast_mul]
        have hi := congrFun hc (σ i)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ] at hi
        have hperm := Equiv.sum_comp π (fun k => c k * (hS k (σ i) : ℚ))
        rw [← hi, ← hperm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hε2 : (ε k : ℚ) * (ε k : ℚ) = 1 := by rcases hε k with e | e <;> simp [e]
        linear_combination (c (π k) * (sgn i : ℚ) * (hS (π k) (σ i) : ℚ)) * hε2
      · rintro ⟨c, hc⟩
        refine ⟨fun k => c (π.symm k) * (ε (π.symm k) : ℚ), ?_⟩
        funext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ]
        have hi := congrFun hc (σ.symm j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, hH_eq, Tsp, Equiv.apply_symm_apply, Int.cast_mul] at hi
        have hsg2 : (sgn (σ.symm j) : ℚ) * (sgn (σ.symm j) : ℚ) = 1 := by
          rcases hsgn (σ.symm j) with s | s <;> simp [s]
        have hmul := congrArg (fun t => (sgn (σ.symm j) : ℚ) * t) hi
        rw [Finset.mul_sum] at hmul
        have hperm : ∑ k : Fin 4, c (π.symm k) * (ε (π.symm k) : ℚ) * (hS k j : ℚ) =
            ∑ k : Fin 4, c k * (ε k : ℚ) * (hS (π k) j : ℚ) := by
          have := Equiv.sum_comp π (fun k => c (π.symm k) * (ε (π.symm k) : ℚ) * (hS k j : ℚ))
          simpa only [Equiv.symm_apply_apply] using this.symm
        rw [hperm]
        trans (sgn (σ.symm j) : ℚ) * ((sgn (σ.symm j) : ℚ) * (z j : ℚ))
        · rw [← hmul]; refine Finset.sum_congr rfl fun k _ => ?_
          linear_combination -(c k * (ε k : ℚ) * (hS (π k) j : ℚ)) * hsg2
        · linear_combination (z j : ℚ) * hsg2
    have hSxy_mem_vS : ∀ a ∈ Sxy, Tinv a ∈ ternaryRels vS := fun a ha => by
      have ha' := (hmemSxy a).mp ha
      have hbox : Tinv a ∈ ternaryBox 6 := (hTsp_box (Tinv a)).mpr (by rw [hTsp_inv]; exact ha'.1)
      refine mem_ternaryRels.mpr ⟨mem_ternaryBox.mp hbox, ?_⟩
      have hsp : vecQ a ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (H k)) :=
        (hspan_xy a).mp ha'.2
      have hsp_z : vecQ (Tinv a) ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (hS k)) :=
        (hTsp_span (Tinv a)).mpr (by rw [hTsp_inv]; exact hsp)
      rw [Submodule.mem_span_range_iff_exists_fun] at hsp_z
      obtain ⟨c, hc⟩ := hsp_z
      have hQ : ((∑ j : Fin 6, Tinv a j * (vS j : ℤ) : ℤ) : ℚ) = 0 := by
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
        have heq : ∀ j : Fin 6, (Tinv a j : ℚ) = ∑ k : Fin 4, c k * (hS k j : ℚ) := fun j => by
          have := congrFun hc j; simpa [vecQ] using this.symm
        simp_rw [heq, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        have h0 : ((∑ j : Fin 6, hS k j * (vS j : ℤ) : ℤ) : ℚ) = 0 := by
          exact_mod_cast (mem_ternaryRels.mp (hhS_rels k)).2
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h0
        calc ∑ j : Fin 6, c k * (hS k j : ℚ) * (vS j : ℚ)
            = c k * ∑ j : Fin 6, (hS k j : ℚ) * (vS j : ℚ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [h0, mul_zero]
      exact_mod_cast hQ
    -- Odd sums are EQUAL (`OvS ↔ Sxy_O`), Even sum on `Sxy` is `≤` Even sum on `EvS`!
    have hO_eq : ∑ a ∈ Sxy.filter (fun z => Odd (l1Weight z)), (δ + (l1Weight a : ℝ)) / (2 : ℝ) ^ l1Weight a =
        ∑ z ∈ OvS, (δ + (l1Weight z : ℝ)) / (2 : ℝ) ^ l1Weight z := by
      refine Finset.sum_bij (fun a _ => Tinv a) (fun a ha => ?_) (fun a1 _ a2 _ h => by rw [← hTsp_inv a1, ← hTsp_inv a2, h])
        (fun z hz => ?_) (fun a _ => by rw [← hTsp_wt (Tinv a), hTsp_inv])
      · have ha' := Finset.mem_filter.mp ha
        refine (hmemO _).mpr ⟨hSxy_mem_vS a ha'.1, ?_⟩
        rw [← hTsp_wt (Tinv a), hTsp_inv]; exact ha'.2
      · have hz' := (hmemO z).mp hz
        have hsp := (hTsp_span z).mp (hhS_span z hz)
        refine ⟨Tsp z, Finset.mem_filter.mpr ⟨(hmemSxy _).mpr ⟨(hTsp_box z).mp (mem_ternaryBox.mpr (mem_ternaryRels.mp hz'.1).1),
          (hspan_xy (Tsp z)).mpr hsp⟩, by rw [hTsp_wt]; exact hz'.2⟩, hTinv_sp z⟩
    have hE_le : ∑ a ∈ Sxy.filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight a : ℝ)) / (2 : ℝ) ^ l1Weight a ≤
        ∑ z ∈ EvS, (δ + (l1Weight z : ℝ)) / (2 : ℝ) ^ l1Weight z := by
      let imgE := (Sxy.filter (fun z => z ≠ 0 ∧ Even (l1Weight z))).image Tinv
      have hsub : imgE ⊆ EvS := by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        have ha' := Finset.mem_filter.mp ha
        refine (hmemE _).mpr ⟨hSxy_mem_vS a ha'.1, ?_, ?_⟩
        · intro h0; apply ha'.2.1; rw [← hTsp_inv a, h0]; funext i; simp [Tsp]
        · rw [← hTsp_wt (Tinv a), hTsp_inv]; exact ha'.2.2
      have heq_img : ∑ a ∈ Sxy.filter (fun z => z ≠ 0 ∧ Even (l1Weight z)), (δ + (l1Weight a : ℝ)) / (2 : ℝ) ^ l1Weight a =
          ∑ z ∈ imgE, (δ + (l1Weight z : ℝ)) / (2 : ℝ) ^ l1Weight z := by
        rw [Finset.sum_image (fun a1 _ a2 _ h => by rw [← hTsp_inv a1, ← hTsp_inv a2, h])]
        refine Finset.sum_congr rfl fun a _ => by rw [← hTsp_wt (Tinv a), hTsp_inv]
      rw [heq_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => by positivity
    have hriesz_fast : (32 : ℝ) * δ <
        ((riesz6Fast x y k0 k1 k2 k3 p q).1 : ℝ) * δ + ((riesz6Fast x y k0 k1 k2 k3 p q).2.1 : ℝ) := by
      linarith only [hr_eq, hO_eq, hE_le, hriesz]
    refine ⟨hdist, hriesz_fast, ?_⟩
    -- Prove `n3 ≤ 2` when `l1Weight (hS 2) = 5`!
    intro hw2_5
    have hcard_le4 : (Sxy.filter (fun z => l1Weight z = 3)).card ≤ 4 := by
      have hsub4 : Sxy.filter (fun z => l1Weight z = 3) ⊆ {ofV6 c1, -ofV6 c1, ofV6 c2, -ofV6 c2} := by
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        have ha_box : a ∈ ternaryBox 6 := ((hmemSxy a).mp ha'.1).1
        have ha_wt3 : l1Weight a = 3 := ha'.2
        have hz_mem : Tinv a ∈ OvS :=
          (hmemO _).mpr ⟨hSxy_mem_vS a ha'.1, by rw [← hTsp_wt (Tinv a), hTsp_inv, ha_wt3]; exact ⟨1, rfl⟩⟩
        -- By `hhS_greedy 2`, `Tinv a ∈ span_ℚ {hS 0, hS 1}`!
        have hz_sp01 : vecQ (Tinv a) ∈ Submodule.span ℚ (Set.range fun k : Fin 2 => vecQ (hS ⟨k.1, by omega⟩)) := by
          by_contra hnotsp
          have hle := hhS_greedy 2 (Tinv a) hz_mem hnotsp
          rw [← hTsp_wt (Tinv a), hTsp_inv, ha_wt3, hw2_5] at hle; omega
        -- Transfer to `a = Tsp (Tinv a) ∈ span_ℚ {c1, c2}`!
        have ha_sp12 : vecQ a ∈ Submodule.span ℚ (Set.range ![vecQ (ofV6 c1), vecQ (ofV6 c2)]) := by
          rw [Submodule.mem_span_range_iff_exists_fun] at hz_sp01 ⊢
          obtain ⟨d, hd⟩ := hz_sp01
          have hπ01 : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
            have h0ne2 : (π 0).1 ≠ 2 := fun h => absurd (π.injective ((Fin.ext h).trans hπ2.symm)) (by decide)
            have h0ne3 : (π 0).1 ≠ 3 := fun h => absurd (π.injective ((Fin.ext h).trans hπ3.symm)) (by decide)
            have h1ne2 : (π 1).1 ≠ 2 := fun h => absurd (π.injective ((Fin.ext h).trans hπ2.symm)) (by decide)
            have h1ne3 : (π 1).1 ≠ 3 := fun h => absurd (π.injective ((Fin.ext h).trans hπ3.symm)) (by decide)
            have h01 : (π 0).1 ≠ (π 1).1 := fun h => absurd (π.injective (Fin.ext h)) (by decide)
            have h0lt := (π 0).2; have h1lt := (π 1).2
            rcases (show ((π 0).1 = 0 ∧ (π 1).1 = 1) ∨ ((π 0).1 = 1 ∧ (π 1).1 = 0) by omega) with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
            · exact Or.inr ⟨Fin.ext a, Fin.ext b⟩
          have ha_d : ∀ i : Fin 6, (a i : ℚ) =
              d 0 * (Tsp (hS 0) i : ℚ) + d 1 * (Tsp (hS 1) i : ℚ) := fun i => by
            have hi := congrFun hd (σ i)
            simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, vecQ, Tinv,
              Equiv.symm_apply_apply] at hi
            change d 0 * (hS 0 (σ i) : ℚ) + d 1 * (hS 1 (σ i) : ℚ) = ((sgn i * a i : ℤ) : ℚ) at hi
            have hsg2 : (sgn i : ℚ) * (sgn i : ℚ) = 1 := by rcases hsgn i with s | s <;> simp [s]
            have hmul := congrArg (fun t => (sgn i : ℚ) * t) hi
            dsimp only [Tsp]; push_cast at hmul ⊢
            linear_combination -hmul - (a i : ℚ) * hsg2
          rcases hπ01 with ⟨hπ0, hπ1⟩ | ⟨hπ0, hπ1⟩
          · refine ⟨![d 0 * (ε 0 : ℚ), d 1 * (ε 1 : ℚ)], ?_⟩
            funext i
            have hH0 := congrFun (hH_eq 0) i; have hH1 := congrFun (hH_eq 1) i
            dsimp only [H, Matrix.cons_val_zero, Matrix.cons_val_one] at hH0 hH1
            rw [hπ0] at hH0; rw [hπ1] at hH1
            have he0 : (ε 0 : ℚ) * (ε 0 : ℚ) = 1 := by rcases hε 0 with e | e <;> simp [e]
            have he1 : (ε 1 : ℚ) * (ε 1 : ℚ) = 1 := by rcases hε 1 with e | e <;> simp [e]
            simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, vecQ, hH0, hH1]
            rw [ha_d i]; push_cast
            linear_combination (d 0 * (Tsp (hS 0) i : ℚ)) * he0 + (d 1 * (Tsp (hS 1) i : ℚ)) * he1
          · refine ⟨![d 1 * (ε 0 : ℚ), d 0 * (ε 1 : ℚ)], ?_⟩
            funext i
            have hH0 := congrFun (hH_eq 0) i; have hH1 := congrFun (hH_eq 1) i
            dsimp only [H, Matrix.cons_val_zero, Matrix.cons_val_one] at hH0 hH1
            rw [hπ0] at hH0; rw [hπ1] at hH1
            have he0 : (ε 0 : ℚ) * (ε 0 : ℚ) = 1 := by rcases hε 0 with e | e <;> simp [e]
            have he1 : (ε 1 : ℚ) * (ε 1 : ℚ) = 1 := by rcases hε 1 with e | e <;> simp [e]
            simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, vecQ, hH0, hH1]
            rw [ha_d i]; push_cast
            linear_combination (d 1 * (Tsp (hS 1) i : ℚ)) * he0 + (d 0 * (Tsp (hS 0) i : ℚ)) * he1
        have hor := span_wt3_cases_ABC hcase ha_box ha_wt3 ha_sp12
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hor
      exact le_trans (Finset.card_le_card hsub4) (by
        refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
        refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
        refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp)))
    omega
  -- Helper: check Riesz contradiction from `nA ≤ 32 ∧ nA * dNum + nB * 1000 ≤ 32 * dNum`!
  have hriesz_contra : ∀ (nA nB dNum : ℤ),
      (32 : ℝ) * δ < (nA : ℝ) * δ + (nB : ℝ) →
      (dNum : ℝ) / 1000 ≤ δ →
      nA ≤ 32 → nA * dNum + nB * 1000 ≤ 32 * dNum → False := fun nA nB dNum hgt hδ hnA hlin => by
    have h1 : (nA : ℝ) ≤ 32 := by exact_mod_cast hnA
    have h2 : (nA : ℝ) * (dNum : ℝ) + (nB : ℝ) * 1000 ≤ 32 * (dNum : ℝ) := by exact_mod_cast hlin
    nlinarith
  -- Now discharge ALL 3 conjuncts cleanly!
  refine ⟨?_, ?_, ?_⟩
  · -- Conjunct 1: `δ ≥ 8956 / 1000 → D ≤ 81`
    intro hδ19
    rw [hD_eq]
    by_contra hgt; push Not at hgt
    have hg81 : 81 < gramDet4 c1 c2 h3c h4c := by exact_mod_cast hgt
    have hg_not_le : ¬ (gramDet4 c1 c2 h3c h4c ≤ 81) := by omega
    rcases hw2 with hw2_5 | hw2_3
    · have hq := hcert5 hw2_5
      unfold checkQuad3355 at hq; dsimp only at hq; simp only [hg_not_le, ↓reduceIte] at hq
      cases hfind : findNull2 c1 c2 h3c h4c with
      | none => rw [hfind] at hq; exact Bool.noConfusion hq
      | some val =>
        rcases val with ⟨x, y, c0, c1', c2', c3', p, q⟩
        rw [hfind] at hq; dsimp only at hq
        by_cases hbad : (dot6 c1 x != 0 || dot6 c2 x != 0 || dot6 h3c x != 0 || dot6 h4c x != 0 ||
            dot6 c1 y != 0 || dot6 c2 y != 0 || dot6 h3c y != 0 || dot6 h4c y != 0 ||
            get6 x q != 0 || get6 y p != 0 || get6 x p == 0 || get6 y q == 0) = true
        · simp only [hbad, ↓reduceIte] at hq; exact Bool.noConfusion hq
        · simp only [hbad] at hq
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or, not_not] at hbad
          rcases hbad with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0x, h1x⟩, h2x⟩, h3x⟩, h0y⟩, h1y⟩, h2y⟩, h3y⟩, hxq⟩, hyp⟩, hxp⟩, hyq⟩
          obtain ⟨hd, hr_gt, hn3_le⟩ := hnull_facts x y c0 c1' c2' c3' p q hg81 hfind h0x h1x h2x h3x h0y h1y h2y h3y hxq hyp hxp hyq
          have hn3 : ¬ ((riesz6Fast x y c0 c1' c2' c3' p q).2.2 > 2) := by have := hn3_le hw2_5; omega
          simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hn3, Bool.and_eq_true, decide_eq_true_eq] at hq
          exact hriesz_contra _ _ 8956 hr_gt hδ19 hq.1.1.1 hq.1.1.2
    · have hq := hcert3 hw2_3
      unfold checkQuad3335_19 at hq; dsimp only at hq; simp only [hg_not_le, ↓reduceIte] at hq
      cases hfind : findNull2 c1 c2 h3c h4c with
      | none => rw [hfind] at hq; exact Bool.noConfusion hq
      | some val =>
        rcases val with ⟨x, y, c0, c1', c2', c3', p, q⟩
        rw [hfind] at hq; dsimp only at hq
        by_cases hbad : (dot6 c1 x != 0 || dot6 c2 x != 0 || dot6 h3c x != 0 || dot6 h4c x != 0 ||
            dot6 c1 y != 0 || dot6 c2 y != 0 || dot6 h3c y != 0 || dot6 h4c y != 0 ||
            get6 x q != 0 || get6 y p != 0 || get6 x p == 0 || get6 y q == 0) = true
        · simp only [hbad, ↓reduceIte] at hq; exact Bool.noConfusion hq
        · simp only [hbad] at hq
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or, not_not] at hbad
          rcases hbad with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0x, h1x⟩, h2x⟩, h3x⟩, h0y⟩, h1y⟩, h2y⟩, h3y⟩, hxq⟩, hyp⟩, hxp⟩, hyq⟩
          obtain ⟨hd, hr_gt, _⟩ := hnull_facts x y c0 c1' c2' c3' p q hg81 hfind h0x h1x h2x h3x h0y h1y h2y h3y hxq hyp hxp hyq
          simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hq
          exact hriesz_contra _ _ 8956 hr_gt hδ19 hq.1 hq.2
  · -- Conjunct 2: `l1Weight (hS 2) = 5 → δ ≥ 6308 / 1000 → D ≤ 133`
    intro hw2_5 hδ17
    rw [hD_eq]
    by_contra hgt; push Not at hgt
    have hg133 : 133 < gramDet4 c1 c2 h3c h4c := by exact_mod_cast hgt
    have hg81 : 81 < gramDet4 c1 c2 h3c h4c := by omega
    have hg_not_le : ¬ (gramDet4 c1 c2 h3c h4c ≤ 81) := by omega
    have hg_not_133 : ¬ (gramDet4 c1 c2 h3c h4c ≤ 133) := by omega
    have hq := hcert5 hw2_5
    unfold checkQuad3355 at hq; dsimp only at hq; simp only [hg_not_le, ↓reduceIte] at hq
    cases hfind : findNull2 c1 c2 h3c h4c with
    | none => rw [hfind] at hq; exact Bool.noConfusion hq
    | some val =>
      rcases val with ⟨x, y, c0, c1', c2', c3', p, q⟩
      rw [hfind] at hq; dsimp only at hq
      by_cases hbad : (dot6 c1 x != 0 || dot6 c2 x != 0 || dot6 h3c x != 0 || dot6 h4c x != 0 ||
          dot6 c1 y != 0 || dot6 c2 y != 0 || dot6 h3c y != 0 || dot6 h4c y != 0 ||
          get6 x q != 0 || get6 y p != 0 || get6 x p == 0 || get6 y q == 0) = true
      · simp only [hbad, ↓reduceIte] at hq; exact Bool.noConfusion hq
      · simp only [hbad] at hq
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or, not_not] at hbad
        rcases hbad with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0x, h1x⟩, h2x⟩, h3x⟩, h0y⟩, h1y⟩, h2y⟩, h3y⟩, hxq⟩, hyp⟩, hxp⟩, hyq⟩
        obtain ⟨hd, hr_gt, hn3_le⟩ := hnull_facts x y c0 c1' c2' c3' p q hg81 hfind h0x h1x h2x h3x h0y h1y h2y h3y hxq hyp hxp hyq
        have hn3 : ¬ ((riesz6Fast x y c0 c1' c2' c3' p q).2.2 > 2) := by have := hn3_le hw2_5; omega
        simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hn3, hg_not_133, Bool.and_eq_true, decide_eq_true_eq] at hq
        exact hriesz_contra _ _ 6308 hr_gt hδ17 hq.1.2.1 hq.1.2.2
  · -- Conjunct 3: `l1Weight (hS 2) = 5 → δ ≥ 5137 / 1000 → D ≤ 132 ∨ center point on Fin 6`!
    intro hw2_5 hδ16
    by_cases hle132 : D ≤ 132
    · exact Or.inl hle132
    · right
      rw [hD_eq] at hle132 ⊢
      have hg132 : 132 < gramDet4 c1 c2 h3c h4c := by
        push Not at hle132; exact_mod_cast hle132
      have hg81 : 81 < gramDet4 c1 c2 h3c h4c := by omega
      have hg_not_le : ¬ (gramDet4 c1 c2 h3c h4c ≤ 81) := by omega
      have hg_not_132 : ¬ (gramDet4 c1 c2 h3c h4c ≤ 132) := by omega
      have hq := hcert5 hw2_5
      unfold checkQuad3355 at hq; dsimp only at hq; simp only [hg_not_le, ↓reduceIte] at hq
      cases hfind : findNull2 c1 c2 h3c h4c with
      | none => rw [hfind] at hq; exact Bool.noConfusion hq
      | some val =>
        rcases val with ⟨x, y, c0, c1', c2', c3', p, q⟩
        rw [hfind] at hq; dsimp only at hq
        by_cases hbad : (dot6 c1 x != 0 || dot6 c2 x != 0 || dot6 h3c x != 0 || dot6 h4c x != 0 ||
            dot6 c1 y != 0 || dot6 c2 y != 0 || dot6 h3c y != 0 || dot6 h4c y != 0 ||
            get6 x q != 0 || get6 y p != 0 || get6 x p == 0 || get6 y q == 0) = true
        · simp only [hbad, ↓reduceIte] at hq; exact Bool.noConfusion hq
        · simp only [hbad] at hq
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or, not_not] at hbad
          rcases hbad with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0x, h1x⟩, h2x⟩, h3x⟩, h0y⟩, h1y⟩, h2y⟩, h3y⟩, hxq⟩, hyp⟩, hxp⟩, hyq⟩
          obtain ⟨hd, hr_gt, hn3_le⟩ := hnull_facts x y c0 c1' c2' c3' p q hg81 hfind h0x h1x h2x h3x h0y h1y h2y h3y hxq hyp hxp hyq
          have hn3 : ¬ ((riesz6Fast x y c0 c1' c2' c3' p q).2.2 > 2) := by have := hn3_le hw2_5; omega
          simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hn3, hg_not_132, Bool.and_eq_true] at hq
          have hok16 := hq.2
          let r := riesz6Fast x y c0 c1' c2' c3' p q
          by_cases hr16 : decide (r.1 ≤ 32) = true ∧ decide (r.1 * 5137 + r.2.1 * 1000 ≤ 32 * 5137) = true
          · simp only [decide_eq_true_eq] at hr16
            exact False.elim (hriesz_contra r.1 r.2.1 5137 hr_gt hδ16 hr16.1 hr16.2)
          · simp only [r] at hr16
            simp only [hr16, ↓reduceIte] at hok16
            obtain ⟨θ', h_extra, hhex_pos, hhex_half, hhex_ge, hgam_ge, hθ'_orth, hθ'_dist⟩ :=
              checkCenter15_sound hok16
            -- Pull `θ'` back via `(σ, sgn)`: `θS j = sgn (σ.symm j) * θ' (σ.symm j)`!
            let θS : Fin 6 → ℝ := fun j => (sgn (σ.symm j) : ℝ) * θ' (σ.symm j)
            refine ⟨θS, h_extra, hhex_pos, hhex_half, hhex_ge, ?_, ?_, ?_⟩
            · have := Rat.cast_le (K := ℝ).mpr hgam_ge; push_cast at this ⊢; exact this
            · intro k
              have hk_orth : ∑ i : Fin 6, (H (π.symm k) i : ℝ) * θ' i = 0 := by
                have hk' : ∀ r : Fin 4, ∑ i : Fin 6, (H r i : ℝ) * θ' i = 0 := fun r => by
                  fin_cases r
                  · exact hθ'_orth c1 h0x h0y
                  · exact hθ'_orth c2 h1x h1y
                  · exact hθ'_orth h3c h2x h2y
                  · exact hθ'_orth h4c h3x h3y
                exact hk' (π.symm k)
              have hrewrite : ∑ i : Fin 6, (H (π.symm k) i : ℝ) * θ' i =
                  (ε (π.symm k) : ℝ) * ∑ j : Fin 6, (hS k j : ℝ) * θS j := by
                rw [← Equiv.sum_comp σ (fun j => (hS k j : ℝ) * θS j), Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [hH_eq, Tsp, θS, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
                push_cast; ring
              rw [hrewrite] at hk_orth
              have hε_ne : (ε (π.symm k) : ℝ) ≠ 0 := by rcases hε (π.symm k) with e | e <;> simp [e]
              exact (mul_eq_zero.mp hk_orth).resolve_left hε_ne
            · intro j
              dsimp only [θS]
              rcases hsgn (σ.symm j) with s | s
              · simp only [s, Int.cast_one, one_mul]; exact hθ'_dist (σ.symm j)
              · simp only [s, Int.cast_neg, Int.cast_one, neg_one_mul, distToInt_neg]; exact hθ'_dist (σ.symm j)

/-- **Exported `(r = 4, a = 6)` Bound for `k = 15` (`n = 14`, `δ ≥ 4`):** `det(H Hᵀ) ≤ 225`. -/
theorem rank4_supp6_det_le_225 {n : ℕ} (hn : 2 ≤ n) (hδ4 : 4 ≤ rieszDelta n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin n → ℤ}
    (hh_O : ∀ k : Fin 4, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin 4) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hS_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))).card = 6) :
    ((Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ).det ≤ 225 := by
  have hδ_nn : 0 ≤ rieszDelta n := by linarith
  set S := suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
  let eS := S.orderEmbOfFin hS_card
  let vS : Fin 6 → ℕ := fun j => v (eS j)
  let hS : Fin 4 → Fin 6 → ℤ := fun k j => h k (eS j)
  obtain ⟨hvS_pos, hvS_inj, _, hh_wt, hhS_O, hhS_li, hhS_mono, hhS_span, hhS_greedy, hrieszS⟩ :=
    restrict_to_odd_supp hn hδ_nn hv_pos hv_inj hce hh_O hh_li hh_mono hh_span hh_greedy hS_card
  change ∀ k : Fin 4, hS k ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)) at hhS_O
  change LinearIndependent ℚ (fun k => vecQ (hS k)) at hhS_li
  change ∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (hS k1) ≤ l1Weight (hS k2) at hhS_mono
  obtain ⟨hw0, hw1⟩ := rank4_supp6_has_two_wt3 hvS_pos hvS_inj hhS_O hhS_li hhS_mono hhS_span hhS_greedy hδ4 hrieszS
  have hwt_eq : ∀ k : Fin 4, l1Weight (h k) = l1Weight (hS k) := fun k => (hh_wt k).symm
  have hwt_le5 : ∀ k : Fin 4, l1Weight (hS k) ≤ 5 := fun k => by
    have hr := (Finset.mem_filter.mp (hhS_O k)).1
    have ho := (Finset.mem_filter.mp (hhS_O k)).2
    have hle6 : l1Weight (hS k) ≤ 6 := l1Weight_le_n (mem_ternaryBox.mpr (mem_ternaryRels.mp hr).1)
    rcases ho with ⟨m, hm⟩; omega
  have hgm : (Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ =
      gramMat (fun k => vecR (h k)) := by
    ext a b; simp [gramMat, dotVec, vecR, Matrix.mul_apply]
  rw [hgm]
  have hhad := gramMat_det_le_prod_normSq (fun k => vecR (h k))
  rw [Fin.prod_univ_four] at hhad
  have hnorm : ∀ k : Fin 4, normSq (vecR (h k)) = (l1Weight (hS k) : ℝ) := fun k => by
    rw [normSq_vecR_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).1), hwt_eq k]
  rw [hnorm 0, hnorm 1, hnorm 2, hnorm 3, hw0, hw1] at hhad
  have h2R : (l1Weight (hS 2) : ℝ) ≤ 5 := by exact_mod_cast hwt_le5 2
  have h3R : (l1Weight (hS 3) : ℝ) ≤ 5 := by exact_mod_cast hwt_le5 3
  have h2nn : 0 ≤ (l1Weight (hS 2) : ℝ) := Nat.cast_nonneg _
  have h3nn : 0 ≤ (l1Weight (hS 3) : ℝ) := Nat.cast_nonneg _
  norm_num at hhad; nlinarith

/-- **Exported `(r = 4, a = 6)` Bound for `k = 17, 18` (`δ ≥ 6.308`):** `det(H Hᵀ) ≤ 133`. -/
theorem rank4_supp6_det_le_133 {n : ℕ} (hn : 2 ≤ n) (hδ17 : (6308 : ℝ) / 1000 ≤ rieszDelta n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin n → ℤ}
    (hh_O : ∀ k : Fin 4, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin 4) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hS_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))).card = 6) :
    ((Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ).det ≤ 133 := by
  have hδ_nn : 0 ≤ rieszDelta n := by linarith
  set S := suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
  let eS := S.orderEmbOfFin hS_card
  let vS : Fin 6 → ℕ := fun j => v (eS j)
  let hS : Fin 4 → Fin 6 → ℤ := fun k j => h k (eS j)
  obtain ⟨hvS_pos, hvS_inj, hh_van, _, hhS_O, hhS_li, hhS_mono, hhS_span, hhS_greedy, hrieszS⟩ :=
    restrict_to_odd_supp hn hδ_nn hv_pos hv_inj hce hh_O hh_li hh_mono hh_span hh_greedy hS_card
  change ∀ k : Fin 4, hS k ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)) at hhS_O
  change LinearIndependent ℚ (fun k => vecQ (hS k)) at hhS_li
  change ∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (hS k1) ≤ l1Weight (hS k2) at hhS_mono
  have hdet_eq : ((Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ).det =
      ((Matrix.of fun k j => (hS k j : ℝ)) * (Matrix.of fun k j => (hS k j : ℝ))ᵀ).det := by
    have hext : ∀ k : Fin 4, h k = extendZeroEmb S hS_card (hS k) := fun k =>
      (extendZeroEmb_restrict hS_card (hh_van k)).symm
    have hgm_eq : ∀ {m : ℕ} (f : Fin 4 → Fin m → ℤ),
        (Matrix.of fun k i => (f k i : ℝ)) * (Matrix.of fun k i => (f k i : ℝ))ᵀ = gramMat (fun k i => (f k i : ℝ)) := by
      intro m f; ext a b; simp [gramMat, dotVec, Matrix.mul_apply]
    rw [hgm_eq h, hgm_eq hS]
    have h1 : (fun k i => (h k i : ℝ)) = (fun k i => (extendZeroEmb S hS_card (hS k) i : ℝ)) := by
      funext k i; rw [hext k]
    rw [h1, gramMat_extendZeroEmb]
  rw [hdet_eq]
  obtain ⟨hw0, hw1⟩ := rank4_supp6_has_two_wt3 hvS_pos hvS_inj hhS_O hhS_li hhS_mono hhS_span hhS_greedy (by linarith) hrieszS
  have hwt35 : ∀ k : Fin 4, l1Weight (hS k) = 3 ∨ l1Weight (hS k) = 5 := fun k => by
    have hr := (Finset.mem_filter.mp (hhS_O k)).1
    have ho := (Finset.mem_filter.mp (hhS_O k)).2
    have hne : hS k ≠ 0 := fun h0 => by rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    have hge3 := l1Weight_ge_three_of_ne_zero hvS_inj hvS_pos hr hne
    have hle6 : l1Weight (hS k) ≤ 6 := l1Weight_le_n (mem_ternaryBox.mpr (mem_ternaryRels.mp hr).1)
    rcases ho with ⟨m, hm⟩; omega
  rcases hwt35 3 with hw3 | hw3
  · -- `(3, 3, 3, 3)`: Hadamard gives `det ≤ 81 ≤ 133`!
    have hw2 : l1Weight (hS 2) = 3 := by
      have := hhS_mono 2 3 (by decide); have := hwt35 2; omega
    have hgm : (Matrix.of fun k j => (hS k j : ℝ)) * (Matrix.of fun k j => (hS k j : ℝ))ᵀ = gramMat (fun k => vecR (hS k)) := by
      ext a b; simp [gramMat, dotVec, vecR, Matrix.mul_apply]
    rw [hgm]
    have hhad := gramMat_det_le_prod_normSq (fun k => vecR (hS k))
    rw [Fin.prod_univ_four] at hhad
    have hn : ∀ k : Fin 4, normSq (vecR (hS k)) = (l1Weight (hS k) : ℝ) := fun k =>
      normSq_vecR_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hhS_O k)).1).1)
    rw [hn 0, hn 1, hn 2, hn 3, hw0, hw1, hw2, hw3] at hhad; norm_num at hhad; linarith
  · rcases hwt35 2 with hw2 | hw2
    · -- `(3, 3, 3, 5)`: `gramDet_3335_le_126` gives `det ≤ 126 ≤ 133`!
      exact le_trans (gramDet_3335_le_126 hvS_pos (fun k => (Finset.mem_filter.mp (hhS_O k)).1) hw0 hw1 hw2 hw3) (by norm_num)
    · -- `(3, 3, 5, 5)`: direct classification!
      exact (rank4_supp6_quad_classify hvS_pos hvS_inj hhS_O hhS_li hhS_span hhS_greedy
        hw0 hw1 (Or.inl hw2) hw3 hδ_nn hrieszS).2.1 hw2 hδ17

/-- **Exported `(r = 4, a = 6)` Bound for `k = 19` (`δ ≥ 8.956`):** `det(H Hᵀ) ≤ 81`. -/
theorem rank4_supp6_det_le_81 {n : ℕ} (hn : 2 ≤ n) (hδ19 : (8956 : ℝ) / 1000 ≤ rieszDelta n)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin n → ℤ}
    (hh_O : ∀ k : Fin 4, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin 4) (x : Fin n → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hS_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))).card = 6) :
    ((Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ).det ≤ 81 := by
  have hδ_nn : 0 ≤ rieszDelta n := by linarith
  set S := suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
  let eS := S.orderEmbOfFin hS_card
  let vS : Fin 6 → ℕ := fun j => v (eS j)
  let hS : Fin 4 → Fin 6 → ℤ := fun k j => h k (eS j)
  obtain ⟨hvS_pos, hvS_inj, hh_van, _, hhS_O, hhS_li, hhS_mono, hhS_span, hhS_greedy, hrieszS⟩ :=
    restrict_to_odd_supp hn hδ_nn hv_pos hv_inj hce hh_O hh_li hh_mono hh_span hh_greedy hS_card
  change ∀ k : Fin 4, hS k ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)) at hhS_O
  change LinearIndependent ℚ (fun k => vecQ (hS k)) at hhS_li
  change ∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (hS k1) ≤ l1Weight (hS k2) at hhS_mono
  have hdet_eq : ((Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ).det =
      ((Matrix.of fun k j => (hS k j : ℝ)) * (Matrix.of fun k j => (hS k j : ℝ))ᵀ).det := by
    have hext : ∀ k : Fin 4, h k = extendZeroEmb S hS_card (hS k) := fun k =>
      (extendZeroEmb_restrict hS_card (hh_van k)).symm
    have hgm_eq : ∀ {m : ℕ} (f : Fin 4 → Fin m → ℤ),
        (Matrix.of fun k i => (f k i : ℝ)) * (Matrix.of fun k i => (f k i : ℝ))ᵀ = gramMat (fun k i => (f k i : ℝ)) := by
      intro m f; ext a b; simp [gramMat, dotVec, Matrix.mul_apply]
    rw [hgm_eq h, hgm_eq hS]
    have h1 : (fun k i => (h k i : ℝ)) = (fun k i => (extendZeroEmb S hS_card (hS k) i : ℝ)) := by
      funext k i; rw [hext k]
    rw [h1, gramMat_extendZeroEmb]
  rw [hdet_eq]
  obtain ⟨hw0, hw1⟩ := rank4_supp6_has_two_wt3 hvS_pos hvS_inj hhS_O hhS_li hhS_mono hhS_span hhS_greedy (by linarith) hrieszS
  have hwt35 : ∀ k : Fin 4, l1Weight (hS k) = 3 ∨ l1Weight (hS k) = 5 := fun k => by
    have hr := (Finset.mem_filter.mp (hhS_O k)).1
    have ho := (Finset.mem_filter.mp (hhS_O k)).2
    have hne : hS k ≠ 0 := fun h0 => by rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    have hge3 := l1Weight_ge_three_of_ne_zero hvS_inj hvS_pos hr hne
    have hle6 : l1Weight (hS k) ≤ 6 := l1Weight_le_n (mem_ternaryBox.mpr (mem_ternaryRels.mp hr).1)
    rcases ho with ⟨m, hm⟩; omega
  rcases hwt35 3 with hw3 | hw3
  · have hw2 : l1Weight (hS 2) = 3 := by
      have := hhS_mono 2 3 (by decide); have := hwt35 2; omega
    have hgm : (Matrix.of fun k j => (hS k j : ℝ)) * (Matrix.of fun k j => (hS k j : ℝ))ᵀ = gramMat (fun k => vecR (hS k)) := by
      ext a b; simp [gramMat, dotVec, vecR, Matrix.mul_apply]
    rw [hgm]
    have hhad := gramMat_det_le_prod_normSq (fun k => vecR (hS k))
    rw [Fin.prod_univ_four] at hhad
    have hn : ∀ k : Fin 4, normSq (vecR (hS k)) = (l1Weight (hS k) : ℝ) := fun k =>
      normSq_vecR_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hhS_O k)).1).1)
    rw [hn 0, hn 1, hn 2, hn 3, hw0, hw1, hw2, hw3] at hhad; norm_num at hhad; linarith
  · have hw2_or : l1Weight (hS 2) = 5 ∨ l1Weight (hS 2) = 3 := by rcases hwt35 2 with h' | h'; exact Or.inr h'; exact Or.inl h'
    exact (rank4_supp6_quad_classify hvS_pos hvS_inj hhS_O hhS_li hhS_span hhS_greedy
      hw0 hw1 hw2_or hw3 hδ_nn hrieszS).1 hδ19

/-- **Exported `(r = 4, a = 6)` Effective Bound `D_eff ≤ 132` for `k = 16` (`n = 15`, `δ ≥ 5.137`):** -/
theorem rank4_supp6_bound_fifteen
    (hδ16 : (5137 : ℝ) / 1000 ≤ rieszDelta 15)
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hc_pos : ∀ j : Fin 14, 0 < flagC 15 j.1)
    (hc_ratio : ∀ j : Fin 14, ∀ _hj : j.1 + 1 < 14, (4 : ℚ) / 3 * flagC 15 j.1 ≤ flagC 15 (j.1 + 1))
    {H_schur : ℝ} (hH_pos : 0 < H_schur)
    (hH_cert : ∀ (u : Fin 15 → ℝ), u ⟨0, by omega⟩ = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      H_schur * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / 15) ≤
        (∑ i : Fin 15, u i ^ 2) * ∏ j : Fin 10, shapeQ (u ⟨5 + j.1, by omega⟩))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hv_inj : Function.Injective v)
    (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin 15 → ℤ}
    (hh_O : ∀ k : Fin 4, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)))
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_mono : ∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2))
    (hh_span : ∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
      vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
    (hh_greedy : ∀ (j : Fin 4) (x : Fin 15 → ℤ),
      x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
      vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
      l1Weight (h j) ≤ l1Weight x)
    (hS_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))).card = 6) :
    ((speedProd v : ℝ) ^ 2) * (H_schur * (flagKSub 15 4 : ℝ) / 132) ^ 15 < 1 := by
  have hδ_nn : 0 ≤ rieszDelta 15 := by linarith
  set S := suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
  let eS := S.orderEmbOfFin hS_card
  let vS : Fin 6 → ℕ := fun j => v (eS j)
  let hS : Fin 4 → Fin 6 → ℤ := fun k j => h k (eS j)
  obtain ⟨hvS_pos, hvS_inj, hh_van, _, hhS_O, hhS_li, hhS_mono, hhS_span, hhS_greedy, hrieszS⟩ :=
    restrict_to_odd_supp (by omega) hδ_nn hv_pos hv_inj hce hh_O hh_li hh_mono hh_span hh_greedy hS_card
  change ∀ k : Fin 4, hS k ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)) at hhS_O
  change LinearIndependent ℚ (fun k => vecQ (hS k)) at hhS_li
  change ∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (hS k1) ≤ l1Weight (hS k2) at hhS_mono
  have hh_ext : ∀ k : Fin 4, h k = extendZeroEmb S hS_card (hS k) := fun k =>
    (extendZeroEmb_restrict hS_card (hh_van k)).symm
  have hdet_eq : ((Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ).det =
      ((Matrix.of fun k j => (hS k j : ℝ)) * (Matrix.of fun k j => (hS k j : ℝ))ᵀ).det := by
    have hgm_eq : ∀ {m : ℕ} (f : Fin 4 → Fin m → ℤ),
        (Matrix.of fun k i => (f k i : ℝ)) * (Matrix.of fun k i => (f k i : ℝ))ᵀ = gramMat (fun k i => (f k i : ℝ)) := by
      intro m f; ext a b; simp [gramMat, dotVec, Matrix.mul_apply]
    rw [hgm_eq h, hgm_eq hS]
    have h1 : (fun k i => (h k i : ℝ)) = (fun k i => (extendZeroEmb S hS_card (hS k) i : ℝ)) := by
      funext k i; rw [hh_ext k]
    rw [h1, gramMat_extendZeroEmb]
  have hh_liR : LinearIndependent ℝ (fun k i => (h k i : ℝ)) := linearIndependent_real_of_rat_fun hh_li
  have hh_orth : ∀ k : Fin 4, ∑ i : Fin 15, h k i * (v i : ℤ) = 0 := fun k =>
    (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2
  have hK4_pos : 0 < flagKSub 15 4 := flagKSub_pos (by omega)
  have hof_le132 : ((Matrix.of fun k j => (hS k j : ℝ)) * (Matrix.of fun k j => (hS k j : ℝ))ᵀ).det ≤ 132 →
      ((speedProd v : ℝ) ^ 2) * (H_schur * (flagKSub 15 4 : ℝ) / 132) ^ 15 < 1 := fun hle => by
    refine speed_product_bound_of_schur_and_flag (n := 15) (r := 4) (by omega) (by omega) (by omega)
      hv_pos hh_liR hh_orth hH_pos (Rat.cast_pos.mpr hK4_pos) (by norm_num : (0 : ℝ) < 132)
      hH_cert (by rw [hdet_eq]; exact hle) fun hq_pos hpw => ?_
    exact weighted_flag_bound_of_dual_sublattice_custom (n := 15) (r := 4) (by omega) (by omega) (by omega)
      hprev hv_pos hprim hce hq_pos hpw hh_liR hh_orth 0 (Nat.zero_le _) 0 (fun h => absurd h (lt_irrefl 0))
      (fun j => (flagC 15 j.1 : ℝ)) (fun j => Rat.cast_pos.mpr (hc_pos ⟨j.1, by omega⟩))
      (fun j hj => by
        have h := Rat.cast_le (K := ℝ).mpr (hc_ratio ⟨j.1, by omega⟩ (by dsimp only; have := j.2; omega))
        simpa [Rat.cast_mul, Rat.cast_div] using h)
      (fun r0 => Or.inl (by
        have h := prefSum_flagC 15 ⟨r0.1, by omega⟩
        unfold prefSum at h ⊢
        have heq : (∑ j : Fin 10, if j.1 ≤ r0.1 then (flagC 15 j.1 : ℝ) else 0) =
            ∑ j : Fin 14, if j.1 ≤ r0.1 then (flagC 15 j.1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩)
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun a _ b _ he => Fin.ext (by simpa using congrArg Fin.val he))
            (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [heq]; exact le_of_eq (by simpa using h)))
      |> fun hb => by
        have hprod : (∏ j : Fin 10, (flagC 15 j.1 : ℝ)) = (flagKSub 15 4 : ℝ) := by
          unfold flagKSub; rw [Rat.cast_prod]
        rwa [hprod] at hb
  obtain ⟨hw0, hw1⟩ := rank4_supp6_has_two_wt3 hvS_pos hvS_inj hhS_O hhS_li hhS_mono hhS_span hhS_greedy (by linarith) hrieszS
  have hwt35 : ∀ k : Fin 4, l1Weight (hS k) = 3 ∨ l1Weight (hS k) = 5 := fun k => by
    have hr := (Finset.mem_filter.mp (hhS_O k)).1
    have ho := (Finset.mem_filter.mp (hhS_O k)).2
    have hne : hS k ≠ 0 := fun h0 => by rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    have hge3 := l1Weight_ge_three_of_ne_zero hvS_inj hvS_pos hr hne
    have hle6 : l1Weight (hS k) ≤ 6 := l1Weight_le_n (mem_ternaryBox.mpr (mem_ternaryRels.mp hr).1)
    rcases ho with ⟨m, hm⟩; omega
  rcases hwt35 3 with hw3 | hw3
  · have hw2 : l1Weight (hS 2) = 3 := by
      have := hhS_mono 2 3 (by decide); have := hwt35 2; omega
    refine hof_le132 ?_
    have hgm : (Matrix.of fun k j => (hS k j : ℝ)) * (Matrix.of fun k j => (hS k j : ℝ))ᵀ = gramMat (fun k => vecR (hS k)) := by
      ext a b; simp [gramMat, dotVec, vecR, Matrix.mul_apply]
    rw [hgm]
    have hhad := gramMat_det_le_prod_normSq (fun k => vecR (hS k))
    rw [Fin.prod_univ_four] at hhad
    have hn : ∀ k : Fin 4, normSq (vecR (hS k)) = (l1Weight (hS k) : ℝ) := fun k =>
      normSq_vecR_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hhS_O k)).1).1)
    rw [hn 0, hn 1, hn 2, hn 3, hw0, hw1, hw2, hw3] at hhad; norm_num at hhad; linarith
  · rcases hwt35 2 with hw2 | hw2
    · exact hof_le132 (le_trans (gramDet_3335_le_126 hvS_pos (fun k => (Finset.mem_filter.mp (hhS_O k)).1) hw0 hw1 hw2 hw3) (by norm_num))
    · set D := ((Matrix.of fun k j => (hS k j : ℝ)) * (Matrix.of fun k j => (hS k j : ℝ))ᵀ).det
      by_cases hle132 : D ≤ 132
      · exact hof_le132 hle132
      · rcases (rank4_supp6_quad_classify hvS_pos hvS_inj hhS_O hhS_li hhS_span hhS_greedy
          hw0 hw1 (Or.inl hw2) hw3 hδ_nn hrieszS).2.2 hw2 hδ16 with hle132' |
          ⟨θS, h_extra, hhex_pos, hhex_half, hhex_ge, hgam_ge, hθS_orth, hθS_dist⟩
        · exact hof_le132 hle132'
        · -- Center point bound via `extendHalfEmb` + `weighted_flag_bound_of_dual_sublattice_center`!
          have hD_pos : 0 < D := by linarith
          let γ : ℚ := (4 * h_extra ^ 2 - flagB 15 9) / flagC 15 9
          have hγ_pos : 0 < γ := by
            have hR : (0 : ℝ) < (γ : ℝ) := lt_of_lt_of_le (by positivity) hgam_ge
            exact_mod_cast hR
          let θ : Fin 15 → ℝ := extendHalfEmb S hS_card θS
          have hθ_orth : ∀ k : Fin 4, ∑ i : Fin 15, (h k i : ℝ) * θ i = 0 := fun k => by
            have := extendHalfEmb_orth hS_card hθS_orth k
            rwa [← hh_ext k] at this
          have hθ_dist : ∀ i : Fin 15, (1 : ℝ) / ((15 : ℝ) + 1) + (h_extra : ℝ) ≤ distToInt (θ i) := by
            have h16 : (1 : ℝ) / ((15 : ℝ) + 1) + (h_extra : ℝ) = (1 : ℝ) / 16 + (h_extra : ℝ) := by norm_num
            rw [h16]; exact extendHalfEmb_dist hS_card hhex_half hθS_dist
          have hbound := speed_product_bound_of_schur_and_flag (n := 15) (r := 4) (by omega) (by omega) (by omega)
            hv_pos hh_liR hh_orth hH_pos (Rat.cast_pos.mpr (mul_pos hK4_pos hγ_pos)) hD_pos
            hH_cert (by rw [hdet_eq])
            (fun hq_pos hpw => weighted_flag_bound_of_dual_sublattice_center (n := 15) (r := 4) (by omega) (by omega) (by omega)
              hprev hc_pos hc_ratio hv_pos hprim hce hq_pos hpw hh_liR hh_orth h_extra hhex_pos hhex_ge θ hθ_orth hθ_dist)
          have hratio : H_schur * (flagKSub 15 4 : ℝ) / 132 ≤ H_schur * ((flagKSub 15 4 * γ : ℚ) : ℝ) / D := by
            have hKR : (0 : ℝ) < (flagKSub 15 4 : ℝ) := Rat.cast_pos.mpr hK4_pos
            rw [Rat.cast_mul, div_le_div_iff₀ (by norm_num) hD_pos]
            have h1 : D / 132 ≤ (γ : ℝ) := hgam_ge
            have h2 : D ≤ 132 * (γ : ℝ) := by linarith
            nlinarith [mul_pos hH_pos hKR]
          have hpow : (H_schur * (flagKSub 15 4 : ℝ) / 132) ^ 15 ≤
              (H_schur * ((flagKSub 15 4 * γ : ℚ) : ℝ) / D) ^ 15 :=
            pow_le_pow_left₀ (by have := Rat.cast_pos (K := ℝ).mpr hK4_pos; positivity) hratio 15
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) hbound

end SmallSupportBounds

section AssemblyAndPrimes

set_option maxRecDepth 16384

/-! ### Section 5: Support-Aware Certified DP, Unconditional Bounds (`k = 15..19`), and Tightened Prime Lists -/

/-- Full-row index Gram determinant bound from `exists_full_row_index_basis`:
`(a - 1)^r` if `a` is even, `a * (a - 2)^(r - 1)` if `a` is odd. -/
def gFull (r a : ℕ) : ℕ :=
  if a % 2 == 0 then (a - 1) ^ r else a * (a - 2) ^ (r - 1)

/-- Kernel-primitive `QPair` PAV pooling pass. -/
def pavMergeStepQP : List (QPair × QPair × List ℕ) → List (QPair × QPair × List ℕ) × Bool
  | [] => ([], false)
  | [x] => ([x], false)
  | (e1, w1, is1) :: (e2, w2, is2) :: rest =>
    if QPair.ltB (QPair.mul e2 w1) (QPair.mul e1 w2) then
      ((QPair.reduce (QPair.add e1 e2), QPair.reduce (QPair.add w1 w2), is1 ++ is2) :: rest, true)
    else
      let (rest', changed) := pavMergeStepQP ((e2, w2, is2) :: rest)
      ((e1, w1, is1) :: rest', changed)

/-- Iterated `QPair` PAV pooling with fuel. -/
def pavMergeLoopQP : ℕ → List (QPair × QPair × List ℕ) → List (QPair × QPair × List ℕ)
  | 0, bs => bs
  | fuel + 1, bs =>
    let (bs', changed) := pavMergeStepQP bs
    if changed then pavMergeLoopQP fuel bs' else bs'

/-- Kernel-computable `QPair` PAV increment sequence for support size `a`. -/
def pavSeqQP (n r a : ℕ) : List QPair :=
  let m := n - 1 - r
  if a ≤ r + 2 ∨ m == 0 ∨ r < 3 then
    (List.range m).map (fun j => QPair.reduce (QPair.flagCQP n j))
  else
    let F : ℕ → QPair := fun j =>
      if j == 0 then QPair.ofNat 0
      else if j < n + 2 - a then QPair.flagBQP n j
      else QPair.flagBQP n (j + 1)
    let init : List (QPair × QPair × List ℕ) :=
      (List.range m).map (fun i => (QPair.reduce (QPair.sub (F (i + 1)) (F i)), QPair.pow43 i, [i]))
    let merged := pavMergeLoopQP (m * m) init
    merged.flatMap (fun (se, sw, idxs) =>
      idxs.map (fun idx => QPair.reduce (QPair.mul (QPair.divPos se sw) (QPair.pow43 idx))))

/-- Reduced product of a `List QPair`. -/
def qpairListProd (l : List QPair) : QPair :=
  l.foldl (fun acc x => QPair.reduce (QPair.mul acc x)) (QPair.ofNat 1)

/-- Reduced sum of a `List QPair`. -/
def qpairListSum (l : List QPair) : QPair :=
  l.foldl (fun acc x => QPair.reduce (QPair.add acc x)) (QPair.ofNat 0)

/-- Kernel-computable `QPair` value of the PAV flag product `∏ d_i`. -/
def pavKSubQP (n r a : ℕ) : QPair := qpairListProd (pavSeqQP n r a)

/-- Pure-kernel `QPair` verifier for a PAV increment certificate `d`. -/
def checkPavSeqQP (n r a : ℕ) (d : List QPair) : Bool :=
  let m := n - 1 - r
  (d.length == m) &&
  d.all (fun x => decide (0 < x.den) && decide (0 < x.num)) &&
  (List.range (m - 1)).all (fun i =>
    QPair.leB (QPair.mul (QPair.mkQ 4 3) (d.getD i (QPair.ofNat 0))) (d.getD (i + 1) (QPair.ofNat 0))) &&
  (List.range m).all (fun r0 =>
    let s := qpairListSum (d.take (r0 + 1))
    QPair.leB s (QPair.flagBQP n (r0 + 1)) ||
    (decide (3 ≤ r) && decide (n + 1 ≤ r0 + a) && QPair.leB s (QPair.flagBQP n (r0 + 2))))

/-- Pure-kernel table checker for `Dlim r a` (`3 ≤ r ≤ 8`, `r + 1 ≤ a ≤ n`). -/
def checkDlimTableQP (n : ℕ) (Htab : ℕ → QPair) (cLo : QPair) (Dlim : ℕ → ℕ → ℕ) : Bool :=
  ([3, 4, 5, 6, 7, 8] : List ℕ).all fun r =>
    ((List.range (n - r)).map (fun i => r + 1 + i)).all fun a =>
      let D := Dlim r a
      decide (0 < D) &&
      checkPavSeqQP n r a (pavSeqQP n r a) &&
      QPair.leB (QPair.mul cLo (QPair.ofNat D)) (QPair.mul (Htab r) (pavKSubQP n r a)) &&
      (if r == 8 then decide (gFull 8 a ≤ D) else true)

/-- Support-aware odd-sequence checker at fixed support cardinality `a`. -/
def checkSeqSupp (n a : ℕ) (Dlim : ℕ → ℕ → ℕ) (dNum dDen : ℕ) (mod4_47 : Bool)
    (seq : List ℕ) (r prodSoFar : ℕ) : Bool :=
  if r == 0 then true
  else if r == 4 && (a == 5 || a == 6) then true
  else if a % 2 == 1 && decide (2 ≤ r) && listGetD seq (r - 2) 0 == a then true
  else if mod4_47 && r == 4 && a == 7 && !(listGetD seq 0 0 == 3 && listGetD seq 1 0 == 3) then true
  else if decide (3 ≤ r) && (decide (prodSoFar ≤ Dlim r a) || decide (gFull r a ≤ Dlim r a)) then true
  else
    let Dbase := fun k => Dlim k (k + 1)
    if decide (3 ≤ r) && (listGetD seq 0 0 == 3) && (listGetD seq 1 0 == 3) && (listGetD seq 2 0 == 3) then
      checkSeq333 a seq dNum dDen
    else if decide (3 ≤ r) && (listGetD seq 0 0 == 3) && (listGetD seq 1 0 == 3) && (listGetD seq 2 0 == 5) then
      (if decide (7 ≤ a) then checkSeq335 a seq dNum dDen else checkSeq335 n seq dNum dDen) ||
      checkSeqGen a seq Dbase dNum dDen
    else
      checkSeqGen a seq Dbase dNum dDen

/-- Recursive support-aware odd-only DP for fixed support size `a`. -/
def checkOddSupportAux (n a : ℕ) (Dlim : ℕ → ℕ → ℕ) (dNum dDen : ℕ) (mod4_47 : Bool)
    (seq : List ℕ) (r prodSoFar start : ℕ) : ℕ → Bool
  | 0 => checkSeqSupp n a Dlim dNum dDen mod4_47 seq r prodSoFar
  | rem + 1 =>
    if checkSeqSupp n a Dlim dNum dDen mod4_47 seq r prodSoFar then
      let nr := r + 1
      allOddFrom a start (fun s =>
        let np := prodSoFar * s
        if decide (3 ≤ nr) && decide (np ≤ Dlim nr (nr + 1)) then true
        else if a % 2 == 1 && s == a then
          checkSeqSupp n a Dlim dNum dDen mod4_47 (seq ++ [s]) nr np
        else
          checkOddSupportAux n a Dlim dNum dDen mod4_47 (seq ++ [s]) nr np s rem) 9
    else false

/-- Full support-aware odd-only DP across all `a ∈ [3..n]` and `R ∈ [1..min 7 (a-1)]`. -/
def checkOddSupport (n : ℕ) (Dlim : ℕ → ℕ → ℕ) (dNum dDen : ℕ) (mod4_47 : Bool) : Bool :=
  ((List.range (n - 2)).map (fun i => i + 3)).all fun a =>
    checkOddSupportAux n a Dlim dNum dDen mod4_47 [] 0 1 3 (min 7 (a - 1))

private theorem qpairListProd_fold_valid (l : List QPair) (init : QPair)
    (hi : init.valid) (hl : ∀ x ∈ l, x.valid) :
    (l.foldl (fun acc x => QPair.reduce (QPair.mul acc x)) init).valid := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    exact ih _ (QPair.reduce_valid (QPair.mul_valid hi (hl x List.mem_cons_self)))
      (fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem toRat_qpairListProd_fold (l : List QPair) (init : QPair)
    (hi : init.valid) (hl : ∀ x ∈ l, x.valid) :
    (l.foldl (fun acc x => QPair.reduce (QPair.mul acc x)) init).toRat =
      init.toRat * (l.map QPair.toRat).prod := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    have hx := hl x List.mem_cons_self
    have hm := QPair.mul_valid hi hx
    rw [List.foldl_cons, ih _ (QPair.reduce_valid hm) (fun y hy => hl y (List.mem_cons_of_mem x hy)),
      QPair.toRat_reduce hm, QPair.toRat_mul, List.map_cons, List.prod_cons, mul_assoc]

private theorem qpairListSum_fold_valid (l : List QPair) (init : QPair)
    (hi : init.valid) (hl : ∀ x ∈ l, x.valid) :
    (l.foldl (fun acc x => QPair.reduce (QPair.add acc x)) init).valid := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    exact ih _ (QPair.reduce_valid (QPair.add_valid hi (hl x List.mem_cons_self)))
      (fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem toRat_qpairListSum_fold (l : List QPair) (init : QPair)
    (hi : init.valid) (hl : ∀ x ∈ l, x.valid) :
    (l.foldl (fun acc x => QPair.reduce (QPair.add acc x)) init).toRat =
      init.toRat + (l.map QPair.toRat).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    have hx := hl x List.mem_cons_self
    have ha := QPair.add_valid hi hx
    rw [List.foldl_cons, ih _ (QPair.reduce_valid ha) (fun y hy => hl y (List.mem_cons_of_mem x hy)),
      QPair.toRat_reduce ha, QPair.toRat_add hi hx, List.map_cons, List.sum_cons, add_assoc]

private theorem qpairListProd_valid {l : List QPair} (hl : ∀ x ∈ l, x.valid) :
    (qpairListProd l).valid :=
  qpairListProd_fold_valid l (QPair.ofNat 1) (QPair.ofNat_valid 1) hl

private theorem toRat_qpairListProd {l : List QPair} (hl : ∀ x ∈ l, x.valid) :
    (qpairListProd l).toRat = (l.map QPair.toRat).prod := by
  unfold qpairListProd
  rw [toRat_qpairListProd_fold l (QPair.ofNat 1) (QPair.ofNat_valid 1) hl, QPair.toRat_ofNat]; simp

private theorem qpairListSum_valid {l : List QPair} (hl : ∀ x ∈ l, x.valid) :
    (qpairListSum l).valid :=
  qpairListSum_fold_valid l (QPair.ofNat 0) (QPair.ofNat_valid 0) hl

private theorem toRat_qpairListSum {l : List QPair} (hl : ∀ x ∈ l, x.valid) :
    (qpairListSum l).toRat = (l.map QPair.toRat).sum := by
  unfold qpairListSum
  rw [toRat_qpairListSum_fold l (QPair.ofNat 0) (QPair.ofNat_valid 0) hl, QPair.toRat_ofNat]; simp

/-- Soundness of `checkPavSeqQP`: extracts validity/positivity of `qpairListProd d` AND the
support-boosted flag bound `weighted_flag_bound_of_dual_sublattice_custom`. -/
theorem weighted_flag_bound_of_dual_sublattice_pavQP {n r a : ℕ} (hn : 3 ≤ n)
    (hr1 : 1 ≤ r) (hr_lt : r < n - 1)
    {d : List QPair} (hchk : checkPavSeqQP n r a d = true) :
    (qpairListProd d).valid ∧
    0 < (qpairListProd d).toRat ∧
    (∀ (_hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
      {v : Fin n → ℕ} (_hv_pos : ∀ i, 0 < v i) (_hprim : speedGcd v = 1) (_hce : ¬ HasLR v)
      {q : Fin n → ℝ} (_hq_pos : ∀ i, 0 < q i)
      (_hpw : ∀ i j, i ≠ j →
        q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2)
      {h : Fin r → Fin n → ℤ}
      (_hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
      (_hh_orth : ∀ k : Fin r, ∑ i : Fin n, h k i * (v i : ℤ) = 0)
      (_ha_supp : a ≤ (suppSub (Submodule.span ℚ (Set.range fun k i => (h k i : ℚ)))).card),
      (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * ((qpairListProd d).toRat : ℝ) <
        (((Matrix.of fun k i => (h k i : ℝ)) * Matrix.diagonal q) *
          (Matrix.of fun k i => (h k i : ℝ))ᵀ).det) := by
  let m := n - 1 - r
  unfold checkPavSeqQP at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨hlen, hpos⟩, hrat⟩, hpref⟩ := hchk
  have hd_val : ∀ x ∈ d, x.valid := fun x hx => (hpos x hx).1
  have hd_pos : ∀ x ∈ d, 0 < x.toRat := fun x hx => by
    unfold QPair.toRat
    exact div_pos (Int.cast_pos.mpr (hpos x hx).2) (Nat.cast_pos.mpr (hpos x hx).1)
  have hprod_val : (qpairListProd d).valid := qpairListProd_valid hd_val
  have hprod_pos : 0 < (qpairListProd d).toRat := by
    rw [toRat_qpairListProd hd_val]
    exact List.prod_pos fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hd_pos x hx
  refine ⟨hprod_val, hprod_pos, fun hprev v hv_pos hprim hce q hq_pos hpw h hh_li hh_orth ha_supp => ?_⟩
  let dq : List ℚ := d.map QPair.toRat
  have hdq_len : dq.length = m := by simp [dq, hlen, m]
  have hgetD_mem : ∀ i < m, d.getD i (QPair.ofNat 0) ∈ d := fun i hi => by
    have hlt : i < d.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hgetD_toRat : ∀ i < m, (d.getD i (QPair.ofNat 0)).toRat = dq.getD i 0 := fun i hi => by
    have hlt : i < d.length := by omega
    have hlt2 : i < dq.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2,
      Option.getD_some, dq, List.getElem_map]
  let d_cert : Fin m → ℝ := fun j => (dq.getD j.1 0 : ℝ)
  have hprod_eq : (∏ j : Fin m, d_cert j) = ((qpairListProd d).toRat : ℝ) := by
    rw [toRat_qpairListProd hd_val]
    have hq : (∏ j : Fin m, dq.getD j.1 0) = dq.prod := by
      have haux : ∀ (l : List ℚ), (∏ j : Fin l.length, l.getD j.1 0) = l.prod := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.length_cons, Fin.prod_univ_succ, List.prod_cons]
          simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, ih]
      have hcast : ∀ (a1 a2 : ℕ) (heq : a1 = a2) (f1 : Fin a1 → ℚ) (f2 : Fin a2 → ℚ),
          (∀ j : Fin a1, f1 j = f2 ⟨j.1, by omega⟩) → (∏ j, f1 j) = ∏ j, f2 j := by
        intro a1 a2 heq; subst heq; intro f1 f2 hf; exact Finset.prod_congr rfl fun j _ => hf j
      rw [← haux dq]
      exact hcast m dq.length hdq_len.symm _ _ (fun _ => rfl)
    dsimp only [d_cert]; rw [← hq, Rat.cast_prod]
  have hpref_eq : ∀ r0 : Fin m, prefSum d_cert r0.1 = ((qpairListSum (d.take (r0.1 + 1))).toRat : ℝ) := by
    intro r0
    have htake_val : ∀ x ∈ d.take (r0.1 + 1), x.valid := fun x hx => hd_val x (List.mem_of_mem_take hx)
    rw [toRat_qpairListSum htake_val, List.map_take]
    have hq : (∑ j : Fin m, if j.1 ≤ r0.1 then dq.getD j.1 0 else 0) = (dq.take (r0.1 + 1)).sum := by
      have haux : ∀ (l : List ℚ) (k : ℕ),
          (∑ j : Fin l.length, if j.1 ≤ k then l.getD j.1 0 else 0) = (l.take (k + 1)).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro k
          rw [List.length_cons, Fin.sum_univ_succ, List.take_succ_cons, List.sum_cons]
          simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
          congr 1
          cases k with
          | zero => simp
          | succ k' =>
            have hstep : ∀ j : Fin xs.length, (j.1 + 1 ≤ k' + 1 ↔ j.1 ≤ k') := fun _ => by omega
            simp_rw [hstep]; exact ih k'
      have hcast : ∀ (a1 a2 : ℕ) (heq : a1 = a2) (f1 : Fin a1 → ℚ) (f2 : Fin a2 → ℚ),
          (∀ j : Fin a1, f1 j = f2 ⟨j.1, by omega⟩) → (∑ j, f1 j) = ∑ j, f2 j := by
        intro a1 a2 heq; subst heq; intro f1 f2 hf; exact Finset.sum_congr rfl fun j _ => hf j
      rw [← haux dq r0.1]
      exact hcast m dq.length hdq_len.symm _ _ (fun _ => rfl)
    unfold prefSum d_cert
    rw [← hq, Rat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [← hprod_eq]
  exact weighted_flag_bound_of_dual_sublattice_custom hn hr1 hr_lt hprev hv_pos hprim hce
    hq_pos hpw hh_li hh_orth a ha_supp 0 (fun h0 => absurd h0 (lt_irrefl 0)) d_cert
    (fun j => by
      dsimp only [d_cert]; rw [← hgetD_toRat j.1 j.2]
      exact Rat.cast_pos.mpr (hd_pos _ (hgetD_mem j.1 j.2)))
    (fun j hj => by
      have h1 := hrat j.1 (by omega)
      have hv1 := hd_val _ (hgetD_mem j.1 j.2)
      have hv2 := hd_val _ (hgetD_mem (j.1 + 1) hj)
      have hleQ := (QPair.leB_iff (QPair.mul_valid (by decide : (QPair.mkQ 4 3).valid) hv1) hv2).mp h1
      rw [QPair.toRat_mul, QPair.toRat_mkQ, hgetD_toRat j.1 j.2, hgetD_toRat (j.1 + 1) hj] at hleQ
      have hR := Rat.cast_le (K := ℝ).mpr hleQ
      simpa [d_cert, Rat.cast_mul, Rat.cast_div] using hR)
    (fun r0 => by
      rw [hpref_eq r0]
      have htake_val : ∀ x ∈ d.take (r0.1 + 1), x.valid := fun x hx => hd_val x (List.mem_of_mem_take hx)
      have hs_val := qpairListSum_valid htake_val
      rcases hpref r0.1 r0.2 with h1 | ⟨⟨h2a, h2b⟩, h2c⟩
      · have hleQ := (QPair.leB_iff hs_val (QPair.flagBQP_valid (n := n) (r := r0.1 + 1) (by omega))).mp h1
        rw [QPair.toRat_flagBQP (by omega)] at hleQ
        exact Or.inl (Rat.cast_le.mpr hleQ)
      · have hleQ := (QPair.leB_iff hs_val (QPair.flagBQP_valid (n := n) (r := r0.1 + 2) (by omega))).mp h2c
        rw [QPair.toRat_flagBQP (by omega)] at hleQ
        exact Or.inr (Or.inl ⟨h2a, h2b, Rat.cast_le.mpr hleQ⟩))

/-- `checkPavSeqQP n r (r + 1) d = true` implies `checkPavSeqQP n r 0 d = true` (since `n + 1 ≤ r0 + (r + 1)`
is always false for `r0 < n - 1 - r`), so any rank-`r` sublattice gets the `a = r + 1` bound without
needing a lower bound on its support cardinality! -/
private theorem checkPavSeqQP_zero_of_succ {n r : ℕ} {d : List QPair}
    (hchk : checkPavSeqQP n r (r + 1) d = true) :
    checkPavSeqQP n r 0 d = true := by
  unfold checkPavSeqQP at hchk ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.or_eq_true] at hchk ⊢
  refine ⟨hchk.1, fun r0 hr0 => ?_⟩
  rcases hchk.2 r0 hr0 with h1 | ⟨⟨_, h2⟩, _⟩
  · exact Or.inl h1
  · omega

/-- A nonzero `ℝ`-linearly independent family `h : Fin R → Fin n → ℤ` (`1 ≤ R`) orthogonal to a
positive vector `v : Fin n → ℕ` has union support cardinality `R + 1 ≤ (suppSub (span_ℚ h)).card`. -/
private theorem rank_lt_suppSub_card {n R : ℕ} (hR1 : 1 ≤ R)
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i)
    {h : Fin R → Fin n → ℤ}
    (hh_li : LinearIndependent ℚ (fun k => vecQ (h k)))
    (hh_orth : ∀ k : Fin R, ∑ i : Fin n, h k i * (v i : ℤ) = 0) :
    R + 1 ≤ (suppSub (Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h k)))).card := by
  classical
  let U := Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h k))
  let S := suppSub U
  let a := S.card
  have hvan : ∀ u ∈ U, ∀ i ∉ S, u i = 0 := fun u hu i hi => by
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨u, hu, hne⟩⟩)
  let eS := S.orderEmbOfFin (rfl : S.card = a)
  let hSQ : Fin R → (Fin a → ℚ) := fun k j => vecQ (h k) (eS j)
  let vSQ : Fin a → ℚ := fun j => (v (eS j) : ℚ)
  have hhSQ_li : LinearIndependent ℚ hSQ := by
    rw [Fintype.linearIndependent_iff] at hh_li ⊢
    intro c hc k
    refine hh_li c ?_ k
    funext i
    by_cases hi : i ∈ S
    · let iso : Fin a ≃o S := S.orderIsoOfFin (rfl : S.card = a)
      have hj := congrFun hc (iso.symm ⟨i, hi⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hSQ] at hj ⊢
      have heq : eS (iso.symm ⟨i, hi⟩) = i := by
        change (iso (iso.symm ⟨i, hi⟩)).1 = i; simp
      rwa [heq] at hj
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Finset.sum_eq_zero fun k' _ => ?_
      rw [hvan (vecQ (h k')) (Submodule.subset_span (Set.mem_range_self k')) i hi, mul_zero]
  have hS_ne : S.Nonempty := by
    have h0ne : vecQ (h ⟨0, hR1⟩) ≠ 0 := hh_li.ne_zero ⟨0, hR1⟩
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, vecQ (h ⟨0, hR1⟩) i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact h0ne (funext hall)
    exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, ⟨vecQ (h ⟨0, hR1⟩), Submodule.subset_span (Set.mem_range_self _), hi0⟩⟩⟩
  let φ : (Fin a → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => ∑ j : Fin a, x j * vSQ j
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hφ_ne : φ vSQ ≠ 0 := by
    have ha_pos : 0 < a := Finset.card_pos.mpr hS_ne
    have hpos : (0 : ℚ) < ∑ j : Fin a, vSQ j * vSQ j :=
      Finset.sum_pos (fun j _ => mul_pos (Nat.cast_pos.mpr (hv_pos (eS j))) (Nat.cast_pos.mpr (hv_pos (eS j))))
        ⟨⟨0, ha_pos⟩, Finset.mem_univ _⟩
    exact ne_of_gt hpos
  have hker_dim : Module.finrank ℚ (LinearMap.ker φ) + 1 = a := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    have hsurj : Function.Surjective φ := fun q => ⟨(q / φ vSQ) • vSQ, by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφ_ne]⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    omega
  have hle_ker : Submodule.span ℚ (Set.range hSQ) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    change hSQ k ∈ LinearMap.ker φ
    rw [LinearMap.mem_ker]
    change ∑ j : Fin a, (h k (eS j) : ℚ) * (v (eS j) : ℚ) = 0
    have hsum_eq : ∑ j : Fin a, h k (eS j) * (v (eS j) : ℤ) = ∑ i : Fin n, h k i * (v i : ℤ) := by
      have hh_ext := extendZeroEmb_restrict (rfl : S.card = a)
        (fun i hi => by
          have hz := hvan (vecQ (h k)) (Submodule.subset_span (Set.mem_range_self k)) i hi
          exact Int.cast_eq_zero.mp hz)
      have := sum_mul_extendZeroEmb (rfl : S.card = a) (fun j => h k (eS j)) (fun i => (v i : ℤ))
      rw [hh_ext] at this; exact this.symm
    have hz : ((∑ j : Fin a, h k (eS j) * (v (eS j) : ℤ) : ℤ) : ℚ) = 0 := by
      rw [hsum_eq, hh_orth k]; norm_num
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hz
  have hR_le : R ≤ Module.finrank ℚ (LinearMap.ker φ) := by
    have h1 := Submodule.finrank_mono hle_ker
    rw [finrank_span_eq_card hhSQ_li, Fintype.card_fin] at h1
    exact h1
  change R + 1 ≤ a
  omega

/-- If `span_ℝ h' = span_ℝ h`, then `suppSub (span_ℚ h) ⊆ suppSub (span_ℚ h')`. -/
private theorem suppSub_subset_of_span_real_eq {n r : ℕ} {h h' : Fin r → Fin n → ℤ}
    (hspan : Submodule.span ℝ (Set.range fun k i => (h' k i : ℝ)) =
      Submodule.span ℝ (Set.range fun k i => (h k i : ℝ))) :
    suppSub (Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h k))) ⊆
      suppSub (Submodule.span ℚ (Set.range fun k : Fin r => vecQ (h' k))) := by
  classical
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  obtain ⟨u, hu, hui⟩ := hi'
  have hk_ex : ∃ k : Fin r, h k i ≠ 0 := by
    by_contra hall; push Not at hall
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨c, rfl⟩ := hu
    apply hui
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ]
    exact Finset.sum_eq_zero fun k _ => by simp [hall k]
  obtain ⟨k, hki⟩ := hk_ex
  have hk_in : (fun j => (h k j : ℝ)) ∈ Submodule.span ℝ (Set.range fun k' j => (h' k' j : ℝ)) := by
    rw [hspan]; exact Submodule.subset_span (Set.mem_range_self k)
  rw [Submodule.mem_span_range_iff_exists_fun] at hk_in
  obtain ⟨c, hc⟩ := hk_in
  have hk'_ex : ∃ k' : Fin r, h' k' i ≠ 0 := by
    by_contra hall; push Not at hall
    have hci := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci
    have h0 : ∑ k' : Fin r, c k' * (h' k' i : ℝ) = 0 := Finset.sum_eq_zero fun k' _ => by simp [hall k']
    rw [h0] at hci
    exact hki (Int.cast_eq_zero.mp hci.symm)
  obtain ⟨k', hk'i⟩ := hk'_ex
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    ⟨vecQ (h' k'), Submodule.subset_span (Set.mem_range_self k'), Int.cast_ne_zero.mpr hk'i⟩⟩

/-- **Master Soundness Theorem (`relation_rank_schur_bound_of_cert`):**
Combines all 5 Allikvere/Toner methods (Schur shape factor `H_{0,r}`, support-prefix PAV `γ(r,a)`,
full-row index `gFull(r,a)`, greedy at-most-one-full-odd, and `(4,5)/(4,6)`/`(4,7)` callbacks)
into a single unconditional speed-product bound `((speedProd v : ℚ) ^ 2) * cLo ^ n < 1`! -/
theorem relation_rank_schur_bound_of_cert {n : ℕ} (hn14 : 14 ≤ n) (hn18 : n ≤ 18)
    (Htab : ℕ → QPair)
    (hH_valid : ∀ r, 3 ≤ r → r ≤ 8 → (Htab r).valid ∧ 0 < (Htab r).num)
    (hH_cert : ∀ r, 3 ≤ r → r ≤ 8 →
      ∀ (u : Fin n → ℝ), u ⟨0, by omega⟩ = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
        ((Htab r).toRat : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
          (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), shapeQ (u ⟨r + 1 + j.1, by omega⟩))
    (cLo : QPair) (hcLo_val : cLo.valid) (hcLo_nn : 0 ≤ cLo.num)
    (Dlim : ℕ → ℕ → ℕ) (hDlim : checkDlimTableQP n Htab cLo Dlim = true)
    (dNum dDen : ℕ) (hden : 0 < dDen) (hd_pos : 0 < dNum)
    (hδ_ge : (dNum : ℝ) / (dDen : ℝ) ≤ rieszDelta n)
    (mod4_47 : Bool) (hmod4_47 : mod4_47 = true → (8956 : ℝ) / 1000 ≤ rieszDelta n)
    (hsupp_dp : checkOddSupport n Dlim dNum dDen mod4_47 = true)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    (h45 : ∀ (h : Fin 4 → Fin n → ℤ),
      (∀ k : Fin 4, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z))) →
      LinearIndependent ℚ (fun k => vecQ (h k)) →
      (∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2)) →
      (∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k))) →
      (∀ (j : Fin 4) (x : Fin n → ℤ),
        x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
        vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
        l1Weight (h j) ≤ l1Weight x) →
      (suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))).card = 5 →
      ((speedProd v : ℝ) ^ 2) * (cLo.toRat : ℝ) ^ n < 1)
    (h46 : ∀ (h : Fin 4 → Fin n → ℤ),
      (∀ k : Fin 4, h k ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z))) →
      LinearIndependent ℚ (fun k => vecQ (h k)) →
      (∀ k1 k2 : Fin 4, k1 ≤ k2 → l1Weight (h k1) ≤ l1Weight (h k2)) →
      (∀ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
        vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k))) →
      (∀ (j : Fin 4) (x : Fin n → ℤ),
        x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) →
        vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (h ⟨k.1, by omega⟩)) →
        l1Weight (h j) ≤ l1Weight x) →
      (suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))).card = 6 →
      ((speedProd v : ℝ) ^ 2) * (cLo.toRat : ℝ) ^ n < 1) :
    ((speedProd v : ℚ) ^ 2) * cLo.toRat ^ n < 1 := by
  classical
  have hgoal_of_R : ((speedProd v : ℝ) ^ 2) * (cLo.toRat : ℝ) ^ n < 1 →
      ((speedProd v : ℚ) ^ 2) * cLo.toRat ^ n < 1 := fun hR => by
    exact_mod_cast hR
  apply hgoal_of_R
  have hv_inj := injective_of_not_hasLR hprev hv_pos hce
  have hδ_pos : 0 < rieszDelta n := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hd_pos) (Nat.cast_pos.mpr hden)) hδ_ge
  have hδ_nn : 0 ≤ rieszDelta n := le_of_lt hδ_pos
  have hcLo_nnQ : (0 : ℚ) ≤ cLo.toRat := div_nonneg (by exact_mod_cast hcLo_nn) (Nat.cast_nonneg _)
  have hcLo_nnR : (0 : ℝ) ≤ (cLo.toRat : ℝ) := Rat.cast_nonneg.mpr hcLo_nnQ
  -- Unpack `checkDlimTableQP` for all `r ∈ [3..8]` and `a ∈ [r+1..n]`!
  have hDlim_spec : ∀ r a, 3 ≤ r → r ≤ 8 → r + 1 ≤ a → a ≤ n →
      0 < Dlim r a ∧
      checkPavSeqQP n r a (pavSeqQP n r a) = true ∧
      QPair.leB (QPair.mul cLo (QPair.ofNat (Dlim r a))) (QPair.mul (Htab r) (pavKSubQP n r a)) = true ∧
      (r = 8 → gFull 8 a ≤ Dlim 8 a) := by
    intro r a hr3 hr8 ha1 han
    unfold checkDlimTableQP at hDlim
    have hr_mem : r ∈ ([3, 4, 5, 6, 7, 8] : List ℕ) := by interval_cases r <;> simp
    have h1 := List.all_eq_true.mp hDlim r hr_mem
    have ha_mem : a ∈ (List.range (n - r)).map (fun i => r + 1 + i) :=
      List.mem_map.mpr ⟨a - (r + 1), List.mem_range.mpr (by omega), by omega⟩
    have h2 := List.all_eq_true.mp h1 a ha_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    refine ⟨h2.1.1.1, h2.1.1.2, h2.1.2, fun hr8eq => ?_⟩
    subst hr8eq; simpa using h2.2
  -- Helper: close the goal from any rank-`r` sublattice with support `≥ a` and `det ≤ Dlim r a`!
  have hclose_pav : ∀ (r a : ℕ) (_hr3 : 3 ≤ r) (_hr8 : r ≤ 8) (_ha1 : r + 1 ≤ a) (_han : a ≤ n)
      (g : Fin r → Fin n → ℤ),
      LinearIndependent ℝ (fun k i => (g k i : ℝ)) →
      (∀ k : Fin r, ∑ i : Fin n, g k i * (v i : ℤ) = 0) →
      (a = r + 1 ∨ a ≤ (suppSub (Submodule.span ℚ (Set.range fun k i => (g k i : ℚ)))).card) →
      ((Matrix.of fun k i => (g k i : ℝ)) * (Matrix.of fun k i => (g k i : ℝ))ᵀ).det ≤ (Dlim r a : ℝ) →
      ((speedProd v : ℝ) ^ 2) * (cLo.toRat : ℝ) ^ n < 1 := by
    intro r a hr3 hr8 ha1 han g hg_li hg_orth ha_or hdet
    obtain ⟨hD_pos, hchk_pav, hleB, _⟩ := hDlim_spec r a hr3 hr8 ha1 han
    have hH_val := hH_valid r hr3 hr8
    have hH_pos : (0 : ℝ) < ((Htab r).toRat : ℝ) := by
      exact Rat.cast_pos.mpr (div_pos (Int.cast_pos.mpr hH_val.2) (Nat.cast_pos.mpr hH_val.1))
    obtain ⟨hpav_val, hpav_pos, hpav_flag⟩ :=
      weighted_flag_bound_of_dual_sublattice_pavQP (n := n) (r := r) (a := a) (by omega) (by omega) (by omega) hchk_pav
    have hflag : ∀ {q : Fin n → ℝ}, (∀ i, 0 < q i) →
        (∀ i j, i ≠ j → q i * (v j : ℝ) ^ 2 + q j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2) →
        (∏ i : Fin n, q i) * (∑ i : Fin n, (v i : ℝ) ^ 2 / q i) * ((pavKSubQP n r a).toRat : ℝ) <
          (((Matrix.of fun k i => (g k i : ℝ)) * Matrix.diagonal q) *
            (Matrix.of fun k i => (g k i : ℝ))ᵀ).det := by
      intro q hq_pos hpw
      rcases ha_or with rfl | ha_supp
      · have hchk0 := checkPavSeqQP_zero_of_succ hchk_pav
        exact (weighted_flag_bound_of_dual_sublattice_pavQP (n := n) (r := r) (a := 0)
          (by omega) (by omega) (by omega) hchk0).2.2 hprev hv_pos hprim hce hq_pos hpw hg_li hg_orth (Nat.zero_le _)
      · exact hpav_flag hprev hv_pos hprim hce hq_pos hpw hg_li hg_orth ha_supp
    have hbound := speed_product_bound_of_schur_and_flag (n := n) (r := r) (by omega) (by omega) (by omega)
      hv_pos hg_li hg_orth hH_pos (Rat.cast_pos.mpr hpav_pos) (Nat.cast_pos.mpr hD_pos)
      (hH_cert r hr3 hr8) hdet hflag
    have hc_leQ : cLo.toRat ≤ (Htab r).toRat * (pavKSubQP n r a).toRat / (Dlim r a : ℚ) := by
      have hmul := (QPair.leB_iff (QPair.mul_valid hcLo_val (QPair.ofNat_valid _))
        (QPair.mul_valid hH_val.1 hpav_val)).mp hleB
      rw [QPair.toRat_mul, QPair.toRat_ofNat, QPair.toRat_mul] at hmul
      exact (le_div_iff₀ (Nat.cast_pos.mpr hD_pos)).mpr hmul
    have hc_leR : (cLo.toRat : ℝ) ≤ ((Htab r).toRat : ℝ) * ((pavKSubQP n r a).toRat : ℝ) / (Dlim r a : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr hc_leQ; push_cast at h'; exact h'
    have hpow := pow_le_pow_left₀ hcLo_nnR hc_leR n
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) hbound
  -- Extract the greedy odd basis `(R, h)` of `O(v)`!
  obtain ⟨R, h, hRn, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  have hh_rels : ∀ k : Fin R, h k ∈ ternaryRels v := fun k => (Finset.mem_filter.mp (hh_O k)).1
  have hh_odd : ∀ k : Fin R, Odd (l1Weight (h k)) := fun k => (Finset.mem_filter.mp (hh_O k)).2
  have hh_orth : ∀ k : Fin R, ∑ i : Fin n, h k i * (v i : ℤ) = 0 := fun k => (mem_ternaryRels.mp (hh_rels k)).2
  -- Case 1: `R = 0` is impossible (`0 < rieszDelta n`)!
  by_cases hR0 : R = 0
  · exfalso
    have hriesz := riesz_odd_sub_even_gt_delta (by omega) hv_pos hce
    have hO_empty : (ternaryRels v).filter (fun z => Odd (l1Weight z)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hsp := hh_span x hx
      have hbot : Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h k)) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro u hu
        rw [Submodule.mem_span_range_iff_exists_fun] at hu
        obtain ⟨c, rfl⟩ := hu; subst hR0; simp
      rw [hbot, Submodule.mem_bot] at hsp
      have hx0 : x = 0 := funext fun i => Int.cast_eq_zero.mp (congrFun hsp i)
      have ho := (Finset.mem_filter.mp hx).2
      rw [hx0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    have hE_nn : 0 ≤ ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
        (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x :=
      Finset.sum_nonneg fun x _ => by positivity
    rw [hO_empty, Finset.sum_empty] at hriesz; linarith
  -- Case 2: `8 ≤ R` closes unconditionally via `exists_full_row_index_basis` at `r = 8`!
  by_cases hR8 : 8 ≤ R
  · let h8 : Fin 8 → Fin n → ℤ := fun k => h ⟨k.1, by omega⟩
    have hh8_rels : ∀ k : Fin 8, h8 k ∈ ternaryRels v := fun k => hh_rels ⟨k.1, by omega⟩
    have hh8_odd : ∀ k : Fin 8, Odd (l1Weight (h8 k)) := fun k => hh_odd ⟨k.1, by omega⟩
    have hh8_liQ : LinearIndependent ℚ (fun k => vecQ (h8 k)) :=
      hh_li.comp (fun k : Fin 8 => (⟨k.1, by omega⟩ : Fin R))
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have hh8_liR : LinearIndependent ℝ (fun k i => (h8 k i : ℝ)) := linearIndependent_real_of_rat hh8_liQ
    have hh8_orth : ∀ k : Fin 8, ∑ i : Fin n, h8 k i * (v i : ℤ) = 0 := fun k => hh_orth ⟨k.1, by omega⟩
    let S8 := suppSub (Submodule.span ℚ (Set.range fun k : Fin 8 => vecQ (h8 k)))
    have ha8_ge9 : 9 ≤ S8.card := rank_lt_suppSub_card (by omega) hv_pos hh8_liQ hh8_orth
    have ha8_len : S8.card ≤ n := le_trans (Finset.card_le_univ S8) (by simp)
    have hsupp8 : ∀ k : Fin 8, ∀ i : Fin n, h8 k i ≠ 0 → i ∈ S8 := fun k i hne =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨vecQ (h8 k), Submodule.subset_span (Set.mem_range_self k), Int.cast_ne_zero.mpr hne⟩⟩
    obtain ⟨h8', hh8'_li, hh8'_orth, _, hspan8, hdet8⟩ :=
      exists_full_row_index_basis (by omega) hh8_rels hh8_odd hh8_liR (by omega) hsupp8
    have ha8_le_card : S8.card ≤ (suppSub (Submodule.span ℚ (Set.range fun k i => (h8' k i : ℚ)))).card :=
      Finset.card_le_card (suppSub_subset_of_span_real_eq hspan8)
    have hg8_le : gFull 8 S8.card ≤ Dlim 8 S8.card :=
      (hDlim_spec 8 S8.card (by omega) (by omega) ha8_ge9 ha8_len).2.2.2 rfl
    have hdet8' : ((Matrix.of fun k i => (h8' k i : ℝ)) * (Matrix.of fun k i => (h8' k i : ℝ))ᵀ).det ≤
        (Dlim 8 S8.card : ℝ) := by
      refine le_trans hdet8 ?_
      have hg_eq : (if Even S8.card then ((S8.card - 1 : ℕ) ^ 8 : ℝ)
          else ((S8.card : ℝ) * ((S8.card - 2 : ℕ) ^ (8 - 1) : ℝ))) = (gFull 8 S8.card : ℝ) := by
        unfold gFull
        by_cases hev : Even S8.card
        · have hm : (S8.card % 2 == 0) = true := beq_iff_eq.mpr (Nat.even_iff.mp hev)
          simp [hev, hm]
        · have hm : (S8.card % 2 == 0) = false := beq_false_of_ne (fun hm => hev (Nat.even_iff.mpr hm))
          simp [hev, hm]
      rw [hg_eq]; exact_mod_cast hg8_le
    exact hclose_pav 8 S8.card (by omega) (by omega) ha8_ge9 ha8_len h8' hh8'_li hh8'_orth (Or.inr ha8_le_card) hdet8'
  -- Case 3: `1 ≤ R ≤ 7`!
  have hR1 : 1 ≤ R := by omega
  have hR7 : R ≤ 7 := by omega
  set S := suppSub (Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h k)))
  set a := S.card
  have ha_ge : R + 1 ≤ a := rank_lt_suppSub_card hR1 hv_pos hh_li hh_orth
  have ha_ge3 : 3 ≤ a := by
    have h0ne : h ⟨0, hR1⟩ ≠ 0 := by
      intro h0; have ho := hh_odd ⟨0, hR1⟩; rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    have hw3 := l1Weight_ge_three_of_ne_zero hv_inj hv_pos (hh_rels ⟨0, hR1⟩) h0ne
    have hsub : supp (h ⟨0, hR1⟩) ⊆ S := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        ⟨vecQ (h ⟨0, hR1⟩), Submodule.subset_span (Set.mem_range_self _), Int.cast_ne_zero.mpr (Finset.mem_filter.mp hi).2⟩⟩
    have hc := Finset.card_le_card hsub
    rw [supp_card_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels ⟨0, hR1⟩)).1)] at hc
    omega
  have ha_len : a ≤ n := le_trans (Finset.card_le_univ S) (by simp)
  -- Dispatch special `(4, 5)` and `(4, 6)` cases via callbacks `h45` and `h46`!
  by_cases h45c : R = 4 ∧ a = 5
  · rcases h45c with ⟨rfl, ha5⟩
    exact h45 h hh_O hh_li hh_mono hh_span hh_greedy ha5
  by_cases h46c : R = 4 ∧ a = 6
  · rcases h46c with ⟨rfl, ha6⟩
    exact h46 h hh_O hh_li hh_mono hh_span hh_greedy ha6
  -- Otherwise assume `1 ≤ (speedProd v : ℝ)^2 * (cLo.toRat : ℝ)^n` for contradiction!
  by_contra hnot_lt; push Not at hnot_lt
  have hS_card : S.card = a := rfl
  let eS := S.orderEmbOfFin hS_card
  let vS : Fin a → ℕ := fun j => v (eS j)
  let hS : Fin R → Fin a → ℤ := fun k j => h k (eS j)
  obtain ⟨hvS_pos, hvS_inj, hh_van, hh_wt, hhS_O, hhS_li, hhS_mono, hhS_span, hhS_greedy, hrieszS⟩ :=
    restrict_to_odd_supp (by omega) hδ_nn hv_pos hv_inj hce hh_O hh_li hh_mono hh_span hh_greedy hS_card
  change ∀ j, 0 < vS j at hvS_pos
  change Function.Injective vS at hvS_inj
  change ∀ k, l1Weight (hS k) = l1Weight (h k) at hh_wt
  change ∀ k, hS k ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)) at hhS_O
  change LinearIndependent ℚ (fun k => vecQ (hS k)) at hhS_li
  change ∀ k1 k2, k1 ≤ k2 → l1Weight (hS k1) ≤ l1Weight (hS k2) at hhS_mono
  change ∀ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)),
    vecQ x ∈ Submodule.span ℚ (Set.range fun k : Fin R => vecQ (hS k)) at hhS_span
  change ∀ (j : Fin R) (x : Fin a → ℤ),
    x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)) →
    vecQ x ∉ Submodule.span ℚ (Set.range fun k : Fin j.1 => vecQ (hS ⟨k.1, by omega⟩)) →
    l1Weight (hS j) ≤ l1Weight x at hhS_greedy
  change rieszDelta n <
    (∑ x ∈ (ternaryRels vS).filter (fun z => Odd (l1Weight z)),
      (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
    (∑ x ∈ (ternaryRels vS).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
      (rieszDelta n + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) at hrieszS
  -- Any rank-`r` (`3 ≤ r ≤ 8`) ternary sublattice on `vS` must have `det > Dlim r (r + 1)`!
  have hno_det_base : ∀ (r : ℕ), 3 ≤ r → r ≤ 8 →
      ∀ (g : Fin r → Fin a → ℤ), (∀ k, g k ∈ ternaryRels vS) →
        LinearIndependent ℝ (fun k => vecR (g k)) →
        ((Dlim r (r + 1) : ℕ) : ℝ) < (gramMat (fun k => vecR (g k))).det := by
    intro r hr3 hr8 g hg_rels hg_li
    by_contra hle; push Not at hle
    let gext : Fin r → Fin n → ℤ := fun k => extendZeroEmb S hS_card (g k)
    have hgext_li : LinearIndependent ℝ (fun k i => (gext k i : ℝ)) :=
      linearIndependent_extendZeroEmb hS_card hg_li
    have hgext_orth : ∀ k : Fin r, ∑ i : Fin n, gext k i * (v i : ℤ) = 0 := fun k => by
      dsimp only [gext]; rw [sum_mul_extendZeroEmb]
      exact (mem_ternaryRels.mp (hg_rels k)).2
    have hdet_le : ((Matrix.of fun k i => (gext k i : ℝ)) * (Matrix.of fun k i => (gext k i : ℝ))ᵀ).det ≤
        (Dlim r (r + 1) : ℝ) := by
      have hgm : (Matrix.of fun k i => (gext k i : ℝ)) * (Matrix.of fun k i => (gext k i : ℝ))ᵀ =
          gramMat (fun k => vecR (g k)) := by
        have h1 : (Matrix.of fun k i => (gext k i : ℝ)) * (Matrix.of fun k i => (gext k i : ℝ))ᵀ =
            gramMat (fun k i => (gext k i : ℝ)) := by ext x y; simp [gramMat, dotVec, Matrix.mul_apply]
        rw [h1]; exact gramMat_extendZeroEmb hS_card g
      rw [hgm]; exact hle
    have hlt := hclose_pav r (r + 1) hr3 hr8 (le_refl _) (by omega) gext hgext_li hgext_orth (Or.inl rfl) hdet_le
    linarith
  -- Prefix Hadamard products for `3 ≤ r ≤ R` must exceed `Dlim r (r + 1)`!
  have hpref_gt : ∀ (r : ℕ), 3 ≤ r → (hrR : r ≤ R) →
      Dlim r (r + 1) < ∏ k : Fin r, l1Weight (hS ⟨k.1, by omega⟩) := by
    intro r hr3 hrR
    let g : Fin r → Fin a → ℤ := fun k => hS ⟨k.1, by omega⟩
    have hg_rels : ∀ k : Fin r, g k ∈ ternaryRels vS := fun k => (Finset.mem_filter.mp (hhS_O ⟨k.1, by omega⟩)).1
    have hg_liQ : LinearIndependent ℚ (fun k => vecQ (g k)) :=
      hhS_li.comp (fun k : Fin r => (⟨k.1, by omega⟩ : Fin R))
        (fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy))
    have hg_liR : LinearIndependent ℝ (fun k => vecR (g k)) := linearIndependent_real_of_rat hg_liQ
    have hgt := hno_det_base r hr3 (by omega) g hg_rels hg_liR
    have hhad := gramMat_det_le_prod_normSq (fun k => vecR (g k))
    have hprod_eq : ∏ k : Fin r, normSq (vecR (g k)) = ((∏ k : Fin r, l1Weight (hS ⟨k.1, by omega⟩) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun k _ =>
        normSq_vecR_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hg_rels k)).1)
    rw [hprod_eq] at hhad
    have hltR : ((Dlim r (r + 1) : ℕ) : ℝ) < ((∏ k : Fin r, l1Weight (hS ⟨k.1, by omega⟩) : ℕ) : ℝ) :=
      lt_of_lt_of_le hgt hhad
    exact_mod_cast hltR
  -- Walk `checkOddSupportAux` along `seq = List.ofFn (fun k : Fin R => l1Weight (hS k))`!
  have haux_a : checkOddSupportAux n a Dlim dNum dDen mod4_47 [] 0 1 3 (min 7 (a - 1)) = true := by
    unfold checkOddSupport at hsupp_dp
    have ha_mem : a ∈ (List.range (n - 2)).map (fun i => i + 3) :=
      List.mem_map.mpr ⟨a - 3, List.mem_range.mpr (by omega), by omega⟩
    exact List.all_eq_true.mp hsupp_dp a ha_mem
  have hhS_wt_le : ∀ k : Fin R, l1Weight (hS k) ≤ a := fun k =>
    l1Weight_le_n (mem_ternaryBox.mpr (mem_ternaryRels.mp (Finset.mem_filter.mp (hhS_O k)).1).1)
  have hhS_wt_ge3 : ∀ k : Fin R, 3 ≤ l1Weight (hS k) := fun k => by
    have hr := (Finset.mem_filter.mp (hhS_O k)).1
    have ho := (Finset.mem_filter.mp (hhS_O k)).2
    have hne : hS k ≠ 0 := fun h0 => by rw [h0, l1Weight_zero] at ho; exact Nat.not_odd_zero ho
    exact l1Weight_ge_three_of_ne_zero hvS_inj hvS_pos hr hne
  have hodd_strict : ∀ (k : Fin R), a % 2 = 1 → k.1 + 1 < R → l1Weight (hS k) < a := by
    intro k ha_odd hklt
    have hR2 : 2 ≤ R := by omega
    have hle := greedy_at_most_one_full_odd hR2 hv_pos hv_inj hh_rels hh_odd hh_li hh_mono hh_greedy
      (Nat.odd_iff.mpr ha_odd) (fun k' i hne => by by_contra hni; exact hne (hh_van k' i hni))
    have hmono := hhS_mono k ⟨R - 2, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
    rw [hh_wt ⟨R - 2, by omega⟩] at hmono
    omega
  let seq := List.ofFn (fun k : Fin R => l1Weight (hS k))
  let maxR := min 7 (a - 1)
  have hR_le_maxR : R ≤ maxR := by dsimp [maxR]; omega
  -- Induction proves `checkOddSupportAux ... (seq.take k) k (∏_{j<k} w_j) start (maxR - k) = true`
  -- for all `k < R` (and at `k = R`, `checkSeqSupp ... seq R (∏ w_j) = true`)!
  have hwalk_lt : ∀ k (hk : k < R),
      checkOddSupportAux n a Dlim dNum dDen mod4_47 (seq.take k) k
        (∏ j : Fin k, l1Weight (hS ⟨j.1, by omega⟩))
        (if hk0 : k = 0 then 3 else l1Weight (hS ⟨k - 1, by omega⟩))
        (maxR - k) = true := by
    intro k
    induction k with
    | zero => intro _; simpa [maxR] using haux_a
    | succ k ih =>
      intro hk
      have hprev_k := ih (by omega)
      have hrem_eq : maxR - k = (maxR - (k + 1)) + 1 := by omega
      rw [hrem_eq] at hprev_k
      unfold checkOddSupportAux at hprev_k
      cases hcs : checkSeqSupp n a Dlim dNum dDen mod4_47 (seq.take k) k (∏ j : Fin k, l1Weight (hS ⟨j.1, by omega⟩))
      · simp [hcs] at hprev_k
      · simp only [hcs, ↓reduceIte] at hprev_k
        let start := if hk0 : k = 0 then 3 else l1Weight (hS ⟨k - 1, by omega⟩)
        let sk := l1Weight (hS ⟨k, by omega⟩)
        have hstart_odd : start % 2 = 1 := by
          dsimp only [start]; split_ifs with hk0
          · rfl
          · exact Nat.odd_iff.mp (Finset.mem_filter.mp (hhS_O ⟨k - 1, by omega⟩)).2
        have hstart_ge3 : 3 ≤ start := by
          dsimp only [start]; split_ifs with hk0
          · exact le_rfl
          · exact hhS_wt_ge3 ⟨k - 1, by omega⟩
        have hsk_ge : start ≤ sk := by
          dsimp only [start, sk]; split_ifs with hk0
          · exact hhS_wt_ge3 ⟨k, by omega⟩
          · exact hhS_mono ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
        have hsk_le : sk ≤ a := hhS_wt_le ⟨k, by omega⟩
        have hsk_odd : sk % 2 = start % 2 := by
          rw [hstart_odd]; exact Nat.odd_iff.mp (Finset.mem_filter.mp (hhS_O ⟨k, by omega⟩)).2
        have hstep := allOddFrom_spec a start _ 9 hprev_k sk hsk_ge hsk_le hsk_odd (by omega)
        have hprod_succ : (∏ j : Fin k, l1Weight (hS ⟨j.1, by omega⟩)) * sk =
            ∏ j : Fin (k + 1), l1Weight (hS ⟨j.1, by omega⟩) := by
          rw [Fin.prod_univ_castSucc]; rfl
        have htake_succ : seq.take k ++ [sk] = seq.take (k + 1) := by
          have hlen : seq.length = R := List.length_ofFn
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega : k < seq.length)]
          simp [seq, sk]
        rw [hprod_succ, htake_succ] at hstep
        have hnot_prune : ¬ (3 ≤ k + 1 ∧ ∏ j : Fin (k + 1), l1Weight (hS ⟨j.1, by omega⟩) ≤ Dlim (k + 1) (k + 1 + 1)) := by
          rintro ⟨h3, hle⟩; have := hpref_gt (k + 1) h3 (by omega); omega
        have hnot_full : ¬ (a % 2 = 1 ∧ sk = a) := by
          rintro ⟨ha_odd, heq⟩; have := hodd_strict ⟨k, by omega⟩ ha_odd (by omega); omega
        have hb1 : (decide (3 ≤ k + 1) && decide (∏ j : Fin (k + 1), l1Weight (hS ⟨j.1, by omega⟩) ≤ Dlim (k + 1) (k + 1 + 1))) = false := by
          cases h : (decide (3 ≤ k + 1) && decide (∏ j : Fin (k + 1), l1Weight (hS ⟨j.1, by omega⟩) ≤ Dlim (k + 1) (k + 1 + 1)))
          · rfl
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hnot_prune
        have hb2 : ((a % 2 == 1) && (sk == a)) = false := by
          cases h : ((a % 2 == 1) && (sk == a))
          · rfl
          · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h hnot_full
        simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hstep
        simpa [sk] using hstep
  have hchk_final : checkSeqSupp n a Dlim dNum dDen mod4_47 seq R (∏ j : Fin R, l1Weight (hS j)) = true := by
    let k := R - 1
    have hk_lt : k < R := by omega
    have hprev_k := hwalk_lt k hk_lt
    have hrem_eq : maxR - k = (maxR - R) + 1 := by omega
    rw [hrem_eq] at hprev_k
    unfold checkOddSupportAux at hprev_k
    cases hcs : checkSeqSupp n a Dlim dNum dDen mod4_47 (seq.take k) k (∏ j : Fin k, l1Weight (hS ⟨j.1, by omega⟩))
    · simp [hcs] at hprev_k
    · simp only [hcs, ↓reduceIte] at hprev_k
      let start := if hk0 : k = 0 then 3 else l1Weight (hS ⟨k - 1, by omega⟩)
      let sk := l1Weight (hS ⟨k, by omega⟩)
      have hstart_odd : start % 2 = 1 := by
        dsimp only [start]; split_ifs with hk0
        · rfl
        · exact Nat.odd_iff.mp (Finset.mem_filter.mp (hhS_O ⟨k - 1, by omega⟩)).2
      have hstart_ge3 : 3 ≤ start := by
        dsimp only [start]; split_ifs with hk0
        · exact le_rfl
        · exact hhS_wt_ge3 ⟨k - 1, by omega⟩
      have hsk_ge : start ≤ sk := by
        dsimp only [start, sk]; split_ifs with hk0
        · exact hhS_wt_ge3 ⟨k, by omega⟩
        · exact hhS_mono ⟨k - 1, by omega⟩ ⟨k, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      have hsk_le : sk ≤ a := hhS_wt_le ⟨k, by omega⟩
      have hsk_odd : sk % 2 = start % 2 := by
        rw [hstart_odd]; exact Nat.odd_iff.mp (Finset.mem_filter.mp (hhS_O ⟨k, by omega⟩)).2
      have hstep := allOddFrom_spec a start _ 9 hprev_k sk hsk_ge hsk_le hsk_odd (by omega)
      have hprod_R : (∏ j : Fin k, l1Weight (hS ⟨j.1, by omega⟩)) * sk = ∏ j : Fin R, l1Weight (hS j) := by
        have hcast : ∀ (m : ℕ) (hm : m = R),
            ∏ j : Fin m, l1Weight (hS ⟨j.1, by omega⟩) = ∏ j : Fin R, l1Weight (hS j) := by
          rintro _ rfl; rfl
        rw [← hcast (k + 1) (by omega), Fin.prod_univ_castSucc]; rfl
      have htake_R : seq.take k ++ [sk] = seq := by
        have hlen : seq.length = R := List.length_ofFn
        have h1 : seq.take k ++ [sk] = seq.take (k + 1) := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega : k < seq.length)]
          simp [seq, sk]
        rw [h1, show k + 1 = R by omega, ← hlen, List.take_length]
      have hkr : k + 1 = R := by omega
      rw [hprod_R, htake_R, hkr] at hstep
      have hnot_prune : ¬ (3 ≤ R ∧ ∏ j : Fin R, l1Weight (hS j) ≤ Dlim R (R + 1)) := by
        rintro ⟨h3, hle⟩
        have hgt := hpref_gt R h3 le_rfl
        change Dlim R (R + 1) < ∏ j : Fin R, l1Weight (hS j) at hgt
        omega
      have hb1 : (decide (3 ≤ R) && decide (∏ j : Fin R, l1Weight (hS j) ≤ Dlim R (R + 1))) = false := by
        cases h : (decide (3 ≤ R) && decide (∏ j : Fin R, l1Weight (hS j) ≤ Dlim R (R + 1)))
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hnot_prune
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hfull : ((a % 2 == 1) && (sk == a)) = true
      · simp only [hfull, ↓reduceIte] at hstep; exact hstep
      · simp only [hfull, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hrem : maxR - R with
        | zero => rw [hrem] at hstep; exact hstep
        | succ m =>
          rw [hrem] at hstep; unfold checkOddSupportAux at hstep
          cases hcs2 : checkSeqSupp n a Dlim dNum dDen mod4_47 seq R (∏ j : Fin R, l1Weight (hS j))
          · simp [hcs2] at hstep
          · rfl
  -- Now unpack `hchk_final`! None of the skip/prune branches can fire!
  unfold checkSeqSupp at hchk_final
  have hb_r0 : (R == 0) = false := beq_false_of_ne (by omega)
  have hb_456 : ((R == 4) && ((a == 5) || (a == 6))) = false := by
    cases h : ((R == 4) && ((a == 5) || (a == 6)))
    · rfl
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with ⟨hR4, ha5 | ha6⟩
      · exact absurd ⟨hR4, ha5⟩ h45c
      · exact absurd ⟨hR4, ha6⟩ h46c
  have hb_odd2 : ((a % 2 == 1) && decide (2 ≤ R) && (listGetD seq (R - 2) 0 == a)) = false := by
    cases h : ((a % 2 == 1) && decide (2 ≤ R) && (listGetD seq (R - 2) 0 == a))
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have hget : listGetD seq (R - 2) 0 = l1Weight (hS ⟨R - 2, by omega⟩) :=
        listGetD_ofFn (fun k : Fin R => l1Weight (hS k)) (by omega)
      have hlt := hodd_strict ⟨R - 2, by omega⟩ h.1.1 (by dsimp only; omega)
      omega
  have hb_mod4 : (mod4_47 && (R == 4) && (a == 7) && !(listGetD seq 0 0 == 3 && listGetD seq 1 0 == 3)) = false := by
    cases h : (mod4_47 && (R == 4) && (a == 7) && !(listGetD seq 0 0 == 3 && listGetD seq 1 0 == 3))
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
      rcases h with ⟨⟨⟨hm4, hR4⟩, ha7⟩, hne33⟩
      subst hR4
      have hS7 : S.card = 7 := hS_card.trans ha7
      obtain ⟨hvS7_pos, hvS7_inj, _, hh7_wt, hhS7_O, hhS7_li, hhS7_mono, hhS7_span, hhS7_greedy, hrieszS7⟩ :=
        restrict_to_odd_supp (by omega) hδ_nn hv_pos hv_inj hce hh_O hh_li hh_mono hh_span hh_greedy hS7
      have h33 := rank4_supp7_has_two_wt3_eighteen hvS7_pos hvS7_inj hhS7_O hhS7_li hhS7_mono hhS7_span hhS7_greedy
        (hmod4_47 hm4) hrieszS7
      have g0 : listGetD seq 0 0 = l1Weight (hS 0) := listGetD_ofFn (fun k : Fin 4 => l1Weight (hS k)) (by omega)
      have g1 : listGetD seq 1 0 = l1Weight (hS 1) := listGetD_ofFn (fun k : Fin 4 => l1Weight (hS k)) (by omega)
      have hw0 : l1Weight (hS 0) = 3 := by rw [hh_wt 0, ← hh7_wt 0]; exact h33.1
      have hw1 : l1Weight (hS 1) = 3 := by rw [hh_wt 1, ← hh7_wt 1]; exact h33.2
      rcases hne33 with h0 | h1 <;> omega
  have hb_det : (decide (3 ≤ R) && (decide (∏ j : Fin R, l1Weight (hS j) ≤ Dlim R a) || decide (gFull R a ≤ Dlim R a))) = false := by
    cases h : (decide (3 ≤ R) && (decide (∏ j : Fin R, l1Weight (hS j) ≤ Dlim R a) || decide (gFull R a ≤ Dlim R a)))
    · rfl
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hR3, hprod_le | hg_le⟩
      · -- Hadamard on `h` directly gives `det ≤ ∏ w_j ≤ Dlim R a`!
        have hliR : LinearIndependent ℝ (fun k i => (h k i : ℝ)) := linearIndependent_real_of_rat hh_li
        have hdet : ((Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ).det ≤ (Dlim R a : ℝ) := by
          have hgm : (Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ = gramMat (fun k => vecR (h k)) := by
            ext x y; simp [gramMat, dotVec, vecR, Matrix.mul_apply]
          rw [hgm]
          have hhad := gramMat_det_le_prod_normSq (fun k => vecR (h k))
          have hpeq : ∏ k : Fin R, normSq (vecR (h k)) = ((∏ k : Fin R, l1Weight (hS k) : ℕ) : ℝ) := by
            rw [Nat.cast_prod]
            refine Finset.prod_congr rfl fun k _ => by
              rw [normSq_vecR_eq_l1Weight (mem_ternaryBox.mpr (mem_ternaryRels.mp (hh_rels k)).1), hh_wt k]
          rw [hpeq] at hhad
          exact le_trans hhad (by exact_mod_cast hprod_le)
        have hlt := hclose_pav R a hR3 (by omega) ha_ge ha_len h hliR hh_orth (Or.inr le_rfl) hdet
        linarith
      · -- `exists_full_row_index_basis` on `h` gives `det ≤ gFull R a ≤ Dlim R a`!
        have hliR : LinearIndependent ℝ (fun k i => (h k i : ℝ)) := linearIndependent_real_of_rat hh_li
        have hsupp : ∀ k : Fin R, ∀ i : Fin n, h k i ≠ 0 → i ∈ S := fun k i hne => by
          by_contra hni; exact hne (hh_van k i hni)
        obtain ⟨h', hh'_li, hh'_orth, _, hspan', hdet'⟩ :=
          exists_full_row_index_basis hR1 hh_rels hh_odd hliR ha_ge3 hsupp
        have ha_le' : a ≤ (suppSub (Submodule.span ℚ (Set.range fun k i => (h' k i : ℚ)))).card :=
          Finset.card_le_card (suppSub_subset_of_span_real_eq hspan')
        have hdet_le : ((Matrix.of fun k i => (h' k i : ℝ)) * (Matrix.of fun k i => (h' k i : ℝ))ᵀ).det ≤ (Dlim R a : ℝ) := by
          refine le_trans hdet' ?_
          have hg_eq : (if Even S.card then ((S.card - 1 : ℕ) ^ R : ℝ)
              else ((S.card : ℝ) * ((S.card - 2 : ℕ) ^ (R - 1) : ℝ))) = (gFull R a : ℝ) := by
            unfold gFull
            by_cases hev : Even a
            · have hm : (a % 2 == 0) = true := beq_iff_eq.mpr (Nat.even_iff.mp hev)
              simp [hS_card, hev, hm]
            · have hm : (a % 2 == 0) = false := beq_false_of_ne (fun hm => hev (Nat.even_iff.mpr hm))
              simp [hS_card, hev, hm]
          rw [hg_eq]; exact_mod_cast hg_le
        have hlt := hclose_pav R a hR3 (by omega) ha_ge ha_len h' hh'_li hh'_orth (Or.inr ha_le') hdet_le
        linarith
  simp only [hb_r0, hb_456, hb_odd2, hb_mod4, hb_det, Bool.false_eq_true, ↓reduceIte] at hchk_final
  -- Now `hchk_final` is the Riesz contradiction (`checkSeq333` / `checkSeq335` / `checkSeqGen`)!
  let Dbase : ℕ → ℕ := fun k => Dlim k (k + 1)
  have hgen_contra : checkSeqGen a seq Dbase dNum dDen = true → False := fun hcg => by
    have hle := checkSeqGen_sound (R := R) (n := a) (by omega) hR1 (by omega) (by omega)
      hvS_pos hvS_inj hhS_O hhS_li hhS_mono hhS_span hhS_greedy Dbase hno_det_base hden hδ_nn hδ_ge hcg
    linarith
  cases h333 : (decide (3 ≤ R) && (listGetD seq 0 0 == 3) && (listGetD seq 1 0 == 3) && (listGetD seq 2 0 == 3)) with
  | true =>
    rw [h333] at hchk_final; simp only [↓reduceIte] at hchk_final
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h333
    obtain ⟨⟨⟨hR3, hg0⟩, hg1⟩, hg2⟩ := h333
    have h333S : l1Weight (hS ⟨0, by omega⟩) = 3 ∧ l1Weight (hS ⟨1, by omega⟩) = 3 ∧ l1Weight (hS ⟨2, by omega⟩) = 3 := by
      have g0 := listGetD_ofFn (d := 0) (fun k : Fin R => l1Weight (hS k)) (show 0 < R by omega)
      have g1 := listGetD_ofFn (d := 0) (fun k : Fin R => l1Weight (hS k)) (show 1 < R by omega)
      have g2 := listGetD_ofFn (d := 0) (fun k : Fin R => l1Weight (hS k)) (show 2 < R by omega)
      exact ⟨g0.symm.trans hg0, g1.symm.trans hg1, g2.symm.trans hg2⟩
    have hle := checkSeq333_sound (R := R) (n := a) ha_ge3 (by omega) hR3 (by omega) (by omega)
      hvS_pos hvS_inj hhS_O hhS_li hhS_mono hhS_span hhS_greedy h333S hden hδ_nn hδ_ge hchk_final
    linarith
  | false =>
    rw [h333] at hchk_final; simp only [Bool.false_eq_true, ↓reduceIte] at hchk_final
    cases h335 : (decide (3 ≤ R) && (listGetD seq 0 0 == 3) && (listGetD seq 1 0 == 3) && (listGetD seq 2 0 == 5)) with
    | true =>
      rw [h335] at hchk_final; simp only [↓reduceIte] at hchk_final
      rcases Bool.or_eq_true_iff.mp hchk_final with hc335 | hcg
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h335
        obtain ⟨⟨⟨hR3, hg0⟩, hg1⟩, hg2⟩ := h335
        have h335S : l1Weight (hS ⟨0, by omega⟩) = 3 ∧ l1Weight (hS ⟨1, by omega⟩) = 3 ∧ l1Weight (hS ⟨2, by omega⟩) = 5 := by
          have g0 := listGetD_ofFn (d := 0) (fun k : Fin R => l1Weight (hS k)) (show 0 < R by omega)
          have g1 := listGetD_ofFn (d := 0) (fun k : Fin R => l1Weight (hS k)) (show 1 < R by omega)
          have g2 := listGetD_ofFn (d := 0) (fun k : Fin R => l1Weight (hS k)) (show 2 < R by omega)
          exact ⟨g0.symm.trans hg0, g1.symm.trans hg1, g2.symm.trans hg2⟩
        by_cases ha7 : 7 ≤ a
        · simp only [ha7, decide_true, ↓reduceIte] at hc335
          have hle := checkSeq335_sound (R := R) (n := a) ha7 (by omega) hR3 (by omega) (by omega)
            hvS_pos hvS_inj hhS_O hhS_li hhS_mono hhS_span hhS_greedy h335S hden hδ_nn hδ_ge hc335
          linarith
        · simp only [ha7, decide_false, Bool.false_eq_true, ↓reduceIte] at hc335
          have hseq_full : (List.ofFn fun k : Fin R => l1Weight (h k)) = seq := by
            dsimp only [seq]; congr 1; funext k; exact (hh_wt k).symm
          have h335_full : l1Weight (h ⟨0, by omega⟩) = 3 ∧ l1Weight (h ⟨1, by omega⟩) = 3 ∧ l1Weight (h ⟨2, by omega⟩) = 5 :=
            ⟨by rw [← hh_wt]; exact h335S.1, by rw [← hh_wt]; exact h335S.2.1, by rw [← hh_wt]; exact h335S.2.2⟩
          have hle := checkSeq335_sound (R := R) (n := n) (by omega) hn18 hR3 (by omega) hRn
            hv_pos hv_inj hh_O hh_li hh_mono hh_span hh_greedy h335_full hden hδ_nn hδ_ge (hseq_full.symm ▸ hc335)
          have hriesz := riesz_odd_sub_even_gt_delta (by omega) hv_pos hce
          linarith
      · exact hgen_contra hcg
    | false =>
      rw [h335] at hchk_final; simp only [Bool.false_eq_true, ↓reduceIte] at hchk_final
      exact hgen_contra hchk_final

/-- Pure-`ℕ` sieve threshold helper: `(10 ^ eExp) ^ n ≤ M ^ 2 * aNum ^ n → 1 ≤ M^2 * (aNum / 10^eExp)^n`. -/
private theorem threshold_of_nat_pow {M aNum eExp n : ℕ}
    (h : ((10 : ℕ) ^ eExp) ^ n ≤ M ^ 2 * aNum ^ n) :
    1 ≤ ((M : ℚ) ^ 2) * (((aNum : ℚ) / (10 : ℚ) ^ eExp) ^ n) := by
  have h10 : (0 : ℚ) < ((10 : ℚ) ^ eExp) ^ n := pow_pos (pow_pos (by norm_num) eExp) n
  rw [div_pow, mul_div_assoc', one_le_div h10]
  exact_mod_cast h

/-! #### Certified `Htab`, `Dlim`, and `checkOddSupport` Tables for `k = 15..19` (`n = 14..18`) -/

def htab14QP : ℕ → QPair
  | 3 => ⟨3427, 10⟩ | 4 => ⟨2609, 10⟩ | 5 => ⟨1973, 10⟩ | 6 => ⟨1481, 10⟩ | 7 => ⟨1103, 10⟩ | 8 => ⟨814, 10⟩ | _ => ⟨0, 1⟩
def htab15QP : ℕ → QPair
  | 3 => ⟨4232, 10⟩ | 4 => ⟨3268, 10⟩ | 5 => ⟨2509, 10⟩ | 6 => ⟨1915, 10⟩ | 7 => ⟨1452, 10⟩ | 8 => ⟨1093, 10⟩ | _ => ⟨0, 1⟩
def htab16QP : ℕ → QPair
  | 3 => ⟨5138, 10⟩ | 4 => ⟨4018, 10⟩ | 5 => ⟨3127, 10⟩ | 6 => ⟨2422, 10⟩ | 7 => ⟨1865, 10⟩ | 8 => ⟨1427, 10⟩ | _ => ⟨0, 1⟩
def htab17QP : ℕ → QPair
  | 3 => ⟨6147, 10⟩ | 4 => ⟨4863, 10⟩ | 5 => ⟨3832, 10⟩ | 6 => ⟨3006, 10⟩ | 7 => ⟨2347, 10⟩ | 8 => ⟨1822, 10⟩ | _ => ⟨0, 1⟩
def htab18QP : ℕ → QPair
  | 3 => ⟨7265, 10⟩ | 4 => ⟨5808, 10⟩ | 5 => ⟨4627, 10⟩ | 6 => ⟨3671, 10⟩ | 7 => ⟨2900, 10⟩ | 8 => ⟨2281, 10⟩ | _ => ⟨0, 1⟩

def cRR2_14QP : QPair := ⟨404469, 10 ^ 31⟩
def cRR2_15QP : QPair := ⟨300669, 10 ^ 33⟩
def cRR2_16QP : QPair := ⟨220335, 10 ^ 36⟩
def cRR2_17QP : QPair := ⟨134861, 10 ^ 39⟩
def cRR2_18QP : QPair := ⟨875606, 10 ^ 43⟩

def cRR2_14 : ℚ := (404469 : ℚ) / (10 : ℚ) ^ 31
def cRR2_15 : ℚ := (300669 : ℚ) / (10 : ℚ) ^ 33
def cRR2_16 : ℚ := (220335 : ℚ) / (10 : ℚ) ^ 36
def cRR2_17 : ℚ := (134861 : ℚ) / (10 : ℚ) ^ 39
def cRR2_18 : ℚ := (875606 : ℚ) / (10 : ℚ) ^ 43

def effPowRR2_14 : ℚ := cRR2_14 ^ 14
def effPowRR2_15 : ℚ := cRR2_15 ^ 15
def effPowRR2_16 : ℚ := cRR2_16 ^ 16
def effPowRR2_17 : ℚ := cRR2_17 ^ 17
def effPowRR2_18 : ℚ := cRR2_18 ^ 18

def dlim14 : ℕ → ℕ → ℕ
  | 3, 4 => 45 | 3, 5 => 45 | 3, 6 => 136 | 3, 7 => 261 | 3, 8 => 460 | 3, 9 => 781
  | 3, 10 => 1297 | 3, 11 => 2141 | 3, 12 => 3586 | 3, 13 => 6306 | 3, 14 => 12621
  | 4, 5 => 1101 | 4, 6 => 1101 | 4, 7 => 3142 | 4, 8 => 5529 | 4, 9 => 9389
  | 4, 10 => 15594 | 4, 11 => 25742 | 4, 12 => 43114 | 4, 13 => 75810 | 4, 14 => 151715
  | 5, 6 => 49626 | 5, 7 => 49626 | 5, 8 => 136290 | 5, 9 => 228234 | 5, 10 => 379059
  | 5, 11 => 625735 | 5, 12 => 1048008 | 5, 13 => 1842750 | 5, 14 => 3687788
  | 6, 7 => 3876802 | 6, 8 => 3876802 | 6, 9 => 10400865 | 6, 10 => 16956750
  | 6, 11 => 27991461 | 6, 12 => 46881280 | 6, 13 => 82433068 | 6, 14 => 164968452
  | 7, 8 => 505670291 | 7, 9 => 505670291 | 7, 10 => 1340929255 | 7, 11 => 2169576195
  | 7, 12 => 3633697720 | 7, 13 => 6389263494 | 7, 14 => 12786457309
  | 8, 9 => 107955138640 | 8, 10 => 107955138640 | 8, 11 => 286196858774 | 8, 12 => 469646370888
  | 8, 13 => 825796376960 | 8, 14 => 1652617728031
  | _, _ => 0

def dlim15 : ℕ → ℕ → ℕ
  | 3, 4 => 5 | 3, 5 => 5 | 3, 6 => 16 | 3, 7 => 31 | 3, 8 => 54 | 3, 9 => 91
  | 3, 10 => 148 | 3, 11 => 238 | 3, 12 => 382 | 3, 13 => 624 | 3, 14 => 1074 | 3, 15 => 2110
  | 4, 5 => 132 | 4, 6 => 132 | 4, 7 => 375 | 4, 8 => 650 | 4, 9 => 1087 | 4, 10 => 1768
  | 4, 11 => 2834 | 4, 12 => 4542 | 4, 13 => 7420 | 4, 14 => 12768 | 4, 15 => 25067
  | 5, 6 => 5781 | 5, 7 => 5781 | 5, 8 => 15739 | 5, 9 => 25910 | 5, 10 => 42135
  | 5, 11 => 67537 | 5, 12 => 108238 | 5, 13 => 176803 | 5, 14 => 304239 | 5, 15 => 597267
  | 6, 7 => 432465 | 6, 8 => 432465 | 6, 9 => 1147356 | 6, 10 => 1830007 | 6, 11 => 2933240
  | 6, 12 => 4700947 | 6, 13 => 7678833 | 6, 14 => 13213577 | 6, 15 => 25940240
  | 7, 8 => 53120723 | 7, 9 => 53120723 | 7, 10 => 138799310 | 7, 11 => 217957403
  | 7, 12 => 349308653 | 7, 13 => 570583445 | 7, 14 => 981848133 | 7, 15 => 1927515636
  | 8, 9 => 10448185029 | 8, 10 => 10448185029 | 8, 11 => 27132366403 | 8, 12 => 42596891220
  | 8, 13 => 69580529169 | 8, 14 => 119732728399 | 8, 15 => 235053363459
  | _, _ => 0

def dlim16 : ℕ → ℕ → ℕ
  | 3, 4 => 5 | 3, 5 => 5 | 3, 6 => 16 | 3, 7 => 31 | 3, 8 => 54 | 3, 9 => 90 | 3, 10 => 144
  | 3, 11 => 226 | 3, 12 => 352 | 3, 13 => 551 | 3, 14 => 882 | 3, 15 => 1490 | 3, 16 => 2877
  | 4, 5 => 133 | 4, 6 => 133 | 4, 7 => 375 | 4, 8 => 643 | 4, 9 => 1062 | 4, 10 => 1700
  | 4, 11 => 2668 | 4, 12 => 4152 | 4, 13 => 6485 | 4, 14 => 10381 | 4, 15 => 17536 | 4, 16 => 33855
  | 5, 6 => 5669 | 5, 7 => 5669 | 5, 8 => 15325 | 5, 9 => 24898 | 5, 10 => 39852
  | 5, 11 => 62546 | 5, 12 => 97340 | 5, 13 => 152012 | 5, 14 => 243340 | 5, 15 => 411032 | 5, 16 => 793557
  | 6, 7 => 409275 | 6, 8 => 409275 | 6, 9 => 1076502 | 6, 10 => 1689157 | 6, 11 => 2651054
  | 6, 12 => 4125769 | 6, 13 => 6443062 | 6, 14 => 10313991 | 6, 15 => 17421673 | 6, 16 => 33635004
  | 7, 8 => 47885807 | 7, 9 => 47885807 | 7, 10 => 123753837 | 7, 11 => 190262086 | 7, 12 => 296100150
  | 7, 13 => 462408681 | 7, 14 => 740219300 | 7, 15 => 1250326745 | 7, 16 => 2413932574
  | 8, 9 => 8820432135 | 8, 10 => 8820432135 | 8, 11 => 22573693127 | 8, 12 => 34424662115
  | 8, 13 => 53759724835 | 8, 14 => 86058042322 | 8, 15 => 145363234817 | 8, 16 => 280644278634
  | _, _ => 0

def dlim17 : ℕ → ℕ → ℕ
  | 3, 4 => 5 | 3, 5 => 5 | 3, 6 => 17 | 3, 7 => 31 | 3, 8 => 54 | 3, 9 => 89 | 3, 10 => 141
  | 3, 11 => 218 | 3, 12 => 330 | 3, 13 => 498 | 3, 14 => 762 | 3, 15 => 1201 | 3, 16 => 2015 | 3, 17 => 3834
  | 4, 5 => 133 | 4, 6 => 133 | 4, 7 => 375 | 4, 8 => 637 | 4, 9 => 1042 | 4, 10 => 1647 | 4, 11 => 2545
  | 4, 12 => 3861 | 4, 13 => 5822 | 4, 14 => 8896 | 4, 15 => 14025 | 4, 16 => 23526 | 4, 17 => 44760
  | 5, 6 => 5578 | 5, 7 => 5578 | 5, 8 => 14993 | 5, 9 => 24103 | 5, 10 => 38106 | 5, 11 => 58867
  | 5, 12 => 89296 | 5, 13 => 134643 | 5, 14 => 205746 | 5, 15 => 324349 | 5, 16 => 544061 | 5, 17 => 1035128
  | 6, 7 => 390854 | 6, 8 => 390854 | 6, 9 => 1021007 | 6, 10 => 1581928 | 6, 11 => 2443754
  | 6, 12 => 3706977 | 6, 13 => 5589455 | 6, 14 => 8541126 | 6, 15 => 13464689 | 6, 16 => 22585589 | 6, 17 => 42971229
  | 7, 8 => 43944213 | 7, 9 => 43944213 | 7, 10 => 112607046 | 7, 11 => 170417089 | 7, 12 => 258508942
  | 7, 13 => 389785006 | 7, 14 => 595622022 | 7, 15 => 938970451 | 7, 16 => 1575023452 | 7, 17 => 2996631697
  | 8, 9 => 7675726549 | 8, 10 => 7675726549 | 8, 11 => 19432219111 | 8, 12 => 29031338776
  | 8, 13 => 43573546041 | 8, 14 => 66583791563 | 8, 15 => 104966254499 | 8, 16 => 176069771231 | 8, 17 => 334989461158
  | _, _ => 0

def dlim18 : ℕ → ℕ → ℕ
  | 3, 4 => 4 | 3, 5 => 4 | 3, 6 => 13 | 3, 7 => 25 | 3, 8 => 43 | 3, 9 => 70 | 3, 10 => 110
  | 3, 11 => 168 | 3, 12 => 249 | 3, 13 => 367 | 3, 14 => 544 | 3, 15 => 819 | 3, 16 => 1272 | 3, 17 => 2113 | 3, 18 => 3984
  | 4, 5 => 106 | 4, 6 => 106 | 4, 7 => 298 | 4, 8 => 503 | 4, 9 => 816 | 4, 10 => 1277 | 4, 11 => 1949
  | 4, 12 => 2892 | 4, 13 => 4265 | 4, 14 => 6318 | 4, 15 => 9499 | 4, 16 => 14754 | 4, 17 => 24502 | 4, 18 => 46203
  | 5, 6 => 4375 | 5, 7 => 4375 | 5, 8 => 11703 | 5, 9 => 18651 | 5, 10 => 29198 | 5, 11 => 44551 | 5, 12 => 66112
  | 5, 13 => 97504 | 5, 14 => 144413 | 5, 15 => 217120 | 5, 16 => 337244 | 5, 17 => 560069 | 5, 18 => 1056090
  | 6, 7 => 298873 | 6, 8 => 298873 | 6, 9 => 776367 | 6, 10 => 1190811 | 6, 11 => 1816970 | 6, 12 => 2696335
  | 6, 13 => 3976635 | 6, 14 => 5889756 | 6, 15 => 8855036 | 6, 16 => 13754173 | 6, 17 => 22841841 | 6, 18 => 43071561
  | 7, 8 => 32479246 | 7, 9 => 32479246 | 7, 10 => 82667307 | 7, 11 => 123590522 | 7, 12 => 183405000 | 7, 13 => 270491082
  | 7, 14 => 400621734 | 7, 15 => 602320369 | 7, 16 => 935560057 | 7, 17 => 1553704015 | 7, 18 => 2929731277
  | 8, 9 => 5430418270 | 8, 10 => 5430418270 | 8, 11 => 13633162634 | 8, 12 => 20058673688 | 8, 13 => 29267512411
  | 8, 14 => 43347830406 | 8, 15 => 65171904062 | 8, 16 => 101228903077 | 8, 17 => 168112941479 | 8, 18 => 317001010332
  | _, _ => 0

private theorem checkDlim_14 : checkDlimTableQP 14 htab14QP cRR2_14QP dlim14 = true := by decide
private theorem checkDlim_15 : checkDlimTableQP 15 htab15QP cRR2_15QP dlim15 = true := by decide
private theorem checkDlim_16 : checkDlimTableQP 16 htab16QP cRR2_16QP dlim16 = true := by decide
private theorem checkDlim_17 : checkDlimTableQP 17 htab17QP cRR2_17QP dlim17 = true := by decide
private theorem checkDlim_18 : checkDlimTableQP 18 htab18QP cRR2_18QP dlim18 = true := by decide

private theorem checkOddSupport_14 : checkOddSupport 14 dlim14 4066 1000 false = true := by decide
private theorem checkOddSupport_15 : checkOddSupport 15 dlim15 5137 1000 false = true := by decide
private theorem checkOddSupport_16 : checkOddSupport 16 dlim16 6308 1000 false = true := by decide
private theorem checkOddSupport_17 : checkOddSupport 17 dlim17 7581 1000 false = true := by decide
private theorem checkOddSupport_18 : checkOddSupport 18 dlim18 8956 1000 true = true := by decide

private theorem chk_r4_14_45 : QPair.leB (QPair.mul cRR2_14QP (QPair.ofNat 135)) (QPair.mul (htab14QP 4) (flagKSubQP 14 4)) = true := by decide
private theorem chk_r4_14_46 : QPair.leB (QPair.mul cRR2_14QP (QPair.ofNat 225)) (QPair.mul (htab14QP 4) (flagKSubQP 14 4)) = true := by decide
private theorem chk_r4_15_45 : QPair.leB (QPair.mul cRR2_15QP (QPair.ofNat 60)) (QPair.mul (htab15QP 4) (flagKSubQP 15 4)) = true := by decide
private theorem chk_r4_15_46 : QPair.leB (QPair.mul cRR2_15QP (QPair.ofNat 132)) (QPair.mul (htab15QP 4) (flagKSubQP 15 4)) = true := by decide
private theorem chk_r4_16_45 : QPair.leB (QPair.mul cRR2_16QP (QPair.ofNat 60)) (QPair.mul (htab16QP 4) (flagKSubQP 16 4)) = true := by decide
private theorem chk_r4_16_46 : QPair.leB (QPair.mul cRR2_16QP (QPair.ofNat 133)) (QPair.mul (htab16QP 4) (flagKSubQP 16 4)) = true := by decide
private theorem chk_r4_17_46 : QPair.leB (QPair.mul cRR2_17QP (QPair.ofNat 133)) (QPair.mul (htab17QP 4) (flagKSubQP 17 4)) = true := by decide
private theorem chk_r4_18_46 : QPair.leB (QPair.mul cRR2_18QP (QPair.ofNat 81)) (QPair.mul (htab18QP 4) (flagKSubQP 18 4)) = true := by decide

/-- Helper: close a `(r = 4)` case given `det(H Hᵀ) ≤ D` and a `QPair` bound `cLo * D ≤ H4 * flagKSub n 4`. -/
private theorem close_r4_of_det {n : ℕ} (hn6 : 6 ≤ n) (hn21 : n ≤ 21)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v)
    {h : Fin 4 → Fin n → ℤ}
    (hh_li : LinearIndependent ℝ (fun k i => (h k i : ℝ)))
    (hh_orth : ∀ k : Fin 4, ∑ i : Fin n, h k i * (v i : ℤ) = 0)
    {H4 cLo : QPair} (hH4_val : H4.valid) (hH4_pos : 0 < H4.num)
    (hcLo_val : cLo.valid) (hcLo_nn : 0 ≤ cLo.num)
    (hH_cert : ∀ (u : Fin n → ℝ), u ⟨0, by omega⟩ = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      (H4.toRat : ℝ) * (∏ i : Fin n, u i) ^ ((2 : ℝ) / n) ≤
        (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - 4), shapeQ (u ⟨4 + 1 + j.1, by omega⟩))
    {D : ℕ} (hD_pos : 0 < D)
    (hdet : ((Matrix.of fun k i => (h k i : ℝ)) * (Matrix.of fun k i => (h k i : ℝ))ᵀ).det ≤ (D : ℝ))
    (hleB : QPair.leB (QPair.mul cLo (QPair.ofNat D)) (QPair.mul H4 (flagKSubQP n 4)) = true) :
    ((speedProd v : ℝ) ^ 2) * (cLo.toRat : ℝ) ^ n < 1 := by
  have hn4 : 4 ≤ n := by omega
  have hK4_pos : 0 < flagKSub n 4 := flagKSub_pos (by omega)
  have hH_posR : (0 : ℝ) < (H4.toRat : ℝ) := Rat.cast_pos.mpr (div_pos (Int.cast_pos.mpr hH4_pos) (Nat.cast_pos.mpr hH4_val))
  have hbound := speed_product_bound_of_schur_and_flag (n := n) (r := 4) (by omega) (by omega) (by omega)
    hv_pos hh_li hh_orth hH_posR (Rat.cast_pos.mpr hK4_pos) (Nat.cast_pos.mpr hD_pos) hH_cert hdet
    (fun hq_pos hpw => by
      have hb := weighted_flag_bound_of_dual_sublattice_custom (n := n) (r := 4) (by omega) (by omega) (by omega)
        hprev hv_pos hprim hce hq_pos hpw hh_li hh_orth 0 (Nat.zero_le _) 0 (fun h0 => absurd h0 (lt_irrefl 0))
        (fun j => (flagC n j.1 : ℝ)) (fun j => Rat.cast_pos.mpr (flagC_pos_all (by omega) ⟨j.1, by omega⟩))
        (fun j hj => by
          have h := Rat.cast_le (K := ℝ).mpr (flagC_ratio_le_21 hn21 ⟨j.1, by omega⟩ (by dsimp only; have := j.2; omega))
          simpa [Rat.cast_mul, Rat.cast_div] using h)
        (fun r0 => Or.inl (by
          have h := prefSum_flagC n ⟨r0.1, by omega⟩
          unfold prefSum at h ⊢
          have heq : (∑ j : Fin (n - 1 - 4), if j.1 ≤ r0.1 then (flagC n j.1 : ℝ) else 0) =
              ∑ j : Fin (n - 1), if j.1 ≤ r0.1 then (flagC n j.1 : ℝ) else 0 := by
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩)
              (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
              (fun a _ b _ he => Fin.ext (by simpa using congrArg Fin.val he))
              (fun j hj => ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [heq]; exact le_of_eq (by simpa using h)))
      have hprod : (∏ j : Fin (n - 1 - 4), (flagC n j.1 : ℝ)) = (flagKSub n 4 : ℝ) := by
        unfold flagKSub; rw [Rat.cast_prod]
      rwa [hprod] at hb)
  have hc_leQ : cLo.toRat ≤ H4.toRat * flagKSub n 4 / (D : ℚ) := by
    have hmul := (QPair.leB_iff (QPair.mul_valid hcLo_val (QPair.ofNat_valid _))
      (QPair.mul_valid hH4_val (flagKSubQP_valid hn4))).mp hleB
    rw [QPair.toRat_mul, QPair.toRat_ofNat, QPair.toRat_mul, toRat_flagKSubQP hn4] at hmul
    exact (le_div_iff₀ (Nat.cast_pos.mpr hD_pos)).mpr hmul
  have hc_leR : (cLo.toRat : ℝ) ≤ (H4.toRat : ℝ) * (flagKSub n 4 : ℝ) / (D : ℝ) := by
    have h' := Rat.cast_le (K := ℝ).mpr hc_leQ; push_cast at h'; exact h'
  have hc_nn : (0 : ℝ) ≤ (cLo.toRat : ℝ) :=
    Rat.cast_nonneg.mpr (div_nonneg (by exact_mod_cast hcLo_nn) (Nat.cast_nonneg _))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_nn hc_leR n) (sq_nonneg _)) hbound

/-- Helper: scale `((speedProd v : ℝ)^2) * (H4 * flagKSub n 4 / D)^n < 1` down to `cLo` via `QPair.leB`. -/
private theorem mono_r4_of_qpair {n D : ℕ} (hn4 : 4 ≤ n) (hD_pos : 0 < D)
    {H4 cLo : QPair} (hH4_val : H4.valid) (hcLo_val : cLo.valid) (hcLo_nn : 0 ≤ cLo.num)
    {v : Fin n → ℕ}
    (hbound : ((speedProd v : ℝ) ^ 2) * ((H4.toRat : ℝ) * (flagKSub n 4 : ℝ) / (D : ℝ)) ^ n < 1)
    (hleB : QPair.leB (QPair.mul cLo (QPair.ofNat D)) (QPair.mul H4 (flagKSubQP n 4)) = true) :
    ((speedProd v : ℝ) ^ 2) * (cLo.toRat : ℝ) ^ n < 1 := by
  have hc_leQ : cLo.toRat ≤ H4.toRat * flagKSub n 4 / (D : ℚ) := by
    have hmul := (QPair.leB_iff (QPair.mul_valid hcLo_val (QPair.ofNat_valid _))
      (QPair.mul_valid hH4_val (flagKSubQP_valid hn4))).mp hleB
    rw [QPair.toRat_mul, QPair.toRat_ofNat, QPair.toRat_mul, toRat_flagKSubQP hn4] at hmul
    exact (le_div_iff₀ (Nat.cast_pos.mpr hD_pos)).mpr hmul
  have hc_leR : (cLo.toRat : ℝ) ≤ (H4.toRat : ℝ) * (flagKSub n 4 : ℝ) / (D : ℝ) := by
    have h' := Rat.cast_le (K := ℝ).mpr hc_leQ; push_cast at h'; exact h'
  have hc_nn : (0 : ℝ) ≤ (cLo.toRat : ℝ) :=
    Rat.cast_nonneg.mpr (div_nonneg (by exact_mod_cast hcLo_nn) (Nat.cast_nonneg _))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_nn hc_leR n) (sq_nonneg _)) hbound

/-! #### 5.1 Unconditional Tier A+ Bound, Prime List, Threshold & Assembler for `k = 15` (`n = 14`, `log B = 409.29`, drops `439`) -/

theorem relation_rank_schur_bound_fourteen
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 14 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPowRR2_14 < 1 := by
  have hv_inj := injective_of_not_hasLR hprev hv_pos hce
  have hc_eq : cRR2_14QP.toRat = cRR2_14 := by unfold cRR2_14QP cRR2_14 QPair.toRat; push_cast; rfl
  have hc_val : cRR2_14QP.valid := Nat.pow_pos (by omega)
  have hc_nn : 0 ≤ cRR2_14QP.num := by decide
  have h14 := relation_rank_schur_bound_of_cert (n := 14) (by omega) (by omega) htab14QP
    (fun r hr3 hr8 => by interval_cases r <;> exact ⟨by decide, by decide⟩)
    (fun r hr3 hr8 u hu0 hu => by
      interval_cases r
      · simp only [htab14QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fourteen_r3 u hu0 hu
      · simp only [htab14QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fourteen_r4 u hu0 hu
      · simp only [htab14QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fourteen_r5 u hu0 hu
      · simp only [htab14QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fourteen_r6 u hu0 hu
      · simp only [htab14QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fourteen_r7 u hu0 hu
      · simp only [htab14QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fourteen_r8 u hu0 hu)
    cRR2_14QP hc_val hc_nn dlim14 checkDlim_14
    4066 1000 (by omega) (by omega) (by have h := rieszDelta_fourteen_ge; push_cast at h; exact h)
    false (fun h => Bool.noConfusion h) checkOddSupport_14 hprev hv_pos hprim hce
    (fun h hh_O hh_li _ _ _ hS_card => by
      classical
      have hh_rels : ∀ k : Fin 4, h k ∈ ternaryRels v := fun k => (Finset.mem_filter.mp (hh_O k)).1
      have hh_odd : ∀ k : Fin 4, Odd (l1Weight (h k)) := fun k => (Finset.mem_filter.mp (hh_O k)).2
      let S := suppSub (Submodule.span ℚ (Set.range fun k : Fin 4 => vecQ (h k)))
      have hSc : S.card = 5 := hS_card
      have hsupp : ∀ k : Fin 4, ∀ i : Fin 14, h k i ≠ 0 → i ∈ S := fun k i hne =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨vecQ (h k), Submodule.subset_span (Set.mem_range_self k), Int.cast_ne_zero.mpr hne⟩⟩
      obtain ⟨h', hh'_li, hh'_orth, _, _, hdet'⟩ :=
        exists_full_row_index_basis (by omega) hh_rels hh_odd (linearIndependent_real_of_rat hh_li) (by omega) hsupp
      have hdet135 : ((Matrix.of fun k i => (h' k i : ℝ)) * (Matrix.of fun k i => (h' k i : ℝ))ᵀ).det ≤ (135 : ℕ) := by
        rw [hSc] at hdet'
        have hnot : ¬ Even (5 : ℕ) := by decide
        simp only [hnot, ↓reduceIte] at hdet'
        norm_num at hdet' ⊢; exact hdet'
      exact close_r4_of_det (by omega) (by omega) hprev hv_pos hprim hce hh'_li hh'_orth
        (H4 := htab14QP 4) (cLo := cRR2_14QP) (by decide) (by decide) hc_val hc_nn
        (fun u hu0 hu => by simp only [htab14QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fourteen_r4 u hu0 hu)
        (D := 135) (by omega) hdet135 chk_r4_14_45)
    (fun h hh_O hh_li hh_mono hh_span hh_greedy hS_card => by
      have hdet := rank4_supp6_det_le_225 (by omega)
        (by have h := rieszDelta_fourteen_ge; push_cast at h; linarith)
        hv_pos hv_inj hce hh_O hh_li hh_mono hh_span hh_greedy hS_card
      exact close_r4_of_det (by omega) (by omega) hprev hv_pos hprim hce
        (linearIndependent_real_of_rat hh_li)
        (fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2)
        (H4 := htab14QP 4) (cLo := cRR2_14QP) (by decide) (by decide) hc_val hc_nn
        (fun u hu0 hu => by simp only [htab14QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fourteen_r4 u hu0 hu)
        (D := 225) (by omega) (by exact_mod_cast hdet) chk_r4_14_46)
  unfold effPowRR2_14; rw [← hc_eq]; exact h14

def primesFourteenRR2 : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433]

def modulusFourteenRR2 : ℕ :=
    360360 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 *
    73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 *
    151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 *
    233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 *
    317 * 331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 * 409 *
    419 * 421 * 431 * 433

theorem extSieveLcm_primesFourteenRR2 :
    extSieveLcm 14 primesFourteenRR2 = modulusFourteenRR2 := by
  unfold extSieveLcm primesFourteenRR2 modulusFourteenRR2; rw [baseLcm_fourteen]; decide

theorem flag_rr2_threshold_fourteen :
    1 ≤ ((extSieveLcm 14 primesFourteenRR2 : ℚ) ^ 2) * effPowRR2_14 := by
  rw [extSieveLcm_primesFourteenRR2]
  exact threshold_of_nat_pow (M := modulusFourteenRR2) (aNum := 404469) (eExp := 31) (n := 14) (by decide)

theorem posInt_fourteen_rr2_of_primeDivs
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesFourteenRR2, ∀ v : Fin 14 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / ((14 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 14) (C := effPowRR2_14) (by omega) (by norm_num [effPowRR2_14, cRR2_14])
    primesFourteenRR2 hdiv
    (fun hv_pos hprim hce => relation_rank_schur_bound_fourteen hprev hv_pos hprim hce)
    flag_rr2_threshold_fourteen

/-! #### 5.2 Unconditional Tier A+ Bound, Prime List, Threshold & Assembler for `k = 16` (`n = 15`, `log B = 475.29`, drops `521, 509, 503`) -/

theorem relation_rank_schur_bound_fifteen
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPowRR2_15 < 1 := by
  have hv_inj := injective_of_not_hasLR hprev hv_pos hce
  have hc_eq : cRR2_15QP.toRat = cRR2_15 := by unfold cRR2_15QP cRR2_15 QPair.toRat; push_cast; rfl
  have hc_val : cRR2_15QP.valid := Nat.pow_pos (by omega)
  have hc_nn : 0 ≤ cRR2_15QP.num := by decide
  have h15 := relation_rank_schur_bound_of_cert (n := 15) (by omega) (by omega) htab15QP
    (fun r hr3 hr8 => by interval_cases r <;> exact ⟨by decide, by decide⟩)
    (fun r hr3 hr8 u hu0 hu => by
      interval_cases r
      · simp only [htab15QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fifteen_r3 u hu0 hu
      · simp only [htab15QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fifteen_r4 u hu0 hu
      · simp only [htab15QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fifteen_r5 u hu0 hu
      · simp only [htab15QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fifteen_r6 u hu0 hu
      · simp only [htab15QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fifteen_r7 u hu0 hu
      · simp only [htab15QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fifteen_r8 u hu0 hu)
    cRR2_15QP hc_val hc_nn dlim15 checkDlim_15
    5137 1000 (by omega) (by omega) (by have h := rieszDelta_fifteen_ge; push_cast at h; exact h)
    false (fun h => Bool.noConfusion h) checkOddSupport_15 hprev hv_pos hprim hce
    (fun h hh_O hh_li hh_mono hh_span hh_greedy hS_card => by
      have hb := rank4_supp5_bound_of_delta_ge (n := 15) (by omega) (by omega)
        (by have h := rieszDelta_fifteen_ge; push_cast at h; exact h)
        hprev (fun j => flagC_pos_all (n := 15) (by omega) j) (fun j hj => flagC_ratio_le_21 (n := 15) (by omega) j hj)
        (H_schur := ((htab15QP 4).toRat : ℝ)) (by unfold htab15QP QPair.toRat; norm_num)
        (fun u hu0 hu => by simp only [htab15QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fifteen_r4 u hu0 hu)
        hv_pos hv_inj hprim hce hh_O hh_li hh_mono hh_span hh_greedy hS_card
      exact mono_r4_of_qpair (n := 15) (D := 60) (by omega) (by omega)
        (H4 := htab15QP 4) (cLo := cRR2_15QP) (by decide) hc_val hc_nn
        (by simpa only [Nat.cast_ofNat] using hb) chk_r4_15_45)
    (fun h hh_O hh_li hh_mono hh_span hh_greedy hS_card => by
      have hb := rank4_supp6_bound_fifteen
        (by have h := rieszDelta_fifteen_ge; push_cast at h; exact h)
        hprev (fun j => flagC_pos_all (n := 15) (by omega) j) (fun j hj => flagC_ratio_le_21 (n := 15) (by omega) j hj)
        (H_schur := ((htab15QP 4).toRat : ℝ)) (by unfold htab15QP QPair.toRat; norm_num)
        (fun u hu0 hu => by simp only [htab15QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_fifteen_r4 u hu0 hu)
        hv_pos hv_inj hprim hce hh_O hh_li hh_mono hh_span hh_greedy hS_card
      exact mono_r4_of_qpair (n := 15) (D := 132) (by omega) (by omega)
        (H4 := htab15QP 4) (cLo := cRR2_15QP) (by decide) hc_val hc_nn
        (by simpa only [Nat.cast_ofNat] using hb) chk_r4_15_46)
  unfold effPowRR2_15; rw [← hc_eq]; exact h15

def primesFifteenRR2 : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443,
   449, 457, 461, 463, 467, 479, 487, 491, 499]

def modulusFifteenRR2 : ℕ :=
    720720 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 *
    73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 *
    151 * 157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 *
    233 * 239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 *
    317 * 331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 * 409 *
    419 * 421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 * 491 * 499

theorem extSieveLcm_primesFifteenRR2 :
    extSieveLcm 15 primesFifteenRR2 = modulusFifteenRR2 := by
  unfold extSieveLcm primesFifteenRR2 modulusFifteenRR2; rw [baseLcm_fifteen]; decide

theorem flag_rr2_threshold_fifteen :
    1 ≤ ((extSieveLcm 15 primesFifteenRR2 : ℚ) ^ 2) * effPowRR2_15 := by
  rw [extSieveLcm_primesFifteenRR2]
  exact threshold_of_nat_pow (M := modulusFifteenRR2) (aNum := 300669) (eExp := 33) (n := 15) (by decide)

theorem posInt_fifteen_rr2_of_primeDivs
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesFifteenRR2, ∀ v : Fin 15 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 15 ((1 : ℝ) / ((15 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 15) (C := effPowRR2_15) (by omega) (by norm_num [effPowRR2_15, cRR2_15])
    primesFifteenRR2 hdiv
    (fun hv_pos hprim hce => relation_rank_schur_bound_fifteen hprev hv_pos hprim hce)
    flag_rr2_threshold_fifteen

/-! #### 5.3 Unconditional Tier A+ Bound, Prime List, Threshold & Assembler for `k = 17` (`n = 16`, `log B = 564.72`, drops `617, 613, 607, 601`) -/

theorem relation_rank_schur_bound_sixteen
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 16 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPowRR2_16 < 1 := by
  have hv_inj := injective_of_not_hasLR hprev hv_pos hce
  have hc_eq : cRR2_16QP.toRat = cRR2_16 := by unfold cRR2_16QP cRR2_16 QPair.toRat; push_cast; rfl
  have hc_val : cRR2_16QP.valid := Nat.pow_pos (by omega)
  have hc_nn : 0 ≤ cRR2_16QP.num := by decide
  have h16 := relation_rank_schur_bound_of_cert (n := 16) (by omega) (by omega) htab16QP
    (fun r hr3 hr8 => by interval_cases r <;> exact ⟨by decide, by decide⟩)
    (fun r hr3 hr8 u hu0 hu => by
      interval_cases r
      · simp only [htab16QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_sixteen_r3 u hu0 hu
      · simp only [htab16QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_sixteen_r4 u hu0 hu
      · simp only [htab16QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_sixteen_r5 u hu0 hu
      · simp only [htab16QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_sixteen_r6 u hu0 hu
      · simp only [htab16QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_sixteen_r7 u hu0 hu
      · simp only [htab16QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_sixteen_r8 u hu0 hu)
    cRR2_16QP hc_val hc_nn dlim16 checkDlim_16
    6308 1000 (by omega) (by omega) (by have h := rieszDelta_sixteen_ge; push_cast at h; exact h)
    false (fun h => Bool.noConfusion h) checkOddSupport_16 hprev hv_pos hprim hce
    (fun h hh_O hh_li hh_mono hh_span hh_greedy hS_card => by
      have hb := rank4_supp5_bound_of_delta_ge (n := 16) (by omega) (by omega)
        (by have h := rieszDelta_sixteen_ge; push_cast at h; linarith)
        hprev (fun j => flagC_pos_all (n := 16) (by omega) j) (fun j hj => flagC_ratio_le_21 (n := 16) (by omega) j hj)
        (H_schur := ((htab16QP 4).toRat : ℝ)) (by unfold htab16QP QPair.toRat; norm_num)
        (fun u hu0 hu => by simp only [htab16QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_sixteen_r4 u hu0 hu)
        hv_pos hv_inj hprim hce hh_O hh_li hh_mono hh_span hh_greedy hS_card
      exact mono_r4_of_qpair (n := 16) (D := 60) (by omega) (by omega)
        (H4 := htab16QP 4) (cLo := cRR2_16QP) (by decide) hc_val hc_nn
        (by simpa only [Nat.cast_ofNat] using hb) chk_r4_16_45)
    (fun h hh_O hh_li hh_mono hh_span hh_greedy hS_card => by
      have hdet := rank4_supp6_det_le_133 (by omega)
        (by have h := rieszDelta_sixteen_ge; push_cast at h; exact h)
        hv_pos hv_inj hce hh_O hh_li hh_mono hh_span hh_greedy hS_card
      exact close_r4_of_det (by omega) (by omega) hprev hv_pos hprim hce
        (linearIndependent_real_of_rat hh_li)
        (fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2)
        (H4 := htab16QP 4) (cLo := cRR2_16QP) (by decide) (by decide) hc_val hc_nn
        (fun u hu0 hu => by simp only [htab16QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_sixteen_r4 u hu0 hu)
        (D := 133) (by omega) (by exact_mod_cast hdet) chk_r4_16_46)
  unfold effPowRR2_16; rw [← hc_eq]; exact h16

def primesSixteenRR2 : List ℕ :=
  [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
   263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
   359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
   457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
   569, 571, 577, 587, 593, 599]

def modulusSixteenRR2 : ℕ :=
    12252240 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 *
    79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 *
    157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 *
    239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 * 317 *
    331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 * 409 * 419 *
    421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 * 491 * 499 * 503 *
    509 * 521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 * 587 * 593 * 599

theorem extSieveLcm_primesSixteenRR2 :
    extSieveLcm 16 primesSixteenRR2 = modulusSixteenRR2 := by
  unfold extSieveLcm primesSixteenRR2 modulusSixteenRR2; rw [baseLcm_sixteen]; decide

theorem flag_rr2_threshold_sixteen :
    1 ≤ ((extSieveLcm 16 primesSixteenRR2 : ℚ) ^ 2) * effPowRR2_16 := by
  rw [extSieveLcm_primesSixteenRR2]
  exact threshold_of_nat_pow (M := modulusSixteenRR2) (aNum := 220335) (eExp := 36) (n := 16) (by decide)

theorem posInt_sixteen_rr2_of_primeDivs
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesSixteenRR2, ∀ v : Fin 16 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 16 ((1 : ℝ) / ((16 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 16) (C := effPowRR2_16) (by omega) (by norm_num [effPowRR2_16, cRR2_16])
    primesSixteenRR2 hdiv
    (fun hv_pos hprim hce => relation_rank_schur_bound_sixteen hprev hv_pos hprim hce)
    flag_rr2_threshold_sixteen

/-! #### 5.4 Unconditional Tier A+ Bound, Prime List, Threshold & Assembler for `k = 18` (`n = 17`, `log B = 662.91`, drops `719, 709, 701, 691`) -/

theorem relation_rank_schur_bound_seventeen
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPowRR2_17 < 1 := by
  have hv_inj := injective_of_not_hasLR hprev hv_pos hce
  have hc_eq : cRR2_17QP.toRat = cRR2_17 := by unfold cRR2_17QP cRR2_17 QPair.toRat; push_cast; rfl
  have hc_val : cRR2_17QP.valid := Nat.pow_pos (by omega)
  have hc_nn : 0 ≤ cRR2_17QP.num := by decide
  have h17 := relation_rank_schur_bound_of_cert (n := 17) (by omega) (by omega) htab17QP
    (fun r hr3 hr8 => by interval_cases r <;> exact ⟨by decide, by decide⟩)
    (fun r hr3 hr8 u hu0 hu => by
      interval_cases r
      · simp only [htab17QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_seventeen_r3 u hu0 hu
      · simp only [htab17QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_seventeen_r4 u hu0 hu
      · simp only [htab17QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_seventeen_r5 u hu0 hu
      · simp only [htab17QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_seventeen_r6 u hu0 hu
      · simp only [htab17QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_seventeen_r7 u hu0 hu
      · simp only [htab17QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_seventeen_r8 u hu0 hu)
    cRR2_17QP hc_val hc_nn dlim17 checkDlim_17
    7581 1000 (by omega) (by omega) (by have h := rieszDelta_seventeen_ge; push_cast at h; exact h)
    false (fun h => Bool.noConfusion h) checkOddSupport_17 hprev hv_pos hprim hce
    (fun h hh_O hh_li hh_mono hh_span hh_greedy hS_card =>
      False.elim (rank4_supp5_impossible_of_delta_ge (by omega)
        (by have h := rieszDelta_seventeen_ge; push_cast at h; exact h)
        hv_pos hv_inj hce hh_O hh_li hh_mono hh_span hh_greedy hS_card))
    (fun h hh_O hh_li hh_mono hh_span hh_greedy hS_card => by
      have hdet := rank4_supp6_det_le_133 (by omega)
        (by have h := rieszDelta_seventeen_ge; push_cast at h; linarith)
        hv_pos hv_inj hce hh_O hh_li hh_mono hh_span hh_greedy hS_card
      exact close_r4_of_det (by omega) (by omega) hprev hv_pos hprim hce
        (linearIndependent_real_of_rat hh_li)
        (fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2)
        (H4 := htab17QP 4) (cLo := cRR2_17QP) (by decide) (by decide) hc_val hc_nn
        (fun u hu0 hu => by simp only [htab17QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_seventeen_r4 u hu0 hu)
        (D := 133) (by omega) (by exact_mod_cast hdet) chk_r4_17_46)
  unfold effPowRR2_17; rw [← hc_eq]; exact h17

def primesSeventeenRR2 : List ℕ :=
  [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
   263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
   359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
   457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
   569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
   659, 661, 673, 677, 683]

def modulusSeventeenRR2 : ℕ :=
    12252240 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 *
    79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 *
    157 * 163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 *
    239 * 241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 * 317 *
    331 * 337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 * 409 * 419 *
    421 * 431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 * 491 * 499 * 503 *
    509 * 521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 * 587 * 593 * 599 * 601 * 607 *
    613 * 617 * 619 * 631 * 641 * 643 * 647 * 653 * 659 * 661 * 673 * 677 * 683

theorem extSieveLcm_primesSeventeenRR2 :
    extSieveLcm 17 primesSeventeenRR2 = modulusSeventeenRR2 := by
  unfold extSieveLcm primesSeventeenRR2 modulusSeventeenRR2; rw [baseLcm_seventeen]; decide

theorem flag_rr2_threshold_seventeen :
    1 ≤ ((extSieveLcm 17 primesSeventeenRR2 : ℚ) ^ 2) * effPowRR2_17 := by
  rw [extSieveLcm_primesSeventeenRR2]
  exact threshold_of_nat_pow (M := modulusSeventeenRR2) (aNum := 134861) (eExp := 39) (n := 17) (by decide)

theorem posInt_seventeen_rr2_of_primeDivs
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesSeventeenRR2, ∀ v : Fin 17 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / ((17 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 17) (C := effPowRR2_17) (by omega) (by norm_num [effPowRR2_17, cRR2_17])
    primesSeventeenRR2 hdiv
    (fun hv_pos hprim hce => relation_rank_schur_bound_seventeen hprev hv_pos hprim hce)
    flag_rr2_threshold_seventeen

/-! #### 5.5 Unconditional Tier A+ Bound, Prime List, Threshold & Assembler for `k = 19` (`n = 18`, `log B = 767.96`, drops `827, 823, 821, 811`) -/

theorem relation_rank_schur_bound_eighteen
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 18 → ℕ} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * effPowRR2_18 < 1 := by
  have hv_inj := injective_of_not_hasLR hprev hv_pos hce
  have hc_eq : cRR2_18QP.toRat = cRR2_18 := by unfold cRR2_18QP cRR2_18 QPair.toRat; push_cast; rfl
  have hc_val : cRR2_18QP.valid := Nat.pow_pos (by omega)
  have hc_nn : 0 ≤ cRR2_18QP.num := by decide
  have h18 := relation_rank_schur_bound_of_cert (n := 18) (by omega) (by omega) htab18QP
    (fun r hr3 hr8 => by interval_cases r <;> exact ⟨by decide, by decide⟩)
    (fun r hr3 hr8 u hu0 hu => by
      interval_cases r
      · simp only [htab18QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_eighteen_r3 u hu0 hu
      · simp only [htab18QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_eighteen_r4 u hu0 hu
      · simp only [htab18QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_eighteen_r5 u hu0 hu
      · simp only [htab18QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_eighteen_r6 u hu0 hu
      · simp only [htab18QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_eighteen_r7 u hu0 hu
      · simp only [htab18QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_eighteen_r8 u hu0 hu)
    cRR2_18QP hc_val hc_nn dlim18 checkDlim_18
    8956 1000 (by omega) (by omega) (by have h := rieszDelta_eighteen_ge; push_cast at h; exact h)
    true (fun _ => by have h := rieszDelta_eighteen_ge; push_cast at h; exact h) checkOddSupport_18 hprev hv_pos hprim hce
    (fun h hh_O hh_li hh_mono hh_span hh_greedy hS_card =>
      False.elim (rank4_supp5_impossible_of_delta_ge (by omega)
        (by have h := rieszDelta_eighteen_ge; push_cast at h; linarith)
        hv_pos hv_inj hce hh_O hh_li hh_mono hh_span hh_greedy hS_card))
    (fun h hh_O hh_li hh_mono hh_span hh_greedy hS_card => by
      have hdet := rank4_supp6_det_le_81 (by omega)
        (by have h := rieszDelta_eighteen_ge; push_cast at h; exact h)
        hv_pos hv_inj hce hh_O hh_li hh_mono hh_span hh_greedy hS_card
      exact close_r4_of_det (by omega) (by omega) hprev hv_pos hprim hce
        (linearIndependent_real_of_rat hh_li)
        (fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2)
        (H4 := htab18QP 4) (cLo := cRR2_18QP) (by decide) (by decide) hc_val hc_nn
        (fun u hu0 hu => by simp only [htab18QP, QPair.toRat, Int.cast_ofNat, Nat.cast_ofNat]; exact schur_H_eighteen_r4 u hu0 hu)
        (D := 81) (by omega) (by exact_mod_cast hdet) chk_r4_18_46)
  unfold effPowRR2_18; rw [← hc_eq]; exact h18

def primesEighteenRR2 : List ℕ :=
  [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
   367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
   461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
   571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769,
   773, 787, 797, 809]

def modulusEighteenRR2 : ℕ :=
    232792560 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 *
    83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127 * 131 * 137 * 139 * 149 * 151 * 157 *
    163 * 167 * 173 * 179 * 181 * 191 * 193 * 197 * 199 * 211 * 223 * 227 * 229 * 233 * 239 *
    241 * 251 * 257 * 263 * 269 * 271 * 277 * 281 * 283 * 293 * 307 * 311 * 313 * 317 * 331 *
    337 * 347 * 349 * 353 * 359 * 367 * 373 * 379 * 383 * 389 * 397 * 401 * 409 * 419 * 421 *
    431 * 433 * 439 * 443 * 449 * 457 * 461 * 463 * 467 * 479 * 487 * 491 * 499 * 503 * 509 *
    521 * 523 * 541 * 547 * 557 * 563 * 569 * 571 * 577 * 587 * 593 * 599 * 601 * 607 * 613 *
    617 * 619 * 631 * 641 * 643 * 647 * 653 * 659 * 661 * 673 * 677 * 683 * 691 * 701 * 709 *
    719 * 727 * 733 * 739 * 743 * 751 * 757 * 761 * 769 * 773 * 787 * 797 * 809

theorem extSieveLcm_primesEighteenRR2 :
    extSieveLcm 18 primesEighteenRR2 = modulusEighteenRR2 := by
  unfold extSieveLcm primesEighteenRR2 modulusEighteenRR2; rw [baseLcm_eighteen]; decide

theorem flag_rr2_threshold_eighteen :
    1 ≤ ((extSieveLcm 18 primesEighteenRR2 : ℚ) ^ 2) * effPowRR2_18 := by
  rw [extSieveLcm_primesEighteenRR2]
  exact threshold_of_nat_pow (M := modulusEighteenRR2) (aNum := 875606) (eExp := 43) (n := 18) (by decide)

theorem posInt_eighteen_rr2_of_primeDivs
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primesEighteenRR2, ∀ v : Fin 18 → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / ((18 : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := 18) (C := effPowRR2_18) (by omega) (by norm_num [effPowRR2_18, cRR2_18])
    primesEighteenRR2 hdiv
    (fun hv_pos hprim hce => relation_rank_schur_bound_eighteen hprev hv_pos hprim hce)
    flag_rr2_threshold_eighteen

end AssemblyAndPrimes

end LonelyRunner
