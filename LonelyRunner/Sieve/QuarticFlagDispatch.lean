module

public import LonelyRunner.Sieve.QuarticColoopBridge

@[expose] public section

/-!
# Universal Pure-Kernel Flag-Dispatch Engine for `Mix(.50, 1/4)` (`QuarticFlagDispatch`)

Universal (`∀ n ≥ 3`), pure-kernel (`[propext, Classical.choice, Quot.sound]`, `0` `sorry`,
`0` `native_decide`) flag-dispatch module eliminating `S_stages`, `F_stage`, `hF_end`, `hcell`,
and `hcone` from `QuarticColoopBridge.lonelyRunnerPosInt_W17Quartic_of_table` /
`lonelyRunnerPosInt_W17Quartic_of_primeCert` across ALL `n ≥ 3` (including `k = 12..21`):

1. **§1 Weighted HKZ-3 + 2D-Gauss Flag Existence (`exists_hkz3_gauss_flag_weighted_ortho_dual`):**
   Upgrades `Hkz3Pooling.exists_hkz3_flag_weighted_ortho_dual` to also expose the exact 2D-Gauss
   pair-reduction witness `hgauss` required by `Voronoi2DPooling.nearest_plane_voronoi2d_weighted`
   and `QuarticColoopBridge.theorem_G_T1_vor2d_quartic_of_gs`, plus `hb_pos` and prefix `finrank`.
2. **§2 Exact 2D-Voronoi Product Bound (`prod_le_of_dpVor_le`) & `etaSq = (16/27)^(j/2)` Stage-2:**
   Proves `∏ i : Fin m, t i ≤ (27 / 16) ^ (m / 2) * (dpVor t / m) ^ m` for every positive sequence
   `t : Fin m → ℝ` (sharp at alternating `(1, 3/4, ...)`), derives
   `classWeightShareQuartic_le_d_sq_th2_W_of_dpVor` at `etaVor2D j = (16 / 27 : ℚ) ^ (j / 2)`,
   and defines pure-rational Stage-2 `Dmax`/`PDD` checkers (`checkStage2LagrangeDmaxRowVor2DQ`,
   `checkStage2LagrangePddRowVor2DQ`) with soundness directly from `dpVor ≤ F_j`.
3. **§3 Unconditional Quartic Stage-0 Clearance (`C_pw = 27/20 = 135/100` & `Q_max = 2`):**
   Proves the exact pairwise-shift bound `q(u) y² + q(y) u² ≤ (27 / 20) * (u + y)²` for
   `q = speedWeightQuartic`, derives `margin_sq_div_Cpw_lt_dpVor_quartic`,
   `flagFdelta_zero_div_Cpw_lt_dpVor_quartic` (`(20 / 27) * flagFdelta n j 0 < dpVor`), and
   `flagFdelta_zero_div_two_lt_dpVor_quartic` (`(1 / 2) * flagFdelta n j 0 < dpVor`).
4. **§4 Sound Unshifted & Support-Capped `R++` Coloop Closure (`checkRppColoopQuarticLevelBoundedQ`):**
   Always verifies `s = 0` (`checkRppS0QuarticQ`) and `1 ≤ s ≤ min (j - 1) sMax`, plus
   `coloopSet_card_le_of_dual_supp` proving `(coloopSet V_j).card ≤ n - a` whenever `h` has
   support size `a` and `span_ℝ(b) = span_ℝ(h)`.
5. **§5 `HasCapSound` + Explicit `R > r_hi` Overflow Extraction:**
   Extracts either an active `(r, a)` dual basis with `cap r a ≠ 0`, `det ≤ cap r a`, and
   support size `a`, OR an overflow `r_hi`-basis with `det ≤ (maxOddLe n) ^ r_hi`.
6. **§6 Full Multi-Stage `WIntervalChainQuartic` & Pure-Rational Checker:**
   Modular per-interval `hwTable` (DirectW/SchurW × Pos/Neg), `rppTable`, per-cell multi-stage
   Voronoi2D + Stage-2 (`Dmax`/`PDD`) chains, and explicit `overflowCell`.
7. **§7 Flagship Unconditional Endpoints (`lonelyRunnerPosInt_W17Quartic_uncond`,
   `lonelyRunnerPosInt_W17Quartic_primeCert_uncond`,
   `lonelyRunnerPosInt_W17Quartic_primeCert_noImproper_uncond`).**
-/

namespace LonelyRunner.QuarticFlagDispatch

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.Staged
open LonelyRunner.FlagGeometry
open LonelyRunner.LinearMetricW
open LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsExtra
open LonelyRunner.Voronoi2DPooling
open LonelyRunner.TorusRpp
open LonelyRunner.ColoopLambdaShift
open LonelyRunner.QuarticSharpCore
open LonelyRunner.PddWaste
open LonelyRunner.FlagDispatch
open LonelyRunner.LemmaWPlus
open LonelyRunner.QuarticColoopBridge

/-! ## §1  Weighted HKZ-3 + 2D-Gauss Flag Existence & Prefix Helpers -/

section Hkz3GaussFlag

private theorem wProjOff_smul_vec {n : ℕ} (q v x : Fin n → ℝ) (c : ℝ) :
    wProjOff q v (c • x) = c • wProjOff q v x := by
  ext k
  simp only [wProjOff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : wInner q (c • x) v = c * wInner q x v := by
    unfold wInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [h1]; ring

private theorem wProjOff_sum_vec {n : ℕ} {ι : Type*} (q v : Fin n → ℝ)
    (s : Finset ι) (f : ι → Fin n → ℝ) :
    wProjOff q v (∑ i ∈ s, f i) = ∑ i ∈ s, wProjOff q v (f i) := by
  ext k
  simp only [wProjOff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have h1 : wInner q (∑ i ∈ s, f i) v = ∑ i ∈ s, wInner q (f i) v := by
    unfold wInner
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_div]
  rw [h1, Finset.sum_div, Finset.sum_mul, Finset.sum_sub_distrib]

private theorem gramSchmidt_prefix_eq_sub {d m n : ℕ} (hm : m ≤ d) (e : Fin d → Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k < m),
      gramSchmidt (fun l : Fin m => e ⟨l.1, by omega⟩) ⟨k, hk⟩ = gramSchmidt e ⟨k, by omega⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [gramSchmidt, gramSchmidt]
    ext coord
    dsimp only
    congr 1
    simp only [dite_eq_ite]
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun i : Fin m => i.1 < k)]
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun i : Fin d => i.1 < k)]
    refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun i hi => ⟨⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, Fin.ext rfl⟩)
      (fun i hi => by
        have hik : i.1 < k := (Finset.mem_filter.mp hi).2
        have hgs := ih i.1 hik i.isLt
        rw [hgs])

private theorem gsCoeff_prefix_eq {d m n : ℕ} (hm : m ≤ d) (e : Fin d → Fin n → ℝ)
    (i k : Fin m) :
    gsCoeff (fun l : Fin m => e ⟨l.1, by omega⟩) i k =
      gsCoeff e ⟨i.1, by omega⟩ ⟨k.1, by omega⟩ := by
  unfold gsCoeff
  rw [gramSchmidt_prefix_eq_sub hm e k.1 k.isLt]

/-- **Weighted HKZ-3 + 2D-Gauss Flag Existence Orthogonal to a Dual Subspace:**
Upgrades `Hkz3Pooling.exists_hkz3_flag_weighted_ortho_dual` by also returning:
- `hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q (bStar i)`
- `hgauss`: the exact 2D-Gauss pair-reduction witness on the first `m` basis vectors required by
  `Voronoi2DPooling.nearest_plane_voronoi2d_weighted` and
  `QuarticColoopBridge.theorem_G_T1_vor2d_quartic_of_gs`. -/
theorem exists_hkz3_gauss_flag_weighted_ortho_dual {n r m : ℕ} (hn : 2 ≤ n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (_hv : ∀ k, 0 < v k) (hprim : speedGcd v = 1)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (h : Fin r → Fin n → ℤ) :
    ∃ (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)),
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 ∧
      (∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0) ∧
      (∀ i : Fin (n - 1), 0 < wNormSq q (bStar i)) ∧
      (∀ ⦃i k : Fin (n - 1)⦄, i < k → wInner q (bStar i) (bStar k) = 0) ∧
      (∀ k : Fin (n - 1),
        wProjOff q (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
          Submodule.span ℝ ((fun i =>
            wProjOff q (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k})) ∧
      (∀ (i : Fin m) (hi : i.1 + 1 < m),
        ∃ (rZ : ℤ) (μ : ℝ),
          wProjOff q (fun s => (v s : ℝ)) (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
            (rZ : ℝ) • wProjOff q (fun s => (v s : ℝ)) (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
            (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
          Submodule.span ℝ ((fun l : Fin m =>
            wProjOff q (fun s => (v s : ℝ)) (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin m | l < i}) ∧
          |μ| ≤ 1 / 2 ∧
          wNormSq q (bStar ⟨i.1, by omega⟩) ≤
            wNormSq q (bStar ⟨i.1 + 1, by omega⟩) +
              μ ^ 2 * wNormSq q (bStar ⟨i.1, by omega⟩)) ∧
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
    rw [hEq]; exact h1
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
      rw [wProjOff_sum_vec]
      simp only [Finset.sum_apply, wProjOff_smul_vec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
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
  obtain ⟨Tm, hTm_det, hTm_gauss, hTm_lov, hTm_hkz3⟩ := exists_hkz3_basis e₁_head he₁_head_li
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
    rw [hz_eq, wProjOff_sum_vec]
    simp only [e, e₀, Finset.sum_apply, wProjOff_smul_vec, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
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
  have hbStar_mem_span : ∀ (l : Fin (n - 1)) (k : Fin (n - 1)), l.1 < k.1 →
      (fun s : Fin n => gramSchmidt e l s * Real.sqrt (q s)) ∈
        Submodule.span ℝ ((fun i => wProjOff q vR (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}) := by
    intro l k hlk
    obtain ⟨μ, _, hμ0, hgs_span⟩ := gramSchmidt_mem_span e l
    have hvec : (fun s : Fin n => gramSchmidt e l s * Real.sqrt (q s)) =
        ∑ j : Fin (n - 1), μ j • wProjOff q vR (fun s => (z j s : ℝ)) := by
      ext s
      have hgs_s := congrFun hgs_span s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgs_s ⊢
      rw [hgs_s, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he_eq j s]; field_simp [(hsq_pos s).ne']
    rw [hvec]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hjl : j.1 ≤ l.1
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨j, show j < k from Fin.lt_def.mpr (by omega), rfl⟩
    · rw [hμ0 j (by omega), zero_smul]; exact Submodule.zero_mem _
  have hbStar_mem_span_m : ∀ (l : Fin m) (i : Fin m), l.1 < i.1 →
      (fun s : Fin n => gramSchmidt e ⟨l.1, by omega⟩ s * Real.sqrt (q s)) ∈
        Submodule.span ℝ ((fun j : Fin m =>
          wProjOff q vR (fun s => (z ⟨j.1, by omega⟩ s : ℝ))) '' {j : Fin m | j < i}) := by
    intro l i hli
    obtain ⟨μ, _, hμ0, hgs_span⟩ := gramSchmidt_mem_span e ⟨l.1, by omega⟩
    have hvec : (fun s : Fin n => gramSchmidt e ⟨l.1, by omega⟩ s * Real.sqrt (q s)) =
        ∑ j : Fin (n - 1), μ j • wProjOff q vR (fun s => (z j s : ℝ)) := by
      ext s
      have hgs_s := congrFun hgs_span s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgs_s ⊢
      rw [hgs_s, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he_eq j s]; field_simp [(hsq_pos s).ne']
    rw [hvec]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hjl : j.1 ≤ l.1
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hji : j.1 < i.1 := by omega
      have hjm : j.1 < m := by have := i.isLt; omega
      exact ⟨⟨j.1, hjm⟩, show (⟨j.1, hjm⟩ : Fin m) < i from Fin.lt_def.mpr hji, rfl⟩
    · rw [hμ0 j (by dsimp; omega), zero_smul]; exact Submodule.zero_mem _
  refine ⟨z, bStar, hdet_z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro i
    rw [hwNormSq_bStar]
    exact gramSchmidt_normSq_pos he_li i
  · intro i k hik
    rw [hwInner_bStar, gramSchmidt_orthog he_li (Fin.ne_of_lt hik)]
  · intro k
    have hdiff_e : e k - gramSchmidt e k =
        ∑ i : Fin (n - 1), if i.1 < k.1 then gsCoeff e k i • gramSchmidt e i else 0 := by
      exact (eq_sub_of_add_eq' (eq_sum_gramSchmidt e k).symm).symm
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
      exact Submodule.smul_mem _ _ (hbStar_mem_span i k hik)
    · simp only [hik, ↓reduceIte]; exact Submodule.zero_mem _
  · intro i hi
    obtain ⟨rZ, hμ_le, hgauss_e⟩ := hTm_gauss i hi
    let μ : ℝ := gsCoeff e ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ - (rZ : ℝ)
    have hμ_eq : μ = gsCoeff (fun l : Fin m => ∑ j : Fin m, (Tm j l : ℝ) • e₁_head j) ⟨i.1 + 1, hi⟩ i - (rZ : ℝ) := by
      dsimp only [μ]
      rw [← hfun, gsCoeff_prefix_eq (by omega : m ≤ n - 1) e ⟨i.1 + 1, hi⟩ i]
    refine ⟨rZ, μ, ?_, ?_, ?_⟩
    · have hsum_next := eq_sum_gramSchmidt e ⟨i.1 + 1, by omega⟩
      have hsum_cur := eq_sum_gramSchmidt e ⟨i.1, by omega⟩
      have hrem : wProjOff q vR (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
            (rZ : ℝ) • wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
            (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) =
          ∑ l : Fin m, if l.1 < i.1 then
            (gsCoeff e ⟨i.1 + 1, by omega⟩ ⟨l.1, by omega⟩ -
              (rZ : ℝ) * gsCoeff e ⟨i.1, by omega⟩ ⟨l.1, by omega⟩) •
              (fun s => gramSchmidt e ⟨l.1, by omega⟩ s * Real.sqrt (q s))
            else 0 := by
        ext s
        have h1 : wProjOff q vR (fun t => (z ⟨i.1 + 1, by omega⟩ t : ℝ)) s =
            e ⟨i.1 + 1, by omega⟩ s * Real.sqrt (q s) := by
          rw [he_eq ⟨i.1 + 1, by omega⟩ s, div_mul_cancel₀ _ (hsq_pos s).ne']
        have h0 : wProjOff q vR (fun t => (z ⟨i.1, by omega⟩ t : ℝ)) s =
            e ⟨i.1, by omega⟩ s * Real.sqrt (q s) := by
          rw [he_eq ⟨i.1, by omega⟩ s, div_mul_cancel₀ _ (hsq_pos s).ne']
        have hs1 := congrFun hsum_next s
        have hs0 := congrFun hsum_cur s
        simp only [Pi.add_apply, Finset.sum_apply] at hs1 hs0
        -- Split `l < i + 1` into `l = i` and `l < i`
        have hsplit1 : (∑ l : Fin (n - 1),
              (if l.1 < i.1 + 1 then gsCoeff e ⟨i.1 + 1, by omega⟩ l • gramSchmidt e l else 0) s) =
            gsCoeff e ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ * gramSchmidt e ⟨i.1, by omega⟩ s +
            ∑ l : Fin m, if l.1 < i.1 then
              gsCoeff e ⟨i.1 + 1, by omega⟩ ⟨l.1, by omega⟩ * gramSchmidt e ⟨l.1, by omega⟩ s else 0 := by
          have hl_eval : ∀ l : Fin (n - 1),
              (if l.1 < i.1 + 1 then gsCoeff e ⟨i.1 + 1, by omega⟩ l • gramSchmidt e l else 0) s =
              if l.1 < i.1 + 1 then gsCoeff e ⟨i.1 + 1, by omega⟩ l * gramSchmidt e l s else 0 := fun l => by
            by_cases hlt : l.1 < i.1 + 1 <;> simp [hlt]
          simp_rw [hl_eval]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i.1, by omega⟩ : Fin (n - 1)))]
          have hself : (if (⟨i.1, by omega⟩ : Fin (n - 1)).1 < i.1 + 1 then
              gsCoeff e ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ * gramSchmidt e ⟨i.1, by omega⟩ s else 0) =
              gsCoeff e ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ * gramSchmidt e ⟨i.1, by omega⟩ s := by
            simp
          rw [hself]
          congr 1
          rw [← Finset.sum_filter (s := Finset.univ.erase ⟨i.1, by omega⟩) (p := fun l : Fin (n - 1) => l.1 < i.1 + 1)]
          rw [← Finset.sum_filter (s := Finset.univ) (p := fun l : Fin m => l.1 < i.1)]
          refine Finset.sum_bij (fun l hl => ⟨l.1, by
              have hne : l ≠ ⟨i.1, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_filter.mp hl).1).1
              have hlt := (Finset.mem_filter.mp hl).2
              have : l.1 ≠ i.1 := fun h => hne (Fin.ext h)
              omega⟩)
            (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hne : l ≠ ⟨i.1, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_filter.mp hl).1).1
              have hlt := (Finset.mem_filter.mp hl).2
              have : l.1 ≠ i.1 := fun h => hne (Fin.ext h)
              dsimp; omega⟩)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun l hl => ⟨⟨l.1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => by
                have := congrArg Fin.val h; dsimp at this
                have := (Finset.mem_filter.mp hl).2; omega,
                Finset.mem_univ _⟩, by have := (Finset.mem_filter.mp hl).2; dsimp; omega⟩,
              Fin.ext rfl⟩)
            (fun _ _ => rfl)
        have hsplit0 : (∑ l : Fin (n - 1),
              (if l.1 < i.1 then gsCoeff e ⟨i.1, by omega⟩ l • gramSchmidt e l else 0) s) =
            ∑ l : Fin m, if l.1 < i.1 then
              gsCoeff e ⟨i.1, by omega⟩ ⟨l.1, by omega⟩ * gramSchmidt e ⟨l.1, by omega⟩ s else 0 := by
          have hl_eval : ∀ l : Fin (n - 1),
              (if l.1 < i.1 then gsCoeff e ⟨i.1, by omega⟩ l • gramSchmidt e l else 0) s =
              if l.1 < i.1 then gsCoeff e ⟨i.1, by omega⟩ l * gramSchmidt e l s else 0 := fun l => by
            by_cases hlt : l.1 < i.1 <;> simp [hlt]
          simp_rw [hl_eval]
          rw [← Finset.sum_filter (s := Finset.univ) (p := fun l : Fin (n - 1) => l.1 < i.1)]
          rw [← Finset.sum_filter (s := Finset.univ) (p := fun l : Fin m => l.1 < i.1)]
          refine Finset.sum_bij (fun l hl => ⟨l.1, by have := (Finset.mem_filter.mp hl).2; omega⟩)
            (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun l hl => ⟨⟨l.1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        rw [h1, h0, hs1, hs0, hsplit1, hsplit0]
        dsimp only [bStar, μ]
        have hsub_sum :
            ((∑ l : Fin m, if l.1 < i.1 then
                gsCoeff e ⟨i.1 + 1, by omega⟩ ⟨l.1, by omega⟩ * gramSchmidt e ⟨l.1, by omega⟩ s else 0) -
              (rZ : ℝ) * (∑ l : Fin m, if l.1 < i.1 then
                gsCoeff e ⟨i.1, by omega⟩ ⟨l.1, by omega⟩ * gramSchmidt e ⟨l.1, by omega⟩ s else 0)) *
              Real.sqrt (q s) =
            ∑ l : Fin m, (if l.1 < i.1 then
              (gsCoeff e ⟨i.1 + 1, by omega⟩ ⟨l.1, by omega⟩ -
                (rZ : ℝ) * gsCoeff e ⟨i.1, by omega⟩ ⟨l.1, by omega⟩) •
                (fun t => gramSchmidt e ⟨l.1, by omega⟩ t * Real.sqrt (q t))
              else 0) s := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hli : l.1 < i.1
          · simp only [hli, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; ring
          · simp only [hli, ↓reduceIte, Pi.zero_apply, mul_zero, sub_self, zero_mul]
        linarith
      rw [hrem]
      refine Submodule.sum_mem _ fun l _ => ?_
      by_cases hli : l.1 < i.1
      · simp only [hli, ↓reduceIte]
        exact Submodule.smul_mem _ _ (hbStar_mem_span_m l i hli)
      · simp only [hli, ↓reduceIte]; exact Submodule.zero_mem _
    · rwa [hμ_eq]
    · rw [hwNormSq_bStar, hwNormSq_bStar, hμ_eq]
      have hpre1 := gramSchmidt_prefix_eq_sub (by omega : m ≤ n - 1) e i.1 i.isLt
      have hpre2 := gramSchmidt_prefix_eq_sub (by omega : m ≤ n - 1) e (i.1 + 1) hi
      rw [← hpre1, ← hpre2, hfun]
      exact hgauss_e
  · intro i hi
    rw [hwNormSq_bStar, hwNormSq_bStar]
    have hpre1 := gramSchmidt_prefix_eq_sub (by omega : m ≤ n - 1) e i.1 i.isLt
    have hpre2 := gramSchmidt_prefix_eq_sub (by omega : m ≤ n - 1) e (i.1 + 1) hi
    rw [← hpre1, ← hpre2, hfun]
    exact hTm_lov i hi
  · intro i hi2
    rw [hwNormSq_bStar, hwNormSq_bStar, hwNormSq_bStar]
    have hpre0 := gramSchmidt_prefix_eq_sub (by omega : m ≤ n - 1) e i.1 i.isLt
    have hpre1 := gramSchmidt_prefix_eq_sub (by omega : m ≤ n - 1) e (i.1 + 1) (by omega)
    have hpre2 := gramSchmidt_prefix_eq_sub (by omega : m ≤ n - 1) e (i.1 + 2) hi2
    rw [← hpre0, ← hpre1, ← hpre2, hfun]
    exact hTm_hkz3 i hi2

/-- Prefix `dpVorPrefix` at index `j - 1` equals `dpVor` on the first `j` entries. -/
theorem dpVorPrefix_eq_dpVor_prefix {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (t : Fin m → ℝ) :
    dpVorPrefix t ⟨j - 1, by omega⟩ = dpVor (fun i : Fin j => t ⟨i.1, by omega⟩) := by
  unfold dpVorPrefix dpVor
  have hj_eq : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  calc dpVorAux t (j - 1 + 1) (by omega)
      = dpVorAux t j hjm := dpVorAux_eq_of_eq t (by omega) hjm hj_eq
    _ = dpVorAux (fun i : Fin j => t ⟨i.1, by omega⟩) j le_rfl :=
        dpVorAux_congr t (fun i : Fin j => t ⟨i.1, by omega⟩) j hjm le_rfl (fun _ _ => rfl)

/-- Prefix restriction of `hgauss` from `Fin m` to `Fin j` (`j ≤ m`). -/
theorem hgauss_restrict {n m j : ℕ} (hjm : j ≤ m) (q : Fin n → ℝ) (vR : Fin n → ℝ)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)) (hm_le : m ≤ n - 1)
    (hgauss : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      ∃ (rZ : ℤ) (μ : ℝ),
        wProjOff q vR (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
          (rZ : ℝ) • wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
          (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
        Submodule.span ℝ ((fun l : Fin m =>
          wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin m | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq q (bStar ⟨i.1, by omega⟩) ≤
          wNormSq q (bStar ⟨i.1 + 1, by omega⟩) +
            μ ^ 2 * wNormSq q (bStar ⟨i.1, by omega⟩)) :
    ∀ (i : Fin j) (hi : i.1 + 1 < j),
      ∃ (rZ : ℤ) (μ : ℝ),
        wProjOff q vR (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
          (rZ : ℝ) • wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
          (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
        Submodule.span ℝ ((fun l : Fin j =>
          wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin j | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq q (bStar ⟨i.1, by omega⟩) ≤
          wNormSq q (bStar ⟨i.1 + 1, by omega⟩) +
            μ ^ 2 * wNormSq q (bStar ⟨i.1, by omega⟩) := by
  intro i hi
  obtain ⟨rZ, μ, hmem, hμ, hnorm⟩ := hgauss ⟨i.1, by omega⟩ (by dsimp; omega)
  refine ⟨rZ, μ, ?_, hμ, hnorm⟩
  have hsub : ((fun l : Fin m => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) ''
      {l : Fin m | l < ⟨i.1, by omega⟩}) ⊆
      ((fun l : Fin j => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) ''
        {l : Fin j | l < i}) := by
    rintro _ ⟨l, hl, rfl⟩
    have hli : l.1 < i.1 := hl
    exact ⟨⟨l.1, by omega⟩, show (⟨l.1, by omega⟩ : Fin j) < i from Fin.lt_def.mpr hli, rfl⟩
  exact Submodule.span_mono hsub hmem

/-- Prefix restriction of `hgs` from `Fin (n - 1)` to `Fin j` (`j ≤ n - 1`). -/
theorem hgs_restrict {n j : ℕ} (hj : j ≤ n - 1) (q : Fin n → ℝ) (vR : Fin n → ℝ)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hgs : ∀ k : Fin (n - 1),
      wProjOff q vR (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i => wProjOff q vR (fun s => (z i s : ℝ))) ''
          {i : Fin (n - 1) | i < k})) :
    ∀ k : Fin j,
      wProjOff q vR (fun s => (z ⟨k.1, by omega⟩ s : ℝ)) - bStar ⟨k.1, by omega⟩ ∈
        Submodule.span ℝ ((fun i : Fin j => wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ))) ''
          {i : Fin j | i < k}) := by
  intro k
  have hmem := hgs ⟨k.1, by omega⟩
  have hsub : ((fun i : Fin (n - 1) => wProjOff q vR (fun s => (z i s : ℝ))) ''
      {i : Fin (n - 1) | i < ⟨k.1, by omega⟩}) ⊆
      ((fun i : Fin j => wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ))) ''
        {i : Fin j | i < k}) := by
    rintro _ ⟨i, hi, rfl⟩
    have hik : i.1 < k.1 := hi
    exact ⟨⟨i.1, by omega⟩, show (⟨i.1, by omega⟩ : Fin j) < k from Fin.lt_def.mpr hik, rfl⟩
  exact Submodule.span_mono hsub hmem

/-- Exact dimension `j + 1` and integral basis span of the `j`-th flag subspace `V_j`
constructed from a unimodular bordered basis `(v, z)`. -/
theorem flagSubspace_finrank_eq {n j : ℕ} (hn : 2 ≤ n) (hjn : j ≤ n - 1)
    (v : Fin n → ℕ) (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1) :
    let B_int : Fin (j + 1) → Fin n → ℤ := fun l s =>
      if hl : l.1 = 0 then (v s : ℤ) else z ⟨l.1 - 1, by omega⟩ s
    let V : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ)))
    V = Submodule.span ℝ (Set.range fun l : Fin (j + 1) => fun s => (B_int l s : ℝ)) ∧
    Module.finrank ℝ V = j + 1 ∧
    (fun s => (v s : ℝ)) ∈ V := by
  intro B_int V
  have hset_eq : (insert (fun s => (v s : ℝ))
      (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ))) =
      Set.range (fun l : Fin (j + 1) => fun s => (B_int l s : ℝ)) := by
    ext x
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨0, Nat.succ_pos j⟩, by ext s; simp [B_int]⟩
      · exact ⟨⟨i.1 + 1, by omega⟩, by ext s; simp [B_int]⟩
    · rintro ⟨l, rfl⟩
      by_cases hl0 : l.1 = 0
      · left; ext s; simp only [B_int, hl0, ↓reduceDIte, Int.cast_natCast]
      · right; refine ⟨⟨l.1 - 1, by omega⟩, by ext s; simp only [B_int, hl0, ↓reduceDIte]⟩
  have hV_eq : V = Submodule.span ℝ (Set.range fun l : Fin (j + 1) => fun s => (B_int l s : ℝ)) := by
    dsimp only [V]; rw [hset_eq]
  have hB_li : LinearIndependent ℝ (fun l : Fin (j + 1) => fun s => (B_int l s : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let u : Fin n → ℝ := fun r => if hr : r.1 < j + 1 then c ⟨r.1, hr⟩ else 0
    have hu_vec : u ᵥ* borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) = 0 := by
      ext s
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hs := congrFun hc s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
      rw [← hs, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => r.1 < j + 1)]
      have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.1 < j + 1),
          u r * borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) r s = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hnot : ¬ r.1 < j + 1 := (Finset.mem_filter.mp hr).2
          simp only [u, hnot, ↓reduceDIte, zero_mul]
      rw [htail, add_zero]
      refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩)
        (fun r hr => by
          have hlt : r.1 < j + 1 := (Finset.mem_filter.mp hr).2
          by_cases hr0 : r.1 = 0
          · simp only [u, borderedBasis, Matrix.of_apply, B_int, hr0, Nat.succ_pos, ↓reduceDIte, Int.cast_natCast]
          · simp only [u, hlt, borderedBasis, Matrix.of_apply, B_int, hr0, ↓reduceDIte])
    have hu0 : u = 0 := by
      by_contra hne
      have hdet0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨u, hne, hu_vec⟩
      rw [hdet0, abs_zero] at hdet; norm_num at hdet
    intro l
    have hl := congrFun hu0 ⟨l.1, by omega⟩
    simp only [u, l.2, ↓reduceDIte, Pi.zero_apply] at hl
    exact hl
  refine ⟨hV_eq, ?_, Submodule.subset_span (Set.mem_insert _ _)⟩
  rw [hV_eq, finrank_span_eq_card hB_li, Fintype.card_fin]

end Hkz3GaussFlag

/-! ## §2  Exact 2D-Voronoi Product Bound (`prod_le_of_dpVor_le`) & Stage-2 `Vor2D` Soundness -/

section Voronoi2DProductBound

/-- Exact 2D-Voronoi efficiency factor `η_vor(j) = (16 / 27) ^ ⌊j / 2⌋` (`∈ ℚ`, strictly positive):
for every positive sequence `t : Fin j → ℝ`, `∏ i, t i ≤ (dpVor t / j)^j / η_vor(j)`
(sharp at alternating `(1, 3/4, 1, 3/4, ...)` for even `j`, and `η_vor(1) = 1`). -/
def etaVor2D (j : ℕ) : ℚ :=
  ((16 : ℚ) / 27) ^ (j / 2)

theorem etaVor2D_pos (j : ℕ) : 0 < etaVor2D j := by
  unfold etaVor2D; positivity

/-- Sharp pairwise 2D-Voronoi AM-GM inequality: for ALL `t0 > 0, t1 > 0` (even without HKZ-2!),
`t0 * t1 ≤ (27 / 16) * (phi2Ext t0 t1 / 2) ^ 2` (equality at `t1 / t0 = 3 / 4`). -/
theorem mul_le_phi2Ext_sq {t0 t1 : ℝ} (ht0 : 0 < t0) (_ht1 : 0 < t1) :
    t0 * t1 ≤ (27 / 16 : ℝ) * (phi2Ext t0 t1 / 2) ^ 2 := by
  unfold phi2Ext
  split_ifs with hle
  · unfold phi2Voronoi
    set r : ℝ := Real.sqrt (1 - t1 / t0)
    have hq : t1 / t0 ≤ 1 := (div_le_one ht0).mpr hle
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = 1 - t1 / t0 := Real.sq_sqrt (sub_nonneg.mpr hq)
    have ht1_eq : t1 = (1 - r ^ 2) * t0 := by
      have : t1 / t0 = 1 - r ^ 2 := by linarith
      calc t1 = (t1 / t0) * t0 := (div_mul_cancel₀ t1 ht0.ne').symm
        _ = (1 - r ^ 2) * t0 := by rw [this]
    have h1pr : 0 < 1 + r := by linarith
    have hdiv : 2 * t0 / (1 + r) / 2 = t0 / (1 + r) := by field_simp [h1pr.ne']
    rw [hdiv, div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos h1pr)]
    rw [ht1_eq]
    have hpoly : 0 ≤ (2 * r - 1) ^ 2 * (4 * r ^ 2 + 12 * r + 11) := by positivity
    have hid : 27 - 16 * (1 - r ^ 2) * (1 + r) ^ 2 =
        (2 * r - 1) ^ 2 * (4 * r ^ 2 + 12 * r + 11) := by ring
    have h16 : 16 * (1 - r ^ 2) * (1 + r) ^ 2 ≤ 27 := by linarith
    have ht0sq : 0 ≤ t0 ^ 2 := sq_nonneg t0
    nlinarith
  · nlinarith [sq_nonneg (t0 - t1)]

private theorem pow_mul_le_avg_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : ℕ)
    (hpq : 0 < p + q) :
    a ^ p * b ^ q ≤ (((p : ℝ) * a + (q : ℝ) * b) / ((p + q : ℕ) : ℝ)) ^ (p + q) := by
  let f : Fin (p + q) → ℝ := fun i => if i.1 < p then a else b
  have hne : (Finset.univ : Finset (Fin (p + q))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hpq⟩⟩
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (p + q))), 0 ≤ f i := fun i _ => by
    dsimp only [f]; split_ifs <;> assumption
  have ham : ∏ i : Fin (p + q), f i ≤ ((∑ i : Fin (p + q), f i) / ((p + q : ℕ) : ℝ)) ^ (p + q) := by
    have hcard_pos : (0 : ℝ) < ((p + q : ℕ) : ℝ) := Nat.cast_pos.mpr hpq
    have hw : ∑ _i : Fin (p + q), (((p + q : ℕ) : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (p + q)))
      (fun _ => (((p + q : ℕ) : ℝ)⁻¹)) f (fun _ _ => inv_nonneg.mpr hcard_pos.le) hw hnn
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hnn i (Finset.mem_univ i)) _)
      hgm (p + q)
    have hlhs : (∏ i : Fin (p + q), f i ^ (((p + q : ℕ) : ℝ)⁻¹)) ^ (p + q) = ∏ i : Fin (p + q), f i := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn i (Finset.mem_univ i)),
        inv_mul_cancel₀ hcard_pos.ne', Real.rpow_one]
    have hrhs : ∑ i : Fin (p + q), (((p + q : ℕ) : ℝ)⁻¹) * f i =
        (∑ i : Fin (p + q), f i) / ((p + q : ℕ) : ℝ) := by
      rw [← Finset.mul_sum, inv_mul_eq_div]
    rwa [hlhs, hrhs] at hpow
  have hprod : ∏ i : Fin (p + q), f i = a ^ p * b ^ q := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (p + q) => i.1 < p)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin (p + q) => i.1 < p), f i = a ^ p := by
      have hcard : (Finset.univ.filter (fun i : Fin (p + q) => i.1 < p)).card = p := by
        calc (Finset.univ.filter (fun i : Fin (p + q) => i.1 < p)).card
            = (Finset.univ : Finset (Fin p)).card := by
              refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
          _ = p := by simp
      calc ∏ i ∈ Finset.univ.filter (fun i : Fin (p + q) => i.1 < p), f i
          = ∏ _i ∈ Finset.univ.filter (fun i : Fin (p + q) => i.1 < p), a :=
            Finset.prod_congr rfl fun i hi => by simp [f, (Finset.mem_filter.mp hi).2]
        _ = a ^ p := by rw [Finset.prod_const, hcard]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin (p + q) => ¬ i.1 < p), f i = b ^ q := by
      have hcard : (Finset.univ.filter (fun i : Fin (p + q) => ¬ i.1 < p)).card = q := by
        calc (Finset.univ.filter (fun i : Fin (p + q) => ¬ i.1 < p)).card
            = (Finset.univ : Finset (Fin q)).card := by
              refine Finset.card_bij (fun i hi => ⟨i.1 - p, by have := (Finset.mem_filter.mp hi).2; omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun i₁ hi₁ i₂ hi₂ h => by
                  have h1 := (Finset.mem_filter.mp hi₁).2
                  have h2 := (Finset.mem_filter.mp hi₂).2
                  have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
                (fun i _ => ⟨⟨p + i.1, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                  Fin.ext (by dsimp; omega)⟩)
          _ = q := by simp
      calc ∏ i ∈ Finset.univ.filter (fun i : Fin (p + q) => ¬ i.1 < p), f i
          = ∏ _i ∈ Finset.univ.filter (fun i : Fin (p + q) => ¬ i.1 < p), b :=
            Finset.prod_congr rfl fun i hi => by simp [f, (Finset.mem_filter.mp hi).2]
        _ = b ^ q := by rw [Finset.prod_const, hcard]
    rw [h1, h2]
  have hsum : ∑ i : Fin (p + q), f i = (p : ℝ) * a + (q : ℝ) * b := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (p + q) => i.1 < p)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => i.1 < p), f i = (p : ℝ) * a := by
      have hcard : (Finset.univ.filter (fun i : Fin (p + q) => i.1 < p)).card = p := by
        calc (Finset.univ.filter (fun i : Fin (p + q) => i.1 < p)).card
            = (Finset.univ : Finset (Fin p)).card := by
              refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
          _ = p := by simp
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => i.1 < p), f i
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin (p + q) => i.1 < p), a :=
            Finset.sum_congr rfl fun i hi => by simp [f, (Finset.mem_filter.mp hi).2]
        _ = (p : ℝ) * a := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => ¬ i.1 < p), f i = (q : ℝ) * b := by
      have hcard : (Finset.univ.filter (fun i : Fin (p + q) => ¬ i.1 < p)).card = q := by
        calc (Finset.univ.filter (fun i : Fin (p + q) => ¬ i.1 < p)).card
            = (Finset.univ : Finset (Fin q)).card := by
              refine Finset.card_bij (fun i hi => ⟨i.1 - p, by have := (Finset.mem_filter.mp hi).2; omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun i₁ hi₁ i₂ hi₂ h => by
                  have h1 := (Finset.mem_filter.mp hi₁).2
                  have h2 := (Finset.mem_filter.mp hi₂).2
                  have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
                (fun i _ => ⟨⟨p + i.1, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                  Fin.ext (by dsimp; omega)⟩)
          _ = q := by simp
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => ¬ i.1 < p), f i
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin (p + q) => ¬ i.1 < p), b :=
            Finset.sum_congr rfl fun i hi => by simp [f, (Finset.mem_filter.mp hi).2]
        _ = (q : ℝ) * b := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [h1, h2]
  rwa [hprod, hsum] at ham

private theorem prod_le_dpVorAux_pow {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) :
    ∀ (k : ℕ) (hk : k ≤ m),
      ∏ i : Fin k, t ⟨i.1, i.isLt.trans_le hk⟩ ≤
        (27 / 16 : ℝ) ^ (k / 2) * (dpVorAux t k hk / (k : ℝ)) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 => simp [dpVorAux]
    | 1 =>
      simp only [Fin.prod_univ_one, dpVorAux, Nat.cast_one, div_one, pow_one, Fin.val_zero]
      have hdiv : (1 : ℕ) / 2 = 0 := rfl
      rw [hdiv, pow_zero, one_mul]
    | k' + 2 =>
      have hc1 : (1 : ℝ) ≤ 27 / 16 := by norm_num
      have hc0 : (0 : ℝ) ≤ 27 / 16 := by norm_num
      unfold dpVorAux
      set A1 : ℝ := dpVorAux t (k' + 1) (by omega) + t ⟨k' + 1, by omega⟩
      set A2 : ℝ := dpVorAux t k' (by omega) + phi2Ext (t ⟨k', by omega⟩) (t ⟨k' + 1, by omega⟩)
      by_cases hmin : A1 ≤ A2
      · rw [min_eq_left hmin]
        have hih1 := ih (k' + 1) (by omega) (by omega)
        have hsplit : ∏ i : Fin (k' + 2), t ⟨i.1, i.isLt.trans_le hk⟩ =
            (∏ i : Fin (k' + 1), t ⟨i.1, by omega⟩) * t ⟨k' + 1, by omega⟩ := by
          rw [Fin.prod_univ_castSucc]; rfl
        rw [hsplit]
        have hA1_nn : 0 ≤ dpVorAux t (k' + 1) (by omega) / ((k' + 1 : ℕ) : ℝ) :=
          div_nonneg (dpVorAux_nonneg t ht (k' + 1) (by omega)) (by positivity)
        have ham := pow_mul_le_avg_pow hA1_nn (ht ⟨k' + 1, by omega⟩).le (k' + 1) 1 (by omega)
        have hnum : ((k' + 1 : ℕ) : ℝ) * (dpVorAux t (k' + 1) (by omega) / ((k' + 1 : ℕ) : ℝ)) +
            (1 : ℕ) * t ⟨k' + 1, by omega⟩ = A1 := by
          have hne : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [mul_div_cancel₀ _ hne]; simp [A1]
        rw [hnum, pow_one] at ham
        have hpow_mono : (27 / 16 : ℝ) ^ ((k' + 1) / 2) ≤ (27 / 16 : ℝ) ^ ((k' + 2) / 2) :=
          pow_le_pow_right₀ hc1 (by omega)
        have hmul1 : (∏ i : Fin (k' + 1), t ⟨i.1, by omega⟩) * t ⟨k' + 1, by omega⟩ ≤
            (27 / 16 : ℝ) ^ ((k' + 1) / 2) *
              ((dpVorAux t (k' + 1) (by omega) / ((k' + 1 : ℕ) : ℝ)) ^ (k' + 1) * t ⟨k' + 1, by omega⟩) := by
          have := mul_le_mul_of_nonneg_right hih1 (ht ⟨k' + 1, by omega⟩).le
          linarith
        have hmul2 : (27 / 16 : ℝ) ^ ((k' + 1) / 2) *
              ((dpVorAux t (k' + 1) (by omega) / ((k' + 1 : ℕ) : ℝ)) ^ (k' + 1) * t ⟨k' + 1, by omega⟩) ≤
            (27 / 16 : ℝ) ^ ((k' + 1) / 2) * (A1 / ((k' + 2 : ℕ) : ℝ)) ^ (k' + 2) :=
          mul_le_mul_of_nonneg_left ham (pow_nonneg hc0 _)
        have hA1_pos : 0 ≤ (A1 / ((k' + 2 : ℕ) : ℝ)) ^ (k' + 2) := by
          have : 0 ≤ A1 := add_nonneg (dpVorAux_nonneg t ht (k' + 1) (by omega)) (ht ⟨k' + 1, by omega⟩).le
          positivity
        have hmul3 : (27 / 16 : ℝ) ^ ((k' + 1) / 2) * (A1 / ((k' + 2 : ℕ) : ℝ)) ^ (k' + 2) ≤
            (27 / 16 : ℝ) ^ ((k' + 2) / 2) * (A1 / ((k' + 2 : ℕ) : ℝ)) ^ (k' + 2) :=
          mul_le_mul_of_nonneg_right hpow_mono hA1_pos
        exact hmul1.trans (hmul2.trans hmul3)
      · rw [min_eq_right (le_of_not_ge hmin)]
        have hsplit : ∏ i : Fin (k' + 2), t ⟨i.1, i.isLt.trans_le hk⟩ =
            (∏ i : Fin k', t ⟨i.1, by omega⟩) * (t ⟨k', by omega⟩ * t ⟨k' + 1, by omega⟩) := by
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]; rfl
        rw [hsplit]
        have hpair := mul_le_phi2Ext_sq (ht ⟨k', by omega⟩) (ht ⟨k' + 1, by omega⟩)
        have hdiv2 : (k' + 2) / 2 = k' / 2 + 1 := by omega
        cases k' with
        | zero =>
          simp only [Fin.prod_univ_zero, one_mul, hdiv2, Nat.zero_div, zero_add, pow_one]
          simpa [A2, dpVorAux] using hpair
        | succ m' =>
          have hih0 := ih (m' + 1) (by omega) (by omega)
          have hA0_nn : 0 ≤ dpVorAux t (m' + 1) (by omega) / ((m' + 1 : ℕ) : ℝ) :=
            div_nonneg (dpVorAux_nonneg t ht (m' + 1) (by omega)) (by positivity)
          have hphi_nn : 0 ≤ phi2Ext (t ⟨m' + 1, by omega⟩) (t ⟨m' + 2, by omega⟩) / 2 :=
            div_nonneg (phi2Ext_pos (ht ⟨m' + 1, by omega⟩) (ht ⟨m' + 2, by omega⟩)).le (by norm_num)
          have ham := pow_mul_le_avg_pow hA0_nn hphi_nn (m' + 1) 2 (by omega)
          have hnum : ((m' + 1 : ℕ) : ℝ) * (dpVorAux t (m' + 1) (by omega) / ((m' + 1 : ℕ) : ℝ)) +
              (2 : ℕ) * (phi2Ext (t ⟨m' + 1, by omega⟩) (t ⟨m' + 2, by omega⟩) / 2) = A2 := by
            have hne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            rw [mul_div_cancel₀ _ hne]; simp only [Nat.cast_ofNat, A2]; ring
          rw [hnum] at ham
          have hprod_nn : 0 ≤ ∏ i : Fin (m' + 1), t ⟨i.1, by omega⟩ :=
            Finset.prod_nonneg fun i _ => (ht _).le
          have hpair_nn : 0 ≤ t ⟨m' + 1, by omega⟩ * t ⟨m' + 2, by omega⟩ :=
            mul_nonneg (ht _).le (ht _).le
          calc (∏ i : Fin (m' + 1), t ⟨i.1, by omega⟩) * (t ⟨m' + 1, by omega⟩ * t ⟨m' + 2, by omega⟩)
              ≤ ((27 / 16 : ℝ) ^ ((m' + 1) / 2) *
                  (dpVorAux t (m' + 1) (by omega) / ((m' + 1 : ℕ) : ℝ)) ^ (m' + 1)) *
                ((27 / 16 : ℝ) * (phi2Ext (t ⟨m' + 1, by omega⟩) (t ⟨m' + 2, by omega⟩) / 2) ^ 2) :=
                mul_le_mul hih0 hpair hpair_nn (by positivity)
            _ = (27 / 16 : ℝ) ^ ((m' + 1) / 2 + 1) *
                ((dpVorAux t (m' + 1) (by omega) / ((m' + 1 : ℕ) : ℝ)) ^ (m' + 1) *
                  (phi2Ext (t ⟨m' + 1, by omega⟩) (t ⟨m' + 2, by omega⟩) / 2) ^ 2) := by
                rw [pow_succ]; ring
            _ ≤ (27 / 16 : ℝ) ^ ((m' + 3) / 2) * (A2 / ((m' + 3 : ℕ) : ℝ)) ^ (m' + 3) := by
                rw [show (m' + 3) / 2 = (m' + 1) / 2 + 1 by omega]
                exact mul_le_mul_of_nonneg_left ham (pow_nonneg hc0 _)

/-- **Exact 2D-Voronoi Product Upper Bound (`prod_le_of_dpVor_le`):**
For EVERY positive sequence `t : Fin j → ℝ` (`1 ≤ j`) with `dpVor t ≤ F`:
`∏ i : Fin j, t i ≤ (27 / 16) ^ (j / 2) * (F / j) ^ j = (F / j) ^ j / etaVor2D j`.
Sharp (attained by alternating `(1, 3/4, 1, 3/4, ...)` for even `j`, and `1` for `j = 1`). -/
theorem prod_le_of_dpVor_le {j : ℕ} (hj : 1 ≤ j) (t : Fin j → ℝ) (ht : ∀ i, 0 < t i)
    {F : ℝ} (hdp : dpVor t ≤ F) :
    ∏ i : Fin j, t i ≤ (F / (j : ℝ)) ^ j / (etaVor2D j : ℝ) := by
  have h1 := prod_le_dpVorAux_pow t ht j le_rfl
  have hdp_nn : 0 ≤ dpVor t := dpVorAux_nonneg t ht j le_rfl
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmono : (dpVor t / (j : ℝ)) ^ j ≤ (F / (j : ℝ)) ^ j :=
    pow_le_pow_left₀ (div_nonneg hdp_nn hj_pos.le) (div_le_div_of_nonneg_right hdp hj_pos.le) j
  have h2 : (27 / 16 : ℝ) ^ (j / 2) * (dpVor t / (j : ℝ)) ^ j ≤
      (27 / 16 : ℝ) ^ (j / 2) * (F / (j : ℝ)) ^ j :=
    mul_le_mul_of_nonneg_left hmono (by positivity)
  have heta : (27 / 16 : ℝ) ^ (j / 2) * (F / (j : ℝ)) ^ j =
      (F / (j : ℝ)) ^ j / (etaVor2D j : ℝ) := by
    unfold etaVor2D
    push_cast
    have hne : ((16 : ℝ) / 27) ^ (j / 2) ≠ 0 := by positivity
    rw [eq_div_iff hne, mul_comm, ← mul_assoc, ← mul_pow]
    have h1 : ((16 : ℝ) / 27) * (27 / 16) = 1 := by norm_num
    rw [h1, one_pow, one_mul]
  exact (h1.trans h2).trans_eq heta

/-- **Sound `W`-Coupled `th2` Bound from `dpVor ≤ F_j` (`classWeightShareQuartic_le_d_sq_th2_W_of_dpVor`):**
Replaces `hsum_le : ∑ t_l ≤ F_j` in `QuarticColoopBridge.classWeightShareQuartic_le_d_sq_th2_W`
with the actual negated `checkCellRowVor2D` condition `hdp_le : dpVor (t|_j) ≤ F_j`, yielding
`classWeightShareQuartic u C ≤ (C.gcd v)^2 * th2QuarticW M j W_hi Fj (etaVor2D j)`! -/
theorem classWeightShareQuartic_le_d_sq_th2_W_of_dpVor {n j M : ℕ} (hM : 0 < M)
    (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hb_pos : ∀ l : Fin j,
      0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (C : Finset (Fin n)) (hC_ne : C.Nonempty)
    (hC_rk : matroidRank (Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))) C = 1)
    {W_hi Fj : ℚ}
    (hW_hi : totalWQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hdp_le : dpVor (fun l : Fin j =>
      wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩)) ≤ (Fj : ℝ)) :
    classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj (etaVor2D j) : ℝ) := by
  let u : Fin n → ℝ := fun s => (v s : ℝ) / (v k₀ : ℝ)
  have hu : ∀ s, 0 < u s ∧ u s ≤ 1 := fun s =>
    ⟨div_pos (Nat.cast_pos.mpr (hv s)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax s)⟩
  have hk₀ : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
  obtain ⟨hd_pos, J, hJ_card, _, hcb⟩ :=
    parallel_class_prod_le_of_rank_one_quartic hn hj1 hjn v hv k₀ hmax z hdet bStar horth hgs C hC_ne hC_rk
  have hqCap_pos : (0 : ℝ) < (qProdCapWQuartic M W_hi j : ℝ) := by
    exact_mod_cast qProdCapWQuartic_pos M W_hi j
  have hinv := inv_prod_qQuartic_subset_ge_of_totalW hM hu k₀ hk₀ hW_hi J hJ_card
  have hshare_nn : 0 ≤ classWeightShareQuartic u C / ((C.gcd v : ℕ) : ℝ) ^ 2 := by
    unfold classWeightShareQuartic
    have hW_pos : 0 < totalWQuartic u :=
      Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
    exact div_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hW_pos.le) (sq_nonneg _)
  have hprod_ge : ((qProdCapWQuartic M W_hi j : ℝ))⁻¹ *
      (classWeightShareQuartic u C / ((C.gcd v : ℕ) : ℝ) ^ 2) ≤
      ∏ l : Fin j, wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨l.1, by omega⟩) :=
    (mul_le_mul_of_nonneg_right hinv hshare_nn).trans hcb
  have hprod_le := prod_le_of_dpVor_le hj1
    (fun l : Fin j => wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨l.1, by omega⟩))
    hb_pos hdp_le
  have h1 := mul_le_mul_of_nonneg_left (hprod_ge.trans hprod_le) hqCap_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hqCap_pos.ne', one_mul] at h1
  have hd2_pos : (0 : ℝ) < ((C.gcd v : ℕ) : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hd_pos)
  have h2 := (div_le_iff₀ hd2_pos).mp h1
  unfold th2QuarticW
  push_cast
  calc classWeightShareQuartic u C
      ≤ (qProdCapWQuartic M W_hi j : ℝ) * (((Fj : ℝ) / (j : ℝ)) ^ j / (etaVor2D j : ℝ)) *
          ((C.gcd v : ℕ) : ℝ) ^ 2 := h2
    _ = ((C.gcd v : ℕ) : ℝ) ^ 2 *
          ((qProdCapWQuartic M W_hi j : ℝ) * ((Fj : ℝ) / (j : ℝ)) ^ j / (etaVor2D j : ℝ)) := by ring

/-- Parameterized Stage-2 `Dmax` Lagrange checker with arbitrary rational efficiency `etaSq`. -/
def checkStage2LagrangeDmaxRowEtaQ (n k r j M dMax : ℕ) (W_lo W_hi Fj etaSq B_tgt : ℚ)
    (row : Stage2LagrangeDmaxRow) : Bool :=
  let th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  let rho_hi : ℚ := (dMax : ℚ) ^ 2 * th2
  let xU : ℚ := row.lagBound * row.lamHi ^ n
  decide (0 ≤ th2 ∧ 0 < row.lagBound ∧ 0 < row.lamHi) &&
  checkStage2LagrangeSplitsQ n k r W_lo W_hi rho_hi row.isSharp row.lagBound row.splitCerts &&
  checkRatLogCert 1 xU B_tgt row.uCert

/-- Sound 2D-Voronoi Stage-2 `Dmax` Lagrange checker (`etaSq = etaVor2D j = (16/27)^(j/2)`). -/
def checkStage2LagrangeDmaxRowVor2DQ (n k r j M dMax : ℕ) (W_lo W_hi Fj B_tgt : ℚ)
    (row : Stage2LagrangeDmaxRow) : Bool :=
  checkStage2LagrangeDmaxRowEtaQ n k r j M dMax W_lo W_hi Fj (etaVor2D j) B_tgt row

/-- Parameterized Stage-2 PDD + Lagrange checker with arbitrary rational efficiency `etaSq`. -/
def checkStage2LagrangePddRowEtaQ (n k r j M N_Q : ℕ) (facs : List (ℕ × ℕ))
    (W_lo W_hi Fj etaSq B0 B_tgt : ℚ) (row : Stage2LagrangePddRow) : Bool :=
  let th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  let rho_hi : ℚ := ((row.Gp - 1 : ℕ) : ℚ) ^ 2 * th2
  let xU : ℚ := row.lagBound * row.lamHi ^ n
  let pddN : ℕ := row.Gp ^ (k - 1) * N_Q * pddBonusList facs k
  decide (2 ≤ k ∧ 2 ≤ row.Gp ∧ 0 < row.d_c ∧ 0 < pddN ∧ 0 ≤ th2 ∧
    0 < row.lagBound ∧ 0 < row.lamHi) &&
  decide (B0 + ((row.k_c * row.c_c : ℕ) : ℚ) / (row.d_c : ℚ) ≤ (row.m_c : ℚ)) &&
  decide (13591409143 ^ row.m_c * row.d_c ^ row.k_c <
    pddN * 5000000000 ^ row.m_c * (row.c_c + row.d_c) ^ row.k_c) &&
  checkStage2LagrangeSplitsQ n k r W_lo W_hi rho_hi row.isSharp row.lagBound row.splitCerts &&
  checkRatLogCert 1 xU B_tgt row.uCert

/-- Sound 2D-Voronoi Stage-2 PDD + Lagrange checker (`etaSq = etaVor2D j = (16/27)^(j/2)`). -/
def checkStage2LagrangePddRowVor2DQ (n k r j M N_Q : ℕ) (facs : List (ℕ × ℕ))
    (W_lo W_hi Fj B0 B_tgt : ℚ) (row : Stage2LagrangePddRow) : Bool :=
  checkStage2LagrangePddRowEtaQ n k r j M N_Q facs W_lo W_hi Fj (etaVor2D j) B0 B_tgt row

/-- Soundness of `checkStage2LagrangeDmaxRowEtaQ` for ANY `etaSq : ℚ`. -/
theorem stage2_lagrange_dmax_eta_closed {n k r m j M dMax : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_lo W_hi Fj etaSq B_tgt : ℚ} {D_cell : ℝ} {row : Stage2LagrangeDmaxRow}
    (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hd_le : C.gcd v ≤ dMax)
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangeDmaxRowEtaQ n k r j M dMax W_lo W_hi Fj etaSq B_tgt row = true) :
    False := by
  unfold checkStage2LagrangeDmaxRowEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hth_nnQ, hlag_pos, hlam_pos⟩, hsplits⟩, hcert⟩
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax i)⟩
  have hk₀ : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
  obtain ⟨ht_pos, J, hJ_card, hsp_le⟩ :=
    speedProd_sq_le_lagrange_mul_lam_pow hn hmr v hv k₀ z hdet bStar horth hgs h hh_li hh_v hh_z
      hdetH_le
  have hth_nn : (0 : ℝ) ≤ (th2QuarticW M j W_hi Fj etaSq : ℝ) := by exact_mod_cast hth_nnQ
  have hd_sq_le : ((C.gcd v : ℕ) : ℝ) ^ 2 ≤ (dMax : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd_le) 2
  have hρ_le : classWeightShareQuartic u C ≤ (((dMax : ℚ) ^ 2 * th2QuarticW M j W_hi Fj etaSq : ℚ) : ℝ) := by
    push_cast
    exact hshare.trans (mul_le_mul_of_nonneg_right hd_sq_le hth_nn)
  have hlag := stage2_lagrange_all_splits_le hu k₀ hk₀ hW_lo hW_hi C J hk_eq hJ_card hρ_le hsplits
  have hlam_nn : 0 ≤ D_cell / ∏ i : Fin m, wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1, by omega⟩) :=
    div_nonneg hD_nn ht_pos.le
  have hlam_pow : (D_cell / ∏ i : Fin m, wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1, by omega⟩)) ^ n ≤
      (row.lamHi : ℝ) ^ n := pow_le_pow_left₀ hlam_nn hlam_le n
  have hsp_sq_le : (speedProd v : ℝ) ^ 2 ≤ ((row.lagBound * row.lamHi ^ n : ℚ) : ℝ) := by
    push_cast
    exact hsp_le.trans (mul_le_mul hlag hlam_pow (pow_nonneg hlam_nn n) (by exact_mod_cast hlag_pos.le))
  have hlog_cert := half_mul_log_lt_of_checkRatLogCert hcert
  have hsp_pos : (0 : ℝ) < (speedProd v : ℝ) := Nat.cast_pos.mpr (speedProd_pos hv)
  have hlog_le : Real.log ((speedProd v : ℝ) ^ 2) ≤ Real.log ((row.lagBound * row.lamHi ^ n : ℚ) : ℝ) :=
    Real.log_le_log (sq_pos_of_pos hsp_pos) hsp_sq_le
  rw [Real.log_pow] at hlog_le
  push_cast at hlog_le hlog_cert
  linarith

/-- **One-Call 2D-Voronoi Stage-2 `Dmax` Closure (`stage2_lagrange_dmax_vor2d_closed_n`):**
Closes any rank-1 class `C` (`C.card = k`) directly from `dpVor (t|_j) ≤ F_j` (no `∑ t_l ≤ F_j`!). -/
theorem stage2_lagrange_dmax_vor2d_closed_n {n k r m j M : ℕ}
    (hM : 0 < M) (hn11 : 11 ≤ n) (hn20 : n ≤ 20)
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) (hmr : m + r = n - 1)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (he_lt : n - k < (subsetDmaxTable n).length)
    (hprev : ∀ m' < n, LonelyRunnerPosInt m' ((1 : ℝ) / (m' + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hb_pos : ∀ l : Fin j,
      0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (hC_rk : matroidRank (Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))) C = 1)
    {W_lo W_hi Fj B_tgt : ℚ} {D_cell : ℝ} {row : Stage2LagrangeDmaxRow}
    (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hdp_le : dpVor (fun l : Fin j =>
      wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩)) ≤ (Fj : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangeDmaxRowVor2DQ n k r j M ((subsetDmaxTable n).getD (n - k) 1)
      W_lo W_hi Fj B_tgt row = true) :
    False := by
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hd_le : C.gcd v ≤ (subsetDmaxTable n).getD (n - k) 1 :=
    gcd_le_subsetDmax_n hn11 hn20 hprev hv.1 hprim hv.2 (n - k) he_lt C (by omega) (C.gcd v)
      (fun i hi => Finset.gcd_dvd hi)
  have hshare := classWeightShareQuartic_le_d_sq_th2_W_of_dpVor hM (by omega) hj1 hjn v hv.1 k₀ hmax
    z hdet bStar hb_pos horth hgs C hC_ne hC_rk hW_hi hdp_le
  exact stage2_lagrange_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet bStar horth hgs
    h hh_li hh_v hh_z C hk_eq hD_nn hdetH_le hW_lo hW_hi hd_le hshare hlam_le hlog_lb hchk

/-- **One-Call 2D-Voronoi Stage-2 PDD + Lagrange Closure (`stage2_lagrange_pdd_vor2d_closed`):**
Universal (`∀ n ≥ 2`) closure of any rank-1 class `C` (`C.card = k`) from `dpVor (t|_j) ≤ F_j`! -/
theorem stage2_lagrange_pdd_vor2d_closed {n k r m j M D N_Q : ℕ}
    (hM : 0 < M) (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : ∏ q ∈ Q, q = N_Q)
    (facs : List (ℕ × ℕ)) (hfacs : checkDvdFacs D facs = true)
    (hdvd : D * (∏ q ∈ Q, q) ∣ speedProd v)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun i => (v i : ℝ)) (fun l i => (z l i : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hb_pos : ∀ l : Fin j,
      0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩))
    (horth : ∀ ⦃i₁ i₂ : Fin (n - 1)⦄, i₁ < i₂ →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i₁) (bStar i₂) = 0)
    (hgs : ∀ l : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z l s : ℝ)) - bStar l ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < l}))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    (hC_rk : matroidRank (Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))) C = 1)
    {W_lo W_hi Fj B0 B_tgt : ℚ} {D_cell : ℝ} {row : Stage2LagrangePddRow}
    (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hdp_le : dpVor (fun l : Fin j =>
      wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩)) ≤ (Fj : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangePddRowVor2DQ n k r j M N_Q facs W_lo W_hi Fj B0 B_tgt row = true) :
    False := by
  unfold checkStage2LagrangePddRowVor2DQ checkStage2LagrangePddRowEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hk2, hGp2, hdc_pos, hpddN_pos, hth_nn, hlag_pos, hlam_pos⟩, hB0_le⟩, hpow_lt⟩,
    hsplits⟩, hcert⟩
  by_cases hge : row.Gp ≤ C.gcd v
  · have hD1 : 1 ≤ D := (checkDvdFacs_sound hfacs).1
    have hd1 : 1 ≤ C.gcd v := by omega
    have hbonus_eq : pddBonusProd D C.card = pddBonusList facs k := by
      rw [hk_eq]; exact pddBonusProd_eq_of_facs hfacs k
    have hpdd_log := pdd_log_speedProd v hv D hD1 Q hQ hdvd (C.gcd v) hd1 C
      (fun i hi => Finset.gcd_dvd hi) (by omega)
    rw [hNQ, hbonus_eq, hk_eq] at hpdd_log
    have hlog_pddN : (B0 : ℝ) < Real.log ((row.Gp ^ (k - 1) * N_Q * pddBonusList facs k : ℕ) : ℝ) := by
      have h1 := log_rat_gt_of_cert_sub_lin row.m_c row.k_c row.c_c row.d_c
        (row.Gp ^ (k - 1) * N_Q * pddBonusList facs k) 1 B0 hdc_pos hpddN_pos one_pos
        hB0_le (by simpa using hpow_lt)
      simpa using h1
    have hGp_pos : (0 : ℝ) < (row.Gp : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNB_pos : (0 : ℕ) < N_Q * pddBonusList facs k := by
      rcases Nat.eq_zero_or_pos (N_Q * pddBonusList facs k) with h0 | hp
      · rw [mul_assoc, h0, mul_zero] at hpddN_pos; omega
      · exact hp
    have hNB_ne : ((N_Q * pddBonusList facs k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNB_pos.ne'
    have hGp_ne : ((row.Gp ^ (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))
    have hlog_split :
        Real.log ((row.Gp ^ (k - 1) * N_Q * pddBonusList facs k : ℕ) : ℝ) =
        Real.log ((N_Q * pddBonusList facs k : ℕ) : ℝ) + ((k : ℝ) - 1) * Real.log (row.Gp : ℝ) := by
      have heq : row.Gp ^ (k - 1) * N_Q * pddBonusList facs k =
          (N_Q * pddBonusList facs k) * row.Gp ^ (k - 1) := by ring
      rw [heq, Nat.cast_mul, Real.log_mul hNB_ne hGp_ne, Nat.cast_pow, Real.log_pow,
        Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    have hlog_mono : ((k : ℝ) - 1) * Real.log (row.Gp : ℝ) ≤
        ((k : ℝ) - 1) * Real.log ((C.gcd v : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hGp_pos (by exact_mod_cast hge))
        (by have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2; linarith)
    linarith
  · have hd_le : C.gcd v ≤ row.Gp - 1 := by omega
    have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
    have hshare := classWeightShareQuartic_le_d_sq_th2_W_of_dpVor hM hn hj1 hjn v hv k₀ hmax
      z hdet bStar hb_pos horth hgs C hC_ne hC_rk hW_hi hdp_le
    have hrow_chk : checkStage2LagrangeDmaxRowEtaQ n k r j M (row.Gp - 1) W_lo W_hi Fj (etaVor2D j) B_tgt
        ⟨row.lagBound, row.isSharp, row.splitCerts, row.lamHi, row.uCert⟩ = true := by
      unfold checkStage2LagrangeDmaxRowEtaQ
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hth_nn, hlag_pos, hlam_pos⟩, hsplits⟩, hcert⟩
    exact stage2_lagrange_dmax_eta_closed (by omega) hmr v hv k₀ hmax z hdet bStar horth hgs
      h hh_li hh_v hh_z C hk_eq hD_nn hdetH_le hW_lo hW_hi hd_le hshare hlam_le hlog_lb hrow_chk

end Voronoi2DProductBound

/-! ## §3  Unconditional Quartic Stage-0 Clearance (`C_pw = 27/20 = 135/100` & `Q_max = 2`) -/

section QuarticStageZero

/-- Exact quartic pairwise-shift constant `C_pw = 27 / 20 = 135 / 100` (true sup `≈ 1.341249`). -/
def quarticCpwQ : ℚ := 27 / 20

/-- Elementary 1-variable polynomial bound `7 - 20 t + 54 t^4 - 13 t^8 ≥ 0` on `t ∈ [0, 1]`. -/
private theorem quartic_cpw_poly_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ 7 - 20 * t + 54 * t ^ 4 - 13 * t ^ 8 := by
  by_cases hsplit : t ≤ 2 / 3
  · have ht4_le : t ^ 4 ≤ (2 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ ht0 hsplit 4
    have h13_le : 13 * t ^ 4 ≤ 3 := by nlinarith
    have ht4_nn : 0 ≤ t ^ 4 := by positivity
    have h8_le : 13 * t ^ 8 ≤ 3 * t ^ 4 := by
      have : t ^ 8 = t ^ 4 * t ^ 4 := by ring
      rw [this]; nlinarith
    have h51 : 0 ≤ 7 - 20 * t + 51 * t ^ 4 := by
      have hid : 7 - 20 * t + 51 * t ^ 4 =
          51 * (t - 6 / 13) ^ 2 * (t ^ 2 + 2 * (6 / 13) * t + 3 * (6 / 13) ^ 2) +
          (4 * 51 * (6 / 13 : ℝ) ^ 3 - 20) * t +
          (7 - 3 * 51 * (6 / 13 : ℝ) ^ 4) := by ring
      have hterm1 : 0 ≤ 51 * (t - 6 / 13) ^ 2 * (t ^ 2 + 2 * (6 / 13) * t + 3 * (6 / 13) ^ 2) := by
        positivity
      have hterm2 : 0 ≤ (4 * 51 * (6 / 13 : ℝ) ^ 3 - 20) * t := by
        have hc : (0 : ℝ) ≤ 4 * 51 * (6 / 13 : ℝ) ^ 3 - 20 := by norm_num
        exact mul_nonneg hc ht0
      have hterm3 : (0 : ℝ) ≤ 7 - 3 * 51 * (6 / 13 : ℝ) ^ 4 := by norm_num
      linarith
    linarith
  · push Not at hsplit
    have ht4_le1 : t ^ 4 ≤ 1 := pow_le_one₀ ht0 ht1
    have ht4_nn : 0 ≤ t ^ 4 := by positivity
    have h8_le : t ^ 8 ≤ t ^ 4 := by
      have : t ^ 8 = t ^ 4 * t ^ 4 := by ring
      rw [this]; nlinarith
    have hsub_nn : 0 ≤ t - 2 / 3 := by linarith
    have hfac : 0 ≤ 41 * (t ^ 3 + (2 / 3) * t ^ 2 + (4 / 9) * t + 8 / 27) - 20 := by
      have ht2 : (2 / 3 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
      have ht3 : (2 / 3 : ℝ) ^ 3 ≤ t ^ 3 := by nlinarith
      nlinarith
    have hid : 7 - 20 * t + 41 * t ^ 4 =
        (7 - 20 * (2 / 3) + 41 * (2 / 3 : ℝ) ^ 4) +
        (t - 2 / 3) * (41 * (t ^ 3 + (2 / 3) * t ^ 2 + (4 / 9) * t + 8 / 27) - 20) := by ring
    have hbase : (0 : ℝ) ≤ 7 - 20 * (2 / 3) + 41 * (2 / 3 : ℝ) ^ 4 := by norm_num
    have h41 : 0 ≤ 7 - 20 * t + 41 * t ^ 4 := by
      rw [hid]; exact add_nonneg hbase (mul_nonneg hsub_nn hfac)
    linarith

/-- **Quartic Pairwise-Shift Bound (`quartic_pairwise_shift_bound`):**
For all `u, y ∈ (0, 1]`, `q(u) * y^2 + q(y) * u^2 ≤ (27 / 20) * (u + y)^2`, where
`q = QuarticSharpCore.speedWeightQuartic`. -/
theorem quartic_pairwise_shift_bound {u y : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    speedWeightQuartic u * y ^ 2 + speedWeightQuartic y * u ^ 2 ≤
      (27 / 20 : ℝ) * (u + y) ^ 2 := by
  have haux : ∀ {a b : ℝ}, 0 < a → a ≤ 1 → 0 < b → b ≤ a →
      speedWeightQuartic a * b ^ 2 + speedWeightQuartic b * a ^ 2 ≤
        (27 / 20 : ℝ) * (a + b) ^ 2 := by
    intro a b ha0 ha1 hb0 hba
    set α : ℝ := qdrtPos a
    set β : ℝ := qdrtPos b
    have hα_pos : 0 < α := by
      dsimp only [α, qdrtPos]
      rw [max_eq_right ha0.le]
      exact Real.rpow_pos_of_pos ha0 _
    have hβ_pos : 0 < β := by
      dsimp only [β, qdrtPos]
      rw [max_eq_right hb0.le]
      exact Real.rpow_pos_of_pos hb0 _
    have hα4 : α ^ 4 = a := by
      dsimp only [α, qdrtPos]
      rw [max_eq_right ha0.le, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
      norm_num
    have hβ4 : β ^ 4 = b := by
      dsimp only [β, qdrtPos]
      rw [max_eq_right hb0.le, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
      norm_num
    have hα1 : α ≤ 1 := by
      dsimp only [α, qdrtPos]
      rw [max_eq_right ha0.le]
      exact Real.rpow_le_one ha0.le ha1 (by norm_num)
    have hβα : β ≤ α := by
      dsimp only [α, β, qdrtPos]
      rw [max_eq_right ha0.le, max_eq_right hb0.le]
      exact Real.rpow_le_rpow hb0.le hba (by norm_num)
    set t : ℝ := β / α
    have ht0 : 0 ≤ t := div_nonneg hβ_pos.le hα_pos.le
    have ht1 : t ≤ 1 := (div_le_one hα_pos).mpr hβα
    have hβ_eq : β = t * α := (div_mul_cancel₀ β hα_pos.ne').symm
    have hpoly := quartic_cpw_poly_nonneg ht0 ht1
    have hred : (1 + α) * t ^ 8 + (1 + t * α) ≤ (27 / 20 : ℝ) * (1 + t ^ 4) ^ 2 := by
      have h1 : (1 + α) * t ^ 8 + (1 + t * α) ≤ 2 * t ^ 8 + (1 + t) := by
        have ht8_nn : 0 ≤ t ^ 8 := by positivity
        nlinarith
      linarith
    have hα8_pos : 0 < α ^ 8 := pow_pos hα_pos 8
    have hmul := mul_le_mul_of_nonneg_right hred hα8_pos.le
    unfold speedWeightQuartic
    change (1 + α) * b ^ 2 + (1 + β) * a ^ 2 ≤ (27 / 20 : ℝ) * (a + b) ^ 2
    rw [← hα4, ← hβ4, hβ_eq]
    calc (1 + α) * ((t * α) ^ 4) ^ 2 + (1 + t * α) * (α ^ 4) ^ 2
        = ((1 + α) * t ^ 8 + (1 + t * α)) * α ^ 8 := by ring
      _ ≤ (27 / 20 : ℝ) * (1 + t ^ 4) ^ 2 * α ^ 8 := hmul
      _ = (27 / 20 : ℝ) * (α ^ 4 + (t * α) ^ 4) ^ 2 := by ring
  rcases le_total y u with hyu | huy
  · exact haux hu0 hu1 hy0 hyu
  · rw [add_comm (speedWeightQuartic u * y ^ 2), add_comm u y]
    exact haux hy0 hy1 hu0 huy

/-- **Quartic Weighted-Norm Shift Bound (`exists_shift_abs_le_of_quartic_normSq`):**
For any positive speeds `v : Fin n → ℕ` with max `v k₀` and any `e : Fin n → ℝ`, there exists
`c : ℝ` such that `|e k + c * v k| ≤ √((27 / 20) * wNormSq (speedWeightQuartic ∘ u) e)` for all `k`. -/
theorem exists_shift_abs_le_of_quartic_normSq {n : ℕ} (hn : 0 < n)
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (e : Fin n → ℝ) :
    ∃ c : ℝ, ∀ k : Fin n,
      |e k + c * (v k : ℝ)| ≤
        Real.sqrt ((27 / 20 : ℝ) *
          wNormSq (fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) e) := by
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) hM_pos,
     (div_le_one hM_pos).mpr (by dsimp [M]; exact_mod_cast hmax i)⟩
  let q' : Fin n → ℝ := fun i => speedWeightQuartic (u i) / (27 / 20 : ℝ)
  have hq'_pos : ∀ i, 0 < q' i := fun i =>
    div_pos (speedWeightQuartic_pos (u i)) (by norm_num)
  have hpw : ∀ i j : Fin n, i ≠ j →
      q' i * (v j : ℝ) ^ 2 + q' j * (v i : ℝ) ^ 2 ≤ ((v i : ℝ) + (v j : ℝ)) ^ 2 := by
    intro i j _
    have hbd := quartic_pairwise_shift_bound (hu i).1 (hu i).2 (hu j).1 (hu j).2
    have hv_eq : ∀ s : Fin n, (v s : ℝ) = M * u s := fun s =>
      (mul_div_cancel₀ (v s : ℝ) hM_pos.ne').symm
    rw [hv_eq i, hv_eq j]
    dsimp only [q']
    have hM2_nn : 0 ≤ M ^ 2 := sq_nonneg M
    have hscale : (speedWeightQuartic (u i) * (u j) ^ 2 + speedWeightQuartic (u j) * (u i) ^ 2) /
        (27 / 20 : ℝ) ≤ (u i + u j) ^ 2 :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 27 / 20)).mpr (by linarith)
    calc speedWeightQuartic (u i) / (27 / 20 : ℝ) * (M * u j) ^ 2 +
          speedWeightQuartic (u j) / (27 / 20 : ℝ) * (M * u i) ^ 2
        = ((speedWeightQuartic (u i) * (u j) ^ 2 + speedWeightQuartic (u j) * (u i) ^ 2) /
            (27 / 20 : ℝ)) * M ^ 2 := by ring
      _ ≤ (u i + u j) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right hscale hM2_nn
      _ = (M * u i + M * u j) ^ 2 := by ring
  obtain ⟨c, hc⟩ := exists_shift_abs_le_of_weighted_normSq hn
    (v := fun i => (v i : ℝ)) (q := q') (e := e)
    (fun i => Nat.cast_pos.mpr (hv i)) hq'_pos hpw
  refine ⟨c, fun k => ?_⟩
  have hsum_eq : ∑ i : Fin n, (e i) ^ 2 / q' i =
      (27 / 20 : ℝ) * wNormSq (fun i => speedWeightQuartic (u i)) e := by
    unfold wNormSq wInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [q']
    have hqi : speedWeightQuartic (u i) ≠ 0 := (speedWeightQuartic_pos (u i)).ne'
    field_simp [hqi]
  simpa [hsum_eq, u, M] using hc k

/-- **Universal Quartic Equal-Margin Clearance under `C_pw = 27 / 20` (`margin_sq_div_Cpw_lt_dpVor_quartic`):**
Given ANY equal-margin point `θ ∈ V_j` with `γ ≤ dist1 (θ k)` for all `k` (`1 / (n + 1) ≤ γ`),
2D-Block Voronoi rounding + `C_pw = 27 / 20` yields:
`(20 / 27) * (4 * (γ - 1 / (n + 1)) ^ 2) < dpVor (bStar|_j)`. -/
theorem margin_sq_div_Cpw_lt_dpVor_quartic {n j : ℕ} (hn : 2 ≤ n) (_hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hb_pos : ∀ i : Fin j,
      0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (horth : ∀ ⦃i k : Fin j⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨i.1, by omega⟩) (bStar ⟨k.1, by omega⟩) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z ⟨k.1, by omega⟩ s : ℝ)) - bStar ⟨k.1, by omega⟩ ∈
        Submodule.span ℝ ((fun i : Fin j =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z ⟨i.1, by omega⟩ s : ℝ))) '' {i : Fin j | i < k}))
    (hgauss : ∀ (i : Fin j) (hi : i.1 + 1 < j),
      ∃ (rZ : ℤ) (μ : ℝ),
        wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
          (rZ : ℝ) • wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
          (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
        Submodule.span ℝ ((fun l : Fin j =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin j | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
          wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) +
            μ ^ 2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    {γ : ℝ} (hγ : 1 / ((n : ℝ) + 1) ≤ γ)
    {θ : Fin n → ℝ}
    (hθ_mem : θ ∈ Submodule.span ℝ
      (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ))))
    (hθ_dist : ∀ k : Fin n, γ ≤ dist1 (θ k)) :
    (20 / 27 : ℝ) * (4 * (γ - 1 / ((n : ℝ) + 1)) ^ 2) <
      dpVor (fun i : Fin j =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) := by
  let q : Fin n → ℝ := fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))
  have hq_pos : ∀ s, 0 < q s := fun s => speedWeightQuartic_pos _
  let vR : Fin n → ℝ := fun s => (v s : ℝ)
  let V : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
    (insert vR (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ)))
  obtain ⟨z_sum, _, hround⟩ := nearest_plane_voronoi2d_weighted q hq_pos vR
    (fun i : Fin j => z ⟨i.1, by omega⟩) V
    (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    le_rfl (fun i : Fin j => bStar ⟨i.1, by omega⟩) hb_pos horth hgs hgauss hθ_mem
  let θ' : Fin n → ℝ := θ - fun s => (z_sum s : ℝ)
  let e : Fin n → ℝ := wProjOff q vR θ'
  let α : ℝ := wInner q θ' vR / wNormSq q vR
  obtain ⟨c, hc⟩ := exists_shift_abs_le_of_quartic_normSq (by omega) hv.1 k₀ hmax e
  let τ : ℝ := α - c
  have hnotLR : ∃ k : Fin n, dist1 (τ * (v k : ℝ)) < 1 / ((n : ℝ) + 1) := by
    by_contra hall
    push Not at hall
    exact hv.2 (hasLR_of_exists_dist1 ⟨τ, hall⟩)
  obtain ⟨k, hk_lt⟩ := hnotLR
  have hθ_decomp : θ k = (z_sum k : ℝ) + (τ * (v k : ℝ) + (e k + c * (v k : ℝ))) := by
    dsimp only [e, wProjOff, θ', α, τ, vR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdist_k : γ ≤ dist1 (τ * (v k : ℝ) + (e k + c * (v k : ℝ))) := by
    have h1 := hθ_dist k
    rw [hθ_decomp, add_comm (z_sum k : ℝ), dist1_add_int] at h1
    exact h1
  have htri : dist1 (τ * (v k : ℝ) + (e k + c * (v k : ℝ))) ≤
      dist1 (τ * (v k : ℝ)) + |e k + c * (v k : ℝ)| := by
    rw [dist1_eq_distToInt, dist1_eq_distToInt]
    exact (distToInt_add_le _ _).trans (add_le_add le_rfl (distToInt_le_abs _))
  have hgap_lt : γ - 1 / ((n : ℝ) + 1) < |e k + c * (v k : ℝ)| := by linarith
  have hgap_nn : 0 ≤ γ - 1 / ((n : ℝ) + 1) := sub_nonneg.mpr hγ
  have hsq_lt : (γ - 1 / ((n : ℝ) + 1)) ^ 2 < (e k + c * (v k : ℝ)) ^ 2 := by
    have h1 := sq_lt_sq' (by linarith [abs_nonneg (e k + c * (v k : ℝ))]) hgap_lt
    rwa [sq_abs] at h1
  have hw_nn : 0 ≤ (27 / 20 : ℝ) * wNormSq q e := by
    refine mul_nonneg (by norm_num) ?_
    unfold wNormSq wInner
    exact Finset.sum_nonneg fun s _ => div_nonneg (mul_self_nonneg _) (hq_pos s).le
  have hle_shift : (e k + c * (v k : ℝ)) ^ 2 ≤ (27 / 20 : ℝ) * wNormSq q e := by
    have h1 := hc k
    have hsqrt_nn : 0 ≤ Real.sqrt ((27 / 20 : ℝ) * wNormSq q e) := Real.sqrt_nonneg _
    have habs_nn : 0 ≤ |e k + c * (v k : ℝ)| := abs_nonneg _
    have h2 := sq_le_sq' (by linarith) h1
    rw [sq_abs, Real.sq_sqrt hw_nn] at h2
    exact h2
  have hstrict : (γ - 1 / ((n : ℝ) + 1)) ^ 2 < (27 / 20 : ℝ) * ((1 / 4 : ℝ) *
      dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩))) := by
    have h1 : (27 / 20 : ℝ) * wNormSq q e ≤ (27 / 20 : ℝ) * ((1 / 4 : ℝ) *
        dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩))) :=
      mul_le_mul_of_nonneg_left hround (by norm_num)
    linarith
  linarith

/-- **Unconditional Quartic Stage-0 Clearance at `C_pw = 27 / 20 = 135 / 100`
(`flagFdelta_zero_div_Cpw_lt_dpVor_quartic`):**
Assuming ONLY `hprev : ∀ m < n, LonelyRunnerPosInt m (1 / (m + 1))`, every unimodular HKZ-3 +
2D-Gauss flag satisfies `(20 / 27) * flagFdelta n j 0 < dpVor (bStar|_j)` for all `1 ≤ j ≤ n - 1`! -/
theorem flagFdelta_zero_div_Cpw_lt_dpVor_quartic {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hb_pos : ∀ i : Fin j,
      0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (horth : ∀ ⦃i k : Fin j⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨i.1, by omega⟩) (bStar ⟨k.1, by omega⟩) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z ⟨k.1, by omega⟩ s : ℝ)) - bStar ⟨k.1, by omega⟩ ∈
        Submodule.span ℝ ((fun i : Fin j =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z ⟨i.1, by omega⟩ s : ℝ))) '' {i : Fin j | i < k}))
    (hgauss : ∀ (i : Fin j) (hi : i.1 + 1 < j),
      ∃ (rZ : ℤ) (μ : ℝ),
        wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
          (rZ : ℝ) • wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
          (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
        Submodule.span ℝ ((fun l : Fin j =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin j | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
          wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) +
            μ ^ 2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) :
    (20 / 27 : ℝ) * ((Staged.flagFdelta n j 0 : ℚ) : ℝ) <
      dpVor (fun i : Fin j =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) := by
  let B : Fin (j + 1) → Fin n → ℚ := fun r s =>
    if hr : r.1 = 0 then (v s : ℚ) else (z ⟨r.1 - 1, by omega⟩ s : ℚ)
  let VQ : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range B)
  have hB_li : LinearIndependent ℚ B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let u : Fin n → ℝ := fun r => if hr : r.1 < j + 1 then (c ⟨r.1, hr⟩ : ℝ) else 0
    have hu_vec : u ᵥ* borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) = 0 := by
      ext s
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hcast : ((∑ r : Fin (j + 1), c r * B r s : ℚ) : ℝ) = 0 := by
        have hs := congrFun hc s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
        rw [hs, Rat.cast_zero]
      simp only [Rat.cast_sum, Rat.cast_mul] at hcast
      rw [← hcast, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => r.1 < j + 1)]
      have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.1 < j + 1),
          u r * borderedBasis (fun s => (v s : ℝ)) (fun i s => (z i s : ℝ)) r s = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hnot : ¬ r.1 < j + 1 := (Finset.mem_filter.mp hr).2
          simp only [u, hnot, ↓reduceDIte, zero_mul]
      rw [htail, add_zero]
      refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩)
        (fun r hr => by
          have hlt : r.1 < j + 1 := (Finset.mem_filter.mp hr).2
          by_cases hr0 : r.1 = 0
          · simp only [u, borderedBasis, Matrix.of_apply, B, hr0, Nat.succ_pos, ↓reduceDIte, Rat.cast_natCast]
          · simp only [u, hlt, borderedBasis, Matrix.of_apply, B, hr0, ↓reduceDIte, Rat.cast_intCast])
    have hu0 : u = 0 := by
      by_contra hne
      have hdet0 := Matrix.exists_vecMul_eq_zero_iff.mp ⟨u, hne, hu_vec⟩
      rw [hdet0, abs_zero] at hdet; norm_num at hdet
    intro r
    have hr := congrFun hu0 ⟨r.1, by omega⟩
    simp only [u, r.2, ↓reduceDIte, Pi.zero_apply] at hr
    exact_mod_cast hr
  have hVQ_dim : Module.finrank ℚ VQ = j + 1 := by
    rw [finrank_span_eq_card hB_li, Fintype.card_fin]
  have hnovan : ∀ s : Fin n, ∃ y ∈ VQ, y s ≠ 0 := by
    intro s
    refine ⟨B ⟨0, Nat.succ_pos j⟩, Submodule.subset_span ⟨⟨0, Nat.succ_pos j⟩, rfl⟩, ?_⟩
    simp only [B, ↓reduceDIte]
    exact Nat.cast_ne_zero.mpr (hv.1 s).ne'
  obtain ⟨k_sep, c_sep, y_sep, hy_mem, hdist⟩ :=
    exists_separated_on_rational_subspace (q := j + 1) (n := n) (by omega) (by omega)
      (fun m hm => hprev m (by omega)) VQ hVQ_dim hnovan
  let θ : Fin n → ℝ := fun s => ∑ r : Fin k_sep, c_sep r * (y_sep r s : ℝ)
  have hθ_mem : θ ∈ Submodule.span ℝ (insert (fun s => (v s : ℝ))
      (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ))) := by
    have hmem_one : ∀ r : Fin k_sep, (fun s => (y_sep r s : ℝ)) ∈
        Submodule.span ℝ (insert (fun s => (v s : ℝ))
          (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ))) := by
      intro r
      have hmr := hy_mem r
      rw [Submodule.mem_span_range_iff_exists_fun] at hmr
      obtain ⟨w, hw⟩ := hmr
      have hcast_eq : (fun s => (y_sep r s : ℝ)) =
          ∑ l : Fin (j + 1), (w l : ℝ) • (fun s => (B l s : ℝ)) := by
        ext s
        have hs := congrFun hw s
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
        rw [← hs]; push_cast; rfl
      rw [hcast_eq]
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
      by_cases hl0 : l.1 = 0
      · have hBeq : (fun s => (B l s : ℝ)) = fun s => (v s : ℝ) := by
          ext s; simp only [B, hl0, ↓reduceDIte, Rat.cast_natCast]
        rw [hBeq]; exact Submodule.subset_span (Set.mem_insert _ _)
      · have hBeq : (fun s => (B l s : ℝ)) = fun s => (z ⟨l.1 - 1, by omega⟩ s : ℝ) := by
          ext s; simp only [B, hl0, ↓reduceDIte, Rat.cast_intCast]
        rw [hBeq]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨⟨l.1 - 1, by omega⟩, rfl⟩)
    have hθ_eq : θ = ∑ r : Fin k_sep, c_sep r • (fun s => (y_sep r s : ℝ)) := by
      ext s; simp [θ, Finset.sum_apply]
    rw [hθ_eq]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hmem_one r)
  have hγ_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) - (j : ℝ) + 1) := by
    have hpos : (0 : ℝ) < (n : ℝ) - (j : ℝ) + 1 := by
      have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : j ≤ n)
      linarith
    exact one_div_le_one_div_of_le hpos (by have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith)
  have hθ_dist : ∀ s : Fin n, 1 / ((n : ℝ) - (j : ℝ) + 1) ≤ dist1 (θ s) := fun s => by
    have h1 := hdist s
    have hden : ((n + 2 - (j + 1) : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) + 1 := by
      have hsub : n + 2 - (j + 1) = n + 1 - j := by omega
      rw [hsub, Nat.cast_sub (by omega : j ≤ n + 1)]
      push_cast; ring
    rw [hden] at h1
    rw [← distToInt_eq_dist1]
    simpa [θ] using h1
  have hF_eq : ((Staged.flagFdelta n j 0 : ℚ) : ℝ) =
      4 * (1 / ((n : ℝ) - (j : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
    unfold Staged.flagFdelta Staged.Rq Staged.deltaq Staged.den Staged.gq
    push_cast
    ring
  rw [hF_eq]
  exact margin_sq_div_Cpw_lt_dpVor_quartic hn hj1 hjn hv k₀ hmax z bStar hb_pos horth hgs hgauss
    hγ_le hθ_mem hθ_dist

/-- **Unconditional Quartic Stage-0 Clearance at `1 / 2 = 1 / Q_max`
(`flagFdelta_zero_div_two_lt_dpVor_quartic`):**
Immediate corollary of `flagFdelta_zero_div_Cpw_lt_dpVor_quartic` since `1 / 2 ≤ 20 / 27`. -/
theorem flagFdelta_zero_div_two_lt_dpVor_quartic {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hb_pos : ∀ i : Fin j,
      0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (horth : ∀ ⦃i k : Fin j⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨i.1, by omega⟩) (bStar ⟨k.1, by omega⟩) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z ⟨k.1, by omega⟩ s : ℝ)) - bStar ⟨k.1, by omega⟩ ∈
        Submodule.span ℝ ((fun i : Fin j =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z ⟨i.1, by omega⟩ s : ℝ))) '' {i : Fin j | i < k}))
    (hgauss : ∀ (i : Fin j) (hi : i.1 + 1 < j),
      ∃ (rZ : ℤ) (μ : ℝ),
        wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
          (rZ : ℝ) • wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
          (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
        Submodule.span ℝ ((fun l : Fin j =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin j | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
          wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) +
            μ ^ 2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) :
    (1 / 2 : ℝ) * ((Staged.flagFdelta n j 0 : ℚ) : ℝ) <
      dpVor (fun i : Fin j =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) := by
  have h1 := flagFdelta_zero_div_Cpw_lt_dpVor_quartic hn hj1 hjn hprev hv k₀ hmax z hdet bStar
    hb_pos horth hgs hgauss
  have hF_nn : (0 : ℝ) ≤ ((Staged.flagFdelta n j 0 : ℚ) : ℝ) := by
    unfold Staged.flagFdelta; push_cast; positivity
  linarith

end QuarticStageZero

/-! ## §4  Sound Unshifted & Support-Capped `R++` Coloop Closure (NEVER Dropping `s = 0`!) -/

section SoundRppColoop

/-- **Support-Capped `R++` Coloop Level Checker (`checkRppColoopQuarticLevelBoundedQ`):**
- **ALWAYS** checks `s = 0` (`checkRppS0QuarticQ`) — NEVER drops `s = 0`!
- Checks `1 ≤ s ≤ min (j - 1) sMax` via `checkColoopLambdaRowQ`!
  - Setting `sMax ≥ j - 1` (e.g., `sMax = n`) is identical to `checkRppColoopQuarticLevelQ`.
  - Setting `sMax = n - a` is 100% sound whenever `(coloopSet V_j).card ≤ n - a`. -/
def checkRppColoopQuarticLevelBoundedQ (n j sMax M_H M : ℕ) (r W_lo W_hi : ℚ)
    (cert : ColoopQuarticLevelCert) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let sCap := min (j - 1) sMax
  decide (0 ≤ r ∧ 2 * r ^ 2 ≤ (1 / 2 - g) ^ 2 ∧ sCap ≤ cert.coloopRows.length) &&
  checkRppS0QuarticQ n j M_H M g r W_lo W_hi &&
  (List.range sCap).all fun idx =>
    let s := idx + 1
    let row := cert.coloopRows.getD idx ([], [])
    checkColoopLambdaRowQ (quarticMetricUpperQ M) n j s 2 M_H g r W_lo W_hi row.1 row.2

/-- **Sound Coloop Upper Bound from Dual Relation Support (`coloopSet_card_le_of_dual_supp`):**
If `b : Fin r → Fin n → ℤ` is orthogonal to `V` and `span_ℝ(b) = span_ℝ(h_raw)` where
`suppSub (span_ℚ(h_raw))` has cardinality `a`, then `coloopSet V` is disjoint from
`suppSub (span_ℚ(h_raw))`, hence `(coloopSet V).card ≤ n - a`! -/
theorem coloopSet_card_le_of_dual_supp {n r a : ℕ}
    (V : Submodule ℝ (Fin n → ℝ))
    (b h_raw : Fin r → Fin n → ℤ)
    (hb_orth_V : ∀ (c : Fin r), ∀ w ∈ V, ∑ k : Fin n, (b c k : ℝ) * w k = 0)
    (hspan_eq : Submodule.span ℝ (Set.range fun c => vecR (b c)) =
      Submodule.span ℝ (Set.range fun c => vecR (h_raw c)))
    (hsupp : (suppSub (Submodule.span ℚ (Set.range fun c => vecQ (h_raw c)))).card = a) :
    (coloopSet V).card ≤ n - a := by
  have hdisj : Disjoint (coloopSet V)
      (suppSub (Submodule.span ℚ (Set.range fun c => vecQ (h_raw c)))) := by
    rw [Finset.disjoint_left]
    intro k hk_col hk_supp
    have hsingle : Pi.single k (1 : ℝ) ∈ V := mem_coloopSet.mp hk_col
    have hb_k0 : ∀ c : Fin r, (b c k : ℝ) = 0 := fun c => by
      have h0 := hb_orth_V c (Pi.single k (1 : ℝ)) hsingle
      have heval : ∑ i : Fin n, (b c i : ℝ) * (Pi.single (M := fun _ => ℝ) k (1 : ℝ)) i = (b c k : ℝ) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [Pi.single_eq_of_ne hik]
        · intro hk_not; exact (hk_not (Finset.mem_univ k)).elim
      rwa [heval] at h0
    have hmem_k0 : ∀ u ∈ Submodule.span ℝ (Set.range fun c => vecR (b c)), u k = 0 := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨c, rfl⟩; exact hb_k0 c
      · rfl
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro s x _ hx; simp [hx]
    have hsupp_ex : ∃ w ∈ Submodule.span ℚ (Set.range fun c => vecQ (h_raw c)), w k ≠ 0 := by
      unfold suppSub at hk_supp
      simpa using hk_supp
    obtain ⟨w, hw_mem, hwk⟩ := hsupp_ex
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
    obtain ⟨coeff, hcoeff⟩ := hw_mem
    let wR : Fin n → ℝ := fun i => (w i : ℝ)
    have hwR_mem : wR ∈ Submodule.span ℝ (Set.range fun c => vecR (h_raw c)) := by
      have hcast : wR = ∑ c : Fin r, (coeff c : ℝ) • vecR (h_raw c) := by
        ext i
        have hi := congrFun hcoeff i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecQ, vecR] at hi ⊢
        dsimp only [wR]
        rw [← hi]; push_cast; rfl
      rw [hcast]
      exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
    rw [← hspan_eq] at hwR_mem
    have h0 := hmem_k0 wR hwR_mem
    have hne : wR k ≠ 0 := Rat.cast_ne_zero.mpr hwk
    exact hne h0
  have hcard_add : (coloopSet V).card +
      (suppSub (Submodule.span ℚ (Set.range fun c => vecQ (h_raw c)))).card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  omega

/-- **Sound Support-Capped `R++` Closure under `Mix(.50, 1/4)` (`rpp_closure_of_checkRppColoopQuarticLevelBoundedQ`):**
Given `(coloopSet V).card ≤ sMax` and `checkRppColoopQuarticLevelBoundedQ n j sMax M_H M r W_lo W_hi cert = true`
(which ALWAYS checks `s = 0` plus `1 ≤ s ≤ min (j - 1) sMax`), proves that every `V` of dimension
`j + 1` with rounding radius `R ≤ r` either closes or yields a rank-1 parallel class `C` violating
the `Q_max = 2` margin bound! -/
theorem rpp_closure_of_checkRppColoopQuarticLevelBoundedQ {n j sMax M_H M : ℕ} (hM : 0 < M)
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ
      (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hS_le : (coloopSet V).card < j → (coloopSet V).card ≤ sMax)
    {r W_lo W_hi : ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ (r : ℝ))
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
        (wProjOff (fun k => speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)))
          (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2)
    {cert : ColoopQuarticLevelCert}
    (hchk : checkRppColoopQuarticLevelBoundedQ n j sMax M_H M r W_lo W_hi cert = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧
      2 ≤ C.card ∧ C.card ≤ n - j ∧
      matroidRank V C = 1 ∧
      ¬ (Real.sqrt 2 * (r : ℝ) ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
  unfold checkRppColoopQuarticLevelBoundedQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨hr0, hQ2, _⟩, hs0_chk⟩, hrows_chk⟩
  have hn1 : 1 ≤ n := by omega
  have hQ_col : Real.sqrt 2 * (r : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
    have hsq : (Real.sqrt 2 * (r : ℝ)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hcast : (2 : ℝ) * (r : ℝ) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
        have h := Rat.cast_le (K := ℝ).mpr hQ2
        push_cast at h; exact h
      exact hcast
    have hlhs_nn : 0 ≤ Real.sqrt 2 * (r : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr0)
    have hrhs_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    nlinarith [sq_nonneg (Real.sqrt 2 * (r : ℝ) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  set M_v : ℝ := (v k₀ : ℝ)
  have hMv_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun k => (v k : ℝ) / M_v
  have hu : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 k)) hMv_pos,
     (div_le_one hMv_pos).mpr (by dsimp [M_v]; exact_mod_cast hmax k)⟩
  have hk₀ : u k₀ = 1 := div_self hMv_pos.ne'
  let q : Fin n → ℝ := fun k => speedWeightQuartic (u k)
  have hq : ∀ k, 0 < q k := fun k => speedWeightQuartic_pos (u k)
  have hq_le : ∀ k, q k ≤ (2 : ℝ) := fun k => speedWeightQuartic_le_qMax (hu k).2
  have hu_eq : u = (M_v⁻¹) • (fun k => (v k : ℝ)) := by
    ext k; simp [u, div_eq_inv_mul]
  have huV : u ∈ V := by rw [hu_eq]; exact V.smul_mem _ hvV
  have hv_eq : (fun k => (v k : ℝ)) = M_v • u := by
    ext k; simp [u, mul_div_cancel₀ _ hMv_pos.ne']
  have hlev_scale : ∀ (F : Finset (Fin n)) (lam : ℝ) (k : Fin n),
      shiftedLeverage q hq V (fun i => (v i : ℝ)) F lam k =
        shiftedLeverage q hq V u F lam k := fun F lam k => by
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
      have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
      simpa [hg_cast, q, u, M_v] using
        checkRppS0QuarticQ_sound hM hv.1 k₀ hmax V hvV hV_dim hS_emp hW_lo hW_hi hs0_chk G hG2
  · have hS1 : 1 ≤ (coloopSet V).card :=
      Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS_emp)
    have hS_le' : (coloopSet V).card ≤ sMax := hS_le hS_lt
    have hidx : (coloopSet V).card - 1 < min (j - 1) sMax := by omega
    have hrow_chk := hrows_chk ((coloopSet V).card - 1) hidx
    have hs_eq : (coloopSet V).card - 1 + 1 = (coloopSet V).card := Nat.sub_add_cancel hS1
    rw [hs_eq] at hrow_chk
    have hrow := coloopLambda_quartic_sound hM hu hk₀ V huV hV_dim rfl hW_lo hW_hi hrow_chk
    rcases hrow.2 with ⟨lam, hlam_mem, hS0, hS_bud, hRpp⟩
    have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
    refine ⟨lam, hlam_mem, hS0, ?_, ?_⟩
    · intro i hi
      rw [hlev_scale]
      simpa [hg_cast, q, u, M_v] using hS_bud i hi
    · intro G hG_sub hG2
      simpa [hg_cast, hlev_scale, q, u, M_v] using hRpp G hG_sub hG2

end SoundRppColoop

/-! ## §5  `HasCapSound` + Explicit `R > r_hi` Overflow Basis Extraction -/

section CapOverflowExtraction

/-- **Universal Dual-Basis Partition from `HasCapSound n cap` with Explicit `R > r_hi` Overflow:**
Works directly with `QuarticColoopBridge.HasCapSound n cap` (including `SpecConeSound.hadamardCap11_sound`,
`SpecConeSound.scCapCone{12..16}Full_sound`, and `SpecConeSound.scCapConeV3_{15..20}Full_sound`)!
Given `cap 0 0 = 0`, `1 ≤ r_hi ≤ n - 2`, `hcap : HasCapSound n cap`, and a counterexample `v`:
- Either `1 ≤ R ≤ r_hi` with `R + 1 ≤ a ≤ n`, `cap R a ≠ 0`, `b : Fin R → Fin n → ℤ` satisfying
  `det(b bᵀ) ≤ cap R a` AND `span_ℝ(b) = span_ℝ(h_raw)` (yielding `(coloopSet V_j).card ≤ n - a`),
- Or `R > r_hi` (**explicit overflow branch**), producing `h_over : Fin r_hi → Fin n → ℤ`
  orthogonal to `v` with sharp odd-weight Hadamard bound `det(h_over h_overᵀ) ≤ (maxOddLe n)^r_hi`! -/
theorem exists_dual_basis_of_hasCapSound_or_overflow {n r_hi : ℕ} (hn : 3 ≤ n)
    (_hr_hi1 : 1 ≤ r_hi) (_hr_hi_le : r_hi ≤ n - 2)
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap) (hcap0 : cap 0 0 = 0)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) :
    (∃ (r a : ℕ) (b h_raw : Fin r → Fin n → ℤ),
      1 ≤ r ∧ r ≤ r_hi ∧ r + 1 ≤ a ∧ a ≤ n ∧ cap r a ≠ 0 ∧
      LinearIndependent ℝ (fun k => vecR (b k)) ∧
      (∀ k : Fin r, ∑ s : Fin n, b k s * (v s : ℤ) = 0) ∧
      Submodule.span ℝ (Set.range fun k => vecR (b k)) =
        Submodule.span ℝ (Set.range fun k => vecR (h_raw k)) ∧
      (suppSub (Submodule.span ℚ (Set.range fun k => vecQ (h_raw k)))).card = a ∧
      ((Matrix.of fun k s => (b k s : ℝ)) *
        (Matrix.of fun k s => (b k s : ℝ))ᵀ).det ≤ (cap r a : ℝ)) ∨
    (∃ (h_over : Fin r_hi → Fin n → ℤ),
      LinearIndependent ℝ (fun k => vecR (h_over k)) ∧
      (∀ k : Fin r_hi, ∑ s : Fin n, h_over k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h_over k s : ℝ)) *
        (Matrix.of fun k s => (h_over k s : ℝ))ᵀ).det ≤ (((maxOddLe n) ^ r_hi : ℕ) : ℝ)) := by
  have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  obtain ⟨R, h_raw, _, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  have hgreedy : IsGreedyOddBasis v h_raw := ⟨hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩
  set S_supp := suppSub (Submodule.span ℚ (Set.range fun k => vecQ (h_raw k)))
  set a : ℕ := S_supp.card
  have ha_le : a ≤ n := (Finset.card_le_univ S_supp).trans_eq (Fintype.card_fin n)
  by_cases hR0 : R = 0
  · subst hR0
    have hS_emp : S_supp = ∅ := by
      ext k
      simp only [S_supp, suppSub, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_exists, not_and, not_not]
      intro w hw
      have hbot : Submodule.span ℚ (Set.range fun k : Fin 0 => vecQ (h_raw k)) = ⊥ := by
        simp [Set.range_eq_empty]
      rw [hbot, Submodule.mem_bot] at hw
      simp [hw]
    have ha0 : a = 0 := by simp [a, hS_emp]
    have hne := (hcap v hv.1 hv_inj hv.2 0 0 h_raw hgreedy ha0).1
    exact (hne hcap0).elim
  · have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
    by_cases hle : R ≤ r_hi
    · left
      obtain ⟨hcap_ne, b, hb_li, hb_v, hb_span, hb_det⟩ :=
        hcap v hv.1 hv_inj hv.2 R a h_raw hgreedy rfl
      -- Prove `R + 1 ≤ a`: `R` linearly independent vectors in `span_ℚ(h_raw)` are supported on
      -- `S_supp` AND orthogonal to positive `v|_S_supp ≠ 0`, so `R + 1 ≤ S_supp.card = a`.
      have hRa : R + 1 ≤ a := by
        let restrictQ : (Fin n → ℚ) →ₗ[ℚ] (S_supp → ℚ) :=
          { toFun := fun f s => f s.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hres_li : LinearIndependent ℚ (fun k : Fin R => restrictQ (vecQ (h_raw k))) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have h0 : ∑ k : Fin R, c k • vecQ (h_raw k) = 0 := by
            ext i
            by_cases hi : i ∈ S_supp
            · have hci := congrFun hc ⟨i, hi⟩
              simpa [restrictQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hci
            · have hmem : ∑ k : Fin R, c k • vecQ (h_raw k) ∈
                  Submodule.span ℚ (Set.range fun k => vecQ (h_raw k)) :=
                Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
              by_contra hne
              exact hi (by unfold S_supp suppSub; simp; exact ⟨_, hmem, hne⟩)
          exact Fintype.linearIndependent_iff.mp hh_li c h0
        have hS_ne : S_supp.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : vecQ (h_raw ⟨0, hR1⟩) = 0 := by
            ext i
            by_contra hne
            have hi : i ∈ S_supp := by
              unfold S_supp suppSub; simp
              exact ⟨vecQ (h_raw ⟨0, hR1⟩), Submodule.subset_span ⟨⟨0, hR1⟩, rfl⟩, hne⟩
            rw [hemp] at hi; exact Finset.notMem_empty i hi
          have hne0 := hh_li.ne_zero ⟨0, hR1⟩
          exact hne0 h0
        -- `v|_S` is not orthogonal to itself (`∑_{i ∈ S} v_i^2 > 0`), whereas every `h_raw k` is
        -- orthogonal to `v|_S`!
        let vS : S_supp → ℚ := fun s => (v s.1 : ℚ)
        have hvS_not_mem : vS ∉ Submodule.span ℚ (Set.range fun k : Fin R => restrictQ (vecQ (h_raw k))) := by
          intro hmem
          have horth_all : ∀ w ∈ Submodule.span ℚ (Set.range fun k : Fin R => restrictQ (vecQ (h_raw k))),
              ∑ s : S_supp, w s * vS s = 0 := by
            intro w hw
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
            · rintro _ ⟨k, rfl⟩
              have hfull : ∑ i : Fin n, (h_raw k i : ℚ) * (v i : ℚ) = 0 := by
                have hkZ := (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O k)).1).2
                exact_mod_cast hkZ
              have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S_supp),
                  (h_raw k i : ℚ) * (v i : ℚ) = 0 :=
                Finset.sum_eq_zero fun i hi => by
                  have hnot : i ∉ S_supp := (Finset.mem_filter.mp hi).2
                  have h0 : (h_raw k i : ℚ) = 0 := by
                    by_contra hne
                    apply hnot
                    unfold S_supp suppSub
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨vecQ (h_raw k), Submodule.subset_span ⟨k, rfl⟩, hne⟩
                  rw [h0, zero_mul]
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ∈ S_supp),
                hrest, add_zero] at hfull
              rw [← hfull]
              refine Finset.sum_bij (fun s _ => s.1)
                (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
            · simp
            · intro x y _ _ hx hy
              simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]; rw [hx, hy, add_zero]
            · intro c x _ hx
              simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; rw [hx, mul_zero]
          have hsq0 : ∑ s : S_supp, vS s * vS s = 0 := horth_all vS hmem
          obtain ⟨i₀, hi₀⟩ := hS_ne
          have hpos : (0 : ℚ) < ∑ s : S_supp, vS s * vS s :=
            Finset.sum_pos' (fun s _ => mul_self_nonneg (vS s))
              ⟨⟨i₀, hi₀⟩, Finset.mem_univ _, mul_self_pos.mpr (Nat.cast_ne_zero.mpr (hv.1 i₀).ne')⟩
          linarith
        have hlt : Module.finrank ℚ (Submodule.span ℚ (Set.range fun k : Fin R => restrictQ (vecQ (h_raw k)))) <
            Module.finrank ℚ (S_supp → ℚ) := by
          apply Submodule.finrank_lt
          intro htop
          exact hvS_not_mem (htop ▸ Submodule.mem_top)
        rw [finrank_span_eq_card hres_li, Fintype.card_fin, Module.finrank_pi, Fintype.card_coe] at hlt
        omega
      have hgram_eq : ((Matrix.of fun k s => (b k s : ℝ)) *
          (Matrix.of fun k s => (b k s : ℝ))ᵀ) = gramMat (fun k => vecR (b k)) := by
        ext i j; simp [Matrix.mul_apply, gramMat, dotVec, vecR]
      rw [← hgram_eq] at hb_det
      exact ⟨R, a, b, h_raw, hR1, hle, hRa, ha_le, hcap_ne, hb_li, hb_v, hb_span, rfl, hb_det⟩
    · right
      have hlt : r_hi < R := by omega
      let h_over : Fin r_hi → Fin n → ℤ := fun k => h_raw ⟨k.1, by omega⟩
      have hliQ : LinearIndependent ℚ (fun k : Fin r_hi => vecQ (h_over k)) :=
        hh_li.comp (fun k : Fin r_hi => (⟨k.1, by omega⟩ : Fin R))
          (fun _ _ h => Fin.ext (Fin.mk.inj h))
      have hliR : LinearIndependent ℝ (fun k : Fin r_hi => vecR (h_over k)) :=
        linearIndependent_real_of_rat hliQ
      have hv_orth : ∀ k : Fin r_hi, ∑ s : Fin n, h_over k s * (v s : ℤ) = 0 :=
        fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).2
      have hdet_over : (gramMat (fun k : Fin r_hi => vecR (h_over k))).det ≤
          (((maxOddLe n) ^ r_hi : ℕ) : ℝ) := by
        have hhad := gramMat_det_le_prod_normSq (fun k : Fin r_hi => vecR (h_over k))
        have hterm : ∀ k : Fin r_hi, normSq (vecR (h_over k)) ≤ (maxOddLe n : ℝ) := fun k => by
          have hkO := Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)
          have hbox := mem_ternaryBox.mpr (mem_ternaryRels.mp hkO.1).1
          rw [normSq_vecR_eq_l1Weight hbox]
          have hle_n : l1Weight (h_over k) ≤ n := l1Weight_le_n hbox
          have hodd : l1Weight (h_over k) % 2 = 1 := Nat.odd_iff.mp hkO.2
          have hle_odd : l1Weight (h_over k) ≤ maxOddLe n := by
            unfold maxOddLe; split_ifs with hn_odd <;> omega
          exact_mod_cast hle_odd
        have hprod : ∏ k : Fin r_hi, normSq (vecR (h_over k)) ≤ (((maxOddLe n) ^ r_hi : ℕ) : ℝ) := by
          calc ∏ k : Fin r_hi, normSq (vecR (h_over k))
              ≤ ∏ _k : Fin r_hi, (maxOddLe n : ℝ) :=
                prod_le_prod_nonneg Finset.univ (fun k _ => normSq_nonneg _) (fun k _ => hterm k)
            _ = (((maxOddLe n) ^ r_hi : ℕ) : ℝ) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
        exact hhad.trans hprod
      have hgram_eq : ((Matrix.of fun k s => (h_over k s : ℝ)) *
          (Matrix.of fun k s => (h_over k s : ℝ))ᵀ) = gramMat (fun k => vecR (h_over k)) := by
        ext i j; simp [Matrix.mul_apply, gramMat, dotVec, vecR]
      rw [← hgram_eq] at hdet_over
      exact ⟨h_over, hliR, hv_orth, hdet_over⟩

end CapOverflowExtraction

/-! ## §6  Full Multi-Stage `WIntervalChainQuartic` & Pure-Rational Checkers -/

section WIntervalChainQuarticSpec

/-- Pure-rational `H_W` calculus certificate covering all 4 `QuarticSharpCore` variants
(`DirectW`/`SchurW` × `Pos`/`Neg`). -/
inductive QuarticHWCert where
  | directPos (cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ) (cert : QuarticCalcPosCert)
  | directNeg (dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen : ℕ) (cert : QuarticCalcNegCert)
  | schurPos (t0Num t0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen : ℕ)
      (cert : QuarticCalcPosCert)
  | schurNeg (t0Num t0Den s2_lo_num s2_lo_den dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen : ℕ)
      (cert : QuarticCalcNegCert)
  deriving DecidableEq, Repr

/-- Pure-rational check of a `QuarticHWCert` for rank `r` on `[W_lo, W_hi]` with constant `H_val`. -/
def QuarticHWCert.check (n r : ℕ) (W_lo W_hi H_val : ℚ) : QuarticHWCert → Bool
  | .directPos cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen cert =>
    checkQuarticBotCalculusPos n cNum cDen cbNum cbDen ciNum ciDen cert &&
    checkDirectWQuarticPosTail n r W_lo H_val cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen
  | .directNeg dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen cert =>
    checkQuarticBotCalculusNeg n dNum dDen cbNum cbDen ciNum ciDen cert &&
    checkDirectWQuarticNegTail n r W_lo W_hi H_val dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen
  | .schurPos t0Num t0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen cert =>
    checkQuarticBotCalculusPos n cNum cDen cbNum cbDen ciNum ciDen cert &&
    checkSchurWJensenQuarticPosTail n r W_lo H_val t0Num t0Den s2_lo_num s2_lo_den
      cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen
  | .schurNeg t0Num t0Den s2_lo_num s2_lo_den dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen cert =>
    checkQuarticBotCalculusNeg n dNum dDen cbNum cbDen ciNum ciDen cert &&
    checkSchurWJensenQuarticNegTail n r W_lo W_hi H_val t0Num t0Den s2_lo_num s2_lo_den
      dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen

/-- Per-rank `H_W` entry stored ONCE in `WIntervalChainQuartic.hwTable` and shared by all cells
of rank `r` in that `W`-interval. -/
structure QuarticHWEntry where
  r : ℕ
  H_val : ℚ
  hwCert : QuarticHWCert
  deriving DecidableEq, Repr

/-- Pure-rational check of a `QuarticHWEntry` on `[W_lo, W_hi]`. -/
def QuarticHWEntry.check (n : ℕ) (W_lo W_hi : ℚ) (e : QuarticHWEntry) : Bool :=
  decide (1 ≤ e.r ∧ e.r ≤ n - 2 ∧ 0 < e.H_val) &&
  e.hwCert.check n e.r W_lo W_hi e.H_val

/-- Soundness of `QuarticHWEntry.check`: directly produces `SectionBoundHoldsVor2D v r m X tVor`. -/
theorem QuarticHWEntry.sectionBoundHoldsVor2D {n r m : ℕ}
    (hn3 : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.val + 2 < m),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    (tVor : Fin m → ℝ)
    (htVor : ∀ j : Fin m,
      tVor j ≤ dpVorPrefix (fun i : Fin m =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) j)
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {W_lo W_hi X : ℚ} {D_cell : ℝ} {e : QuarticHWEntry}
    (hr_eq : e.r = r)
    (hWlo : (W_lo : ℝ) ≤ totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)))
    (hWhi : totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (he_ok : e.check n W_lo W_hi = true)
    (hX_pos : 0 < (X : ℝ)) (hD_nn : 0 ≤ D_cell)
    (hX_le : (4 * (n : ℝ) ^ 2 / (e.H_val : ℝ)) * D_cell ≤ (X : ℝ))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    SectionBoundHoldsVor2D v r m X tVor := by
  unfold QuarticHWEntry.check at he_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he_ok
  rcases he_ok with ⟨_, hcert⟩
  rw [hr_eq] at hcert
  cases hhw : e.hwCert with
  | directPos cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen cert =>
    rw [hhw] at hcert
    simp only [QuarticHWCert.check, Bool.and_eq_true] at hcert
    exact sectionBoundHoldsVor2D_of_quarticCalcPos hn3 hr1 hmr v hv k₀ hmax z hdet bStar
      horth hgs ht_kz ht_hkz3 tVor htVor h hh_li hh_v hh_z hWlo hcert.1 hcert.2 hX_pos hD_nn
      hX_le hdetH_le
  | directNeg dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen cert =>
    rw [hhw] at hcert
    simp only [QuarticHWCert.check, Bool.and_eq_true] at hcert
    exact sectionBoundHoldsVor2D_of_quarticCalcNeg hn3 hr1 hmr v hv k₀ hmax z hdet bStar
      horth hgs ht_kz ht_hkz3 tVor htVor h hh_li hh_v hh_z hWlo hWhi hcert.1 hcert.2 hX_pos hD_nn
      hX_le hdetH_le
  | schurPos t0Num t0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen cert =>
    rw [hhw] at hcert
    simp only [QuarticHWCert.check, Bool.and_eq_true] at hcert
    exact sectionBoundHoldsVor2D_of_schurQuarticCalcPos hn3 hr1 hmr v hv k₀ hmax z hdet bStar
      horth hgs ht_kz ht_hkz3 tVor htVor h hh_li hh_v hh_z hWlo hcert.1 hcert.2 hX_pos hD_nn
      hX_le hdetH_le
  | schurNeg t0Num t0Den s2_lo_num s2_lo_den dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen cert =>
    rw [hhw] at hcert
    simp only [QuarticHWCert.check, Bool.and_eq_true] at hcert
    exact sectionBoundHoldsVor2D_of_schurQuarticCalcNeg hn3 hr1 hmr v hv k₀ hmax z hdet bStar
      horth hgs ht_kz ht_hkz3 tVor htVor h hh_li hh_v hh_z hWlo hWhi hcert.1 hcert.2 hX_pos hD_nn
      hX_le hdetH_le

/-- Shared `R++` coloop certificate entry stored ONCE in `WIntervalChainQuartic.rppTable` and
referenced by index across cells in the same `W`-interval. -/
structure QuarticRppEntry where
  j : ℕ
  sMax : ℕ
  M_H : ℕ
  M_q : ℕ
  r_rad : ℚ
  cert : ColoopQuarticLevelCert
  deriving DecidableEq, Repr

/-- Pure-rational check of a `QuarticRppEntry` on `[W_lo, W_hi]` (ALWAYS verifies `s = 0` plus
`1 ≤ s ≤ min (j - 1) sMax`). -/
def QuarticRppEntry.check (n : ℕ) (W_lo W_hi : ℚ) (e : QuarticRppEntry) : Bool :=
  decide (1 ≤ e.j ∧ e.j ≤ n - 2 ∧ 0 < e.M_q) &&
  checkRppColoopQuarticLevelBoundedQ n e.j e.sMax e.M_H e.M_q e.r_rad W_lo W_hi e.cert

/-- Per-`(k)` Stage-2 closure witness (either Subset-GCD `Dmax` for `11 ≤ n ≤ 20` or universal
Silver Lemma 3.1 `PDD`, both verified at `etaVor2D j = (16/27)^(j/2)`). -/
inductive QuarticStage2Witness where
  | dmax (M_th2 : ℕ) (row : Stage2LagrangeDmaxRow)
  | pdd (M_th2 : ℕ) (row : Stage2LagrangePddRow)
  deriving DecidableEq, Repr

/-- Pure-rational check of a `QuarticStage2Witness`, including the exact `lamHi` denominator-free
bound `(dCell : ℚ) * (hkz3Scale : ℚ)^m ≤ row.lamHi * (pPrevNat : ℚ)` from the previous stage's
Voronoi2D product lower bound! -/
def QuarticStage2Witness.check (n k r m j dCell pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_tgt : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ))) :
    QuarticStage2Witness → Bool
  | .dmax M_th2 row =>
    decide (0 < M_th2 ∧ 11 ≤ n ∧ n ≤ 20 ∧ 1 ≤ k ∧ k ≤ n ∧
      n - k < (subsetDmaxTable n).length ∧ 0 < pPrevNat ∧
      (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ row.lamHi * (pPrevNat : ℚ)) &&
    checkStage2LagrangeDmaxRowVor2DQ n k r j M_th2 ((subsetDmaxTable n).getD (n - k) 1)
      W_lo W_hi Fj B_tgt row
  | .pdd M_th2 row =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      decide (0 < M_th2 ∧ 0 < pPrevNat ∧
        (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ row.lamHi * (pPrevNat : ℚ)) &&
      checkStage2LagrangePddRowVor2DQ n k r j M_th2 N_Q facs W_lo W_hi Fj B0 B_tgt row

/-- Witness advancing a single flag coordinate `jIdx` (`j = jIdx + 1`) in a stage transition. -/
structure QuarticLevelAdvance where
  jIdx : ℕ
  rppIdx : ℕ
  s2Certs : List (ℕ × QuarticStage2Witness)
  deriving DecidableEq, Repr

/-- Check whether `k` is already closed by the `Q_max = 2` `T3w` margin inequality at radius `r_rad`. -/
def checkT3wClosedQ (n k : ℕ) (r_rad : ℚ) : Bool :=
  decide (0 ≤ r_rad ∧ k ≤ n ∧
    2 * r_rad ^ 2 ≤ (1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1)) ^ 2)

/-- Pure-rational check of a `QuarticLevelAdvance` at coordinate `jIdx` (`j = jIdx + 1`). -/
def checkQuarticLevelAdvance (n r m dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_tgt : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppEntry) (adv : QuarticLevelAdvance) : Bool :=
  let j := adv.jIdx + 1
  match rppTable[adv.rppIdx]? with
  | none => false
  | some rpp =>
    decide (rpp.j = j ∧ sMax ≤ rpp.sMax ∧ 0 ≤ Fj ∧ Fj ≤ 4 * rpp.r_rad ^ 2) &&
    (List.range (n - j - 1)).all fun off =>
      let k := off + 2
      checkT3wClosedQ n k rpp.r_rad ||
      match adv.s2Certs.find? (fun p => p.1 == k) with
      | none => false
      | some (_, w) => w.check n k r m j dCell pPrevNat W_lo W_hi Fj B0 B_tgt pddCtx

/-- A single verified Voronoi2D stage snapshot `(B_stage, row)` inside a cell chain. -/
structure QuarticStageRow where
  B_stage : ℚ
  row : CellRowHkz3
  deriving DecidableEq, Repr

/-- A single stage transition `curr → next` with per-coordinate `QuarticLevelAdvance` witnesses. -/
structure QuarticStageStep where
  next : QuarticStageRow
  advances : List QuarticLevelAdvance
  deriving DecidableEq, Repr

/-- Complete multi-stage certificate for a single `(r, a, dCell)` cell (or `overflowCell`). -/
structure QuarticCellChainCert where
  r : ℕ
  a : ℕ
  dCell : ℕ
  sMax : ℕ
  hwIdx : ℕ
  initStage : QuarticStageRow
  steps : List QuarticStageStep
  deriving DecidableEq, Repr

/-- Pure-rational check of one stage transition `curr → step.next`. -/
def checkQuarticStageStep (n r m dCell sMax : ℕ) (X W_lo W_hi B_tgt : ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppEntry)
    (curr : QuarticStageRow) (step : QuarticStageStep) : Bool :=
  let pPrevNat := curr.row.PsNat.getD (m - 1) 0
  decide (step.next.row.r = r ∧ step.next.row.m = m ∧ step.next.row.X = X) &&
  checkCellRowVor2D n step.next.B_stage step.next.row &&
  (List.range m).all fun jIdx =>
    let fPrev := curr.row.Fs.getD jIdx 0
    let fNext := step.next.row.Fs.getD jIdx 0
    decide (fNext ≤ fPrev) ||
    match step.advances.find? (fun a => a.jIdx == jIdx) with
    | none => false
    | some adv =>
      decide (adv.jIdx = jIdx) &&
      checkQuarticLevelAdvance n r m dCell sMax pPrevNat W_lo W_hi fNext curr.B_stage B_tgt
        pddCtx rppTable adv

/-- Recursive pure-rational check of a list of stage transitions starting from `curr`, ending at
`B_stage ≤ B_scen`. -/
def checkQuarticStageSteps (n r m dCell sMax : ℕ) (X W_lo W_hi B_scen B_tgt : ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppEntry)
    (curr : QuarticStageRow) : List QuarticStageStep → Bool
  | [] => decide (curr.B_stage ≤ B_scen)
  | step :: rest =>
    checkQuarticStageStep n r m dCell sMax X W_lo W_hi B_tgt pddCtx rppTable curr step &&
    checkQuarticStageSteps n r m dCell sMax X W_lo W_hi B_scen B_tgt pddCtx rppTable step.next rest

/-- Pure-rational check of an entire `QuarticCellChainCert` against `hwTable` and `rppTable`. -/
def checkQuarticCellChain (n : ℕ) (W_lo W_hi B_scen B_tgt : ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hwTable : List QuarticHWEntry) (rppTable : List QuarticRppEntry)
    (c : QuarticCellChainCert) : Bool :=
  let m := n - 1 - c.r
  match hwTable[c.hwIdx]? with
  | none => false
  | some hw =>
    decide (1 ≤ c.r ∧ c.r ≤ n - 2 ∧ 0 < m ∧ m ≤ 16 ∧ m + c.r = n - 1 ∧
      hw.r = c.r ∧ c.initStage.row.r = c.r ∧ c.initStage.row.m = m ∧
      0 < c.initStage.row.X ∧
      4 * (n : ℚ) ^ 2 * (c.dCell : ℚ) ≤ c.initStage.row.X * hw.H_val) &&
    checkCellRowVor2D n c.initStage.B_stage c.initStage.row &&
    (List.range m).all (fun jIdx =>
      decide (c.initStage.row.Fs.getD jIdx 0 ≤
        ((20 : ℚ) / 27) * Staged.flagFdelta n (jIdx + 1) 0)) &&
    checkQuarticStageSteps n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi B_scen B_tgt
      pddCtx rppTable c.initStage c.steps

/-- Complete sound certificate for one `W`-interval `[lo, hi]`, with deduplicated `hwTable` and
`rppTable`, active `(r, a)` cells, and explicit `R > r_hi` `overflowCell`. -/
structure WIntervalChainQuartic where
  lo : ℚ
  hi : ℚ
  hwTable : List QuarticHWEntry
  rppTable : List QuarticRppEntry
  cells : List QuarticCellChainCert
  overflowCell : QuarticCellChainCert
  deriving DecidableEq, Repr

/-- Pure-rational check that `iv.cells` covers EVERY active `(r, a)` (`1 ≤ r ≤ r_hi`,
`r + 1 ≤ a ≤ n`, `cap r a ≠ 0`) with `cap r a ≤ c.dCell` and `n - a ≤ c.sMax`, that `cap 0 0 = 0`,
and that `iv.overflowCell` covers `R > r_hi` with `(maxOddLe n)^r_hi ≤ dCell` and
`n - 1 - r_hi ≤ sMax`. -/
def checkCapCoverQuartic (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ) (iv : WIntervalChainQuartic) : Bool :=
  decide (cap 0 0 = 0 ∧ 1 ≤ r_hi ∧ r_hi ≤ n - 2) &&
  (List.range r_hi).all (fun rIdx =>
    let r := rIdx + 1
    (List.range (n - r)).all fun aOff =>
      let a := r + 1 + aOff
      let d := cap r a
      decide (d = 0) ||
      iv.cells.any (fun c => decide (c.r = r ∧ d ≤ c.dCell ∧ n - a ≤ c.sMax))) &&
  decide (iv.overflowCell.r = r_hi ∧ (maxOddLe n) ^ r_hi ≤ iv.overflowCell.dCell ∧
    n - 1 - r_hi ≤ iv.overflowCell.sMax)

/-- Unified pure-rational check for one `WIntervalChainQuartic` (all 5 checks can also be proved
separately and combined with `checkWIntervalChainQuartic_of_parts`). -/
def checkWIntervalChainQuartic (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (B_scen B_tgt : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (iv : WIntervalChainQuartic) : Bool :=
  iv.hwTable.all (QuarticHWEntry.check n iv.lo iv.hi) &&
  iv.rppTable.all (QuarticRppEntry.check n iv.lo iv.hi) &&
  checkCapCoverQuartic n r_hi cap iv &&
  iv.cells.all (checkQuarticCellChain n iv.lo iv.hi B_scen B_tgt pddCtx iv.hwTable iv.rppTable) &&
  checkQuarticCellChain n iv.lo iv.hi B_scen B_tgt pddCtx iv.hwTable iv.rppTable iv.overflowCell

/-- Modular constructor allowing emitters to verify `hwTable`, `rppTable`, `capCover`, `cells`,
and `overflowCell` in separate `decide +kernel` lemmas! -/
theorem checkWIntervalChainQuartic_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {B_scen B_tgt : ℚ} {pddCtx : Option (ℕ × List (ℕ × ℕ))} {iv : WIntervalChainQuartic}
    (hhw : iv.hwTable.all (QuarticHWEntry.check n iv.lo iv.hi) = true)
    (hrpp : iv.rppTable.all (QuarticRppEntry.check n iv.lo iv.hi) = true)
    (hcov : checkCapCoverQuartic n r_hi cap iv = true)
    (hcells : iv.cells.all
      (checkQuarticCellChain n iv.lo iv.hi B_scen B_tgt pddCtx iv.hwTable iv.rppTable) = true)
    (hover : checkQuarticCellChain n iv.lo iv.hi B_scen B_tgt pddCtx iv.hwTable iv.rppTable
      iv.overflowCell = true) :
    checkWIntervalChainQuartic n r_hi cap B_scen B_tgt pddCtx iv = true := by
  unfold checkWIntervalChainQuartic
  simp [hhw, hrpp, hcov, hcells, hover]

/-- Convenience list checker for a full list of `WIntervalChainQuartic`. -/
def checkWIntervalChainsQuartic (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (B_scen B_tgt : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (chains : List WIntervalChainQuartic) : Bool :=
  chains.all (checkWIntervalChainQuartic n r_hi cap B_scen B_tgt pddCtx)

end WIntervalChainQuarticSpec

/-! ## §7  Soundness Proof & Flagship Unconditional Endpoints (`∀ n ≥ 3`) -/

section FlagshipUncond

/-- Optional PDD divisibility context: `none` for pure `Dmax` / general `hlog_lb`, or `some` for
`W17QuarticPrimeCert` with `D * ∏ Q ∣ speedProd v` and `checkDvdFacs D facs = true`. -/
private def PddContextValid {n : ℕ} (v : Fin n → ℕ) : Option (ℕ × List (ℕ × ℕ)) → Prop
  | none => True
  | some (N_Q, facs) =>
    ∃ (D : ℕ) (Q : Finset ℕ),
      (∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) ∧
      (∏ q ∈ Q, q = N_Q) ∧
      checkDvdFacs D facs = true ∧
      D * (∏ q ∈ Q, q) ∣ speedProd v

private theorem listToFin_eq_getD (m : ℕ) (l : List ℚ) (i : Fin m) :
    LinearMetricW.listToFin m l i = l.getD i.1 0 := rfl

private theorem listToFinNat_eq_getD (m : ℕ) (l : List ℕ) (i : Fin m) :
    listToFinNat m l i = l.getD i.1 0 := rfl

private theorem t3w_closed_of_check {n k : ℕ} {r_rad : ℚ}
    (hchk : checkT3wClosedQ n k r_rad = true) :
    Real.sqrt 2 * (r_rad : ℝ) ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
  unfold checkT3wClosedQ at hchk
  rcases decide_eq_true_eq.mp hchk with ⟨hr0, hkn, hsqQ⟩
  have hsqR : (Real.sqrt 2 * (r_rad : ℝ)) ^ 2 ≤
      (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h := Rat.cast_le (K := ℝ).mpr hsqQ
    push_cast at h; exact h
  have hlhs_nn : 0 ≤ Real.sqrt 2 * (r_rad : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr0)
  have hrhs_nn : 0 ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkn 1
    have := one_div_le_one_div_of_le hk_pos hle
    linarith
  nlinarith [sq_nonneg (Real.sqrt 2 * (r_rad : ℝ) - (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)))]

private theorem prod_lb_of_checkCellRowVor2D {n r m : ℕ}
    {v : Fin n → ℕ} {k₀ : Fin n}
    {bStar : Fin (n - 1) → (Fin n → ℝ)} (hmr : m + r = n - 1)
    (hb_pos : ∀ i : Fin (n - 1),
      0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (ht_kz : ∀ (i : Fin m) (h : i.1 + 1 < m),
      3 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.1 + 2 < m),
      (wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    {B_stage : ℚ} {row : CellRowHkz3} (hm_eq : row.m = m)
    (hrow_ok : checkCellRowVor2D n B_stage row = true)
    (hsat : ∀ i : Fin m, (row.Fs.getD i.1 0 : ℝ) ≤
      dpVorPrefix (fun l : Fin m =>
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩)) i) :
    ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤
      ∏ l : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨l.1, by omega⟩) := by
  unfold checkCellRowVor2D at hrow_ok
  split_ifs at hrow_ok with hm_cond
  simp only [Bool.and_eq_true] at hrow_ok
  rcases hrow_ok with ⟨⟨⟨_, hfs_le⟩, hpool⟩, _⟩
  cases hm_eq
  have hpref : ∀ k : Fin row.m,
      (listToFinNat row.m row.FsNat k : ℝ) / (hkz3Scale : ℝ) ≤
        dpVorPrefix (fun l : Fin row.m =>
          wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩)) k := by
    intro k
    have hleQ : ((listToFinNat row.m row.FsNat k : ℕ) : ℚ) / (hkz3Scale : ℚ) ≤
        LinearMetricW.listToFin row.m row.Fs k := by
      unfold checkFsNatLe at hfs_le
      exact decide_eq_true_eq.mp hfs_le k
    have hdiv : ((listToFinNat row.m row.FsNat k : ℕ) : ℝ) / (hkz3Scale : ℝ) ≤
        (LinearMetricW.listToFin row.m row.Fs k : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hleQ
      push_cast at h; exact h
    exact hdiv.trans (hsat k)
  have hprod := (prod_ge_of_checkPoolVor2DNat (listToFinNat row.m row.FsNat)
    (listToFinNat row.m row.PsNat) hpool
    (fun l : Fin row.m => wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨l.1, by omega⟩))
    (fun l => hb_pos ⟨l.1, by omega⟩) ht_kz ht_hkz3 hpref).2.2
  simpa [listToFinNat_eq_getD] using hprod

private theorem lamHi_le_of_prod_lb {m dCell pPrevNat : ℕ} {lamHi : ℚ}
    {D_cell prodT : ℝ}
    (hD_nn : 0 ≤ D_cell) (hD_le : D_cell ≤ (dCell : ℝ))
    (hp_pos : 0 < pPrevNat) (hprod_pos : 0 < prodT)
    (hprod_lb : (pPrevNat : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ prodT)
    (hlamQ : (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ lamHi * (pPrevNat : ℚ)) :
    D_cell / prodT ≤ (lamHi : ℝ) := by
  have hS_pos : (0 : ℝ) < (hkz3Scale : ℝ) ^ m := pow_pos (by norm_num [hkz3Scale]) m
  have hp_posR : (0 : ℝ) < (pPrevNat : ℝ) := Nat.cast_pos.mpr hp_pos
  have hlamR : (dCell : ℝ) * (hkz3Scale : ℝ) ^ m ≤ (lamHi : ℝ) * (pPrevNat : ℝ) := by
    have h' := Rat.cast_le (K := ℝ).mpr hlamQ
    push_cast at h'; exact h'
  have hD_mul : D_cell * (hkz3Scale : ℝ) ^ m ≤ (lamHi : ℝ) * (pPrevNat : ℝ) :=
    (mul_le_mul_of_nonneg_right hD_le hS_pos.le).trans hlamR
  have hD_div : D_cell ≤ (lamHi : ℝ) * ((pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m) := by
    rw [← mul_div_assoc, le_div_iff₀ hS_pos]; exact hD_mul
  have hlamHi_nn : 0 ≤ (lamHi : ℝ) := by
    have h0 : 0 ≤ D_cell * (hkz3Scale : ℝ) ^ m := mul_nonneg hD_nn hS_pos.le
    nlinarith
  exact (div_le_iff₀ hprod_pos).mpr (hD_div.trans (mul_le_mul_of_nonneg_left hprod_lb hlamHi_nn))

/-- Core cell-chain refutation theorem: given ANY verified `QuarticCellChainCert` whose `r`, `dCell`,
and `sMax` cover the counterexample `v`'s dual basis `h`, derives `False`! -/
private theorem cell_chain_contradiction {n r m : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (hprev : ∀ m' < n, LonelyRunnerPosInt m' ((1 : ℝ) / (m' + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (h : Fin r → Fin n → ℤ)
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi B_scen B_tgt : ℚ}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hB_scen : B_scen ≤ B_tgt)
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValid v pddCtx)
    {hwTable : List QuarticHWEntry} {rppTable : List QuarticRppEntry}
    (hhw_all : hwTable.all (QuarticHWEntry.check n W_lo W_hi) = true)
    (hrpp_all : rppTable.all (QuarticRppEntry.check n W_lo W_hi) = true)
    {c : QuarticCellChainCert}
    (hr_eq : c.r = r) (hD_le : D_cell ≤ (c.dCell : ℝ))
    (hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
      (∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0) →
      ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ m),
        let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
          (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
        (coloopSet Vj).card < j → (coloopSet Vj).card ≤ c.sMax)
    (hc_ok : checkQuarticCellChain n W_lo W_hi B_scen B_tgt pddCtx hwTable rppTable c = true) :
    False := by
  let q : Fin n → ℝ := fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))
  have hq_pos : ∀ s, 0 < q s := fun s => speedWeightQuartic_pos _
  -- Step 1: Extract HKZ-3 + 2D-Gauss flag orthogonal to `h`
  obtain ⟨z, bStar, hdet, hh_z, hb_pos, horth, hgs, hgauss, ht_kz, ht_hkz3⟩ :=
    exists_hkz3_gauss_flag_weighted_ortho_dual (by omega) hmr v hv.1 hprim q hq_pos h
  let tVor : Fin m → ℝ := fun i =>
    dpVorPrefix (fun l : Fin m => wNormSq q (bStar ⟨l.1, by omega⟩)) i
  -- Step 2: Unpack `checkQuarticCellChain`
  unfold checkQuarticCellChain at hc_ok
  cases hhw_get : hwTable[c.hwIdx]? with
  | none => simp [hhw_get] at hc_ok
  | some hw =>
    simp only [hhw_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc_ok
    rcases hc_ok with ⟨⟨⟨⟨_, hr_le_n2, hm_pos, hm_le16, hmr_c, hhw_r, hinit_r, hinit_m,
      hX_posQ, hX_leQ⟩, hinit_ok⟩, hinit_fs⟩, hsteps_ok⟩
    have hm_eq_c : n - 1 - c.r = m := by omega
    rw [hm_eq_c] at hinit_m hinit_fs hsteps_ok
    have hhw_mem : hw ∈ hwTable := List.mem_of_getElem? hhw_get
    have hhw_ok : hw.check n W_lo W_hi = true := (List.all_eq_true.mp hhw_all) hw hhw_mem
    have hH_pos : (0 : ℝ) < (hw.H_val : ℝ) := by
      unfold QuarticHWEntry.check at hhw_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhw_ok
      exact_mod_cast hhw_ok.1.2.2
    have hX_pos : (0 : ℝ) < (c.initStage.row.X : ℝ) := by exact_mod_cast hX_posQ
    have hX_le : (4 * (n : ℝ) ^ 2 / (hw.H_val : ℝ)) * D_cell ≤ (c.initStage.row.X : ℝ) := by
      have h1 : (4 * (n : ℝ) ^ 2 * (c.dCell : ℝ)) ≤ (c.initStage.row.X : ℝ) * (hw.H_val : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hX_leQ
        push_cast at h'; exact h'
      have h2 : 4 * (n : ℝ) ^ 2 * D_cell ≤ 4 * (n : ℝ) ^ 2 * (c.dCell : ℝ) :=
        mul_le_mul_of_nonneg_left hD_le (by positivity)
      rw [div_mul_eq_mul_div, div_le_iff₀ hH_pos]
      linarith
    -- Step 3: Build `SectionBoundHoldsVor2D` once for all stages!
    have hsec : SectionBoundHoldsVor2D v r m c.initStage.row.X tVor :=
      hw.sectionBoundHoldsVor2D hn hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs ht_kz ht_hkz3
        tVor (fun _ => le_rfl) h hh_li hh_v hh_z (hhw_r.trans hr_eq) hW_lo hW_hi hhw_ok
        hX_pos hD_nn hX_le hdetH_le
    -- Step 4: Verify Stage 0 unconditionally via §3 (`C_pw = 27 / 20`)!
    have hinit_sat : ∀ jIdx : Fin m, (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ tVor jIdx := by
      intro jIdx
      have hleQ := hinit_fs jIdx.1 jIdx.2
      have hleR : (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤
          (20 / 27 : ℝ) * ((Staged.flagFdelta n (jIdx.1 + 1) 0 : ℚ) : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hleQ
        push_cast at h'; exact h'
      have hlt := flagFdelta_zero_div_Cpw_lt_dpVor_quartic (by omega) (by omega)
        (by omega : jIdx.1 + 1 ≤ n - 1) hprev hv k₀ hmax z hdet bStar
        (fun i => hb_pos ⟨i.1, by omega⟩)
        (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
        (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
        (hgauss_restrict (by omega) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
      have hdp_eq : tVor jIdx = dpVor (fun i : Fin (jIdx.1 + 1) => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
        have h1 := dpVorPrefix_eq_dpVor_prefix (m := m) (j := jIdx.1 + 1) (by omega) (by omega)
          (fun l : Fin m => wNormSq q (bStar ⟨l.1, by omega⟩))
        simpa [tVor] using h1
      rw [hdp_eq]
      exact hleR.trans hlt.le
    -- Step 5: Induct along `c.steps` preserving `∀ jIdx : Fin m, (curr.row.Fs.getD jIdx 0 : ℝ) ≤ tVor jIdx`!
    have hwalk : ∀ (steps : List QuarticStageStep) (curr : QuarticStageRow),
        curr.row.r = r → curr.row.m = m → curr.row.X = c.initStage.row.X →
        checkCellRowVor2D n curr.B_stage curr.row = true →
        (∀ jIdx : Fin m, (curr.row.Fs.getD jIdx.1 0 : ℝ) ≤ tVor jIdx) →
        checkQuarticStageSteps n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi B_scen B_tgt
          pddCtx rppTable curr steps = true →
        False := by
      intro steps
      induction steps with
      | nil =>
        intro curr hcr hcm hcX hcurr_ok hcurr_sat hlast
        unfold checkQuarticStageSteps at hlast
        have hBle : curr.B_stage ≤ B_scen := decide_eq_true_eq.mp hlast
        have hsec_c : SectionBoundHoldsVor2D v curr.row.r curr.row.m curr.row.X (fun i => tVor ⟨i.1, by omega⟩) := by
          rw [hcr, hcX]; cases hcm; exact hsec
        have hsat_c : ∀ j : Fin curr.row.m, (LinearMetricW.listToFin curr.row.m curr.row.Fs j : ℝ) ≤
            tVor ⟨j.1, by omega⟩ := fun j => by
          simpa [listToFin_eq_getD] using hcurr_sat ⟨j.1, by omega⟩
        have hlt_curr : Real.log (speedProd v : ℝ) < (curr.B_stage : ℝ) :=
          log_speedProd_lt_of_checkCellRowVor2D (by omega) v hsec_c hsat_c hcurr_ok
        have hB_chain : (curr.B_stage : ℝ) ≤ (B_tgt : ℝ) := Rat.cast_le.mpr (hBle.trans hB_scen)
        linarith
      | cons step rest ih =>
        intro curr hcr hcm hcX hcurr_ok hcurr_sat hsteps
        unfold checkQuarticStageSteps at hsteps
        simp only [Bool.and_eq_true] at hsteps
        rcases hsteps with ⟨hstep_ok, hrest_ok⟩
        unfold checkQuarticStageStep at hstep_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hstep_ok
        rcases hstep_ok with ⟨⟨⟨hnext_r, hnext_m, hnext_X⟩, hnext_ok⟩, hadv_all⟩
        -- Prior stage gives BOTH `Real.log (speedProd v) < curr.B_stage` AND `prod_lb`!
        have hsec_c : SectionBoundHoldsVor2D v curr.row.r curr.row.m curr.row.X (fun i => tVor ⟨i.1, by omega⟩) := by
          rw [hcr, hcX]; cases hcm; exact hsec
        have hsat_c : ∀ j : Fin curr.row.m, (LinearMetricW.listToFin curr.row.m curr.row.Fs j : ℝ) ≤
            tVor ⟨j.1, by omega⟩ := fun j => by
          simpa [listToFin_eq_getD] using hcurr_sat ⟨j.1, by omega⟩
        have hprior_log : Real.log (speedProd v : ℝ) < (curr.B_stage : ℝ) :=
          log_speedProd_lt_of_checkCellRowVor2D (by omega) v hsec_c hsat_c hcurr_ok
        have hprod_lb : ((curr.row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤
            ∏ l : Fin m, wNormSq q (bStar ⟨l.1, by omega⟩) :=
          prod_lb_of_checkCellRowVor2D hmr hb_pos ht_kz ht_hkz3 hcm hcurr_ok hcurr_sat
        -- Advance every coordinate `jIdx : Fin m` to `step.next.row.Fs`!
        have hnext_sat : ∀ jIdx : Fin m, (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ tVor jIdx := by
          intro jIdx
          have hcoord := hadv_all jIdx.1 jIdx.2
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcoord
          rcases hcoord with hmono | hadv_branch
          · exact (Rat.cast_le.mpr hmono).trans (hcurr_sat jIdx)
          · cases hfind : step.advances.find? (fun a => a.jIdx == jIdx.1) with
            | none => simp [hfind] at hadv_branch
            | some adv =>
              simp only [hfind, Bool.and_eq_true, decide_eq_true_eq] at hadv_branch
              rcases hadv_branch with ⟨hadv_j, hadv_ok⟩
              by_contra hlt_vor
              push Not at hlt_vor
              unfold checkQuarticLevelAdvance at hadv_ok
              cases hrpp_get : rppTable[adv.rppIdx]? with
              | none => simp [hrpp_get] at hadv_ok
              | some rpp =>
                simp only [hrpp_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  List.mem_range] at hadv_ok
                rcases hadv_ok with ⟨⟨hrpp_j, hsMax_le, hFj_nn, hFj_le_4r2⟩, hs2_all⟩
                let j : ℕ := jIdx.1 + 1
                have hj1 : 1 ≤ j := by omega
                have hjm : j ≤ m := by omega
                have hjn2 : j ≤ n - 2 := by omega
                have hdp_eq : tVor jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                  have h1 := dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm
                    (fun l : Fin m => wNormSq q (bStar ⟨l.1, by omega⟩))
                  simpa [tVor, j] using h1
                have hdp_le_Fj : dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) ≤
                    (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                  rw [← hdp_eq]; exact hlt_vor.le
                have hrpp_mem : rpp ∈ rppTable := List.mem_of_getElem? hrpp_get
                have hrpp_ok : rpp.check n W_lo W_hi = true := (List.all_eq_true.mp hrpp_all) rpp hrpp_mem
                unfold QuarticRppEntry.check at hrpp_ok
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hrpp_ok
                rcases hrpp_ok with ⟨⟨_, _, hMq_pos⟩, hrpp_chk⟩
                have hrpp_j_eq : rpp.j = j := by omega
                rw [hrpp_j_eq] at hrpp_chk
                -- Build `V_j` and rounding bound `R = √(dpVor)/2 ≤ rpp.r_rad`
                let B_int : Fin (j + 1) → Fin n → ℤ := fun l s =>
                  if hl : l.1 = 0 then (v s : ℤ) else z ⟨l.1 - 1, by omega⟩ s
                let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
                  (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ)))
                have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
                have hdp_nn : 0 ≤ dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) :=
                  dpVorAux_nonneg _ (fun i => hb_pos ⟨i.1, by omega⟩) j le_rfl
                let R : ℝ := Real.sqrt (dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩))) / 2
                have hR0 : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
                have hR_sq : R ^ 2 = (1 / 4 : ℝ) * dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                  dsimp only [R]; rw [div_pow, Real.sq_sqrt hdp_nn]; ring
                have hr_rad_nn : 0 ≤ (rpp.r_rad : ℝ) := by
                  unfold checkRppColoopQuarticLevelBoundedQ at hrpp_chk
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrpp_chk
                  exact_mod_cast hrpp_chk.1.1.1
                have hRR : R ≤ (rpp.r_rad : ℝ) := by
                  have h4r2 : dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) ≤
                      4 * (rpp.r_rad : ℝ) ^ 2 := by
                    have h' := Rat.cast_le (K := ℝ).mpr hFj_le_4r2
                    push_cast at h'
                    exact hdp_le_Fj.trans h'
                  have hsq_le : R ^ 2 ≤ (rpp.r_rad : ℝ) ^ 2 := by rw [hR_sq]; linarith
                  nlinarith [sq_nonneg (R - (rpp.r_rad : ℝ))]
                have hround : ∀ θ ∈ Vj, ∃ z_sum : Fin n → ℤ,
                    (θ - fun s => (z_sum s : ℝ)) ∈ Vj ∧
                    wNormSq q (wProjOff q (fun s => (v s : ℝ)) (θ - fun s => (z_sum s : ℝ))) ≤ R ^ 2 := by
                  intro θ hθ
                  obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_voronoi2d_weighted q hq_pos
                    (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                    (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                    le_rfl (fun i : Fin j => bStar ⟨i.1, by omega⟩)
                    (fun i => hb_pos ⟨i.1, by omega⟩)
                    (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                    (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
                    (hgauss_restrict hjm q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
                    hθ
                  exact ⟨z_sum, hmem, hR_sq ▸ hnorm⟩
                have hS_le : (coloopSet Vj).card < j → (coloopSet Vj).card ≤ rpp.sMax := fun hlt =>
                  (hcol_le z hh_z j hj1 hjm hlt).trans hsMax_le
                -- Invoke sound support-capped R++ coloop closure!
                obtain ⟨C, _, hC2, hC_le, hC_rk, hC_not_t3w⟩ :=
                  rpp_closure_of_checkRppColoopQuarticLevelBoundedQ hMq_pos hj1 hjn2 hprev hv k₀ hmax
                    B_int Vj hVj_props.1 hVj_props.2.1 hVj_props.2.2 hS_le hR0 hRR hW_lo hW_hi
                    hround hrpp_chk
                -- Close `k = C.card` via `s2Certs`!
                have hk_off : C.card - 2 < n - (adv.jIdx + 1) - 1 := by omega
                have hk_branch := hs2_all (C.card - 2) hk_off
                have hk_eq_add : C.card - 2 + 2 = C.card := by omega
                rw [hk_eq_add] at hk_branch
                simp only [Bool.or_eq_true] at hk_branch
                rcases hk_branch with ht3w_ok | hs2_branch
                · exact hC_not_t3w (t3w_closed_of_check ht3w_ok)
                · cases hw_find : adv.s2Certs.find? (fun p => p.1 == C.card) with
                  | none => simp [hw_find] at hs2_branch
                  | some pw =>
                    simp only [hw_find] at hs2_branch
                    cases hw_c : pw.2 with
                    | dmax M_th2 row =>
                      rw [hw_c] at hs2_branch
                      simp only [QuarticStage2Witness.check, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨hMth_pos, hn11, hn20, hk1, hkn, he_lt, hp_pos, hlamQ⟩, hrow_dmax⟩
                      have hprod_pos : 0 < ∏ l : Fin m, wNormSq q (bStar ⟨l.1, by omega⟩) :=
                        Finset.prod_pos fun l _ => hb_pos ⟨l.1, by omega⟩
                      have hlam_le := lamHi_le_of_prod_lb hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                      have hj_eq_adv : adv.jIdx + 1 = j := by omega
                      rw [hr_eq, hj_eq_adv] at hrow_dmax
                      exact stage2_lagrange_dmax_vor2d_closed_n hMth_pos hn11 hn20 hj1 (by omega)
                        hmr hk1 hkn he_lt hprev v hv hprim k₀ hmax z hdet bStar
                        (fun l => hb_pos ⟨l.1, by omega⟩) horth hgs h hh_li hh_v hh_z C rfl
                        hC_rk hD_nn hdetH_le hW_lo hW_hi hdp_le_Fj hlam_le hlog_lb hrow_dmax
                    | pdd M_th2 row =>
                      rw [hw_c] at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [QuarticStage2Witness.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [QuarticStage2Witness.check, hpdd_eq, Bool.and_eq_true,
                          decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨hMth_pos, hp_pos, hlamQ⟩, hrow_pdd⟩
                        have hprod_pos : 0 < ∏ l : Fin m, wNormSq q (bStar ⟨l.1, by omega⟩) :=
                          Finset.prod_pos fun l _ => hb_pos ⟨l.1, by omega⟩
                        have hlam_le := lamHi_le_of_prod_lb hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                        have hj_eq_adv : adv.jIdx + 1 = j := by omega
                        rw [hr_eq, hj_eq_adv] at hrow_pdd
                        exact stage2_lagrange_pdd_vor2d_closed hMth_pos (by omega) hj1 (by omega) hmr
                          v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar
                          (fun l => hb_pos ⟨l.1, by omega⟩) horth hgs h hh_li hh_v hh_z C rfl
                          hC_rk hD_nn hdetH_le hW_lo hW_hi hdp_le_Fj hlam_le hprior_log hlog_lb hrow_pdd
        exact ih step.next (hnext_r.trans hr_eq) hnext_m hnext_X hnext_ok hnext_sat hrest_ok
    exact hwalk c.steps c.initStage (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hsteps_ok

/-- Internal master driver shared by all 3 unconditional flagship endpoints. -/
private theorem lonelyRunnerPosInt_W17Quartic_uncond_core {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (chains : List WIntervalChainQuartic)
    (B_target B_scen : ℚ) (hB_scen : B_scen ≤ B_target)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hcover : checkWCoverQuartic n (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuartic n r_hi cap B_scen B_target pddCtx iv = true)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) ∧ PddContextValid v pddCtx) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax : ∀ i : Fin n, v i ≤ v k₀ := fun i => hk₀_max i (Finset.mem_univ i)
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos,
     (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax i))⟩
  have hk₀_eq : u k₀ = 1 := div_self hM_pos.ne'
  have hW_bounds := totalWQuartic_bounds hu_bounds k₀ hk₀_eq
  rcases exists_mem_of_checkWCoverQuartic hcover hW_bounds.1 (by linarith [hW_bounds.2]) with
    ⟨I, hI_map, hW_lo, hW_hi⟩
  rcases List.mem_map.mp hI_map with ⟨iv, hiv_mem, rfl⟩
  have hiv_ok := hchains iv hiv_mem
  unfold checkWIntervalChainQuartic at hiv_ok
  simp only [Bool.and_eq_true] at hiv_ok
  rcases hiv_ok with ⟨⟨⟨⟨hhw_all, hrpp_all⟩, hcov_ok⟩, hcells_all⟩, hover_ok⟩
  unfold checkCapCoverQuartic at hcov_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcov_ok
  rcases hcov_ok with ⟨⟨⟨hcap0, _, _⟩, hcov_active⟩, hover_r, hover_d, hover_s⟩
  obtain ⟨hlog_ge, hpdd_ok⟩ := hlog_lb v hv hprim
  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
  rcases exists_dual_basis_of_hasCapSound_or_overflow hn hr_hi1 hr_hi_le cap hcap hcap0 hprev hv with
    ⟨r, a, b, h_raw, hr1, hr_le, hRa, ha_le, hcap_ne, hb_li, hb_v, hb_span, hsupp_a, hdet_le⟩ |
    ⟨h_over, hover_li, hover_v, hover_det⟩
  · -- Active `(r, a)` branch (`1 ≤ r ≤ r_hi`, `r + 1 ≤ a ≤ n`, `cap r a ≠ 0`)
    have hcov_ra := hcov_active (r - 1) (by omega) (a - (r + 1)) (by omega)
    have hr_sub : r - 1 + 1 = r := by omega
    have ha_sub : r - 1 + 1 + 1 + (a - (r + 1)) = a := by omega
    rw [hr_sub] at hcov_ra
    have ha_sub' : r + 1 + (a - (r + 1)) = a := by omega
    rw [ha_sub'] at hcov_ra
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcov_ra
    rcases hcov_ra with h0 | ⟨c, hc_mem, hc_r, hc_d, hc_s⟩
    · exact (hcap_ne h0).elim
    · have hc_ok := (List.all_eq_true.mp hcells_all) c hc_mem
      have hmr : (n - 1 - r) + r = n - 1 := by omega
      have hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
          (∀ (c₀ : Fin r) (l : Fin (n - 1 - r)), ∑ i : Fin n, b c₀ i * z ⟨l.1, by omega⟩ i = 0) →
          ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r),
            let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
              (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
            (coloopSet Vj).card < j → (coloopSet Vj).card ≤ c.sMax := by
        intro z hb_z j _hj1 hjm Vj _
        have hb_orth_V : ∀ (c₀ : Fin r), ∀ w ∈ Vj, ∑ k : Fin n, (b c₀ k : ℝ) * w k = 0 := by
          intro c₀ w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ (rfl | ⟨l, rfl⟩)
            · have hvZ : ∑ k : Fin n, (b c₀ k : ℝ) * (v k : ℝ) = 0 := by exact_mod_cast hb_v c₀
              exact hvZ
            · have hzZ : ∑ k : Fin n, (b c₀ k : ℝ) * (z ⟨l.1, by omega⟩ k : ℝ) = 0 := by
                exact_mod_cast hb_z c₀ ⟨l.1, by omega⟩
              exact hzZ
          · simp
          · intro x y _ _ hx hy
            simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]; rw [hx, hy, add_zero]
          · intro s x _ hx
            simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]; rw [hx, mul_zero]
        have hcard_le := coloopSet_card_le_of_dual_supp Vj b h_raw hb_orth_V hb_span hsupp_a
        exact hcard_le.trans hc_s
      exact cell_chain_contradiction hn hr1 hmr hprev hv hprim_gcd k₀ hmax b hb_li hb_v
        (Nat.cast_nonneg (cap r a)) hdet_le hW_lo hW_hi hB_scen hlog_ge hpdd_ok hhw_all hrpp_all
        hc_r (Nat.cast_le.mpr hc_d) hcol_le hc_ok
  · -- Explicit `R > r_hi` overflow branch (`r = r_hi`, `det ≤ (maxOddLe n)^r_hi`)
    have hmr : (n - 1 - r_hi) + r_hi = n - 1 := by omega
    have hcol_over : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
        (∀ (c₀ : Fin r_hi) (l : Fin (n - 1 - r_hi)),
          ∑ i : Fin n, h_over c₀ i * z ⟨l.1, by omega⟩ i = 0) →
        ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r_hi),
          let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
            (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
          (coloopSet Vj).card < j → (coloopSet Vj).card ≤ iv.overflowCell.sMax := by
      intro _ _ j _ hjm _ hlt
      omega
    exact cell_chain_contradiction hn hr_hi1 hmr hprev hv hprim_gcd k₀ hmax h_over hover_li hover_v
      (Nat.cast_nonneg ((maxOddLe n) ^ r_hi)) hover_det hW_lo hW_hi hB_scen hlog_ge hpdd_ok
      hhw_all hrpp_all hover_r (Nat.cast_le.mpr hover_d) hcol_over hover_ok

/-- **Flagship Unconditional Endpoint 1 (`lonelyRunnerPosInt_W17Quartic_uncond`):**
Universal (`∀ n ≥ 3`), pure-kernel (`[propext, Classical.choice, Quot.sound]`) flag-dispatch
theorem eliminating `S_stages`, `F_stage`, `hF_end`, `hcell`, and `hcone` completely!
Compatible directly with `SpecConeSound.{hadamardCap11_sound, scCapCone*Full_sound, scCapConeV3_*Full_sound}`. -/
theorem lonelyRunnerPosInt_W17Quartic_uncond {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (chains : List WIntervalChainQuartic)
    (B_target B_scen : ℚ) (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic n (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuartic n r_hi cap B_scen B_target none iv = true)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v → (B_target : ℝ) ≤ Real.log (speedProd v : ℝ)) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) :=
  lonelyRunnerPosInt_W17Quartic_uncond_core hn hr_hi1 hr_hi_le hprev cap hcap chains
    B_target B_scen hB_scen none hcover hchains (fun v hv hprim => ⟨hlog_lb v hv hprim, trivial⟩)

/-- **Flagship Unconditional Endpoint 2 (`lonelyRunnerPosInt_W17Quartic_primeCert_uncond`):**
Universal (`∀ n ≥ 3`), pure-kernel prime-certificate endpoint enabling BOTH Subset-GCD `Dmax`
AND Silver Lemma 3.1 `PDD` Stage-2 rows (`N_Q = pc.primes.prod`, `facs` audited by `checkDvdFacs`)
with ZERO `hcell` and ZERO `hcone`! -/
theorem lonelyRunnerPosInt_W17Quartic_primeCert_uncond {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (chains : List WIntervalChainQuartic)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic n (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuartic n r_hi cap B_scen B_target (some (pc.primes.prod, facs)) iv = true)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by
    simpa using List.prod_toFinset id hpc.1
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_W17Quartic_uncond_core hn hr_hi1 hr_hi_le hprev cap hcap chains
    B_target B_scen hB_scen (some (pc.primes.prod, facs)) hcover hchains (fun v hv hprim => ?_)
  have hdiv : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv
  have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos
  have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
  exact ⟨by linarith, ⟨pc.D, pc.primes.toFinset, hpc.2.1, hNQ, hfacs, hdiv⟩⟩

/-- **Flagship Unconditional Endpoint 3 (`lonelyRunnerPosInt_W17Quartic_primeCert_noImproper_uncond`):**
Automatically discharges `hq` via `PrimeGate.dvd_speedProd_of_not_hasLR_of_no_improper_succ`. -/
theorem lonelyRunnerPosInt_W17Quartic_primeCert_noImproper_uncond {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (chains : List WIntervalChainQuartic)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic n (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuartic n r_hi cap B_scen B_target (some (pc.primes.prod, facs)) iv = true)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hnoImp : ∀ q ∈ pc.primes.toFinset, ∀ w : Fin n → ℕ, ¬ isImproper (n + 1) q w) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hprev_nm1 : LonelyRunnerPosInt (n - 1) ((1 : ℝ) / n) := by
    have h1 := hprev (n - 1) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := by omega
      exact_mod_cast this
    rwa [hcast] at h1
  refine lonelyRunnerPosInt_W17Quartic_primeCert_uncond hn hr_hi1 hr_hi_le hprev cap hcap chains
    B_target B_scen pc facs hprime hfacs hB_cert hB_scen hcover hchains hD (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

end FlagshipUncond

/-! ## §8  Fast `decide +kernel` Smoke Tests -/

section SmokeTests

theorem smoke_etaVor2D_vals :
    etaVor2D 1 = 1 ∧ etaVor2D 2 = 16 / 27 ∧ etaVor2D 3 = 16 / 27 ∧ etaVor2D 4 = 256 / 729 := by
  decide +kernel

theorem smoke_checkT3wClosedQ_ok :
    checkT3wClosedQ 11 2 (1 / 12) = true ∧ checkT3wClosedQ 11 5 (1 / 12) = false := by
  decide +kernel

theorem smoke_checkRppColoopQuarticLevelBoundedQ_ok :
    checkRppColoopQuarticLevelBoundedQ 11 1 0 1 16 (1 / 60) (1 / 2) (13 / 10) ⟨[]⟩ = true := by
  decide +kernel

end SmokeTests

end LonelyRunner.QuarticFlagDispatch
