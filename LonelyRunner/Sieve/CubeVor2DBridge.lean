module

public import Mathlib
public import LonelyRunner.Sieve.CubeRootMetricW
public import LonelyRunner.Sieve.Voronoi2DPooling

@[expose] public section

/-!
# Universal (`∀ n`) Stacked `Mix(.60, 1/3)` + `2D-Block Voronoi` Bridge (`CubeVor2DBridge`)

Cleanly stacks the universal (`∀ n`) cube-root speed-weight metric
`LonelyRunner.CubeRootMetricW` (`q_cube(u) = 1 + (2/3) u^{1/3}`, `Q_max = 5/3`, `w_max = 3/5`,
two-sided `CubeGridPt`, pure-`ℕ` `rppPassTableFastWCubeQ`, `checkWCoverCube`) with the
universal (`∀ n`) 2D-Block Voronoi lattice rounding + `HKZ-3 (γ₃³ = 2)` pooling engine
`LonelyRunner.Voronoi2DPooling` (`voronoi2d_nearest_plane`, `dpVorPrefix`, `checkPoolVor2DNat`,
`checkCellRowVor2D`, optimal `ρ = 1` PAV lower envelope):

1. `theorem_G_T1_vor2d_cube_of_gs`: instantiates `Voronoi2DPooling.theorem_G_T1_voronoi2d_of_gs`
   under `speedWeightCube` (`1 ≤ speedWeightCube u ≤ 5/3 ≤ 2`).
2. `sectionBoundHoldsVor2D_of_projected_covol_directWCube`: connects a `Mix(.60, 1/3)` `DirectW`
   shape bound, `HKZ-3` (`3 t_i ≤ 4 t_{i+1}`, `t_i² ≤ 2 t_{i+1} t_{i+2}`), and 2D-Voronoi
   covering (`tVor j ≤ dpVorPrefix t j`) into `Voronoi2DPooling.SectionBoundHoldsVor2D`.
3. `lonelyRunnerPosInt_of_wcube_vor2d_tables`: universal (`∀ n`) pure-kernel end-to-end
   `LonelyRunnerPosInt n (1 / (n + 1))` closure from stacked `Mix(.60, 1/3) + 2D-Voronoi`
   `W`-interval tables (`checkWCoverCube`, `checkCellRowVor2D`, `checkPrimeCert`).

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, and zero `native_decide`.
-/

namespace LonelyRunner.CubeVor2DBridge

open scoped BigOperators Matrix
open LonelyRunner
open LonelyRunner.WeightedRounding
open LonelyRunner.Staged
open LonelyRunner.FlagGeometry
open LonelyRunner.LinearMetricW
open LonelyRunner.Hkz3Pooling
open LonelyRunner.GenumCapsExtra
open LonelyRunner.CubeRootMetricW
open LonelyRunner.Voronoi2DPooling

/-- **Theorem G (T1) under `Mix(.60, 1/3)` + 2D-Block Voronoi Rounding (`theorem_G_T1_vor2d_cube_of_gs`):**
Direct specialization of `Voronoi2DPooling.theorem_G_T1_voronoi2d_of_gs` to the cube-root speed
weight `q k = speedWeightCube (v k / v k₀)` (which satisfies `0 < q k ≤ 5/3 ≤ 2` everywhere). -/
theorem theorem_G_T1_vor2d_cube_of_gs {n j : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin j → (Fin n → ℤ))
    (V : Submodule ℝ (Fin n → ℝ))
    (hV : V = Submodule.span ℝ
      (insert (fun k => (v k : ℝ)) (Set.range fun i : Fin j => fun k => (z i k : ℝ))))
    (bStar : Fin j → (Fin n → ℝ))
    (hb_pos : ∀ i : Fin j,
      0 < wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (horth : ∀ ⦃i k : Fin j⦄, i < k →
      wInner (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin j,
      wProjOff (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
        (fun m => (v m : ℝ)) (fun m => (z k m : ℝ)) - bStar k ∈
        Submodule.span ℝ
          ((fun i => wProjOff (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
              (fun m => (v m : ℝ)) (fun m => (z i m : ℝ))) '' {i : Fin j | i < k}))
    (hgauss : ∀ (i : Fin j) (hi : i.1 + 1 < j),
      ∃ (r : ℤ) (μ : ℝ),
        wProjOff (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z ⟨i.1 + 1, hi⟩ m : ℝ)) -
          (r : ℝ) • wProjOff (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
            (fun m => (v m : ℝ)) (fun m => (z i m : ℝ)) -
          (bStar ⟨i.1 + 1, hi⟩ + μ • bStar i) ∈
        Submodule.span ℝ
          ((fun l => wProjOff (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
              (fun m => (v m : ℝ)) (fun m => (z l m : ℝ))) '' {l : Fin j | l < i}) ∧
        |μ| ≤ 1 / 2 ∧
        wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) ≤
          wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, hi⟩) +
            μ ^ 2 * wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
    (S : Finset (Fin n))
    {δ : ℝ} (hgδ : 1 / ((n : ℝ) + 1) ≤ δ)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          (δ - 1 / ((n : ℝ) + 1)) *
            Real.sqrt (speedWeightCube ((v k : ℝ) / (v k₀ : ℝ)) *
              leverageScore (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
                (fun _ => speedWeightCube_pos _)
                (V ⊓ wOrthogonal (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
                  (fun i => (v i : ℝ))) k) ≤ dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hS : S.Nonempty →
      Real.sqrt 2 * (δ - 1 / ((n : ℝ) + 1)) ≤ 1 / 2 - 1 / ((n : ℝ) + 1)) :
    4 * (δ - 1 / ((n : ℝ) + 1)) ^ 2 <
      dpVor (fun i : Fin j =>
        wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar i)) := by
  have hM_pos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv.1 k₀)
  have hq2 : ∀ k : Fin n, speedWeightCube ((v k : ℝ) / (v k₀ : ℝ)) ≤ 2 := fun k => by
    have hu1 : (v k : ℝ) / (v k₀ : ℝ) ≤ 1 :=
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax k))
    linarith [speedWeightCube_le_qMax hu1]
  exact theorem_G_T1_voronoi2d_of_gs hv
    (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
    (fun _ => speedWeightCube_pos _) hq2 z V hV bStar hb_pos horth hgs hgauss
    S hgδ hmargin hS

/-- **`Mix(.60, 1/3)` Direct-W `SectionBoundHoldsVor2D` Bridge:**
Connects `projected_covol_sq_eq_bordered`, `one_le_dual_gram_mul_tail_prod`, `det_gram_weighted_le`,
`Hkz3Pooling` (`3 t_i ≤ 4 t_{i+1}`, `t_i² ≤ 2 t_{i+1} t_{i+2}`), 2D-Block Voronoi prefix covering
(`tVor j ≤ dpVorPrefix t j`), and a `Mix(.60, 1/3)` `DirectW` shape bound directly into
`Voronoi2DPooling.SectionBoundHoldsVor2D v r m X tVor`. -/
theorem sectionBoundHoldsVor2D_of_projected_covol_directWCube {n r m : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n) (hmax : ∀ k, v k ≤ v k₀)
    (z : Fin (n - 1) → (Fin n → ℤ))
    (hdet : |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1)
    (bStar : Fin (n - 1) → (Fin n → ℝ))
    (horth : ∀ ⦃i k : Fin (n - 1)⦄, i < k →
      wInner (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar i) (bStar k) = 0)
    (hgs : ∀ k : Fin (n - 1),
      wProjOff (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
        (fun s => (v s : ℝ)) (fun s => (z k s : ℝ)) - bStar k ∈
        Submodule.span ℝ ((fun i =>
          wProjOff (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ)))
            (fun s => (v s : ℝ)) (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k}))
    (ht_kz : ∀ (i : Fin m) (h : i.val + 1 < m),
      3 * wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩) ≤
        4 * wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩))
    (ht_hkz3 : ∀ (i : Fin m) (h : i.val + 2 < m),
      (wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ^ 2 ≤
        2 * wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 1, by omega⟩) *
            wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1 + 2, by omega⟩))
    (tVor : Fin m → ℝ)
    (htVor : ∀ j : Fin m,
      tVor j ≤ dpVorPrefix (fun i : Fin m =>
        wNormSq (fun s => speedWeightCube ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) j)
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {X : ℚ} {H_directW D_cell twoR_sq : ℝ}
    (hX_pos : 0 < (X : ℝ)) (hH_pos : 0 < H_directW) (hD_nn : 0 ≤ D_cell)
    (htwoR_le : 4 * (n : ℝ) ^ 2 / H_directW ≤ twoR_sq)
    (hX_le : twoR_sq * D_cell ≤ (X : ℝ))
    (hH_directW : ∀ u' : Fin n → ℝ, u' ⟨0, hn⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) → Antitone u' →
      H_directW * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
        totalWCube u' * ∏ j : Fin (n - r), speedWeightCube (u' ⟨r + j.1, by omega⟩))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    SectionBoundHoldsVor2D v r m X tVor := by
  classical
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => -(v i : ℤ))
  have hσ_anti : ∀ i j : Fin n, i ≤ j → v (σ j) ≤ v (σ i) := by
    intro i j hij
    have hm := Tuple.monotone_sort (fun k : Fin n => -(v k : ℤ)) hij
    dsimp [σ] at hm ⊢; omega
  let i0 : Fin n := ⟨0, hn⟩
  have hv_max_eq : v (σ i0) = v k₀ := by
    apply le_antisymm (hmax (σ i0))
    simpa using hσ_anti i0 (σ.symm k₀) (Fin.mk_le_mk.mpr (Nat.zero_le _))
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  let u_orig : Fin n → ℝ := fun k => (v k : ℝ) / M
  let q_orig : Fin n → ℝ := fun k => speedWeightCube (u_orig k)
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => speedWeightCube (u i)
  let t : Fin m → ℝ := fun i => wNormSq q_orig (bStar ⟨i.1, by omega⟩)
  have hu0 : u i0 = 1 := by dsimp only [u, u_orig]; rw [hv_max_eq]; exact div_self hM_pos.ne'
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (σ i)))⟩
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeightCube_pos (u i)
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => speedWeightCube_pos (u_orig k)
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij =>
    speedWeightCube_mono (hu_anti hij)
  let A_orig : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
  let Hperm : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a (σ i) : ℝ)
  have hHperm_det : (Hperm * Hpermᵀ).det = (A_orig * A_origᵀ).det := by
    congr 1; ext a b
    simp only [Hperm, A_orig, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
    exact Equiv.sum_comp σ (fun k => (h a k : ℝ) * (h b k : ℝ))
  have hHperm_Qdet : ((Hperm * Matrix.diagonal q) * Hpermᵀ).det =
      ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det := by
    congr 1; ext a b; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∀ i : Fin n, (Hperm * Matrix.diagonal q) a i * Hpermᵀ i b =
        (h a (σ i) : ℝ) * q_orig (σ i) * (h b (σ i) : ℝ) := fun i => by
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    have hR : ∀ k : Fin n, (A_orig * Matrix.diagonal q_orig) a k * A_origᵀ k b =
        (h a k : ℝ) * q_orig k * (h b k : ℝ) := fun k => by
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]; rfl
    simp_rw [hL, hR]
    exact Equiv.sum_comp σ (fun k => (h a k : ℝ) * q_orig k * (h b k : ℝ))
  let Qmax : ℝ := ∏ i : Fin r, q ⟨i.1, by omega⟩
  have hQmax : ∀ I : Finset (Fin n), I.card = r → (∏ j ∈ I, q j) ≤ Qmax := by
    intro I hIcard
    let emb := I.orderEmbOfFin hIcard
    have hprod_I : (∏ j ∈ I, q j) = ∏ a : Fin r, q (emb a) := by
      rw [← Finset.prod_attach I]
      refine Finset.prod_bij (fun (x : {y // y ∈ I}) _ => (I.orderIsoOfFin hIcard).symm x)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => (I.orderIsoOfFin hIcard).symm.injective h)
        (fun a _ => ⟨I.orderIsoOfFin hIcard a, Finset.mem_univ _, by simp⟩)
        (fun x _ => by
          change q x.1 = q (((I.orderIsoOfFin hIcard) ((I.orderIsoOfFin hIcard).symm x)).1)
          simp)
    rw [hprod_I]; dsimp only [Qmax]
    refine Finset.prod_le_prod₀ (fun a _ => (hq_pos _).le) fun a _ => ?_
    have ha_le : (⟨a.1, by omega⟩ : Fin n) ≤ emb a := by
      have hmono : ∀ k : ℕ, ∀ hk : k < r, k ≤ (emb ⟨k, hk⟩).1 := by
        intro k; induction k with
        | zero => intro _; omega
        | succ k' ih =>
          intro hk
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
            (emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k'))))
      exact hmono a.1 a.2
    exact hq_anti _ _ ha_le
  have hCB := FlagGeometry.det_gram_weighted_le Hperm q (fun i => (hq_pos i).le) Qmax hQmax
  have hq_prod_split : (∏ i : Fin n, q i) = Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.1 < r) q
    rw [← hsplit]; congr 1
    · symm; refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · symm; refine Finset.prod_bij (fun j _ => ⟨r + j.1, by omega⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx => ⟨⟨x.1 - r, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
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
  have hQmax_pos : 0 < Qmax := Finset.prod_pos fun i _ => hq_pos _
  have hAQA_le : ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det ≤ Qmax * D_cell := by
    rw [← hHperm_Qdet]
    exact hCB.trans (mul_le_mul_of_nonneg_left (hHperm_det.symm ▸ hdetH_le) hQmax_pos.le)
  have h1_le_QDt : 1 ≤ Qmax * D_cell * ∏ l : Fin r, t_tail l :=
    htail.trans (mul_le_mul_of_nonneg_right hAQA_le htail_pos.le)
  have hu_perm_prod : (∏ i : Fin n, u i) = ∏ k : Fin n, u_orig k := Equiv.prod_comp σ u_orig
  have hq_perm_prod : (∏ i : Fin n, q i) = ∏ k : Fin n, q_orig k := Equiv.prod_comp σ q_orig
  have hW_perm : totalWCube u = ∑ k : Fin n, u_orig k ^ 2 / q_orig k := by
    unfold totalWCube rppWCube; exact Equiv.sum_comp σ (fun k => u_orig k ^ 2 / q_orig k)
  have hH_cert := hH_directW u hu0 hu_bounds hu_anti
  have hq_tail_nn : 0 ≤ totalWCube u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ :=
    mul_nonneg (Finset.sum_nonneg fun i _ => rppWCube_nonneg (u i))
      (Finset.prod_nonneg fun j _ => (hq_pos _).le)
  have hmain :
      H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    rw [← hu_perm_prod]
    calc H_directW * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
        ≤ totalWCube u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ := hH_cert
      _ ≤ (totalWCube u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) *
            (Qmax * D_cell * ∏ l : Fin r, t_tail l) := le_mul_of_one_le_right hq_tail_nn h1_le_QDt
      _ = D_cell * ((Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) * totalWCube u *
            ∏ l : Fin r, t_tail l) := by ring
      _ = D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by rw [← hq_prod_split, hq_perm_prod, hW_perm]
  have hcov := projected_covol_sq_eq_bordered hn q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs
  have hprod_split : (∏ i : Fin (n - 1), wNormSq q_orig (bStar i)) =
      (∏ i : Fin m, t i) * (∏ l : Fin r, t_tail l) := by
    have hsp := Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (n - 1) => i.1 < m) (fun i => wNormSq q_orig (bStar i))
    rw [← hsp]; congr 1
    · symm; refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · symm; refine Finset.prod_bij (fun l _ => ⟨m + l.1, by omega⟩)
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx => ⟨⟨x.1 - m, by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
  have hw_v_eq : wNormSq q_orig (fun k => (v k : ℝ)) =
      M ^ 2 * ∑ k : Fin n, u_orig k ^ 2 / q_orig k := by
    unfold wNormSq wInner; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by dsimp [u_orig]; field_simp [hM_pos.ne']
  have hv_prod_eq : (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) =
      M ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by
    have hvu : (∏ k : Fin n, (v k : ℝ)) = M ^ n * ∏ k : Fin n, u_orig k := by
      have : M ^ n = ∏ _k : Fin n, M := by simp
      rw [this, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => by dsimp [u_orig]; field_simp [hM_pos.ne']
    rw [hvu, Real.mul_rpow (pow_nonneg hM_pos.le n) (Finset.prod_nonneg fun k _ => by positivity),
        ← Real.rpow_natCast M n, ← Real.rpow_mul hM_pos.le,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrhs_nn : 0 ≤ D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
      ∏ l : Fin r, t_tail l) :=
    mul_nonneg hD_nn (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ => (hq_orig_pos k).le)
      (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq_orig_pos k).le)) htail_pos.le)
  have hbound :
      4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    have hmul := mul_le_mul_of_nonneg_left hmain
      (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2) hH_pos.le)
    have hlhs : (4 * (n : ℝ) ^ 2 / H_directW) *
        (H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) =
        4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by
      field_simp [hH_pos.ne']
    rw [hlhs] at hmul
    have h1 := hmul.trans (mul_le_mul_of_nonneg_right htwoR_le hrhs_nn)
    have hsub : 0 ≤ (∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l :=
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ => (hq_orig_pos k).le)
        (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq_orig_pos k).le)) htail_pos.le
    have h2 : twoR_sq * (D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l)) ≤
        (X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
      have : twoR_sq * (D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l)) =
          (twoR_sq * D_cell) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hX_le hsub
    exact h1.trans h2
  have hcovol :
      (∏ k : Fin n, (v k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (X : ℝ) * 1 / (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i) := by
    have ht_head_pos : 0 < ∏ i : Fin m, t i :=
      Finset.prod_pos fun i _ => hb_pos ⟨i.1, by omega⟩
    have hden_pos : 0 < 4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i := by positivity
    rw [le_div_iff₀ hden_pos, mul_one, hv_prod_eq]
    have hcov' : M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
        ∏ l : Fin r, t_tail l) * (∏ i : Fin m, t i) = 1 := by
      have h1 : (∏ i : Fin (n - 1), wNormSq q_orig (bStar i)) *
          (wNormSq q_orig (fun k => (v k : ℝ)) * ∏ k : Fin n, q_orig k) = 1 := by
        linarith [hcov]
      rw [hprod_split, hw_v_eq] at h1; linarith
    have hmul_b := mul_le_mul_of_nonneg_left hbound (sq_nonneg M)
    have hmul_c := mul_le_mul_of_nonneg_right hmul_b ht_head_pos.le
    calc M ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) *
            (4 * (n : ℝ) ^ 2 * ∏ i : Fin m, t i)
        = M ^ 2 * (4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) *
            (∏ i : Fin m, t i) := by ring
      _ ≤ M ^ 2 * ((X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l)) * (∏ i : Fin m, t i) := hmul_c
      _ = (X : ℝ) * (M ^ 2 * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) * (∏ i : Fin m, t i)) := by ring
      _ = (X : ℝ) := by rw [hcov', mul_one]
  exact sectionBoundHoldsVor2D_of_covol hn hmr v hv t
    (fun i => hb_pos ⟨i.1, by omega⟩) ht_kz ht_hkz3 tVor htVor hX_pos (by linarith) hcovol

/-- **Universal (`∀ n`) End-to-End `LonelyRunnerPosInt n (1 / (n + 1))` Deduction from Stacked
`Mix(.60, 1/3)` + `HKZ-3 (γ₃³ = 2)` + `2D-Block Voronoi` Tables (`lonelyRunnerPosInt_of_wcube_vor2d_tables`):**
Combines `CubeRootMetricW.checkWCoverCube` (`[3/5, 3n/5]` coverage of `totalWCube`),
`Voronoi2DPooling.checkCellRowVor2D` (`L^L` for `1 ≤ L ≤ 8` + `HKZ-3` for `9 ≤ L ≤ 16`),
and `LinearMetricW.checkPrimeCert` into a pure-kernel `LonelyRunnerPosInt` closure for arbitrary `n`. -/
theorem lonelyRunnerPosInt_of_wcube_vor2d_tables {n : ℕ} (hn : 0 < n)
    (tables₂ : List WIntervalCellsLinHkz3)
    (B_target B_scen : ℚ) (D : ℕ) (B_cert : ℚ) (primes : List ℕ)
    (m_c k_c c_c d_c modulus : ℕ)
    (hprime : checkPrimeCert D B_cert primes m_c k_c c_c d_c modulus = true)
    (hB_cert : B_target ≤ B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverCube n (tables₂.map fun t => (t.lo, t.hi)) = true)
    (htables₂_ok : ∀ t ∈ tables₂, t.rows.all (checkCellRowVor2D n B_scen) = true)
    (hD : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ,
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
        ∀ q ∈ primes.toFinset, q ∣ speedProd v)
    (S₂ : WIntervalCellsLinHkz3 → ℕ)
    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)
    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)
    (hcell₂ : ∀ t ∈ tables₂, ∀ v : Fin n → ℕ, ∀ k₀ : Fin n, (∀ i, v i ≤ v k₀) →
      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →
      (t.lo : ℝ) ≤ totalWCube (fun i => (v i : ℝ) / (v k₀ : ℝ)) →
      totalWCube (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →
      (∀ q ∈ primes.toFinset, q ∣ speedProd v) →
      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tVor : Fin c.1.m → ℝ),
        SectionBoundHoldsVor2D v c.1.r c.1.m c.1.X tVor ∧
        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tVor j) ∧
        (∀ s < S₂ t, (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) →
          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tVor j) →
          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tVor j))) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound D B_cert primes m_c k_c c_c d_c modulus hprime
  have hlog_gt : (B_target : ℝ) < Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hk₀_max i (Finset.mem_univ i)))⟩
  have hk₀_eq : u k₀ = 1 := div_self hM_pos.ne'
  have hW_bounds := totalWCube_bounds hu_bounds k₀ hk₀_eq
  rcases exists_mem_of_checkWCoverCube hcover hW_bounds.1 hW_bounds.2 with ⟨I, hI_map, hI_lo, hI_hi⟩
  rcases List.mem_map.mp hI_map with ⟨t, ht_mem, rfl⟩
  have hdiv_all : (D * ∏ q ∈ primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (D * ∏ q ∈ primes.toFinset, q : ℕ) ≤ speedProd v :=
    Nat.le_of_dvd hsp_pos hdiv_all
  have hmod_pos : (0 : ℝ) < ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv_all hsp_pos
  have hlog_ge : (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) := by
    have hlog_le : Real.log ((D * ∏ q ∈ primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
      Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
    linarith
  rcases hcell₂ t ht_mem v k₀ (fun i => hk₀_max i (Finset.mem_univ i)) hv hprim hI_lo hI_hi
    (hq v hv hprim) with ⟨c, tVor, hsec, hinit, hstep⟩
  have hfinal_sat : ∀ j : Fin c.1.m, (F₂_stage t (S₂ t) c j : ℝ) ≤ tVor j := by
    have hind : ∀ s ≤ S₂ t, ∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tVor j := by
      intro s
      induction s with
      | zero => intro _; exact hinit
      | succ s' ih =>
        intro hs
        exact hstep s' (by omega) hlog_ge (ih (by omega))
    exact hind (S₂ t) le_rfl
  rw [hF₂_end t c] at hfinal_sat
  have hrow_ok : checkCellRowVor2D n B_scen c.1 = true :=
    (List.all_eq_true.mp (htables₂_ok t ht_mem)) c.1 c.2
  have hlt_scen : Real.log (speedProd v : ℝ) < (B_scen : ℝ) :=
    log_speedProd_lt_of_checkCellRowVor2D hn v hsec hfinal_sat hrow_ok
  have hscen_le : (B_scen : ℝ) ≤ (B_target : ℝ) := Rat.cast_le.mpr hB_scen
  linarith

end LonelyRunner.CubeVor2DBridge
