module

public import LonelyRunner.Sieve.QuarticFlagDispatch

@[expose] public section

/-!
# Extended Pure-Kernel Flag-Dispatch Engine for `Mix(.50, 1/4)` (`QuarticFlagDispatchExt`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide`)
upgrade layer on top of `LonelyRunner.Sieve.QuarticFlagDispatch` adding the 3 pure-kernel
extensions from `ideas/AUDIT_sound_w17_bounds.md` (`846dcc0`) across ALL `n ≥ 3`:

1. **§1 `qC`-Aware Coloop `λ`-Shift `R++` Closure (`rpp_closure_of_coloopLambda_qC`):**
   Upgrades `ColoopLambdaShift.rpp_closure_of_coloopLambda` and
   `QuarticFlagDispatch.rpp_closure_of_checkRppColoopQuarticLevelBoundedQ` so any rank-1
   parallel class `C ⊆ (coloopSet V)ᶜ` carries the sharp per-class weight bound
   `∀ qC, (∀ k ∈ C, q k ≤ qC) → ¬ (√qC * R ≤ 1 / (C.card + 1) - 1 / (n + 1))` using the exact
   rounding radius `R ≤ √F_j / 2`, enabling `ρ`-coupled `T3w` directly at ANY rational `F_j`
   (without any `shiftDen` grid restriction!).
2. **§2 `rhoT3w` & `PddLadder` Stage-2 Witnesses at Arbitrary `etaSq`:**
   Ports `speedWeightQuartic_le_qC_of_share`, `checkPddLogCertQ`, `Stage2RhoT3wPddRow`,
   `Stage2LagrangePddBucket`, and `Stage2LagrangePddLadderRow` directly into pure-kernel
   `etaSq`-parameterized checkers (`checkStage2RhoT3wEtaQ`, `checkStage2RhoT3wPddRowEtaQ`,
   `checkPddLadderBucketsEtaQ`, `checkStage2LagrangePddLadderRowEtaQ`) and soundness theorems
   working identically for BOTH `etaSq = etaVor2D j = (16/27)^(j/2)` (`Vor2D`) AND `etaSq = 1`
   (un-pooled `HKZ-3`).
3. **§3 Un-Pooled `HKZ-3` (`etaSq = 1`) SectionBound, Stage-0 & Product Lower Bound:**
   Connects `QuarticHWEntry` (all 4 `DirectW`/`SchurW` × `Pos`/`Neg` variants) directly to
   `GenumCapsExtra.SectionBoundHoldsHkz3`, proves unconditional `(20/27) * flagFdelta n j 0 < ∑ t_l`
   (`flagFdelta_zero_div_Cpw_lt_sum_quartic`), and extracts `prod_lb_of_checkCellRowHkz3`.
4. **§4 Unified `QuarticPoolMode` (`.vor2D` | `.hkz3`), Optional Multi-Round Descending-`B`
   Ladders (`QuarticLadderRoundExt`), & Modular `WIntervalChainQuarticExt`:**
   Supports per-cell selection between `.vor2D` (`etaVor2D j`) and `.hkz3` (`etaSq = 1`),
   full `s ≤ min (j - 1) sMax` coloop-bounded `R++` (NEVER dropping `s = 0`), Stage-0
   `(20/27) * flagFdelta`, raised `r_hi` odd-Hadamard `overflowCell`, and modular
   `checkWIntervalChainQuarticExt_of_parts`.
5. **§5 Flagship Unconditional Endpoints (`∀ n ≥ 3`, ZERO `hcell`, ZERO `hcone`):**
   - `lonelyRunnerPosInt_W17QuarticExt_uncond`
   - `lonelyRunnerPosInt_W17QuarticExt_primeCert_uncond`
   - `lonelyRunnerPosInt_W17QuarticExt_primeCert_noImproper_uncond`
6. **§6 Fast `decide +kernel` Smoke Tests** exercising every new witness and mode.
-/

namespace LonelyRunner.QuarticFlagDispatchExt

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
open LonelyRunner.QuarticFlagDispatch

/-! ## §1  `qC`-Aware Coloop `λ`-Shift `R++` Closure (Enables `rhoT3w` at Exact `R ≤ √F_j / 2`) -/

section ColoopLambdaQC

/-- Helper: closure of a rank-1 subset `F ⊆ E` in `V` still has `matroidRank V C = 1`. -/
private theorem matroidRank_flat_eq_one_ext {n : ℕ} (V : Submodule ℝ (Fin n → ℝ))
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

/-- **`qC`-Aware Shifted Theorem G (T3w) (`theorem_G_T3w_coloopLambda_of_qC`):**
Upgrades `ColoopLambdaShift.theorem_G_T3w_coloopLambda` so that on the parallel class `C ⊆ Sᶜ`
we only need a per-class weight bound `∀ k ∈ C, q k ≤ qC` and `√qC * R ≤ ML - 1/(n+1)` using
the actual rounding radius `R` (not `R_δ`)! -/
theorem theorem_G_T3w_coloopLambda_of_qC {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S C : Finset (Fin n)) (hS_col : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (_hdisj : Disjoint S C) (hF_ne : Sᶜ.Nonempty)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hS0 : S = ∅ → lam = 0)
    {R R_δ ML qC : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (hqC : ∀ k ∈ C, q k ≤ qC)
    (hmargin : ∃ θ ∈ V,
      (∀ k, k ∉ S → k ∉ C →
        1 / ((n : ℝ) + 1) +
          R_δ * Real.sqrt (q k * shiftedLeverage q hq V (fun i => (v i : ℝ)) Sᶜ lam k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ C, ML ≤ dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hC : C.Nonempty → Real.sqrt qC * R ≤ ML - 1 / ((n : ℝ) + 1))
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
  set y : Fin n → ℝ := θ - fun k => (z k : ℝ)
  set y_perp : Fin n → ℝ := wProjOff q vR y
  set τ' : ℝ := wInner q y vR / wNormSq q vR + coloopShiftTime q vR Sᶜ lam y_perp
  have hsqrt_norm : Real.sqrt (wNormSq q y_perp) ≤ R := by
    calc Real.sqrt (wNormSq q y_perp) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hnorm
      _ = R := Real.sqrt_sq hR0
  have hround_shift := (shiftedRounding_projOff q hq V hvV hyV Sᶜ lam).2
  apply hv.2
  apply hasLR_of_exists_real_time
  refine ⟨τ', fun k => ?_⟩
  rw [← dist1_eq_distToInt]
  have herr_R : |y k - τ' * vR k| ≤
      R * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k) :=
    (hround_shift k).trans (mul_le_mul_of_nonneg_right hsqrt_norm (Real.sqrt_nonneg _))
  have herr_Rδ : |y k - τ' * vR k| ≤
      R_δ * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k) :=
    herr_R.trans (mul_le_mul_of_nonneg_right hRR (Real.sqrt_nonneg _))
  have hdist_y : dist1 (y k) = dist1 (θ k) := dist1_sub_int (θ k) (z k)
  have htri : dist1 (θ k) - |y k - τ' * vR k| ≤ dist1 (τ' * vR k) := by
    rw [← hdist_y]
    exact dist1_sub_le (y k) (τ' * vR k)
  by_cases hkS : k ∈ S
  · have hcol := hS k hkS
    have hon := hθ_S k hkS
    linarith
  · by_cases hkC : k ∈ C
    · have hkF : k ∈ Sᶜ := Finset.mem_compl.mpr hkS
      have hlev_le1 : shiftedLeverage q hq V vR Sᶜ lam k ≤ 1 :=
        shiftedLeverage_le_one_on_compl q hq V hvV S hS_col hWF hlam0 hlam1 hS0 hkF
      have hqh_le : q k * shiftedLeverage q hq V vR Sᶜ lam k ≤ qC := by
        calc q k * shiftedLeverage q hq V vR Sᶜ lam k
            ≤ q k * 1 := mul_le_mul_of_nonneg_left hlev_le1 (hq k).le
          _ = q k := mul_one _
          _ ≤ qC := hqC k hkC
      have hsqrt_le : Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k) ≤ Real.sqrt qC :=
        Real.sqrt_le_sqrt hqh_le
      have h1 : R * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k) ≤
          ML - 1 / ((n : ℝ) + 1) := by
        calc R * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k)
            ≤ R * Real.sqrt qC := mul_le_mul_of_nonneg_left hsqrt_le hR0
          _ = Real.sqrt qC * R := mul_comm _ _
          _ ≤ ML - 1 / ((n : ℝ) + 1) := hC ⟨k, hkC⟩
      have h2 := hθ_C k hkC
      linarith
    · have hoff := hθ_out k hkS hkC
      linarith

/-- Direct bridge from `TorusRpp.lemma_L3_plus_in_subspace` to `theorem_G_T3w_coloopLambda_of_qC`. -/
theorem theorem_G_T3w_coloopLambda_of_qC_L3_plus {n : ℕ} {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ i, 0 < q i)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun i => (v i : ℝ)) ∈ V)
    (S C : Finset (Fin n)) (hS_col : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V)
    (hdisj : Disjoint S C) (hF_ne : Sᶜ.Nonempty)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hS0 : S = ∅ → lam = 0)
    {k : ℕ} (hk : C.card = k) (hLRC : LRC k)
    (m : Fin n → ℕ) (hm_pos : ∀ i ∈ C, 0 < m i) (hm_inj : Set.InjOn m (C : Set (Fin n)))
    {d : ℝ} (hd : d ≠ 0) (hv_C : ∀ i ∈ C, (v i : ℝ) = d * (m i : ℝ))
    {R R_δ qC : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (hqC : ∀ i ∈ C, q i ≤ qC)
    (htorus : HasTorusMargins (contractSubspace V C)
      (fun i => if i ∈ C then 0 else
        shiftedFlagMargin q hq V (fun j => (v j : ℝ)) S lam (1 / ((n : ℝ) + 1)) R_δ i))
    (hC_bud : C.Nonempty → Real.sqrt qC * R ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1))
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
  refine theorem_G_T3w_coloopLambda_of_qC hv q hq V hvV S C hS_col hdisj hF_ne hlam0 hlam1 hS0
    hR0 hRR hqC ⟨θ, hθV, ?_, hθ_C, ?_⟩ hC_bud hS_bud hround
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

/-- **`qC`-Aware Universal Coloop `λ`-Shift `R++` Closure (`rpp_closure_of_coloopLambda_qC`):**
Upgrades `ColoopLambdaShift.rpp_closure_of_coloopLambda` so the returned rank-1 parallel class
`C ⊆ (coloopSet V)ᶜ` satisfies
`∀ qC : ℝ, (∀ k ∈ C, q k ≤ qC) → ¬ (Real.sqrt qC * R ≤ 1 / (C.card + 1) - 1 / (n + 1))`
for EVERY per-class upper bound `qC` (both standard `qC = Q_max` AND `ρ`-coupled `qC`!)
using the actual rounding radius `R`! -/
theorem rpp_closure_of_coloopLambda_qC {n j : ℕ}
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
      ∀ qC : ℝ, (∀ k ∈ C, q k ≤ qC) →
        ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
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
  rcases eq_or_lt_of_le hS_le_j with hSj | hS_lt_j
  · -- Case A: `S.card = j`, `C = Sᶜ`
    let C : Finset (Fin n) := Sᶜ
    have hC_card : C.card = n - j := by rw [Finset.card_compl, Fintype.card_fin, hSj]
    have hC_rk : matroidRank V C = 1 := by
      have hcol_rk := matroidRank_union_coloops V Finset.univ
      have hcompl : Finset.univ \ S = C := by ext i; simp [C]
      rw [hrk_univ, Finset.univ_inter, hcompl, hSj] at hcol_rk
      omega
    by_cases hC_ex : ∃ qC : ℝ, (∀ k ∈ C, q k ≤ qC) ∧ Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - g
    · exfalso
      rcases hC_ex with ⟨qC, hqC, hC_ok⟩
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
      have hv_inj := injective_of_counterexample_of_prev hprev hv
      exact theorem_G_T3w_coloopLambda_of_qC_L3_plus hv q hq V hvV S C hS_col
        disjoint_compl_right hF_ne le_rfl zero_le_one (fun _ => rfl) rfl hLRC
        v (fun i _ => hv.1 i) (fun a _ b _ h => hv_inj h) (d := 1) one_ne_zero
        (fun i _ => by simp) hR0 hRR hqC htorus_C (fun _ => hC_ok) hS_bud0 hround
    · exact ⟨C, disjoint_compl_right, by omega, by omega, hC_rk,
        fun qC hqC hle => hC_ex ⟨qC, hqC, hle⟩⟩
  · -- Case B: `S.card < j`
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
    · exfalso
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
    · push Not at hindep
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
      have hFC_and_rk := matroidRank_flat_eq_one_ext V F0 Sᶜ hF0_rk1 hF0_sub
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
      by_cases hC_ex : ∃ qC : ℝ, (∀ k ∈ C, q k ≤ qC) ∧ Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - g
      · exfalso
        rcases hC_ex with ⟨qC, hqC, hC_ok⟩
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
        have hv_inj := injective_of_counterexample_of_prev hprev hv
        exact theorem_G_T3w_coloopLambda_of_qC_L3_plus hv q hq V hvV S C hS_col hC_disj_S
          hF_ne hlam0 hlam1 hS0 rfl hLRC v (fun i _ => hv.1 i)
          (fun a _ b _ h => hv_inj h) (d := 1) one_ne_zero (fun i _ => by simp)
          hR0 hRR hqC htorus_C (fun _ => hC_ok) hS_bud hround
      · exact ⟨C, hC_disj_S, hC_card2, hC_card_le, hC_rk,
          fun qC hqC hle => hC_ex ⟨qC, hqC, hle⟩⟩

/-- **`qC`-Aware Support-Capped `R++` Closure under `Mix(.50, 1/4)`:**
Upgrades `QuarticFlagDispatch.rpp_closure_of_checkRppColoopQuarticLevelBoundedQ` to expose
the per-class `qC` refutation bound at the exact rounding radius `R`. -/
theorem rpp_closure_of_checkRppColoopQuarticLevelBoundedQ_qC {n j sMax M_H M : ℕ} (hM : 0 < M)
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
      ∀ qC : ℝ, (∀ k ∈ C, speedWeightQuartic ((v k : ℝ) / (v k₀ : ℝ)) ≤ qC) →
        ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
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
  refine rpp_closure_of_coloopLambda_qC hj1 hjn hprev hv q hq hq_le B_int V hV_intSpan hV_dim hvV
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

end ColoopLambdaQC

/-! ## §2  `rhoT3w` & `PddLadder` Stage-2 Checkers & Soundness (Arbitrary `etaSq`) -/

section Stage2ExtCheckers

/-- Per-class quartic speed-weight upper bound from a class-weight share upper bound `rho_hi`:
every `i ∈ C` has `rppWQuartic (u i) ≤ min (1/2) (rho_hi * W_hi)`, hence
`speedWeightQuartic (u i) ≤ qQuarticOfWUpQ M (min (1/2) (rho_hi * W_hi))`. -/
theorem speedWeightQuartic_le_qC_of_share {n M : ℕ} (hM : 0 < M)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {C : Finset (Fin n)} {W_hi rho_hi : ℚ}
    (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (hρ_le : classWeightShareQuartic u C ≤ (rho_hi : ℝ))
    (hρ_nn : (0 : ℚ) ≤ rho_hi) :
    ∀ i ∈ C, speedWeightQuartic (u i) ≤
      (qQuarticOfWUpQ M (min (1 / 2 : ℚ) (rho_hi * W_hi)) : ℝ) := by
  intro i hi
  have hW_pos_R : 0 < totalWQuartic u := by
    have hsingle : rppWQuartic (u i) ≤ totalWQuartic u :=
      Finset.single_le_sum (fun j _ => rppWQuartic_nonneg (u j)) (Finset.mem_univ i)
    have hwi_pos : 0 < rppWQuartic (u i) := by
      unfold rppWQuartic
      exact div_pos (sq_pos_of_pos (hu i).1) (speedWeightQuartic_pos (u i))
    linarith
  have hsum_le : ∑ s ∈ C, rppWQuartic (u s) ≤ (rho_hi : ℝ) * (W_hi : ℝ) := by
    have h1 : (∑ s ∈ C, rppWQuartic (u s)) / totalWQuartic u ≤ (rho_hi : ℝ) := hρ_le
    have h2 : ∑ s ∈ C, rppWQuartic (u s) ≤ (rho_hi : ℝ) * totalWQuartic u :=
      (div_le_iff₀ hW_pos_R).mp h1
    exact h2.trans (mul_le_mul_of_nonneg_left hW_hi (by exact_mod_cast hρ_nn))
  have hwi_le_sum : rppWQuartic (u i) ≤ ∑ s ∈ C, rppWQuartic (u s) :=
    Finset.single_le_sum (fun s _ => rppWQuartic_nonneg (u s)) hi
  have hwi_le_half : rppWQuartic (u i) ≤ (1 / 2 : ℝ) :=
    (rppWQuartic_bounds (hu i).1.le (hu i).2).2
  set wCap : ℚ := min (1 / 2 : ℚ) (rho_hi * W_hi)
  have hwi_le_cap : rppWQuartic (u i) ≤ (wCap : ℝ) := by
    rw [show (wCap : ℝ) = min ((1 / 2 : ℚ) : ℝ) ((rho_hi * W_hi : ℚ) : ℝ) by simp [wCap]]
    push_cast
    exact le_min hwi_le_half (hwi_le_sum.trans hsum_le)
  have ht0 : 0 ≤ qdrtPos (u i) := (qdrtPos_pos (hu i).1).le
  have ht1 : qdrtPos (u i) ≤ 1 := (qdrtPos_mono (hu i).2).trans_eq qdrtPos_one
  rw [speedWeightQuartic_eq_T_qdrt (u i)]
  rw [rppWQuartic_eq_rppWQuarticT (hu i).1.le] at hwi_le_cap
  exact speedWeightQuarticT_le_qQuarticOfWUpQ hM ht0 ht1 hwi_le_cap

/-- Standard `Q_max = 2` `T3w` check directly from `F_j` (`R^2 ≤ F_j / 4`):
`√2 * R ≤ 1/(k+1) - 1/(n+1)` follows from `F_j ≤ 2 * (1/(k+1) - 1/(n+1))^2`. -/
def checkT3wFjClosedQ (n k : ℕ) (Fj : ℚ) : Bool :=
  decide (0 ≤ Fj ∧ k ≤ n ∧
    Fj ≤ 2 * (1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1)) ^ 2)

theorem t3w_fj_closed_of_check {n k : ℕ} {Fj : ℚ} {R : ℝ}
    (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hchk : checkT3wFjClosedQ n k Fj = true) :
    Real.sqrt 2 * R ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
  unfold checkT3wFjClosedQ at hchk
  rcases decide_eq_true_eq.mp hchk with ⟨_, hkn, hsqQ⟩
  have hsqR : (Real.sqrt 2 * R) ^ 2 ≤ (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h := Rat.cast_le (K := ℝ).mpr hsqQ
    push_cast at h
    linarith
  have hlhs_nn : 0 ≤ Real.sqrt 2 * R := mul_nonneg (Real.sqrt_nonneg _) hR0
  have hrhs_nn : 0 ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkn 1
    have := one_div_le_one_div_of_le hk_pos hle
    linarith
  nlinarith [sq_nonneg (Real.sqrt 2 * R - (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)))]

/-- Pure-rational `ρ`-coupled `T3w` checker at arbitrary `etaSq : ℚ` (`etaVor2D j` or `1`)
and arbitrary rational `Fj` (`R^2 ≤ Fj / 4`):
verifies `qC * Fj ≤ 4 * (1/(k+1) - 1/(n+1))^2`, i.e. `√qC * (√Fj / 2) ≤ 1/(k+1) - 1/(n+1)`. -/
def checkStage2RhoT3wEtaQ (n k j M dCap : ℕ) (W_hi Fj etaSq : ℚ) : Bool :=
  let th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  let wCap : ℚ := min (1 / 2 : ℚ) ((dCap : ℚ) ^ 2 * th2 * W_hi)
  let qC : ℚ := qQuarticOfWUpQ M wCap
  decide (1 ≤ j ∧ 2 ≤ k ∧ k < n ∧ 1 ≤ dCap ∧ 0 < M ∧ 0 ≤ Fj ∧ 0 ≤ th2 ∧ 0 < W_hi ∧
    qC * Fj ≤ 4 * (1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1)) ^ 2)

/-- Soundness of `checkStage2RhoT3wEtaQ` for ANY `etaSq : ℚ` (`etaVor2D j` or `1`). -/
theorem stage2_rhoT3w_eta_closed {n k j M dCap : ℕ}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_hi Fj etaSq : ℚ} {R : ℝ}
    (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hd_le : C.gcd v ≤ dCap)
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hnot_qC : ∀ qC : ℝ, (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ qC) →
      ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hchk : checkStage2RhoT3wEtaQ n k j M dCap W_hi Fj etaSq = true) :
    False := by
  unfold checkStage2RhoT3wEtaQ at hchk
  rcases decide_eq_true_eq.mp hchk with ⟨_, _, hkn, _, hM_pos, _, hth_nnQ, _, hsqQ⟩
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax i)⟩
  set th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  set rho_hi : ℚ := (dCap : ℚ) ^ 2 * th2
  set qC : ℚ := qQuarticOfWUpQ M (min (1 / 2 : ℚ) (rho_hi * W_hi))
  have hth_nn : (0 : ℝ) ≤ (th2 : ℝ) := by exact_mod_cast hth_nnQ
  have hρ_nn : (0 : ℚ) ≤ rho_hi := mul_nonneg (sq_nonneg _) hth_nnQ
  have hd_sq_le : ((C.gcd v : ℕ) : ℝ) ^ 2 ≤ (dCap : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd_le) 2
  have hρ_le : classWeightShareQuartic u C ≤ (rho_hi : ℝ) := by
    dsimp only [rho_hi]; push_cast
    exact hshare.trans (mul_le_mul_of_nonneg_right hd_sq_le hth_nn)
  have hqC_le : ∀ i ∈ C, speedWeightQuartic (u i) ≤ (qC : ℝ) :=
    speedWeightQuartic_le_qC_of_share hM_pos hu hW_hi hρ_le hρ_nn
  have hqC_nn : (0 : ℝ) ≤ (qC : ℝ) := by exact_mod_cast (qQuarticOfWUpQ_pos M _).le
  have hsqR : (Real.sqrt (qC : ℝ) * R) ^ 2 ≤ (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hqC_nn]
    have h1 : (qC : ℝ) * R ^ 2 ≤ (qC : ℝ) * ((Fj : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hR_sq hqC_nn
    have h2 : (qC : ℝ) * (Fj : ℝ) ≤ 4 * (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hsqQ
      push_cast at h
      exact h
    linarith
  have hlhs_nn : 0 ≤ Real.sqrt (qC : ℝ) * R := mul_nonneg (Real.sqrt_nonneg _) hR0
  have hrhs_nn : 0 ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkn.le 1
    have := one_div_le_one_div_of_le hk_pos hle
    linarith
  have hmargin : Real.sqrt (qC : ℝ) * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
    rw [hk_eq]
    nlinarith [sq_nonneg (Real.sqrt (qC : ℝ) * R - (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)))]
  exact hnot_qC (qC : ℝ) hqC_le hmargin

/-- Pure-rational Silver Lemma 3.1 PDD log-lower-bound certificate checker:
verifies `bThresh < log (gVal^(k - 1) * N_Q * pddBonusList facs k)`. -/
def checkPddLogCertQ (k N_Q : ℕ) (facs : List (ℕ × ℕ)) (gVal : ℕ) (bThresh : ℚ)
    (m_c k_c c_c d_c : ℕ) : Bool :=
  let pddN : ℕ := gVal ^ (k - 1) * N_Q * pddBonusList facs k
  decide (2 ≤ k ∧ 1 ≤ gVal ∧ 0 < d_c ∧ 0 < pddN) &&
  decide (bThresh + ((k_c * c_c : ℕ) : ℚ) / (d_c : ℚ) ≤ (m_c : ℚ)) &&
  decide (13591409143 ^ m_c * d_c ^ k_c <
    pddN * 5000000000 ^ m_c * (c_c + d_c) ^ k_c)

/-- Soundness of `checkPddLogCertQ`: `gVal ≤ C.gcd v` implies `bThresh < log (speedProd v)`. -/
theorem pdd_log_gt_of_checkPddLogCertQ {n k D N_Q gVal m_c k_c c_c d_c : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : ∏ q ∈ Q, q = N_Q)
    (facs : List (ℕ × ℕ)) (hfacs : checkDvdFacs D facs = true)
    (hdvd : D * (∏ q ∈ Q, q) ∣ speedProd v)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {bThresh : ℚ} (hd_ge : gVal ≤ C.gcd v)
    (hchk : checkPddLogCertQ k N_Q facs gVal bThresh m_c k_c c_c d_c = true) :
    (bThresh : ℝ) < Real.log (speedProd v : ℝ) := by
  unfold checkPddLogCertQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hk2, hg1, hdc_pos, hpddN_pos⟩, hB_le⟩, hpow_lt⟩
  have hD1 : 1 ≤ D := (checkDvdFacs_sound hfacs).1
  have hd1 : 1 ≤ C.gcd v := by omega
  have hbonus_eq : pddBonusProd D C.card = pddBonusList facs k := by
    rw [hk_eq]; exact pddBonusProd_eq_of_facs hfacs k
  have hpdd_log := pdd_log_speedProd v hv D hD1 Q hQ hdvd (C.gcd v) hd1 C
    (fun i hi => Finset.gcd_dvd hi) (by omega)
  rw [hNQ, hbonus_eq, hk_eq] at hpdd_log
  have hlog_pddN : (bThresh : ℝ) < Real.log ((gVal ^ (k - 1) * N_Q * pddBonusList facs k : ℕ) : ℝ) := by
    have h1 := log_rat_gt_of_cert_sub_lin m_c k_c c_c d_c
      (gVal ^ (k - 1) * N_Q * pddBonusList facs k) 1 bThresh hdc_pos hpddN_pos one_pos
      hB_le (by simpa using hpow_lt)
    simpa using h1
  have hg_pos : (0 : ℝ) < (gVal : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNB_pos : (0 : ℕ) < N_Q * pddBonusList facs k := by
    rcases Nat.eq_zero_or_pos (N_Q * pddBonusList facs k) with h0 | hp
    · rw [mul_assoc, h0, mul_zero] at hpddN_pos; omega
    · exact hp
  have hNB_ne : ((N_Q * pddBonusList facs k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNB_pos.ne'
  have hg_ne : ((gVal ^ (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hlog_split :
      Real.log ((gVal ^ (k - 1) * N_Q * pddBonusList facs k : ℕ) : ℝ) =
      Real.log ((N_Q * pddBonusList facs k : ℕ) : ℝ) + ((k : ℝ) - 1) * Real.log (gVal : ℝ) := by
    have heq : gVal ^ (k - 1) * N_Q * pddBonusList facs k =
        (N_Q * pddBonusList facs k) * gVal ^ (k - 1) := by ring
    rw [heq, Nat.cast_mul, Real.log_mul hNB_ne hg_ne, Nat.cast_pow, Real.log_pow,
      Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  have hlog_mono : ((k : ℝ) - 1) * Real.log (gVal : ℝ) ≤
      ((k : ℝ) - 1) * Real.log ((C.gcd v : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hg_pos (by exact_mod_cast hd_ge))
      (by have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2; linarith)
  linarith

/-- Witness for `ρ`-coupled `T3w` combined with a Silver Lemma 3.1 PDD upper cutoff `Gp`:
`C.gcd v ≥ Gp` contradicts `log (speedProd v) < B0`, and `C.gcd v ≤ Gp - 1` closes via `rhoT3w`. -/
structure Stage2RhoT3wPddRow where
  Gp : ℕ
  m_c : ℕ
  k_c : ℕ
  c_c : ℕ
  d_c : ℕ
  deriving DecidableEq, Repr

/-- Pure-rational `rhoT3w` + PDD checker at arbitrary `etaSq : ℚ`. -/
def checkStage2RhoT3wPddRowEtaQ (n k j M N_Q : ℕ) (facs : List (ℕ × ℕ))
    (W_hi Fj etaSq B0 : ℚ) (row : Stage2RhoT3wPddRow) : Bool :=
  decide (2 ≤ row.Gp) &&
  checkPddLogCertQ k N_Q facs row.Gp B0 row.m_c row.k_c row.c_c row.d_c &&
  checkStage2RhoT3wEtaQ n k j M (row.Gp - 1) W_hi Fj etaSq

/-- Soundness of `checkStage2RhoT3wPddRowEtaQ` for ANY `etaSq : ℚ`. -/
theorem stage2_rhoT3w_pdd_eta_closed {n k j M D N_Q : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : ∏ q ∈ Q, q = N_Q)
    (facs : List (ℕ × ℕ)) (hfacs : checkDvdFacs D facs = true)
    (hdvd : D * (∏ q ∈ Q, q) ∣ speedProd v)
    (C : Finset (Fin n)) (hk_eq : C.card = k)
    {W_hi Fj etaSq B0 : ℚ} {R : ℝ} {row : Stage2RhoT3wPddRow}
    (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hnot_qC : ∀ qC : ℝ, (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ qC) →
      ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hchk : checkStage2RhoT3wPddRowEtaQ n k j M N_Q facs W_hi Fj etaSq B0 row = true) :
    False := by
  unfold checkStage2RhoT3wPddRowEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hGp2, hpdd_ok⟩, hrho_ok⟩
  by_cases hge : row.Gp ≤ C.gcd v
  · have hlt := pdd_log_gt_of_checkPddLogCertQ v hv Q hQ hNQ facs hfacs hdvd C hk_eq hge hpdd_ok
    linarith
  · exact stage2_rhoT3w_eta_closed hv k₀ hmax C hk_eq hR0 hR_sq hW_hi (by omega)
      hshare hnot_qC hrho_ok

/-- Soundness of `QuarticFlagDispatch.checkStage2LagrangePddRowEtaQ` for ANY `etaSq : ℚ`. -/
theorem stage2_lagrange_pdd_eta_closed {n k r m j M D N_Q : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : ∏ q ∈ Q, q = N_Q)
    (facs : List (ℕ × ℕ)) (hfacs : checkDvdFacs D facs = true)
    (hdvd : D * (∏ q ∈ Q, q) ∣ speedProd v)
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
    {W_lo W_hi Fj etaSq B0 B_lower : ℚ} {D_cell : ℝ} {row : Stage2LagrangePddRow}
    (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangePddRowEtaQ n k r j M N_Q facs W_lo W_hi Fj etaSq B0 B_lower row = true) :
    False := by
  unfold checkStage2LagrangePddRowEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hk2, hGp2, hdc_pos, hpddN_pos, hth_nn, hlag_pos, hlam_pos⟩, hB0_le⟩, hpow_lt⟩,
    hsplits⟩, hcert⟩
  by_cases hge : row.Gp ≤ C.gcd v
  · have hcert_pdd : checkPddLogCertQ k N_Q facs row.Gp B0 row.m_c row.k_c row.c_c row.d_c = true := by
      unfold checkPddLogCertQ
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hk2, by omega, hdc_pos, hpddN_pos⟩, hB0_le⟩, hpow_lt⟩
    have hlt := pdd_log_gt_of_checkPddLogCertQ v hv Q hQ hNQ facs hfacs hdvd C hk_eq hge hcert_pdd
    linarith
  · have hrow_chk : checkStage2LagrangeDmaxRowEtaQ n k r j M (row.Gp - 1) W_lo W_hi Fj etaSq B_lower
        ⟨row.lagBound, row.isSharp, row.splitCerts, row.lamHi, row.uCert⟩ = true := by
      unfold checkStage2LagrangeDmaxRowEtaQ
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hth_nn, hlag_pos, hlam_pos⟩, hsplits⟩, hcert⟩
    exact stage2_lagrange_dmax_eta_closed hn hmr v hv k₀ hmax z hdet bStar horth hgs
      h hh_li hh_v hh_z C hk_eq hD_nn hdetH_le hW_lo hW_hi (by omega) hshare hlam_le hlog_lb hrow_chk

/-- Single dyadic GCD bucket `[dLo, dHi]` inside a multi-bucket PDD ladder:
proves `bLower < log(speedProd v)` (from `dLo ≤ C.gcd v` via PDD, or `bLower ≤ B_lower` when
`dLo ≤ 1`) and closes `C.gcd v ≤ dHi` via Lagrange against `bLower`. -/
structure Stage2LagrangePddBucket where
  dLo : ℕ
  dHi : ℕ
  bLower : ℚ
  m_c : ℕ
  k_c : ℕ
  c_c : ℕ
  d_c : ℕ
  lagBound : ℚ
  isSharp : Bool
  splitCerts : List Stage2LagrangeSplitCert
  lamHi : ℚ
  uCert : RatLogCert
  deriving DecidableEq, Repr

/-- Multi-bucket dyadic PDD ladder witness covering `1 ≤ C.gcd v < gTop`, with top cutoff
`C.gcd v ≥ gTop` ruled out either by `subsetDmaxTable n` (`topPdd = none`) or PDD (`topPdd = some`). -/
structure Stage2LagrangePddLadderRow where
  gTop : ℕ
  topPdd : Option (ℕ × ℕ × ℕ × ℕ)
  buckets : List Stage2LagrangePddBucket
  deriving DecidableEq, Repr

/-- Pure-rational bucket-chain verifier for `Stage2LagrangePddLadderRow` at arbitrary `etaSq : ℚ`. -/
def checkPddLadderBucketsEtaQ (n k r j M N_Q : ℕ) (facs : List (ℕ × ℕ))
    (W_lo W_hi Fj etaSq B_lower : ℚ) (curD gTop : ℕ) : List Stage2LagrangePddBucket → Bool
  | [] => decide (gTop ≤ curD)
  | b :: rest =>
    let th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
    let rho_hi : ℚ := (b.dHi : ℚ) ^ 2 * th2
    let xU : ℚ := b.lagBound * b.lamHi ^ n
    let pddOk : Bool :=
      if b.dLo ≤ 1 then decide (b.bLower ≤ B_lower)
      else checkPddLogCertQ k N_Q facs b.dLo b.bLower b.m_c b.k_c b.c_c b.d_c
    decide (b.dLo ≤ curD ∧ curD ≤ b.dHi ∧ 0 ≤ th2 ∧ 0 < b.lagBound ∧ 0 < b.lamHi) &&
    pddOk &&
    checkStage2LagrangeSplitsQ n k r W_lo W_hi rho_hi b.isSharp b.lagBound b.splitCerts &&
    checkRatLogCert 1 xU b.bLower b.uCert &&
    checkPddLadderBucketsEtaQ n k r j M N_Q facs W_lo W_hi Fj etaSq B_lower (b.dHi + 1) gTop rest

/-- Pure-rational verifier for `Stage2LagrangePddLadderRow` at arbitrary `etaSq : ℚ`. -/
def checkStage2LagrangePddLadderRowEtaQ (n k r j M N_Q : ℕ) (facs : List (ℕ × ℕ))
    (W_lo W_hi Fj etaSq B0 B_lower : ℚ) (row : Stage2LagrangePddLadderRow) : Bool :=
  let topOk : Bool := match row.topPdd with
    | none => decide (11 ≤ n ∧ n ≤ 20 ∧ 1 ≤ k ∧ k ≤ n ∧
        n - k < (subsetDmaxTable n).length ∧
        row.gTop = (subsetDmaxTable n).getD (n - k) 1 + 1)
    | some (mT, kT, cT, dT) => checkPddLogCertQ k N_Q facs row.gTop B0 mT kT cT dT
  decide (2 ≤ k ∧ 2 ≤ row.gTop) && topOk &&
  checkPddLadderBucketsEtaQ n k r j M N_Q facs W_lo W_hi Fj etaSq B_lower 1 row.gTop row.buckets

theorem exists_bucket_of_checkPddLadderBucketsEtaQ {n k r j M N_Q : ℕ} {facs : List (ℕ × ℕ)}
    {W_lo W_hi Fj etaSq B_lower : ℚ} :
    ∀ {buckets : List Stage2LagrangePddBucket} {curD gTop d : ℕ},
      curD ≤ d → d < gTop →
      checkPddLadderBucketsEtaQ n k r j M N_Q facs W_lo W_hi Fj etaSq B_lower curD gTop buckets = true →
      ∃ b ∈ buckets, b.dLo ≤ d ∧ d ≤ b.dHi ∧
        (if b.dLo ≤ 1 then b.bLower ≤ B_lower
          else checkPddLogCertQ k N_Q facs b.dLo b.bLower b.m_c b.k_c b.c_c b.d_c = true) ∧
        checkStage2LagrangeDmaxRowEtaQ n k r j M b.dHi W_lo W_hi Fj etaSq b.bLower
          ⟨b.lagBound, b.isSharp, b.splitCerts, b.lamHi, b.uCert⟩ = true
  | [], curD, gTop, d, hd_lo, hd_hi, hchk => by
    unfold checkPddLadderBucketsEtaQ at hchk
    simp only [decide_eq_true_eq] at hchk
    omega
  | b :: rest, curD, gTop, d, hd_lo, hd_hi, hchk => by
    unfold checkPddLadderBucketsEtaQ at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hdlo_le, _, hth_nn, hlag_pos, hlam_pos⟩, hpdd_ok⟩, hsplits⟩, hcert⟩, hrest⟩
    by_cases hle : d ≤ b.dHi
    · refine ⟨b, List.mem_cons_self, le_trans hdlo_le hd_lo, hle, ?_, ?_⟩
      · by_cases h1 : b.dLo ≤ 1
        · simp only [h1, ↓reduceIte] at hpdd_ok ⊢
          exact of_decide_eq_true hpdd_ok
        · simp only [h1, ↓reduceIte] at hpdd_ok ⊢
          exact hpdd_ok
      · unfold checkStage2LagrangeDmaxRowEtaQ
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨hth_nn, hlag_pos, hlam_pos⟩, hsplits⟩, hcert⟩
    · rcases exists_bucket_of_checkPddLadderBucketsEtaQ (by omega) hd_hi hrest with
        ⟨b', hb', h1, h2, h3, h4⟩
      exact ⟨b', List.mem_cons_of_mem _ hb', h1, h2, h3, h4⟩

/-- Soundness of `checkStage2LagrangePddLadderRowEtaQ` for ANY `etaSq : ℚ` (`etaVor2D j` or `1`). -/
theorem stage2_lagrange_pddLadder_eta_closed {n k r m j M D N_Q : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (hprev : ∀ m' < n, LonelyRunnerPosInt m' ((1 : ℝ) / (m' + 1)))
    (v : Fin n → ℕ) (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : ∏ q ∈ Q, q = N_Q)
    (facs : List (ℕ × ℕ)) (hfacs : checkDvdFacs D facs = true)
    (hdvd : D * (∏ q ∈ Q, q) ∣ speedProd v)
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
    {W_lo W_hi Fj etaSq B0 B_lower : ℚ} {D_cell : ℝ} {row : Stage2LagrangePddLadderRow}
    (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hlam_all : ∀ b ∈ row.buckets, D_cell / (∏ i : Fin m, wNormSq
      (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩)) ≤ (b.lamHi : ℝ))
    (hprior : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangePddLadderRowEtaQ n k r j M N_Q facs W_lo W_hi Fj etaSq B0 B_lower row = true) :
    False := by
  unfold checkStage2LagrangePddLadderRowEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hk2, _⟩, htop_ok⟩, hbuckets⟩
  by_cases hge : row.gTop ≤ C.gcd v
  · cases htp : row.topPdd with
    | none =>
      rw [htp] at htop_ok
      rcases decide_eq_true_eq.mp htop_ok with ⟨hn11, hn20, hk1, hkn, he_lt, hgTop_eq⟩
      have hdle : C.gcd v ≤ (subsetDmaxTable n).getD (n - k) 1 :=
        gcd_le_subsetDmax_n hn11 hn20 hprev hv.1 hprim hv.2 (n - k) he_lt C (by omega) (C.gcd v)
          (fun i hi => Finset.gcd_dvd hi)
      omega
    | some tc =>
      rcases tc with ⟨mT, kT, cT, dT⟩
      rw [htp] at htop_ok
      have hlt := pdd_log_gt_of_checkPddLogCertQ v hv.1 Q hQ hNQ facs hfacs hdvd C hk_eq hge htop_ok
      linarith
  · have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
    have hd_pos : 1 ≤ C.gcd v := by
      rcases hC_ne with ⟨i₀, hi₀⟩
      exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hi₀) (hv.1 i₀)
    rcases exists_bucket_of_checkPddLadderBucketsEtaQ hd_pos (by omega) hbuckets with
      ⟨b, hb_mem, hdlo_le, hdhi_ge, hpdd_ok, hdrow_ok⟩
    have hb_lb : (b.bLower : ℝ) ≤ Real.log (speedProd v : ℝ) := by
      by_cases h1 : b.dLo ≤ 1
      · simp only [h1, ↓reduceIte] at hpdd_ok
        exact (Rat.cast_le (K := ℝ).mpr hpdd_ok).trans hlog_lb
      · simp only [h1, ↓reduceIte] at hpdd_ok
        exact (pdd_log_gt_of_checkPddLogCertQ v hv.1 Q hQ hNQ facs hfacs hdvd C hk_eq
          hdlo_le hpdd_ok).le
    let drow : Stage2LagrangeDmaxRow := ⟨b.lagBound, b.isSharp, b.splitCerts, b.lamHi, b.uCert⟩
    exact stage2_lagrange_dmax_eta_closed (row := drow) hn hmr v hv.1 k₀ hmax z hdet bStar horth hgs
      h hh_li hh_v hh_z C hk_eq hD_nn hdetH_le hW_lo hW_hi hdhi_ge hshare
      (hlam_all b hb_mem) hb_lb hdrow_ok

end Stage2ExtCheckers

/-! ## §3  Un-Pooled `HKZ-3` (`etaSq = 1`) SectionBound, Stage-0, and Product Lower Bound -/

section Hkz3QuarticTrack

/-- Shared covolume-to-`SectionBoundHoldsHkz3` core used by both DirectW and SchurW `Mix(.50, 1/4)`. -/
private theorem sectionBoundHoldsHkz3_of_main_bound {n r m : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ k, 0 < v k) (k₀ : Fin n)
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
    (tSum : Fin m → ℝ)
    (htSum : ∀ j : Fin m,
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    {X : ℚ} {H_val D_cell : ℝ}
    (hX_pos : 0 < (X : ℝ)) (hH_pos : 0 < H_val) (_hD_nn : 0 ≤ D_cell)
    (hX_le : (4 * (n : ℝ) ^ 2 / H_val) * D_cell ≤ (X : ℝ))
    (hmain :
      let u_orig : Fin n → ℝ := fun k => (v k : ℝ) / (v k₀ : ℝ)
      let q_orig : Fin n → ℝ := fun k => speedWeightQuartic (u_orig k)
      let t_tail : Fin r → ℝ := fun l => wNormSq q_orig (bStar ⟨m + l.1, by omega⟩)
      H_val * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l)) :
    SectionBoundHoldsHkz3 v r m X tSum := by
  set M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv k₀)
  let u_orig : Fin n → ℝ := fun k => (v k : ℝ) / M
  let q_orig : Fin n → ℝ := fun k => speedWeightQuartic (u_orig k)
  let t : Fin m → ℝ := fun i => wNormSq q_orig (bStar ⟨i.1, by omega⟩)
  let t_tail : Fin r → ℝ := fun l => wNormSq q_orig (bStar ⟨m + l.1, by omega⟩)
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => speedWeightQuartic_pos (u_orig k)
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q_orig (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q_orig hq_orig_pos (fun k => (v k : ℝ))
      z hdet bStar horth hgs
  have htail_pos : 0 < ∏ l : Fin r, t_tail l :=
    Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩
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
  have hsub_nn : 0 ≤ (∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
      ∏ l : Fin r, t_tail l :=
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ => (hq_orig_pos k).le)
      (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hq_orig_pos k).le)) htail_pos.le
  have hbound :
      4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    have hmul := mul_le_mul_of_nonneg_left hmain
      (div_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2) hH_pos.le)
    have hlhs : (4 * (n : ℝ) ^ 2 / H_val) *
        (H_val * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ))) =
        4 * (n : ℝ) ^ 2 * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) := by
      field_simp [hH_pos.ne']
    rw [hlhs] at hmul
    have h2 : (4 * (n : ℝ) ^ 2 / H_val) * (D_cell * ((∏ k : Fin n, q_orig k) *
        (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l)) ≤
        (X : ℝ) * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
      have : (4 * (n : ℝ) ^ 2 / H_val) * (D_cell * ((∏ k : Fin n, q_orig k) *
          (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l)) =
          ((4 * (n : ℝ) ^ 2 / H_val) * D_cell) * ((∏ k : Fin n, q_orig k) *
            (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hX_le hsub_nn
    exact hmul.trans h2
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
  exact sectionBoundHoldsHkz3_of_covol hn hmr v hv t
    (fun i => hb_pos ⟨i.1, by omega⟩) ht_kz ht_hkz3 tSum htSum hX_pos (by linarith) hcovol

/-- **`Mix(.50, 1/4)` Direct-W `SectionBoundHoldsHkz3` Bridge.** -/
theorem sectionBoundHoldsHkz3_of_projected_covol_directWQuartic {n r m : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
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
    (tSum : Fin m → ℝ)
    (htSum : ∀ j : Fin m,
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {X : ℚ} {H_directW D_cell : ℝ}
    (hX_pos : 0 < (X : ℝ)) (hH_pos : 0 < H_directW) (hD_nn : 0 ≤ D_cell)
    (hX_le : (4 * (n : ℝ) ^ 2 / H_directW) * D_cell ≤ (X : ℝ))
    (hH_directW : ∀ u' : Fin n → ℝ, u' ⟨0, hn⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) → Antitone u' →
      totalWQuartic u' = totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) →
      H_directW * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
        totalWQuartic u' * ∏ j : Fin (n - r), speedWeightQuartic (u' ⟨r + j.1, by omega⟩))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    SectionBoundHoldsHkz3 v r m X tSum := by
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
  let q_orig : Fin n → ℝ := fun k => speedWeightQuartic (u_orig k)
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
  have hu0 : u i0 = 1 := by dsimp only [u, u_orig]; rw [hv_max_eq]; exact div_self hM_pos.ne'
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (σ i)))⟩
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeightQuartic_pos (u i)
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => speedWeightQuartic_pos (u_orig k)
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij =>
    speedWeightQuartic_mono (hu_anti hij)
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
  have hW_perm : totalWQuartic u = ∑ k : Fin n, u_orig k ^ 2 / q_orig k := by
    unfold totalWQuartic rppWQuartic; exact Equiv.sum_comp σ (fun k => u_orig k ^ 2 / q_orig k)
  have hW_eq_orig : totalWQuartic u = totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) := by
    simpa [totalWQuartic, rppWQuartic, u_orig, q_orig, M] using hW_perm
  have hH_cert := hH_directW u hu0 hu_bounds hu_anti hW_eq_orig
  have hq_tail_nn : 0 ≤ totalWQuartic u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ :=
    mul_nonneg (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i))
      (Finset.prod_nonneg fun j _ => (hq_pos _).le)
  have hmain :
      H_directW * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    rw [← hu_perm_prod]
    calc H_directW * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
        ≤ totalWQuartic u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩ := hH_cert
      _ ≤ (totalWQuartic u * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) *
            (Qmax * D_cell * ∏ l : Fin r, t_tail l) := le_mul_of_one_le_right hq_tail_nn h1_le_QDt
      _ = D_cell * ((Qmax * ∏ j : Fin (n - r), q ⟨r + j.1, by omega⟩) * totalWQuartic u *
            ∏ l : Fin r, t_tail l) := by ring
      _ = D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by rw [← hq_prod_split, hq_perm_prod, hW_perm]
  exact sectionBoundHoldsHkz3_of_main_bound hn hmr v hv k₀ z hdet bStar horth hgs ht_kz ht_hkz3
    tSum htSum hX_pos hH_pos hD_nn hX_le hmain

/-- **`Mix(.50, 1/4)` Schur-W `SectionBoundHoldsHkz3` Bridge.** -/
theorem sectionBoundHoldsHkz3_of_projected_covol_schurWQuartic {n r m : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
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
    (tSum : Fin m → ℝ)
    (htSum : ∀ j : Fin m,
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
    (h : Fin r → (Fin n → ℤ))
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun k : Fin n => (h a k : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ k : Fin n, h a k * (v k : ℤ) = 0)
    (hh_z : ∀ (a : Fin r) (j : Fin m), ∑ k : Fin n, h a k * z ⟨j.1, by omega⟩ k = 0)
    {X : ℚ} {H_schur D_cell : ℝ}
    (hX_pos : 0 < (X : ℝ)) (hH_pos : 0 < H_schur) (hD_nn : 0 ≤ D_cell)
    (hX_le : (4 * (n : ℝ) ^ 2 / H_schur) * D_cell ≤ (X : ℝ))
    (hH_schur : ∀ u' : Fin n → ℝ, u' ⟨0, hn⟩ = 1 → (∀ i, 0 < u' i ∧ u' i ≤ 1) → Antitone u' →
      totalWQuartic u' = totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) →
      H_schur * (∏ i : Fin n, u' i) ^ ((2 : ℝ) / (n : ℝ)) ≤
        (∑ i : Fin n, u' i ^ 2) * ∏ j : Fin (n - 1 - r), speedWeightQuartic (u' ⟨r + 1 + j.1, by omega⟩))
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
      (A * Aᵀ).det ≤ D_cell) :
    SectionBoundHoldsHkz3 v r m X tSum := by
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
  let q_orig : Fin n → ℝ := fun k => speedWeightQuartic (u_orig k)
  let u : Fin n → ℝ := fun i => u_orig (σ i)
  let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
  have hu0 : u i0 = 1 := by dsimp only [u, u_orig]; rw [hv_max_eq]; exact div_self hM_pos.ne'
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv (σ i))) hM_pos,
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax (σ i)))⟩
  have hu_anti : Antitone u := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hσ_anti i j hij)) hM_pos.le
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i => speedWeightQuartic_pos (u i)
  have hq_orig_pos : ∀ k : Fin n, 0 < q_orig k := fun k => speedWeightQuartic_pos (u_orig k)
  have hq_anti : ∀ i j : Fin n, i ≤ j → q j ≤ q i := fun i j hij =>
    speedWeightQuartic_mono (hu_anti hij)
  let A_orig : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a k => (h a k : ℝ)
  let Hperm : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a (σ i) : ℝ)
  have hHperm_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => Hperm a i) := by
    rw [Fintype.linearIndependent_iff] at hh_li ⊢
    intro c hc
    refine hh_li c ?_
    ext k
    have hk := congrFun hc (σ.symm k)
    simpa [Hperm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply] using hk
  have hh_vR : ∀ a : Fin r, ∑ k : Fin n, (h a k : ℝ) * (v k : ℝ) = 0 := fun a => by
    have hZ : ((∑ k : Fin n, h a k * (v k : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast hh_v a
    simpa [Int.cast_sum, Int.cast_mul] using hZ
  have hHperm_u : ∀ a : Fin r, ∑ i : Fin n, Hperm a i * u i = 0 := fun a => by
    have h1 : ∑ i : Fin n, Hperm a i * u i = (∑ k : Fin n, (h a k : ℝ) * (v k : ℝ)) / M := by
      rw [Finset.sum_div]
      simpa [Hperm, u, u_orig, mul_div_assoc] using
        Equiv.sum_comp σ (fun k => (h a k : ℝ) * ((v k : ℝ) / M))
    rw [h1, hh_vR a, zero_div]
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
  let Qmax : ℝ := ∏ i : Fin (r + 1), q ⟨i.1, by omega⟩
  have hQmax : ∀ I : Finset (Fin n), I.card = r + 1 → (∏ j ∈ I, q j) ≤ Qmax := by
    intro I hIcard
    let emb := I.orderEmbOfFin hIcard
    have hprod_I : (∏ j ∈ I, q j) = ∏ a : Fin (r + 1), q (emb a) := by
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
      have hmono : ∀ k : ℕ, ∀ hk : k < r + 1, k ≤ (emb ⟨k, hk⟩).1 := by
        intro k; induction k with
        | zero => intro _; omega
        | succ k' ih =>
          intro hk
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
            (emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k'))))
      exact hmono a.1 a.2
    exact hq_anti _ _ ha_le
  have hSchur := FlagGeometry.det_gram_schur_bound hn Hperm hHperm_li u (fun i => (hu_bounds i).1)
    hHperm_u q hq_pos Qmax hQmax
  have hq_prod_split : (∏ i : Fin n, q i) = Qmax * ∏ j : Fin (n - 1 - r), q ⟨r + 1 + j.1, by omega⟩ := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.1 < r + 1) q
    rw [← hsplit]; congr 1
    · symm; refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · symm; refine Finset.prod_bij (fun j _ => ⟨r + 1 + j.1, by omega⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun x hx => ⟨⟨x.1 - (r + 1), by have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
  have htail := one_le_dual_gram_mul_tail_prod hn hmr q_orig hq_orig_pos (fun k => (v k : ℝ))
    z hdet bStar horth hgs h hh_li hh_vR hh_z
  have hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq q_orig (bStar i) :=
    wNormSq_bStar_pos_of_projected_covol hn q_orig hq_orig_pos (fun k => (v k : ℝ))
      z hdet bStar horth hgs
  let t_tail : Fin r → ℝ := fun l => wNormSq q_orig (bStar ⟨m + l.1, by omega⟩)
  have htail_pos : 0 < ∏ l : Fin r, t_tail l :=
    Finset.prod_pos fun l _ => hb_pos ⟨m + l.1, by omega⟩
  have hQmax_pos : 0 < Qmax := Finset.prod_pos fun i _ => hq_pos _
  have hS2_pos : 0 < ∑ i : Fin n, u i ^ 2 :=
    Finset.sum_pos (fun i _ => sq_pos_of_pos (hu_bounds i).1) ⟨i0, Finset.mem_univ i0⟩
  have hW_perm : (∑ i : Fin n, u i ^ 2 / q i) = ∑ k : Fin n, u_orig k ^ 2 / q_orig k :=
    Equiv.sum_comp σ (fun k => u_orig k ^ 2 / q_orig k)
  have hW_eq_orig : totalWQuartic u = totalWQuartic (fun k => (v k : ℝ) / (v k₀ : ℝ)) := by
    simpa [totalWQuartic, rppWQuartic, u_orig, q_orig, M] using hW_perm
  have hS2_le : (∑ i : Fin n, u i ^ 2) ≤
      (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * Qmax * D_cell * ∏ l : Fin r, t_tail l := by
    have h1 : ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det * (∑ i : Fin n, u i ^ 2) ≤
        (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * Qmax * D_cell := by
      rw [← hHperm_Qdet, ← hW_perm]
      exact hSchur.trans (mul_le_mul_of_nonneg_left (hHperm_det.symm ▸ hdetH_le)
        (mul_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hq_pos i).le) hQmax_pos.le))
    have h2 := mul_le_mul_of_nonneg_right h1 htail_pos.le
    have h3 : (∑ i : Fin n, u i ^ 2) ≤
        (((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det * ∏ l : Fin r, t_tail l) *
          (∑ i : Fin n, u i ^ 2) := le_mul_of_one_le_left hS2_pos.le htail
    calc (∑ i : Fin n, u i ^ 2)
        ≤ (((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det * ∏ l : Fin r, t_tail l) *
            (∑ i : Fin n, u i ^ 2) := h3
      _ = ((A_orig * Matrix.diagonal q_orig) * A_origᵀ).det * (∑ i : Fin n, u i ^ 2) *
            ∏ l : Fin r, t_tail l := by ring
      _ ≤ (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * Qmax * D_cell * ∏ l : Fin r, t_tail l := h2
  have hu_perm_prod : (∏ i : Fin n, u i) = ∏ k : Fin n, u_orig k := Equiv.prod_comp σ u_orig
  have hq_perm_prod : (∏ i : Fin n, q i) = ∏ k : Fin n, q_orig k := Equiv.prod_comp σ q_orig
  have hH_cert := hH_schur u hu0 hu_bounds hu_anti hW_eq_orig
  have hmain :
      H_schur * (∏ k : Fin n, u_orig k) ^ ((2 : ℝ) / (n : ℝ)) ≤
        D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
          ∏ l : Fin r, t_tail l) := by
    rw [← hu_perm_prod]
    calc H_schur * (∏ i : Fin n, u i) ^ ((2 : ℝ) / (n : ℝ))
        ≤ (∑ i : Fin n, u i ^ 2) * ∏ j : Fin (n - 1 - r), q ⟨r + 1 + j.1, by omega⟩ := hH_cert
      _ ≤ ((∑ k : Fin n, u_orig k ^ 2 / q_orig k) * Qmax * D_cell * ∏ l : Fin r, t_tail l) *
            ∏ j : Fin (n - 1 - r), q ⟨r + 1 + j.1, by omega⟩ :=
          mul_le_mul_of_nonneg_right hS2_le (Finset.prod_nonneg fun j _ => (hq_pos _).le)
      _ = D_cell * ((Qmax * ∏ j : Fin (n - 1 - r), q ⟨r + 1 + j.1, by omega⟩) *
            (∑ k : Fin n, u_orig k ^ 2 / q_orig k) * ∏ l : Fin r, t_tail l) := by ring
      _ = D_cell * ((∏ k : Fin n, q_orig k) * (∑ k : Fin n, u_orig k ^ 2 / q_orig k) *
            ∏ l : Fin r, t_tail l) := by rw [← hq_prod_split, hq_perm_prod]
  exact sectionBoundHoldsHkz3_of_main_bound hn hmr v hv k₀ z hdet bStar horth hgs ht_kz ht_hkz3
    tSum htSum hX_pos hH_pos hD_nn hX_le hmain

/-- Soundness of `QuarticHWEntry.check` for the un-pooled `HKZ-3` (`SectionBoundHoldsHkz3`) track:
covers all 4 `QuarticHWCert` variants (`DirectW`/`SchurW` × `Pos`/`Neg`). -/
theorem QuarticHWEntry.sectionBoundHoldsHkz3 {n r m : ℕ}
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
    (tSum : Fin m → ℝ)
    (htSum : ∀ j : Fin m,
      tSum j ≤ ∑ i ∈ Finset.Iic j,
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨i.1, by omega⟩))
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
    SectionBoundHoldsHkz3 v r m X tSum := by
  unfold QuarticHWEntry.check at he_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he_ok
  rcases he_ok with ⟨⟨_, _, hH_posQ⟩, hcert⟩
  have hH_pos : (0 : ℝ) < (e.H_val : ℝ) := by exact_mod_cast hH_posQ
  rw [hr_eq] at hcert
  cases hhw : e.hwCert with
  | directPos cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen cert =>
    rw [hhw] at hcert
    simp only [QuarticHWCert.check, Bool.and_eq_true] at hcert
    exact sectionBoundHoldsHkz3_of_projected_covol_directWQuartic (by omega) hmr v hv k₀ hmax z hdet
      bStar horth hgs ht_kz ht_hkz3 tSum htSum h hh_li hh_v hh_z
      hX_pos hH_pos hD_nn hX_le
      (fun u' hu0' hu' hanti hWeq =>
        direct_W_quartic_pos_of_calc hn3 hr1 (by omega) hcert.1 hcert.2 u' hu0' hu' (hWeq ▸ hWlo))
      hdetH_le
  | directNeg dNum dDen e_min_num e_min_den cbNum cbDen ciNum ciDen cert =>
    rw [hhw] at hcert
    simp only [QuarticHWCert.check, Bool.and_eq_true] at hcert
    exact sectionBoundHoldsHkz3_of_projected_covol_directWQuartic (by omega) hmr v hv k₀ hmax z hdet
      bStar horth hgs ht_kz ht_hkz3 tSum htSum h hh_li hh_v hh_z
      hX_pos hH_pos hD_nn hX_le
      (fun u' hu0' hu' hanti hWeq =>
        direct_W_quartic_neg_of_calc hn3 hr1 (by omega) hcert.1 hcert.2 u' hu0' hu'
          (hWeq ▸ hWlo) (hWeq ▸ hWhi))
      hdetH_le
  | schurPos t0Num t0Den s2_lo_num s2_lo_den cNum cDen R_lo_num R_lo_den cbNum cbDen ciNum ciDen cert =>
    rw [hhw] at hcert
    simp only [QuarticHWCert.check, Bool.and_eq_true] at hcert
    exact sectionBoundHoldsHkz3_of_projected_covol_schurWQuartic (by omega) hmr v hv k₀ hmax z hdet
      bStar horth hgs ht_kz ht_hkz3 tSum htSum h hh_li hh_v hh_z
      hX_pos hH_pos hD_nn hX_le
      (fun u' hu0' hu' hanti hWeq =>
        schur_W_jensen_quartic_pos_of_calc hn3 hr1 (by omega) hcert.1 hcert.2 u' hu0' hu' (hWeq ▸ hWlo))
      hdetH_le
  | schurNeg t0Num t0Den s2_lo_num s2_lo_den dNum dDen R_hi_num R_hi_den cbNum cbDen ciNum ciDen cert =>
    rw [hhw] at hcert
    simp only [QuarticHWCert.check, Bool.and_eq_true] at hcert
    exact sectionBoundHoldsHkz3_of_projected_covol_schurWQuartic (by omega) hmr v hv k₀ hmax z hdet
      bStar horth hgs ht_kz ht_hkz3 tSum htSum h hh_li hh_v hh_z
      hX_pos hH_pos hD_nn hX_le
      (fun u' hu0' hu' hanti hWeq =>
        schur_W_jensen_quartic_neg_of_calc hn3 hr1 (by omega) hcert.1 hcert.2 u' hu0' hu'
          (hWeq ▸ hWlo) (hWeq ▸ hWhi))
      hdetH_le

/-- Prefix sum equivalence `∑ l ∈ Finset.Iic jIdx, t l = ∑ i : Fin (jIdx.1 + 1), t ⟨i.1, _⟩`. -/
theorem sum_Iic_eq_sum_prefix {m : ℕ} (t : Fin m → ℝ) (jIdx : Fin m) :
    ∑ l ∈ Finset.Iic jIdx, t l = ∑ i : Fin (jIdx.1 + 1), t ⟨i.1, by omega⟩ := by
  refine Finset.sum_bij (fun l hl => ⟨l.1, by
      have hle : l ≤ jIdx := Finset.mem_Iic.mp hl
      exact Nat.lt_succ_of_le hle⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (by omega)), Fin.ext rfl⟩)
    (fun _ _ => rfl)

/-- **Unconditional Quartic Stage-0 Clearance for Un-Pooled `HKZ-3` Sums (`flagFdelta_zero_div_Cpw_lt_sum_quartic`):**
Immediate corollary of `flagFdelta_zero_div_Cpw_lt_dpVor_quartic` and `Voronoi2DPooling.dpVor_le_sum`:
`(20 / 27) * flagFdelta n j 0 < dpVor (t|_j) ≤ ∑_{l < j} t_l`. -/
theorem flagFdelta_zero_div_Cpw_lt_sum_quartic {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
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
      ∑ i : Fin j, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨i.1, by omega⟩) :=
  lt_of_lt_of_le
    (flagFdelta_zero_div_Cpw_lt_dpVor_quartic hn hj1 hjn hprev hv k₀ hmax z hdet bStar
      hb_pos horth hgs hgauss)
    (dpVor_le_sum _)

/-- Product lower bound extracted directly from a verified `checkCellRowHkz3` row. -/
theorem prod_lb_of_checkCellRowHkz3 {n r m : ℕ}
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
    (hrow_ok : checkCellRowHkz3 n B_stage row = true)
    (hsat : ∀ i : Fin m, (row.Fs.getD i.1 0 : ℝ) ≤
      ∑ l ∈ Finset.Iic i,
        wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩)) :
    ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤
      ∏ l : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨l.1, by omega⟩) := by
  unfold checkCellRowHkz3 at hrow_ok
  split_ifs at hrow_ok with hm_cond
  rcases hm_cond with ⟨hm0, hm16⟩
  simp only [Bool.and_eq_true] at hrow_ok
  rcases hrow_ok with ⟨⟨⟨_, hfs_le⟩, hpool_nat⟩, _⟩
  cases hm_eq
  rcases checkPoolHKZ3_of_nat (listToFinNat row.m row.FsNat) (listToFinNat row.m row.PsNat)
    hpool_nat with ⟨_, _, hpool_q⟩
  have hpref : ∀ k : Fin row.m,
      (((listToFinNat row.m row.FsNat k : ℚ) / (hkz3Scale : ℚ) : ℚ) : ℝ) ≤
        ∑ l ∈ Finset.Iic k,
          wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩) := by
    intro k
    have hleQ : ((listToFinNat row.m row.FsNat k : ℕ) : ℚ) / (hkz3Scale : ℚ) ≤
        LinearMetricW.listToFin row.m row.Fs k := by
      unfold checkFsNatLe at hfs_le
      exact decide_eq_true_eq.mp hfs_le k
    have hdiv : (((listToFinNat row.m row.FsNat k : ℚ) / (hkz3Scale : ℚ) : ℚ) : ℝ) ≤
        (LinearMetricW.listToFin row.m row.Fs k : ℝ) := by
      exact_mod_cast hleQ
    exact hdiv.trans (hsat k)
  have hprod_ge := prod_ge_of_checkPoolHKZ3 hm0
    (fun j : Fin row.m => (listToFinNat row.m row.FsNat j : ℚ) / (hkz3Scale : ℚ))
    (fun j : Fin row.m => (listToFinNat row.m row.PsNat j : ℚ) / (hkz3Scale : ℚ) ^ (j.1 + 1))
    hkz3CertC16 hpool_q
    (fun L hL1 hLm => hkz3BlockConst_le_cert16 L hL1 (hLm.trans hm16))
    (fun l : Fin row.m => wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨l.1, by omega⟩))
    (fun l => hb_pos ⟨l.1, by omega⟩) ht_kz ht_hkz3 hpref
  have hm_sub : row.m - 1 + 1 = row.m := by omega
  simpa [listToFinNat, hm_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast] using hprod_ge

end Hkz3QuarticTrack

/-! ## §4  Unified `QuarticPoolMode`, Extended Multi-Stage Specs & Pure-Rational Checkers -/

section WIntervalChainQuarticExtSpec

/-- Cell-chain pooling mode:
- `.vor2D`: 2D-Block Voronoi DP (`dpVorPrefix`, `checkCellRowVor2D`, `etaSq = etaVor2D j = (16/27)^(j/2)`).
- `.hkz3`: Un-pooled HKZ-3 (`∑_{l ≤ j} t_l`, `checkCellRowHkz3`, `etaSq = 1`). -/
inductive QuarticPoolMode where
  | vor2D
  | hkz3
  deriving DecidableEq, Repr

/-- Exact sound Stage-2 `etaSq` factor for each pooling mode at level `j`. -/
def QuarticPoolMode.etaSq (j : ℕ) : QuarticPoolMode → ℚ
  | .vor2D => etaVor2D j
  | .hkz3 => 1

/-- Mode-dispatched cell row checker (`checkCellRowVor2D` vs `checkCellRowHkz3`). -/
def QuarticPoolMode.checkCellRow (n : ℕ) (B_stage : ℚ) (row : CellRowHkz3) : QuarticPoolMode → Bool
  | .vor2D => checkCellRowVor2D n B_stage row
  | .hkz3 => checkCellRowHkz3 n B_stage row

/-- Extended per-`(k)` Stage-2 closure witness supporting all 5 pure-kernel mechanisms
at BOTH `etaVor2D j` (`.vor2D`) AND `etaSq = 1` (`.hkz3`):
- `dmax`: Subset-GCD `Dmax` + Lagrange (`11 ≤ n ≤ 20`).
- `pdd`: Single-cutoff Silver Lemma 3.1 PDD + Lagrange (`∀ n ≥ 3`).
- `rhoT3wDmax`: `ρ`-coupled `T3w` via Subset-GCD `Dmax` (`11 ≤ n ≤ 20`, rank-independent).
- `rhoT3wPdd`: `ρ`-coupled `T3w` via Silver Lemma 3.1 PDD (`∀ n ≥ 3`, rank-independent).
- `pddLadder`: Multi-bucket dyadic PDD ladder + Lagrange (`∀ n ≥ 3` with `topPdd = some _`,
  or `11 ≤ n ≤ 20` with `topPdd = none`). -/
inductive QuarticStage2WitnessExt where
  | dmax (M_th2 : ℕ) (row : Stage2LagrangeDmaxRow)
  | pdd (M_th2 : ℕ) (row : Stage2LagrangePddRow)
  | rhoT3wDmax (M_th2 : ℕ)
  | rhoT3wPdd (M_th2 : ℕ) (row : Stage2RhoT3wPddRow)
  | pddLadder (M_th2 : ℕ) (row : Stage2LagrangePddLadderRow)
  deriving DecidableEq, Repr

/-- Pure-rational checker for `QuarticStage2WitnessExt` at `mode.etaSq j`, including exact
denominator-free `lamHi` verification `(dCell : ℚ) * (hkz3Scale : ℚ)^m ≤ lamHi * (pPrevNat : ℚ)`
on all Lagrange witnesses and all PDD-ladder buckets. -/
def QuarticStage2WitnessExt.check (mode : QuarticPoolMode) (n k r m j dCell pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ))) :
    QuarticStage2WitnessExt → Bool
  | .dmax M_th2 row =>
    decide (0 < M_th2 ∧ 11 ≤ n ∧ n ≤ 20 ∧ 1 ≤ k ∧ k ≤ n ∧
      n - k < (subsetDmaxTable n).length ∧ 0 < pPrevNat ∧
      (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ row.lamHi * (pPrevNat : ℚ)) &&
    checkStage2LagrangeDmaxRowEtaQ n k r j M_th2 ((subsetDmaxTable n).getD (n - k) 1)
      W_lo W_hi Fj (mode.etaSq j) B_lower row
  | .pdd M_th2 row =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      decide (0 < M_th2 ∧ 0 < pPrevNat ∧
        (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ row.lamHi * (pPrevNat : ℚ)) &&
      checkStage2LagrangePddRowEtaQ n k r j M_th2 N_Q facs
        W_lo W_hi Fj (mode.etaSq j) B0 B_lower row
  | .rhoT3wDmax M_th2 =>
    decide (11 ≤ n ∧ n ≤ 20 ∧ n - k < (subsetDmaxTable n).length) &&
    checkStage2RhoT3wEtaQ n k j M_th2 ((subsetDmaxTable n).getD (n - k) 1)
      W_hi Fj (mode.etaSq j)
  | .rhoT3wPdd M_th2 row =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      checkStage2RhoT3wPddRowEtaQ n k j M_th2 N_Q facs W_hi Fj (mode.etaSq j) B0 row
  | .pddLadder M_th2 row =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      decide (0 < M_th2 ∧ 0 < pPrevNat) &&
      row.buckets.all (fun b =>
        decide ((dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ b.lamHi * (pPrevNat : ℚ))) &&
      checkStage2LagrangePddLadderRowEtaQ n k r j M_th2 N_Q facs
        W_lo W_hi Fj (mode.etaSq j) B0 B_lower row

/-- Witness advancing a single flag coordinate `jIdx` (`j = jIdx + 1`) in a stage transition. -/
structure QuarticLevelAdvanceExt where
  jIdx : ℕ
  rppIdx : ℕ
  s2Certs : List (ℕ × QuarticStage2WitnessExt)
  deriving DecidableEq, Repr

/-- Pure-rational check of a `QuarticLevelAdvanceExt` at coordinate `jIdx` (`j = jIdx + 1`). -/
def checkQuarticLevelAdvanceExt (mode : QuarticPoolMode) (n r m dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppEntry) (adv : QuarticLevelAdvanceExt) : Bool :=
  let j := adv.jIdx + 1
  match rppTable[adv.rppIdx]? with
  | none => false
  | some rpp =>
    decide (rpp.j = j ∧ sMax ≤ rpp.sMax ∧ 0 ≤ Fj ∧ Fj ≤ 4 * rpp.r_rad ^ 2) &&
    (List.range (n - j - 1)).all fun off =>
      let k := off + 2
      checkT3wFjClosedQ n k Fj ||
      match adv.s2Certs.find? (fun p => p.1 == k) with
      | none => false
      | some (_, w) => w.check mode n k r m j dCell pPrevNat W_lo W_hi Fj B0 B_lower pddCtx

/-- A single stage transition `curr → next` with per-coordinate `QuarticLevelAdvanceExt` witnesses. -/
structure QuarticStageStepExt where
  next : QuarticStageRow
  advances : List QuarticLevelAdvanceExt
  deriving DecidableEq, Repr

/-- Optional intermediate descending-`B` ladder round: starting from `initStage` with known upper
bound `log(speedProd v) < bPrior`, assumes `B_mid ≤ log(speedProd v)` and steps down to
`curr.B_stage ≤ B_mid`, thereby establishing `log(speedProd v) < B_mid` to tighten `bPrior`. -/
structure QuarticLadderRoundExt where
  B_mid : ℚ
  steps : List QuarticStageStepExt
  deriving DecidableEq, Repr

/-- Complete multi-stage certificate for a single `(r, a, dCell)` cell (or `overflowCell`),
supporting BOTH `.vor2D` (`etaVor2D j`) and `.hkz3` (`etaSq = 1`) tracks plus optional
descending-`B` `rounds`. -/
structure QuarticCellChainExtCert where
  mode : QuarticPoolMode
  r : ℕ
  a : ℕ
  dCell : ℕ
  sMax : ℕ
  hwIdx : ℕ
  initStage : QuarticStageRow
  rounds : List QuarticLadderRoundExt := []
  steps : List QuarticStageStepExt
  deriving DecidableEq, Repr

/-- Pure-rational check of one stage transition `curr → step.next` under prior upper bound
`bPrior` (so `B0 = min bPrior curr.B_stage`) and lower bound `B_lower`. -/
def checkQuarticStageStepExt (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_lower : ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppEntry)
    (curr : QuarticStageRow) (step : QuarticStageStepExt) : Bool :=
  let pPrevNat := curr.row.PsNat.getD (m - 1) 0
  let B0 := min bPrior curr.B_stage
  decide (step.next.row.r = r ∧ step.next.row.m = m ∧ step.next.row.X = X) &&
  mode.checkCellRow n step.next.B_stage step.next.row &&
  (List.range m).all fun jIdx =>
    let fPrev := curr.row.Fs.getD jIdx 0
    let fNext := step.next.row.Fs.getD jIdx 0
    decide (fNext ≤ fPrev) ||
    match step.advances.find? (fun a => a.jIdx == jIdx) with
    | none => false
    | some adv =>
      decide (adv.jIdx = jIdx) &&
      checkQuarticLevelAdvanceExt mode n r m dCell sMax pPrevNat W_lo W_hi fNext B0 B_lower
        pddCtx rppTable adv

/-- Recursive pure-rational check of a list of stage transitions starting from `curr`, ending at
`curr.B_stage ≤ B_end`. -/
def checkQuarticStageStepsExt (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_end B_lower : ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppEntry)
    (curr : QuarticStageRow) : List QuarticStageStepExt → Bool
  | [] => decide (curr.B_stage ≤ B_end)
  | step :: rest =>
    checkQuarticStageStepExt mode n r m dCell sMax X W_lo W_hi bPrior B_lower pddCtx rppTable curr step &&
    checkQuarticStageStepsExt mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower pddCtx rppTable
      step.next rest

/-- Recursive pure-rational check of optional descending-`B` `rounds` followed by final `steps`. -/
def checkQuarticLadderRoundsExt (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi B_scen B_tgt : ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (rppTable : List QuarticRppEntry)
    (initStage : QuarticStageRow) (finalSteps : List QuarticStageStepExt)
    (bPrior : ℚ) : List QuarticLadderRoundExt → Bool
  | [] =>
    checkQuarticStageStepsExt mode n r m dCell sMax X W_lo W_hi bPrior B_scen B_tgt
      pddCtx rppTable initStage finalSteps
  | rd :: rest =>
    checkQuarticStageStepsExt mode n r m dCell sMax X W_lo W_hi bPrior rd.B_mid rd.B_mid
      pddCtx rppTable initStage rd.steps &&
    checkQuarticLadderRoundsExt mode n r m dCell sMax X W_lo W_hi B_scen B_tgt
      pddCtx rppTable initStage finalSteps (min bPrior rd.B_mid) rest

/-- Pure-rational check of an entire `QuarticCellChainExtCert` against `hwTable` and `rppTable`. -/
def checkQuarticCellChainExt (n : ℕ) (W_lo W_hi B_scen B_tgt : ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hwTable : List QuarticHWEntry) (rppTable : List QuarticRppEntry)
    (c : QuarticCellChainExtCert) : Bool :=
  let m := n - 1 - c.r
  match hwTable[c.hwIdx]? with
  | none => false
  | some hw =>
    decide (1 ≤ c.r ∧ c.r ≤ n - 2 ∧ 0 < m ∧ m ≤ 16 ∧ m + c.r = n - 1 ∧
      hw.r = c.r ∧ c.initStage.row.r = c.r ∧ c.initStage.row.m = m ∧
      0 < c.initStage.row.X ∧
      4 * (n : ℚ) ^ 2 * (c.dCell : ℚ) ≤ c.initStage.row.X * hw.H_val) &&
    c.mode.checkCellRow n c.initStage.B_stage c.initStage.row &&
    (List.range m).all (fun jIdx =>
      decide (c.initStage.row.Fs.getD jIdx 0 ≤
        ((20 : ℚ) / 27) * Staged.flagFdelta n (jIdx + 1) 0)) &&
    checkQuarticLadderRoundsExt c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
      B_scen B_tgt pddCtx rppTable c.initStage c.steps c.initStage.B_stage c.rounds

/-- Complete sound extended certificate for one `W`-interval `[lo, hi]`, with deduplicated
`hwTable` and `rppTable`, active `(r, a)` cells (each `.vor2D` or `.hkz3`), and explicit
`R > r_hi` odd-Hadamard `overflowCell`. -/
structure WIntervalChainQuarticExt where
  lo : ℚ
  hi : ℚ
  hwTable : List QuarticHWEntry
  rppTable : List QuarticRppEntry
  cells : List QuarticCellChainExtCert
  overflowCell : QuarticCellChainExtCert
  deriving DecidableEq, Repr

/-- Pure-rational check that `iv.cells` covers EVERY active `(r, a)` (`1 ≤ r ≤ r_hi`,
`r + 1 ≤ a ≤ n`, `cap r a ≠ 0`) with `cap r a ≤ c.dCell` and `n - a ≤ c.sMax`, that `cap 0 0 = 0`,
and that `iv.overflowCell` covers `R > r_hi` with `(maxOddLe n)^r_hi ≤ dCell` and
`n - 1 - r_hi ≤ sMax`. -/
def checkCapCoverQuarticExt (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (iv : WIntervalChainQuarticExt) : Bool :=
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

/-- Unified pure-rational check for one `WIntervalChainQuarticExt` (all 5 checks can also be
verified separately and combined via `checkWIntervalChainQuarticExt_of_parts`). -/
def checkWIntervalChainQuarticExt (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (B_scen B_tgt : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (iv : WIntervalChainQuarticExt) : Bool :=
  iv.hwTable.all (QuarticHWEntry.check n iv.lo iv.hi) &&
  iv.rppTable.all (QuarticRppEntry.check n iv.lo iv.hi) &&
  checkCapCoverQuarticExt n r_hi cap iv &&
  iv.cells.all (checkQuarticCellChainExt n iv.lo iv.hi B_scen B_tgt pddCtx iv.hwTable iv.rppTable) &&
  checkQuarticCellChainExt n iv.lo iv.hi B_scen B_tgt pddCtx iv.hwTable iv.rppTable iv.overflowCell

/-- Modular constructor allowing emitters to verify `hwTable`, `rppTable`, `capCover`, `cells`,
and `overflowCell` in separate fast `decide +kernel` lemmas! -/
theorem checkWIntervalChainQuarticExt_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {B_scen B_tgt : ℚ} {pddCtx : Option (ℕ × List (ℕ × ℕ))} {iv : WIntervalChainQuarticExt}
    (hhw : iv.hwTable.all (QuarticHWEntry.check n iv.lo iv.hi) = true)
    (hrpp : iv.rppTable.all (QuarticRppEntry.check n iv.lo iv.hi) = true)
    (hcov : checkCapCoverQuarticExt n r_hi cap iv = true)
    (hcells : iv.cells.all
      (checkQuarticCellChainExt n iv.lo iv.hi B_scen B_tgt pddCtx iv.hwTable iv.rppTable) = true)
    (hover : checkQuarticCellChainExt n iv.lo iv.hi B_scen B_tgt pddCtx iv.hwTable iv.rppTable
      iv.overflowCell = true) :
    checkWIntervalChainQuarticExt n r_hi cap B_scen B_tgt pddCtx iv = true := by
  unfold checkWIntervalChainQuarticExt
  simp [hhw, hrpp, hcov, hcells, hover]

/-- Convenience list checker for a full list of `WIntervalChainQuarticExt`. -/
def checkWIntervalChainsQuarticExt (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (B_scen B_tgt : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (chains : List WIntervalChainQuarticExt) : Bool :=
  chains.all (checkWIntervalChainQuarticExt n r_hi cap B_scen B_tgt pddCtx)

end WIntervalChainQuarticExtSpec

/-! ## §5  Soundness Proof & Flagship Unconditional Endpoints (`∀ n ≥ 3`) -/

section FlagshipUncondExt

private def PddContextValidExt {n : ℕ} (v : Fin n → ℕ) : Option (ℕ × List (ℕ × ℕ)) → Prop
  | none => True
  | some (N_Q, facs) =>
    ∃ (D : ℕ) (Q : Finset ℕ),
      (∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) ∧
      (∏ q ∈ Q, q = N_Q) ∧
      checkDvdFacs D facs = true ∧
      D * (∏ q ∈ Q, q) ∣ speedProd v

private theorem lamHi_le_of_prod_lb_ext {m dCell pPrevNat : ℕ} {lamHi : ℚ}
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

private theorem prod_lb_of_checkCellRowVor2D_ext {n r m : ℕ}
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
  simpa [listToFinNat] using hprod

/-- Core extended cell-chain refutation theorem supporting BOTH `.vor2D` (`etaVor2D j`) and
`.hkz3` (`etaSq = 1`), all 5 Stage-2 witnesses (`dmax`/`pdd`/`rhoT3wDmax`/`rhoT3wPdd`/`pddLadder`),
and optional multi-round descending-`B` ladders! -/
private theorem cell_chain_contradiction_ext {n r m : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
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
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidExt v pddCtx)
    {hwTable : List QuarticHWEntry} {rppTable : List QuarticRppEntry}
    (hhw_all : hwTable.all (QuarticHWEntry.check n W_lo W_hi) = true)
    (hrpp_all : rppTable.all (QuarticRppEntry.check n W_lo W_hi) = true)
    {c : QuarticCellChainExtCert}
    (hr_eq : c.r = r) (hD_le : D_cell ≤ (c.dCell : ℝ))
    (hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
      (∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0) →
      ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ m),
        let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
          (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by omega⟩ s : ℝ)))
        (coloopSet Vj).card < j → (coloopSet Vj).card ≤ c.sMax)
    (hc_ok : checkQuarticCellChainExt n W_lo W_hi B_scen B_tgt pddCtx hwTable rppTable c = true) :
    False := by
  let q : Fin n → ℝ := fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))
  have hq_pos : ∀ s, 0 < q s := fun s => speedWeightQuartic_pos _
  -- Step 1: Extract HKZ-3 + 2D-Gauss flag orthogonal to `h`
  obtain ⟨z, bStar, hdet, hh_z, hb_pos, horth, hgs, hgauss, ht_kz, ht_hkz3⟩ :=
    exists_hkz3_gauss_flag_weighted_ortho_dual (by omega) hmr v hv.1 hprim q hq_pos h
  let tSeq : Fin m → ℝ := fun l => wNormSq q (bStar ⟨l.1, by omega⟩)
  let tBound : Fin m → ℝ := match c.mode with
    | .vor2D => fun i => dpVorPrefix tSeq i
    | .hkz3 => fun i => ∑ l ∈ Finset.Iic i, tSeq l
  -- Step 2: Unpack `checkQuarticCellChainExt`
  unfold checkQuarticCellChainExt at hc_ok
  cases hhw_get : hwTable[c.hwIdx]? with
  | none => simp [hhw_get] at hc_ok
  | some hw =>
    simp only [hhw_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc_ok
    rcases hc_ok with ⟨⟨⟨⟨_, hr_le_n2, hm_pos, hm_le16, hmr_c, hhw_r, hinit_r, hinit_m,
      hX_posQ, hX_leQ⟩, hinit_ok⟩, hinit_fs⟩, hrounds_ok⟩
    have hm_eq_c : n - 1 - c.r = m := by omega
    rw [hm_eq_c] at hinit_m hinit_fs hrounds_ok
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
    -- Step 3: Build mode-specific `log_lt` and `prod_lb` evaluators once for all stages!
    have hrow_log_lt : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.r = r → row.m = m → row.X = c.initStage.row.X →
        c.mode.checkCellRow n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        Real.log (speedProd v : ℝ) < (B_st : ℝ) := by
      intro row B_st hrr hrm hrX hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        have hsec := hw.sectionBoundHoldsVor2D hn hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => dpVorPrefix tSeq i) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hhw_r.trans hr_eq) hW_lo hW_hi hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsVor2D v row.r row.m row.X (fun i => dpVorPrefix tSeq ⟨i.1, by omega⟩) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤
            dpVorPrefix tSeq ⟨j.1, by omega⟩ := fun j => by
          simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowVor2D (by omega) v hsec_c hsat_c hrok
      | hkz3 =>
        have hsec := QuarticHWEntry.sectionBoundHoldsHkz3 hn hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => ∑ l ∈ Finset.Iic i, tSeq l) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hhw_r.trans hr_eq) hW_lo hW_hi hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsHkz3 v row.r row.m row.X
            (fun i => ∑ l ∈ Finset.Iic ⟨i.1, by omega⟩, tSeq l) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤
            ∑ l ∈ Finset.Iic ⟨j.1, by omega⟩, tSeq l := fun j => by
          simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok
        exact log_speedProd_lt_of_checkCellRowHkz3 (by omega) v hsec_c hsat_c hrok
    have hrow_prod_lb : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.m = m →
        c.mode.checkCellRow n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ ∏ l : Fin m, tSeq l := by
      intro row B_st hrm hrok hsat
      cases hmode : c.mode with
      | vor2D =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowVor2D_ext hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
      | hkz3 =>
        rw [hmode] at hrok
        exact prod_lb_of_checkCellRowHkz3 hmr hb_pos ht_kz ht_hkz3 hrm hrok
          (fun i => by simpa [tBound, hmode] using hsat i)
    -- Step 4: Verify Stage 0 unconditionally via `C_pw = 27 / 20` for BOTH `.vor2D` and `.hkz3`!
    have hinit_sat : ∀ jIdx : Fin m, (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
      intro jIdx
      have hleQ := hinit_fs jIdx.1 jIdx.2
      have hleR : (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤
          (20 / 27 : ℝ) * ((Staged.flagFdelta n (jIdx.1 + 1) 0 : ℚ) : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hleQ
        push_cast at h'; exact h'
      cases hmode : c.mode with
      | vor2D =>
        have hlt := flagFdelta_zero_div_Cpw_lt_dpVor_quartic (by omega) (by omega)
          (by omega : jIdx.1 + 1 ≤ n - 1) hprev hv k₀ hmax z hdet bStar
          (fun i => hb_pos ⟨i.1, by omega⟩)
          (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
          (hgauss_restrict (by omega) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hdp_eq : tBound jIdx = dpVor (fun i : Fin (jIdx.1 + 1) => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
          have h1 := dpVorPrefix_eq_dpVor_prefix (m := m) (j := jIdx.1 + 1) (by omega) (by omega) tSeq
          simpa [tBound, hmode, tSeq] using h1
        rw [hdp_eq]
        exact hleR.trans hlt.le
      | hkz3 =>
        have hlt := flagFdelta_zero_div_Cpw_lt_sum_quartic (by omega) (by omega)
          (by omega : jIdx.1 + 1 ≤ n - 1) hprev hv k₀ hmax z hdet bStar
          (fun i => hb_pos ⟨i.1, by omega⟩)
          (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
          (hgauss_restrict (by omega) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hsum_eq : tBound jIdx = ∑ i : Fin (jIdx.1 + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
          have h1 := sum_Iic_eq_sum_prefix tSeq jIdx
          simpa [tBound, hmode, tSeq] using h1
        rw [hsum_eq]
        exact hleR.trans hlt.le
    -- Step 5: Single-round step walker under `(bPrior, B_end, B_lower)`!
    have hwalk_round : ∀ (steps : List QuarticStageStepExt) (curr : QuarticStageRow)
        (bPrior B_end B_lower : ℚ),
        B_end ≤ B_lower →
        Real.log (speedProd v : ℝ) < (bPrior : ℝ) →
        (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ) →
        curr.row.r = r → curr.row.m = m → curr.row.X = c.initStage.row.X →
        c.mode.checkCellRow n curr.B_stage curr.row = true →
        (∀ jIdx : Fin m, (curr.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        checkQuarticStageStepsExt c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          bPrior B_end B_lower pddCtx rppTable curr steps = true →
        False := by
      intro steps
      induction steps with
      | nil =>
        intro curr bPrior B_end B_lower hBend hbPrior hBlb hcr hcm hcX hcurr_ok hcurr_sat hlast
        unfold checkQuarticStageStepsExt at hlast
        have hBle : curr.B_stage ≤ B_end := decide_eq_true_eq.mp hlast
        have hlt_curr := hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcurr_ok hcurr_sat
        have hB_chain : (curr.B_stage : ℝ) ≤ (B_lower : ℝ) := Rat.cast_le.mpr (hBle.trans hBend)
        linarith
      | cons step rest ih =>
        intro curr bPrior B_end B_lower hBend hbPrior hBlb hcr hcm hcX hcurr_ok hcurr_sat hsteps
        unfold checkQuarticStageStepsExt at hsteps
        simp only [Bool.and_eq_true] at hsteps
        rcases hsteps with ⟨hstep_ok, hrest_ok⟩
        unfold checkQuarticStageStepExt at hstep_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hstep_ok
        rcases hstep_ok with ⟨⟨⟨hnext_r, hnext_m, hnext_X⟩, hnext_ok⟩, hadv_all⟩
        have hcurr_log : Real.log (speedProd v : ℝ) < (curr.B_stage : ℝ) :=
          hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcurr_ok hcurr_sat
        have hB0_log : Real.log (speedProd v : ℝ) < ((min bPrior curr.B_stage : ℚ) : ℝ) := by
          rw [Rat.cast_min]
          exact lt_min hbPrior hcurr_log
        have hprod_lb : ((curr.row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤
            ∏ l : Fin m, tSeq l :=
          hrow_prod_lb curr.row curr.B_stage hcm hcurr_ok hcurr_sat
        have hnext_sat : ∀ jIdx : Fin m, (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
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
              by_contra hlt_tb
              push Not at hlt_tb
              unfold checkQuarticLevelAdvanceExt at hadv_ok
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
                have hrpp_mem : rpp ∈ rppTable := List.mem_of_getElem? hrpp_get
                have hrpp_ok : rpp.check n W_lo W_hi = true := (List.all_eq_true.mp hrpp_all) rpp hrpp_mem
                unfold QuarticRppEntry.check at hrpp_ok
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hrpp_ok
                rcases hrpp_ok with ⟨⟨_, _, hMq_pos⟩, hrpp_chk⟩
                have hrpp_j_eq : rpp.j = j := by omega
                rw [hrpp_j_eq] at hrpp_chk
                -- Build `V_j`, exact rounding radius `R`, `R^2 ≤ Fj / 4`, and `R ≤ rpp.r_rad`
                let B_int : Fin (j + 1) → Fin n → ℤ := fun l s =>
                  if hl : l.1 = 0 then (v s : ℤ) else z ⟨l.1 - 1, by omega⟩ s
                let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
                  (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ)))
                have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
                have htb_nn : 0 ≤ tBound jIdx := by
                  cases hmode : c.mode with
                  | vor2D =>
                    have h1 := dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    have h2 : tBound jIdx = dpVor (fun i : Fin j => tSeq ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, j] using h1
                    rw [h2]
                    exact dpVorAux_nonneg _ (fun i => hb_pos ⟨i.1, by omega⟩) j le_rfl
                  | hkz3 =>
                    simp only [tBound, hmode]
                    exact Finset.sum_nonneg fun l _ => (hb_pos ⟨l.1, by omega⟩).le
                let R : ℝ := Real.sqrt (tBound jIdx) / 2
                have hR0 : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
                have hR_sq_tb : R ^ 2 = (1 / 4 : ℝ) * tBound jIdx := by
                  dsimp only [R]; rw [div_pow, Real.sq_sqrt htb_nn]; ring
                have hR_sq_Fj : R ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 := by
                  rw [hR_sq_tb]; linarith [hlt_tb.le]
                have hr_rad_nn : 0 ≤ (rpp.r_rad : ℝ) := by
                  unfold checkRppColoopQuarticLevelBoundedQ at hrpp_chk
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrpp_chk
                  exact_mod_cast hrpp_chk.1.1.1
                have hRR : R ≤ (rpp.r_rad : ℝ) := by
                  have h4r2 : tBound jIdx ≤ 4 * (rpp.r_rad : ℝ) ^ 2 := by
                    have h' := Rat.cast_le (K := ℝ).mpr hFj_le_4r2
                    push_cast at h'
                    exact hlt_tb.le.trans h'
                  have hsq_le : R ^ 2 ≤ (rpp.r_rad : ℝ) ^ 2 := by rw [hR_sq_tb]; linarith
                  nlinarith [sq_nonneg (R - (rpp.r_rad : ℝ))]
                have hround : ∀ θ ∈ Vj, ∃ z_sum : Fin n → ℤ,
                    (θ - fun s => (z_sum s : ℝ)) ∈ Vj ∧
                    wNormSq q (wProjOff q (fun s => (v s : ℝ)) (θ - fun s => (z_sum s : ℝ))) ≤ R ^ 2 := by
                  intro θ hθ
                  cases hmode : c.mode with
                  | vor2D =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_voronoi2d_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                      le_rfl (fun i : Fin j => bStar ⟨i.1, by omega⟩)
                      (fun i => hb_pos ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
                      (hgauss_restrict hjm q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
                      hθ
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      have h1 := dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                      simpa [tBound, hmode, tSeq, j] using h1
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hdp_eq]; exact hnorm⟩
                  | hkz3 =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
                      le_rfl (fun i : Fin j => bStar ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
                      hθ
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      have h1 := sum_Iic_eq_sum_prefix tSeq jIdx
                      simpa [tBound, hmode, tSeq, j] using h1
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hsum_eq]; exact hnorm⟩
                have hS_le : (coloopSet Vj).card < j → (coloopSet Vj).card ≤ rpp.sMax := fun hlt =>
                  (hcol_le z hh_z j hj1 hjm hlt).trans hsMax_le
                -- Invoke `qC`-aware support-capped R++ coloop closure!
                obtain ⟨C, _, hC2, hC_le, hC_rk, hC_not_qC⟩ :=
                  rpp_closure_of_checkRppColoopQuarticLevelBoundedQ_qC hMq_pos hj1 hjn2 hprev hv k₀ hmax
                    B_int Vj hVj_props.1 hVj_props.2.1 hVj_props.2.2 hS_le hR0 hRR hW_lo hW_hi
                    hround hrpp_chk
                have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
                -- Mode-dispatched `classWeightShareQuartic` bound at `c.mode.etaSq j`!
                have hshare_fn : ∀ (M_th2 : ℕ), 0 < M_th2 →
                    classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤
                      ((C.gcd v : ℕ) : ℝ) ^ 2 *
                        (th2QuarticW M_th2 j W_hi (step.next.row.Fs.getD jIdx.1 0) (c.mode.etaSq j) : ℝ) := by
                  intro M_th2 hMth
                  cases hmode : c.mode with
                  | vor2D =>
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      have h1 := dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                      simpa [tBound, hmode, tSeq, j] using h1
                    have hdp_le_Fj : dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) ≤
                        (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      rw [← hdp_eq]; exact hlt_tb.le
                    simpa [QuarticPoolMode.etaSq] using
                      classWeightShareQuartic_le_d_sq_th2_W_of_dpVor hMth (by omega) hj1 (by omega)
                        v hv.1 k₀ hmax z hdet bStar (fun l => hb_pos ⟨l.1, by omega⟩) horth hgs
                        C hC_ne hC_rk hW_hi hdp_le_Fj
                  | hkz3 =>
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      have h1 := sum_Iic_eq_sum_prefix tSeq jIdx
                      simpa [tBound, hmode, tSeq, j] using h1
                    have hsum_le_Fj : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) ≤
                        (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by
                      rw [← hsum_eq]; exact hlt_tb.le
                    simpa [QuarticPoolMode.etaSq] using
                      classWeightShareQuartic_le_d_sq_th2_W hMth (by omega) hj1 (by omega)
                        v hv.1 k₀ hmax z hdet bStar horth hgs C hC_ne hC_rk hW_hi hsum_le_Fj
                -- Close `k = C.card` via `checkT3wFjClosedQ` or `s2Certs`!
                have hk_off : C.card - 2 < n - (adv.jIdx + 1) - 1 := by omega
                have hk_branch := hs2_all (C.card - 2) hk_off
                have hk_eq_add : C.card - 2 + 2 = C.card := by omega
                rw [hk_eq_add] at hk_branch
                simp only [Bool.or_eq_true] at hk_branch
                rcases hk_branch with ht3w_ok | hs2_branch
                · refine hC_not_qC 2 (fun i _ => ?_) (t3w_fj_closed_of_check hR0 hR_sq_Fj ht3w_ok)
                  exact speedWeightQuartic_le_qMax
                    ((div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i))
                · cases hw_find : adv.s2Certs.find? (fun p => p.1 == C.card) with
                  | none => simp [hw_find] at hs2_branch
                  | some pw =>
                    simp only [hw_find] at hs2_branch
                    have hj_eq_adv : adv.jIdx + 1 = j := by omega
                    have hprod_pos : 0 < ∏ l : Fin m, tSeq l :=
                      Finset.prod_pos fun l _ => hb_pos ⟨l.1, by omega⟩
                    cases hw_c : pw.2 with
                    | dmax M_th2 row =>
                      rw [hw_c] at hs2_branch
                      simp only [QuarticStage2WitnessExt.check, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨hMth_pos, hn11, hn20, hk1, hkn, he_lt, hp_pos, hlamQ⟩, hrow_dmax⟩
                      have hlam_le := lamHi_le_of_prod_lb_ext hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                      rw [hr_eq, hj_eq_adv] at hrow_dmax
                      have hd_le : C.gcd v ≤ (subsetDmaxTable n).getD (n - C.card) 1 :=
                        gcd_le_subsetDmax_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact stage2_lagrange_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
                        bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                        hd_le (hshare_fn M_th2 hMth_pos) hlam_le hBlb hrow_dmax
                    | pdd M_th2 row =>
                      rw [hw_c] at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [QuarticStage2WitnessExt.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [QuarticStage2WitnessExt.check, hpdd_eq, Bool.and_eq_true,
                          decide_eq_true_eq] at hs2_branch
                        rcases hs2_branch with ⟨⟨hMth_pos, hp_pos, hlamQ⟩, hrow_pdd⟩
                        have hlam_le := lamHi_le_of_prod_lb_ext hD_nn hD_le hp_pos hprod_pos hprod_lb hlamQ
                        rw [hr_eq, hj_eq_adv] at hrow_pdd
                        exact stage2_lagrange_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                          Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                          h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                          (hshare_fn M_th2 hMth_pos) hlam_le hB0_log hBlb hrow_pdd
                    | rhoT3wDmax M_th2 =>
                      rw [hw_c] at hs2_branch
                      simp only [QuarticStage2WitnessExt.check, Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                      rcases hs2_branch with ⟨⟨hn11, hn20, he_lt⟩, hrho_ok⟩
                      rw [hj_eq_adv] at hrho_ok
                      have hMth_pos : 0 < M_th2 := by
                        unfold checkStage2RhoT3wEtaQ at hrho_ok
                        exact (decide_eq_true_eq.mp hrho_ok).2.2.2.2.1
                      have hd_le : C.gcd v ≤ (subsetDmaxTable n).getD (n - C.card) 1 :=
                        gcd_le_subsetDmax_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) he_lt C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact stage2_rhoT3w_eta_closed hv.1 k₀ hmax C rfl hR0 hR_sq_Fj hW_hi hd_le
                        (hshare_fn M_th2 hMth_pos) hC_not_qC hrho_ok
                    | rhoT3wPdd M_th2 row =>
                      rw [hw_c] at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [QuarticStage2WitnessExt.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [QuarticStage2WitnessExt.check, hpdd_eq] at hs2_branch
                        rw [hj_eq_adv] at hs2_branch
                        have hMth_pos : 0 < M_th2 := by
                          unfold checkStage2RhoT3wPddRowEtaQ checkStage2RhoT3wEtaQ at hs2_branch
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2_branch
                          exact hs2_branch.2.2.2.2.2.1
                        exact stage2_rhoT3w_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd
                          facs hfacs_pdd hdvd_pdd C rfl hR0 hR_sq_Fj hW_hi
                          (hshare_fn M_th2 hMth_pos) hC_not_qC hB0_log hs2_branch
                    | pddLadder M_th2 row =>
                      rw [hw_c] at hs2_branch
                      cases hpdd_eq : pddCtx with
                      | none => simp [QuarticStage2WitnessExt.check, hpdd_eq] at hs2_branch
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        rw [hpdd_eq] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        simp only [QuarticStage2WitnessExt.check, hpdd_eq, Bool.and_eq_true,
                          decide_eq_true_eq, List.all_eq_true] at hs2_branch
                        rcases hs2_branch with ⟨⟨⟨hMth_pos, hp_pos⟩, hlam_allQ⟩, hlad_ok⟩
                        rw [hr_eq, hj_eq_adv] at hlad_ok
                        have hlam_all : ∀ b ∈ row.buckets, D_cell / (∏ i : Fin m, tSeq i) ≤ (b.lamHi : ℝ) :=
                          fun b hb => lamHi_le_of_prod_lb_ext hD_nn hD_le hp_pos hprod_pos hprod_lb
                            (hlam_allQ b hb)
                        exact stage2_lagrange_pddLadder_eta_closed (by omega) hmr hprev v hv hprim
                          k₀ hmax Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                          h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                          (hshare_fn M_th2 hMth_pos) hlam_all hB0_log hBlb hlad_ok
        exact ih step.next bPrior B_end B_lower hBend hbPrior hBlb
          (hnext_r.trans hr_eq) hnext_m hnext_X hnext_ok hnext_sat hrest_ok
    -- Step 6: Induct through optional descending-`B` `rounds` then execute final `c.steps`!
    have hinit_log : Real.log (speedProd v : ℝ) < (c.initStage.B_stage : ℝ) :=
      hrow_log_lt c.initStage.row c.initStage.B_stage (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat
    have hwalk_rounds : ∀ (rounds : List QuarticLadderRoundExt) (bPrior : ℚ),
        Real.log (speedProd v : ℝ) < (bPrior : ℝ) →
        checkQuarticLadderRoundsExt c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          B_scen B_tgt pddCtx rppTable c.initStage c.steps bPrior rounds = true →
        False := by
      intro rounds
      induction rounds with
      | nil =>
        intro bPrior hbPrior hfinal
        unfold checkQuarticLadderRoundsExt at hfinal
        exact hwalk_round c.steps c.initStage bPrior B_scen B_tgt hB_scen hbPrior hlog_lb
          (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hfinal
      | cons rd rest ih =>
        intro bPrior hbPrior hrd_rest
        unfold checkQuarticLadderRoundsExt at hrd_rest
        simp only [Bool.and_eq_true] at hrd_rest
        rcases hrd_rest with ⟨hrd_ok, hrest_ok⟩
        have hlt_mid : Real.log (speedProd v : ℝ) < (rd.B_mid : ℝ) := by
          by_contra hge
          push Not at hge
          exact hwalk_round rd.steps c.initStage bPrior rd.B_mid rd.B_mid le_rfl hbPrior hge
            (hinit_r.trans hr_eq) hinit_m rfl hinit_ok hinit_sat hrd_ok
        have hlt_min : Real.log (speedProd v : ℝ) < ((min bPrior rd.B_mid : ℚ) : ℝ) := by
          rw [Rat.cast_min]
          exact lt_min hbPrior hlt_mid
        exact ih (min bPrior rd.B_mid) hlt_min hrest_ok
    exact hwalk_rounds c.rounds c.initStage.B_stage hinit_log hrounds_ok

/-- Internal master driver shared by all 3 unconditional extended flagship endpoints. -/
private theorem lonelyRunnerPosInt_W17QuarticExt_uncond_core {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (chains : List WIntervalChainQuarticExt)
    (B_target B_scen : ℚ) (hB_scen : B_scen ≤ B_target)
    (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hcover : checkWCoverQuartic n (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuarticExt n r_hi cap B_scen B_target pddCtx iv = true)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) ∧ PddContextValidExt v pddCtx) :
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
  unfold checkWIntervalChainQuarticExt at hiv_ok
  simp only [Bool.and_eq_true] at hiv_ok
  rcases hiv_ok with ⟨⟨⟨⟨hhw_all, hrpp_all⟩, hcov_ok⟩, hcells_all⟩, hover_ok⟩
  unfold checkCapCoverQuarticExt at hcov_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcov_ok
  rcases hcov_ok with ⟨⟨⟨hcap0, _, _⟩, hcov_active⟩, hover_r, hover_d, hover_s⟩
  obtain ⟨hlog_ge, hpdd_ok⟩ := hlog_lb v hv hprim
  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
  rcases exists_dual_basis_of_hasCapSound_or_overflow hn hr_hi1 hr_hi_le cap hcap hcap0 hprev hv with
    ⟨r, a, b, h_raw, hr1, hr_le, hRa, ha_le, hcap_ne, hb_li, hb_v, hb_span, hsupp_a, hdet_le⟩ |
    ⟨h_over, hover_li, hover_v, hover_det⟩
  · -- Active `(r, a)` branch
    have hcov_ra := hcov_active (r - 1) (by omega) (a - (r + 1)) (by omega)
    have hr_sub : r - 1 + 1 = r := by omega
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
      exact cell_chain_contradiction_ext hn hr1 hmr hprev hv hprim_gcd k₀ hmax b hb_li hb_v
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
    exact cell_chain_contradiction_ext hn hr_hi1 hmr hprev hv hprim_gcd k₀ hmax h_over hover_li hover_v
      (Nat.cast_nonneg ((maxOddLe n) ^ r_hi)) hover_det hW_lo hW_hi hB_scen hlog_ge hpdd_ok
      hhw_all hrpp_all hover_r (Nat.cast_le.mpr hover_d) hcol_over hover_ok

/-- **Flagship Unconditional Extended Endpoint 1 (`lonelyRunnerPosInt_W17QuarticExt_uncond`):**
Universal (`∀ n ≥ 3`), pure-kernel (`[propext, Classical.choice, Quot.sound]`) flag-dispatch
theorem supporting BOTH `Vor2D` (`etaVor2D j`) and un-pooled `HKZ-3` (`etaSq = 1`) tracks,
`rhoT3w` (`rhoT3wDmax`), optional descending-`B` `rounds`, support-capped `R++` (`s = 0` always
checked), Stage-0 `(20/27) * flagFdelta`, and explicit raised-`r_hi` odd-Hadamard `overflowCell`! -/
theorem lonelyRunnerPosInt_W17QuarticExt_uncond {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (chains : List WIntervalChainQuarticExt)
    (B_target B_scen : ℚ) (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic n (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuarticExt n r_hi cap B_scen B_target none iv = true)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v → (B_target : ℝ) ≤ Real.log (speedProd v : ℝ)) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) :=
  lonelyRunnerPosInt_W17QuarticExt_uncond_core hn hr_hi1 hr_hi_le hprev cap hcap chains
    B_target B_scen hB_scen none hcover hchains (fun v hv hprim => ⟨hlog_lb v hv hprim, trivial⟩)

/-- **Flagship Unconditional Extended Endpoint 2 (`lonelyRunnerPosInt_W17QuarticExt_primeCert_uncond`):**
Universal (`∀ n ≥ 3`), pure-kernel prime-certificate endpoint enabling ALL 5 Stage-2 witnesses
(`dmax`, `pdd`, `rhoT3wDmax`, `rhoT3wPdd`, `pddLadder`), BOTH `Vor2D` and un-pooled `HKZ-3`
tracks, optional descending-`B` `rounds`, and ZERO `hcell` / ZERO `hcone`! -/
theorem lonelyRunnerPosInt_W17QuarticExt_primeCert_uncond {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (chains : List WIntervalChainQuarticExt)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic n (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuarticExt n r_hi cap B_scen B_target (some (pc.primes.prod, facs)) iv = true)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by
    simpa using List.prod_toFinset id hpc.1
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_W17QuarticExt_uncond_core hn hr_hi1 hr_hi_le hprev cap hcap chains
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

/-- **Flagship Unconditional Extended Endpoint 3 (`lonelyRunnerPosInt_W17QuarticExt_primeCert_noImproper_uncond`):**
Automatically discharges `hq` via `PrimeGate.dvd_speedProd_of_not_hasLR_of_no_improper_succ`. -/
theorem lonelyRunnerPosInt_W17QuarticExt_primeCert_noImproper_uncond {n r_hi : ℕ}
    (hn : 3 ≤ n) (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (chains : List WIntervalChainQuarticExt)
    (B_target B_scen : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true)
    (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hB_scen : B_scen ≤ B_target)
    (hcover : checkWCoverQuartic n (chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hchains : ∀ iv ∈ chains,
      checkWIntervalChainQuarticExt n r_hi cap B_scen B_target (some (pc.primes.prod, facs)) iv = true)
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
  refine lonelyRunnerPosInt_W17QuarticExt_primeCert_uncond hn hr_hi1 hr_hi_le hprev cap hcap chains
    B_target B_scen pc facs hprime hfacs hB_cert hB_scen hcover hchains hD (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

end FlagshipUncondExt

/-! ## §6  Fast `decide +kernel` Smoke Tests -/

section SmokeTestsExt

theorem smoke_poolMode_etaSq :
    QuarticPoolMode.vor2D.etaSq 2 = 16 / 27 ∧
    QuarticPoolMode.hkz3.etaSq 2 = 1 ∧
    QuarticPoolMode.vor2D.etaSq 4 = 256 / 729 ∧
    QuarticPoolMode.hkz3.etaSq 4 = 1 := by
  decide +kernel

theorem smoke_checkT3wFjClosedQ_ok :
    checkT3wFjClosedQ 11 2 (1 / 10) = true ∧
    checkT3wFjClosedQ 11 5 (1 / 10) = false := by
  decide +kernel

theorem smoke_checkStage2RhoT3wEtaQ_both :
    checkStage2RhoT3wEtaQ 11 2 2 16 1 (13 / 10) (1 / 10) (etaVor2D 2) = true ∧
    checkStage2RhoT3wEtaQ 11 2 2 16 1 (13 / 10) (1 / 10) 1 = true := by
  decide +kernel

theorem smoke_checkPddLogCertQ_ok :
    checkPddLogCertQ 2 100 [(2, 1)] 10 6 7 1 1 10 = true := by
  decide +kernel

theorem smoke_checkStage2RhoT3wPddRowEtaQ_both :
    let row : Stage2RhoT3wPddRow := ⟨10, 7, 1, 1, 10⟩
    checkStage2RhoT3wPddRowEtaQ 11 2 2 16 100 [(2, 1)] (13 / 10) (1 / 10) (etaVor2D 2) 6 row = true ∧
    checkStage2RhoT3wPddRowEtaQ 11 2 2 16 100 [(2, 1)] (13 / 10) (1 / 10) 1 6 row = true := by
  decide +kernel

end SmokeTestsExt

end LonelyRunner.QuarticFlagDispatchExt
