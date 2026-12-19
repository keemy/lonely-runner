module

public import LonelyRunner.Sieve.QuarticStage0Boost

@[expose] public section

/-! # Stage-2 Boost / Early-N2 Tail-Cut Fusion & Branch-Coupled `Lagrange-(C, E')` (`QuarticBoostN2Fusion`)

100%-sound, pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`,
zero `native_decide`) additive companion module layered cleanly on top of `QuarticStage0Boost`
and `QuarticN2Kernel`, implementing Track #4 of Wave N3:

1. **§1 Unconditional Edmonds Rank-1 Boost (`rpp_closure_of_coloopLambda_boost_uncond`,
   `rpp_entry_closure_boost_uncond`):**
   Removes the `(coloopSet V).card < j` guard on the Edmonds rank-1 sum refutation in
   `QuarticStage0Boost.rpp_closure_of_coloopLambda_boost`: when `(coloopSet V).card = j`,
   `C = (coloopSet V)ᶜ` has `matroidRank V C = 1` and closes directly at `λ = 0` via the Edmonds
   matroid-union polytope, unlocking Edmonds unconditionally for ALL `s ≤ j` (including `sMax = 11`
   on `k = 20` `(r = 5, a = 8)`).

2. **§2 Sharp Quadratic Branch A & `W_C`-Range Branch B (`checkT3wBoostBranchASharpQ`,
   `checkT3wBoostBranchBRangeQ`, `checkT3wBoostSharpQ`, `checkRhoT3wBoostSharpEtaQ`):**
   - Replaces the decoupled `oneM * (2 + (k - 1) * a + b * wRem)` in `checkT3wBoostBranchAQ`
     with the exact piecewise-quadratic `(2 + (k - 1) * a + b * x) * ((1 - 1 / (2 W_hi)) - x / W_hi)`
     over `x ∈ [0, min(xMax - 1/2, W_hi - 1/2)]` via `quad_le_of_checkQuadLeQ_boost`.
   - Adds `[xLo, xHi]` range checker `checkT3wBoostBranchBRangeQ` for Branch B (`k₀ ∉ C`),
     enabling exact `W_C`-split Boost–Lagrange coupling.

3. **§3 Coupled `Lagrange-(C, E')`, Coupled `TailLe` 4-Block Lagrange & Branch-Coupled
   Boost–Lagrange Closure:**
   - `stage2_lagrange_coupled_not_mem_C_closed`: when `k₀ ∉ C` (even if `ρ_hi ≥ 1 / (2 W_hi)`!),
     eliminates the `μ_E * ρ_hi * W` double-counting and `endC * endE` endpoint split slack via
     the exact partition `∑_C w_i + ∑_{E'} w_i = W - 1/2` for `μ_C ≥ μ_E ≥ 0`.
   - `stage2_lagrange_coupled_mem_C_closed`: when `k₀ ∈ C`, factors `k₀` out of `C`
     (`C' = C \ {k₀}`, `∑_{C'} w_i ≤ ρ_hi W - 1/2`, `∑_{C'} w_i + ∑_{Cᶜ} w_i = W - 1/2`),
     recovering the sharp `u_{k₀} = 1` factor even when `ρ_hi ≥ 1 / (2 W_hi)`.
   - `stage2_lagrange_tailLe_coupled_closed`: upgrades `QuarticN2Kernel.stage2_lagrange_tailLe_closed`
     for `μ_E ≤ min(μ_C, μ_T)` by eliminating `μ_E * (ρ_hi W + W_cut)` double-counting.
   - `stage2_branch_coupled_dmax_eta_closed` & `stage2_branch_coupled_pdd_eta_closed`:
     exhaustive `k₀ ∈ C` vs `k₀ ∉ C` branch coupling (Branch A closed by Sharp Quadratic Boost
     OR Coupled `k₀ ∈ C` Lagrange; Branch B split at `xCut` into `[0, xCut]` Coupled `k₀ ∉ C`
     Lagrange + `[xCut, xCap]` Branch B Boost).

4. **§4 Unified Fused Stage-2 Witness (`QuarticStage2WitnessFused`) & Composable
   `FusedShardedRound` / `FusedLadderValid`:**
   Fuses `QuarticStage0Boost` (`t3wBoost*`, `rhoT3wBoost*`), Wave N2 (`tailGe*`,
   `tailLeLagrange*`, telescoping `WTailLayer`), and our new §1–§3 witnesses into a single
   pure-kernel `FusedLadderValid` that bridges cleanly into frozen `QuarticN2Kernel.N2ShardedLadderValid`.
-/

namespace LonelyRunner.QuarticBoostN2Fusion

open scoped BigOperators Matrix RealInnerProductSpace
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.FlagGeometry LonelyRunner.TorusRpp LonelyRunner.FlagDispatch
open LonelyRunner.LemmaWPlus LonelyRunner.GenumCaps LonelyRunner.GenumCapsExtra
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.Voronoi2DPooling LonelyRunner.ColoopLambdaShift
open LonelyRunner.QuarticSharpCore LonelyRunner.QuarticFlagDispatch
open LonelyRunner.QuarticFlagDispatchExt LonelyRunner.QuarticColoopBridge
open LonelyRunner.QuarticIgnitionBridge LonelyRunner.QuarticN2Kernel
open LonelyRunner.QuarticStage0Boost

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

/-! ## §1  Unconditional Edmonds Rank-1 Boost (`s ≤ j`) -/

section UnconditionalEdmondsBoost

set_option maxHeartbeats 800000 in
/-- **Unconditional Edmonds Rank-1 Boost (`rpp_closure_of_coloopLambda_boost_uncond`):**
Strengthens `QuarticStage0Boost.rpp_closure_of_coloopLambda_boost` by removing the
`(coloopSet V).card < j` guard on the Edmonds rank-1 sum refutation: when `(coloopSet V).card = j`,
`C = (coloopSet V)ᶜ` has `matroidRank V C = 1` and closes directly at `λ = 0` via the Edmonds
matroid-union polytope! -/
theorem rpp_closure_of_coloopLambda_boost_uncond {n j : ℕ}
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
      ((coloopSet V).card < j → C.card ≤ n - j - 1) ∧
      matroidRank V C = 1 ∧
      (∀ qEff : ℝ,
        (∀ i ∈ C, q i * (1 - subsetWeight q (fun k => (v k : ℝ)) C /
            subsetWeight q (fun k => (v k : ℝ)) Finset.univ) ≤ qEff) →
        ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
      (∀ qSumEff : ℝ,
        (1 - subsetWeight q (fun k => (v k : ℝ)) C /
            subsetWeight q (fun k => (v k : ℝ)) Finset.univ) * (∑ i ∈ C, q i) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1)) := by
  classical
  by_cases hS_lt : (coloopSet V).card < j
  · obtain ⟨C, hC_disj, hC2, hC_le, hC_lt, hC_rk, hnot_pt, hnot_ed_lt⟩ :=
      rpp_closure_of_coloopLambda_boost hj1 hjn hprev hv q hq hq_le B_int V hV_intSpan hV_dim
        hvV hR0 hRR hQ_col hround hshift
    exact ⟨C, hC_disj, hC2, hC_le, hC_lt, hC_rk, hnot_pt, hnot_ed_lt hS_lt⟩
  · -- Case `(coloopSet V).card = j`: `C := (coloopSet V)ᶜ` has `|C| = n - j` and `matroidRank V C = 1`.
    set S : Finset (Fin n) := coloopSet V
    set C : Finset (Fin n) := Sᶜ
    set vR : Fin n → ℝ := fun k => (v k : ℝ)
    set g : ℝ := 1 / ((n : ℝ) + 1)
    have hg_nn : 0 ≤ g := by positivity
    have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
    have hS_col : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V := fun i hi => mem_coloopSet.mp hi
    have hS_rk_add : S.card + matroidRank V C = j + 1 := by
      have h := coloop_card_add_core_rank V
      change S.card + matroidRank V C = Module.finrank ℝ V at h
      omega
    have hC_ne : C.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hSc_rk0 : matroidRank V C = 0 := by rw [hemp]; exact matroidRank_empty V
      have hS_eq_n : S.card = n := by
        have := Finset.card_compl S
        rw [show Sᶜ = ∅ from hemp, Finset.card_empty, Fintype.card_fin] at this
        omega
      omega
    have hC_rk_pos : 1 ≤ matroidRank V C := one_le_matroidRank_of_pos_real hvR_pos hvV hC_ne
    have hS_eq_j : S.card = j := by omega
    have hC_rk1 : matroidRank V C = 1 := by omega
    have hC_card : C.card = n - j := by
      have := Finset.card_compl S
      rw [Fintype.card_fin, hS_eq_j] at this
      exact this
    have hC_disj : Disjoint S C := disjoint_compl_right
    have hS_bud0 : ∀ i ∈ S, R * Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ 0 i) ≤ 1 / 2 - g := by
      intro i _
      rw [shiftedLeverage_zero]
      have h1 : q i * leverageScore q hq (V ⊓ wOrthogonal q vR) i ≤ Q_max :=
        (mul_le_mul_of_nonneg_left (leverageScore_le_one q hq _ i) (hq i).le).trans
          (by rw [mul_one]; exact hq_le i)
      have h2 : R * Real.sqrt (q i * leverageScore q hq (V ⊓ wOrthogonal q vR) i) ≤ Real.sqrt Q_max * R := by
        rw [mul_comm (Real.sqrt Q_max) R]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hR0
      have hQ_col_R : Real.sqrt Q_max * R ≤ 1 / 2 - g :=
        (mul_le_mul_of_nonneg_left hRR (Real.sqrt_nonneg Q_max)).trans hQ_col
      exact h2.trans hQ_col_R
    -- Pointwise refutation on `C = Sᶜ` via `rpp_closure_of_coloopLambda_boost`?
    -- Note: `rpp_closure_of_coloopLambda_boost` returns `C' ⊆ Sᶜ` with `C' = Sᶜ` when `S.card = j`,
    -- or even simpler: `hS_lt` is false, so `rpp_closure_of_coloopLambda_boost`'s `C'` has `2 ≤ C'.card ≤ n - j`,
    -- wait: we want BOTH pointwise AND Edmonds on the SAME `C = Sᶜ`, so we prove pointwise on `C = Sᶜ`
    -- directly using `hasTorusMargins_of_contract_intSpan_mem_convexHull_bases` + `LRC(|C|)`!
    have hpt_C : ∀ qEff : ℝ,
        (∀ i ∈ C, q i * (1 - subsetWeight q vR C / subsetWeight q vR Finset.univ) ≤ qEff) →
        ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - g) := by
      intro qEff hqEff hle
      -- On `contractSubspace V C`, every `i ∈ S` is a coloop (`ℓ' i = 1` on `S`, `0` on `C`).
      let ℓ' : Fin n → ℝ := fun i => if i ∈ C then 0 else shiftedFlagMargin q hq V vR S 0 g R i
      have hℓ'_nn : ∀ i, 0 ≤ ℓ' i := fun i => by
        dsimp only [ℓ']; split_ifs
        · exact le_rfl
        · exact shiftedFlagMargin_nonneg q hq V vR S 0 hg_nn hR0 i
      have hℓ'_rk : ∀ G : Finset (Fin n), ∑ i ∈ G, ℓ' i ≤ (matroidRank (contractSubspace V C) G : ℝ) := by
        intro G
        have hℓ'_eq : ∀ i, ℓ' i = if i ∈ S then 1 else 0 := fun i => by
          dsimp only [ℓ', C, shiftedFlagMargin]; by_cases hi : i ∈ S <;> simp [hi]
        have hsum_G : ∑ i ∈ G, ℓ' i = ((G ∩ S).card : ℝ) := by
          have h1 : ∀ i ∈ G, ℓ' i = if i ∈ S then (1 : ℝ) else 0 := fun i _ => hℓ'_eq i
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
        rw [hsum_G]
        have hGS_col : G ∩ S ⊆ coloopSet (contractSubspace V C) := by
          intro i hi
          rcases Finset.mem_inter.mp hi with ⟨_, hiS⟩
          refine mem_coloopSet.mpr ⟨hS_col i hiS, fun k hkC => ?_⟩
          have hki : k ≠ i := fun h => (Finset.mem_compl.mp hkC) (h ▸ hiS)
          simp [Pi.single_eq_of_ne hki]
        have hrk_G := matroidRank_union_coloops (contractSubspace V C) G
        have hle_card : (G ∩ S).card ≤ (G ∩ coloopSet (contractSubspace V C)).card :=
          Finset.card_le_card fun i hi => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1, hGS_col hi⟩
        exact_mod_cast (by omega : (G ∩ S).card ≤ matroidRank (contractSubspace V C) G)
      obtain ⟨ℓ'', hℓ''_mem, hℓ''_ge⟩ :=
        indep_polytope_le_convex_bases (contractSubspace V C) ℓ' hℓ'_nn hℓ'_rk
      have htorus_C : HasTorusMargins (contractSubspace V C) ℓ' := by
        have hmar'' : HasTorusMargins (contractSubspace V C) ℓ'' := by
          rw [hV_intSpan] at hℓ''_mem ⊢
          exact hasTorusMargins_of_contract_intSpan_mem_convexHull_bases B_int C hℓ''_mem
        exact hmar''.mono hℓ''_ge
      -- Lift `LRC(|C|)` on `C` and round at `lam = 0`!
      have hv_inj := injective_of_counterexample_of_prev hprev hv
      let eC : Fin C.card ≃ ↥C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
      let vC : Fin C.card → ℕ := fun a => v (eC a).1
      have hvC_pos : ∀ a, 0 < vC a := fun a => hv.1 (eC a).1
      have hC_lt_n : C.card < n := by omega
      obtain ⟨t, _, ht⟩ := hprev C.card hC_lt_n vC
        (fun a b hab => eC.injective (Subtype.ext (hv_inj hab))) hvC_pos
      have htC : ∀ i ∈ C, 1 / ((C.card : ℝ) + 1) ≤ dist1 (t * vR i) := by
        intro i hi
        let a : Fin C.card := eC.symm ⟨i, hi⟩
        have ha := ht a
        have heq : (vC a : ℝ) = vR i := by
          dsimp only [vC, a, vR]; rw [Equiv.apply_symm_apply]
        rw [heq] at ha; rw [dist1_eq_distToInt, mul_comm]; exact ha
      have hθ0_V : (fun i => t * vR i) ∈ V := V.smul_mem t hvV
      rcases htorus_C (fun i => t * vR i) with ⟨ψ, hψ_ctr, z_shift, hψ_dist⟩
      have hψV : ψ ∈ V := hψ_ctr.1
      have hψC : ∀ i ∈ C, ψ i = 0 := hψ_ctr.2
      let θ : Fin n → ℝ := fun i => t * vR i + ψ i
      have hθV : θ ∈ V := V.add_mem hθ0_V hψV
      have hθ_off : ∀ i ∉ S, g + R * Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ 0 i) ≤ dist1 (θ i) := by
        intro i hiS
        have hiC : i ∈ C := Finset.mem_compl.mpr hiS
        have h1 : θ i = t * vR i := by dsimp [θ]; rw [hψC i hiC, add_zero]
        rw [h1]
        have hlev_le := mul_shiftedLeverage_rank1_le hq hvV hvR_pos le_rfl zero_le_one hC_disj hC_rk1 hiC
        have hqh_le : q i * shiftedLeverage q hq V vR Sᶜ 0 i ≤ qEff := hlev_le.trans (hqEff i hiC)
        have hsq_le : Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ 0 i) ≤ Real.sqrt qEff :=
          Real.sqrt_le_sqrt hqh_le
        have hmul : R * Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ 0 i) ≤ Real.sqrt qEff * R := by
          rw [mul_comm (Real.sqrt qEff) R]
          exact mul_le_mul_of_nonneg_left hsq_le hR0
        linarith [htC i hiC]
      have hθ_on : ∀ i ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ i) := by
        intro i hiS
        have hiC : i ∉ C := Finset.disjoint_left.mp hC_disj hiS
        have h1 := hψ_dist i
        have hdist_eq : dist1 (t * vR i + ψ i + (z_shift i : ℝ)) = dist1 (θ i) := by
          dsimp [θ]; exact dist1_add_int (t * vR i + ψ i) (z_shift i)
        rw [hdist_eq] at h1
        dsimp only [ℓ'] at h1
        simp only [hiC, ↓reduceIte, shiftedFlagMargin, hiS] at h1
        linarith
      rcases hround θ hθV with ⟨z_sum, hyV, hnorm⟩
      exact theorem_G_T1_coloopLambda_at_point hv q hq V hvV S 0 hR0 le_rfl θ
        hθ_off hθ_on hS_bud0 z_sum hyV hnorm
    -- Unconditional Edmonds refutation on `C = Sᶜ` at `λ = 0`!
    have hed_C : ∀ qSumEff : ℝ,
        (1 - subsetWeight q vR C / subsetWeight q vR Finset.univ) * (∑ i ∈ C, q i) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * g + 2 * R * Real.sqrt qSumEff ≤ 1) := by
      intro qSumEff hqSum hle_ed
      let ℓ : Fin n → ℝ := shiftedFlagMargin q hq V vR S 0 g R
      have hℓ_nn : ∀ i, 0 ≤ ℓ i := fun i => shiftedFlagMargin_nonneg q hq V vR S 0 hg_nn hR0 i
      have hsum_C_le : ∑ i ∈ C, ℓ i ≤ 1 := by
        have hsum_eq : ∑ i ∈ C, ℓ i =
            2 * (C.card : ℝ) * g +
              2 * R * ∑ i ∈ C, Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ 0 i) := by
          have h1 : ∑ i ∈ C, ℓ i = ∑ i ∈ C, (2 * g +
              2 * R * Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ 0 i)) :=
            Finset.sum_congr rfl fun i hi => by
              simp only [ℓ, shiftedFlagMargin, Finset.mem_compl.mp hi, ↓reduceIte]
          rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
        have hcs_sum := sum_sqrt_mul_shiftedLeverage_rank1_le hq hvV hvR_pos le_rfl zero_le_one hC_disj hC_rk1
        have hsq_le : Real.sqrt ((1 - subsetWeight q vR C / subsetWeight q vR Finset.univ) * ∑ i ∈ C, q i) ≤
            Real.sqrt qSumEff := Real.sqrt_le_sqrt hqSum
        have hmul : 2 * R * ∑ i ∈ C, Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ 0 i) ≤
            2 * R * Real.sqrt qSumEff :=
          mul_le_mul_of_nonneg_left (hcs_sum.trans hsq_le) (by linarith)
        linarith
      have hindep : ∀ E : Finset (Fin n), ∑ i ∈ E, ℓ i ≤ (matroidRank V E : ℝ) := by
        intro E
        have hunion : (E ∩ S) ∪ (E \ S) = E := by
          ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdisj : Disjoint (E ∩ S) (E \ S) := Finset.disjoint_left.mpr fun i h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hsplit : ∑ i ∈ E, ℓ i = ((E ∩ S).card : ℝ) + ∑ i ∈ E \ S, ℓ i := by
          conv_lhs => rw [← hunion]
          rw [Finset.sum_union hdisj]; congr 1
          have h1 : ∀ i ∈ E ∩ S, ℓ i = 1 := fun i hi => by
            simp only [ℓ, shiftedFlagMargin, (Finset.mem_inter.mp hi).2, ↓reduceIte]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsplit, matroidRank_union_coloops V E, Nat.cast_add]
        by_cases hemp : E \ S = ∅
        · rw [hemp, Finset.sum_empty, matroidRank_empty V, Nat.cast_zero]
        · have hne : (E \ S).Nonempty := Finset.ne_empty_iff_nonempty.mp hemp
          have hrk_pos : 1 ≤ matroidRank V (E \ S) := one_le_matroidRank_of_pos_real hvR_pos hvV hne
          have hsub_C : E \ S ⊆ C := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
          have hsum_le : ∑ i ∈ E \ S, ℓ i ≤ ∑ i ∈ C, ℓ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_C fun i _ _ => hℓ_nn i
          have hrk_cast : (1 : ℝ) ≤ (matroidRank V (E \ S) : ℝ) := by exact_mod_cast hrk_pos
          linarith
      obtain ⟨ℓ', hℓ'_mem, hℓ'_ge⟩ := indep_polytope_le_convex_bases V ℓ hℓ_nn hindep
      have hmar' : HasTorusMargins V ℓ' := by
        rw [hV_intSpan] at hℓ'_mem ⊢
        exact hasTorusMargins_of_intSpan_mem_convexHull_bases B_int hℓ'_mem
      rcases (hmar'.mono hℓ'_ge) 0 with ⟨θ, hθV, z_shift, hθ_dist⟩
      have hθ_off : ∀ i ∉ S, g + R * Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ 0 i) ≤ dist1 (θ i) := by
        intro i hi
        have h1 := hθ_dist i
        have hdist_eq : dist1 ((0 : Fin n → ℝ) i + θ i + (z_shift i : ℝ)) = dist1 (θ i) := by
          simp only [Pi.zero_apply, zero_add]; exact dist1_add_int (θ i) (z_shift i)
        rw [hdist_eq] at h1; unfold ℓ shiftedFlagMargin at h1; simp only [hi, ↓reduceIte] at h1; linarith
      have hθ_on : ∀ i ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ i) := by
        intro i hi
        have h1 := hθ_dist i
        have hdist_eq : dist1 ((0 : Fin n → ℝ) i + θ i + (z_shift i : ℝ)) = dist1 (θ i) := by
          simp only [Pi.zero_apply, zero_add]; exact dist1_add_int (θ i) (z_shift i)
        rw [hdist_eq] at h1; unfold ℓ shiftedFlagMargin at h1; simp only [hi, ↓reduceIte] at h1; linarith
      rcases hround θ hθV with ⟨z_sum, hyV, hnorm⟩
      exact theorem_G_T1_coloopLambda_at_point hv q hq V hvV S 0 hR0 le_rfl θ
        hθ_off hθ_on hS_bud0 z_sum hyV hnorm
    exact ⟨C, hC_disj, by omega, by omega, fun hlt => (hS_lt hlt).elim, hC_rk1, hpt_C, hed_C⟩

/-- Unconditional-Edmonds `QuarticRppEntryIgnition` closure (`rpp_entry_closure_boost_uncond`). -/
theorem rpp_entry_closure_boost_uncond {n j : ℕ} (e : QuarticRppEntryIgnition)
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (B_int : Fin (j + 1) → Fin n → ℤ)
    (V : Submodule ℝ (Fin n → ℝ))
    (hV_intSpan : V = Submodule.span ℝ
      (Set.range fun r : Fin (j + 1) => fun k : Fin n => (B_int r k : ℝ)))
    (hV_dim : Module.finrank ℝ V = j + 1)
    (hvV : (fun k => (v k : ℝ)) ∈ V)
    (hj_eq : e.j = j)
    (hS_le : (coloopSet V).card < j → (coloopSet V).card ≤ e.sMax)
    {R : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ (e.r_rad : ℝ))
    {W_lo W_hi : ℚ} {tailGeCtx : Option (ℕ × ℚ)}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (htail : TailGeValid (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ tailGeCtx)
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (wProjOff (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
          (fun s => (v s : ℝ)) (θ - fun k => (z k : ℝ))) ≤ R ^ 2)
    (hchk : e.check n W_lo W_hi tailGeCtx = true) :
    ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧
      2 ≤ C.card ∧ C.card ≤ n - j ∧
      ((coloopSet V).card < j → C.card ≤ n - j - 1) ∧
      matroidRank V C = 1 ∧
      (∀ qEff : ℝ,
        (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
          (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
        ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
      (∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1)) := by
  by_cases hS_lt : (coloopSet V).card < j
  · obtain ⟨C, h1, h2, h3, h4, h5, h6, h7⟩ :=
      rpp_entry_closure_boost e hj1 hjn hprev hv k₀ hmax B_int V hV_intSpan hV_dim hvV hj_eq
        hS_le hR0 hRR hW_lo hW_hi htail hround hchk
    exact ⟨C, h1, h2, h3, h4, h5, h6, h7 hS_lt⟩
  · -- When `¬ (coloopSet V).card < j`, we only need `hQ_col` from `e.check` and apply `rpp_closure_of_coloopLambda_boost_uncond`!
    have hQ_col : Real.sqrt (2 : ℝ) * (e.r_rad : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
      have hQ_col_of : ∀ (hr0 : (0 : ℚ) ≤ e.r_rad)
          (hQ2 : 2 * e.r_rad ^ 2 ≤ (1 / 2 - 1 / ((n : ℚ) + 1)) ^ 2),
          Real.sqrt 2 * (e.r_rad : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
        intro hr0 hQ2
        have hsq : (Real.sqrt 2 * (e.r_rad : ℝ)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          have h := Rat.cast_le (K := ℝ).mpr hQ2; push_cast at h; exact h
        have hlhs_nn : 0 ≤ Real.sqrt 2 * (e.r_rad : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr0)
        have hrhs_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show 2 ≤ n + 1 by omega)
          have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
          linarith
        nlinarith [sq_nonneg (Real.sqrt 2 * (e.r_rad : ℝ) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
      unfold QuarticRppEntryIgnition.check at hchk
      cases hkind : e.kind with
      | grid M_H M_q =>
        rw [hkind] at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨_, hrpp_chk⟩; rw [hj_eq] at hrpp_chk
        unfold checkRppColoopQuarticLevelBoundedFloorQ at hrpp_chk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrpp_chk
        exact hQ_col_of hrpp_chk.1.1.1 hrpp_chk.1.1.2.1
      | tang =>
        rw [hkind] at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨_, hrpp_chk⟩; rw [hj_eq] at hrpp_chk
        unfold checkRppColoopTangLevelBoundedQ at hrpp_chk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrpp_chk
        exact hQ_col_of hrpp_chk.1.1.1 hrpp_chk.1.1.2.1
    let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    have hq : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos (u i)
    have hq_le : ∀ i, q i ≤ 2 := fun i =>
      speedWeightQuartic_le_qMax ((div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i))
    obtain ⟨C, h1, h2, h3, h4, h5, h6, h7⟩ :=
      rpp_closure_of_coloopLambda_boost_uncond hj1 hjn hprev hv q hq hq_le B_int V hV_intSpan
        hV_dim hvV hR0 hRR hQ_col hround (fun hlt => (hS_lt hlt).elim)
    have hratio : subsetWeight q (fun s => (v s : ℝ)) C / subsetWeight q (fun s => (v s : ℝ)) Finset.univ =
        classWeightShareQuartic u C := by
      have hMpos : (0 : ℝ) < (v k₀ : ℝ) := Nat.cast_pos.mpr (hv.1 k₀)
      have hM2 : (0 : ℝ) < (v k₀ : ℝ) ^ 2 := sq_pos_of_pos hMpos
      have hsub : ∀ A : Finset (Fin n),
          subsetWeight q (fun s => (v s : ℝ)) A = (v k₀ : ℝ) ^ 2 * ∑ s ∈ A, rppWQuartic (u s) := by
        intro A
        unfold subsetWeight coordWeight rppWQuartic u q
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have : (v k₀ : ℝ) ^ 2 * ((v s : ℝ) / (v k₀ : ℝ)) ^ 2 = (v s : ℝ) ^ 2 := by
          field_simp [hMpos.ne']
        rw [mul_div_assoc', this]
      rw [hsub C, hsub Finset.univ, mul_div_mul_left _ _ hM2.ne']
      rfl
    refine ⟨C, h1, h2, h3, h4, h5, ?_, ?_⟩
    · intro qEff hqEff; rw [← hratio] at hqEff; exact h6 qEff hqEff
    · intro qSumEff hqSum; rw [← hratio] at hqSum; exact h7 qSumEff hqSum

end UnconditionalEdmondsBoost

/-! ## §2  Sharp Quadratic Branch A & `W_C`-Range Branch B Checkers -/

section SharpBoostCheckers

/-- Single subinterval `[lo, hi]` checker for Sharp Branch A (`k₀ ∈ C`, `x = W_C - 1/2 ∈ [lo, hi]`):
closes via pointwise `T3w_A` (`Fj * (1 - 1/(2 W_hi)) ≤ 2 gap²`) OR exact quadratic Edmonds rank-1 sum
`Fj * (2 + (k - 1) * a + b * x) * ((1 - 1/(2 W_hi)) - (1/W_hi) * x) ≤ (1 - 2 k g)²`! -/
def checkT3wBoostBranchASegQ (n k : ℕ) (allowEdmonds : Bool) (W_hi Fj lo hi : ℚ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let gap : ℚ := 1 / ((k : ℚ) + 1) - g
  let oneM0 : ℚ := 1 - (1 / 2) / W_hi
  let cSlope : ℚ := 1 / W_hi
  if decide (hi < lo) then true
  else if decide (Fj * oneM0 ≤ 2 * gap * gap) then true
  else if allowEdmonds && decide (2 * (k : ℚ) * g < 1) then
    let rhs : ℚ := (1 - 2 * (k : ℚ) * g) ^ 2
    quarticTangents.any fun ab =>
      checkQuadLeQ Fj (2 + ((k - 1 : ℕ) : ℚ) * ab.1) ab.2 oneM0 cSlope lo hi rhs
  else false

/-- Piecewise cover of `[cur, hi]` by cut points `cuts : List ℚ` for Sharp Branch A. -/
def checkT3wBoostBranchACutsAux (n k : ℕ) (allowEdmonds : Bool) (W_hi Fj hi cur : ℚ) : List ℚ → Bool
  | [] => checkT3wBoostBranchASegQ n k allowEdmonds W_hi Fj cur hi
  | c :: rest =>
    if decide (c ≤ cur) then checkT3wBoostBranchACutsAux n k allowEdmonds W_hi Fj hi cur rest
    else if decide (hi ≤ c) then checkT3wBoostBranchASegQ n k allowEdmonds W_hi Fj cur hi
    else checkT3wBoostBranchASegQ n k allowEdmonds W_hi Fj cur c &&
      checkT3wBoostBranchACutsAux n k allowEdmonds W_hi Fj hi c rest

/-- Full Sharp Quadratic Branch A (`k₀ ∈ C`) checker on `x = W_C - 1/2 ∈ [0, min(xMax - 1/2, W_hi - 1/2)]`. -/
def checkT3wBoostBranchASharpQ (n k : ℕ) (allowEdmonds : Bool) (W_hi xMax Fj : ℚ) (cuts : List ℚ) : Bool :=
  if decide (2 ≤ k ∧ k ≤ n ∧ 1 / 2 ≤ W_hi ∧ 0 ≤ Fj) then
    let hi : ℚ := min (xMax - 1 / 2) (W_hi - 1 / 2)
    if decide (hi < 0) then true
    else checkT3wBoostBranchACutsAux n k allowEdmonds W_hi Fj hi 0 cuts
  else false

/-- Branch B (`k₀ ∉ C`) range checker on `W_C ∈ [xLo, min xHi (W_hi - 1/2)]` (enables `W_C`-split!). -/
def checkT3wBoostBranchBRangeQ (n k : ℕ) (allowEdmonds : Bool) (W_hi xLo xHi Fj : ℚ) (cuts : List ℚ) : Bool :=
  if decide (2 ≤ k ∧ k ≤ n ∧ 1 / 2 ≤ W_hi ∧ 0 ≤ Fj ∧ 0 ≤ xLo) then
    let hi : ℚ := min xHi (W_hi - 1 / 2)
    if decide (hi < xLo) then true
    else checkT3wBoostBranchBCutsAux n k allowEdmonds W_hi Fj hi xLo cuts
  else false

/-- Upgraded unconditional boosted `T3w` checker using Sharp Quadratic Branch A + Branch B! -/
def checkT3wBoostSharpQ (n k : ℕ) (allowEdmonds : Bool) (W_hi Fj : ℚ) (cutsA cutsB : List ℚ) : Bool :=
  checkT3wBoostBranchASharpQ n k allowEdmonds W_hi W_hi Fj cutsA &&
  checkT3wBoostBranchBQ n k allowEdmonds W_hi (W_hi - 1 / 2) Fj cutsB

/-- Upgraded `ρ`-coupled boosted `T3w` checker using Sharp Quadratic Branch A + Branch B! -/
def checkRhoT3wBoostSharpEtaQ (n k j M dCap : ℕ) (allowEdmonds : Bool)
    (W_hi Fj etaSq : ℚ) (cutsA cutsB : List ℚ) : Bool :=
  let th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  let rhoHi : ℚ := (dCap : ℚ) ^ 2 * th2
  decide (1 ≤ j ∧ 2 ≤ k ∧ k ≤ n ∧ 1 ≤ dCap ∧ 0 < M ∧ 1 / 2 ≤ W_hi ∧ 0 ≤ Fj ∧ 0 ≤ th2) &&
  (decide (rhoHi * W_hi < 1 / 2) || checkT3wBoostBranchASharpQ n k allowEdmonds W_hi (rhoHi * W_hi) Fj cutsA) &&
  checkT3wBoostBranchBQ n k allowEdmonds W_hi (rhoHi * W_hi) Fj cutsB

/-- Upgraded PDD-coupled boosted `ρ-T3w` checker using Sharp Quadratic Branch A + Branch B! -/
def checkRhoT3wBoostSharpPddRowEtaQ (n k j M N_Q : ℕ) (facs : List (ℕ × ℕ)) (allowEdmonds : Bool)
    (W_hi Fj etaSq B0 : ℚ) (cutsA cutsB : List ℚ) (row : Stage2RhoT3wPddRow) : Bool :=
  decide (2 ≤ row.Gp) &&
  checkPddLogCertQ k N_Q facs row.Gp B0 row.m_c row.k_c row.c_c row.d_c &&
  checkRhoT3wBoostSharpEtaQ n k j M (row.Gp - 1) allowEdmonds W_hi Fj etaSq cutsA cutsB

private theorem branchA_seg_closed {n k : ℕ} {allowEdmonds : Bool}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {C : Finset (Fin n)} (hk_eq : C.card = k) (hk₀C : k₀ ∈ C)
    {W_hi Fj lo hi : ℚ} {R : ℝ} (_hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hWhi_half : (1 / 2 : ℚ) ≤ W_hi) (hFj0 : 0 ≤ Fj)
    (hx_lo : (lo : ℝ) ≤ (∑ i ∈ C.erase k₀, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ))))
    (hx_hi : (∑ i ∈ C.erase k₀, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ (hi : ℝ))
    (hnot_pt : ∀ qEff : ℝ,
      (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
      ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hnot_ed : allowEdmonds = true →
      ∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1))
    (hchk : checkT3wBoostBranchASegQ n k allowEdmonds W_hi Fj lo hi = true) :
    False := by
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax i)⟩
  have hk₀ : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
  set x : ℝ := ∑ i ∈ C.erase k₀, rppWQuartic (u i)
  have hlo_le_hi : lo ≤ hi := by
    have : (lo : ℝ) ≤ (hi : ℝ) := hx_lo.trans hx_hi
    exact_mod_cast this
  have hnot_lt : ¬ hi < lo := not_lt.mpr hlo_le_hi
  unfold checkT3wBoostBranchASegQ at hchk
  simp only [hnot_lt, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
  have hW_pos : 0 < totalWQuartic u :=
    Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
  have hWhi_pos : (0 : ℝ) < (W_hi : ℝ) := by
    have h1 : ((1 / 2 : ℚ) : ℝ) ≤ (W_hi : ℝ) := Rat.cast_le.mpr hWhi_half
    push_cast at h1; linarith
  have hWC_eq : ∑ i ∈ C, rppWQuartic (u i) = 1 / 2 + x := by
    have h1 := Finset.add_sum_erase C (fun i => rppWQuartic (u i)) hk₀C
    rw [hk₀, rppWQuartic_one] at h1
    linarith
  have h1m_le : 1 - classWeightShareQuartic u C ≤ 1 - (1 / 2 + x) / (W_hi : ℝ) := by
    unfold classWeightShareQuartic
    rw [hWC_eq]
    have hx_nn : 0 ≤ x := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
    have hdiv : (1 / 2 + x) / (W_hi : ℝ) ≤ (1 / 2 + x) / totalWQuartic u :=
      div_le_div_of_nonneg_left (by linarith) hW_pos hW_hi
    linarith
  have h1m_nn : 0 ≤ 1 - classWeightShareQuartic u C := by
    unfold classWeightShareQuartic
    have hle : ∑ i ∈ C, rppWQuartic (u i) ≤ totalWQuartic u :=
      Finset.sum_le_univ_sum_of_nonneg fun i => rppWQuartic_nonneg (u i)
    have hdiv : (∑ i ∈ C, rppWQuartic (u i)) / totalWQuartic u ≤ 1 := (div_le_one hW_pos).mpr hle
    linarith
  have hgap_nn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (show k + 1 ≤ n + 1 by omega)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hk1 hle)
  by_cases hpt : Fj * (1 - (1 / 2) / W_hi) ≤ 2 * (1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1)) *
      (1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1))
  · have hx_nn : 0 ≤ x := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
    have h1m0 : 1 - classWeightShareQuartic u C ≤ 1 - (1 / 2 : ℝ) / (W_hi : ℝ) := by
      have : (1 / 2 : ℝ) / (W_hi : ℝ) ≤ (1 / 2 + x) / (W_hi : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hWhi_pos.le
      linarith
    have hqEff : ∀ i ∈ C, speedWeightQuartic (u i) * (1 - classWeightShareQuartic u C) ≤
        2 * (1 - (1 / 2 : ℝ) / (W_hi : ℝ)) := fun i _ =>
      mul_le_mul (speedWeightQuartic_le_qMax (hu i).2) h1m0 h1m_nn (by norm_num)
    refine hnot_pt (2 * (1 - (1 / 2 : ℝ) / (W_hi : ℝ))) hqEff ?_
    rw [hk_eq]
    have hptR : (Fj : ℝ) * (1 - (1 / 2 : ℝ) / (W_hi : ℝ)) ≤
        2 * (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr hpt
      push_cast at h; nlinarith
    have h2m_nn : 0 ≤ 2 * (1 - (1 / 2 : ℝ) / (W_hi : ℝ)) := by
      have h1 : ((1 / 2 : ℚ) : ℝ) ≤ (W_hi : ℝ) := Rat.cast_le.mpr hWhi_half
      push_cast at h1
      have : (1 / 2 : ℝ) / (W_hi : ℝ) ≤ 1 := (div_le_one hWhi_pos).mpr h1
      linarith
    have hsq : (Real.sqrt (2 * (1 - (1 / 2 : ℝ) / (W_hi : ℝ))) * R) ^ 2 ≤
        (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h2m_nn]
      have h1 : 2 * (1 - (1 / 2 : ℝ) / (W_hi : ℝ)) * R ^ 2 ≤
          2 * (1 - (1 / 2 : ℝ) / (W_hi : ℝ)) * ((Fj : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hR_sq h2m_nn
      linarith
    nlinarith [hgap_nn]
  · simp only [hpt, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hed_cond : (allowEdmonds && decide (2 * (k : ℚ) * (1 / ((n : ℚ) + 1)) < 1)) = true
    · rw [hed_cond] at hchk
      simp only [↓reduceIte, List.any_eq_true] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hed_cond
      rcases hed_cond with ⟨hallow, h2kg⟩
      rcases hchk with ⟨ab, hab_mem, hquad_ok⟩
      have hB_pos : (0 : ℝ) < (ab.2 : ℝ) := (speedWeightQuartic_le_tangent_ab hab_mem le_rfl).2.1
      have hsum_q_le : ∑ i ∈ C, speedWeightQuartic (u i) ≤
          2 + ((k - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * x := by
        have hsplit : ∑ i ∈ C, speedWeightQuartic (u i) =
            2 + ∑ i ∈ C.erase k₀, speedWeightQuartic (u i) := by
          have h1 := Finset.add_sum_erase C (fun i => speedWeightQuartic (u i)) hk₀C
          rw [hk₀, speedWeightQuartic_one] at h1; linarith
        rw [hsplit]
        have hpt_tan : ∀ i ∈ C.erase k₀,
            speedWeightQuartic (u i) ≤ (ab.1 : ℝ) + (ab.2 : ℝ) * rppWQuartic (u i) := fun i _ =>
          (speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le).2.2
        have hsum_er : ∑ i ∈ C.erase k₀, speedWeightQuartic (u i) ≤
            ((C.erase k₀).card : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * x := by
          calc ∑ i ∈ C.erase k₀, speedWeightQuartic (u i)
              ≤ ∑ i ∈ C.erase k₀, ((ab.1 : ℝ) + (ab.2 : ℝ) * rppWQuartic (u i)) :=
                Finset.sum_le_sum hpt_tan
            _ = ((C.erase k₀).card : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * x := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        have hcard_er : (C.erase k₀).card = k - 1 := by rw [Finset.card_erase_of_mem hk₀C, hk_eq]
        rw [hcard_er] at hsum_er; linarith
      have hquad := quad_le_of_checkQuadLeQ_boost hquad_ok (by exact_mod_cast hFj0) hB_pos
        (by positivity : (0 : ℝ) ≤ ((1 / W_hi : ℚ) : ℝ)) hx_lo hx_hi
      have hqsum_nn : 0 ≤ ∑ i ∈ C, speedWeightQuartic (u i) :=
        Finset.sum_nonneg fun i _ => (speedWeightQuartic_pos (u i)).le
      set qSumEff : ℝ :=
        (2 + ((k - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * x) *
          ((1 - (1 / 2 : ℝ) / (W_hi : ℝ)) - (1 / (W_hi : ℝ)) * x)
      have h1m_eq : 1 - (1 / 2 + x) / (W_hi : ℝ) =
          (1 - (1 / 2 : ℝ) / (W_hi : ℝ)) - (1 / (W_hi : ℝ)) * x := by ring
      have hqSum_le : (1 - classWeightShareQuartic u C) * (∑ i ∈ C, speedWeightQuartic (u i)) ≤ qSumEff := by
        rw [mul_comm]
        have h1m_le' : 1 - classWeightShareQuartic u C ≤
            (1 - (1 / 2 : ℝ) / (W_hi : ℝ)) - (1 / (W_hi : ℝ)) * x := by linarith
        exact mul_le_mul hsum_q_le h1m_le' h1m_nn (hqsum_nn.trans hsum_q_le)
      have hqSumEff_nn : 0 ≤ qSumEff := (mul_nonneg h1m_nn hqsum_nn).trans hqSum_le
      have hFj_qSum : (Fj : ℝ) * qSumEff ≤ (1 - 2 * (k : ℝ) * (1 / ((n : ℝ) + 1))) ^ 2 := by
        push_cast at hquad; simpa [qSumEff] using hquad
      have hrhs_nn : 0 ≤ 1 - 2 * (k : ℝ) * (1 / ((n : ℝ) + 1)) := by
        have h := Rat.cast_lt (K := ℝ).mpr h2kg; push_cast at h; linarith
      refine hnot_ed hallow qSumEff hqSum_le ?_
      rw [hk_eq]
      have hsq : (2 * R * Real.sqrt qSumEff) ^ 2 ≤ (1 - 2 * (k : ℝ) * (1 / ((n : ℝ) + 1))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hqSumEff_nn]
        have h1 : 4 * R ^ 2 * qSumEff ≤ (Fj : ℝ) * qSumEff :=
          mul_le_mul_of_nonneg_right (by linarith) hqSumEff_nn
        linarith
      nlinarith [hrhs_nn]
    · rw [Bool.eq_false_iff.mpr hed_cond] at hchk; simp at hchk

private theorem branchA_cuts_closed {n k : ℕ} {allowEdmonds : Bool}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {C : Finset (Fin n)} (hk_eq : C.card = k) (hk₀C : k₀ ∈ C)
    {W_hi Fj hi : ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hWhi_half : (1 / 2 : ℚ) ≤ W_hi) (hFj0 : 0 ≤ Fj)
    (hnot_pt : ∀ qEff : ℝ,
      (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
      ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hnot_ed : allowEdmonds = true →
      ∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1))
    (cuts : List ℚ) (cur : ℚ)
    (hx_lo : (cur : ℝ) ≤ (∑ i ∈ C.erase k₀, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ))))
    (hx_hi : (∑ i ∈ C.erase k₀, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ (hi : ℝ))
    (hchk : checkT3wBoostBranchACutsAux n k allowEdmonds W_hi Fj hi cur cuts = true) :
    False := by
  induction cuts generalizing cur with
  | nil =>
    exact branchA_seg_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hk2 hkn hWhi_half hFj0
      hx_lo hx_hi hnot_pt hnot_ed hchk
  | cons c rest ih =>
    unfold checkT3wBoostBranchACutsAux at hchk
    by_cases h1 : c ≤ cur
    · simp only [h1, decide_true, ↓reduceIte] at hchk
      exact ih cur hx_lo hchk
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases h2 : hi ≤ c
      · simp only [h2, decide_true, ↓reduceIte] at hchk
        exact branchA_seg_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hk2 hkn hWhi_half hFj0
          hx_lo hx_hi hnot_pt hnot_ed hchk
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        rcases le_total (∑ i ∈ C.erase k₀, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ))) (c : ℝ) with hle | hge
        · exact branchA_seg_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hk2 hkn hWhi_half hFj0
            hx_lo hle hnot_pt hnot_ed hchk.1
        · exact ih c hge hchk.2

/-- Soundness of Sharp Quadratic Branch A (`branchA_boost_sharp_closed`). -/
theorem branchA_boost_sharp_closed {n k : ℕ} {allowEdmonds : Bool}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {C : Finset (Fin n)} (hk_eq : C.card = k) (hk₀C : k₀ ∈ C)
    {W_hi xMax Fj : ℚ} {cuts : List ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWC_le : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (xMax : ℝ))
    (hnot_pt : ∀ qEff : ℝ,
      (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
      ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hnot_ed : allowEdmonds = true →
      ∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1))
    (hchk : checkT3wBoostBranchASharpQ n k allowEdmonds W_hi xMax Fj cuts = true) :
    False := by
  unfold checkT3wBoostBranchASharpQ at hchk
  by_cases hpre : 2 ≤ k ∧ k ≤ n ∧ (1 / 2 : ℚ) ≤ W_hi ∧ 0 ≤ Fj
  · simp only [hpre, and_self, decide_true, ↓reduceIte] at hchk
    by_cases hneg : min (xMax - 1 / 2) (W_hi - 1 / 2) < 0
    · have hWC_ge : (1 / 2 : ℝ) ≤ ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) := by
        have h1 := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg ((v i : ℝ) / (v k₀ : ℝ))) hk₀C
        have hk0 : (v k₀ : ℝ) / (v k₀ : ℝ) = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
        rw [hk0, rppWQuartic_one] at h1; exact h1
      have hWC_le_W : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ) :=
        (Finset.sum_le_univ_sum_of_nonneg fun i => rppWQuartic_nonneg _).trans hW_hi
      have hmin_lt : ((min (xMax - 1 / 2) (W_hi - 1 / 2) : ℚ) : ℝ) < 0 := by exact_mod_cast hneg
      have hx_le : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) - 1 / 2 ≤
          ((min (xMax - 1 / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact le_min (by push_cast; linarith) (by push_cast; linarith)
      linarith
    · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
      rcases hpre with ⟨hk2, hkn, hWhi_half, hFj0⟩
      have hk0 : (v k₀ : ℝ) / (v k₀ : ℝ) = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
      have hWC_eq : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) =
          1 / 2 + ∑ i ∈ C.erase k₀, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) := by
        have h1 := Finset.add_sum_erase C (fun i => rppWQuartic ((v i : ℝ) / (v k₀ : ℝ))) hk₀C
        rw [hk0, rppWQuartic_one] at h1; linarith
      have hx_nn : (0 : ℝ) ≤ ∑ i ∈ C.erase k₀, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) :=
        Finset.sum_nonneg fun i _ => rppWQuartic_nonneg _
      have hWC_le_W : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ) :=
        (Finset.sum_le_univ_sum_of_nonneg fun i => rppWQuartic_nonneg _).trans hW_hi
      have hx_hi : ∑ i ∈ C.erase k₀, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤
          ((min (xMax - 1 / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
        rw [Rat.cast_min]; exact le_min (by push_cast; linarith) (by push_cast; linarith)
      exact branchA_cuts_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hk2 hkn hWhi_half hFj0
        hnot_pt hnot_ed cuts 0 (by simpa using hx_nn) hx_hi hchk
  · simp only [hpre, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk

/-- Soundness of Branch B (`k₀ ∉ C`) on an arbitrary weight range `W_C ∈ [xLo, xHi]`. -/
theorem branchB_boost_range_closed {n k : ℕ} {allowEdmonds : Bool}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {C : Finset (Fin n)} (hk_eq : C.card = k) (hk₀C : k₀ ∉ C)
    {W_hi xLo xHi Fj : ℚ} {cuts : List ℚ} {R : ℝ} (_hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hWC_lo : (xLo : ℝ) ≤ ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hWC_hi : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (xHi : ℝ))
    (hnot_pt : ∀ qEff : ℝ,
      (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
      ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hnot_ed : allowEdmonds = true →
      ∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1))
    (hchk : checkT3wBoostBranchBRangeQ n k allowEdmonds W_hi xLo xHi Fj cuts = true) :
    False := by
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hk0 : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
  have hWC_le_Wsub : ∑ i ∈ C, rppWQuartic (u i) ≤ (W_hi : ℝ) - 1 / 2 := by
    have hsub : C ⊆ Finset.univ.erase k₀ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hk₀C (h ▸ hx), Finset.mem_univ x⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
    have h2 : ∑ i ∈ Finset.univ.erase k₀, rppWQuartic (u i) = totalWQuartic u - 1 / 2 := by
      unfold totalWQuartic
      rw [← Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀),
        hk0, rppWQuartic_one]; ring
    linarith
  have hWC_le_hi : ∑ i ∈ C, rppWQuartic (u i) ≤ ((min xHi (W_hi - 1 / 2) : ℚ) : ℝ) := by
    rw [Rat.cast_min]; exact le_min hWC_hi (by push_cast; linarith)
  unfold checkT3wBoostBranchBRangeQ at hchk
  by_cases hpre : 2 ≤ k ∧ k ≤ n ∧ (1 / 2 : ℚ) ≤ W_hi ∧ 0 ≤ Fj ∧ 0 ≤ xLo
  · simp only [hpre, and_self, decide_true, ↓reduceIte] at hchk
    by_cases hlt : min xHi (W_hi - 1 / 2) < xLo
    · have hltR : ((min xHi (W_hi - 1 / 2) : ℚ) : ℝ) < (xLo : ℝ) := by exact_mod_cast hlt
      linarith
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk
      rcases hpre with ⟨hk2, hkn, hWhi_half, hFj0, _⟩
      have hseg : ∀ (a b : ℚ), (a : ℝ) ≤ ∑ i ∈ C, rppWQuartic (u i) →
          ∑ i ∈ C, rppWQuartic (u i) ≤ (b : ℝ) →
          checkT3wBoostBranchBSegQ n k allowEdmonds W_hi Fj a b = true → False := by
        intro a b ha hb hseg_ok
        have hab : ¬ b < a := not_lt.mpr (by exact_mod_cast (ha.trans hb))
        unfold checkT3wBoostBranchBSegQ at hseg_ok
        simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte] at hseg_ok
        have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
          ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
           (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax i)⟩
        have hW_pos : 0 < totalWQuartic u :=
          Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
        have hWhi_pos : (0 : ℝ) < (W_hi : ℝ) := by
          have h1 : ((1 / 2 : ℚ) : ℝ) ≤ (W_hi : ℝ) := Rat.cast_le.mpr hWhi_half
          push_cast at h1; linarith
        set x : ℝ := ∑ i ∈ C, rppWQuartic (u i)
        have hx_nn : 0 ≤ x := Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
        have h1m_le : 1 - classWeightShareQuartic u C ≤ 1 - (1 / (W_hi : ℝ)) * x := by
          unfold classWeightShareQuartic
          have hdiv : x / (W_hi : ℝ) ≤ x / totalWQuartic u :=
            div_le_div_of_nonneg_left hx_nn hW_pos hW_hi
          have : (1 / (W_hi : ℝ)) * x = x / (W_hi : ℝ) := by ring
          linarith
        have h1m_nn : 0 ≤ 1 - classWeightShareQuartic u C := by
          unfold classWeightShareQuartic
          have hle : x ≤ totalWQuartic u := Finset.sum_le_univ_sum_of_nonneg fun i => rppWQuartic_nonneg (u i)
          linarith [(div_le_one hW_pos).mpr hle]
        by_cases hpt : (quarticTangents.any fun ab =>
            checkQuadLeQ Fj ab.1 ab.2 1 (1 / W_hi) a b (4 * (1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1)) *
              (1 / ((k : ℚ) + 1) - 1 / ((n : ℚ) + 1)))) = true
        · rw [List.any_eq_true] at hpt
          rcases hpt with ⟨ab, hab_mem, hquad_ok⟩
          have hB_pos : (0 : ℝ) < (ab.2 : ℝ) := (speedWeightQuartic_le_tangent_ab hab_mem le_rfl).2.1
          have hquad := quad_le_of_checkQuadLeQ_boost hquad_ok (by exact_mod_cast hFj0) hB_pos
            (by positivity : (0 : ℝ) ≤ ((1 / W_hi : ℚ) : ℝ)) ha hb
          set qEff : ℝ := ((ab.1 : ℝ) + (ab.2 : ℝ) * x) * (1 - (1 / (W_hi : ℝ)) * x)
          have hqEff : ∀ i ∈ C, speedWeightQuartic (u i) * (1 - classWeightShareQuartic u C) ≤ qEff := fun i hi => by
            have hwi : rppWQuartic (u i) ≤ x := Finset.single_le_sum (fun s _ => rppWQuartic_nonneg (u s)) hi
            have hqi : speedWeightQuartic (u i) ≤ (ab.1 : ℝ) + (ab.2 : ℝ) * x :=
              (speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le).2.2.trans (by nlinarith)
            exact mul_le_mul hqi h1m_le h1m_nn ((speedWeightQuartic_pos (u i)).le.trans hqi)
          have hqEff_nn : 0 ≤ qEff := by
            rcases Finset.card_pos.mp (by omega : 0 < C.card) with ⟨i₀, hi₀⟩
            exact (mul_nonneg (speedWeightQuartic_pos (u i₀)).le h1m_nn).trans (hqEff i₀ hi₀)
          refine hnot_pt qEff hqEff ?_
          rw [hk_eq]
          have hgap_nn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show k + 1 ≤ n + 1 by omega)))
          have hFj_q : (Fj : ℝ) * qEff ≤ 4 * (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
            push_cast at hquad; nlinarith
          have hsq : (Real.sqrt qEff * R) ^ 2 ≤ (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hqEff_nn]
            have h1 : qEff * R ^ 2 ≤ qEff * ((Fj : ℝ) / 4) := mul_le_mul_of_nonneg_left hR_sq hqEff_nn
            linarith
          nlinarith [hgap_nn]
        · rw [Bool.eq_false_iff.mpr hpt] at hseg_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hseg_ok
          by_cases hed : (allowEdmonds && decide (2 * (k : ℚ) * (1 / ((n : ℚ) + 1)) < 1)) = true
          · rw [hed] at hseg_ok; simp only [↓reduceIte, List.any_eq_true] at hseg_ok
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hed
            rcases hed with ⟨hallow, h2kg⟩
            rcases hseg_ok with ⟨ab, hab_mem, hquad_ok⟩
            have hB_pos : (0 : ℝ) < (ab.2 : ℝ) := (speedWeightQuartic_le_tangent_ab hab_mem le_rfl).2.1
            have hquad := quad_le_of_checkQuadLeQ_boost hquad_ok (by exact_mod_cast hFj0) hB_pos
              (by positivity : (0 : ℝ) ≤ ((1 / W_hi : ℚ) : ℝ)) ha hb
            have hsum_q : ∑ i ∈ C, speedWeightQuartic (u i) ≤ (k : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * x := by
              calc ∑ i ∈ C, speedWeightQuartic (u i)
                  ≤ ∑ i ∈ C, ((ab.1 : ℝ) + (ab.2 : ℝ) * rppWQuartic (u i)) :=
                    Finset.sum_le_sum fun i _ => (speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le).2.2
                _ = (k : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * x := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hk_eq, ← Finset.mul_sum]
            have hqsum_nn : 0 ≤ ∑ i ∈ C, speedWeightQuartic (u i) :=
              Finset.sum_nonneg fun i _ => (speedWeightQuartic_pos (u i)).le
            set qSumEff : ℝ := ((k : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * x) * (1 - (1 / (W_hi : ℝ)) * x)
            have hqSum_le : (1 - classWeightShareQuartic u C) * (∑ i ∈ C, speedWeightQuartic (u i)) ≤ qSumEff := by
              rw [mul_comm]; exact mul_le_mul hsum_q h1m_le h1m_nn (hqsum_nn.trans hsum_q)
            have hqSumEff_nn : 0 ≤ qSumEff := (mul_nonneg h1m_nn hqsum_nn).trans hqSum_le
            have hrhs_nn : 0 ≤ 1 - 2 * (k : ℝ) * (1 / ((n : ℝ) + 1)) := by
              have h := Rat.cast_lt (K := ℝ).mpr h2kg; push_cast at h; linarith
            refine hnot_ed hallow qSumEff hqSum_le ?_
            rw [hk_eq]
            have hFj_q : (Fj : ℝ) * qSumEff ≤ (1 - 2 * (k : ℝ) * (1 / ((n : ℝ) + 1))) ^ 2 := by
              push_cast at hquad; simpa [qSumEff] using hquad
            have hsq : (2 * R * Real.sqrt qSumEff) ^ 2 ≤ (1 - 2 * (k : ℝ) * (1 / ((n : ℝ) + 1))) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hqSumEff_nn]
              have h1 : 4 * R ^ 2 * qSumEff ≤ (Fj : ℝ) * qSumEff :=
                mul_le_mul_of_nonneg_right (by linarith) hqSumEff_nn
              linarith
            nlinarith [hrhs_nn]
          · rw [Bool.eq_false_iff.mpr hed] at hseg_ok; simp at hseg_ok
      have haux : ∀ (cs : List ℚ) (cur : ℚ), (cur : ℝ) ≤ ∑ i ∈ C, rppWQuartic (u i) →
          checkT3wBoostBranchBCutsAux n k allowEdmonds W_hi Fj (min xHi (W_hi - 1 / 2)) cur cs = true → False := by
        intro cs
        induction cs with
        | nil => intro cur hcur hok; exact hseg cur (min xHi (W_hi - 1 / 2)) hcur hWC_le_hi hok
        | cons c rest ih =>
          intro cur hcur hok
          unfold checkT3wBoostBranchBCutsAux at hok
          by_cases h1 : c ≤ cur
          · simp only [h1, decide_true, ↓reduceIte] at hok; exact ih cur hcur hok
          · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hok
            by_cases h2 : min xHi (W_hi - 1 / 2) ≤ c
            · simp only [h2, decide_true, ↓reduceIte] at hok
              exact hseg cur (min xHi (W_hi - 1 / 2)) hcur hWC_le_hi hok
            · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
              rcases le_total (∑ i ∈ C, rppWQuartic (u i)) (c : ℝ) with hle | hge
              · exact hseg cur c hcur hle hok.1
              · exact ih c hge hok.2
      exact haux cuts xLo hWC_lo hchk
  · simp only [hpre, decide_false, Bool.false_eq_true, ↓reduceIte] at hchk

/-- Soundness of `checkT3wBoostSharpQ` (`t3wBoostSharp_closed`). -/
theorem t3wBoostSharp_closed {n k : ℕ} {allowEdmonds : Bool}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {C : Finset (Fin n)} (hk_eq : C.card = k)
    {W_hi Fj : ℚ} {cutsA cutsB : List ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hnot_pt : ∀ qEff : ℝ,
      (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
      ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hnot_ed : allowEdmonds = true →
      ∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1))
    (hchk : checkT3wBoostSharpQ n k allowEdmonds W_hi Fj cutsA cutsB = true) :
    False := by
  unfold checkT3wBoostSharpQ at hchk
  simp only [Bool.and_eq_true] at hchk
  by_cases hk₀C : k₀ ∈ C
  · have hWC_le : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ) :=
      (Finset.sum_le_univ_sum_of_nonneg fun i => rppWQuartic_nonneg _).trans hW_hi
    exact branchA_boost_sharp_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hWC_le hnot_pt hnot_ed hchk.1
  · have hWC_le : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ ((W_hi - 1 / 2 : ℚ) : ℝ) := by
      let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
      have hk0 : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
      have hsub : C ⊆ Finset.univ.erase k₀ := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hk₀C (h ▸ hx), Finset.mem_univ x⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
      have h2 : ∑ i ∈ Finset.univ.erase k₀, rppWQuartic (u i) = totalWQuartic u - 1 / 2 := by
        unfold totalWQuartic
        rw [← Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i))
          (Finset.mem_univ k₀), hk0, rppWQuartic_one]; ring
      push_cast; change ∑ i ∈ C, rppWQuartic (u i) ≤ _; linarith
    exact branchB_boost_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hWC_le hnot_pt hnot_ed hchk.2

/-- Soundness of `checkRhoT3wBoostSharpEtaQ` (`rhoT3wBoostSharp_eta_closed`). -/
theorem rhoT3wBoostSharp_eta_closed {n k j M dCap : ℕ} {allowEdmonds : Bool}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {C : Finset (Fin n)} (hk_eq : C.card = k)
    {W_hi Fj etaSq : ℚ} {cutsA cutsB : List ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hd_le : C.gcd v ≤ dCap)
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hnot_pt : ∀ qEff : ℝ,
      (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
      ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hnot_ed : allowEdmonds = true →
      ∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1))
    (hchk : checkRhoT3wBoostSharpEtaQ n k j M dCap allowEdmonds W_hi Fj etaSq cutsA cutsB = true) :
    False := by
  unfold checkRhoT3wBoostSharpEtaQ at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨_, _, _, _, _, _, _, hth_nn⟩, hbrA⟩, hbrB⟩
  set th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  set rhoHi : ℚ := (dCap : ℚ) ^ 2 * th2
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax i)⟩
  have hW_pos : 0 < totalWQuartic u :=
    Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
  have hρ_le : classWeightShareQuartic u C ≤ (rhoHi : ℝ) := by
    have hd_cast : ((C.gcd v : ℕ) : ℝ) ^ 2 ≤ ((dCap : ℚ) : ℝ) ^ 2 := by
      have : ((C.gcd v : ℕ) : ℝ) ≤ (dCap : ℝ) := by exact_mod_cast hd_le
      push_cast; nlinarith
    have hthR : (0 : ℝ) ≤ (th2 : ℝ) := by exact_mod_cast hth_nn
    calc classWeightShareQuartic u C ≤ ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2 : ℝ) := hshare
      _ ≤ ((dCap : ℚ) : ℝ) ^ 2 * (th2 : ℝ) := mul_le_mul_of_nonneg_right hd_cast hthR
      _ = (rhoHi : ℝ) := by dsimp [rhoHi]; push_cast; rfl
  have hWC_le : ∑ i ∈ C, rppWQuartic (u i) ≤ ((rhoHi * W_hi : ℚ) : ℝ) := by
    have hsum_eq : ∑ i ∈ C, rppWQuartic (u i) = classWeightShareQuartic u C * totalWQuartic u := by
      unfold classWeightShareQuartic; exact (div_mul_cancel₀ _ hW_pos.ne').symm
    have hρ_nn : 0 ≤ classWeightShareQuartic u C :=
      div_nonneg (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hW_pos.le
    rw [hsum_eq]; push_cast
    exact mul_le_mul hρ_le hW_hi hW_pos.le (hρ_nn.trans hρ_le)
  by_cases hk₀C : k₀ ∈ C
  · rcases hbrA with hlt_half | hA_ok
    · have hk0 : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
      have hhalf : (1 / 2 : ℝ) ≤ ∑ i ∈ C, rppWQuartic (u i) := by
        have := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk₀C
        simpa [hk0, rppWQuartic_one] using this
      have hltR : ((rhoHi * W_hi : ℚ) : ℝ) < (1 / 2 : ℝ) := by
        simpa using (Rat.cast_lt (K := ℝ).mpr hlt_half)
      linarith
    · exact branchA_boost_sharp_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hWC_le hnot_pt hnot_ed hA_ok
  · exact branchB_boost_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hWC_le hnot_pt hnot_ed hbrB

end SharpBoostCheckers

/-! ## §3  Coupled `Lagrange-(C, E')`, Coupled `TailLe` 4-Block & Branch-Coupled Boost–Lagrange -/

section CoupledLagrangeAndBranchCoupling

/-- Pure-rational coupled `(μ_C, μ_E)` certificate (exact partition `∑_C + ∑_{E'} = W - 1/2`
for `k₀ ∉ C`, or `∑_{C'} + ∑_{Cᶜ} = W - 1/2` for `k₀ ∈ C`, with `μ_C ≥ μ_E ≥ 0` and a single
combined endpoint `ExpEndpointCert`!). -/
structure Stage2LagrangeCoupledCert where
  minC : LagrangeMinCert
  moutC : LagrangeMoutCert
  minE : LagrangeMinCert
  moutE : LagrangeMoutCert
  endCert : ExpEndpointCert
  deriving DecidableEq, Repr

/-- Checker for Coupled `Lagrange-(C, E')` on Branch B (`k₀ ∉ C`): valid for **ANY** `rho_hi`
(even `rho_hi ≥ 1 / (2 W_hi)`!) as long as `k₀ ∉ C` is known!
Uses exact partition `∑_C w_i + ∑_{E'} w_i = W - 1/2` with `μ_C ≥ μ_E ≥ 0`:
`α_W = (μ_C - μ_E) * rho_hi + μ_E`, `β_C = μ_E / 2`. -/
def checkStage2LagrangeCoupledNotMemCQ (n k r : ℕ) (W_lo W_hi rho_hi bound : ℚ)
    (cert : Stage2LagrangeCoupledCert) : Bool :=
  let e := n - k
  let muC := cert.minC.mu
  let muE := cert.minE.mu
  let alphaW := (muC - muE) * rho_hi + muE
  let betaC := muE * (1 / 2)
  let rcLo := if r ≤ e then 0 else r - e
  let rcHi := min r k
  decide (1 ≤ e ∧ k ≤ n ∧ r ≤ n ∧ 0 < W_lo ∧ W_lo ≤ W_hi ∧ 0 ≤ rho_hi ∧
    muE ≤ muC ∧ cert.minC.mu = cert.moutC.mu ∧ cert.minE.mu = cert.moutE.mu) &&
  checkLagrangeMinCert cert.minC && checkLagrangeMoutCert n cert.moutC &&
  checkLagrangeMinCert cert.minE && checkLagrangeMoutCert n cert.moutE &&
  checkExpDivPowQ cert.endCert.kLo n (alphaW * W_lo - betaC) W_lo cert.endCert.bound &&
  checkExpDivPowQ cert.endCert.kHi n (alphaW * W_hi - betaC) W_hi cert.endCert.bound &&
  (List.range (rcHi - rcLo + 1)).all fun off =>
    let rC := rcLo + off
    let rE := r - rC
    let pC := cert.endCert.bound * cert.minC.bound ^ rC * cert.moutC.bound ^ (k - rC)
    let bIn := if 1 ≤ rE then pC * cert.minE.bound ^ (rE - 1) * cert.moutE.bound ^ (e - rE) else 0
    let bOut := if rE + 1 ≤ e then (1 / 2 : ℚ) ^ n * pC * cert.minE.bound ^ rE * cert.moutE.bound ^ (e - 1 - rE) else 0
    decide (max bIn bOut ≤ bound)

/-- Checker for Coupled `Lagrange-(C, E')` on Branch A (`k₀ ∈ C`): factors `k₀` out of `C`
(`C' = C \ {k₀}`, `∑_{C'} w_i ≤ rho_hi * W - 1/2`, `∑_{C'} w_i + ∑_{Cᶜ} w_i = W - 1/2`),
with `μ_C ≥ μ_E ≥ 0`: `α_W = (μ_C - μ_E) * rho_hi + μ_E`, `β_C = μ_C / 2`! -/
def checkStage2LagrangeCoupledMemCQ (n k r : ℕ) (W_lo W_hi rho_hi bound : ℚ)
    (cert : Stage2LagrangeCoupledCert) : Bool :=
  let e := n - k
  let muC := cert.minC.mu
  let muE := cert.minE.mu
  let alphaW := (muC - muE) * rho_hi + muE
  let betaC := muC * (1 / 2)
  let rcLo := if r ≤ e then 0 else r - e
  let rcHi := min r k
  decide (1 ≤ k ∧ k ≤ n ∧ r ≤ n ∧ 0 < W_lo ∧ W_lo ≤ W_hi ∧ 0 ≤ rho_hi ∧
    muE ≤ muC ∧ cert.minC.mu = cert.moutC.mu ∧ cert.minE.mu = cert.moutE.mu) &&
  checkLagrangeMinCert cert.minC && checkLagrangeMoutCert n cert.moutC &&
  checkLagrangeMinCert cert.minE && checkLagrangeMoutCert n cert.moutE &&
  checkExpDivPowQ cert.endCert.kLo n (alphaW * W_lo - betaC) W_lo cert.endCert.bound &&
  checkExpDivPowQ cert.endCert.kHi n (alphaW * W_hi - betaC) W_hi cert.endCert.bound &&
  (List.range (rcHi - rcLo + 1)).all fun off =>
    let rC := rcLo + off
    let rE := r - rC
    let pE := cert.endCert.bound * cert.minE.bound ^ rE * cert.moutE.bound ^ (e - rE)
    let bIn := if 1 ≤ rC then pE * cert.minC.bound ^ (rC - 1) * cert.moutC.bound ^ (k - rC) else 0
    let bOut := if rC + 1 ≤ k then (1 / 2 : ℚ) ^ n * pE * cert.minC.bound ^ rC * cert.moutC.bound ^ (k - 1 - rC) else 0
    decide (max bIn bOut ≤ bound)

/-- Core weighted-product helper for any subset `S` with exponential tilt `μ`:
`(∏_{J ∩ S} u_i²) * (∏_{S \ J} u_i²/q_iⁿ) ≤ exp(μ ∑_{S} w_i) * M_in^{|J ∩ S|} * M_out^{|S \ J|}`. -/
private theorem prod_subset_le_exp_sum_w {n : ℕ} {u : Fin n → ℝ}
    (_hu : ∀ i, 0 < u i ∧ u i ≤ 1) (S J : Finset (Fin n))
    {μ M_in M_out : ℝ} (hMin_nn : 0 ≤ M_in) (_hMout_nn : 0 ≤ M_out)
    (hMin : ∀ i, (u i) ^ 2 * Real.exp (-μ * rppWQuartic (u i)) ≤ M_in)
    (hMout : ∀ i, ((u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) * Real.exp (-μ * rppWQuartic (u i)) ≤ M_out) :
    (∏ i ∈ J ∩ S, (u i) ^ 2) * (∏ i ∈ S \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) ≤
      Real.exp (μ * ∑ i ∈ S, rppWQuartic (u i)) * M_in ^ (J ∩ S).card * M_out ^ (S \ J).card := by
  have h1 : ∏ i ∈ J ∩ S, ((u i) ^ 2 * Real.exp (-μ * rppWQuartic (u i))) ≤ M_in ^ (J ∩ S).card := by
    calc ∏ i ∈ J ∩ S, ((u i) ^ 2 * Real.exp (-μ * rppWQuartic (u i)))
        ≤ ∏ _i ∈ J ∩ S, M_in := prod_le_prod_nonneg (J ∩ S) (fun i _ => by positivity) (fun i _ => hMin i)
      _ = M_in ^ (J ∩ S).card := by rw [Finset.prod_const]
  have h2 : ∏ i ∈ S \ J, (((u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) *
      Real.exp (-μ * rppWQuartic (u i))) ≤ M_out ^ (S \ J).card := by
    calc ∏ i ∈ S \ J, (((u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) *
            Real.exp (-μ * rppWQuartic (u i)))
        ≤ ∏ _i ∈ S \ J, M_out := prod_le_prod_nonneg (S \ J) (fun i _ =>
            mul_nonneg (div_nonneg (sq_nonneg _) (pow_pos (speedWeightQuartic_pos _) n).le)
              (Real.exp_pos _).le) (fun i _ => hMout i)
      _ = M_out ^ (S \ J).card := by rw [Finset.prod_const]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum] at h1 h2
  have hdisj : Disjoint (J ∩ S) (S \ J) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hun : (J ∩ S) ∪ (S \ J) = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; by_cases hx : x ∈ J <;> tauto
  have hsum_exp : (∑ x ∈ J ∩ S, -μ * rppWQuartic (u x)) + (∑ x ∈ S \ J, -μ * rppWQuartic (u x)) =
      -(μ * ∑ x ∈ S, rppWQuartic (u x)) := by
    rw [← Finset.sum_union hdisj, hun, ← Finset.mul_sum]; ring
  have hprod_le : ((∏ i ∈ J ∩ S, (u i) ^ 2) * (∏ i ∈ S \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) *
      Real.exp (-(μ * ∑ x ∈ S, rppWQuartic (u x))) ≤ M_in ^ (J ∩ S).card * M_out ^ (S \ J).card := by
    have hmul := mul_le_mul h1 h2
      (mul_nonneg (Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (pow_pos (speedWeightQuartic_pos _) n).le)
        (Real.exp_pos _).le)
      (pow_nonneg hMin_nn _)
    have hlhs : ((∏ i ∈ J ∩ S, (u i) ^ 2) * Real.exp (∑ x ∈ J ∩ S, -μ * rppWQuartic (u x))) *
        ((∏ i ∈ S \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) *
          Real.exp (∑ x ∈ S \ J, -μ * rppWQuartic (u x))) =
        ((∏ i ∈ J ∩ S, (u i) ^ 2) * (∏ i ∈ S \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) *
          Real.exp (-(μ * ∑ x ∈ S, rppWQuartic (u x))) := by
      rw [← hsum_exp, Real.exp_add]; ring
    linarith
  have hmul_pos := mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos (μ * ∑ x ∈ S, rppWQuartic (u x))).le
  have hcancel : Real.exp (μ * ∑ x ∈ S, rppWQuartic (u x)) *
      (((∏ i ∈ J ∩ S, (u i) ^ 2) * (∏ i ∈ S \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) *
        Real.exp (-(μ * ∑ x ∈ S, rppWQuartic (u x)))) =
      (∏ i ∈ J ∩ S, (u i) ^ 2) * (∏ i ∈ S \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n) := by
    have he : Real.exp (μ * ∑ x ∈ S, rppWQuartic (u x)) * Real.exp (-(μ * ∑ x ∈ S, rppWQuartic (u x))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc _ = ((∏ i ∈ J ∩ S, (u i) ^ 2) * (∏ i ∈ S \ J, (u i) ^ 2 / (speedWeightQuartic (u i)) ^ n)) *
            (Real.exp (μ * ∑ x ∈ S, rppWQuartic (u x)) * Real.exp (-(μ * ∑ x ∈ S, rppWQuartic (u x)))) := by ring
      _ = _ := by rw [he, mul_one]
  linarith

set_option maxHeartbeats 400000 in
/-- **Coupled Branch-B (`k₀ ∉ C`) `Lagrange-(C, E')` Theorem (`stage2_lagrange_coupled_not_mem_C_closed`):**
Valid for **ANY** `rho_hi ≥ 0` (even `rho_hi ≥ 1 / (2 W_hi)`) whenever `k₀ ∉ C`! -/
theorem stage2_lagrange_coupled_not_mem_C_closed {n k r : ℕ}
    {W_lo W_hi rho_hi bound : ℚ} {cert : Stage2LagrangeCoupledCert}
    (hchk : checkStage2LagrangeCoupledNotMemCQ n k r W_lo W_hi rho_hi bound cert = true)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic u) (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hr_eq : J.card = r) (hk₀C : k₀ ∉ C)
    (hρ_le : classWeightShareQuartic u C ≤ (rho_hi : ℝ)) :
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let W : ℝ := totalWQuartic u
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      (bound : ℝ) := by
  intro q W
  unfold checkStage2LagrangeCoupledNotMemCQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨he1, hkn, hrn, hWlo_posQ, hWlo_hiQ, hrho_nnQ, hmu_leQ, hmuC_eq, hmuE_eq⟩,
    hMinC_ok⟩, hMoutC_ok⟩, hMinE_ok⟩, hMoutE_ok⟩, hEndLo⟩, hEndHi⟩, hall_rc⟩
  have hWlo_pos : (0 : ℝ) < (W_lo : ℝ) := by exact_mod_cast hWlo_posQ
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hMinC_nn : (0 : ℝ) ≤ (cert.minC.bound : ℝ) := by
    unfold checkLagrangeMinCert at hMinC_ok; exact_mod_cast (decide_eq_true_eq.mp hMinC_ok).2.2.1.le
  have hMoutC_nn : (0 : ℝ) ≤ (cert.moutC.bound : ℝ) := by
    unfold checkLagrangeMoutCert at hMoutC_ok; exact_mod_cast (decide_eq_true_eq.mp hMoutC_ok).2.2.2.1.le
  have hMinE_nn : (0 : ℝ) ≤ (cert.minE.bound : ℝ) := by
    unfold checkLagrangeMinCert at hMinE_ok; exact_mod_cast (decide_eq_true_eq.mp hMinE_ok).2.2.1.le
  have hMoutE_nn : (0 : ℝ) ≤ (cert.moutE.bound : ℝ) := by
    unfold checkLagrangeMoutCert at hMoutE_ok; exact_mod_cast (decide_eq_true_eq.mp hMoutE_ok).2.2.2.1.le
  have hMinC : ∀ i, (u i) ^ 2 * Real.exp (-(cert.minC.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.minC.bound : ℝ) :=
    fun i => lagrangeMin_le_of_cert hMinC_ok (hu i).1 (hu i).2
  have hMoutC : ∀ i, ((u i) ^ 2 / (q i) ^ n) * Real.exp (-(cert.minC.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.moutC.bound : ℝ) :=
    fun i => by rw [hmuC_eq]; exact lagrangeMout_le_of_cert hMoutC_ok (hu i).1 (hu i).2
  have hMinE : ∀ i, (u i) ^ 2 * Real.exp (-(cert.minE.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.minE.bound : ℝ) :=
    fun i => lagrangeMin_le_of_cert hMinE_ok (hu i).1 (hu i).2
  have hMoutE : ∀ i, ((u i) ^ 2 / (q i) ^ n) * Real.exp (-(cert.minE.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.moutE.bound : ℝ) :=
    fun i => by rw [hmuE_eq]; exact lagrangeMout_le_of_cert hMoutE_ok (hu i).1 (hu i).2
  set E' : Finset (Fin n) := Cᶜ.erase k₀
  have hdisj_CE' : Disjoint C E' := Finset.disjoint_left.mpr fun x hxC hxE =>
    (Finset.mem_compl.mp (Finset.mem_erase.mp hxE).2) hxC
  have hun_CE' : C ∪ E' = Finset.univ.erase k₀ := by
    ext x; simp only [E', Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, and_true]
    by_cases hx : x = k₀
    · subst hx; simp [hk₀C]
    · by_cases hxC : x ∈ C <;> simp [hx, hxC]
  have hsum_part : (∑ i ∈ C, rppWQuartic (u i)) + (∑ i ∈ E', rppWQuartic (u i)) = W - 1 / 2 := by
    rw [← Finset.sum_union hdisj_CE', hun_CE']
    have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
    rw [hk₀, rppWQuartic_one] at h1; dsimp [W]; unfold totalWQuartic; linarith
  have hsum_C_le : ∑ i ∈ C, rppWQuartic (u i) ≤ (rho_hi : ℝ) * W := by
    have hdiv : (∑ i ∈ C, rppWQuartic (u i)) / W ≤ (rho_hi : ℝ) := hρ_le
    exact (div_le_iff₀ hW_pos).mp hdiv
  have hexp_le : (cert.minC.mu : ℝ) * (∑ i ∈ C, rppWQuartic (u i)) +
      (cert.minE.mu : ℝ) * (∑ i ∈ E', rppWQuartic (u i)) ≤
      (((cert.minC.mu - cert.minE.mu) * rho_hi + cert.minE.mu : ℚ) : ℝ) * W -
        ((cert.minE.mu * (1 / 2) : ℚ) : ℝ) := by
    have hmu_diff_nn : (0 : ℝ) ≤ (cert.minC.mu : ℝ) - (cert.minE.mu : ℝ) := by
      have : (cert.minE.mu : ℝ) ≤ (cert.minC.mu : ℝ) := by exact_mod_cast hmu_leQ
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_C_le hmu_diff_nn
    have hrew : (cert.minC.mu : ℝ) * (∑ i ∈ C, rppWQuartic (u i)) +
        (cert.minE.mu : ℝ) * (∑ i ∈ E', rppWQuartic (u i)) =
        ((cert.minC.mu : ℝ) - (cert.minE.mu : ℝ)) * (∑ i ∈ C, rppWQuartic (u i)) +
        (cert.minE.mu : ℝ) * ((∑ i ∈ C, rppWQuartic (u i)) + ∑ i ∈ E', rppWQuartic (u i)) := by ring
    rw [hrew, hsum_part]
    have hlin : ((cert.minC.mu : ℝ) - (cert.minE.mu : ℝ)) * ((rho_hi : ℝ) * W) +
        (cert.minE.mu : ℝ) * (W - 1 / 2) =
        (((cert.minC.mu - cert.minE.mu) * rho_hi + cert.minE.mu : ℚ) : ℝ) * W -
          ((cert.minE.mu * (1 / 2) : ℚ) : ℝ) := by push_cast; ring
    linarith [hmul, hlin]
  set alphaW : ℚ := (cert.minC.mu - cert.minE.mu) * rho_hi + cert.minE.mu
  set betaC : ℚ := cert.minE.mu * (1 / 2)
  have hend_lo : Real.exp ((alphaW : ℝ) * (W_lo : ℝ) - (betaC : ℝ)) / (W_lo : ℝ) ^ n ≤ (cert.endCert.bound : ℝ) := by
    have h := exp_div_pow_le_of_checkExpDivPowQ hEndLo
    push_cast at h; exact h
  have hend_hi : Real.exp ((alphaW : ℝ) * (W_hi : ℝ) - (betaC : ℝ)) / (W_hi : ℝ) ^ n ≤ (cert.endCert.bound : ℝ) := by
    have h := exp_div_pow_le_of_checkExpDivPowQ hEndHi
    push_cast at h; exact h
  have hend_W : Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) / W ^ n ≤ (cert.endCert.bound : ℝ) := by
    have hconv := exp_linear_div_pow_le_max_endpoints (μ := 1) (α := (alphaW : ℝ)) (β := (betaC : ℝ))
      (m := n) hWlo_pos hW_lo hW_hi
    simp only [one_mul] at hconv
    exact hconv.trans (max_le hend_lo hend_hi)
  have hprodC := prod_subset_le_exp_sum_w hu C J hMinC_nn hMoutC_nn hMinC hMoutC
  have hprodE' := prod_subset_le_exp_sum_w hu E' J hMinE_nn hMoutE_nn hMinE hMoutE
  have hC_card_sdiff : (C \ J).card = k - (J ∩ C).card := by
    have h := Finset.card_sdiff_add_card_inter C J; rw [hk_eq, Finset.inter_comm] at h; omega
  have hE_card : Cᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hk_eq]
  have hr_split : (J ∩ C).card + (J ∩ Cᶜ).card = r := by
    have hdisj : Disjoint (J ∩ C) (J ∩ Cᶜ) := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
    have hun : (J ∩ C) ∪ (J ∩ Cᶜ) = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; by_cases h : x ∈ C <;> tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun, hr_eq]
  set rC : ℕ := (J ∩ C).card
  set rE : ℕ := (J ∩ Cᶜ).card
  have hrC_le : rC ≤ min r k := le_min (by omega) (hk_eq ▸ Finset.card_le_card Finset.inter_subset_right)
  have hrE_le : rE ≤ n - k := hE_card ▸ Finset.card_le_card Finset.inter_subset_right
  have hrC_ge : (if r ≤ n - k then 0 else r - (n - k)) ≤ rC := by split_ifs <;> omega
  have hall_this := hall_rc (rC - (if r ≤ n - k then 0 else r - (n - k))) (by omega)
  have hrC_eq : (if r ≤ n - k then 0 else r - (n - k)) + (rC - (if r ≤ n - k then 0 else r - (n - k))) = rC := by omega
  have hrE_eq : r - rC = rE := by omega
  rw [hrC_eq, hrE_eq] at hall_this
  -- Factor `LHS` across `C`, `E'`, and `{k₀}`!
  have hlhs_eq : (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
      ((if k₀ ∈ J then (1 : ℝ) else (1 / 2 : ℝ) ^ n) *
        (((∏ i ∈ J ∩ C, (u i) ^ 2) * (∏ i ∈ C \ J, (u i) ^ 2 / (q i) ^ n)) *
         ((∏ i ∈ J ∩ E', (u i) ^ 2) * (∏ i ∈ E' \ J, (u i) ^ 2 / (q i) ^ n)))) / W ^ n := by
    have hq_pos : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos (u i)
    have hq_split : (∏ i : Fin n, q i) ^ n = (∏ i ∈ J, (q i) ^ n) * (∏ i ∈ Jᶜ, (q i) ^ n) := by
      have h1 : (∏ i : Fin n, q i) = (∏ i ∈ J, q i) * (∏ i ∈ Jᶜ, q i) := by
        rw [mul_comm]; exact (Finset.prod_compl_mul_prod J q).symm
      rw [h1, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    have hu_split : (∏ i : Fin n, (u i) ^ 2) = (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2) := by
      rw [mul_comm]; exact (Finset.prod_compl_mul_prod J (fun i => (u i) ^ 2)).symm
    have hqJ_eq : (∏ j ∈ J, q j) ^ n = ∏ i ∈ J, (q i) ^ n := (Finset.prod_pow J n q).symm
    have h1 : (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
        ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2 / (q i) ^ n)) / W ^ n := by
      rw [hu_split, hq_split, hqJ_eq, Finset.prod_div_distrib]
      field_simp [(Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne', (pow_pos hW_pos n).ne']
    rw [h1]; congr 1
    have hdisjJ : Disjoint (J ∩ C) (J ∩ E') := Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hdisj_CE' (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hdisjJc : Disjoint (C \ J) (E' \ J) := Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hdisj_CE' (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1
    by_cases hk0J : k₀ ∈ J
    · simp only [hk0J, ↓reduceIte, one_mul]
      have hJ_eq : J = insert k₀ ((J ∩ C) ∪ (J ∩ E')) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, E', Finset.mem_erase, Finset.mem_compl]
        by_cases hx : x = k₀
        · subst hx; simp [hk0J]
        · by_cases hxC : x ∈ C <;> simp [hx, hxC]
      have hk0_not : k₀ ∉ (J ∩ C) ∪ (J ∩ E') := by simp [E', hk₀C]
      have hJc_eq : Jᶜ = (C \ J) ∪ (E' \ J) := by
        ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, E', Finset.mem_erase]
        by_cases hx : x = k₀
        · subst hx; simp [hk0J]
        · by_cases hxC : x ∈ C <;> simp [hx, hxC]
      nth_rw 1 [hJ_eq]
      rw [Finset.prod_insert hk0_not, hk₀, one_pow, one_mul, Finset.prod_union hdisjJ,
        hJc_eq, Finset.prod_union hdisjJc]; ring
    · simp only [hk0J, ↓reduceIte]
      have hJ_eq : J = (J ∩ C) ∪ (J ∩ E') := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, E', Finset.mem_erase, Finset.mem_compl]
        by_cases hx : x = k₀
        · subst hx; simp [hk0J]
        · by_cases hxC : x ∈ C <;> simp [hx, hxC]
      have hJc_eq : Jᶜ = insert k₀ ((C \ J) ∪ (E' \ J)) := by
        ext x; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, E', Finset.mem_erase]
        by_cases hx : x = k₀
        · subst hx; simp [hk0J]
        · by_cases hxC : x ∈ C <;> simp [hx, hxC]
      have hk0_not : k₀ ∉ (C \ J) ∪ (E' \ J) := by simp [E', hk₀C]
      have hk0_fac : (u k₀) ^ 2 / (q k₀) ^ n = (1 / 2 : ℝ) ^ n := by
        dsimp [q]; rw [hk₀, speedWeightQuartic_one, one_pow, one_div, one_div, inv_pow]
      nth_rw 1 [hJ_eq]
      rw [Finset.prod_union hdisjJ, hJc_eq, Finset.prod_insert hk0_not, hk0_fac,
        Finset.prod_union hdisjJc]; ring
  rw [hlhs_eq]
  have hmul_CE' :
      ((∏ i ∈ J ∩ C, (u i) ^ 2) * (∏ i ∈ C \ J, (u i) ^ 2 / (q i) ^ n)) *
      ((∏ i ∈ J ∩ E', (u i) ^ 2) * (∏ i ∈ E' \ J, (u i) ^ 2 / (q i) ^ n)) / W ^ n ≤
      (cert.endCert.bound : ℝ) * (cert.minC.bound : ℝ) ^ rC * (cert.moutC.bound : ℝ) ^ (k - rC) *
        (cert.minE.bound : ℝ) ^ (J ∩ E').card * (cert.moutE.bound : ℝ) ^ (E' \ J).card := by
    have hnnE' : 0 ≤ (∏ i ∈ J ∩ E', (u i) ^ 2) * (∏ i ∈ E' \ J, (u i) ^ 2 / (q i) ^ n) :=
      mul_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)
        (Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (pow_pos (speedWeightQuartic_pos _) n).le)
    have hnnC_rhs : 0 ≤ Real.exp ((cert.minC.mu : ℝ) * ∑ i ∈ C, rppWQuartic (u i)) *
        (cert.minC.bound : ℝ) ^ (J ∩ C).card * (cert.moutC.bound : ℝ) ^ (C \ J).card := by positivity
    have hprod := mul_le_mul hprodC hprodE' hnnE' hnnC_rhs
    have hdiv := div_le_div_of_nonneg_right hprod (pow_pos hW_pos n).le
    rw [hC_card_sdiff] at hdiv
    have hexp_mul : Real.exp ((cert.minC.mu : ℝ) * ∑ i ∈ C, rppWQuartic (u i)) *
        Real.exp ((cert.minE.mu : ℝ) * ∑ i ∈ E', rppWQuartic (u i)) / W ^ n ≤ (cert.endCert.bound : ℝ) := by
      rw [← Real.exp_add]
      exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (pow_pos hW_pos n).le).trans hend_W
    have hM_nn : 0 ≤ (cert.minC.bound : ℝ) ^ rC * (cert.moutC.bound : ℝ) ^ (k - rC) *
        (cert.minE.bound : ℝ) ^ (J ∩ E').card * (cert.moutE.bound : ℝ) ^ (E' \ J).card := by positivity
    calc _ ≤ (Real.exp ((cert.minC.mu : ℝ) * ∑ i ∈ C, rppWQuartic (u i)) *
            Real.exp ((cert.minE.mu : ℝ) * ∑ i ∈ E', rppWQuartic (u i)) / W ^ n) *
            ((cert.minC.bound : ℝ) ^ rC * (cert.moutC.bound : ℝ) ^ (k - rC) *
              (cert.minE.bound : ℝ) ^ (J ∩ E').card * (cert.moutE.bound : ℝ) ^ (E' \ J).card) := by
          dsimp only [rC]; exact hdiv.trans_eq (by ring)
      _ ≤ (cert.endCert.bound : ℝ) * _ := mul_le_mul_of_nonneg_right hexp_mul hM_nn
      _ = _ := by ring
  have hk0_Cc : k₀ ∈ Cᶜ := Finset.mem_compl.mpr hk₀C
  have hE'_card : E'.card = n - k - 1 := by rw [Finset.card_erase_of_mem hk0_Cc, hE_card]
  by_cases hk0J : k₀ ∈ J
  · simp only [hk0J, ↓reduceIte, one_mul]
    have hrE_pos : 1 ≤ rE := Finset.card_pos.mpr ⟨k₀, Finset.mem_inter.mpr ⟨hk0J, hk0_Cc⟩⟩
    have hcard_in : (J ∩ E').card = rE - 1 := by
      have h1 : J ∩ Cᶜ = insert k₀ (J ∩ E') := by
        ext x; simp only [E', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        by_cases hx : x = k₀ <;> simp [hx, hk0J, hk0_Cc]
      have h2 : k₀ ∉ J ∩ E' := by simp [E']
      have h3 : rE = (J ∩ E').card + 1 := by dsimp [rE]; rw [h1, Finset.card_insert_of_notMem h2]
      omega
    have hcard_out : (E' \ J).card = n - k - rE := by
      have h := Finset.card_sdiff_add_card_inter E' J
      rw [hE'_card, Finset.inter_comm, hcard_in] at h; omega
    rw [hcard_in, hcard_out] at hmul_CE'
    have hle_b : ((cert.endCert.bound * cert.minC.bound ^ rC * cert.moutC.bound ^ (k - rC) *
        cert.minE.bound ^ (rE - 1) * cert.moutE.bound ^ (n - k - rE) : ℚ) : ℝ) ≤ (bound : ℝ) := by
      have h1 := (max_le_iff.mp hall_this).1
      simp only [hrE_pos, ↓reduceIte] at h1
      exact_mod_cast h1
    push_cast at hle_b; linarith
  · simp only [hk0J, ↓reduceIte]
    have hcard_in : (J ∩ E').card = rE := by
      have h1 : J ∩ Cᶜ = J ∩ E' := by
        ext x; simp only [E', Finset.mem_inter, Finset.mem_erase]
        by_cases hx : x = k₀ <;> simp [hx, hk0J]
      dsimp [rE]; rw [h1]
    have hrE_lt : rE + 1 ≤ n - k := by
      have h1 : k₀ ∈ Cᶜ \ J := Finset.mem_sdiff.mpr ⟨hk0_Cc, hk0J⟩
      have h2 := Finset.card_sdiff_add_card_inter Cᶜ J
      have h3 : 1 ≤ (Cᶜ \ J).card := Finset.card_pos.mpr ⟨k₀, h1⟩
      rw [hE_card, Finset.inter_comm] at h2; omega
    have hcard_out : (E' \ J).card = n - k - 1 - rE := by
      have h := Finset.card_sdiff_add_card_inter E' J
      rw [hE'_card, Finset.inter_comm, hcard_in] at h; omega
    rw [hcard_in, hcard_out] at hmul_CE'
    have hle_b : (((1 / 2 : ℚ) ^ n * (cert.endCert.bound * cert.minC.bound ^ rC * cert.moutC.bound ^ (k - rC)) *
        cert.minE.bound ^ rE * cert.moutE.bound ^ (n - k - 1 - rE) : ℚ) : ℝ) ≤ (bound : ℝ) := by
      have h1 := (max_le_iff.mp hall_this).2
      simp only [hrE_lt, ↓reduceIte] at h1
      exact_mod_cast h1
    push_cast at hle_b
    have hdiv_rew : (1 / 2 : ℝ) ^ n *
        (((∏ i ∈ J ∩ C, u i ^ 2) * ∏ i ∈ C \ J, u i ^ 2 / q i ^ n) *
          ((∏ i ∈ J ∩ E', u i ^ 2) * ∏ i ∈ E' \ J, u i ^ 2 / q i ^ n)) / W ^ n =
        (1 / 2 : ℝ) ^ n *
          (((∏ i ∈ J ∩ C, u i ^ 2) * ∏ i ∈ C \ J, u i ^ 2 / q i ^ n) *
            ((∏ i ∈ J ∩ E', u i ^ 2) * ∏ i ∈ E' \ J, u i ^ 2 / q i ^ n) / W ^ n) := by ring
    rw [hdiv_rew]
    have hmul2 := mul_le_mul_of_nonneg_left hmul_CE' (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
    linarith

set_option maxHeartbeats 400000 in
/-- **Coupled Branch-A (`k₀ ∈ C`) `Lagrange-(C, E')` Theorem (`stage2_lagrange_coupled_mem_C_closed`):**
Factors `k₀` out of `C` (`C' = C \ {k₀}`, `∑_{C'} w_i ≤ rho_hi * W - 1/2`), recovering the sharp
`u_{k₀} = 1` factor even when `rho_hi ≥ 1 / (2 W_hi)`! -/
theorem stage2_lagrange_coupled_mem_C_closed {n k r : ℕ}
    {W_lo W_hi rho_hi bound : ℚ} {cert : Stage2LagrangeCoupledCert}
    (hchk : checkStage2LagrangeCoupledMemCQ n k r W_lo W_hi rho_hi bound cert = true)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic u) (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hr_eq : J.card = r) (hk₀C : k₀ ∈ C)
    (hρ_le : classWeightShareQuartic u C ≤ (rho_hi : ℝ)) :
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let W : ℝ := totalWQuartic u
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      (bound : ℝ) := by
  intro q W
  unfold checkStage2LagrangeCoupledMemCQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hk1, hkn, hrn, hWlo_posQ, hWlo_hiQ, hrho_nnQ, hmu_leQ, hmuC_eq, hmuE_eq⟩,
    hMinC_ok⟩, hMoutC_ok⟩, hMinE_ok⟩, hMoutE_ok⟩, hEndLo⟩, hEndHi⟩, hall_rc⟩
  have hWlo_pos : (0 : ℝ) < (W_lo : ℝ) := by exact_mod_cast hWlo_posQ
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hMinC_nn : (0 : ℝ) ≤ (cert.minC.bound : ℝ) := by
    unfold checkLagrangeMinCert at hMinC_ok; exact_mod_cast (decide_eq_true_eq.mp hMinC_ok).2.2.1.le
  have hMoutC_nn : (0 : ℝ) ≤ (cert.moutC.bound : ℝ) := by
    unfold checkLagrangeMoutCert at hMoutC_ok; exact_mod_cast (decide_eq_true_eq.mp hMoutC_ok).2.2.2.1.le
  have hMinE_nn : (0 : ℝ) ≤ (cert.minE.bound : ℝ) := by
    unfold checkLagrangeMinCert at hMinE_ok; exact_mod_cast (decide_eq_true_eq.mp hMinE_ok).2.2.1.le
  have hMoutE_nn : (0 : ℝ) ≤ (cert.moutE.bound : ℝ) := by
    unfold checkLagrangeMoutCert at hMoutE_ok; exact_mod_cast (decide_eq_true_eq.mp hMoutE_ok).2.2.2.1.le
  have hMinC : ∀ i, (u i) ^ 2 * Real.exp (-(cert.minC.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.minC.bound : ℝ) :=
    fun i => lagrangeMin_le_of_cert hMinC_ok (hu i).1 (hu i).2
  have hMoutC : ∀ i, ((u i) ^ 2 / (q i) ^ n) * Real.exp (-(cert.minC.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.moutC.bound : ℝ) :=
    fun i => by rw [hmuC_eq]; exact lagrangeMout_le_of_cert hMoutC_ok (hu i).1 (hu i).2
  have hMinE : ∀ i, (u i) ^ 2 * Real.exp (-(cert.minE.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.minE.bound : ℝ) :=
    fun i => lagrangeMin_le_of_cert hMinE_ok (hu i).1 (hu i).2
  have hMoutE : ∀ i, ((u i) ^ 2 / (q i) ^ n) * Real.exp (-(cert.minE.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.moutE.bound : ℝ) :=
    fun i => by rw [hmuE_eq]; exact lagrangeMout_le_of_cert hMoutE_ok (hu i).1 (hu i).2
  set C' : Finset (Fin n) := C.erase k₀
  have hdisj_C'E : Disjoint C' Cᶜ := Finset.disjoint_left.mpr fun x hxC' hxE =>
    (Finset.mem_compl.mp hxE) (Finset.mem_erase.mp hxC').2
  have hun_C'E : C' ∪ Cᶜ = Finset.univ.erase k₀ := by
    ext x; simp only [C', Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, and_true]
    by_cases hx : x = k₀
    · subst hx; simp [hk₀C]
    · by_cases hxC : x ∈ C <;> simp [hx, hxC]
  have hsum_part : (∑ i ∈ C', rppWQuartic (u i)) + (∑ i ∈ Cᶜ, rppWQuartic (u i)) = W - 1 / 2 := by
    rw [← Finset.sum_union hdisj_C'E, hun_C'E]
    have h1 := Finset.add_sum_erase Finset.univ (fun i => rppWQuartic (u i)) (Finset.mem_univ k₀)
    rw [hk₀, rppWQuartic_one] at h1; dsimp [W]; unfold totalWQuartic; linarith
  have hsum_C'_le : ∑ i ∈ C', rppWQuartic (u i) ≤ (rho_hi : ℝ) * W - 1 / 2 := by
    have hdiv : (∑ i ∈ C, rppWQuartic (u i)) / W ≤ (rho_hi : ℝ) := hρ_le
    have hsumC := (div_le_iff₀ hW_pos).mp hdiv
    have h1 := Finset.add_sum_erase C (fun i => rppWQuartic (u i)) hk₀C
    rw [hk₀, rppWQuartic_one] at h1; linarith
  have hexp_le : (cert.minC.mu : ℝ) * (∑ i ∈ C', rppWQuartic (u i)) +
      (cert.minE.mu : ℝ) * (∑ i ∈ Cᶜ, rppWQuartic (u i)) ≤
      (((cert.minC.mu - cert.minE.mu) * rho_hi + cert.minE.mu : ℚ) : ℝ) * W -
        ((cert.minC.mu * (1 / 2) : ℚ) : ℝ) := by
    have hmu_diff_nn : (0 : ℝ) ≤ (cert.minC.mu : ℝ) - (cert.minE.mu : ℝ) := by
      have : (cert.minE.mu : ℝ) ≤ (cert.minC.mu : ℝ) := by exact_mod_cast hmu_leQ
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_C'_le hmu_diff_nn
    have hrew : (cert.minC.mu : ℝ) * (∑ i ∈ C', rppWQuartic (u i)) +
        (cert.minE.mu : ℝ) * (∑ i ∈ Cᶜ, rppWQuartic (u i)) =
        ((cert.minC.mu : ℝ) - (cert.minE.mu : ℝ)) * (∑ i ∈ C', rppWQuartic (u i)) +
        (cert.minE.mu : ℝ) * ((∑ i ∈ C', rppWQuartic (u i)) + ∑ i ∈ Cᶜ, rppWQuartic (u i)) := by ring
    rw [hrew, hsum_part]
    have hlin : ((cert.minC.mu : ℝ) - (cert.minE.mu : ℝ)) * ((rho_hi : ℝ) * W - 1 / 2) +
        (cert.minE.mu : ℝ) * (W - 1 / 2) =
        (((cert.minC.mu - cert.minE.mu) * rho_hi + cert.minE.mu : ℚ) : ℝ) * W -
          ((cert.minC.mu * (1 / 2) : ℚ) : ℝ) := by push_cast; ring
    linarith [hmul, hlin]
  set alphaW : ℚ := (cert.minC.mu - cert.minE.mu) * rho_hi + cert.minE.mu
  set betaC : ℚ := cert.minC.mu * (1 / 2)
  have hend_lo : Real.exp ((alphaW : ℝ) * (W_lo : ℝ) - (betaC : ℝ)) / (W_lo : ℝ) ^ n ≤ (cert.endCert.bound : ℝ) := by
    have h := exp_div_pow_le_of_checkExpDivPowQ hEndLo; push_cast at h; exact h
  have hend_hi : Real.exp ((alphaW : ℝ) * (W_hi : ℝ) - (betaC : ℝ)) / (W_hi : ℝ) ^ n ≤ (cert.endCert.bound : ℝ) := by
    have h := exp_div_pow_le_of_checkExpDivPowQ hEndHi; push_cast at h; exact h
  have hend_W : Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) / W ^ n ≤ (cert.endCert.bound : ℝ) := by
    have hconv := exp_linear_div_pow_le_max_endpoints (μ := 1) (α := (alphaW : ℝ)) (β := (betaC : ℝ))
      (m := n) hWlo_pos hW_lo hW_hi
    simp only [one_mul] at hconv
    exact hconv.trans (max_le hend_lo hend_hi)
  have hprodC' := prod_subset_le_exp_sum_w hu C' J hMinC_nn hMoutC_nn hMinC hMoutC
  have hprodE := prod_subset_le_exp_sum_w hu Cᶜ J hMinE_nn hMoutE_nn hMinE hMoutE
  have hE_card : Cᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hk_eq]
  have hE_card_sdiff : (Cᶜ \ J).card = n - k - (J ∩ Cᶜ).card := by
    have h := Finset.card_sdiff_add_card_inter Cᶜ J; rw [hE_card, Finset.inter_comm] at h; omega
  have hr_split : (J ∩ C).card + (J ∩ Cᶜ).card = r := by
    have hdisj : Disjoint (J ∩ C) (J ∩ Cᶜ) := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
    have hun : (J ∩ C) ∪ (J ∩ Cᶜ) = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; by_cases h : x ∈ C <;> tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun, hr_eq]
  set rC : ℕ := (J ∩ C).card
  set rE : ℕ := (J ∩ Cᶜ).card
  have hrC_le : rC ≤ min r k := le_min (by omega) (hk_eq ▸ Finset.card_le_card Finset.inter_subset_right)
  have hrE_le : rE ≤ n - k := hE_card ▸ Finset.card_le_card Finset.inter_subset_right
  have hrC_ge : (if r ≤ n - k then 0 else r - (n - k)) ≤ rC := by split_ifs <;> omega
  have hall_this := hall_rc (rC - (if r ≤ n - k then 0 else r - (n - k))) (by omega)
  have hrC_eq : (if r ≤ n - k then 0 else r - (n - k)) + (rC - (if r ≤ n - k then 0 else r - (n - k))) = rC := by omega
  have hrE_eq : r - rC = rE := by omega
  rw [hrC_eq, hrE_eq] at hall_this
  have hlhs_eq : (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
      ((if k₀ ∈ J then (1 : ℝ) else (1 / 2 : ℝ) ^ n) *
        (((∏ i ∈ J ∩ C', (u i) ^ 2) * (∏ i ∈ C' \ J, (u i) ^ 2 / (q i) ^ n)) *
         ((∏ i ∈ J ∩ Cᶜ, (u i) ^ 2) * (∏ i ∈ Cᶜ \ J, (u i) ^ 2 / (q i) ^ n)))) / W ^ n := by
    have hq_pos : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos (u i)
    have hq_split : (∏ i : Fin n, q i) ^ n = (∏ i ∈ J, (q i) ^ n) * (∏ i ∈ Jᶜ, (q i) ^ n) := by
      have h1 : (∏ i : Fin n, q i) = (∏ i ∈ J, q i) * (∏ i ∈ Jᶜ, q i) := by
        rw [mul_comm]; exact (Finset.prod_compl_mul_prod J q).symm
      rw [h1, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    have hu_split : (∏ i : Fin n, (u i) ^ 2) = (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2) := by
      rw [mul_comm]; exact (Finset.prod_compl_mul_prod J (fun i => (u i) ^ 2)).symm
    have hqJ_eq : (∏ j ∈ J, q j) ^ n = ∏ i ∈ J, (q i) ^ n := (Finset.prod_pow J n q).symm
    have h1 : (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
        ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2 / (q i) ^ n)) / W ^ n := by
      rw [hu_split, hq_split, hqJ_eq, Finset.prod_div_distrib]
      field_simp [(Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne', (pow_pos hW_pos n).ne']
    rw [h1]; congr 1
    have hdisjJ : Disjoint (J ∩ C') (J ∩ Cᶜ) := Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hdisj_C'E (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hdisjJc : Disjoint (C' \ J) (Cᶜ \ J) := Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hdisj_C'E (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1
    by_cases hk0J : k₀ ∈ J
    · simp only [hk0J, ↓reduceIte, one_mul]
      have hJ_eq : J = insert k₀ ((J ∩ C') ∪ (J ∩ Cᶜ)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, C', Finset.mem_erase, Finset.mem_compl]
        by_cases hx : x = k₀
        · subst hx; simp [hk0J]
        · by_cases hxC : x ∈ C <;> simp [hx, hxC]
      have hk0_not : k₀ ∉ (J ∩ C') ∪ (J ∩ Cᶜ) := by simp [C', hk₀C]
      have hJc_eq : Jᶜ = (C' \ J) ∪ (Cᶜ \ J) := by
        ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, C', Finset.mem_erase]
        by_cases hx : x = k₀
        · subst hx; simp [hk0J]
        · by_cases hxC : x ∈ C <;> simp [hx, hxC]
      nth_rw 1 [hJ_eq]
      rw [Finset.prod_insert hk0_not, hk₀, one_pow, one_mul, Finset.prod_union hdisjJ,
        hJc_eq, Finset.prod_union hdisjJc]; ring
    · simp only [hk0J, ↓reduceIte]
      have hJ_eq : J = (J ∩ C') ∪ (J ∩ Cᶜ) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, C', Finset.mem_erase, Finset.mem_compl]
        by_cases hx : x = k₀
        · subst hx; simp [hk0J]
        · by_cases hxC : x ∈ C <;> simp [hx, hxC]
      have hJc_eq : Jᶜ = insert k₀ ((C' \ J) ∪ (Cᶜ \ J)) := by
        ext x; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, C', Finset.mem_erase]
        by_cases hx : x = k₀
        · subst hx; simp [hk0J]
        · by_cases hxC : x ∈ C <;> simp [hx, hxC]
      have hk0_not : k₀ ∉ (C' \ J) ∪ (Cᶜ \ J) := by simp [C', hk₀C]
      have hk0_fac : (u k₀) ^ 2 / (q k₀) ^ n = (1 / 2 : ℝ) ^ n := by
        dsimp [q]; rw [hk₀, speedWeightQuartic_one, one_pow, one_div, one_div, inv_pow]
      nth_rw 1 [hJ_eq]
      rw [Finset.prod_union hdisjJ, hJc_eq, Finset.prod_insert hk0_not, hk0_fac,
        Finset.prod_union hdisjJc]; ring
  rw [hlhs_eq]
  have hmul_C'E :
      ((∏ i ∈ J ∩ C', (u i) ^ 2) * (∏ i ∈ C' \ J, (u i) ^ 2 / (q i) ^ n)) *
      ((∏ i ∈ J ∩ Cᶜ, (u i) ^ 2) * (∏ i ∈ Cᶜ \ J, (u i) ^ 2 / (q i) ^ n)) / W ^ n ≤
      (cert.endCert.bound : ℝ) * (cert.minE.bound : ℝ) ^ rE * (cert.moutE.bound : ℝ) ^ (n - k - rE) *
        (cert.minC.bound : ℝ) ^ (J ∩ C').card * (cert.moutC.bound : ℝ) ^ (C' \ J).card := by
    have hnnE : 0 ≤ (∏ i ∈ J ∩ Cᶜ, (u i) ^ 2) * (∏ i ∈ Cᶜ \ J, (u i) ^ 2 / (q i) ^ n) :=
      mul_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)
        (Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (pow_pos (speedWeightQuartic_pos _) n).le)
    have hnnC'_rhs : 0 ≤ Real.exp ((cert.minC.mu : ℝ) * ∑ i ∈ C', rppWQuartic (u i)) *
        (cert.minC.bound : ℝ) ^ (J ∩ C').card * (cert.moutC.bound : ℝ) ^ (C' \ J).card := by positivity
    have hprod := mul_le_mul hprodC' hprodE hnnE hnnC'_rhs
    have hdiv := div_le_div_of_nonneg_right hprod (pow_pos hW_pos n).le
    rw [hE_card_sdiff] at hdiv
    have hexp_mul : Real.exp ((cert.minC.mu : ℝ) * ∑ i ∈ C', rppWQuartic (u i)) *
        Real.exp ((cert.minE.mu : ℝ) * ∑ i ∈ Cᶜ, rppWQuartic (u i)) / W ^ n ≤ (cert.endCert.bound : ℝ) := by
      rw [← Real.exp_add]
      exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (pow_pos hW_pos n).le).trans hend_W
    have hM_nn : 0 ≤ (cert.minE.bound : ℝ) ^ rE * (cert.moutE.bound : ℝ) ^ (n - k - rE) *
        (cert.minC.bound : ℝ) ^ (J ∩ C').card * (cert.moutC.bound : ℝ) ^ (C' \ J).card := by positivity
    calc _ ≤ (Real.exp ((cert.minC.mu : ℝ) * ∑ i ∈ C', rppWQuartic (u i)) *
            Real.exp ((cert.minE.mu : ℝ) * ∑ i ∈ Cᶜ, rppWQuartic (u i)) / W ^ n) *
            ((cert.minE.bound : ℝ) ^ rE * (cert.moutE.bound : ℝ) ^ (n - k - rE) *
              (cert.minC.bound : ℝ) ^ (J ∩ C').card * (cert.moutC.bound : ℝ) ^ (C' \ J).card) := by
          dsimp only [rE]; exact hdiv.trans_eq (by ring)
      _ ≤ (cert.endCert.bound : ℝ) * _ := mul_le_mul_of_nonneg_right hexp_mul hM_nn
      _ = _ := by ring
  have hC'_card : C'.card = k - 1 := by rw [Finset.card_erase_of_mem hk₀C, hk_eq]
  by_cases hk0J : k₀ ∈ J
  · simp only [hk0J, ↓reduceIte, one_mul]
    have hrC_pos : 1 ≤ rC := Finset.card_pos.mpr ⟨k₀, Finset.mem_inter.mpr ⟨hk0J, hk₀C⟩⟩
    have hcard_in : (J ∩ C').card = rC - 1 := by
      have h1 : J ∩ C = insert k₀ (J ∩ C') := by
        ext x; simp only [C', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        by_cases hx : x = k₀ <;> simp [hx, hk0J, hk₀C]
      have h2 : k₀ ∉ J ∩ C' := by simp [C']
      have h3 : rC = (J ∩ C').card + 1 := by dsimp [rC]; rw [h1, Finset.card_insert_of_notMem h2]
      omega
    have hcard_out : (C' \ J).card = k - rC := by
      have h := Finset.card_sdiff_add_card_inter C' J
      rw [hC'_card, Finset.inter_comm, hcard_in] at h; omega
    rw [hcard_in, hcard_out] at hmul_C'E
    have hle_b : ((cert.endCert.bound * cert.minE.bound ^ rE * cert.moutE.bound ^ (n - k - rE) *
        cert.minC.bound ^ (rC - 1) * cert.moutC.bound ^ (k - rC) : ℚ) : ℝ) ≤ (bound : ℝ) := by
      have h1 := (max_le_iff.mp hall_this).1
      simp only [hrC_pos, ↓reduceIte] at h1
      exact_mod_cast h1
    push_cast at hle_b; linarith
  · simp only [hk0J, ↓reduceIte]
    have hcard_in : (J ∩ C').card = rC := by
      have h1 : J ∩ C = J ∩ C' := by
        ext x; simp only [C', Finset.mem_inter, Finset.mem_erase]
        by_cases hx : x = k₀ <;> simp [hx, hk0J]
      dsimp [rC]; rw [h1]
    have hrC_lt : rC + 1 ≤ k := by
      have h1 : k₀ ∈ C \ J := Finset.mem_sdiff.mpr ⟨hk₀C, hk0J⟩
      have h2 := Finset.card_sdiff_add_card_inter C J
      have h3 : 1 ≤ (C \ J).card := Finset.card_pos.mpr ⟨k₀, h1⟩
      rw [hk_eq, Finset.inter_comm] at h2; omega
    have hcard_out : (C' \ J).card = k - 1 - rC := by
      have h := Finset.card_sdiff_add_card_inter C' J
      rw [hC'_card, Finset.inter_comm, hcard_in] at h; omega
    rw [hcard_in, hcard_out] at hmul_C'E
    have hle_b : (((1 / 2 : ℚ) ^ n * (cert.endCert.bound * cert.minE.bound ^ rE * cert.moutE.bound ^ (n - k - rE)) *
        cert.minC.bound ^ rC * cert.moutC.bound ^ (k - 1 - rC) : ℚ) : ℝ) ≤ (bound : ℝ) := by
      have h1 := (max_le_iff.mp hall_this).2
      simp only [hrC_lt, ↓reduceIte] at h1
      exact_mod_cast h1
    push_cast at hle_b
    have hdiv_rew : (1 / 2 : ℝ) ^ n *
        (((∏ i ∈ J ∩ C', u i ^ 2) * ∏ i ∈ C' \ J, u i ^ 2 / q i ^ n) *
          ((∏ i ∈ J ∩ Cᶜ, u i ^ 2) * ∏ i ∈ Cᶜ \ J, u i ^ 2 / q i ^ n)) / W ^ n =
        (1 / 2 : ℝ) ^ n *
          (((∏ i ∈ J ∩ C', u i ^ 2) * ∏ i ∈ C' \ J, u i ^ 2 / q i ^ n) *
            ((∏ i ∈ J ∩ Cᶜ, u i ^ 2) * ∏ i ∈ Cᶜ \ J, u i ^ 2 / q i ^ n) / W ^ n) := by ring
    rw [hdiv_rew]
    have hmul2 := mul_le_mul_of_nonneg_left hmul_C'E (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
    linarith

/-- **Coupled `TailLe` 4-Block Lagrange Checker (`checkStage2LagrangeTailLeCoupledCertQ`):**
Upgrades `QuarticN2Kernel.checkStage2LagrangeTailLeCertQ` when `μ_E ≤ μ_C` and `μ_E ≤ μ_T`:
uses the exact partition `∑_{X₁} w_i + ∑_{X₂} w_i + ∑_{X₃'} w_i = W - (if isSharp then 1/2 else 0)`
to eliminate `μ_E * (ρ_hi * W + W_cut)` double-counting in the exponent! -/
def checkStage2LagrangeTailLeCoupledCertQ (n k r : ℕ) (W_lo W_hi rho_hi bound : ℚ)
    (cert : Stage2LagrangeTailLeCert) : Bool :=
  let tSize := n - cert.s_t
  let muC := cert.minC.mu
  let muT := cert.minT.mu
  let muE := cert.minE.mu
  let alphaW := (muC - muE) * rho_hi + muE
  let betaC := (if cert.isSharp then muE * (1 / 2) else 0) - (muT - muE) * cert.W_cut
  let nALo := if k + tSize ≤ n then 0 else k + tSize - n
  let nAHi := min k tSize
  decide (1 ≤ cert.s_t ∧ cert.s_t ≤ n ∧ k ≤ n ∧ r ≤ n ∧ 0 < W_lo ∧ W_lo ≤ W_hi ∧
    0 ≤ cert.W_cut ∧ muE ≤ muC ∧ muE ≤ muT ∧
    cert.minC.mu = cert.moutC.mu ∧ cert.minT.mu = cert.moutT.mu ∧ cert.minE.mu = cert.moutE.mu ∧
    (!cert.isSharp ∨ rho_hi < 1 / (2 * W_hi))) &&
  checkLagrangeMinCert cert.minC && checkLagrangeMoutCert n cert.moutC &&
  checkLagrangeMinCert cert.minT && checkLagrangeMoutCert n cert.moutT &&
  checkLagrangeMinCert cert.minE && checkLagrangeMoutCert n cert.moutE &&
  checkExpDivPowQ cert.endCert.kLo n (alphaW * W_lo - betaC) W_lo cert.endCert.bound &&
  checkExpDivPowQ cert.endCert.kHi n (alphaW * W_hi - betaC) W_hi cert.endCert.bound &&
  (List.range (nAHi - nALo + 1)).all (fun offA =>
    let nA := nALo + offA
    let n1 := if muT ≤ muC then k else k - nA
    let n2 := if muT ≤ muC then tSize - nA else tSize
    let n3 := n - n1 - n2
    (List.range (min r n1 + 1)).all fun r1 =>
      (List.range (min (r - r1) n2 + 1)).all fun r2 =>
        let r3 := r - r1 - r2
        if n3 < r3 then true
        else
          let p12 := cert.endCert.bound *
            cert.minC.bound ^ r1 * cert.moutC.bound ^ (n1 - r1) *
            cert.minT.bound ^ r2 * cert.moutT.bound ^ (n2 - r2)
          if cert.isSharp then
            let bIn := if 1 ≤ r3 then p12 * cert.minE.bound ^ (r3 - 1) * cert.moutE.bound ^ (n3 - r3) else 0
            let bOut := if r3 + 1 ≤ n3 then (1 / 2 : ℚ) ^ n * p12 * cert.minE.bound ^ r3 * cert.moutE.bound ^ (n3 - 1 - r3) else 0
            decide (max bIn bOut ≤ bound)
          else
            decide (p12 * cert.minE.bound ^ r3 * cert.moutE.bound ^ (n3 - r3) ≤ bound))

set_option maxHeartbeats 1200000 in
/-- **Coupled `TailLe` 4-Block Lagrange Theorem (`stage2_lagrange_tailLe_coupled_closed`):**
Exact partition coupling eliminating `μ_E * (ρ_hi W + W_cut)` double-counting! -/
theorem stage2_lagrange_tailLe_coupled_closed {n k r : ℕ}
    {W_lo W_hi rho_hi bound : ℚ} {cert : Stage2LagrangeTailLeCert}
    (hchk : checkStage2LagrangeTailLeCoupledCertQ n k r W_lo W_hi rho_hi bound cert = true)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i ∧ u i ≤ 1) (k₀ : Fin n) (hk₀ : u k₀ = 1)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic u) (hW_hi : totalWQuartic u ≤ (W_hi : ℝ))
    (htail : tailLe n cert.s_t u k₀ (cert.W_cut : ℝ))
    (C J : Finset (Fin n)) (hk_eq : C.card = k) (hr_eq : J.card = r)
    (hρ_le : classWeightShareQuartic u C ≤ (rho_hi : ℝ)) :
    let q : Fin n → ℝ := fun i => speedWeightQuartic (u i)
    let W : ℝ := totalWQuartic u
    (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) ≤
      (bound : ℝ) := by
  intro q W
  unfold checkStage2LagrangeTailLeCoupledCertQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hsn, hkn, hrn, hWlo_posQ, hWlo_hiQ, hWcut_nnQ,
    hmuEC, hmuET, hmuC_eq, hmuT_eq, hmuE_eq, hsharpCond⟩, hMinC_ok⟩, hMoutC_ok⟩,
    hMinT_ok⟩, hMoutT_ok⟩, hMinE_ok⟩, hMoutE_ok⟩, hEndLo⟩, hEndHi⟩, hall_tuples⟩
  rcases htail with ⟨T, hT_card, hk0_notT, hT_sum⟩
  have hWlo_pos : (0 : ℝ) < (W_lo : ℝ) := by exact_mod_cast hWlo_posQ
  have hW_pos : 0 < W := lt_of_lt_of_le hWlo_pos hW_lo
  have hMinC_nn : (0 : ℝ) ≤ (cert.minC.bound : ℝ) := by
    unfold checkLagrangeMinCert at hMinC_ok; exact_mod_cast (decide_eq_true_eq.mp hMinC_ok).2.2.1.le
  have hMoutC_nn : (0 : ℝ) ≤ (cert.moutC.bound : ℝ) := by
    unfold checkLagrangeMoutCert at hMoutC_ok; exact_mod_cast (decide_eq_true_eq.mp hMoutC_ok).2.2.2.1.le
  have hMinT_nn : (0 : ℝ) ≤ (cert.minT.bound : ℝ) := by
    unfold checkLagrangeMinCert at hMinT_ok; exact_mod_cast (decide_eq_true_eq.mp hMinT_ok).2.2.1.le
  have hMoutT_nn : (0 : ℝ) ≤ (cert.moutT.bound : ℝ) := by
    unfold checkLagrangeMoutCert at hMoutT_ok; exact_mod_cast (decide_eq_true_eq.mp hMoutT_ok).2.2.2.1.le
  have hMinE_nn : (0 : ℝ) ≤ (cert.minE.bound : ℝ) := by
    unfold checkLagrangeMinCert at hMinE_ok; exact_mod_cast (decide_eq_true_eq.mp hMinE_ok).2.2.1.le
  have hMoutE_nn : (0 : ℝ) ≤ (cert.moutE.bound : ℝ) := by
    unfold checkLagrangeMoutCert at hMoutE_ok; exact_mod_cast (decide_eq_true_eq.mp hMoutE_ok).2.2.2.1.le
  have hMinC : ∀ i, (u i) ^ 2 * Real.exp (-(cert.minC.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.minC.bound : ℝ) :=
    fun i => lagrangeMin_le_of_cert hMinC_ok (hu i).1 (hu i).2
  have hMoutC : ∀ i, ((u i) ^ 2 / (q i) ^ n) * Real.exp (-(cert.minC.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.moutC.bound : ℝ) :=
    fun i => by rw [hmuC_eq]; exact lagrangeMout_le_of_cert hMoutC_ok (hu i).1 (hu i).2
  have hMinT : ∀ i, (u i) ^ 2 * Real.exp (-(cert.minT.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.minT.bound : ℝ) :=
    fun i => lagrangeMin_le_of_cert hMinT_ok (hu i).1 (hu i).2
  have hMoutT : ∀ i, ((u i) ^ 2 / (q i) ^ n) * Real.exp (-(cert.minT.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.moutT.bound : ℝ) :=
    fun i => by rw [hmuT_eq]; exact lagrangeMout_le_of_cert hMoutT_ok (hu i).1 (hu i).2
  have hMinE : ∀ i, (u i) ^ 2 * Real.exp (-(cert.minE.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.minE.bound : ℝ) :=
    fun i => lagrangeMin_le_of_cert hMinE_ok (hu i).1 (hu i).2
  have hMoutE : ∀ i, ((u i) ^ 2 / (q i) ^ n) * Real.exp (-(cert.minE.mu : ℝ) * rppWQuartic (u i)) ≤ (cert.moutE.bound : ℝ) :=
    fun i => by rw [hmuE_eq]; exact lagrangeMout_le_of_cert hMoutE_ok (hu i).1 (hu i).2
  let X₁ : Finset (Fin n) := if cert.minT.mu ≤ cert.minC.mu then C else C \ T
  let X₂ : Finset (Fin n) := if cert.minT.mu ≤ cert.minC.mu then T \ C else T
  let X₃ : Finset (Fin n) := (C ∪ T)ᶜ
  have hdisj12 : Disjoint X₁ X₂ := by
    dsimp only [X₁, X₂]; split_ifs
    · exact Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    · exact Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
  have hdisj13 : Disjoint X₁ X₃ := Finset.disjoint_left.mpr fun i h1 h3 => by
    have h1C : i ∈ C := by dsimp only [X₁] at h1; split_ifs at h1; exact h1; exact (Finset.mem_sdiff.mp h1).1
    exact (Finset.mem_compl.mp h3) (Finset.mem_union_left T h1C)
  have hdisj23 : Disjoint X₂ X₃ := Finset.disjoint_left.mpr fun i h2 h3 => by
    have h2T : i ∈ T := by dsimp only [X₂] at h2; split_ifs at h2; exact (Finset.mem_sdiff.mp h2).1; exact h2
    exact (Finset.mem_compl.mp h3) (Finset.mem_union_right C h2T)
  have hun12 : X₁ ∪ X₂ = C ∪ T := by
    dsimp only [X₁, X₂]; split_ifs
    · exact Finset.union_sdiff_self_eq_union
    · exact Finset.sdiff_union_self_eq_union
  have hun123 : X₁ ∪ X₂ ∪ X₃ = Finset.univ := by rw [hun12]; exact Finset.union_compl (C ∪ T)
  have hsum_X1_le : ∑ i ∈ X₁, rppWQuartic (u i) ≤ (rho_hi : ℝ) * W := by
    have hsub : X₁ ⊆ C := by dsimp only [X₁]; split_ifs; exact Finset.Subset.refl C; exact Finset.sdiff_subset
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)
    have h2 : ∑ i ∈ C, rppWQuartic (u i) ≤ (rho_hi : ℝ) * W := (div_le_iff₀ hW_pos).mp hρ_le
    linarith
  have hsum_X2_le : ∑ i ∈ X₂, rppWQuartic (u i) ≤ (cert.W_cut : ℝ) := by
    have hsub : X₂ ⊆ T := by dsimp only [X₂]; split_ifs; exact Finset.sdiff_subset; exact Finset.Subset.refl T
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => rppWQuartic_nonneg (u i)).trans hT_sum
  have hsum_all : (∑ i ∈ X₁, rppWQuartic (u i)) + (∑ i ∈ X₂, rppWQuartic (u i)) +
      (∑ i ∈ X₃, rppWQuartic (u i)) = W := by
    have h1 : (∑ i ∈ X₁ ∪ X₂, rppWQuartic (u i)) + ∑ i ∈ X₃, rppWQuartic (u i) = W := by
      rw [← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩), hun123]; rfl
    rw [Finset.sum_union hdisj12] at h1; exact h1
  set alphaW : ℚ := (cert.minC.mu - cert.minE.mu) * rho_hi + cert.minE.mu
  set betaC : ℚ := (if cert.isSharp then cert.minE.mu * (1 / 2) else 0) - (cert.minT.mu - cert.minE.mu) * cert.W_cut
  have hend_lo : Real.exp ((alphaW : ℝ) * (W_lo : ℝ) - (betaC : ℝ)) / (W_lo : ℝ) ^ n ≤ (cert.endCert.bound : ℝ) := by
    have h := exp_div_pow_le_of_checkExpDivPowQ hEndLo; push_cast at h; exact h
  have hend_hi : Real.exp ((alphaW : ℝ) * (W_hi : ℝ) - (betaC : ℝ)) / (W_hi : ℝ) ^ n ≤ (cert.endCert.bound : ℝ) := by
    have h := exp_div_pow_le_of_checkExpDivPowQ hEndHi; push_cast at h; exact h
  have hend_W : Real.exp ((alphaW : ℝ) * W - (betaC : ℝ)) / W ^ n ≤ (cert.endCert.bound : ℝ) := by
    have hconv := exp_linear_div_pow_le_max_endpoints (μ := 1) (α := (alphaW : ℝ)) (β := (betaC : ℝ))
      (m := n) hWlo_pos hW_lo hW_hi
    simp only [one_mul] at hconv; exact hconv.trans (max_le hend_lo hend_hi)
  -- Block cardinalities
  set nA : ℕ := (C ∩ T).card
  have hX1_card : X₁.card = if cert.minT.mu ≤ cert.minC.mu then k else k - nA := by
    dsimp only [X₁]; split_ifs
    · exact hk_eq
    · have h := Finset.card_sdiff_add_card_inter C T; rw [hk_eq] at h; omega
  have hX2_card : X₂.card = if cert.minT.mu ≤ cert.minC.mu then (n - cert.s_t) - nA else n - cert.s_t := by
    dsimp only [X₂]; split_ifs
    · have h := Finset.card_sdiff_add_card_inter T C
      rw [hT_card, Finset.inter_comm] at h; omega
    · exact hT_card
  have hX3_card : X₃.card = n - X₁.card - X₂.card := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩)
    rw [hun123, Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj12] at h1; omega
  have hnA_le : nA ≤ min k (n - cert.s_t) :=
    le_min (hk_eq ▸ Finset.card_le_card Finset.inter_subset_left) (hT_card ▸ Finset.card_le_card Finset.inter_subset_right)
  have hnA_ge : (if k + (n - cert.s_t) ≤ n then 0 else k + (n - cert.s_t) - n) ≤ nA := by
    have h := Finset.card_union_add_card_inter C T
    have hle : (C ∪ T).card ≤ n := by have := Finset.card_le_univ (C ∪ T); simpa using this
    rw [hk_eq, hT_card] at h; split_ifs <;> omega
  set r1 : ℕ := (J ∩ X₁).card
  set r2 : ℕ := (J ∩ X₂).card
  set r3 : ℕ := (J ∩ X₃).card
  have hr_sum : r1 + r2 + r3 = r := by
    have hJ_split : (J ∩ X₁) ∪ (J ∩ X₂) ∪ (J ∩ X₃) = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      have hx : x ∈ X₁ ∪ X₂ ∪ X₃ := by rw [hun123]; exact Finset.mem_univ x
      simp only [Finset.mem_union] at hx; tauto
    have hd12 : Disjoint (J ∩ X₁) (J ∩ X₂) := Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.disjoint_left.mp hdisj12 (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hd123 : Disjoint ((J ∩ X₁) ∪ (J ∩ X₂)) (J ∩ X₃) := Finset.disjoint_left.mpr fun x h1 h3 => by
      simp only [Finset.mem_union, Finset.mem_inter] at h1 h3
      rcases h1 with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp hdisj13 h1 h3.2
      · exact Finset.disjoint_left.mp hdisj23 h2 h3.2
    have hcard := Finset.card_union_of_disjoint hd123
    rw [hJ_split, hr_eq, Finset.card_union_of_disjoint hd12] at hcard; omega
  have hr1_le : r1 ≤ min r X₁.card := le_min (by omega) (Finset.card_le_card Finset.inter_subset_right)
  have hr2_le : r2 ≤ min (r - r1) X₂.card := le_min (by omega) (Finset.card_le_card Finset.inter_subset_right)
  have hr3_le : r3 ≤ X₃.card := Finset.card_le_card Finset.inter_subset_right
  have h1_sdiff : (X₁ \ J).card = X₁.card - r1 := by
    have h := Finset.card_sdiff_add_card_inter X₁ J; rw [Finset.inter_comm] at h; omega
  have h2_sdiff : (X₂ \ J).card = X₂.card - r2 := by
    have h := Finset.card_sdiff_add_card_inter X₂ J; rw [Finset.inter_comm] at h; omega
  have h3_sdiff : (X₃ \ J).card = X₃.card - r3 := by
    have h := Finset.card_sdiff_add_card_inter X₃ J; rw [Finset.inter_comm] at h; omega
  have hnA_eq : (if k + (n - cert.s_t) ≤ n then 0 else k + (n - cert.s_t) - n) +
      (nA - (if k + (n - cert.s_t) ≤ n then 0 else k + (n - cert.s_t) - n)) = nA := by omega
  have hr3_eq : r - r1 - r2 = r3 := by omega
  have hall_1 := hall_tuples (nA - (if k + (n - cert.s_t) ≤ n then 0 else k + (n - cert.s_t) - n)) (by omega)
  simp only [hnA_eq, ← hX1_card, ← hX2_card, ← hX3_card] at hall_1
  have hall_this := hall_1 r1 (by omega) r2 (by omega)
  simp only [hr3_eq, show ¬ X₃.card < r3 from not_lt.mpr hr3_le, ↓reduceIte] at hall_this
  have hprod1 := prod_subset_le_exp_sum_w hu X₁ J hMinC_nn hMoutC_nn hMinC hMoutC
  have hprod2 := prod_subset_le_exp_sum_w hu X₂ J hMinT_nn hMoutT_nn hMinT hMoutT
  have hmuEC_nn : (0 : ℝ) ≤ (cert.minC.mu : ℝ) - (cert.minE.mu : ℝ) := by
    have : (cert.minE.mu : ℝ) ≤ (cert.minC.mu : ℝ) := by exact_mod_cast hmuEC
    linarith
  have hmuET_nn : (0 : ℝ) ≤ (cert.minT.mu : ℝ) - (cert.minE.mu : ℝ) := by
    have : (cert.minE.mu : ℝ) ≤ (cert.minT.mu : ℝ) := by exact_mod_cast hmuET
    linarith
  have hq_pos : ∀ i, 0 < q i := fun i => speedWeightQuartic_pos (u i)
  have hbase_eq : (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, (u i) ^ 2) / ((∏ i : Fin n, q i) ^ n * W ^ n) =
      ((∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2 / (q i) ^ n)) / W ^ n := by
    have hq_split : (∏ i : Fin n, q i) ^ n = (∏ i ∈ J, (q i) ^ n) * (∏ i ∈ Jᶜ, (q i) ^ n) := by
      have h1 : (∏ i : Fin n, q i) = (∏ i ∈ J, q i) * (∏ i ∈ Jᶜ, q i) := by
        rw [mul_comm]; exact (Finset.prod_compl_mul_prod J q).symm
      rw [h1, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    have hu_split : (∏ i : Fin n, (u i) ^ 2) = (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2) := by
      rw [mul_comm]; exact (Finset.prod_compl_mul_prod J (fun i => (u i) ^ 2)).symm
    have hqJ_eq : (∏ j ∈ J, q j) ^ n = ∏ i ∈ J, (q i) ^ n := (Finset.prod_pow J n q).symm
    rw [hu_split, hq_split, hqJ_eq, Finset.prod_div_distrib]
    field_simp [(Finset.prod_pos fun i _ => pow_pos (hq_pos i) n).ne', (pow_pos hW_pos n).ne']
  rw [hbase_eq]
  cases hsh : cert.isSharp with
  | false =>
    simp only [hsh, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hall_this
    have hprod3 := prod_subset_le_exp_sum_w hu X₃ J hMinE_nn hMoutE_nn hMinE hMoutE
    have hexp_le : (cert.minC.mu : ℝ) * (∑ i ∈ X₁, rppWQuartic (u i)) +
        (cert.minT.mu : ℝ) * (∑ i ∈ X₂, rppWQuartic (u i)) +
        (cert.minE.mu : ℝ) * (∑ i ∈ X₃, rppWQuartic (u i)) ≤
        (alphaW : ℝ) * W - (betaC : ℝ) := by
      dsimp only [alphaW, betaC]; simp only [hsh, Bool.false_eq_true, ↓reduceIte, zero_sub]
      have hm1 := mul_le_mul_of_nonneg_left hsum_X1_le hmuEC_nn
      have hm2 := mul_le_mul_of_nonneg_left hsum_X2_le hmuET_nn
      have hrew : (cert.minC.mu : ℝ) * (∑ i ∈ X₁, rppWQuartic (u i)) +
          (cert.minT.mu : ℝ) * (∑ i ∈ X₂, rppWQuartic (u i)) +
          (cert.minE.mu : ℝ) * (∑ i ∈ X₃, rppWQuartic (u i)) =
          ((cert.minC.mu : ℝ) - (cert.minE.mu : ℝ)) * (∑ i ∈ X₁, rppWQuartic (u i)) +
          ((cert.minT.mu : ℝ) - (cert.minE.mu : ℝ)) * (∑ i ∈ X₂, rppWQuartic (u i)) +
          (cert.minE.mu : ℝ) * ((∑ i ∈ X₁, rppWQuartic (u i)) + (∑ i ∈ X₂, rppWQuartic (u i)) +
            (∑ i ∈ X₃, rppWQuartic (u i))) := by ring
      rw [hrew, hsum_all]
      have hlin : ((cert.minC.mu : ℝ) - (cert.minE.mu : ℝ)) * ((rho_hi : ℝ) * W) +
          ((cert.minT.mu : ℝ) - (cert.minE.mu : ℝ)) * (cert.W_cut : ℝ) + (cert.minE.mu : ℝ) * W =
          (((cert.minC.mu - cert.minE.mu) * rho_hi + cert.minE.mu : ℚ) : ℝ) * W -
            ((-((cert.minT.mu - cert.minE.mu) * cert.W_cut) : ℚ) : ℝ) := by push_cast; ring
      linarith [hm1, hm2, hlin]
    have hsplit_lhs : (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2 / (q i) ^ n) =
        ((∏ i ∈ J ∩ X₁, (u i) ^ 2) * (∏ i ∈ X₁ \ J, (u i) ^ 2 / (q i) ^ n)) *
        ((∏ i ∈ J ∩ X₂, (u i) ^ 2) * (∏ i ∈ X₂ \ J, (u i) ^ 2 / (q i) ^ n)) *
        ((∏ i ∈ J ∩ X₃, (u i) ^ 2) * (∏ i ∈ X₃ \ J, (u i) ^ 2 / (q i) ^ n)) := by
      have hJ_eq : J = (J ∩ X₁) ∪ (J ∩ X₂) ∪ (J ∩ X₃) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter]
        have hx : x ∈ X₁ ∪ X₂ ∪ X₃ := by rw [hun123]; exact Finset.mem_univ x
        simp only [Finset.mem_union] at hx; tauto
      have hJc_eq : Jᶜ = (X₁ \ J) ∪ (X₂ \ J) ∪ (X₃ \ J) := by
        ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
        have hx : x ∈ X₁ ∪ X₂ ∪ X₃ := by rw [hun123]; exact Finset.mem_univ x
        simp only [Finset.mem_union] at hx; tauto
      have hdJ12 : Disjoint (J ∩ X₁) (J ∩ X₂) := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj12 (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      have hdJ123 : Disjoint ((J ∩ X₁) ∪ (J ∩ X₂)) (J ∩ X₃) := Finset.disjoint_left.mpr fun x h1 h3 => by
        simp only [Finset.mem_union, Finset.mem_inter] at h1 h3
        rcases h1 with ⟨_, h1⟩ | ⟨_, h2⟩
        · exact Finset.disjoint_left.mp hdisj13 h1 h3.2
        · exact Finset.disjoint_left.mp hdisj23 h2 h3.2
      have hdJc12 : Disjoint (X₁ \ J) (X₂ \ J) := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj12 (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1
      have hdJc123 : Disjoint ((X₁ \ J) ∪ (X₂ \ J)) (X₃ \ J) := Finset.disjoint_left.mpr fun x h1 h3 => by
        simp only [Finset.mem_union, Finset.mem_sdiff] at h1 h3
        rcases h1 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Finset.disjoint_left.mp hdisj13 h1 h3.1
        · exact Finset.disjoint_left.mp hdisj23 h2 h3.1
      nth_rw 1 [hJ_eq]
      rw [Finset.prod_union hdJ123, Finset.prod_union hdJ12,
        hJc_eq, Finset.prod_union hdJc123, Finset.prod_union hdJc12]; ring
    rw [hsplit_lhs]
    have hnn12 : ∀ S : Finset (Fin n), 0 ≤ (∏ i ∈ J ∩ S, (u i) ^ 2) * (∏ i ∈ S \ J, (u i) ^ 2 / (q i) ^ n) :=
      fun S => mul_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)
        (Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (pow_pos (hq_pos i) n).le)
    have h12 := mul_le_mul hprod1 hprod2 (hnn12 X₂) (by positivity)
    have h123 := mul_le_mul h12 hprod3 (hnn12 X₃) (by positivity)
    have hdiv := div_le_div_of_nonneg_right h123 (pow_pos hW_pos n).le
    have hr1_def : (J ∩ X₁).card = r1 := rfl
    have hr2_def : (J ∩ X₂).card = r2 := rfl
    have hr3_def : (J ∩ X₃).card = r3 := rfl
    rw [h1_sdiff, h2_sdiff, h3_sdiff, hr1_def, hr2_def, hr3_def] at hdiv
    have hexp_mul : Real.exp ((cert.minC.mu : ℝ) * ∑ i ∈ X₁, rppWQuartic (u i)) *
        Real.exp ((cert.minT.mu : ℝ) * ∑ i ∈ X₂, rppWQuartic (u i)) *
        Real.exp ((cert.minE.mu : ℝ) * ∑ i ∈ X₃, rppWQuartic (u i)) / W ^ n ≤ (cert.endCert.bound : ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (pow_pos hW_pos n).le).trans hend_W
    have hM_nn : 0 ≤ (cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1) *
        (cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2) *
        (cert.minE.bound : ℝ) ^ r3 * (cert.moutE.bound : ℝ) ^ (X₃.card - r3) := by positivity
    have hfin : _ ≤ (cert.endCert.bound : ℝ) *
        ((cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1) *
         (cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2) *
         (cert.minE.bound : ℝ) ^ r3 * (cert.moutE.bound : ℝ) ^ (X₃.card - r3)) :=
      (hdiv.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hexp_mul hM_nn)
    have hcast : ((cert.endCert.bound * cert.minC.bound ^ r1 * cert.moutC.bound ^ (X₁.card - r1) *
        cert.minT.bound ^ r2 * cert.moutT.bound ^ (X₂.card - r2) *
        cert.minE.bound ^ r3 * cert.moutE.bound ^ (X₃.card - r3) : ℚ) : ℝ) ≤ (bound : ℝ) := by
      exact_mod_cast hall_this
    push_cast at hcast; linarith
  | true =>
    simp only [hsh, ↓reduceIte, decide_eq_true_eq] at hall_this
    have hrho_lt : (rho_hi : ℝ) < 1 / (2 * (W_hi : ℝ)) := by
      simp only [hsh, Bool.not_true, Bool.false_eq_true, false_or] at hsharpCond
      have h := Rat.cast_lt (K := ℝ).mpr hsharpCond; push_cast at h; exact h
    have hk0_notC : k₀ ∉ C := by
      intro hk0C
      have hwk0 : (1 / 2 : ℝ) ≤ ∑ i ∈ C, rppWQuartic (u i) := by
        have := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk0C
        simpa [hk₀, rppWQuartic_one] using this
      have hWhi_pos : 0 < (W_hi : ℝ) := lt_of_lt_of_le hW_pos hW_hi
      have h1 : 1 / (2 * (W_hi : ℝ)) ≤ classWeightShareQuartic u C := by
        unfold classWeightShareQuartic
        calc 1 / (2 * (W_hi : ℝ)) = (1 / 2 : ℝ) / (W_hi : ℝ) := by ring
          _ ≤ (1 / 2 : ℝ) / W := div_le_div_of_nonneg_left (by norm_num) hW_pos hW_hi
          _ ≤ (∑ i ∈ C, rppWQuartic (u i)) / W := div_le_div_of_nonneg_right hwk0 hW_pos.le
      linarith
    have hk0_X3 : k₀ ∈ X₃ := Finset.mem_compl.mpr (by simp [hk0_notC, hk0_notT])
    set X₃' : Finset (Fin n) := X₃.erase k₀
    have hX3'_card : X₃'.card = X₃.card - 1 := Finset.card_erase_of_mem hk0_X3
    have hsum_X3' : (∑ i ∈ X₁, rppWQuartic (u i)) + (∑ i ∈ X₂, rppWQuartic (u i)) +
        (∑ i ∈ X₃', rppWQuartic (u i)) = W - 1 / 2 := by
      have h1 : (1 / 2 : ℝ) + ∑ i ∈ X₃', rppWQuartic (u i) = ∑ i ∈ X₃, rppWQuartic (u i) := by
        have h := Finset.add_sum_erase X₃ (fun i => rppWQuartic (u i)) hk0_X3
        rwa [hk₀, rppWQuartic_one] at h
      linarith [hsum_all, h1]
    have hexp_le : (cert.minC.mu : ℝ) * (∑ i ∈ X₁, rppWQuartic (u i)) +
        (cert.minT.mu : ℝ) * (∑ i ∈ X₂, rppWQuartic (u i)) +
        (cert.minE.mu : ℝ) * (∑ i ∈ X₃', rppWQuartic (u i)) ≤
        (alphaW : ℝ) * W - (betaC : ℝ) := by
      dsimp only [alphaW, betaC]; simp only [hsh, ↓reduceIte]
      have hm1 := mul_le_mul_of_nonneg_left hsum_X1_le hmuEC_nn
      have hm2 := mul_le_mul_of_nonneg_left hsum_X2_le hmuET_nn
      have hrew : (cert.minC.mu : ℝ) * (∑ i ∈ X₁, rppWQuartic (u i)) +
          (cert.minT.mu : ℝ) * (∑ i ∈ X₂, rppWQuartic (u i)) +
          (cert.minE.mu : ℝ) * (∑ i ∈ X₃', rppWQuartic (u i)) =
          ((cert.minC.mu : ℝ) - (cert.minE.mu : ℝ)) * (∑ i ∈ X₁, rppWQuartic (u i)) +
          ((cert.minT.mu : ℝ) - (cert.minE.mu : ℝ)) * (∑ i ∈ X₂, rppWQuartic (u i)) +
          (cert.minE.mu : ℝ) * ((∑ i ∈ X₁, rppWQuartic (u i)) + (∑ i ∈ X₂, rppWQuartic (u i)) +
            (∑ i ∈ X₃', rppWQuartic (u i))) := by ring
      rw [hrew, hsum_X3']
      have hlin : ((cert.minC.mu : ℝ) - (cert.minE.mu : ℝ)) * ((rho_hi : ℝ) * W) +
          ((cert.minT.mu : ℝ) - (cert.minE.mu : ℝ)) * (cert.W_cut : ℝ) + (cert.minE.mu : ℝ) * (W - 1 / 2) =
          (((cert.minC.mu - cert.minE.mu) * rho_hi + cert.minE.mu : ℚ) : ℝ) * W -
            ((cert.minE.mu * (1 / 2) - (cert.minT.mu - cert.minE.mu) * cert.W_cut : ℚ) : ℝ) := by push_cast; ring
      linarith [hm1, hm2, hlin]
    have hprod3' := prod_subset_le_exp_sum_w hu X₃' J hMinE_nn hMoutE_nn hMinE hMoutE
    have hsplit_lhs : (∏ i ∈ J, (u i) ^ 2) * (∏ i ∈ Jᶜ, (u i) ^ 2 / (q i) ^ n) =
        (if k₀ ∈ J then (1 : ℝ) else (1 / 2 : ℝ) ^ n) *
        (((∏ i ∈ J ∩ X₁, (u i) ^ 2) * (∏ i ∈ X₁ \ J, (u i) ^ 2 / (q i) ^ n)) *
         ((∏ i ∈ J ∩ X₂, (u i) ^ 2) * (∏ i ∈ X₂ \ J, (u i) ^ 2 / (q i) ^ n)) *
         ((∏ i ∈ J ∩ X₃', (u i) ^ 2) * (∏ i ∈ X₃' \ J, (u i) ^ 2 / (q i) ^ n))) := by
      have hd12 : Disjoint (J ∩ X₁) (J ∩ X₂) := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj12 (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
      have hd123' : Disjoint ((J ∩ X₁) ∪ (J ∩ X₂)) (J ∩ X₃') := Finset.disjoint_left.mpr fun x h1 h3 => by
        simp only [Finset.mem_union, Finset.mem_inter, X₃', Finset.mem_erase] at h1 h3
        rcases h1 with ⟨_, h1⟩ | ⟨_, h2⟩
        · exact Finset.disjoint_left.mp hdisj13 h1 h3.2.2
        · exact Finset.disjoint_left.mp hdisj23 h2 h3.2.2
      have hdJc12 : Disjoint (X₁ \ J) (X₂ \ J) := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj12 (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1
      have hdJc123' : Disjoint ((X₁ \ J) ∪ (X₂ \ J)) (X₃' \ J) := Finset.disjoint_left.mpr fun x h1 h3 => by
        simp only [Finset.mem_union, Finset.mem_sdiff, X₃', Finset.mem_erase] at h1 h3
        rcases h1 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Finset.disjoint_left.mp hdisj13 h1 h3.1.2
        · exact Finset.disjoint_left.mp hdisj23 h2 h3.1.2
      have hk0_not1 : k₀ ∉ X₁ := fun h => Finset.disjoint_left.mp hdisj13 h hk0_X3
      have hk0_not2 : k₀ ∉ X₂ := fun h => Finset.disjoint_left.mp hdisj23 h hk0_X3
      by_cases hk0J : k₀ ∈ J
      · simp only [hk0J, ↓reduceIte, one_mul]
        have hJ_eq : J = insert k₀ ((J ∩ X₁) ∪ (J ∩ X₂) ∪ (J ∩ X₃')) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, X₃', Finset.mem_erase]
          by_cases hx : x = k₀
          · subst hx; simp [hk0J]
          · have hmem : x ∈ X₁ ∪ X₂ ∪ X₃ := by rw [hun123]; exact Finset.mem_univ x
            simp only [Finset.mem_union] at hmem
            constructor
            · intro hxJ; rcases hmem with (h1 | h2) | h3
              · exact Or.inr (Or.inl (Or.inl ⟨hxJ, h1⟩))
              · exact Or.inr (Or.inl (Or.inr ⟨hxJ, h2⟩))
              · exact Or.inr (Or.inr ⟨hxJ, hx, h3⟩)
            · rintro (rfl | ((⟨hxJ, _⟩ | ⟨hxJ, _⟩) | ⟨hxJ, _⟩))
              · exact (hx rfl).elim
              · exact hxJ
              · exact hxJ
              · exact hxJ
        have hk0_not : k₀ ∉ (J ∩ X₁) ∪ (J ∩ X₂) ∪ (J ∩ X₃') := by simp [X₃', hk0_not1, hk0_not2]
        have hJc_eq : Jᶜ = (X₁ \ J) ∪ (X₂ \ J) ∪ (X₃' \ J) := by
          ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, X₃', Finset.mem_erase]
          by_cases hx : x = k₀
          · subst hx; simp [hk0J]
          · have hmem : x ∈ X₁ ∪ X₂ ∪ X₃ := by rw [hun123]; exact Finset.mem_univ x
            simp only [Finset.mem_union] at hmem
            constructor
            · intro hxJ; rcases hmem with (h1 | h2) | h3
              · exact Or.inl (Or.inl ⟨h1, hxJ⟩)
              · exact Or.inl (Or.inr ⟨h2, hxJ⟩)
              · exact Or.inr ⟨⟨hx, h3⟩, hxJ⟩
            · rintro ((⟨_, hxJ⟩ | ⟨_, hxJ⟩) | ⟨_, hxJ⟩) <;> exact hxJ
        nth_rw 1 [hJ_eq]
        rw [Finset.prod_insert hk0_not, hk₀, one_pow, one_mul,
          Finset.prod_union hd123', Finset.prod_union hd12,
          hJc_eq, Finset.prod_union hdJc123', Finset.prod_union hdJc12]; ring
      · simp only [hk0J, ↓reduceIte]
        have hJ_eq : J = (J ∩ X₁) ∪ (J ∩ X₂) ∪ (J ∩ X₃') := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, X₃', Finset.mem_erase]
          by_cases hx : x = k₀
          · subst hx; simp [hk0J]
          · have hmem : x ∈ X₁ ∪ X₂ ∪ X₃ := by rw [hun123]; exact Finset.mem_univ x
            simp only [Finset.mem_union] at hmem
            constructor
            · intro hxJ; rcases hmem with (h1 | h2) | h3
              · exact Or.inl (Or.inl ⟨hxJ, h1⟩)
              · exact Or.inl (Or.inr ⟨hxJ, h2⟩)
              · exact Or.inr ⟨hxJ, hx, h3⟩
            · rintro ((⟨hxJ, _⟩ | ⟨hxJ, _⟩) | ⟨hxJ, _⟩) <;> exact hxJ
        have hJc_eq : Jᶜ = insert k₀ ((X₁ \ J) ∪ (X₂ \ J) ∪ (X₃' \ J)) := by
          ext x; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff, X₃', Finset.mem_erase]
          by_cases hx : x = k₀
          · subst hx; simp [hk0J]
          · have hmem : x ∈ X₁ ∪ X₂ ∪ X₃ := by rw [hun123]; exact Finset.mem_univ x
            simp only [Finset.mem_union] at hmem
            constructor
            · intro hxJ; rcases hmem with (h1 | h2) | h3
              · exact Or.inr (Or.inl (Or.inl ⟨h1, hxJ⟩))
              · exact Or.inr (Or.inl (Or.inr ⟨h2, hxJ⟩))
              · exact Or.inr (Or.inr ⟨⟨hx, h3⟩, hxJ⟩)
            · rintro (rfl | ((⟨_, hxJ⟩ | ⟨_, hxJ⟩) | ⟨_, hxJ⟩))
              · exact (hx rfl).elim
              · exact hxJ
              · exact hxJ
              · exact hxJ
        have hk0_not : k₀ ∉ (X₁ \ J) ∪ (X₂ \ J) ∪ (X₃' \ J) := by simp [X₃', hk0_not1, hk0_not2]
        have hk0_fac : (u k₀) ^ 2 / (q k₀) ^ n = (1 / 2 : ℝ) ^ n := by
          dsimp [q]; rw [hk₀, speedWeightQuartic_one, one_pow, one_div, one_div, inv_pow]
        nth_rw 1 [hJ_eq]
        rw [Finset.prod_union hd123', Finset.prod_union hd12,
          hJc_eq, Finset.prod_insert hk0_not, hk0_fac,
          Finset.prod_union hdJc123', Finset.prod_union hdJc12]; ring
    rw [hsplit_lhs]
    have hnn12 : ∀ S : Finset (Fin n), 0 ≤ (∏ i ∈ J ∩ S, (u i) ^ 2) * (∏ i ∈ S \ J, (u i) ^ 2 / (q i) ^ n) :=
      fun S => mul_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)
        (Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (pow_pos (hq_pos i) n).le)
    have h12 := mul_le_mul hprod1 hprod2 (hnn12 X₂) (by positivity)
    have h123' := mul_le_mul h12 hprod3' (hnn12 X₃') (by positivity)
    have hdiv := div_le_div_of_nonneg_right h123' (pow_pos hW_pos n).le
    have hr1_def : (J ∩ X₁).card = r1 := rfl
    have hr2_def : (J ∩ X₂).card = r2 := rfl
    rw [h1_sdiff, h2_sdiff, hr1_def, hr2_def] at hdiv
    have hexp_mul : Real.exp ((cert.minC.mu : ℝ) * ∑ i ∈ X₁, rppWQuartic (u i)) *
        Real.exp ((cert.minT.mu : ℝ) * ∑ i ∈ X₂, rppWQuartic (u i)) *
        Real.exp ((cert.minE.mu : ℝ) * ∑ i ∈ X₃', rppWQuartic (u i)) / W ^ n ≤ (cert.endCert.bound : ℝ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (pow_pos hW_pos n).le).trans hend_W
    have hM_nn : 0 ≤ (cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1) *
        (cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2) *
        (cert.minE.bound : ℝ) ^ (J ∩ X₃').card * (cert.moutE.bound : ℝ) ^ (X₃' \ J).card := by positivity
    have hprod_core :
        ((∏ i ∈ J ∩ X₁, u i ^ 2) * ∏ i ∈ X₁ \ J, u i ^ 2 / q i ^ n) *
        ((∏ i ∈ J ∩ X₂, u i ^ 2) * ∏ i ∈ X₂ \ J, u i ^ 2 / q i ^ n) *
        ((∏ i ∈ J ∩ X₃', u i ^ 2) * ∏ i ∈ X₃' \ J, u i ^ 2 / q i ^ n) / W ^ n ≤
        (cert.endCert.bound : ℝ) *
          (cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1) *
          (cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2) *
          (cert.minE.bound : ℝ) ^ (J ∩ X₃').card * (cert.moutE.bound : ℝ) ^ (X₃' \ J).card := by
      calc _ ≤ (Real.exp ((cert.minC.mu : ℝ) * ∑ i ∈ X₁, rppWQuartic (u i)) *
              Real.exp ((cert.minT.mu : ℝ) * ∑ i ∈ X₂, rppWQuartic (u i)) *
              Real.exp ((cert.minE.mu : ℝ) * ∑ i ∈ X₃', rppWQuartic (u i)) / W ^ n) *
              ((cert.minC.bound : ℝ) ^ r1 * (cert.moutC.bound : ℝ) ^ (X₁.card - r1) *
               (cert.minT.bound : ℝ) ^ r2 * (cert.moutT.bound : ℝ) ^ (X₂.card - r2) *
               (cert.minE.bound : ℝ) ^ (J ∩ X₃').card * (cert.moutE.bound : ℝ) ^ (X₃' \ J).card) := by
            exact hdiv.trans_eq (by ring)
        _ ≤ (cert.endCert.bound : ℝ) * _ := mul_le_mul_of_nonneg_right hexp_mul hM_nn
        _ = _ := by ring
    by_cases hk0J : k₀ ∈ J
    · simp only [hk0J, ↓reduceIte, one_mul]
      have hr3_pos : 1 ≤ r3 := Finset.card_pos.mpr ⟨k₀, Finset.mem_inter.mpr ⟨hk0J, hk0_X3⟩⟩
      have hcard_in : (J ∩ X₃').card = r3 - 1 := by
        have h1 : J ∩ X₃ = insert k₀ (J ∩ X₃') := by
          ext x; simp only [X₃', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          by_cases hx : x = k₀ <;> simp [hx, hk0J, hk0_X3]
        have h2 : k₀ ∉ J ∩ X₃' := by simp [X₃']
        have h3 : r3 = (J ∩ X₃').card + 1 := by dsimp [r3]; rw [h1, Finset.card_insert_of_notMem h2]
        omega
      have hcard_out : (X₃' \ J).card = X₃.card - r3 := by
        have h := Finset.card_sdiff_add_card_inter X₃' J
        rw [hX3'_card, Finset.inter_comm, hcard_in] at h; omega
      rw [hcard_in, hcard_out] at hprod_core
      have hle_b := (max_le_iff.mp hall_this).1
      simp only [hr3_pos, ↓reduceIte] at hle_b
      have hcast : ((cert.endCert.bound * cert.minC.bound ^ r1 * cert.moutC.bound ^ (X₁.card - r1) *
          cert.minT.bound ^ r2 * cert.moutT.bound ^ (X₂.card - r2) *
          cert.minE.bound ^ (r3 - 1) * cert.moutE.bound ^ (X₃.card - r3) : ℚ) : ℝ) ≤ (bound : ℝ) := by
        exact_mod_cast hle_b
      push_cast at hcast; linarith
    · simp only [hk0J, ↓reduceIte]
      have hcard_in : (J ∩ X₃').card = r3 := by
        have h1 : J ∩ X₃ = J ∩ X₃' := by
          ext x; simp only [X₃', Finset.mem_inter, Finset.mem_erase]
          by_cases hx : x = k₀ <;> simp [hx, hk0J]
        dsimp [r3]; rw [h1]
      have hr3_lt : r3 + 1 ≤ X₃.card := by
        have h1 : k₀ ∈ X₃ \ J := Finset.mem_sdiff.mpr ⟨hk0_X3, hk0J⟩
        have h2 := Finset.card_sdiff_add_card_inter X₃ J
        have h3 : 1 ≤ (X₃ \ J).card := Finset.card_pos.mpr ⟨k₀, h1⟩
        rw [Finset.inter_comm] at h2; omega
      have hcard_out : (X₃' \ J).card = X₃.card - 1 - r3 := by
        have h := Finset.card_sdiff_add_card_inter X₃' J
        rw [hX3'_card, Finset.inter_comm, hcard_in] at h; omega
      rw [hcard_in, hcard_out] at hprod_core
      have hle_b := (max_le_iff.mp hall_this).2
      simp only [hr3_lt, ↓reduceIte] at hle_b
      have hcast : (((1 / 2 : ℚ) ^ n * (cert.endCert.bound * cert.minC.bound ^ r1 * cert.moutC.bound ^ (X₁.card - r1) *
          cert.minT.bound ^ r2 * cert.moutT.bound ^ (X₂.card - r2)) *
          cert.minE.bound ^ r3 * cert.moutE.bound ^ (X₃.card - 1 - r3) : ℚ) : ℝ) ≤ (bound : ℝ) := by
        exact_mod_cast hle_b
      push_cast at hcast
      have hdiv_rew : (1 / 2 : ℝ) ^ n *
          (((∏ i ∈ J ∩ X₁, u i ^ 2) * ∏ i ∈ X₁ \ J, u i ^ 2 / q i ^ n) *
           ((∏ i ∈ J ∩ X₂, u i ^ 2) * ∏ i ∈ X₂ \ J, u i ^ 2 / q i ^ n) *
           ((∏ i ∈ J ∩ X₃', u i ^ 2) * ∏ i ∈ X₃' \ J, u i ^ 2 / q i ^ n)) / W ^ n =
          (1 / 2 : ℝ) ^ n *
            (((∏ i ∈ J ∩ X₁, u i ^ 2) * ∏ i ∈ X₁ \ J, u i ^ 2 / q i ^ n) *
             ((∏ i ∈ J ∩ X₂, u i ^ 2) * ∏ i ∈ X₂ \ J, u i ^ 2 / q i ^ n) *
             ((∏ i ∈ J ∩ X₃', u i ^ 2) * ∏ i ∈ X₃' \ J, u i ^ 2 / q i ^ n) / W ^ n) := by ring
      rw [hdiv_rew]
      have hmul2 := mul_le_mul_of_nonneg_left hprod_core (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
      linarith

/-- Branch-A (`k₀ ∈ C`) closure choice inside `Stage2BranchCoupledRow`:
- `.rhoLtHalf`: `rho_hi * W_hi < 1/2` (`k₀ ∈ C` impossible)
- `.boostSharp cutsA`: Sharp Quadratic Branch A Boost (`checkT3wBoostBranchASharpQ`)
- `.lagMemC lagBound cert lamHi uCert`: Coupled `k₀ ∈ C` Lagrange (`checkStage2LagrangeCoupledMemCQ`)! -/
inductive BranchAClosure where
  | rhoLtHalf
  | boostSharp (cutsA : List ℚ)
  | lagMemC (lagBound : ℚ) (cert : Stage2LagrangeCoupledCert) (lamHi : ℚ) (uCert : RatLogCert)
  deriving DecidableEq, Repr

/-- Unified Branch-Coupled Boost–Lagrange Stage-2 row (`k₀ ∈ C` vs `k₀ ∉ C` with `W_C`-split at `xCut`!):
- Branch A (`k₀ ∈ C`): closed by `branchA` (`.rhoLtHalf`, `.boostSharp`, or `.lagMemC`).
- Branch B (`k₀ ∉ C`): split at `xCut ≥ 0`:
  - `W_C ∈ [xCut, min(rho_hi * W_hi, W_hi - 1/2)]`: closed by `checkT3wBoostBranchBRangeQ` (`cutsB`).
  - `W_C ∈ [0, xCut]` (skipped if `xCut = 0`): closed by `checkStage2LagrangeCoupledNotMemCQ` at
    `rhoEff = min rho_hi (xCut / W_lo)`! -/
structure Stage2BranchCoupledRow where
  branchA : BranchAClosure
  xCut : ℚ
  cutsB : List ℚ
  lagNotC : Option (ℚ × Stage2LagrangeCoupledCert × ℚ × RatLogCert)
  deriving DecidableEq, Repr

/-- Helper checking that `lamHi` satisfies the `dCell` product-bound constraint for any Lagrange sub-witness. -/
def Stage2BranchCoupledRow.checkLamHi (dCell m pPrevNat : ℕ) (row : Stage2BranchCoupledRow) : Bool :=
  let aOk := match row.branchA with
    | .lagMemC _ _ lamHi _ => decide ((dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ lamHi * (pPrevNat : ℚ))
    | _ => true
  let bOk := match row.lagNotC with
    | some (_, _, lamHi, _) => decide ((dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ lamHi * (pPrevNat : ℚ))
    | none => true
  aOk && bOk

/-- Pure-rational checker for `Stage2BranchCoupledRow` at arbitrary `dCap` and `etaSq`. -/
def checkStage2BranchCoupledDmaxEtaQ (n k r j M dCap : ℕ) (allowEdmonds : Bool)
    (W_lo W_hi Fj etaSq B_tgt : ℚ) (row : Stage2BranchCoupledRow) : Bool :=
  let th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  let rhoHi : ℚ := (dCap : ℚ) ^ 2 * th2
  let preOk := decide (1 ≤ j ∧ 2 ≤ k ∧ k ≤ n ∧ r ≤ n ∧ 1 ≤ dCap ∧ 0 < M ∧
    1 / 2 ≤ W_hi ∧ 0 < W_lo ∧ W_lo ≤ W_hi ∧ 0 ≤ Fj ∧ 0 ≤ th2 ∧ 0 ≤ row.xCut)
  let aOk := match row.branchA with
    | .rhoLtHalf => decide (rhoHi * W_hi < 1 / 2)
    | .boostSharp cutsA =>
      checkT3wBoostBranchASharpQ n k allowEdmonds W_hi (rhoHi * W_hi) Fj cutsA
    | .lagMemC lagBound cert lamHi uCert =>
      decide (0 < lagBound ∧ 0 < lamHi) &&
      checkStage2LagrangeCoupledMemCQ n k r W_lo W_hi rhoHi lagBound cert &&
      checkRatLogCert 1 (lagBound * lamHi ^ n) B_tgt uCert
  let bHiOk := checkT3wBoostBranchBRangeQ n k allowEdmonds W_hi row.xCut (rhoHi * W_hi) Fj row.cutsB
  let bLoOk :=
    if decide (row.xCut = 0) then true
    else match row.lagNotC with
      | none => false
      | some (lagBound, cert, lamHi, uCert) =>
        let rhoEff : ℚ := min rhoHi (row.xCut / W_lo)
        decide (0 < lagBound ∧ 0 < lamHi) &&
        checkStage2LagrangeCoupledNotMemCQ n k r W_lo W_hi rhoEff lagBound cert &&
        checkRatLogCert 1 (lagBound * lamHi ^ n) B_tgt uCert
  preOk && aOk && bHiOk && bLoOk

/-- Pure-rational PDD wrapper for `Stage2BranchCoupledRow`. -/
structure Stage2BranchCoupledPddRow where
  Gp : ℕ
  m_c : ℕ
  k_c : ℕ
  c_c : ℕ
  d_c : ℕ
  core : Stage2BranchCoupledRow
  deriving DecidableEq, Repr

def checkStage2BranchCoupledPddEtaQ (n k r j M N_Q : ℕ) (facs : List (ℕ × ℕ)) (allowEdmonds : Bool)
    (W_lo W_hi Fj etaSq B0 B_tgt : ℚ) (row : Stage2BranchCoupledPddRow) : Bool :=
  decide (2 ≤ row.Gp) &&
  checkPddLogCertQ k N_Q facs row.Gp B0 row.m_c row.k_c row.c_c row.d_c &&
  checkStage2BranchCoupledDmaxEtaQ n k r j M (row.Gp - 1) allowEdmonds W_lo W_hi Fj etaSq B_tgt row.core

/-- Helper: close a counterexample from a Stage-2 `Π(u; J, C) ≤ lagBound` bound, `lamHi`, and
`checkRatLogCert 1 (lagBound * lamHi ^ n) B_tgt uCert = true`! -/
private theorem false_of_lagBound_and_lamHi {n r m : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n)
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
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    {lagBound lamHi B_tgt : ℚ} {uCert : RatLogCert}
    (hlag_pos : 0 < lagBound)
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (lamHi : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hucert : checkRatLogCert 1 (lagBound * lamHi ^ n) B_tgt uCert = true)
    (hlag_all : ∀ J : Finset (Fin n), J.card = r →
      let q : Fin n → ℝ := fun i => speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))
      let W : ℝ := totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ))
      (∏ j ∈ J, q j) ^ n * (∏ i : Fin n, ((v i : ℝ) / (v k₀ : ℝ)) ^ 2) /
        ((∏ i : Fin n, q i) ^ n * W ^ n) ≤ (lagBound : ℝ)) :
    False := by
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  obtain ⟨ht_pos, J, hJ_card, hsp_le⟩ :=
    speedProd_sq_le_lagrange_mul_lam_pow hn hmr v hv k₀ z hdet bStar horth hgs h hh_li hh_v hh_z hdetH_le
  have hlagJ := hlag_all J hJ_card
  have hlam_nn : 0 ≤ D_cell / ∏ i : Fin m, wNormSq (fun s => speedWeightQuartic (u s)) (bStar ⟨i.1, by omega⟩) :=
    div_nonneg hD_nn ht_pos.le
  have hlam_pow := pow_le_pow_left₀ hlam_nn hlam_le n
  have hsp_sq_le : (speedProd v : ℝ) ^ 2 ≤ ((lagBound * lamHi ^ n : ℚ) : ℝ) := by
    push_cast
    exact hsp_le.trans (mul_le_mul hlagJ hlam_pow (pow_nonneg hlam_nn n) (by exact_mod_cast hlag_pos.le))
  have hlog_cert := half_mul_log_lt_of_checkRatLogCert hucert
  have hsp_pos : (0 : ℝ) < (speedProd v : ℝ) := Nat.cast_pos.mpr (speedProd_pos hv)
  have hlog_le : Real.log ((speedProd v : ℝ) ^ 2) ≤ Real.log ((lagBound * lamHi ^ n : ℚ) : ℝ) :=
    Real.log_le_log (sq_pos_of_pos hsp_pos) hsp_sq_le
  rw [Real.log_pow] at hlog_le
  push_cast at hlog_le hlog_cert; linarith

/-- **Soundness of `checkStage2BranchCoupledDmaxEtaQ` (`stage2_branch_coupled_dmax_eta_closed`):**
Exhaustively splits `k₀ ∈ C` (Branch A) vs `k₀ ∉ C` (Branch B, split at `xCut`)! -/
theorem stage2_branch_coupled_dmax_eta_closed {n k r m j M dCap : ℕ} {allowEdmonds : Bool}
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
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi Fj etaSq B_tgt : ℚ} {R : ℝ} {row : Stage2BranchCoupledRow}
    (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hd_le : C.gcd v ≤ dCap)
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hlam_a : ∀ lagB cert lamHi uCert, row.branchA = .lagMemC lagB cert lamHi uCert →
      D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨i.1, by omega⟩)) ≤ (lamHi : ℝ))
    (hlam_b : ∀ lagB cert lamHi uCert, row.lagNotC = some (lagB, cert, lamHi, uCert) →
      D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨i.1, by omega⟩)) ≤ (lamHi : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hnot_pt : ∀ qEff : ℝ,
      (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
      ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hnot_ed : allowEdmonds = true →
      ∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1))
    (hchk : checkStage2BranchCoupledDmaxEtaQ n k r j M dCap allowEdmonds W_lo W_hi Fj etaSq B_tgt row = true) :
    False := by
  unfold checkStage2BranchCoupledDmaxEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, hk2, _, _, _, _, _, hWlo_posQ, _, _, hth_nn, hxCut_nn⟩, haOk⟩, hbHiOk⟩, hbLoOk⟩
  set th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  set rhoHi : ℚ := (dCap : ℚ) ^ 2 * th2
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax i)⟩
  have hk₀ : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
  have hW_pos : 0 < totalWQuartic u :=
    Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) ⟨k₀, Finset.mem_univ k₀⟩
  have hρ_le : classWeightShareQuartic u C ≤ (rhoHi : ℝ) := by
    have hd_cast : ((C.gcd v : ℕ) : ℝ) ^ 2 ≤ ((dCap : ℚ) : ℝ) ^ 2 := by
      have : ((C.gcd v : ℕ) : ℝ) ≤ (dCap : ℝ) := by exact_mod_cast hd_le
      push_cast; nlinarith
    have hthR : (0 : ℝ) ≤ (th2 : ℝ) := by exact_mod_cast hth_nn
    calc classWeightShareQuartic u C ≤ ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2 : ℝ) := hshare
      _ ≤ ((dCap : ℚ) : ℝ) ^ 2 * (th2 : ℝ) := mul_le_mul_of_nonneg_right hd_cast hthR
      _ = (rhoHi : ℝ) := by dsimp [rhoHi]; push_cast; rfl
  have hWC_le : ∑ i ∈ C, rppWQuartic (u i) ≤ ((rhoHi * W_hi : ℚ) : ℝ) := by
    have hsum_eq : ∑ i ∈ C, rppWQuartic (u i) = classWeightShareQuartic u C * totalWQuartic u := by
      unfold classWeightShareQuartic; exact (div_mul_cancel₀ _ hW_pos.ne').symm
    have hρ_nn : 0 ≤ classWeightShareQuartic u C :=
      div_nonneg (Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)) hW_pos.le
    rw [hsum_eq]; push_cast; exact mul_le_mul hρ_le hW_hi hW_pos.le (hρ_nn.trans hρ_le)
  by_cases hk₀C : k₀ ∈ C
  · cases hbrA : row.branchA with
    | rhoLtHalf =>
      rw [hbrA] at haOk; simp only [decide_eq_true_eq] at haOk
      have hhalf : (1 / 2 : ℝ) ≤ ∑ i ∈ C, rppWQuartic (u i) := by
        have := Finset.single_le_sum (fun i _ => rppWQuartic_nonneg (u i)) hk₀C
        simpa [hk₀, rppWQuartic_one] using this
      have hltR : ((rhoHi * W_hi : ℚ) : ℝ) < (1 / 2 : ℝ) := by
        simpa using (Rat.cast_lt (K := ℝ).mpr haOk)
      linarith
    | boostSharp cutsA =>
      rw [hbrA] at haOk
      exact branchA_boost_sharp_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hWC_le hnot_pt hnot_ed haOk
    | lagMemC lagBound cert lamHi uCert =>
      rw [hbrA] at haOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at haOk
      rcases haOk with ⟨⟨⟨hlag_pos, _⟩, hcert_ok⟩, hucert⟩
      exact false_of_lagBound_and_lamHi hn hmr v hv k₀ z hdet bStar horth hgs h hh_li hh_v hh_z
        hD_nn hdetH_le hlag_pos (hlam_a lagBound cert lamHi uCert hbrA) hlog_lb hucert
        (fun J hJ => stage2_lagrange_coupled_mem_C_closed hcert_ok hu k₀ hk₀ hW_lo hW_hi C J hk_eq hJ hk₀C hρ_le)
  · rcases le_total (row.xCut : ℝ) (∑ i ∈ C, rppWQuartic (u i)) with hge | hle
    · exact branchB_boost_range_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hge hWC_le hnot_pt hnot_ed hbHiOk
    · by_cases hx0 : row.xCut = 0
      · have hWC_pos : 0 < ∑ i ∈ C, rppWQuartic (u i) :=
          Finset.sum_pos (fun i _ => rppWQuartic_pos (hu i).1) (Finset.card_pos.mp (by omega))
        rw [hx0, Rat.cast_zero] at hle; linarith
      · simp only [hx0, ↓reduceIte] at hbLoOk
        cases hnotC : row.lagNotC with
        | none => rw [hnotC] at hbLoOk; simp at hbLoOk
        | some quad =>
          rcases quad with ⟨lagBound, cert, lamHi, uCert⟩
          rw [hnotC] at hbLoOk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbLoOk
          rcases hbLoOk with ⟨⟨⟨hlag_pos, _⟩, hcert_ok⟩, hucert⟩
          have hρ_eff : classWeightShareQuartic u C ≤ ((min rhoHi (row.xCut / W_lo) : ℚ) : ℝ) := by
            rw [Rat.cast_min]; refine le_min hρ_le ?_
            unfold classWeightShareQuartic; push_cast
            have hWlo_pos : (0 : ℝ) < (W_lo : ℝ) := by exact_mod_cast hWlo_posQ
            calc (∑ i ∈ C, rppWQuartic (u i)) / totalWQuartic u
                ≤ (row.xCut : ℝ) / totalWQuartic u := div_le_div_of_nonneg_right hle hW_pos.le
              _ ≤ (row.xCut : ℝ) / (W_lo : ℝ) := div_le_div_of_nonneg_left (by exact_mod_cast hxCut_nn) hWlo_pos hW_lo
          exact false_of_lagBound_and_lamHi hn hmr v hv k₀ z hdet bStar horth hgs h hh_li hh_v hh_z
            hD_nn hdetH_le hlag_pos (hlam_b lagBound cert lamHi uCert hnotC) hlog_lb hucert
            (fun J hJ => stage2_lagrange_coupled_not_mem_C_closed hcert_ok hu k₀ hk₀ hW_lo hW_hi C J hk_eq hJ hk₀C hρ_eff)

/-- **Soundness of `checkStage2BranchCoupledPddEtaQ` (`stage2_branch_coupled_pdd_eta_closed`):** -/
theorem stage2_branch_coupled_pdd_eta_closed {n k r m j M D N_Q : ℕ} {allowEdmonds : Bool}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : ∏ q ∈ Q, q = N_Q)
    (facs : List (ℕ × ℕ)) (hfacs : checkDvdFacs D facs = true)
    (hdiv : D * (∏ q ∈ Q, q) ∣ speedProd v)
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
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi Fj etaSq B0 B_tgt : ℚ} {R : ℝ} {row : Stage2BranchCoupledPddRow}
    (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hlam_a : ∀ lagB cert lamHi uCert, row.core.branchA = .lagMemC lagB cert lamHi uCert →
      D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨i.1, by omega⟩)) ≤ (lamHi : ℝ))
    (hlam_b : ∀ lagB cert lamHi uCert, row.core.lagNotC = some (lagB, cert, lamHi, uCert) →
      D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
        (bStar ⟨i.1, by omega⟩)) ≤ (lamHi : ℝ))
    (hB0 : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hnot_pt : ∀ qEff : ℝ,
      (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
      ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hnot_ed : allowEdmonds = true →
      ∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1))
    (hchk : checkStage2BranchCoupledPddEtaQ n k r j M N_Q facs allowEdmonds W_lo W_hi Fj etaSq B0 B_tgt row = true) :
    False := by
  unfold checkStage2BranchCoupledPddEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hGp2, hpdd_ok⟩, hcore_ok⟩
  by_cases hd_ge : row.Gp ≤ C.gcd v
  · have hlog_gt := pdd_log_gt_of_checkPddLogCertQ v hv Q hQ hNQ facs hfacs hdiv C hk_eq hd_ge hpdd_ok
    linarith
  · exact stage2_branch_coupled_dmax_eta_closed hn hmr v hv k₀ hmax z hdet bStar horth hgs h hh_li
      hh_v hh_z C hk_eq hD_nn hdetH_le hR0 hR_sq hW_lo hW_hi (by omega) hshare hlam_a hlam_b
      hlog_lb hnot_pt hnot_ed hcore_ok

/-- Coupled `TailLe` Dmax checker (`checkStage2LagrangeTailLeCoupledDmaxEtaQ`). -/
def checkStage2LagrangeTailLeCoupledDmaxEtaQ (n k r j M dMax : ℕ) (W_lo W_hi Fj etaSq B_tgt : ℚ)
    (row : Stage2LagrangeTailLeDmaxRow) : Bool :=
  let th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  let rho_hi : ℚ := (dMax : ℚ) ^ 2 * th2
  decide (1 ≤ j ∧ 2 ≤ k ∧ k ≤ n ∧ r ≤ n ∧ 1 ≤ dMax ∧ 0 < M ∧ 0 ≤ th2 ∧ 0 < row.lagBound ∧ 0 < row.lamHi) &&
  checkStage2LagrangeTailLeCoupledCertQ n k r W_lo W_hi rho_hi row.lagBound row.cert &&
  checkRatLogCert 1 (row.lagBound * row.lamHi ^ n) B_tgt row.uCert

/-- Coupled `TailLe` PDD checker (`checkStage2LagrangeTailLeCoupledPddEtaQ`). -/
def checkStage2LagrangeTailLeCoupledPddEtaQ (n k r j M N_Q : ℕ) (facs : List (ℕ × ℕ))
    (W_lo W_hi Fj etaSq B0 B_tgt : ℚ) (row : Stage2LagrangeTailLePddRow) : Bool :=
  decide (2 ≤ row.Gp) &&
  checkPddLogCertQ k N_Q facs row.Gp B0 row.m_c row.k_c row.c_c row.d_c &&
  checkStage2LagrangeTailLeCoupledDmaxEtaQ n k r j M (row.Gp - 1) W_lo W_hi Fj etaSq B_tgt
    { lamHi := row.lamHi, lagBound := row.lagBound, cert := row.cert, uCert := row.uCert }

theorem stage2_lagrange_tailLe_coupled_dmax_eta_closed {n k r m j M dMax : ℕ}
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
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi Fj etaSq B_tgt : ℚ} {row : Stage2LagrangeTailLeDmaxRow}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (htail : tailLe n row.cert.s_t (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ (row.cert.W_cut : ℝ))
    (hd_le : C.gcd v ≤ dMax)
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangeTailLeCoupledDmaxEtaQ n k r j M dMax W_lo W_hi Fj etaSq B_tgt row = true) :
    False := by
  unfold checkStage2LagrangeTailLeCoupledDmaxEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨_, _, _, _, _, _, hth_nn, hlag_pos, _⟩, hcert_ok⟩, hucert⟩
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax i)⟩
  have hk₀ : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
  have hρ_le : classWeightShareQuartic u C ≤ (((dMax : ℚ) ^ 2 * th2QuarticW M j W_hi Fj etaSq : ℚ) : ℝ) := by
    push_cast
    exact hshare.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd_le) 2) (by exact_mod_cast hth_nn))
  exact false_of_lagBound_and_lamHi hn hmr v hv k₀ z hdet bStar horth hgs h hh_li hh_v hh_z
    hD_nn hdetH_le hlag_pos hlam_le hlog_lb hucert
    (fun J hJ => stage2_lagrange_tailLe_coupled_closed hcert_ok hu k₀ hk₀ hW_lo hW_hi htail C J hk_eq hJ hρ_le)

theorem stage2_lagrange_tailLe_coupled_pdd_eta_closed {n k r m j M D N_Q : ℕ}
    (hn : 0 < n) (hmr : m + r = n - 1)
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ D) (hNQ : ∏ q ∈ Q, q = N_Q)
    (facs : List (ℕ × ℕ)) (hfacs : checkDvdFacs D facs = true)
    (hdiv : D * (∏ q ∈ Q, q) ∣ speedProd v)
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
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le :
      let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ)
      (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi Fj etaSq B0 B_tgt : ℚ} {row : Stage2LagrangeTailLePddRow}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (htail : tailLe n row.cert.s_t (fun i => (v i : ℝ) / (v k₀ : ℝ)) k₀ (row.cert.W_cut : ℝ))
    (hshare : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
      ((C.gcd v : ℕ) : ℝ) ^ 2 * (th2QuarticW M j W_hi Fj etaSq : ℝ))
    (hlam_le : D_cell / (∏ i : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨i.1, by omega⟩)) ≤ (row.lamHi : ℝ))
    (hB0 : Real.log (speedProd v : ℝ) < (B0 : ℝ))
    (hlog_lb : (B_tgt : ℝ) ≤ Real.log (speedProd v : ℝ))
    (hchk : checkStage2LagrangeTailLeCoupledPddEtaQ n k r j M N_Q facs W_lo W_hi Fj etaSq B0 B_tgt row = true) :
    False := by
  unfold checkStage2LagrangeTailLeCoupledPddEtaQ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hGp2, hpdd_ok⟩, hdmax_ok⟩
  by_cases hd_ge : row.Gp ≤ C.gcd v
  · have hlog_gt := pdd_log_gt_of_checkPddLogCertQ v hv Q hQ hNQ facs hfacs hdiv C hk_eq hd_ge hpdd_ok
    linarith
  · exact stage2_lagrange_tailLe_coupled_dmax_eta_closed hn hmr v hv k₀ hmax z hdet bStar horth hgs
      h hh_li hh_v hh_z C hk_eq hD_nn hdetH_le hW_lo hW_hi htail (by omega) hshare hlam_le hlog_lb hdmax_ok

end CoupledLagrangeAndBranchCoupling

/-! ## §4  Unified Fused Stage-2 Witness (`QuarticStage2WitnessFused`) & Bridge to `QuarticN2Kernel` -/

section FusedStage2Witness

/-- Unified Stage-2 per-`k` witness fusing:
- All Wave N2 witnesses (`.n2 w`: `ign`, `tailGeDmax`, `tailGePdd`, `tailLeLagrangeDmax`, `tailLeLagrangePdd`),
- All Stage-0 Boost witnesses (`.boost w`: `t3wBoost`, `rhoT3wBoostDmax`, `rhoT3wBoostPdd`), with
  **UNCONDITIONAL Edmonds** (`allowEdmonds := true` for ALL `s ≤ j`!),
- Sharp Quadratic Branch A + Branch B (`.t3wBoostSharp`, `.rhoT3wBoostSharpDmax`, `.rhoT3wBoostSharpPdd`),
- Branch-Coupled Boost–Lagrange with `W_C`-split (`.branchCoupledDmax`, `.branchCoupledPdd`),
- Coupled `TailLe` 4-Block Lagrange (`.tailLeLagrangeCoupledDmax`, `.tailLeLagrangeCoupledPdd`)! -/
inductive QuarticStage2WitnessFused where
  | n2 (w : QuarticStage2WitnessN2)
  | t3wBoostUncond (cuts : List ℚ)
  | t3wBoostSharp (cutsA cutsB : List ℚ)
  | rhoT3wBoostSharpDmax (M_th2 : ℕ) (cutsA cutsB : List ℚ)
  | rhoT3wBoostSharpPdd (M_th2 : ℕ) (cutsA cutsB : List ℚ) (row : Stage2RhoT3wPddRow)
  | branchCoupledDmax (M_th2 : ℕ) (row : Stage2BranchCoupledRow)
  | branchCoupledPdd (M_th2 : ℕ) (row : Stage2BranchCoupledPddRow)
  | tailLeLagrangeCoupledDmax (M_th2 : ℕ) (row : Stage2LagrangeTailLeDmaxRow)
  | tailLeLagrangeCoupledPdd (M_th2 : ℕ) (row : Stage2LagrangeTailLePddRow)
  deriving DecidableEq, Repr

/-- Pure-rational checker for `QuarticStage2WitnessFused` (uses `allowEdmonds = true` unconditionally!). -/
def QuarticStage2WitnessFused.check (mode : QuarticPoolMode) (n k r m j dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ)
    (tailLeCtx : Option (ℕ × ℚ)) (geList : List (ℕ × ℚ))
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) : QuarticStage2WitnessFused → Bool
  | .n2 w => w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower tailLeCtx geList pddCtx
  | .t3wBoostUncond cuts =>
    checkT3wBoostQ n k true W_hi Fj cuts
  | .t3wBoostSharp cutsA cutsB =>
    checkT3wBoostSharpQ n k true W_hi Fj cutsA cutsB
  | .rhoT3wBoostSharpDmax M_th2 cutsA cutsB =>
    decide (11 ≤ n ∧ n ≤ 20 ∧ n - k < (subsetDmaxTableN2 n).length) &&
    checkRhoT3wBoostSharpEtaQ n k j M_th2 ((subsetDmaxTableN2 n).getD (n - k) 1)
      true W_hi Fj (mode.etaSq j) cutsA cutsB
  | .rhoT3wBoostSharpPdd M_th2 cutsA cutsB row =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      checkRhoT3wBoostSharpPddRowEtaQ n k j M_th2 N_Q facs true W_hi Fj (mode.etaSq j) B0 cutsA cutsB row
  | .branchCoupledDmax M_th2 row =>
    decide (0 < M_th2 ∧ 11 ≤ n ∧ n ≤ 20 ∧ 1 ≤ k ∧ k ≤ n ∧
      n - k < (subsetDmaxTableN2 n).length ∧ 0 < pPrevNat) &&
    row.checkLamHi dCell m pPrevNat &&
    checkStage2BranchCoupledDmaxEtaQ n k r j M_th2 ((subsetDmaxTableN2 n).getD (n - k) 1)
      true W_lo W_hi Fj (mode.etaSq j) B_lower row
  | .branchCoupledPdd M_th2 row =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      decide (0 < M_th2 ∧ 0 < pPrevNat) &&
      row.core.checkLamHi dCell m pPrevNat &&
      checkStage2BranchCoupledPddEtaQ n k r j M_th2 N_Q facs true W_lo W_hi Fj (mode.etaSq j) B0 B_lower row
  | .tailLeLagrangeCoupledDmax M_th2 row =>
    decide (tailLeCtx = some (row.cert.s_t, row.cert.W_cut) ∧
      0 < M_th2 ∧ 11 ≤ n ∧ n ≤ 20 ∧ 1 ≤ k ∧ k ≤ n ∧
      n - k < (subsetDmaxTableN2 n).length ∧ 0 < pPrevNat ∧
      (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ row.lamHi * (pPrevNat : ℚ)) &&
    checkStage2LagrangeTailLeCoupledDmaxEtaQ n k r j M_th2 ((subsetDmaxTableN2 n).getD (n - k) 1)
      W_lo W_hi Fj (mode.etaSq j) B_lower row
  | .tailLeLagrangeCoupledPdd M_th2 row =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      decide (tailLeCtx = some (row.cert.s_t, row.cert.W_cut) ∧
        0 < M_th2 ∧ 0 < pPrevNat ∧
        (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ row.lamHi * (pPrevNat : ℚ)) &&
      checkStage2LagrangeTailLeCoupledPddEtaQ n k r j M_th2 N_Q facs W_lo W_hi Fj (mode.etaSq j) B0 B_lower row

end FusedStage2Witness

/-! ## §5  Fast `decide +kernel` Smoke Tests -/

section SmokeTests

/-- Smoke test 1: Sharp Quadratic Branch A (`checkT3wBoostBranchASharpQ`) closes `k = 6, n = 20,
`W_hi = 38/10, Fj = 1/60` with unconditional Edmonds (`allowEdmonds = true`) where decoupled
`checkT3wBoostBranchAQ` is strictly weaker! -/
theorem smoke_branchA_sharp_k21 :
    checkT3wBoostBranchASharpQ 20 6 true (38 / 10) (38 / 10) (1 / 60) [1 / 5, 1 / 2, 1] = true := by
  decide +kernel

/-- Smoke test 2: Unconditional Edmonds `checkT3wBoostSharpQ` on `k = 20` (`n = 19, k = 5,
W_hi = 7, Fj = 1/35`) with `allowEdmonds = true`! -/
theorem smoke_t3w_boost_sharp_k20 :
    checkT3wBoostSharpQ 19 5 true 7 (1 / 35) [1 / 2, 2] [1 / 20, 1 / 5, 1] = true := by
  decide +kernel

/-- Smoke test 3: Branch B range checker `checkT3wBoostBranchBRangeQ` on `[xLo, xHi] = [1, 33/10]`
for `n = 20, k = 6, W_hi = 38/10, Fj = 215/10000` (`0.0215`, the exact `k = 21 j = 12` blocker!)
closes `[1, 3.3]` completely! -/
theorem smoke_branchB_range_k21_j12 :
    checkT3wBoostBranchBRangeQ 20 6 true (38 / 10) 1 (33 / 10) (215 / 10000) [3 / 2, 2] = true := by
  decide +kernel

end SmokeTests

end LonelyRunner.QuarticBoostN2Fusion
