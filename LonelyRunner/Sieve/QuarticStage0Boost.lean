module

public import LonelyRunner.Sieve.QuarticN2Kernel

@[expose] public section

/-! # Stage-0 / Stage-2 Rank-1 Orthogonality Leverage Boost (`QuarticStage0Boost`)

100%-sound, pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `native_decide`, zero
`sorry`) companion kernel to `QuarticN2Kernel` implementing the **Rank-1 Orthogonality Leverage
Bound (`Thm1_T3w`)**:

1. **§1 Rank-1 Orthogonality Leverage Bound (`shiftedLeverage_rank1_le_one_sub_rho`):**
   For any `(j+1)`-dimensional subspace `V` containing `v > 0`, any `λ ∈ [0, 1]` with `F = (coloopSet V)ᶜ`,
   and any rank-1 parallel class `C ⊆ F`, every `y ∈ V ⊓ v^{⊥_q}` satisfies `y|_C = a • v|_C` and
   `⟨v, y⟩_q = 0`. A 3-block Cauchy–Schwarz bound on `(C, coloopSet V, F \ C)` proves:
   `q_i * shiftedLeverage(i) ≤ q_i * ((v_i² / q_i) / W_C) * (1 - ρ_C) ≤ q_i * (1 - ρ_C)`
   for every `i ∈ C`, and summing over `C` gives the Edmonds rank-1 bound
   `∑_{i ∈ C} √(q_i * h̃_i) ≤ √(1 - ρ_C) * √(∑_{i ∈ C} q_i)`.

2. **§2 Boosted Coloop-`λ` `R++` Closure (`rpp_closure_of_coloopLambda_boost`):**
   Strengthens `QuarticFlagDispatchExt.rpp_closure_of_coloopLambda_qC` so the returned rank-1 class
   `C ⊆ (coloopSet V)ᶜ` (`2 ≤ |C| ≤ n - j`, and `|C| ≤ n - j - 1` when `|coloopSet V| < j`)
   simultaneously refutes BOTH the pointwise `(1 - ρ_C) * q_i` `LRC(|C|)` bound AND the Edmonds
   rank-1 sum `2 |C| g + 2 R √((1 - ρ_C) ∑_{i ∈ C} q_i) ≤ 1` at the actual rounding radius `R`.

3. **§3 Pure-Rational Checkers (`checkT3wBoostQ`, `checkRhoT3wBoostEtaQ`, `checkRhoT3wBoostPddRowEtaQ`):**
   Exhaustively splits on `k₀ ∈ C` (Branch A: `1 - ρ_C ≤ 1 - 1/(2 W_hi)`) vs `k₀ ∉ C` (Branch B:
   piecewise tangent quadratic bound `(a + b x)(1 - x / W_hi)` via `checkQuadLeQ`).

4. **§4 Composable `BoostedShardedRound` + Bridge to Frozen `QuarticN2Kernel.N2ShardedLadderValid`:**
   `BoostedLadderValid` ignites cleanly from `bPrior = none` down to `B_ign` and hands `some B_ign`
   directly into the frozen `QuarticN2Kernel.N2ShardedLadderValid` (`lonelyRunnerPosInt_of_boost_then_n2`).
-/

namespace LonelyRunner.QuarticStage0Boost

open scoped BigOperators Matrix RealInnerProductSpace
open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.Staged
open LonelyRunner.FlagGeometry LonelyRunner.TorusRpp LonelyRunner.FlagDispatch
open LonelyRunner.LemmaWPlus LonelyRunner.GenumCaps LonelyRunner.GenumCapsExtra
open LonelyRunner.PddWaste LonelyRunner.LinearMetricW LonelyRunner.Hkz3Pooling
open LonelyRunner.Voronoi2DPooling LonelyRunner.ColoopLambdaShift
open LonelyRunner.QuarticSharpCore LonelyRunner.QuarticFlagDispatch
open LonelyRunner.QuarticFlagDispatchExt LonelyRunner.QuarticColoopBridge
open LonelyRunner.QuarticIgnitionBridge LonelyRunner.QuarticN2Kernel

set_option exponentiation.threshold 8192
set_option maxRecDepth 200000

/-! ## §1  Rank-1 Orthogonality Leverage Bound -/

section Rank1OrthogonalityLeverage

/-- On a rank-1 subset `C` of `V` containing a positive vector `v`, every `y ∈ V` is proportional
to `v` on `C`. -/
theorem rank1_mem_proportional {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)}
    {v : Fin n → ℝ} (hvV : v ∈ V) (hv_pos : ∀ k, 0 < v k)
    {C : Finset (Fin n)} (hC_ne : C.Nonempty) (hC_rk : matroidRank V C = 1)
    {y : Fin n → ℝ} (hyV : y ∈ V) :
    ∃ a : ℝ, ∀ k ∈ C, y k = a * v k := by
  let L : Submodule ℝ (↥C → ℝ) := V.map (restrictToF C)
  have hL_dim : Module.finrank ℝ L = 1 := hC_rk
  let vC : ↥C → ℝ := restrictToF C v
  have hvC_mem : vC ∈ L := Submodule.mem_map_of_mem hvV
  have hvC_ne : vC ≠ 0 := by
    rcases hC_ne with ⟨k₀, hk₀⟩
    intro h0
    have hk := congrFun h0 ⟨k₀, hk₀⟩
    exact (hv_pos k₀).ne' hk
  let S1 : Submodule ℝ (↥C → ℝ) := Submodule.span ℝ ({vC} : Set (↥C → ℝ))
  have hS1_le : S1 ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvC_mem)
  have hS1_dim : Module.finrank ℝ S1 = 1 := finrank_span_singleton hvC_ne
  have hS1_eq : S1 = L := Submodule.eq_of_le_of_finrank_eq hS1_le (by omega)
  have hyC_mem : restrictToF C y ∈ S1 := hS1_eq ▸ Submodule.mem_map_of_mem hyV
  rw [Submodule.mem_span_singleton] at hyC_mem
  rcases hyC_mem with ⟨a, ha⟩
  refine ⟨a, fun k hk => ?_⟩
  have hk' := congrFun ha ⟨k, hk⟩
  simpa [vC, restrictToF, smul_eq_mul] using hk'.symm

private theorem sq_sum_weighted_le_subsetWeight_mul {n : ℕ}
    {q : Fin n → ℝ} (hq : ∀ k, 0 < q k) (v y : Fin n → ℝ) (A : Finset (Fin n)) :
    (∑ s ∈ A, v s * y s / q s) ^ 2 ≤
      subsetWeight q v A * ∑ s ∈ A, y s ^ 2 / q s := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A
    (fun s => v s / Real.sqrt (q s)) (fun s => y s / Real.sqrt (q s))
  have h1 : ∑ s ∈ A, (v s / Real.sqrt (q s)) * (y s / Real.sqrt (q s)) =
      ∑ s ∈ A, v s * y s / q s :=
    Finset.sum_congr rfl fun s _ => by
      have hsq : Real.sqrt (q s) * Real.sqrt (q s) = q s := Real.mul_self_sqrt (hq s).le
      rw [div_mul_div_comm, hsq]
  have h2 : ∑ s ∈ A, (v s / Real.sqrt (q s)) ^ 2 = subsetWeight q v A := by
    unfold subsetWeight coordWeight
    exact Finset.sum_congr rfl fun s _ => by rw [div_pow, Real.sq_sqrt (hq s).le]
  have h3 : ∑ s ∈ A, (y s / Real.sqrt (q s)) ^ 2 = ∑ s ∈ A, y s ^ 2 / q s :=
    Finset.sum_congr rfl fun s _ => by rw [div_pow, Real.sq_sqrt (hq s).le]
  rw [h1, h2, h3] at hcs
  exact hcs

private theorem three_block_orth_sq_le {WC WS WD a b c γ : ℝ}
    (hWC : 0 < WC) (hWS : 0 < WS) (hWD : 0 < WD)
    (horth : WC * a + WS * b + WD * c = 0) :
    (a + γ * b) ^ 2 ≤
      (1 / WC + γ ^ 2 / WS - (1 + γ) ^ 2 / (WC + WS + WD)) *
        (WC * a ^ 2 + WS * b ^ 2 + WD * c ^ 2) := by
  set W : ℝ := WC + WS + WD
  have hW : 0 < W := by linarith
  let p1 : ℝ := (1 / WC - (1 + γ) / W) * Real.sqrt WC
  let p2 : ℝ := (γ / WS - (1 + γ) / W) * Real.sqrt WS
  let p3 : ℝ := -((1 + γ) / W) * Real.sqrt WD
  let u1 : ℝ := Real.sqrt WC * a
  let u2 : ℝ := Real.sqrt WS * b
  let u3 : ℝ := Real.sqrt WD * c
  have hcs3 : (p1 * u1 + p2 * u2 + p3 * u3) ^ 2 ≤
      (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) := by
    nlinarith [sq_nonneg (p1 * u2 - p2 * u1), sq_nonneg (p1 * u3 - p3 * u1),
      sq_nonneg (p2 * u3 - p3 * u2)]
  have hdot : p1 * u1 + p2 * u2 + p3 * u3 = a + γ * b := by
    have h1 : p1 * u1 = (1 - (1 + γ) / W * WC) * a := by
      dsimp only [p1, u1]
      calc (1 / WC - (1 + γ) / W) * Real.sqrt WC * (Real.sqrt WC * a)
          = (1 / WC - (1 + γ) / W) * (Real.sqrt WC * Real.sqrt WC) * a := by ring
        _ = (1 / WC - (1 + γ) / W) * WC * a := by rw [Real.mul_self_sqrt hWC.le]
        _ = (1 - (1 + γ) / W * WC) * a := by field_simp [hWC.ne']
    have h2 : p2 * u2 = (γ - (1 + γ) / W * WS) * b := by
      dsimp only [p2, u2]
      calc (γ / WS - (1 + γ) / W) * Real.sqrt WS * (Real.sqrt WS * b)
          = (γ / WS - (1 + γ) / W) * (Real.sqrt WS * Real.sqrt WS) * b := by ring
        _ = (γ / WS - (1 + γ) / W) * WS * b := by rw [Real.mul_self_sqrt hWS.le]
        _ = (γ - (1 + γ) / W * WS) * b := by field_simp [hWS.ne']
    have h3 : p3 * u3 = -((1 + γ) / W * WD) * c := by
      dsimp only [p3, u3]
      calc -((1 + γ) / W) * Real.sqrt WD * (Real.sqrt WD * c)
          = -((1 + γ) / W) * (Real.sqrt WD * Real.sqrt WD) * c := by ring
        _ = -((1 + γ) / W) * WD * c := by rw [Real.mul_self_sqrt hWD.le]
        _ = -((1 + γ) / W * WD) * c := by ring
    rw [h1, h2, h3]
    have hsub : (1 - (1 + γ) / W * WC) * a + (γ - (1 + γ) / W * WS) * b +
        -((1 + γ) / W * WD) * c =
        a + γ * b - ((1 + γ) / W) * (WC * a + WS * b + WD * c) := by ring
    rw [hsub, horth, mul_zero, sub_zero]
  have hp_sq : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1 / WC + γ ^ 2 / WS - (1 + γ) ^ 2 / W := by
    dsimp only [p1, p2, p3]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hWC.le, Real.sq_sqrt hWS.le, Real.sq_sqrt hWD.le]
    have hWdef : WC + WS + WD = W := rfl
    field_simp [hWC.ne', hWS.ne', hW.ne']
    nlinarith [hWdef]
  have hu_sq : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = WC * a ^ 2 + WS * b ^ 2 + WD * c ^ 2 := by
    dsimp only [u1, u2, u3]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hWC.le, Real.sq_sqrt hWS.le, Real.sq_sqrt hWD.le]
  rw [hdot, hp_sq, hu_sq] at hcs3
  exact hcs3

/-- **Core Rank-1 Orthogonality Shift Bound:**
For every `y ∈ V ⊓ wOrthogonal q v` and `i ∈ C` (rank-1 `C ⊆ (coloopSet V)ᶜ`) and `lam ∈ [0, 1]`,
`(coloopShiftMap q v (coloopSet V)ᶜ lam y i)^2 ≤
  q i * ((v i ^ 2 / q i) / W_C) * (1 - W_C / W) * wNormSq q y`. -/
private theorem coloopShiftMap_sq_le_rank1 {n : ℕ}
    {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    {V : Submodule ℝ (Fin n → ℝ)} {v : Fin n → ℝ} (hvV : v ∈ V) (hv_pos : ∀ k, 0 < v k)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {C : Finset (Fin n)} (hC_disj : Disjoint (coloopSet V) C) (hC_rk : matroidRank V C = 1)
    {y : Fin n → ℝ} (hy : y ∈ V ⊓ wOrthogonal q v)
    {i : Fin n} (hiC : i ∈ C) :
    (coloopShiftMap q v (coloopSet V)ᶜ lam y i) ^ 2 ≤
      q i * ((v i ^ 2 / q i) / subsetWeight q v C) *
        (1 - subsetWeight q v C / subsetWeight q v Finset.univ) * wNormSq q y := by
  set S : Finset (Fin n) := coloopSet V
  set F : Finset (Fin n) := Sᶜ
  set D : Finset (Fin n) := F \ C
  set WC : ℝ := subsetWeight q v C
  set WS : ℝ := subsetWeight q v S
  set WD : ℝ := subsetWeight q v D
  set WF : ℝ := subsetWeight q v F
  set W : ℝ := subsetWeight q v Finset.univ
  have hC_sub_F : C ⊆ F := Finset.subset_compl_iff_disjoint_left.mpr hC_disj
  have hC_ne : C.Nonempty := ⟨i, hiC⟩
  have hWC : 0 < WC := subsetWeight_pos hq hv_pos hC_ne
  have hW : 0 < W := subsetWeight_pos hq hv_pos ⟨i, Finset.mem_univ i⟩
  have hWF : 0 < WF := subsetWeight_pos hq hv_pos ⟨i, hC_sub_F hiC⟩
  have hdisj_CD : Disjoint C D := disjoint_sdiff_self_right
  have hunion_CD : C ∪ D = F := Finset.union_sdiff_of_subset hC_sub_F
  have hdisj_SF : Disjoint S F := disjoint_compl_right
  have hunion_SF : S ∪ F = Finset.univ := Finset.union_compl S
  have hWF_eq : WF = WC + WD := by
    unfold WF WC WD subsetWeight
    rw [← hunion_CD, Finset.sum_union hdisj_CD]
  have hW_eq : W = WS + WF := by
    unfold W WS WF subsetWeight
    rw [← hunion_SF, Finset.sum_union hdisj_SF]
  have hW_eq3 : W = WC + WS + WD := by linarith
  have hWS_nn : 0 ≤ WS := Finset.sum_nonneg fun s _ => div_nonneg (sq_nonneg _) (hq s).le
  have hWD_nn : 0 ≤ WD := Finset.sum_nonneg fun s _ => div_nonneg (sq_nonneg _) (hq s).le
  -- Extract `a` with `y|_C = a • v|_C`
  obtain ⟨a, ha⟩ := rank1_mem_proportional hvV hv_pos hC_ne hC_rk hy.1
  -- Orthogonality `wInner q v y = 0`
  have horth_all : ∑ s : Fin n, v s * y s / q s = 0 := by
    have h0 : wInner q v y = 0 := hy.2
    unfold wInner at h0
    simpa [mul_div_assoc] using h0
  have hsum_C : ∑ s ∈ C, v s * y s / q s = a * WC := by
    unfold WC subsetWeight coordWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [ha s hs]; ring
  have hnorm_split : wNormSq q y =
      a ^ 2 * WC + (∑ s ∈ S, y s ^ 2 / q s) + (∑ s ∈ D, y s ^ 2 / q s) := by
    have hnorm_eq : wNormSq q y = ∑ s : Fin n, y s ^ 2 / q s := by
      unfold wNormSq wInner
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hnorm_eq, ← hunion_SF, Finset.sum_union hdisj_SF, ← hunion_CD, Finset.sum_union hdisj_CD]
    have hC_n : ∑ s ∈ C, y s ^ 2 / q s = a ^ 2 * WC := by
      unfold WC subsetWeight coordWeight
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [ha s hs]; ring
    rw [hC_n]; ring
  have horth_split : a * WC + (∑ s ∈ S, v s * y s / q s) + (∑ s ∈ D, v s * y s / q s) = 0 := by
    rw [← hunion_SF, Finset.sum_union hdisj_SF, ← hunion_CD, Finset.sum_union hdisj_CD, hsum_C] at horth_all
    linarith
  have htau : coloopShiftTime q v F lam y = -(lam * (∑ s ∈ S, v s * y s / q s) / WF) := by
    unfold coloopShiftTime wInner restrictVec
    have hsum_F : ∑ k : Fin n, (y k * if k ∈ F then v k else 0) / q k =
        ∑ s ∈ F, v s * y s / q s := by
      calc ∑ k : Fin n, (y k * if k ∈ F then v k else 0) / q k
          = ∑ k : Fin n, if k ∈ F then v k * y k / q k else 0 :=
            Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ F <;> simp [hk, mul_comm]
        _ = ∑ s ∈ F, v s * y s / q s := by simp [Finset.sum_ite_mem]
    have hF_neg : ∑ s ∈ F, v s * y s / q s = -(∑ s ∈ S, v s * y s / q s) := by
      rw [← hunion_SF, Finset.sum_union hdisj_SF] at horth_all
      linarith
    rw [hsum_F, hF_neg]
    change lam * -(∑ s ∈ S, v s * y s / q s) / WF = _
    ring
  have hval_i : coloopShiftMap q v F lam y i = (a - coloopShiftTime q v F lam y) * v i := by
    rw [coloopShiftMap_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [ha i hiC]; ring
  -- Reduce to `(a - τ)^2 ≤ (1 / WC - 1 / W) * wNormSq q y`
  suffices hmain : (a - coloopShiftTime q v F lam y) ^ 2 ≤ (1 / WC - 1 / W) * wNormSq q y by
    rw [hval_i, mul_pow]
    have hcoef : q i * ((v i ^ 2 / q i) / WC) * (1 - WC / W) = v i ^ 2 * (1 / WC - 1 / W) := by
      field_simp [(hq i).ne', hWC.ne', hW.ne']
    rw [hcoef, mul_comm (v i ^ 2) (1 / WC - 1 / W), mul_assoc]
    have hmul := mul_le_mul_of_nonneg_right hmain (sq_nonneg (v i))
    linarith
  have hS_cs := sq_sum_weighted_le_subsetWeight_mul hq v y S
  have hD_cs := sq_sum_weighted_le_subsetWeight_mul hq v y D
  by_cases hS_emp : S = ∅
  · have hWS0 : WS = 0 := by unfold WS subsetWeight; rw [hS_emp, Finset.sum_empty]
    have hsumS0 : ∑ s ∈ S, v s * y s / q s = 0 := by rw [hS_emp, Finset.sum_empty]
    have htau0 : coloopShiftTime q v F lam y = 0 := by rw [htau, hsumS0]; ring
    rw [htau0, sub_zero]
    by_cases hD_emp : D = ∅
    · have hWD0 : WD = 0 := by unfold WD subsetWeight; rw [hD_emp, Finset.sum_empty]
      have hsumD0 : ∑ s ∈ D, v s * y s / q s = 0 := by rw [hD_emp, Finset.sum_empty]
      have ha0 : a = 0 := by
        have : a * WC = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hWC.ne'
      rw [ha0, zero_pow two_ne_zero]
      have hW_eq_WC : W = WC := by linarith
      rw [hW_eq_WC, sub_self, zero_mul]
    · have hWD_pos : 0 < WD := subsetWeight_pos hq hv_pos (Finset.ne_empty_iff_nonempty.mp hD_emp)
      have hsumD : ∑ s ∈ D, v s * y s / q s = -(a * WC) := by linarith
      have hS_y0 : ∑ s ∈ S, y s ^ 2 / q s = 0 := by rw [hS_emp, Finset.sum_empty]
      have hnorm_ge : a ^ 2 * WC + a ^ 2 * WC ^ 2 / WD ≤ wNormSq q y := by
        rw [hnorm_split, hS_y0, add_zero]
        have h1 : (a * WC) ^ 2 / WD ≤ ∑ s ∈ D, y s ^ 2 / q s := by
          rw [div_le_iff₀ hWD_pos]
          have h2 : (-(a * WC)) ^ 2 = (a * WC) ^ 2 := by ring
          rw [hsumD, h2] at hD_cs; linarith
        nlinarith [show (a * WC) ^ 2 / WD = a ^ 2 * WC ^ 2 / WD by ring]
      have hW_cd : W = WC + WD := by linarith
      have hfac : a ^ 2 * WC + a ^ 2 * WC ^ 2 / WD = a ^ 2 * (WC * W / WD) := by
        rw [hW_cd]; field_simp [hWD_pos.ne']; ring
      rw [hfac] at hnorm_ge
      have h1m : 1 / WC - 1 / W = WD / (WC * W) := by
        rw [hW_cd]; field_simp [hWC.ne', hW.ne', (show WC + WD ≠ 0 by linarith)]; ring
      rw [h1m]
      have hmul := mul_le_mul_of_nonneg_left hnorm_ge (div_nonneg hWD_pos.le (mul_pos hWC hW).le)
      have hcancel : WD / (WC * W) * (a ^ 2 * (WC * W / WD)) = a ^ 2 := by
        field_simp [hWC.ne', hW.ne', hWD_pos.ne']
      linarith
  · have hWS_pos : 0 < WS := subsetWeight_pos hq hv_pos (Finset.ne_empty_iff_nonempty.mp hS_emp)
    by_cases hD_emp : D = ∅
    · have hWD0 : WD = 0 := by unfold WD subsetWeight; rw [hD_emp, Finset.sum_empty]
      have hsumD0 : ∑ s ∈ D, v s * y s / q s = 0 := by rw [hD_emp, Finset.sum_empty]
      have hsumS : ∑ s ∈ S, v s * y s / q s = -(a * WC) := by linarith
      have hWF_WC : WF = WC := by linarith
      have htau_eq : coloopShiftTime q v F lam y = lam * a := by
        rw [htau, hsumS, hWF_WC]; field_simp [hWC.ne']
      rw [htau_eq]
      have h1m_sq : (a - lam * a) ^ 2 ≤ a ^ 2 := by
        have hrew : (a - lam * a) ^ 2 = (1 - lam) ^ 2 * a ^ 2 := by ring
        rw [hrew]
        have h1l : (1 - lam) ^ 2 ≤ 1 := by nlinarith
        exact mul_le_of_le_one_left (sq_nonneg a) h1l
      have hD_y0 : ∑ s ∈ D, y s ^ 2 / q s = 0 := by rw [hD_emp, Finset.sum_empty]
      have hnorm_ge : a ^ 2 * WC + a ^ 2 * WC ^ 2 / WS ≤ wNormSq q y := by
        rw [hnorm_split, hD_y0, add_zero]
        have h1 : (a * WC) ^ 2 / WS ≤ ∑ s ∈ S, y s ^ 2 / q s := by
          rw [div_le_iff₀ hWS_pos]
          have h2 : (-(a * WC)) ^ 2 = (a * WC) ^ 2 := by ring
          rw [hsumS, h2] at hS_cs; linarith
        nlinarith [show (a * WC) ^ 2 / WS = a ^ 2 * WC ^ 2 / WS by ring]
      have hW_cs : W = WC + WS := by linarith
      have hfac : a ^ 2 * WC + a ^ 2 * WC ^ 2 / WS = a ^ 2 * (WC * W / WS) := by
        rw [hW_cs]; field_simp [hWS_pos.ne']; ring
      rw [hfac] at hnorm_ge
      have h1m : 1 / WC - 1 / W = WS / (WC * W) := by
        rw [hW_cs]; field_simp [hWC.ne', hW.ne', (show WC + WS ≠ 0 by linarith)]; ring
      rw [h1m]
      have hmul := mul_le_mul_of_nonneg_left hnorm_ge (div_nonneg hWS_pos.le (mul_pos hWC hW).le)
      have hcancel : WS / (WC * W) * (a ^ 2 * (WC * W / WS)) = a ^ 2 := by
        field_simp [hWC.ne', hW.ne', hWS_pos.ne']
      linarith
    · have hWD_pos : 0 < WD := subsetWeight_pos hq hv_pos (Finset.ne_empty_iff_nonempty.mp hD_emp)
      set b : ℝ := (∑ s ∈ S, v s * y s / q s) / WS
      set c : ℝ := (∑ s ∈ D, v s * y s / q s) / WD
      set γ : ℝ := lam * WS / WF
      have hWS_b : WS * b = ∑ s ∈ S, v s * y s / q s := mul_div_cancel₀ _ hWS_pos.ne'
      have hWD_c : WD * c = ∑ s ∈ D, v s * y s / q s := mul_div_cancel₀ _ hWD_pos.ne'
      have horth3 : WC * a + WS * b + WD * c = 0 := by rw [hWS_b, hWD_c]; linarith
      have hshift_eq : a - coloopShiftTime q v F lam y = a + γ * b := by
        rw [htau, ← hWS_b]; dsimp only [γ]; field_simp [hWF.ne']; ring
      have hnorm3 : WC * a ^ 2 + WS * b ^ 2 + WD * c ^ 2 ≤ wNormSq q y := by
        rw [hnorm_split]
        have hb2 : WS * b ^ 2 ≤ ∑ s ∈ S, y s ^ 2 / q s := by
          have : WS * b ^ 2 = (∑ s ∈ S, v s * y s / q s) ^ 2 / WS := by
            dsimp only [b]; field_simp [hWS_pos.ne']
          rw [this, div_le_iff₀ hWS_pos]; linarith
        have hc2 : WD * c ^ 2 ≤ ∑ s ∈ D, y s ^ 2 / q s := by
          have : WD * c ^ 2 = (∑ s ∈ D, v s * y s / q s) ^ 2 / WD := by
            dsimp only [c]; field_simp [hWD_pos.ne']
          rw [this, div_le_iff₀ hWD_pos]; linarith
        linarith
      have h3 := three_block_orth_sq_le (γ := γ) hWC hWS_pos hWD_pos horth3
      have hK_le : 1 / WC + γ ^ 2 / WS - (1 + γ) ^ 2 / (WC + WS + WD) ≤ 1 / WC - 1 / W := by
        rw [← hW_eq3]
        have hdiff : (1 / WC + γ ^ 2 / WS - (1 + γ) ^ 2 / W) - (1 / WC - 1 / W) =
            γ * (γ * WF - 2 * WS) / (W * WS) := by
          have hW_ws : W = WS + WF := hW_eq
          rw [hW_ws]
          have hWSF : WS + WF ≠ 0 := by linarith
          field_simp [hWC.ne', hWS_pos.ne', hWSF]
          ring
        have hγ_nn : 0 ≤ γ := div_nonneg (mul_nonneg hlam0 hWS_pos.le) hWF.le
        have hγWF : γ * WF = lam * WS := div_mul_cancel₀ _ hWF.ne'
        have hnum_le : γ * (γ * WF - 2 * WS) ≤ 0 := by
          rw [hγWF]
          have h2le : lam * WS ≤ 2 * WS := by
            have : lam ≤ 2 := by linarith
            exact mul_le_mul_of_nonneg_right this hWS_pos.le
          exact mul_nonpos_of_nonneg_of_nonpos hγ_nn (sub_nonpos.mpr h2le)
        have hdiv_le : γ * (γ * WF - 2 * WS) / (W * WS) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hnum_le (mul_pos hW hWS_pos).le
        linarith
      have hquad_nn : 0 ≤ WC * a ^ 2 + WS * b ^ 2 + WD * c ^ 2 := by positivity
      have h1m_nn : 0 ≤ 1 / WC - 1 / W :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hWC (by linarith))
      rw [hshift_eq]
      exact h3.trans ((mul_le_mul_of_nonneg_right hK_le hquad_nn).trans
        (mul_le_mul_of_nonneg_left hnorm3 h1m_nn))

/-- **Rank-1 Orthogonality Leverage Theorem (`shiftedLeverage_rank1_le_one_sub_rho`):**
For any `λ ∈ [0, 1]` and rank-1 class `C ⊆ (coloopSet V)ᶜ`, every `i ∈ C` satisfies
`q i * shiftedLeverage(i) ≤ q i * ((v i ^ 2 / q i) / W_C) * (1 - W_C / W)`. -/
theorem shiftedLeverage_rank1_le_one_sub_rho {n : ℕ}
    {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    {V : Submodule ℝ (Fin n → ℝ)} {v : Fin n → ℝ} (hvV : v ∈ V) (hv_pos : ∀ k, 0 < v k)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {C : Finset (Fin n)} (hC_disj : Disjoint (coloopSet V) C) (hC_rk : matroidRank V C = 1)
    {i : Fin n} (hiC : i ∈ C) :
    q i * shiftedLeverage q hq V v (coloopSet V)ᶜ lam i ≤
      q i * ((v i ^ 2 / q i) / subsetWeight q v C) *
        (1 - subsetWeight q v C / subsetWeight q v Finset.univ) := by
  set L := V ⊓ wOrthogonal q v
  set K := weightedSubspace q hq L
  set e := shiftedDualVec q hq v (coloopSet V)ᶜ lam i
  set p := K.starProjection e
  have hp_mem : p ∈ K := Submodule.starProjection_apply_mem K e
  rcases hp_mem with ⟨y, hyL, hy_eq⟩
  have hy_eq' : weightEquiv q hq y = p := hy_eq
  have hnorm_y : wNormSq q y = ‖p‖ ^ 2 := by
    rw [wNormSq_eq_norm_sq q hq y, hy_eq']
  have hinner_pe : inner ℝ p e = ‖p‖ ^ 2 := by
    have hperp : inner ℝ p (e - p) = 0 :=
      (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal e) p
        (Submodule.starProjection_apply_mem K e)
    rw [inner_sub_right] at hperp
    have hpp : inner ℝ p p = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
    linarith
  have hshift_eq : coloopShiftMap q v (coloopSet V)ᶜ lam y i = Real.sqrt (q i) * ‖p‖ ^ 2 := by
    have hinner : inner ℝ (weightEquiv q hq y) e =
        coloopShiftMap q v (coloopSet V)ᶜ lam y i / Real.sqrt (q i) := by
      unfold e shiftedDualVec
      rw [inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
        ← wInner_eq_inner q hq]
      simp only [weightEquiv_apply, one_mul, coloopShiftMap_apply, coloopShiftTime,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial]
      ring
    rw [hy_eq', hinner_pe] at hinner
    have hsq_pos : 0 < Real.sqrt (q i) := Real.sqrt_pos.mpr (hq i)
    field_simp [hsq_pos.ne'] at hinner
    linarith
  have hbound := coloopShiftMap_sq_le_rank1 hq hvV hv_pos hlam0 hlam1 hC_disj hC_rk hyL hiC
  rw [hshift_eq, mul_pow, Real.sq_sqrt (hq i).le, hnorm_y] at hbound
  change q i * ‖p‖ ^ 2 ≤ _
  by_cases hp0 : ‖p‖ ^ 2 = 0
  · rw [hp0, mul_zero]
    have hC_ne : C.Nonempty := ⟨i, hiC⟩
    have hWC : 0 < subsetWeight q v C := subsetWeight_pos hq hv_pos hC_ne
    have hW : 0 < subsetWeight q v Finset.univ := subsetWeight_pos hq hv_pos ⟨i, Finset.mem_univ i⟩
    have hWC_le : subsetWeight q v C ≤ subsetWeight q v Finset.univ :=
      Finset.sum_le_univ_sum_of_nonneg fun s => div_nonneg (sq_nonneg _) (hq s).le
    have h1m : 0 ≤ 1 - subsetWeight q v C / subsetWeight q v Finset.univ := by
      rw [sub_nonneg, div_le_one hW]; exact hWC_le
    exact mul_nonneg (mul_nonneg (hq i).le (div_nonneg (div_nonneg (sq_nonneg _) (hq i).le) hWC.le)) h1m
  · have hp_pos : 0 < ‖p‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hp0)
    have hrew : q i * (‖p‖ ^ 2) ^ 2 = (q i * ‖p‖ ^ 2) * ‖p‖ ^ 2 := by ring
    rw [hrew] at hbound
    exact le_of_mul_le_mul_right hbound hp_pos

/-- Pointwise corollary: `q i * shiftedLeverage(i) ≤ q i * (1 - ρ_C)`. -/
theorem mul_shiftedLeverage_rank1_le {n : ℕ}
    {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    {V : Submodule ℝ (Fin n → ℝ)} {v : Fin n → ℝ} (hvV : v ∈ V) (hv_pos : ∀ k, 0 < v k)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {C : Finset (Fin n)} (hC_disj : Disjoint (coloopSet V) C) (hC_rk : matroidRank V C = 1)
    {i : Fin n} (hiC : i ∈ C) :
    q i * shiftedLeverage q hq V v (coloopSet V)ᶜ lam i ≤
      q i * (1 - subsetWeight q v C / subsetWeight q v Finset.univ) := by
  have h1 := shiftedLeverage_rank1_le_one_sub_rho hq hvV hv_pos hlam0 hlam1 hC_disj hC_rk hiC
  have hWC : 0 < subsetWeight q v C := subsetWeight_pos hq hv_pos ⟨i, hiC⟩
  have hW : 0 < subsetWeight q v Finset.univ := subsetWeight_pos hq hv_pos ⟨i, Finset.mem_univ i⟩
  have hwi_le : v i ^ 2 / q i ≤ subsetWeight q v C :=
    Finset.single_le_sum (fun s _ => div_nonneg (sq_nonneg _) (hq s).le) hiC
  have hfrac_le : (v i ^ 2 / q i) / subsetWeight q v C ≤ 1 := (div_le_one hWC).mpr hwi_le
  have h1m : 0 ≤ 1 - subsetWeight q v C / subsetWeight q v Finset.univ := by
    rw [sub_nonneg, div_le_one hW]
    exact Finset.sum_le_univ_sum_of_nonneg fun s => div_nonneg (sq_nonneg _) (hq s).le
  have h2 : q i * ((v i ^ 2 / q i) / subsetWeight q v C) ≤ q i := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hfrac_le (hq i).le
  exact h1.trans (mul_le_mul_of_nonneg_right h2 h1m)

/-- Edmonds rank-1 sum corollary:
`∑_{i ∈ C} √(q i * shiftedLeverage(i)) ≤ √(1 - ρ_C) * √(∑_{i ∈ C} q i)`. -/
theorem sum_sqrt_mul_shiftedLeverage_rank1_le {n : ℕ}
    {q : Fin n → ℝ} (hq : ∀ k, 0 < q k)
    {V : Submodule ℝ (Fin n → ℝ)} {v : Fin n → ℝ} (hvV : v ∈ V) (hv_pos : ∀ k, 0 < v k)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {C : Finset (Fin n)} (hC_disj : Disjoint (coloopSet V) C) (hC_rk : matroidRank V C = 1) :
    ∑ i ∈ C, Real.sqrt (q i * shiftedLeverage q hq V v (coloopSet V)ᶜ lam i) ≤
      Real.sqrt ((1 - subsetWeight q v C / subsetWeight q v Finset.univ) * ∑ i ∈ C, q i) := by
  by_cases hC_emp : C = ∅
  · rw [hC_emp, Finset.sum_empty, Finset.sum_empty, mul_zero, Real.sqrt_zero]
  have hC_ne : C.Nonempty := Finset.ne_empty_iff_nonempty.mp hC_emp
  have hWC : 0 < subsetWeight q v C := subsetWeight_pos hq hv_pos hC_ne
  have hW : 0 < subsetWeight q v Finset.univ :=
    subsetWeight_pos hq hv_pos ⟨hC_ne.choose, Finset.mem_univ _⟩
  set oneM : ℝ := 1 - subsetWeight q v C / subsetWeight q v Finset.univ
  have honeM : 0 ≤ oneM := by
    rw [sub_nonneg, div_le_one hW]
    exact Finset.sum_le_univ_sum_of_nonneg fun s => div_nonneg (sq_nonneg _) (hq s).le
  have hsum_le : ∑ i ∈ C, Real.sqrt (q i * shiftedLeverage q hq V v (coloopSet V)ᶜ lam i) ≤
      Real.sqrt oneM * ∑ i ∈ C, Real.sqrt (q i) * Real.sqrt ((v i ^ 2 / q i) / subsetWeight q v C) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := shiftedLeverage_rank1_le_one_sub_rho hq hvV hv_pos hlam0 hlam1 hC_disj hC_rk hi
    have hq_nn : 0 ≤ q i := (hq i).le
    have hwf_nn : 0 ≤ (v i ^ 2 / q i) / subsetWeight q v C :=
      div_nonneg (div_nonneg (sq_nonneg _) hq_nn) hWC.le
    calc Real.sqrt (q i * shiftedLeverage q hq V v (coloopSet V)ᶜ lam i)
        ≤ Real.sqrt (q i * ((v i ^ 2 / q i) / subsetWeight q v C) * oneM) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (q i * ((v i ^ 2 / q i) / subsetWeight q v C)) * Real.sqrt oneM :=
          Real.sqrt_mul (mul_nonneg hq_nn hwf_nn) _
      _ = Real.sqrt oneM * (Real.sqrt (q i) * Real.sqrt ((v i ^ 2 / q i) / subsetWeight q v C)) := by
          rw [Real.sqrt_mul hq_nn]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq C
    (fun i => Real.sqrt (q i)) (fun i => Real.sqrt ((v i ^ 2 / q i) / subsetWeight q v C))
  have hsq1 : ∑ i ∈ C, Real.sqrt (q i) ^ 2 = ∑ i ∈ C, q i :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hq i).le
  have hsq2 : ∑ i ∈ C, Real.sqrt ((v i ^ 2 / q i) / subsetWeight q v C) ^ 2 = 1 := by
    have hrew : ∑ i ∈ C, Real.sqrt ((v i ^ 2 / q i) / subsetWeight q v C) ^ 2 =
        ∑ i ∈ C, (v i ^ 2 / q i) / subsetWeight q v C :=
      Finset.sum_congr rfl fun i _ =>
        Real.sq_sqrt (div_nonneg (div_nonneg (sq_nonneg _) (hq i).le) hWC.le)
    rw [hrew, ← Finset.sum_div]
    exact div_self hWC.ne'
  rw [hsq1, hsq2, mul_one] at hcs
  have hsum_nn : 0 ≤ ∑ i ∈ C, Real.sqrt (q i) * Real.sqrt ((v i ^ 2 / q i) / subsetWeight q v C) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcs_sqrt : ∑ i ∈ C, Real.sqrt (q i) * Real.sqrt ((v i ^ 2 / q i) / subsetWeight q v C) ≤
      Real.sqrt (∑ i ∈ C, q i) := by
    rw [← Real.sqrt_sq hsum_nn]
    exact Real.sqrt_le_sqrt hcs
  calc ∑ i ∈ C, Real.sqrt (q i * shiftedLeverage q hq V v (coloopSet V)ᶜ lam i)
      ≤ Real.sqrt oneM * ∑ i ∈ C, Real.sqrt (q i) * Real.sqrt ((v i ^ 2 / q i) / subsetWeight q v C) := hsum_le
    _ ≤ Real.sqrt oneM * Real.sqrt (∑ i ∈ C, q i) :=
        mul_le_mul_of_nonneg_left hcs_sqrt (Real.sqrt_nonneg _)
    _ = Real.sqrt (oneM * ∑ i ∈ C, q i) := (Real.sqrt_mul honeM _).symm

end Rank1OrthogonalityLeverage

/-! ## §2  Boosted Coloop-`λ` `R++` Closure -/

section BoostedRppClosure

set_option maxHeartbeats 800000 in
/-- **Boosted Universal Coloop `λ`-Shift `R++` Closure (`rpp_closure_of_coloopLambda_boost`):**
Same hypotheses as `rpp_closure_of_coloopLambda_qC`, but returns a rank-1 parallel class
`C ⊆ (coloopSet V)ᶜ` that simultaneously refutes:
1. Pointwise `(1 - ρ_C) * q_i` `LRC(|C|)` bound at radius `R`, AND
2. Edmonds rank-1 sum bound `2 |C| g + 2 R √((1 - ρ_C) ∑_{i ∈ C} q_i) ≤ 1` at radius `R`
   (when `(coloopSet V).card < j`; note when `(coloopSet V).card = j`, `C = (coloopSet V)ᶜ` has
   `|C| = n - j` and `lam = 0`, where the pointwise bound holds unconditionally!). -/
theorem rpp_closure_of_coloopLambda_boost {n j : ℕ}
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
      ((coloopSet V).card < j →
        ∀ qSumEff : ℝ,
          (1 - subsetWeight q (fun k => (v k : ℝ)) C /
              subsetWeight q (fun k => (v k : ℝ)) Finset.univ) * (∑ i ∈ C, q i) ≤ qSumEff →
          ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1)) := by
  classical
  set S : Finset (Fin n) := coloopSet V
  set vR : Fin n → ℝ := fun k => (v k : ℝ)
  set g : ℝ := 1 / ((n : ℝ) + 1)
  have hg_nn : 0 ≤ g := by positivity
  have hS_col : ∀ i ∈ S, Pi.single i (1 : ℝ) ∈ V := fun i hi => mem_coloopSet.mp hi
  have hvR_pos : ∀ k, 0 < vR k := fun k => Nat.cast_pos.mpr (hv.1 k)
  -- Helper: given any `lam ∈ [0, 1]` and rank-1 `C ⊆ Sᶜ` (`2 ≤ |C| < n`) with torus margins on
  -- `contractSubspace V C` (at radius `R`) and coloop budget at `R`, refutes `√qEff * R ≤ gap`.
  have hclose_C : ∀ (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
      (C : Finset (Fin n)) (hC_disj : Disjoint S C) (hC_card2 : 2 ≤ C.card) (hC_lt : C.card < n)
      (hC_rk : matroidRank V C = 1)
      (htorus : HasTorusMargins (contractSubspace V C)
        (fun i => if i ∈ C then 0 else shiftedFlagMargin q hq V vR S lam g R i))
      (hS_bud_R : ∀ i ∈ S, R * Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ lam i) ≤ 1 / 2 - g)
      (qEff : ℝ)
      (hqEff : ∀ i ∈ C, q i * (1 - subsetWeight q vR C / subsetWeight q vR Finset.univ) ≤ qEff)
      (hle : Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - g), False := by
    intro lam hlam0 hlam1 C hC_disj hC_card2 hC_lt hC_rk htorus hS_bud_R qEff hqEff hle
    have hv_inj := injective_of_counterexample_of_prev hprev hv
    let eC : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
    let w : Fin C.card → ℕ := fun a => v (eC a).1
    obtain ⟨t₀, _, ht₀⟩ := hprev C.card hC_lt w
      (fun a b hab => eC.injective (Subtype.ext (hv_inj hab))) (fun a => hv.1 (eC a).1)
    let x₀ : Fin n → ℝ := t₀ • vR
    rcases htorus x₀ with ⟨ϕ, hϕC, z_sh, hϕ_dist⟩
    let θ : Fin n → ℝ := x₀ + ϕ
    have hθV : θ ∈ V := V.add_mem (V.smul_mem t₀ hvV) hϕC.1
    rcases hround θ hθV with ⟨z_sum, hyV, hnorm⟩
    refine theorem_G_T1_coloopLambda_at_point hv q hq V hvV S lam hR0 le_rfl θ
      (fun k hkS => ?_) (fun i hiS => ?_) hS_bud_R z_sum hyV hnorm
    · by_cases hkC : k ∈ C
      · have hdist_eq : dist1 (θ k) = dist1 (t₀ * (v k : ℝ)) := by
          simp [θ, x₀, vR, hϕC.2 k hkC]
        rw [hdist_eq]
        have ht₀_k : 1 / ((C.card : ℝ) + 1) ≤ dist1 (t₀ * (v k : ℝ)) := by
          have h1 := ht₀ (eC.symm ⟨k, hkC⟩)
          rw [dist1_eq_distToInt, mul_comm]
          simpa [w, eC.apply_symm_apply] using h1
        have hqh := mul_shiftedLeverage_rank1_le hq hvV hvR_pos hlam0 hlam1 hC_disj hC_rk hkC
        have hsq : Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k) ≤ Real.sqrt qEff :=
          Real.sqrt_le_sqrt (hqh.trans (hqEff k hkC))
        have hmul : R * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k) ≤ Real.sqrt qEff * R := by
          rw [mul_comm (Real.sqrt qEff) R]
          exact mul_le_mul_of_nonneg_left hsq hR0
        linarith
      · have h1 := hϕ_dist k
        have hdist : dist1 (x₀ k + ϕ k + (z_sh k : ℝ)) = dist1 (θ k) := dist1_add_int (θ k) (z_sh k)
        rw [hdist] at h1
        simp only [hkC, ↓reduceIte, shiftedFlagMargin, hkS] at h1
        linarith
    · have hiC : i ∉ C := Finset.disjoint_left.mp hC_disj hiS
      have h1 := hϕ_dist i
      have hdist : dist1 (x₀ i + ϕ i + (z_sh i : ℝ)) = dist1 (θ i) := dist1_add_int (θ i) (z_sh i)
      rw [hdist] at h1
      simp only [hiC, ↓reduceIte, shiftedFlagMargin, hiS] at h1
      linarith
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
    by_contra hgt; push Not at hgt
    have hSc_ne : (Finset.univ \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have h1 := one_le_matroidRank_of_pos_mem V hv.1 hvV hSc_ne
    omega
  have hF_ne : Sᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  have hWF : 0 < subsetWeight q vR Sᶜ := subsetWeight_pos hq hvR_pos hF_ne
  have hQ_col_R : Real.sqrt Q_max * R ≤ 1 / 2 - g :=
    (mul_le_mul_of_nonneg_left hRR (Real.sqrt_nonneg _)).trans hQ_col
  rcases eq_or_lt_of_le hS_le_j with hSj | hS_lt_j
  · -- Case A: `S.card = j`, `C = Sᶜ`
    let C : Finset (Fin n) := Sᶜ
    have hC_card : C.card = n - j := by rw [Finset.card_compl, Fintype.card_fin, hSj]
    have hC_rk : matroidRank V C = 1 := by
      have hcol_rk := matroidRank_union_coloops V Finset.univ
      have hcompl : Finset.univ \ S = C := by ext i; simp [C]
      rw [hrk_univ, Finset.univ_inter, hcompl, hSj] at hcol_rk; omega
    have htorus_C : HasTorusMargins (contractSubspace V C)
        (fun i => if i ∈ C then 0 else shiftedFlagMargin q hq V vR S 0 g R i) := by
      let ℓ' : Fin n → ℝ := fun i => if i ∈ C then 0 else shiftedFlagMargin q hq V vR S 0 g R i
      have hℓ'_eq : ∀ i, ℓ' i = if i ∈ S then 1 else 0 := fun i => by
        dsimp only [ℓ', C, shiftedFlagMargin]; by_cases hi : i ∈ S <;> simp [hi]
      have hℓ'_nn : ∀ i, 0 ≤ ℓ' i := fun i => by rw [hℓ'_eq i]; split_ifs <;> norm_num
      have hℓ'_rk : ∀ E : Finset (Fin n), ∑ i ∈ E, ℓ' i ≤ (matroidRank (contractSubspace V C) E : ℝ) := by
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
    have hS_bud0 : ∀ i ∈ S, R * Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ 0 i) ≤ 1 / 2 - g := by
      intro i _
      rw [shiftedLeverage_zero]
      have h1 : q i * leverageScore q hq (V ⊓ wOrthogonal q vR) i ≤ Q_max :=
        (mul_le_mul_of_nonneg_left (leverageScore_le_one q hq _ i) (hq i).le).trans
          (by rw [mul_one]; exact hq_le i)
      have h2 : R * Real.sqrt (q i * leverageScore q hq (V ⊓ wOrthogonal q vR) i) ≤ Real.sqrt Q_max * R := by
        rw [mul_comm (Real.sqrt Q_max) R]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hR0
      exact h2.trans hQ_col_R
    exact ⟨C, disjoint_compl_right, by omega, by omega, fun hlt => (by omega), hC_rk,
      fun qEff hqEff hle => hclose_C 0 le_rfl zero_le_one C disjoint_compl_right (by omega)
        (by omega) hC_rk htorus_C hS_bud0 qEff hqEff hle,
      fun hlt => (by omega)⟩
  · -- Case B: `S.card < j` — apply `hshift` and tighten `R_δ` down to `R` by monotonicity!
    rcases hshift hS_lt_j with ⟨lam, ⟨hlam0, hlam1⟩, hS0, hS_bud_δ, hRpp_ge2_δ⟩
    have hS_bud : ∀ i ∈ S, R * Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ lam i) ≤ 1 / 2 - g :=
      fun i hi => (mul_le_mul_of_nonneg_right hRR (Real.sqrt_nonneg _)).trans (hS_bud_δ i hi)
    have hRpp_ge2 : ∀ G : Finset (Fin n), G ⊆ Sᶜ → 2 ≤ matroidRank V G →
        ∑ k ∈ G, (2 * g + 2 * R * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k)) ≤
          (matroidRank V G : ℝ) := fun G hG hG2 =>
      (Finset.sum_le_sum fun k _ => by
        have h1 : 2 * R * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k) ≤
            2 * R_δ * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        linarith).trans (hRpp_ge2_δ G hG hG2)
    let ℓ : Fin n → ℝ := shiftedFlagMargin q hq V vR S lam g R
    have hℓ_nn : ∀ i, 0 ≤ ℓ i := fun i => shiftedFlagMargin_nonneg q hq V vR S lam hg_nn hR0 i
    have hℓ_le1_off : ∀ i ∉ S, ℓ i ≤ 1 := by
      intro i hiS
      unfold ℓ shiftedFlagMargin; simp only [hiS, ↓reduceIte]
      have hlev_le1 := shiftedLeverage_le_one_on_compl q hq V hvV S hS_col hWF hlam0 hlam1 hS0
        (Finset.mem_compl.mpr hiS)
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
      rcases (hmar'.mono hℓ'_ge) 0 with ⟨θ, hθV, z_shift, hθ_dist⟩
      have hθ_off : ∀ i ∉ S, g + R * Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ lam i) ≤ dist1 (θ i) := by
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
      exact theorem_G_T1_coloopLambda_at_point hv q hq V hvV S lam hR0 le_rfl θ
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
        rw [Finset.sum_union hdisj]; congr 1
        have h1 : ∀ i ∈ E ∩ S, ℓ i = 1 := fun i hi => by
          simp only [ℓ, shiftedFlagMargin, (Finset.mem_inter.mp hi).2, ↓reduceIte]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hF0_viol : (matroidRank V F0 : ℝ) < ∑ i ∈ F0, ℓ i := by
        rw [hsplit_E, matroidRank_union_coloops V E, Nat.cast_add] at hE_viol; linarith
      have hF0_ne : F0.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, matroidRank_empty V, Finset.sum_empty, Nat.cast_zero] at hF0_viol; linarith
      have hF0_rk_pos : 1 ≤ matroidRank V F0 := one_le_matroidRank_of_pos_mem V hv.1 hvV hF0_ne
      have hF0_rk1 : matroidRank V F0 = 1 := by
        by_contra hne; have hge2 : 2 ≤ matroidRank V F0 := by omega
        have hsum_eq : ∑ i ∈ F0, ℓ i = ∑ k ∈ F0, (2 * g +
            2 * R * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k)) :=
          Finset.sum_congr rfl fun i hi => by
            simp only [ℓ, shiftedFlagMargin, Finset.mem_compl.mp (hF0_sub hi), ↓reduceIte]
        rw [hsum_eq] at hF0_viol; linarith [hRpp_ge2 F0 hF0_sub hge2]
      -- Closure `C = {x ∈ Sᶜ | matroidRank V (insert x F0) = 1}`
      let C : Finset (Fin n) := Sᶜ.filter fun x => matroidRank V (insert x F0) = 1
      have hF0_sub_C : F0 ⊆ C := fun x hx => Finset.mem_filter.mpr ⟨hF0_sub hx, by rw [Finset.insert_eq_of_mem hx, hF0_rk1]⟩
      have hC_sub_F : C ⊆ Sᶜ := Finset.filter_subset _ _
      have hC_disj : Disjoint S C := Finset.subset_compl_iff_disjoint_left.mp hC_sub_F
      have hC_rk1 : matroidRank V C = 1 := by
        have hind : ∀ s : Finset (Fin n), s ⊆ C → matroidRank V (F0 ∪ s) = 1 := by
          intro s
          induction s using Finset.induction with
          | empty => intro _; rw [Finset.union_empty]; exact hF0_rk1
          | @insert a s ha ih =>
            intro hsC
            have haC : a ∈ C := hsC (Finset.mem_insert_self a s)
            have ha_rk : matroidRank V (insert a F0) = 1 := (Finset.mem_filter.mp haC).2
            have hs_rk : matroidRank V (F0 ∪ s) = 1 := ih (fun x hx => hsC (Finset.mem_insert_of_mem hx))
            have hsm := submodular_subspace_rank V (insert a F0) (F0 ∪ s)
            have hunion : insert a F0 ∪ (F0 ∪ s) = F0 ∪ insert a s := by
              ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
            have hinter_ge1 : 1 ≤ matroidRank V (insert a F0 ∩ (F0 ∪ s)) := by
              have hF_sub : F0 ⊆ insert a F0 ∩ (F0 ∪ s) := fun x hx =>
                Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx, Finset.mem_union_left s hx⟩
              exact hF0_rk1 ▸ matroidRank_mono V hF_sub
            have hge1 : 1 ≤ matroidRank V (F0 ∪ insert a s) :=
              hF0_rk1 ▸ matroidRank_mono V Finset.subset_union_left
            rw [hunion, ha_rk, hs_rk] at hsm
            omega
        rw [← Finset.union_eq_right.mpr hF0_sub_C]
        exact hind C (Finset.Subset.refl C)
      have hC_viol : (1 : ℝ) < ∑ i ∈ C, ℓ i := by
        have h1 : (1 : ℝ) < ∑ i ∈ F0, ℓ i := by rw [hF0_rk1, Nat.cast_one] at hF0_viol; exact hF0_viol
        exact h1.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hF0_sub_C fun i _ _ => hℓ_nn i)
      have hC_card2 : 2 ≤ C.card := by
        by_contra hlt; push Not at hlt
        have h1 : ∑ i ∈ C, ℓ i ≤ (C.card : ℝ) := by
          calc ∑ i ∈ C, ℓ i ≤ ∑ _i ∈ C, (1 : ℝ) :=
                Finset.sum_le_sum fun i hi => hℓ_le1_off i (Finset.mem_compl.mp (hC_sub_F hi))
            _ = (C.card : ℝ) := by simp
        have h2 : (C.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : C.card ≤ 1)
        linarith
      have hC_card_le : C.card ≤ n - j - 1 := by
        have hC_le_nj : C.card ≤ n - j := by
          have h1 := submodular_subspace_rank V C Cᶜ
          have hdisj : Disjoint C Cᶜ := disjoint_compl_right
          rw [Finset.union_compl, Finset.disjoint_iff_inter_eq_empty.mp hdisj, hrk_univ, hC_rk1, matroidRank_empty] at h1
          have h2 := matroidRank_le_card V Cᶜ
          rw [Finset.card_compl, Fintype.card_fin] at h2
          omega
        have hlt := card_lt_sub_of_rank_one_of_coloop_le (by omega : j ≤ n) hS_lt_j V hV_dim le_rfl C hC_le_nj hC_rk1
        omega
      -- Construct torus margins on `contractSubspace V C` via `hRpp_ge2`
      have htorus_C : HasTorusMargins (contractSubspace V C)
          (fun i => if i ∈ C then 0 else ℓ i) := by
        let ℓ' : Fin n → ℝ := fun i => if i ∈ C then 0 else ℓ i
        have hℓ'_nn : ∀ i, 0 ≤ ℓ' i := fun i => by dsimp only [ℓ']; split_ifs; exact le_rfl; exact hℓ_nn i
        have hℓ'_rk : ∀ G : Finset (Fin n), ∑ i ∈ G, ℓ' i ≤ (matroidRank (contractSubspace V C) G : ℝ) := by
          intro G
          let G' : Finset (Fin n) := (G \ C) \ S
          have hG'_sub : G' ⊆ Sᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
          have hsum_G : ∑ i ∈ G, ℓ' i = (((G \ C) ∩ S).card : ℝ) + ∑ i ∈ G', ℓ i := by
            have h1 : ∑ i ∈ G, ℓ' i = ∑ i ∈ G \ C, ℓ i := by
              calc ∑ i ∈ G, ℓ' i
                  = ∑ i ∈ G, if i ∉ C then ℓ i else 0 :=
                    Finset.sum_congr rfl fun i _ => by dsimp only [ℓ']; by_cases hi : i ∈ C <;> simp [hi]
                _ = ∑ i ∈ G.filter (· ∉ C), ℓ i := (Finset.sum_filter _ _).symm
                _ = ∑ i ∈ G \ C, ℓ i := by
                    refine Finset.sum_congr ?_ fun _ _ => rfl
                    ext i; simp [Finset.mem_sdiff]
            rw [h1]
            have hun : ((G \ C) ∩ S) ∪ G' = G \ C := by
              ext i; by_cases hiS : i ∈ S <;> simp [G']
            have hdj : Disjoint ((G \ C) ∩ S) G' := Finset.disjoint_left.mpr fun i h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
            conv_lhs => rw [← hun]
            rw [Finset.sum_union hdj]; congr 1
            have h2 : ∀ i ∈ (G \ C) ∩ S, ℓ i = 1 := fun i hi => by
              simp only [ℓ, shiftedFlagMargin, (Finset.mem_inter.mp hi).2, ↓reduceIte]
            rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_G]
          have hrk_ctr : matroidRank (contractSubspace V C) G =
              matroidRank V (G ∪ C) - matroidRank V C := by
            have h := matroidRank_contractSubspace V C G; omega
          rw [hrk_ctr, hC_rk1]
          have hcol_GC := matroidRank_union_coloops V (G ∪ C)
          have hint_eq : (G ∪ C) ∩ S = (G \ C) ∩ S := by
            ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨hiG | hiC, hiS⟩
              · exact ⟨⟨hiG, fun h => Finset.disjoint_left.mp hC_disj hiS h⟩, hiS⟩
              · exact (Finset.disjoint_left.mp hC_disj hiS hiC).elim
            · rintro ⟨⟨hiG, _⟩, hiS⟩; exact ⟨Or.inl hiG, hiS⟩
          have hdiff_eq : (G ∪ C) \ S = G' ∪ C := by
            ext i; simp only [G', Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hiG | hiC, hiS⟩
              · by_cases hiC' : i ∈ C
                · exact Or.inr hiC'
                · exact Or.inl ⟨⟨hiG, hiC'⟩, hiS⟩
              · exact Or.inr hiC
            · rintro (⟨⟨hiG, _⟩, hiS⟩ | hiC)
              · exact ⟨Or.inl hiG, hiS⟩
              · exact ⟨Or.inr hiC, fun hiS => Finset.disjoint_left.mp hC_disj hiS hiC⟩
          rw [hint_eq, hdiff_eq] at hcol_GC
          by_cases hG'_emp : G' = ∅
          · rw [hG'_emp, Finset.sum_empty, add_zero]
            have hrk_C_ge : 1 ≤ matroidRank V (G' ∪ C) := by
              rw [hG'_emp, Finset.empty_union, hC_rk1]
            exact_mod_cast (by omega : ((G \ C) ∩ S).card ≤ matroidRank V (G ∪ C) - 1)
          · have hG'_ne : G'.Nonempty := Finset.ne_empty_iff_nonempty.mp hG'_emp
            rcases hG'_ne with ⟨x, hx⟩
            have hxF : x ∈ Sᶜ := hG'_sub hx
            have hxC : x ∉ C := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
            have hge2 : 2 ≤ matroidRank V (G' ∪ C) := by
              by_contra hlt; push Not at hlt
              have h1 : matroidRank V (insert x F0) ≤ matroidRank V (G' ∪ C) :=
                matroidRank_mono V (Finset.insert_subset_iff.mpr
                  ⟨Finset.mem_union_left _ hx, hF0_sub_C.trans Finset.subset_union_right⟩)
              have h2 : 1 ≤ matroidRank V (insert x F0) :=
                one_le_matroidRank_of_pos_mem V hv.1 hvV (Finset.insert_nonempty x F0)
              exact hxC (Finset.mem_filter.mpr ⟨hxF, by omega⟩)
            have hdisj_G'C : Disjoint G' C := Finset.disjoint_left.mpr fun i hi1 hi2 =>
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi1).1).2 hi2
            have hsub_tot : G' ∪ C ⊆ Sᶜ := Finset.union_subset hG'_sub hC_sub_F
            have hsum_tot : ∑ i ∈ G' ∪ C, ℓ i ≤ (matroidRank V (G' ∪ C) : ℝ) := by
              have heq : ∑ i ∈ G' ∪ C, ℓ i = ∑ k ∈ G' ∪ C, (2 * g +
                  2 * R * Real.sqrt (q k * shiftedLeverage q hq V vR Sᶜ lam k)) :=
                Finset.sum_congr rfl fun i hi => by
                  simp only [ℓ, shiftedFlagMargin, Finset.mem_compl.mp (hsub_tot hi), ↓reduceIte]
              rw [heq]; exact hRpp_ge2 (G' ∪ C) hsub_tot hge2
            rw [Finset.sum_union hdisj_G'C] at hsum_tot
            have hsum_G'_le : ∑ i ∈ G', ℓ i ≤ (matroidRank V (G' ∪ C) : ℝ) - 1 := by linarith
            have hcast : ((matroidRank V (G ∪ C) - 1 : ℕ) : ℝ) =
                (((G \ C) ∩ S).card : ℝ) + ((matroidRank V (G' ∪ C) : ℝ) - 1) := by
              have : matroidRank V (G ∪ C) - 1 = ((G \ C) ∩ S).card + (matroidRank V (G' ∪ C) - 1) := by omega
              rw [this, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ matroidRank V (G' ∪ C)), Nat.cast_one]
            rw [hcast]; linarith
        obtain ⟨ℓ'', hℓ''_mem, hℓ''_ge⟩ :=
          indep_polytope_le_convex_bases (contractSubspace V C) ℓ' hℓ'_nn hℓ'_rk
        have hmar'' : HasTorusMargins (contractSubspace V C) ℓ'' := by
          rw [hV_intSpan] at hℓ''_mem ⊢
          exact hasTorusMargins_of_contract_intSpan_mem_convexHull_bases B_int C hℓ''_mem
        exact hmar''.mono hℓ''_ge
      refine ⟨C, hC_disj, hC_card2, by omega, fun _ => hC_card_le, hC_rk1,
        fun qEff hqEff hle => hclose_C lam hlam0 hlam1 C hC_disj hC_card2 (by omega) hC_rk1
          htorus_C hS_bud qEff hqEff hle,
        fun _ qSumEff hqSum hle_ed => ?_⟩
      -- Edmonds rank-1 sum contradiction from `1 < ∑_{i ∈ C} ℓ i`!
      have hsum_eq : ∑ i ∈ C, ℓ i =
          2 * (C.card : ℝ) * g +
            2 * R * ∑ i ∈ C, Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ lam i) := by
        have h1 : ∑ i ∈ C, ℓ i = ∑ i ∈ C, (2 * g +
            2 * R * Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ lam i)) :=
          Finset.sum_congr rfl fun i hi => by
            simp only [ℓ, shiftedFlagMargin, Finset.mem_compl.mp (hC_sub_F hi), ↓reduceIte]
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      have hcs_sum := sum_sqrt_mul_shiftedLeverage_rank1_le hq hvV hvR_pos hlam0 hlam1 hC_disj hC_rk1
      have hsq_le : Real.sqrt ((1 - subsetWeight q vR C / subsetWeight q vR Finset.univ) * ∑ i ∈ C, q i) ≤
          Real.sqrt qSumEff := Real.sqrt_le_sqrt hqSum
      have hmul : 2 * R * ∑ i ∈ C, Real.sqrt (q i * shiftedLeverage q hq V vR Sᶜ lam i) ≤
          2 * R * Real.sqrt qSumEff :=
        mul_le_mul_of_nonneg_left (hcs_sum.trans hsq_le) (by linarith)
      linarith

/-- Boosted `QuarticRppEntryIgnition.rpp_closure_boost`: exact mirror of
`QuarticRppEntryIgnition.rpp_closure_qC` returning the boosted rank-1 refutation! -/
theorem rpp_entry_closure_boost {n j : ℕ} (e : QuarticRppEntryIgnition)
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
      ((coloopSet V).card < j →
        ∀ qSumEff : ℝ,
          (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
            (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
          ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1)) := by
  have hn1 : 1 ≤ n := by omega
  let M_v : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M_v := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun s => (v s : ℝ) / M_v
  let q : Fin n → ℝ := fun s => speedWeightQuartic (u s)
  have hu : ∀ s, 0 < u s ∧ u s ≤ 1 := fun s =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 s)) hM_pos,
     (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax s))⟩
  have hk₀ : u k₀ = 1 := div_self hM_pos.ne'
  have hq : ∀ s, 0 < q s := fun s => speedWeightQuartic_pos (u s)
  have hq_le : ∀ s, q s ≤ 2 := fun s => speedWeightQuartic_le_qMax (hu s).2
  have hu_eq_smul : u = M_v⁻¹ • (fun s => (v s : ℝ)) := by
    ext s; simp [u, M_v, div_eq_inv_mul]
  have huV : u ∈ V := hu_eq_smul ▸ V.smul_mem M_v⁻¹ hvV
  have hlev_scale : ∀ (F : Finset (Fin n)) (lam : ℝ) (i : Fin n),
      shiftedLeverage q hq V (fun s => (v s : ℝ)) F lam i =
      shiftedLeverage q hq V u F lam i := fun F lam i => by
    rw [hu_eq_smul]
    exact (shiftedLeverage_smul q hq V (fun s => (v s : ℝ)) F lam (inv_ne_zero hM_pos.ne') i).symm
  have hW_eq_tot : subsetWeight q u Finset.univ = totalWQuartic u := by
    unfold subsetWeight coordWeight totalWQuartic rppWQuartic; rfl
  have hW_eq_norm : wNormSq q u = totalWQuartic u := by
    unfold wNormSq wInner totalWQuartic rppWQuartic
    exact Finset.sum_congr rfl fun s _ => by ring
  have hshare_eq : ∀ C : Finset (Fin n),
      subsetWeight q (fun s => (v s : ℝ)) C / subsetWeight q (fun s => (v s : ℝ)) Finset.univ =
        classWeightShareQuartic u C := fun C => by
    have hv_smul : (fun s => (v s : ℝ)) = M_v • u := by
      ext s; simp [u, M_v, mul_div_cancel₀ _ hM_pos.ne']
    rw [hv_smul, subsetWeight_smul, subsetWeight_smul, mul_div_mul_left _ _ (pow_ne_zero 2 hM_pos.ne')]
    rfl
  have hWF_eq : subsetWeight q u (coloopSet V)ᶜ = ∑ i ∈ (coloopSet V)ᶜ, rppWQuartic (u i) := by
    unfold subsetWeight coordWeight rppWQuartic; rfl
  have hwf_floor : ((if (coloopSet V).card ≤ tailGeSCut tailGeCtx then tailGeWfCut tailGeCtx else 0 : ℚ) : ℝ) ≤
      subsetWeight q u (coloopSet V)ᶜ := by
    rw [hWF_eq]
    cases tailGeCtx with
    | none =>
      have h0 : (if (coloopSet V).card ≤ tailGeSCut none then tailGeWfCut none else (0 : ℚ)) = 0 := by
        simp [tailGeSCut, tailGeWfCut]
      rw [h0, Rat.cast_zero]
      exact Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
    | some sw =>
      rcases sw with ⟨sc, wc⟩
      by_cases hle : (coloopSet V).card ≤ sc
      · have h1 : (if (coloopSet V).card ≤ tailGeSCut (some (sc, wc))
            then tailGeWfCut (some (sc, wc)) else (0 : ℚ)) = wc := by
          simp [tailGeSCut, tailGeWfCut, hle]
        rw [h1]
        have hF_card : (coloopSet V)ᶜ.card = n - (coloopSet V).card := by
          rw [Finset.card_compl, Fintype.card_fin]
        exact tail_ge_of_tailGe hk₀ htail.2.2.1 htail.2.2.2 (by rw [hF_card]; omega)
      · have h0 : (if (coloopSet V).card ≤ tailGeSCut (some (sc, wc))
            then tailGeWfCut (some (sc, wc)) else (0 : ℚ)) = 0 := by
          simp [tailGeSCut, hle]
        rw [h0, Rat.cast_zero]
        exact Finset.sum_nonneg fun i _ => rppWQuartic_nonneg (u i)
  have hQ_col_of : ∀ (hr0 : (0 : ℚ) ≤ e.r_rad)
      (hQ2 : 2 * e.r_rad ^ 2 ≤ (1 / 2 - 1 / ((n : ℚ) + 1)) ^ 2),
      Real.sqrt 2 * (e.r_rad : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
    intro hr0 hQ2
    have hsq : (Real.sqrt 2 * (e.r_rad : ℝ)) ^ 2 ≤ (1 / 2 - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h := Rat.cast_le (K := ℝ).mpr hQ2; push_cast at h; exact h
    have hlhs_nn : 0 ≤ Real.sqrt 2 * (e.r_rad : ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hr0)
    have hrhs_nn : 0 ≤ 1 / 2 - 1 / ((n : ℝ) + 1) := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      have : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    nlinarith [sq_nonneg (Real.sqrt 2 * (e.r_rad : ℝ) - (1 / 2 - 1 / ((n : ℝ) + 1)))]
  have hg_cast : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; rfl
  suffices hraw : ∃ C : Finset (Fin n),
      Disjoint (coloopSet V) C ∧ 2 ≤ C.card ∧ C.card ≤ n - j ∧
      ((coloopSet V).card < j → C.card ≤ n - j - 1) ∧ matroidRank V C = 1 ∧
      (∀ qEff : ℝ,
        (∀ i ∈ C, q i * (1 - subsetWeight q (fun s => (v s : ℝ)) C /
            subsetWeight q (fun s => (v s : ℝ)) Finset.univ) ≤ qEff) →
        ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1))) ∧
      ((coloopSet V).card < j →
        ∀ qSumEff : ℝ,
          (1 - subsetWeight q (fun s => (v s : ℝ)) C /
              subsetWeight q (fun s => (v s : ℝ)) Finset.univ) * (∑ i ∈ C, q i) ≤ qSumEff →
          ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1)) by
    rcases hraw with ⟨C, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨C, h1, h2, h3, h4, h5, fun qEff hqE => h6 qEff (fun i hi => by simpa [q, u, M_v, hshare_eq C] using hqE i hi),
      fun hlt qSum hqS => h7 hlt qSum (by simpa [q, u, M_v, hshare_eq C] using hqS)⟩
  unfold QuarticRppEntryIgnition.check at hchk
  cases hkind : e.kind with
  | grid M_H M_q =>
    rw [hkind] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨_, _, hMq_pos⟩, hrpp_chk⟩
    rw [hj_eq] at hrpp_chk
    unfold checkRppColoopQuarticLevelBoundedFloorQ at hrpp_chk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hrpp_chk
    rcases hrpp_chk with ⟨⟨⟨hr0, hQ2, _⟩, hs0_chk⟩, hrows_chk⟩
    refine rpp_closure_of_coloopLambda_boost hj1 hjn hprev hv q hq hq_le B_int V hV_intSpan hV_dim hvV
      hR0 hRR (hQ_col_of hr0 hQ2) hround ?_
    intro hS_lt
    by_cases hS_emp : coloopSet V = ∅
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl,
        fun i hi => (hS_emp ▸ hi |> Finset.notMem_empty i).elim, ?_⟩
      intro G _ hG2; simp_rw [shiftedLeverage_zero]
      simpa [hg_cast, q, u, M_v] using
        checkRppS0QuarticQ_sound hMq_pos hv.1 k₀ hmax V hvV hV_dim hS_emp hW_lo hW_hi hs0_chk G hG2
    · have hS1 : 1 ≤ (coloopSet V).card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS_emp)
      have hS_le' : (coloopSet V).card ≤ e.sMax := hS_le hS_lt
      have hrow_chk := hrows_chk ((coloopSet V).card - 1) (by omega)
      rw [Nat.sub_add_cancel hS1] at hrow_chk
      rcases checkColoopLambdaRowWithFloorQ_sound (quarticMetricUpperSound hMq_pos)
        hu hk₀ V huV hV_dim (hW_eq_norm.symm ▸ hW_lo) (hW_eq_norm.symm ▸ hW_hi) hwf_floor hrow_chk with
        ⟨lam, hlam_mem, hS0, hS_bud, hRpp⟩
      exact ⟨lam, hlam_mem, hS0,
        fun i hi => by rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hS_bud i hi,
        fun G hG hG2 => by simpa [hg_cast, hlev_scale, q, u, M_v] using hRpp G hG hG2⟩
  | tang =>
    rw [hkind] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨_, hrpp_chk⟩
    rw [hj_eq] at hrpp_chk
    unfold checkRppColoopTangLevelBoundedQ at hrpp_chk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hrpp_chk
    rcases hrpp_chk with ⟨⟨⟨hr0, hQ2, _⟩, hs0_chk⟩, hrows_chk⟩
    refine rpp_closure_of_coloopLambda_boost hj1 hjn hprev hv q hq hq_le B_int V hV_intSpan hV_dim hvV
      hR0 hRR (hQ_col_of hr0 hQ2) hround ?_
    intro hS_lt
    by_cases hS_emp : coloopSet V = ∅
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ => rfl,
        fun i hi => (hS_emp ▸ hi |> Finset.notMem_empty i).elim, ?_⟩
      intro G _ hG2; simp_rw [shiftedLeverage_zero]
      simpa [hg_cast, q, u, M_v] using
        checkRppS0TangQ_sound hv.1 k₀ hmax V hvV hV_dim hS_emp hW_lo hW_hi hs0_chk G hG2
    · have hS1 : 1 ≤ (coloopSet V).card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hS_emp)
      have hS_le' : (coloopSet V).card ≤ e.sMax := hS_le hS_lt
      have hrow_chk := hrows_chk ((coloopSet V).card - 1) (by omega)
      rw [Nat.sub_add_cancel hS1] at hrow_chk
      set s := (coloopSet V).card
      set wfFloor : ℚ := if s ≤ tailGeSCut tailGeCtx then tailGeWfCut tailGeCtx else 0
      unfold checkColoopLambdaTangRowQ at hrow_chk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow_chk
      rcases hrow_chk with ⟨⟨⟨⟨⟨_, _, _, hg0, hg2, hr0_cell, hWlo_pos, hWlo_hi⟩, hcovA⟩, hallA⟩, hcovB⟩, hallB⟩
      have hWhi_posQ : (0 : ℚ) < W_hi := lt_of_lt_of_le hWlo_pos hWlo_hi
      have hWF_le : subsetWeight q u (coloopSet V)ᶜ ≤ (W_hi : ℝ) := by
        have hsub : subsetWeight q u (coloopSet V)ᶜ ≤ subsetWeight q u Finset.univ := by
          unfold subsetWeight coordWeight
          exact Finset.sum_le_univ_sum_of_nonneg fun i => div_nonneg (sq_nonneg _) (hq i).le
        linarith [hW_eq_tot, hW_hi]
      have hWF_ge_s : (W_lo : ℝ) - (s : ℝ) / 2 ≤ subsetWeight q u (coloopSet V)ᶜ := by
        have hS_le_half : subsetWeight q u (coloopSet V) ≤ (s : ℝ) / 2 := by
          unfold subsetWeight coordWeight
          calc ∑ i ∈ coloopSet V, u i ^ 2 / q i
              ≤ ∑ _i ∈ coloopSet V, (1 / 2 : ℝ) :=
                Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
            _ = (s : ℝ) / 2 := by simp [s, div_eq_mul_inv]
        have hsum := Finset.sum_union (f := fun i => coordWeight q u i)
          (disjoint_compl_right : Disjoint (coloopSet V) (coloopSet V)ᶜ)
        rw [Finset.union_compl] at hsum
        have : subsetWeight q u Finset.univ = subsetWeight q u (coloopSet V) + subsetWeight q u (coloopSet V)ᶜ := hsum
        linarith [hW_eq_tot, hW_lo]
      have hWF_le_card : subsetWeight q u (coloopSet V)ᶜ ≤ ((n - s : ℕ) : ℝ) / 2 := by
        unfold subsetWeight coordWeight
        calc ∑ i ∈ (coloopSet V)ᶜ, u i ^ 2 / q i
            ≤ ∑ _i ∈ (coloopSet V)ᶜ, (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun i _ => (rppWQuartic_bounds (hu i).1.le (hu i).2).2
          _ = ((n - s : ℕ) : ℝ) / 2 := by
              rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul]; ring
      have hcov_hit : ∀ (lo hi : ℚ) (cells : List ColoopWfCell),
          checkCellsCoverQ lo hi cells = true →
          (lo : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ →
          subsetWeight q u (coloopSet V)ᶜ ≤ (hi : ℝ) →
          ∃ c ∈ cells, (c.wfLo : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ ∧
            subsetWeight q u (coloopSet V)ᶜ ≤ (c.wfHi : ℝ) := by
        intro lo hi cells hcov h1 h2
        exact exists_cell_of_checkCellsCoverQ hcov h1 h2
      by_cases hk0F : k₀ ∈ (coloopSet V)ᶜ
      · have hWF_ge_half : (1 / 2 : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ := by
          have h1 := Finset.single_le_sum (f := fun i => coordWeight q u i)
            (fun i _ => div_nonneg (sq_nonneg _) (hq i).le) hk0F
          have h2 : coordWeight q u k₀ = 1 / 2 := by
            unfold coordWeight
            simp [q, hk₀, speedWeightQuartic, qdrtPos]; norm_num
          exact h2 ▸ h1
        have hloA : ((max (max (1 / 2 : ℚ) wfFloor) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤
            subsetWeight q u (coloopSet V)ᶜ := by
          push_cast; exact max_le (max_le hWF_ge_half hwf_floor) hWF_ge_s
        have hhiA : subsetWeight q u (coloopSet V)ᶜ ≤ ((min (((n - s : ℕ) : ℚ) / 2) W_hi : ℚ) : ℝ) := by
          push_cast; exact le_min hWF_le_card hWF_le
        obtain ⟨c, hc_mem, hc_lo, hc_hi⟩ := hcov_hit _ _ _ hcovA hloA hhiA
        have hcell := checkColoopLambdaTangCellQ_sound hu hk₀ V huV hV_dim hS1 hS_lt hjn
          (by simp [hk0F]) hg0 hg2 hr0_cell hWhi_posQ hc_lo hc_hi (hW_eq_norm.symm ▸ hW_hi) (hallA c hc_mem)
        exact ⟨c.lam, hcell.1, fun h0 => (hS_emp h0).elim,
          fun i hi => by rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hcell.2.1 i hi,
          fun G hG hG2 => by simpa [hg_cast, hlev_scale, q, u, M_v] using hcell.2.2 G hG hG2⟩
      · have hk0S : k₀ ∈ coloopSet V := by simpa using hk0F
        have hWF_le_sub : subsetWeight q u (coloopSet V)ᶜ ≤ (W_hi : ℝ) - 1 / 2 := by
          have h1 : (1 / 2 : ℝ) ≤ subsetWeight q u (coloopSet V) := by
            have h1' := Finset.single_le_sum (f := fun i => coordWeight q u i)
              (fun i _ => div_nonneg (sq_nonneg _) (hq i).le) hk0S
            have h2 : coordWeight q u k₀ = 1 / 2 := by
              unfold coordWeight
              simp [q, hk₀, speedWeightQuartic, qdrtPos]; norm_num
            exact h2 ▸ h1'
          have hsum := Finset.sum_union (f := fun i => coordWeight q u i)
            (disjoint_compl_right : Disjoint (coloopSet V) (coloopSet V)ᶜ)
          rw [Finset.union_compl] at hsum
          have : subsetWeight q u Finset.univ = subsetWeight q u (coloopSet V) + subsetWeight q u (coloopSet V)ᶜ := hsum
          linarith [h1, hW_eq_tot, hW_hi]
        have hWF_nn : (0 : ℝ) ≤ subsetWeight q u (coloopSet V)ᶜ :=
          Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hq i).le
        have hloB : ((max (max (0 : ℚ) wfFloor) (W_lo - (s : ℚ) / 2) : ℚ) : ℝ) ≤
            subsetWeight q u (coloopSet V)ᶜ := by
          push_cast; exact max_le (max_le hWF_nn hwf_floor) hWF_ge_s
        have hhiB : subsetWeight q u (coloopSet V)ᶜ ≤ ((min (((n - s : ℕ) : ℚ) / 2) (W_hi - 1 / 2) : ℚ) : ℝ) := by
          push_cast; exact le_min hWF_le_card hWF_le_sub
        obtain ⟨c, hc_mem, hc_lo, hc_hi⟩ := hcov_hit _ _ _ hcovB hloB hhiB
        have hcell := checkColoopLambdaTangCellQ_sound hu hk₀ V huV hV_dim hS1 hS_lt hjn
          (by simp [hk0F]) hg0 hg2 hr0_cell hWhi_posQ hc_lo hc_hi (hW_eq_norm.symm ▸ hW_hi) (hallB c hc_mem)
        exact ⟨c.lam, hcell.1, fun h0 => (hS_emp h0).elim,
          fun i hi => by rw [hlev_scale]; simpa [hg_cast, q, u, M_v] using hcell.2.1 i hi,
          fun G hG hG2 => by simpa [hg_cast, hlev_scale, q, u, M_v] using hcell.2.2 G hG hG2⟩

end BoostedRppClosure

/-! ## §3  Pure-Rational Checkers & Soundness for `Thm1_T3w` -/

section BoostedT3wCheckers

/-- Public soundness of `QuarticIgnitionBridge.checkQuadLeQ` for `(α + B w) * (ρ - c w)`. -/
theorem quad_le_of_checkQuadLeQ_boost {r2_4 α B ρ c lo hi rhsSq : ℚ}
    (hchk : checkQuadLeQ r2_4 α B ρ c lo hi rhsSq = true)
    (hr2 : 0 ≤ (r2_4 : ℝ)) (hB : 0 < (B : ℝ)) (hc : 0 ≤ (c : ℝ))
    {w : ℝ} (hlo : (lo : ℝ) ≤ w) (hhi : w ≤ (hi : ℝ)) :
    (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w)) ≤ (rhsSq : ℝ) := by
  unfold checkQuadLeQ at hchk
  dsimp only at hchk
  have h1t : (decide (r2_4 * ((α + B * lo) * (ρ - c * lo)) ≤ rhsSq) &&
      decide (r2_4 * ((α + B * hi) * (ρ - c * hi)) ≤ rhsSq)) = true := by
    by_contra h1; rw [Bool.eq_false_iff.mpr h1] at hchk; simp at hchk
  have hvLo_hi : (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * (lo : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ))) ≤ (rhsSq : ℝ) ∧
      (r2_4 : ℝ) * (((α : ℝ) + (B : ℝ) * (hi : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (hi : ℝ))) ≤ (rhsSq : ℝ) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1t
    exact ⟨by exact_mod_cast h1t.1, by exact_mod_cast h1t.2⟩
  rw [h1t] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hc0 : (c : ℝ) = 0
  · have hlin : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
        max (((α : ℝ) + (B : ℝ) * (lo : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)))
            (((α : ℝ) + (B : ℝ) * (hi : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (hi : ℝ))) := by
      rw [hc0]; simp only [zero_mul, sub_zero]
      rcases le_total (ρ : ℝ) 0 with hρ | hρ
      · exact (mul_le_mul_of_nonpos_right (by nlinarith) hρ).trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonneg_right (by nlinarith) hρ).trans (le_max_right _ _)
    rcases le_max_iff.mp hlin with h | h
    · exact (mul_le_mul_of_nonneg_left h hr2).trans hvLo_hi.1
    · exact (mul_le_mul_of_nonneg_left h hr2).trans hvLo_hi.2
  · have hc_pos : 0 < (c : ℝ) := lt_of_le_of_ne hc (Ne.symm hc0)
    have hcond : (decide (c ≤ 0) || decide (B ≤ 0)) = false := by
      have hc_not : ¬(c ≤ 0) := fun h => not_lt_of_ge (show (c : ℝ) ≤ 0 by exact_mod_cast h) hc_pos
      have hB_not : ¬(B ≤ 0) := fun h => not_lt_of_ge (show (B : ℝ) ≤ 0 by exact_mod_cast h) hB
      simp [hc_not, hB_not]
    rw [hcond] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    set xStar : ℝ := ((B : ℝ) * (ρ : ℝ) - (α : ℝ) * (c : ℝ)) / (2 * (B : ℝ) * (c : ℝ))
    have hquad_id : ∀ x : ℝ, ((α : ℝ) + (B : ℝ) * x) * ((ρ : ℝ) - (c : ℝ) * x) =
        ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ^ 2 / (4 * (B : ℝ) * (c : ℝ)) -
          (B : ℝ) * (c : ℝ) * (x - xStar) ^ 2 := by
      intro x; dsimp [xStar]; field_simp [hB.ne', hc_pos.ne']; ring
    by_cases hmid : (lo : ℝ) < xStar ∧ xStar < (hi : ℝ)
    · have hmidQ : (decide (lo * (2 * B * c) < B * ρ - α * c) &&
          decide (B * ρ - α * c < hi * (2 * B * c))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have h2Bc : (0 : ℝ) < 2 * (B : ℝ) * (c : ℝ) := by positivity
        exact ⟨by exact_mod_cast (lt_div_iff₀ h2Bc).mp hmid.1,
               by exact_mod_cast (div_lt_iff₀ h2Bc).mp hmid.2⟩
      rw [hmidQ] at hchk; simp only [↓reduceIte, decide_eq_true_eq] at hchk
      have hpeak : (r2_4 : ℝ) * (((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ^ 2 / (4 * (B : ℝ) * (c : ℝ))) ≤ (rhsSq : ℝ) := by
        have h1 : (r2_4 : ℝ) * ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) * ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ≤
            4 * (B : ℝ) * (c : ℝ) * (rhsSq : ℝ) := by exact_mod_cast hchk
        have h4Bc : 0 < 4 * (B : ℝ) * (c : ℝ) := by positivity
        rw [← mul_div_assoc, div_le_iff₀ h4Bc]
        nlinarith [sq ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ))]
      have hvw : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
          ((α : ℝ) * (c : ℝ) + (B : ℝ) * (ρ : ℝ)) ^ 2 / (4 * (B : ℝ) * (c : ℝ)) := by
        rw [hquad_id w]; nlinarith [sq_nonneg (w - xStar), mul_pos hB hc_pos]
      exact (mul_le_mul_of_nonneg_left hvw hr2).trans hpeak
    · push Not at hmid
      rcases le_or_gt xStar (lo : ℝ) with hxlo | hxlo
      · have hvw : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
            ((α : ℝ) + (B : ℝ) * (lo : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (lo : ℝ)) := by
          rw [hquad_id w, hquad_id (lo : ℝ)]
          have : ((lo : ℝ) - xStar) ^ 2 ≤ (w - xStar) ^ 2 := by nlinarith
          nlinarith [mul_pos hB hc_pos]
        exact (mul_le_mul_of_nonneg_left hvw hr2).trans hvLo_hi.1
      · have hxhi : (hi : ℝ) ≤ xStar := hmid hxlo
        have hvw : ((α : ℝ) + (B : ℝ) * w) * ((ρ : ℝ) - (c : ℝ) * w) ≤
            ((α : ℝ) + (B : ℝ) * (hi : ℝ)) * ((ρ : ℝ) - (c : ℝ) * (hi : ℝ)) := by
          rw [hquad_id w, hquad_id (hi : ℝ)]
          have : ((hi : ℝ) - xStar) ^ 2 ≤ (w - xStar) ^ 2 := by nlinarith
          nlinarith [mul_pos hB hc_pos]
        exact (mul_le_mul_of_nonneg_left hvw hr2).trans hvLo_hi.2

/-- Branch A (`k₀ ∈ C`) checker: `1 - ρ_C ≤ 1 - 1 / (2 * W_hi)`.
Closes via pointwise `T3w_A` (`Fj * (1 - 1/(2 W_hi)) ≤ 2 * gap_k²`) OR (when `allowEdmonds = true`)
Edmonds rank-1 sum (`Fj * (1 - 1/(2 W_hi)) * (2 + (k-1)*a + b*(W_hi - 1/2)) ≤ (1 - 2*k*g)²`). -/
def checkT3wBoostBranchAQ (n k : ℕ) (allowEdmonds : Bool) (W_hi Fj : ℚ) : Bool :=
  if decide (2 ≤ k ∧ k ≤ n ∧ 1 / 2 ≤ W_hi ∧ 0 ≤ Fj) then
    let g : ℚ := 1 / ((n : ℚ) + 1)
    let gap : ℚ := 1 / ((k : ℚ) + 1) - g
    let oneM : ℚ := 1 - (1 / 2) / W_hi
    if decide (Fj * oneM ≤ 2 * gap * gap) then true
    else if allowEdmonds && decide (2 * (k : ℚ) * g < 1) then
      let rhs : ℚ := (1 - 2 * (k : ℚ) * g) ^ 2
      let wRem : ℚ := max 0 (W_hi - 1 / 2)
      quarticTangents.any fun ab =>
        decide (Fj * oneM * (2 + ((k - 1 : ℕ) : ℚ) * ab.1 + ab.2 * wRem) ≤ rhs)
    else false
  else false

/-- Single subinterval `[lo, hi]` checker for Branch B (`k₀ ∉ C`, `W_C ∈ [lo, hi]`).
Closes via pointwise `T3w_B` (`∃ (a,b), Fj * (a + b*w) * (1 - w/W_hi) ≤ 4 * gap_k²`) OR
(when `allowEdmonds = true`) Edmonds rank-1 sum (`∃ (a,b), Fj * (k*a + b*w) * (1 - w/W_hi) ≤ (1 - 2kg)²`). -/
def checkT3wBoostBranchBSegQ (n k : ℕ) (allowEdmonds : Bool) (W_hi Fj lo hi : ℚ) : Bool :=
  let g : ℚ := 1 / ((n : ℚ) + 1)
  let gap : ℚ := 1 / ((k : ℚ) + 1) - g
  let cSlope : ℚ := 1 / W_hi
  if decide (hi < lo) then true
  else if quarticTangents.any fun ab => checkQuadLeQ Fj ab.1 ab.2 1 cSlope lo hi (4 * gap * gap) then true
  else if allowEdmonds && decide (2 * (k : ℚ) * g < 1) then
    let rhs : ℚ := (1 - 2 * (k : ℚ) * g) ^ 2
    quarticTangents.any fun ab => checkQuadLeQ Fj ((k : ℚ) * ab.1) ab.2 1 cSlope lo hi rhs
  else false

/-- Piecewise cover of `[cur, hi]` by cut points `cuts : List ℚ` for Branch B. -/
def checkT3wBoostBranchBCutsAux (n k : ℕ) (allowEdmonds : Bool) (W_hi Fj hi cur : ℚ) : List ℚ → Bool
  | [] => checkT3wBoostBranchBSegQ n k allowEdmonds W_hi Fj cur hi
  | c :: rest =>
    if decide (c ≤ cur) then checkT3wBoostBranchBCutsAux n k allowEdmonds W_hi Fj hi cur rest
    else if decide (hi ≤ c) then checkT3wBoostBranchBSegQ n k allowEdmonds W_hi Fj cur hi
    else checkT3wBoostBranchBSegQ n k allowEdmonds W_hi Fj cur c &&
      checkT3wBoostBranchBCutsAux n k allowEdmonds W_hi Fj hi c rest

/-- Full Branch B (`k₀ ∉ C`) checker on `W_C ∈ [0, min xMax (W_hi - 1/2)]`. -/
def checkT3wBoostBranchBQ (n k : ℕ) (allowEdmonds : Bool) (W_hi xMax Fj : ℚ) (cuts : List ℚ) : Bool :=
  if decide (2 ≤ k ∧ k ≤ n ∧ 1 / 2 ≤ W_hi ∧ 0 ≤ Fj) then
    let hi : ℚ := min xMax (W_hi - 1 / 2)
    if decide (hi < 0) then true
    else checkT3wBoostBranchBCutsAux n k allowEdmonds W_hi Fj hi 0 cuts
  else false

/-- Unconditional boosted `T3w` checker (ZERO PDD / ZERO `dMax` needed!). -/
def checkT3wBoostQ (n k : ℕ) (allowEdmonds : Bool) (W_hi Fj : ℚ) (cuts : List ℚ) : Bool :=
  checkT3wBoostBranchAQ n k allowEdmonds W_hi Fj &&
  checkT3wBoostBranchBQ n k allowEdmonds W_hi (W_hi - 1 / 2) Fj cuts

/-- `ρ`-coupled boosted `T3w` checker (given `dCap` and `th2QuarticW M j W_hi Fj etaSq`). -/
def checkRhoT3wBoostEtaQ (n k j M dCap : ℕ) (allowEdmonds : Bool)
    (W_hi Fj etaSq : ℚ) (cuts : List ℚ) : Bool :=
  let th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  let rhoHi : ℚ := (dCap : ℚ) ^ 2 * th2
  decide (1 ≤ j ∧ 2 ≤ k ∧ k ≤ n ∧ 1 ≤ dCap ∧ 0 < M ∧ 1 / 2 ≤ W_hi ∧ 0 ≤ Fj ∧ 0 ≤ th2) &&
  (decide (rhoHi * W_hi < 1 / 2) || checkT3wBoostBranchAQ n k allowEdmonds W_hi Fj) &&
  checkT3wBoostBranchBQ n k allowEdmonds W_hi (rhoHi * W_hi) Fj cuts

/-- PDD-coupled boosted `ρ-T3w` checker (mirrors `checkStage2RhoT3wPddRowEtaQ`). -/
def checkRhoT3wBoostPddRowEtaQ (n k j M N_Q : ℕ) (facs : List (ℕ × ℕ)) (allowEdmonds : Bool)
    (W_hi Fj etaSq B0 : ℚ) (cuts : List ℚ) (row : Stage2RhoT3wPddRow) : Bool :=
  decide (2 ≤ row.Gp) &&
  checkPddLogCertQ k N_Q facs row.Gp B0 row.m_c row.k_c row.c_c row.d_c &&
  checkRhoT3wBoostEtaQ n k j M (row.Gp - 1) allowEdmonds W_hi Fj etaSq cuts

/-- Soundness of Branch A (`k₀ ∈ C`) against `rpp_closure_of_coloopLambda_boost`. -/
theorem branchA_boost_closed {n k : ℕ} {allowEdmonds : Bool}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {C : Finset (Fin n)} (hk_eq : C.card = k) (hk₀C : k₀ ∈ C)
    {W_hi Fj : ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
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
    (hchk : checkT3wBoostBranchAQ n k allowEdmonds W_hi Fj = true) :
    False := by
  unfold checkT3wBoostBranchAQ at hchk
  dsimp only at hchk
  split_ifs at hchk with hdom hpt hed
  · rcases decide_eq_true_eq.mp hdom with ⟨hk2, hkn, hWhi_half, hFj0⟩
    have hWhi_halfR : (1 / 2 : ℝ) ≤ (W_hi : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hWhi_half; push_cast at h; exact h
    have hWhi_pos : (0 : ℝ) < (W_hi : ℝ) := by linarith
    let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
      ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
       (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (Nat.cast_le.mpr (hmax i))⟩
    have hk₀_u : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
    have hWC_ge : (1 / 2 : ℝ) ≤ ∑ i ∈ C, rppWQuartic (u i) := by
      have h1 := Finset.single_le_sum (f := fun i => rppWQuartic (u i))
        (fun i _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le) hk₀C
      have h2 : rppWQuartic (u k₀) = 1 / 2 := by
        simp [hk₀_u, rppWQuartic, speedWeightQuartic, qdrtPos]; norm_num
      linarith
    have hW_pos : 0 < totalWQuartic u := lt_of_lt_of_le (by norm_num) (hWC_ge.trans
      (Finset.sum_le_univ_sum_of_nonneg fun i => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le))
    have hρ_ge : (1 / 2 : ℝ) / (W_hi : ℝ) ≤ classWeightShareQuartic u C := by
      unfold classWeightShareQuartic
      calc (1 / 2 : ℝ) / (W_hi : ℝ) ≤ (1 / 2 : ℝ) / totalWQuartic u :=
            div_le_div_of_nonneg_left (by norm_num) hW_pos hW_hi
        _ ≤ (∑ i ∈ C, rppWQuartic (u i)) / totalWQuartic u := div_le_div_of_nonneg_right hWC_ge hW_pos.le
    set oneM : ℝ := 1 - (1 / 2 : ℝ) / (W_hi : ℝ)
    have honeM : 0 ≤ oneM := by
      dsimp only [oneM]; rw [sub_nonneg, div_le_one hWhi_pos]; exact hWhi_halfR
    have hqEff : ∀ i ∈ C, speedWeightQuartic (u i) * (1 - classWeightShareQuartic u C) ≤ 2 * oneM := by
      intro i _
      have h1 : speedWeightQuartic (u i) ≤ 2 := speedWeightQuartic_le_qMax (hu i).2
      have h2 : 1 - classWeightShareQuartic u C ≤ oneM := by dsimp only [oneM]; linarith
      have h3 : 0 ≤ 1 - classWeightShareQuartic u C := by
        rw [sub_nonneg]; unfold classWeightShareQuartic; rw [div_le_one hW_pos]
        exact Finset.sum_le_univ_sum_of_nonneg fun s => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le
      exact (mul_le_mul_of_nonneg_right h1 h3).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    have hptR : (Fj : ℝ) * oneM ≤ 2 * (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr (decide_eq_true_eq.mp hpt)
      push_cast at h; dsimp only [oneM]; nlinarith
    have hgap_nn : 0 ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      linarith [one_div_le_one_div_of_le hpos (by linarith : (k : ℝ) + 1 ≤ (n : ℝ) + 1)]
    have hsq : (Real.sqrt (2 * oneM) * R) ^ 2 ≤ (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [hR_sq, hptR]
    have hle : Real.sqrt (2 * oneM) * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
      rw [hk_eq]
      nlinarith [sq_nonneg (Real.sqrt (2 * oneM) * R - (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1))),
        mul_nonneg (Real.sqrt_nonneg (2 * oneM)) hR0, hgap_nn]
    exact hnot_pt (2 * oneM) hqEff hle
  · rcases decide_eq_true_eq.mp hdom with ⟨hk2, hkn, hWhi_half, hFj0⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hed
    rcases hed with ⟨hallow, h2kg⟩
    have hWhi_halfR : (1 / 2 : ℝ) ≤ (W_hi : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hWhi_half; push_cast at h; exact h
    have hWhi_pos : (0 : ℝ) < (W_hi : ℝ) := by linarith
    let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
      ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
       (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax i)⟩
    have hk₀_u : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
    have hwk0 : rppWQuartic (u k₀) = 1 / 2 := by simp [hk₀_u, rppWQuartic, speedWeightQuartic, qdrtPos]; norm_num
    have hqk0 : speedWeightQuartic (u k₀) = 2 := by simp [hk₀_u, speedWeightQuartic, qdrtPos]; norm_num
    have hWC_ge : (1 / 2 : ℝ) ≤ ∑ i ∈ C, rppWQuartic (u i) := by
      have h1 := Finset.single_le_sum (f := fun i => rppWQuartic (u i))
        (fun i _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le) hk₀C
      linarith
    have hW_pos : 0 < totalWQuartic u := lt_of_lt_of_le (by norm_num) (hWC_ge.trans
      (Finset.sum_le_univ_sum_of_nonneg fun i => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le))
    have hρ_ge : (1 / 2 : ℝ) / (W_hi : ℝ) ≤ classWeightShareQuartic u C := by
      unfold classWeightShareQuartic
      calc (1 / 2 : ℝ) / (W_hi : ℝ) ≤ (1 / 2 : ℝ) / totalWQuartic u :=
            div_le_div_of_nonneg_left (by norm_num) hW_pos hW_hi
        _ ≤ (∑ i ∈ C, rppWQuartic (u i)) / totalWQuartic u := div_le_div_of_nonneg_right hWC_ge hW_pos.le
    rcases List.any_eq_true.mp hchk with ⟨ab, hab_mem, hab_ok⟩
    have htan_all : ∀ i ∈ C.erase k₀, speedWeightQuartic (u i) ≤ (ab.1 : ℝ) + (ab.2 : ℝ) * rppWQuartic (u i) :=
      fun i _ => (speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le).2.2
    have hb_pos : 0 < (ab.2 : ℝ) := (speedWeightQuartic_le_tangent_ab hab_mem (by norm_num : (0 : ℝ) ≤ 0)).2.1
    have hrem_w : ∑ i ∈ C.erase k₀, rppWQuartic (u i) ≤ max 0 ((W_hi : ℝ) - 1 / 2) := by
      have h1 : ∑ i ∈ C.erase k₀, rppWQuartic (u i) + rppWQuartic (u k₀) ≤ totalWQuartic u := by
        have hins := Finset.sum_insert (f := fun i => rppWQuartic (u i)) (Finset.notMem_erase k₀ C)
        rw [Finset.insert_erase hk₀C] at hins
        unfold totalWQuartic
        have hle := Finset.sum_le_univ_sum_of_nonneg (s := C) (f := fun i => rppWQuartic (u i))
          (fun i => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le)
        linarith
      exact le_max_of_le_right (by linarith)
    have hsum_q : ∑ i ∈ C, speedWeightQuartic (u i) ≤
        2 + ((k - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * max 0 ((W_hi : ℝ) - 1 / 2) := by
      rw [← Finset.add_sum_erase _ _ hk₀C, hqk0]
      have hcard_er : (C.erase k₀).card = k - 1 := by rw [Finset.card_erase_of_mem hk₀C, hk_eq]
      calc 2 + ∑ i ∈ C.erase k₀, speedWeightQuartic (u i)
          ≤ 2 + ∑ i ∈ C.erase k₀, ((ab.1 : ℝ) + (ab.2 : ℝ) * rppWQuartic (u i)) :=
            add_le_add le_rfl (Finset.sum_le_sum htan_all)
        _ = 2 + ((k - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * ∑ i ∈ C.erase k₀, rppWQuartic (u i) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hcard_er, nsmul_eq_mul, ← Finset.mul_sum]; ring
        _ ≤ 2 + ((k - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * max 0 ((W_hi : ℝ) - 1 / 2) := by
            linarith [mul_le_mul_of_nonneg_left hrem_w hb_pos.le]
    set oneM : ℝ := 1 - (1 / 2 : ℝ) / (W_hi : ℝ)
    have honeM : 0 ≤ oneM := by
      dsimp only [oneM]; rw [sub_nonneg, div_le_one hWhi_pos]; exact hWhi_halfR
    set qSumEff : ℝ := oneM * (2 + ((k - 1 : ℕ) : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * max 0 ((W_hi : ℝ) - 1 / 2))
    have hqSum_le : (1 - classWeightShareQuartic u C) * ∑ i ∈ C, speedWeightQuartic (u i) ≤ qSumEff := by
      have h1 : 1 - classWeightShareQuartic u C ≤ oneM := by dsimp only [oneM]; linarith
      have h2 : 0 ≤ ∑ i ∈ C, speedWeightQuartic (u i) := Finset.sum_nonneg fun i _ => (speedWeightQuartic_pos _).le
      exact (mul_le_mul_of_nonneg_right h1 h2).trans (mul_le_mul_of_nonneg_left hsum_q honeM)
    have hokR : (Fj : ℝ) * qSumEff ≤ (1 - 2 * (k : ℝ) * (1 / ((n : ℝ) + 1))) ^ 2 := by
      have h := Rat.cast_le (K := ℝ).mpr (decide_eq_true_eq.mp hab_ok)
      push_cast at h; dsimp only [qSumEff, oneM]; linarith
    have h2kgR : 2 * (k : ℝ) * (1 / ((n : ℝ) + 1)) < 1 := by
      have h := Rat.cast_lt (K := ℝ).mpr h2kg; push_cast at h; exact h
    have hqS_nn : 0 ≤ qSumEff := by
      have h0 : 0 ≤ (1 - classWeightShareQuartic u C) * ∑ i ∈ C, speedWeightQuartic (u i) := by
        refine mul_nonneg ?_ (Finset.sum_nonneg fun i _ => (speedWeightQuartic_pos _).le)
        rw [sub_nonneg]; unfold classWeightShareQuartic; rw [div_le_one hW_pos]
        exact Finset.sum_le_univ_sum_of_nonneg fun s => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le
      exact h0.trans hqSum_le
    have hsq : (2 * R * Real.sqrt qSumEff) ^ 2 ≤ (1 - 2 * (k : ℝ) * (1 / ((n : ℝ) + 1))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hqS_nn]
      nlinarith [hR_sq, hokR]
    have hle : 2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1 := by
      rw [hk_eq]
      nlinarith [sq_nonneg (2 * R * Real.sqrt qSumEff - (1 - 2 * (k : ℝ) * (1 / ((n : ℝ) + 1)))),
        mul_nonneg (by linarith : 0 ≤ 2 * R) (Real.sqrt_nonneg qSumEff), h2kgR]
    exact hnot_ed hallow qSumEff hqSum_le hle

/-- Soundness of a single Branch B segment `[lo, hi]` when `W_C ∈ [lo, hi]`. -/
private theorem branchB_seg_closed {n k : ℕ} {allowEdmonds : Bool}
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {C : Finset (Fin n)} (hk_eq : C.card = k)
    {W_hi Fj lo hi : ℚ} (hWhi_half : (1 / 2 : ℚ) ≤ W_hi) (hFj0 : 0 ≤ Fj)
    {R : ℝ} (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hlo : (lo : ℝ) ≤ ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
    (hhi : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (hi : ℝ))
    (hnot_pt : ∀ qEff : ℝ,
      (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
      ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hnot_ed : allowEdmonds = true →
      ∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1))
    (hchk : checkT3wBoostBranchBSegQ n k allowEdmonds W_hi Fj lo hi = true) :
    False := by
  unfold checkT3wBoostBranchBSegQ at hchk
  let u : Fin n → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
  have hu : ∀ i, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv i)) (Nat.cast_pos.mpr (hv k₀)),
     (div_le_one (Nat.cast_pos.mpr (hv k₀))).mpr (by exact_mod_cast hmax i)⟩
  set WC : ℝ := ∑ i ∈ C, rppWQuartic (u i)
  have hWC_nn : 0 ≤ WC := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le
  have hWhi_halfR : (1 / 2 : ℝ) ≤ (W_hi : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hWhi_half; push_cast at h; exact h
  have hWhi_pos : (0 : ℝ) < (W_hi : ℝ) := by linarith
  have hW_pos : 0 < totalWQuartic u := by
    unfold totalWQuartic
    have hk₀_u : u k₀ = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
    have h1 := Finset.single_le_sum (f := fun i => rppWQuartic (u i))
      (fun i _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le) (Finset.mem_univ k₀)
    have h2 : rppWQuartic (u k₀) = 1 / 2 := by simp [hk₀_u, rppWQuartic, speedWeightQuartic, qdrtPos]; norm_num
    linarith
  have h1m_le : 1 - classWeightShareQuartic u C ≤ 1 - (1 / (W_hi : ℝ)) * WC := by
    unfold classWeightShareQuartic
    have hdiv : WC / (W_hi : ℝ) ≤ WC / totalWQuartic u := div_le_div_of_nonneg_left hWC_nn hW_pos hW_hi
    linarith [show (1 / (W_hi : ℝ)) * WC = WC / (W_hi : ℝ) by ring]
  have h1m_nn : 0 ≤ 1 - classWeightShareQuartic u C := by
    rw [sub_nonneg]; unfold classWeightShareQuartic; rw [div_le_one hW_pos]
    exact Finset.sum_le_univ_sum_of_nonneg fun s => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le
  dsimp only at hchk
  split_ifs at hchk with hlt hpt hed
  · have : (hi : ℝ) < (lo : ℝ) := by exact_mod_cast decide_eq_true_eq.mp hlt
    linarith
  · rcases List.any_eq_true.mp hpt with ⟨ab, hab_mem, hab_ok⟩
    have hb_pos : 0 < (ab.2 : ℝ) := (speedWeightQuartic_le_tangent_ab hab_mem (by norm_num : (0 : ℝ) ≤ 0)).2.1
    have hq_quad := quad_le_of_checkQuadLeQ_boost hab_ok (by exact_mod_cast hFj0) hb_pos
      (by push_cast; positivity) hlo hhi
    set qEff : ℝ := ((ab.1 : ℝ) + (ab.2 : ℝ) * WC) * (1 - (1 / (W_hi : ℝ)) * WC)
    have hqEff : ∀ i ∈ C, speedWeightQuartic (u i) * (1 - classWeightShareQuartic u C) ≤ qEff := by
      intro i hiC
      have h1 : speedWeightQuartic (u i) ≤ (ab.1 : ℝ) + (ab.2 : ℝ) * rppWQuartic (u i) :=
        (speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le).2.2
      have hwi_le : rppWQuartic (u i) ≤ WC :=
        Finset.single_le_sum (fun s _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le) hiC
      have hqi_le : speedWeightQuartic (u i) ≤ (ab.1 : ℝ) + (ab.2 : ℝ) * WC := by
        linarith [mul_le_mul_of_nonneg_left hwi_le hb_pos.le]
      have h_ab_nn : 0 ≤ (ab.1 : ℝ) + (ab.2 : ℝ) * WC := (speedWeightQuartic_pos (u i)).le.trans hqi_le
      exact (mul_le_mul_of_nonneg_right hqi_le h1m_nn).trans (mul_le_mul_of_nonneg_left h1m_le h_ab_nn)
    have hqEff_nn : 0 ≤ qEff := by
      have hne : C.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨i0, hi0⟩
      exact (mul_nonneg (speedWeightQuartic_pos _).le h1m_nn).trans (hqEff i0 hi0)
    have hgap_nn : 0 ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      linarith [one_div_le_one_div_of_le hpos (by linarith : (k : ℝ) + 1 ≤ (n : ℝ) + 1)]
    have hq_quad' : (Fj : ℝ) * qEff ≤ 4 * (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
      push_cast at hq_quad; dsimp only [qEff]; nlinarith
    have hsq : (Real.sqrt qEff * R) ^ 2 ≤ (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hqEff_nn]; nlinarith [hR_sq, hq_quad']
    have hle : Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
      rw [hk_eq]
      nlinarith [sq_nonneg (Real.sqrt qEff * R - (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1))),
        mul_nonneg (Real.sqrt_nonneg qEff) hR0, hgap_nn]
    exact hnot_pt qEff hqEff hle
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hed
    rcases hed with ⟨hallow, h2kg⟩
    rcases List.any_eq_true.mp hchk with ⟨ab, hab_mem, hab_ok⟩
    have hb_pos : 0 < (ab.2 : ℝ) := (speedWeightQuartic_le_tangent_ab hab_mem (by norm_num : (0 : ℝ) ≤ 0)).2.1
    have hq_quad := quad_le_of_checkQuadLeQ_boost hab_ok (by exact_mod_cast hFj0) hb_pos
      (by push_cast; positivity) hlo hhi
    set qSumEff : ℝ := ((k : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * WC) * (1 - (1 / (W_hi : ℝ)) * WC)
    have hsum_q : ∑ i ∈ C, speedWeightQuartic (u i) ≤ (k : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * WC := by
      calc ∑ i ∈ C, speedWeightQuartic (u i)
          ≤ ∑ i ∈ C, ((ab.1 : ℝ) + (ab.2 : ℝ) * rppWQuartic (u i)) :=
            Finset.sum_le_sum fun i _ => (speedWeightQuartic_le_tangent_ab hab_mem (hu i).1.le).2.2
        _ = (k : ℝ) * (ab.1 : ℝ) + (ab.2 : ℝ) * WC := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hk_eq, nsmul_eq_mul, ← Finset.mul_sum]
    have hsum_nn : 0 ≤ ∑ i ∈ C, speedWeightQuartic (u i) := Finset.sum_nonneg fun i _ => (speedWeightQuartic_pos _).le
    have hqSum_le : (1 - classWeightShareQuartic u C) * ∑ i ∈ C, speedWeightQuartic (u i) ≤ qSumEff := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hsum_q h1m_nn).trans
        (mul_le_mul_of_nonneg_left h1m_le (hsum_nn.trans hsum_q))
    have hqS_nn : 0 ≤ qSumEff := (mul_nonneg h1m_nn hsum_nn).trans hqSum_le
    have h2kgR : 2 * (k : ℝ) * (1 / ((n : ℝ) + 1)) < 1 := by
      have h := Rat.cast_lt (K := ℝ).mpr h2kg; push_cast at h; exact h
    have hq_quad' : (Fj : ℝ) * qSumEff ≤ (1 - 2 * (k : ℝ) * (1 / ((n : ℝ) + 1))) ^ 2 := by
      push_cast at hq_quad; dsimp only [qSumEff]; linarith
    have hsq : (2 * R * Real.sqrt qSumEff) ^ 2 ≤ (1 - 2 * (k : ℝ) * (1 / ((n : ℝ) + 1))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hqS_nn]; nlinarith [hR_sq, hq_quad']
    have hle : 2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1 := by
      rw [hk_eq]
      nlinarith [sq_nonneg (2 * R * Real.sqrt qSumEff - (1 - 2 * (k : ℝ) * (1 / ((n : ℝ) + 1)))),
        mul_nonneg (by linarith : 0 ≤ 2 * R) (Real.sqrt_nonneg qSumEff), h2kgR]
    exact hnot_ed hallow qSumEff hqSum_le hle

private theorem branchB_cuts_closed {n k : ℕ} {allowEdmonds : Bool}
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {C : Finset (Fin n)} (hk_eq : C.card = k)
    {W_hi Fj hi : ℚ} (hWhi_half : (1 / 2 : ℚ) ≤ W_hi) (hFj0 : 0 ≤ Fj)
    {R : ℝ} (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hnot_pt : ∀ qEff : ℝ,
      (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
      ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hnot_ed : allowEdmonds = true →
      ∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1)) :
    ∀ (cuts : List ℚ) (cur : ℚ),
      (cur : ℝ) ≤ ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) →
      ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (hi : ℝ) →
      checkT3wBoostBranchBCutsAux n k allowEdmonds W_hi Fj hi cur cuts = true →
      False
  | [], cur, hlo, hhi, hchk =>
    branchB_seg_closed hk2 hkn hv k₀ hmax hk_eq hWhi_half hFj0 hR0 hR_sq hW_hi hlo hhi hnot_pt hnot_ed hchk
  | c :: rest, cur, hlo, hhi, hchk => by
    unfold checkT3wBoostBranchBCutsAux at hchk
    split_ifs at hchk with hc1 hc2
    · exact branchB_cuts_closed hk2 hkn hv k₀ hmax hk_eq hWhi_half hFj0 hR0 hR_sq hW_hi hnot_pt hnot_ed rest cur hlo hhi hchk
    · exact branchB_seg_closed hk2 hkn hv k₀ hmax hk_eq hWhi_half hFj0 hR0 hR_sq hW_hi hlo hhi hnot_pt hnot_ed hchk
    · simp only [Bool.and_eq_true] at hchk
      rcases le_or_gt (∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ))) (c : ℝ) with hle | hgt
      · exact branchB_seg_closed hk2 hkn hv k₀ hmax hk_eq hWhi_half hFj0 hR0 hR_sq hW_hi hlo hle hnot_pt hnot_ed hchk.1
      · exact branchB_cuts_closed hk2 hkn hv k₀ hmax hk_eq hWhi_half hFj0 hR0 hR_sq hW_hi hnot_pt hnot_ed rest c hgt.le hhi hchk.2

/-- Soundness of Branch B (`k₀ ∉ C`, `W_C ≤ xMax`) against `rpp_closure_of_coloopLambda_boost`. -/
theorem branchB_boost_closed {n k : ℕ} {allowEdmonds : Bool}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {C : Finset (Fin n)} (hk_eq : C.card = k) (hk₀C : k₀ ∉ C)
    {W_hi xMax Fj : ℚ} {cuts : List ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hxMax : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (xMax : ℝ))
    (hnot_pt : ∀ qEff : ℝ,
      (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ qEff) →
      ¬ (Real.sqrt qEff * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)))
    (hnot_ed : allowEdmonds = true →
      ∀ qSumEff : ℝ,
        (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
          (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
        ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1))
    (hchk : checkT3wBoostBranchBQ n k allowEdmonds W_hi xMax Fj cuts = true) :
    False := by
  unfold checkT3wBoostBranchBQ at hchk
  dsimp only at hchk
  split_ifs at hchk with hdom hneg
  · rcases decide_eq_true_eq.mp hdom with ⟨hk2, hkn, hWhi_half, hFj0⟩
    have hWC_nn : (0 : ℝ) ≤ ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) :=
      Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le
    have hWC_le_sub : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ) - 1 / 2 := by
      have hk₀_u : (v k₀ : ℝ) / (v k₀ : ℝ) = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
      have hwk0 : rppWQuartic ((v k₀ : ℝ) / (v k₀ : ℝ)) = 1 / 2 := by
        simp [hk₀_u, rppWQuartic, speedWeightQuartic, qdrtPos]; norm_num
      have h1 : rppWQuartic ((v k₀ : ℝ) / (v k₀ : ℝ)) + ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤
          totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) := by
        have hins := Finset.sum_insert (f := fun i => rppWQuartic ((v i : ℝ) / (v k₀ : ℝ))) hk₀C
        rw [← hins]; unfold totalWQuartic
        exact Finset.sum_le_univ_sum_of_nonneg fun i => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le
      linarith
    have hhi : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ ((min xMax (W_hi - 1 / 2) : ℚ) : ℝ) := by
      push_cast; exact le_min hxMax hWC_le_sub
    have hnegR : ((min xMax (W_hi - 1 / 2) : ℚ) : ℝ) < 0 := by
      have h := Rat.cast_lt (K := ℝ).mpr (decide_eq_true_eq.mp hneg)
      rw [Rat.cast_zero] at h; exact h
    linarith
  · rcases decide_eq_true_eq.mp hdom with ⟨hk2, hkn, hWhi_half, hFj0⟩
    have hWC_nn : ((0 : ℚ) : ℝ) ≤ ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) := by
      rw [Rat.cast_zero]
      exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le
    have hWC_le_sub : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ) - 1 / 2 := by
      have hk₀_u : (v k₀ : ℝ) / (v k₀ : ℝ) = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
      have hwk0 : rppWQuartic ((v k₀ : ℝ) / (v k₀ : ℝ)) = 1 / 2 := by
        simp [hk₀_u, rppWQuartic, speedWeightQuartic, qdrtPos]; norm_num
      have h1 : rppWQuartic ((v k₀ : ℝ) / (v k₀ : ℝ)) + ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤
          totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) := by
        have hins := Finset.sum_insert (f := fun i => rppWQuartic ((v i : ℝ) / (v k₀ : ℝ))) hk₀C
        rw [← hins]; unfold totalWQuartic
        exact Finset.sum_le_univ_sum_of_nonneg fun i => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le
      linarith
    have hhi : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ ((min xMax (W_hi - 1 / 2) : ℚ) : ℝ) := by
      push_cast; exact le_min hxMax hWC_le_sub
    exact branchB_cuts_closed hk2 hkn hv k₀ hmax hk_eq hWhi_half hFj0 hR0 hR_sq hW_hi
      hnot_pt hnot_ed cuts 0 hWC_nn hhi hchk

/-- Soundness of unconditional `checkT3wBoostQ` (exhaustively splits `k₀ ∈ C` vs `k₀ ∉ C`). -/
theorem t3wBoost_closed {n k : ℕ} {allowEdmonds : Bool}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {C : Finset (Fin n)} (hk_eq : C.card = k)
    {W_hi Fj : ℚ} {cuts : List ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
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
    (hchk : checkT3wBoostQ n k allowEdmonds W_hi Fj cuts = true) :
    False := by
  unfold checkT3wBoostQ at hchk
  simp only [Bool.and_eq_true] at hchk
  by_cases hk₀C : k₀ ∈ C
  · exact branchA_boost_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hnot_pt hnot_ed hchk.1
  · have hWC_le : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ ((W_hi - 1 / 2 : ℚ) : ℝ) := by
      have hk₀_u : (v k₀ : ℝ) / (v k₀ : ℝ) = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
      have hwk0 : rppWQuartic ((v k₀ : ℝ) / (v k₀ : ℝ)) = 1 / 2 := by
        simp [hk₀_u, rppWQuartic, speedWeightQuartic, qdrtPos]; norm_num
      have h1 : rppWQuartic ((v k₀ : ℝ) / (v k₀ : ℝ)) + ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤
          totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) := by
        have hins := Finset.sum_insert (f := fun i => rppWQuartic ((v i : ℝ) / (v k₀ : ℝ))) hk₀C
        rw [← hins]; unfold totalWQuartic
        exact Finset.sum_le_univ_sum_of_nonneg fun i => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le
      push_cast; linarith
    exact branchB_boost_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hWC_le hnot_pt hnot_ed hchk.2

/-- Soundness of `ρ`-coupled `checkRhoT3wBoostEtaQ`. -/
theorem rhoT3wBoost_eta_closed {n k j M dCap : ℕ} {allowEdmonds : Bool}
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {C : Finset (Fin n)} (hk_eq : C.card = k)
    {W_hi Fj etaSq : ℚ} {cuts : List ℚ} {R : ℝ} (hR0 : 0 ≤ R) (hR_sq : R ^ 2 ≤ (Fj : ℝ) / 4)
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
    (hchk : checkRhoT3wBoostEtaQ n k j M dCap allowEdmonds W_hi Fj etaSq cuts = true) :
    False := by
  unfold checkRhoT3wBoostEtaQ at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨_, _, _, _, _, hWhi_half, _, hth_nnQ⟩, hbrA⟩, hbrB⟩
  set th2 : ℚ := th2QuarticW M j W_hi Fj etaSq
  set rhoHi : ℚ := (dCap : ℚ) ^ 2 * th2
  have hth_nn : (0 : ℝ) ≤ (th2 : ℝ) := by exact_mod_cast hth_nnQ
  have hd_sq : ((C.gcd v : ℕ) : ℝ) ^ 2 ≤ (dCap : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd_le) 2
  have hρ_le : classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤ (rhoHi : ℝ) := by
    dsimp only [rhoHi]; push_cast
    exact hshare.trans (mul_le_mul_of_nonneg_right hd_sq hth_nn)
  have hW_pos : 0 < totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) := by
    unfold totalWQuartic
    have hk₀_u : (v k₀ : ℝ) / (v k₀ : ℝ) = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
    have h1 := Finset.single_le_sum (f := fun i => rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
      (fun i _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le) (Finset.mem_univ k₀)
    have h2 : rppWQuartic ((v k₀ : ℝ) / (v k₀ : ℝ)) = 1 / 2 := by
      simp [hk₀_u, rppWQuartic, speedWeightQuartic, qdrtPos]; norm_num
    linarith
  have hWC_le : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ ((rhoHi * W_hi : ℚ) : ℝ) := by
    have h1 : ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) =
        classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C *
          totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) := by
      unfold classWeightShareQuartic; exact (div_mul_cancel₀ _ hW_pos.ne').symm
    have hρ_nn : 0 ≤ (rhoHi : ℝ) := by dsimp only [rhoHi]; push_cast; positivity
    push_cast
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hρ_le hW_pos.le).trans (mul_le_mul_of_nonneg_left hW_hi hρ_nn)
  by_cases hk₀C : k₀ ∈ C
  · rcases hbrA with hlt_half | hA_ok
    · have hWC_ge : (1 / 2 : ℝ) ≤ ∑ i ∈ C, rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)) := by
        have hk₀_u : (v k₀ : ℝ) / (v k₀ : ℝ) = 1 := div_self (Nat.cast_pos.mpr (hv k₀)).ne'
        have h1 := Finset.single_le_sum (f := fun i => rppWQuartic ((v i : ℝ) / (v k₀ : ℝ)))
          (fun i _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le) hk₀C
        have h2 : rppWQuartic ((v k₀ : ℝ) / (v k₀ : ℝ)) = 1 / 2 := by
          simp [hk₀_u, rppWQuartic, speedWeightQuartic, qdrtPos]; norm_num
        linarith
      have hltR : ((rhoHi * W_hi : ℚ) : ℝ) < 1 / 2 := by
        have h := Rat.cast_lt (K := ℝ).mpr hlt_half
        rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at h; exact h
      linarith
    · exact branchA_boost_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hnot_pt hnot_ed hA_ok
  · exact branchB_boost_closed hv k₀ hmax hk_eq hk₀C hR0 hR_sq hW_hi hWC_le hnot_pt hnot_ed hbrB

end BoostedT3wCheckers

/-! ## §4  Composable `BoostedShardedRound` + Bridge to Frozen `QuarticN2Kernel` -/

section BoostedShardedLadder

/-- Stage-2 witness for boosted ignition rounds: wraps `QuarticStage2WitnessIgnition` (using
`subsetDmaxTableN2` for `dmax` variants) PLUS our 100%-sound `Thm1_T3w` boosted witnesses! -/
inductive QuarticStage2WitnessBoost where
  | ign (w : QuarticStage2WitnessIgnition)
  | t3wBoost (cuts : List ℚ)
  | rhoT3wBoostDmax (M_th2 : ℕ) (cuts : List ℚ)
  | rhoT3wBoostPdd (M_th2 : ℕ) (cuts : List ℚ) (row : Stage2RhoT3wPddRow)
  deriving DecidableEq, Repr

/-- Pure-rational checker for `QuarticStage2WitnessBoost` (`allowEdmonds := decide (sMax < j)`). -/
def QuarticStage2WitnessBoost.check (mode : QuarticPoolMode) (n k r m j dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ))) :
    QuarticStage2WitnessBoost → Bool
  | .ign (.dmax M_th2 row) =>
    decide (0 < M_th2 ∧ 11 ≤ n ∧ n ≤ 20 ∧ 1 ≤ k ∧ k ≤ n ∧
      n - k < (subsetDmaxTableN2 n).length ∧ 0 < pPrevNat ∧
      (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ row.lamHi * (pPrevNat : ℚ)) &&
    checkStage2LagrangeDmaxRowEtaQ n k r j M_th2 ((subsetDmaxTableN2 n).getD (n - k) 1)
      W_lo W_hi Fj (mode.etaSq j) B_lower row
  | .ign (.rhoT3wDmax M_th2) =>
    decide (11 ≤ n ∧ n ≤ 20 ∧ n - k < (subsetDmaxTableN2 n).length) &&
    checkStage2RhoT3wEtaQ n k j M_th2 ((subsetDmaxTableN2 n).getD (n - k) 1)
      W_hi Fj (mode.etaSq j)
  | .ign (.wComplDmax M_th2) =>
    decide (11 ≤ n ∧ n ≤ 20 ∧ n - k < (subsetDmaxTableN2 n).length) &&
    checkStage2WComplEtaQ n k j M_th2 ((subsetDmaxTableN2 n).getD (n - k) 1)
      W_lo W_hi Fj (mode.etaSq j)
  | .ign (.pddLadder M_th2 row) =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      let topOk : Bool := match row.topPdd with
        | none => decide (11 ≤ n ∧ n ≤ 20 ∧ 1 ≤ k ∧ k ≤ n ∧
            n - k < (subsetDmaxTableN2 n).length ∧
            row.gTop = (subsetDmaxTableN2 n).getD (n - k) 1 + 1)
        | some (mT, kT, cT, dT) => checkPddLogCertQ k N_Q facs row.gTop B0 mT kT cT dT
      decide (0 < M_th2 ∧ 0 < pPrevNat) &&
      row.buckets.all (fun b => decide ((dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ b.lamHi * (pPrevNat : ℚ))) &&
      decide (2 ≤ k ∧ 2 ≤ row.gTop) && topOk &&
      checkPddLadderBucketsEtaQ n k r j M_th2 N_Q facs W_lo W_hi Fj (mode.etaSq j) B_lower 1 row.gTop row.buckets
  | .ign w => w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower pddCtx
  | .t3wBoost cuts =>
    checkT3wBoostQ n k (decide (sMax < j)) W_hi Fj cuts
  | .rhoT3wBoostDmax M_th2 cuts =>
    decide (11 ≤ n ∧ n ≤ 20 ∧ n - k < (subsetDmaxTableN2 n).length) &&
    checkRhoT3wBoostEtaQ n k j M_th2 ((subsetDmaxTableN2 n).getD (n - k) 1)
      (decide (sMax < j)) W_hi Fj (mode.etaSq j) cuts
  | .rhoT3wBoostPdd M_th2 cuts row =>
    match pddCtx with
    | none => false
    | some (N_Q, facs) =>
      checkRhoT3wBoostPddRowEtaQ n k j M_th2 N_Q facs (decide (sMax < j))
        W_hi Fj (mode.etaSq j) B0 cuts row

structure QuarticLevelAdvanceBoost where
  jIdx : ℕ
  rppIdx : ℕ
  s2Certs : List (ℕ × QuarticStage2WitnessBoost)
  deriving DecidableEq, Repr

def checkQuarticLevelAdvanceBoost (mode : QuarticPoolMode) (n r m dCell sMax pPrevNat : ℕ)
    (W_lo W_hi Fj B0 B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppEntryIgnition) (adv : QuarticLevelAdvanceBoost) : Bool :=
  let j := adv.jIdx + 1
  let kMax := if sMax < j then n - j - 1 else n - j
  match rppTable[adv.rppIdx]? with
  | none => false
  | some rpp =>
    decide (rpp.j = j ∧ sMax ≤ rpp.sMax ∧ 0 ≤ Fj ∧ Fj ≤ 4 * rpp.r_rad ^ 2) &&
    (List.range (kMax - 1)).all fun off =>
      let k := off + 2
      checkT3wFjClosedQ n k Fj ||
      match adv.s2Certs.find? (fun p => p.1 == k) with
      | none => false
      | some (_, w) => w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower pddCtx

structure QuarticStageStepBoost where
  next : QuarticStageRow
  advances : List QuarticLevelAdvanceBoost
  deriving DecidableEq, Repr

structure QuarticLadderRoundBoost where
  B_mid : ℚ
  steps : List QuarticStageStepBoost
  deriving DecidableEq, Repr

structure QuarticCellChainBoostCert where
  mode : QuarticPoolMode
  r : ℕ
  a : ℕ
  dCell : ℕ
  sMax : ℕ
  hwIdx : ℕ
  initStage : QuarticStageRow
  rounds : List QuarticLadderRoundBoost := []
  steps : List QuarticStageStepBoost
  deriving DecidableEq, Repr

def checkQuarticStageStepBoost (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppEntryIgnition) (curr : QuarticStageRow)
    (step : QuarticStageStepBoost) : Bool :=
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
      checkQuarticLevelAdvanceBoost mode n r m dCell sMax pPrevNat W_lo W_hi fNext B0 B_lower
        pddCtx rppTable adv

def checkQuarticStageStepsBoost (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi bPrior B_end B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppEntryIgnition) (curr : QuarticStageRow) :
    List QuarticStageStepBoost → Bool
  | [] => decide (curr.B_stage ≤ B_end)
  | step :: rest =>
    checkQuarticStageStepBoost mode n r m dCell sMax X W_lo W_hi bPrior B_lower pddCtx rppTable curr step &&
    checkQuarticStageStepsBoost mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower pddCtx rppTable
      step.next rest

def checkQuarticLadderRoundsBoost (mode : QuarticPoolMode) (n r m dCell sMax : ℕ)
    (X W_lo W_hi B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (rppTable : List QuarticRppEntryIgnition) (initStage : QuarticStageRow)
    (finalSteps : List QuarticStageStepBoost) (bPrior : ℚ) : List QuarticLadderRoundBoost → Bool
  | [] =>
    checkQuarticStageStepsBoost mode n r m dCell sMax X W_lo W_hi bPrior B_scen B_lower pddCtx
      rppTable initStage finalSteps
  | rd :: rest =>
    checkQuarticStageStepsBoost mode n r m dCell sMax X W_lo W_hi bPrior rd.B_mid rd.B_mid pddCtx
      rppTable initStage rd.steps &&
    checkQuarticLadderRoundsBoost mode n r m dCell sMax X W_lo W_hi B_scen B_lower pddCtx
      rppTable initStage finalSteps (min bPrior rd.B_mid) rest

def checkQuarticCellChainBoost (n : ℕ) (W_lo W_hi : ℚ) (bPrior : Option ℚ)
    (B_scen B_lower : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hwTable : List QuarticHWEntryIgnition) (rppTable : List QuarticRppEntryIgnition)
    (c : QuarticCellChainBoostCert) : Bool :=
  let m := n - 1 - c.r
  let bPrior0 := effBPrior bPrior c.initStage.B_stage
  match hwTable[c.hwIdx]? with
  | none => false
  | some hw =>
    decide (1 ≤ c.r ∧ c.r ≤ n - 2 ∧ 0 < m ∧ m + c.r = n - 1 ∧
      hw.r = c.r ∧ c.initStage.row.r = c.r ∧ c.initStage.row.m = m ∧
      0 < c.initStage.row.X ∧
      4 * (n : ℚ) ^ 2 * (c.dCell : ℚ) ≤ c.initStage.row.X * hw.H_val) &&
    c.mode.checkCellRow n c.initStage.B_stage c.initStage.row &&
    (List.range m).all (fun jIdx =>
      decide (c.initStage.row.Fs.getD jIdx 0 ≤
        ((20 : ℚ) / 27) * Staged.flagFdelta n (jIdx + 1) 0)) &&
    checkQuarticLadderRoundsBoost c.mode n c.r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
      B_scen B_lower pddCtx rppTable c.initStage c.steps bPrior0 c.rounds

structure WIntervalChainBoost where
  lo : ℚ
  hi : ℚ
  hwTable : List QuarticHWEntryIgnition
  rppTable : List QuarticRppEntryIgnition
  cells : List QuarticCellChainBoostCert
  overflowCell : QuarticCellChainBoostCert
  deriving DecidableEq, Repr

def checkCapCoverBoost (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ) (iv : WIntervalChainBoost) : Bool :=
  decide (cap 0 0 = 0 ∧ 1 ≤ r_hi ∧ r_hi ≤ n - 2) &&
  (List.range r_hi).all (fun rIdx =>
    let r := rIdx + 1
    (List.range (n - r)).all fun aOff =>
      let a := r + 1 + aOff
      let d := cap r a
      decide (d = 0) ||
      iv.cells.any fun c => decide (c.r = r ∧ d ≤ c.dCell ∧ n - a ≤ c.sMax)) &&
  decide (iv.overflowCell.r = r_hi ∧ (maxOddLe n) ^ r_hi ≤ iv.overflowCell.dCell ∧
    n - 1 - r_hi ≤ iv.overflowCell.sMax)

def checkWIntervalChainBoost (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ)
    (tailLeCtx tailGeCtx : Option (ℕ × ℚ)) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (iv : WIntervalChainBoost) : Bool :=
  decide (0 < iv.lo ∧ iv.lo ≤ iv.hi) &&
  iv.hwTable.all (QuarticHWEntryIgnition.check n iv.lo iv.hi tailLeCtx) &&
  iv.rppTable.all (QuarticRppEntryIgnition.check n iv.lo iv.hi tailGeCtx) &&
  checkCapCoverBoost n r_hi cap iv &&
  iv.cells.all (checkQuarticCellChainBoost n iv.lo iv.hi bPrior B_scen B_lower pddCtx iv.hwTable iv.rppTable) &&
  checkQuarticCellChainBoost n iv.lo iv.hi bPrior B_scen B_lower pddCtx iv.hwTable iv.rppTable iv.overflowCell

structure WRegionBoost where
  lo : ℚ
  hi : ℚ
  chains : List WIntervalChainBoost
  deriving DecidableEq, Repr

def checkWRegionBoost (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_lower : ℚ)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (reg : WRegionBoost) : Bool :=
  checkWSubCoverQ reg.lo reg.hi (reg.chains.map fun iv => (iv.lo, iv.hi)) &&
  reg.chains.all (checkWIntervalChainBoost n r_hi cap bPrior B_scen B_lower none none pddCtx)

structure BoostedShard where
  regions : List WRegionBoost
  deriving DecidableEq, Repr

def BoostedShard.check (n r_hi : ℕ) (cap : ℕ → ℕ → ℕ)
    (bPrior : Option ℚ) (B_scen B_round : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (sh : BoostedShard) : Bool :=
  sh.regions.all (checkWRegionBoost n r_hi cap bPrior B_scen B_round pddCtx)

structure BoostedShardedRound where
  r_hi : ℕ
  B_scen : ℚ
  B_round : ℚ
  shards : List BoostedShard
  deriving DecidableEq, Repr

def BoostedShardedRound.allRegions (rd : BoostedShardedRound) : List WRegionBoost :=
  rd.shards.flatMap (·.regions)

def BoostedShardedRoundValid (n : ℕ) (cap : ℕ → ℕ → ℕ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (bPrior : Option ℚ) (rd : BoostedShardedRound) : Prop :=
  1 ≤ rd.r_hi ∧ rd.r_hi ≤ n - 2 ∧ rd.B_scen ≤ rd.B_round ∧
  checkWCoverQuartic n (rd.allRegions.map fun reg => (reg.lo, reg.hi)) = true ∧
  ∀ sh ∈ rd.shards, sh.check n rd.r_hi cap bPrior rd.B_scen rd.B_round pddCtx = true

def BoostedLadderValid (n : ℕ) (cap : ℕ → ℕ → ℕ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (B_ign : ℚ) : Option ℚ → List BoostedShardedRound → Prop
  | none, [] => False
  | some bPrior, [] => bPrior ≤ B_ign
  | bPrior, rd :: rest =>
    BoostedShardedRoundValid n cap pddCtx bPrior rd ∧
    BoostedLadderValid n cap pddCtx B_ign (some rd.B_round) rest

/-! ### §4.1  PDD Monotonicity Transfer for `BoostedLadderValid` -/

private theorem checkPddLogCertQ_mono_b {k N1 N2 gVal m_c k_c c_c d_c : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {bThresh : ℚ}
    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkPddLogCertQ k N1 facs1 gVal bThresh m_c k_c c_c d_c = true) :
    checkPddLogCertQ k N2 facs2 gVal bThresh m_c k_c c_c d_c = true := by
  unfold checkPddLogCertQ at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨hk, hg, hd, hpos⟩, hB⟩, hlt⟩
  have hpdd_le : gVal ^ (k - 1) * N1 * pddBonusList facs1 k ≤
      gVal ^ (k - 1) * N2 * pddBonusList facs2 k := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (gVal ^ (k - 1)) hle
  refine ⟨⟨⟨hk, hg, hd, lt_of_lt_of_le hpos hpdd_le⟩, hB⟩, ?_⟩
  exact lt_of_lt_of_le hlt (by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (5000000000 ^ m_c * (c_c + d_c) ^ k_c) hpdd_le)

private theorem checkStage2LagrangePddRowEtaQ_mono_b {n k r j M N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj etaSq B0 B_tgt : ℚ} {row : Stage2LagrangePddRow}
    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkStage2LagrangePddRowEtaQ n k r j M N1 facs1 W_lo W_hi Fj etaSq B0 B_tgt row = true) :
    checkStage2LagrangePddRowEtaQ n k r j M N2 facs2 W_lo W_hi Fj etaSq B0 B_tgt row = true := by
  unfold checkStage2LagrangePddRowEtaQ at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨hk, hGp, hdc, hpos, hth, hlag, hlam⟩, hB0⟩, hlt⟩, hsp⟩, huc⟩
  have hpdd_le : row.Gp ^ (k - 1) * N1 * pddBonusList facs1 k ≤
      row.Gp ^ (k - 1) * N2 * pddBonusList facs2 k := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (row.Gp ^ (k - 1)) hle
  refine ⟨⟨⟨⟨⟨hk, hGp, hdc, lt_of_lt_of_le hpos hpdd_le, hth, hlag, hlam⟩, hB0⟩, ?_⟩, hsp⟩, huc⟩
  exact lt_of_lt_of_le hlt (by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (5000000000 ^ row.m_c * (row.c_c + row.d_c) ^ row.k_c) hpdd_le)

private theorem checkPddLadderBucketsEtaQ_mono_b {n k r j M N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj etaSq B_lower : ℚ}
    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {curD gTop : ℕ} {bs : List Stage2LagrangePddBucket},
      checkPddLadderBucketsEtaQ n k r j M N1 facs1 W_lo W_hi Fj etaSq B_lower curD gTop bs = true →
      checkPddLadderBucketsEtaQ n k r j M N2 facs2 W_lo W_hi Fj etaSq B_lower curD gTop bs = true
  | _, _, [], h => h
  | curD, gTop, b :: rest, h => by
    unfold checkPddLadderBucketsEtaQ at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    rcases h with ⟨⟨⟨⟨h1, hpdd⟩, hsp⟩, huc⟩, hrest⟩
    refine ⟨⟨⟨⟨h1, ?_⟩, hsp⟩, huc⟩, checkPddLadderBucketsEtaQ_mono_b hle hrest⟩
    split_ifs at hpdd ⊢ with hd1
    · exact hpdd
    · exact checkPddLogCertQ_mono_b hle hpdd

private theorem witness_boost_check_mono {mode : QuarticPoolMode} {n k r m j dCell sMax pPrevNat N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {W_lo W_hi Fj B0 B_lower : ℚ} {w : QuarticStage2WitnessBoost}
    (hle : N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N1, facs1)) = true) :
    w.check mode n k r m j dCell sMax pPrevNat W_lo W_hi Fj B0 B_lower (some (N2, facs2)) = true := by
  cases w with
  | ign w0 =>
    cases w0 with
    | dmax M row => exact h
    | rhoT3wDmax M => exact h
    | wComplDmax M => exact h
    | coloopComplement => exact h
    | pdd M row =>
      unfold QuarticStage2WitnessBoost.check QuarticStage2WitnessIgnition.check at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, checkStage2LagrangePddRowEtaQ_mono_b hle h.2⟩
    | rhoT3wPdd M row =>
      unfold QuarticStage2WitnessBoost.check QuarticStage2WitnessIgnition.check checkStage2RhoT3wPddRowEtaQ at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, checkPddLogCertQ_mono_b hle h.1.2⟩, h.2⟩
    | wComplPdd M row =>
      unfold QuarticStage2WitnessBoost.check QuarticStage2WitnessIgnition.check checkStage2WComplPddRowEtaQ at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, checkPddLogCertQ_mono_b hle h.1.2⟩, h.2⟩
    | pddLadder M row =>
      unfold QuarticStage2WitnessBoost.check at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, htop⟩, hbk⟩
      refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩, checkPddLadderBucketsEtaQ_mono_b hle hbk⟩
      cases htp : row.topPdd with
      | none => simpa [htp] using htop
      | some t =>
        rcases t with ⟨mT, kT, cT, dT⟩
        simpa [htp] using checkPddLogCertQ_mono_b hle (by simpa [htp] using htop)
  | t3wBoost cuts => exact h
  | rhoT3wBoostDmax M cuts => exact h
  | rhoT3wBoostPdd M cuts row =>
    unfold QuarticStage2WitnessBoost.check checkRhoT3wBoostPddRowEtaQ at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, checkPddLogCertQ_mono_b hle h.1.2⟩, h.2⟩

private theorem checkStageStepsBoost_mono {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {X W_lo W_hi bPrior B_end B_lower : ℚ}
    {rppTable : List QuarticRppEntryIgnition}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {curr : QuarticStageRow} {steps : List QuarticStageStepBoost},
      checkQuarticStageStepsBoost mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        (some (N1, facs1)) rppTable curr steps = true →
      checkQuarticStageStepsBoost mode n r m dCell sMax X W_lo W_hi bPrior B_end B_lower
        (some (N2, facs2)) rppTable curr steps = true
  | _, [], h => h
  | curr, step :: rest, h => by
    unfold checkQuarticStageStepsBoost at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, checkStageStepsBoost_mono hle h.2⟩
    have hs := h.1
    unfold checkQuarticStageStepBoost at hs ⊢
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hs ⊢
    refine ⟨hs.1, fun jIdx hj => ?_⟩
    have hc := hs.2 jIdx hj
    simp only [Bool.or_eq_true] at hc ⊢
    rcases hc with h1 | h2
    · exact Or.inl h1
    · right
      cases hfind : step.advances.find? (fun a => a.jIdx == jIdx) with
      | none => simp [hfind] at h2
      | some adv =>
        simp only [hfind, Bool.and_eq_true] at h2 ⊢
        refine ⟨h2.1, ?_⟩
        have ha := h2.2
        unfold checkQuarticLevelAdvanceBoost at ha ⊢
        cases hrpp : rppTable[adv.rppIdx]? with
        | none => simp [hrpp] at ha
        | some rpp =>
          simp only [hrpp, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ha ⊢
          refine ⟨ha.1, fun off hoff => ?_⟩
          have hk := ha.2 off hoff
          simp only [Bool.or_eq_true] at hk ⊢
          rcases hk with ht | hw
          · exact Or.inl ht
          · right
            cases hwf : adv.s2Certs.find? (fun p => p.1 == off + 2) with
            | none => simp [hwf] at hw
            | some pw => exact witness_boost_check_mono (hle (off + 2)) (by simpa [hwf] using hw)

private theorem checkLadderRoundsBoost_mono {mode : QuarticPoolMode} {n r m dCell sMax N1 N2 : ℕ}
    {facs1 facs2 : List (ℕ × ℕ)} {X W_lo W_hi B_scen B_lower : ℚ}
    {rppTable : List QuarticRppEntryIgnition} {initStage : QuarticStageRow}
    {finalSteps : List QuarticStageStepBoost}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k) :
    ∀ {bPrior : ℚ} {rounds : List QuarticLadderRoundBoost},
      checkQuarticLadderRoundsBoost mode n r m dCell sMax X W_lo W_hi B_scen B_lower
        (some (N1, facs1)) rppTable initStage finalSteps bPrior rounds = true →
      checkQuarticLadderRoundsBoost mode n r m dCell sMax X W_lo W_hi B_scen B_lower
        (some (N2, facs2)) rppTable initStage finalSteps bPrior rounds = true
  | _, [], h => checkStageStepsBoost_mono hle h
  | bPrior, rd :: rest, h => by
    unfold checkQuarticLadderRoundsBoost at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨checkStageStepsBoost_mono hle h.1, checkLadderRoundsBoost_mono hle h.2⟩

private theorem checkCellChainBoost_mono {n N1 N2 : ℕ} {facs1 facs2 : List (ℕ × ℕ)}
    {W_lo W_hi : ℚ} {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppEntryIgnition}
    {c : QuarticCellChainBoostCert}
    (hle : ∀ k, N1 * pddBonusList facs1 k ≤ N2 * pddBonusList facs2 k)
    (h : checkQuarticCellChainBoost n W_lo W_hi bPrior B_scen B_lower (some (N1, facs1)) hwTable rppTable c = true) :
    checkQuarticCellChainBoost n W_lo W_hi bPrior B_scen B_lower (some (N2, facs2)) hwTable rppTable c = true := by
  unfold checkQuarticCellChainBoost at h ⊢
  cases hhw : hwTable[c.hwIdx]? with
  | none => simp [hhw] at h
  | some hw =>
    simp only [hhw, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkLadderRoundsBoost_mono hle h.2⟩

theorem boostedShard_check_mono_pdd {n r_hi N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs : List (ℕ × ℕ)} {bPrior : Option ℚ} {B_scen B_round : ℚ} {sh : BoostedShard}
    (hN : N1 ≤ N2)
    (h : sh.check n r_hi cap bPrior B_scen B_round (some (N1, facs)) = true) :
    sh.check n r_hi cap bPrior B_scen B_round (some (N2, facs)) = true := by
  unfold BoostedShard.check at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro reg hreg
  have hr := h reg hreg
  unfold checkWRegionBoost at hr ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hr ⊢
  refine ⟨hr.1, fun iv hiv => ?_⟩
  have hi := hr.2 iv hiv
  unfold checkWIntervalChainBoost at hi ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hi ⊢
  have hle : ∀ k, N1 * pddBonusList facs k ≤ N2 * pddBonusList facs k :=
    fun k => Nat.mul_le_mul_right _ hN
  exact ⟨⟨⟨⟨hi.1.1.1.1, hi.1.1.1.2⟩, hi.1.1.2⟩, fun c hc => checkCellChainBoost_mono hle (hi.1.2 c hc)⟩,
    checkCellChainBoost_mono hle hi.2⟩

theorem boostedLadderValid_mono_pdd {n N1 N2 : ℕ} {cap : ℕ → ℕ → ℕ}
    {facs : List (ℕ × ℕ)} {B_ign : ℚ} (hN : N1 ≤ N2) :
    ∀ {bPrior : Option ℚ} {rounds : List BoostedShardedRound},
      BoostedLadderValid n cap (some (N1, facs)) B_ign bPrior rounds →
      BoostedLadderValid n cap (some (N2, facs)) B_ign bPrior rounds
  | none, [], h => h
  | some _, [], h => h
  | bPrior, rd :: rest, h => by
    cases bPrior <;> (
      unfold BoostedLadderValid at h ⊢
      rcases h with ⟨hval, hrest⟩
      refine ⟨⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, fun sh hsh =>
        boostedShard_check_mono_pdd hN (hval.2.2.2.2 sh hsh)⟩,
        boostedLadderValid_mono_pdd hN hrest⟩)

/-! ### §4.2  Soundness of `BoostedLadderValid` and Bridge to `QuarticN2Kernel` -/

private theorem lamHi_le_of_prod_lb_b {m dCell pPrevNat : ℕ} {lamHi : ℚ} {D_cell prodT : ℝ}
    (hD_nn : 0 ≤ D_cell) (hD_le : D_cell ≤ (dCell : ℝ))
    (hp_pos : 0 < pPrevNat) (hprod_pos : 0 < prodT)
    (hprod_lb : (pPrevNat : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ prodT)
    (hlamQ : (dCell : ℚ) * (hkz3Scale : ℚ) ^ m ≤ lamHi * (pPrevNat : ℚ)) :
    D_cell / prodT ≤ (lamHi : ℝ) := by
  have hS_pos : (0 : ℝ) < (hkz3Scale : ℝ) ^ m := pow_pos (by norm_num [hkz3Scale]) m
  have hlamR : (dCell : ℝ) * (hkz3Scale : ℝ) ^ m ≤ (lamHi : ℝ) * (pPrevNat : ℝ) := by
    have h' := Rat.cast_le (K := ℝ).mpr hlamQ; push_cast at h'; exact h'
  have hD_mul : D_cell * (hkz3Scale : ℝ) ^ m ≤ (lamHi : ℝ) * (pPrevNat : ℝ) :=
    (mul_le_mul_of_nonneg_right hD_le hS_pos.le).trans hlamR
  have hD_div : D_cell ≤ (lamHi : ℝ) * ((pPrevNat : ℝ) / (hkz3Scale : ℝ) ^ m) := by
    rw [← mul_div_assoc, le_div_iff₀ hS_pos]; exact hD_mul
  have hlamHi_nn : 0 ≤ (lamHi : ℝ) := by
    have h0 : 0 ≤ D_cell * (hkz3Scale : ℝ) ^ m := mul_nonneg hD_nn hS_pos.le
    have hpR : (0 : ℝ) < (pPrevNat : ℝ) := Nat.cast_pos.mpr hp_pos
    nlinarith
  exact (div_le_iff₀ hprod_pos).mpr (hD_div.trans (mul_le_mul_of_nonneg_left hprod_lb hlamHi_nn))

private theorem prod_lb_of_checkCellRowVor2D_b {n r m : ℕ} {v : Fin n → ℕ} {k₀ : Fin n}
    {bStar : Fin (n - 1) → (Fin n → ℝ)} (hmr : m + r = n - 1)
    (hb_pos : ∀ i : Fin (n - 1), 0 < wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar i))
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
      ∏ l : Fin m, wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))) (bStar ⟨l.1, by omega⟩) := by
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
      unfold checkFsNatLe at hfs_le; exact decide_eq_true_eq.mp hfs_le k
    have hdiv : ((listToFinNat row.m row.FsNat k : ℕ) : ℝ) / (hkz3Scale : ℝ) ≤
        (LinearMetricW.listToFin row.m row.Fs k : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hleQ; push_cast at h; exact h
    exact hdiv.trans (hsat k)
  simpa [listToFinNat] using (prod_ge_of_checkPoolVor2DNat (listToFinNat row.m row.FsNat)
    (listToFinNat row.m row.PsNat) hpool
    (fun l : Fin row.m => wNormSq (fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ)))
      (bStar ⟨l.1, by omega⟩))
    (fun l => hb_pos ⟨l.1, by omega⟩) ht_kz ht_hkz3 hpref).2.2

private theorem hgs_restrict_b {n j : ℕ} (hjn : j ≤ n - 1) (q vR : Fin n → ℝ)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ))
    (hgs : ∀ k : Fin (n - 1), wProjOff q vR (fun s => (z k s : ℝ)) - bStar k ∈
      Submodule.span ℝ ((fun i : Fin (n - 1) => wProjOff q vR (fun s => (z i s : ℝ))) '' {i : Fin (n - 1) | i < k})) :
    ∀ k : Fin j, wProjOff q vR (fun s => (z ⟨k.1, by omega⟩ s : ℝ)) - bStar ⟨k.1, by omega⟩ ∈
      Submodule.span ℝ ((fun i : Fin j => wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ))) '' {i : Fin j | i < k}) := by
  intro k
  have hk := hgs ⟨k.1, by omega⟩
  refine Submodule.span_mono ?_ hk
  rintro _ ⟨i, hi, rfl⟩
  have hilt : i.1 < k.1 := Fin.lt_def.mp hi
  exact ⟨⟨i.1, by omega⟩, Fin.lt_def.mpr hilt, rfl⟩

private theorem hgauss_restrict_b {n j m : ℕ} (hjm : j ≤ m) (q vR : Fin n → ℝ)
    (z : Fin (n - 1) → (Fin n → ℤ)) (bStar : Fin (n - 1) → (Fin n → ℝ)) (hmn : m ≤ n - 1)
    (hgauss : ∀ (i : Fin m) (hi : i.1 + 1 < m), ∃ (rZ : ℤ) (μ : ℝ),
      wProjOff q vR (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
        (rZ : ℝ) • wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
        (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
      Submodule.span ℝ ((fun l : Fin m => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin m | l < i}) ∧
      |μ| ≤ 1 / 2 ∧
      wNormSq q (bStar ⟨i.1, by omega⟩) ≤
        wNormSq q (bStar ⟨i.1 + 1, by omega⟩) + μ ^ 2 * wNormSq q (bStar ⟨i.1, by omega⟩)) :
    ∀ (i : Fin j) (hi : i.1 + 1 < j), ∃ (rZ : ℤ) (μ : ℝ),
      wProjOff q vR (fun s => (z ⟨i.1 + 1, by omega⟩ s : ℝ)) -
        (rZ : ℝ) • wProjOff q vR (fun s => (z ⟨i.1, by omega⟩ s : ℝ)) -
        (bStar ⟨i.1 + 1, by omega⟩ + μ • bStar ⟨i.1, by omega⟩) ∈
      Submodule.span ℝ ((fun l : Fin j => wProjOff q vR (fun s => (z ⟨l.1, by omega⟩ s : ℝ))) '' {l : Fin j | l < i}) ∧
      |μ| ≤ 1 / 2 ∧
      wNormSq q (bStar ⟨i.1, by omega⟩) ≤
        wNormSq q (bStar ⟨i.1 + 1, by omega⟩) + μ ^ 2 * wNormSq q (bStar ⟨i.1, by omega⟩) := by
  intro i hi
  have hi_lt : i.1 < j := i.isLt
  obtain ⟨rZ, μ, hmem, hmu, hlov⟩ := hgauss ⟨i.1, by omega⟩ (show i.1 + 1 < m by omega)
  refine ⟨rZ, μ, Submodule.span_mono ?_ hmem, hmu, hlov⟩
  rintro _ ⟨l, hl, rfl⟩
  have hllt : l.1 < i.1 := Fin.lt_def.mp hl
  exact ⟨⟨l.1, by omega⟩, Fin.lt_def.mpr hllt, rfl⟩

private theorem gcd_le_subsetDmaxN2_n {n : ℕ} (hn11 : 11 ≤ n) (hn20 : n ≤ 20)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin n → ℕ} (hv : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ∀ e : ℕ, e < (subsetDmaxTableN2 n).length →
      ∀ C : Finset (Fin n), C.card = n - e →
      ∀ d : ℕ, (∀ i ∈ C, d ∣ v i) → d ≤ (subsetDmaxTableN2 n).getD e 1 := by
  by_cases h17 : n = 17
  · subst h17; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_17_ok
  by_cases h18 : n = 18
  · subst h18; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_18_ok
  by_cases h19 : n = 19
  · subst h19; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_19_ok
  by_cases h20 : n = 20
  · subst h20; exact gcd_le_subsetDmax_of_table hprev hv hprim hce checkSubsetDmaxTableN2_20_ok
  have htab : subsetDmaxTableN2 n = subsetDmaxTable n := by
    unfold subsetDmaxTableN2
    split <;> first | omega | rfl
  rw [htab]
  exact gcd_le_subsetDmax_n hn11 hn20 hprev hv hprim hce

set_option maxHeartbeats 800000 in
/-- Core boosted cell-chain refutation theorem. -/
private theorem cell_chain_contradiction_boost {n r m : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hmr : m + r = n - 1)
    (hprev : ∀ m' < n, LonelyRunnerPosInt m' ((1 : ℝ) / (m' + 1)))
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    (h : Fin r → Fin n → ℤ)
    (hh_li : LinearIndependent ℝ (fun a : Fin r => fun i : Fin n => (h a i : ℝ)))
    (hh_v : ∀ a : Fin r, ∑ i : Fin n, h a i * (v i : ℤ) = 0)
    {D_cell : ℝ} (hD_nn : 0 ≤ D_cell)
    (hdetH_le : let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a i => (h a i : ℝ); (A * Aᵀ).det ≤ D_cell)
    {W_lo W_hi B_scen B_lower : ℚ} {bPrior : Option ℚ}
    (hW_lo : (W_lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (W_hi : ℝ))
    (hB_scen : B_scen ≤ B_lower) (hprior_glob : bPriorValid v bPrior)
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidIgnition v pddCtx)
    {hwTable : List QuarticHWEntryIgnition} {rppTable : List QuarticRppEntryIgnition}
    (hhw_all : hwTable.all (QuarticHWEntryIgnition.check n W_lo W_hi none) = true)
    (hrpp_all : rppTable.all (QuarticRppEntryIgnition.check n W_lo W_hi none) = true)
    {c : QuarticCellChainBoostCert}
    (hr_eq : c.r = r) (hD_le : D_cell ≤ (c.dCell : ℝ))
    (hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
      (∀ (a : Fin r) (l : Fin m), ∑ i : Fin n, h a i * z ⟨l.1, by omega⟩ i = 0) →
      |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
      ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ m),
        (coloopSet (Submodule.span ℝ (insert (fun s => (v s : ℝ))
          (Set.range fun i : Fin j => fun s => (z ⟨i.1, by have := i.isLt; omega⟩ s : ℝ))))).card ≤ c.sMax)
    (hchain : checkQuarticCellChainBoost n W_lo W_hi bPrior B_scen B_lower pddCtx hwTable rppTable c = true) :
    False := by
  let q : Fin n → ℝ := fun s => speedWeightQuartic ((v s : ℝ) / (v k₀ : ℝ))
  have hq_pos : ∀ s, 0 < q s := fun s => speedWeightQuartic_pos _
  obtain ⟨z, bStar, hdet, hh_z, hb_pos, horth, hgs, hgauss, ht_kz, ht_hkz3⟩ :=
    exists_hkz3_gauss_flag_weighted_ortho_dual (by omega) hmr v hv.1 hprim q hq_pos h
  let tSeq : Fin m → ℝ := fun l => wNormSq q (bStar ⟨l.1, by omega⟩)
  let tBound : Fin m → ℝ := match c.mode with
    | .vor2D => fun i => dpVorPrefix tSeq i
    | .hkz3 => fun i => ∑ l ∈ Finset.Iic i, tSeq l
  unfold checkQuarticCellChainBoost at hchain
  cases hhw_get : hwTable[c.hwIdx]? with
  | none => simp [hhw_get] at hchain
  | some hw =>
    simp only [hhw_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchain
    rcases hchain with ⟨⟨⟨⟨hr1', hrn2, hm_pos, hmr', hhw_r, hinit_r, hinit_m, hX_posQ, hX_leQ⟩, hinit_ok⟩, hinit_fs⟩, hrounds_ok⟩
    have hm_eq : n - 1 - r = m := by omega
    rw [hr_eq] at hinit_r hinit_m hinit_fs hrounds_ok
    rw [hm_eq] at hinit_m hinit_fs hrounds_ok
    have hhw_mem : hw ∈ hwTable := List.mem_of_getElem? hhw_get
    have hhw_ok : hw.check n W_lo W_hi none = true := (List.all_eq_true.mp hhw_all) hw hhw_mem
    have hH_pos : (0 : ℝ) < (hw.H_val : ℝ) := by
      unfold QuarticHWEntryIgnition.check at hhw_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhw_ok; exact_mod_cast hhw_ok.1.2.2
    have hX_pos : (0 : ℝ) < (c.initStage.row.X : ℝ) := by exact_mod_cast hX_posQ
    have hX_le : (4 * (n : ℝ) ^ 2 / (hw.H_val : ℝ)) * D_cell ≤ (c.initStage.row.X : ℝ) := by
      have h1 : (4 * (n : ℝ) ^ 2 * (c.dCell : ℝ)) ≤ (c.initStage.row.X : ℝ) * (hw.H_val : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr hX_leQ; push_cast at h'; exact h'
      have h2 := mul_le_mul_of_nonneg_left hD_le (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2)
      rw [div_mul_eq_mul_div, div_le_iff₀ hH_pos]; linarith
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
          (hhw_r.trans hr_eq) hW_lo hW_hi (tailLeCtx := none) trivial hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsVor2D v row.r row.m row.X (fun i => dpVorPrefix tSeq ⟨i.1, by omega⟩) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ dpVorPrefix tSeq ⟨j.1, by omega⟩ :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok; exact log_speedProd_lt_of_checkCellRowVor2D (by omega) v hsec_c hsat_c hrok
      | hkz3 =>
        have hsec := hw.sectionBoundHoldsHkz3 hn hr1 hmr v hv.1 k₀ hmax z hdet bStar horth hgs
          ht_kz ht_hkz3 (fun i => ∑ l ∈ Finset.Iic i, tSeq l) (fun _ => le_rfl) h hh_li hh_v hh_z
          (hhw_r.trans hr_eq) hW_lo hW_hi (tailLeCtx := none) trivial hhw_ok hX_pos hD_nn hX_le hdetH_le
        have hsec_c : SectionBoundHoldsHkz3 v row.r row.m row.X (fun i => ∑ l ∈ Finset.Iic ⟨i.1, by omega⟩, tSeq l) := by
          rw [hrr, hrX]; cases hrm; exact hsec
        have hsat_c : ∀ j : Fin row.m, (LinearMetricW.listToFin row.m row.Fs j : ℝ) ≤ ∑ l ∈ Finset.Iic ⟨j.1, by omega⟩, tSeq l :=
          fun j => by simpa [LinearMetricW.listToFin, tBound, hmode] using hsat ⟨j.1, by omega⟩
        rw [hmode] at hrok; exact log_speedProd_lt_of_checkCellRowHkz3 (by omega) v hsec_c hsat_c hrok
    have hrow_prod_lb : ∀ (row : CellRowHkz3) (B_st : ℚ),
        row.m = m → c.mode.checkCellRow n B_st row = true →
        (∀ jIdx : Fin m, (row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        ((row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ ∏ l : Fin m, tSeq l := by
      intro row B_st hrm hrok hsat
      cases hmode : c.mode with
      | vor2D => rw [hmode] at hrok; exact prod_lb_of_checkCellRowVor2D_b hmr hb_pos ht_kz ht_hkz3 hrm hrok (fun i => by simpa [tBound, hmode] using hsat i)
      | hkz3 => rw [hmode] at hrok; exact prod_lb_of_checkCellRowHkz3 hmr hb_pos ht_kz ht_hkz3 hrm hrok (fun i => by simpa [tBound, hmode] using hsat i)
    have hinit_sat : ∀ jIdx : Fin m, (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx := by
      intro jIdx
      have hleR : (c.initStage.row.Fs.getD jIdx.1 0 : ℝ) ≤ (20 / 27 : ℝ) * ((Staged.flagFdelta n (jIdx.1 + 1) 0 : ℚ) : ℝ) := by
        have h' := Rat.cast_le (K := ℝ).mpr (hinit_fs jIdx.1 jIdx.2); push_cast at h'; exact h'
      cases hmode : c.mode with
      | vor2D =>
        have hlt := flagFdelta_zero_div_Cpw_lt_dpVor_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_b (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
          (hgauss_restrict_b (by omega) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hdp_eq : tBound jIdx = dpVor (fun i : Fin (jIdx.1 + 1) => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
          simpa [tBound, hmode, tSeq] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := jIdx.1 + 1) (by omega) (by omega) tSeq
        rw [hdp_eq]; exact hleR.trans hlt.le
      | hkz3 =>
        have hlt := flagFdelta_zero_div_Cpw_lt_sum_quartic (by omega) (by omega) (by omega : jIdx.1 + 1 ≤ n - 1)
          hprev hv k₀ hmax z hdet bStar (fun i => hb_pos ⟨i.1, by omega⟩) (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
          (hgs_restrict_b (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
          (hgauss_restrict_b (by omega) q (fun s => (v s : ℝ)) z bStar (by omega) hgauss)
        have hsum_eq : tBound jIdx = ∑ i : Fin (jIdx.1 + 1), wNormSq q (bStar ⟨i.1, by omega⟩) := by
          simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix tSeq jIdx
        rw [hsum_eq]; exact hleR.trans hlt.le
    have hwalk_round : ∀ (steps : List QuarticStageStepBoost) (curr : QuarticStageRow) (bPriorCur B_end B_lb : ℚ),
        B_end ≤ B_lb → Real.log (speedProd v : ℝ) < (bPriorCur : ℝ) → (B_lb : ℝ) ≤ Real.log (speedProd v : ℝ) →
        curr.row.r = r → curr.row.m = m → curr.row.X = c.initStage.row.X →
        c.mode.checkCellRow n curr.B_stage curr.row = true →
        (∀ jIdx : Fin m, (curr.row.Fs.getD jIdx.1 0 : ℝ) ≤ tBound jIdx) →
        checkQuarticStageStepsBoost c.mode n r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          bPriorCur B_end B_lb pddCtx rppTable curr steps = true →
        False := by
      intro steps
      induction steps with
      | nil =>
        intro curr _ B_end B_lb hBend _ hBlb hcr hcm hcX hcurr_ok hcurr_sat hlast
        unfold checkQuarticStageStepsBoost at hlast
        have hBle : curr.B_stage ≤ B_end := decide_eq_true_eq.mp hlast
        have hlt_curr := hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcurr_ok hcurr_sat
        have hB_chain : (curr.B_stage : ℝ) ≤ (B_lb : ℝ) := Rat.cast_le.mpr (hBle.trans hBend)
        linarith
      | cons step rest ih =>
        intro curr bPriorCur B_end B_lb hBend hbPrior hBlb hcr hcm hcX hcurr_ok hcurr_sat hsteps
        unfold checkQuarticStageStepsBoost at hsteps
        simp only [Bool.and_eq_true] at hsteps
        rcases hsteps with ⟨hstep_ok, hrest_ok⟩
        unfold checkQuarticStageStepBoost at hstep_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hstep_ok
        rcases hstep_ok with ⟨⟨⟨hnext_r, hnext_m, hnext_X⟩, hnext_ok⟩, hadv_all⟩
        have hcurr_log : Real.log (speedProd v : ℝ) < (curr.B_stage : ℝ) :=
          hrow_log_lt curr.row curr.B_stage hcr hcm hcX hcurr_ok hcurr_sat
        have hB0_log : Real.log (speedProd v : ℝ) < ((min bPriorCur curr.B_stage : ℚ) : ℝ) := by
          rw [Rat.cast_min]; exact lt_min hbPrior hcurr_log
        have hprod_lb : ((curr.row.PsNat.getD (m - 1) 0 : ℕ) : ℝ) / ((hkz3Scale : ℝ) ^ m) ≤ ∏ l : Fin m, tSeq l :=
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
              by_contra hlt_tb; push Not at hlt_tb
              unfold checkQuarticLevelAdvanceBoost at hadv_ok
              cases hrpp_get : rppTable[adv.rppIdx]? with
              | none => simp [hrpp_get] at hadv_ok
              | some rpp =>
                simp only [hrpp_get, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hadv_ok
                rcases hadv_ok with ⟨⟨hrpp_j, hsMax_le, hFj0, hFj_le⟩, hs2_all⟩
                let j : ℕ := jIdx.1 + 1
                have hj1 : 1 ≤ j := by omega
                have hjm : j ≤ m := by omega
                have hjn2 : j ≤ n - 2 := by omega
                have hrpp_mem : rpp ∈ rppTable := List.mem_of_getElem? hrpp_get
                have hrpp_ok : rpp.check n W_lo W_hi none = true := (List.all_eq_true.mp hrpp_all) rpp hrpp_mem
                have hrpp_j_eq : rpp.j = j := by omega
                let B_int : Fin (j + 1) → Fin n → ℤ := fun l s =>
                  if hl : l.1 = 0 then (v s : ℤ) else z ⟨l.1 - 1, by omega⟩ s
                let Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
                  (insert (fun s => (v s : ℝ)) (Set.range fun i : Fin j => fun s => (z ⟨i.1, by omega⟩ s : ℝ)))
                have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
                have htb_nn : 0 ≤ tBound jIdx := by
                  cases hmode : c.mode with
                  | vor2D =>
                    have h2 : tBound jIdx = dpVor (fun i : Fin j => tSeq ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    rw [h2]; exact dpVorAux_nonneg _ (fun i => hb_pos ⟨i.1, by omega⟩) j le_rfl
                  | hkz3 => simp only [tBound, hmode]; exact Finset.sum_nonneg fun l _ => (hb_pos ⟨l.1, by omega⟩).le
                let R : ℝ := Real.sqrt (tBound jIdx) / 2
                have hR0 : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
                have hR_sq_tb : R ^ 2 = (1 / 4 : ℝ) * tBound jIdx := by dsimp only [R]; rw [div_pow, Real.sq_sqrt htb_nn]; ring
                have hR_sq_Fj : R ^ 2 ≤ (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 := by rw [hR_sq_tb]; linarith [hlt_tb.le]
                have hr0_nn : (0 : ℝ) ≤ (rpp.r_rad : ℝ) := by exact_mod_cast rpp.r_rad_nonneg hrpp_ok
                have hRR : R ≤ (rpp.r_rad : ℝ) := by
                  have h4r : (step.next.row.Fs.getD jIdx.1 0 : ℝ) / 4 ≤ (rpp.r_rad : ℝ) ^ 2 := by
                    have h := Rat.cast_le (K := ℝ).mpr hFj_le; push_cast at h; linarith
                  nlinarith [sq_nonneg (R - (rpp.r_rad : ℝ)), hR_sq_Fj]
                have hround : ∀ θ ∈ Vj, ∃ z_sum : Fin n → ℤ,
                    (θ - fun s => (z_sum s : ℝ)) ∈ Vj ∧
                    wNormSq q (wProjOff q (fun s => (v s : ℝ)) (θ - fun s => (z_sum s : ℝ))) ≤ R ^ 2 := by
                  intro θ hθ
                  cases hmode : c.mode with
                  | vor2D =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_voronoi2d_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩) (fun i => hb_pos ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_b (by omega) q (fun s => (v s : ℝ)) z bStar hgs)
                      (hgauss_restrict_b hjm q (fun s => (v s : ℝ)) z bStar (by omega) hgauss) hθ
                    have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                      simpa [tBound, hmode, tSeq, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hdp_eq]; exact hnorm⟩
                  | hkz3 =>
                    obtain ⟨z_sum, hmem, hnorm⟩ := nearest_plane_weighted q hq_pos
                      (fun s => (v s : ℝ)) (fun i : Fin j => z ⟨i.1, by omega⟩) Vj
                      (fun i => Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) le_rfl
                      (fun i : Fin j => bStar ⟨i.1, by omega⟩)
                      (fun i₁ i₂ hlt => horth (Fin.lt_def.mpr hlt))
                      (hgs_restrict_b (by omega) q (fun s => (v s : ℝ)) z bStar hgs) hθ
                    have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                      simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix tSeq jIdx
                    exact ⟨z_sum, hmem, by rw [hR_sq_tb, hsum_eq]; exact hnorm⟩
                have hcol_Vj : (coloopSet Vj).card ≤ c.sMax := hcol_le z hh_z hdet j hj1 hjm
                have hS_le : (coloopSet Vj).card < j → (coloopSet Vj).card ≤ rpp.sMax := fun _ => hcol_Vj.trans hsMax_le
                obtain ⟨C, hC_disj, hC2, hC_le_nj, hC_lt_nj, hC_rk1, hnot_pt, hnot_ed⟩ :=
                  rpp_entry_closure_boost rpp hj1 hjn2 hprev hv k₀ hmax B_int Vj
                    hVj_props.1 hVj_props.2.1 hVj_props.2.2 hrpp_j_eq hS_le hR0 hRR hW_lo hW_hi
                    (tailGeCtx := none) trivial hround hrpp_ok
                set k : ℕ := C.card
                have hk_le : k ≤ if c.sMax < j then n - j - 1 else n - j := by
                  split_ifs with hsm_lt
                  · exact hC_lt_nj (lt_of_le_of_lt hcol_Vj hsm_lt)
                  · exact hC_le_nj
                have hj_eq_adv : adv.jIdx + 1 = j := by omega
                have hk_off : k - 2 < (if c.sMax < adv.jIdx + 1 then n - (adv.jIdx + 1) - 1 else n - (adv.jIdx + 1)) - 1 := by
                  rw [hj_eq_adv]; omega
                have hk_chk := hs2_all (k - 2) hk_off
                have hk_eq2 : k - 2 + 2 = k := by omega
                rw [hk_eq2] at hk_chk
                simp only [Bool.or_eq_true] at hk_chk
                have hnot_ed_b : decide (c.sMax < j) = true →
                    ∀ qSumEff : ℝ,
                      (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) *
                        (∑ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ))) ≤ qSumEff →
                      ¬ (2 * (C.card : ℝ) * (1 / ((n : ℝ) + 1)) + 2 * R * Real.sqrt qSumEff ≤ 1) :=
                  fun hsj => hnot_ed (lt_of_le_of_lt hcol_Vj (decide_eq_true_eq.mp hsj))
                rcases hk_chk with ht3w_std | hcert_find
                · -- Standard `checkT3wFjClosedQ` closes via `hnot_pt` with `qEff = 2`!
                  unfold checkT3wFjClosedQ at ht3w_std
                  rcases decide_eq_true_eq.mp ht3w_std with ⟨_, hkn, hFj_le_2g⟩
                  have hqEff2 : ∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) *
                      (1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C) ≤ 2 := by
                    intro i _
                    have hu_i : 0 ≤ (v i : ℝ) / (v k₀ : ℝ) ∧ (v i : ℝ) / (v k₀ : ℝ) ≤ 1 :=
                      ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
                       (div_le_one (Nat.cast_pos.mpr (hv.1 k₀))).mpr (by exact_mod_cast hmax i)⟩
                    have hq2 := speedWeightQuartic_le_qMax hu_i.2
                    have h1m1 : 1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤ 1 := by
                      have hnn : 0 ≤ classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C := by
                        unfold classWeightShareQuartic
                        exact div_nonneg (Finset.sum_nonneg fun s _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le)
                          (Finset.sum_nonneg fun s _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le)
                      linarith
                    have h1m0 : 0 ≤ 1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C := by
                      rw [sub_nonneg]; unfold classWeightShareQuartic
                      have hWpos : 0 < totalWQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) := by
                        unfold totalWQuartic
                        have hk0_u : (v k₀ : ℝ) / (v k₀ : ℝ) = 1 := div_self (Nat.cast_pos.mpr (hv.1 k₀)).ne'
                        have h1 := Finset.single_le_sum (f := fun s => rppWQuartic ((v s : ℝ) / (v k₀ : ℝ)))
                          (fun s _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le) (Finset.mem_univ k₀)
                        have h2 : rppWQuartic ((v k₀ : ℝ) / (v k₀ : ℝ)) = 1 / 2 := by
                          simp [hk0_u, rppWQuartic, speedWeightQuartic, qdrtPos]; norm_num
                        linarith
                      rw [div_le_one hWpos]
                      exact Finset.sum_le_univ_sum_of_nonneg fun s => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le
                    nlinarith [speedWeightQuartic_pos ((v i : ℝ) / (v k₀ : ℝ))]
                  have hFjR : (step.next.row.Fs.getD jIdx.1 0 : ℝ) ≤ 2 * (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
                    have h := Rat.cast_le (K := ℝ).mpr hFj_le_2g; push_cast at h; nlinarith
                  have hgap_nn : 0 ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
                    have hknR : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
                    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
                    linarith [one_div_le_one_div_of_le hpos (by linarith : (k : ℝ) + 1 ≤ (n : ℝ) + 1)]
                  have hsq : (Real.sqrt 2 * R) ^ 2 ≤ (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)) ^ 2 := by
                    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith [hR_sq_Fj, hFjR]
                  have hle : Real.sqrt 2 * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
                    change Real.sqrt 2 * R ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1)
                    nlinarith [sq_nonneg (Real.sqrt 2 * R - (1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1))),
                      mul_nonneg (Real.sqrt_nonneg 2) hR0, hgap_nn]
                  exact hnot_pt 2 hqEff2 hle
                · cases hwf : adv.s2Certs.find? (fun p => p.1 == k) with
                  | none => simp [hwf] at hcert_find
                  | some pw =>
                    simp only [hwf] at hcert_find
                    have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
                    -- Helper: Stage-2 `classWeightShareQuartic ≤ d^2 * th2QuarticW`
                    have hshare_of : ∀ (M_th2 : ℕ), 0 < M_th2 →
                        classWeightShareQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) C ≤
                          ((C.gcd v : ℕ) : ℝ) ^ 2 *
                            (th2QuarticW M_th2 j W_hi (step.next.row.Fs.getD jIdx.1 0) (c.mode.etaSq j) : ℝ) := by
                      intro M_th2 hMth
                      cases hmode : c.mode with
                      | vor2D =>
                        have hdp_eq : tBound jIdx = dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) := by
                          simpa [tBound, hmode, tSeq, j] using dpVorPrefix_eq_dpVor_prefix (m := m) (j := j) hj1 hjm tSeq
                        have hdp_le_Fj : dpVor (fun i : Fin j => wNormSq q (bStar ⟨i.1, by omega⟩)) ≤
                            (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by rw [← hdp_eq]; exact hlt_tb.le
                        simpa [QuarticPoolMode.etaSq] using
                          classWeightShareQuartic_le_d_sq_th2_W_of_dpVor hMth (by omega) hj1 (by omega)
                            v hv.1 k₀ hmax z hdet bStar (fun l => hb_pos ⟨l.1, by omega⟩) horth hgs
                            C hC_ne hC_rk1 hW_hi hdp_le_Fj
                      | hkz3 =>
                        have hsum_eq : tBound jIdx = ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) := by
                          simpa [tBound, hmode, tSeq] using sum_Iic_eq_sum_prefix tSeq jIdx
                        have hsum_le_Fj : ∑ i : Fin j, wNormSq q (bStar ⟨i.1, by omega⟩) ≤
                            (step.next.row.Fs.getD jIdx.1 0 : ℝ) := by rw [← hsum_eq]; exact hlt_tb.le
                        simpa [QuarticPoolMode.etaSq] using
                          classWeightShareQuartic_le_d_sq_th2_W hMth (by omega) hj1 (by omega)
                            v hv.1 k₀ hmax z hdet bStar horth hgs C hC_ne hC_rk1 hW_hi hsum_le_Fj
                    -- Standard `hnot_qC` derived from `hnot_pt` (since `1 - ρ_C ≤ 1`)
                    have hnot_qC : ∀ qC : ℝ, (∀ i ∈ C, speedWeightQuartic ((v i : ℝ) / (v k₀ : ℝ)) ≤ qC) →
                        ¬ (Real.sqrt qC * R ≤ 1 / ((C.card : ℝ) + 1) - 1 / ((n : ℝ) + 1)) := by
                      intro qC hqC
                      refine hnot_pt qC (fun i hi => ?_)
                      have h1m1 : 1 - classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C ≤ 1 := by
                        have hnn : 0 ≤ classWeightShareQuartic (fun s => (v s : ℝ) / (v k₀ : ℝ)) C := by
                          unfold classWeightShareQuartic
                          exact div_nonneg (Finset.sum_nonneg fun s _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le)
                            (Finset.sum_nonneg fun s _ => div_nonneg (sq_nonneg _) (speedWeightQuartic_pos _).le)
                        linarith
                      nlinarith [hqC i hi, speedWeightQuartic_pos ((v i : ℝ) / (v k₀ : ℝ))]
                    have hprodT_pos : 0 < ∏ l : Fin m, tSeq l := Finset.prod_pos fun l _ => hb_pos ⟨l.1, by omega⟩
                    -- Dispatch on `pw.2 : QuarticStage2WitnessBoost`
                    cases hw2 : pw.2 with
                    | t3wBoost cuts =>
                      rw [hw2] at hcert_find
                      unfold QuarticStage2WitnessBoost.check at hcert_find
                      rw [hj_eq_adv] at hcert_find
                      exact t3wBoost_closed hv.1 k₀ hmax rfl hR0 hR_sq_Fj hW_hi hnot_pt hnot_ed_b hcert_find
                    | rhoT3wBoostDmax M_th2 cuts =>
                      rw [hw2] at hcert_find
                      unfold QuarticStage2WitnessBoost.check at hcert_find
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert_find
                      rcases hcert_find with ⟨⟨hn11, hn20, hlen⟩, hrho_chk⟩
                      rw [hj_eq_adv] at hrho_chk
                      have hM_pos : 0 < M_th2 := by
                        unfold checkRhoT3wBoostEtaQ at hrho_chk
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrho_chk
                        exact hrho_chk.1.1.2.2.2.2.1
                      have hd_le := gcd_le_subsetDmaxN2_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) hlen C
                        (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                      exact rhoT3wBoost_eta_closed hv.1 k₀ hmax rfl hR0 hR_sq_Fj hW_hi hd_le
                        (hshare_of M_th2 hM_pos) hnot_pt hnot_ed_b hrho_chk
                    | rhoT3wBoostPdd M_th2 cuts row =>
                      rw [hw2] at hcert_find
                      unfold QuarticStage2WitnessBoost.check at hcert_find
                      cases hpctx : pddCtx with
                      | none => simp [hpctx] at hcert_find
                      | some ctx =>
                        rcases ctx with ⟨N_Q, facs⟩
                        simp only [hpctx] at hcert_find
                        unfold checkRhoT3wBoostPddRowEtaQ at hcert_find
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert_find
                        rcases hcert_find with ⟨⟨hGp2, hpdd_cert⟩, hrho_chk⟩
                        rw [hj_eq_adv] at hrho_chk
                        have hM_pos : 0 < M_th2 := by
                          unfold checkRhoT3wBoostEtaQ at hrho_chk
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrho_chk
                          exact hrho_chk.1.1.2.2.2.2.1
                        rw [hpctx] at hpdd
                        obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                        by_cases hge : row.Gp ≤ C.gcd v
                        · have hlt_p := pdd_log_gt_of_checkPddLogCertQ v hv.1 Q_pdd hQ_pdd hNQ_pdd
                            facs hfacs_pdd hdvd_pdd C rfl hge hpdd_cert
                          linarith
                        · have hd_le : C.gcd v ≤ row.Gp - 1 := by omega
                          exact rhoT3wBoost_eta_closed hv.1 k₀ hmax rfl hR0 hR_sq_Fj hW_hi hd_le
                            (hshare_of M_th2 hM_pos) hnot_pt hnot_ed_b hrho_chk
                    | ign w0 =>
                      rw [hw2] at hcert_find
                      cases w0 with
                      | dmax M_th2 row =>
                        unfold QuarticStage2WitnessBoost.check at hcert_find
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert_find
                        rcases hcert_find with ⟨⟨hM_pos, hn11, hn20, _, _, hlen, hp_pos, hlamQ⟩, hrow_chk⟩
                        have hd_le := gcd_le_subsetDmaxN2_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) hlen C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                        have hlam_le := lamHi_le_of_prod_lb_b hD_nn hD_le hp_pos hprodT_pos hprod_lb hlamQ
                        rw [hj_eq_adv] at hrow_chk
                        exact stage2_lagrange_dmax_eta_closed (by omega) hmr v hv.1 k₀ hmax z hdet
                          bStar horth hgs h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                          hd_le (hshare_of M_th2 hM_pos) hlam_le hBlb hrow_chk
                      | pdd M_th2 row =>
                        unfold QuarticStage2WitnessBoost.check QuarticStage2WitnessIgnition.check at hcert_find
                        cases hpctx : pddCtx with
                        | none => simp [hpctx] at hcert_find
                        | some ctx =>
                          rcases ctx with ⟨N_Q, facs⟩
                          rw [hpctx] at hpdd
                          obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                          simp only [hpctx, Bool.and_eq_true, decide_eq_true_eq] at hcert_find
                          rcases hcert_find with ⟨⟨hM_pos, hp_pos, hlamQ⟩, hrow_chk⟩
                          have hlam_le := lamHi_le_of_prod_lb_b hD_nn hD_le hp_pos hprodT_pos hprod_lb hlamQ
                          rw [hj_eq_adv] at hrow_chk
                          exact stage2_lagrange_pdd_eta_closed (by omega) hmr v hv.1 k₀ hmax
                            Q_pdd hQ_pdd hNQ_pdd facs hfacs_pdd hdvd_pdd z hdet bStar horth hgs
                            h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi
                            (hshare_of M_th2 hM_pos) hlam_le hB0_log hBlb hrow_chk
                      | rhoT3wDmax M_th2 =>
                        unfold QuarticStage2WitnessBoost.check at hcert_find
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert_find
                        rcases hcert_find with ⟨⟨hn11, hn20, hlen⟩, hrho_chk⟩
                        rw [hj_eq_adv] at hrho_chk
                        have hM_pos : 0 < M_th2 := by
                          unfold checkStage2RhoT3wEtaQ at hrho_chk
                          exact (decide_eq_true_eq.mp hrho_chk).2.2.2.2.1
                        have hd_le := gcd_le_subsetDmaxN2_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) hlen C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                        exact stage2_rhoT3w_eta_closed hv.1 k₀ hmax C rfl hR0 hR_sq_Fj hW_hi hd_le
                          (hshare_of M_th2 hM_pos) hnot_qC hrho_chk
                      | rhoT3wPdd M_th2 row =>
                        unfold QuarticStage2WitnessBoost.check QuarticStage2WitnessIgnition.check at hcert_find
                        cases hpctx : pddCtx with
                        | none => simp [hpctx] at hcert_find
                        | some ctx =>
                          rcases ctx with ⟨N_Q, facs⟩
                          rw [hpctx] at hpdd
                          obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                          simp only [hpctx] at hcert_find
                          rw [hj_eq_adv] at hcert_find
                          have hM_pos : 0 < M_th2 := by
                            unfold checkStage2RhoT3wPddRowEtaQ checkStage2RhoT3wEtaQ at hcert_find
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert_find
                            exact hcert_find.2.2.2.2.2.1
                          exact stage2_rhoT3w_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd
                            facs hfacs_pdd hdvd_pdd C rfl hR0 hR_sq_Fj hW_hi
                            (hshare_of M_th2 hM_pos) hnot_qC hB0_log hcert_find
                      | wComplDmax M_th2 =>
                        unfold QuarticStage2WitnessBoost.check at hcert_find
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert_find
                        rcases hcert_find with ⟨⟨hn11, hn20, hlen⟩, hwc_chk⟩
                        rw [hj_eq_adv] at hwc_chk
                        have hM_pos : 0 < M_th2 := by
                          unfold checkStage2WComplEtaQ at hwc_chk
                          exact (decide_eq_true_eq.mp hwc_chk).2.2.2.2.1
                        have hd_le := gcd_le_subsetDmaxN2_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) hlen C
                          (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                        exact stage2_wCompl_eta_closed hv.1 k₀ hmax C rfl hW_lo hd_le
                          (hshare_of M_th2 hM_pos) hwc_chk
                      | wComplPdd M_th2 row =>
                        unfold QuarticStage2WitnessBoost.check QuarticStage2WitnessIgnition.check at hcert_find
                        cases hpctx : pddCtx with
                        | none => simp [hpctx] at hcert_find
                        | some ctx =>
                          rcases ctx with ⟨N_Q, facs⟩
                          rw [hpctx] at hpdd
                          obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                          simp only [hpctx] at hcert_find
                          rw [hj_eq_adv] at hcert_find
                          have hM_pos : 0 < M_th2 := by
                            unfold checkStage2WComplPddRowEtaQ checkStage2WComplEtaQ at hcert_find
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert_find
                            exact hcert_find.2.2.2.2.2.1
                          exact stage2_wCompl_pdd_eta_closed v hv.1 k₀ hmax Q_pdd hQ_pdd hNQ_pdd
                            facs hfacs_pdd hdvd_pdd C rfl hW_lo (hshare_of M_th2 hM_pos) hB0_log hcert_find
                      | pddLadder M_th2 row =>
                        unfold QuarticStage2WitnessBoost.check at hcert_find
                        cases hpctx : pddCtx with
                        | none => simp [hpctx] at hcert_find
                        | some ctx =>
                          rcases ctx with ⟨N_Q, facs⟩
                          rw [hpctx] at hpdd
                          obtain ⟨D_pdd, Q_pdd, hQ_pdd, hNQ_pdd, hfacs_pdd, hdvd_pdd⟩ := hpdd
                          simp only [hpctx, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert_find
                          rcases hcert_find with ⟨⟨⟨⟨⟨hM_pos, hp_pos⟩, hlam_all⟩, ⟨_, _⟩⟩, htopOk⟩, hbk_ok⟩
                          rw [hj_eq_adv] at hbk_ok
                          have hlam_all' : ∀ b ∈ row.buckets, D_cell / (∏ i : Fin m, tSeq i) ≤ (b.lamHi : ℝ) :=
                            fun b hb => lamHi_le_of_prod_lb_b hD_nn hD_le hp_pos hprodT_pos hprod_lb (hlam_all b hb)
                          by_cases hge_g : row.gTop ≤ C.gcd v
                          · cases htp : row.topPdd with
                            | none =>
                              rw [htp] at htopOk
                              rcases decide_eq_true_eq.mp htopOk with ⟨hn11, hn20, _, _, hlen, hg_eq⟩
                              have hdle := gcd_le_subsetDmaxN2_n hn11 hn20 hprev hv.1 hprim hv.2 (n - C.card) hlen C
                                (by omega) (C.gcd v) (fun i hi => Finset.gcd_dvd hi)
                              change C.gcd v ≤ (subsetDmaxTableN2 n).getD (n - k) 1 at hdle
                              omega
                            | some t =>
                              rcases t with ⟨mT, kT, cT, dT⟩
                              rw [htp] at htopOk
                              have hlt_p := pdd_log_gt_of_checkPddLogCertQ v hv.1 Q_pdd hQ_pdd hNQ_pdd
                                facs hfacs_pdd hdvd_pdd C rfl hge_g htopOk
                              linarith
                          · have hd_pos : 1 ≤ C.gcd v := by
                              rcases hC_ne with ⟨i₀, hi₀⟩
                              exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hi₀) (hv.1 i₀)
                            rcases exists_bucket_of_checkPddLadderBucketsEtaQ hd_pos (by omega) hbk_ok with
                              ⟨b, hb_mem, hdlo_le, hdhi_ge, hpdd_ok, hdrow_ok⟩
                            have hb_lb : (b.bLower : ℝ) ≤ Real.log (speedProd v : ℝ) := by
                              by_cases h1 : b.dLo ≤ 1
                              · simp only [h1, ↓reduceIte] at hpdd_ok
                                exact (Rat.cast_le (K := ℝ).mpr hpdd_ok).trans hBlb
                              · simp only [h1, ↓reduceIte] at hpdd_ok
                                exact (pdd_log_gt_of_checkPddLogCertQ v hv.1 Q_pdd hQ_pdd hNQ_pdd
                                  facs hfacs_pdd hdvd_pdd C rfl hdlo_le hpdd_ok).le
                            let drow : Stage2LagrangeDmaxRow := ⟨b.lagBound, b.isSharp, b.splitCerts, b.lamHi, b.uCert⟩
                            exact stage2_lagrange_dmax_eta_closed (row := drow) (by omega) hmr v hv.1 k₀ hmax z hdet bStar horth hgs
                              h hh_li hh_v hh_z C rfl hD_nn hdetH_le hW_lo hW_hi hdhi_ge (hshare_of M_th2 hM_pos)
                              (hlam_all' b hb_mem) hb_lb hdrow_ok
                      | coloopComplement =>
                        unfold QuarticStage2WitnessBoost.check QuarticStage2WitnessIgnition.check at hcert_find
                        rcases decide_eq_true_eq.mp hcert_find with ⟨hk_eq_nj, hsm_lt⟩
                        rw [hj_eq_adv] at hk_eq_nj hsm_lt
                        have := hC_lt_nj (lt_of_le_of_lt hcol_Vj hsm_lt)
                        omega
        exact ih step.next bPriorCur B_end B_lb hBend hbPrior hBlb hnext_r hnext_m hnext_X hnext_ok hnext_sat hrest_ok
    have hinit_log : Real.log (speedProd v : ℝ) < (c.initStage.B_stage : ℝ) :=
      hrow_log_lt c.initStage.row c.initStage.B_stage hinit_r hinit_m rfl hinit_ok hinit_sat
    have hbPrior0_log : Real.log (speedProd v : ℝ) < (effBPrior bPrior c.initStage.B_stage : ℝ) := by
      cases bPrior with
      | none => simpa [effBPrior] using hinit_log
      | some bp => simp only [effBPrior, Rat.cast_min]; exact lt_min hprior_glob hinit_log
    have hwalk_rounds : ∀ (rds : List QuarticLadderRoundBoost) (bP : ℚ),
        Real.log (speedProd v : ℝ) < (bP : ℝ) →
        checkQuarticLadderRoundsBoost c.mode n r m c.dCell c.sMax c.initStage.row.X W_lo W_hi
          B_scen B_lower pddCtx rppTable c.initStage c.steps bP rds = true →
        False := by
      intro rds
      induction rds with
      | nil =>
        intro bP hbP hlast
        exact hwalk_round c.steps c.initStage bP B_scen B_lower hB_scen hbP hlog_lb
          hinit_r hinit_m rfl hinit_ok hinit_sat hlast
      | cons rd rest ih =>
        intro bP hbP hboth
        unfold checkQuarticLadderRoundsBoost at hboth
        simp only [Bool.and_eq_true] at hboth
        by_cases hmid : (rd.B_mid : ℝ) ≤ Real.log (speedProd v : ℝ)
        · exact hwalk_round rd.steps c.initStage bP rd.B_mid rd.B_mid le_rfl hbP hmid
            hinit_r hinit_m rfl hinit_ok hinit_sat hboth.1
        · push Not at hmid
          have hmin : Real.log (speedProd v : ℝ) < ((min bP rd.B_mid : ℚ) : ℝ) := by
            rw [Rat.cast_min]; exact lt_min hbP hmid
          exact ih (min bP rd.B_mid) hmin hboth.2
    exact hwalk_rounds c.rounds (effBPrior bPrior c.initStage.B_stage) hbPrior0_log hrounds_ok

/-- Decomposition helper for `checkWIntervalChainBoost` (parallel to `checkWIntervalChainN2_of_parts`). -/
theorem checkWIntervalChainBoost_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    {tailLeCtx tailGeCtx : Option (ℕ × ℚ)} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {iv : WIntervalChainBoost}
    (hdom : decide (0 < iv.lo ∧ iv.lo ≤ iv.hi) = true)
    (hhw : iv.hwTable.all (QuarticHWEntryIgnition.check n iv.lo iv.hi tailLeCtx) = true)
    (hrpp : iv.rppTable.all (QuarticRppEntryIgnition.check n iv.lo iv.hi tailGeCtx) = true)
    (hcov : checkCapCoverBoost n r_hi cap iv = true)
    (hcells : iv.cells.all (checkQuarticCellChainBoost n iv.lo iv.hi bPrior B_scen B_lower pddCtx iv.hwTable iv.rppTable) = true)
    (hov : checkQuarticCellChainBoost n iv.lo iv.hi bPrior B_scen B_lower pddCtx iv.hwTable iv.rppTable iv.overflowCell = true) :
    checkWIntervalChainBoost n r_hi cap bPrior B_scen B_lower tailLeCtx tailGeCtx pddCtx iv = true := by
  simp only [checkWIntervalChainBoost, hdom, hhw, hrpp, hcov, hcells, hov, Bool.and_true]

/-- Decomposition helper for `checkWRegionBoost`. -/
theorem checkWRegionBoost_of_parts {n r_hi : ℕ} {cap : ℕ → ℕ → ℕ}
    {bPrior : Option ℚ} {B_scen B_lower : ℚ} {pddCtx : Option (ℕ × List (ℕ × ℕ))}
    {reg : WRegionBoost}
    (hsub : checkWSubCoverQ reg.lo reg.hi (reg.chains.map fun iv => (iv.lo, iv.hi)) = true)
    (hch : reg.chains.all (checkWIntervalChainBoost n r_hi cap bPrior B_scen B_lower none none pddCtx) = true) :
    checkWRegionBoost n r_hi cap bPrior B_scen B_lower pddCtx reg = true := by
  simp only [checkWRegionBoost, hsub, hch, Bool.and_true]

private theorem wInterval_contradiction_boost {n r_hi : ℕ} (hn : 3 ≤ n)
    (hr_hi1 : 1 ≤ r_hi) (hr_hi_le : r_hi ≤ n - 2)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (k₀ : Fin n) (hmax : ∀ i, v i ≤ v k₀)
    {bPrior : Option ℚ} {B_scen B_lower : ℚ}
    (hB_scen : B_scen ≤ B_lower) (hprior : bPriorValid v bPrior)
    (hlog_lb : (B_lower : ℝ) ≤ Real.log (speedProd v : ℝ))
    {pddCtx : Option (ℕ × List (ℕ × ℕ))} (hpdd : PddContextValidIgnition v pddCtx)
    (iv : WIntervalChainBoost)
    (hW_lo : (iv.lo : ℝ) ≤ totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)))
    (hW_hi : totalWQuartic (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (iv.hi : ℝ))
    (hchk : checkWIntervalChainBoost n r_hi cap bPrior B_scen B_lower none none pddCtx iv = true) :
    False := by
  unfold checkWIntervalChainBoost at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, hhw_all⟩, hrpp_all⟩, hcov⟩, hcells_all⟩, hov_ok⟩
  unfold checkCapCoverBoost at hcov
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcov
  rcases hcov with ⟨⟨⟨hcap0, _, _⟩, hcap_cov⟩, ⟨hov_r, hov_d, hov_sm⟩⟩
  rcases exists_dual_basis_of_hasCapSound_or_overflow hn hr_hi1 hr_hi_le cap hcap hcap0 hprev hv with
    ⟨r, a, b, h_raw, hr1', hr_le, hRa, ha_le, hcap_ne, hb_li, hb_v, hb_span, hsupp_a, hdet_le⟩ |
    ⟨h_over, hover_li, hover_v, hover_det⟩
  · have hcov_ra := hcap_cov (r - 1) (by omega) (a - (r + 1)) (by omega)
    have hr_eq : r - 1 + 1 = r := by omega
    have ha_eq : r + 1 + (a - (r + 1)) = a := by omega
    rw [hr_eq, ha_eq] at hcov_ra
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcov_ra
    rcases hcov_ra with h0 | ⟨c, hc_mem, hc_r, hc_d, hc_sm⟩
    · exact (hcap_ne h0).elim
    · have hc_ok := (List.all_eq_true.mp hcells_all) c hc_mem
      have hmr : (n - 1 - r) + r = n - 1 := by omega
      have hcol_le : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
          (∀ (c₀ : Fin r) (l : Fin (n - 1 - r)), ∑ i : Fin n, b c₀ i * z ⟨l.1, by omega⟩ i = 0) →
          |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
          ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r),
            (coloopSet (Submodule.span ℝ (insert (fun s => (v s : ℝ))
              (Set.range fun l : Fin j => fun s => (z ⟨l.1, by have := l.isLt; omega⟩ s : ℝ))))).card ≤ c.sMax := by
        intro z hb_z _ j _hj1 hjm
        set Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
          (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by have := l.isLt; omega⟩ s : ℝ)))
        have hb_orth_V : ∀ (c₀ : Fin r), ∀ w ∈ Vj, ∑ k : Fin n, (b c₀ k : ℝ) * w k = 0 := by
          intro c₀ w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ (rfl | ⟨l, rfl⟩)
            · have hvZ : ∑ k : Fin n, (b c₀ k : ℝ) * (v k : ℝ) = 0 := by exact_mod_cast hb_v c₀
              exact hvZ
            · have hzZ : ∑ k : Fin n, (b c₀ k : ℝ) * (z ⟨l.1, by have := l.isLt; omega⟩ k : ℝ) = 0 := by
                exact_mod_cast hb_z c₀ ⟨l.1, by have := l.isLt; omega⟩
              exact hzZ
          · simp
          · intro x y _ _ hx hy; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]; rw [hx, hy, add_zero]
          · intro s x _ hx; simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]; rw [hx, mul_zero]
        exact (coloopSet_card_le_of_dual_supp Vj b h_raw hb_orth_V hb_span hsupp_a).trans hc_sm
      exact cell_chain_contradiction_boost hn hr1' hmr hprev hv hprim k₀ hmax b hb_li hb_v
        (Nat.cast_nonneg (cap r a)) hdet_le hW_lo hW_hi hB_scen hprior hlog_lb hpdd
        hhw_all hrpp_all hc_r (Nat.cast_le.mpr hc_d) hcol_le hc_ok
  · have hmr : (n - 1 - r_hi) + r_hi = n - 1 := by omega
    have hcol_over : ∀ (z : Fin (n - 1) → (Fin n → ℤ)),
        (∀ (c₀ : Fin r_hi) (l : Fin (n - 1 - r_hi)), ∑ i : Fin n, h_over c₀ i * z ⟨l.1, by omega⟩ i = 0) →
        |(borderedBasis (fun k => (v k : ℝ)) (fun i k => (z i k : ℝ))).det| = 1 →
        ∀ (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ n - 1 - r_hi),
          (coloopSet (Submodule.span ℝ (insert (fun s => (v s : ℝ))
            (Set.range fun l : Fin j => fun s => (z ⟨l.1, by have := l.isLt; omega⟩ s : ℝ))))).card ≤ iv.overflowCell.sMax := by
      intro z _ hdet j _hj1 hjm
      set Vj : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ
        (insert (fun s => (v s : ℝ)) (Set.range fun l : Fin j => fun s => (z ⟨l.1, by have := l.isLt; omega⟩ s : ℝ)))
      have hVj_props := flagSubspace_finrank_eq (by omega) (by omega : j ≤ n - 1) v z hdet
      have hle_j := coloopSet_card_le_of_pos_mem (by omega) Vj hVj_props.2.1 hv.1 hVj_props.2.2
      omega
    exact cell_chain_contradiction_boost hn hr_hi1 hmr hprev hv hprim k₀ hmax h_over hover_li hover_v
      (Nat.cast_nonneg ((maxOddLe n) ^ r_hi)) hover_det hW_lo hW_hi hB_scen hprior hlog_lb hpdd
      hhw_all hrpp_all hov_r (Nat.cast_le.mpr hov_d) hcol_over hov_ok

theorem log_speedProd_lt_of_boosted_round {n : ℕ} (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (rd : BoostedShardedRound) (bPrior : Option ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hvalid : BoostedShardedRoundValid n cap pddCtx bPrior rd)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidIgnition v pddCtx) (hprior : bPriorValid v bPrior) :
    Real.log (speedProd v : ℝ) < (rd.B_round : ℝ) := by
  by_contra hge; push Not at hge
  rcases hvalid with ⟨hr1, hrle, hB_scen, hcov, hshards⟩
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ v ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax : ∀ i : Fin n, v i ≤ v k₀ := fun i => hk₀_max i (Finset.mem_univ i)
  let M : ℝ := (v k₀ : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (hv.1 k₀)
  let u : Fin n → ℝ := fun i => (v i : ℝ) / M
  have hu_bounds : ∀ i : Fin n, 0 < u i ∧ u i ≤ 1 := fun i =>
    ⟨div_pos (Nat.cast_pos.mpr (hv.1 i)) hM_pos, (div_le_one hM_pos).mpr (Nat.cast_le.mpr (hmax i))⟩
  have hk₀_eq : u k₀ = 1 := div_self hM_pos.ne'
  have hW_bounds := totalWQuartic_bounds hu_bounds k₀ hk₀_eq
  rcases exists_mem_of_checkWCoverQuartic hcov hW_bounds.1 (by linarith [hW_bounds.2]) with ⟨I, hI_map, hreg_lo, hreg_hi⟩
  rcases List.mem_map.mp hI_map with ⟨reg, hreg_mem, rfl⟩
  rw [BoostedShardedRound.allRegions, List.mem_flatMap] at hreg_mem
  rcases hreg_mem with ⟨sh, hsh_mem, hreg_sh⟩
  have hsh_ok := hshards sh hsh_mem
  unfold BoostedShard.check at hsh_ok
  have hreg_ok := (List.all_eq_true.mp hsh_ok) reg hreg_sh
  unfold checkWRegionBoost at hreg_ok
  simp only [Bool.and_eq_true, List.all_eq_true] at hreg_ok
  rcases exists_mem_of_checkWSubCoverQ hreg_ok.1 hreg_lo hreg_hi with ⟨J, hJ_map, hiv_lo, hiv_hi⟩
  rcases List.mem_map.mp hJ_map with ⟨iv, hiv_mem, rfl⟩
  exact wInterval_contradiction_boost hn hr1 hrle hprev cap hcap hv hprim k₀ hmax hB_scen hprior hge hpdd
    iv hiv_lo hiv_hi (hreg_ok.2 iv hiv_mem)

theorem log_speedProd_lt_of_boosted_ladder {n : ℕ} (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (pddCtx : Option (ℕ × List (ℕ × ℕ))) (B_ign : ℚ)
    {v : Fin n → ℕ} (hv : IsCounterexample v) (hprim : speedGcd v = 1)
    (hpdd : PddContextValidIgnition v pddCtx) :
    ∀ (rounds : List BoostedShardedRound) (bPrior : Option ℚ),
      bPriorValid v bPrior →
      BoostedLadderValid n cap pddCtx B_ign bPrior rounds →
      Real.log (speedProd v : ℝ) < (B_ign : ℝ)
  | [], none, _, hval => False.elim hval
  | [], some bp, hprior, hval => lt_of_lt_of_le hprior (Rat.cast_le.mpr hval)
  | rd :: rest, bPrior, hprior, hval => by
    cases bPrior <;> (
      unfold BoostedLadderValid at hval
      rcases hval with ⟨hvalid, hrest⟩
      have hnext := log_speedProd_lt_of_boosted_round hn hprev cap hcap rd _ pddCtx hvalid hv hprim hpdd hprior
      exact log_speedProd_lt_of_boosted_ladder hn hprev cap hcap pddCtx B_ign hv hprim hpdd rest (some rd.B_round) hnext hrest)

/-- **Flagship Chained Endpoint (`lonelyRunnerPosInt_of_boost_then_n2`):**
Chains `BoostedLadderValid` (`none → B_ign`) directly into frozen `QuarticN2Kernel.N2ShardedLadderValid`
(`some B_ign → B_target`)! -/
theorem lonelyRunnerPosInt_of_boost_then_n2 {n : ℕ} (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (boostRounds : List BoostedShardedRound) (n2Rounds : List N2ShardedRound)
    (B_ign B_target : ℚ) (pddCtx : Option (ℕ × List (ℕ × ℕ)))
    (hboost : BoostedLadderValid n cap pddCtx B_ign none boostRounds)
    (hn2 : N2ShardedLadderValid n cap pddCtx B_target (some B_ign) n2Rounds)
    (hlog_lb : ∀ v : Fin n → ℕ,
      IsCounterexample v → IsPrimitive v →
      (B_target : ℝ) ≤ Real.log (speedProd v : ℝ) ∧ PddContextValidIgnition v pddCtx) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  refine TorusRpp.lonelyRunnerPosInt_of_lrc
    (TorusRpp.lrc_of_no_primitive_counterexample n fun v hv hprim => ?_)
  obtain ⟨hlog_ge, hpdd_ok⟩ := hlog_lb v hv hprim
  have hprim_gcd : speedGcd v = 1 := (WeightedRounding.isPrimitive_iff_speedGcd_eq_one v).mp hprim
  have hign : Real.log (speedProd v : ℝ) < (B_ign : ℝ) :=
    log_speedProd_lt_of_boosted_ladder hn hprev cap hcap pddCtx B_ign hv hprim_gcd hpdd_ok
      boostRounds none trivial hboost
  have hlt : Real.log (speedProd v : ℝ) < (B_target : ℝ) :=
    log_speedProd_lt_of_n2_sharded_ladder hn hprev cap hcap pddCtx B_target hv hprim_gcd hpdd_ok
      n2Rounds (some B_ign) hign hn2
  linarith

/-- **Prime-Certificate Chained Endpoint (`lonelyRunnerPosInt_of_boost_then_n2_primeCert`):** -/
theorem lonelyRunnerPosInt_of_boost_then_n2_primeCert {n : ℕ} (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (boostRounds : List BoostedShardedRound) (n2Rounds : List N2ShardedRound)
    (B_ign B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true) (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hboost : BoostedLadderValid n cap (some (pc.primes.prod, facs)) B_ign none boostRounds)
    (hn2 : N2ShardedLadderValid n cap (some (pc.primes.prod, facs)) B_target (some B_ign) n2Rounds)
    (hD : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v → pc.D ∣ speedProd v)
    (hq : ∀ v : Fin n → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ pc.primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt n ((1 : ℝ) / (n + 1)) := by
  have hpc := checkPrimeCert_sound pc.D pc.B_cert pc.primes pc.m_c pc.k_c pc.c_c pc.d_c pc.modulus hprime
  have hNQ : ∏ q ∈ pc.primes.toFinset, q = pc.primes.prod := by
    simpa using List.prod_toFinset id hpc.1
  have hlog_gt : (B_target : ℝ) < Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) :=
    lt_of_le_of_lt (Rat.cast_le.mpr hB_cert) hpc.2.2.2
  refine lonelyRunnerPosInt_of_boost_then_n2 hn hprev cap hcap boostRounds n2Rounds B_ign B_target
    (some (pc.primes.prod, facs)) hboost hn2 (fun v hv hprim => ?_)
  have hdiv : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ∣ speedProd v :=
    TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (hD v hv hprim) (hq v hv hprim)
  have hsp_pos : 0 < speedProd v := Finset.prod_pos fun i _ => hv.1 i
  have hmod_le : (pc.D * ∏ q ∈ pc.primes.toFinset, q) ≤ speedProd v := Nat.le_of_dvd hsp_pos hdiv
  have hmod_pos : (0 : ℝ) < ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hsp_pos
  have hlog_le : Real.log ((pc.D * ∏ q ∈ pc.primes.toFinset, q : ℕ) : ℝ) ≤ Real.log (speedProd v : ℝ) :=
    Real.log_le_log hmod_pos (by exact_mod_cast hmod_le)
  exact ⟨by linarith, ⟨pc.D, pc.primes.toFinset, hpc.2.1, hNQ, hfacs, hdiv⟩⟩

/-- **Prime-Certificate No-Improper Chained Endpoint (`lonelyRunnerPosInt_of_boost_then_n2_primeCert_noImproper`):** -/
theorem lonelyRunnerPosInt_of_boost_then_n2_primeCert_noImproper {n : ℕ} (hn : 3 ≤ n)
    (hprev : ∀ m < n, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (cap : ℕ → ℕ → ℕ) (hcap : HasCapSound n cap)
    (boostRounds : List BoostedShardedRound) (n2Rounds : List N2ShardedRound)
    (B_ign B_target : ℚ) (pc : W17QuarticPrimeCert) (facs : List (ℕ × ℕ))
    (hprime : pc.check = true) (hfacs : checkDvdFacs pc.D facs = true)
    (hB_cert : B_target ≤ pc.B_cert)
    (hboost : BoostedLadderValid n cap (some (pc.primes.prod, facs)) B_ign none boostRounds)
    (hn2 : N2ShardedLadderValid n cap (some (pc.primes.prod, facs)) B_target (some B_ign) n2Rounds)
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
  refine lonelyRunnerPosInt_of_boost_then_n2_primeCert hn hprev cap hcap boostRounds n2Rounds
    B_ign B_target pc facs hprime hfacs hB_cert hboost hn2 hD (fun v hv _ q hq_mem => ?_)
  have hinj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hq_pos : 0 < q := (hpc.2.1 q hq_mem).1.pos
  exact dvd_speedProd_of_not_hasLR_of_no_improper_succ hn hq_pos hprev_nm1
    (hnoImp q hq_mem) hinj hv.1 hv.2

end BoostedShardedLadder

/-! ## §5  Fast `decide +kernel` Smoke Tests -/

section SmokeTestsBoost

theorem smoke_t3w_boost_k20 :
    checkT3wBoostQ 19 5 true (19 / 20) (3 / 100) [1 / 20, 1 / 5] = true ∧
    checkT3wBoostQ 19 6 true (19 / 20) (1 / 50) [1 / 20, 1 / 5] = true := by
  decide +kernel

end SmokeTestsBoost

end LonelyRunner.QuarticStage0Boost
